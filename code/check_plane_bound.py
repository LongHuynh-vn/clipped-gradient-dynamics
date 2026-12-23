"""Lemma 2 rechecked: exact identities, random planes, equality and controls."""
import numpy as np
import sympy as sp
from flows import KSTAR, delta, expect_failure, random_spd, seed

# Exact part. The quadratic in w, its minimum, and the threshold.
k, w = sp.symbols("k w", positive=True)
quad = 1 + (k + 1) * w ** 2 / 2 - (k - 1) * w / 2
wmin = (k - 1) / (2 * (k + 1))
dk = 1 - (k - 1) ** 2 / (8 * (k + 1))
assert sp.simplify(sp.diff(quad, w).subs(w, wmin)) == 0
assert sp.simplify(quad.subs(w, wmin) - dk) == 0
assert sp.simplify(8 * (k + 1) * dk + k ** 2 - 10 * k - 7) == 0
kstar = 5 + 4 * sp.sqrt(2)
assert sp.simplify(dk.subs(k, kstar)) == 0
assert sp.simplify(wmin.subs(k, kstar) - (sp.sqrt(2) - 1)) == 0
# Monotone in k, so a uniform bound K < K_* gives a uniform positive margin.
assert sp.simplify(sp.diff(dk, k) + (k - 1) * (k + 3) / (8 * (k + 1) ** 2)) == 0
# The quadratic term is Strang's lower bound for the pair (Q, H) with 0 <= Q <= 1.
m, M, n, N = sp.symbols("m M n N", positive=True)
strang = (16 * M * N * m * n - (M - m) ** 2 * (N - n) ** 2) / (8 * (M + m) * (N + n))
assert sp.simplify(strang.subs({n: 0, N: 1}) + (M - m) ** 2 / (8 * (M + m))) == 0
print("exact identities: ok")


def plane_data(j, basis):
    e, f = basis.T
    return e @ j @ e + f @ j @ f, e @ j @ f - f @ j @ e


def adapted(u, basis):
    """Unit vector of the plane orthogonal to u."""
    c = basis.T @ u
    n = np.hypot(*c)
    c = np.array([1.0, 0.0]) if n < 1e-14 else np.array([-c[1], c[0]]) / n
    return basis @ c


rng = np.random.default_rng(20261223)
worst_trace, worst_skew, worst_pair = np.inf, np.inf, np.inf
for trial in range(20000):
    d = int(rng.integers(2, 7))
    kap = KSTAR if trial % 4 == 0 else float(np.exp(rng.uniform(0, np.log(60))))
    scale = float(np.exp(rng.normal()))
    h = random_spd(rng, d, kap, scale)
    u = rng.normal(size=d)
    u /= np.linalg.norm(u)
    alpha = float(rng.uniform(0.01, 1))
    basis, _ = np.linalg.qr(rng.normal(size=(d, 2)))
    j = alpha * (h - np.outer(u, u @ h))
    t, s = plane_data(j, basis)
    v = adapted(u, basis)
    rest = v @ h @ v - scale
    low = 1.0 if d == 2 else delta(kap)
    size = alpha * scale * kap
    worst_trace = min(worst_trace, (t - alpha * rest - alpha * scale * low) / size)
    worst_skew = min(worst_skew, (alpha ** 2 * scale * (kap - 1) * rest - s * s) / size ** 2)
    if kap <= KSTAR or d == 2:
        worst_pair = min(worst_pair, (scale * kap * t - s * s) / size ** 2)
assert worst_trace > -1e-12 and worst_skew > -1e-12 and worst_pair > -1e-12
print(f"20000 random planes in d = 2..6: smallest slacks "
      f"{worst_trace:.1e}, {worst_skew:.1e}, {worst_pair:.1e}")

# Equality at the threshold: the horizontal plane of the seed construction.
u0, h0 = seed(0.0)
horizontal = np.eye(3)[:, :2]
t0, s0 = plane_data(h0 - np.outer(u0, u0 @ h0), horizontal)
assert abs(t0) < 1e-13 and abs(s0) < 1e-13
print("equality at K_*: trace and skew of the seed plane both vanish")


def extremal(kap):
    """Hessian with eigenvalues (1, 1, kap) that attains Delta(kap) on span(e1, e2)."""
    wm = (kap - 1) / (2 * (kap + 1))
    u = np.array([np.sqrt(1 - wm ** 2), 0, wm])
    q = np.array([wm ** 2, 0, -wm * np.sqrt(1 - wm ** 2)]) / wm      # Q e1 / |Q e1|
    e1 = np.array([1.0, 0, 0])
    # The reflection part of H must send e1 to minus q.
    top = e1 - q
    top /= np.linalg.norm(top)
    return u, np.eye(3) + (kap - 1) * np.outer(top, top)


for kap in (2.0, 6.0, KSTAR, 12.0, 40.0):
    u, h = extremal(kap)
    t, _ = plane_data(h - np.outer(u, u @ h), horizontal)
    assert abs(t - delta(kap)) < 1e-12
print("the trace constant Delta(k) is attained for k = 2, 6, K_*, 12, 40")

# Negative controls.
print("negative controls:")
for kap in (KSTAR + 1e-3, 10.7, 12.0):
    u, h = extremal(kap)
    t, _ = plane_data(h - np.outer(u, u @ h), horizontal)
    expect_failure(f"nonnegative plane trace at k = {kap:.4f} (trace {t:.2e})", t >= 0)
u, h = extremal(30.0)
j = h - np.outer(u, u @ h)
j2 = j.copy()
t, s = plane_data(j2, horizontal)
expect_failure("W^2 <= L T at k = 30", s * s <= 30 * t)
g = np.array([[0.0, 5, 0], [-5, 0, 0], [0, 0, 1]]) + np.eye(3)      # not a Hessian
t, s = plane_data(g, horizontal)
expect_failure("W^2 <= L T for a nonsymmetric derivative", s * s <= np.linalg.norm(g, 2) * t)
print("PASS check_plane_bound")
