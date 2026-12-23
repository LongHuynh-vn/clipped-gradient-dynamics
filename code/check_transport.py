"""Surface transport across the clipping seam, and the averaged-speed bounds.

A triangulated cone over a closed curve is moved by the flow of -G. Because G is
only Lipschitz, the curve and the surface cross the seam |grad f_i| = c. The
tests are the area-circulation inequality (Proposition 4), the explicit
averaged-speed bounds (Proposition 5) and controls above K_*.
"""
import numpy as np
from flows import KSTAR, delta, eight_losses, expect_failure, field, random_spd, rk4


def cone(curve, apex, rings):
    s = np.linspace(0, 1, rings + 1)[:, None, None]
    return (1 - s) * apex + s * curve[None]


def area(x):
    """Area with multiplicity of a surface grid (rings, points, d)."""
    p, q, r, t = x[:-1, :-1], x[1:, :-1], x[1:, 1:], x[:-1, 1:]

    def tri(u, v):
        uu, vv, uv = (u * u).sum(-1), (v * v).sum(-1), (u * v).sum(-1)
        return 0.5 * np.sqrt(np.maximum(uu * vv - uv ** 2, 0)).sum()
    return tri(q - p, r - p) + tri(r - p, t - p)


def circulation(g, loop):
    v = g(loop)
    return 0.5 * ((v[1:] + v[:-1]) * np.diff(loop, axis=0)).sum()


def transport(b, h, c, curve, apex, horizon, steps, rings=40):
    g = field(b, h, c)
    x = cone(curve, apex, rings)
    dt = horizon / steps
    f = lambda y: -g(y)
    areas, circ = [area(x)], [circulation(g, x[-1])]
    for _ in range(steps):
        x = rk4(f, x, dt, 1)[-1]
        areas.append(area(x))
        circ.append(circulation(g, x[-1]))
    return np.array(areas), np.array(circ), dt


def closed_curve(rng, d, points, size):
    t = np.linspace(0, 2 * np.pi, points + 1)
    out = np.zeros((points + 1, d))
    for k in (1, 2, 3):
        out += (np.outer(np.cos(k * t), rng.normal(size=d))
                + np.outer(np.sin(k * t), rng.normal(size=d))) / k
    out[-1] = out[0]
    return size * out / np.linalg.norm(out, axis=1).max()


rng = np.random.default_rng(7)
seams = 0
used = 0.0
for trial in range(12):
    d = 2 if trial % 4 == 3 else 3 + trial % 3
    kap = 300.0 if d == 2 else KSTAR
    m = int(rng.integers(2, 6))
    scales = np.exp(rng.uniform(-1, 1, m))
    h = np.array([random_spd(rng, d, kap, sc) for sc in scales])
    b = rng.normal(size=(m, d)) * scales[:, None]
    radius = 1.05 * max(np.linalg.norm(b[i]) / scales[i] for i in range(m)) + 1.0
    lip = max(np.linalg.eigvalsh(q)[-1] for q in h)
    curve = closed_curve(rng, d, 240, radius)
    norms = np.linalg.norm(np.einsum("kij,nj->nki", h, curve) + b, axis=2)
    c = float(np.median(norms))                 # a cap inside the range of gradient norms
    seams += int(((norms > c).any(0) & (norms < c).any(0)).any())
    horizon = 48.0 / lip
    areas, circ, dt = transport(b, h, c, curve, np.zeros(d), horizon, 200, rings=16)
    spent = np.concatenate([[0], np.cumsum(dt * (circ[1:] ** 2 + circ[:-1] ** 2) / 2)])
    # Proposition 4 on every initial interval, in the sharper form with A(tau)^2.
    slack = (lip / 2) * (areas[0] ** 2 - areas ** 2) - spent
    assert slack.min() > -2e-3 * lip * areas[0] ** 2 / 2
    assert np.all(np.diff(areas) < 1e-6 * areas[0])
    used = max(used, spent[-1] / (lip / 2 * (areas[0] ** 2 - areas[-1] ** 2)))
assert seams == 12
print(f"12 surfaces at K = K_* (d = 3, 4, 5) or kappa = 300 (d = 2), {seams} boundary "
      f"curves cross a seam: inequality and area decay hold (largest ratio {used:.2e})")

# The critical family itself (eta = 0, K = K_*), where the plane trace degenerates.
b, h = eight_losses(0.0)
t = np.linspace(0, 2 * np.pi, 241)
curve = 0.03 * np.stack([np.cos(t), np.sin(t), 0 * t], 1)
areas, circ, dt = transport(b, h, 0.5, curve, np.zeros(3), 400.0, 1000, rings=16)
assert np.all(np.diff(areas) < 0) and areas[-1] > 0.05 * areas[0]
spent = dt * (circ ** 2).sum()
assert spent <= KSTAR / 2 * (areas[0] ** 2 - areas[-1] ** 2)
print(f"critical family: a small horizontal disk keeps {areas[-1] / areas[0]:.2f} of its area "
      f"up to time 400 while its circulation stays below {np.abs(circ).max():.1e}")


# Averaged squared speed against the explicit bounds of Proposition 5.
def averaged(b, h, c, x, horizon, step):
    g = field(b, h, c)
    path = rk4(lambda y: -g(y), x, step, int(round(horizon / step)))
    sp = (g(path) ** 2).sum(-1)
    return np.concatenate([[0], np.cumsum(step * (sp[1:] + sp[:-1]) / 2)])


def equality_bound(t, lip, radius, c):
    s = np.log(t) / (2 * lip)
    return (c * c * s + 2 * radius * c * np.exp(lip * s)
            + radius / 2 * np.sqrt(lip / (2 * s)) * (c * t + 2 * radius)) / t


def strict_bound(t, lip, radius, c, sigma):
    s = np.log(t) / (lip + sigma)
    return (c * c * s + 2 * radius * c * np.exp(lip * s)
            + lip * radius * (c * t + 2 * radius) * np.exp(-sigma * s)) / t


for trial in range(6):
    kap = KSTAR if trial % 2 == 0 else 5.0
    h = np.array([random_spd(rng, 3, kap) for _ in range(4)])
    b = rng.normal(size=(4, 3))
    c = 0.5
    radius = 1.01 * np.linalg.norm(b, axis=1).max()
    x = rng.normal(size=3)
    x *= radius / np.linalg.norm(x)
    lip = kap
    cum = averaged(b, h, c, x, 200.0, 0.02)
    for t in (10.0, 50.0, 200.0):
        mean = cum[int(round(t / 0.02))] / t
        assert mean <= equality_bound(t, lip, radius, c)
        if kap < KSTAR:
            top = max(np.linalg.norm(q @ np.eye(3), 2) * radius + np.linalg.norm(v)
                      for q, v in zip(h, b))
            assert mean <= strict_bound(t, lip, radius, c, delta(kap) * min(1, c / top))
print("averaged squared speed stays below both explicit bounds on 6 trajectories")

# Controls above the threshold: the periodic orbit itself as boundary curve.
print("negative controls:")
eta = 0.2
b, h = eight_losses(eta)
g = field(b, h, 0.5)
f = lambda y: -g(y)
late = rk4(f, np.array([0.3 * eta, 0, 0]), 0.05, 12000)[-1]
path = rk4(f, late, 0.02, 9000)
ang = np.unwrap(np.arctan2(path[:, 1], path[:, 0]))
turn = int(np.argmax(np.abs(ang - ang[0]) >= 2 * np.pi))
loop = path[:turn + 1].copy()
assert np.linalg.norm(loop[-1] - loop[0]) < 2e-3
loop[-1] = loop[0]
loop = loop[::8] if turn % 8 == 0 else np.vstack([loop[::8], loop[-1:]])
lip = np.linalg.eigvalsh(h[0])[-1]
areas, circ, dt = transport(b, h, 0.5, loop, np.zeros(3), 800.0, 1600, rings=4)
assert np.ptp(circ) < 0.02 * abs(circ[0]) and circ[0] < 0
needed = lip / 2 * areas[0] ** 2 / circ[0] ** 2
expect_failure(f"area-circulation inequality on the orbit at kappa = "
               f"{np.linalg.cond(h[0]):.2f} (violated once S > {needed:.0f})",
               1600 * dt * (circ ** 2).min() <= lip / 2 * areas[0] ** 2)
cum = averaged(b, h, 0.5, loop[0], 800.0, 0.05)
expect_failure("decay of the averaged speed on the orbit",
               cum[-1] / 800 < 0.9 * cum[4000] / 200)
expect_failure("area decay of the orbit's cone", areas[-1] < 0.5 * areas[0])
print("PASS check_transport")
