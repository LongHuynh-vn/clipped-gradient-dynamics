"""Two dimensions (Proposition 8): divergence bound, convergence, multistability."""
import numpy as np
from flows import eight_losses, expect_failure, field, jacobian, random_spd, rk4

rng = np.random.default_rng(11)
checked, runs, slowest = 0, 0, 0.0
for trial in range(40):
    m = int(rng.integers(2, 6))
    kap = float(np.exp(rng.uniform(np.log(5), np.log(1000))))
    h = np.array([random_spd(rng, 2, kap) for _ in range(m)])       # m_i = 1 for all i
    b = rng.normal(size=(m, 2))
    c = float(rng.uniform(0.2, 1.5))
    radius = 1.05 * np.linalg.norm(b, axis=1).max() + 0.1
    mu = min(1.0, c / max(np.linalg.norm(v) + kap * radius for v in b))
    for _ in range(60):
        x = rng.normal(size=2)
        x *= radius * np.sqrt(rng.uniform()) / np.linalg.norm(x)
        assert np.trace(jacobian(b, h, c, x)) >= mu - 1e-12
        checked += 1
    g = field(b, h, c)
    ang = np.linspace(0, 2 * np.pi, 8, endpoint=False)
    starts = radius * np.stack([np.cos(ang), np.sin(ang)], 1)
    step = min(0.05, 1.5 / kap)                 # stable for the explicit scheme
    out = rk4(lambda y: -g(y), starts, step, 6000)[-1]
    speed = np.linalg.norm(g(out), axis=1) / np.linalg.norm(g(starts), axis=1)
    slowest = max(slowest, float(speed.max()))
    runs += len(out)
assert slowest < 0.2
print(f"divergence >= mu at {checked} points; on {runs} trajectories the final speed is at most "
      f"{slowest:.1e} of the initial speed")

# A segment of equilibria at condition number one: f = |x - e_1|^2/2 and |x + e_1|^2/2.
h = np.array([np.eye(2), np.eye(2)])
b = np.array([[-1.0, 0], [1, 0]])
g = field(b, h, 0.25)
seg = np.stack([np.linspace(-0.75, 0.75, 31), np.zeros(31)], 1)
assert np.abs(g(seg)).max() < 1e-15
assert np.linalg.norm(g(np.array([0.8, 0.0]))) > 0.01
print("two isotropic planar losses can have a whole segment of equilibria")

# Convergence to a point although the equilibria form a curve (two equal weights).
worst = 0.0
for trial in range(8):
    h = np.array([random_spd(rng, 2, 20.0) for _ in range(2)])
    p = np.array([[1.0, 0], [-1, 0]])
    b = -np.einsum("kij,kj->ki", h, p)
    g = field(b, h, 0.5)
    ang = np.linspace(0, 2 * np.pi, 8, endpoint=False)
    starts = 2 * np.stack([np.cos(ang), np.sin(ang)], 1)
    path = rk4(lambda y: -g(y), starts, 0.05, 8000, 4000)
    first, second = path[1], path[2]
    worst = max(worst, float(np.linalg.norm(second - first, axis=1).max()))
    assert np.linalg.norm(second.max(0) - second.min(0)) > 1e-2     # limits differ by start
assert worst < 1e-3
print(f"curves of equilibria: limits depend on the start, late displacement at most {worst:.1e}")

# Flux against width (Proposition 8, Part B) on excursions of spiral sinks x' = -Ax.


def excursion(mat, start):
    """Polar profile (angle, radius) of a trajectory until it is back at its first radius."""
    path = rk4(lambda y: -np.einsum("ij,...j->...i", mat, y), start, 2e-3, 6000)
    rad = np.linalg.norm(path, axis=1)
    back = np.flatnonzero((rad[1:] <= rad[0]) & (np.arange(1, len(rad)) > 5))
    stop = int(back[0]) + 2 if len(back) else len(rad)
    return np.unwrap(np.arctan2(path[:stop, 1], path[:stop, 0])), rad[:stop], path[:stop]


def width_terms(mat, ang, rad, s):
    """sigma F(s), the radial flux through {rho = s} and 2 L h(s)^2."""
    w = np.abs(np.diff(ang))
    a, r = (ang[1:] + ang[:-1]) / 2, (rad[1:] + rad[:-1]) / 2
    on = r > s
    e = np.stack([np.cos(a), np.sin(a)], 1)
    flux = np.abs(np.einsum("ni,ij,nj->n", e, mat, e)) * s
    area = (0.5 * (r ** 2 - s ** 2) * w)[on].sum()
    return np.trace(mat) * area, (flux * s * w)[on].sum(), \
        2 * np.linalg.norm(mat, 2) * (s * w[on].sum()) ** 2


tested = 0
for trial in range(20):
    eps, stretch = rng.uniform(0.02, 0.4), rng.uniform(4, 30)
    mat = np.array([[eps, -stretch], [1.0, eps]])
    ang, rad, _ = excursion(mat, np.array([0.5, np.sqrt(0.75)]))
    top = rad.max()
    assert top > 1.2
    for s in np.linspace(1.02, 0.98 * top, 12):
        lhs, flux, width = width_terms(mat, ang, rad, s)
        assert lhs <= flux * 1.01 + 1e-9 and flux <= width * 1.01 + 1e-9
        tested += 1
    enclosed = 0.5 * (((rad[1:] + rad[:-1]) / 2) ** 2 * np.abs(np.diff(ang))).sum()
    assert enclosed >= np.trace(mat) * (top - 1) ** 2 / (8 * np.linalg.norm(mat, 2))
print(f"flux-width inequality and area bound hold on {tested} circles over 20 excursions")

# Three planar quadratics with two separate attracting equilibria.
h = np.array([[[99.0, 7], [7, 2]], [[92, -26], [-26, 9]], [[14, -34], [-34, 87]]])
b = np.array([[-213.0, -19], [82, -22], [-122, 319]])
c = 1.0
g = field(b, h, c)
zeros = []
for guess in ([-2.0944, -4.4693], [1.9903, 2.1923]):
    z = np.array(guess)
    for _ in range(200):                        # Newton steps of length at most 0.001
        s = np.linalg.solve(jacobian(b, h, c, z), g(z))
        z = z - s * min(1, 1e-3 / max(np.linalg.norm(s), 1e-300))
    assert np.linalg.norm(g(z)) < 1e-13
    assert np.linalg.eigvals(jacobian(b, h, c, z)).real.min() > 0.5
    zeros.append(z)
gap = np.linalg.norm(zeros[0] - zeros[1])
print(f"three planar quadratics (condition numbers up to {max(map(np.linalg.cond, h)):.1f}) "
      f"with two attracting equilibria at distance {gap:.3f}")

print("negative controls:")
arc = np.linspace(0, 1, 400)                    # a circular arc is not a trajectory of x' = -x
lhs, flux, _ = width_terms(np.eye(2), arc, np.full(400, 3.0), 1.0)
expect_failure("flux bound for a region whose side is not a trajectory", lhs <= flux)
expect_failure("uniqueness of the attracting equilibrium in the plane", gap < 1e-6)
b, h = eight_losses(0.2)
flat = np.trace(jacobian(b, h, 0.5, np.zeros(3))[:2, :2])
expect_failure("positive divergence on the invariant plane of the 3D family", flat > 0)
rot = np.array([[-0.2, 1.0], [-1.0, -0.2]])     # not the derivative of a convex gradient


def swirl(y):
    v = np.einsum("ij,...j->...i", rot, y)
    n = np.linalg.norm(v, axis=-1, keepdims=True)
    return v * 0.5 / np.maximum(0.5, n) + 0.1 * y


late = rk4(lambda y: -swirl(y), np.array([0.4, 0.1]), 0.02, 10000, 10)[-400:]
expect_failure("convergence without the gradient structure",
               np.linalg.norm(swirl(late), axis=1).min() < 1e-3)
print("PASS check_planar")
