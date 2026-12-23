"""Shared, self-contained numerics for the independent checks (NumPy only).

Conventions: every loss is a quadratic f_i(x) = b_i.x + x.A_i.x/2, all weights
are equal, and velocity(x) = -mean_i clip_c(b_i + A_i x) as in equation (1).
Nothing here is imported from the original code directory.
"""
import numpy as np

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

KSTAR = 5 + 4 * np.sqrt(2)
A2 = 2 + 2 * np.sqrt(2)          # a^2
SHAPE_A = np.sqrt(A2)            # a
SHAPE_D = A2 + 1                 # D
OMEGA = np.sqrt(2) - 1


def delta(k):
    return 1 - (k - 1) ** 2 / (8 * (k + 1))


def group():
    """The eight symmetries R^j S^k acting on R^3."""
    turn = np.array([[0.0, -1, 0], [1, 0, 0], [0, 0, 1]])
    return [np.linalg.matrix_power(turn, j) @ np.diag([1.0, 1, s])
            for j in range(4) for s in (1, -1)]


def seed(eta):
    a = SHAPE_A
    u = np.array([a, 0, 1]) / np.sqrt(SHAPE_D)
    h = np.array([[a * a - 1, eta, 2 * a], [eta, 1 - eta ** 2, 0], [2 * a, 0, a * a + 3]])
    return u, h


def eight_losses(eta, dim=3):
    """Linear terms and Hessians of the eight-quadratic family on R^dim."""
    u, h = seed(eta)
    b = np.zeros((8, dim))
    hess = np.tile(np.eye(dim), (8, 1, 1))
    for i, g in enumerate(group()):
        b[i, :3] = g @ u
        hess[i, :3, :3] = g @ h @ g.T
    return b, hess


def ten_losses(eta, lam, big, dim=3):
    """The eight losses together with the balancing pair of Theorem 1(3)."""
    b, hess = eight_losses(eta, dim)
    bal = 5 * lam * np.eye(dim) - 4 * hess.mean(0)
    e3 = np.eye(dim)[2]
    return np.vstack([b, big * e3, -big * e3]), np.concatenate([hess, bal[None], bal[None]])


def clip(g, c):
    """Clip rows of g (last axis) to norm c."""
    n = np.linalg.norm(g, axis=-1, keepdims=True)
    return g * (c / np.maximum(c, n))


def field(b, hess, c):
    """G(x) for x of shape (..., d)."""
    def value(x):
        g = np.einsum("kij,...j->...ki", hess, x) + b
        return clip(g, c).mean(-2)
    return value


def jacobian(b, hess, c, x):
    """DG(x) away from the seam."""
    d = len(x)
    out = np.zeros((d, d))
    for bi, h in zip(b, hess):
        g = bi + h @ x
        n = np.linalg.norm(g)
        if n <= c:
            out += h
        else:
            v = g / n
            out += (c / n) * (h - np.outer(v, v @ h))
    return out / len(b)


def rk4(f, x, step, count, keep=1):
    """Classical Runge-Kutta. Returns states at every keep-th step."""
    x = np.array(x, float)
    out = [x.copy()]
    for n in range(1, count + 1):
        k1 = f(x)
        k2 = f(x + step / 2 * k1)
        k3 = f(x + step / 2 * k2)
        k4 = f(x + step * k3)
        x = x + step / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        if n % keep == 0:
            out.append(x.copy())
    return np.array(out)


def random_spd(rng, d, kappa, scale=1.0):
    """Random symmetric matrix with extreme eigenvalues scale and scale*kappa."""
    q, _ = np.linalg.qr(rng.normal(size=(d, d)))
    lam = scale * np.exp(rng.uniform(0, np.log(kappa), d))
    lam[0], lam[-1] = scale, scale * kappa
    return (q * lam) @ q.T


def expect_failure(name, passed):
    """A negative control: the tested property must be violated."""
    if passed:
        raise AssertionError(f"negative control did not fail: {name}")
    print(f"  control fails as it must: {name}")
