"""Periodic orbits above K_*: return maps, Floquet multipliers, d = 4, ten losses.

These are floating-point illustrations of Theorem 1(2)-(3) and Proposition 9 at
moderate eta. The proof itself uses eta <= 1e-10 and is checked in
check_constants.py.
"""
import numpy as np
from flows import (A2, KSTAR, OMEGA, SHAPE_D, eight_losses, expect_failure, field, jacobian,
                   rk4, ten_losses)

CAP = 0.5


def velocity(b, h, c=CAP, speed=2.0):
    g = field(b, h, c)
    return lambda x: -speed * g(x)


def polar_rates(b, h, ell, th, eta, speed=2.0):
    """d ell / d theta and theta-dot on the horizontal plane, theta clockwise."""
    p = np.zeros(b.shape[1])
    q = p.copy()
    p[:2] = np.cos(th), -np.sin(th)
    q[:2] = -np.sin(th), -np.cos(th)
    r = eta * np.exp(ell)
    v = velocity(b, h, speed=speed)(r * p)
    rate = v @ q / r
    assert rate > 0
    return (v @ p / r) / rate, rate


def one_turn(b, h, eta, ell, steps=240, speed=2.0):
    """RK4 for one clockwise turn. Returns final ell, the period and the path."""
    dt = 2 * np.pi / steps
    time, path = 0.0, [ell]
    f = lambda e, th: np.array(polar_rates(b, h, e, th, eta, speed))
    for n in range(steps):
        th = n * dt
        k1 = f(ell, th)
        k2 = f(ell + dt / 2 * k1[0], th + dt / 2)
        k3 = f(ell + dt / 2 * k2[0], th + dt / 2)
        k4 = f(ell + dt * k3[0], th + dt)
        time += dt / 6 * (1 / k1[1] + 2 / k2[1] + 2 / k3[1] + 1 / k4[1])
        ell += dt / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        path.append(ell)
    return ell, time, np.array(path)


def closed_orbit(b, h, eta, speed=2.0):
    """Fixed point of the return map, its multiplier and its period."""
    ell = np.log(0.32)
    for _ in range(12):
        d = 1e-4
        up, dn = (one_turn(b, h, eta, ell + x, speed=speed)[0] for x in (d, -d))
        mult = (up - dn) / (2 * d)
        res = one_turn(b, h, eta, ell, speed=speed)[0] - ell
        ell -= res / (mult - 1)
        if abs(res) < 1e-13:
            break
    end, time, path = one_turn(b, h, eta, ell, speed=speed)
    assert abs(end - ell) < 1e-11
    return ell, mult, time, path


# Eight quadratics: orbit, multiplier and the asymptotic formulas of Proposition 9.
S0 = np.sqrt(2 * (7 * np.sqrt(2) - 9) / 17)
rows = []
print("   eta     kappa-K_*   (r/eta)/s_0  period/leading  log(mult)/leading")
for eta in (0.08, 0.04, 0.02, 0.01):
    b, h = eight_losses(eta)
    assert np.linalg.norm(b.sum(0)) < 1e-14
    kap = np.linalg.cond(h[0])
    assert kap > KSTAR
    ell, mult, period, path = closed_orbit(b, h, eta)
    assert 0 < mult < 1 and np.all((path > np.log(0.2)) & (path < 0))
    lead = 2 * np.pi * (1 + np.sqrt(2))
    row = [np.exp(path.mean()) / S0, period * eta / lead, -np.log(mult) / (lead * eta),
           (kap - KSTAR) / (2 ** -0.25 * KSTAR * eta)]
    rows.append([eta] + row)
    print(f"  {eta:5.2f}   {kap - KSTAR:9.5f}   {row[0]:9.5f}   {row[1]:11.5f}   {row[2]:13.5f}")
rows = np.array(rows)
err = np.abs(rows[:, 1:] - 1)
assert np.all(err[-1] < 0.03) and np.all(err[-1] < 0.45 * err[0])
print("asymptotic radius, period, multiplier and kappa gap: errors shrink with eta")

# Far from the threshold the same family still cycles.
b, h = eight_losses(0.3)
_, mult, _, _ = closed_orbit(b, h, 0.3)
assert 0 < mult < 1 and 15.2 < np.linalg.cond(h[0]) < 15.4
print(f"eta = 0.3, condition number {np.linalg.cond(h[0]):.2f}: attracting orbit, "
      f"multiplier {mult:.4f}")

# Every start in the annulus reaches the same orbit.
eta = 0.1
b, h = eight_losses(eta)
target = closed_orbit(b, h, eta)[0]
ends = []
for ell in np.linspace(np.log(0.2), 0, 5):
    for _ in range(40):
        ell = one_turn(b, h, eta, ell, steps=120)[0]
    ends.append(ell)
assert np.ptp(ends) < 1e-8 and abs(ends[0] - target) < 1e-6
print("return map: five starts across the annulus reach one fixed point")


def monodromy(b, h, eta, ell, period, steps=4000):
    """Time-T derivative along the closed orbit."""
    d = b.shape[1]
    f = velocity(b, h)
    x = np.zeros(d)
    x[0] = eta * np.exp(ell)
    y = np.eye(d)
    dt = period / steps
    j = lambda z: -2 * jacobian(b, h, CAP, z)
    start = x.copy()
    rate = 0.0
    for _ in range(steps):
        gn = np.linalg.norm(np.einsum("kij,j->ki", h, x) + b, axis=1)
        rate += dt * np.mean(1 / gn)
        k1 = f(x); m1 = j(x) @ y
        x2 = x + dt / 2 * k1
        k2 = f(x2); m2 = j(x2) @ (y + dt / 2 * m1)
        x3 = x + dt / 2 * k2
        k3 = f(x3); m3 = j(x3) @ (y + dt / 2 * m2)
        x4 = x + dt * k3
        k4 = f(x4); m4 = j(x4) @ (y + dt * m3)
        x = x + dt / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        y = y + dt / 6 * (m1 + 2 * m2 + 2 * m3 + m4)
    assert np.linalg.norm(x - start) < 1e-8
    return np.linalg.eigvals(y), rate


# d = 4: Floquet multipliers and off-plane convergence.
eta = 0.2
b, h = eight_losses(eta, 4)
ell, mult, period, path = closed_orbit(b, h, eta)
eig, rate = monodromy(b, h, eta, ell, period)
eig = np.sort(np.abs(eig))[::-1]
assert abs(eig[0] - 1) < 1e-6 and abs(eig[1] - mult) < 1e-5 and eig[2] < 1e-6
print(f"d = 4 multipliers: 1, {eig[1]:.4f}, and two below 1e-6 "
      f"(appended rate exp(-{rate:.1f}))")
f4 = velocity(b, h)
x = np.array([0.3 * eta, 0.1 * eta, 0.02, -0.03])
tail = rk4(f4, x, 0.05, 8000)
assert np.linalg.norm(tail[-1, 2:]) < 1e-12
radii = np.linalg.norm(tail[-int(2 * period / 0.05):, :2], axis=1)
band = eta * np.exp([path.min(), path.max()])
assert band[0] - 1e-5 < radii.min() and radii.max() < band[1] + 1e-5
print("d = 4: a start off the plane converges to the orbit")

# Ten losses: mean Hessian lambda I, strict condition numbers, attracting orbit.
eta, B = 0.2, 14.0
b8, h8 = eight_losses(eta, 4)
hbar = h8.mean(0)
ev = np.linalg.eigvalsh(hbar)
lam = 1.05 * 4 * (B * ev[-1] - ev[0]) / (5 * (B - 1))
big = 2e4
b10, h10 = ten_losses(eta, lam, big, 4)
assert np.allclose(h10.mean(0), lam * np.eye(4)) and np.linalg.norm(b10.sum(0)) < 1e-9
conds = [np.linalg.cond(m) for m in h10]
assert max(conds) < B and min(np.linalg.eigvalsh(m)[0] for m in h10) > 0
ell10, mult10, period10, path10 = closed_orbit(b10, h10, eta)
assert 0 < mult10 < 1
x = np.array([0.3 * eta, 0.1 * eta, 0.01, -0.02])
tail = rk4(velocity(b10, h10), x, 0.05, 10000)
assert np.linalg.norm(tail[-1, 2:]) < 1e-10
radii = np.linalg.norm(tail[-int(2 * period10 / 0.05):, :2], axis=1)
band = eta * np.exp([path10.min(), path10.max()])
assert band[0] - 1e-4 < radii.min() and radii.max() < band[1] + 1e-4
assert abs(period10 / period - 10 / 8) < 0.01
print(f"ten losses, d = 4: mean Hessian {lam:.3f} I, largest condition number "
      f"{max(conds):.3f} < {B}, multiplier {mult10:.4f}, period ratio {period10 / period:.4f}")

# Negative controls.
print("negative controls:")
f = velocity(*eight_losses(0.2))
start = np.array([0.06, 0, 0])


def cycles(b, h, steps=16000):
    """True when the late trajectory still moves at a radius bounded away from zero."""
    out = rk4(velocity(b, h), start[:b.shape[1]], 0.05, steps, 10)[-200:]
    return np.linalg.norm(out, axis=1).min() > 1e-3 and np.ptp(out[:, 0]) > 1e-3


b, h = eight_losses(0.2)
assert cycles(b, h)
order = [(i + 2) % 8 for i in range(8)]                     # same losses data, other pairing
expect_failure("orbit after pairing each Hessian with another arrow", cycles(b, h[order]))
expect_failure("orbit without the shear (eta = 0 rows)", cycles(b, eight_losses(0.0)[1]))
expect_failure("orbit when gradients are averaged before clipping",
               np.linalg.norm(rk4(lambda x: -(b.mean(0) + h.mean(0) @ x), start, 0.05, 400)[-1])
               > 1e-6)
expect_failure("ten-loss orbit at M = 50", cycles(*ten_losses(0.2, lam, 50.0)))
low = np.array([m + 3.0 * np.eye(3) for m in h])            # condition number below K_*
assert np.linalg.cond(low[0]) < KSTAR
expect_failure(f"orbit at condition number {np.linalg.cond(low[0]):.2f} < K_*", cycles(b, low))
print("PASS check_orbits")
