"""Proposition 3 rechecked: exact margins, Taylor coefficients, true remainders.

The margins use rational bounds for sqrt(2) and Python fractions, so they do
not depend on a computer algebra system. The remainders are evaluated with
80-digit arithmetic at the parameter eta = 1e-10 used in the paper.
"""
from fractions import Fraction as F
import mpmath as mp
import sympy as sp
from flows import expect_failure

# Rational enclosure of sqrt(2).
LO, HI = F(14142135623, 10 ** 10), F(14142135624, 10 ** 10)
assert LO ** 2 < 2 < HI ** 2
A2 = (2 + 2 * LO, 2 + 2 * HI)                 # a^2
D = (A2[0] + 1, A2[1] + 1)
KS = (5 + 4 * LO, 5 + 4 * HI)
CMIN = (A2[0] / 4, A2[1] / 4)                 # smallest cubic coefficient
CMAX = (A2[0] * (1 + D[0]) / 4, A2[1] * (1 + D[1]) / 4)


def margins(eta):
    """All inequalities used in the proof of Proposition 3 at the cap eta."""
    e = lambda j: 3 * F(48) ** j * eta / (1 - 48 * eta)
    d = F(11, 40)
    tests = {
        "condition budget": (KS[1] + 1) * (eta + eta ** 2) < 12 * eta * (1 - eta - eta ** 2),
        "operator norm below 11": KS[1] + F(1, 48) + F(1, 48) ** 2 < 11,
        "disk radius": 11 * F(1, 48) * F(6, 5) == d,
        "square root branch": 2 * d + d ** 2 < 1,
        "unit vector bound 3": (1 + d) ** 2 < 9 * (1 - 2 * d - d ** 2),
        "saturation": 1 - 11 * eta > F(1, 2),
        "P > 0 at s = 1/5": F(1, 2) - CMAX[1] / 25 - 5 * e(4) > 0,
        "P < 0 at s = 1": F(1, 2) - CMIN[0] + 5 * e(4) < 0,
        "Q > 0.4": LO - 1 - 5 * e(3) > F(2, 5),
        "|P| < 8": CMAX[1] - F(1, 2) + 5 * e(4) < 8,
        "radial slope below -0.08": -A2[0] / 50 + 10 * e(4) < -F(8, 100),
        "angular slope below 0.00034": 10 * e(3) < F(34, 100000),
        "return map contracts": F(8, 100) * F(2, 5) > 8 * F(34, 100000),
        "exponent below -pi eta/5": (F(8, 100) * F(2, 5) - 8 * F(34, 100000))
        > F(1, 10) * (HI - 1 + 5 * e(3)) ** 2,
        "exponent above -100 pi eta": (2 * CMAX[1] + 10 * e(4)) * (HI - 1 + 5 * e(3))
        + 8 * F(34, 100000) < 50 * F(2, 5) ** 2,
        "vertical contraction": A2[0] - (44 * 11 + 2) * eta > 0,
    }
    return tests


cap = F(1, 10 ** 10)
bad = [name for name, ok in margins(cap).items() if not ok]
assert not bad, bad
print(f"all {len(margins(cap))} margins hold exactly at eta = 1e-10")

# Exact Taylor data of the averaged field, derived from scratch.
r, eta, t = sp.symbols("r eta t", real=True)
a = sp.symbols("a", positive=True)
u = sp.Matrix([a, 0, 1]) / sp.sqrt(a ** 2 + 1)
H = sp.Matrix([[a ** 2 - 1, eta, 2 * a], [eta, 1 - eta ** 2, 0], [2 * a, 0, a ** 2 + 3]])
turn = sp.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 1]])
c, s = sp.symbols("c s", real=True)             # direction p = (c, s, 0), c^2 + s^2 = 1


def jet(order, comp):
    """Coefficient of r^order in the averaged radial (0) or clockwise (1) speed."""
    total = 0
    for j in range(4):
        q = turn ** j
        p = q.T * sp.Matrix([c, s, 0])          # rotate the direction, not the loss
        w = q.T * sp.Matrix([s, -c, 0])
        g = u + r * H * p
        n2 = sp.expand((g.T * g)[0])
        z = sp.expand(n2 - 1)
        inv = 1 - z / 2 + sp.Rational(3, 8) * z ** 2 - sp.Rational(5, 16) * z ** 3
        total += -((p if comp == 0 else w).T * g)[0] * inv
    poly = sp.expand(total / 4).coeff(r, order)
    return sp.simplify(sp.expand(poly).subs(s ** 4, (1 - c ** 2) ** 2).subs(s ** 2, 1 - c ** 2)
                       .subs(a, sp.sqrt(2 + 2 * sp.sqrt(2))))


a2 = 2 + 2 * sp.sqrt(2)
assert sp.simplify(jet(1, 0) - eta ** 2 / 2) == 0
assert sp.simplify(jet(1, 1) - (sp.sqrt(2) - 1) * eta) == 0
cubic = a2 / 4 * (1 + 4 * (a2 + 1) * c ** 2 * (1 - c ** 2))
assert sp.simplify(sp.expand(jet(3, 0).subs(eta, 0) + cubic)) == 0
assert sp.simplify(jet(0, 0)) == 0 and sp.simplify(jet(2, 0)) == 0 and sp.simplify(jet(2, 1)) == 0
print("Taylor data: eta^2/2, (sqrt(2)-1) eta and -C(p) rederived; even orders vanish")

# Constants of the asymptotic description (Proposition 9).
mean_c = sp.simplify(a2 / 4 * (1 + (a2 + 1) / 2))
s0sq = sp.simplify(1 / (2 * mean_c))
assert sp.simplify(s0sq - 2 * (7 * sp.sqrt(2) - 9) / 17) == 0
assert sp.simplify(1 / (sp.sqrt(2) - 1) - (1 + sp.sqrt(2))) == 0
assert sp.simplify(a2 / (a2 + 2) - 1 / sp.sqrt(2)) == 0
print("orbit radius constant s_0 =", sp.N(sp.sqrt(s0sq), 8))

# True remainders at eta = 1e-10 against the Cauchy bounds.
mp.mp.dps = 80
A = mp.sqrt(2 + 2 * mp.sqrt(2))
DD = A ** 2 + 1
ETA = mp.mpf(10) ** -10


def polar(sv, th, e):
    """(P, Q) of the paper at radius e*sv and direction angle th."""
    rad, clock = mp.mpf(0), mp.mpf(0)
    for j in range(4):
        ang = th - j * mp.pi / 2
        x, y = mp.cos(ang), mp.sin(ang)
        rr = e * sv
        g = (A / mp.sqrt(DD) + rr * ((A ** 2 - 1) * x + e * y),
             rr * (e * x + (1 - e ** 2) * y),
             1 / mp.sqrt(DD) + rr * 2 * A * x)
        n = mp.sqrt(g[0] ** 2 + g[1] ** 2 + g[2] ** 2)
        rad -= (x * g[0] + y * g[1]) / n / 4
        clock -= (y * g[0] - x * g[1]) / n / 4
    return rad / (sv * e ** 3), clock / (sv * e ** 2)


def bounds(e):
    return [3 * mp.mpf(48) ** j * e / (1 - 48 * e) for j in (3, 4)]


worst = [mp.mpf(0), mp.mpf(0)]
for e in (ETA, mp.mpf(10) ** -5, mp.mpf(10) ** -3):
    e3, e4 = bounds(e)
    for i in range(9):
        sv = mp.mpf(1) / 5 + mp.mpf(i) / 10
        for m in range(12):
            th = mp.pi * m / 12 + mp.mpf(1) / 7
            P, Q = polar(sv, th, e)
            cp = A ** 2 / 4 * (1 + 4 * DD * (mp.cos(th) * mp.sin(th)) ** 2)
            dp, dq = abs(sv * (P - mp.mpf(1) / 2 + cp * sv ** 2)), abs(sv * (Q - mp.sqrt(2) + 1))
            assert dp <= e4 and dq <= e3
            worst = [max(worst[0], dp / e), max(worst[1], dq / e)]
print(f"true remainders obey the Cauchy bounds; largest observed "
      f"{mp.nstr(worst[0], 4)} eta and {mp.nstr(worst[1], 4)} eta")

print("negative controls:")
expect_failure("margins at eta = 1e-9", all(margins(F(1, 10 ** 9)).values()))
expect_failure("return margin with the cubic term removed", F(1, 2) + 5 * F(8, 1000) < 0)
wrong = abs(polar(mp.mpf(1), mp.pi / 4, ETA)[0] - mp.mpf(1) / 2 + A ** 2 / 4)
expect_failure("remainder bound with C(p) replaced by a^2/4", wrong <= 5 * bounds(ETA)[1])
print("PASS check_constants")
