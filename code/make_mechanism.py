"""Draw mechanism.pdf: why K_* appears, why zero trace kills curl, how a cycle is born.

Usage: python make_mechanism.py OUTPUT.pdf
The output is deterministic for a fixed Matplotlib version.
"""
import sys
import numpy as np
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from flows import A2, KSTAR, SHAPE_D, delta, eight_losses, field, random_spd, rk4

INK, BLUE, ORANGE, DIM, LINE = "#142F43", "#0072B2", "#BF4B19", "#475F70", "#C7D5DB"
mpl.rcParams.update({
    "font.family": "sans-serif", "font.sans-serif": ["DejaVu Sans"], "font.size": 8,
    "axes.spines.right": False, "axes.spines.top": False, "axes.labelsize": 8,
    "axes.labelcolor": INK, "axes.edgecolor": LINE, "axes.linewidth": 0.75,
    "xtick.color": DIM, "ytick.color": DIM, "text.color": INK, "xtick.labelsize": 7.4,
    "ytick.labelsize": 7.4, "legend.frameon": False, "legend.fontsize": 7,
    "pdf.fonttype": 42, "mathtext.fontset": "dejavusans"})
CURVES = ((4, BLUE, "$k=4$"), (KSTAR, INK, "$k=K_*$"), (18, ORANGE, "$k=18$"))

fig = plt.figure(figsize=(183 / 25.4, 2.6))
axes = [fig.add_axes([x, 0.19, 0.235, 0.64]) for x in (0.085, 0.41, 0.755)]
titles = ["Trace against tilt", "Trace controls curl", "Radial drift near $K_*$"]
for ax, lab, title in zip(axes, "ABC", titles):
    ax.text(0, 1.07, lab, transform=ax.transAxes, weight="bold", size=10)
    ax.text(0.11, 1.075, title, transform=ax.transAxes, weight="bold", size=8.4)
    ax.axhline(0, color=DIM, ls=":", lw=1)

# A: the quadratic of Lemma 2 in w = |Qe|.
ax = axes[0]
w = np.linspace(0, 0.8, 200)
for k, col, lab in CURVES:
    ax.plot(w, 1 + (k + 1) / 2 * w ** 2 - (k - 1) / 2 * w, color=col, lw=1.5, label=lab)
ax.plot(np.sqrt(2) - 1, 0, "o", ms=4.5, color=INK)
ax.annotate(r"$w=\sqrt{2}-1$", (np.sqrt(2) - 1, 0), (0.33, 0.22), size=7.4)
ax.set(xlabel="Tilt  $w=|Qe|$", ylabel=r"Bound on $T_P/(\alpha m)$",
       xlim=(0, 0.8), ylim=(-1.2, 2.3))
ax.legend(loc="upper left", bbox_to_anchor=(0.05, 1.04), handlelength=1.4)

# B: admissible pairs (T_P, W_P) for one sample, with random planes at k = K_*.
ax = axes[1]
rng = np.random.default_rng(1)
pts = []
while len(pts) < 500:
    h = random_spd(rng, 3, KSTAR)
    u = rng.normal(size=3)
    u /= np.linalg.norm(u)
    e, v = np.linalg.qr(rng.normal(size=(3, 2)))[0].T
    j = h - np.outer(u, u @ h)
    pts.append((e @ j @ e + v @ j @ v, e @ j @ v - v @ j @ e))
ax.plot(*np.array(pts).T, ".", ms=1.6, color="#8199A7", zorder=0)
for k, col, _ in CURVES:
    y = np.linspace(-9, 9, 300)
    ax.plot(delta(k) + y ** 2 / (k - 1), y, color=col, lw=1.5)
ax.axvline(0, color=DIM, ls=":", lw=1)
ax.plot(0, 0, "o", ms=4.5, color=INK)
ax.set(xlabel=r"Trace  $T_P/(\alpha m)$", ylabel=r"Curl  $W_P/(\alpha m)$",
       xlim=(-1.6, 7), ylim=(-6.5, 6.5))

# C: the drift 1/2 - C(p) s^2 and the closed orbit at eta = 0.02.
ax = axes[2]
s = np.linspace(0.12, 1.05, 200)
low, high = A2 / 4, A2 * (1 + SHAPE_D) / 4
ax.fill_between(s, 0.5 - high * s ** 2, 0.5 - low * s ** 2, color="#DAEBF4", lw=0,
                label="all directions $p$")
ax.plot(s, 0.5 - (low + high) / 2 * s ** 2, color=INK, lw=1.4, label="mean over a turn")
for edge in (0.2, 1.0):
    ax.axvline(edge, color=DIM, ls="--", lw=0.8)
eta = 0.04
g = field(*eight_losses(eta), 0.5)
start = np.array([0.325 * eta, 0, 0])
count = int(12 / eta ** 2 / 0.1)
radii = np.linalg.norm(rk4(lambda y: -g(y), start, 0.1, count)[-int(800 / 0.1):], axis=1) / eta
ax.plot([radii.min(), radii.max()], [0, 0], color=ORANGE, lw=4.5, solid_capstyle="round",
        label="periodic orbit")
ax.set(xlabel="Scaled radius  $s=r/\\eta$", ylabel="Drift  $\\dot r/(r\\eta^2)$",
       xlim=(0.12, 1.05), ylim=(-3.4, 2.6), yticks=[-3, -2, -1, 0, 1])
ax.legend(loc="upper right", bbox_to_anchor=(1.0, 1.04), handlelength=1.4)
fig.savefig(sys.argv[1], metadata={"CreationDate": None, "Creator": None, "Producer": None})
print("figure written")
