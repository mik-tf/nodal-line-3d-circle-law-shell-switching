#!/usr/bin/env python3
"""Generate companion introduction figure explaining nodal circle & shell channel switching."""
import math
from pathlib import Path
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT_DIR = Path(__file__).resolve().parent

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Times New Roman"],
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.0,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "pdf.fonttype": 42,
})

BLUE = "#1d4ed8"
RED = "#b91c1c"
TEAL = "#0f766e"
AMBER = "#d97706"
SLATE = "#334155"


def make_intro_fig():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.7), dpi=200)
    fig.subplots_adjust(wspace=0.28, bottom=0.16, top=0.88, left=0.08, right=0.98)

    # Panel (a): Band dispersion along radial momentum k_perp (at k_z=0, D=1, k0=1.5)
    kp = np.linspace(0.0, 2.35, 300)
    k0 = 1.5
    D = 1.0
    e_plus = np.sqrt((kp ** 2 - k0 ** 2) ** 2 + D ** 2)
    e_minus = -e_plus
    ax1.fill_between(kp, e_plus, 3.5, color=SLATE, alpha=0.14)
    ax1.fill_between(kp, -3.5, e_minus, color=SLATE, alpha=0.14)
    ax1.plot(kp, e_plus, color=SLATE, lw=1.7)
    ax1.plot(kp, e_minus, color=SLATE, lw=1.7)
    ax1.axhline(D, color=TEAL, ls="--", lw=1.1)
    ax1.axhline(-D, color=TEAL, ls="--", lw=1.1)
    ax1.axhline(0.0, color=SLATE, ls=":", lw=0.8, alpha=0.6)
    ax1.scatter([k0], [D], color=AMBER, s=48, zorder=6)
    ax1.annotate(r"Nodal circle $k_\perp = k_0$", xy=(k0, D + 0.06), xytext=(1.05, 2.05),
                 arrowprops=dict(arrowstyle="->", color=AMBER, lw=1.2), fontsize=8.5, color=AMBER)
    # Schematic bound states in upper gap near +D
    ax1.hlines([0.78, 0.87, 0.93], xmin=1.15, xmax=1.82, colors=[RED, BLUE, TEAL], lw=1.6)
    ax1.text(1.86, 0.62, r"$E_1, E_2, \dots$" + "\n(schematic)", fontsize=7.6, color=RED, va="center")
    ax1.text(0.15, -0.55, r"Empty $(-D, 0]$ for $v\|U\|_\infty < D$", fontsize=8.0, color=SLATE)
    ax1.set_xlabel(r"In-plane momentum $k_\perp$")
    ax1.set_ylabel(r"Energy $E$")
    ax1.set_title(r"(a) Nodal-circle gap edge and bound levels")
    ax1.set_xlim(0.0, 2.35)
    ax1.set_ylim(-2.6, 2.8)

    # Panel (b): Why annular shell switches dominance from m=0 to m=+/-1 (with exact sqrt(pi)/2 prefactor)
    r = np.linspace(0.0, 3.0, 250)
    j0 = np.array([float(mp.besselj(0, 1.5 * rv)) for rv in r])
    j1 = np.array([float(mp.besselj(1, 1.5 * rv)) for rv in r])
    u_shell = (r ** 2) * np.exp(-(r ** 2))
    pref_z = 0.5 * math.sqrt(math.pi)
    w0 = pref_z * r * u_shell * (j0 ** 2)
    w1 = pref_z * r * u_shell * (j1 ** 2)
    ax2.plot(r, w0, color=BLUE, lw=1.8, label=r"$m=0$: $\frac{\sqrt{\pi}}{2} r_\perp^3 e^{-r_\perp^2} J_0(k_0 r_\perp)^2$")
    ax2.plot(r, w1, color=RED, lw=1.9, label=r"$m=\pm 1$: $\frac{\sqrt{\pi}}{2} r_\perp^3 e^{-r_\perp^2} J_1(k_0 r_\perp)^2$")
    ax2.fill_between(r, 0, w0, color=BLUE, alpha=0.12)
    ax2.fill_between(r, 0, w1, color=RED, alpha=0.14)
    ax2.set_xlabel(r"Radial coordinate $r_\perp$")
    ax2.set_ylabel(r"Radial integrand weight")
    ax2.set_title(r"(b) Annular shell weights ($A_1 > A_0$ at $k_0 = 3/2$)")
    ax2.set_xlim(0.0, 3.0)
    ax2.set_ylim(0.0, 0.13)
    ax2.grid(True, ls="--", alpha=0.25)
    ax2.legend(frameon=False, loc="upper right", fontsize=7.3)

    out_path = OUT_DIR / "fig1_nodal_circle_switching.pdf"
    fig.savefig(out_path)
    plt.close(fig)
    print(f"Wrote {out_path}")


if __name__ == "__main__":
    make_intro_fig()
