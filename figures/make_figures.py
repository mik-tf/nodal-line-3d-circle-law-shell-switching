#!/usr/bin/env python3
"""Generate publication figures for the 3D massive nodal-line semimetal paper."""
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
TEAL = "#0f766e"
AMBER = "#d97706"
RED = "#b91c1c"
SLATE = "#334155"


def make_fig1():
    # Data from verified code/verify_nodal_line.py (3-bump non-axisymmetric Gram & compact U)
    bumps = [
        (1.0, 0.0, 0.0, 0.0),
        (0.7, 0.9, 0.4, 0.5),
        (0.5, -0.4, 1.1, -0.6),
    ]
    k0_na, D_na = 1.5, 1.0
    n_th = 48
    thetas = np.linspace(0.0, 2.0 * math.pi, n_th, endpoint=False)
    wx = k0_na * np.cos(thetas)
    wy = k0_na * np.sin(thetas)
    qx = wx[:, None] - wx[None, :]
    qy = wy[:, None] - wy[None, :]
    q2 = qx ** 2 + qy ** 2
    uhat = np.zeros((n_th, n_th), dtype=np.complex128)
    for w_s, cx, cy, _cz in bumps:
        uhat += w_s * (math.pi ** 1.5) * np.exp(-1j * (qx * cx + qy * cy) - 0.25 * q2)
    gram_mat = (D_na / (4.0 * math.pi * n_th)) * uhat
    gram_mat = 0.5 * (gram_mat + gram_mat.conj().T)
    a_eigs = np.linalg.eigvalsh(gram_mat)[::-1]

    # Verified fixed-coupling data (v=0.4, k0=2.0, U=(1-(r/1.5)^2)_+ exp(-z^2))
    m_vals = np.array([0, 1, 2, 3])
    v_am_l = np.array([0.938960, 0.966635, 0.978874, 0.988384])
    res_band = np.array([0.061040, 0.033365, 0.021126, 0.011616])

    # Double-log data m = 2..12
    mp.mp.dps = 30
    ms_tail = np.arange(2, 13)
    ll_exact = []
    for mv in ms_tail:
        a_m = float(
            mp.sqrt(mp.pi) / 2 * mp.quad(
                lambda r: r * (1 - (r / mp.mpf("1.5")) ** 2) * mp.besselj(int(mv), 2 * r) ** 2,
                [0, mp.mpf("1.5")],
            )
        )
        ll_exact.append(math.log(1.0 / (0.4 * a_m)))
    ll_exact = np.array(ll_exact)
    two_m_ln_m = 2.0 * ms_tail * np.log(ms_tail)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.8), dpi=200)
    fig.subplots_adjust(wspace=0.28, bottom=0.16, top=0.88, left=0.08, right=0.98)

    # Panel (a)
    j_idx = np.arange(1, 17)
    ax1.semilogy(j_idx, a_eigs[:16], "o-", color=BLUE, lw=1.6, ms=4.8, label=r"Non-axisymmetric 3-bump $a_j$")
    ax1.axhline(a_eigs[11], color=SLATE, ls=":", lw=1.0, alpha=0.8)
    ax1.text(12.2, a_eigs[11] * 1.9, r"$a_{12} \approx 6.27\times 10^{-5} > 0$", fontsize=8, color=SLATE)
    ax1.set_xlabel(r"Eigenvalue index $j$")
    ax1.set_ylabel(r"Circle Gram eigenvalue $a_j$")
    ax1.set_title(r"(a) Infinite-rank circle Gram spectrum")
    ax1.set_xticks([1, 4, 8, 12, 16])
    ax1.set_ylim(1e-7, 1.0)
    ax1.grid(True, which="major", ls="--", alpha=0.25)
    ax1.legend(frameon=False, loc="upper right")

    # Panel (b)
    ax2.plot(m_vals, v_am_l, "s-", color=TEAL, lw=1.8, ms=5.5, label=r"$v A_m \ln(1/\varepsilon_m)$ at $v = 0.4$")
    ax2.axhline(1.0, color=AMBER, ls="--", lw=1.3, label=r"Asymptotic limit $1$")
    ax2.set_xlabel(r"Angular channel $m$")
    ax2.set_ylabel(r"$v A_m \ln(1/\varepsilon_m)$")
    ax2.set_title(r"(b) Fixed-coupling tail convergence")
    ax2.set_xticks(m_vals)
    ax2.set_ylim(0.90, 1.03)
    ax2.grid(True, ls="--", alpha=0.25)
    ax2.legend(frameon=False, loc="upper left", fontsize=7.5)

    # Inset for double-logarithmic scaling
    ins = ax2.inset_axes([0.46, 0.12, 0.50, 0.40])
    ins.set_facecolor("white")
    ins.plot(ms_tail, ll_exact, "o-", color=RED, lw=1.3, ms=3.3, label=r"$\ln(1/(v A_m))$")
    ins.plot(ms_tail, two_m_ln_m, "--", color=SLATE, lw=1.1, label=r"$2m\ln m$")
    ins.set_xlabel(r"$m$", fontsize=7.5, labelpad=1)
    ins.set_title(r"Double-log tail", fontsize=8.0, pad=2)
    ins.tick_params(labelsize=7.0)
    ins.legend(frameon=False, fontsize=6.8, loc="upper left")
    ins.grid(True, ls=":", alpha=0.25)

    out_path = OUT_DIR / "fig1_circle_gram_and_tail.pdf"
    fig.savefig(out_path)
    plt.close(fig)
    print(f"Wrote {out_path}")


def make_fig2():
    mp.mp.dps = 30
    k0_grid = np.linspace(0.0, 2.8, 130)
    a0_shell, a1_shell, a2_shell = [], [], []
    a0_gauss, a1_gauss = [], []
    for k0 in k0_grid:
        x = mp.mpf(k0 * k0 / 2.0)
        pref = mp.sqrt(mp.pi) * mp.exp(-x) / 4
        a0_shell.append(float(pref * ((1 - x) * mp.besseli(0, x) + x * mp.besseli(1, x))))
        a1_shell.append(float(pref * ((2 - x) * mp.besseli(1, x) + x * mp.besseli(2, x))))
        a2_shell.append(float(pref * ((3 - x) * mp.besseli(2, x) + x * mp.besseli(3, x))))
        pg = mp.sqrt(mp.pi) * mp.exp(-x) / 4
        a0_gauss.append(float(pg * mp.besseli(0, x)))
        a1_gauss.append(float(pg * mp.besseli(1, x)))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.8), dpi=200)
    fig.subplots_adjust(wspace=0.28, bottom=0.16, top=0.88, left=0.08, right=0.98)

    # Panel (a): Weber rates vs k0
    ax1.plot(k0_grid, a0_shell, color=BLUE, lw=1.8, label=r"$A_0$ (shell $r_\perp^2 e^{-r_\perp^2-z^2}$)")
    ax1.plot(k0_grid, a1_shell, color=RED, lw=1.9, label=r"$A_1$ (shell $m=\pm 1$)")
    ax1.plot(k0_grid, a2_shell, color=TEAL, lw=1.4, ls="-.", label=r"$A_2$ (shell $m=\pm 2$)")
    ax1.plot(k0_grid, a0_gauss, color=SLATE, lw=1.2, ls=":", alpha=0.85, label=r"$A_0$ (Gaussian, no $r_\perp^2$)")
    ax1.axvline(1.5, color=AMBER, ls="--", lw=1.3)
    ax1.scatter([1.5, 1.5], [0.08207879, 0.11102624], color=[BLUE, RED], zorder=5, s=36)
    ax1.annotate(r"$k_0 = 3/2$: $A_1 > A_0$", xy=(1.5, 0.1110), xytext=(1.68, 0.195),
                 arrowprops=dict(arrowstyle="->", color="#b45309", lw=1.1), fontsize=8.2, color="#b45309")
    ax1.set_xlabel(r"Nodal-circle radius $k_0$")
    ax1.set_ylabel(r"Angular circle rate $A_m$")
    ax1.set_title(r"(a) Shell channel switching across $k_0$")
    ax1.set_xlim(0.0, 2.8)
    ax1.set_ylim(0.0, 0.48)
    ax1.grid(True, ls="--", alpha=0.25)
    ax1.legend(frameon=False, loc="upper right", fontsize=7.6)

    # Panel (b): Full Birman-Schwinger verification at k0=3/2
    v_vals = np.array([0.4, 0.8])
    x_pos = np.arange(len(v_vals))
    L0_num = np.array([29.99858, 14.71071])
    L1_num = np.array([22.40241, 11.11218])
    L0_asym = 1.0 / (v_vals * 0.082078794)
    L1_asym = 1.0 / (v_vals * 0.111026240)
    w = 0.28
    ax2.bar(x_pos - w / 2, L0_num, width=w, color=BLUE, alpha=0.85, label=r"$m=0$: $\ln(1/\varepsilon_0)$ (BS)")
    ax2.bar(x_pos + w / 2, L1_num, width=w, color=RED, alpha=0.85, label=r"$m=\pm 1$: $\ln(1/\varepsilon_1)$ (BS)")
    ax2.scatter(x_pos - w / 2, L0_asym, marker="D", color=SLATE, s=26, zorder=5, label=r"Leading $1/(v A_m)$")
    ax2.scatter(x_pos + w / 2, L1_asym, marker="D", color=SLATE, s=26, zorder=5)
    ax2.set_xticks(x_pos)
    ax2.set_xticklabels([r"$v = 0.4$", r"$v = 0.8$"])
    ax2.set_ylabel(r"Logarithmic depth $\ln(1/\varepsilon_m)$")
    ax2.set_title(r"(b) Full Birman-Schwinger depth ($L_1 < L_0 \Rightarrow \mathcal{E}_1 < \mathcal{E}_0$)")
    ax2.set_ylim(0, 35)
    ax2.grid(True, axis="y", ls="--", alpha=0.25)
    ax2.legend(frameon=False, loc="upper right", fontsize=7.8)

    out_path = OUT_DIR / "fig2_shell_channel_switching.pdf"
    fig.savefig(out_path)
    plt.close(fig)
    print(f"Wrote {out_path}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
