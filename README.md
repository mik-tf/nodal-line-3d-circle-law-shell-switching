# Uniform circle Birman-Schwinger law, compact-support axisymmetric double-logarithmic tail, and annular shell switching in a 3D massive nodal-line semimetal

Michaël Perreault (ORCID 0009-0003-0017-7658), Independent researcher

Version 1.0.1, 2026-12-31.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25822353.svg)](https://doi.org/10.5281/zenodo.25822353)

(DOI: [10.5281/zenodo.25822353](https://doi.org/10.5281/zenodo.25822353))

Repository: https://github.com/mik-tf/nodal-line-3d-circle-law-shell-switching

A rigorous spectral proof and formal algebraic/numerical corroboration of lower-gap exclusion, full circle-space unitary equivalence ($\ker T = 0$), uniform all-index logarithmic law, compact-support axisymmetric double-logarithmic angular tail, and certified global annular shell channel switching for the three-dimensional massive nodal-line semimetal Hamiltonian $H(v) = (-\Delta_\perp - k_0^2)\sigma_x - i\partial_z\sigma_y + D\sigma_z - v U(x,y,z) I_2$ ($k_0, D > 0$, weak coupling $v > 0$). While the full infinite-dimensional operator and spectral-crossing theorems are proved in prose, core finite-rank Rayleigh inequalities and Bessel series partial-sum bounds are formalized in Lean 4 and corroborated in Python.

## Main results

- **Lower-gap exclusion, infinite-rank circle Gram operator, and uniform all-index law (Theorem 1.1):** For every nonzero nonnegative potential $U \in L^\infty(\mathbb{R}^3)$ with $\int_{\mathbb{R}^3} (1 + |x|^2) U(x)\,dx < \infty$, the lower half-gap $(-D, 0]$ has no spectrum whenever $v \|U\|_\infty < D$. On $(0, D)$, $K(E) = \ln(1/(D - E)) S + B(E)$ with trace-class circle Gram operator $S$ on $L^2(S^1_{k_0})$ having $\ker T = \{0\}$, full circle-space unitary equivalence, and infinitely many strictly positive eigenvalues $a_1 \ge a_2 \ge \dots > 0$ even without spatial symmetry, while for sufficiently small $v > 0$ all upper-gap bound states obey $|v a_j \ln(1/(D - E_j(v))) - 1| \le v C$ uniformly in $j \ge 1$.
- **Axisymmetric fixed-coupling double-logarithmic angular tail (Theorem 1.2):** For axisymmetric $U(r_\perp, z)$, $S$ diagonalizes into angular channels $m \in \mathbb{Z}$ with $A_m = \frac{D}{2} \int U J_m(k_0 r_\perp)^2 r_\perp\,dr_\perp\,dz > 0$. At fixed $v \in (0, (D - E_{\mathrm{th}})/\|U\|_\infty)$, $A_m \ln(1/\varepsilon_m(v)) \to 1/v$ as $|m| \to \infty$, and compact radial support yields $\ln\ln(1/\varepsilon_m(v)) = 2m\ln m + O(m)$.
- **Certified global annular shell channel switching (Theorem 1.3):** For $U_{\mathrm{shell}}(r_\perp, z) = r_\perp^2 e^{-r_\perp^2 - z^2}$ with $D = 1$ and $k_0 = 3/2$ ($x = 9/8$), differentiating Weber's exponential Bessel integral gives $A_1 - A_0 = \frac{\sqrt{\pi}}{16} e^{-9/8}(5 I_0(9/8) - 9 I_1(9/8)) > 0$ and $\sup_{m\ge 2} A_m < A_1$ via the rational envelope $2403/4096 < 7/8$, certifying that the deepest bound-state pair below $+D$ switches globally from $m = 0$ to the degenerate pair $m = \pm 1$ for all sufficiently small $v > 0$.

## Contents

- `nodal-line-3d-circle-law-shell-switching.pdf` and `paper.md`: the research paper.
- `intro/`: a plain-language companion introduction (`intro.md`, `intro.pdf`) and figure (`intro/figures/make_figures.py`).
- `figures/`: the manuscript figures (`figures/fig1_circle_gram_and_tail.pdf`, `figures/fig2_shell_channel_switching.pdf`) and `figures/make_figures.py`.
- `lean/`: standalone Lean 4 formalization (`lean/NodalLine.lean`, `lean/NodalLine/OrderedField.lean`, `lean/NodalLine/BesselShellSwitch.lean`, `lean/NodalLine/UniformRankRayleigh.lean`, `lean/AxiomsCheck.lean`, and `lean/Challenge.lean`).
- `code/`: exact rational certificate (`code/certify_exact.py`) and pure-Python numerical verification suite (`code/verify_nodal_line.py`, `code/run_all.py`) using `numpy` and `mpmath`.
- `results/`: verification logs (`results/certify_exact.txt`, `results/verify_nodal_line.txt`, `results/boundary_scan.txt`, `results/lean_verify.txt`) and `results/SHA256SUMS`.
- `PROVENANCE.md`: timeline, authorship, and verification record.

Archive URL: https://github.com/mik-tf/nodal-line-3d-circle-law-shell-switching

## Verification

On Linux with Python 3 (`numpy` and `mpmath`):

```bash
python3 -B code/certify_exact.py
OMP_NUM_THREADS=1 python3 -B code/run_all.py
```

For the Lean 4 formalization (Lean 4.36.0):

```bash
(cd lean && lake build && lake env lean AxiomsCheck.lean && lake env leanchecker NodalLine)
```

## Licenses

The manuscripts and figures are under CC BY 4.0 (`LICENSE-paper.md`). The code and Lean 4 formalization are under the MIT license (`LICENSE`).
