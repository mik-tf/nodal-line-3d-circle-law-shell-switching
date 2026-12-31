---
title: "Bound States Around a Circle: Axisymmetric Tails and Annular Shell Switching in a 3D Massive Nodal-Line Semimetal"
author: "Michaël Perreault"
description: "A plain-English companion to the uniform circle Birman-Schwinger law, axisymmetric double-logarithmic angular tail, and certified global annular shell channel switching in a three-dimensional massive nodal-line semimetal."
date: "2026-12-31"
format: "article"
toc: false
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "Bound states around a nodal circle"
header-includes:
  - |
    ```{=latex}
    \usepackage{float}\floatplacement{figure}{H}
    ```
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** In ordinary three-dimensional quantum mechanics, a sufficiently shallow attractive potential well fails to trap a bound state because kinetic energy spreads the wave function in all three directions. When the minimum energy of a material sits not at a single point in momentum space, however, but along an entire circle, low-energy excitations disperse quadratically along the two directions transverse to the ring (radial shift and axial momentum), matching the logarithmic binding threshold of a two-dimensional quadratic minimum and allowing arbitrarily weak localized attraction to bind infinitely many states. At weak coupling, replacing a central Gaussian well by an annular potential shell at nodal radius $k_0 = 3/2$ and mass gap $D = 1$ shifts which angular wave wraps around the ring most tightly, switching the deepest bound-state channel below $+D$ globally from zero angular momentum to the degenerate pair $m = \pm 1$. It accompanies the research paper *Uniform circle Birman-Schwinger law, compact-support axisymmetric double-logarithmic tail, and annular shell switching in a 3D massive nodal-line semimetal*.

**Keywords.** nodal-line semimetal, Birman-Schwinger operator, weak-coupling bound states, Bessel channel switching, Lean 4.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822353](https://doi.org/10.5281/zenodo.25822353). Preprint. CC BY 4.0.*

# From point edges to nodal rings {#sec.intro}

In a conventional gapped semiconductor or massive Dirac material, the lowest-energy states sit at isolated points in momentum space. A weak attractive impurity must overcome three-dimensional dispersion, so bound states appear only once the coupling exceeds a finite threshold. Topological nodal-line semimetals [BHB11; FWDF16; MUG15] replace that isolated point by a full circle of band touchings of radius $k_0 > 0$. Opening a Dirac mass gap $D > 0$ turns that ring into a continuous circular trough of minimum energy $+D$ in three-dimensional momentum space.

When an attractive potential $-v U(x,y,z)$ with strength $v > 0$ is introduced, the lower half-gap $(-D, 0]$ remains completely free of bound states at weak coupling $v\|U\|_\infty < D$. Near the upper gap edge $+D$, by contrast, radial momentum shifts away from the circle and out-of-plane momentum contribute quadratically inside the energy denominator, creating an effective two-dimensional logarithmic singularity $\ln(1/(D - E))$ governed by an operator living on the momentum circle $S^1_{k_0}$.

# Why every weak well traps infinitely many states {#sec.circle}

Because the momentum-space minimum spans a full circle rather than a single point, the leading Birman-Schwinger term is not rank one; it is a trace-class circle operator $S = \frac{D}{4\pi} T T^*$ acting on $L^2(\mathbb{R}^3; \mathbb{C}^2)$ via the weighted Fourier map $(Tc)(x) := \sqrt{U(x)}\int_0^{2\pi} c(\theta) e^{i k_0 \omega_\theta \cdot x_\perp} (1, 0)^T\,\frac{d\theta}{2\pi}$ ($\omega_\theta = (\cos\theta,\sin\theta)$), whose restriction to $\ker(S)^\perp$ is unitarily equivalent to the circle Gram operator $\widetilde{S} = \frac{D}{4\pi} T^* T$ on $L^2(S^1_{k_0})$ sampling the Fourier transform of $U$ along chords of the circle. Even when $U$ breaks every rotational and mirror symmetry, analytic continuation of the circle Fourier integral forces $\ker T = \{0\}$ on $L^2(S^1_{k_0})$, guaranteeing infinitely many strictly positive eigenvalues $a_1 \ge a_2 \ge \dots > 0$. Fixing an upper-gap energy threshold $E_{\mathrm{th}} \in (\max(0, D - 1), D)$ and setting $C := \sup_{E_{\mathrm{th}} \le E < D} \|B(E)\|$ for the norm-convergent remainder $B(E)$, for every coupling $0 < v < \min(1/C, (D - E_{\mathrm{th}})/\|U\|_\infty)$ all discrete eigenvalues $E_j(v) \in (E_{\mathrm{th}}, D)$ obey the uniform logarithmic law $|v a_j \ln(1/(D - E_j(v))) - 1| \le v C$ simultaneously across every index $j \ge 1$.

When $U(r_\perp, z)$ is axisymmetric, the circle eigenvalues diagonalize into angular momentum channels $m \in \mathbb{Z}$ with explicit Bessel weights $A_m = \frac{D}{2}\int_{-\infty}^\infty \int_0^\infty U J_m(k_0 r_\perp)^2 r_\perp\,dr_\perp\,dz$. At fixed $v \in (0, (D - E_{\mathrm{th}})/\|U\|_\infty)$, compact radial support forces the angular binding energy $\varepsilon_m(v) = D - \mathcal{E}_m(v)$ to decay doubly exponentially with $m$: $\ln\ln(1/\varepsilon_m(v)) = 2m\ln m + O(m)$.

![Band dispersion near the nodal circle and radial overlap mechanism behind annular shell channel switching. Panel (a) shows the massive nodal-line spectrum $E_\pm(k_\perp) = \pm\sqrt{(k_\perp^2 - k_0^2)^2 + D^2}$ at $k_z = 0$ ($k_0 = 3/2, D = 1$): the lower half-gap between $-D$ and $0$ stays empty for $v\|U\|_\infty < D$, while schematic bound levels $E_1, E_2, \dots$ emerge just below $+D$ from the circular minimum $k_\perp = k_0$. Panel (b) plots the weighted radial overlap integrands $\frac{\sqrt{\pi}}{2} r_\perp^3 e^{-r_\perp^2} J_m(k_0 r_\perp)^2$ whose integrals equal $A_0 = 0.08208$ (blue) and $A_1 = 0.11103$ (red), certifying $A_1 > A_0$.](figures/fig1_nodal_circle_switching.pdf)

<!-- audio-description
Two-panel figure explaining the nodal-ring bound-state mechanism. Panel (a) plots the band dispersion E_pm(k_perp) at k_z = 0 for k_0 = 3/2 and D = 1: two symmetric branches approach +D and -D at the nodal circle k_perp = 3/2, gray shading marks the upper and lower essential-spectrum continua above +D and below -D, a label in (-1, 0] states that the lower half-gap stays empty for v||U||_inf < D, and horizontal lines clearly below +1 show schematic bound levels E_1, E_2. Panel (b) compares the exact weighted radial overlap integrands for U_shell = r_perp^2 exp(-r_perp^2 - z^2) including the sqrt(pi)/2 axial factor: the m = +/-1 curve (red) encloses area A_1 = 0.11103, strictly larger than the m = 0 curve (blue) area A_0 = 0.08208.
-->

Figure 1 summarizes both the spectral band picture around $k_\perp = k_0$ and the radial overlap balance that drives angular-channel switching for annular potentials.

# How an annular shell switches the dominant channel {#sec.switch}

Figure 1 illustrates why radial geometry controls the deepest bound-state channel below $+D$. For the pure Gaussian well $e^{-r_\perp^2 - z^2}$, Weber's identity gives $A_m^{\mathrm{gauss}} = \frac{D\sqrt{\pi}}{4} e^{-x} I_m(x)$ ($x = k_0^2/2$), and the integral $I_0(x) - I_m(x) = \frac{1}{\pi}\int_0^\pi e^{x\cos\theta}(1 - \cos(m\theta))\,d\theta > 0$ keeps the $m = 0$ mode strictly dominant for every $k_0 > 0$. Multiplying by $r_\perp^2$ to form the annular shell $U_{\mathrm{shell}}(r_\perp, z) = r_\perp^2 e^{-r_\perp^2 - z^2}$ at $k_0 = 3/2, D = 1$ pushes potential weight out toward the first peak of $J_1(k_0 r_\perp)^2$, reducing $A_1 - A_0$ to a positive multiple of $5 I_0(9/8) - 9 I_1(9/8) \approx 0.8049 > 0$ while a termwise series bound keeps $\sup_{m \ge 2} A_m < A_1$. For all sufficiently small couplings $v > 0$, this certifies global channel switching to the degenerate $m = \pm 1$ pair.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Leonid Zelenko, whose Morse-Bott gap-edge analysis in *Virtual bound levels in a gap of the essential spectrum of the Schroedinger operator with a weakly perturbed periodic potential* [Zel15], together with the nodal-line model of A. A. Burkov, M. D. Hook, and L. Balents in *Topological nodal semimetals* [BHB11], led us to the weak-coupling circle law on which the paper is built.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic), Gemini (Google), ChatGPT (OpenAI), Grok (xAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

The full argument, including every theorem, Birman-Schwinger estimate, Lean 4 formalization boundary, and reproducibility script, is given in the accompanying research paper *Uniform circle Birman-Schwinger law, compact-support axisymmetric double-logarithmic tail, and annular shell switching in a 3D massive nodal-line semimetal*.

# References {#sec.refs .unnumbered}

**[BHB11]** A. A. Burkov, M. D. Hook, and L. Balents, *Topological nodal semimetals*, Phys. Rev. B **84** (2011), 235126, doi:10.1103/PhysRevB.84.235126, arXiv:1110.1089.

**[FWDF16]** C. Fang, H. Weng, X. Dai, and Z. Fang, *Topological nodal line semimetals*, Chin. Phys. B **25** (2016), 117106, doi:10.1088/1674-1056/25/11/117106, arXiv:1609.05414.

**[MUG15]** K. Mullen, B. Uchoa, and D. T. Glatzhofer, *Line of Dirac nodes in hyperhoneycomb lattices*, Phys. Rev. Lett. **115** (2015), 026403, doi:10.1103/PhysRevLett.115.026403, arXiv:1408.5522.

**[Zel15]** L. Zelenko, *Virtual bound levels in a gap of the essential spectrum of the Schroedinger operator with a weakly perturbed periodic potential*, arXiv:1505.07381 (2015).
