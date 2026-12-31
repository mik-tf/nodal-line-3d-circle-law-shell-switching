---
title: "Uniform circle Birman-Schwinger law, compact-support axisymmetric double-logarithmic tail, and annular shell switching in a 3D massive nodal-line semimetal"
author: "Michaël Perreault"
description: "Birman-Schwinger asymptotics for a 3D massive nodal-line semimetal with bounded second-moment attractive well: lower-gap exclusion, full circle-space unitary equivalence, uniform all-index logarithmic law, axisymmetric double-logarithmic angular tail, and certified global annular shell switching."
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
header_title: "Nodal-line circle Birman-Schwinger law and shell switching"
header-includes:
  - |
    ```{=latex}
    \usepackage{float}\floatplacement{figure}{H}
    \usepackage{needspace}
    \numberwithin{theorem}{section}\numberwithin{lemma}{section}
    \makeatletter\AtBeginDocument{\let\c@corollary\c@theorem\let\thecorollary\thetheorem}\makeatother
    ```
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** We study discrete bound states in the spectral gap $(-D, D)$ of the three-dimensional massive nodal-line semimetal Hamiltonian $H(v) = (-\Delta_\perp - k_0^2)\sigma_x - i\partial_z\sigma_y + D\sigma_z - v U(x,y,z) I_2$ ($k_0, D > 0$) perturbed by a bounded, nonzero, nonnegative potential $U$ satisfying $\int_{\mathbb{R}^3}(1 + |x|^2)U(x)\,dx < \infty$. First, for $v\|U\|_\infty < D$, $(-D, 0]$ contains no spectrum, while on $(0, D)$ the Birman-Schwinger operator splits as $K(E) = \ln(1/\varepsilon)\,S + B(E)$ ($\varepsilon = D - E$) with $B(E) \to B_*$ in norm. The trace-class circle operator $S$ is unitarily equivalent on $\ker(S)^\perp$ to an injective circle Gram operator $\widetilde{S}$ on $L^2(S^1_{k_0})$ (giving infinitely many eigenvalues $a_1 \ge a_2 \ge \dots > 0$ even without spatial symmetry), and above any threshold $E_{\mathrm{th}} \in (\max(0, D - 1), D)$, setting $C := \sup_{E_{\mathrm{th}}\le E < D}\|B(E)\|$, small $v > 0$ forces all $E_j(v) \in (E_{\mathrm{th}}, D)$ to obey $|v a_j \ln(1/(D - E_j(v))) - 1| \le v C$ simultaneously. Second, for axisymmetric $U$, the ordered eigenvalues $a_j$ form the decreasing rearrangement (counted with multiplicity) of the angular-sector weights $A_m = \frac{D}{2}\int U J_m(k_0 r_\perp)^2 r_\perp\,dr_\perp\,dz$ ($m \in \mathbb{Z}$), fixed $v \in (0, (D - E_{\mathrm{th}})/\|U\|_\infty)$ gives $A_m \ln(1/\varepsilon_m) \to 1/v$ as $|m| \to \infty$, and compact radial support yields $\ln\ln(1/\varepsilon_m) = 2m\ln m + O(m)$. Third, for $U_{\mathrm{shell}}(r_\perp, z) = r_\perp^2 e^{-r_\perp^2 - z^2}$ at $k_0 = 3/2, D = 1$, $A_1 - A_0 = \frac{\sqrt{\pi}}{16}e^{-9/8}(5 I_0(9/8) - 9 I_1(9/8)) > 0$ and $\sup_{m\ge 2} A_m < A_1$, certifying global weak-coupling switching to $m = \pm 1$. Core finite-rank and Bessel partial-sum bounds are formalized in Lean 4 and corroborated numerically in Python.

**Keywords.** nodal-line semimetal, Birman-Schwinger operator, Morse-Bott degeneracy, weak-coupling bound states, Bessel channel switching, Lean 4.

**MSC 2020.** 81Q10, 35P15, 47A75, 47B06.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822353](https://doi.org/10.5281/zenodo.25822353). Preprint. CC BY 4.0.*

# Introduction {#sec.intro}

Three-dimensional topological nodal-line semimetals host band touchings along one-dimensional closed loops in momentum space rather than isolated points [BHB11; FWDF16; MUG15; LB17]. When a mass gap parameter $D > 0$ opens along a circular nodal ring of radius $k_0 > 0$ in the $(k_x, k_y)$ plane, the continuum low-energy two-band Dirac Hamiltonian on $L^2(\mathbb{R}^3; \mathbb{C}^2)$ with attractive scalar potential $-v U(x,y,z) I_2$ takes the form
$$H(v) := H_0 - v U(x,y,z) I_2, \qquad H_0 := (-\Delta_\perp - k_0^2)\sigma_x - i\partial_z\sigma_y + D\sigma_z,$$
where $\Delta_\perp = \partial_x^2 + \partial_y^2$, $v > 0$ is the coupling strength, and $\sigma_x, \sigma_y, \sigma_z$ denote the standard Pauli matrices. Defining the Fourier transform $\widehat{\psi}(k) := \int_{\mathbb{R}^3} e^{-ik\cdot x}\psi(x)\,dx$ (with inverse $\psi(x) = (2\pi)^{-3}\int_{\mathbb{R}^3} e^{ik\cdot x}\widehat{\psi}(k)\,dk$), the free symbol $\widehat{H}_0(k) = (k_\perp^2 - k_0^2)\sigma_x + k_z\sigma_y + D\sigma_z$ ($k_\perp^2 = k_x^2 + k_y^2$) satisfies $\widehat{H}_0(k)^2 = ((k_\perp^2 - k_0^2)^2 + k_z^2 + D^2)I_2$, so $\sigma_{\mathrm{ess}}(H_0) = (-\infty, -D] \cup [D, \infty)$ and the upper gap edge $+D$ is attained along the codimension-two circle $\mathcal{C}_{k_0} := \{(k_x, k_y, k_z) \in \mathbb{R}^3 : k_\perp = k_0,\; k_z = 0\}$.

In scalar Schrödinger theory, Simon [Sim76] established logarithmic weak-coupling binding in two dimensions, while Frank, Hainzl, Naboko, and Seiringer [FHNS07] and Hainzl and Seiringer [HS08] analyzed codimension-one Fermi-surface weak coupling in BCS theory. Close scalar precedents on degenerate band edges appear in Zelenko [Zel15, Proposition 5.8(ii), Eq. (5.12), Proposition 5.14(ii), Eq. (5.32), Lemma 5.15, Theorem 4.2], who extracts a logarithmic leading operator with bounded remainder on degenerate periodic gaps using a coupling threshold depending on the finite number $n$ of tracked eigenvalues; Cuenin and Merz [CM21, Theorem 1.1, Eq. (1.2), Section 3], who establish Birman-Schwinger restriction-operator asymptotics for degenerate scalar kinetic energies; and Hoang, Hundertmark, Richter, and Vugalter [HHRV23, Corollary 2.6], who prove infinite bound-state birth for degenerate positive-codimension scalar manifolds. In the condensed-matter literature, Zhou, Chen, Gao, and Wang [ZCGW19, Eqs. (7)-(8)] studied point-impurity Green-function resonances in nodal-line semimetals without continuum Birman-Schwinger asymptotics. A literature check on 30 December 2026 across arXiv, Crossref, Zenodo, GitHub, Hexagon (OpenAlex returned HTTP 429 rate-limit errors), and the static Lean Zulip archive through 25 October 2026 found no prior work proving this combined suite for the two-component matrix operator $H(v)$: lower-gap $(-D, 0]$ exclusion, full circle-space unitary equivalence ($\ker T = \{0\}$) without symmetry, a uniform all-index ($j \ge 1$) finite-$v$ logarithmic bound, compact-support axisymmetric double-logarithmic angular tail asymptotics, and certified global annular shell switching to $m = \pm 1$.

Throughout this paper we impose the following standing hypotheses on the potential $U$:
$$0 \ne U \ge 0, \qquad U \in L^\infty(\mathbb{R}^3), \qquad \int_{\mathbb{R}^3} (1 + |x|^2) U(x)\,dx < \infty,$$
where $|x|^2 = x^2 + y^2 + z^2$. By the Kato-Rellich theorem, $H(v)$ is self-adjoint on the maximal domain $\mathcal{D}(H_0) = \{\psi \in L^2(\mathbb{R}^3; \mathbb{C}^2) : (1 + k_\perp^2 + |k_z|)\widehat{\psi} \in L^2(\mathbb{R}^3; \mathbb{C}^2)\}$. Writing $W(x) := \sqrt{U(x)}$ and $P_+ := \frac{1}{2}(I_2 + \sigma_z)$, we prove three main theorems.

```{=latex}
\begin{theorem}[Lower-gap exclusion, infinite-rank circle Gram operator, and uniform all-$j$ bound]\label{thm.uniform}
Let $k_0 > 0$, $D > 0$, and let $U$ satisfy the standing hypotheses above.
\begin{enumerate}[label=(\arabic*)]
\item For every $v > 0$, $\sigma_{\mathrm{ess}}(H(v)) = (-\infty, -D] \cup [D, \infty)$. Moreover, whenever $v \|U\|_\infty < D$, the lower half-gap $(-D, 0]$ is empty: $\sigma(H(v)) \cap (-D, 0] = \emptyset$.
\item For $E \in (0, D)$ with $\varepsilon := D - E$, the Birman-Schwinger operator $K(E) := W(H_0 - E)^{-1} W$ decomposes on $L^2(\mathbb{R}^3; \mathbb{C}^2)$ as
\[K(E) = \ln\!\left(\frac{1}{\varepsilon}\right) S + B(E), \qquad S := \frac{D}{4\pi} \int_0^{2\pi} |f_\theta\rangle\langle f_\theta|\,\frac{d\theta}{2\pi},\]
where $f_\theta(x) := W(x) e^{i k_0 \omega_\theta \cdot x_\perp} (1, 0)^T$, $\omega_\theta = (\cos\theta, \sin\theta)$, $x_\perp = (x, y)$, and $B(E)$ is compact and converges in operator norm as $E \to D^-$ to a compact self-adjoint operator $B_*$.
\item Defining $(Tc)(x) := \int_0^{2\pi} c(\theta) f_\theta(x)\,\frac{d\theta}{2\pi}$, we have $\ker T = \{0\}$. Consequently, the positive trace-class circle operator $S = \frac{D}{4\pi} T T^*$ on $L^2(\mathbb{R}^3; \mathbb{C}^2)$ is unitarily equivalent on $\ker(S)^\perp$ to the trace-class circle Gram operator $\widetilde{S} := \frac{D}{4\pi} T^* T$ on all of $L^2(S^1, d\theta/(2\pi))$ with kernel $\frac{D}{4\pi}\widetilde{U}(k_0(\omega_\theta - \omega_\phi), 0)$ ($\widetilde{U}(q) := \int_{\mathbb{R}^3} e^{-iq\cdot x} U(x)\,dx$) and possesses infinitely many strictly positive eigenvalues $a_1 \ge a_2 \ge \dots > 0$ (counted with multiplicity), regardless of whether $U$ has any spatial symmetry.
\item Fix any threshold $E_{\mathrm{th}} \in (\max(0, D - 1), D)$ and set $C := \sup_{E_{\mathrm{th}} \le E < D} \|B(E)\|$. For every coupling $0 < v < \min\bigl(1/C,\; (D - E_{\mathrm{th}})/\|U\|_\infty\bigr)$, $H(v)$ has infinitely many discrete eigenvalues $E_1(v) \le E_2(v) \le \dots < D$ in $(E_{\mathrm{th}}, D)$ accumulating at $+D$, and they obey simultaneously for every $j \ge 1$ the uniform estimate
\[\bigl|v a_j \ln(1 / (D - E_j(v))) - 1\bigr| \le v C.\]
\end{enumerate}
\end{theorem}
```

<!-- statement
id: thm-uniform
label: PROVED
-->

Notice that Theorem 1.1 requires no rotational symmetry of $U$. When $U(r_\perp, z)$ is axisymmetric around the $z$-axis ($r_\perp = \sqrt{x^2 + y^2}$), $H(v)$ commutes with the azimuthal Fourier projections $P_m$ onto angular momentum $m \in \mathbb{Z}$, diagonalizing $S$ explicitly and yielding sharp fixed-coupling angular asymptotics. We write $\mathcal{E}_m(v) = D - \varepsilon_m(v)$ for the bound-state eigenvalue in sector $\mathcal{H}_m$ and $L_m := \ln(1/\varepsilon_m(v))$ for its logarithmic binding depth.

```{=latex}
\begin{theorem}[Axisymmetric fixed-coupling double-logarithmic angular tail]\label{thm.tail}
Assume the standing hypotheses and suppose in addition that $U = U(r_\perp, z)$ is axisymmetric.
\begin{enumerate}[label=(\arabic*)]
\item In each angular sector $m \in \mathbb{Z}$, the restriction of $S$ is rank one with eigenvalue
\[A_m := \frac{D}{2} \int_{-\infty}^\infty \int_0^\infty U(r_\perp, z)\,J_m(k_0 r_\perp)^2\,r_\perp\,dr_\perp\,dz > 0,\]
where $J_m$ is the Bessel function of the first kind of order $m$, and $A_{-m} = A_m$.
\item Fix $E_{\mathrm{th}} \in (\max(0, D - 1), D)$ and set $C_m := \sup_{E_{\mathrm{th}} \le E < D} \|P_m B(E) P_m\|$. Then $\lim_{|m|\to\infty} C_m = 0$. Consequently, for every fixed $v \in (0, (D - E_{\mathrm{th}})/\|U\|_\infty)$ and all sufficiently large $|m|$, the sector $\mathcal{H}_m$ has a unique bound state $\mathcal{E}_m(v) = D - \varepsilon_m(v) \in (E_{\mathrm{th}}, D)$ satisfying
\[|v A_m \ln(1/\varepsilon_m(v)) - 1| \le v C_m \to 0 \qquad \text{as } |m| \to \infty,\]
and hence $A_m \ln(1/\varepsilon_m(v)) \to 1/v$ as $|m| \to \infty$.
\item If $U$ has bounded radial support $r_\perp \le R$ ($R > 0$) and positive integral on an annulus $\{0 < r_1 \le r_\perp \le r_2 \le R\}$, then at every fixed $v \in (0, (D - E_{\mathrm{th}})/\|U\|_\infty)$ the angular binding energies $\varepsilon_m(v)$ exhibit the double-logarithmic tail
\[\ln\ln(1/\varepsilon_m(v)) = 2 m \ln m + O(m) \qquad \text{as } m \to +\infty.\]
\end{enumerate}
\end{theorem}
```

<!-- statement
id: thm-tail
label: PROVED
-->

For a pure Gaussian $U_{\mathrm{gauss}}(r_\perp, z) = e^{-r_\perp^2 - z^2}$, Weber's second exponential integral yields $A_m^{\mathrm{gauss}} = \frac{D\sqrt{\pi}}{4} e^{-x} I_m(x)$ ($x = k_0^2/2$). Since $I_0(x) - I_m(x) = \frac{1}{\pi}\int_0^\pi e^{x\cos\theta}(1 - \cos(m\theta))\,d\theta > 0$ for every $x > 0$ and $m \ge 1$ [Wat44], $m = 0$ strictly maximizes $A_m^{\mathrm{gauss}}$ across all sectors for all $k_0 > 0$. An annular shell potential concentrated away from the origin reverses this ordering globally across all angular sectors.

```{=latex}
\begin{theorem}[Certified global annular shell channel switching]\label{thm.switch}
Consider the annular shell potential $U_{\mathrm{shell}}(r_\perp, z) = r_\perp^2 e^{-r_\perp^2 - z^2}$ with $D = 1$ and $k_0 = 3/2$ ($x = k_0^2/2 = 9/8$).
\begin{enumerate}[label=(\arabic*)]
\item Differentiating Weber's exponential Bessel identity at $\beta = 1$ yields for every $m \ge 0$ the closed-form circle rate
\[A_m = \frac{\sqrt{\pi}}{4} e^{-x} \bigl[(1 - x + m) I_m(x) + x I_{m+1}(x)\bigr],\]
where $I_m$ is the modified Bessel function of the first kind. At $x = 9/8$, one evaluates $A_0 \approx 0.08207879$, $A_1 \approx 0.11102624$, and $A_2 \approx 0.05254778$.
\item The $m = \pm 1$ rate strictly exceeds every other angular channel simultaneously: $A_1 - A_0 = \frac{\sqrt{\pi}}{16} e^{-9/8}\bigl(5 I_0(9/8) - 9 I_1(9/8)\bigr) > 0$ (since $5 I_0(9/8) - 9 I_1(9/8) \approx 0.80489012 > 1/2 > 0$), and $A_* := \sup_{|m|\ne 1} A_m < A_1$. Consequently, for every threshold $E_{\mathrm{th}} \in (0, 1)$, setting $C := \sup_{E_{\mathrm{th}}\le E < 1}\|B(E)\|$, and all couplings $0 < v < \min\bigl((A_1 - A_*)/(C(A_1 + A_*)),\; (1 - E_{\mathrm{th}})/\|U_{\mathrm{shell}}\|_\infty,\; 1/C\bigr)$, the degenerate sector pair $m = \pm 1$ satisfies $\mathcal{E}_1(v) = \mathcal{E}_{-1}(v) < \mathcal{E}_m(v)$ (equivalently $\varepsilon_1(v) > \varepsilon_m(v)$) for every $|m| \ne 1$, switching the deepest bound-state channel below $+D$ globally from $m = 0$ to $m = \pm 1$.
\end{enumerate}
\end{theorem}
```

<!-- statement
id: thm-switch
label: PROVED
certificate: [results/certify_exact.txt]
-->

# Birman-Schwinger reduction and lower-gap exclusion {#sec.bs}

We first establish compactness of the Birman-Schwinger operator, invariance of the essential spectrum, and exclusion of eigenvalues from the lower half-gap $(-D, 0]$ at weak coupling.

```{=latex}
\begin{lemma}[Compactness, essential spectrum, and lower-gap exclusion]\label{lem.bs}
Under the standing hypotheses on $U$, let $W := \sqrt{U} \in L^2(\mathbb{R}^3) \cap L^\infty(\mathbb{R}^3)$. For every $E \in (-D, D)$, the operator $W(H_0 - E)^{-1}$ is compact on $L^2(\mathbb{R}^3; \mathbb{C}^2)$, $K(E) := W(H_0 - E)^{-1} W$ is compact and self-adjoint, $\sigma_{\mathrm{ess}}(H(v)) = (-\infty, -D] \cup [D, \infty)$ for all $v > 0$, and $E \in (-D, D)$ is an eigenvalue of $H(v)$ of multiplicity $d$ if and only if $1/v$ is an eigenvalue of $K(E)$ of multiplicity $d$. Moreover,
\begin{enumerate}[label=(\arabic*)]
\item For $-D < E_1 < E_2 < D$, $K(E_2) - K(E_1) \ge 0$ in quadratic form, and for any $\phi$ with $W\phi \ne 0$, $\frac{d}{dE}\langle \phi, K(E)\phi\rangle = \|(H_0 - E)^{-1} W\phi\|^2 > 0$.
\item For every $E \in (-D, 0]$ and every $\phi \in L^2(\mathbb{R}^3; \mathbb{C}^2)$, $\langle \phi, K(E)\phi\rangle \le \frac{\|U\|_\infty}{D}\|\phi\|^2$. Hence $\sigma(H(v)) \cap (-D, 0] = \emptyset$ whenever $v\|U\|_\infty < D$. More generally, for any $E_{\mathrm{th}} \in (0, D)$, $\sigma(H(v)) \cap (-D, E_{\mathrm{th}}] = \emptyset$ whenever $v\|U\|_\infty < D - E_{\mathrm{th}}$.
\end{enumerate}
\end{lemma}
```

<!-- statement
id: lem-bs
label: PROVED
-->

```{=latex}
\begin{proof}
In momentum space, the free resolvent multiplier is
\[(\widehat{H}_0(k) - E I_2)^{-1} = \frac{(k_\perp^2 - k_0^2)\sigma_x + k_z\sigma_y + D\sigma_z + E I_2}{(k_\perp^2 - k_0^2)^2 + k_z^2 + D^2 - E^2}.\]
For $R > 2 k_0$, split the multiplier into $|k| \le R$ and $|k| > R$. Because $W \in L^2(\mathbb{R}^3)$ and $\mathbf{1}_{|k|\le R}(\widehat{H}_0(k) - E)^{-1} \in L^2(\mathbb{R}^3; M_2(\mathbb{C}))$, the low-momentum piece is Hilbert-Schmidt. For $|k| > R$, either $|k_z| \ge R/\sqrt{2}$ or $k_\perp^2 \ge R^2/2$ (so $k_\perp^2 - k_0^2 \ge R^2/4$), giving $\sup_{|k|>R}\|(\widehat{H}_0(k)-E)^{-1}\| \le C_E/R \to 0$ as $R \to \infty$. Since $W \in L^\infty$, $W(H_0 - E)^{-1}$ is a norm limit of Hilbert-Schmidt operators and therefore compact. The resolvent identity $(H(v) - z)^{-1} - (H_0 - z)^{-1} = v (H(v) - z)^{-1} W \cdot W (H_0 - z)^{-1}$ at non-real $z$ is compact, so Weyl's theorem yields $\sigma_{\mathrm{ess}}(H(v)) = \sigma_{\mathrm{ess}}(H_0) = (-\infty, -D] \cup [D, \infty)$. The Birman-Schwinger correspondence follows because $W$ maps $\ker(H(v) - E)$ bijectively onto $\ker(K(E) - 1/v)$ via $\psi \mapsto W\psi$ with inverse $\phi \mapsto v(H_0 - E)^{-1}W\phi$.

For (1), if $-D < E_1 < E_2 < D$ and $\lambda \in (-\infty, -D] \cup [D, \infty)$, then $\lambda - E_1$ and $\lambda - E_2$ have the same sign, so $(\lambda - E_2)^{-1} - (\lambda - E_1)^{-1} = (E_2 - E_1)/[(\lambda - E_2)(\lambda - E_1)] > 0$. Functional calculus gives $K(E_2) - K(E_1) \ge 0$, and differentiating $K(E)$ yields $\frac{d}{dE}\langle \phi, K(E)\phi\rangle = \|(H_0 - E)^{-1} W\phi\|^2 > 0$ whenever $W\phi \ne 0$.

For (2), let $\lambda(k) := \sqrt{(k_\perp^2 - k_0^2)^2 + k_z^2 + D^2} \ge D$ and let $P_\pm(k)$ denote the spectral projections of $\widehat{H}_0(k)$ onto $\pm\lambda(k)$. For $E \in (-D, E_{\mathrm{th}}]$ with $E_{\mathrm{th}} \in [0, D)$, we have $\lambda(k) - E \ge D - E_{\mathrm{th}} > 0$ and $\lambda(k) + E > 0$, so by Plancherel's theorem
\[\begin{aligned}
\langle \phi, K(E)\phi\rangle &= \frac{1}{(2\pi)^3}\int_{\mathbb{R}^3} \left(\frac{\|P_+(k)\widehat{W\phi}(k)\|^2}{\lambda(k) - E} - \frac{\|P_-(k)\widehat{W\phi}(k)\|^2}{\lambda(k) + E}\right) dk \\
&\le \frac{\|W\phi\|^2}{D - E_{\mathrm{th}}} \le \frac{\|U\|_\infty}{D - E_{\mathrm{th}}}\|\phi\|^2.
\end{aligned}\]
Taking $E_{\mathrm{th}} = 0$ excludes $(-D, 0]$ for $v\|U\|_\infty < D$, and general $E_{\mathrm{th}} \in (0, D)$ excludes $(-D, E_{\mathrm{th}}]$ for $v\|U\|_\infty < D - E_{\mathrm{th}}$.
\end{proof}
```

# Infrared circle extraction and infinite rank {#sec.circle}

We now isolate the logarithmic singularity of $K(E)$ as $E \to D^-$ by changing to coordinates adapted to the nodal circle $\mathcal{C}_{k_0}$. Set $u := k_\perp^2 - k_0^2 \in (-k_0^2, \infty)$ and $w := k_z \in \mathbb{R}$, so $k_\perp\,dk_\perp\,dk_z\,d\theta = \frac{1}{2}\,du\,dw\,d\theta$. Choose a fixed cutoff $\delta \in (0, k_0^2)$ and define the annular torus $\Omega_\delta := \{(k_\perp\omega_\theta, k_z) : u^2 + w^2 < \delta^2\}$. On $\Omega_\delta$, writing $s := D^2 - E^2 = (2D - \varepsilon)\varepsilon$ with $\varepsilon := D - E > 0$, the free resolvent becomes
$$(\widehat{H}_0(k) - E I_2)^{-1} = \frac{2D P_+ - \varepsilon I_2 + u \sigma_x + w \sigma_y}{u^2 + w^2 + s}.$$

```{=latex}
\begin{lemma}[Infrared norm decomposition and trace-class circle operator]\label{lem.decomp}
Under the standing hypotheses, write $K(E) = \ln(1/\varepsilon)\,S + B(E)$ for $E \in (0, D)$, where $S := \frac{D}{4\pi}\int_0^{2\pi} |f_\theta\rangle\langle f_\theta|\,\frac{d\theta}{2\pi}$ and $f_\theta(x) = W(x) e^{ik_0 \omega_\theta \cdot x_\perp} (1, 0)^T$. Define $T : L^2(S^1, d\theta/(2\pi)) \to L^2(\mathbb{R}^3; \mathbb{C}^2)$ by $(Tc)(x) := \int_0^{2\pi} c(\theta) f_\theta(x)\,\frac{d\theta}{2\pi}$. Then:
\begin{enumerate}[label=(\arabic*)]
\item $S = \frac{D}{4\pi} T T^* \ge 0$ is trace class with $\operatorname{Tr}(S) = \frac{D}{4\pi}\int_{\mathbb{R}^3} U(x)\,dx$, and $\frac{D}{4\pi} T^* T$ has integral kernel $\frac{D}{4\pi}\widetilde{U}(k_0(\omega_\theta - \omega_\phi), 0)$ on $L^2(S^1, d\theta/(2\pi))$.
\item $B(E)$ is compact and self-adjoint for every $E \in (0, D)$ and converges in operator norm as $E \to D^-$ to a compact self-adjoint operator $B_*$, with $\|B(E) - B_*\| = O(\sqrt{\varepsilon})$.
\end{enumerate}
\end{lemma}
```

<!-- statement
id: lem-decomp
label: PROVED
-->

```{=latex}
\begin{proof}
Because $\|f_\theta\|_{L^2}^2 = \int U\,dx$ is finite and $\theta \mapsto |f_\theta\rangle\langle f_\theta|$ is continuous in trace norm, $S \ge 0$ is trace class with trace $\frac{D}{4\pi}\int U\,dx$. By Fubini's theorem, $S = \frac{D}{4\pi} T T^*$ and $T^* T$ has integral kernel $\langle f_\theta, f_\phi\rangle = \widetilde{U}(k_0(\omega_\theta - \omega_\phi), 0)$ on $L^2(S^1, d\theta/(2\pi))$.

For (2), fix $\delta \in (0, k_0^2)$ and split $K(E)$ across $\Omega_\delta$ and $\Omega_\delta^c$. On $\Omega_\delta^c$, $u^2 + w^2 \ge \delta^2$, so $\lambda(k) \ge \sqrt{D^2 + \delta^2}$; setting $g_\delta := \sqrt{D^2 + \delta^2} - D > 0$, we have $\lambda(k) - E \ge \lambda(k) - D \ge g_\delta$ for every $E \in (0, D)$, giving $\|(\widehat{H}_0(k) - E)^{-1}\| \le g_\delta^{-1}$ and $\|(\widehat{H}_0(k)-E)^{-1} - (\widehat{H}_0(k)-D)^{-1}\| \le \varepsilon g_\delta^{-2}$ uniformly on $\Omega_\delta^c$. Thus the $\Omega_\delta^c$ contribution converges in operator norm at rate $O(\varepsilon)$. On $\Omega_\delta$, integrate in polar coordinates $(u, w) = (\rho\cos\alpha, \rho\sin\alpha)$ ($0 \le \rho < \delta$, $\alpha \in [0, 2\pi)$) with Jacobian $\frac{1}{2}\rho\,d\rho\,d\alpha\,d\theta$:
\[\frac{2D}{2(2\pi)^3} \int_{\Omega_\delta} \frac{du\,dw\,d\theta}{u^2 + w^2 + s} = \frac{D}{(2\pi)^3} \int_0^{2\pi} d\theta \int_0^{2\pi} d\alpha \int_0^\delta \frac{\rho\,d\rho}{\rho^2 + s} = \frac{D}{4\pi} \ln\!\left(\frac{\delta^2 + s}{s}\right) \int_0^{2\pi} \frac{d\theta}{2\pi}.\]
Since $\ln\bigl((\delta^2 + s)/s\bigr) = \ln(1/\varepsilon) + \ln\bigl((\delta^2 + s)/(2D - \varepsilon)\bigr)$, subtracting $\ln(1/\varepsilon) S$ leaves $\ln\bigl((\delta^2 + s)/(2D - \varepsilon)\bigr) S$, which converges in trace norm to $\ln(\delta^2/(2D)) S$ at rate $O(\varepsilon)$, together with three remainder operators on $\Omega_\delta$:
\begin{itemize}
\item For the $-\varepsilon I_2/(u^2 + w^2 + s)$ term, integrating the density $\frac{1}{2(2\pi)^3}$ over $\Omega_\delta$ gives $\frac{2\pi \cdot 2\pi}{2(2\pi)^3} \varepsilon \int_0^\delta \frac{\rho\,d\rho}{\rho^2 + s} = \frac{\varepsilon}{8\pi}\ln\bigl(\frac{\delta^2 + s}{s}\bigr) = O(\varepsilon \ln(1/\varepsilon))$, so its Hilbert-Schmidt norm after sandwiching by $W$ is $O(\varepsilon\ln(1/\varepsilon))$.
\item For the kinetic term $(u\sigma_x + w\sigma_y)/(u^2 + w^2 + s)$, the difference from $(u\sigma_x + w\sigma_y)/(u^2 + w^2)$ has pointwise modulus bounded by $\frac{s}{\rho(\rho^2 + s)}$. Integrating $\frac{1}{2(2\pi)^3}$ over $\alpha, \theta$ and $\rho \in [0, \delta)$ yields $\frac{1}{4\pi}\int_0^\delta \frac{s}{\rho^2 + s}\,d\rho = \frac{\sqrt{s}}{4\pi}\arctan(\delta/\sqrt{s}) = O(\sqrt{\varepsilon})$, giving Hilbert-Schmidt convergence at rate $O(\sqrt{\varepsilon})$.
\item For the $2D P_+$ variation kernel $\Phi_s(x, y) := \frac{D}{(2\pi)^3}\int_{\Omega_\delta} \frac{e^{ik\cdot(x-y)} - e^{i k_{\mathcal{C}}\cdot(x-y)}}{u^2 + w^2 + s}\,du\,dw\,d\theta$ (combining $2D$ with the cylindrical Jacobian $1/2$) with $k_{\mathcal{C}} := (k_0\omega_\theta, 0)$, note $|\sqrt{k_0^2 + u} - k_0| = |u|/(\sqrt{k_0^2 + u} + k_0) \le |u|/k_0$, so $|k - k_{\mathcal{C}}| \le C_\delta \rho$ on $\Omega_\delta$. Thus $|e^{ik\cdot(x-y)} - e^{ik_{\mathcal{C}}\cdot(x-y)}| \le C_\delta \rho(|x| + |y|)$, and
\[|\Phi_s(x, y) - \Phi_0(x, y)| \le C'_\delta (|x| + |y|) \int_0^\delta \frac{\rho s}{\rho^2(\rho^2 + s)}\,\rho\,d\rho = O\bigl(\sqrt{\varepsilon}(|x| + |y|)\bigr).\]
Squaring and integrating against $U(x)U(y)$ yields $\|W(\Phi_s - \Phi_0)W\|_{\mathrm{HS}}^2 \le C''_\delta \varepsilon \bigl(\int U\bigr)\bigl(\int |x|^2 U\bigr) = O(\varepsilon)$, proving Hilbert-Schmidt convergence at rate $O(\sqrt{\varepsilon})$.
\end{itemize}
Because $K(E)$ and $\ln(1/\varepsilon) S$ are compact and self-adjoint, so is $B(E)$, and its norm limit $B_*$ is compact and self-adjoint, with total norm error $O(\varepsilon) + O(\varepsilon\ln(1/\varepsilon)) + O(\sqrt{\varepsilon}) = O(\sqrt{\varepsilon})$.
\end{proof}
```

Next we prove that $\ker T = \{0\}$ on the full circle space $L^2(S^1, d\theta/(2\pi))$ even when $U$ breaks every spatial symmetry, establishing both the claimed unitary equivalence on all of $L^2(S^1)$ and the infinite rank of $S$.

```{=latex}
\begin{lemma}[Injectivity of $T$, unitary equivalence, and infinite rank of $S$ without symmetry]\label{lem.infrank}
Under the standing hypotheses on $U$, $\ker T = \{0\}$ on $L^2(S^1, d\theta/(2\pi))$. Consequently, $S|_{\ker(S)^\perp}$ is unitarily equivalent to $\frac{D}{4\pi} T^* T$ on all of $L^2(S^1, d\theta/(2\pi))$, and $S$ has infinitely many strictly positive eigenvalues $a_1 \ge a_2 \ge \dots > 0$.
\end{lemma}
```

<!-- statement
id: lem-infrank
label: PROVED
-->

```{=latex}
\begin{proof}
Let $c \in \ker T \subset L^2(S^1, d\theta/(2\pi)) \subset L^1(S^1, d\theta/(2\pi))$, so $W(x) F(x_\perp) = 0$ for a.e. $x = (x_\perp, z) \in \mathbb{R}^3$, where
\[F(x_\perp) := \int_0^{2\pi} c(\theta) e^{i k_0 \omega_\theta \cdot x_\perp}\,\frac{d\theta}{2\pi}.\]
Because $U \ge 0$ is nonzero and integrable, Tonelli's theorem implies that $E_+ := \{x_\perp \in \mathbb{R}^2 : \int_{\mathbb{R}} U(x_\perp, z)\,dz > 0\}$ has strictly positive two-dimensional Lebesgue measure. For a.e. $x_\perp \in E_+$, $W(x_\perp, z) > 0$ on a set of positive $z$-measure, forcing $F(x_\perp) = 0$ a.e. on $E_+$. On the other hand, because $S^1$ is compact and $c \in L^1(S^1)$, differentiating under the integral sign extends $(x, y) \mapsto F(x, y)$ to an entire holomorphic function on $\mathbb{C}^2$. By Fubini's theorem on $E_+$ and discarding at most a one-dimensional Lebesgue null set of exceptional slices, there is a set $Y_+ \subset \mathbb{R}$ of positive 1D measure such that for every $y_0 \in Y_+$, the slice $\{x \in \mathbb{R} : F(x, y_0) = 0\}$ has positive 1D measure; the one-variable identity theorem therefore forces $F(\cdot, y_0) \equiv 0$ on $\mathbb{R}$. Applying the one-variable identity theorem in $y$ at each fixed $x \in \mathbb{R}$ then gives $F \equiv 0$ identically on $\mathbb{R}^2$. Since $F$ is the inverse two-dimensional Fourier transform of the finite complex Borel measure $d\mu(\xi) = c(\theta)\,\frac{d\theta}{2\pi}$ supported on $k_0 S^1$, uniqueness of Fourier transforms of finite Borel measures yields $c = 0$ a.e. Hence $\ker T = \{0\}$ and $\ker(\widetilde{S}) = \ker(T^* T) = \ker(T) = \{0\}$. By the polar decomposition $T = V |T|$ on $\ker(T)^\perp = L^2(S^1, d\theta/(2\pi))$, the partial isometry $V$ is unitary from $L^2(S^1, d\theta/(2\pi))$ onto $\overline{\operatorname{ran} T} = \ker(T^*)^\perp = \ker(S)^\perp$ and conjugates $\widetilde{S} = \frac{D}{4\pi} T^* T$ to $S|_{\ker(S)^\perp}$. Since $\dim L^2(S^1) = \infty$ and $\ker(S|_{\ker(S)^\perp}) = \{0\}$, the positive compact operator $S$ has infinitely many strictly positive eigenvalues $a_1 \ge a_2 \ge \dots > 0$.
\end{proof}
```

We can now prove Theorem 1.1 cleanly by combining Lemmas 2.1, 3.1, and 3.2 with the Courant-Fischer min-max principle.

```{=latex}
\begin{proof}[Proof of Theorem~\ref{thm.uniform}]
Parts (1), (2), and (3) follow immediately from Lemmas~\ref{lem.bs}, \ref{lem.decomp}, and~\ref{lem.infrank}. For (4), fix $E_{\mathrm{th}} \in (\max(0, D - 1), D)$ so that $L(E) := \ln(1/(D - E)) > 0$ on $[E_{\mathrm{th}}, D)$, and set $C := \sup_{E_{\mathrm{th}} \le E < D} \|B(E)\| < \infty$. For $0 < v < \min(1/C, (D - E_{\mathrm{th}})/\|U\|_\infty)$, Lemma~\ref{lem.bs}(2) guarantees $\sigma(H(v)) \cap (-D, E_{\mathrm{th}}] = \emptyset$. For every $j \ge 1$ and $E \in [E_{\mathrm{th}}, D)$, let $\mu_j(E) := \sup_{\dim V = j} \inf_{\phi \in V, \|\phi\|=1} \langle \phi, K(E)\phi\rangle$ be the $j$-th top min-max value of the compact operator $K(E)$. Since $L(E) S - C I \le K(E) \le L(E) S + C I$ in quadratic form on $[E_{\mathrm{th}}, D)$ and the $j$-th eigenvalue of $S$ is $a_j > 0$, Courant-Fischer min-max yields
\[L(E) a_j - C \le \mu_j(E) \le L(E) a_j + C \qquad \forall\, E \in [E_{\mathrm{th}}, D).\]
Because $L(E) \to +\infty$ as $E \to D^-$ and $a_j > 0$, $\mu_j(E) \to +\infty$ as $E \to D^-$. At $E = E_{\mathrm{th}}$, $\mu_j(E_{\mathrm{th}}) \le \mu_1(E_{\mathrm{th}}) \le \|U\|_\infty / (D - E_{\mathrm{th}}) < 1/v$. Moreover, $\mu_j(E)$ is norm-continuous in $E$ and strictly increasing wherever $\mu_j(E_1) > 0$: letting $V_j$ be a $j$-dimensional span of eigenvectors of $K(E_1)$ corresponding to $\mu_1(E_1) \ge \dots \ge \mu_j(E_1) > 0$, every unit vector $\phi \in V_j$ satisfies $\langle \phi, K(E_1)\phi\rangle \ge \mu_j(E_1) > 0$ and thus $W\phi \ne 0$; by compactness of the unit sphere of $V_j$ and Lemma~\ref{lem.bs}(1), $\min_{\phi\in V_j, \|\phi\|=1}\langle \phi, (K(E_2) - K(E_1))\phi\rangle > 0$ for any $E_2 > E_1$, whence $\mu_j(E_2) > \mu_j(E_1)$ by min-max. Since $1/v > C \ge 0$, there is a unique crossing $E_j(v) \in (E_{\mathrm{th}}, D)$ with $\mu_j(E_j(v)) = 1/v$, and $E_1(v) \le E_2(v) \le \dots < D$ converges to $D$ as $j \to \infty$ (since $a_j \to 0$). Evaluating the two-sided inequality at $E = E_j(v)$ gives $L(E_j(v)) a_j - C \le 1/v \le L(E_j(v)) a_j + C$, and multiplying by $v > 0$ yields $|v a_j \ln(1/(D - E_j(v))) - 1| \le v C$ simultaneously for all $j \ge 1$.
\end{proof}
```

Figure 1 illustrates Theorems 1.1 and 1.2: panel (a) displays the first sixteen circle Gram eigenvalues for a non-axisymmetric three-bump Gaussian potential breaking axial rotational symmetry and $z$-reflection symmetry, while panel (b) shows the fixed-coupling convergence $v A_m \ln(1/\varepsilon_m) \to 1$ and the double-logarithmic tail from Theorem 1.2 below.

![Infinite-rank circle Gram spectrum and fixed-coupling angular tail convergence. Panel (a) plots the first sixteen circle Gram eigenvalues $a_j$ on a logarithmic scale for the three-bump potential $U(x,y,z) = e^{-|x|^2} + 0.7 e^{-|x - (0.9,0.4,0.5)|^2} + 0.5 e^{-|x - (-0.4,1.1,-0.6)|^2}$ ($k_0 = 3/2, D = 1$, breaking axial rotational and $z$-reflection symmetries), confirming $a_{12} \approx 6.27 \times 10^{-5} > 0$. Panel (b) plots $v A_m \ln(1/\varepsilon_m)$ at fixed $v = 0.4$ across $m = 0, 1, 2, 3$ for the compact radial well $U(r_\perp, z) = (1 - (r_\perp/1.5)^2)_+ e^{-z^2}$ ($k_0 = 2$), approaching the asymptotic limit $1$ (dashed amber line), while the inset compares $\ln(1/(v A_m))$ against $2m\ln m$ up to $m = 12$.](figures/fig1_circle_gram_and_tail.pdf)

<!-- audio-description
Two-panel figure illustrating Theorems 1.1 and 1.2. Panel (a) is a semi-logarithmic plot of the top sixteen circle Gram eigenvalues a_j versus eigenvalue index j from 1 to 16 for an asymmetric three-bump Gaussian potential at k_0 = 3/2 and D = 1 lacking axial rotational and z-reflection symmetries; blue circles descend from 3.38e-1 at j=1 down to 6.27e-5 at j=12 and 5.1e-7 at j=16. Panel (b) plots the Birman-Schwinger normalized product v A_m ln(1/eps_m) at fixed v = 0.4 across angular channels m = 0, 1, 2, 3 for a compactly supported radial well at k_0 = 2; teal squares climb monotonically from 0.9390 at m=0 to 0.9884 at m=3 toward the horizontal dashed amber line at 1.0, while an inset shows ln(1/(v A_m)) tracking the double-logarithmic 2 m ln m curve up to m = 12.
-->

In both regimes shown in Figure 1, the numerical behavior follows Theorems 1.1 and 1.2: symmetry breaking leaves the circle Gram spectrum positive past index sixteen, and the sector depth ratios approach unity monotonically as angular momentum increases.

# Axisymmetric tail and shell channel switching {#sec.tail}

We now specialize to axisymmetric potentials $U(r_\perp, z)$ and establish Theorems 1.2 and 1.3.

```{=latex}
\begin{proof}[Proof of Theorem~\ref{thm.tail}]
Because $(-\Delta_\perp - k_0^2)\sigma_x - i\partial_z\sigma_y + D\sigma_z$ acts on $(x, y)$ solely through the scalar Laplacian $\Delta_\perp$ and $U(r_\perp, z)$ is independent of the azimuthal angle $\phi$, $H(v)$ and $K(E)$ commute with the orthogonal azimuthal projections $P_m$ onto $\mathcal{H}_m := L^2((0,\infty)\times\mathbb{R}, r_\perp\,dr_\perp\,dz; \mathbb{C}^2) \otimes \mathrm{span}\{e^{im\phi}\}$ ($m \in \mathbb{Z}$). By the Jacobi-Anger expansion $e^{i k_0 r_\perp \cos(\theta - \phi)} = \sum_{n \in \mathbb{Z}} i^n J_n(k_0 r_\perp) e^{in(\theta - \phi)}$, projecting $f_\theta$ onto $\mathcal{H}_m$ gives
\[g_m(r_\perp, \phi, z) := \int_0^{2\pi} e^{im\theta} f_\theta(x)\,\frac{d\theta}{2\pi} = i^m W(r_\perp, z) J_m(k_0 r_\perp) e^{im\phi} \begin{pmatrix} 1 \\ 0 \end{pmatrix}.\]
Since $\{g_m\}_{m \in \mathbb{Z}}$ are mutually orthogonal across $\mathcal{H}_m$, Parseval's identity yields $S = \sum_{m \in \mathbb{Z}} A_m |e_m\rangle\langle e_m|$ ($e_m := g_m / \|g_m\|$), where
\[\begin{aligned}
A_m = \frac{D}{4\pi}\|g_m\|^2 &= \frac{D}{4\pi} \cdot 2\pi \int_{-\infty}^\infty \int_0^\infty U(r_\perp, z) J_m(k_0 r_\perp)^2 r_\perp\,dr_\perp\,dz \\
&= \frac{D}{2}\int_{-\infty}^\infty \int_0^\infty U(r_\perp, z) J_m(k_0 r_\perp)^2 r_\perp\,dr_\perp\,dz.
\end{aligned}\]
Positivity $A_m > 0$ follows from analyticity of $r_\perp \mapsto J_m(k_0 r_\perp)^2$ on $(0, \infty)$ vanishing only at isolated zeros, and $A_{-m} = A_m$ since $J_{-m}^2 = J_m^2$, proving (1).

For (2), define $B(D) := B_*$ so that $E \mapsto B(E)$ is norm-continuous on the compact interval $[E_{\mathrm{th}}, D]$ by Lemma~\ref{lem.decomp}(2). Therefore $\mathcal{K} := \{B(E) : E \in [E_{\mathrm{th}}, D]\}$ is a compact subset of compact operators on $L^2(\mathbb{R}^3; \mathbb{C}^2)$. For any single compact operator $K_0$ and $\eta > 0$, choose a finite-rank operator $F = \sum_{r=1}^R |u_r\rangle\langle v_r|$ with $\|K_0 - F\| < \eta/2$; since $\sum_{m \in \mathbb{Z}} \|P_m u_r\|^2 = \|u_r\|^2 < \infty$, $\|P_m F P_m\| \to 0$ as $|m| \to \infty$, hence $\lim_{|m|\to\infty} \|P_m K_0 P_m\| = 0$. Covering $\mathcal{K}$ by a finite $\eta/2$-net shows $C_m := \sup_{E_{\mathrm{th}} \le E < D} \|P_m B(E) P_m\| \to 0$ as $|m| \to \infty$. On each sector $\mathcal{H}_m$, $P_m K(E) P_m = \ln(1/\varepsilon) A_m |e_m\rangle\langle e_m| + P_m B(E) P_m$. Fix $v \in (0, (D - E_{\mathrm{th}})/\|U\|_\infty)$; then Lemma~\ref{lem.bs}(2) prevents any crossing in $(-D, E_{\mathrm{th}}]$, and for all $|m|$ large enough that $C_m < 1/v$, the rank-one plus bounded-remainder min-max bounds give
\[A_m \ln(1/\varepsilon) - C_m \le \mu_{1,m}(E) \le A_m \ln(1/\varepsilon) + C_m, \qquad \mu_{2,m}(E) \le C_m < \frac{1}{v}\]
on $[E_{\mathrm{th}}, D)$ (every two-dimensional subspace of $\mathcal{H}_m$ contains a nonzero vector orthogonal to $e_m$, on which $\langle \psi, P_m K(E) P_m \psi\rangle \le C_m \|\psi\|^2$). Hence $\mathcal{H}_m$ has a unique bound state $\mathcal{E}_m(v) = D - \varepsilon_m(v) \in (E_{\mathrm{th}}, D)$, obeying $|v A_m \ln(1/\varepsilon_m(v)) - 1| \le v C_m \to 0$, so $A_m \ln(1/\varepsilon_m(v)) \to 1/v$ as $|m| \to \infty$.

For (3), if $U$ is supported in $r_\perp \le R$ with positive mass on $\{0 < r_1 \le r_\perp \le r_2 \le R\}$, the Bessel power series $J_m(t) = \sum_{k=0}^\infty \frac{(-1)^k (t/2)^{m+2k}}{k!(m+k)!}$ gives uniformly on $[0, k_0 R]$ for $m \ge 1$
\[J_m(t) = \frac{(t/2)^m}{m!} (1 + \theta_m(t)), \qquad |\theta_m(t)| \le \exp\!\left(\frac{(k_0 R / 2)^2}{m + 1}\right) - 1 = O_R(1/m).\]
Thus for all large $m$, $c_1 (k_0 r_1 / 2)^{2m}/(m!)^2 \le A_m \le c_2 (k_0 R / 2)^{2m}/(m!)^2$ for constants $c_1, c_2 > 0$. Since $\ln(1/\varepsilon_m(v)) = (1 + o(1))/(v A_m)$, taking logarithms and applying Stirling's formula $\ln(m!) = m\ln m - m + O(\ln m)$ yields $\ln\ln(1/\varepsilon_m(v)) = \ln(1/A_m) + O(1) = 2\ln(m!) + O(m) = 2m\ln m + O(m)$.
\end{proof}
```

We now prove the certified global shell channel switching result (Theorem 1.3).

```{=latex}
\begin{proof}[Proof of Theorem~\ref{thm.switch}]
By Weber's second exponential integral [Wat44], for every $\beta > 0$ and $m \ge 0$,
\[F_m(\beta) := \int_0^\infty r_\perp e^{-\beta r_\perp^2} J_m(k_0 r_\perp)^2\,dr_\perp = \frac{1}{2\beta} e^{-x} I_m(x), \qquad x := \frac{k_0^2}{2\beta}.\]
Differentiating under the integral sign with respect to $\beta$ at $\beta = 1$ using $\partial_\beta x|_{\beta=1} = -x$ and $I_m'(x) = I_{m+1}(x) + \frac{m}{x} I_m(x)$ gives
\[\int_0^\infty r_\perp^3 e^{-r_\perp^2} J_m(k_0 r_\perp)^2\,dr_\perp = -F_m'(1) = \frac{1}{2} e^{-x}\bigl[(1 - x + m) I_m(x) + x I_{m+1}(x)\bigr].\]
Multiplying by $\frac{D}{2}\int_{\mathbb{R}} e^{-z^2}\,dz = \frac{\sqrt{\pi}}{2}$ at $D = 1$ and $k_0 = 3/2$ ($x = 9/8$) produces $A_m = \frac{\sqrt{\pi}}{4}e^{-x}[(1 - x + m) I_m(x) + x I_{m+1}(x)]$, verifying (1).

For (2), applying the modified Bessel recurrence $x I_2(x) = x I_0(x) - 2 I_1(x)$ to $m = 1$ simplifies its bracket to $(2 - x)I_1(x) + x I_2(x) = x I_0(x) - x I_1(x)$. Subtracting the $m = 0$ bracket $(1 - x)I_0(x) + x I_1(x)$ gives
\[A_1 - A_0 = \frac{\sqrt{\pi}}{4} e^{-x}\bigl[(2x - 1)I_0(x) - 2x I_1(x)\bigr] \stackrel{x=9/8}{=} \frac{\sqrt{\pi}}{16} e^{-9/8}\bigl(5 I_0(9/8) - 9 I_1(9/8)\bigr).\]
Expanding $I_0(2y) = \sum_{k=0}^\infty a_k$ and $I_1(2y) = \sum_{k=0}^\infty \frac{y}{k+1}a_k$ with $y := x/2 = 9/16$ and $a_k := y^{2k}/(k!)^2$ yields $5 I_0(9/8) - 9 I_1(9/8) = \sum_{k=0}^\infty (5 - 9y/(k+1)) a_k$. Its first two terms sum to $(5 - 81/16) + (5 - 81/32)(9/16)^2 = -1/16 + 6399/8192 = 5887/8192 > 1/2$, while for all $k \ge 1$ we have $5 - 9y/(k+1) \ge 5 - 81/32 = 79/32 > 0$, proving $A_1 > A_0$.

To dominate all higher channels $m \ge 2$ simultaneously, write $Q_m := (m - 1/8) I_m(x) + x I_{m+1}(x)$ so $A_m = \frac{\sqrt{\pi}}{4} e^{-9/8} Q_m$. From the power series $I_m(2y) = \sum_{k=0}^\infty \frac{y^{m+2k}}{k!(m+k)!}$, termwise comparison using $(m+1+k)! \ge (m+1)(m+k)!$ and $(m+k)!/(1+k)! \ge m!$ ($m \ge 2, k \ge 0$) gives $I_{m+1}(x) \le \frac{y}{m+1} I_m(x)$ and $I_m(x) \le \frac{y^{m-1}}{m!} I_1(x)$. Hence for every $m \ge 2$,
\[Q_m \le \left(m - \frac{1}{8} + \frac{81}{128(m+1)}\right) \frac{(9/16)^{m-1}}{m!} I_1(x).\]
Since the right-hand factor decreases strictly for $m \ge 2$ (each step multiplies by less than $\frac{9}{16(m+1)} \cdot \frac{m+1}{m-1/8} \le \frac{3}{10} < 1$), at $m = 2$ it evaluates to $\frac{2403}{4096} I_1(x) < \frac{7}{8} I_1(x) < (1 - \frac{1}{8}) I_1(x) + x I_2(x) = Q_1$. Thus $A_* := \sup_{|m|\ne 1} A_m < A_1$ (by $A_{-m} = A_m$).

Finally, let $E_{\mathrm{th}} \in (0, 1)$, $C := \sup_{E_{\mathrm{th}} \le E < 1} \|B(E)\|$, so $C_m \le C$ for every $m \in \mathbb{Z}$. For every $0 < v < \min\bigl((A_1 - A_*)/(C(A_1 + A_*)),\; (1 - E_{\mathrm{th}})/\|U_{\mathrm{shell}}\|_\infty,\; 1/C\bigr)$, Lemma~\ref{lem.bs}(2) keeps $(-1, E_{\mathrm{th}}]$ empty and for every sector $m \in \mathbb{Z}$ with $A_m > 0$, the sector min-max bounds give $\mu_{2,m}(E) \le C < 1/v$ and $A_m \ln(1/\varepsilon) - C \le \mu_{1,m}(E) \le A_m \ln(1/\varepsilon) + C$ on $[E_{\mathrm{th}}, 1)$. Hence each sector $m \in \mathbb{Z}$ has a unique crossing $\mathcal{E}_m(v) = 1 - \varepsilon_m(v) \in (E_{\mathrm{th}}, 1)$ satisfying
\[\frac{1 - v C}{v A_m} \le \ln\frac{1}{\varepsilon_m(v)} \le \frac{1 + v C}{v A_m}.\]
Because $v < (A_1 - A_*)/(C(A_1 + A_*))$, we have $(1 + v C)/A_1 < (1 - v C)/A_*$, so $\ln(1/\varepsilon_1(v)) < \ln(1/\varepsilon_m(v))$ and thus $\varepsilon_1(v) > \varepsilon_m(v)$ for every $|m| \ne 1$. Azimuthal reflection $\phi \mapsto -\phi$ commutes with $H(v)$ and maps $\mathcal{H}_1$ unitarily onto $\mathcal{H}_{-1}$, enforcing exact degeneracy $\mathcal{E}_1(v) = \mathcal{E}_{-1}(v) < \mathcal{E}_m(v)$ for all $|m| \ne 1$. Notice that the exact same sector separation argument applied to $U_{\mathrm{gauss}}$ (where $A_0^{\mathrm{gauss}} > \sup_{|m|\ge 1} A_m^{\mathrm{gauss}}$) yields $\varepsilon_0^{\mathrm{gauss}}(v) > \varepsilon_m^{\mathrm{gauss}}(v)$ for all $|m| \ge 1$ at weak coupling.
\end{proof}
```

Figure 2 visualizes the Weber crossover of $A_m$ as a function of $k_0$, highlighting $k_0 = 3/2$ alongside the full Birman-Schwinger logarithmic depths $L_m := \ln(1/\varepsilon_m)$ computed via direct radial-axial momentum-space quadrature without asymptotic expansion in $\varepsilon$.

![Annular shell channel switching across $k_0$ and full Birman-Schwinger verification. Panel (a) shows the closed-form Weber rates $A_0$ (blue), $A_1$ (red), and $A_2$ (teal dash-dot) for $U_{\mathrm{shell}}(r_\perp, z) = r_\perp^2 e^{-r_\perp^2 - z^2}$ ($D = 1$) versus nodal-circle radius $k_0$, contrasted with the Gaussian control $U_{\mathrm{gauss}} = e^{-r_\perp^2 - z^2}$ (dotted slate, $A_0^{\mathrm{gauss}} = \frac{\sqrt{\pi}}{4}e^{-x}I_0(x)$); both $m=0$ curves start at $\sqrt{\pi}/4 \approx 0.4431$ at $k_0 = 0$, while at $k_0 = 3/2$ (dashed amber line) $A_1 = 0.11103 > A_0 = 0.08208$. Panel (b) compares the full cancellation-free Birman-Schwinger logarithmic depths $L_m = \ln(1/\varepsilon_m)$ at $v = 0.4$ and $v = 0.8$ against the leading prediction $1/(v A_m)$ (slate diamonds), confirming $L_1 < L_0$ and hence $\mathcal{E}_1 < \mathcal{E}_0$.](figures/fig2_shell_channel_switching.pdf)

<!-- audio-description
Two-panel figure illustrating Theorem 1.3. Panel (a) plots the closed-form axisymmetric Weber circle rates A_m versus nodal-circle radius k_0 from 0 to 2.8 for U_shell = r_perp^2 exp(-r_perp^2 - z^2) at D = 1: the m=0 curve (blue) starts at sqrt(pi)/4 around 0.443 at k_0 = 0 and decays below the rising m = +/-1 curve (red, starting at 0), which hits A_1 = 0.11103 versus A_0 = 0.08208 at the vertical dashed amber line k_0 = 3/2; an m = +/-2 dash-dot teal curve rises later from 0, while the dotted slate curve for A_0^gauss also starts at 0.443 and stays strictly above its higher-m channels everywhere. Panel (b) shows paired vertical bars of the full Birman-Schwinger logarithmic depth L_m = ln(1/eps_m) at couplings v = 0.4 and v = 0.8 for m=0 (blue, heights 30.00 and 14.71) and m = +/-1 (red, heights 22.40 and 11.11), closely matching slate diamond markers at 1/(v A_m) and confirming sector eigenvalue ordering script-E_1 < script-E_0.
-->

Figure 2 confirms that the shell crossover observed in the closed-form Weber rates persists in the full Birman-Schwinger operator: at both tested couplings, $L_1$ stays close to $1/(v A_1)$ and strictly below $L_0$, placing $\mathcal{E}_{\pm 1}(v)$ deeper in the gap than $\mathcal{E}_0(v)$.

# Quantitative corroboration and formal algebraic bounds {#sec.verify}

We pair our analytic proofs with machine-checked algebraic inequalities formalized in Lean 4 and independent exact rational and numerical checks in Python. Table 1 records the four formalized algebraic statements alongside the analytical components established in Sections 2, 3, and 4: identification of the series with $I_0(9/8), I_1(9/8)$, series convergence, infinite-dimensional Courant-Fischer theory, passage from an abstract ordered-field vector space to complex $L^2(\mathbb{R}^3; \mathbb{C}^2)$, spectral crossings and angular asymptotics, and global $m \ge 2$ dominance.

| Algebraic component | Proved bound | Axioms | Analytic scope |
|:-----------------------------|:--------------------------|:----------------------------|:-----------------|
| Bessel partial sums | Partial sums $> 1/2$ ($N \ge 1$) | propext, Quot.sound | $I_0, I_1$ match |
| Series limit comparison | Conditional limit $> 1/2$ | propext, Quot.sound | Series limit |
| Rank-one span obstruction | Vector $\perp u$ in 2D span | propext, Classical.choice, Quot.sound | Min-max |
| Uniform Rayleigh estimate | Finite Rayleigh & residual | propext, Quot.sound | $L^2$, crossings |

: Core algebraic inequalities formalized in Lean 4.

In addition to exact rational verification of the Theorem 1.3 polynomial coefficients, $5887/8192 > 1/2$, and higher-channel envelope $2403/4096 < 7/8$, finite-cutoff numerical discretizations corroborate Theorems 1.1, 1.2, and 1.3 across tested regimes, as collected in Table 2: the shell Birman-Schwinger calculation uses $(N_r, N_z) = (18, 16)$ Gauss-Legendre grids and is checked at $v = 0.4$ against refined $(22, 20)$ grids (agreeing within $2.7 \times 10^{-3}$ relative), while the compact-well calculation uses $(16, 14)$ grids.

| Test quantity | Parameters | Value | Reference bound |
|:---|:---|---:|---:|
| Shell $A_0$ Weber | $U_{\mathrm{shell}}, k_0 = 3/2$ | $0.08207879$ | $< 1.7 \times 10^{-52}$ diff |
| Shell $A_1$ Weber | $U_{\mathrm{shell}}, k_0 = 3/2$ | $0.11102624$ | $< 1.7 \times 10^{-52}$ diff |
| Shell $A_2$ Weber | $U_{\mathrm{shell}}, k_0 = 3/2$ | $0.05254778$ | $0.0$ diff |
| Switch $5 I_0(9/8) - 9 I_1(9/8)$ | $x = 9/8$ | $0.80489012$ | $> 1/2 > 0$ |
| BS shell depths $(L_0, L_1)$ | $v = 0.4, k_0 = 3/2$ | $29.999, 22.402$ | $L_1 < L_0$ |
| Compact $v A_m L_m$ | $m \le 3,\; v = 0.4$ | $0.939 \text{ to } 0.988$ | tends to $1.0$ |
| Three-bump $a_{12}$ | $k_0 = 3/2$ | $6.2709 \times 10^{-5}$ | $> 0$ |

: Exact rational certificates and finite-cutoff numerical corroboration at $D = 1$.

These checks corroborate lower-gap exclusion across $m = 0,\dots,4$ up to $\|U_{\mathrm{shell}}\|_\infty / D = e^{-1}$, positive circle Gram spectrum without axial symmetry, convergence $v A_m \ln(1/\varepsilon_m) \to 1$, and shell channel switching $\mathcal{E}_1 < \mathcal{E}_0$.

# Concluding remarks {#sec.concluding}

We have established a weak-coupling Birman-Schwinger theory for the three-dimensional massive nodal-line semimetal Hamiltonian $H(v) = (-\Delta_\perp - k_0^2)\sigma_x - i\partial_z\sigma_y + D\sigma_z - v U I_2$ under bounded, nonzero, nonnegative potentials $U$ with finite second spatial moment. At weak coupling $v\|U\|_\infty < D$, the lower half-gap $(-D, 0]$ is empty, while the upper gap edge $+D$ generates an infinite sequence of bound states governed by a trace-class circle operator $S$ on $L^2(\mathbb{R}^3; \mathbb{C}^2)$ whose restriction to $\ker(S)^\perp$ is unitarily equivalent to an injective circle Gram operator $\widetilde{S}$ on $L^2(S^1_{k_0})$, retaining infinite rank even without spatial symmetry. Combining operator-norm convergence of the regularized remainder $B(E) \to B_*$ with Courant-Fischer min-max bounds yields the simultaneous all-index estimate $|v a_j \ln(1/(D - E_j(v))) - 1| \le v C$, the axisymmetric fixed-coupling double-logarithmic angular tail $\ln\ln(1/\varepsilon_m(v)) = 2m\ln m + O(m)$ on compact radial support, and certified global channel switching to $m = \pm 1$ for $U_{\mathrm{shell}} = r_\perp^2 e^{-r_\perp^2 - z^2}$ at $k_0 = 3/2, D = 1$.

Two scope boundaries apply to these results. First, the uniform all-index bound in Theorem 1.1 requires $0 < v < \min(1/C, (D - E_{\mathrm{th}})/\|U\|_\infty)$, whereas the axisymmetric angular tail in Theorem 1.2 holds on the wider window $0 < v < (D - E_{\mathrm{th}})/\|U\|_\infty$ because $C_m \to 0$ as $|m| \to \infty$, and global shell switching in Theorem 1.3 requires $0 < v < \min((A_1 - A_*)/(C(A_1 + A_*)), (1 - E_{\mathrm{th}})/\|U_{\mathrm{shell}}\|_\infty, 1/C)$; intermediate or strong couplings where branches cross $E = 0$ are outside the scope of this work. Second, integrability $\int U\,dx < \infty$ already ensures trace-class regularity of $S$, while the finite second spatial moment $\int |x|^2 U\,dx < \infty$ is used to secure the $O(\sqrt{\varepsilon})$ operator-norm convergence $B(E) \to B_*$; potentials with slower algebraic spatial decay are excluded from the present theorems.

# Code and data {#sec.code}

The code and data are archived at https://github.com/mik-tf/nodal-line-3d-circle-law-shell-switching (DOI: 10.5281/zenodo.25822353).

The Lean 4 formalization (`lean/NodalLine.lean`, `lean/NodalLine/OrderedField.lean`, `lean/NodalLine/BesselShellSwitch.lean`, `lean/NodalLine/UniformRankRayleigh.lean`, and `lean/AxiomsCheck.lean`), the exact rational certificate and numerical corroboration suite (`code/certify_exact.py`, `code/verify_nodal_line.py`, and `code/run_all.py`), the publication figure scripts (`figures/make_figures.py` and `intro/figures/make_figures.py`), and the output records (`results/certify_exact.txt`, `results/verify_nodal_line.txt`, `results/boundary_scan.txt`, and `results/SHA256SUMS`) accompany this manuscript.

To replay the Lean 4 and Python checks from the manuscript directory (using Lean v4.36.0 and Python 3 with `numpy` and `mpmath`):
```bash
(cd lean && lake build)
(cd lean && lake env lean AxiomsCheck.lean)
(cd lean && lake env leanchecker NodalLine)
python3 -B code/certify_exact.py
OMP_NUM_THREADS=1 python3 -B code/run_all.py
```

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Leonid Zelenko, whose Morse-Bott gap-edge analysis in *Virtual bound levels in a gap of the essential spectrum of the Schroedinger operator with a weakly perturbed periodic potential* [Zel15], together with the nodal-line model of A. A. Burkov, M. D. Hook, and L. Balents in *Topological nodal semimetals* [BHB11], is the starting point of the weak-coupling circle law here.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic), Gemini (Google), ChatGPT (OpenAI), Grok (xAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, Lean 4 formalization, figures, literature search, refereeing and drafting.

# References {#sec.refs .unnumbered}

**[BHB11]** A. A. Burkov, M. D. Hook, and L. Balents, *Topological nodal semimetals*, Phys. Rev. B **84** (2011), 235126, doi:10.1103/PhysRevB.84.235126, arXiv:1110.1089.

**[CM21]** J.-C. Cuenin and K. Merz, *Weak coupling limit for Schrödinger-type operators with degenerate kinetic energy for a large class of potentials*, Lett. Math. Phys. **111** (2021), 46, doi:10.1007/s11005-021-01385-2, arXiv:2006.07110.

**[FHNS07]** R. L. Frank, C. Hainzl, S. Naboko, and R. Seiringer, *The critical temperature for the BCS equation at weak coupling*, J. Geom. Anal. **17** (2007), 559-567, doi:10.1007/BF02937429, arXiv:0704.3564.

**[FWDF16]** C. Fang, H. Weng, X. Dai, and Z. Fang, *Topological nodal line semimetals*, Chin. Phys. B **25** (2016), 117106, doi:10.1088/1674-1056/25/11/117106, arXiv:1609.05414.

**[HHRV23]** V. Hoang, D. Hundertmark, J. Richter, and S. Vugalter, *Quantitative bounds versus existence of weakly coupled bound states for Schrödinger type operators*, Ann. Henri Poincaré **24** (2023), 783-842, doi:10.1007/s00023-022-01228-3, arXiv:1610.09891.

**[HS08]** C. Hainzl and R. Seiringer, *Critical temperature and energy gap for the BCS equation*, Phys. Rev. B **77** (2008), 184517, doi:10.1103/PhysRevB.77.184517, arXiv:0801.4159.

**[LB17]** J. Liu and L. Balents, *Correlation and transport phenomena in topological nodal-loop semimetals*, Phys. Rev. B **95** (2017), 075426, doi:10.1103/PhysRevB.95.075426, arXiv:1609.05529.

**[MUG15]** K. Mullen, B. Uchoa, and D. T. Glatzhofer, *Line of Dirac nodes in hyperhoneycomb lattices*, Phys. Rev. Lett. **115** (2015), 026403, doi:10.1103/PhysRevLett.115.026403, arXiv:1408.5522.

**[Sim76]** B. Simon, *The bound state of weakly coupled Schrödinger operators in one and two dimensions*, Ann. Phys. **97** (1976), 279-288, doi:10.1016/0003-4916(76)90038-5.

**[Wat44]** G. N. Watson, *A Treatise on the Theory of Bessel Functions*, 2nd ed., Cambridge University Press, 1944.

**[ZCGW19]** T. Zhou, W. Chen, Y. Gao, and Z. D. Wang, *Impurity-induced resonant states in topological nodal-line semimetals*, Phys. Rev. B **100** (2019), 205119, doi:10.1103/PhysRevB.100.205119, arXiv:1905.09185.

**[Zel15]** L. Zelenko, *Virtual bound levels in a gap of the essential spectrum of the Schroedinger operator with a weakly perturbed periodic potential*, arXiv:1505.07381 (2015).
