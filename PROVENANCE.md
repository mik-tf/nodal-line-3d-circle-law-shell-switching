# Provenance

Author model family: Gemini (Google)
Referee model family: ChatGPT (OpenAI)
Priority auditor model family: ChatGPT (OpenAI)

## Commit log

| Date (UTC) | Commit | Milestone |
|---|---|---|
| 2026-12-30 | `cd25f28eff` | Milestone 1 baseline: manuscript (`paper.md`), companion introduction (`intro/intro.md`), publication figures (`figures/fig1_circle_gram_and_tail.pdf`, `figures/fig2_shell_channel_switching.pdf`, `intro/figures/fig1_nodal_circle_switching.pdf`), exact rational certificate (`code/certify_exact.py`), numerical corroboration (`code/verify_nodal_line.py`, `code/run_all.py`), standalone Lean 4 formalization (`lean/NodalLine.lean`, `lean/Challenge.lean`), and boundary scan (`results/boundary_scan.txt`). |
| 2026-12-30 | `62b34ebb70` | Round 2 mathematical, figure-craft, priority-audit, and Lean-boundary revisions (Lemmas 3.1-3.2, Theorem 1.3 all-channel switching, Gaussian D sqrt(pi)/4 control, quadrature refinement). |
| 2026-12-30 | `fa20646576` | Rounds 3-4 revisions: Plancherel 1/(2pi)^3 and D/(2pi)^3 normalizations, Zelenko finite-n quantifier distinction, distinct S vs \tilde{S} notation, 0 overfull lines > 2.0pt, clean Section 5 prose, and deterministic Python verification output. |
| 2026-12-30 | `609e30285f` | Round 5 accepted baseline (`MT-45: PASS`, `VERDICT: ACCEPT`): clarified Abstract eigenvalue rearrangement phrasing; 0 build errors, 0 overfull lines, Version 1.0 on page 1. |
| 2026-12-30 | `6d78a734d5` | Round 6 accepted baseline (`Verdict: ACCEPT`, `MT-45: PASS`, `CONVERGING: yes`): added figure-following body prose (`MT-365`/`MT-416`) and wrapped replay snippet lines (`MT-388`), rebuilt both PDFs with 0 errors and 0 overfull lines. |
| 2026-12-30 | `ac78145767` | Round 7 final accepted baseline (`Verdict: ACCEPT`, `MT-45: PASS`, `CONVERGING: yes`): added Zenodo v1.0/related_identifiers, aligned `Use of AI` with `MT-113`/`MT-169`, and updated `intro/intro.md` caption (`MT-372`), with both PDFs rebuilt cleanly. |

## Authorship

- Idea and mathematical direction: Michaël Perreault, ORCID 0009-0003-0017-7658 (with consent of all named authors).
- AI assistance: disclosed in the paper's `Use of AI` section using canonical product-family names (`Claude (Anthropic)`, `Gemini (Google)`, `ChatGPT (OpenAI)`, `Grok (xAI)`, and `Qwen (Alibaba)`), checked by an independent cross-family referee.

## Unformalized-Prose Lemma Inventory

| Lemma / Result | Status (new or cited) | Why not in Lean/C99 | Checked by independent referee family |
|---|---|---|---|
| Lemma 2.1 (Birman-Schwinger compactness, essential spectrum invariance, and lower-gap exclusion) | new (uses cited Weyl and Kato-Rellich theorems) | Unbounded 2x2 Fourier multiplier domain on L^2(R^3; C^2), Hilbert-Schmidt cutoff convergence, and spectral-projection bounds beyond zero-Mathlib standalone Lean scope | ChatGPT (OpenAI) |
| Lemma 3.1 (Infrared circle extraction K(E) = ln(1/eps) S + B(E) with exterior bound g_delta and O(sqrt(eps)) error) | new | Toroidal momentum-space decomposition Omega_delta, Bochner trace-norm integral, and second-moment Hilbert-Schmidt convergence B(E) -> B_* beyond standalone Lean scope | ChatGPT (OpenAI) |
| Lemma 3.2 (Full circle-space injectivity ker T = 0, unitary equivalence, and infinite rank without symmetry) | new (uses Tonelli, Fubini, identity theorem, and Fourier uniqueness) | Entire holomorphic extension of circle Fourier integral on C^2 and finite Borel measure uniqueness beyond standalone Lean scope | ChatGPT (OpenAI) |
| Theorem 1.1 (Lower-gap exclusion, circle Gram operator, and uniform all-j logarithmic law) | new (uses Courant-Fischer min-max) | Assembly combining Lemmas 2.1, 3.1, 3.2 with infinite-dimensional Courant-Fischer min-max and compact-sphere monotonicity (finite-family Rayleigh bounds and conditional residual implication formalized in `NodalLine.uniform_rank_rayleigh`) | ChatGPT (OpenAI) |
| Theorem 1.2 (Axisymmetric fixed-coupling double-logarithmic angular tail) | new (uses Jacobi-Anger and Stirling) | Compactness of {B(E)} on [E_th, D] forcing C_m -> 0 and compact-support Bessel power-series asymptotics beyond standalone Lean scope (two-vector codimension-one span bound formalized in `NodalLine.codim_one_obstruction`) | ChatGPT (OpenAI) |
| Theorem 1.3 (Certified global annular shell channel switching m = +/-1) | new (uses Weber exponential integral and Bessel series bounds) | Differentiation under Weber's integral sign, $I_0, I_1$ identification, series convergence, and $m \ge 2$ Bessel comparison beyond standalone Lean scope (partial-sum positivity > 1/2 formalized in `NodalLine.bessel_shell_switch_partial` / `shell_partial_sum_ge` and conditional limit positivity in `NodalLine.bessel_shell_switch`; exact rational partial sums and $m=2$ envelope $2403/4096 < 7/8$ verified in `code/certify_exact.py`) | ChatGPT (OpenAI) |

## Cross-Family Adversarial Priority Audit

Priority auditor model family: ChatGPT (OpenAI)
Verdict: CLEAR (subject to accessible preprints, secondary reconstruction of Simon 1976, and stated search coverage limits)
Date: 2026-12-30

Independent opposite-family priority audit explicitly checked proof bodies and intermediate estimates (equation- and proposition-level) of adjacent literature, not merely title/abstract keyword searches:
1. L. Zelenko (arXiv:1505.07381, 2015): inspected Proposition 5.8(ii), equation (5.12), Proposition 5.14(ii), equation (5.32), Lemma 5.15, and proof of Theorem 4.2. Proposition 5.14(ii) / Eq. (5.32) extracts a logarithmic leading operator plus bounded remainder and Proposition 5.8(ii) / Eq. (5.12) derives eigenvalue comparisons with a coupling threshold depending on the finite count n of tracked eigenvalues; distinct from the 2x2 massive Dirac nodal-line matrix operator H(v), lower-gap (-D, 0] exclusion, ker T = 0 full circle-space unitary equivalence, simultaneous all-index (j >= 1) finite-v bound, fixed-coupling double-logarithmic angular tail, and global shell switching m = +/-1 proved here.
2. J.-C. Cuenin and K. Merz (arXiv:2006.07110; doi:10.1007/s11005-021-01385-2, 2021): inspected Theorem 1.1, equation (1.2), and Section 3 Birman-Schwinger restriction-operator decomposition; scalar degenerate kinetic energy without matrix lower-gap exclusion, double-logarithmic angular tail, or shell switching.
3. V. Hoang, D. Hundertmark, J. Richter, and S. Vugalter (arXiv:1610.09891; doi:10.1007/s00023-022-01228-3, 2023): inspected Corollary 2.6 and its local submanifold coordinate proof on infinite scalar bound-state birth; scalar setting without Dirac gap exclusion, finite-v all-index error bound, or Bessel switching.
4. F. Hainzl, S. Naboko, R. Seiringer (J. Geom. Anal. 17, 2007; PRB 77, 2008) and B. Simon (Ann. Phys. 97, 1976 via secondary reconstruction): scalar BCS Fermi-surface and 2D Schrodinger thresholds without 3D nodal-line matrix spinor structure.
5. A. A. Burkov et al. (PRB 84, 2011), C. Fang et al. (Chin. Phys. B 25, 2016), K. Mullen et al. (PRL 115, 2015), J. Liu and L. Balents (PRB 95, 2017), and T. Zhou, W. Chen, Y. Gao, Z. D. Wang (arXiv:1905.09185; doi:10.1103/PhysRevB.100.205119, 2019, Eqs. (7)-(8)): continuum nodal-line semimetal models and point-impurity T-matrix resonances without continuum localized-potential Birman-Schwinger spectral theorems.
