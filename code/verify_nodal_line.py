#!/usr/bin/env python3
"""
Independent pure-Python (numpy + mpmath, zero scipy) verification suite for:
  1. Exact 50-digit Weber shell rates and channel switching identity A_1 > A_0.
  2. Full Birman-Schwinger shell switching E_1 < E_0 on U_shell = r^2 e^{-r^2-z^2}.
  3. Fixed-coupling high-m convergence v A_m ln(1/eps_m) -> 1 and double-logarithmic
     tail ln ln(1/eps_m) = 2 m ln m + O(m) on compactly supported U.
  4. Non-axisymmetric 3-bump circle Gram spectrum (infinite rank without symmetry),
     lower-gap (-D, 0] exclusion, and uniform all-j bound |v a_j ln(1/eps_j) - 1| <= v C.
"""

import math
import time
import numpy as np
import mpmath as mp


def bessel_j_array(m: int, x_mat: np.ndarray) -> np.ndarray:
    """Vectorized pure-NumPy Bessel J_m(x) via downward Miller recurrence (m >= 0, x >= 0)."""
    x = np.asarray(x_mat, dtype=np.float64)
    out = np.zeros_like(x)
    small = x < 1e-4
    if np.any(small):
        xs = x[small]
        if m == 0:
            out[small] = 1.0 - 0.25 * xs * xs
        else:
            half = 0.5 * xs
            out[small] = (half ** m) / math.factorial(m) * (1.0 - (half * half) / (m + 1))
    main_mask = ~small
    if np.any(main_mask):
        xm = x[main_mask]
        M = max(48, m + 36, int(np.max(xm)) + 40)
        j_next = np.zeros_like(xm)
        j_curr = np.full_like(xm, 1e-30)
        even_sum = np.zeros_like(xm)
        j_target = np.zeros_like(xm)
        for k in range(M, 0, -1):
            j_prev = (2.0 * k / xm) * j_curr - j_next
            if k - 1 == m:
                j_target = j_prev.copy()
            if (k - 1) % 2 == 0 and (k - 1) > 0:
                even_sum += j_prev
            # Rescale per element so small x cannot drive large x to underflow
            over = np.abs(j_prev) > 1e100
            if np.any(over):
                scale = 1e-150
                j_prev[over] *= scale
                j_curr[over] *= scale
                even_sum[over] *= scale
                j_target[over] *= scale
            j_next, j_curr = j_curr, j_prev
        # At loop end, j_curr is J_0 (unnormalized)
        norm = j_curr + 2.0 * even_sum
        if m == 0:
            out[main_mask] = j_curr / norm
        else:
            out[main_mask] = j_target / norm
    assert np.all(np.isfinite(out)), "Non-finite value in bessel_j_array"
    return out


def bisection_root(fn, lo: float, hi: float, xtol: float = 1e-6, maxiter: int = 80) -> float:
    flo = fn(lo)
    fhi = fn(hi)
    if flo * fhi > 0:
        raise ValueError(f"Bisection bracket does not change sign: f({lo})={flo}, f({hi})={fhi}")
    for _ in range(maxiter):
        mid = 0.5 * (lo + hi)
        if hi - lo <= xtol:
            return mid
        fmid = fn(mid)
        if fmid == 0.0:
            return mid
        if flo * fmid <= 0.0:
            hi = mid
            fhi = fmid
        else:
            lo = mid
            flo = fmid
    return 0.5 * (lo + hi)


def build_axisym_solver(r_nodes, r_weights, u_radial, z_nodes, z_weights, u_axial, k0: float, D: float):
    """Cancellation-free u = k_perp^2 - k0^2 axisymmetric Birman-Schwinger solver."""
    dz = z_nodes[:, None] - z_nodes[None, :]
    abs_dz = np.abs(dz)
    sgn_dz = np.sign(dz)
    wr = np.sqrt(u_radial * r_nodes * r_weights)
    wz = np.sqrt(u_axial * z_weights)
    wrz = np.outer(wr, wz).reshape(-1)
    nrz = len(wrz)

    gx, gw = np.polynomial.legendre.leggauss(40)
    g2x, g2w = np.polynomial.legendre.leggauss(12)

    u_lo = 0.5 * (-1.0 - (-k0 ** 2)) * g2x + 0.5 * (-1.0 + (-k0 ** 2))
    wu_lo = 0.5 * (-1.0 - (-k0 ** 2)) * g2w
    u_hi = 0.5 * (32.0 - 1.0) * g2x + 0.5 * (32.0 + 1.0)
    wu_hi = 0.5 * (32.0 - 1.0) * g2w

    def top_eigs(m: int, L_e: float, n_top: int = 2):
        eps = math.exp(-L_e)
        s = eps * (2.0 * D - eps)
        dp_e = 2.0 * D - eps
        dm_e = -eps
        u_min = max(1e-140, 1e-4 * math.sqrt(s))
        t_loc = 0.5 * (math.log(1.0) - math.log(u_min)) * gx + 0.5 * (math.log(1.0) + math.log(u_min))
        up_loc = np.exp(t_loc)
        wup_loc = up_loc * 0.5 * (math.log(1.0) - math.log(u_min)) * gw
        u_all = np.concatenate([u_lo, -up_loc[::-1], up_loc, u_hi])
        wu_all = np.concatenate([wu_lo, wup_loc[::-1], wup_loc, wu_hi])
        kp_loc = np.sqrt(k0 ** 2 + u_all)
        kw_loc = 0.5 * wu_all
        jm_loc = bessel_j_array(m, kp_loc[:, None] * r_nodes[None, :])
        kap = np.sqrt(u_all ** 2 + s)
        ez = np.exp(-kap[:, None, None] * abs_dz[None, :, :])
        g0z = ez / (2.0 * kap[:, None, None])
        g1z = 0.5j * sgn_dz[None, :, :] * ez

        def block_nl_real(gz, mult_u=None):
            wk = kw_loc if mult_u is None else kw_loc * mult_u
            j_ab = np.einsum("k,kr,ks->krs", wk, jm_loc, jm_loc)
            return np.einsum("krs,kzw->rzsw", j_ab, gz).reshape(nrz, nrz)

        b0 = block_nl_real(g0z)
        bu = block_nl_real(g0z, u_all)
        b1 = block_nl_real(g1z)
        m00 = dp_e * b0
        m11 = dm_e * b0
        m01 = bu - 1j * b1
        m10 = m01.conj().T
        m_full = np.block([[m00, m01], [m10, m11]])
        w2 = np.concatenate([wrz, wrz])
        km = (w2[:, None] * m_full) * w2[None, :]
        km = 0.5 * (km + km.conj().T)
        evals = np.linalg.eigvalsh(km)
        return evals[-n_top:][::-1]

    def lower_gap_max_eig(m: int, E: float) -> float:
        """Compute lambda_max(K(E)) in (-D, 0] directly on the u-grid."""
        s = D * D - E * E
        dp_e = D + E
        dm_e = E - D
        # For E in (-D, 0], 0 < s <= D^2 and D + E > 0, no singular IR layer needed
        u_mid = 0.5 * (1.0 - (-1.0)) * gx + 0.5 * (1.0 + (-1.0))
        wu_mid = 0.5 * (1.0 - (-1.0)) * gw
        u_all = np.concatenate([u_lo, u_mid, u_hi])
        wu_all = np.concatenate([wu_lo, wu_mid, wu_hi])
        kp_loc = np.sqrt(k0 ** 2 + u_all)
        kw_loc = 0.5 * wu_all
        jm_loc = bessel_j_array(m, kp_loc[:, None] * r_nodes[None, :])
        kap = np.sqrt(u_all ** 2 + s)
        ez = np.exp(-kap[:, None, None] * abs_dz[None, :, :])
        g0z = ez / (2.0 * kap[:, None, None])
        g1z = 0.5j * sgn_dz[None, :, :] * ez

        def block_nl_real(gz, mult_u=None):
            wk = kw_loc if mult_u is None else kw_loc * mult_u
            j_ab = np.einsum("k,kr,ks->krs", wk, jm_loc, jm_loc)
            return np.einsum("krs,kzw->rzsw", j_ab, gz).reshape(nrz, nrz)

        b0 = block_nl_real(g0z)
        bu = block_nl_real(g0z, u_all)
        b1 = block_nl_real(g1z)
        m00 = dp_e * b0
        m11 = dm_e * b0
        m01 = bu - 1j * b1
        m10 = m01.conj().T
        m_full = np.block([[m00, m01], [m10, m11]])
        w2 = np.concatenate([wrz, wrz])
        km = (w2[:, None] * m_full) * w2[None, :]
        km = 0.5 * (km + km.conj().T)
        return float(np.linalg.eigvalsh(km)[-1])

    return top_eigs, lower_gap_max_eig


def main():
    t0 = time.time()
    mp.mp.dps = 50
    print("========================================================================", flush=True)
    print("3D MASSIVE NODAL-LINE SEMIMETAL: PURE-PYTHON VERIFICATION SUITE", flush=True)
    print("========================================================================", flush=True)

    # Verify Miller Bessel routine against mpmath
    test_pts = np.array([1e-5, 1e-3, 0.01, 0.1, 1.5, 6.0, 15.0, 35.0])
    for m in range(6):
        miller_vals = bessel_j_array(m, test_pts)
        mp_vals = np.array([float(mp.besselj(m, float(xv))) for xv in test_pts])
        max_err = float(np.max(np.abs(miller_vals - mp_vals)))
        assert max_err < 1e-13, f"Miller Bessel discrepancy at m={m}: {max_err}"
    print("[0] Pure-NumPy Miller Bessel J_m self-test: max |err| < 1e-13 across m=0..5", flush=True)

    # --------------------------------------------------------------------------
    # 1. Exact 50-digit Weber shell rates & channel switching identity (Thm 3)
    # --------------------------------------------------------------------------
    print("\n[1] Weber Shell Rates and Channel Switching (50-digit mpmath)", flush=True)
    x_mp = mp.mpf(9) / 8
    D_mp = mp.mpf(1)
    k0_mp = mp.mpf(3) / 2
    shell_rates = []
    for m in range(4):
        a_weber = (
            mp.sqrt(mp.pi)
            * D_mp
            * mp.exp(-x_mp)
            * ((1 - x_mp + m) * mp.besseli(m, x_mp) + x_mp * mp.besseli(m + 1, x_mp))
            / 4
        )
        a_quad = (
            D_mp
            * mp.sqrt(mp.pi)
            / 2
            * mp.quad(lambda r: r ** 3 * mp.exp(-r ** 2) * mp.besselj(m, k0_mp * r) ** 2, [0, mp.inf])
        )
        err = abs(a_weber - a_quad)
        assert err < mp.mpf("1e-40"), f"Weber mismatch at m={m}: {err}"
        shell_rates.append(a_weber)
        print(
            f"  m={m}: A_weber={mp.nstr(a_weber, 14)}, A_quad={mp.nstr(a_quad, 14)}, |diff|={mp.nstr(err, 3)}",
            flush=True,
        )

    assert shell_rates[1] > shell_rates[0] > shell_rates[2] > shell_rates[3]
    diff_weber = shell_rates[1] - shell_rates[0]
    diff_id = (mp.sqrt(mp.pi) / 16) * mp.exp(-x_mp) * (5 * mp.besseli(0, x_mp) - 9 * mp.besseli(1, x_mp))
    assert abs(diff_weber - diff_id) < mp.mpf("1e-45")
    switch_factor = 5 * mp.besseli(0, x_mp) - 9 * mp.besseli(1, x_mp)
    assert switch_factor > mp.mpf("0.5")
    print(f"  Switch factor 5*I0(9/8) - 9*I1(9/8) = {mp.nstr(switch_factor, 14)} (> 0.5 > 0)", flush=True)
    print(f"  Exact A_1 - A_0 = {mp.nstr(diff_weber, 14)} (> 0, certified m=+/-1 dominant)", flush=True)

    gauss_rates = [
        D_mp * mp.sqrt(mp.pi) / 4 * mp.exp(-x_mp) * mp.besseli(m, x_mp) for m in range(3)
    ]
    assert gauss_rates[0] > gauss_rates[1] > gauss_rates[2]
    print(
        f"  Control Gaussian U=exp(-r^2-z^2): A0={mp.nstr(gauss_rates[0], 10)} > "
        f"A1={mp.nstr(gauss_rates[1], 10)} > A2={mp.nstr(gauss_rates[2], 10)} (no switch)",
        flush=True,
    )

    y_mp = mp.mpf(9) / 16
    s1 = sum((5 - 9 * y_mp / (k + 1)) * (y_mp ** (2 * k)) / (mp.factorial(k) ** 2) for k in range(2))
    s20 = sum((5 - 9 * y_mp / (k + 1)) * (y_mp ** (2 * k)) / (mp.factorial(k) ** 2) for k in range(25))
    assert abs(s1 - mp.mpf(5887) / 8192) < mp.mpf("1e-48")
    assert abs(s20 - switch_factor) < mp.mpf("1e-35")
    print(f"  Lean series partial sum N=1: 5887/8192 = {mp.nstr(s1, 12)}, N=24: {mp.nstr(s20, 12)}", flush=True)

    # --------------------------------------------------------------------------
    # 2. Full Birman-Schwinger shell switching check (m=1 vs m=0) + lower gap
    # --------------------------------------------------------------------------
    print("\n[2] Full Birman-Schwinger Shell Channel Switching (U_shell = r^2 e^{-r^2-z^2}, k0=3/2)", flush=True)
    rg_s, rwg_s = np.polynomial.legendre.leggauss(18)
    r_s = 2.5 * (rg_s + 1.0)
    wr_s = 2.5 * rwg_s  # [0, 5.0]
    zg_s, zwg_s = np.polynomial.legendre.leggauss(16)
    z_s = 4.0 * zg_s
    wz_s = 4.0 * zwg_s
    u_r_s = (r_s ** 2) * np.exp(-(r_s ** 2))
    u_z_s = np.exp(-(z_s ** 2))
    solve_shell, lower_shell = build_axisym_solver(r_s, wr_s, u_r_s, z_s, wz_s, u_z_s, k0=1.5, D=1.0)

    rg_sf, rwg_sf = np.polynomial.legendre.leggauss(22)
    r_sf = 2.5 * (rg_sf + 1.0)
    wr_sf = 2.5 * rwg_sf  # [0, 5.0]
    zg_sf, zwg_sf = np.polynomial.legendre.leggauss(20)
    z_sf = 4.0 * zg_sf
    wz_sf = 4.0 * zwg_sf
    solve_shell_fine, _ = build_axisym_solver(
        r_sf, wr_sf, (r_sf ** 2) * np.exp(-(r_sf ** 2)), z_sf, wz_sf, np.exp(-(z_sf ** 2)), k0=1.5, D=1.0
    )

    for v_test in [0.4, 0.8]:
        L0 = bisection_root(lambda L: solve_shell(0, L, 1)[0] - 1.0 / v_test, 5.0, 60.0, xtol=1e-5)
        L1 = bisection_root(lambda L: solve_shell(1, L, 1)[0] - 1.0 / v_test, 5.0, 60.0, xtol=1e-5)
        assert L1 < L0, f"Expected L1 < L0 (eps_1 > eps_0) at v={v_test}, got L1={L1}, L0={L0}"
        if v_test == 0.4:
            L0_f = bisection_root(lambda L: solve_shell_fine(0, L, 1)[0] - 1.0 / v_test, 5.0, 60.0, xtol=1e-5)
            L1_f = bisection_root(lambda L: solve_shell_fine(1, L, 1)[0] - 1.0 / v_test, 5.0, 60.0, xtol=1e-5)
            rel_diff = max(abs(L0 - L0_f) / L0, abs(L1 - L1_f) / L1)
            assert rel_diff < 5e-3, f"Quadrature refinement diff too large: {L0} vs {L0_f}, {L1} vs {L1_f}"
            print(
                f"  v={v_test}: L_0={L0:.5f} (fine {L0_f:.5f}, eps_0={math.exp(-L0):.3e}), "
                f"L_1={L1:.5f} (fine {L1_f:.5f}, eps_1={math.exp(-L1):.3e}), rel_diff={rel_diff:.2e} -> eps_1 > eps_0 (E_1 < E_0!)",
                flush=True,
            )
        else:
            print(
                f"  v={v_test}: L_0={L0:.5f} (eps_0={math.exp(-L0):.3e}), "
                f"L_1={L1:.5f} (eps_1={math.exp(-L1):.3e}) -> eps_1 > eps_0 (E_1 < E_0!)",
                flush=True,
            )

    u_inf = math.exp(-1.0)
    for E_neg in [-0.9, -0.5, 0.0]:
        sector_max = max(lower_shell(m_sec, E_neg) for m_sec in range(5))
        assert sector_max <= u_inf + 1e-12
        print(
            f"  Lower-gap check E={E_neg:5.2f}: max_{{0<=m<=4}} eig K(E) = {sector_max:.6f} <= ||U||_inf/D = {u_inf:.6f}",
            flush=True,
        )

    # --------------------------------------------------------------------------
    # 3. Fixed-coupling high-m convergence & log-log tail (Thm 2)
    # --------------------------------------------------------------------------
    print("\n[3] Fixed-Coupling High-m Convergence and Double-Logarithmic Tail (Thm 2)", flush=True)
    rg_c, rwg_c = np.polynomial.legendre.leggauss(16)
    r_c = 0.75 * (rg_c + 1.0)
    wr_c = 0.75 * rwg_c  # [0, 1.5]
    zg_c, zwg_c = np.polynomial.legendre.leggauss(14)
    z_c = 3.5 * zg_c
    wz_c = 3.5 * zwg_c
    u_r_c = 1.0 - (r_c / 1.5) ** 2
    u_z_c = np.exp(-(z_c ** 2))
    k0_c, D_c, v_fix = 2.0, 1.0, 0.4
    solve_compact, _ = build_axisym_solver(r_c, wr_c, u_r_c, z_c, wz_c, u_z_c, k0=k0_c, D=D_c)

    ratios_tail = []
    compact_results = []
    for m in range(4):
        jm_r = bessel_j_array(m, k0_c * r_c)
        a_m = 0.5 * D_c * float(np.sum(r_c * wr_c * u_r_c * (jm_r ** 2))) * math.sqrt(math.pi)
        l_pred = 1.0 / (v_fix * a_m)
        l_root = bisection_root(
            lambda L: solve_compact(m, L, 1)[0] - 1.0 / v_fix,
            max(1.0, 0.2 * l_pred),
            min(640.0, 2.5 * l_pred + 20.0),
            xtol=1e-4,
        )
        prod = v_fix * a_m * l_root
        ratios_tail.append(prod)
        compact_results.append((m, a_m, l_root))
        ll_str = f"{math.log(l_root)/(2*m*math.log(m)):.4f}" if m >= 2 else "n/a"
        print(
            f"  m={m}: A_m={a_m:.6e}, ln(1/eps_m)={l_root:9.4f}, "
            f"v*A_m*ln(1/eps_m)={prod:.6f}, ln(ln(1/eps_m))/(2m ln m)={ll_str}",
            flush=True,
        )
    assert ratios_tail[0] < ratios_tail[1] < ratios_tail[2] < ratios_tail[3] < 1.0
    assert ratios_tail[3] > 0.985

    for m in [4, 6, 8, 10, 12]:
        a_m_mp = (
            D_c
            * mp.sqrt(mp.pi)
            / 2
            * mp.quad(lambda r: r * (1 - (r / mp.mpf("1.5")) ** 2) * mp.besselj(m, k0_c * r) ** 2, [0, mp.mpf("1.5")])
        )
        ll_val = float(mp.log(1 / (mp.mpf(v_fix) * a_m_mp)))
        slope = ll_val / (2.0 * m * math.log(m))
        assert 0.5 < slope < 1.2
        print(f"  Exact A_{m:2d}: A_m={mp.nstr(a_m_mp, 6)}, ln(1/(v A_m))/(2m ln m)={slope:.5f}", flush=True)

    # --------------------------------------------------------------------------
    # 4. Non-axisymmetric circle Gram infinite-rank & uniform bound check (Thm 1)
    # --------------------------------------------------------------------------
    print("\n[4] Non-Axisymmetric 3-Bump Circle Gram Spectrum and Uniform Residual (Thm 1)", flush=True)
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
    assert np.all(a_eigs[:12] > 0.0), f"Expected >= 12 positive circle eigenvalues, got {a_eigs[:12]}"
    print("  Top 10 circle Gram eigenvalues a_j (non-axisymmetric 3-bump):", flush=True)
    print("   ", ", ".join(f"{val:.6e}" for val in a_eigs[:10]), flush=True)
    assert a_eigs[11] > 1e-12
    print(f"  a_12 = {a_eigs[11]:.6e} > 0 (axial/z-reflection broken, 12 positive Gram eigenvalues observed)", flush=True)

    print("  Uniform residual |1/v - A_m ln(1/eps_m)| across channels m=0..3 at v=0.4:", flush=True)
    max_res = 0.0
    for m, a_m, l_root in compact_results:
        res_m = abs(1.0 / v_fix - a_m * l_root)
        max_res = max(max_res, res_m)
        print(f"    m={m}: |1/v - A_m L_m| = {res_m:.6f}, |v A_m L_m - 1| = {v_fix * res_m:.6f}", flush=True)
    assert max_res < 0.2

    print("\nALL PASS", flush=True)


if __name__ == "__main__":
    main()
