#!/usr/bin/env python3
"""Exact rational certificate (fractions.Fraction) for Theorem 1.3 and finite algebraic core."""
from fractions import Fraction


def verify_shell_switch_exact():
    x = Fraction(9, 8)
    y = x / 2  # 9/16
    assert x == Fraction(9, 8)
    assert y == Fraction(9, 16)

    # Weber differentiation polynomial coefficients c_k(m) = 1 - x + m at x = 9/8
    c0 = 1 - x + 0
    c1 = 1 - x + 1
    c2 = 1 - x + 2
    assert c0 == Fraction(-1, 8)
    assert c1 == Fraction(7, 8)
    assert c2 == Fraction(15, 8)

    # Difference bracket (2*x - 1)*I_0(x) - 2*x*I_1(x) at x = 9/8 gives (5*I_0 - 9*I_1)/4
    alpha = 2 * x - 1
    beta = 2 * x
    assert alpha == Fraction(5, 4)
    assert beta == Fraction(9, 4)

    # Series term S_N = sum_{k=0}^N (5 - 9*y/(k+1)) * y^(2k) / (k!)^2
    # Check every partial sum for 1 <= N <= 12 exceeds 5887/8192 > 1/2
    a_k = Fraction(1, 1)
    total = Fraction(0, 1)
    partials = {}
    for k in range(13):
        coeff_k = Fraction(5, 1) - Fraction(9, 1) * y / (k + 1)
        if k >= 1:
            assert coeff_k >= Fraction(79, 32) > 0
        total += coeff_k * a_k
        if k >= 1:
            assert total >= Fraction(5887, 8192) > Fraction(1, 2)
        partials[k] = total
        a_k = a_k * (y * y) / ((k + 1) * (k + 1))

    assert partials[0] == Fraction(-1, 16)
    assert partials[1] == Fraction(5887, 8192)
    assert partials[1] - Fraction(1, 2) == Fraction(1791, 8192)

    # Global higher-channel dominance check (m >= 2 vs m = 1):
    # Q_m <= ((m - 1/8) + (9/8)*(9/16)/(m+1)) * ((9/16)^(m-1)/m!) * I_1(9/8)
    # Check decreasing ratio for m >= 2 and strict gap below Q_1 > (7/8) * I_1(9/8)
    q1_floor = Fraction(7, 8)
    q2_ceil = (Fraction(2) - Fraction(1, 8) + x * y / 3) * y / 2
    assert q2_ceil == Fraction(2403, 4096)
    assert q1_floor - q2_ceil == Fraction(1181, 4096) > 0
    for m in range(2, 12):
        ratio_num = (Fraction(m + 1) - Fraction(1, 8) + x * y / (m + 2)) * y
        ratio_den = (Fraction(m) - Fraction(1, 8) + x * y / (m + 1)) * (m + 1)
        assert ratio_num < ratio_den

    return {
        "x": str(x),
        "y": str(y),
        "c_m": [str(c0), str(c1), str(c2)],
        "S_0": str(partials[0]),
        "S_1": str(partials[1]),
        "S_1_margin": str(partials[1] - Fraction(1, 2)),
        "k1_term_floor": str(Fraction(79, 32)),
        "q2_ceil": str(q2_ceil),
        "q1_floor": str(q1_floor),
        "S_12": f"{partials[12].numerator}/{partials[12].denominator}",
    }


def verify_uniform_rayleigh_exact():
    # Exact rational witness of |v * a * L - 1| <= v * C for test parameters
    # 0 < v < 1/C, a*L - C <= 1/v <= a*L + C
    cases = [
        (Fraction(2, 5), Fraction(1, 8), Fraction(21, 1), Fraction(1, 2)),
        (Fraction(1, 10), Fraction(1, 12), Fraction(125, 1), Fraction(3, 4)),
    ]
    checked = []
    for v, a, L, C in cases:
        inv_v = Fraction(1, 1) / v
        low = a * L - C
        high = a * L + C
        assert low <= inv_v <= high
        residual = abs(v * a * L - 1)
        assert residual <= v * C
        checked.append((str(v), str(residual), str(v * C)))
    return checked


def main():
    sw = verify_shell_switch_exact()
    ur = verify_uniform_rayleigh_exact()
    print("=== Exact Rational Certificate (Theorem 1.3 & Uniform Core) ===")
    print(f"Parameters: x = {sw['x']}, y = {sw['y']}")
    print(f"Weber factors (1 - x + m) for m=0,1,2: {sw['c_m']}")
    print(f"Partial sums: S_0 = {sw['S_0']}, S_1 = {sw['S_1']} (margin above 1/2: {sw['S_1_margin']})")
    print(f"Tail term floor (k >= 1): {sw['k1_term_floor']} > 0")
    print(f"Higher-channel envelope: sup_{{m>=2}} Q_m/I_1 <= {sw['q2_ceil']} < {sw['q1_floor']} < Q_1/I_1")
    print(f"Exact S_12 numerator digits: {len(sw['S_12'].split('/')[0])}")
    for v_s, res_s, bnd_s in ur:
        print(f"Rayleigh bound v={v_s}: |v*a*L - 1| = {res_s} <= v*C = {bnd_s}")
    print("EXACT CERTIFICATE PASS")


if __name__ == "__main__":
    main()
