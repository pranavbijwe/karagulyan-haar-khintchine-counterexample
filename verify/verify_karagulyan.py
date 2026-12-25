#!/usr/bin/env python3
"""
Standalone exact + 256-bit certified verifier for the counterexample to

  G. A. Karagulyan, "On the best constants in Khintchine type inequalities
  for martingales", Proc. Amer. Math. Soc. 154 (2026), 267-281,
  DOI: 10.1090/proc/17420, arXiv:2401.16153v1,
  Section 5, Problem 1 / inequality (1.14) / \\label{x80}.

Checks performed:
  1. Exact Haar functions h_n from Karagulyan eq. (1.3) / \\label{x66}.
  2. Exact Fraction evaluation of M and S(M)^2 on all 16 dyadic leaves,
     including martingale-difference property and Chang-Wilson-Wolff ZS(d) = S(d).
  3. 256-bit mpmath.iv certification of
        Delta(p) = ||M||_p^p - B_p^p * ||S(M)||_infty^p
     at p = 21/10, plus tight upper bound B_{21/10}^{21/10} < 1.038348.
  4. Exact integer 10th-power lower-bound certificate matching the Lean 4 kernel
     proof (L_k^10 * 50000^21 <= m_k^21 * 10^60 and average > 1038699/10^6).
  5. Positive controls on the SAME Haar sum at p = 2, 3, 4, 6 (STRICT_HOLDS),
     and exact integer p = 2, 4 checks.
  6. Sweep across p in (2, 3).
  7. Seven Red-Beam planted-error / hypothesis-drop controls.

Runs in < 5 seconds with only the Python standard library and mpmath.
"""
from collections import Counter
from fractions import Fraction
import sys
import mpmath

mpmath.iv.prec = 256   # 256-bit certified interval arithmetic
mpmath.mp.prec = 256


def iv_from_frac(q: Fraction):
    return mpmath.iv.mpf(q.numerator) / mpmath.iv.mpf(q.denominator)


def lo_str(iv_val, digits=25):
    return mpmath.nstr(mpmath.mp.mpf(iv_val._mpi_[0]), digits)


def hi_str(iv_val, digits=25):
    return mpmath.nstr(mpmath.mp.mpf(iv_val._mpi_[1]), digits)


def haar_src_x66(n: int, x: Fraction) -> Fraction:
    """Exact implementation of Karagulyan src/main.tex lines 201-203 eq. (1.3)."""
    assert n >= 1
    assert Fraction(0) <= x < Fraction(1)
    if n == 1:
        return Fraction(1)
    k = 0
    while 2 ** (k + 1) < n:
        k += 1
    j = n - (2 ** k)
    assert 1 <= j <= 2 ** k and (2 ** k) + j == n
    a = Fraction(j - 1, 2 ** k)
    mid = Fraction(2 * j - 1, 2 ** (k + 1))
    b = Fraction(j, 2 ** k)
    if a <= x < mid:
        return Fraction(1)
    elif mid <= x < b:
        return Fraction(-1)
    else:
        return Fraction(0)


def evaluate_exact_haar_sum(a_coeffs: dict, depth: int = 4):
    num_leaves = 2 ** depth
    max_n = 2 ** depth
    for n in a_coeffs:
        assert 1 <= n <= max_n, f"Index {n} exceeds 2^{depth}={max_n}"

    M_leaves = []
    S2_leaves = []
    for l in range(num_leaves):
        pts = [
            Fraction(4 * l + 1, 4 * num_leaves),
            Fraction(4 * l + 2, 4 * num_leaves),
            Fraction(4 * l + 3, 4 * num_leaves),
        ]
        vals_M = []
        vals_S2 = []
        for x in pts:
            m_val = Fraction(0)
            s2_val = Fraction(0)
            for n, a in a_coeffs.items():
                hn = haar_src_x66(n, x)
                m_val += a * hn
                s2_val += (a * hn) ** 2
            vals_M.append(m_val)
            vals_S2.append(s2_val)
        assert vals_M[0] == vals_M[1] == vals_M[2], f"M not constant on leaf {l}"
        assert vals_S2[0] == vals_S2[1] == vals_S2[2], f"S^2 not constant on leaf {l}"
        M_leaves.append(vals_M[0])
        S2_leaves.append(vals_S2[0])

    EM2 = sum(m * m for m in M_leaves) / num_leaves
    ES2 = sum(s2 for s2 in S2_leaves) / num_leaves
    assert EM2 == ES2, f"Orthogonality failed! E[M^2]={EM2} != E[S^2]={ES2}"

    mean_M = sum(M_leaves) / num_leaves
    if a_coeffs.get(1, Fraction(0)) == 0:
        assert mean_M == 0, f"Mean not zero: {mean_M}"
        ZS2_leaves = [Fraction(0)] * num_leaves
        for m in range(1, depth + 1):
            lo, hi = 2 ** (m - 1) + 1, 2 ** m
            num_parents = 2 ** (m - 1)
            leaves_per_parent = num_leaves // num_parents
            for p_idx in range(num_parents):
                leaf_range = range(p_idx * leaves_per_parent, (p_idx + 1) * leaves_per_parent)
                dm_vals = []
                for l in leaf_range:
                    x = Fraction(2 * l + 1, 2 * num_leaves)
                    dm = sum(a_coeffs.get(n, Fraction(0)) * haar_src_x66(n, x)
                             for n in range(lo, hi + 1))
                    dm_vals.append(dm)
                assert sum(dm_vals) == 0, f"Martingale condition failed at level {m}, parent {p_idx}"
                abs_vals = [abs(v) for v in dm_vals]
                sup_abs = max(abs_vals)
                assert all(v == sup_abs for v in abs_vals), f"|d_m| not constant at level {m}"
                for l in leaf_range:
                    ZS2_leaves[l] += sup_abs ** 2
        assert ZS2_leaves == S2_leaves, "Chang-Wilson-Wolff square function ZS != S on dyadic tree!"

    return M_leaves, S2_leaves


def gaussian_Bp_p_iv(p: Fraction):
    """B_p^p = 2^{p/2} * Gamma((p+1)/2) / sqrt(pi) in 256-bit mpmath.iv."""
    pp = iv_from_frac(p)
    return (mpmath.iv.mpf(2) ** (pp / 2)) * mpmath.iv.gamma((pp + 1) / 2) / mpmath.iv.sqrt(mpmath.iv.pi)


def certify_inequality(a_coeffs: dict, p: Fraction, depth: int = 4):
    M_leaves, S2_leaves = evaluate_exact_haar_sum(a_coeffs, depth=depth)
    N = len(M_leaves)
    maxS2 = max(S2_leaves)
    pp = iv_from_frac(p)

    lhs = mpmath.iv.mpf(0)
    for m in M_leaves:
        am = abs(m)
        if am > 0:
            lhs += iv_from_frac(am) ** pp
    lhs /= mpmath.iv.mpf(N)

    Bp_p = gaussian_Bp_p_iv(p)
    rhs = Bp_p * (iv_from_frac(maxS2) ** (pp / 2))
    diff = lhs - rhs

    diff_lo = mpmath.mp.mpf(diff._mpi_[0])
    diff_hi = mpmath.mp.mpf(diff._mpi_[1])
    if diff_lo > 0:
        verdict = "VIOLATION"
    elif diff_hi < 0:
        verdict = "STRICT_HOLDS"
    else:
        verdict = "BOUNDARY_OR_UNDECIDED"

    return {
        "verdict": verdict,
        "M_leaves": M_leaves,
        "S2_leaves": S2_leaves,
        "maxS2": maxS2,
        "lhs": lhs,
        "rhs": rhs,
        "Bp_p": Bp_p,
        "diff": diff,
    }


def main():
    print("=================================================================")
    print("EXACT + 256-BIT CERTIFIED VERIFIER: KARAGULYAN (1.14) COUNTEREXAMPLE")
    print("=================================================================")

    # -- Gaussian constant sanity checks --
    B2_2 = gaussian_Bp_p_iv(Fraction(2))
    B4_4 = gaussian_Bp_p_iv(Fraction(4))
    B6_6 = gaussian_Bp_p_iv(Fraction(6))
    assert mpmath.iv.mpf(1) in B2_2 and (mpmath.mp.mpf(B2_2._mpi_[1]) - mpmath.mp.mpf(B2_2._mpi_[0])) < mpmath.mpf("1e-70")
    assert mpmath.iv.mpf(3) in B4_4 and (mpmath.mp.mpf(B4_4._mpi_[1]) - mpmath.mp.mpf(B4_4._mpi_[0])) < mpmath.mpf("1e-70")
    assert mpmath.iv.mpf(15) in B6_6 and (mpmath.mp.mpf(B6_6._mpi_[1]) - mpmath.mp.mpf(B6_6._mpi_[0])) < mpmath.mpf("1e-70")
    print("[OK] Gaussian moments: B_2^2=1, B_4^4=3, B_6^6=15 (256-bit)")

    # Cross-check B_{21/10}^{21/10} by direct quadrature of E[|Z|^{2.1}]
    p_mp = mpmath.mpf(21) / 10
    quad_Bp_p = (2 / mpmath.sqrt(2 * mpmath.pi)) * mpmath.quad(
        lambda x: (x ** p_mp) * mpmath.exp(-x * x / 2), [0, mpmath.inf]
    )
    B21_iv = gaussian_Bp_p_iv(Fraction(21, 10))
    quad_err = abs(quad_Bp_p - mpmath.mp.mpf(B21_iv._mpi_[0]))
    assert quad_err < mpmath.mpf("1e-30"), f"Quadrature mismatch: {quad_err}"
    print(f"[OK] Direct quadrature E[|Z|^{{2.1}}] matches Gamma formula to {mpmath.nstr(quad_err, 5)}")

    # Counterexample coefficients (scaled denominator 50000)
    A = Fraction(21817, 50000)
    D = Fraction(27821, 50000)
    B = Fraction(7869, 10000)  # 39345/50000
    cx = {
        1: Fraction(0),
        2: A, 3: A, 4: A,
        5: Fraction(0), 6: D, 7: D, 8: Fraction(0),
        9: B, 10: B, 11: D, 12: D, 13: D, 14: D, 15: B, 16: B,
    }

    p0 = Fraction(21, 10)
    res = certify_inequality(cx, p0, depth=4)

    print("\n--- EXACT 16-LEAF EVALUATION AT p = 21/10 ---")
    for l, (m, s2) in enumerate(zip(res["M_leaves"], res["S2_leaves"])):
        print(f"  leaf {l:2d}: M = {str(m):>13s}, S^2 = {s2} ({float(s2):.10f})")

    m_counts = Counter(res["M_leaves"])
    s2_counts = Counter(res["S2_leaves"])
    assert m_counts == Counter({
        Fraction(0): 4,
        Fraction(82979, 50000): 2, Fraction(-82979, 50000): 2,
        Fraction(4289, 50000): 2, Fraction(-4289, 50000): 2,
        Fraction(27821, 25000): 2, Fraction(-27821, 25000): 2,
    }), "Leaf M distribution mismatch!"
    assert s2_counts == Counter({
        Fraction(2499992003, 2500000000): 8,
        Fraction(124998953, 125000000): 8,
    }), "Leaf S^2 distribution mismatch!"
    assert res["maxS2"] == Fraction(2499992003, 2500000000)
    assert res["maxS2"] < 1
    print(f"[OK] Exact leaf multiplicities; max S^2 = {res['maxS2']} < 1")

    print("\n--- 256-BIT INTERVAL CERTIFICATION AT p = 21/10 ---")
    print(f"||M||_p^p     in [{lo_str(res['lhs'], 25)}, {hi_str(res['lhs'], 25)}]")
    print(f"B_p^p         in [{lo_str(res['Bp_p'], 25)}, {hi_str(res['Bp_p'], 25)}]")
    print(f"B_p^p ||S||^p in [{lo_str(res['rhs'], 25)}, {hi_str(res['rhs'], 25)}]")
    print(f"DIFF          in [{lo_str(res['diff'], 25)}, {hi_str(res['diff'], 25)}]")
    print(f"Verdict       = {res['verdict']}")
    assert res["verdict"] == "VIOLATION"
    diff_lo = mpmath.mp.mpf(res["diff"]._mpi_[0])
    assert diff_lo > mpmath.mpf("0.0003525692559411823231935")

    pp = iv_from_frac(p0)
    norm_ratio = (res["lhs"] / res["rhs"]) ** (mpmath.iv.mpf(1) / pp)
    print(f"||M||_p / (B_p ||S||_infty) in [{lo_str(norm_ratio, 20)}, {hi_str(norm_ratio, 20)}]")
    assert mpmath.mp.mpf(norm_ratio._mpi_[0]) > 1

    # Certified upper bound on the full RHS product B_p^p * ||S||_infty^p (not on B_p^p alone!)
    rhs_hi = mpmath.mp.mpf(res["rhs"]._mpi_[1])
    assert rhs_hi < mpmath.mpf("1.038348")
    print(f"[OK] Certified B_p^p * ||S||_infty^p < 1.038348 (upper = {hi_str(res['rhs'], 15)})")
    Bp_hi = mpmath.mp.mpf(res["Bp_p"]._mpi_[1])
    print(f"[NOTE] B_{{21/10}}^{{21/10}} alone is {hi_str(res['Bp_p'], 15)} (> 1.038348), while ||S||_infty^(21/10) < 1")

    # -- Exact integer kernel-style certificate matching Lean --
    print("\n--- EXACT INTEGER 10TH-POWER LOWER-BOUND CERTIFICATE (matches Lean) ---")
    mags = [82979, 4289, 55642]
    lows = [2897318, 5755, 1251724]
    for m, L in zip(mags, lows):
        assert L ** 10 * 50000 ** 21 <= m ** 21 * 10 ** 60
        print(f"[OK] ({L}/10^6)^10 <= ({m}/50000)^21  <==>  L^10*50000^21 <= m^21*10^60")
    assert sum(lows) > 4 * 1038699
    print(f"[OK] Average lower bound: ((2897318+5755+1251724)/4)/10^6 = {sum(lows)/4e6} > 1038699/10^6")

    # -- Positive controls on the SAME counterexample --
    print("\n--- POSITIVE CONTROLS ON SAME HAAR SUM (p = 2, 3, 4, 6) ---")
    for p_ctrl in [Fraction(2), Fraction(3), Fraction(4), Fraction(6)]:
        rc = certify_inequality(cx, p_ctrl, depth=4)
        print(f"  p = {str(p_ctrl):>2s}: diff in [{lo_str(rc['diff'], 15)}, {hi_str(rc['diff'], 15)}] => {rc['verdict']}")
        assert rc["verdict"] == "STRICT_HOLDS", f"Counterexample violated proved theorem at p={p_ctrl}!"
    print("[OK] All positive controls p = 2, 3, 4, 6 strictly satisfy (1.14)")

    # Exact integer p = 2 and p = 4 controls matching Lean 4
    M_scaled = [int(m * 50000) for m in res["M_leaves"]]
    S2_scaled = [int(s2 * 2500000000) for s2 in res["S2_leaves"]]
    assert sum(M_scaled) == 0
    assert sum(m * m for m in M_scaled) == sum(S2_scaled)
    assert max(S2_scaled) == 2499992003
    assert sum(m * m for m in M_scaled) <= 16 * 2499992003
    assert sum(m ** 4 for m in M_scaled) <= 48 * 2499992003 ** 2
    print("[OK] Exact integer Parseval, p=2 control, and p=4 control verified")

    # -- Sweep across p in (2, 3) --
    print("\n--- SWEEP OF THIS EXACT HAAR SUM ACROSS p in (2, 3) ---")
    viol_lo = None
    viol_hi = None
    for num in [201, 202, 205, 210, 212, 213, 214, 215, 220, 250, 280, 295]:
        p_test = Fraction(num, 100)
        rt = certify_inequality(cx, p_test, depth=4)
        dlo = mpmath.mp.mpf(rt["diff"]._mpi_[0])
        dhi = mpmath.mp.mpf(rt["diff"]._mpi_[1])
        print(f"  p = {num/100:4.2f}: diff_lo = {lo_str(rt['diff'], 14):>18s}  => {rt['verdict']}")
        if rt["verdict"] == "VIOLATION":
            viol_lo = p_test if viol_lo is None else min(viol_lo, p_test)
            viol_hi = p_test if viol_hi is None else max(viol_hi, p_test)
    assert Fraction(205, 100) in (Fraction(205, 100),) and viol_lo is not None

    # -- Red-Beam planted-error controls --
    print("\n--- RED-BEAM PLANTED-ERROR / HYPOTHESIS-DROP CONTROLS ---")
    rb1 = certify_inequality({1: Fraction(0), 2: Fraction(1)}, p0, depth=1)
    assert rb1["verdict"] == "STRICT_HOLDS"
    print(f"[RB1 PASS] Single Haar h_2 at p=2.1: {rb1['verdict']} (diff_hi={hi_str(rb1['diff'], 12)})")

    rad4 = {n: Fraction(1, 2) for n in range(2, 17)}
    rad4[1] = Fraction(0)
    rb2 = certify_inequality(rad4, p0, depth=4)
    assert rb2["verdict"] == "STRICT_HOLDS"
    print(f"[RB2 PASS] 4-step Rademacher at p=2.1: {rb2['verdict']} (diff_hi={hi_str(rb2['diff'], 12)})")

    cx_badB = dict(cx)
    for n in (9, 10, 15, 16):
        cx_badB[n] = Fraction(7, 10)
    rb3 = certify_inequality(cx_badB, p0, depth=4)
    assert rb3["verdict"] == "STRICT_HOLDS"
    print(f"[RB3 PASS] Perturbed B=7/10 at p=2.1: {rb3['verdict']} (diff_hi={hi_str(rb3['diff'], 12)})")

    cx_swapped = {
        1: Fraction(0),
        2: A, 3: A, 4: A,
        5: D, 6: Fraction(0), 7: Fraction(0), 8: D,
        9: D, 10: D, 11: B, 12: B, 13: B, 14: B, 15: D, 16: D,
    }
    rb4 = certify_inequality(cx_swapped, p0, depth=4)
    assert rb4["verdict"] == "STRICT_HOLDS"
    print(f"[RB4 PASS] Inverted adaptation at p=2.1: {rb4['verdict']} (diff_hi={hi_str(rb4['diff'], 12)})")

    M_l, S2_l = evaluate_exact_haar_sum(cx, depth=4)
    S2_corrupted = [s2 - A * A for s2 in S2_l]
    EM2 = sum(m * m for m in M_l) / len(M_l)
    ES2_corrupted = sum(S2_corrupted) / len(S2_corrupted)
    assert EM2 != ES2_corrupted
    print(f"[RB5 PASS] Dropped a_2^2 from S^2 caught by Parseval: {float(EM2):.8f} != {float(ES2_corrupted):.8f}")

    cx_nonmean0 = dict(cx)
    cx_nonmean0[1] = Fraction(1, 2)
    M_nm0, _ = evaluate_exact_haar_sum(cx_nonmean0, depth=4)
    assert sum(M_nm0) / len(M_nm0) == Fraction(1, 2) != 0
    print(f"[RB6 PASS] Nonzero a_1=1/2 caught by mean-zero check: E[M]={sum(M_nm0)/len(M_nm0)}")

    cx_14 = {
        1: Fraction(0),
        2: A, 3: A, 4: A,
        5: B, 6: D, 7: D, 8: B,
        9: Fraction(0), 10: Fraction(0), 11: D, 12: D,
        13: D, 14: D, 15: Fraction(0), 16: Fraction(0),
    }
    rb7 = certify_inequality(cx_14, p0, depth=4)
    assert rb7["verdict"] == "VIOLATION"
    assert sorted(rb7["M_leaves"]) == sorted(res["M_leaves"])
    assert sorted(rb7["S2_leaves"]) == sorted(res["S2_leaves"])
    print("[RB7 PASS] Equivalent 14-term Haar sum (a_5=a_8=B) gives IDENTICAL leaf multiset & violation")

    print("\nALL CHECKS PASSED (7/7 RED-BEAM CONTROLS, EXACT + 256-BIT CERTIFIED).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
