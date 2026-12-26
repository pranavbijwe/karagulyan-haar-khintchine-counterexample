# Certified Disproof of Karagulyan (2026), Problem 1 / Inequality (1.14) at p = 21/10

**Author:** Pranav Bijwe (MIT License, `LICENSE`)

## Main Result

We disprove **Section 5, Problem 1** and **inequality (1.14)** (`\label{x80}`) of Grigori A. Karagulyan, *On the best constants in Khintchine type inequalities for martingales*, *Proc. Amer. Math. Soc.* **154** (2026), 267–281, `DOI: 10.1090/proc/17420`, `arXiv:2401.16153v1`.

An explicit 4-level mean-zero rational Haar sum $`M = \sum_{n=2}^{16} a_n h_n`$ (with $`a_1 = 0`$ and exact rational coefficients below) satisfies, at $`p = 21/10 \in (2,3)`$,

```math
\|M\|_p^p - B_p^p\,\|S(M)\|_\infty^p \;\ge\; 0.0003525692559411823231935 \;>\; 0,
\qquad
B_p = 2^{1/2}\left(\frac{\Gamma((p+1)/2)}{\sqrt{\pi}}\right)^{1/p},
```

where $`S(M)^2 = \sum_{n=2}^{16} a_n^2 h_n^2`$. Thus inequality (1.14) fails for $`2 < p < 3`$, settling Problem 1 in the negative. Grouped by dyadic levels, the same object is a mean-zero discrete martingale-difference sequence with $`\mathfrak{S}(d) = S(d)`$, so the proposed $`2<p<3`$ extension of the general martingale inequality (1.13) (`\label{x58}`) is also false. At $`p = 21/10`$ this gives strictly

```math
A_p = A_p(\mathrm{Haar}) > B_p = \|Z\|_p.
```

**Important scope note.** Theorem 1.1 (`\label{T1}`), which states $`A_{p,n} = A_{p,n}(\mathrm{Haar})`$ for all $`p > 2`$, is **not** disproved and remains true. The counterexample establishes that inequality (1.14) / Problem 1 and its general counterpart (1.13) fail in $`2 < p < 3`$.

## Exact Counterexample

Common denominator $`D = 50000`$: $`A = 21817`$, $`B = 27821`$, $`C = 39345 = 5 \cdot 7869`$. All unlisted coefficients are zero.

| Coefficient index $`n`$ | Exact value $`a_n`$ | Scaled integer |
| --- | --- | --- |
| 1 | 0 | 0 |
| 2, 3, 4 | $`21817/50000`$ | A |
| 5 | 0 | 0 |
| 6, 7 | $`27821/50000`$ | B |
| 8 | 0 | 0 |
| 9, 10 | $`7869/10000 = 39345/50000`$ | C |
| 11, 12, 13, 14 | $`27821/50000`$ | B |
| 15, 16 | $`7869/10000 = 39345/50000`$ | C |

Equivalent 14-term shift: set $`a_5 = a_8 = 7869/10000`$ and $`a_9 = a_{10} = a_{15} = a_{16} = 0`$; the leaf multiset and violation are identical (verified `[RB7]`).

## Exact 16-Leaf Summary

On the 16 dyadic leaves of length $`1/16`$:

- Exact scaled Haar values: $`M_{\mathrm{scaled}}`$ takes $`82979`$ and $`4289`$ four times each (two positive, two negative), $`55642`$ four times (two positive, two negative), and $`0`$ four times. Hence the magnitudes $`|M|`$ are $`0`$ and each of $`82979/50000`$, $`4289/50000`$, $`27821/25000`$, each on exactly 4 leaves.
- Exact square function: $`S^2 = 2499992003/2500000000`$ on 8 leaves and $`S^2 = 124998953/125000000`$ on 8 leaves, so

```math
\|S(M)\|_\infty^2 = \frac{2499992003}{2500000000} < 1,
\qquad \|S(M)\|_\infty < 1.
```

- Exact identities: $`\sum_i M_{\mathrm{scaled}}(i) = 0`$; Parseval $`\sum_i M_{\mathrm{scaled}}(i)^2 = \sum_i S^2_{\mathrm{scaled}}(i) = 39999768504`$; every level's conditional expectation vanishes on every parent dyadic block.

## Two Independent Certificates at p = 21/10

1. **Kernel-checked exact integer certificate (Lean 4.37.1, zero Mathlib).** With $`L_i = 2897318`$ on leaves of magnitude $`82979/50000`$, $`L_i = 5755`$ on leaves of magnitude $`4289/50000`$, $`L_i = 1251724`$ on leaves of magnitude $`27821/25000`$, and $`L_i = 0`$ on zero leaves, Lean's kernel verifies on every leaf

```math
L_i^{10}\cdot 50000^{21} \le m_i^{21}\cdot 10^{60}
\quad\Longleftrightarrow\quad
\left(\frac{L_i}{10^6}\right)^{10} \le \left(\frac{m_i}{50000}\right)^{21},
\qquad m_i = |M_{\mathrm{scaled}}(i)|,
```

and verifies the exact average

```math
\frac{1}{16}\sum_i \frac{L_i}{10^6} = \frac{16619188}{16\cdot 10^6} = 1.03869925 > \frac{1038699}{10^6} > \frac{1038348}{10^6}.
```

Hence $`\|M\|_{21/10}^{21/10} \ge 1.03869925`$ is kernel-verified.

2. **256-bit interval certificate (`mpmath.iv`).** `verify/verify_karagulyan.py` certifies

```math
\|M\|_p^p \in [1.038699639520790677210848,\; 1.038699639520790677210848],
```

```math
B_p^p\,\|S(M)\|_\infty^p \in [1.038347070264849494887654,\; 1.038347070264849494887654] < 1.038348,
```

```math
\Delta(21/10) := \|M\|_p^p - B_p^p\,\|S(M)\|_\infty^p
\in [0.0003525692559411823231935095,\; 0.0003525692559411823231935095] > 0.
```

Note on arithmetic: $`B_{21/10}^{21/10} \approx 1.0383505578`$ itself is slightly above $`1.038348`$; the certified bound $`1.038348`$ is on the full right-hand side product $`B_{21/10}^{21/10}\|S(M)\|_\infty^{21/10} \approx 1.0383470703`$ (using $`\|S(M)\|_\infty < 1`$ from Lean). The comparison $`1.03869925 > 1.038348 > \text{RHS}`$ is clean and exact.

## Violation Window and Positive Controls

- **Violation window:** the same Haar sum violates (1.14) throughout $`p \in [2.01, 2.13]`$, peaking near $`p = 2.05`$ (certified $`\Delta(2.01) \approx +1.142\times 10^{-4}`$, $`\Delta(2.05) \approx +4.033\times 10^{-4}`$, $`\Delta(2.10) \approx +3.526\times 10^{-4}`$, $`\Delta(2.13) \approx +9.501\times 10^{-5}`$), and strictly satisfies (1.14) for $`p \ge 2.14`$.
- **Positive controls on the same Haar sum:** at $`p = 2, 3, 4, 6`$ the certified differences are strictly negative (`STRICT_HOLDS`): $`\Delta(2) \approx -2.589\times 10^{-6}`$, $`\Delta(3) \approx -0.108359`$, $`\Delta(4) \approx -0.720138`$, $`\Delta(6) \approx -9.301918`$. The $`p = 2`$ and $`p = 4`$ controls are also exact integer identities in Lean: $`\sum M_{\mathrm{scaled}}^2 = 39999768504 \le 16\cdot 2499992003`$ and $`\sum M_{\mathrm{scaled}}^4 = 227984250691739707272 \le 48\cdot 2499992003^2`$.
- **Red-Beam controls:** 7/7 pass, including two hypothesis-drop checks (dropped $`a_2^2`$ caught by Parseval; nonzero $`a_1`$ caught by zero mean), perturbed/inverted counterexamples, single Haar $`h_2`$, 4-step Rademacher, and the equivalent 14-term shift.

## Verification

| Check | Command / file | Result |
| --- | --- | --- |
| Exact `Fraction` + 256-bit `mpmath.iv` verifier | `python3 verify/verify_karagulyan.py` | PASS (about 0.2 s, 7/7 Red-Beam controls) |
| Standalone Lean 4.37.1 kernel check (zero Mathlib) | `lean lean/KaragulyanHaarCounterexample.lean` | PASS (36 theorems, 0 warnings, about 1.5 s) |
| Strict Lean audit (forbidden tokens, `autoImplicit`, exhaustive axioms) | `python3 verify/audit_lean.py lean/KaragulyanHaarCounterexample.lean --strict-warnings --require-autoimplicit-false` | PASS (0 warnings, no uninhabited structures) |
| One-command replay | `bash verify/replay.sh` | exit 0 iff all pass |

### Scope of Lean 4 Formalization

- **Formally kernel-checked in Lean 4 (`lean/KaragulyanHaarCounterexample.lean`, zero Mathlib, 36 theorems):** Explicitly defines the scaled rational coefficients `coeff` (`Den = 50000`) and the 4-level dyadic Haar system `h` on `Fin 16`, and kernel-checks `M_leaf_table`, `S2_leaf_table`, zero mean (`M_sum_zero`), vanishing conditional expectations on all parent dyadic blocks at levels 1–4 (`martingale_lvl1`..`martingale_lvl4`), exact $`L^2`$ Parseval (`parseval`, `M_sq_sum_exact`), exact leaf multiplicities (`M_mag_count_*`, `S2_count_*`), the supremum bound $`S^2 \le 2499992003/50000^2 < 1`$ (`S2_le_max`, `S2_lt_Den_sq`, `S2_max_attained`), all leafwise cleared-denominator 10th-power inequalities $`L_i^{10} \cdot 50000^{21} \le |M_{\mathrm{scaled}}(i)|^{21} \cdot 10^{60}`$ (`pow_lb_*`, `leaf_pow_lower_bounds`), the average lower bound $`16 \cdot 1038699 < \sum L_i = 16619188`$ and comparison against `1038348` (`Lvec_sum_exact`, `average_lower_bound`, `average_exceeds_rhs_upper_bound`), and the exact integer $`p = 2, 4`$ positive controls (`p2_control`, `p4_control`, `M_fourth_sum_exact`, combined in `main_certificate`).
- **Proved in prose / verified computationally outside Lean 4:** Real $`L^p`$ norms, fractional powers $`|x|^{21/10}`$, the Gamma function, and the Gaussian Khintchine constant $`B_p = 2^{1/2}(\Gamma((p+1)/2)/\sqrt{\pi})^{1/p}`$ are **not** defined inside Lean 4. The inequality $`B_{21/10}^{21/10}\,\|S(M)\|_\infty^{21/10} < 1038348/10^6`$, the certified strict gap $`\Delta(21/10) > 0`$, the violation window $`p \in [2.01, 2.13]`$, the $`p = 3, 6`$ positive controls, and all 7 Red-Beam controls are certified outside Lean 4 by 256-bit interval arithmetic (`mpmath.iv`) in `verify/verify_karagulyan.py`. The bridge from the dyadic Haar sum to discrete martingales and the scope discussion of Theorem 1.1 remain in prose in `PROOF.md`.

## Repository Layout

- `PROOF.md` — complete proof, exact coefficient and leaf tables, both certificates, scope clarification, positive and Red-Beam controls.
- `lean/KaragulyanHaarCounterexample.lean` — standalone zero-Mathlib Lean 4.37.1 finite-Haar and integer-certificate core.
- `verify/verify_karagulyan.py` — exact `Fraction` + 256-bit `mpmath.iv` verifier.
- `verify/audit_lean.py` — deterministic Lean 4 audit gate.
- `verify/replay.sh` — one-command replay.
- `LICENSE` — MIT License, Copyright (c) 2026 Pranav Bijwe.

## Transparent AI Disclosure

Sole human author: **Pranav Bijwe** (MIT License). This repository was produced with AI systems under his direction:

- **Gemini 4 Neon**: orchestration, heat-flow fourth-derivative defect diagnosis for $`2 < p < 3`$, and isolated 5-Gate Blind Skeptical Referee verification.
- **DeepSeek**: 4-level rational Haar counterexample discovery, 256-bit interval verification, standalone Lean 4 formalization, and release packaging.
