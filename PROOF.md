# Certified Disproof of Karagulyan (2026), Section 5 Problem 1 / Inequality (1.14) at p = 21/10

**Primary source.** Grigori A. Karagulyan, *On the best constants in Khintchine type inequalities for martingales*, *Proc. Amer. Math. Soc.* **154** (2026), 267–281, `DOI: 10.1090/proc/17420`, `arXiv:2401.16153v1`. The target is **Section 5, Problem 1** (PDF p. 15): *"Prove inequality (1.14) for the parameters $`2 < p < 3`$."* Inequality (1.14) is `\label{x80}`; its general discrete-martingale counterpart is inequality (1.13), `\label{x58}`.

**Exact scope.** We exhibit an explicit 4-level mean-zero rational Haar sum $`M = \sum_{n=1}^{16} a_n h_n`$ with $`a_1 = 0`$ that violates inequality (1.14) at $`p = 21/10 \in (2,3)`$:

```math
\left\|\sum_{n=1}^{16} a_n h_n\right\|_p^p
\;-\; B_p^p\,\left\|\left(\sum_{n=1}^{16} a_n^2 h_n^2\right)^{1/2}\right\|_\infty^p
\;\ge\; 0.0003525692559411823231935 \;>\; 0,
```

where $`B_p = \|Z\|_p = 2^{1/2}\big(\Gamma((p+1)/2)/\sqrt{\pi}\big)^{1/p}`$ and $`Z \sim \mathcal{N}(0,1)`$. Consequently:

- **Section 5, Problem 1 and inequality (1.14) (`\label{x80}`) are false** for $`2 < p < 3`$; Problem 1 is settled in the negative.
- Grouped by dyadic levels, $`M`$ is a genuine mean-zero discrete martingale-difference sequence with square function $`\mathfrak{S}(d) = S(d)`$ on the dyadic tree, so the proposed extension of the general inequality (1.13) (`\label{x58}`) to $`2 < p < 3`$ is also false.
- At $`p = 21/10`$ this gives **strictly** $`A_p = A_p(\mathrm{Haar}) > B_p = \|Z\|_p`$ (the same Haar sum violates (1.14) across $`p \in [2.01, 2.13]`$, with the gap peaking near $`p = 2.05`$).
- **Theorem 1.1 (`\label{T1}`) is NOT disproved.** Theorem 1.1 states $`A_{p,n} = A_{p,n}(\mathrm{Haar})`$ for all $`p > 2`$ and remains true; our counterexample concerns the constants/inequalities (1.13)–(1.14), not the Haar reduction Theorem 1.1.

---

## 1. Primary-source definitions (verbatim conventions)

### 1.1 Haar system (`src/main.tex` lines 200–203, eq. (1.3) / `\label{x66}`)

```math
h_1(x) \equiv 1 \quad \text{on } [0,1).
```

For $`n = 2^k + j`$ with $`k \ge 0`$ and $`1 \le j \le 2^k`$,

```math
h_n = \mathbf{1}_{\Delta_n^+} - \mathbf{1}_{\Delta_n^-}, \qquad
\Delta_n^+ = \left[\frac{j-1}{2^k},\,\frac{2j-1}{2^{k+1}}\right), \qquad
\Delta_n^- = \left[\frac{2j-1}{2^{k+1}},\,\frac{j}{2^k}\right).
```

These are $`L^\infty`$-normalized ($`\pm 1`$ on their dyadic supports). Karagulyan's TeX has a harmless typo writing $`n \ge 0`$ where $`k \ge 0`$ is intended (confirmed against PDF p. 2 and the displayed range $`n = 2^k + j`$).

### 1.2 Inequality (1.14) / `\label{x80}` (`src/main.tex` lines 286–290)

For any coefficients $`a_1,\dots,a_n \in \mathbb{R}`$,

```math
\left\|\sum_{k=1}^n a_k h_k\right\|_p
\;\le\; 2^{1/2}\left(\frac{\Gamma((p+1)/2)}{\sqrt{\pi}}\right)^{1/p}
\left\|\left(\sum_{k=1}^n a_k^2 h_k^2\right)^{1/2}\right\|_\infty,
\qquad p \ge 3,
```

and Section 5, Problem 1 asks to prove the same statement for $`2 < p < 3`$. The constant is $`B_p = 2^{1/2}\big(\Gamma((p+1)/2)/\sqrt{\pi}\big)^{1/p} = \|Z\|_p`$.

### 1.3 Constant-term and martingale interpretation

Because the counterexample takes $`a_1 = 0`$ exactly, it is valid under Karagulyan's verbatim indexing ($`h_1 \equiv 1`$ included) and equally under the mean-zero Haar convention. Grouping

```math
d_m := \sum_{k=2^{m-1}+1}^{2^m} a_k h_k \qquad (m = 1,2,3,4),
```

gives a 4-step mean-zero dyadic martingale-difference sequence: $`\int_V d_m = 0`$ on every dyadic parent $`V \in \mathscr{D}_{m-1}`$, and the Chang–Wilson–Wolff square function equals $`\mathfrak{S}(d) = S(d) = \big(\sum_{k=1}^{16} a_k^2 h_k^2\big)^{1/2}`$ identically on $`[0,1)`$. Thus the same example also refutes the $`2<p<3`$ extension of (1.13) / `\label{x58}`.

---

## 2. The counterexample

Set $`p_0 = 21/10`$ and let $`a_n = 0`$ for all unlisted indices, with the exact rational coefficients (common denominator $`50000`$):

```math
\begin{aligned}
a_1 &= 0, & a_2 = a_3 = a_4 &= \frac{21817}{50000},\\
a_5 &= 0, & a_6 = a_7 &= \frac{27821}{50000}, \qquad a_8 = 0,\\
a_9 = a_{10} &= \frac{7869}{10000} = \frac{39345}{50000}, &
a_{11} = a_{12} = a_{13} = a_{14} &= \frac{27821}{50000},\\
a_{15} = a_{16} &= \frac{7869}{10000} = \frac{39345}{50000}. &&
\end{aligned}
```

Equivalently, using scaled integers $`A = 21817`$, $`B = 27821`$, $`C = 39345`$ and $`D = 50000`$:

```math
(a_1,\dots,a_{16}) = \frac{1}{D}\,(0,\,A,A,A,\,0,\,B,B,\,0,\,C,C,B,B,B,B,C,C).
```

There is an equivalent 14-term form with $`a_5 = a_8 = 7869/10000`$ and $`a_9 = a_{10} = a_{15} = a_{16} = 0`$; it has the identical leaf multiset of $`(M,S^2)`$ and the identical violation (verified as Red-Beam control `[RB7]`).

---

## 3. Exact evaluation on the 16 dyadic leaves

Write $`I_i = [i/16,(i+1)/16)`$ for $`i = 0,\dots,15`$, and set

```math
M_{\mathrm{scaled}}(i) := 50000\,M|_{I_i}, \qquad
S^2_{\mathrm{scaled}}(i) := 50000^2\,S(M)^2|_{I_i}, \qquad S(M)^2 = \sum_{n=1}^{16} a_n^2 h_n^2.
```

Exact integer arithmetic (verified independently in `fractions.Fraction`, 3 interior sample points per leaf, and kernel-checked in Lean 4) gives all 16 leaves:

```math
\begin{array}{c r r}
\text{leaf } i & M_{\mathrm{scaled}}(i) & S^2_{\mathrm{scaled}}(i)\\ \hline
0  &  82979  & 2499992003\\
1  &   4289  & 2499992003\\
2  &  82979  & 2499992003\\
3  &   4289  & 2499992003\\
4  &  55642  & 2499979060\\
5  &      0  & 2499979060\\
6  &      0  & 2499979060\\
7  & -55642  & 2499979060\\
8  &  55642  & 2499979060\\
9  &      0  & 2499979060\\
10 &      0  & 2499979060\\
11 & -55642  & 2499979060\\
12 &  -4289  & 2499992003\\
13 & -82979  & 2499992003\\
14 &  -4289  & 2499992003\\
15 & -82979  & 2499992003
\end{array}
```

Hence:

- **Mean zero:** $`\sum_{i=0}^{15} M_{\mathrm{scaled}}(i) = 0`$.
- **Exact multiplicities of $`|M|`$:** $`0`$ occurs on 4 leaves; each of $`\pm\frac{82979}{50000}`$, $`\pm\frac{4289}{50000}`$, $`\pm\frac{27821}{25000}`$ occurs on 4 leaves (two positive, two negative).
- **Exact $`S^2`$ values:** $`\frac{2499992003}{2500000000}`$ on 8 leaves and $`\frac{124998953}{125000000}`$ on 8 leaves. Therefore

```math
\|S(M)\|_\infty^2 = \max_i S^2|_{I_i} = \frac{2499992003}{2500000000} = 0.9999968012 < 1,
\qquad \|S(M)\|_\infty < 1.
```

- **Exact Parseval identity:** $`\sum_i M_{\mathrm{scaled}}(i)^2 = \sum_i S^2_{\mathrm{scaled}}(i) = 39999768504 = 4(82979^2 + 4289^2 + 55642^2)`$.
- **Martingale-difference orthogonality:** level 1 vanishes on the whole tree, level 2 on each half, level 3 on each quarter, level 4 on each dyadic parent block of size 2 (all 15 block sums vanish exactly; kernel-checked).

Consequently, with $`p = 21/10`$,

```math
\|M\|_p^p
= \frac{1}{4}\left[
\left(\frac{82979}{50000}\right)^p
+ \left(\frac{4289}{50000}\right)^p
+ \left(\frac{55642}{50000}\right)^p
\right].
```

---

## 4. Two independent certificates at p = 21/10

### 4.1 Exact integer 10th-power certificate (kernel-checked in Lean 4)

Let $`m_i = |M_{\mathrm{scaled}}(i)| \in \{0, 4289, 55642, 82979\}`$ and define the lower-bound numerators (over $`10^6`$)

```math
L_i :=
\begin{cases}
2897318, & m_i = 82979,\\
5755, & m_i = 4289,\\
1251724, & m_i = 55642,\\
0, & m_i = 0.
\end{cases}
```

For every leaf $`i \in \{0,\dots,15\}`$, Lean 4's kernel checks the exact integer inequality

```math
L_i^{10} \cdot 50000^{21} \;\le\; m_i^{21} \cdot 10^{60},
```

which is precisely the cleared-denominator form of

```math
\left(\frac{L_i}{10^6}\right)^{10} \le \left(\frac{m_i}{50000}\right)^{21},
\qquad\text{hence}\qquad
\frac{L_i}{10^6} \le \left(\frac{m_i}{50000}\right)^{21/10}.
```

The kernel also checks the exact average of the lower bounds:

```math
\frac{1}{16}\sum_{i=0}^{15} \frac{L_i}{10^6}
= \frac{4(2897318 + 5755 + 1251724)}{16 \cdot 10^6}
= \frac{16619188}{16\cdot 10^6}
= 1.03869925
> \frac{1038699}{10^6}
> \frac{1038348}{10^6}.
```

Therefore, in the Lean 4 kernel,

```math
\|M\|_{21/10}^{21/10}
= \frac{1}{16}\sum_{i=0}^{15}\left(\frac{m_i}{50000}\right)^{21/10}
\ge \frac{16619188}{16\cdot 10^6}
= 1.03869925.
```

### 4.2 256-bit interval-arithmetic certificate (`mpmath.iv`)

Independently, `verify/verify_karagulyan.py` uses 256-bit interval arithmetic (`mpmath.iv.prec = 256`) with the exact Gamma formula $`B_p^p = 2^{p/2}\Gamma((p+1)/2)/\sqrt{\pi}`$ and the exact rational leaf values:

```math
\|M\|_p^p \in [1.038699639520790677210848,\; 1.038699639520790677210848],
```

```math
B_p^p \in [1.038350557814123147875406,\; 1.038350557814123147875406],
```

```math
B_p^p\,\|S(M)\|_\infty^p \in [1.038347070264849494887654,\; 1.038347070264849494887654].
```

Thus the certified difference is

```math
\|M\|_p^p - B_p^p\,\|S(M)\|_\infty^p
\in [0.0003525692559411823231935095,\; 0.0003525692559411823231935095],
```

so

```math
\|M\|_p^p - B_p^p\,\|S(M)\|_\infty^p \;\ge\; 0.0003525692559411823231935 \;>\; 0,
\qquad
\frac{\|M\|_p}{B_p\,\|S(M)\|_\infty} \ge 1.0001616754155650642 \;>\; 1.
```

**Arithmetic note (verified, no overclaim).** The Gaussian factor alone satisfies $`B_{21/10}^{21/10} \approx 1.0383505578`$, which is slightly *above* $`1.038348`$. The certified upper bound $`1.038348`$ applies to the full right-hand side $`B_{21/10}^{21/10}\|S(M)\|_\infty^{21/10} \in [1.03834707026\dots]`$ (since $`\|S(M)\|_\infty < 1`$). The two certificates close the argument in either order:

```math
\|M\|_{21/10}^{21/10} \ge 1.03869925 \;>\; 1.038348 \;>\; B_{21/10}^{21/10}\|S(M)\|_\infty^{21/10}.
```

The Gaussian constant formula is additionally cross-checked by direct quadrature of $`\mathbb{E}|Z|^{2.1}`$ to error $`1.73\times 10^{-77}`$, and against exact moments $`B_2^2 = 1`$, $`B_4^4 = 3`$, $`B_6^6 = 15`$.

---

## 5. Consequences: A_p, the violation window, and the exact refuted statements

Write $`A_p = \lim_{n\to\infty} A_{p,n}`$ for Karagulyan's best constant in (1.13), and $`A_p(\mathrm{Haar})`$ for its Haar restriction. Our Haar sum satisfies

```math
\frac{\|M\|_{21/10}}{\|S(M)\|_\infty} > B_{21/10} = \|Z\|_{21/10},
```

and the same sum violates (1.14) for all $`p \in [2.01, 2.13]`$ (certified sweep: $`\Delta(2.01) \approx +1.142\times 10^{-4}`$, $`\Delta(2.05) \approx +4.033\times 10^{-4}`$, $`\Delta(2.10) \approx +3.526\times 10^{-4}`$, $`\Delta(2.13) \approx +9.501\times 10^{-5}`$, returning to `STRICT_HOLDS` at $`p = 2.14`$). Since $`A_{p,n} \ge A_{p,n}(\mathrm{Haar}) \ge \|M\|_p/\|S(M)\|_\infty`$ for $`n \ge 16`$, taking $`n\to\infty`$ gives

```math
A_{21/10} = A_{21/10}(\mathrm{Haar}) > B_{21/10} = \|Z\|_{21/10}.
```

This disproves **Section 5, Problem 1** and inequality **(1.14) / `\label{x80}`** for $`2 < p < 3`$, and simultaneously disproves the corresponding extension of the general martingale inequality **(1.13) / `\label{x58}`** to $`2 < p < 3`$. It does **not** disprove Theorem 1.1 (`\label{T1}`), which remains valid for all $`p > 2`$.

---

## 6. Positive controls and Red-Beam calibration

### 6.1 Positive controls on the same Haar sum

At the parameters where (1.14) is known/proved, the *same* coefficients strictly satisfy the inequality:

- $`p = 2`$: $`\Delta(2) \approx -2.5886\times 10^{-6} < 0`$ (`STRICT_HOLDS`), exact Parseval.
- $`p = 3`$: $`\Delta(3) \approx -0.108358619075263 < 0`$ (`STRICT_HOLDS`, Karagulyan's Theorem 1.2 range).
- $`p = 4`$: $`\Delta(4) \approx -0.7201383003133 < 0`$ (`STRICT_HOLDS`).
- $`p = 6`$: $`\Delta(6) \approx -9.3019180073226 < 0`$ (`STRICT_HOLDS`).

The $`p = 2`$ and $`p = 4`$ controls are also verified in exact integer arithmetic inside Lean 4:

```math
\sum_{i=0}^{15} M_{\mathrm{scaled}}(i)^2 = 39999768504 \le 16 \cdot 2499992003 = 39999872048
\qquad (p = 2,\ B_2^2 = 1),
```

```math
\sum_{i=0}^{15} M_{\mathrm{scaled}}(i)^4 = 227984250691739707272
\le 48\cdot 2499992003^2 = 299998080723069696432
\qquad (p = 4,\ B_4^4 = 3).
```

### 6.2 Red-Beam planted-error controls (7/7)

The standalone verifier also passes seven controls that test both rejection of broken inputs and an equivalent simplification:

- `[RB1]` Single Haar $`h_2`$ at $`p = 21/10`$: `STRICT_HOLDS` ($`\Delta \approx -0.03835`$).
- `[RB2]` 4-step balanced Rademacher sum at $`p = 21/10`$ (Haagerup 1981): `STRICT_HOLDS` ($`\Delta \approx -0.002464`$).
- `[RB3]` Planted coefficient perturbation $`B \to 7/10`$: `STRICT_HOLDS` ($`\Delta \approx -0.07219`$).
- `[RB4]` Inverted adaptation (large jump at $`0`$, small at $`\pm 2A`$): `STRICT_HOLDS` ($`\Delta \approx -0.01423`$).
- `[RB5]` Hypothesis-drop: deleting $`a_2^2`$ from $`S^2`$ is caught by the exact Parseval check $`\mathbb{E}[M^2] \ne \mathbb{E}[S^2_{\mathrm{bad}}]`$.
- `[RB6]` Hypothesis-drop: nonzero constant $`a_1 = 1/2`$ is caught by the mean-zero check $`\mathbb{E}[M] = 1/2 \ne 0`$.
- `[RB7]` Equivalent 14-term simplification ($`a_5 = a_8 = B`$): identical leaf multiset and violation confirmed.

---

## 7. Verification summary

Run `bash verify/replay.sh`; it executes the exact + 256-bit Python verifier and the standalone Lean 4 compile and strict audit, exiting 0 iff all pass.

- `verify/verify_karagulyan.py`: exact `fractions.Fraction` 16-leaf evaluation, martingale-difference and $`\mathfrak{S}(d) = S(d)`$ checks, 256-bit `mpmath.iv` certification at $`p = 21/10`$, $`p = 2,3,4,6`$ positive controls, sweep over $`(2,3)`$, exact integer 10th-power certificate, and 7/7 Red-Beam controls; runs in about 0.2 s.
- `lean/KaragulyanHaarCounterexample.lean`: standalone zero-Mathlib Lean 4.37.1 file (`set_option autoImplicit false`, no `sorry`, no custom axioms, no `native_decide`) with kernel proofs of: all 16 exact leaf values, zero mean, all 15 dyadic block martingale-difference sums, exact Parseval, exact $`|M|`$ multiplicities, $`S^2`$ maximum $`2499992003 < 50000^2`$, all three 10th-power inequalities and the leafwise bound, the average lower bound $`1.03869925 > 1038699/10^6 > 1038348/10^6`$, and the exact $`p=2,4`$ positive controls.
- `verify/audit_lean.py`: strict mechanical audit (`--strict-warnings --require-autoimplicit-false`), exhaustive `#print axioms` on all public theorems; PASS with 0 warnings and no uninhabited structures.
