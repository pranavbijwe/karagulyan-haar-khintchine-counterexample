/-
  KaragulyanHaarCounterexample.lean

  Standalone, zero-Mathlib Lean 4 formalization of the exact rational and
  dyadic-Haar structural facts for the counterexample to:

    G. A. Karagulyan, "On the best constants in Khintchine type inequalities
    for martingales", Proc. Amer. Math. Soc. 154 (2026), 267-281,
    DOI: 10.1090/proc/17420, arXiv:2401.16153v1,
    Section 5, Problem 1 / inequality (1.14) / \label{x80}.

  Scaling: common denominator Den = 50000. The four-level rational Haar sum

    M = sum_{n=2}^{16} (coeff n / 50000) * h_n,   a_1 = 0,

  has scaled leaf values M_scaled i = sum_{n=2}^{16} coeff n * h_n(i/16)
  and scaled square function S2_scaled i = sum_{n=2}^{16} (coeff n * h_n(i/16))^2.

  Kernel-checked here:
    * exact Haar evaluation on all 16 dyadic leaves of Fin 16;
    * zero mean and vanishing conditional expectation on every parent block
      at all four dyadic levels (martingale-difference property);
    * exact Parseval identity E[M^2] = E[S^2];
    * exact leaf multiplicities of |M|;
    * exact supremum bound S2_scaled i <= 2499992003 < 50000^2;
    * exact integer 10th-power certificate
          (pictured lower bound)^10 * 50000^21 <= |M_scaled|^21 * 10^60
      on every leaf, plus (1/16) sum lower bounds > 1038699/10^6;
    * exact p = 2 and p = 4 positive controls on the same Haar sum.

  No sorry, no custom axioms, no native_decide, no Mathlib.
-/

set_option autoImplicit false

namespace KaragulyanHaar

/-- Common scaled denominator: original coefficients are scaled integers / 50000. -/
def Den : Int := 50000

/-- Scaled coefficients A = 21817/50000, B = 27821/50000, C = 39345/50000. -/
def coeffA : Int := 21817
def coeffB : Int := 27821
def coeffC : Int := 39345

/-- Scaled coefficient table coeff n = 50000 * a_n for n = 1,...,16. -/
def coeff : Nat → Int
  | 1  => 0
  | 2  => coeffA
  | 3  => coeffA
  | 4  => coeffA
  | 5  => 0
  | 6  => coeffB
  | 7  => coeffB
  | 8  => 0
  | 9  => coeffC
  | 10 => coeffC
  | 11 => coeffB
  | 12 => coeffB
  | 13 => coeffB
  | 14 => coeffB
  | 15 => coeffC
  | 16 => coeffC
  | _  => 0

/--
Exact 4-level dyadic Haar functions on the 16 leaves of [0,1)
(leaf i = [i/16, (i+1)/16)). Match with Karagulyan eq. (1.3)/(x66):
h_1 = 1, and for n = 2^k + j, h_n = +1 on the left dyadic half of
its support and -1 on the right dyadic half.
-/
def h : Nat → Fin 16 → Int
  | 1, _ => 1
  | 2, i => if i.val < 8 then 1 else -1
  | 3, i => if i.val < 4 then 1 else if i.val < 8 then -1 else 0
  | 4, i => if i.val < 8 then 0 else if i.val < 12 then 1 else -1
  | 5, i => if i.val < 2 then 1 else if i.val < 4 then -1 else 0
  | 6, i => if i.val < 4 then 0 else if i.val < 6 then 1 else if i.val < 8 then -1 else 0
  | 7, i => if i.val < 8 then 0 else if i.val < 10 then 1 else if i.val < 12 then -1 else 0
  | 8, i => if i.val < 12 then 0 else if i.val < 14 then 1 else -1
  | 9, i => if i.val = 0 then 1 else if i.val = 1 then -1 else 0
  | 10, i => if i.val = 2 then 1 else if i.val = 3 then -1 else 0
  | 11, i => if i.val = 4 then 1 else if i.val = 5 then -1 else 0
  | 12, i => if i.val = 6 then 1 else if i.val = 7 then -1 else 0
  | 13, i => if i.val = 8 then 1 else if i.val = 9 then -1 else 0
  | 14, i => if i.val = 10 then 1 else if i.val = 11 then -1 else 0
  | 15, i => if i.val = 12 then 1 else if i.val = 13 then -1 else 0
  | 16, i => if i.val = 14 then 1 else if i.val = 15 then -1 else 0
  | _, _ => 0

/-- Sum over Fin n into Int. -/
def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f 0 + sumFin n (fun i => f i.succ)

/-- Sum over Fin n into Nat. -/
def sumFinNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + sumFinNat n (fun i => f i.succ)

/-- Boolean universal check over Fin n, with a kernel proof of soundness below. -/
def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p 0 && allFin n (fun i => p i.succ)

theorem allFin_sound : (n : Nat) → (p : Fin n → Bool) →
    allFin n p = true → ∀ i : Fin n, p i = true
  | 0, _, _, i => Fin.elim0 i
  | n + 1, p, hp, i => by
      have hpair : p 0 = true ∧ allFin n (fun j => p j.succ) = true := by
        simp [allFin] at hp
        exact hp
      cases i using Fin.cases with
      | zero => exact hpair.1
      | succ j => exact allFin_sound n (fun i => p i.succ) hpair.2 j

/-- Scaled exact leaf values of M = sum_{n=1}^{16} a_n h_n. -/
def M_scaled (i : Fin 16) : Int :=
  sumFin 16 (fun k => coeff (k.val + 1) * h (k.val + 1) i)

/-- Scaled exact leaf values of S(M)^2 = sum_{n=1}^{16} a_n^2 h_n^2. -/
def S2_scaled (i : Fin 16) : Int :=
  sumFin 16 (fun k =>
    (coeff (k.val + 1) * h (k.val + 1) i) *
    (coeff (k.val + 1) * h (k.val + 1) i))

/-- Level m contribution (m = 1,2,3,4 corresponding to n-ranges [2,2], [3,4], [5,8], [9,16]). -/
def lvl (m : Nat) (i : Fin 16) : Int :=
  match m with
  | 1 => coeff 2 * h 2 i
  | 2 => coeff 3 * h 3 i + coeff 4 * h 4 i
  | 3 => coeff 5 * h 5 i + coeff 6 * h 6 i + coeff 7 * h 7 i + coeff 8 * h 8 i
  | 4 => coeff 9 * h 9 i + coeff 10 * h 10 i + coeff 11 * h 11 i + coeff 12 * h 12 i
       + coeff 13 * h 13 i + coeff 14 * h 14 i + coeff 15 * h 15 i + coeff 16 * h 16 i
  | _ => 0

/-- Indicator of the dyadic block {lo, ..., hi-1} of leaves. -/
def blk (lo hi : Nat) (i : Fin 16) : Int :=
  if lo ≤ i.val ∧ i.val < hi then 1 else 0

/-- Sum of f over the dyadic block {lo, ..., hi-1}. -/
def blockSum (lo hi : Nat) (f : Fin 16 → Int) : Int :=
  sumFin 16 (fun i => blk lo hi i * f i)

/-- Count leaves satisfying a boolean predicate. -/
def count16 (p : Fin 16 → Bool) : Nat :=
  sumFinNat 16 (fun i => if p i then 1 else 0)

/-! ### 1. Zero mean, martingale-difference property, Parseval -/

/-- Zero mean: sum over the 16 leaves of M_scaled is 0. -/
theorem M_sum_zero : sumFin 16 M_scaled = 0 := by decide

/-- Level 1 vanishes in conditional expectation on the unique parent block. -/
theorem martingale_lvl1 : blockSum 0 16 (lvl 1) = 0 := by decide

/-- Level 2 vanishes in conditional expectation on each of the 2 parent blocks. -/
theorem martingale_lvl2 :
    blockSum 0 8 (lvl 2) = 0 ∧ blockSum 8 16 (lvl 2) = 0 := by decide

/-- Level 3 vanishes in conditional expectation on each of the 4 parent blocks. -/
theorem martingale_lvl3 :
    blockSum 0 4 (lvl 3) = 0 ∧ blockSum 4 8 (lvl 3) = 0 ∧
    blockSum 8 12 (lvl 3) = 0 ∧ blockSum 12 16 (lvl 3) = 0 := by decide

/-- Level 4 vanishes in conditional expectation on each of the 8 parent blocks. -/
theorem martingale_lvl4 :
    blockSum 0 2 (lvl 4) = 0 ∧ blockSum 2 4 (lvl 4) = 0 ∧
    blockSum 4 6 (lvl 4) = 0 ∧ blockSum 6 8 (lvl 4) = 0 ∧
    blockSum 8 10 (lvl 4) = 0 ∧ blockSum 10 12 (lvl 4) = 0 ∧
    blockSum 12 14 (lvl 4) = 0 ∧ blockSum 14 16 (lvl 4) = 0 := by decide

/-- Exact L^2 Parseval identity: E[M^2] = E[S(M)^2]. -/
theorem parseval :
    sumFin 16 (fun i => M_scaled i * M_scaled i) = sumFin 16 S2_scaled := by decide

/-! ### 2. Exact leaf tables and multiplicities -/

/-- Exact leaf table of M_scaled on all 16 dyadic leaves. -/
theorem M_leaf_table :
    M_scaled 0 = 82979 ∧ M_scaled 1 = 4289 ∧
    M_scaled 2 = 82979 ∧ M_scaled 3 = 4289 ∧
    M_scaled 4 = 55642 ∧ M_scaled 5 = 0 ∧
    M_scaled 6 = 0 ∧ M_scaled 7 = -55642 ∧
    M_scaled 8 = 55642 ∧ M_scaled 9 = 0 ∧
    M_scaled 10 = 0 ∧ M_scaled 11 = -55642 ∧
    M_scaled 12 = -4289 ∧ M_scaled 13 = -82979 ∧
    M_scaled 14 = -4289 ∧ M_scaled 15 = -82979 := by decide

/-- Exact leaf table of S2_scaled on all 16 dyadic leaves. -/
theorem S2_leaf_table :
    S2_scaled 0 = 2499992003 ∧ S2_scaled 1 = 2499992003 ∧
    S2_scaled 2 = 2499992003 ∧ S2_scaled 3 = 2499992003 ∧
    S2_scaled 4 = 2499979060 ∧ S2_scaled 5 = 2499979060 ∧
    S2_scaled 6 = 2499979060 ∧ S2_scaled 7 = 2499979060 ∧
    S2_scaled 8 = 2499979060 ∧ S2_scaled 9 = 2499979060 ∧
    S2_scaled 10 = 2499979060 ∧ S2_scaled 11 = 2499979060 ∧
    S2_scaled 12 = 2499992003 ∧ S2_scaled 13 = 2499992003 ∧
    S2_scaled 14 = 2499992003 ∧ S2_scaled 15 = 2499992003 := by decide

/-- Exact leaf multiplicities of the magnitudes |M_scaled|. -/
theorem M_mag_count_82979 : count16 (fun i => (M_scaled i).natAbs == 82979) = 4 := by decide
theorem M_mag_count_4289  : count16 (fun i => (M_scaled i).natAbs == 4289)  = 4 := by decide
theorem M_mag_count_55642 : count16 (fun i => (M_scaled i).natAbs == 55642) = 4 := by decide
theorem M_mag_count_zero  : count16 (fun i => (M_scaled i).natAbs == 0)     = 4 := by decide

/-- Exact S^2 multiplicity: 8 leaves attain the maximum 2499992003. -/
theorem S2_count_max :
    count16 (fun i => S2_scaled i == 2499992003) = 8 := by decide
theorem S2_count_second :
    count16 (fun i => S2_scaled i == 2499979060) = 8 := by decide

/-! ### 3. Kernel-checked supremum bound ||S(M)||_infty < 1 -/

/-- Universal leaf bound S2_scaled i <= 2499992003, checked by `decide` on all 16 leaves. -/
theorem S2_le_max : ∀ i : Fin 16, S2_scaled i ≤ 2499992003 :=
  fun i => of_decide_eq_true
    (allFin_sound 16 (fun j => decide (S2_scaled j ≤ 2499992003)) (by decide) i)

/-- Strict bound S2_scaled i < 50000^2 = 2500000000 on every leaf, i.e. ||S(M)||_infty < 1. -/
theorem S2_lt_Den_sq : ∀ i : Fin 16, S2_scaled i < 50000 ^ 2 :=
  fun i => of_decide_eq_true
    (allFin_sound 16 (fun j => decide (S2_scaled j < 50000 ^ 2)) (by decide) i)

theorem S2_max_attained : S2_scaled 0 = 2499992003 := by decide

/-! ### 4. Exact integer 10th-power lower bound at p = 21/10 -/

/-- Rational lower-bound numerators over 10^6 for the three nonzero leaf magnitudes. -/
def L82979 : Nat := 2897318
def L4289  : Nat := 5755
def L55642 : Nat := 1251724

/-- Mapping each leaf to its lower-bound numerator floor(10^6 * |M_scaled/50000|^(21/10)). -/
def Lvec (i : Fin 16) : Nat :=
  match (M_scaled i).natAbs with
  | 82979 => L82979
  | 4289  => L4289
  | 55642 => L55642
  | _     => 0

/-- Cleared-denominator power inequality: (L/10^6)^10 <= (m/50000)^21. -/
theorem pow_lb_82979 : (L82979 : Nat) ^ 10 * 50000 ^ 21 ≤ (82979 : Nat) ^ 21 * 10 ^ 60 := by decide
theorem pow_lb_4289  : (L4289 : Nat)  ^ 10 * 50000 ^ 21 ≤ (4289 : Nat)  ^ 21 * 10 ^ 60 := by decide
theorem pow_lb_55642 : (L55642 : Nat) ^ 10 * 50000 ^ 21 ≤ (55642 : Nat) ^ 21 * 10 ^ 60 := by decide

/-- Magnitude tag of a leaf. -/
def tag (i : Fin 16) : Nat := (M_scaled i).natAbs

/-- Boolean membership of the four possible magnitudes. -/
def tagOk (i : Fin 16) : Bool :=
  (tag i == 82979) || (tag i == 4289) || (tag i == 55642) || (tag i == 0)

theorem tagOk_all : allFin 16 tagOk = true := by decide

theorem tag_eq_of_tagOk (i : Fin 16) (h : tagOk i = true) :
    ((tag i = 82979 ∨ tag i = 4289) ∨ tag i = 55642) ∨ tag i = 0 := by
  simp [tagOk] at h
  exact h

theorem leaf_bound_82979 (i : Fin 16) (h : tag i = 82979) :
    (Lvec i) ^ 10 * 50000 ^ 21 ≤ ((M_scaled i).natAbs) ^ 21 * 10 ^ 60 := by
  unfold Lvec
  have h' : (M_scaled i).natAbs = 82979 := h
  rw [h']
  exact pow_lb_82979

theorem leaf_bound_4289 (i : Fin 16) (h : tag i = 4289) :
    (Lvec i) ^ 10 * 50000 ^ 21 ≤ ((M_scaled i).natAbs) ^ 21 * 10 ^ 60 := by
  unfold Lvec
  have h' : (M_scaled i).natAbs = 4289 := h
  rw [h']
  exact pow_lb_4289

theorem leaf_bound_55642 (i : Fin 16) (h : tag i = 55642) :
    (Lvec i) ^ 10 * 50000 ^ 21 ≤ ((M_scaled i).natAbs) ^ 21 * 10 ^ 60 := by
  unfold Lvec
  have h' : (M_scaled i).natAbs = 55642 := h
  rw [h']
  exact pow_lb_55642

theorem leaf_bound_zero (i : Fin 16) (h : tag i = 0) :
    (Lvec i) ^ 10 * 50000 ^ 21 ≤ ((M_scaled i).natAbs) ^ 21 * 10 ^ 60 := by
  unfold Lvec
  have h' : (M_scaled i).natAbs = 0 := h
  rw [h']
  decide

/-- Leafwise cleared-denominator 10th-power lower bound on all 16 leaves. -/
theorem leaf_pow_lower_bounds :
    ∀ i : Fin 16,
      (Lvec i) ^ 10 * 50000 ^ 21 ≤ ((M_scaled i).natAbs) ^ 21 * 10 ^ 60 := by
  intro i
  have h := tag_eq_of_tagOk i (allFin_sound 16 tagOk tagOk_all i)
  cases h with
  | inl hleft =>
    cases hleft with
    | inl hpair =>
      cases hpair with
      | inl h1 => exact leaf_bound_82979 i h1
      | inr h2 => exact leaf_bound_4289 i h2
    | inr h3 => exact leaf_bound_55642 i h3
  | inr h0 => exact leaf_bound_zero i h0

/-- Exact total of Lvec over the 16 leaves: 4 * (2897318 + 5755 + 1251724). -/
theorem Lvec_sum_exact : sumFinNat 16 Lvec = 16619188 := by decide

/-- Kernel-checked average lower bound: (1/16) sum Lvec / 10^6 > 1038699/10^6. -/
theorem average_lower_bound :
    16 * 1038699 < sumFinNat 16 Lvec := by decide

/-- Same lower bound exceeds the 256-bit certified RHS upper bound 1038348/10^6. -/
theorem average_exceeds_rhs_upper_bound :
    16 * 1038348 < sumFinNat 16 Lvec := by decide

/-! ### 5. Exact positive controls at p = 2 and p = 4 on the same Haar sum -/

/-- Exact L^2 energy: sum M_scaled^2 = 39999768504. -/
theorem M_sq_sum_exact : sumFin 16 (fun i => M_scaled i * M_scaled i) = 39999768504 := by decide

/-- p = 2 positive control: ||M||_2^2 <= ||S||_infty^2 (B_2^2 = 1). -/
theorem p2_control :
    sumFin 16 (fun i => M_scaled i * M_scaled i) ≤ 16 * 2499992003 := by decide

/-- p = 4 positive control: ||M||_4^4 <= 3 * ||S||_infty^4 (B_4^4 = 3). -/
theorem p4_control :
    sumFin 16 (fun i => (M_scaled i) ^ 4) ≤ 48 * 2499992003 ^ 2 := by decide

/-- Exact fourth-moment energy: sum M_scaled^4 = 227984250691739707272. -/
theorem M_fourth_sum_exact :
    sumFin 16 (fun i => (M_scaled i) ^ 4) = 227984250691739707272 := by decide

/-! ### 6. Combined kernel-checked certificate -/

theorem main_certificate :
    sumFin 16 M_scaled = 0 ∧
    sumFin 16 (fun i => M_scaled i * M_scaled i) = sumFin 16 S2_scaled ∧
    (∀ i : Fin 16, S2_scaled i ≤ 2499992003) ∧
    (∀ i : Fin 16, S2_scaled i < 50000 ^ 2) ∧
    16 * 1038699 < sumFinNat 16 Lvec ∧
    16 * 1038348 < sumFinNat 16 Lvec ∧
    (∀ i : Fin 16,
      (Lvec i) ^ 10 * 50000 ^ 21 ≤ ((M_scaled i).natAbs) ^ 21 * 10 ^ 60) ∧
    sumFin 16 (fun i => M_scaled i * M_scaled i) ≤ 16 * 2499992003 ∧
    sumFin 16 (fun i => (M_scaled i) ^ 4) ≤ 48 * 2499992003 ^ 2 :=
  ⟨M_sum_zero, parseval, S2_le_max, S2_lt_Den_sq, average_lower_bound,
   average_exceeds_rhs_upper_bound, leaf_pow_lower_bounds, p2_control, p4_control⟩

end KaragulyanHaar
