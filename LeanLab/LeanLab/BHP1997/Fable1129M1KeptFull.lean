/-
P0069 Baker Harman Pintz 1997, pages 43 and 48 to 52. CLOUD S5, burst fable-20261129, step
m1-keptfull, stacked on Fable1129M1Cut.lean.

The frontier under display 5.2 moves from the lab's prefix forms `Prefix52` to the paper's
full sum forms `Full52`. For each of the ten kept families of display 5.15 this file

* PROVES the pointwise bound `LogBounded52 ε 0 <family>`: on J and for `x ≥ 1` a number
  `m ≤ 2Y < Z` has at most 10 prime factors `p ≥ Z^c1`, since `c1 > 1/10`, so a k fold sum
  over such primes of sifting indicators is at most `10^k`;
* states the LEAF `leaf_full_<family> : Full52 ε (1/2) <family>`, the paper's own full sum
  statement, on the wider range `exp(L^(1/3)/2) ≤ |t| ≤ Y`;
* PROVES `leaf_518_M1_prefix_of_full`, with the exact type of
  `Fable1129M1Split.leaf_518_M1_prefix`, from those ten LEAFs, `prefix52_of_full52` and the
  identity `rawLower_kept_identity`.

No new definitions. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1Cut

namespace LeanLab.BHP1997.Fable1129M1KeptFull
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124 Fable1129M1Split Fable1129M1Kept Fable1129M1Cut
open scoped BigOperators
open MeasureTheory

/-! ### Pointwise bounds for the kept families -/

/-- Pages 50 and 51, the size of the coefficients of display 5.15: for `x ≥ 1` a number m of
J has at most 10 prime factors `p = Z^β` with `β ≥ c1`. The product of these primes divides
`m ≤ 2Y < Z`, and `c1 = (1 + 7 θ2)/15 - ε > 1/10`. -/
theorem bigPrime_count_le {ε x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hx : 1 ≤ x) {m : ℕ}
    (hm : m ∈ rightInterval ε x) :
    ∑ p ∈ m.divisors,
      (if p.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p then (1 : ℝ) else 0) ≤ 10 := by
  have hY : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx (by linarith)
  have hZ : 1 < scaleZ ε x := by unfold scaleZ shortY; linarith
  have hL : 0 < Real.log (scaleZ ε x) := Real.log_pos hZ
  obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
  have hm0 : 0 < m := by omega
  have hmY : (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := (Nat.le_floor_iff (by positivity)).mp hm2
  have hmZ : (m : ℝ) ≤ scaleZ ε x := by unfold scaleZ shortY; linarith
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  set S := m.divisors.filter (fun p => p.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p)
    with hS
  have hsub : S ⊆ m.primeFactors := by
    intro p hp
    rw [hS, Finset.mem_filter] at hp
    exact Nat.mem_primeFactors.mpr ⟨hp.2.1, (Nat.mem_divisors.mp hp.1).1, hm0.ne'⟩
  have hdvd : (∏ p ∈ S, p) ∣ m :=
    (Finset.prod_dvd_prod_of_subset S m.primeFactors (fun p => p) hsub).trans
      (Nat.prod_primeFactors_dvd m)
  have hle : (∏ p ∈ S, p) ≤ m := Nat.le_of_dvd hm0 hdvd
  have hpos : ∀ p ∈ S, (0 : ℝ) < (p : ℝ) := by
    intro p hp
    rw [hS, Finset.mem_filter] at hp
    exact_mod_cast hp.2.1.pos
  have hlog : Real.log ((∏ p ∈ S, p : ℕ) : ℝ) = ∑ p ∈ S, Real.log (p : ℝ) := by
    push_cast
    exact Real.log_prod (fun p hp => (hpos p hp).ne')
  have hPpos : (0 : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by
    push_cast
    exact Finset.prod_pos hpos
  have h1 : Real.log ((∏ p ∈ S, p : ℕ) : ℝ) ≤ Real.log (scaleZ ε x) :=
    Real.log_le_log hPpos (le_trans (by exact_mod_cast hle) hmZ)
  have h2 : S.card • (((1+7*(2*(1/16-1/10^5)))/15-ε) * Real.log (scaleZ ε x)) ≤
      ∑ p ∈ S, Real.log (p : ℝ) := by
    refine Finset.card_nsmul_le_sum S _ _ (fun p hp => ?_)
    rw [hS, Finset.mem_filter] at hp
    have := hp.2.2
    unfold expo at this
    exact (le_div_iff₀ hL).mp this
  rw [nsmul_eq_mul] at h2
  have hc : (1 : ℝ) / 10 ≤ (1+7*(2*(1/16-1/10^5)))/15-ε := by
    norm_num at hε8 ⊢; linarith
  have hcard : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have h3 : (S.card : ℝ) * ((1+7*(2*(1/16-1/10^5)))/15-ε) ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ hL
    rw [hlog] at h1
    linarith
  nlinarith

/-- The absolute value of a sifting indicator term of display 5.15 with support condition c. -/
theorem abs_ite_le_one {c : Prop} [Decidable c] {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    |if c then v else 0| ≤ 1 := by
  split_ifs
  · rw [abs_of_nonneg h0]; exact h1
  · simp

/-- A sifting indicator term with support condition c is dominated by any `G ≥ 0` that is 1 on
the support. -/
theorem abs_ite_le_of {c : Prop} [Decidable c] {v G : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1)
    (hG0 : 0 ≤ G) (hG : c → G = 1) : |if c then v else 0| ≤ G := by
  split_ifs with h
  · rw [abs_of_nonneg h0, hG h]; exact h1
  · simpa using hG0

/-- Page 53: the sifting indicator `ψ(n, w)` is at most 1. -/
theorem upperRough_le_one_kf (n : ℕ) (w : ℝ) : upperRough n w ≤ 1 := by
  unfold upperRough; split_ifs <;> norm_num

/-- The indicator of a condition is nonnegative. -/
theorem ind_nonneg (c : Prop) [Decidable c] : (0 : ℝ) ≤ (if c then (1 : ℝ) else 0) := by
  split_ifs <;> norm_num

/-- Finite sums: a double sum whose terms are dominated by a product. -/
theorem abs_sum2_le (D : Finset ℕ) (g : ℕ → ℝ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ p1 p2, |f p1 p2| ≤ g p2 * g p1) :
    |∑ p1 ∈ D, ∑ p2 ∈ D, f p1 p2| ≤ (∑ p ∈ D, g p) ^ 2 := by
  calc |∑ p1 ∈ D, ∑ p2 ∈ D, f p1 p2| ≤ ∑ p1 ∈ D, ∑ p2 ∈ D, g p2 * g p1 :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p1 _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p2 _ => hf p1 p2))
    _ = (∑ p ∈ D, g p) ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum]

/-- Finite sums: a triple sum whose terms are dominated by a product. -/
theorem abs_sum3_le (D : Finset ℕ) (g : ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ p1 p2 p3, |f p1 p2 p3| ≤ g p3 * g p2 * g p1) :
    |∑ p1 ∈ D, ∑ p2 ∈ D, ∑ p3 ∈ D, f p1 p2 p3| ≤ (∑ p ∈ D, g p) ^ 3 := by
  calc |∑ p1 ∈ D, ∑ p2 ∈ D, ∑ p3 ∈ D, f p1 p2 p3|
      ≤ ∑ p1 ∈ D, ∑ p2 ∈ D, ∑ p3 ∈ D, g p3 * g p2 * g p1 :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p1 _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p2 _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p3 _ => hf p1 p2 p3)))
    _ = (∑ p ∈ D, g p) ^ 3 := by
        simp only [pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum]

/-- Finite sums: a fourfold sum whose terms are dominated by a product. -/
theorem abs_sum4_le (D : Finset ℕ) (g : ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ p1 p2 p3 p4, |f p1 p2 p3 p4| ≤ g p4 * g p3 * g p2 * g p1) :
    |∑ p1 ∈ D, ∑ p2 ∈ D, ∑ p3 ∈ D, ∑ p4 ∈ D, f p1 p2 p3 p4| ≤ (∑ p ∈ D, g p) ^ 4 := by
  calc |∑ p1 ∈ D, ∑ p2 ∈ D, ∑ p3 ∈ D, ∑ p4 ∈ D, f p1 p2 p3 p4|
      ≤ ∑ p1 ∈ D, ∑ p2 ∈ D, ∑ p3 ∈ D, ∑ p4 ∈ D, g p4 * g p3 * g p2 * g p1 :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p1 _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p2 _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p3 _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun p4 _ => hf p1 p2 p3 p4))))
    _ = (∑ p ∈ D, g p) ^ 4 := by
        simp only [pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum]

/-- Shape of every bound below: a constant at most `10^4`, from `x ≥ 10^4`. -/
theorem logBounded_of_const {ε : ℝ} {b : ℝ → ℕ → ℝ}
    (h : ∀ x : ℝ, 1 ≤ x → ∀ m ∈ rightInterval ε x, |b x m| ≤ 10 ^ 4) : LogBounded52 ε 0 b :=
  ⟨10 ^ 4, fun x hx m hm => by
    rw [Real.rpow_zero, mul_one]; exact h x (le_trans (by norm_num) hx) m hm⟩

/-- A power of the count of large prime factors is at most `10^4`. -/
theorem count_pow_le {s : ℝ} (h0 : 0 ≤ s) (h : s ≤ 10) {k : ℕ} (hk : k ≤ 4) :
    s ^ k ≤ 10 ^ 4 :=
  (pow_le_pow_left₀ h0 h k).trans (pow_le_pow_right₀ (by norm_num) hk)

/-- The count of large prime factors is nonnegative. -/
theorem bigPrime_count_nonneg (ε x : ℝ) (m : ℕ) :
    0 ≤ ∑ p ∈ m.divisors,
      (if p.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p then (1 : ℝ) else 0) :=
  Finset.sum_nonneg fun p _ => by split_ifs <;> norm_num

/-- Page 50, display 5.15, first term: `ψ(m, Z^c1)` is an indicator, bounded by 1. -/
theorem logBounded_sieve (ε : ℝ) :
    LogBounded52 ε 0 (fun x m => upperRough m (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε))) :=
  logBounded_of_const fun x _ m _ => by
    rw [abs_of_nonneg (upperRough_nonneg _ _)]
    exact (upperRough_le_one_kf _ _).trans (by norm_num)

/-- Page 50, display 5.15, second sum: at most 10 primes `p1 ≥ Z^c1` divide m. -/
theorem logBounded_prime_sieve {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    LogBounded52 ε 0 (oneSieve ε) :=
  logBounded_of_const fun x hx m hm => by
    unfold oneSieve
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p1 _ => ?_)).trans
      ((bigPrime_count_le hε hε8 hx hm).trans (by norm_num))
    by_cases c : p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
    · rw [if_pos c, if_pos ⟨c.1, c.2.1⟩, abs_of_nonneg (upperRough_nonneg _ _)]
      exact upperRough_le_one_kf _ _
    · rw [if_neg c, abs_zero]; split_ifs <;> norm_num

/-- Page 50, display 5.15, third sum in a region where both exponents are at least c1: at
most `10^2` pairs. -/
theorem logBounded_twoSum {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {P : ℝ → ℝ → Prop}
    (hP : ∀ a b, P a b → (1+7*(2*(1/16-1/10^5)))/15-ε ≤ a ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ b) :
    LogBounded52 ε 0 (twoSum P ε) :=
  logBounded_of_const fun x hx m hm => by
    unfold twoSum
    refine (abs_sum2_le _ (fun p => if p.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p
      then (1 : ℝ) else 0) _ fun p1 p2 => ?_).trans
      (count_pow_le (bigPrime_count_nonneg ε x m) (bigPrime_count_le hε hε8 hx hm) (by norm_num))
    refine abs_ite_le_of (rough_nonneg _ _) (rough_le_one _ _)
      (mul_nonneg (ind_nonneg _) (ind_nonneg _)) fun c => ?_
    have := hP _ _ c.2.2.2.2
    rw [if_pos ⟨c.2.1, this.2⟩, if_pos ⟨c.1, this.1⟩]
    norm_num

/-- Pages 50 and 51, `Σ ψ(n3, Z^c1)` over a region where both exponents are at least c1: at
most `10^2` pairs. -/
theorem logBounded_twoSieve {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {P : ℝ → ℝ → Prop}
    (hP : ∀ a b, P a b → (1+7*(2*(1/16-1/10^5)))/15-ε ≤ a ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ b) :
    LogBounded52 ε 0 (twoSieve P ε) :=
  logBounded_of_const fun x hx m hm => by
    unfold twoSieve
    refine (abs_sum2_le _ (fun p => if p.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p
      then (1 : ℝ) else 0) _ fun p1 p2 => ?_).trans
      (count_pow_le (bigPrime_count_nonneg ε x m) (bigPrime_count_le hε hε8 hx hm) (by norm_num))
    refine abs_ite_le_of (upperRough_nonneg _ _) (upperRough_le_one_kf _ _)
      (mul_nonneg (ind_nonneg _) (ind_nonneg _)) fun c => ?_
    have := hP _ _ c.2.2.2.2
    rw [if_pos ⟨c.2.1, this.2⟩, if_pos ⟨c.1, this.1⟩]
    norm_num

/-- Page 51, the three prime sum in a region where all exponents are at least c1: at most
`10^3` triples. -/
theorem logBounded_threeSum {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {P : ℝ → ℝ → ℝ → Prop}
    (hP : ∀ a b c, P a b c → (1+7*(2*(1/16-1/10^5)))/15-ε ≤ a ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c) :
    LogBounded52 ε 0 (threeSum P ε) :=
  logBounded_of_const fun x hx m hm => by
    unfold threeSum
    refine (abs_sum3_le _ (fun p => if p.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p
      then (1 : ℝ) else 0) _ fun p1 p2 p3 => ?_).trans
      (count_pow_le (bigPrime_count_nonneg ε x m) (bigPrime_count_le hε hε8 hx hm) (by norm_num))
    refine abs_ite_le_of (rough_nonneg _ _) (rough_le_one _ _)
      (mul_nonneg (mul_nonneg (ind_nonneg _) (ind_nonneg _)) (ind_nonneg _)) fun c => ?_
    have := hP _ _ _ c.2.2.2.2.2.2
    rw [if_pos ⟨c.2.2.1, this.2.2⟩, if_pos ⟨c.2.1, this.2.1⟩, if_pos ⟨c.1, this.1⟩]
    norm_num

/-- Page 51, `Σ ψ(n4, Z^c1)` over a region where all exponents are at least c1: at most
`10^3` triples. -/
theorem logBounded_threeSieve {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {P : ℝ → ℝ → ℝ → Prop}
    (hP : ∀ a b c, P a b c → (1+7*(2*(1/16-1/10^5)))/15-ε ≤ a ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c) :
    LogBounded52 ε 0 (threeSieve P ε) :=
  logBounded_of_const fun x hx m hm => by
    unfold threeSieve
    refine (abs_sum3_le _ (fun p => if p.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p
      then (1 : ℝ) else 0) _ fun p1 p2 p3 => ?_).trans
      (count_pow_le (bigPrime_count_nonneg ε x m) (bigPrime_count_le hε hε8 hx hm) (by norm_num))
    refine abs_ite_le_of (upperRough_nonneg _ _) (upperRough_le_one_kf _ _)
      (mul_nonneg (mul_nonneg (ind_nonneg _) (ind_nonneg _)) (ind_nonneg _)) fun c => ?_
    have := hP _ _ _ c.2.2.2.2.2.2
    rw [if_pos ⟨c.2.2.1, this.2.2⟩, if_pos ⟨c.2.1, this.2.1⟩, if_pos ⟨c.1, this.1⟩]
    norm_num

/-- Page 51, the four prime sum in a region where all exponents are at least c1: at most
`10^4` quadruples. -/
theorem logBounded_fourSum {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {P : ℝ → ℝ → ℝ → ℝ → Prop}
    (hP : ∀ a b c d, P a b c d → (1+7*(2*(1/16-1/10^5)))/15-ε ≤ a ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d) :
    LogBounded52 ε 0 (fourSum P ε) :=
  logBounded_of_const fun x hx m hm => by
    unfold fourSum
    refine (abs_sum4_le _ (fun p => if p.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p
      then (1 : ℝ) else 0) _ fun p1 p2 p3 p4 => ?_).trans
      (count_pow_le (bigPrime_count_nonneg ε x m) (bigPrime_count_le hε hε8 hx hm) le_rfl)
    refine abs_ite_le_of (rough_nonneg _ _) (rough_le_one _ _)
      (mul_nonneg (mul_nonneg (mul_nonneg (ind_nonneg _) (ind_nonneg _)) (ind_nonneg _)) (ind_nonneg _)) fun c => ?_
    have := hP _ _ _ _ c.2.2.2.2.2.2.2.2
    rw [if_pos ⟨c.2.2.2.1, this.2.2.2⟩, if_pos ⟨c.2.2.1, this.2.2.1⟩, if_pos ⟨c.2.1, this.2.1⟩, if_pos ⟨c.1, this.1⟩]
    norm_num

/-- The base range `pairBase` of page 51 puts both exponents at or above c1. -/
theorem pairBase_ge {ε a b : ℝ} (h : pairBase ε a b) :
    (1+7*(2*(1/16-1/10^5)))/15-ε ≤ a ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ b :=
  ⟨h.1.trans h.2.1, h.1⟩

/-- Pointwise bound for the family of `leaf_kept_two_lemma33`. -/
theorem logBounded_two_lemma33 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    LogBounded52 ε 0
      (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ upperPairRegion ε a b) ε) :=
  logBounded_twoSum hε hε8 fun _ _ h => pairBase_ge h.1

/-- Pointwise bound for the family of `leaf_kept_two_lemma35_Q1`. -/
theorem logBounded_two_lemma35_Q1 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    LogBounded52 ε 0 (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ε) :=
  logBounded_twoSum hε hε8 fun _ _ h => pairBase_ge h.1

/-- Pointwise bound for the family of `leaf_kept_two_lemma35_Q2`. -/
theorem logBounded_two_lemma35_Q2 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    LogBounded52 ε 0 (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ ¬regionQ1 ε a b ∧ regionQ2 ε a b) ε) :=
  logBounded_twoSum hε hε8 fun _ _ h => pairBase_ge h.1

/-- Pointwise bound for the family of `leaf_kept_two_prime_product`. -/
theorem logBounded_two_prime_product {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    LogBounded52 ε 0 (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ ¬regionQ1 ε a b ∧ ¬regionQ2 ε a b ∧ ¬(a+2*b ≤ 1)) ε) :=
  logBounded_twoSum hε hε8 fun _ _ h => pairBase_ge h.1

/-- Pointwise bound for the family of `leaf_kept_D_sieve`. -/
theorem logBounded_D_sieve {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    LogBounded52 ε 0 (twoSieve (fun a b => pairBase ε a b ∧ regionD ε a b) ε) :=
  logBounded_twoSieve hε hε8 fun _ _ h => pairBase_ge h.1

/-- Pointwise bound for the family of `leaf_kept_D_three_sieve`. -/
theorem logBounded_D_three_sieve {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    LogBounded52 ε 0 (threeSieve (fun a b c => pairBase ε a b ∧ regionD ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) ε) :=
  logBounded_threeSieve hε hε8 fun _ _ _ h => ⟨(pairBase_ge h.1).1, (pairBase_ge h.1).2, h.2.2.1⟩

/-- Pointwise bound for the family of `leaf_kept_D_three_516`. -/
theorem logBounded_D_three_516 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    LogBounded52 ε 0 (threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε)) ε) :=
  logBounded_threeSum hε hε8 fun _ _ _ h => ⟨(pairBase_ge h.1).1, (pairBase_ge h.1).2, h.2.2.1⟩

/-- Pointwise bound for the family of `leaf_kept_D_four_lemma33`. -/
theorem logBounded_D_four_lemma33 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    LogBounded52 ε 0 (fourSum (fun a b c d => pairBase ε a b ∧ regionD ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d ∧ lowerFourCovered ε a b c d) ε) :=
  logBounded_fourSum hε hε8 fun _ _ _ _ h =>
    ⟨(pairBase_ge h.1).1, (pairBase_ge h.1).2, h.2.2.1, h.2.2.2.2.1⟩

/-! ### The full sum LEAFs, the paper's own statements

Each LEAF below is display 5.2 of page 43 for the FULL sum over J of one kept family, with
the lower end of the range of t at `exp(L^(1/3)/2)`. The paper states its lemmas for full
sums, so these are the paper's statements, except for the lower end: the paper has
`T0 = exp(L^(1/3))`. The wider range is a lab strengthening that the proofs are expected to
give, since the paper's tools, the mean value theorems and the zero free region input behind
Lemmas 33 to 35, do not use the exact value of T0 beyond `T0 = exp(c L^(1/3))`. QUESTION,
recorded in notes/fable-20261129/BHP1997-m1-keptfull.md. -/

/-- LEAF: page 49 Lemma 34 with `a_n` the indicator of `n = 1`: display 5.2 of page 43 for the
full sum over J of the first term `ψ(m, Z^c1)` of 5.15 on page 50. Class HARD. Full sum form
with base Y: `DecompC165d.upD52_lemma34_52` in Prep1122UpD52Split.lean. The lower end
`exp(L^(1/3)/2)` of the t range instead of the paper's `exp(L^(1/3))` is a lab strengthening
that the proof is expected to give, QUESTION. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_full_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2)
      (fun x m => upperRough m (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε))) := by
  sorry

/-- LEAF: page 49 Lemma 34 with `a_n` the indicator of primes `Z^c1 ≤ n ≤ Z^(1/2)`: display 5.2
of page 43 for the full sum over J of the second sum `Σ_{p1 n2 = m} ψ(n2, Z^c1)` of 5.15 on
page 50. Class HARD. Here `n ≤ 2 Y^(1/2)` is below the Lemma 34 bound `Y^(1/2 + θ2/4 - 2ε)`.
The lower end `exp(L^(1/3)/2)` instead of the paper's `exp(L^(1/3))` is a lab strengthening
that the proof is expected to give, QUESTION. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_full_prime_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2) (oneSieve ε) := by
  sorry

/-- LEAF: page 48 Lemma 33, regions R, P1, P2: display 5.2 of page 43 for the full sum over J of
the part of the third sum of 5.15 with `(β1, β2)` in `upperPairRegion` and outside D. Class
HARD. G = LMN with M, N the two prime polynomials. The lower end `exp(L^(1/3)/2)` instead of
the paper's `exp(L^(1/3))` is a lab strengthening that the proof is expected to give,
QUESTION. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_full_two_lemma33 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2)
      (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧ upperPairRegion ε a b) ε) := by
  sorry

/-- LEAF: page 50 Lemma 35, quadrilateral Q1: display 5.2 of page 43 for the full sum over J of
the part of the third sum of 5.15 with `(β1, β2)` in Q1, outside D, R, P1, P2. Class HARD. The
paper decomposes n3 by Lemma 34 and applies Lemma 33 with P1. The lower end `exp(L^(1/3)/2)`
instead of the paper's `exp(L^(1/3))` is a lab strengthening that the proof is expected to
give, QUESTION. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_full_two_lemma35_Q1 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2) (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ regionQ1 ε a b) ε) := by
  sorry

/-- LEAF: page 50 Lemma 35, quadrilateral Q2 in the repaired form of F-5023: display 5.2 of
page 43 for the full sum over J of the part of the third sum of 5.15 with `(β1, β2)` in Q2,
outside D, R, P1, P2, Q1. Class HARD. The paper decomposes n3 by Lemma 34 and applies Lemma 33
with P2. The lower end `exp(L^(1/3)/2)` instead of the paper's `exp(L^(1/3))` is a lab
strengthening that the proof is expected to give, QUESTION. CONDITIONAL on the cited
Theorem 4 and Lemma 9. -/
theorem leaf_full_two_lemma35_Q2 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2) (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ ¬regionQ1 ε a b ∧ regionQ2 ε a b) ε) := by
  sorry

/-- Display 5.2 integrand on a reversed interval is at most zero, because the integrand is
nonnegative. Used when the lower height `exp(L^(1/3)/2)` exceeds `Y`. -/
theorem integral52_reversed_nonpos_t12683 (S : Finset ℕ) (c : ℕ → ℂ) (T : ℝ) {a d : ℝ}
    (hda : d ≤ a) :
    (∫ t in a..d, ‖∑ m ∈ S, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
      (T ^ 2 + t ^ 2)) ≤ 0 := by
  rw [intervalIntegral.integral_symm]
  have := integral52_nonneg S c T hda
  linarith

/-- LEAF: NOT COVERED by a lemma of P0069, QUESTION. Display 5.2 of page 43 for the full sum
over J of the part of the third sum of 5.15 with `β1 + 2 β2 > 1`. On J for large x these are
the balanced products `m = p1 p2` of two primes, `p2 < p1 ≤ Z^(1/2)`, cofactor 1. Class HARD.
WARNING: no lemma of the paper covers this family; the printed 5.15 has `p1 < Y^(1/2)` and no
such term, and an independent falsifier of this burst confirmed that no lemma of the paper
covers it. Not refuted; needed for the lab `rawLower`. The lower end `exp(L^(1/3)/2)` instead
of `exp(L^(1/3))` is a lab strengthening, QUESTION. CONDITIONAL on the cited Theorem 4 and
Lemma 9. -/
theorem leaf_full_two_prime_product (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2) (twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ ¬regionQ1 ε a b ∧ ¬regionQ2 ε a b ∧ ¬(a+2*b ≤ 1)) ε) := by
  -- REST family of rawLower_kept_identity: β1 + 2 β2 > 1, cofactor 1 on m = p1 p2.
  -- Pointwise bound is logBounded_two_prime_product; display 5.2 needs dyadic boxes plus Theorem 4
  -- as in kept52_lemma33_block, but this exponent region is outside Lemma 33 and Lemma 35.
  intro A hA
  refine ⟨1, fun x hx q hq hqQ => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := hx
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx1
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hQ1 : 1 ≤ sieveQ ε x := le_trans hq hqQ
  have hQ0 : (0 : ℝ) < sieveQ ε x := by exact_mod_cast hQ1
  have hT2 : 0 < x ^ (11 / 20 + ε) / ((q : ℝ) * sieveQ ε x) := div_pos hY (mul_pos hq0 hQ0)
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hRHS : 0 ≤ (1 : ℝ) * (x ^ (11 / 20 + ε) /
      (x ^ (11 / 20 + ε) / ((q : ℝ) * sieveQ ε x)) ^ 2) * Real.log x ^ (-A) := by
    have := Real.rpow_nonneg hlog0 (-A)
    positivity
  set bfam := twoSum (fun a b => pairBase ε a b ∧ ¬regionD ε a b ∧
      ¬upperPairRegion ε a b ∧ ¬regionQ1 ε a b ∧ ¬regionQ2 ε a b ∧ ¬(a + 2 * b ≤ 1)) ε
  set χ := (1 : DirichletCharacter ℂ q)
  set c : ℕ → ℂ := fun m => (bfam x m : ℂ) * χ (m : ZMod q)
  set Tlow := Real.exp ((1 / 2) * Real.log x ^ (1 / 3 : ℝ))
  by_cases hTY : Tlow ≤ x ^ (11 / 20 + ε)
  · -- Main range: mean square of the two-prime polynomial on exp(L^(1/3)/2) ≤ |t| ≤ Y.
    -- The Montgomery-Vaughan mean value theorem gives the size Y / T2^2 with no log saving.
    -- Arbitrary L^(-A) needs a Type II estimate; Lemma 33 needs a leftover factor L of
    -- positive length, and here L has length 1. Theorem 4 and Lemma 9 do not supply (3.2).
    sorry
  · have hYlt : x ^ (11 / 20 + ε) < Tlow := not_le.mp hTY
    have hneg := integral52_reversed_nonpos_t12683 (rightInterval ε x) c
      (x ^ (11 / 20 + ε) / ((q : ℝ) * sieveQ ε x))
      (a := -x ^ (11 / 20 + ε)) (d := -Tlow) (neg_le_neg hYlt.le)
    have hpos := integral52_reversed_nonpos_t12683 (rightInterval ε x) c
      (x ^ (11 / 20 + ε) / ((q : ℝ) * sieveQ ε x))
      (a := Tlow) (d := x ^ (11 / 20 + ε)) hYlt.le
    have hsum :
        (∫ t in (-x ^ (11 / 20 + ε))..(-Tlow),
            ‖∑ m ∈ rightInterval ε x, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / ((q : ℝ) * sieveQ ε x)) ^ 2 + t ^ 2)) +
          (∫ t in Tlow..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / ((q : ℝ) * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 0 :=
      add_nonpos hneg hpos
    have hgoal :
        (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp ((1 / 2) * Real.log x ^ (1 / 3 : ℝ))),
            ‖∑ m ∈ rightInterval ε x, (bfam x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / ((q : ℝ) * sieveQ ε x)) ^ 2 + t ^ 2)) +
          (∫ t in (Real.exp ((1 / 2) * Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (bfam x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / ((q : ℝ) * sieveQ ε x)) ^ 2 + t ^ 2)) ≤ 0 := by
      simpa [Tlow, c] using hsum
    exact hgoal.trans hRHS

/-- LEAF: page 49 Lemma 34 with `a_n` the number of `n = p1 p2`, `(β1, β2)` in D, and page 51
"we may decompose once to get p1 p2 p3 n4 since p1 p2 ≤ Y^(1/2 + c3 - c1) ≤ Y^(1/2)": display
5.2 of page 43 for the full sum over J of `Σ ψ(n3, Z^c1)` over D. Class HARD. The lower end
`exp(L^(1/3)/2)` instead of the paper's `exp(L^(1/3))` is a lab strengthening that the proof
is expected to give, QUESTION. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_full_D_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2) (twoSieve (fun a b => pairBase ε a b ∧ regionD ε a b) ε) := by
  sorry

/-- LEAF: page 49 Lemma 34 with `a_n` the number of `n = p1 p2 p3`, and page 51 "We may
decompose once more if p1 p2 p3 ≤ Y^(1/2 + θ2/4 - 2ε)": display 5.2 of page 43 for the full
sum over J of `Σ ψ(n4, Z^c1)` over that part of D. Class HARD. Base Z gives
`n ≤ Z^(1/2 + θ2/4 - 2ε)`, a constant factor above the printed bound. The lower end
`exp(L^(1/3)/2)` instead of the paper's `exp(L^(1/3))` is a lab strengthening that the proof
is expected to give, QUESTION. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_full_D_three_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2) (threeSieve (fun a b c => pairBase ε a b ∧ regionD ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) ε) := by
  sorry

/-- LEAF: page 51 display 5.16 with Lemma 33: display 5.2 of page 43 for the full sum over J of
`Σ_{p1 p2 p3 n4 = m} ψ(n4, p3)` over D with `p1 p2 p3 > Z^(1/2 + θ2/4 - 2ε)`, "We shall show
that (5.1) and (5.2) hold". Class HARD. Lemma 33 with `|4 β4 + β3 - 2| ≤ θ2 - ε`. The lower end
`exp(L^(1/3)/2)` instead of the paper's `exp(L^(1/3))` is a lab strengthening that the proof
is expected to give, QUESTION. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_full_D_three_516 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2) (threeSum (fun a b c => pairBase ε a b ∧ regionD ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ ¬(a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε)) ε) := by
  sorry

/-- LEAF: page 51 "Lemma 33 applies to no grouping" read on the complement of E4, with page 48
Lemma 33: display 5.2 of page 43 for the full sum over J of `Σ_{p1 p2 p3 p4 n5 = m} ψ(n5, p4)`
over D with `p1 p2 p3 ≤ Z^(1/2 + θ2/4 - 2ε)` and a grouping in `lowerFourCovered`. Class HARD.
The lower end `exp(L^(1/3)/2)` instead of the paper's `exp(L^(1/3))` is a lab strengthening
that the proof is expected to give, QUESTION. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_full_D_four_lemma33 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    Full52 ε (1/2) (fourSum (fun a b c d => pairBase ε a b ∧ regionD ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ d ∧ lowerFourCovered ε a b c d) ε) := by
  sorry

/-! ### The assembly -/

/-- P0069 page 43 display 5.2 for the raw lower coefficient, uniform in the prefix cut, with
the exact type of `Fable1129M1Split.leaf_518_M1_prefix`. PROVED from the identity
`rawLower_kept_identity`, the prefix glue, the pointwise bounds above and
`Fable1129M1Cut.prefix52_of_full52`. CONDITIONAL ON the ten full sum LEAFs `leaf_full_*` of
this file and on the harmonic analysis LEAF `Fable1129M1Cut.leaf_cut_inequality`. The ten
prefix LEAFs `leaf_kept_*` are no longer used. -/
theorem leaf_518_M1_prefix_of_full (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) : Prefix52 ε (rawLower ε) := by
  have h0 := prefix52_of_full52 hε hε8 le_rfl (leaf_full_sieve h4 h9 hε hε8) (logBounded_sieve ε)
  have h1 := prefix52_neg (prefix52_of_full52 hε hε8 le_rfl (leaf_full_prime_sieve h4 h9 hε hε8)
    (logBounded_prime_sieve hε hε8))
  have h2 := prefix52_of_full52 hε hε8 le_rfl (leaf_full_two_lemma33 h4 h9 hε hε8)
    (logBounded_two_lemma33 hε hε8)
  have h3 := prefix52_of_full52 hε hε8 le_rfl (leaf_full_two_lemma35_Q1 h4 h9 hε hε8)
    (logBounded_two_lemma35_Q1 hε hε8)
  have h4' := prefix52_of_full52 hε hε8 le_rfl (leaf_full_two_lemma35_Q2 h4 h9 hε hε8)
    (logBounded_two_lemma35_Q2 hε hε8)
  have h5 := prefix52_of_full52 hε hε8 le_rfl (leaf_full_two_prime_product h4 h9 hε hε8)
    (logBounded_two_prime_product hε hε8)
  have h6 := prefix52_of_full52 hε hε8 le_rfl (leaf_full_D_sieve h4 h9 hε hε8)
    (logBounded_D_sieve hε hε8)
  have h7 := prefix52_neg (prefix52_of_full52 hε hε8 le_rfl
    (leaf_full_D_three_sieve h4 h9 hε hε8) (logBounded_D_three_sieve hε hε8))
  have h8 := prefix52_neg (prefix52_of_full52 hε hε8 le_rfl
    (leaf_full_D_three_516 h4 h9 hε hε8) (logBounded_D_three_516 hε hε8))
  have h9' := prefix52_of_full52 hε hε8 le_rfl (leaf_full_D_four_lemma33 h4 h9 hε hε8)
    (logBounded_D_four_lemma33 hε hε8)
  have hsum := prefix52_add (prefix52_add (prefix52_add (prefix52_add (prefix52_add
    (prefix52_add (prefix52_add (prefix52_add (prefix52_add h0 h1) h2) h3) h4') h5) h6) h7) h8) h9'
  obtain ⟨X, hX⟩ := rawLower_kept_identity hε hε8
  refine prefix52_congr hsum ⟨X, fun x hx m hm => ?_⟩
  have := hX x hx m hm
  linarith

/-- The assembly has exactly the type of the layer 1 LEAF. -/
example : type_of% @leaf_518_M1_prefix_of_full =
    type_of% @Fable1129M1Split.leaf_518_M1_prefix := rfl

end LeanLab.BHP1997.Fable1129M1KeptFull
