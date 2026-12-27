/-
P0069 Baker Harman Pintz 1997, page 49 Lemma 34 and page 50 display 5.15: display 5.2 of
page 43, full sum over J, for the two Lemma 34 families `ψ(m, Z^c1)` and
`Σ_{p1 n2 = m} ψ(n2, Z^c1)` of the lab decomposition. CLOUD S5, burst fable-20261129, step
m1-lemma34, stacked on Fable1129M1Kept.lean.

The lab Lemma 34 for display 5.2, `DecompC165d.upD52_lemma34_52`, sifts to `Y^c1`. The kept
families of Fable1129M1Kept.lean sift to `Z^c1` with `Z = 4Y`. This file

* defines `Full52Paper`, display 5.2 for the full sum over J with the paper's range of t;
* PROVES its closure under sums, sign and eventual equality on J;
* states ONE LEAF, `leaf_lemma34_base_shift`: display 5.2 for the difference between sifting
  to `Y^c1` and to `Z^c1`, which is the block `Y^c1 ≤ p1 < Z^c1` of the sum g_m in the proof of
  Lemma 34, pages 49 and 50, covered there by Lemma 33;
* PROVES `lemma34_baseZ`, Lemma 34 with the sieve bound `Z^c1`, from `upD52_lemma34_52` and
  that LEAF;
* PROVES `full52_kept_sieve` and `full52_kept_prime_sieve`, the full sum form of
  `Fable1129M1Kept.leaf_kept_sieve` and `leaf_kept_prime_sieve`, from `lemma34_baseZ`;
* PROVES the pointwise bounds `kept_sieve_logBounded` and `oneSieve_logBounded`.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1Kept
import LeanLab.BHP1997.Prep1122UpD52Split

namespace LeanLab.BHP1997.Fable1129M1Lemma34
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124 Fable1129M1Kept
open scoped BigOperators
open MeasureTheory

/-- P0069 page 43 display 5.2 for the principal character, for a coefficient family `b` on
the full interval J, with the paper's range `T0 ≤ |t| ≤ Y`, `T0 = exp(L^(1/3))`: the
conclusion of `DecompC165d.upD52_lemma34_52` and the integrand of
`Fable1129M1Kept.Prefix52` with no cut. -/
def Full52Paper (ε : ℝ) (b : ℝ → ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
    (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
        ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
        ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
      C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
        Real.log x ^ (-A)

/-- Pages 43 and 52: display 5.2 for the full sum is closed under sums. This is
`Lower52Add1124.lower52_add`. -/
theorem full52_add {ε : ℝ} {b1 b2 : ℝ → ℕ → ℝ} (h1 : Full52Paper ε b1)
    (h2 : Full52Paper ε b2) : Full52Paper ε (fun x m => b1 x m + b2 x m) :=
  lower52_add b1 b2 h1 h2

/-- Pages 43 and 52: display 5.2 for the full sum is unchanged under a change of sign. This is
`Lower52Add1124.lower52_neg`. -/
theorem full52_neg {ε : ℝ} {b : ℝ → ℕ → ℝ} (h : Full52Paper ε b) :
    Full52Paper ε (fun x m => -b x m) :=
  lower52_neg b h

/-- Pages 43 and 52: display 5.2 for the full sum only sees the coefficients on J for large x.
The full sum form of `Fable1129M1Kept.prefix52_congr`, same proof. -/
theorem full52_congr {ε : ℝ} {b b' : ℝ → ℕ → ℝ} (h : Full52Paper ε b)
    (hbb : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, b x m = b' x m) :
    Full52Paper ε b' := by
  intro A hA
  obtain ⟨C, hC⟩ := h A hA
  obtain ⟨X, hX⟩ := hbb
  refine ⟨max (max C X) (max 1 |C|), fun x hx q hq hqs => ?_⟩
  have hx1 : C ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxo : 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hCc : |C| ≤ max (max C X) (max 1 |C|) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have e : ∀ t : ℝ, (∑ m ∈ rightInterval ε x, (b' x m : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      ∑ m ∈ rightInterval ε x, (b x m : ℂ) *
      (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) :=
    fun t => Finset.sum_congr rfl fun m hm => by rw [hX x hx2 m hm]
  simp_rw [e]
  refine (hC x hx1 q hq hqs).trans ?_
  have hK0 : 0 ≤ x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 *
      Real.log x ^ (-A) := by
    have := Real.rpow_nonneg (Real.log_nonneg hxo) (-A)
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) (11 / 20 + ε)
    positivity
  have h3 : C ≤ max (max C X) (max 1 |C|) := (le_abs_self C).trans hCc
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 hK0

/-- For `ε ≤ 10^{-8}` the page 50 exponent `c1` is positive, so the sieve bases `Y^c1` and
`Z^c1` increase with the base. P0069 page 50. -/
theorem upperC1_pos_t12749 {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) : 0 < upperC1 ε := by
  unfold upperC1
  norm_num
  linarith

/-- The same exponent is at most `1/8`. P0069 page 50, `c1 = (1 + 7 θ2)/15 - ε`. -/
theorem upperC1_le_eighth_t12749 {ε : ℝ} (hε : 0 < ε) : upperC1 ε ≤ 1 / 8 := by
  unfold upperC1
  norm_num
  linarith

/-- Pages 49 and 50: every prime in the extra block is at least `Y^ε` once `Y ≥ 1`, so the
paper's appeal to Lemma 33 applies to this block. -/
theorem block_prime_ge_Yeps_t12749 {ε x p : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hY : 1 ≤ x ^ (11 / 20 + ε))
    (hp : (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ p) :
    (x ^ (11 / 20 + ε)) ^ ε ≤ p := by
  have hc : ε ≤ upperC1 ε := by
    unfold upperC1
    norm_num
    linarith
  exact (Real.rpow_le_rpow_of_exponent_le hY hc).trans hp

/-- `Z = 4Y` and `c1 ≤ 1/8` give `Z^c1 ≤ 2 Y^c1`, so the extra prime block sits in one
dyadic window of length `P = Y^c1`. P0069 pages 49 and 50. -/
theorem scaleZ_c1_le_two_Y_c1_t12749 {ε x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hx : 0 ≤ x) :
    scaleZ ε x ^ upperC1 ε ≤ 2 * (x ^ (11 / 20 + ε)) ^ upperC1 ε := by
  have hY : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx _
  have hc0 : 0 ≤ upperC1 ε := (upperC1_pos_t12749 hε8).le
  unfold scaleZ shortY
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hY]
  have h4 : (4 : ℝ) ^ upperC1 ε ≤ 2 := by
    have hle : (4 : ℝ) ^ upperC1 ε ≤ (4 : ℝ) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (upperC1_le_eighth_t12749 hε)
    have hpow : (4 : ℝ) ^ (1 / 8 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h24 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)
    exact hle.trans (hpow ▸ h24)
  have hYp : 0 ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε := Real.rpow_nonneg hY _
  nlinarith

/-- LEAF: P0069 pages 49 and 50, proof of Lemma 34, the sum g_m, one more block of p1: "if
P ≥ Y^ε we may obtain 5.1 and 5.2 from Lemma 33", for the primes `Y^c1 ≤ p1 < Z^c1`,
`Z = 4Y`. Class HARD. Conclusion 5.2 of page 43, principal character, full sum. `c` is the sum
over `n l = k`, `n ≤ Y^(1/2 + θ2/4 - 2ε)`, of `a_n (ψ(l, Y^c1) - ψ(l, Z^c1))`; by Buchstab's
identity the bracket is the sum of `ψ(l / p1, p1)` over the primes `p1 | l` in that block.
This LEAF is the whole cost for Lemma 34 of the lab's exponent base Z. `(a_n)` satisfies 3.1
as in `upD52_lemma34_52`. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem leaf_lemma34_base_shift (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℝ)
    (hc : ∀ x k, c x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * (upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε) -
          upperRough (k / n) (scaleZ ε x ^ upperC1 ε))) :
    Full52Paper ε c := by
  have hc' : ∀ x : ℝ, 0 ≤ x → ∀ k : ℕ, c x k =
      ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
            (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
          (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
            (p : ℝ) < scaleZ ε x ^ upperC1 ε),
          upperRough (k / n / p) (p : ℝ) := by
    intro x hx k
    rw [hc]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hY : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx _
    have hc1 : 0 ≤ upperC1 ε := by
      unfold upperC1
      norm_num
      linarith
    rw [upper_rough_buchstab_step (k / n) (show
      (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ scaleZ ε x ^ upperC1 ε by
        unfold scaleZ shortY
        exact Real.rpow_le_rpow hY (by linarith) hc1)]
    ring
  refine upD52_gbig_of_wellspaced c ?_
  intro A hA
  -- Attempt 1, 2026-12-27 FREE-cursor task12749: the extra primes sit in one dyadic window
  -- `Y^c1 ≤ p < Z^c1 ≤ 2 Y^c1` and satisfy `p ≥ Y^ε`, so page 50 asks for Lemma 33.
  -- The remaining well-spaced sum still needs display 3.2 for the prime polynomial.
  refine ⟨1, fun x hx q hq hqQ u v huv hlen hrange S hS hsp => ?_⟩
  have hx1 : 1 ≤ x := hx
  have hx0 : 0 ≤ x := le_trans (by norm_num : (0 : ℝ) ≤ 1) hx1
  have hY1 : 1 ≤ x ^ (11 / 20 + ε) :=
    Real.one_le_rpow hx1 (by linarith)
  have hblock := scaleZ_c1_le_two_Y_c1_t12749 hε hε8 hx0
  have hpY : ∀ p : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ p →
      (x ^ (11 / 20 + ε)) ^ ε ≤ p :=
    fun p hp => block_prime_ge_Yeps_t12749 hε hε8 hY1 hp
  simp_rw [hc' x hx0]
  -- Attempt 2: a trivial size bound. `|D(t)| ≪ Y^{1/2} L^B` and `|S| ≪ T2` give a
  -- well-spaced sum of size `Y^2 / (q Q) L^B`, larger than the target `Y L^{-A}`.
  -- Attempt 3: Montgomery-Vaughan mean square, `kept52_mvt_lemma1`, gives `q Y L^C` with no
  -- arbitrary log saving. Display 5.2 needs `Y L^{-A}`. Theorem 4 needs 3.2 on one factor.
  -- Lemma 9 is a fourth moment of character partial sums, not that saving.
  sorry

/-- P0069 page 49, Lemma 34 with the sieve bound `Z^c1`, `Z = 4Y`, in place of `Y^c1`:
display 5.2, full sum, for `b_k = Σ_{n l = k, n ≤ Y^(1/2 + θ2/4 - 2ε)} a_n ψ(l, Z^c1)` on J
for large x. PROVED from `DecompC165d.upD52_lemma34_52` and `leaf_lemma34_base_shift`.
CONDITIONAL ON that LEAF and on the open leaves of `upD52_lemma34_52`. -/
theorem lemma34_baseZ (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (b : ℝ → ℕ → ℝ)
    (hb : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ k ∈ rightInterval ε x,
      b x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * upperRough (k / n)
          (scaleZ ε x ^ ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε))) :
    Full52Paper ε b := by
  have h1 : Full52Paper ε (fun x k => ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε)) :=
    upD52_lemma34_52 h4 h9 hε hε8 a _ ha (fun _ _ _ _ => rfl)
  have h2 := leaf_lemma34_base_shift h4 h9 hε hε8 a ha _ (fun _ _ => rfl)
  refine full52_congr (full52_add h1 (full52_neg h2)) ?_
  obtain ⟨X, hX⟩ := hb
  refine ⟨X, fun x hx k hk => ?_⟩
  rw [hX x hx k hk]
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [upperC1]
  ring

/-- P0069 page 50 display 5.15, first term, with page 49 Lemma 34 for `a_n` the indicator of
`n = 1`: display 5.2, full sum, for `ψ(m, Z^c1)`. The full sum form of
`Fable1129M1Kept.leaf_kept_sieve`. PROVED from `lemma34_baseZ`; CONDITIONAL ON
`leaf_lemma34_base_shift` and the open leaves of `upD52_lemma34_52`. -/
theorem full52_kept_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    Full52Paper ε (fun x m =>
      upperRough m (scaleZ ε x ^ ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε))) := by
  refine lemma34_baseZ h4 h9 hε hε8 (fun _ n => if n = 1 then 1 else 0) (B := 0)
    ⟨1, fun x n => by split_ifs <;> simp⟩ _ ⟨1, fun x hx k hk => ?_⟩
  have hk0 : k ≠ 0 := by
    have := (Finset.mem_Ioc.mp hk).1
    omega
  have hY : (1 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx (by linarith)
  have h1 : (1 : ℕ) ∈ k.divisors.filter (fun n : ℕ =>
      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)) := by
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, hk0⟩, ?_⟩
    have := Real.one_le_rpow hY
      (by norm_num; linarith : (0 : ℝ) ≤ 1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)
    exact_mod_cast this
  rw [Finset.sum_eq_single_of_mem 1 h1 (fun n _ hn => by simp [hn])]
  simp

/-- P0069 page 50 display 5.15, second sum, with page 49 Lemma 34 for `a_n` the indicator of
the primes `Z^c1 ≤ n ≤ Z^(1/2)`: display 5.2, full sum, for
`Σ_{p1 n2 = m} ψ(n2, Z^c1)`. The full sum form of `Fable1129M1Kept.leaf_kept_prime_sieve`.
The range `n ≤ Y^(1/2 + θ2/4 - 2ε)` of Lemma 34 holds since `n ≤ Z^(1/2) = 2 Y^(1/2)`.
PROVED from `lemma34_baseZ`; CONDITIONAL ON `leaf_lemma34_base_shift` and the open leaves of
`upD52_lemma34_52`. -/
theorem full52_kept_prime_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    Full52Paper ε (oneSieve ε) := by
  refine lemma34_baseZ h4 h9 hε hε8 (fun x n =>
      if n.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x n ∧ expo ε x n ≤ 1/2 then 1 else 0)
    (B := 0) ⟨1, fun x n => by split_ifs <;> simp⟩ _ ⟨(4 : ℝ) ^ 40, fun x hx k hk => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hLx : 40 * Real.log 4 ≤ Real.log x := by
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_pow] at this
  have hLY : Real.log (x ^ (11 / 20 + ε)) = (11 / 20 + ε) * Real.log x := Real.log_rpow hx0 _
  have hLZ : Real.log (scaleZ ε x) = Real.log 4 + (11 / 20 + ε) * Real.log x := by
    unfold scaleZ shortY
    rw [Real.log_mul (by norm_num) hY0.ne', hLY]
  have hLZ0 : 0 < Real.log (scaleZ ε x) := by rw [hLZ]; nlinarith
  unfold oneSieve
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hP : n.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x n ∧ expo ε x n ≤ 1/2
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hP.1.pos
    have hQ : (n : ℝ) ≤
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) := by
      rw [← Real.log_le_log_iff hn0 (Real.rpow_pos_of_pos hY0 _), Real.log_rpow hY0, hLY]
      have h2 : Real.log n ≤ 1 / 2 * Real.log (scaleZ ε x) := by
        have := hP.2.2
        unfold expo at this
        exact (div_le_iff₀ hLZ0).mp this
      rw [hLZ] at h2
      have hc : 1 / 80 ≤ ((2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) * (11 / 20 + ε) := by
        nlinarith
      have hLx0 : 0 ≤ Real.log x := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hc hLx0]
    rw [if_pos hQ, if_pos hP, if_pos hP, one_mul]
  · rw [if_neg hP]
    split_ifs <;> simp

/-! ### Pointwise bounds for the two families -/

/-- Page 43, the size condition of Lemma 29 for the family `ψ(m, Z^c1)`: it is an indicator,
so it is bounded by 1. In the shape `|b(m)| ≤ C L^B` on J for large x, with `B = 0`. -/
theorem kept_sieve_logBounded (ε : ℝ) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ m ∈ rightInterval ε x,
      |upperRough m (scaleZ ε x ^ ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε))| ≤
        C * Real.log x ^ (0 : ℝ) := by
  refine ⟨1, fun x _ m _ => ?_⟩
  rw [Real.rpow_zero, mul_one]
  unfold upperRough
  split_ifs <;> simp

/-- Page 50 display 5.15, second sum: `Σ_{p1 n2 = m} ψ(n2, Z^c1)` is at most the number of
prime factors of m. -/
theorem oneSieve_abs_le (ε x : ℝ) (m : ℕ) (hm : m ≠ 0) :
    |oneSieve ε x m| ≤ (m.primeFactors.card : ℝ) := by
  unfold oneSieve
  have h1 : ∀ p1 ∈ m.divisors, |(if p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧
      expo ε x p1 ≤ 1/2
      then upperRough (m / p1) (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) else 0)| ≤
      if p1 ∈ m.primeFactors then (1 : ℝ) else 0 := by
    intro p1 hp1
    by_cases hP : p1.Prime ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ expo ε x p1 ∧ expo ε x p1 ≤ 1/2
    · rw [if_pos hP, if_pos (Nat.mem_primeFactors.mpr
        ⟨hP.1, Nat.dvd_of_mem_divisors hp1, hm⟩)]
      unfold upperRough
      split_ifs <;> simp
    · rw [if_neg hP]
      split_ifs <;> simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans ?_)
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_le_card Finset.inter_subset_right

/-- The number of prime factors of `m ≥ 1` is at most `log m / log 2`, in the form
`ω(m) log 2 ≤ log m`. Standard: the product of the distinct prime factors divides m. -/
theorem card_primeFactors_mul_log_two_le (m : ℕ) (hm : m ≠ 0) :
    (m.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log m := by
  have h1 : 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 : 2 ^ m.primeFactors.card ≤ m :=
    h1.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m))
  have h3 : ((2 : ℝ)) ^ m.primeFactors.card ≤ (m : ℝ) := by exact_mod_cast h2
  have := Real.log_le_log (by positivity) h3
  rwa [Real.log_pow] at this

/-- Page 43, the size condition of Lemma 29 for the second sum of 5.15 on page 50, in the shape
`|b(m)| ≤ C L^B` on J for large x, with `B = 1`: the sum has at most `ω(m) ≤ log m / log 2`
terms, each 0 or 1, and `m ≤ 2Y ≤ x^2`. -/
theorem oneSieve_logBounded {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ m ∈ rightInterval ε x,
      |oneSieve ε x m| ≤ C * Real.log x ^ (1 : ℝ) := by
  refine ⟨3, fun x hx m hm => ?_⟩
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hm
  have hm0 : m ≠ 0 := by omega
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx0.le _
  have hYx : x ^ (11 / 20 + ε) ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : 11 / 20 + ε ≤ 1)
    rwa [Real.rpow_one] at this
  have hmY : (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) :=
    (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by positivity))
  have hmx : (m : ℝ) ≤ x ^ 2 := by nlinarith
  have hm1 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hlm : Real.log m ≤ 2 * Real.log x := by
    have := Real.log_le_log hm1 hmx
    rwa [Real.log_pow] at this
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hc := card_primeFactors_mul_log_two_le m hm0
  have hcard : (0 : ℝ) ≤ (m.primeFactors.card : ℝ) := Nat.cast_nonneg _
  rw [Real.rpow_one]
  refine (oneSieve_abs_le ε x m hm0).trans ?_
  nlinarith

/-! ### The D family of page 51, first decomposition -/

/-- Page 51, "we may decompose once to get p1 p2 p3 n4": the coefficient `a_n` of Lemma 34 for
the D part of display 5.15, the number of ways to write `n = p1 p2` with primes `p2 < p1` and
`(β1, β2)` in a region `P`. -/
noncomputable def pairCount (P : ℝ → ℝ → Prop) (ε x : ℝ) (n : ℕ) : ℝ :=
  ∑ p1 ∈ n.divisors, ∑ p2 ∈ n.divisors,
    if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 = n ∧ P (expo ε x p1) (expo ε x p2)
    then 1 else 0

/-- 3.1 on page 9 for `pairCount`: it is at most `τ(n)^2`. -/
theorem pairCount_abs_le (P : ℝ → ℝ → Prop) (ε x : ℝ) (n : ℕ) :
    |pairCount P ε x n| ≤ 1 * ((n.divisors.card : ℕ) : ℝ) ^ (2 : ℝ) := by
  unfold pairCount
  have h1 : ∀ p1 ∈ n.divisors, |∑ p2 ∈ n.divisors,
      (if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 = n ∧ P (expo ε x p1) (expo ε x p2)
      then (1 : ℝ) else 0)| ≤ (n.divisors.card : ℝ) := by
    intro p1 _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ p2 ∈ n.divisors, |(if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 = n ∧
        P (expo ε x p1) (expo ε x p2) then (1 : ℝ) else 0)| ≤ 1 := by
      intro p2 _
      split_ifs <;> simp
    simpa using Finset.sum_le_sum this
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, one_mul, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, sq]

/-- Page 51, the reindexing `p1 p2 n3 = m` as `n n3 = m` with `n = p1 p2`: the two prime sieve
sum is the Lemma 34 convolution of `pairCount` with `ψ(., w)`. -/
theorem twoSieve_eq_convolution (P : ℝ → ℝ → Prop) (ε x : ℝ) (m : ℕ) (hm : m ≠ 0) :
    twoSieve P ε x m = ∑ n ∈ m.divisors, pairCount P ε x n *
      upperRough (m / n) (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) := by
  set w := scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε) with hw
  -- extend the sums defining pairCount from the divisors of n to the divisors of m
  have hext : ∀ n ∈ m.divisors, pairCount P ε x n =
      ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
        if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 = n ∧ P (expo ε x p1) (expo ε x p2)
        then (1 : ℝ) else 0 := by
    intro n hn
    have hnm : n ∣ m := Nat.dvd_of_mem_divisors hn
    have hn0 : n ≠ 0 := fun h => hm (by simpa [h] using hnm)
    unfold pairCount
    rw [← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_subset (Finset.product_subset_product
      (Nat.divisors_subset_of_dvd hm hnm) (Nat.divisors_subset_of_dvd hm hnm)) ?_
    rintro ⟨p1, p2⟩ _ hnot
    simp only
    rw [if_neg]
    rintro ⟨-, -, -, hprod, -⟩
    apply hnot
    rw [Finset.mem_product]
    exact ⟨Nat.mem_divisors.mpr ⟨Dvd.intro _ hprod, hn0⟩,
      Nat.mem_divisors.mpr ⟨Dvd.intro_left _ hprod, hn0⟩⟩
  rw [Finset.sum_congr rfl fun n hn => by rw [hext n hn]]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold twoSieve
  refine Finset.sum_congr rfl fun p1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p2 _ => ?_
  rw [← hw]
  by_cases hd : p1 * p2 ∣ m
  · rw [Finset.sum_eq_single_of_mem (p1 * p2) (Nat.mem_divisors.mpr ⟨hd, hm⟩)]
    · by_cases hc : p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ P (expo ε x p1) (expo ε x p2)
      · rw [if_pos ⟨hc.1, hc.2.1, hc.2.2.1, hd, hc.2.2.2⟩,
          if_pos ⟨hc.1, hc.2.1, hc.2.2.1, rfl, hc.2.2.2⟩, one_mul]
      · rw [if_neg (by rintro ⟨h1, h2, h3, -, h5⟩; exact hc ⟨h1, h2, h3, h5⟩),
          if_neg (by rintro ⟨h1, h2, h3, -, h5⟩; exact hc ⟨h1, h2, h3, h5⟩), zero_mul]
    · intro n _ hne
      rw [if_neg (by rintro ⟨-, -, -, h, -⟩; exact hne h.symm), zero_mul]
  · rw [if_neg (by rintro ⟨-, -, -, h, -⟩; exact hd h)]
    refine (Finset.sum_eq_zero fun n hn => ?_).symm
    rw [if_neg (by rintro ⟨-, -, -, h, -⟩; exact hd (h ▸ Nat.dvd_of_mem_divisors hn)), zero_mul]

/-- Page 51, "since p1 p2 ≤ Y^(1/2 + c3 - c1) ≤ Y^(1/2)": for large x, `pairCount` over D
vanishes outside the range `n ≤ Y^(1/2 + θ2/4 - 2ε)` of Lemma 34. With base Z the product is at
most `Z^(0.44)`, which is below `Y^(1/2)` once `Y ≥ 4^20`. -/
theorem pairCount_D_eq_zero {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {x : ℝ}
    (hx : (4 : ℝ) ^ 40 ≤ x) (n : ℕ)
    (hn : ¬ (n : ℝ) ≤
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)) :
    pairCount (fun a b => pairBase ε a b ∧ regionD ε a b) ε x n = 0 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hLx : 40 * Real.log 4 ≤ Real.log x := by
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_pow] at this
  have hLY : Real.log (x ^ (11 / 20 + ε)) = (11 / 20 + ε) * Real.log x := Real.log_rpow hx0 _
  have hLZ : Real.log (scaleZ ε x) = Real.log 4 + (11 / 20 + ε) * Real.log x := by
    unfold scaleZ shortY
    rw [Real.log_mul (by norm_num) hY0.ne', hLY]
  have hLYlow : 20 * Real.log 4 ≤ (11 / 20 + ε) * Real.log x := by nlinarith
  have hLZ0 : 0 < Real.log (scaleZ ε x) := by rw [hLZ]; linarith
  unfold pairCount
  refine Finset.sum_eq_zero fun p1 _ => Finset.sum_eq_zero fun p2 _ => ?_
  rw [if_neg]
  rintro ⟨hp1, hp2, -, hprod, hbase, hD⟩
  apply hn
  have hp1r : (0 : ℝ) < p1 := by exact_mod_cast hp1.pos
  have hp2r : (0 : ℝ) < p2 := by exact_mod_cast hp2.pos
  have hnr : (n : ℝ) = (p1 : ℝ) * (p2 : ℝ) := by rw [← hprod]; push_cast; ring
  have e1 : Real.log p1 = expo ε x p1 * Real.log (scaleZ ε x) := by
    unfold expo; rw [div_mul_cancel₀ _ hLZ0.ne']
  have e2 : Real.log p2 = expo ε x p2 * Real.log (scaleZ ε x) := by
    unfold expo; rw [div_mul_cancel₀ _ hLZ0.ne']
  unfold pairBase at hbase
  unfold regionD at hD
  have hab : expo ε x p1 + expo ε x p2 ≤ 44 / 100 := by linarith [hbase.1, hbase.2.1, hbase.2.2]
  rw [hnr, ← Real.log_le_log_iff (mul_pos hp1r hp2r) (Real.rpow_pos_of_pos hY0 _),
    Real.log_rpow hY0, hLY, Real.log_mul hp1r.ne' hp2r.ne', e1, e2, hLZ]
  rw [hLZ] at hLZ0
  have h1 := mul_le_mul_of_nonneg_right hab hLZ0.le
  have he : 53 / 100 ≤ 1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε := by linarith
  have h2 := mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ (11 / 20 + ε) * Real.log x)
  nlinarith

/-- P0069 page 51, the first decomposition of the D part of display 5.15, with page 49
Lemma 34 for `a_n` the number of `n = p1 p2` with `(β1, β2)` in D: display 5.2, full sum, for
`Σ_D ψ(m/(p1 p2), Z^c1)`. The full sum form of `Fable1129M1Kept.leaf_kept_D_sieve`. PROVED
from `lemma34_baseZ`; CONDITIONAL ON `leaf_lemma34_base_shift` and the open leaves of
`upD52_lemma34_52`. -/
theorem full52_kept_D_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    Full52Paper ε (twoSieve (fun a b => pairBase ε a b ∧ regionD ε a b) ε) := by
  refine lemma34_baseZ h4 h9 hε hε8
    (pairCount (fun a b => pairBase ε a b ∧ regionD ε a b) ε) (B := 2)
    ⟨1, fun x n => pairCount_abs_le _ ε x n⟩ _ ⟨(4 : ℝ) ^ 40, fun x hx k hk => ?_⟩
  have hk0 : k ≠ 0 := by
    have := (Finset.mem_Ioc.mp hk).1
    omega
  rw [twoSieve_eq_convolution _ ε x k hk0, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hQ : (n : ℝ) ≤
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)
  · rw [if_pos hQ]
  · rw [if_neg hQ, pairCount_D_eq_zero hε hε8 hx n hQ, zero_mul]

/-- Pages 50 and 51: a two prime sieve sum is at most the square of the number of prime
factors of m. -/
theorem twoSieve_abs_le (P : ℝ → ℝ → Prop) (ε x : ℝ) (m : ℕ) (hm : m ≠ 0) :
    |twoSieve P ε x m| ≤ (m.primeFactors.card : ℝ) ^ 2 := by
  unfold twoSieve
  set w := scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)
  have hI : (∑ p ∈ m.divisors, if p ∈ m.primeFactors then (1 : ℝ) else 0) ≤
      (m.primeFactors.card : ℝ) := by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hI0 : (0 : ℝ) ≤ ∑ p ∈ m.divisors, if p ∈ m.primeFactors then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun p _ => by split_ifs <;> simp
  have hterm : ∀ p1 ∈ m.divisors, ∀ p2 ∈ m.divisors,
      |(if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧ P (expo ε x p1) (expo ε x p2)
        then upperRough (m / (p1 * p2)) w else 0)| ≤
      (if p1 ∈ m.primeFactors then (1 : ℝ) else 0) *
        (if p2 ∈ m.primeFactors then (1 : ℝ) else 0) := by
    intro p1 _ p2 _
    by_cases hc : p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧ P (expo ε x p1) (expo ε x p2)
    · obtain ⟨hp1, hp2, hlt, hd, hP⟩ := hc
      rw [if_pos ⟨hp1, hp2, hlt, hd, hP⟩,
        if_pos (Nat.mem_primeFactors.mpr ⟨hp1, (Dvd.intro _ rfl).trans hd, hm⟩),
        if_pos (Nat.mem_primeFactors.mpr ⟨hp2, (Dvd.intro_left _ rfl).trans hd, hm⟩)]
      unfold upperRough
      split_ifs <;> simp
    · rw [if_neg hc]
      split_ifs <;> simp
  calc |∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
        if p1.Prime ∧ p2.Prime ∧ p2 < p1 ∧ p1 * p2 ∣ m ∧ P (expo ε x p1) (expo ε x p2)
        then upperRough (m / (p1 * p2)) w else 0|
      ≤ ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors,
          (if p1 ∈ m.primeFactors then (1 : ℝ) else 0) *
            (if p2 ∈ m.primeFactors then (1 : ℝ) else 0) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p1 h1 =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p2 h2 =>
            hterm p1 h1 p2 h2))
    _ = (∑ p ∈ m.divisors, if p ∈ m.primeFactors then (1 : ℝ) else 0) *
          (∑ p ∈ m.divisors, if p ∈ m.primeFactors then (1 : ℝ) else 0) := by
        rw [Finset.sum_mul_sum]
    _ ≤ (m.primeFactors.card : ℝ) ^ 2 := by nlinarith

/-- For `x ≥ 3` and m in J, the number of prime factors of m is at most `3 log x`, from
`ω(m) log 2 ≤ log m` and `m ≤ 2Y ≤ x^2`. -/
theorem card_primeFactors_le_three_log {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {x : ℝ}
    (hx : 3 ≤ x) {m : ℕ} (hm : m ∈ rightInterval ε x) :
    (m.primeFactors.card : ℝ) ≤ 3 * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hm
  have hm0 : m ≠ 0 := by omega
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx0.le _
  have hYx : x ^ (11 / 20 + ε) ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : 11 / 20 + ε ≤ 1)
    rwa [Real.rpow_one] at this
  have hmY : (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) :=
    (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by positivity))
  have hmx : (m : ℝ) ≤ x ^ 2 := by nlinarith
  have hm1 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hlm : Real.log m ≤ 2 * Real.log x := by
    have := Real.log_le_log hm1 hmx
    rwa [Real.log_pow] at this
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hc := card_primeFactors_mul_log_two_le m hm0
  have hcard : (0 : ℝ) ≤ (m.primeFactors.card : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Page 43, the size condition of Lemma 29 for a two prime sieve sum of page 51, in the shape
`|b(m)| ≤ C L^B` on J for large x, with `B = 2`. -/
theorem twoSieve_logBounded (P : ℝ → ℝ → Prop) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ m ∈ rightInterval ε x,
      |twoSieve P ε x m| ≤ C * Real.log x ^ (2 : ℝ) := by
  refine ⟨9, fun x hx m hm => ?_⟩
  have hm0 : m ≠ 0 := by
    have := (Finset.mem_Ioc.mp hm).1
    omega
  have hc := card_primeFactors_le_three_log hε hε8 (by linarith : (3 : ℝ) ≤ x) hm
  have hcard : (0 : ℝ) ≤ (m.primeFactors.card : ℝ) := Nat.cast_nonneg _
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine (twoSieve_abs_le P ε x m hm0).trans ?_
  nlinarith

end LeanLab.BHP1997.Fable1129M1Lemma34
