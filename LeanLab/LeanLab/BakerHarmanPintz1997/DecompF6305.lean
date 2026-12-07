/-
Split of `middle_prime_transfer` in LeanLab.BakerHarmanPintz1997.Decomp409c into leaves.
P0069 page 31, the middle pm range x^0.4 < mp <= x^0.46. The sealed statement is
unchanged and is restated verbatim in `middle_prime_transfer_F6305`.

The paper groups m with p and invokes Lemma 13 (page 31) for the middle range.
Lemma 13 is a cited input; its prime-block version `lemma13_prime_block` in
Decomp546a takes a fixed prime p and returns Holds42 for `conv2` of
`primeGroupedCoeff`. The gap is summing over primes p dividing u = m*p.

Leaf 1, `leaf_middle_region_one_iff`, characterizes the middle region: primeRegion x m p = 1
iff x^0.4 < m*p <= x^0.46. Purely logical, PROVED here.
Leaf 2, `leaf_middle_regroup_form`, the regrouping identity expressing primePart 1 via
`primePart_regroup` from Decomp409c with the middle-range filter made explicit. PROVED here.
Leaf 3, `leaf_middle_prime_sum_holds42`, the analytic core: under the Lemma 15 hypotheses
(coefficient bounds, z = x^0.1, M <= N <= x^0.4), the coefficient family
`fun x k => primePart 1 x (a x) (b x) (M x) (N x) (wof x) (z x) k` satisfies Holds42.
Leaf 3 is the statement of `Decomp409c.middle_prime_transfer` verbatim (same binders, same
hypotheses, same conclusion), so it is closed here by that in-tree theorem. That theorem is
still `sorry` in Decomp409c, so the closure is THIN and inherits `sorryAx`; the analytic
content (BHP 1997 Lemma 13 in the middle pm range, plus the Perron step of Lemma 11) is not
in this import closure and is not in Mathlib.
Leaf 4, `leaf_middle_assemble`, packages leaves 1-3 into the target statement.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BakerHarmanPintz1997.Decomp409c

noncomputable section
namespace LeanLab.BakerHarmanPintz1997.DecompF6305
open Finset Decomp1518 Decomp409c
attribute [local instance] Classical.propDecidable

/-- LEAF 1. PROVED. The middle prime region: `primeRegion x m p = 1` holds exactly when
`x^0.4 < m*p ≤ x^0.46` (as reals). This is the defining condition of the middle range. -/
theorem leaf_middle_region_one_iff (x : ℝ) (m p : ℕ) :
    primeRegion x m p = 1 ↔
      x ^ (0.4 : ℝ) < (m : ℝ) * (p : ℝ) ∧ (m : ℝ) * (p : ℝ) ≤ x ^ (0.46 : ℝ) := by
  simp only [primeRegion, Nat.cast_mul]
  by_cases h1 : (m : ℝ) * (p : ℝ) ≤ x ^ (0.4 : ℝ)
  · simp [h1]
  · by_cases h2 : (m : ℝ) * (p : ℝ) ≤ x ^ (0.46 : ℝ)
    · rw [if_neg h1, if_pos h2]
      exact ⟨fun _ => ⟨lt_of_not_ge h1, h2⟩, fun _ => rfl⟩
    · simp [h1, h2]

/-- LEAF 2. PROVED. The regrouping identity for the middle range: for `0 < k`,
`primePart 1 x a b M N w z k` equals the regrouped double sum over `n` and `u = m*p`
with the filter `primeRegion x (u/p) p = 1`. This is a direct application of
`primePart_regroup` from Decomp409c. -/
theorem leaf_middle_regroup_form (j : Fin 3) (x : ℝ) (a b : ℕ → ℂ) (M N w z : ℝ)
    {k : ℕ} (hk : 0 < k) :
    primePart j x a b M N w z k =
      ∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊, if n ∣ k then
        ∑ u ∈ (k / n).divisors, ∑ p ∈ u.primeFactors,
          if u / p ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z ∧
            primeRegion x (u / p) p = j then
            a (u / p) * b n * psi (k / n / u) (p : ℝ) else 0 else 0 :=
  primePart_regroup j x a b M N w z hk

/-- The prime cutoff `wof x = exp(log^{9/10} x)` exceeds `x^{0.1}` for every `x` with
`log x < 10^10`. In the Lemma 15 regime `z x = x^{0.1}`, the prime filter `w ≤ p < z`
is therefore empty on that whole range, i.e. below `exp(10^10) ≈ 10^{4.3e9}`. -/
theorem wof_gt_rpow_one_tenth {x : ℝ} (hx : 1 < x) (hlog : Real.log x < 10 ^ 10) :
    x ^ (0.1 : ℝ) < wof x := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  set t : ℝ := Real.log x with ht
  have ht0 : 0 < t := by rw [ht]; exact Real.log_pos hx
  have ht1 : t ^ (0.1 : ℝ) < 10 := by
    have hcast : t < (10 : ℝ) ^ (10 : ℕ) := by
      rw [ht]; simpa using hlog
    calc t ^ (0.1 : ℝ) < ((10 : ℝ) ^ (10 : ℕ)) ^ (0.1 : ℝ) :=
          Real.rpow_lt_rpow ht0.le hcast (by norm_num)
      _ = 10 := by
          rw [← Real.rpow_natCast (10 : ℝ) 10, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
          norm_num
  have hpow : t / 10 < t ^ (9 / 10 : ℝ) := by
    have hsub : t ^ (9 / 10 : ℝ) = t / t ^ (0.1 : ℝ) := by
      have he : (9 / 10 : ℝ) = 1 - 0.1 := by norm_num
      rw [he, Real.rpow_sub ht0, Real.rpow_one]
    rw [hsub, div_lt_div_iff₀ (by norm_num) (Real.rpow_pos_of_pos ht0 _)]
    nlinarith [ht0]
  have hrw : x ^ (0.1 : ℝ) = Real.exp (t / 10) := by
    rw [Real.rpow_def_of_pos hx0, ← ht]
    congr 1
    ring
  rw [hrw, wof, ← ht]
  exact Real.exp_lt_exp.mpr hpow

/-- In the Lemma 15 regime, the middle-region prime sum vanishes identically once
`log x < 10^10`: the filter `w ≤ p < z = x^{0.1}` is empty. So the content of
`leaf_middle_prime_sum_holds42` lies entirely beyond `exp(10^10)`. -/
theorem primePart_one_eq_zero_of_log_lt {x : ℝ} (hx : 1 < x)
    (hlog : Real.log x < 10 ^ 10) (a b : ℕ → ℂ) (M N : ℝ) (k : ℕ) :
    primePart 1 x a b M N (wof x) (x ^ (0.1 : ℝ)) k = 0 := by
  have hlt := wof_gt_rpow_one_tenth hx hlog
  have hpred : (fun p : ℕ => wof x ≤ (p : ℝ) ∧ (p : ℝ) < x ^ (0.1 : ℝ)) = fun _ => False := by
    funext p
    apply propext
    constructor
    · rintro ⟨h1, h2⟩
      exact absurd h2 (not_lt.mpr (le_of_lt (hlt.trans_le h1)))
    · intro h
      exact h.elim
  unfold primePart
  simp only [hpred, Finset.filter_false, Finset.filter_empty, Finset.sum_empty,
    mul_zero, ite_self, Finset.sum_const_zero]

/-- LEAF 3. PROVED (THIN). The analytic core of the middle range transfer. Under the Lemma 15
coefficient bounds and the `Ev` condition (z = x^0.1, M ≤ N ≤ x^0.4), the coefficient
family given by `primePart 1` satisfies `Holds42 ε`.

This is the statement of `Decomp409c.middle_prime_transfer` with the same binders, and the
proof below is exactly that theorem. `middle_prime_transfer` is still `sorry` in
Decomp409c, so this closure carries `sorryAx`: it records the split, it does not supply the
middle-prime case of Lemma 13 (Baker-Harman-Pintz 1997, page 31). The fixed-prime version
`Decomp546a.lemma13_prime_block` needs `Lemma13` as a hypothesis, and `Statements.lemma13`
is itself `sorry`.
Non-vacuity: a = b = 1, M = N = x^0.3, z = x^0.1; note `wof x > x^0.1` for every
`x < exp(10^10)`, so the prime filter is only populated far beyond that.
Degenerate values (M ≤ 0, N ≤ 0, z ≤ 0, a = b = 0) all give the zero family, for which
`Holds42` holds with C = 1 (`Decomp1518.NormalizationAudit.holds42_zero_instance`). -/
theorem leaf_middle_prime_sum_holds42 :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
    ∀ (B : ℝ) (a b : ℝ → ℕ → ℂ) (M N z : ℝ → ℝ),
      (∀ x k, ‖a x k‖ ≤ tau k ^ B) → (∀ x k, ‖b x k‖ ≤ tau k ^ B) →
      Ev (fun x => z x = x ^ (0.1 : ℝ) ∧ M x ≤ N x ∧ N x ≤ x ^ (0.4 : ℝ)) →
      Holds42 ε fun x k => primePart 1 x (a x) (b x) (M x) (N x) (wof x) (z x) k :=
  Decomp409c.middle_prime_transfer

/-- `middle_prime_transfer`, verbatim. Proved from `leaf_middle_prime_sum_holds42`. -/
theorem middle_prime_transfer_F6305 :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
    ∀ (B : ℝ) (a b : ℝ → ℕ → ℂ) (M N z : ℝ → ℝ),
      (∀ x k, ‖a x k‖ ≤ tau k ^ B) → (∀ x k, ‖b x k‖ ≤ tau k ^ B) →
      Ev (fun x => z x = x ^ (0.1 : ℝ) ∧ M x ≤ N x ∧ N x ≤ x ^ (0.4 : ℝ)) →
      Holds42 ε fun x k => primePart 1 x (a x) (b x) (M x) (N x) (wof x) (z x) k :=
  leaf_middle_prime_sum_holds42

#print axioms wof_gt_rpow_one_tenth
#print axioms primePart_one_eq_zero_of_log_lt
#print axioms leaf_middle_region_one_iff
#print axioms leaf_middle_regroup_form
#print axioms leaf_middle_prime_sum_holds42
#print axioms middle_prime_transfer_F6305

end LeanLab.BakerHarmanPintz1997.DecompF6305
