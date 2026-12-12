import LeanLab.BHP1997.DecompF7577
import LeanLab.BHP1997.Decomp312aCut1210
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds

namespace LeanLab.BHP1997.Task795

open Classical MeasureTheory
open scoped BigOperators

/-- P0069 page 52, display 5.21, support for the Hilbert inequality route.
The integral of the decaying exponential is the reciprocal of the positive gap. -/
theorem reciprocal_integral : type_of% @DecompF7577.LEAF_reciprocal_integral := by
  intro a b hab
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (neg_lt_zero.mpr (sub_pos.mpr hab))]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]

/-- Counterexample to the split's exponential factorization for the route to
P0069 page 52 display 5.21. A singleton at height one gives zero versus twice I. -/
theorem integrand_as_imaginary_part_false :
    ¬ (type_of% @DecompF7577.LEAF_integrand_as_imaginary_part) := by
  intro h
  have he := h ({1} : Finset ℕ) (fun _ => 0) (fun _ => 1) 1
  norm_num at he

/-- Counterexample to the split's integral bound for the route to P0069 page 52
display 5.21. A singleton with positive exponent 1/100 has integral 50. -/
theorem integral_bound_false : ¬ (type_of% @DecompF7577.LEAF_integral_bound) := by
  intro h
  have H := h ({1} : Finset ℕ) (fun _ => 1 / 100) (fun _ => 1) (fun _ => 1)
    (by simp) (by simp) (by simp)
  simp only [Finset.sum_singleton, one_mul, norm_one, one_pow, div_one, Complex.norm_exp,
    Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero, zero_mul, sub_zero] at H
  have hm (t : ℝ) : Real.exp (-(1 / 100) * t) ^ 2 = Real.exp (-(1 / 50) * t) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hm] at H
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by norm_num : -(1 / 50 : ℝ) < 0)] at H
  norm_num at H
  linarith [Real.pi_lt_four]

/-- P0069 page 52, display 5.21, finite Hilbert form regrouping.
Pair each ordered pair with its reverse and subtract over one triangular half. -/
theorem sum_antisymmetrization : type_of% @DecompF7577.LEAF_sum_antisymmetrization := by
  intro S lam x
  let f (r s : ℕ) : ℂ := x r * (starRingEnd ℂ) (x s) / ((lam r - lam s : ℝ) : ℂ)
  have hdiag (r : ℕ) : f r r = 0 := by simp [f]
  have herase :
      (∑ r ∈ S, ∑ s ∈ S.erase r, f r s) = ∑ r ∈ S, ∑ s ∈ S, f r s := by
    apply Finset.sum_congr rfl
    intro r hr
    simpa only [hdiag, add_zero] using Finset.sum_erase_add (s := S) (f r) hr
  have hsplit (r s : ℕ) :
      f r s = (if s < r then f r s else 0) + (if r < s then f r s else 0) := by
    rcases lt_trichotomy s r with hs | h | hr
    · simp [hs, not_lt_of_gt hs]
    · subst s
      simp [hdiag]
    · simp [hr, not_lt_of_gt hr]
  have hswap :
      (∑ r ∈ S, ∑ s ∈ S, if r < s then f r s else 0) =
        ∑ r ∈ S, ∑ s ∈ S, if s < r then f s r else 0 := by
    exact Finset.sum_comm
  change (∑ r ∈ S, ∑ s ∈ S.erase r, f r s) = _
  rw [herase]
  calc
    _ = ∑ r ∈ S, ∑ s ∈ S, ((if s < r then f r s else 0) +
        (if r < s then f r s else 0)) := by
          apply Finset.sum_congr rfl
          intro r _
          exact Finset.sum_congr rfl fun s _ => hsplit r s
    _ = (∑ r ∈ S, ∑ s ∈ S, if s < r then f r s else 0) +
        (∑ r ∈ S, ∑ s ∈ S, if r < s then f r s else 0) := by
          simp_rw [Finset.sum_add_distrib]
    _ = ∑ r ∈ S, ∑ s ∈ S.filter (fun s => s < r), (f r s + f s r) := by
      rw [hswap, ← Finset.sum_add_distrib]
      simp_rw [← Finset.sum_filter, Finset.sum_add_distrib]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      dsimp only [f]
      rw [show lam s - lam r = -(lam r - lam s) by ring]
      push_cast
      rw [div_neg, sub_div]
      exact (sub_eq_add_neg _ _).symm


/-- Counterexample to the split's integral exchange for the route to P0069 page 52
display 5.21. The stated sign makes the exponential grow on the ordered pair. -/
theorem sum_integral_exchange_false : ¬ (type_of% @DecompF7577.LEAF_sum_integral_exchange) := by
  intro h
  let S : Finset ℕ := {1, 2}
  have h1 : S.filter (fun s => s < 1) = ∅ := by decide
  have h2 : S.filter (fun s => s < 2) = {1} := by decide
  have hr := h S (fun n => n) (fun n => if n = 1 then Complex.I else 1)
    (fun r s _ _ hrs => by exact_mod_cast hrs)
  have he (f : ℕ → ℂ) : ∑ r ∈ S, f r = f 1 + f 2 := by
    simp [S]
  simp only [he, h1, h2, Finset.sum_empty, Finset.sum_singleton, zero_add] at hr
  norm_num [Complex.conj_I] at hr
  have hn : ¬ Integrable (fun t : ℝ => (-Complex.I - Complex.I) * Complex.exp (t : ℂ))
      (volume.restrict (Set.Ici 0)) := by
    intro he
    have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ici 0) := by
      apply he.mono aestronglyMeasurable_const
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici : MeasurableSet (Set.Ici (0 : ℝ)))]
        with t ht
      simp only [norm_one, norm_mul, Complex.norm_exp, Complex.ofReal_re]
      have hi : ‖-Complex.I - Complex.I‖ = 2 := by
        rw [show -Complex.I - Complex.I = (-2 : ℂ) * Complex.I by ring, norm_mul, Complex.norm_I]
        norm_num
      rw [hi]
      have hx : 1 ≤ Real.exp t := Real.one_le_exp (Set.mem_Ici.mp ht)
      linarith
    simp [integrableOn_const_iff, Real.volume_Ici] at hone
  rw [integral_undef hn] at hr
  have hIm := congrArg Complex.im hr
  norm_num [Complex.sub_im] at hIm


/-- P0069 pages 32 and 33, the exact prime comparison from the earlier cut.
The conclusion follows from the minorant leaf of the current split. -/
theorem cut1210_minorant_le_prime : type_of% @Decomp312aCut1210.leaf_minorant_le_prime_on_I := by
  intro d ε _ hε
  exact LowerSupply795.leaf_lower_sifted_minorant d.D4 d.D6 d.z6 (hε.trans (by norm_num))

/-- P0069 page 26 and page 32 display 4.25, the exact divisor bounds of the earlier cut.
The bound for its auxiliary coefficient uses the absolute Möbius bound. -/
theorem cut1210_divisor_bounds : type_of% @Decomp312aCut1210.leaf_lower_divisor_bounds := by
  intro d
  refine ⟨⟨3, ?_⟩, ⟨3, ?_⟩⟩
  · intro x k
    have h := LowerSupply795.leaf_lower_sifted_divisor_bound d.D4 d.D6 d.z6 x k
    by_cases hk : k = 0
    · subst k
      simp [Decomp312aCut1210.lowerC0, DecompC165b.section4SiftedFamily]
    have hcard : (1 : ℝ) ≤ (k.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk⟩
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hcard (by norm_num)) (by norm_num))
  · intro x k
    by_cases hk : k = 0
    · subst k
      simp [Decomp312aCut1210.lowerAux, Decomp312aCut1210.lowerC0]
    let z := Real.exp (Real.log x ^ (9 / 10 : ℝ))
    let γ := x ^ d.g
    have hz : Thm2.primorialBelow z ≠ 0 := (Decomp312c.primorial_squarefree z).ne_zero
    have he : Decomp312a.truncatedMobiusWeight k z γ = Decomp528a.truncatedRough k z γ := by
      unfold Decomp312a.truncatedMobiusWeight Decomp528a.truncatedRough
      congr 1
      ext n
      simp [Nat.mem_divisors, hk, hz, and_comm, and_assoc]
    have hcard : (1 : ℝ) ≤ (k.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk⟩
    have h5 : (k.divisors.card : ℝ) ^ (5 : ℕ) ≤ (k.divisors.card : ℝ) ^ (7 : ℕ) :=
      pow_le_pow_right₀ hcard (by decide)
    have h7 : (1 : ℝ) ≤ (k.divisors.card : ℝ) ^ (7 : ℕ) := one_le_pow₀ hcard
    have hc := MinorantDefs1208.lowerMinorant_abs_le d.D4 Regions1209.lowerCut4 d.D6 d.z6 x k
    norm_num at hc
    unfold Decomp312aCut1210.lowerAux Decomp312aCut1210.lowerC0
    rw [ite_eq_right hk]
    change |Decomp528a.taper x (k : ℝ) *
      (MinorantDefs1208.lowerMinorant d.D4 Regions1209.lowerCut4 d.D6 d.z6 x k *
        Decomp312a.truncatedMobiusWeight k z γ)| ≤ _
    rw [he, abs_mul, abs_mul, abs_of_nonneg (Decomp528a.taper_bounds _ _).1,
      show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_succ]
    calc
      _ ≤ |MinorantDefs1208.lowerMinorant d.D4 Regions1209.lowerCut4 d.D6 d.z6 x k| *
          |Decomp528a.truncatedRough k z γ| :=
        mul_le_of_le_one_left (by positivity) (Decomp528a.taper_bounds _ _).2
      _ ≤ (3 * (k.divisors.card : ℝ) ^ (7 : ℕ)) * k.divisors.card :=
        mul_le_mul (by linarith) (Decomp528a.truncatedRough_bound _ _ _) (abs_nonneg _) (by positivity)
      _ = _ := mul_assoc _ _ _

end LeanLab.BHP1997.Task795
