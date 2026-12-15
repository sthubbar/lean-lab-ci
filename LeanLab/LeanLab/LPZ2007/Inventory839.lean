/-
P0045 page 5 Lemma 4.1 and Pintz 2018 pages 32 and 33, displays 10.3 and 10.4.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.LPZ2007.ZeroFamily373

namespace LeanLab.LPZ2007

open Finset

open Classical in
/-- The signed model from an exact indexed zero inventory equals the
pole value minus the finite zero sum weighted by analytic orders. -/
theorem eq25_indexed_model_value839 {X H T P : ℝ} {K : ℕ}
    (z : Fin (K + 1) → Σ r : ℕ, DirichletCharacter ℂ r × ℂ)
    (f : (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) → ℂ)
    (hz : ∀ i, i ≠ 0 → z i ∈ EZero X H T P)
    (hm : ∀ w ∈ EZero X H T P,
      ((univ.erase (0 : Fin (K + 1))).filter (fun i => z i = w)).card =
        analyticOrderNatAt (Lfun w.2.1) w.2.2) :
    (∑ i, Aw i * f (z i)) = f (z 0) -
      ∑ w ∈ (ZeroFamily373.EZero_finite X H T P).toFinset,
        (analyticOrderNatAt (Lfun w.2.1) w.2.2 : ℂ) * f w := by
  let U := (univ : Finset (Fin (K + 1))).erase 0
  let Z := (ZeroFamily373.EZero_finite X H T P).toFinset
  have hmaps : ∀ i ∈ U, z i ∈ Z := by
    intro i hi
    exact (ZeroFamily373.EZero_finite X H T P).mem_toFinset.mpr (hz i (mem_erase.mp hi).1)
  have hweight : (∑ i ∈ U, f (z i)) =
      ∑ w ∈ Z, (analyticOrderNatAt (Lfun w.2.1) w.2.2 : ℂ) * f w := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    apply sum_congr rfl
    intro w hw
    have he (i : Fin (K + 1)) (hi : i ∈ U.filter (fun i => z i = w)) : f (z i) = f w :=
      congrArg f (mem_filter.mp hi).2
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul]
    rw [hm w ((ZeroFamily373.EZero_finite X H T P).mem_toFinset.mp hw)]
  have hsign : (∑ i ∈ U, Aw i * f (z i)) = -(∑ i ∈ U, f (z i)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    simp [Aw, (mem_erase.mp hi).1]
  rw [← sum_erase_add _ _ (mem_univ (0 : Fin (K + 1)))]
  change (∑ i ∈ U, Aw i * f (z i)) + Aw 0 * f (z 0) = _
  rw [hsign, hweight]
  simp [Aw, sub_eq_neg_add, Z]

end LeanLab.LPZ2007
