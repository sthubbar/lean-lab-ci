/-
OPUS-HBZH, VERBATIM COPY. Proof of `fj0_cauchy_schwarz_leaf_S9` of
`SPLIT_fj0_pointwise_leaf_S9.lean`. The statement uses only Mathlib, and the target's import
closure runs through `SPLIT_theorem2_1122.lean` and is not built on this machine, so this file
imports only Mathlib and copies the statement character for character. AI wrote this code.
-/
import Mathlib

namespace LeanLab.Zhan1991.HBZHCopy
open Finset Real MeasureTheory

noncomputable section

theorem fj0_cauchy_schwarz_leaf_S9 (N : ℝ) (F G : ℝ → ℂ)
    (hF : Continuous F) (hG : Continuous G) :
    ‖∫ v in Set.Ioc (-N) N, F v * G v‖ ^ 2
      ≤ (∫ v in Set.Ioc (-N) N, ‖F v‖ ^ 2 * (1 + |v|))
        * (∫ v in Set.Ioc (-N) N, ‖G v‖ ^ 2 / (1 + |v|)) := by
  have hw : ∀ v : ℝ, (1 + |v|) ≠ 0 := fun v => by positivity
  have hwp : ∀ v : ℝ, 0 < 1 + |v| := fun v => by positivity
  have hint : ∀ f : ℝ → ℝ, Continuous f → IntegrableOn f (Set.Ioc (-N) N) := fun f hf =>
    (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have cA : Continuous (fun v => ‖F v‖ ^ 2 * (1 + |v|)) := by fun_prop
  have cM : Continuous (fun v => ‖F v‖ * ‖G v‖) := by fun_prop
  have cB : Continuous (fun v => ‖G v‖ ^ 2 / (1 + |v|)) :=
    Continuous.div (by fun_prop) (by fun_prop) hw
  set A := ∫ v in Set.Ioc (-N) N, ‖F v‖ ^ 2 * (1 + |v|) with hA
  set B := ∫ v in Set.Ioc (-N) N, ‖G v‖ ^ 2 / (1 + |v|) with hB
  set M := ∫ v in Set.Ioc (-N) N, ‖F v‖ * ‖G v‖ with hM
  have hquad : ∀ x : ℝ, 0 ≤ A * (x * x) + (-2 * M) * x + B := by
    intro x
    have hc : Continuous (fun v => (x * ‖F v‖ * (1 + |v|) - ‖G v‖) ^ 2 / (1 + |v|)) :=
      Continuous.div (by fun_prop) (by fun_prop) hw
    have h0 : 0 ≤ ∫ v in Set.Ioc (-N) N, (x * ‖F v‖ * (1 + |v|) - ‖G v‖) ^ 2 / (1 + |v|) :=
      setIntegral_nonneg measurableSet_Ioc (fun v _ => div_nonneg (sq_nonneg _) (hwp v).le)
    have hfun : (fun v => (x * ‖F v‖ * (1 + |v|) - ‖G v‖) ^ 2 / (1 + |v|)) =
        fun v => ((x * x) * (‖F v‖ ^ 2 * (1 + |v|)) + (-2 * x) * (‖F v‖ * ‖G v‖))
          + ‖G v‖ ^ 2 / (1 + |v|) := by
      funext v
      field_simp [hw v]
      ring
    rw [hfun, integral_add, integral_add, integral_const_mul, integral_const_mul] at h0
    · linarith
    · exact (hint _ cA).const_mul _
    · exact (hint _ cM).const_mul _
    · exact ((hint _ cA).const_mul _).add ((hint _ cM).const_mul _)
    · exact hint _ cB
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  have hM0 : 0 ≤ M := setIntegral_nonneg measurableSet_Ioc (fun v _ => by positivity)
  have hnorm : ‖∫ v in Set.Ioc (-N) N, F v * G v‖ ≤ M := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [norm_mul]
    rfl
  have h1 : ‖∫ v in Set.Ioc (-N) N, F v * G v‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith

end

end LeanLab.Zhan1991.HBZHCopy

#print axioms LeanLab.Zhan1991.HBZHCopy.fj0_cauchy_schwarz_leaf_S9
