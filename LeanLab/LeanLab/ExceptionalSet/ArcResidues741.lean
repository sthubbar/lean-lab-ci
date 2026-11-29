/-
Pintz and Althöfer page 8, display 4.14. Fourier factorization at signed frequencies.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.PintzAlthofer2026Model
import LeanLab.PNTPort.LargeSieve.Multiplicative

namespace LeanLab.ExceptionalSet.ArcResidues741

open Finset Real MeasureTheory AddCircle PintzAlthofer2026Beta PintzAlthofer2026Model

/-- The coefficient of a single denominator is a finite Fourier transform times the cut profile. -/
theorem arc_coeff_dft (X B : ℝ) (hX : 0 < X) (hB : B ≤ 1 / 2) (q : ℕ) [NeZero q] (n : ℤ) :
    fourierCoeff (fun z : AddCircle (1 : ℝ) => ∑ j ∈ (range q).filter (fun j => Nat.Coprime j q),
      hArc X B (z - (((j : ℝ) / q : ℝ) : AddCircle (1 : ℝ)))) n =
    ZMod.dft (fun j : ZMod q => if Nat.Coprime j.val q then (1 : ℂ) else 0) (n : ZMod q) *
      ∫ t in Set.Ioc (-B) B, mInt X n t := by
  classical
  have hphase (β : ℝ) : fourier (-n) (β : AddCircle (1 : ℝ)) * prof X β = mInt X n β := by
    rw [fourier_coe_apply]
    unfold mInt prof
    congr 2
    push_cast
    ring
  have hsingle : fourierCoeff (hArc X B) n = ∫ t in Set.Ioc (-B) B, mInt X n t := by
    rw [fourierCoeff_eq_intervalIntegral _ _ (-(1 / 2))]
    have hcongr : ∫ x in (-(1 / 2) : ℝ)..(-(1 / 2) + 1), fourier (-(n : ℤ)) (x : AddCircle (1 : ℝ)) • hArc X B x =
        ∫ x in (-(1 / 2) : ℝ)..(-(1 / 2) + 1),
          Set.indicator (Set.Ioc (-B) B) (LeanLab.ExceptionalSet.PintzAlthofer2026Beta.mInt X n) x := by
      apply intervalIntegral.integral_congr_ae
      refine Filter.Eventually.of_forall fun x hx => ?_
      rw [Set.uIoc_of_le (by norm_num)] at hx
      unfold hArc
      rw [AddCircle.liftIoc_coe_apply hx, smul_eq_mul]
      unfold gArc
      by_cases h : x ∈ Set.Ioc (-B) B
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hphase]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [hcongr, intervalIntegral.integral_of_le (by norm_num),
      setIntegral_indicator measurableSet_Ioc]
    have hsub : Set.Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1) ∩ Set.Ioc (-B) B = Set.Ioc (-B) B := by
      apply Set.inter_eq_right.2
      intro x hx
      simp only [Set.mem_Ioc] at hx ⊢
      constructor <;> linarith [hx.1, hx.2]
    rw [hsub]
    simp
  let S := (range q).filter (fun j => Nat.Coprime j q)
  let F (j : ℕ) (z : AddCircle (1 : ℝ)) := hArc X B (z - (((j : ℝ) / q : ℝ) : AddCircle (1 : ℝ)))
  have hfun : (fun z => ∑ j ∈ S, F j z) = ∑ j ∈ S, F j := by ext z; simp
  change fourierCoeff (fun z => ∑ j ∈ S, F j z) n = _
  rw [hfun, fourierCoeff.sum S F (fun j _ => (memLp_translate (memLp_hArc hX _) _).integrable one_le_two)]
  rw [Finset.sum_apply]
  dsimp only [F, S]
  simp_rw [fourierCoeff_translate, hsingle]
  rw [← sum_mul]
  congr 1
  rw [ZMod.dft_apply, LeanLab.PNTPort.LargeSieve.sum_zmod_eq_sum_range, sum_filter]
  apply sum_congr rfl
  intro j hj
  rw [ZMod.val_natCast_of_lt (mem_range.mp hj)]
  split_ifs <;> simp only [smul_eq_mul, mul_one, mul_zero]
  rw [fourier_coe_apply, ZMod.stdAddChar_apply]
  have harg : -((j : ZMod q) * (n : ZMod q)) = ((-((j : ℤ) * n) : ℤ) : ZMod q) := by push_cast; rfl
  rw [harg, ZMod.toCircle_intCast]
  congr 1
  push_cast
  ring

#print axioms arc_coeff_dft

end LeanLab.ExceptionalSet.ArcResidues741
