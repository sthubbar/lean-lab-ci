/-
Pintz and Althöfer page 8, display 4.14. Negative frequencies of a single denominator.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.ArcResidues741
import LeanLab.ExceptionalSet.NegativeArc741
import LeanLab.ExceptionalSet.PeriodicEnergy741
import LeanLab.Routes.R0001Parseval

namespace LeanLab.ExceptionalSet.ArcNegativeEnergy741

open Finset Real MeasureTheory AddCircle PintzAlthofer2026Model PintzAlthofer2026Beta

/-- The sum over the negative frequencies at denominator q is bounded by a constant times
q to the fourth times X to the three halves. -/
theorem arc_negative_energy :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℕ, 1 ≤ X → ∀ q : ℕ, 1 ≤ q → q ≤ Nat.sqrt X →
      (∑' n : ℤ, if n < 0 then
        ‖fourierCoeff (fun z : AddCircle (1 : ℝ) =>
          ∑ j ∈ (range q).filter (fun j => Nat.Coprime j q),
            hArc X ((Nat.sqrt X : ℝ) / (q * X)) (z - (((j : ℝ) / q : ℝ) : AddCircle (1 : ℝ)))) n‖ ^ 2
        else 0)
        ≤ K * (q : ℝ) ^ 4 * (X : ℝ) ^ (3 / 2 : ℝ) := by
  classical
  let E (X q : ℕ) := ∑' n : ℤ, if n < 0 then
    ‖fourierCoeff (fun z : AddCircle (1 : ℝ) => ∑ j ∈ (range q).filter (fun j => Nat.Coprime j q),
      hArc X ((Nat.sqrt X : ℝ) / (q * X)) (z - (((j : ℝ) / q : ℝ) : AddCircle (1 : ℝ)))) n‖ ^ 2 else 0
  let H := 2 * (2 + 4 * π)
  let K := 8 * (3 + H ^ 2)
  refine ⟨max (E 1 1) K, le_trans (by dsimp [K]; positivity) (le_max_right _ _), ?_⟩
  intro X hX q hq hqp
  change E X q ≤ _
  by_cases hx : X = 1
  · subst X
    have he : q = 1 := by norm_num at hqp; omega
    subst q
    simpa using le_max_left (E 1 1) K
  have hx2 : 2 ≤ X := by omega
  have : NeZero q := ⟨by omega⟩
  let P := Nat.sqrt X
  let B := (P : ℝ) / ((q : ℝ) * X)
  have hp : 1 ≤ P := Nat.le_sqrt.mpr (by omega)
  have hpR : (0 : ℝ) < P := by exact_mod_cast hp
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hB : 0 < B := div_pos hpR (mul_pos hqr hXr)
  have hPX : (P : ℝ) ≤ X := by exact_mod_cast Nat.sqrt_le_self X
  have hqB : (q : ℝ) * B ≤ 1 := by dsimp [B]; field_simp; nlinarith
  have hlin : 2 * P ≤ X := by
    by_cases h : P = 1
    · omega
    exact (Nat.mul_le_mul_right P (by omega : 2 ≤ P)).trans (Nat.sqrt_le X)
  have hBhalf : B ≤ 1 / 2 := by
    apply (div_le_iff₀ (mul_pos hqr hXr)).mpr
    have hl : 2 * (P : ℝ) ≤ X := by exact_mod_cast hlin
    nlinarith [mul_le_mul_of_nonneg_right (by exact_mod_cast hq : (1 : ℝ) ≤ q) hXr.le]
  let f (r : ZMod q) : ℂ := if r.val.Coprime q then 1 else 0
  let W (r : ℕ) := ‖ZMod.dft f (-(r : ZMod q))‖ ^ 2
  let F (n : ℤ) := fourierCoeff (fun z : AddCircle (1 : ℝ) =>
    ∑ j ∈ (range q).filter (fun j => Nat.Coprime j q),
      hArc X B (z - (((j : ℝ) / q : ℝ) : AddCircle (1 : ℝ)))) n
  have hperiod : ∑ r ∈ range q, W r ≤ (q : ℝ) ^ 2 := by
    calc _ = ∑ r : ZMod q, ‖ZMod.dft f (-r)‖ ^ 2 :=
            (LeanLab.PNTPort.LargeSieve.sum_zmod_eq_sum_range _).symm
      _ = ∑ r : ZMod q, ‖ZMod.dft f r‖ ^ 2 := Equiv.sum_comp (Equiv.neg (ZMod q)) (fun r => ‖ZMod.dft f r‖ ^ 2)
      _ = (q : ℝ) * ∑ r : ZMod q, ‖f r‖ ^ 2 := LeanLab.Routes.R0001.dft_parseval_norm _
      _ ≤ (q : ℝ) * ∑ _r : ZMod q, (1 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ hqr.le
            exact sum_le_sum fun r _ => by dsimp [f]; split_ifs <;> norm_num
      _ = _ := by simp [sq]
  have hF (n : ℤ) (hn : n < 0) : ‖F n‖ ^ 2 ≤ W ((-n).toNat % q) *
      min ((1 / B) ^ 2) ((H / (|(n : ℝ)| * B ^ 2)) ^ 2) := by
    have hcast : (n : ZMod q) = -((((-n).toNat % q : ℕ) : ZMod q)) := by
      rw [ZMod.natCast_mod]
      have he := congrArg (fun t : ℤ => (t : ZMod q)) (Int.toNat_of_nonneg (by omega : 0 ≤ -n))
      push_cast at he
      simp_all
    have hn' : (n : ℝ) < 0 := by exact_mod_cast hn
    have ht := NegativeArc741.negative_arc_decay hXr hB hn'
    have h1 : 1 / (2 * π ^ 2 * B) ≤ 1 / B := by
      apply one_div_le_one_div_of_le hB
      nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ 2 * π ^ 2 by nlinarith [pi_gt_three]) hB.le]
    have h2 := min_le_left (1 / (2 * π ^ 2 * B)) (H / (|(n : ℝ)| * B ^ 2))
    have h3 := min_le_right (1 / (2 * π ^ 2 * B)) (H / (|(n : ℝ)| * B ^ 2))
    dsimp only [F]
    rw [ArcResidues741.arc_coeff_dft _ _ hXr hBhalf q, norm_mul, mul_pow]
    change ‖ZMod.dft f (n : ZMod q)‖ ^ 2 * _ ≤ _
    rw [hcast]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact le_min (pow_le_pow_left₀ (norm_nonneg _) ((ht.trans h2).trans h1) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (ht.trans h3) 2)
  have hmain := PeriodicEnergy741.negative_energy_of_period q hq hB hqB
    (by dsimp [H]; positivity) W (fun _ => sq_nonneg _) hperiod F hF
  have hroot : Real.sqrt X ≤ 2 * (P : ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    have hh : X < (P + 1) ^ 2 := Nat.lt_succ_sqrt' X
    have hhR : (X : ℝ) < ((P : ℝ) + 1) ^ 2 := by exact_mod_cast hh
    nlinarith [sq_nonneg ((P : ℝ) - 1), (by exact_mod_cast hp : (1 : ℝ) ≤ P)]
  have hquot : (X : ℝ) / P ≤ 2 * Real.sqrt X := (div_le_iff₀ hpR).mpr (by
    nlinarith [Real.sq_sqrt hXr.le, mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg (X : ℝ))])
  have hpow : Real.sqrt X ^ 3 = (X : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hXr.le]; norm_num
  calc E X q ≤ (3 + H ^ 2) * q / B ^ 3 := hmain
    _ = (3 + H ^ 2) * (q : ℝ) ^ 4 * ((X : ℝ) / P) ^ 3 := by dsimp [B]; field_simp <;> ring
    _ ≤ (3 + H ^ 2) * (q : ℝ) ^ 4 * (2 * Real.sqrt X) ^ 3 := by gcongr
    _ = K * (q : ℝ) ^ 4 * (X : ℝ) ^ (3 / 2 : ℝ) := by rw [← hpow]; dsimp [K]; ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

#print axioms arc_negative_energy

end LeanLab.ExceptionalSet.ArcNegativeEnergy741
