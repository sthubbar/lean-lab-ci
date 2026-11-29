import LeanLab.ExceptionalSet.OddModel739
import LeanLab.ExceptionalSet.ArcDecay739

/-!
Two frequency ranges of the squared difference in Pintz and Althöfer page 9.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a

open Finset Real Filter MeasureTheory AddCircle
open LeanLab.ExceptionalSet.PintzAlthofer2026 (RΛ)
open LeanLab.ExceptionalSet.PintzAlthofer2026Bessel
open LeanLab.ExceptionalSet.PintzAlthofer2026Model

/-- Two summable square energies control the energy of the difference on the same window. -/
theorem window_energy_sub_le {ι : Type*} (P : ι → Prop) [DecidablePred P] (a b : ι → ℂ)
    (ha : Summable (fun n => if P n then ‖a n‖^2 else 0))
    (hb : Summable (fun n => if P n then ‖b n‖^2 else 0)) :
    (∑' n, if P n then ‖a n - b n‖^2 else 0) ≤
      2*(∑' n, if P n then ‖a n‖^2 else 0) + 2*(∑' n, if P n then ‖b n‖^2 else 0) := by
  have h (n : ι) : (if P n then ‖a n-b n‖^2 else 0) ≤
      2*(if P n then ‖a n‖^2 else 0) + 2*(if P n then ‖b n‖^2 else 0) := by
    split_ifs
    · have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a n) (b n)) 2
      nlinarith only [ht, sq_nonneg (‖a n‖-‖b n‖)]
    · norm_num
  have hs := (ha.mul_left 2).add (hb.mul_left 2)
  have ht := Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) h hs
  exact (ht.tsum_le_tsum h hs).trans_eq (by rw [(ha.mul_left 2).tsum_add (hb.mul_left 2),
    tsum_mul_left, tsum_mul_left])

/-- The damped prime and model estimates supply the whole short off-window statement. -/
theorem short_residual_energy : type_of% @leaf_ofw_short := by
  classical
  intro Θ hΘ _ _ ε hε _
  obtain ⟨C1, hC1, X1, h1⟩ := OfwShort.odd_prime_energy_bound
  obtain ⟨C2, hC2, X2, h2⟩ := OfwShort.odd_model_energy_bound ε hε
  refine ⟨2*C1+2*C2, by positivity, max 1 (max X1 X2), ?_⟩
  intro X hX
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (le_max_left 1 _).trans hX
  let P := fun n : ℤ => 0 ≤ n ∧ n ≤ (X : ℤ) ∧
    n ∉ ((range (X+1)).filter Even).image (fun k : ℕ => (k : ℤ))
  let a := fun n : ℤ => ((RΛ n.toNat * Real.exp (-(n.toNat : ℝ) / X) : ℝ) : ℂ)
  let b := fun n : ℤ => fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n
  have hs (w : ℤ → ℂ) : Summable (fun n => if P n then ‖w n‖^2 else 0) :=
    summable_of_ne_finset_zero (s := Icc 0 (X:ℤ)) (fun n hn => ite_eq_right
      (fun h => hn (mem_Icc.mpr ⟨h.1,h.2.1⟩)))
  have hA : (∑' n, if P n then ‖a n‖^2 else 0) ≤ C1*(X:ℝ)^(2:ℝ) := by
    simpa only [P,a,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
      h1 X (by omega)
  have hB := h2 X (by omega)
  have hpow : (X:ℝ)^(2:ℝ) ≤ (X:ℝ)^(5/2+ε) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hC := hA.trans (mul_le_mul_of_nonneg_left hpow hC1)
  have hcompare := window_energy_sub_le P a b (hs a) (hs b)
  change (∑' n : ℤ, if P n then ‖a n-b n‖^2 else 0) ≤ _
  change (∑' n, if P n then ‖b n‖^2 else 0) ≤ _ at hB
  calc _ ≤ _ := hcompare
       _ ≤ (2*C1+2*C2)*(X:ℝ)^(5/2+ε) := by linarith
       _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
         (by positivity)

/-- The damped series and cut model bounds supply the whole high frequency tail. -/
theorem high_tail_residual_energy : type_of% @leaf_ofw_high_tail := by
  classical
  intro Θ hΘ _ _ ε hε _
  obtain ⟨C1, hc1, X1, h1⟩ := OfwHighTail.damped_prime_tail_energy
  obtain ⟨C2, hc2, X2, h2⟩ := OfwHighTail.arc_model_tail_energy
  refine ⟨2*C1+2*C2, by positivity, max 1 (max X1 X2), ?_⟩
  intro X hX
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (le_max_left 1 _).trans hX
  let P := fun n : ℤ => ((X^2:ℕ):ℤ) < n
  let f := fun t => FX X (X ^ 2) t ^ 2
  let g := Vfun X (Nat.sqrt X) (Nat.sqrt X)
  have hf : MemLp f 2 haarAddCircle := memLp_FX_sq _ _
  have hg : MemLp g 2 haarAddCircle := memLp_Vfun (by linarith) _ _
  have hsub (n : ℤ) : fourierCoeff (fun t => f t - g t) n =
      fourierCoeff f n - fourierCoeff g n := by
    simp only [fourierCoeff, smul_sub]
    exact integral_sub ((hf.integrable one_le_two).fourier_smul _)
      ((hg.integrable one_le_two).fourier_smul _)
  have hs (w : AddCircle (1:ℝ) → ℂ) (hw : MemLp w 2 haarAddCircle) :
      Summable (fun n : ℤ => if P n then ‖fourierCoeff w n‖^2 else 0) := by
    have h := (hasSum_sq_fourierCoeff (hw.toLp w)).summable
    rw [fourierCoeff_congr_ae (MemLp.coeFn_toLp hw)] at h
    exact h.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs <;> first | exact le_rfl | positivity)
  have hcompare := window_energy_sub_le P (fourierCoeff f) (fourierCoeff g) (hs _ hf) (hs _ hg)
  have hA := h1 X (by omega)
  have hB := h2 X (by omega)
  change (∑' n, if P n then ‖fourierCoeff f n‖^2 else 0) ≤ _ at hA
  change (∑' n, if P n then ‖fourierCoeff g n‖^2 else 0) ≤ _ at hB
  change (∑' n, if P n then ‖fourierCoeff (fun t => f t-g t) n‖^2 else 0) ≤ _
  simp_rw [hsub]
  calc _ ≤ _ := hcompare
       _ ≤ (2*C1+2*C2)*(X:ℝ)^(5/2:ℝ) := by linarith
       _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
         (by positivity)

end LeanLab.ExceptionalSet.BG2026.Decomp522a
