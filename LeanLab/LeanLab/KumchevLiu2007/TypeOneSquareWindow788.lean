/-
P0088 page 2 display 5 and page 10 Lemma 3.1. The Type I estimate
on either clipped half of the square root window.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeOneOffDiagonal788
import LeanLab.KumchevLiu2007.SPLIT_upper_half_type_one_corrected

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Task556a
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 2 display 5. For integration starting at Y over four, the
short square condition implies the lower endpoint of the square root window.
The upper endpoint stays as a ceiling cutoff. -/
theorem type_one_square_window_filter (Y H t : ℝ) (hY : 0 ≤ Y) (ht : Y / 4 ≤ t) :
    (squareWindow Y).filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H) =
      (Finset.range ⌈Real.sqrt Y⌉₊).filter
        (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H) := by
  rw [Task674.squareWindow_eq_Ico]
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range, Nat.ceil_le]
  constructor
  · rintro ⟨⟨_, hn⟩, hwindow⟩
    exact ⟨hn, hwindow⟩
  · rintro ⟨hn, hwindow⟩
    refine ⟨⟨?_, hn⟩, hwindow⟩
    by_contra! hbad
    nlinarith only [hwindow.1, ht, Real.sq_sqrt hY,
      pow_le_pow_left₀ (Nat.cast_nonneg n) hbad.le 2]

/-- Liu and Zhan 1997 page 381 display 10 and page 383 before display 17.
For the unit bounded Type I weights the clipped diagonal mass is bounded
by the square root of Y times the third power of the logarithm of X. -/
theorem type_one_window_diagonal_mass (X Y M : ℝ) (hL : 1 ≤ Real.log X) (hY : 1 ≤ Y)
    (hYX : Y ≤ X) (w : ℕ → ℂ) (hw : ∀ m, ‖w m‖ ≤ 1) :
    (∑ n ∈ Finset.range ⌈Real.sqrt Y⌉₊, ‖cofactorTypeIWeight M w n‖ ^ 2) ≤
      54 * Real.sqrt Y * Real.log X ^ 3 := by
  let T := ⌈Real.sqrt Y⌉₊
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hX : 0 < X := hY0.trans_le hYX
  have hT : 0 < T := Nat.ceil_pos.mpr (Real.sqrt_pos.2 hY0)
  have hTcap : (T : ℝ) ≤ 2 * Real.sqrt Y := by
    have hceil := Nat.ceil_lt_add_one (Real.sqrt_nonneg Y)
    have hs := Real.one_le_sqrt.mpr hY
    change (T : ℝ) < Real.sqrt Y + 1 at hceil
    linarith only [hceil, hs]
  have hcapX : (T : ℝ) ≤ 2 * X := by
    have hs := Real.sqrt_le_self_iff.mpr (Or.inr hY)
    linarith only [hTcap, hs, hYX]
  have hlog := Real.log_le_log (by exact_mod_cast hT : (0 : ℝ) < T) hcapX
  rw [Real.log_mul (by norm_num) hX.ne'] at hlog
  have hlog3 : 1 + Real.log T ≤ 3 * Real.log X := by
    linarith only [hlog, hL, Real.log_two_lt_d9]
  have hcoef (n : ℕ) : ‖cofactorTypeIWeight M w n‖ ≤ (n.divisors.card : ℝ) := by
    have h := type_one_coeff_norm_le w hw M 0 n
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one] at h
    exact h
  have hS : (Finset.range T).erase 0 ⊆ Finset.Icc 1 T := by
    intro n hn
    simp only [Finset.mem_erase, Finset.mem_range] at hn
    exact Finset.mem_Icc.mpr ⟨by omega, hn.2.le⟩
  let f (n : ℕ) := (n.divisors.card : ℝ) ^ (2 : ℕ)
  have hsum : (∑ n ∈ Finset.range T, f n) = ∑ n ∈ (Finset.range T).erase 0, f n := by
    rw [← Finset.sum_erase_add _ f (Finset.mem_range.mpr hT)]
    simp [f]
  calc
    _ ≤ ∑ n ∈ Finset.range T, f n :=
      Finset.sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (hcoef n) 2
    _ = ∑ n ∈ (Finset.range T).erase 0, f n := hsum
    _ ≤ ∑ n ∈ Finset.Icc 1 T, f n :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)
    _ ≤ (T : ℝ) * (1 + Real.log T) ^ 3 := liu_zhan_divisor_moment762 2 T
    _ ≤ 2 * Real.sqrt Y * (3 * Real.log X) ^ 3 := by
      have hlocal : 0 ≤ 1 + Real.log T := by linarith [Real.log_natCast_nonneg T]
      exact mul_le_mul hTcap (pow_le_pow_left₀ hlocal hlog3 3) (by positivity) (by positivity)
    _ = _ := by ring

/-- P0088 page 10 Lemma 3.1 and page 11 display 42. On a clipped half of
the square root window, the logarithmic margin absorbs the diagonal mass.
The upper bound on H refers to the common logarithmic scale X. -/
theorem type_one_square_window_energy (A B X Y x H α M : ℝ) (q : ℕ) (a : ℤ)
    (hA : 0 ≤ A) (hB : 2 * A + (2 ^ (2 * 5) : ℕ) + 1 ≤ B) (hL : 2 ≤ Real.log X)
    (hY : 1 ≤ Y) (hYX : Y ≤ X) (hx : Y / 4 ≤ x)
    (hH : Real.sqrt Y * Real.log X ^ (A + 3) ≤ H) (hHX : H ≤ X)
    (hM : 1 ≤ M) (hMcap : M ≤ x ^ (1 / 4 : ℝ) / Real.log X ^ B)
    (hcop : IsCoprime a (q : ℤ)) (hqlo : Real.log X ^ B ≤ (q : ℝ))
    (hqhi : (q : ℝ) ≤ H / Real.log X ^ B)
    (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (w : ℕ → ℂ) (hw : ∀ m, ‖w m‖ ≤ 1) :
    quadraticEnergy (squareWindow Y) H α x (2 * x) (cofactorTypeIWeight M w) ≤
      (54 + 8 * Real.sqrt (240 * (2 : ℝ) ^ (2 ^ (2 * 5) : ℕ))) * H ^ 2 / Real.log X ^ A := by
  let T := ⌈Real.sqrt Y⌉₊
  let c := cofactorTypeIWeight M w
  have hx0 : 0 < x := by linarith
  have hxx : x ≤ 2 * x := by linarith
  have hL0 : 0 < Real.log X := by linarith
  have hH0 : 0 ≤ H := (by positivity : 0 ≤ Real.sqrt Y * Real.log X ^ (A + 3)).trans hH
  have hw' (m : ℕ) (hm : m ≠ 0) : ‖w m‖ ≤ (m.divisors.card : ℝ) := by
    have hcard : 1 ≤ m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm⟩
    exact (hw m).trans (by exact_mod_cast hcard)
  have heq : quadraticEnergy (squareWindow Y) H α x (2 * x) c =
      quadraticEnergy (Finset.range T) H α x (2 * x) c := by
    unfold quadraticEnergy
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hxx] at ht
    rw [type_one_square_window_filter Y H t (by linarith) (hx.trans ht.1)]
  have hdiag : H * (54 * Real.sqrt Y * Real.log X ^ (3 : ℕ)) ≤ 54 * H ^ 2 / Real.log X ^ A := by
    have h := hH
    rw [add_comm A 3, Real.rpow_add hL0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at h
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hL0 _)).2
    calc
      _ = (54 * H) * (Real.sqrt Y * (Real.log X ^ (3 : ℕ) * Real.log X ^ A)) := by ring
      _ ≤ (54 * H) * H := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hoff := type_one_scaled_offdiagonal A B X x H α M T q a hA hB hL hx0 hH0 hHX hM
    hMcap hcop hqlo hqhi hα w hw'
  rw [heq]
  calc
    _ ≤ H * (∑ n ∈ Finset.range T, ‖c n‖ ^ 2) +
        quadraticOffDiagonal (Finset.range T) H α x (2 * x) c :=
      cofactor_energy_le_offDiagonal _ H α x (2 * x) c hxx hH0
    _ ≤ 54 * H ^ 2 / Real.log X ^ A +
        8 * Real.sqrt (240 * (2 : ℝ) ^ (2 ^ (2 * 5) : ℕ)) * H ^ 2 / Real.log X ^ A :=
      add_le_add ((mul_le_mul_of_nonneg_left
        (type_one_window_diagonal_mass X Y M (by linarith) hY hYX w hw) hH0).trans hdiag)
        ((le_abs_self _).trans hoff)
    _ = _ := by ring

end LeanLab.KumchevLiu2007.BlockSplit628
