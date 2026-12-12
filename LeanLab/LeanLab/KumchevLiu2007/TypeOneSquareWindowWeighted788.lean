/-
P0088 page 10 Lemma 3.1 and page 11 display 42.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeOneSquareWindow788
import LeanLab.KumchevLiu2007.TypeTwoDivisorMoments788

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Task556a
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Liu and Zhan 1997 page 381 display 10 and page 383 before display 17.
The diagonal coefficient mass for a divisor power bound is controlled by the
divisor moment at twice the weight exponent plus two. -/
theorem type_one_window_power_diagonal_mass (p : ℕ) (X Y M : ℝ)
    (hL : 1 ≤ Real.log X) (hY : 1 ≤ Y) (hYX : Y ≤ X)
    (w : ℕ → ℂ) (hw : ∀ m, m ≠ 0 → ‖w m‖ ≤ (m.divisors.card : ℝ) ^ p) :
    (∑ n ∈ Finset.range ⌈Real.sqrt Y⌉₊, ‖cofactorTypeIWeight M w n‖ ^ 2) ≤
      2 * Real.sqrt Y * (4 * Real.log X) ^ (2 ^ ((p + 1) * 2) - 1 : ℕ) := by
  let T := ⌈Real.sqrt Y⌉₊
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hX : 0 < X := hY0.trans_le hYX
  have hT : 0 < T := Nat.ceil_pos.mpr (Real.sqrt_pos.2 hY0)
  have hTcap : (T : ℝ) ≤ 2 * Real.sqrt Y := by
    have hceil := Nat.ceil_lt_add_one (Real.sqrt_nonneg Y)
    have hs := Real.one_le_sqrt.mpr hY
    change (T : ℝ) < Real.sqrt Y + 1 at hceil
    linarith only [hceil, hs]
  have hTX : (T : ℝ) ≤ 3 * X := by
    have hs := Real.sqrt_le_self_iff.mpr (Or.inr hY)
    linarith only [hTcap, hs, hYX, hX]
  have hcoef (n : ℕ) : ‖cofactorTypeIWeight M w n‖ ≤ (n.divisors.card : ℝ) ^ (p + 1) := by
    let S := n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)
    have hcard : (S.card : ℝ) ≤ n.divisors.card := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hTerm (m : ℕ) (hm : m ∈ S) : ‖w m‖ ≤ (n.divisors.card : ℝ) ^ p := by
      have hd := (Finset.mem_filter.mp hm).1
      have hmp : (m.divisors.card : ℝ) ≤ n.divisors.card := by
        exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd
          (Nat.ne_zero_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hd))
      exact (hw m (Nat.pos_of_mem_divisors hd).ne').trans (pow_le_pow_left₀ (by positivity) hmp p)
    calc
      _ ≤ ∑ m ∈ S, ‖w m‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ S, (n.divisors.card : ℝ) ^ p := Finset.sum_le_sum hTerm
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, pow_succ, mul_comm ((n.divisors.card : ℝ) ^ p)]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hS : (Finset.range T).erase 0 ⊆ Finset.Icc 1 T := by
    intro n hn
    simp only [Finset.mem_erase, Finset.mem_range] at hn
    exact Finset.mem_Icc.mpr ⟨by omega, hn.2.le⟩
  let f (n : ℕ) := (n.divisors.card : ℝ) ^ ((p + 1) * 2)
  have hsum : (∑ n ∈ Finset.range T, f n) = ∑ n ∈ (Finset.range T).erase 0, f n := by
    rw [← Finset.sum_erase_add _ f (Finset.mem_range.mpr hT)]
    simp [f, zero_pow (by omega : (p + 1) * 2 ≠ 0)]
  calc
    _ ≤ ∑ n ∈ Finset.range T, f n := Finset.sum_le_sum fun n _ => by
      dsimp only [f]
      rw [pow_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (hcoef n) 2
    _ = ∑ n ∈ (Finset.range T).erase 0, f n := hsum
    _ ≤ ∑ n ∈ Finset.Icc 1 T, f n := Finset.sum_le_sum_of_subset_of_nonneg hS
      (fun _ _ _ => by dsimp [f]; positivity)
    _ ≤ (T : ℝ) * (4 * Real.log X) ^ (2 ^ ((p + 1) * 2) - 1 : ℕ) :=
      cofactor_divisor_moment_at_scale _ X T hX hL hTX
    _ ≤ _ := mul_le_mul_of_nonneg_right hTcap (by positivity)

/-- P0088 page 10 Lemma 3.1 and page 11 display 42. On a clipped half of
the square root window, the logarithmic margin absorbs the diagonal mass.
The upper bound on H refers to the common logarithmic scale X. -/
theorem type_one_square_window_weighted_energy_power (p : ℕ) (A B X Y x H α M : ℝ) (q : ℕ) (a : ℤ)
    (hA : 0 ≤ A) (hB : 2 * A + (2 ^ (2 * (2 * p + 3)) : ℕ) + 1 ≤ B) (hL : 2 ≤ Real.log X)
    (hY : 1 ≤ Y) (hYX : Y ≤ X) (hx : Y / 4 ≤ x)
    (hH : Real.sqrt Y * Real.log X ^ (A + (↑(2 ^ ((p + 1) * 2) - 1 : ℕ) : ℝ)) ≤ H) (hHX : H ≤ X)
    (hM : 1 ≤ M) (hMcap : M ≤ x ^ (1 / 4 : ℝ) / Real.log X ^ B)
    (hcop : IsCoprime a (q : ℤ)) (hqlo : Real.log X ^ B ≤ (q : ℝ))
    (hqhi : (q : ℝ) ≤ H / Real.log X ^ B)
    (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (w : ℕ → ℂ) (hw : ∀ m, m ≠ 0 → ‖w m‖ ≤ (m.divisors.card : ℝ) ^ p) :
    quadraticEnergy (squareWindow Y) H α x (2 * x) (cofactorTypeIWeight M w) ≤
      ((2 * (4 : ℝ) ^ (2 ^ ((p + 1) * 2) - 1 : ℕ)) + 8 * Real.sqrt (240 * (2 : ℝ) ^ (2 ^ (2 * (2 * p + 3)) : ℕ))) * H ^ 2 / Real.log X ^ A := by
  let T := ⌈Real.sqrt Y⌉₊
  let c := cofactorTypeIWeight M w
  have hx0 : 0 < x := by linarith
  have hxx : x ≤ 2 * x := by linarith
  have hL0 : 0 < Real.log X := by linarith
  have hH0 : 0 ≤ H := (by positivity : 0 ≤ Real.sqrt Y * Real.log X ^ (A + (↑(2 ^ ((p + 1) * 2) - 1 : ℕ) : ℝ))).trans hH
  have heq : quadraticEnergy (squareWindow Y) H α x (2 * x) c =
      quadraticEnergy (Finset.range T) H α x (2 * x) c := by
    unfold quadraticEnergy
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hxx] at ht
    rw [type_one_square_window_filter Y H t (by linarith) (hx.trans ht.1)]
  let D : ℕ := 2 ^ ((p + 1) * 2) - 1
  have hdiag : H * ((2 * (4 : ℝ) ^ D) * Real.sqrt Y * Real.log X ^ D) ≤
      (2 * (4 : ℝ) ^ D) * H ^ 2 / Real.log X ^ A := by
    have h : Real.sqrt Y * Real.log X ^ (A + (D : ℝ)) ≤ H := hH
    rw [add_comm A (D : ℝ), Real.rpow_add hL0, Real.rpow_natCast] at h
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hL0 _)).2
    calc
      _ = ((2 * (4 : ℝ) ^ D) * H) * (Real.sqrt Y * (Real.log X ^ D * Real.log X ^ A)) := by ring
      _ ≤ ((2 * (4 : ℝ) ^ D) * H) * H := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hoff := type_one_scaled_offdiagonal_power p A B X x H α M T q a hA hB hL hx0 hH0 hHX hM
    hMcap hcop hqlo hqhi hα w hw
  have hMass : (∑ n ∈ Finset.range T, ‖c n‖ ^ 2) ≤
      (2 * (4 : ℝ) ^ D) * Real.sqrt Y * Real.log X ^ D := by
    have hm := type_one_window_power_diagonal_mass p X Y M (by linarith) hY hYX w hw
    change _ ≤ 2 * Real.sqrt Y * (4 * Real.log X) ^ D at hm
    rw [mul_pow (4 : ℝ)] at hm
    exact hm.trans_eq (by ring)
  rw [heq]
  calc
    _ ≤ H * (∑ n ∈ Finset.range T, ‖c n‖ ^ 2) +
        quadraticOffDiagonal (Finset.range T) H α x (2 * x) c :=
      cofactor_energy_le_offDiagonal _ H α x (2 * x) c hxx hH0
    _ ≤ (2 * (4 : ℝ) ^ D) * H ^ 2 / Real.log X ^ A +
        8 * Real.sqrt (240 * (2 : ℝ) ^ (2 ^ (2 * (2 * p + 3)) : ℕ)) * H ^ 2 / Real.log X ^ A :=
      add_le_add ((mul_le_mul_of_nonneg_left
        hMass hH0).trans hdiag)
        ((le_abs_self _).trans hoff)
    _ = _ := by dsimp [D]; ring

/-- P0088 page 10 Lemma 3.1 and page 11 display 42. On a clipped half of
the square root window, the logarithmic margin absorbs the diagonal mass.
The upper bound on H refers to the common logarithmic scale X. -/
theorem type_one_square_window_weighted_energy (A B X Y x H α M : ℝ) (q : ℕ) (a : ℤ)
    (hA : 0 ≤ A) (hB : 2 * A + (2 ^ (2 * 5) : ℕ) + 1 ≤ B) (hL : 2 ≤ Real.log X)
    (hY : 1 ≤ Y) (hYX : Y ≤ X) (hx : Y / 4 ≤ x)
    (hH : Real.sqrt Y * Real.log X ^ (A + 15) ≤ H) (hHX : H ≤ X)
    (hM : 1 ≤ M) (hMcap : M ≤ x ^ (1 / 4 : ℝ) / Real.log X ^ B)
    (hcop : IsCoprime a (q : ℤ)) (hqlo : Real.log X ^ B ≤ (q : ℝ))
    (hqhi : (q : ℝ) ≤ H / Real.log X ^ B)
    (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (w : ℕ → ℂ) (hw : ∀ m, m ≠ 0 → ‖w m‖ ≤ (m.divisors.card : ℝ)) :
    quadraticEnergy (squareWindow Y) H α x (2 * x) (cofactorTypeIWeight M w) ≤
      ((2 * (4 : ℝ) ^ (15 : ℕ)) + 8 * Real.sqrt (240 * (2 : ℝ) ^ (2 ^ (2 * 5) : ℕ))) * H ^ 2 / Real.log X ^ A := by
  simpa only [pow_one, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.reduceSub] using
    type_one_square_window_weighted_energy_power 1 A B X Y x H α M q a hA hB hL hY hYX hx
      hH hHX hM hMcap hcop hqlo hqhi hα w (fun m hm => by simpa only [pow_one] using hw m hm)

end LeanLab.KumchevLiu2007.BlockSplit628
