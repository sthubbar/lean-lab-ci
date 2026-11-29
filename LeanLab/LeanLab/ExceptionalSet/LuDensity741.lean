/-
W. C. Lu, Exceptional set of Goldbach number, page 2369, displays 38 and 39.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.Decomp1545a

namespace LeanLab.ExceptionalSet.LuDensity741

open Finset Real Filter Decomp1545a

/-- Conditional on display 38. Two conductor ranges give a uniform bound for the
upper half of the zero sum in display 39. The cut is at N^0.081. -/
theorem upper_mass_of_density38 {A : ℝ} (hA : 0 ≤ A) :
    ∃ N0 : ℝ, ∀ N : ℝ, N0 ≤ N → ∀ {ι : Type*} (Z : Finset ι)
      (q : ι → ℕ) (β γ : ι → ℝ),
      (∀ i ∈ Z, 1 ≤ q i ∧ (q i : ℝ) ≤ PP N ∧ (q i : ℝ) * |γ i| ≤ KK N ∧ β i ≤ 1) →
      Density38 Z q β γ A →
      ∑ i ∈ Z.filter (fun i => 1 / 2 ≤ β i), N ^ (β i - 1) ≤ 502 * A := by
  classical
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.001)).eventually_ge_atTop (4 * π))
  refine ⟨max 2 N0, ?_⟩
  intro N hN ι Z q β γ hZ hD
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 < N := by linarith
  have hNp : 0 < N := by linarith
  have hK : KK N ≤ N ^ (0.251 : ℝ) := by
    unfold KK
    calc 4 * π * N ^ (1 / 4 : ℝ) ≤ N ^ (0.001 : ℝ) * N ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (hN0 N ((le_max_right _ _).trans hN)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hNp]; norm_num
  let H := Z.filter (fun i => 1 / 2 ≤ β i)
  let Y := N ^ (0.996 : ℝ)
  have hY : 0 < Y := Real.rpow_pos_of_pos hNp _
  have hYN : Y < N := by
    simpa [Y] using Real.rpow_lt_rpow_of_exponent_lt hN1 (by norm_num : (0.996 : ℝ) < 1)
  have hcount (α : ℝ) (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1) :
      ((H.filter (fun i => α ≤ β i)).card : ℝ) ≤ 2 * A * Y ^ (1 - α) := by
    let box (x T : ℝ) := Z.filter (fun i => (q i : ℝ) ≤ x ∧ |γ i| ≤ T ∧ α ≤ β i)
    have hbox (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 2 * a + b = 0.413) :
        ((box (N ^ a) (N ^ b)).card : ℝ) ≤ A * Y ^ (1 - α) := by
      refine (hD _ _ α (Real.one_le_rpow hN1.le ha) (Real.one_le_rpow hN1.le hb)
        hα.1 hα.2).trans (mul_le_mul_of_nonneg_left ?_ hA)
      have hp : (N ^ a) ^ (2 : ℕ) * N ^ b = N ^ (0.413 : ℝ) := by
        rw [sq, ← Real.rpow_add hNp, ← Real.rpow_add hNp]
        congr 1
        linarith
      rw [hp, ← Real.rpow_mul hNp.le]
      change _ ≤ (N ^ (0.996 : ℝ)) ^ (1 - α)
      rw [← Real.rpow_mul hNp.le]
      apply Real.rpow_le_rpow_of_exponent_le hN1.le
      have := hα.2
      unfold kap
      linarith
    have hcover : H.filter (fun i => α ≤ β i) ⊆
        box (N ^ (0.081 : ℝ)) (N ^ (0.251 : ℝ)) ∪
        box (N ^ cLu) (N ^ (0.170 : ℝ)) := by
      intro i hi
      obtain ⟨hiH, hiα⟩ := mem_filter.mp hi
      have hiZ := (mem_filter.mp hiH).1
      obtain ⟨hq1, hqP, hγ, _⟩ := hZ i hiZ
      by_cases hs : (q i : ℝ) ≤ N ^ (0.081 : ℝ)
      · apply mem_union_left
        apply mem_filter.mpr
        have hq : (1 : ℝ) ≤ q i := by exact_mod_cast hq1
        exact ⟨hiZ, hs, (le_mul_of_one_le_left (abs_nonneg _) hq).trans (hγ.trans hK), hiα⟩
      · apply mem_union_right
        apply mem_filter.mpr
        refine ⟨hiZ, hqP, ?_, hiα⟩
        apply le_of_mul_le_mul_left (a := N ^ (0.081 : ℝ))
          (show N ^ (0.081 : ℝ) * |γ i| ≤ N ^ (0.081 : ℝ) * N ^ (0.170 : ℝ) from ?_)
          (Real.rpow_pos_of_pos hNp _)
        calc N ^ (0.081 : ℝ) * |γ i| ≤ (q i : ℝ) * |γ i| :=
              mul_le_mul_of_nonneg_right (le_of_not_ge hs) (abs_nonneg _)
          _ ≤ N ^ (0.251 : ℝ) := hγ.trans hK
          _ = _ := by rw [← Real.rpow_add hNp]; norm_num
    have hcard := (card_le_card hcover).trans (card_union_le _ _)
    have hr : ((H.filter (fun i => α ≤ β i)).card : ℝ) ≤
        (box (N ^ (0.081 : ℝ)) (N ^ (0.251 : ℝ))).card +
        ((box (N ^ cLu) (N ^ (0.170 : ℝ))).card : ℝ) := by exact_mod_cast hcard
    linarith [hbox 0.081 0.251 (by norm_num) (by norm_num) (by norm_num),
      hbox cLu 0.170 (by norm_num [cLu]) (by norm_num) (by norm_num [cLu])]
  have hβ (i) (hi : i ∈ H) : 1 / 2 ≤ β i ∧ β i ≤ 1 :=
    ⟨(mem_filter.mp hi).2, (hZ i (mem_filter.mp hi).1).2.2.2⟩
  have hm := region_sum_le H β hN1 hY hYN (by positivity : 0 ≤ 2 * A) hβ hcount
  have hlog : Real.log N / Real.log (N / Y) = 250 := by
    rw [Real.log_div hNp.ne' hY.ne', show Real.log Y = 0.996 * Real.log N from
      Real.log_rpow hNp _]
    have := Real.log_pos hN1
    field_simp
    <;> linarith
  rw [hlog] at hm
  change ∑ i ∈ H, N ^ (β i - 1) ≤ _
  linarith

#print axioms upper_mass_of_density38

end LeanLab.ExceptionalSet.LuDensity741
