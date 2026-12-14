/-
Rosser 1941 pages 223 and 224, Theorem 19 proof.
Backlund 1918 page 359 display 48 and page 360.
The reflected crossings can be selected no farther from the critical line.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.BacklundArgument834
import LeanLab.RamareSaouter2003.Decomp419b

namespace LeanLab.KadiriLumley2014.Task834

open Set Finset

/-- Backlund page 359 display 48. Under a uniform reflection error, an
increase of the right phase gives distinct paired cosine zeros with the left
distance no greater than the right distance. -/
theorem reflected_phase_crossings {L E : ℝ} (hL : 0 ≤ L) (hE : 0 ≤ E)
    {right left : ℝ → ℝ}
    (hRight : ContinuousOn right (Icc 0 L)) (hLeft : ContinuousOn left (Icc 0 L))
    (hCenter : left 0 = right 0)
    (hReflection : ∀ t ∈ Icc 0 L, |left t - right 0 + (right t - right 0)| ≤ E)
    {k : ℕ} (hWidth : E + ((k : ℝ) + 1) * Real.pi ≤ right L - right 0) :
    ∃ x y : Fin k ↪ ℝ, ∀ i,
      0 ≤ y i ∧ y i ≤ x i ∧ x i ≤ L ∧
        Real.cos (right (x i)) = 0 ∧ Real.cos (left (y i)) = 0 := by
  classical
  let p := right 0
  let B := p + E + Real.pi
  let nR : ℤ := ⌈B / Real.pi - 1 / 2⌉
  let nL : ℤ := ⌊p / Real.pi - 1 / 2⌋
  let rise (i : Fin k) : ℝ := Real.pi / 2 + (nR + (i.val : ℤ) : ℤ) * Real.pi
  let fall (i : Fin k) : ℝ := Real.pi / 2 + (nL - (i.val : ℤ) : ℤ) * Real.pi
  have hRa : B ≤ Real.pi / 2 + (nR : ℝ) * Real.pi := by
    have h := (div_le_iff₀ Real.pi_pos).mp (by
      have hh : B / Real.pi - 1 / 2 ≤ (nR : ℝ) := Int.le_ceil _
      linarith : B / Real.pi ≤ (nR : ℝ) + 1 / 2)
    linarith
  have hRb : Real.pi / 2 + (nR : ℝ) * Real.pi < B + Real.pi := by
    have h := (lt_div_iff₀ Real.pi_pos).mp (by
      have hh : (nR : ℝ) < B / Real.pi - 1 / 2 + 1 := Int.ceil_lt_add_one _
      linarith : (nR : ℝ) - 1 / 2 < B / Real.pi)
    linarith
  have hLa : Real.pi / 2 + (nL : ℝ) * Real.pi ≤ p := by
    have h := (le_div_iff₀ Real.pi_pos).mp (by
      have hh : (nL : ℝ) ≤ p / Real.pi - 1 / 2 := Int.floor_le _
      linarith : (nL : ℝ) + 1 / 2 ≤ p / Real.pi)
    linarith
  have hLb : p - Real.pi < Real.pi / 2 + (nL : ℝ) * Real.pi := by
    have h := (div_lt_iff₀ Real.pi_pos).mp (by
      have hh : p / Real.pi - 1 / 2 < (nL : ℝ) + 1 := Int.lt_floor_add_one _
      linarith : p / Real.pi < (nL : ℝ) + 3 / 2)
    linarith
  have hRise (i : Fin k) : p + E + ((i.val : ℝ) + 1) * Real.pi ≤ rise i ∧ rise i ≤ right L := by
    have hi : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    dsimp [rise]
    push_cast
    dsimp [B] at hRa hRb
    change E + ((k : ℝ) + 1) * Real.pi ≤ right L - p at hWidth
    constructor <;> linarith [mul_le_mul_of_nonneg_right hi Real.pi_pos.le]
  have hFall (i : Fin k) : p - ((i.val : ℝ) + 1) * Real.pi ≤ fall i ∧ fall i ≤ p := by
    dsimp [fall]
    push_cast
    constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) Real.pi_pos.le]
  have exR (i : Fin k) : ∃ x ∈ Icc 0 L, right x = rise i := by
    apply intermediate_value_Icc hL hRight
    refine ⟨?_, (hRise i).2⟩
    change p ≤ rise i
    linarith [(hRise i).1, mul_nonneg (by positivity : 0 ≤ (i.val : ℝ) + 1) Real.pi_pos.le]
  choose x hx hR using exR
  have exL (i : Fin k) : ∃ y ∈ Icc 0 (x i), left y = fall i := by
    have h := (abs_le.mp (hReflection (x i) (hx i))).2
    change left (x i) - p + (right (x i) - p) ≤ E at h
    rw [hR i] at h
    apply intermediate_value_Icc' (hx i).1
      (hLeft.mono (Icc_subset_Icc_right (hx i).2))
    refine ⟨?_, ?_⟩
    · linarith [(hRise i).1, (hFall i).1]
    · exact (hFall i).2.trans_eq hCenter.symm
  choose y hy hLeftY using exL
  have hXi : Function.Injective x := by
    intro i j e
    have he := (hR i).symm.trans ((congrArg right e).trans (hR j))
    apply Fin.ext
    have h := mul_right_cancel₀ Real.pi_ne_zero (show (i.val : ℝ) * Real.pi = (j.val : ℝ) * Real.pi by
      dsimp [rise] at he
      push_cast at he
      linarith)
    exact_mod_cast h
  have hYi : Function.Injective y := by
    intro i j e
    have he := (hLeftY i).symm.trans ((congrArg left e).trans (hLeftY j))
    apply Fin.ext
    have h := mul_right_cancel₀ Real.pi_ne_zero (show (i.val : ℝ) * Real.pi = (j.val : ℝ) * Real.pi by
      dsimp [fall] at he
      push_cast at he
      linarith)
    exact_mod_cast h
  refine ⟨⟨x, hXi⟩, ⟨y, hYi⟩, fun i => ⟨(hy i).1, (hy i).2, (hx i).2, ?_, ?_⟩⟩
  · change Real.cos (right (x i)) = 0
    rw [hR]
    simp only [rise, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
  · change Real.cos (left (y i)) = 0
    rw [hLeftY]
    simp only [fall, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]


/-- Backlund pages 359 and 360, displays 48 and 50. Each selected
reflected pair contributes twice the minimum Jensen logarithmic weight. -/
theorem reflected_phase_crossings_jensen_weight {E : ℝ} (hE : 0 ≤ E)
    {right left : ℝ → ℝ}
    (hRight : ContinuousOn right (Icc 0 (3 / 4 : ℝ)))
    (hLeft : ContinuousOn left (Icc 0 (3 / 4 : ℝ))) (hCenter : left 0 = right 0)
    (hReflection : ∀ t ∈ Icc 0 (3 / 4 : ℝ), |left t - right 0 + (right t - right 0)| ≤ E)
    (hEnd : Real.cos (right (3 / 4)) ≠ 0)
    {k : ℕ} (hWidth : E + ((k : ℝ) + 1) * Real.pi ≤ right (3 / 4) - right 0) :
    ∃ x y : Fin k ↪ ℝ,
      (∀ i, 0 ≤ y i ∧ y i ≤ x i ∧ x i < 3 / 4 ∧
        Real.cos (right (x i)) = 0 ∧ Real.cos (left (y i)) = 0) ∧
      2 * (k : ℝ) * Real.log (4 * 1.32 / 3) ≤
        ∑ i : Fin k, (Real.log (1.32 / (3 / 4 - x i)) + Real.log (1.32 / (3 / 4 + y i))) := by
  obtain ⟨x, y, h⟩ := reflected_phase_crossings (by norm_num) hE hRight hLeft hCenter hReflection hWidth
  have hx (i : Fin k) : x i < 3 / 4 := by
    refine lt_of_le_of_ne (h i).2.2.1 ?_
    intro he
    exact hEnd (he ▸ (h i).2.2.2.1)
  refine ⟨x, y, fun i => ⟨(h i).1, (h i).2.1, hx i, (h i).2.2.2⟩, ?_⟩
  calc
    _ = ∑ _ : Fin k, (2 : ℝ) * Real.log (4 * 1.32 / 3) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have ha : 0 < (3 / 4 : ℝ) - x i := sub_pos.mpr (hx i)
      have hb : 0 < (3 / 4 : ℝ) + y i := by linarith [(h i).1]
      have hp : (3 / 4 - x i) * (3 / 4 + y i) ≤ (3 / 4 : ℝ) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left
          (show (3 / 4 : ℝ) + y i ≤ 3 / 4 + x i by linarith [(h i).2.1]) ha.le
        nlinarith [sq_nonneg (x i)]
      exact LeanLab.RamareSaouter2003.Decomp419b.paired_log_weight _ _ ha hb hp

end LeanLab.KadiriLumley2014.Task834
