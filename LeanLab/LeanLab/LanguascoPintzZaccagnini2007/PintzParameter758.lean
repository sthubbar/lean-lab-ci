import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The choice of major arc parameter in displays 10.5 and 10.6 of Pintz's proof of the explicit
formula. See https://arxiv.org/abs/1804.05561v1, pages 33 and 34.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

/-- An evenly spaced grid with one more point than the number of half-open intervals
has a point outside all of them whenever their lengths are at most the grid spacing.
This is the finite avoidance step of Pintz page 33, displays 10.5 and 10.6. -/
theorem exists_outside_short_intervals758 {ι : Type*} [Fintype ι]
    (a d : ℝ) (hd : 0 < d) (lower upper : ι → ℝ)
    (hwidth : ∀ i, upper i ≤ lower i + d) :
    ∃ x ∈ Set.Icc a (a + Fintype.card ι * d), ∀ i, x ∉ Set.Ico (lower i) (upper i) := by
  classical
  let point (j : Fin (Fintype.card ι + 1)) : ℝ := a + (j.val : ℝ) * d
  have hmem (j : Fin (Fintype.card ι + 1)) :
      point j ∈ Set.Icc a (a + Fintype.card ι * d) := by
    have hj : (j.val : ℝ) ≤ Fintype.card ι := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    exact ⟨le_add_of_nonneg_right (by positivity),
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hj hd.le)⟩
  have hsep {i j : Fin (Fintype.card ι + 1)} (hij : i < j) :
      point i + d ≤ point j := by
    have hgap : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast Nat.succ_le_of_lt (show i.val < j.val from hij)
    dsimp [point]
    nlinarith only [mul_le_mul_of_nonneg_right hgap hd.le]
  by_contra h
  have hcover (j : Fin (Fintype.card ι + 1)) :
      ∃ i, point j ∈ Set.Ico (lower i) (upper i) := by
    by_contra hn
    exact h ⟨point j, hmem j, fun i hi => hn ⟨i, hi⟩⟩
  choose index hindex using hcover
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt index (by simp)
  have hi := hindex i
  have hj := hindex j
  rw [heq] at hi
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact (not_lt_of_ge (le_trans (hwidth (index j))
        (le_trans (add_le_add hi.1 (le_refl d)) (hsep hij)))) hj.2
  · exact (not_lt_of_ge (le_trans (hwidth (index j))
        (le_trans (add_le_add hj.1 (le_refl d)) (hsep hji)))) hi.2

/-- Pintz page 33, displays 10.5 and 10.6, with a fixed upper bound for the number
of indexed singularities. The same admissible parameter avoids the pair-conductor
thresholds and the height thresholds. The exponent depends on the upper bound. -/
theorem pintz_major_parameter758 {ι : Type*} [Fintype ι]
    {X P₀ ε' : ℝ} (hX : 1 < X) (hP₀ : 0 < P₀) (hε' : 0 < ε')
    (K : ℕ) (hK : Fintype.card ι ≤ K + 1)
    (r : ι → ℕ) (hr : ∀ i, 0 < r i) (γ : ι → ℝ) :
    let ε₀ := ε' / (10 * ((K : ℝ) + 1) ^ 2)
    ∃ P : ℝ, P₀ * X ^ (-ε') ≤ P ∧ P ≤ P₀ ∧
      (∀ i j, (Nat.lcm (r i) (r j) : ℝ) ≤ P →
        (Nat.lcm (r i) (r j) : ℝ) ≤ P * X ^ (-ε₀)) ∧
      (∀ i, |γ i| ≤ P / r i * X ^ ε₀ → |γ i| ≤ P / r i * X ^ (-4 * ε₀)) := by
  dsimp only
  set ε₀ : ℝ := ε' / (10 * ((K : ℝ) + 1) ^ 2)
  let a := Real.log P₀ - ε' * Real.log X
  let δ := ε₀ * Real.log X
  have hXpos : 0 < X := zero_lt_one.trans hX
  have hlog : 0 < Real.log X := Real.log_pos hX
  have hδ : 0 < δ := by dsimp [δ, ε₀]; positivity
  let left : (ι × ι) ⊕ ι → ℝ := Sum.elim
    (fun ij => Real.log (Nat.lcm (r ij.1) (r ij.2) : ℝ))
    (fun i => Real.log ((r i : ℝ) * |γ i|) - δ)
  let right : (ι × ι) ⊕ ι → ℝ := Sum.elim
    (fun ij => Real.log (Nat.lcm (r ij.1) (r ij.2) : ℝ) + δ)
    (fun i => Real.log ((r i : ℝ) * |γ i|) + 4 * δ)
  have hwidth (j : (ι × ι) ⊕ ι) : right j ≤ left j + 5 * δ := by
    cases j <;> dsimp [left, right] <;> linarith
  obtain ⟨x, hx, havoid⟩ := exists_outside_short_intervals758 a (5 * δ) (by positivity)
    left right hwidth
  have hcells : (Fintype.card ((ι × ι) ⊕ ι) : ℝ) ≤ 2 * ((K : ℝ) + 1) ^ 2 := by
    have hcard : (Fintype.card ι : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hK
    have hK₁ : 1 ≤ (K : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) K]
    have hsq : (Fintype.card ι : ℝ) * Fintype.card ι ≤ ((K : ℝ) + 1) ^ 2 := by
      exact (mul_le_mul hcard hcard (by positivity) (by positivity)).trans_eq (by ring)
    have hlin : (Fintype.card ι : ℝ) ≤ ((K : ℝ) + 1) ^ 2 := by
      nlinarith only [hcard, mul_nonneg (sub_nonneg.mpr hK₁) (show 0 ≤ (K : ℝ) + 1 by positivity)]
    rw [Fintype.card_sum, Fintype.card_prod, Nat.cast_add, Nat.cast_mul]
    linarith only [hsq, hlin]
  have hlen : (Fintype.card ((ι × ι) ⊕ ι) : ℝ) * (5 * δ) ≤ ε' * Real.log X := by
    refine (mul_le_mul_of_nonneg_right hcells (show 0 ≤ 5 * δ by positivity)).trans_eq ?_
    dsimp [δ, ε₀]
    field_simp
    ring
  have hlo : a ≤ x := hx.1
  have hhi : x ≤ Real.log P₀ := by
    dsimp [a] at hx
    linarith only [hx.2, hlen]
  refine ⟨Real.exp x, ?_, ?_, ?_, ?_⟩
  · dsimp [a] at hlo
    calc P₀ * X ^ (-ε') = Real.exp (Real.log P₀) * Real.exp (Real.log X * (-ε')) := by
          rw [Real.exp_log hP₀, ← Real.rpow_def_of_pos hXpos]
      _ = Real.exp (Real.log P₀ - ε' * Real.log X) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp x := Real.exp_le_exp.mpr hlo
  · simpa only [Real.exp_log hP₀] using Real.exp_le_exp.mpr hhi
  · intro i j hj
    have hm : (0 : ℝ) < Nat.lcm (r i) (r j) := by
      exact_mod_cast Nat.lcm_pos (hr i) (hr j)
    have hleft : Real.log (Nat.lcm (r i) (r j) : ℝ) ≤ x :=
      Real.exp_le_exp.mp (by simpa only [Real.exp_log hm] using hj)
    have hright : Real.log (Nat.lcm (r i) (r j) : ℝ) + δ ≤ x := by
      by_contra hn
      exact havoid (Sum.inl (i, j)) ⟨hleft, lt_of_not_ge hn⟩
    have hle : Real.log (Nat.lcm (r i) (r j) : ℝ) ≤ x + Real.log X * (-ε₀) := by
      dsimp [δ] at hright
      linarith only [hright]
    have h := Real.exp_le_exp.mpr hle
    rwa [Real.exp_log hm, Real.exp_add, ← Real.rpow_def_of_pos hXpos] at h
  · intro i hi
    have hri : (0 : ℝ) < r i := by exact_mod_cast hr i
    by_cases hz : γ i = 0
    · simp only [hz, abs_zero]
      positivity
    have hpos : 0 < (r i : ℝ) * |γ i| := mul_pos hri (abs_pos.mpr hz)
    have hmul : (r i : ℝ) * |γ i| ≤ Real.exp x * X ^ ε₀ := by
      have h := (le_div_iff₀ hri).mp (show |γ i| ≤ Real.exp x * X ^ ε₀ / r i by
        simpa only [div_mul_eq_mul_div] using hi)
      simpa only [mul_comm (r i : ℝ)] using h
    have hleft : Real.log ((r i : ℝ) * |γ i|) - δ ≤ x := by
      rw [Real.rpow_def_of_pos hXpos, ← Real.exp_add, ← Real.exp_log hpos,
        Real.exp_le_exp] at hmul
      dsimp [δ]
      linarith only [hmul]
    have hright : Real.log ((r i : ℝ) * |γ i|) + 4 * δ ≤ x := by
      by_contra hn
      exact havoid (Sum.inr i) ⟨hleft, lt_of_not_ge hn⟩
    have hle : Real.log ((r i : ℝ) * |γ i|) ≤ x + Real.log X * (-4 * ε₀) := by
      dsimp [δ] at hright
      linarith only [hright]
    have h := Real.exp_le_exp.mpr hle
    rw [Real.exp_log hpos, Real.exp_add, ← Real.rpow_def_of_pos hXpos, mul_comm (r i : ℝ)] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hri]
    exact h

/-- For the diagonal conductor in display 10.6, the first separation implies
that the upper height threshold is at least X to the power 2 epsilon.
Thus every zero below a fixed height T meets display 10.12 once
X to the power 2 epsilon is at least T. -/
theorem pintz_fixed_height_survives758 {X P ε T y : ℝ} (hX : 0 < X)
    {r : ℕ} (hr : 0 < r) (hT : T ≤ X ^ (2 * ε)) (hy : y ≤ T)
    (hgap : (r : ℝ) ≤ P * X ^ (-ε))
    (hheight : y ≤ P / r * X ^ ε → y ≤ P / r * X ^ (-4 * ε)) :
    y ≤ P / r * X ^ (-4 * ε) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hpow : 0 < X ^ ε := Real.rpow_pos_of_pos hX ε
  have hmul : (r : ℝ) * X ^ ε ≤ P := by
    calc (r : ℝ) * X ^ ε ≤ (P * X ^ (-ε)) * X ^ ε :=
          mul_le_mul_of_nonneg_right hgap hpow.le
      _ = P := by rw [mul_assoc, ← Real.rpow_add hX]; simp
  have hdiv : X ^ ε ≤ P / r := (le_div_iff₀ hr').mpr (by rwa [mul_comm])
  apply hheight
  calc y ≤ T := hy
    _ ≤ X ^ (2 * ε) := hT
    _ = X ^ ε * X ^ ε := by rw [two_mul, Real.rpow_add hX]
    _ ≤ P / r * X ^ ε := mul_le_mul_of_nonneg_right hdiv hpow.le


/-- Pintz page 34, display 10.13. The retained height in display 10.12 is small
enough for the arc of modulus q when q is at most the conductor times
X to the power 3 epsilon. The arc parameter Q is X divided by P. -/
theorem pintz_height_le_arc_radius758 {X P ε r q γ : ℝ}
    (hX : 0 < X) (hP : 0 < P) (hr : 0 < r) (hq : 0 < q)
    (hheight : |γ| ≤ P / r * X ^ (-4 * ε))
    (hmod : q ≤ X ^ (3 * ε) * r) :
    |γ| / X ^ (1 - ε) ≤ 1 / (q * (X / P)) := by
  have hpow : X ^ (-4 * ε) / X ^ (1 - ε) = X ^ (-3 * ε) / X := by
    rw [← Real.rpow_sub hX]
    conv_rhs => arg 2; rw [← Real.rpow_one X]
    rw [← Real.rpow_sub hX]
    congr 1
    ring
  have hq' : X ^ (-3 * ε) * q ≤ r := by
    calc X ^ (-3 * ε) * q ≤ X ^ (-3 * ε) * (X ^ (3 * ε) * r) :=
          mul_le_mul_of_nonneg_left hmod (Real.rpow_nonneg hX.le _)
      _ = r := by
          rw [← mul_assoc, ← Real.rpow_add hX, show -3 * ε + 3 * ε = 0 by ring]
          simp
  calc |γ| / X ^ (1 - ε) ≤ (P / r * X ^ (-4 * ε)) / X ^ (1 - ε) :=
        div_le_div_of_nonneg_right hheight (Real.rpow_nonneg hX.le _)
    _ = (P / r) * (X ^ (-4 * ε) / X ^ (1 - ε)) := mul_div_assoc _ _ _
    _ = (P * X ^ (-3 * ε)) / (r * X) := by rw [hpow]; ring
    _ ≤ P / (q * X) := by
      apply (div_le_div_iff₀ (mul_pos hr hX) (mul_pos hq hX)).mpr
      calc (P * X ^ (-3 * ε)) * (q * X) = (P * X) * (X ^ (-3 * ε) * q) := by ring
        _ ≤ (P * X) * r := mul_le_mul_of_nonneg_left hq' (mul_nonneg hP.le hX.le)
        _ = P * (r * X) := by ring
    _ = 1 / (q * (X / P)) := by field_simp

end LeanLab.LPZ2007
