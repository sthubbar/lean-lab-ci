/-
Kumchev and Liu 2007, P0088 page 11 Lemma 3.4.
This counterexample concerns the domain of an auxiliary Lean bound.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_leaf_lower_quarter_prime_part_third_S3_leaves

namespace LeanLab.KumchevLiu2007.Task889

open MeasureTheory Finset Task556a Eq33RouteD.S3Quarters
open scoped BigOperators

/-- The auxiliary bound fails at X equal to minus one. The length-zero
squared short sum vanishes and its proposed upper bound is negative. -/
theorem lower_quarter_prime_part_third_trivial_bound_false :
    ¬ (type_of% @leaf_lower_quarter_prime_part_third_S3_trivial_bound) := by
  intro h
  have hbad := h (-1) 0 (5 / 6) 0 0
  have hY : windowY (-1) (5 / 6) = -1 := by
    unfold windowY
    rw [show (7 / 12 + (5 / 6 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
  have hempty (t : ℝ) : (squareWindow (windowY (-1) (5 / 6))).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + 0) = ∅ := by
    ext m
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, add_zero]
    exact fun ⟨_, hlt, hle⟩ => hlt.not_ge hle
  simp_rw [hempty] at hbad
  simp only [Finset.sum_empty, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    intervalIntegral.integral_zero, hY] at hbad
  norm_num at hbad

/-- The third lower-quarter trivial estimate on its nonnegative window.
The spacing of squares gives the stated constant on this interval. -/
theorem lower_quarter_prime_part_third_trivial_bound_of_nonneg
    (X H ε α z : ℝ) (hX : 0 ≤ X) :
    (∫ t in (5 * windowY X ε / 16)..(11 * windowY X ε / 32),
      ‖∑ m ∈ (squareWindow (windowY X ε)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        (if m.Prime then roughWeight z m else 0) *
          fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
      H ^ 2 / 20 + windowY X ε / 16 := by
  classical
  let Y := windowY X ε
  let c (m : ℕ) : ℂ := (if m.Prime then roughWeight z m else 0) *
    fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let T (t : ℝ) := (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H)
  let f (t : ℝ) := ‖∑ m ∈ T t, c m‖ ^ 2
  change (∫ t in (5 * Y / 16)..(11 * Y / 32), f t) ≤ H ^ 2 / 20 + Y / 16
  have hY0 : 0 ≤ Y := Real.rpow_nonneg hX _
  rcases hY0.eq_or_lt with hY | hY
  · simp [← hY]
    positivity
  by_cases hH : 0 ≤ H
  swap
  · have hzero : f = 0 := by
      funext t
      have hT : T t = ∅ := by
        ext m
        simp only [T, mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨_, h1, h2⟩
        linarith
      simp [f, hT]
    rw [hzero]
    simp only [Pi.zero_apply, intervalIntegral.integral_zero]
    positivity
  let R := Real.sqrt (5 * Y / 16)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R ^ 2 = 5 * Y / 16 := Real.sq_sqrt (by positivity)
  have hmul : Y * (H / (2 * R)) ^ 2 = (4 / 5) * H ^ 2 := by
    rw [div_pow, mul_pow, hR2]
    field_simp; ring
  let K := 2 * ((H / (2 * R)) ^ 2 + 1)
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (5 * Y / 16) (11 * Y / 32)) : f t ≤ K := by
    have ht0 : 0 ≤ t := (show 0 ≤ 5 * Y / 16 by positivity).trans ht.1
    let a := Real.sqrt t
    let b := Real.sqrt (t + H)
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hb : 0 ≤ b := Real.sqrt_nonneg _
    have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
    have haR : R ≤ a := Real.sqrt_le_sqrt ht.1
    have hb2 : b ^ 2 = t + H := Real.sq_sqrt (by linarith)
    have ha2 : a ^ 2 = t := Real.sq_sqrt ht0
    have hgap : b - a ≤ H / (2 * R) := by
      apply (le_div_iff₀ (by positivity)).mpr
      calc
        _ ≤ (b - a) * (b + a) :=
          mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hab)
        _ = H := by nlinarith only [ha2, hb2]
    have hT : T t ⊆ Ioc ⌊a⌋₊ ⌊b⌋₊ := by
      intro m hm
      obtain ⟨_, hm1, hm2⟩ := mem_filter.mp hm
      refine mem_Ioc.mpr ⟨(Nat.floor_lt ha).mpr ?_, Nat.le_floor ?_⟩
      · change Real.sqrt t < (m : ℝ)
        calc
          _ < Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_lt_sqrt ht0 hm1
          _ = _ := Real.sqrt_sq (Nat.cast_nonneg m)
      · change (m : ℝ) ≤ Real.sqrt (t + H)
        calc
          _ = Real.sqrt ((m : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg m)).symm
          _ ≤ _ := Real.sqrt_le_sqrt hm2
    have hcard : ((T t).card : ℝ) ≤ H / (2 * R) + 1 := by
      have hle := card_le_card hT
      rw [Nat.card_Ioc] at hle
      have hle' : ((T t).card : ℝ) ≤ ↑(⌊b⌋₊ - ⌊a⌋₊) := Nat.cast_le.mpr hle
      rw [Nat.cast_sub (Nat.floor_mono hab)] at hle'
      linarith only [hle', Nat.floor_le hb, Nat.lt_floor_add_one a, hgap]
    have hc (m : ℕ) : ‖c m‖ ≤ 1 := by
      simp only [c, norm_mul, fourier_apply, Circle.norm_coe, mul_one]
      split_ifs
      · exact roughWeight_norm_le_one z m
      · simp
    have hn : ‖∑ m ∈ T t, c m‖ ≤ H / (2 * R) + 1 := calc
      _ ≤ ∑ m ∈ T t, ‖c m‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ T t, (1 : ℝ) := sum_le_sum fun m _ => hc m
      _ ≤ _ := by simpa using hcard
    calc
      _ ≤ (H / (2 * R) + 1) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) hn _
      _ ≤ K := by dsimp [K]; nlinarith only [sq_nonneg (H / (2 * R) - 1)]
  have hInt : IntervalIntegrable f volume (5 * Y / 16) (11 * Y / 32) :=
    Eq33RouteD.short_sum_sq_intervalIntegrable _ _ _ _ _
  calc
    _ ≤ ∫ _ in (5 * Y / 16)..(11 * Y / 32), K :=
      intervalIntegral.integral_mono_on (by linarith) hInt intervalIntegrable_const hpoint
    _ = _ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [K]
      calc
        _ = (Y * (H / (2 * R)) ^ 2 + Y) / 16 := by ring
        _ = _ := by rw [hmul]; ring

end LeanLab.KumchevLiu2007.Task889
