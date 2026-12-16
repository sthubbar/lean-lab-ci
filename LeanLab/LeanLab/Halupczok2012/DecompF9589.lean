import LeanLab.Halupczok2012.Resplit398c
import LeanLab.Halupczok2012.SPLIT_Resplit398c_leaves

/-!
Split of the small conductor primitive character estimate.
The argument cuts every moving window into pieces of length at most `X ^ (3 / 5)`,
uses the adjacent scales `X` and `2X`, and reindexes the conductor block.
The remaining analytic input is the fixed length estimate on one dyadic family.
Source: Huxley and Iwaniec, Mathematika 22 (1975), pages 189 to 191,
and Perelli, Pintz and Salerno, page 531 display 5.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.DecompF9589

open Finset
open scoped Classical ArithmeticFunction.vonMangoldt
open LeanLab.Halupczok2012.Resplit398c

/-- LEAF: Window cutting step. For a monotone sequence of left endpoints, the norm of
the character error over the whole interval is at most the sum of the norms over the
consecutive pieces. This is the triangle inequality after writing each piece as a
difference of prefix errors. -/
theorem LEAF_charE_window_partition_F9589 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (s : ℕ → ℝ) (m : ℕ) (hs : ∀ j ∈ range m, s j ≤ s (j + 1)) :
    ‖charE (s 0) (s m - s 0) χ‖ ≤
      ∑ j ∈ range m, ‖charE (s j) (s (j + 1) - s j) χ‖ := by
  exact norm_charE_le_sum_cut χ s m hs

/-- LEAF: Dyadic reindexing step. For nonnegative `Q'`, the closed dyadic convention
used by `primSum` equals the half open conductor convention at the shifted level
`(⌊Q'⌋₊ + 1) / 2`. The proof compares the two integer cutoff inequalities. -/
theorem LEAF_primSum_eq_hiDyadicSum_F9589 {Q' : ℝ} (hQ : 0 ≤ Q')
    (h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ) :
    primSum Q' h z = hiDyadicSum ((⌊Q'⌋₊ + 1 : ℝ) / 2) h z := by
  exact primSum_eq_hiDyadicSum hQ h z

/-- LEAF: Fixed length analytic step. On one primitive dyadic conductor family,
windows of length at most `X ^ (3 / 5)` have arbitrary logarithmic saving. The conductor
exponent `1 / 100` is strictly inside the small conductor range at this window exponent.
This is the remaining deep estimate after window cutting and dyadic reindexing. -/
theorem LEAF_hi_fixed_window_F9589 : ∀ D : ℝ, 0 < D → ∃ K X₀ : ℝ, 0 ≤ K ∧ ∀ X F : ℝ,
    X₀ ≤ X → 1 ≤ F → F ≤ X ^ (1 / 100 : ℝ) →
    ∀ H Z : (q : ℕ) → DirichletCharacter ℂ q → ℝ,
    (∀ q χ, 0 ≤ H q χ ∧ H q χ ≤ X ^ (3 / 5 : ℝ)) →
    (∀ q χ, X / 2 ≤ Z q χ ∧ Z q χ ≤ X) →
    hiDyadicSum F H Z ≤ K * F * X ^ (3 / 5 : ℝ) * Real.log X ^ (-D - 3) := by
  intro D hD
  exact huxley_iwaniec_small_conductor_of_eq29 (fun _ _ => ?_)

/-- Assembly of the small conductor estimate from the three leaf steps. -/
theorem huxley_iwaniec_small_conductor_F9589 :
    ∀ A c ε : ℝ, 0 < A → 0 < c → 0 < ε → ∃ C x0 : ℝ, ∀ x y Q' : ℝ, x0 ≤ x → x ^ (3 / 5 + ε) ≤ y → y ≤ x → 1 ≤ Q' → Q' ≤ x ^ (1 / 100 : ℝ) → ∀ h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ, (∀ q χ, 0 < h q χ ∧ h q χ ≤ y) → (∀ q χ, x / 2 < z q χ ∧ z q χ ≤ x) → primSum Q' h z ≤ C * y * Q' * Real.log x ^ (-A - c) := by
  intro A c ε hA hc hε
  obtain ⟨K, X₀, hK, hFixed⟩ := LEAF_hi_fixed_window_F9589 (A + c) (by linarith)
  refine ⟨6 * K, max X₀ 3, ?_⟩
  intro x y Q' hx hxy hyx hQ1 hQx h z hh hz
  have hx₀ : X₀ ≤ x := (le_max_left _ _).trans hx
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := one_le_log_of_three_le hx3
  let b : ℝ := x ^ (3 / 5 : ℝ)
  have hb : 0 < b := Real.rpow_pos_of_pos hxpos _
  have hby : b ≤ y := (Real.rpow_le_rpow_of_exponent_le (by linarith)
    (show (3 / 5 : ℝ) ≤ 3 / 5 + ε by linarith)).trans hxy
  have hy : 0 < y := hb.trans_le hby
  let m := ⌈y / b⌉₊
  have hm_lower : y ≤ (m : ℝ) * b := (div_le_iff₀ hb).mp (Nat.le_ceil _)
  have hm_upper : (m : ℝ) * b ≤ 2 * y := by
    calc (m : ℝ) * b ≤ (y / b + 1) * b :=
          mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hy.le hb.le)).le hb.le
      _ = y + b := by rw [add_mul, div_mul_cancel₀ _ hb.ne', one_mul]
      _ ≤ 2 * y := by linarith
  let s (j q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ := z q χ + min (h q χ) ((j : ℝ) * b)
  let w (j q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ := s (j + 1) q χ - s j q χ
  have hs_bounds (j q : ℕ) (χ : DirichletCharacter ℂ q) :
      x / 2 ≤ s j q χ ∧ s j q χ ≤ 2 * x := by
    have hnonneg : 0 ≤ min (h q χ) ((j : ℝ) * b) :=
      le_min (hh q χ).1.le (mul_nonneg (Nat.cast_nonneg _) hb.le)
    have htop := min_le_left (h q χ) ((j : ℝ) * b)
    exact ⟨by linarith [(hz q χ).1], by linarith [(hz q χ).2, (hh q χ).2]⟩
  have hw_bounds (j q : ℕ) (χ : DirichletCharacter ℂ q) :
      0 ≤ w j q χ ∧ w j q χ ≤ b := by
    have hstep : (j : ℝ) * b ≤ ((j + 1 : ℕ) : ℝ) * b :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hb.le
    have ht : min (h q χ) ((j : ℝ) * b) ≤ min (h q χ) (((j + 1 : ℕ) : ℝ) * b) :=
      min_le_min le_rfl hstep
    have hu : min (h q χ) (((j + 1 : ℕ) : ℝ) * b) ≤ min (h q χ) ((j : ℝ) * b) + b := by
      rw [← min_add_add_right, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact min_le_min (by linarith) le_rfl
    exact ⟨by dsimp [w, s]; linarith, by dsimp [w, s]; linarith⟩
  have hlocal (q : ℕ) (χ : DirichletCharacter ℂ q) :
      ‖charE (z q χ) (h q χ) χ‖ ≤ ∑ j ∈ range m, ‖charE (s j q χ) (w j q χ) χ‖ := by
    have hzero : s 0 q χ = z q χ := by
      simp [s, min_eq_right (hh q χ).1.le]
    have hend : s m q χ = z q χ + h q χ := by
      simp [s, min_eq_left ((hh q χ).2.trans hm_lower)]
    have hs : ∀ j ∈ range m, s j q χ ≤ s (j + 1) q χ :=
      fun j _ => sub_nonneg.mp (hw_bounds j q χ).1
    have hcut := LEAF_charE_window_partition_F9589 χ (fun j => s j q χ) m hs
    simpa only [hzero, hend, add_sub_cancel_left] using hcut
  let F : ℝ := (⌊Q'⌋₊ + 1 : ℝ) / 2
  have hQ0 : 0 ≤ Q' := by linarith
  have hF1 : 1 ≤ F := by
    have hfloor : 1 ≤ ⌊Q'⌋₊ := Nat.le_floor (by simpa using hQ1)
    have : (1 : ℝ) ≤ ⌊Q'⌋₊ := by exact_mod_cast hfloor
    dsimp [F]
    linarith
  have hFQ : F ≤ Q' := by
    dsimp [F]
    linarith [Nat.floor_le hQ0]
  have hF2 : F ≤ (2 * x) ^ (1 / 100 : ℝ) :=
    (hFQ.trans hQx).trans (Real.rpow_le_rpow hxpos.le (by linarith) (by norm_num))
  have hb2_ge : b ≤ (2 * x) ^ (3 / 5 : ℝ) := Real.rpow_le_rpow hxpos.le (by linarith) (by norm_num)
  have hb2_le : (2 * x) ^ (3 / 5 : ℝ) ≤ 2 * b := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hxpos.le]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (3 / 5 : ℝ) ≤ 1))) hb.le
  have hlog : Real.log x ≤ Real.log (2 * x) := Real.log_le_log hxpos (by linarith)
  have hlog_exp : Real.log x ^ (-(A + c) - 3) ≤ Real.log x ^ (-A - c) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hlog_double : Real.log (2 * x) ^ (-(A + c) - 3) ≤ Real.log x ^ (-A - c) :=
    (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < Real.log x) hlog (by linarith)).trans hlog_exp
  have hpiece (j : ℕ) : primSum Q' (w j) (s j) ≤ 3 * K * b * F * Real.log x ^ (-A - c) := by
    let wl (q : ℕ) (χ : DirichletCharacter ℂ q) := if s j q χ ≤ x then w j q χ else 0
    let zl (q : ℕ) (χ : DirichletCharacter ℂ q) := if s j q χ ≤ x then s j q χ else x
    let wr (q : ℕ) (χ : DirichletCharacter ℂ q) := if s j q χ ≤ x then 0 else w j q χ
    let zr (q : ℕ) (χ : DirichletCharacter ℂ q) := if s j q χ ≤ x then 2 * x else s j q χ
    have hlh (q : ℕ) (χ : DirichletCharacter ℂ q) : 0 ≤ wl q χ ∧ wl q χ ≤ b := by
      dsimp [wl]
      split_ifs
      · exact hw_bounds j q χ
      · exact ⟨le_rfl, hb.le⟩
    have hlz (q : ℕ) (χ : DirichletCharacter ℂ q) : x / 2 ≤ zl q χ ∧ zl q χ ≤ x := by
      dsimp [zl]
      split_ifs with he
      · exact ⟨(hs_bounds j q χ).1, he⟩
      · constructor <;> linarith
    have hrh (q : ℕ) (χ : DirichletCharacter ℂ q) :
        0 ≤ wr q χ ∧ wr q χ ≤ (2 * x) ^ (3 / 5 : ℝ) := by
      dsimp [wr]
      split_ifs
      · exact ⟨le_rfl, hb.le.trans hb2_ge⟩
      · exact ⟨(hw_bounds j q χ).1, (hw_bounds j q χ).2.trans hb2_ge⟩
    have hrz (q : ℕ) (χ : DirichletCharacter ℂ q) : 2 * x / 2 ≤ zr q χ ∧ zr q χ ≤ 2 * x := by
      dsimp [zr]
      split_ifs with he
      · constructor <;> linarith
      · exact ⟨by linarith [lt_of_not_ge he], (hs_bounds j q χ).2⟩
    have hsplit : primSum Q' (w j) (s j) = primSum Q' wl zl + primSum Q' wr zr := by
      unfold primSum
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro q _
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro χ _
      by_cases he : s j q χ ≤ x
      all_goals
        have hzero (v : ℝ) : charE v 0 χ = 0 := by simp [charE]
        simp [wl, zl, wr, zr, he, hzero]
    rw [hsplit, LEAF_primSum_eq_hiDyadicSum_F9589 hQ0,
      LEAF_primSum_eq_hiDyadicSum_F9589 hQ0]
    change hiDyadicSum F wl zl + hiDyadicSum F wr zr ≤ _
    calc
      _ ≤ K * F * b * Real.log x ^ (-(A + c) - 3) +
          K * F * (2 * x) ^ (3 / 5 : ℝ) * Real.log (2 * x) ^ (-(A + c) - 3) :=
        add_le_add (hFixed x F hx₀ hF1 (hFQ.trans hQx) wl zl hlh hlz)
          (hFixed (2 * x) F (by linarith) hF1 hF2 wr zr hrh hrz)
      _ ≤ K * F * b * Real.log x ^ (-A - c) +
          K * F * (2 * b) * Real.log x ^ (-A - c) := by
        have hF0 : 0 ≤ F := by linarith
        have hlog2 : 0 ≤ Real.log (2 * x) := by linarith
        gcongr
      _ = _ := by ring
  have hsum : primSum Q' h z ≤ ∑ j ∈ range m, primSum Q' (w j) (s j) := by
    unfold primSum
    refine (sum_le_sum fun q _ => sum_le_sum fun χ _ => hlocal q χ).trans (le_of_eq ?_)
    simp_rw [sum_comm (t := range m)]
  calc
    _ ≤ ∑ j ∈ range m, primSum Q' (w j) (s j) := hsum
    _ ≤ ∑ _j ∈ range m, 3 * K * b * F * Real.log x ^ (-A - c) :=
      sum_le_sum fun j _ => hpiece j
    _ = 3 * K * ((m : ℝ) * b) * F * Real.log x ^ (-A - c) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ 3 * K * (2 * y) * Q' * Real.log x ^ (-A - c) := by
      have hF0 : 0 ≤ F := by linarith
      gcongr
    _ = _ := by ring

end LeanLab.Halupczok2012.DecompF9589

#print axioms LeanLab.Halupczok2012.DecompF9589.huxley_iwaniec_small_conductor_F9589
