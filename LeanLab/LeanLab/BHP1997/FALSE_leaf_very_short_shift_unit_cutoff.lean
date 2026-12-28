import LeanLab.BHP1997.SPLIT_leaf_narrow_small_modulus_very_short_shift

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private lemma univ_char_one_q8w3v :
    (Finset.univ : Finset (DirichletCharacter ℂ 1)) = {1} := by
  ext χ
  constructor
  · intro _
    apply Finset.mem_singleton.mpr
    apply DFunLike.ext
    intro z
    rw [Subsingleton.elim z (1 : ZMod 1), map_one, map_one]
  · intro _
    exact Finset.mem_univ χ

theorem not_leaf_very_short_shift_unit_cutoff :
    ¬ (type_of% @leaf_very_short_shift_unit_cutoff) := by
  intro hleaf
  have h4 : Thm4.Theorem4Paper := LeanLab.BHP1997.DecompC165b.section3_mean_values
  have h9 : MeanValue132.Lemma9 := LeanLab.BHP1997.DecompC165a.lemma9
  obtain ⟨ω, hω, hz⟩ := leaf_buchstab_model_exists
  let ε : ℝ := 1 / 200000000
  have hε : 0 < ε := by norm_num [ε]
  have hε8 : ε ≤ 1 / 10 ^ 8 := by norm_num [ε]
  have hθ : 0 < 11 / 20 + ε := by norm_num [ε]
  have hcard : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      (((fun (_ _ : ℝ) (q : ℕ) => (∅ : Finset (DirichletCharacter ℂ q))) A x q).card : ℝ) ≤
        C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
    intro A _
    exact ⟨0, fun x _ q _ _ => by simp⟩
  obtain ⟨C, hC⟩ := hleaf h4 h9 (ω := ω) hω hz (B := 0) (ε := ε) (v0 := 0) hε hε8
    (b0 := BlockDiagnostic479.blockFamily ε) (BlockDiagnostic479.blockFamily_divisor_bound ε)
    (BlockDiagnostic479.blockFamily_distribution hθ)
    (E := fun (_ _ : ℝ) (q : ℕ) => (∅ : Finset (DirichletCharacter ℂ q))) hcard 1 one_pos
  have ht : ∀ᶠ x : ℝ in Filter.atTop, 128 * (|C| + 1) < Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop _)
  obtain ⟨x, hxC, hsc, hlogbig⟩ :=
    ((Filter.eventually_ge_atTop C).and
      ((BlockDiagnostic479.block_scales_eventually hθ).and ht)).exists
  obtain ⟨hx0, hL4, hQ2, hQL, hLY⟩ := hsc
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  set Q : ℝ := (sieveQ ε x : ℝ) with hQdef
  set L : ℕ := ⌊x ^ ((11 / 20 + ε) / 2)⌋₊ with hLdef
  have hY : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hQ : (2 : ℝ) ≤ Q := by rw [hQdef]; exact_mod_cast hQ2
  have hQ0 : (0 : ℝ) ≤ Q := by linarith
  have hscale : 0 < Q ^ 2 * Y := by positivity
  have hl := BlockDiagnostic479.block_moment_lower hY hL4 hQ hQL hLY
  have hzlo : ((1 : ℕ) * sieveQ ε x : ℝ) / (6 * Y) ≤ Q / Y := by
    rw [Nat.cast_one, one_mul, ← hQdef]
    apply (div_le_div_iff₀ (by positivity) hY).mpr
    nlinarith
  have hzhi : Q / Y ≤ 6 * ((1 : ℕ) : ℝ) * (sieveQ ε x : ℝ) / Y := by
    rw [Nat.cast_one, ← hQdef]
    apply div_le_div_of_nonneg_right _ hY.le
    nlinarith
  have hzunitlo : sieveQ ε x / Y ≤ Q / Y := by
    rw [← hQdef]
  have hzunithi : Q / Y ≤ 2 * sieveQ ε x / Y := by
    rw [← hQdef]
    apply div_le_div_of_nonneg_right _ hY.le
    linarith
  have hzhalf : Q / Y ≤ 1 / 2 := by
    rw [div_le_iff₀ hY]
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hu := hC x hxC 1 le_rfl (by omega) (by norm_num) (Q / Y)
    hzlo hzhi hzunitlo hzunithi hzhalf
  have hχ : ∀ m : ℕ, (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := by
    intro m
    rw [Subsingleton.elim (m : ZMod 1) 1, map_one]
  simp only [Finset.sdiff_empty, univ_char_one_q8w3v, Finset.sum_singleton, Nat.cast_one, one_mul,
    Complex.ofReal_zero, mul_zero, zero_div, sub_zero, hχ, mul_one] at hu
  change (∫ y in (Y / 2)..(3 * Y),
      ‖Task387.windowSum (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m => (BlockDiagnostic479.blockSign L m : ℂ)) (Q / Y) y‖ ^ 2) ≤
          C * Q ^ 2 * Y * Real.log x ^ (-1 : ℝ) at hu
  have hh : (Q ^ 2 * Y) * (1 / 128 : ℝ) ≤
      (Q ^ 2 * Y) * (C * Real.log x ^ (-1 : ℝ)) := by
    convert hl.trans hu using 1 <;> ring
  have hc : (1 / 128 : ℝ) ≤ C * Real.log x ^ (-1 : ℝ) :=
    (mul_le_mul_iff_right₀ hscale).mp hh
  have hlog : 0 < Real.log x := by nlinarith [abs_nonneg C]
  rw [Real.rpow_neg hlog.le, Real.rpow_one, ← div_eq_mul_inv] at hc
  have hc' := (le_div_iff₀ hlog).mp hc
  nlinarith [hc', hlogbig, abs_nonneg C, le_abs_self C]
