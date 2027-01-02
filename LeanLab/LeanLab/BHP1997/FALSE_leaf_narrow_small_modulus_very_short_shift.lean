import LeanLab.BHP1997.SPLIT_leaf_narrow_small_modulus_short_shift

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private lemma sieveQ_eventually_four_n4k7v {ε : ℝ} (hθ : 0 < 11 / 20 + ε) :
    ∀ᶠ x : ℝ in Filter.atTop, 4 ≤ sieveQ ε x := by
  let γ : ℝ := 1 / 16 - 1 / 10 ^ 5
  have hγ : 0 < γ := by dsimp [γ]; norm_num
  have hp : ∀ᶠ x : ℝ in Filter.atTop, 8 ≤ x ^ ((11 / 20 + ε) * γ) :=
    (tendsto_rpow_atTop (mul_pos hθ hγ)).eventually (Filter.eventually_ge_atTop 8)
  filter_upwards [hp, Filter.eventually_gt_atTop (0 : ℝ)] with x hxp hx
  unfold sieveQ
  apply Nat.le_floor
  have he : (((x ^ (11 / 20 + ε)) ^ (2 * γ)) ^ (1 / 2 : ℝ)) =
      x ^ ((11 / 20 + ε) * γ) := by
    rw [← Real.rpow_mul (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
    congr 1
    ring
  change (4 : ℝ) ≤ (((x ^ (11 / 20 + ε)) ^ (2 * γ)) ^ (1 / 2 : ℝ)) / 2
  rw [he]
  linarith

private lemma safe_block_window_lower_half_n4k7v {Y Q : ℝ} {L j : ℕ}
    (hY : 0 < Y) (hL : 0 < L) (hQ : 4 ≤ Q)
    (hQL : 8 * Q ≤ (L : ℝ)) (hLY : 16 * (L : ℝ) ≤ Y)
    (hjlo : Y ≤ (j : ℝ) * L)
    (hjhi : (j : ℝ) * L + (L : ℝ) / 2 ≤ 3 * Y / 2)
    {y : ℝ} (hy : y ∈ Set.Icc ((j : ℝ) * L + 1) ((j : ℝ) * L + (L : ℝ) / 2)) :
    Q / 4 ≤ ‖Task387.windowSum (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
      (fun m => (BlockDiagnostic479.blockSign L m : ℂ)) (Q / (2 * Y)) y‖ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hQ0 : 0 ≤ Q := by linarith
  have hYR : 128 * Q ≤ Y := by nlinarith
  have hz0 : 0 ≤ Q / (2 * Y) := by positivity
  have hyY : Y < y := by linarith [hy.1]
  have hy0 : 0 ≤ y := by linarith
  have hyhi : y ≤ 3 * Y / 2 := hy.2.trans hjhi
  have hlenlo : Q / 2 ≤ y * (Q / (2 * Y)) := by
    rw [← mul_div_assoc, le_div_iff₀ (show (0 : ℝ) < 2 * Y by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hyY.le hQ0]
  have hlenhi : y * (Q / (2 * Y)) ≤ 3 * Q / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ (show (0 : ℝ) < 2 * Y by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hyhi hQ0]
  have hu0 : 0 ≤ y + y * (Q / (2 * Y)) := by positivity
  have huY : y + y * (Q / (2 * Y)) ≤ 2 * Y := by nlinarith [hyhi, hlenhi, hYR]
  have hblock : y + y * (Q / (2 * Y)) < ((j + 1 : ℕ) : ℝ) * L := by
    push_cast
    nlinarith [hy.2, hlenhi, hQL]
  have hsupport : Finset.Icc ⌈y⌉₊ ⌊y + y * (Q / (2 * Y))⌋₊ ⊆
      Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ := by
    intro m hm
    obtain ⟨hmlo, hmhi⟩ := Finset.mem_Icc.mp hm
    have hym : y ≤ (m : ℝ) := Nat.ceil_le.mp hmlo
    have hmu : (m : ℝ) ≤ y + y * (Q / (2 * Y)) := (Nat.le_floor_iff hu0).mp hmhi
    refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
    · exact (Nat.floor_lt hY.le).mpr (hyY.trans_le hym)
    · exact (Nat.le_floor_iff (by positivity : 0 ≤ 2 * Y)).mpr (hmu.trans huY)
  have hh := BlockDiagnostic479.block_window_norm_lower (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) hL hy0 hz0
    hsupport (show (j : ℝ) * L ≤ y by linarith [hy.1]) hblock
  linarith

private lemma block_moment_lower_half_n4k7v {Y Q : ℝ} {L : ℕ}
    (hY : 0 < Y) (hL4 : 4 ≤ L) (hQ : 4 ≤ Q)
    (hQL : 8 * Q ≤ (L : ℝ)) (hLY : 16 * (L : ℝ) ≤ Y) :
    Q ^ 2 * Y / 512 ≤
      ∫ y in (Y / 2)..(3 * Y),
        ‖Task387.windowSum (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
          (fun m => (BlockDiagnostic479.blockSign L m : ℂ)) (Q / (2 * Y)) y‖ ^ 2 := by
  let A : ℕ := ⌈Y / (L : ℝ)⌉₊
  let k : ℕ := ⌊Y / (4 * (L : ℝ))⌋₊
  let a : ℕ → ℝ := fun i => ((A + i : ℕ) : ℝ) * L + 1
  let b : ℕ → ℝ := fun i => ((A + i : ℕ) : ℝ) * L + (L : ℝ) / 2
  let S := Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊
  let F : ℝ → ℝ := fun y =>
    ‖Task387.windowSum S (fun m => (BlockDiagnostic479.blockSign L m : ℂ)) (Q / (2 * Y)) y‖ ^ 2
  have hL : 0 < L := by omega
  have hi (c d : ℝ) : IntervalIntegrable F MeasureTheory.volume c d :=
    Task308.window_sum_sq_intervalIntegrable S
      (fun m => (BlockDiagnostic479.blockSign L m : ℂ)) (Q / (2 * Y)) c d
  have hpos (i : ℕ) (hit : i ∈ Finset.range k) :
      Y ≤ ((A + i : ℕ) : ℝ) * L ∧ b i ≤ 3 * Y / 2 :=
    BlockDiagnostic479.safe_block_positions hY hL hLY i (Finset.mem_range.mp hit)
  have hab (i : ℕ) (hit : i ∈ Finset.range k) : a i ≤ b i := by
    dsimp [a, b]
    linarith
  have hsub (i : ℕ) (hit : i ∈ Finset.range k) :
      Set.Ioc (a i) (b i) ⊆ Set.Ioc (Y / 2) (3 * Y) := by
    intro y hy
    have hh := hpos i hit
    have ha : Y + 1 ≤ a i := by dsimp [a]; linarith [hh.1]
    exact ⟨by linarith [hy.1], by linarith [hy.2, hh.2]⟩
  have hlower (i : ℕ) (hit : i ∈ Finset.range k) :
      ((L : ℝ) / 2 - 1) * (Q ^ 2 / 16) ≤ ∫ y in (a i)..(b i), F y := by
    have hh := hpos i hit
    have hmono := intervalIntegral.integral_mono_on (hab i hit)
      (intervalIntegrable_const (c := Q ^ 2 / 16)) (hi (a i) (b i)) (fun y hy => ?_)
    · calc
        _ = ∫ _y in (a i)..(b i), Q ^ 2 / 16 := by
          rw [intervalIntegral.integral_const]
          simp only [smul_eq_mul]
          dsimp [a, b]
          ring
        _ ≤ _ := hmono
    · have hn := safe_block_window_lower_half_n4k7v hY hL hQ hQL hLY hh.1 hh.2 hy
      have hq0 : 0 ≤ Q / 4 := by linarith
      have hs := pow_le_pow_left₀ hq0 hn 2
      dsimp [F, S]
      nlinarith
  have hd : (↑(Finset.range k) : Set ℕ).Pairwise
      (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i))) := by
    intro i hi j hj hij
    exact BlockDiagnostic479.safe_block_intervals_disjoint A hL hij
  have hupper := BlockDiagnostic479.disjoint_interval_integrals_le (Finset.range k) a b
    (show Y / 2 ≤ 3 * Y by linarith) F (hi _ _) (fun y hy => by dsimp [F]; positivity)
      hab hsub hd
  have hsum : (k : ℝ) * ((L : ℝ) / 2 - 1) * (Q ^ 2 / 16) ≤
      ∑ i ∈ Finset.range k, ∫ y in (a i)..(b i), F y := by
    calc
      _ = ∑ _i ∈ Finset.range k, ((L : ℝ) / 2 - 1) * (Q ^ 2 / 16) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      _ ≤ _ := Finset.sum_le_sum (fun i hit => hlower i hit)
  have hm := mul_le_mul_of_nonneg_right (BlockDiagnostic479.safe_block_mass_lower hY hL4 hLY)
    (show 0 ≤ Q ^ 2 / 16 by positivity)
  calc Q ^ 2 * Y / 512 = (Y / 32) * (Q ^ 2 / 16) := by ring
    _ ≤ (k : ℝ) * ((L : ℝ) / 2 - 1) * (Q ^ 2 / 16) := hm
    _ ≤ ∑ i ∈ Finset.range k, ∫ y in (a i)..(b i), F y := hsum
    _ ≤ _ := hupper

private lemma univ_char_one_n4k7v :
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

theorem not_leaf_narrow_small_modulus_very_short_shift :
    ¬ (type_of% @leaf_narrow_small_modulus_very_short_shift) := by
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
  have ht : ∀ᶠ x : ℝ in Filter.atTop, 512 * (|C| + 1) < Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop _)
  obtain ⟨x, hxC, hsc, hlogbig, hQ4x⟩ :=
    ((Filter.eventually_ge_atTop C).and
      ((BlockDiagnostic479.block_scales_eventually hθ).and
        (ht.and (sieveQ_eventually_four_n4k7v hθ)))).exists
  obtain ⟨hx0, hL4, hQ2, hQL, hLY⟩ := hsc
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  set Q : ℝ := (sieveQ ε x : ℝ) with hQdef
  set L : ℕ := ⌊x ^ ((11 / 20 + ε) / 2)⌋₊ with hLdef
  have hY : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hQ : (4 : ℝ) ≤ Q := by rw [hQdef]; exact_mod_cast hQ4x
  have hQ0 : (0 : ℝ) ≤ Q := by linarith
  have hscale : 0 < Q ^ 2 * Y := by positivity
  have hl := block_moment_lower_half_n4k7v hY hL4 hQ hQL hLY
  have hzlo : ((1 : ℕ) * sieveQ ε x : ℝ) / (6 * Y) ≤ Q / (2 * Y) := by
    rw [Nat.cast_one, one_mul, ← hQdef]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [hQ0, hY]
  have hzhi : Q / (2 * Y) ≤ 6 * ((1 : ℕ) : ℝ) * (sieveQ ε x : ℝ) / Y := by
    rw [← hQdef]
    norm_num
    rw [div_le_div_iff₀ (by positivity) hY]
    nlinarith [hQ0, hY]
  have hzt : Q / (2 * Y) ≤ 2 * sieveQ ε x / Y := by
    have hEq1 : Q / (2 * Y) = (Q / 2) / Y := by ring
    have hEq2 : 2 * sieveQ ε x / Y = (2 * Q) / Y := by rw [← hQdef]
    rw [hEq1, hEq2]
    apply div_le_div_of_nonneg_right _ hY.le
    nlinarith [hQ0]
  have hzhalf : Q / (2 * Y) ≤ 1 / 2 := by
    rw [div_le_iff₀ (show (0 : ℝ) < 2 * Y by positivity)]
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
    nlinarith [hQL, hLY]
  have hu := hC x hxC 1 le_rfl (by omega) (by norm_num) (Q / (2 * Y))
    hzlo hzhi hzt hzhalf
  have hχ : ∀ m : ℕ, (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := by
    intro m
    rw [Subsingleton.elim (m : ZMod 1) 1, map_one]
  simp only [Finset.sdiff_empty, univ_char_one_n4k7v, Finset.sum_singleton, Nat.cast_one, one_mul,
    Complex.ofReal_zero, mul_zero, zero_div, sub_zero, hχ, mul_one] at hu
  change (∫ y in (Y / 2)..(3 * Y),
      ‖Task387.windowSum (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m => (BlockDiagnostic479.blockSign L m : ℂ)) (Q / (2 * Y)) y‖ ^ 2) ≤
          C * Q ^ 2 * Y * Real.log x ^ (-1 : ℝ) at hu
  have hh : (Q ^ 2 * Y) * (1 / 512 : ℝ) ≤
      (Q ^ 2 * Y) * (C * Real.log x ^ (-1 : ℝ)) := by
    convert hl.trans hu using 1 <;> ring
  have hc : (1 / 512 : ℝ) ≤ C * Real.log x ^ (-1 : ℝ) :=
    (mul_le_mul_iff_right₀ hscale).mp hh
  have hlog : 0 < Real.log x := by nlinarith [abs_nonneg C]
  rw [Real.rpow_neg hlog.le, Real.rpow_one, ← div_eq_mul_inv] at hc
  have hc' := (le_div_iff₀ hlog).mp hc
  nlinarith [hc', hlogbig, abs_nonneg C, le_abs_self C]
