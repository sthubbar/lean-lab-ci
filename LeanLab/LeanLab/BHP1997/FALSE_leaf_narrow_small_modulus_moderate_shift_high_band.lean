import LeanLab.BHP1997.SPLIT_leaf_narrow_small_modulus_moderate_shift

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private lemma safe_block_intervals_disjoint_eighth_z4v9x (a : ℕ) {L : ℕ} (hL : 0 < L) :
    Pairwise (fun i j : ℕ => Disjoint
      (Set.Ioc ((((a + i : ℕ) : ℝ) * L) + 1) ((((a + i : ℕ) : ℝ) * L) + (L : ℝ) / 8))
      (Set.Ioc ((((a + j : ℕ) : ℝ) * L) + 1) ((((a + j : ℕ) : ℝ) * L) + (L : ℝ) / 8))) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have key (i j : ℕ) (hij : i < j) : Disjoint
      (Set.Ioc ((((a + i : ℕ) : ℝ) * L) + 1) ((((a + i : ℕ) : ℝ) * L) + (L : ℝ) / 8))
      (Set.Ioc ((((a + j : ℕ) : ℝ) * L) + 1) ((((a + j : ℕ) : ℝ) * L) + (L : ℝ) / 8)) := by
    have hh : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have hmul := mul_le_mul_of_nonneg_right hh hL0.le
    apply Set.disjoint_left.mpr
    intro y hyi hyj
    have h1 := hyi.2
    have h2 := hyj.1
    push_cast at h1 h2
    nlinarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

private lemma safe_block_window_lower_high_z4v9x {Y Q : ℝ} {L j : ℕ}
    (hY : 0 < Y) (hL : 0 < L) (hQ : 2 ≤ Q)
    (hQL : 8 * Q ≤ (L : ℝ)) (hLY : 16 * (L : ℝ) ≤ Y)
    (hjlo : Y ≤ (j : ℝ) * L)
    (hjhi : (j : ℝ) * L + (L : ℝ) / 2 ≤ 3 * Y / 2)
    {y : ℝ} (hy : y ∈ Set.Icc ((j : ℝ) * L + 1) ((j : ℝ) * L + (L : ℝ) / 8)) :
    2 * Q ≤ ‖Task387.windowSum (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
      (fun m => (BlockDiagnostic479.blockSign L m : ℂ)) (4 * Q / Y) y‖ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hQ0 : 0 ≤ Q := by linarith
  have hyY : Y < y := by linarith [hy.1]
  have hy0 : 0 ≤ y := by linarith
  have hyhi : y ≤ 3 * Y / 2 := by
    have hle : (L : ℝ) / 8 ≤ (L : ℝ) / 2 := by linarith [hL0]
    linarith [hy.2, hjhi]
  have hlenlo : 4 * Q ≤ y * (4 * Q / Y) := by
    rw [← mul_div_assoc, le_div_iff₀ hY]
    nlinarith [mul_le_mul_of_nonneg_right hyY.le hQ0]
  have hlenhi : y * (4 * Q / Y) ≤ 6 * Q := by
    rw [← mul_div_assoc, div_le_iff₀ hY]
    nlinarith [mul_le_mul_of_nonneg_right hyhi hQ0]
  have hu0 : 0 ≤ y + y * (4 * Q / Y) := by positivity
  have huY : y + y * (4 * Q / Y) ≤ 2 * Y := by
    nlinarith [hyhi, hlenhi, hQL, hLY]
  have hblock : y + y * (4 * Q / Y) < ((j + 1 : ℕ) : ℝ) * L := by
    push_cast
    nlinarith [hy.2, hlenhi, hQL]
  have hsupport : Finset.Icc ⌈y⌉₊ ⌊y + y * (4 * Q / Y)⌋₊ ⊆
      Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ := by
    intro m hm
    obtain ⟨hmlo, hmhi⟩ := Finset.mem_Icc.mp hm
    have hym : y ≤ (m : ℝ) := Nat.ceil_le.mp hmlo
    have hmu : (m : ℝ) ≤ y + y * (4 * Q / Y) := (Nat.le_floor_iff hu0).mp hmhi
    refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
    · exact (Nat.floor_lt hY.le).mpr (hyY.trans_le hym)
    · exact (Nat.le_floor_iff (by positivity : 0 ≤ 2 * Y)).mpr (hmu.trans huY)
  have hh := BlockDiagnostic479.block_window_norm_lower (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) hL hy0
    (by positivity : 0 ≤ 4 * Q / Y) hsupport
    (show (j : ℝ) * L ≤ y by linarith [hy.1]) hblock
  linarith

private lemma block_moment_lower_high_z4v9x {Y Q : ℝ} {L : ℕ}
    (hY : 0 < Y) (hL4 : 4 ≤ L) (hQ : 2 ≤ Q)
    (hQL : 8 * Q ≤ (L : ℝ)) (hLY : 16 * (L : ℝ) ≤ Y) :
    Q ^ 2 * Y / 64 ≤
      ∫ y in (Y / 2)..(3 * Y),
        ‖Task387.windowSum (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
          (fun m => (BlockDiagnostic479.blockSign L m : ℂ)) (4 * Q / Y) y‖ ^ 2 := by
  let A : ℕ := ⌈Y / (L : ℝ)⌉₊
  let k : ℕ := ⌊Y / (4 * (L : ℝ))⌋₊
  let a : ℕ → ℝ := fun i => ((A + i : ℕ) : ℝ) * L + 1
  let b : ℕ → ℝ := fun i => ((A + i : ℕ) : ℝ) * L + (L : ℝ) / 8
  let S := Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊
  let F : ℝ → ℝ := fun y =>
    ‖Task387.windowSum S (fun m => (BlockDiagnostic479.blockSign L m : ℂ)) (4 * Q / Y) y‖ ^ 2
  have hL : 0 < L := by omega
  have hi (c d : ℝ) : IntervalIntegrable F MeasureTheory.volume c d :=
    Task308.window_sum_sq_intervalIntegrable S
      (fun m => (BlockDiagnostic479.blockSign L m : ℂ)) (4 * Q / Y) c d
  have hpos (i : ℕ) (hit : i ∈ Finset.range k) :
      Y ≤ ((A + i : ℕ) : ℝ) * L ∧ b i ≤ 3 * Y / 2 := by
    have h := BlockDiagnostic479.safe_block_positions hY hL hLY i (Finset.mem_range.mp hit)
    refine ⟨h.1, ?_⟩
    have hLnn : (0 : ℝ) ≤ (L : ℝ) := by positivity
    dsimp [b]
    nlinarith [h.2, hLnn]
  have hab (i : ℕ) (hit : i ∈ Finset.range k) : a i ≤ b i := by
    dsimp [a, b]
    have hL16 : (16 : ℝ) ≤ (L : ℝ) := by nlinarith [hQL, hQ]
    linarith
  have hsub (i : ℕ) (hit : i ∈ Finset.range k) :
      Set.Ioc (a i) (b i) ⊆ Set.Ioc (Y / 2) (3 * Y) := by
    intro y hy
    have hh := hpos i hit
    have ha : Y + 1 ≤ a i := by dsimp [a]; linarith [hh.1]
    exact ⟨by linarith [hy.1], by linarith [hy.2, hh.2]⟩
  have hlower (i : ℕ) (hit : i ∈ Finset.range k) :
      ((L : ℝ) / 8 - 1) * (4 * Q ^ 2) ≤ ∫ y in (a i)..(b i), F y := by
    have hh := hpos i hit
    have hmono := intervalIntegral.integral_mono_on (hab i hit)
      (intervalIntegrable_const (c := 4 * Q ^ 2)) (hi (a i) (b i)) (fun y hy => ?_)
    · calc
        _ = ∫ _y in (a i)..(b i), 4 * Q ^ 2 := by
          rw [intervalIntegral.integral_const]
          simp only [smul_eq_mul]
          dsimp [a, b]
          ring
        _ ≤ _ := hmono
    · have hhalf := (BlockDiagnostic479.safe_block_positions hY hL hLY i
        (Finset.mem_range.mp hit)).2
      have hn := safe_block_window_lower_high_z4v9x hY hL hQ hQL hLY hh.1 hhalf hy
      have hq0 : 0 ≤ 2 * Q := by linarith
      have hs := pow_le_pow_left₀ hq0 hn 2
      dsimp [F, S]
      nlinarith
  have hd : (↑(Finset.range k) : Set ℕ).Pairwise
      (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i))) := by
    intro i hi j hj hij
    exact safe_block_intervals_disjoint_eighth_z4v9x A hL hij
  have hupper := BlockDiagnostic479.disjoint_interval_integrals_le (Finset.range k) a b
    (show Y / 2 ≤ 3 * Y by linarith) F (hi _ _) (fun y hy => by dsimp [F]; positivity)
      hab hsub hd
  have hsum : (k : ℝ) * ((L : ℝ) / 8 - 1) * (4 * Q ^ 2) ≤
      ∑ i ∈ Finset.range k, ∫ y in (a i)..(b i), F y := by
    calc
      _ = ∑ _i ∈ Finset.range k, ((L : ℝ) / 8 - 1) * (4 * Q ^ 2) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      _ ≤ _ := Finset.sum_le_sum (fun i hit => hlower i hit)
  have hL16 : (16 : ℝ) ≤ (L : ℝ) := by nlinarith [hQL, hQ]
  have hm := BlockDiagnostic479.safe_block_mass_lower hY hL4 hLY
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hfac : ((L : ℝ) / 2 - 1) / 8 ≤ (L : ℝ) / 8 - 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hfac hk0
  have hmass : Y / 256 ≤ (k : ℝ) * ((L : ℝ) / 8 - 1) := by
    have he : (k : ℝ) * (((L : ℝ) / 2 - 1) / 8) =
        ((k : ℝ) * ((L : ℝ) / 2 - 1)) / 8 := by ring
    rw [he] at hmul
    nlinarith [hm, hmul]
  have hm2 := mul_le_mul_of_nonneg_right hmass (show 0 ≤ 4 * Q ^ 2 by positivity)
  calc Q ^ 2 * Y / 64 = (Y / 256) * (4 * Q ^ 2) := by ring
    _ ≤ (k : ℝ) * ((L : ℝ) / 8 - 1) * (4 * Q ^ 2) := by linarith [hm2]
    _ ≤ ∑ i ∈ Finset.range k, ∫ y in (a i)..(b i), F y := hsum
    _ ≤ _ := hupper

private lemma univ_char_one_high_z4v9x :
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

theorem not_leaf_narrow_small_modulus_moderate_shift_high_band :
    ¬ (type_of% @leaf_narrow_small_modulus_moderate_shift_high_band) := by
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
  have hl := block_moment_lower_high_z4v9x hY hL4 hQ hQL hLY
  let z : ℝ := 4 * Q / Y
  have hzlo : ((1 : ℕ) * sieveQ ε x : ℝ) / (6 * Y) ≤ z := by
    dsimp [z]
    rw [Nat.cast_one, one_mul, ← hQdef]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [hQ0, hY]
  have hzup : z ≤ 6 * ((1 : ℕ) : ℝ) * (sieveQ ε x : ℝ) / Y := by
    dsimp [z]
    rw [← hQdef]
    norm_num
    apply (div_le_div_iff₀ (by positivity) hY).mpr
    nlinarith [hQ0, hY]
  have hzm : 2 * sieveQ ε x / Y ≤ z := by
    dsimp [z]
    rw [← hQdef]
    apply div_le_div_of_nonneg_right _ hY.le
    nlinarith [hQ0]
  have hzs : 4 * sieveQ ε x / Y ≤ z := by
    dsimp [z]
    rw [← hQdef]
  have hzhalf : z ≤ 1 / 2 := by
    dsimp [z]
    rw [div_le_iff₀ (show (0 : ℝ) < Y by positivity)]
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
    nlinarith [hQL, hLY]
  have hu := hC x hxC 1 le_rfl (by omega) (by norm_num) z hzlo hzup hzm hzs hzhalf
  have hχ : ∀ m : ℕ, (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := by
    intro m
    rw [Subsingleton.elim (m : ZMod 1) 1, map_one]
  simp only [Finset.sdiff_empty, univ_char_one_high_z4v9x, Finset.sum_singleton, Nat.cast_one, one_mul,
    Complex.ofReal_zero, mul_zero, zero_div, sub_zero, hχ, mul_one] at hu
  change (∫ y in (Y / 2)..(3 * Y),
      ‖Task387.windowSum (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊)
        (fun m => (BlockDiagnostic479.blockSign L m : ℂ)) z y‖ ^ 2) ≤
          C * Q ^ 2 * Y * Real.log x ^ (-1 : ℝ) at hu
  have hz_eq : z = 4 * Q / Y := rfl
  rw [hz_eq] at hu
  have hh : (Q ^ 2 * Y) * (1 / 64 : ℝ) ≤
      (Q ^ 2 * Y) * (C * Real.log x ^ (-1 : ℝ)) := by
    convert hl.trans hu using 1 <;> ring
  have hc : (1 / 64 : ℝ) ≤ C * Real.log x ^ (-1 : ℝ) :=
    (mul_le_mul_iff_right₀ hscale).mp hh
  have hlog : 0 < Real.log x := by nlinarith [abs_nonneg C]
  rw [Real.rpow_neg hlog.le, Real.rpow_one, ← div_eq_mul_inv] at hc
  have hc' := (le_div_iff₀ hlog).mp hc
  nlinarith [hc', hlogbig, abs_nonneg C, le_abs_self C]
