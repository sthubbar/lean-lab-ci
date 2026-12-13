import LeanLab.KumchevLiu2007.SPLIT_left_half_middle_H_quarters
import LeanLab.KumchevLiu2007.SPLIT_left_half_quarter_edge
/-
Kumchev and Liu 2007, P0088, page 11 Lemma 3.4 as applied on page 15. Reduction of
SixthSplit.quarter_piece_bound: substitution s = t + iH/4, split of [Y/4, 2Y] at Y/2 and Y,
the piece above Y empty, and the piece x = Y/4 from Lemma 3.4 at B - 1, all PROVED here,
CONDITIONAL ON the upstream leaves of Lemma 3.4. One LEAF: the piece x = Y/2, where the window
runs past Y and the square window truncates the sum. burst-20261211 S5 K1-p5.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 1000000 in
/-- Formerly a LEAF, class MEDIUM; PROVED in burst-20261212 S1, CONDITIONAL ON the LEAF
quarter_piece_edge and the upstream leaves of Lemma 3.4. P0088 page 11 Lemma 3.4,
Split1122KLLemma34M1.lemma34_unit_coefficient at B - 1, with x = Y/2, y = H/4,
Y/4 < H < Y: on [Y/2, Y - H/4] the square window m^2 < Y adds no condition, window_filter_eq,
off the one point Y - H/4, and the integral is at most the Lemma 3.4 integral over [Y/2, Y];
on [Y - H/4, Y] the window is cut at m^2 < Y, the LEAF quarter_piece_edge. AI wrote the Lean code. -/
theorem quarter_piece_upper (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ s in (windowY X ε / 2)..(2 * (windowY X ε / 2)),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => s < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ s + H / 4),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B1, hB1, hlem⟩ := Split1122KLLemma34M1.lemma34_unit_coefficient A hA
  obtain ⟨Be, hBe, hedge⟩ := quarter_piece_edge A hA
  refine ⟨max (B1 + 1) Be, lt_of_lt_of_le hBe (le_max_right _ _), fun B hB ε hε => ?_⟩
  have hB1' : B1 + 1 ≤ B := (le_max_left _ _).trans hB
  have hBe' : Be ≤ B := (le_max_right _ _).trans hB
  have hB' : B1 ≤ B - 1 := by linarith
  have hB'pos : 0 < B - 1 := by linarith
  obtain ⟨Ce, Xe, hCe, hXe, ke⟩ := hedge B hBe' ε hε
  by_cases hε' : ε ≤ 11 / 36
  · obtain ⟨C, x0, hC, hL⟩ := hlem (B - 1) hB'
    obtain ⟨X1, hX1, hbig⟩ := Split1122KLLemma34M1.block_large_X (B - 1) ε x0 hB'pos hε
      (by linarith)
    refine ⟨C * 2 ^ A + Ce, max (max X1 ((16 : ℝ) ^ 24)) Xe, by positivity,
      le_max_of_le_right hXe, ?_⟩
    intro X H hX hH hHU hlo hhi α q a hcop hqP hqQ hclose z hz2 hz
    have hXe' : Xe ≤ X := (le_max_right _ _).trans hX
    have hX' : max X1 ((16 : ℝ) ^ 24) ≤ X := (le_max_left _ _).trans hX
    have hXa : X1 ≤ X := (le_max_left _ _).trans hX'
    have hXb : (16 : ℝ) ^ 24 ≤ X := (le_max_right _ _).trans hX'
    have he := ke X H hXe' hH hHU hlo hhi α q a hcop hqP hqQ hclose z hz2 hz
    obtain ⟨hL1, hP2, hgap, hhalf, hx0⟩ := hbig X hXa
    have hX2 : 2 ≤ X := hX1.trans hXa
    have hX0 : 0 < X := by linarith
    have hX1' : 1 ≤ X := by linarith
    have h16 : 16 ≤ X ^ ((24 : ℕ)⁻¹ : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hXb (by positivity : (0:ℝ) ≤ ((24 : ℕ)⁻¹ : ℝ))
      rwa [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at this
    have hL4 : 4 ≤ Real.log X := by
      have h1 := Real.log_le_log (by positivity) hXb
      rw [Real.log_pow] at h1
      have h2 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_gt_d9
      push_cast at h1
      linarith
    set L := Real.log X with hLdef
    set Y := windowY X ε with hYdef
    have hYeq : Y = X ^ (7 / 12 + ε / 2) := rfl
    have hY0 : 0 < Y := Real.rpow_pos_of_pos hX0 _
    have hY712 : X ^ (7 / 12 : ℝ) ≤ Y := Real.rpow_le_rpow_of_exponent_le hX1' (by linarith)
    have hH0 : 0 < H := by linarith
    have hH4 : X ^ (7 / 18 + ε) ≤ H / 4 := by
      have e1 : X ^ (7 / 18 + ε) * 16 ≤ X ^ (7 / 18 + ε) * X ^ ((24 : ℕ)⁻¹ : ℝ) :=
        mul_le_mul_of_nonneg_left h16 (Real.rpow_nonneg hX0.le _)
      have e2 : X ^ (7 / 18 + ε) * X ^ ((24 : ℕ)⁻¹ : ℝ) ≤ Y := by
        rw [← Real.rpow_add hX0, hYeq]
        exact Real.rpow_le_rpow_of_exponent_le hX1' (by push_cast; linarith)
      linarith
    have hLB : L ^ B = L * L ^ (B - 1) := by
      rw [← Real.rpow_one_add' (by linarith) (by linarith)]
      · congr 1; ring
    have hLB1 : 0 < L ^ (B - 1) := Real.rpow_pos_of_pos (by linarith) _
    have hPB' : 4 * L ^ (B - 1) ≤ L ^ B := by rw [hLB]; nlinarith
    have hPle : L ^ (B - 1) ≤ L ^ B := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hqP' : L ^ (B - 1) < (q : ℝ) := lt_of_le_of_lt hPle hqP
    have hdiv : H / L ^ B ≤ H / 4 / L ^ (B - 1) := by
      rw [div_div, div_le_div_iff₀ (by linarith) (by positivity)]
      exact mul_le_mul_of_nonneg_left hPB' hH0.le
    have hqQ' : (q : ℝ) ≤ H / 4 / L ^ (B - 1) := hqQ.trans hdiv
    have hq0 : (0 : ℝ) < q := by linarith
    have hclose' : |(q : ℝ) * ((a : ℝ) / q) - a| < (H / 4 / L ^ (B - 1))⁻¹ := by
      rw [mul_div_cancel₀ _ hq0.ne', sub_self, abs_zero]
      exact inv_pos.mpr (div_pos (by linarith) hLB1)
    obtain ⟨hsx, hHx, hq1, hq2, -, hzz, hlx0, hlogx⟩ :=
      block_hyps_quarter (B - 1) ε X (H / 4) (Y / 2) z ((a : ℝ) / q) q a hB'pos hε (by linarith)
        hX2 hL1 hP2 hgap hhalf hH4 (by linarith) hqP' hqQ' hclose' hz (by linarith) (by linarith)
    have hdir : |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 :=
      Split1122KLLemma34M1.dirichlet_close (L ^ B) H α q a hH0 hq0
        (by rwa [le_div_iff₀ (by linarith)] at hqQ) hclose
    have hmain := hL (Y / 2) (H / 4) (by linarith) hsx hHx α q a hcop hq1 hq2 hdir
      z hz2.le hzz
    set f : ℝ → ℝ := fun s => ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => s < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ s + H / 4),
      roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2 with hf
    set g : ℝ → ℝ := fun s => ‖∑ m ∈ (Finset.range (⌊Real.sqrt (3 * (Y / 2))⌋₊ + 1)).filter
        (fun m : ℕ => s < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ s + H / 4),
      roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2 with hg
    have hfi : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v =>
      Eq33RouteD.short_sum_sq_intervalIntegrable _ _ (H / 4) u v
    have hgi : ∀ u v : ℝ, IntervalIntegrable g volume u v := fun u v =>
      Eq33RouteD.short_sum_sq_intervalIntegrable _ _ (H / 4) u v
    have hsplit : (∫ s in (Y / 2)..(2 * (Y / 2)), f s) =
        (∫ s in (Y / 2)..(Y - H / 4), f s) + ∫ s in (Y - H / 4)..Y, f s := by
      rw [show 2 * (Y / 2) = Y by ring,
        intervalIntegral.integral_add_adjacent_intervals (hfi _ _) (hfi _ _)]
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ Y - H / 4 := by
      have h0 : (volume : Measure ℝ) {Y - H / 4} = 0 := measure_singleton _
      rw [ae_iff]
      simp [h0]
    have hint : (∫ s in (Y / 2)..(Y - H / 4), f s) = ∫ s in (Y / 2)..(Y - H / 4), g s := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hne] with t ht hmem
      rw [Set.uIoc_of_le (by linarith)] at hmem
      have htlt : t < Y - H / 4 := lt_of_le_of_ne hmem.2 ht
      simp only [hf, hg]
      rw [Split1122KLLemma34M1.window_filter_eq Y (Y / 2) t (H / 4) (by linarith) hmem.1.le
        (by linarith) (by linarith) (by linarith)]
    have hmono : (∫ s in (Y / 2)..(Y - H / 4), g s) ≤ ∫ s in (Y / 2)..(2 * (Y / 2)), g s := by
      apply intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      · exact Filter.Eventually.of_forall fun s => by positivity
      · exact hgi _ _
    have hconv := Split1122KLLemma34M1.log_saving_conv C (H / 4) _ _ A hC.le hA
      (by linarith) hlx0 hlogx
    have hLA : 0 < L ^ A := Real.rpow_pos_of_pos (by linarith) A
    have hsq : (H / 4) ^ 2 ≤ H ^ 2 := by
      have e : (H / 4) ^ 2 = H ^ 2 / 16 := by ring
      rw [e]; linarith [sq_nonneg H]
    have hfin : C * 2 ^ A * (H / 4) ^ 2 / L ^ A ≤ C * 2 ^ A * H ^ 2 / L ^ A := by
      rw [div_le_div_iff_of_pos_right hLA]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hsum : (C * 2 ^ A + Ce) * H ^ 2 / L ^ A =
        C * 2 ^ A * H ^ 2 / L ^ A + Ce * H ^ 2 / L ^ A := by ring
    rw [hsplit, hint, hsum]
    have h1 := hmono.trans (hmain.trans (hconv.trans hfin))
    linarith
  · refine ⟨1, 2, one_pos, le_rfl, ?_⟩
    intro X H hX hH hHU _ _ α q a hcop hqP hqQ hclose z hz hzY
    exfalso
    have hlt : X ^ (1 - ε) < X ^ (7 / 18 + ε) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
    linarith

/-- PROVED from Split1122KLLemma34M1.lemma34_unit_coefficient at B - 1 with x = Y/4,
y = H/4: q <= H/P gives q <= y (log X)^(-(B-1)) once log X >= 4. AI wrote the Lean code. -/
theorem quarter_piece_lower (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ s in (windowY X ε / 4)..(2 * (windowY X ε / 4)),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => s < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ s + H / 4),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B1, hB1, hlem⟩ := Split1122KLLemma34M1.lemma34_unit_coefficient A hA
  refine ⟨B1 + 1, by linarith, fun B hB ε hε => ?_⟩
  have hB' : B1 ≤ B - 1 := by linarith
  have hB'pos : 0 < B - 1 := by linarith
  by_cases hε' : ε ≤ 11 / 36
  · obtain ⟨C, x0, hC, hL⟩ := hlem (B - 1) hB'
    obtain ⟨X1, hX1, hbig⟩ := Split1122KLLemma34M1.block_large_X (B - 1) ε x0 hB'pos hε
      (by linarith)
    refine ⟨C * 2 ^ A * 1, max X1 ((16 : ℝ) ^ 24), by positivity, le_max_of_le_left hX1, ?_⟩
    intro X H hX hH hHU hlo hhi α q a hcop hqP hqQ hclose z hz2 hz
    have hXa : X1 ≤ X := (le_max_left _ _).trans hX
    have hXb : (16 : ℝ) ^ 24 ≤ X := (le_max_right _ _).trans hX
    obtain ⟨hL1, hP2, hgap, hhalf, hx0⟩ := hbig X hXa
    have hX2 : 2 ≤ X := hX1.trans hXa
    have hX0 : 0 < X := by linarith
    have hX1' : 1 ≤ X := by linarith
    have h16 : 16 ≤ X ^ ((24 : ℕ)⁻¹ : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hXb (by positivity : (0:ℝ) ≤ ((24 : ℕ)⁻¹ : ℝ))
      rwa [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at this
    have hL4 : 4 ≤ Real.log X := by
      have h1 := Real.log_le_log (by positivity) hXb
      rw [Real.log_pow] at h1
      have h2 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_gt_d9
      push_cast at h1
      linarith
    set L := Real.log X with hLdef
    set Y := windowY X ε with hYdef
    have hYeq : Y = X ^ (7 / 12 + ε / 2) := rfl
    have hY0 : 0 < Y := Real.rpow_pos_of_pos hX0 _
    have hY712 : X ^ (7 / 12 : ℝ) ≤ Y := Real.rpow_le_rpow_of_exponent_le hX1' (by linarith)
    have hH0 : 0 < H := by linarith
    have hH4 : X ^ (7 / 18 + ε) ≤ H / 4 := by
      have e1 : X ^ (7 / 18 + ε) * 16 ≤ X ^ (7 / 18 + ε) * X ^ ((24 : ℕ)⁻¹ : ℝ) :=
        mul_le_mul_of_nonneg_left h16 (Real.rpow_nonneg hX0.le _)
      have e2 : X ^ (7 / 18 + ε) * X ^ ((24 : ℕ)⁻¹ : ℝ) ≤ Y := by
        rw [← Real.rpow_add hX0, hYeq]
        exact Real.rpow_le_rpow_of_exponent_le hX1' (by push_cast; linarith)
      linarith
    have hLB : L ^ B = L * L ^ (B - 1) := by
      rw [← Real.rpow_one_add' (by linarith) (by linarith)]
      · congr 1; ring
    have hLB1 : 0 < L ^ (B - 1) := Real.rpow_pos_of_pos (by linarith) _
    have hPB' : 4 * L ^ (B - 1) ≤ L ^ B := by rw [hLB]; nlinarith
    have hPle : L ^ (B - 1) ≤ L ^ B := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hqP' : L ^ (B - 1) < (q : ℝ) := lt_of_le_of_lt hPle hqP
    have hdiv : H / L ^ B ≤ H / 4 / L ^ (B - 1) := by
      rw [div_div, div_le_div_iff₀ (by linarith) (by positivity)]
      exact mul_le_mul_of_nonneg_left hPB' hH0.le
    have hqQ' : (q : ℝ) ≤ H / 4 / L ^ (B - 1) := hqQ.trans hdiv
    have hq0 : (0 : ℝ) < q := by linarith
    have hclose' : |(q : ℝ) * ((a : ℝ) / q) - a| < (H / 4 / L ^ (B - 1))⁻¹ := by
      rw [mul_div_cancel₀ _ hq0.ne', sub_self, abs_zero]
      exact inv_pos.mpr (div_pos (by linarith) hLB1)
    obtain ⟨hsx, hHx, hq1, hq2, -, hzz, hlx0, hlogx⟩ :=
      block_hyps_quarter (B - 1) ε X (H / 4) (Y / 4) z ((a : ℝ) / q) q a hB'pos hε (by linarith)
        hX2 hL1 hP2 hgap hhalf hH4 (by linarith) hqP' hqQ' hclose' hz le_rfl (by linarith)
    have hdir : |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 :=
      Split1122KLLemma34M1.dirichlet_close (L ^ B) H α q a hH0 hq0
        (by rwa [le_div_iff₀ (by linarith)] at hqQ) hclose
    have hmain := hL (Y / 4) (H / 4) (by linarith) hsx hHx α q a hcop hq1 hq2 hdir
      z hz2.le hzz
    have hcongr : (∫ s in (Y / 4)..(2 * (Y / 4)),
        ‖∑ m ∈ (squareWindow Y).filter
            (fun m : ℕ => s < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ s + H / 4),
          roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) =
        ∫ s in (Y / 4)..(2 * (Y / 4)),
        ‖∑ m ∈ (Finset.range (⌊Real.sqrt (3 * (Y / 4))⌋₊ + 1)).filter
            (fun m : ℕ => s < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ s + H / 4),
          roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      simp only
      rw [Split1122KLLemma34M1.window_filter_eq Y (Y / 4) t (H / 4) le_rfl ht.1
        ht.2 hHx (by linarith [ht.2])]
    rw [hcongr]
    refine hmain.trans ((Split1122KLLemma34M1.log_saving_conv C (H / 4) _ _ A hC.le hA
      (by linarith) hlx0 hlogx).trans ?_)
    have hLA : 0 < L ^ A := Real.rpow_pos_of_pos (by linarith) A
    rw [div_le_div_iff_of_pos_right hLA]
    have : (0 : ℝ) ≤ C * 2 ^ A := by positivity
    have h16 : (H / 4) ^ 2 ≤ H ^ 2 := by
      have : (H / 4) ^ 2 = H ^ 2 / 16 := by ring
      rw [this]; linarith [sq_nonneg H]
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left h16 this
  · refine ⟨1, 2, one_pos, le_rfl, ?_⟩
    intro X H hX hH hHU _ _ α q a hcop hqP hqQ hclose z hz hzY
    exfalso
    have hlt : X ^ (1 - ε) < X ^ (7 / 18 + ε) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
    linarith

/-- PROVED from quarter_piece_lower and the LEAF quarter_piece_upper: the range [Y/4 + iH/4, Y/2 + iH/4] lies in
[Y/4, 2Y], which splits at Y/2 and Y; above Y the square window filter is empty. -/
theorem quarter_piece_shifted (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        ∀ i ∈ Finset.range 4,
        (∫ s in (windowY X ε / 4 + (i : ℝ) * (H / 4))..(windowY X ε / 2 + (i : ℝ) * (H / 4)),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => s < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ s + H / 4),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨Ba, hBa, hpa⟩ := quarter_piece_lower A hA
  obtain ⟨Bb, hBb, hpb⟩ := quarter_piece_upper A hA
  refine ⟨max Ba Bb, lt_max_of_lt_left hBa, fun B hB ε hε => ?_⟩
  obtain ⟨Ca, Xa, hCa, hXa, ka⟩ := hpa B ((le_max_left _ _).trans hB) ε hε
  obtain ⟨Cb, Xb, hCb, hXb, kb⟩ := hpb B ((le_max_right _ _).trans hB) ε hε
  refine ⟨Ca + Cb, max Xa Xb, by positivity, le_max_of_le_left hXa, ?_⟩
  intro X H hX hH hHU hlo hhi α q a hcop hqP hqQ hclose z hz hzY i hi
  have hX2 : 2 ≤ X := hXa.trans ((le_max_left _ _).trans hX)
  set Y := windowY X ε with hYdef
  have hY0 : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hi4 : (i : ℝ) ≤ 3 := by
    have : i ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact_mod_cast this
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hH0 : 0 ≤ H := by linarith
  have hc0 : 0 ≤ (i : ℝ) * (H / 4) := by positivity
  have hc1 : (i : ℝ) * (H / 4) ≤ 3 * Y / 4 := by nlinarith
  set f : ℝ → ℝ := fun s => ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => s < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ s + H / 4),
    roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2 with hf
  have hfi : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v =>
    Eq33RouteD.short_sum_sq_intervalIntegrable _ _ (H / 4) u v
  have h1 : (∫ s in (Y / 4 + (i : ℝ) * (H / 4))..(Y / 2 + (i : ℝ) * (H / 4)), f s) ≤
      ∫ s in (Y / 4)..(2 * Y), f s := by
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    · exact Filter.Eventually.of_forall fun s => by positivity
    · exact hfi _ _
  have hzero : (∫ s in Y..(2 * Y), f s) = 0 := by
    have : (∫ s in Y..(2 * Y), f s) = ∫ s in Y..(2 * Y), (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      simp only [hf]
      rw [Finset.filter_false_of_mem]
      · simp
      · intro m hm
        unfold squareWindow at hm
        rw [Finset.mem_filter] at hm
        have h2 : (m : ℝ) ^ 2 < Y := (Real.lt_sqrt (Nat.cast_nonneg m)).mp hm.2.2
        intro h
        linarith [h.1, hs.1]
    rw [this]; simp
  have hsplit : (∫ s in (Y / 4)..(2 * Y), f s) =
      (∫ s in (Y / 4)..(2 * (Y / 4)), f s) + (∫ s in (Y / 2)..(2 * (Y / 2)), f s) +
        ∫ s in Y..(2 * Y), f s := by
    rw [show 2 * (Y / 4) = Y / 2 by ring, show 2 * (Y / 2) = Y by ring,
      intervalIntegral.integral_add_adjacent_intervals (hfi _ _) (hfi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hfi _ _) (hfi _ _)]
  have e1 := ka X H ((le_max_left _ _).trans hX) hH hHU hlo hhi α q a hcop hqP hqQ hclose z hz hzY
  have e2 := kb X H ((le_max_right _ _).trans hX) hH hHU hlo hhi α q a hcop hqP hqQ hclose z hz hzY
  have : (Ca + Cb) * H ^ 2 / Real.log X ^ A =
      Ca * H ^ 2 / Real.log X ^ A + Cb * H ^ 2 / Real.log X ^ A := by ring
  rw [this]
  calc _ ≤ ∫ s in (Y / 4)..(2 * Y), f s := h1
    _ ≤ _ := by rw [hsplit, hzero]; linarith

/-- PROVED from quarter_piece_shifted, itself PROVED from the LEAF quarter_piece_on_range,
by the substitution s = t + iH/4, intervalIntegral.integral_comp_add_right. AI wrote the Lean code. -/
theorem quarter_piece_bound_proved (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        ∀ i ∈ Finset.range 4,
        (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t + (i : ℝ) * (H / 4) < (m : ℝ) ^ 2 ∧
                (m : ℝ) ^ 2 ≤ t + (i : ℝ) * (H / 4) + H / 4),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, hp⟩ := quarter_piece_shifted A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := hp B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hH hHU hlo hhi α q a hcop hqP hqQ hclose z hz hzY i hi
  have h := k X H hX hH hHU hlo hhi α q a hcop hqP hqQ hclose z hz hzY i hi
  rw [intervalIntegral.integral_comp_add_right (fun s : ℝ =>
    ‖∑ m ∈ (squareWindow (windowY X ε)).filter
        (fun m : ℕ => s < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ s + H / 4),
      roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2)
    ((i : ℝ) * (H / 4))]
  exact h

example : type_of% @quarter_piece_bound_proved = type_of% @quarter_piece_bound := rfl

end LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit

#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.quarter_piece_bound_proved
#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.quarter_piece_lower
#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.quarter_piece_shifted
#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.quarter_piece_upper
