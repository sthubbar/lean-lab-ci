import LeanLab.KumchevLiu2007.SPLIT_sixth_root_quarters_by_H

/-!
SPLIT of SixthQuartersByH1122.leaf_left_half_middle_H, P0088 page 11 Lemma 3.4 applied
on page 15, by sub ranges of H against Y = windowY X ε, P = (log X)^B:
* Y P^(-4) < H <= Y/4: Lemma 3.4 with x = Y/4, y = H, inside y <= x. PROVED
  here from Split1122KLLemma34M1.lemma34_unit_coefficient, itself still open upstream.
* Y/4 < H < Y: y = H exceeds x = Y/4. LEAF.
* Y <= H < Y (log X)^(A/2): the window t to t + H covers every square of the
  square window above t, so the short sum is the fixed tail sum; reduced here, PROVED,
  to a LEAF on the tail sum.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- PROVED. Split1122KLLemma34M1.block_hyps with its hypothesis H <= Y P^(-4) replaced
by X^(7/18+ε) <= H and H <= Y/4: the hypotheses of P0088 page 11 Lemma 3.4 with
x between Y/4 and Y, y = H. -/
theorem block_hyps_quarter (B ε X H x z α : ℝ) (q : ℕ) (a : ℤ) (hB : 0 < B) (hε : 0 < ε)
    (hε' : ε ≤ 7 / 18) (hX2 : 2 ≤ X)
    (hL1 : 1 ≤ Real.log X) (hP2 : 2 ≤ Real.log X ^ B)
    (hgap : Real.log X ^ (6 * B) ≤ X ^ (ε * (3 / 8 - ε / 4)))
    (hhalf : 4 * X ^ (1 / 2 : ℝ) ≤ X ^ (7 / 12 : ℝ))
    (hlo0 : X ^ (7 / 18 + ε) ≤ H) (hHY4 : H ≤ windowY X ε / 4)
    (hqP : Real.log X ^ B < (q : ℝ)) (hqQ : (q : ℝ) ≤ H / Real.log X ^ B)
    (hclose : |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹)
    (hz : z ≤ windowY X ε ^ (1 / 6 + ε / 2))
    (hx1 : windowY X ε / 4 ≤ x) (hx2 : x ≤ windowY X ε) :
    Real.sqrt x ≤ H ∧ H ≤ x ∧ Real.log x ^ B ≤ (q : ℝ) ∧ (q : ℝ) ≤ H / Real.log x ^ B ∧
      |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 ∧
      z ≤ H / Real.sqrt x / Real.log x ^ (2 * B) ∧
      0 < Real.log x ∧ Real.log X ≤ 2 * Real.log x := by
  set L := Real.log X with hLdef
  set P := L ^ B with hPdef
  set Y := windowY X ε with hYdef
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hP0 : 0 < P := by linarith
  have hP4 : 0 < P ^ 4 := by positivity
  have hP4one : 1 ≤ P ^ 4 := one_le_pow₀ (by linarith)
  have hH0' : 0 ≤ H := (Real.rpow_nonneg (by linarith) _).trans hlo0
  have hlo' : X ^ (7 / 18 + ε) ≤ H * P ^ 4 :=
    hlo0.trans (le_mul_of_one_le_right hH0' hP4one)
  -- P^6 = L^(6B)
  have hP6 : P ^ 6 = L ^ (6 * B) := by
    rw [hPdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num; ring_nf
  have hP2' : P ^ 2 = L ^ (2 * B) := by
    rw [hPdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num; ring_nf
  have hP6le : P ^ 6 ≤ X ^ (ε * (3 / 8 - ε / 4)) := hP6 ▸ hgap
  have hP4le6 : P ^ 4 ≤ P ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hP4ge : 4 ≤ P ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hP2 4
    norm_num at this; linarith
  -- Y facts
  have hYeq : Y = X ^ (7 / 12 + ε / 2) := rfl
  have hY712 : X ^ (7 / 12 : ℝ) ≤ Y :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hYX : Y ≤ X := by
    have := Real.rpow_le_rpow_of_exponent_le hX1 (show 7 / 12 + ε / 2 ≤ (1:ℝ) by linarith)
    rwa [Real.rpow_one] at this
  have hsq0 : 0 < X ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have hY0 : 0 < Y := by linarith
  have hx0 : 0 < x := by linarith
  have hxX : x ≤ X := hx2.trans hYX
  have hxhalf : X ^ (1 / 2 : ℝ) ≤ x := by linarith
  -- logs
  have hlogx : Real.log X ≤ 2 * Real.log x := by
    have := Real.log_le_log hsq0 hxhalf
    rw [Real.log_rpow hX0] at this
    linarith
  have hlogx0 : 0 < Real.log x := by linarith
  have hlogxL : Real.log x ≤ L := Real.log_le_log hx0 hxX
  have hlxB : Real.log x ^ B ≤ P := Real.rpow_le_rpow hlogx0.le hlogxL hB.le
  have hlxB0 : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hlogx0 _
  have hlx2B : Real.log x ^ (2 * B) ≤ P ^ 2 := by
    rw [hP2']; exact Real.rpow_le_rpow hlogx0.le hlogxL (by linarith)
  have hlx2B0 : 0 < Real.log x ^ (2 * B) := Real.rpow_pos_of_pos hlogx0 _
  -- sqrt Y <= H
  have hsqY : Real.sqrt Y = X ^ ((7 / 12 + ε / 2) / 2) := by
    rw [Real.sqrt_eq_rpow, hYeq, ← Real.rpow_mul hX0.le]; ring_nf
  have hsqYH : Real.sqrt Y * P ^ 4 ≤ X ^ (7 / 18 + ε) := by
    calc Real.sqrt Y * P ^ 4 ≤ X ^ ((7 / 12 + ε / 2) / 2) * X ^ (ε * (3 / 8 - ε / 4)) := by
          rw [hsqY]
          exact mul_le_mul_of_nonneg_left (hP4le6.trans hP6le) (Real.rpow_nonneg hX0.le _)
      _ = X ^ ((7 / 12 + ε / 2) / 2 + ε * (3 / 8 - ε / 4)) := by
          rw [Real.rpow_add hX0]
      _ ≤ X ^ (7 / 18 + ε) := Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
  have hHY : Real.sqrt Y ≤ H := by
    have := hsqYH.trans hlo'
    exact le_of_mul_le_mul_right this hP4
  have hH0 : 0 < H := lt_of_lt_of_le (Real.sqrt_pos.mpr hY0) hHY
  have hsqx : Real.sqrt x ≤ Real.sqrt Y := Real.sqrt_le_sqrt hx2
  have hsqx0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  -- q facts
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hqP' : (q : ℝ) * P ≤ H := by rwa [le_div_iff₀ hP0] at hqQ
  refine ⟨hsqx.trans hHY, hHY4.trans hx1, hlxB.trans hqP.le,
    hqQ.trans (div_le_div_of_nonneg_left hH0.le hlxB0 hlxB), ?_, ?_,
    hlogx0, hlogx⟩
  · exact Split1122KLLemma34M1.dirichlet_close P H α q a hH0 hq0 hqP' hclose
  · -- z <= H / sqrt x / (log x)^(2B)
    have hz' : z ≤ X ^ ((7 / 12 + ε / 2) * (1 / 6 + ε / 2)) := by
      rw [Real.rpow_mul hX0.le]; exact hz
    have key : X ^ ((7 / 12 + ε / 2) * (1 / 6 + ε / 2)) * (Real.sqrt Y * P ^ 6) ≤
        X ^ (7 / 18 + ε) := by
      calc X ^ ((7 / 12 + ε / 2) * (1 / 6 + ε / 2)) * (Real.sqrt Y * P ^ 6)
          ≤ X ^ ((7 / 12 + ε / 2) * (1 / 6 + ε / 2)) *
              (X ^ ((7 / 12 + ε / 2) / 2) * X ^ (ε * (3 / 8 - ε / 4))) := by
            rw [hsqY]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hP6le (Real.rpow_nonneg hX0.le _))
              (Real.rpow_nonneg hX0.le _)
        _ = X ^ (7 / 18 + ε) := by
            rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; ring_nf
    have hden : Real.sqrt x * Real.log x ^ (2 * B) ≤ Real.sqrt Y * P ^ 2 :=
      mul_le_mul hsqx hlx2B hlx2B0.le (Real.sqrt_nonneg _)
    rw [div_div, le_div_iff₀ (mul_pos hsqx0 hlx2B0)]
    have hz0 : 0 ≤ X ^ ((7 / 12 + ε / 2) * (1 / 6 + ε / 2)) := Real.rpow_nonneg hX0.le _
    have hzz : 0 ≤ z ∨ z < 0 := le_or_gt 0 z
    rcases hzz with hzn | hzn
    · calc z * (Real.sqrt x * Real.log x ^ (2 * B))
          ≤ X ^ ((7 / 12 + ε / 2) * (1 / 6 + ε / 2)) * (Real.sqrt Y * P ^ 2) :=
            mul_le_mul hz' hden (by positivity) hz0
        _ ≤ H := by
            have h6 : X ^ ((7 / 12 + ε / 2) * (1 / 6 + ε / 2)) * (Real.sqrt Y * P ^ 6) ≤
                H * P ^ 4 := key.trans hlo'
            have : X ^ ((7 / 12 + ε / 2) * (1 / 6 + ε / 2)) * (Real.sqrt Y * P ^ 6) =
                (X ^ ((7 / 12 + ε / 2) * (1 / 6 + ε / 2)) * (Real.sqrt Y * P ^ 2)) * P ^ 4 := by
              ring
            rw [this] at h6
            exact le_of_mul_le_mul_right h6 hP4
    · have : z * (Real.sqrt x * Real.log x ^ (2 * B)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hzn.le (by positivity)
      linarith


/-- PROVED here, CONDITIONAL ON the open upstream leaves of
Split1122KLLemma34M1.lemma34_unit_coefficient, P0088 page 11 Lemma 3.4
with x = Y/4, y = H, (m, k) = (1, m), as applied on page 15 to the first sum of
display 52, for Y P^(-4) < H <= Y/4, so x^(1/2) <= y <= x holds; left half [Y/4, Y/2].
For ε > 7/18 the H range is empty. -/
theorem leaf_middle_H_le_quarter (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) < H →
        H ≤ windowY X ε / 4 →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B1, hB1, hlem⟩ := Split1122KLLemma34M1.lemma34_unit_coefficient A hA
  refine ⟨max B1 (A / 4), lt_max_of_lt_left hB1, fun B hB ε hε => ?_⟩
  have hBB1 : B1 ≤ B := (le_max_left _ _).trans hB
  have hBpos : 0 < B := hB1.trans_le hBB1
  by_cases hε' : ε ≤ 7 / 18
  · obtain ⟨C, x0, hC, hL⟩ := hlem B hBB1
    obtain ⟨X1, hX1, hbig⟩ := Split1122KLLemma34M1.block_large_X B ε x0 hBpos hε hε'
    refine ⟨C * 2 ^ A, X1, by positivity, hX1, ?_⟩
    intro X H hX hH _hHU _hlo hHq α q a hcop hqP hqQ hclose z hz2 hz
    obtain ⟨hL1, hP2, hgap, hhalf, hx0⟩ := hbig X hX
    have hX2 : 2 ≤ X := hX1.trans hX
    have hYge : X ^ (7 / 12 : ℝ) ≤ windowY X ε :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hY0 : 0 < windowY X ε := Real.rpow_pos_of_pos (by linarith) _
    obtain ⟨hsx, hHx, hq1, hq2, hdir, hzz, hlx0, hlogx⟩ :=
      block_hyps_quarter B ε X H (windowY X ε / 4) z α q a hBpos hε hε' hX2 hL1 hP2 hgap hhalf
        hH hHq hqP hqQ hclose hz le_rfl (by linarith)
    have hmain := hL (windowY X ε / 4) H (by linarith) hsx hHx α q a hcop hq1 hq2 hdir
      z hz2.le hzz
    rw [show 2 * (windowY X ε / 4) = windowY X ε / 2 by ring] at hmain
    have hcongr : (∫ t in windowY X ε / 4..windowY X ε / 2,
        ‖∑ m ∈ (squareWindow (windowY X ε)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) =
        ∫ t in windowY X ε / 4..windowY X ε / 2,
        ‖∑ m ∈ (Finset.range (⌊Real.sqrt (3 * (windowY X ε / 4))⌋₊ + 1)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      simp only
      rw [Split1122KLLemma34M1.window_filter_eq (windowY X ε) (windowY X ε / 4) t H le_rfl ht.1
        (by linarith [ht.2]) hHx (by linarith [ht.2])]
    rw [hcongr]
    exact hmain.trans (Split1122KLLemma34M1.log_saving_conv C H _ _ A hC.le hA (by linarith) hlx0 hlogx)
  
  · refine ⟨1, 2, one_pos, le_rfl, ?_⟩
    intro X H hX hH hHU _ _ α q a hcop hqP hqQ hclose z hz hzY
    exfalso
    have hlt : X ^ (1 - ε) < X ^ (7 / 18 + ε) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
    linarith

/-- LEAF: P0088 page 11 Lemma 3.4 as applied on page 15, left half [Y/4, Y/2], for
Y/4 < H < Y: here y = H exceeds x = Y/4 by at most a factor 4, outside the y <= x
hypothesis of Lemma 3.4; the window t to t + H, cut by the square window m^2 < Y,
is a union of at most 4 windows of length at most Y/4. Class HARD. -/
theorem leaf_middle_H_quarter_to_Y (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  sorry

/-- LEAF: P0088 page 11 Lemma 3.4 as applied on page 15, left half [Y/4, Y/2], for
Y <= H < Y (log X)^(A/2): the window then covers every square of the square window
above t, so the short sum is the tail sum over m^2 > t; its mean square over the left
half is at most Y^2 (log X)^(-A), with q up to H P^(-1). Class HARD. -/
theorem leaf_tail_sum_large_H (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε ≤ H → H < windowY X ε * Real.log X ^ (A / 2) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * windowY X ε ^ 2 / Real.log X ^ A := by
  sorry

/-- PROVED. For Y <= H and 0 <= t the window t to t + H covers the square window above t. -/
theorem filter_tail_eq (Y H t : ℝ) (hYH : Y ≤ H) (ht : 0 ≤ t) :
    (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H) =
      (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2) := by
  apply Finset.filter_congr
  intro m hm
  unfold squareWindow at hm
  rw [Finset.mem_filter] at hm
  have h2 : (m : ℝ) ^ 2 < Y := (Real.lt_sqrt (Nat.cast_nonneg m)).mp hm.2.2
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, by linarith⟩

/-- PROVED from the three pieces. The identical statement of leaf_left_half_middle_H. -/
theorem left_half_middle_H_of_pieces (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) < H →
        H < windowY X ε * Real.log X ^ (A / 2) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B1, hB1, h1⟩ := leaf_middle_H_le_quarter A hA
  obtain ⟨B2, hB2, h2⟩ := leaf_middle_H_quarter_to_Y A hA
  obtain ⟨B3, hB3, h3⟩ := leaf_tail_sum_large_H A hA
  refine ⟨max (max B1 B2) B3, lt_max_of_lt_right hB3, fun B hB ε hε => ?_⟩
  have hBB1 : B1 ≤ B := ((le_max_left _ _).trans (le_max_left _ _)).trans hB
  have hBB2 : B2 ≤ B := ((le_max_right _ _).trans (le_max_left _ _)).trans hB
  have hBB3 : B3 ≤ B := (le_max_right _ _).trans hB
  obtain ⟨C1, X1, hC1, hX1, k1⟩ := h1 B hBB1 ε hε
  obtain ⟨C2, X2, hC2, hX2, k2⟩ := h2 B hBB2 ε hε
  obtain ⟨C3, X3, hC3, hX3, k3⟩ := h3 B hBB3 ε hε
  refine ⟨C1 + C2 + C3, max (max X1 X2) X3, by linarith,
    hX1.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro X H hX hH hHU hlo hhi α q a hcop hqP hqQ hclose z hz hzY
  have hXa : X1 ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hXb : X2 ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hXc : X3 ≤ X := (le_max_right _ _).trans hX
  have hX2' : 2 ≤ X := hX1.trans hXa
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hLA : 0 < Real.log X ^ A := Real.rpow_pos_of_pos hL A
  have hq0 : 0 ≤ H ^ 2 / Real.log X ^ A := div_nonneg (sq_nonneg _) hLA.le
  have hkey : ∀ D : ℝ, D * H ^ 2 / Real.log X ^ A = D * (H ^ 2 / Real.log X ^ A) :=
    fun D => by ring
  have hY0 : 0 < windowY X ε := Real.rpow_pos_of_pos (by linarith) _
  rcases le_or_gt H (windowY X ε / 4) with ha | ha
  · have e := k1 X H hXa hH hHU hlo ha α q a hcop hqP hqQ hclose z hz hzY
    rw [hkey] at e
    rw [hkey]
    have : C1 * (H ^ 2 / Real.log X ^ A) ≤ (C1 + C2 + C3) * (H ^ 2 / Real.log X ^ A) :=
      mul_le_mul_of_nonneg_right (by linarith) hq0
    linarith
  rcases lt_or_ge H (windowY X ε) with hb | hb
  · have e := k2 X H hXb hH hHU ha hb α q a hcop hqP hqQ hclose z hz hzY
    rw [hkey] at e
    rw [hkey]
    have : C2 * (H ^ 2 / Real.log X ^ A) ≤ (C1 + C2 + C3) * (H ^ 2 / Real.log X ^ A) :=
      mul_le_mul_of_nonneg_right (by linarith) hq0
    linarith
  · have e := k3 X H hXc hH hHU hb hhi α q a hcop hqP hqQ hclose z hz hzY
    have hcongr : (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
        ‖∑ m ∈ (squareWindow (windowY X ε)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          roughWeight z m *
            fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) =
        ∫ t in (windowY X ε / 4)..(windowY X ε / 2),
        ‖∑ m ∈ (squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2),
          roughWeight z m *
            fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      simp only
      rw [filter_tail_eq (windowY X ε) H t hb (by linarith [ht.1])]
    rw [hcongr]
    have hYH2 : windowY X ε ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ hY0.le hb 2
    have e2 : C3 * windowY X ε ^ 2 / Real.log X ^ A ≤ C3 * H ^ 2 / Real.log X ^ A :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hYH2 hC3.le) hLA.le
    rw [hkey] at e2 ⊢
    have : C3 * (H ^ 2 / Real.log X ^ A) ≤ (C1 + C2 + C3) * (H ^ 2 / Real.log X ^ A) :=
      mul_le_mul_of_nonneg_right (by linarith) hq0
    linarith

/-- PROVED. The statement is identical to the target. -/
example : type_of% @left_half_middle_H_of_pieces =
    type_of% @SixthQuartersByH1122.leaf_left_half_middle_H := rfl

end LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit

#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.block_hyps_quarter
#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.filter_tail_eq
#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.left_half_middle_H_of_pieces
