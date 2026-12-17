/-
burst-20261122 S111 sixth-root-twin-p2. Kumchev and Liu 2007, P0088, arXiv 0801.0130,
page 11 Lemma 3.4 applied on page 15 to the first sum of display 52.

Reduces the four leaves of SPLIT_leaf_large_cutoff_left_half_twin.lean,
leaf_lower_quarter_small_cutoff_real, leaf_upper_quarter_small_cutoff_real,
leaf_lower_quarter_large_cutoff_real and leaf_upper_quarter_large_cutoff_real,
and also Eq33RouteD.leaf_large_cutoff_left_half of SPLIT_lemma34_first_sum.lean,
to one finer LEAF, leaf_left_half_middle_H, by splitting on the size of H
against the window Y = windowY X ε:

* H at most Y P^(-4), P = (log X)^B: the left half estimate is
  Split1122KLLemma34M1.block_rough_left_half_of_lemma34, Lemma 3.4 with x = Y/4,
  for every cut-off 2 < z <= Y^(1/6 + ε/2), so both cut-off regimes at once.
* H at least Y (log X)^(A/2): the trivial bound, PROVED here: the short sum has at
  most sqrt Y + 1 terms of modulus at most one, so the integral over [Y/4, Y/2]
  is at most Y^2 <= H^2 (log X)^(-A).
* Y P^(-4) < H < Y (log X)^(A/2): the LEAF leaf_left_half_middle_H.
* ε > 7/18: the H range X^(7/18+ε) <= H <= X^(1-ε) is empty.

Each quarter integral is at most the half integral, the integrand being a square.
Every reduced statement is checked by type_of% against the original.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_leaf_large_cutoff_left_half_twin
import LeanLab.KumchevLiu2007.Split1122KLLemma34M1
import LeanLab.KumchevLiu2007.InteriorHalvesAux
import LeanLab.KumchevLiu2007.RoughFirstWritten788

namespace LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 11 Lemma 3.4 and page 15 display 52. The proved first-sum
estimate on the written window bounds its restriction to the left half. -/
theorem rough_first_sum_left_written (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := BlockSplit628.lemma34_first_sum_written_clean A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hH hHU α q a hcop hqP hq hclose z hz
  let Y := windowY X ε
  have hY : 0 ≤ Y := Real.rpow_nonneg (by linarith [hX0.trans hX]) _
  let F (t : ℝ) :=
    ‖∑ m ∈ (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2
  have hfi : IntervalIntegrable F volume (Y / 4) Y :=
    short_sum_sq_intervalIntegrable _ _ _ _ _
  have hmono : (∫ t in Y / 4..Y / 2, F t) ≤ ∫ t in Y / 4..Y, F t :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) hfi
  exact hmono.trans (k X H hX hH hHU α q a hcop hqP hq hclose z hz)

/-- LEAF: P0088 page 11 Lemma 3.4 as applied on page 15 to the first sum of display 52,
left half [Y/4, Y/2] of the window, in the middle range of H only:
Y P^(-4) < H < Y (log X)^(A/2), with P = (log X)^B and Y = windowY X ε.
Below this range Lemma 3.4 with x = Y/4, y = H applies, and above it the trivial
bound suffices; both are proved in this file. Here y = H exceeds x = Y/4 up to a
power of log X, outside the y <= x hypothesis of Lemma 3.4, see the QUESTION in the
notes of S111 sixth-root-twin-p2. Class HARD. -/
theorem leaf_left_half_middle_H (A : ℝ) (hA : 0 < A) :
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
  obtain ⟨B0, hB0, h⟩ := rough_first_sum_left_written A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hH hHU _ _ α q a hcop hqP hq hclose z _ hz
  exact k X H hX hH hHU α q a hcop hqP hq hclose z hz

/-- PROVED. The trivial bound on the left half for H at least Y (log X)^(A/2):
at most sqrt Y + 1 terms, each of modulus at most one by page 4 display 10. -/
theorem left_half_trivial_large_H (A ε X H z α : ℝ) (hX : 1 < X) (hε : 0 ≤ ε)
    (hH : windowY X ε * Real.log X ^ (A / 2) ≤ H) :
    (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
      ‖∑ m ∈ (squareWindow (windowY X ε)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        roughWeight z m *
          fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
      H ^ 2 / Real.log X ^ A := by
  have hY : 1 ≤ windowY X ε := by
    unfold windowY
    exact Real.one_le_rpow hX.le (by linarith)
  have hL : 0 < Real.log X := Real.log_pos hX
  have hcard : ((squareWindow (windowY X ε)).card : ℝ) ≤ Real.sqrt (windowY X ε) + 1 := by
    have h : (squareWindow (windowY X ε)).card ≤ ⌊Real.sqrt (windowY X ε)⌋₊ + 1 := by
      unfold squareWindow
      exact (Finset.card_filter_le _ _).trans (by simp)
    have h2 : ((⌊Real.sqrt (windowY X ε)⌋₊ : ℕ) : ℝ) ≤ Real.sqrt (windowY X ε) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have h3 : ((squareWindow (windowY X ε)).card : ℝ) ≤
        ((⌊Real.sqrt (windowY X ε)⌋₊ : ℕ) : ℝ) + 1 := by exact_mod_cast h
    linarith
  have hs1 : 1 ≤ Real.sqrt (windowY X ε) := Real.one_le_sqrt.mpr hY
  have hss : Real.sqrt (windowY X ε) ^ 2 = windowY X ε := Real.sq_sqrt (by linarith)
  have h1 : (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
      ‖∑ m ∈ (squareWindow (windowY X ε)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        roughWeight z m *
          fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
      (windowY X ε / 2 - windowY X ε / 4) * (((squareWindow (windowY X ε)).card : ℝ) * 1) ^ 2 :=
    short_sum_mean_sq_trivial (squareWindow (windowY X ε))
      (fun m : ℕ => roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) 1
      (fun m _ => Split1122KLLemma34M1.summand_norm_le_one z α m) H _ _ (by linarith)
  have hc0 : (0 : ℝ) ≤ ((squareWindow (windowY X ε)).card : ℝ) := Nat.cast_nonneg _
  have hsq : (((squareWindow (windowY X ε)).card : ℝ) * 1) ^ 2 ≤ 4 * windowY X ε := by
    have hle : ((squareWindow (windowY X ε)).card : ℝ) * 1 ≤ 2 * Real.sqrt (windowY X ε) := by
      linarith
    have := pow_le_pow_left₀ (by positivity) hle 2
    calc (((squareWindow (windowY X ε)).card : ℝ) * 1) ^ 2
        ≤ (2 * Real.sqrt (windowY X ε)) ^ 2 := this
      _ = 4 * windowY X ε := by rw [mul_pow, hss]; norm_num
  have h2 : (windowY X ε / 2 - windowY X ε / 4) *
      (((squareWindow (windowY X ε)).card : ℝ) * 1) ^ 2 ≤ windowY X ε ^ 2 := by
    calc (windowY X ε / 2 - windowY X ε / 4) *
        (((squareWindow (windowY X ε)).card : ℝ) * 1) ^ 2
        ≤ (windowY X ε / 4) * (4 * windowY X ε) :=
          mul_le_mul (by linarith) hsq (sq_nonneg _) (by linarith)
      _ = windowY X ε ^ 2 := by ring
  have hpow : (Real.log X ^ (A / 2)) ^ 2 = Real.log X ^ A := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    push_cast
    ring
  have h3 : windowY X ε ^ 2 ≤ H ^ 2 / Real.log X ^ A := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hL A)]
    calc windowY X ε ^ 2 * Real.log X ^ A
        = (windowY X ε * Real.log X ^ (A / 2)) ^ 2 := by rw [mul_pow, hpow]
      _ ≤ H ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.rpow_pos_of_pos hL _).le) hH 2
  linarith

/-- PROVED. A sub interval of [Y/4, Y/2] carries at most the mean square of the
whole half, the integrand being a square. -/
theorem sub_le_half (Y H z α a b : ℝ) (h1 : Y / 4 ≤ a) (hab : a ≤ b) (h2 : b ≤ Y / 2) :
    (∫ t in a..b,
      ‖∑ m ∈ (squareWindow Y).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        roughWeight z m *
          fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
    (∫ t in (Y / 4)..(Y / 2),
      ‖∑ m ∈ (squareWindow Y).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        roughWeight z m *
          fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) :=
  intervalIntegral.integral_mono_interval h1 hab h2
    (Filter.Eventually.of_forall (fun t => sq_nonneg _))
    (short_sum_sq_intervalIntegrable (squareWindow Y)
      (fun m : ℕ => roughWeight z m *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) H _ _)

/-- P0088 page 11 Lemma 3.4 on page 15, left half of the window.
Restrict the proved first sum on the full written window to the left half. -/
theorem left_half_of_middle (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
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
  obtain ⟨B0, hB0, h⟩ := rough_first_sum_left_written A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, hWin⟩ := h B hB ε hε
  exact ⟨C, X0, hC, hX0, fun X H hX hlo hhi α q a hcop hqlo hqhi hclose z _ hz =>
    hWin X H hX hlo hhi α q a hcop hqlo hqhi hclose z hz⟩

/-- PROVED. The exact type of Eq33RouteD.leaf_large_cutoff_left_half. -/
example : type_of% @left_half_of_middle = type_of% @Eq33RouteD.leaf_large_cutoff_left_half :=
  rfl

/-- PROVED. Window facts used by the quarter lemmas. -/
theorem window_one_le (X ε : ℝ) (hX : 2 ≤ X) (hε : 0 < ε) : 1 ≤ windowY X ε := by
  unfold windowY
  exact Real.one_le_rpow (by linarith) (by linarith)

/-- PROVED from left_half_of_middle. The exact statement of
SixthTwin1122.leaf_lower_quarter_small_cutoff_real, P0088 page 11 Lemma 3.4 on page 15. -/
theorem lower_quarter_small_cutoff_real (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ ((1 : ℝ) / 6) →
        (∫ t in (windowY X ε / 4)..(3 * windowY X ε / 8),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := left_half_of_middle A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, fun X H hX hH hHU α q a hcop hqP hqQ hclose z hz hzc => ?_⟩
  have hY1 := window_one_le X ε (hX0.trans hX) hε
  have hzY : z ≤ windowY X ε ^ (1 / 6 + ε / 2) :=
    hzc.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith))
  exact (sub_le_half _ H z α _ _ le_rfl (by linarith) (by linarith)).trans
    (k X H hX hH hHU α q a hcop hqP hqQ hclose z hz hzY)

/-- PROVED from left_half_of_middle. The exact statement of
SixthTwin1122.leaf_upper_quarter_small_cutoff_real, P0088 page 11 Lemma 3.4 on page 15. -/
theorem upper_quarter_small_cutoff_real (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ ((1 : ℝ) / 6) →
        (∫ t in (3 * windowY X ε / 8)..(windowY X ε / 2),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := left_half_of_middle A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, fun X H hX hH hHU α q a hcop hqP hqQ hclose z hz hzc => ?_⟩
  have hY1 := window_one_le X ε (hX0.trans hX) hε
  have hzY : z ≤ windowY X ε ^ (1 / 6 + ε / 2) :=
    hzc.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith))
  exact (sub_le_half _ H z α _ _ (by linarith) (by linarith) le_rfl).trans
    (k X H hX hH hHU α q a hcop hqP hqQ hclose z hz hzY)

/-- PROVED from left_half_of_middle. The exact statement of
SixthTwin1122.leaf_lower_quarter_large_cutoff_real, P0088 page 11 Lemma 3.4 on page 15. -/
theorem lower_quarter_large_cutoff_real (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → windowY X ε ^ ((1 : ℝ) / 6) < z →
        z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (windowY X ε / 4)..(3 * windowY X ε / 8),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := left_half_of_middle A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0,
    fun X H hX hH hHU α q a hcop hqP hqQ hclose z hz _ hzY => ?_⟩
  have hY1 := window_one_le X ε (hX0.trans hX) hε
  exact (sub_le_half _ H z α _ _ le_rfl (by linarith) (by linarith)).trans
    (k X H hX hH hHU α q a hcop hqP hqQ hclose z hz hzY)

/-- PROVED from left_half_of_middle. The exact statement of
SixthTwin1122.leaf_upper_quarter_large_cutoff_real, P0088 page 11 Lemma 3.4 on page 15. -/
theorem upper_quarter_large_cutoff_real (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → windowY X ε ^ ((1 : ℝ) / 6) < z →
        z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (3 * windowY X ε / 8)..(windowY X ε / 2),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := left_half_of_middle A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0,
    fun X H hX hH hHU α q a hcop hqP hqQ hclose z hz _ hzY => ?_⟩
  have hY1 := window_one_le X ε (hX0.trans hX) hε
  exact (sub_le_half _ H z α _ _ (by linarith) (by linarith) le_rfl).trans
    (k X H hX hH hHU α q a hcop hqP hqQ hclose z hz hzY)

example : type_of% @lower_quarter_small_cutoff_real =
    type_of% @SixthTwin1122.leaf_lower_quarter_small_cutoff_real := rfl
example : type_of% @upper_quarter_small_cutoff_real =
    type_of% @SixthTwin1122.leaf_upper_quarter_small_cutoff_real := rfl
example : type_of% @lower_quarter_large_cutoff_real =
    type_of% @SixthTwin1122.leaf_lower_quarter_large_cutoff_real := rfl
example : type_of% @upper_quarter_large_cutoff_real =
    type_of% @SixthTwin1122.leaf_upper_quarter_large_cutoff_real := rfl

end LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122
