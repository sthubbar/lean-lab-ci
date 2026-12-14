/-
Kumchev and Liu 2007, P0088. The low theta2 LEAF
Task768g.leaf_lower_half_low_theta, Lemma 3.4 for lambda0' with t from Y/4
to Y/2, reduced to the existing H free Lemma 3.4 unit
BlockSplit628.lower_half_unit_from_cases, x = Y/4 and y = H, exactly as
BlockSplit628.block_rough_lower_half does. The only new input is the
parameter check on the low slice, proved here: x ^ (3/5) at most H at most
x, and z1 = Y ^ (1/6 + delta/2) at most H x ^ (-1/2) (log x) ^ (-2b),
delta the smaller of eps and eta/2. No new LEAF.

No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Eq33RouteD
import LeanLab.KumchevLiu2007.SPLIT_lower_half_parameters
import LeanLab.KumchevLiu2007.SPLIT_lower_half_unit_from_cases
import LeanLab.KumchevLiu2007.SPLIT_lower_half_window

namespace LeanLab.KumchevLiu2007.Task768j

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 11 Lemma 3.4 as used on page 15, parameters on the low theta2
slice with x = Y/4: the port of BlockSplit628.lower_half_parameters. The
cutoff margin is Y ^ (eta/2) against the logarithms. -/
theorem lower_half_parameters_theta (b B ε η x0 : ℝ) (hb : 0 ≤ b) (hB : 0 < B)
    (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      let x := windowY X ε / 4
      max x0 3 ≤ x ∧ x ^ (3 / 5 : ℝ) ≤ H ∧ H ≤ x ∧
      0 < Real.log x ∧ Real.log x ≤ Real.log X ∧ Real.log X ≤ 2 * Real.log x ∧
      windowY X ε ^ (1 / 6 + min ε (η / 2) / 2) ≤ H / Real.sqrt x / Real.log x ^ (2 * b) := by
  let δ := 7 / 12 * (η / 2)
  have hδ : 0 < δ := by positivity
  have eLog := (isLittleO_log_rpow_rpow_atTop (4 * B + 2 * b) hδ).bound one_pos
  have eP := ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually_ge_atTop 2
  have eFour := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).eventually_ge_atTop 4
  have eSize := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop
    (max x0 3)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eLog.and (eP.and (eFour.and eSize)))
  refine ⟨max N 3, by linarith [le_max_right N (3 : ℝ)], ?_⟩
  intro X H hX hlo hhi
  obtain ⟨hlogGap, hPtwo, hFour, hSize⟩ := hN X ((le_max_left _ _).trans hX)
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hLX : 0 < Real.log X := Real.log_pos (by linarith)
  have hLX1 : 1 ≤ Real.log X :=
    (Real.le_log_iff_exp_le hX0).mpr (Real.exp_one_lt_three.le.trans hX3)
  let Y := windowY X ε
  let x := Y / 4
  let P := Real.log X ^ B
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by linarith)
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hYle : Y ≤ X := by
    change X ^ (7 / 12 + ε / 2) ≤ X
    calc
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = _ := Real.rpow_one X
  have hxHalf : X ^ (1 / 2 : ℝ) ≤ x := by
    rw [show x = Y / 4 from rfl, le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    calc
      X ^ (1 / 2 : ℝ) * 4 ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 12 : ℝ) := by gcongr
      _ = X ^ (7 / 12 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
      _ ≤ Y := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hlogx : Real.log X ≤ 2 * Real.log x := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hX0 _) hxHalf
    rw [Real.log_rpow hX0] at h
    linarith
  have hlx : 0 < Real.log x := by linarith
  have hxY : x ≤ Y := by dsimp [x]; linarith
  have hlogLe := Real.log_le_log hx0 (hxY.trans hYle)
  have hP0 : 0 < P := Real.rpow_pos_of_pos hLX _
  have hP4 : 0 < P ^ 4 := pow_pos hP0 4
  have he : (Real.log X ^ B) ^ (-4 : ℤ) = (P ^ (4 : ℕ))⁻¹ := by
    rw [zpow_neg, zpow_ofNat]
  rw [he, ← div_eq_mul_inv, div_le_iff₀ hP4] at hlo
  rw [he, ← div_eq_mul_inv] at hhi
  have hPge : 4 ≤ P ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hPtwo 4
    norm_num at h
    linarith
  have Hyx : H ≤ x := hhi.trans (div_le_div_of_nonneg_left hY0.le (by norm_num) hPge)
  have hcut : Y ^ (1 / 6 + min ε (η / 2) / 2) * Real.sqrt Y * Real.log X ^ (2 * b) ≤ H := by
    apply le_of_mul_le_mul_right _ hP4
    have hpow : P ^ (4 : ℕ) = Real.log X ^ (4 * B) := by
      dsimp [P]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLX.le]
      push_cast
      ring_nf
    have hgap : Real.log X ^ (4 * B + 2 * b) ≤ X ^ δ := by
      simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hLX.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), one_mul] using hlogGap
    calc
      _ = (Y ^ (1 / 6 + min ε (η / 2) / 2) * Real.sqrt Y) * Real.log X ^ (4 * B + 2 * b) := by
        rw [hpow, mul_assoc, ← Real.rpow_add hLX, add_comm (2 * b)]
      _ ≤ (Y ^ (1 / 6 + min ε (η / 2) / 2) * Real.sqrt Y) * X ^ δ :=
        mul_le_mul_of_nonneg_left hgap (by positivity)
      _ ≤ (Y ^ (1 / 6 + min ε (η / 2) / 2) * Real.sqrt Y) * Y ^ (η / 2) := by
        gcongr
        dsimp only [Y, windowY, δ]
        rw [← Real.rpow_mul hX0.le]
        exact Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
      _ ≤ Y ^ (2 / 3 + η) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0, ← Real.rpow_add hY0]
        apply Real.rpow_le_rpow_of_exponent_le hY1
        have : min ε (η / 2) ≤ η / 2 := min_le_right _ _
        linarith
      _ ≤ H * P ^ 4 := hlo
  refine ⟨hSize.trans hxHalf, ?_, Hyx, hlx, hlogLe, hlogx, ?_⟩
  · calc
      x ^ (3 / 5 : ℝ) ≤ Y ^ (3 / 5 : ℝ) := Real.rpow_le_rpow hx0.le hxY (by norm_num)
      _ ≤ Y ^ (1 / 6 + min ε (η / 2) / 2) * Real.sqrt Y := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
        exact Real.rpow_le_rpow_of_exponent_le hY1 (by
          have : 0 ≤ min ε (η / 2) := le_min hε.le (by linarith)
          linarith)
      _ ≤ Y ^ (1 / 6 + min ε (η / 2) / 2) * Real.sqrt Y * Real.log X ^ (2 * b) :=
        le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hLX1 (by positivity))
      _ ≤ H := hcut
  · rw [div_div, le_div_iff₀ (by positivity : 0 < Real.sqrt x * Real.log x ^ (2 * b))]
    calc
      _ ≤ Y ^ (1 / 6 + min ε (η / 2) / 2) * (Real.sqrt Y * Real.log X ^ (2 * b)) := by
        gcongr
      _ = Y ^ (1 / 6 + min ε (η / 2) / 2) * Real.sqrt Y * Real.log X ^ (2 * b) := by ring
      _ ≤ H := hcut

/-- P0088 page 11 Lemma 3.4 and page 15 display 52 for lambda0', t from Y/4
to Y/2, on the low theta2 slice, from BlockSplit628.lower_half_unit_from_cases
by the proof of BlockSplit628.block_rough_lower_half. Exact twin of
Task768g.leaf_lower_half_low_theta. -/
theorem lower_half_low_theta_of_unit (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + min ε (η / 2) / 2) →
        (∫ t in windowY X ε / 4..windowY X ε / 2,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨b, hb, h⟩ := lower_half_unit_from_cases A hA
  obtain ⟨C, x0, hC, hx0, hmain⟩ := h b le_rfl
  refine ⟨4 * b + A + 12, by positivity, ?_⟩
  intro B hB ε hε hε' η hη
  have hBp : 0 < B := by linarith
  obtain ⟨X0, hX0, hparams⟩ := lower_half_parameters_theta b B ε η x0 hb.le hBp hε hε' hη
  refine ⟨C * 2 ^ A, X0, by positivity, hX0, ?_⟩
  intro X H hX hlo _hmid hhi α q a hcop hqP hqQ hclose z hz2 hz
  obtain ⟨hx, hy, hHx, hlx, hlog, hlog', hcut⟩ := hparams X H hX hlo hhi
  let Y := windowY X ε
  let x := Y / 4
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := by linarith
  have hY : 0 < Y := by
    change 0 < windowY X ε
    exact Real.rpow_pos_of_pos (by linarith [hX0.trans hX]) _
  have hL : 0 < Real.log X := hlx.trans_le hlog
  have hLone : 1 ≤ Real.log X :=
    ((Real.le_log_iff_exp_le hxpos).mpr (Real.exp_one_lt_three.le.trans hx3)).trans hlog
  have hpow : Real.log x ^ (4 * b + A + 12) ≤ Real.log X ^ B :=
    (Real.rpow_le_rpow hlx.le hlog (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hLone hB)
  have hH : 0 ≤ H := (Real.rpow_nonneg hxpos.le (3 / 5 : ℝ)).trans hy
  have hqpos : (0 : ℝ) < q :=
    (Real.rpow_pos_of_pos hL B).trans hqP
  have hdir := display41_of_minor (by exact_mod_cast hqpos : 0 < q) hqQ hclose
  have hbound := hmain x H ((le_max_left _ _).trans hx) hy hHx α q a hcop
    (hpow.trans hqP.le)
    (hqQ.trans (div_le_div_of_nonneg_left hH (Real.rpow_pos_of_pos hlx _) hpow))
    hdir z hz2.le (hz.trans hcut)
  rw [show 2 * x = Y / 2 by dsimp [x]; ring] at hbound
  refine le_trans (b := C * H ^ 2 / Real.log x ^ A) ?_ ?_
  · refine le_of_eq_of_le (intervalIntegral.integral_congr fun t ht => ?_) hbound
    rw [Set.uIcc_of_le (by linarith)] at ht
    rw [lower_half_filter_eq Y H t hY hHx ht.1 ht.2]
  · have hs : (Real.log X / 2) ^ A ≤ Real.log x ^ A :=
      Real.rpow_le_rpow (by positivity) (by linarith) hA.le
    calc
      C * H ^ 2 / Real.log x ^ A ≤ C * H ^ 2 / (Real.log X / 2) ^ A :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hs
      _ = C * 2 ^ A * H ^ 2 / Real.log X ^ A := by
        rw [Real.div_rpow hL.le (by norm_num)]
        have hTwo : 0 < (2 : ℝ) ^ A := by positivity
        field_simp

end LeanLab.KumchevLiu2007.Task768j

#print axioms LeanLab.KumchevLiu2007.Task768j.lower_half_parameters_theta
#print axioms LeanLab.KumchevLiu2007.Task768j.lower_half_low_theta_of_unit
