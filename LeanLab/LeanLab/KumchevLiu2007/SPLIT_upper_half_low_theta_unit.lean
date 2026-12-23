/-
Kumchev and Liu 2007, P0088. The low theta2 LEAF
Task768i.leaf_upper_half_core_low_theta, Lemma 3.4 for lambda0' with t from
Y/2 to Y - H, reduced to the existing Lemma 3.4 unit
BlockSplit628.upper_half_lemma34_unit with x = Y/2 and y = H, exactly as
BlockSplit628.block_rough_upper_half does. The only new input is the
parameter check on the low slice, proved here: the square root of x at most
H at most x, and z1 = Y ^ (1/6 + delta/2) at most H x ^ (-1/2) (log x) ^ (-2B),
delta the smaller of eps and eta/2. No new LEAF.

No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_block_rough_upper_half
import LeanLab.KumchevLiu2007.SPLIT_upper_half_lemma34_unit

namespace LeanLab.KumchevLiu2007.Task768k

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 15 after display 52, parameters on the low theta2 slice with
x = Y/2: the port of BlockSplit628.upper_half_window_parameters. The cutoff
margin is Y ^ (eta/2) against the logarithms. -/
theorem upper_half_window_parameters_theta (B ε η x0 : ℝ) (hB : 0 < B)
    (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      let x := windowY X ε / 2
      x0 ≤ x ∧ 0 < x ∧ 0 < Real.log x ∧
      Real.log x ≤ Real.log X ∧ Real.log X ≤ 2 * Real.log x ∧
      Real.sqrt x ≤ H ∧ H ≤ x ∧
      windowY X ε ^ (1 / 6 + min ε (η / 2) / 2) ≤
        H / Real.sqrt x / Real.log x ^ (2 * B) := by
  let δ := 7 / 12 * (η / 2)
  have hδ : 0 < δ := by positivity
  have eLog := (isLittleO_log_rpow_rpow_atTop (4 * B + 2 * B) hδ).bound one_pos
  have eP := ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually_ge_atTop 2
  have eFour := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).eventually_ge_atTop 4
  have eSize := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop x0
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
  let x := Y / 2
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
    rw [show x = Y / 2 from rfl, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc
      X ^ (1 / 2 : ℝ) * 2 ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 12 : ℝ) := by
        gcongr
        linarith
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
  have Hyx : H ≤ x := hhi.trans (by
    rw [show x = Y / 2 from rfl]
    exact div_le_div_of_nonneg_left hY0.le (by norm_num) (by linarith))
  have hcut : Y ^ (1 / 6 + min ε (η / 2) / 2) * Real.sqrt Y * Real.log X ^ (2 * B) ≤ H := by
    apply le_of_mul_le_mul_right _ hP4
    have hpow : P ^ (4 : ℕ) = Real.log X ^ (4 * B) := by
      dsimp [P]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLX.le]
      push_cast
      ring_nf
    have hgap : Real.log X ^ (4 * B + 2 * B) ≤ X ^ δ := by
      simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hLX.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), one_mul] using hlogGap
    calc
      _ = (Y ^ (1 / 6 + min ε (η / 2) / 2) * Real.sqrt Y) * Real.log X ^ (4 * B + 2 * B) := by
        rw [hpow, mul_assoc, ← Real.rpow_add hLX, add_comm (2 * B)]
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
  refine ⟨hSize.trans hxHalf, hx0, hlx, hlogLe, hlogx, ?_, Hyx, ?_⟩
  · calc
      Real.sqrt x ≤ Real.sqrt Y := Real.sqrt_le_sqrt hxY
      _ ≤ Y ^ (1 / 6 + min ε (η / 2) / 2) * Real.sqrt Y :=
        le_mul_of_one_le_left (Real.sqrt_nonneg _) (Real.one_le_rpow hY1 (by
          have : 0 ≤ min ε (η / 2) := le_min hε.le (by linarith)
          linarith))
      _ ≤ Y ^ (1 / 6 + min ε (η / 2) / 2) * Real.sqrt Y * Real.log X ^ (2 * B) :=
        le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hLX1 (by positivity))
      _ ≤ H := hcut
  · rw [div_div, le_div_iff₀ (by positivity : 0 < Real.sqrt x * Real.log x ^ (2 * B))]
    calc
      _ ≤ Y ^ (1 / 6 + min ε (η / 2) / 2) * (Real.sqrt Y * Real.log X ^ (2 * B)) := by
        gcongr
      _ = Y ^ (1 / 6 + min ε (η / 2) / 2) * Real.sqrt Y * Real.log X ^ (2 * B) := by ring
      _ ≤ H := hcut

/-- P0088 page 11 Lemma 3.4 and page 15 display 52 for lambda0', t from Y/2
to Y - H, on the low theta2 slice, from BlockSplit628.upper_half_lemma34_unit
by the proof of BlockSplit628.block_rough_upper_half. Exact twin of
Task768i.leaf_upper_half_core_low_theta. -/
theorem upper_half_core_low_theta_of_unit (A : ℝ) (hA : 0 < A) :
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
        (∫ t in windowY X ε / 2..(windowY X ε - H),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, hlemma⟩ := upper_half_lemma34_unit A hA
  refine ⟨B0, hB0, fun B hB ε hε hεhi η hη => ?_⟩
  have hBpos := hB0.trans_le hB
  obtain ⟨C, x0, hC, _, hbound⟩ := hlemma B hB
  obtain ⟨X0, hX0, hrange⟩ := upper_half_window_parameters_theta B ε η x0 hBpos hε hεhi hη
  refine ⟨C * 2 ^ A, X0, by positivity, hX0, ?_⟩
  intro X H hX hHlo _ hHhi α q a hcop hqP hqQ hclose z hz2 hz
  let x := windowY X ε / 2
  obtain ⟨hx0, _, hlogx, hlogs, hlog, hsx, hHx, hcut⟩ := hrange X H hX hHlo hHhi
  have hP0 : 0 < Real.log X ^ B :=
    Real.rpow_pos_of_pos (hlogx.trans_le hlogs) _
  have hq0 : 0 < q := by exact_mod_cast hP0.trans hqP
  have hPlo : Real.log x ^ B ≤ Real.log X ^ B :=
    Real.rpow_le_rpow hlogx.le hlogs hBpos.le
  have hH0 : 0 ≤ H := (Real.sqrt_nonneg x).trans hsx
  have hq1 := hPlo.trans hqP.le
  have hq2 := hqQ.trans (div_le_div_of_nonneg_left hH0
    (Real.rpow_pos_of_pos hlogx _) hPlo)
  have hdir := display41_of_minor hq0 hqQ hclose
  have hmain := hbound x H hx0 hsx hHx α q a hcop hq1 hq2 hdir z hz2.le (hz.trans hcut)
  dsimp only [x] at hmain
  rw [show 2 * (windowY X ε / 2) = windowY X ε by ring] at hmain
  refine (upper_half_square_window_integral_le (windowY X ε) H hH0 hHx _).trans (hmain.trans ?_)
  exact upper_half_log_saving C H x (Real.log X) A hC.le hA (hlogx.trans_le hlogs) hlog

end LeanLab.KumchevLiu2007.Task768k

#print axioms LeanLab.KumchevLiu2007.Task768k.upper_half_window_parameters_theta
#print axioms LeanLab.KumchevLiu2007.Task768k.upper_half_core_low_theta_of_unit
