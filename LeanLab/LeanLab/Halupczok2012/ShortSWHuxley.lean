import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
The principal prime estimate used in PP1993 page 45 display 6.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.ShortSiegelWalfisz

open Filter Real Finset
open scoped ArithmeticFunction.vonMangoldt

/-- LEAF: HARD. AnalyticNumberTheory-Lean by lixiang90. Apache 2.0.
Commit ee0c5f6412e1e6b564f60fda355415ff90173ee3.
AnalyticNumberTheory/PrimeDistribution/HuxleyPrimeIntervals.lean, huxley_psi_interval.
The exponent correction is expanded from HuxleyIntervalParameters.lean.
https://github.com/lixiang90/AnalyticNumberTheory-Lean/blob/ee0c5f6412e1/AnalyticNumberTheory/PrimeDistribution/HuxleyPrimeIntervals.lean -/
def HuxleyPsiInterval : Prop :=
  ∀ a : ℝ, 1 < a → ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ x : ℝ in atTop, ∀ h : ℝ,
    x ^ (7 / 12 : ℝ) * exp (log x ^ (2 / 3 : ℝ) * log (log x) ^ (a + 1 / 3)) ≤ h →
    |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤
      C * h * exp (-c * log (log x) ^ a)

/-- The correction in the upstream Huxley estimate is eventually bounded by
any positive power of the left endpoint. -/
theorem huxley_threshold_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      x ^ (7 / 12 : ℝ) * exp (log x ^ (2 / 3 : ℝ) * log (log x) ^ (2 + 1 / 3 : ℝ)) ≤
        x ^ (7 / 12 + ε) := by
  have hsmall := tendsto_log_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop (2 + 1 / 3 : ℝ) (by norm_num : (0 : ℝ) < 1 / 3)).bound hε)
  filter_upwards [hsmall, eventually_ge_atTop (exp 1)] with x hx hxe
  have hxpos := (exp_pos 1).trans_le hxe
  have hlog : 1 ≤ log x := (le_log_iff_exp_le hxpos).2 hxe
  have hlogpos : 0 < log x := zero_lt_one.trans_le hlog
  have hloglog := log_nonneg hlog
  have hsmall' : log (log x) ^ (2 + 1 / 3 : ℝ) ≤ ε * log x ^ (1 / 3 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hloglog _),
      abs_of_nonneg (rpow_nonneg hlogpos.le _)] using hx
  have hprod : log x ^ (2 / 3 : ℝ) * log x ^ (1 / 3 : ℝ) = log x := by
    rw [← rpow_add hlogpos]
    norm_num
  have hcorr : log x ^ (2 / 3 : ℝ) * log (log x) ^ (2 + 1 / 3 : ℝ) ≤ ε * log x := by
    calc
      _ ≤ (log x) ^ (2 / 3 : ℝ) * (ε * (log x) ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsmall' (rpow_nonneg hlogpos.le _)
      _ = ε * (log x ^ (2 / 3 : ℝ) * log x ^ (1 / 3 : ℝ)) := by ring
      _ = _ := by rw [hprod]
  rw [rpow_add hxpos, rpow_def_of_pos hxpos ε]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by simpa only [mul_comm ε] using hcorr)) (rpow_nonneg hxpos.le _)

/-- PP1993 page 45 display 6 for modulus 1. The result is
CONDITIONAL ON HuxleyPsiInterval at correction parameter 2. -/
theorem psi_interval_of_huxley (huxley : HuxleyPsiInterval)
    {ε P : ℝ} (hε : 0 < ε) (_hP : 0 < P) :
    ∃ K > (0 : ℝ), ∀ᶠ N : ℝ in atTop, ∀ Y : ℝ,
      N ^ (7 / 12 + ε) ≤ Y → Y ≤ N →
      |Chebyshev.psi N - Chebyshev.psi (N - Y) - Y| ≤ K * Y * log N ^ (-P) := by
  obtain ⟨c, hc, C, hC, hbound⟩ := huxley 2 (by norm_num)
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((huxley_threshold_le_rpow (half_pos hε)).and hbound)
  have hrootAtTop := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have hloglog := tendsto_log_atTop.comp tendsto_log_atTop
  have hsaving := (isLittleO_log_rpow_rpow_atTop P (by norm_num : (0 : ℝ) < 1 / 12)).bound
    (by norm_num : (0 : ℝ) < 1)
  have hrootRatio := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).eventually_ge_atTop 2
  have hwindowRatio := (tendsto_rpow_atTop (half_pos hε)).eventually_ge_atTop 2
  refine ⟨C + (log 4 + 5), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (exp 1), hrootAtTop.eventually_ge_atTop T,
    hloglog.eventually_ge_atTop (max 2 (4 * P / c)), hsaving, hrootRatio, hwindowRatio]
    with N hN hroot hLL hsave hrRatio hwRatio Y hY hYN
  have hNpos := (exp_pos 1).trans_le hN
  have hN1 : 1 ≤ N := (one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hN
  have hL : 1 ≤ log N := (le_log_iff_exp_le hNpos).mpr hN
  have hLpos := zero_lt_one.trans_le hL
  have hYpos : 0 < Y := (rpow_pos_of_pos hNpos _).trans_le hY
  let x := N - Y
  let R := N ^ (1 / 2 : ℝ)
  let z := max x R
  let H := N - z
  have hx : 0 ≤ x := sub_nonneg.mpr hYN
  have hRpos : 0 < R := rpow_pos_of_pos hNpos _
  have hxz : x ≤ z := le_max_left _ _
  have hRz : R ≤ z := le_max_right _ _
  have hzpos := hRpos.trans_le hRz
  have hzN : z ≤ N := max_le (sub_le_self _ hYpos.le)
    (by
      simpa only [rpow_one, R] using
        (rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 2 : ℝ) ≤ 1)))
  have hzT : T ≤ z := hroot.trans hRz
  have hHmax : H ≤ Y := by dsimp only [H]; dsimp only [x] at hxz; linarith only [hxz]
  have hcut : z - x ≤ R := sub_le_iff_le_add.mpr
    (max_le (by linarith only [hRpos]) (by linarith only [hx]))
  have hrprod : R * N ^ (1 / 12 : ℝ) = N ^ (7 / 12 : ℝ) := by
    dsimp [R]
    rw [← rpow_add hNpos]
    norm_num
  have hRhalf : 2 * R ≤ Y := by
    calc
      2 * R ≤ N ^ (1 / 12 : ℝ) * R := mul_le_mul_of_nonneg_right hrRatio hRpos.le
      _ = N ^ (7 / 12 : ℝ) := by rw [mul_comm, hrprod]
      _ ≤ N ^ (7 / 12 + ε) := rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ ≤ Y := hY
  have hHhalf : Y / 2 ≤ H := by dsimp only [H]; dsimp only [x] at hcut; linarith only [hcut, hRhalf]
  have hθ : 0 < (7 / 12 + ε / 2 : ℝ) := by positivity
  have hwprod : N ^ (ε / 2) * N ^ (7 / 12 + ε / 2) = N ^ (7 / 12 + ε) := by
    rw [← rpow_add hNpos]
    congr 1
    ring
  have hthreshold : z ^ (7 / 12 : ℝ) *
      exp (log z ^ (2 / 3 : ℝ) * log (log z) ^ (2 + 1 / 3 : ℝ)) ≤ H := by
    refine (hT z hzT).1.trans ((rpow_le_rpow hzpos.le hzN hθ.le).trans ?_)
    have hm := mul_le_mul_of_nonneg_right hwRatio (rpow_nonneg hNpos.le (7 / 12 + ε / 2))
    rw [hwprod] at hm
    linarith only [hm, hY, hHhalf]
  have hlogz : log N / 2 ≤ log z := by
    have h := log_le_log hRpos hRz
    rw [show log R = log N / 2 by rw [log_rpow hNpos]; ring] at h
    exact h
  have hlogzpos : 0 < log z := (half_pos hLpos).trans_le hlogz
  have hloglogz : log (log N) - 1 ≤ log (log z) := by
    have h := log_le_log (half_pos hLpos) hlogz
    rw [log_div hLpos.ne' (by norm_num)] at h
    linarith only [h, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  change max 2 (4 * P / c) ≤ log (log N) at hLL
  have hLL2 := (le_max_left _ _).trans hLL
  have hLLP := (le_max_right _ _).trans hLL
  have hsq : (log (log N) / 2) ^ 2 ≤ log (log z) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (by linarith only [hLL2]) (by linarith only [hloglogz, hLL2]) 2
  have hprod := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hLLP)
    (show 0 ≤ log (log N) by linarith only [hLL2])
  have hexp : exp (-c * log (log z) ^ (2 : ℝ)) ≤ log N ^ (-P) := by
    rw [rpow_two, rpow_def_of_pos hLpos]
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hsq hc.le, hprod]
  have hb := (hT z hzT).2 H hthreshold
  rw [show z + H = N by dsimp [H]; ring] at hb
  have hmain : |Chebyshev.psi N - Chebyshev.psi z - H| ≤ C * Y * log N ^ (-P) :=
    hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left hHmax hC.le) hexp
      (exp_nonneg _) (by positivity))
  have hRsave : R ≤ Y * log N ^ (-P) := by
    have hsave' : log N ^ P ≤ N ^ (1 / 12 : ℝ) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hLpos.le _),
        abs_of_nonneg (rpow_nonneg hNpos.le _), one_mul] using hsave
    rw [rpow_neg hLpos.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (rpow_pos_of_pos hLpos _)).mpr
    calc
      _ ≤ R * N ^ (1 / 12 : ℝ) := mul_le_mul_of_nonneg_left hsave' hRpos.le
      _ = N ^ (7 / 12 : ℝ) := hrprod
      _ ≤ N ^ (7 / 12 + ε) := rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ ≤ Y := hY
  have htail : |Chebyshev.psi z - Chebyshev.psi x - (z - x)| ≤
      (log 4 + 5) * (Y * log N ^ (-P)) := by
    rcases le_or_gt R x with hl | hl
    · rw [show z = x from max_eq_left hl, sub_self, sub_self, zero_sub, neg_zero, abs_zero]
      positivity
    · rw [show z = R from max_eq_right hl.le]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.psi_mono hl.le)),
        abs_of_nonneg (sub_nonneg.mpr hl.le)]
      have hb := Chebyshev.psi_le_const_mul_self hRpos.le
      have hnonneg := Chebyshev.psi_nonneg x
      calc
        _ ≤ (log 4 + 5) * R := by linarith only [hb, hnonneg, hx]
        _ ≤ (log 4 + 5) * (Y * log N ^ (-P)) :=
          mul_le_mul_of_nonneg_left hRsave (by positivity)
  calc
    _ = |(Chebyshev.psi N - Chebyshev.psi z - H) +
        (Chebyshev.psi z - Chebyshev.psi x - (z - x))| := by
      congr 1
      dsimp [H, x]
      ring
    _ ≤ _ := (abs_add_le ..).trans ((add_le_add hmain htail).trans_eq (by ring))

end LeanLab.Halupczok2012.ShortSiegelWalfisz
