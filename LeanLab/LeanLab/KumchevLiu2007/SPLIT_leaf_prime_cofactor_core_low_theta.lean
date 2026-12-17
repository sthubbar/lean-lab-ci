/-
Low-window prime-cofactor decomposition. The two new leaves isolate the
cutoff margin and the half-window logarithm comparisons.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_low_theta_upper_edges

namespace LeanLab.KumchevLiu2007.Task768i

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Eq33RouteD BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

private theorem low_theta_cofactor_log_slack_aux (B ε η r D K : ℝ)
    (hε : 0 < ε) (hr : r < 2 / 3 + η) (hK : 0 < K) :
    ∀ᶠ X : ℝ in Filter.atTop, 3 ≤ X ∧
      K * windowY X ε ^ r * Real.log X ^ D ≤
        windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) := by
  let s : ℝ := 7 / 12 + ε / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hgap : 0 < s * (2 / 3 + η - r) := mul_pos hs (sub_pos.mpr hr)
  have hsmall := (isLittleO_log_rpow_rpow_atTop (D + 4 * B) hgap).bound (inv_pos.mpr hK)
  filter_upwards [Filter.eventually_ge_atTop (3 : ℝ), hsmall] with X hX hbound
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at hbound
  have hpow : (Real.log X ^ B) ^ (4 : ℕ) = Real.log X ^ (4 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    push_cast
    ring
  refine ⟨hX, ?_⟩
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP 4), hpow]
  change K * (X ^ s) ^ r * Real.log X ^ D * Real.log X ^ (4 * B) ≤
    (X ^ s) ^ (2 / 3 + η)
  rw [← Real.rpow_mul hX0.le, ← Real.rpow_mul hX0.le]
  calc
    _ = X ^ (s * r) * (K * Real.log X ^ (D + 4 * B)) := by
      rw [Real.rpow_add hL]
      ring
    _ ≤ X ^ (s * r) * X ^ (s * (2 / 3 + η - r)) := by
      have h := mul_le_mul_of_nonneg_left hbound hK.le
      rw [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul] at h
      exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hX0.le _)
    _ = _ := by
      rw [← Real.rpow_add hX0]
      congr 1
      ring

/-- LEAF Low-slice cutoff step: absorb the fixed logarithmic powers into the
positive eta gap, keep the block positive, and bound it by a quarter window. -/
theorem leaf_low_theta_cofactor_bulk_parameters (B ε η : ℝ)
    (hB : 2 ≤ B) (hε : 0 < ε) (hη : 0 < η) :
    ∃ T : ℝ, 3 ≤ T ∧ ∀ X H : ℝ, T ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      0 < H ∧ H ≤ windowY X ε / 4 ∧
      windowY X ε ^ (1 / 6 + min ε (η / 2) / 2) * Real.sqrt (windowY X ε) *
        (Real.log X ^ B) ^ 2 ≤ H := by
  let δ : ℝ := min ε (η / 2)
  have hδ : δ ≤ η / 2 := by dsimp [δ]; exact min_le_right _ _
  have hcut := low_theta_cofactor_log_slack_aux B ε η (2 / 3 + δ / 2) (2 * B) 1
    hε (by linarith) one_pos
  have hP := ((tendsto_rpow_atTop (by linarith : 0 < B)).comp
    Real.tendsto_log_atTop).eventually (Filter.eventually_ge_atTop (2 : ℝ))
  obtain ⟨X1, k1⟩ := Filter.eventually_atTop.mp hP
  obtain ⟨X2, k2⟩ := Filter.eventually_atTop.mp hcut
  refine ⟨max 3 (max X1 X2), le_max_left _ _, ?_⟩
  intro X H hX hlo hhi
  let Y := windowY X ε
  let P := Real.log X ^ B
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have hX1 : X1 ≤ X :=
    (le_max_left _ _).trans ((le_max_right 3 (max X1 X2)).trans hX)
  have hX2 : X2 ≤ X :=
    (le_max_right _ _).trans ((le_max_right 3 (max X1 X2)).trans hX)
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hP0 : 0 < P := Real.rpow_pos_of_pos hL _
  have hP2 : 2 ≤ P := k1 X hX1
  have hx := k2 X hX2
  have hpos : 0 < H :=
    (mul_pos (Real.rpow_pos_of_pos hY0 _) (zpow_pos hP0 _)).trans_le hlo
  have hquarter : H ≤ Y / 4 := by
    have hh : H ≤ Y / P ^ (4 : ℕ) := by
      simpa only [zpow_neg, zpow_ofNat, div_eq_mul_inv] using hhi
    have hpow4 : 4 ≤ P ^ (4 : ℕ) :=
      (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ)).trans
        (pow_le_pow_left₀ (by norm_num) hP2 4)
    exact hh.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hpow4)
  have hpow2 : (Real.log X ^ B) ^ (2 : ℕ) = Real.log X ^ (2 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    push_cast
    ring
  have hthird : Y ^ (1 / 6 + δ / 2) * Real.sqrt Y * P ^ (2 : ℕ) ≤
      Y ^ (2 / 3 + η) * P ^ (-4 : ℤ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0, hpow2,
      show 1 / 6 + δ / 2 + 1 / 2 = 2 / 3 + δ / 2 by ring]
    simpa only [one_mul] using hx.2
  exact ⟨hpos, hquarter, hthird.trans hlo⟩

/-- LEAF Half-window logarithm step: compare the base and its logarithm with
the original scale on either half-window used by the divisor estimates. -/
theorem leaf_low_theta_cofactor_half_logs {X ε x : ℝ} (hX : 3 ≤ X)
    (hLarge : Real.exp (12 * Real.log 4 + 4) ≤ X) (hε : 0 ≤ ε) (hε' : ε ≤ 5 / 6)
    (hxlo : windowY X ε / 4 ≤ x) (hxhi : x ≤ windowY X ε) :
    0 < x ∧ Real.sqrt X ≤ x ∧ Real.log X / 2 ≤ Real.log x ∧
      Real.log x ≤ Real.log X := by
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hYlo : X ^ (7 / 12 : ℝ) ≤ windowY X ε :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hYX : windowY X ε ≤ X := by
    calc
      windowY X ε ≤ X ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = X := Real.rpow_one X
  have hY0 : 0 < windowY X ε := (Real.rpow_pos_of_pos hX0 _).trans_le hYlo
  have hx0 : 0 < x := (div_pos hY0 (by norm_num)).trans_le hxlo
  have hL := (Real.le_log_iff_exp_le hX0).2 hLarge
  have hcomp : Real.log X / 2 ≤ Real.log x := by
    refine le_trans ?_ (Real.log_le_log (by positivity) hxlo)
    rw [Real.log_div hY0.ne' (by norm_num)]
    have hYlog := Real.log_le_log (Real.rpow_pos_of_pos hX0 (7 / 12 : ℝ)) hYlo
    rw [Real.log_rpow hX0] at hYlog
    linarith
  have hs : Real.sqrt X ≤ x := by
    apply (Real.log_le_log_iff (Real.sqrt_pos.2 hX0) hx0).1
    rw [Real.sqrt_eq_rpow, Real.log_rpow hX0]
    linarith
  exact ⟨hx0, hs, hcomp, Real.log_le_log hx0 (hxhi.trans hYX)⟩

set_option maxHeartbeats 1100000 in
/-- Assembly from the cutoff and logarithm steps and the dyadic divisor
estimates. -/
theorem leaf_prime_cofactor_core_low_theta_split (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M →
        (∫ t in windowY X ε / 4..(windowY X ε - H),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + min ε (η / 2) / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + min ε (η / 2) / 2)) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  have hA4 : 0 < A + 4 := by linarith
  have hA12 : 0 < A + 12 := by linarith
  obtain ⟨B1, _, t1⟩ := cofactor_typeI628 (A + 4) hA4
  obtain ⟨B2, _, t2⟩ := cofactor_typeII628 (A + 12) hA12
  let B0 : ℝ := max B1 (max B2 1)
  have hB01 : 1 ≤ B0 := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨2 * B0, by linarith, ?_⟩
  intro B hB ε hε hεmax η hη
  let δ : ℝ := min ε (η / 2)
  have hδ : 0 < δ := lt_min hε (by linarith)
  have hb : B0 ≤ B / 2 := by linarith
  have hBtwo : 2 ≤ B := by linarith
  have hb1 : B1 ≤ B / 2 := (le_max_left _ _).trans hb
  have hb2 : B2 ≤ B / 2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  obtain ⟨C1, x1, hC1, hx1, k1⟩ := t1 (B / 2) hb1
  obtain ⟨C2, x2, hC2, hx2, k2⟩ := t2 (B / 2) hb2
  obtain ⟨T, hT, hbulk⟩ := leaf_low_theta_cofactor_bulk_parameters B ε η hBtwo hε hη
  let K1 : ℝ := 2 * (2 : ℝ) ^ (A + 4) * C1
  let K2 : ℝ := 2 * (2 : ℝ) ^ (A + 12) * C2
  let K3 : ℝ := (9 * 5 ^ (8 : ℕ)) * K2
  let C : ℝ := max (9 * K1) (max K2 K3)
  let T0 : ℝ := max x1 x2
  let T1 : ℝ := Real.exp (12 * Real.log 4 + 4)
  let X0 : ℝ := max T (max (T0 ^ 2) T1)
  have hK1 : 0 < K1 := by dsimp [K1]; positivity
  have hK2 : 0 < K2 := by dsimp [K2]; positivity
  have hC : 0 < C := lt_of_lt_of_le (mul_pos (by norm_num) hK1) (le_max_left _ _)
  refine ⟨9 * C, X0, by positivity, (by linarith [hT.trans (le_max_left T (max (T0 ^ 2) T1))]), ?_⟩
  intro X H hX hlo _hmid hhi α q a hcop hqP hqQ hclose M _
  have hXT : T ≤ X := (le_max_left _ _).trans hX
  have hX3 : 3 ≤ X := hT.trans hXT
  have hX0 : 0 < X := by linarith
  have hX1 : 1 < X := by linarith
  have hT0 : T0 ^ 2 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hT1 : T1 ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have ht0 : 0 ≤ T0 := by dsimp [T0]; linarith [hx1.trans (le_max_left x1 x2)]
  have hx0 : T0 ≤ Real.sqrt X := (Real.le_sqrt ht0 hX0.le).2 hT0
  obtain ⟨hH, hH4, hcut⟩ := hbulk X H hXT hlo hhi
  let Y := windowY X ε
  let z : ℝ := Y ^ (1 / 6 + δ / 2)
  let P : ℝ := Real.log X ^ B
  let P' : ℝ := Real.log X ^ (B / 2)
  let Z : ℝ := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let U : ℝ := 2 * Y ^ (1 / 4 : ℝ) / P
  let V : ℝ := H / (Real.sqrt Y * P)
  let EI : ℝ := K1 * H ^ 2 / Real.log X ^ (A + 4)
  let EII : ℝ := K2 * H ^ 2 / Real.log X ^ (A + 12)
  have hL : 0 < Real.log X := Real.log_pos hX1
  have hL4 : 4 ≤ Real.log X := by
    have hh := (Real.le_log_iff_exp_le hX0).2 hT1
    linarith [Real.log_pos (show (1 : ℝ) < 4 by norm_num)]
  have hL1 : 1 ≤ Real.log X := by linarith
  have hP'4 : 4 ≤ P' := by
    refine hL4.trans ?_
    rw [← Real.rpow_one (Real.log X)]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hP'0 : 0 < P' := by linarith
  have hP0 : 0 < P := Real.rpow_pos_of_pos hL _
  have hPmargin : 4 * P' ≤ P := by
    have hP2 : P' ^ 2 = P := by
      dsimp [P', P]
      rw [← Real.rpow_two, ← Real.rpow_mul hL.le, show (B / 2) * 2 = B by ring]
    rw [← hP2, pow_two]
    exact mul_le_mul_of_nonneg_right hP'4 hP'0.le
  have hPP' : P' ≤ P := by linarith
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1.le (by linarith)
  have hY0 : 0 < Y := zero_lt_one.trans_le hY1
  have hab : Y / 4 ≤ Y - H := by linarith
  have hYX : Y ≤ X := by
    change X ^ (7 / 12 + ε / 2) ≤ X
    calc _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
      _ = X := Real.rpow_one X
  have hz1 : 1 ≤ z := Real.one_le_rpow hY1 (by linarith)
  have hZ0 : 0 ≤ Z := by dsimp [Z]; positivity
  have hs : 0 < Real.sqrt Y := Real.sqrt_pos.2 hY0
  have hPz : P * z ≤ V := by
    refine (le_div_iff₀ (mul_pos hs hP0)).2 ?_
    convert hcut using 1
    ring
  have hV1 : 1 < V := by
    have hP2 : 2 ≤ P := by linarith
    have hh : 2 * 1 ≤ P * z := mul_le_mul hP2 hz1 zero_le_one hP0.le
    linarith
  have hsH : Real.sqrt Y ≤ H := by
    have hsq : 1 ≤ P ^ 2 := one_le_pow₀ (show 1 ≤ P by linarith)
    exact (calc
      Real.sqrt Y = 1 * Real.sqrt Y * 1 := by ring
      _ ≤ z * Real.sqrt Y * P ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hz1 hs.le) hsq (by positivity) (by positivity)).trans hcut
  have hq0 : 0 < q := by exact_mod_cast hP0.trans hqP
  have happ := display41_of_minor hq0 hqQ hclose
  have hEI : 0 ≤ EI := by dsimp [EI]; positivity
  have hEII : 0 ≤ EII := by dsimp [EII]; positivity
  have hbase (x : ℝ) (hxl : Y / 4 ≤ x) (hxu : x ≤ Y) :
      0 < x ∧ x1 ≤ x ∧ x2 ≤ x ∧ Real.sqrt x ≤ H ∧ H ≤ x ∧
      Real.log X / 2 ≤ Real.log x ∧
      0 < Real.log x ^ (B / 2) ∧ Real.log x ^ (B / 2) ≤ P' ∧
      Real.log x ^ (B / 2) ≤ (q : ℝ) ∧ (q : ℝ) ≤ H / Real.log x ^ (B / 2) := by
    obtain ⟨hx, hxx, hlog1, hlog2⟩ := leaf_low_theta_cofactor_half_logs hX3 hT1 hε.le hεmax hxl hxu
    have hlog : 0 < Real.log x := lt_of_lt_of_le (by linarith) hlog1
    have hp : 0 < Real.log x ^ (B / 2) := Real.rpow_pos_of_pos hlog _
    have hp' : Real.log x ^ (B / 2) ≤ P' :=
      Real.rpow_le_rpow hlog.le hlog2 (by linarith)
    have hqQ' := hqQ.trans (div_le_div_of_nonneg_left hH.le hp (hp'.trans hPP'))
    exact ⟨hx, (le_max_left _ _).trans (hx0.trans hxx), (le_max_right _ _).trans (hx0.trans hxx),
      (Real.sqrt_le_sqrt hxu).trans hsH, hH4.trans hxl, hlog1, hp, hp',
      hp'.trans (hPP'.trans hqP.le), hqQ'⟩
  have hhalfI (x R : ℝ) (hxl : Y / 4 ≤ x) (hxu : x ≤ Y) (hR : 1 ≤ R) (hRU : R ≤ U)
      (c : ℕ → ℂ) (hc : ∀ n : ℕ, ‖c n‖ ≤ (n.divisors.card : ℝ)) :
      quadraticEnergy (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)) H α x (2 * x)
        (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R), c m) ≤
        (2 : ℝ) ^ (A + 4) * C1 * H ^ 2 / Real.log X ^ (A + 4) := by
    obtain ⟨hx, hx1', _, _, hHx, hlog, hp0, hp', hq1, hq2⟩ := hbase x hxl hxu
    have hsh : Real.sqrt x * Real.log x ^ (B / 2) ≤ H := by
      have hP1 : 1 ≤ P := by linarith
      have hPP2 : P ≤ P ^ 2 := by nlinarith [mul_nonneg hP0.le (sub_nonneg.mpr hP1)]
      calc
        _ ≤ Real.sqrt Y * P ^ 2 :=
          mul_le_mul (Real.sqrt_le_sqrt hxu) ((hp'.trans hPP').trans hPP2) hp0.le hs.le
        _ ≤ z * Real.sqrt Y * P ^ 2 := by
          simpa only [one_mul] using
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz1 hs.le) (sq_nonneg P))
        _ ≤ H := hcut
    have hquarter : Y ^ (1 / 4 : ℝ) ≤ 2 * x ^ (1 / 4 : ℝ) := by
      have h4 : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc _ ≤ (4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = _ := by rw [← Real.sqrt_eq_rpow]; norm_num
      calc
        _ ≤ (4 * x) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hY0.le (by linarith) (by norm_num)
        _ = (4 : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hx.le
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
    have hU : U ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ (B / 2) := by
      apply (le_div_iff₀ hp0).2
      dsimp only [U]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hP0).2
      calc
        _ ≤ (4 * x ^ (1 / 4 : ℝ)) * Real.log x ^ (B / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hp0.le
        _ ≤ (4 * x ^ (1 / 4 : ℝ)) * P' :=
          mul_le_mul_of_nonneg_left hp' (by positivity)
        _ = x ^ (1 / 4 : ℝ) * (4 * P') := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hPmargin (by positivity)
    exact (k1 x H hx1' hsh hHx α q a hcop hq1 hq2 happ R hR (hRU.trans hU) c hc).trans
      (cofactor_log_bound hX1 hA4.le hC1.le hlog)
  have hTypeI (R : ℝ) (hR : 1 ≤ R) (hRU : R ≤ U) (c : ℕ → ℂ)
      (hc : ∀ n : ℕ, ‖c n‖ ≤ (n.divisors.card : ℝ)) :
      cofactorEnergy Y H α (Y / 4) (Y - H)
        (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R), c m) ≤ EI := by
    refine (cofactorEnergy_of_halves _ hY0 hH.le hH4
      (hhalfI (Y / 4) R le_rfl (by linarith) hR hRU c hc)
      (hhalfI (Y / 2) R (by linarith) (by linarith) hR hRU c hc)).trans_eq ?_
    dsimp [EI, K1]
    ring
  have hhalfII (x R : ℝ) (hxl : Y / 4 ≤ x) (hxu : x ≤ Y) (hRP : P' ≤ R) (hRV : R ≤ V)
      (c d : ℕ → ℂ) (hc : ∀ n : ℕ, ‖c n‖ ≤ (n.divisors.card : ℝ) ^ 2)
      (hd : ∀ n : ℕ, ‖d n‖ ≤ (n.divisors.card : ℝ) ^ 2) :
      quadraticEnergy (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)) H α x (2 * x)
        (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R),
          c m * d (n / m)) ≤ (2 : ℝ) ^ (A + 12) * C2 * H ^ 2 / Real.log X ^ (A + 12) := by
    obtain ⟨hx, _, hx2', hsh, hHx, hlog, hp0, hp', hq1, hq2⟩ := hbase x hxl hxu
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
    have hR0 : 0 ≤ R := (hP'0.trans_le hRP).le
    have hr : R ≤ H / Real.sqrt x / Real.log x ^ (B / 2) := by
      rw [le_div_iff₀ hp0, le_div_iff₀ hsx]
      calc
        _ ≤ (R * P) * Real.sqrt Y :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hp'.trans hPP') hR0)
            (Real.sqrt_le_sqrt hxu) hsx.le (by positivity)
        _ ≤ (V * P) * Real.sqrt Y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRV hP0.le) hs.le
        _ = H := by dsimp [V]; field_simp
    exact (k2 x H hx2' hsh hHx α q a hcop hq1 hq2 happ R (hp'.trans hRP) hr c d hc hd).trans
      (cofactor_log_bound hX1 hA12.le hC2.le hlog)
  have hTypeII (R : ℝ) (hRP : P' ≤ R) (hRV : R ≤ V) (c d : ℕ → ℂ)
      (hc : ∀ n : ℕ, ‖c n‖ ≤ (n.divisors.card : ℝ) ^ 2)
      (hd : ∀ n : ℕ, ‖d n‖ ≤ (n.divisors.card : ℝ) ^ 2) :
      cofactorEnergy Y H α (Y / 4) (Y - H)
        (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R),
          c m * d (n / m)) ≤ EII := by
    refine (cofactorEnergy_of_halves _ hY0 hH.le hH4
      (hhalfII (Y / 4) R le_rfl (by linarith) hRP hRV c d hc hd)
      (hhalfII (Y / 2) R (by linarith) (by linarith) hRP hRV c d hc hd)).trans_eq ?_
    dsimp [EII, K2]
    ring
  have hcase1 (j : ℕ) (hj : (2 : ℝ) ^ j ≤ P) :
      cofactorEnergy Y H α (Y / 4) (Y - H) (cofactorMoebiusWeight z Z M ((2 : ℝ) ^ j)) ≤
        (9 * K1) * H ^ 2 / Real.log X ^ (A + 2) := by
    have hU : Z * (2 * (2 : ℝ) ^ j) ≤ U := by
      calc
        _ ≤ Z * (2 * P) := mul_le_mul_of_nonneg_left (by linarith) hZ0
        _ = U := by
          dsimp [Z, U]
          rw [zpow_neg, zpow_ofNat]
          field_simp
    have he := cofactor_small_divisor628 Y H α z Z M U (9 * Real.log X ^ 2 * EI) j hY0 hU
      (fun c hc hcs => cofactor_typeI_initial c hX3 hYX hab hEI
        (fun n hn => (hcs n hn).2) (fun R hR hr => hTypeI R hR hr c hc))
    refine he.trans_eq ?_
    dsimp [EI]
    rw [show A + 4 = (A + 2) + 2 by ring, Real.rpow_add hL, Real.rpow_two]
    have hn := (Real.rpow_pos_of_pos hL (A + 2)).ne'
    field_simp
  have htau (c : ℕ → ℂ) (hc : ∀ n : ℕ, ‖c n‖ ≤ (n.divisors.card : ℝ)) (n : ℕ) :
      ‖c n‖ ≤ (n.divisors.card : ℝ) ^ 2 := by
    by_cases hn : n = 0
    · simpa [hn] using hc n
    · have h1 : (1 : ℝ) ≤ n.divisors.card := by
        exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hn)
      exact (hc n).trans (by nlinarith)
  have hcase2 (j : ℕ) (hjP : P < (2 : ℝ) ^ j) (hjV : (2 : ℝ) ^ j ≤ V) :
      cofactorEnergy Y H α (Y / 4) (Y - H) (cofactorMoebiusWeight z Z M ((2 : ℝ) ^ j)) ≤
        K2 * H ^ 2 / Real.log X ^ (A + 2) := by
    refine (cofactor_middle_divisor628 Y H α z Z M EII j hY0 ?_).trans ?_
    · intro c d hc hcs hd
      refine Eq.trans_le ?_ (hTypeII _ (hPP'.trans hjP.le) hjV c d (htau c hc) (htau d hd))
      congr 1
      funext n
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hh : (2 : ℝ) ^ j ≤ (m : ℝ) ∧ (m : ℝ) < 2 * 2 ^ j
      · simp [hh]
      · have h0 : c m = 0 := by by_contra h; exact hh (hcs m h)
        simp [hh, h0]
    · exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hL _)
        (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have hcase3 (D : ℝ) (hD : V ≤ D) :
      cofactorEnergy Y H α (Y / 4) (Y - H) (cofactorMoebiusWeight z Z M D) ≤
        K3 * H ^ 2 / Real.log X ^ (A + 2) := by
    have hc := cofactor_large_divisor628 (α := α) (Z := Z) (M := M) hX3 hY1 hab hYX
      (zero_lt_one.trans_le hz1)
      hV1 hD hPz (show 2 * P' ≤ P by linarith) hEII
    refine (hc ?_).trans_eq ?_
    · intro R hRP hRV c d hc0 hc hd
      have hc' (n : ℕ) : ‖c n‖ ≤ (n.divisors.card : ℝ) ^ 2 := by
        by_cases hn : n = 0
        · simp [hn, hc0]
        · have hn1 : (1 : ℝ) ≤ n.divisors.card := by
            exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hn)
          exact (hc n).trans (by nlinarith)
      exact hTypeII R hRP.le hRV c d hc' hd
    · dsimp [EII, K3]
      rw [show A + 12 = (A + 2) + (↑(10 : ℕ) : ℝ) by norm_num; ring,
        Real.rpow_add hL, Real.rpow_natCast]
      have hn := (Real.rpow_pos_of_pos hL (A + 2)).ne'
      field_simp
  have hfactor : 0 ≤ H ^ 2 / Real.log X ^ (A + 2) := by positivity
  have hmono {c : ℝ} (hc : c ≤ C) :
      c * H ^ 2 / Real.log X ^ (A + 2) ≤ C * H ^ 2 / Real.log X ^ (A + 2) := by
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right hc hfactor
  have hcase (j : ℕ) :
      cofactorEnergy Y H α (Y / 4) (Y - H) (cofactorMoebiusWeight z Z M ((2 : ℝ) ^ j)) ≤
        C * H ^ 2 / Real.log X ^ (A + 2) := by
    by_cases hjP : (2 : ℝ) ^ j ≤ P
    · exact (hcase1 j hjP).trans (hmono (le_max_left _ _))
    · by_cases hjV : (2 : ℝ) ^ j ≤ V
      · exact (hcase2 j (lt_of_not_ge hjP) hjV).trans
          (hmono ((le_max_left _ _).trans (le_max_right _ _)))
      · exact (hcase3 _ (le_of_lt (lt_of_not_ge hjV))).trans
          (hmono ((le_max_right _ _).trans (le_max_right _ _)))
  exact cofactorEnergy_of_dyadic hX3 hYX hab hC.le hcase


end LeanLab.KumchevLiu2007.Task768i
