/-
P0059 arXiv 1407.7902v1, page 8 display 2.58 and page 13 Table 2.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.EndpointCauchyAudit772

namespace LeanLab.KadiriLumley2014.Task796

open Real Finset Task64 Task92 Task259

/-- Pages 7 and 8 displays 2.41 and 2.58. The degree-five derivative
factor fits the separate third-band budget at the row with log threshold 43. -/
theorem row43_sigma2_derivative_le_budget :
    let r : PrintedRow := ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩
    2 * higherFactor r.m r.deltaQ / ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
      zeroS2 r.m r.height * rowEndpointX r ^ (-(1 / 2) : ℝ) ≤ envelopeB2BudgetS1k r.logIndex := by
  dsimp only
  let r : PrintedRow := ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩
  let δ : ℝ := 0.00000003349
  let u : ℝ := 0.000000006698
  let T : ℝ := 291316980
  let F : ℝ := 332640 * (1 + δ) ^ 6 * 0.259245451
  let S : ℝ := (1 / (2 * 3.141592) + 0.000000001) *
    ((1 + 5 * 17.652045450) / (25 * T ^ 5)) + 16 / T ^ 6
  let K : ℝ := ((1 + δ / 2) / (1 - u / 2)) * (0.60653065975 : ℝ) ^ 43
  have hr : r ∈ tableTwo := by decide +kernel
  have hδ : 0 < δ := by norm_num [δ]
  have hu : 0 < u / 2 := by norm_num [u]
  have hT : 0 < T := by norm_num [T]
  have hS2 : zeroS2 5 T ≤ S := by
    have hπ : (3.141592 : ℝ) ≤ π := Real.pi_gt_d6.le
    have hL := log_ratio_le_of_exp_series (T := T) (k := 17) (f := 0.652045450)
      hT (by norm_num) (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    have hlog : Real.log T ≤ 20 := by
      rw [Real.log_le_iff_le_exp hT, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num,
        ← Real.exp_one_pow]
      exact (by norm_num [T] : T ≤ (2.7 : ℝ) ^ 20).trans
        (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
    have hlo : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT).mpr
      (Real.exp_one_lt_three.le.trans (by norm_num [T]))
    have hLlo : 16 ≤ Real.log (T / (2 * π)) := by
      have e16 : Real.exp 16 ≤ (2.8 : ℝ) ^ 16 := by
        rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) _
      rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
      exact (mul_le_mul e16 (show 2 * π ≤ 8 by linarith [Real.pi_lt_four])
        (by positivity) (by norm_num)).trans (by norm_num [T])
    have hloglog : Real.log (Real.log T) ≤ 4 := by
      rw [Real.log_le_iff_le_exp (by linarith), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        ← Real.exp_one_pow]
      exact hlog.trans ((by norm_num : (20 : ℝ) ≤ 2.7 ^ 4).trans
        (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _))
    have hR : countRemainder T ≤ 8 := by unfold countRemainder; linarith
    have hq0 : 0 ≤ countQ T := by
      have hlog0 : 0 < Real.log T := by linarith
      have hL0 : 0 < Real.log (T / (2 * π)) := by linarith
      unfold countQ
      positivity
    have hq : countQ T ≤ 0.000000001 := by
      have hlog0 : 0 < Real.log T := by linarith
      have hL0 : 0 < Real.log (T / (2 * π)) := by linarith
      unfold countQ
      rw [div_le_iff₀ (by positivity)]
      have hP : (16 : ℝ) ≤ Real.log T * Real.log (T / (2 * π)) := by
        simpa using mul_le_mul hlo hLlo (by norm_num : (0 : ℝ) ≤ 16) hlog0.le
      have h := mul_le_mul_of_nonneg_left hP (show 0 ≤ 0.000000001 * T by positivity)
      have hnum : 0.137 * Real.log T + 0.443 ≤ 0.000000001 * T * 16 := by
        norm_num [T]
        linarith
      linarith only [h, hnum]
    have hA := add_le_add (div_le_div_of_nonneg_left zero_le_one
      (by norm_num : (0 : ℝ) < 2 * 3.141592) (by linarith : 2 * 3.141592 ≤ 2 * π)) hq
    have hHlog : 0 ≤ Real.log ((30610000000 : ℝ) / (2 * π)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (by positivity)]
      linarith [Real.pi_lt_four]
    have hB : (1 + 5 * Real.log (T / (2 * π))) / (25 * T ^ 5) -
        (1 + 5 * Real.log ((30610000000 : ℝ) / (2 * π))) / (25 * (30610000000 : ℝ) ^ 5) ≤
        (1 + 5 * 17.652045450) / (25 * T ^ 5) :=
      (sub_le_self _ (by positivity)).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hR' : 2 * countRemainder T / T ^ 6 ≤ 16 / T ^ 6 := by gcongr; linarith
    have hA0 : 0 ≤ 1 / (2 * π) + countQ T := by positivity
    have htop := (mul_le_mul_of_nonneg_left hB hA0).trans
      (mul_le_mul_of_nonneg_right hA (by positivity))
    have hsum := add_le_add htop hR'
    simpa [zeroS2, S, show (5 : ℝ) ^ 2 = 25 by norm_num] using hsum
  have hδr : (r.deltaQ : ℝ) = δ := by norm_num [r, δ, PrintedRow.deltaQ]
  have hur : (r.uQ : ℝ) = u := by norm_num [r, u, PrintedRow.deltaQ, PrintedRow.uQ]
  have hK : rowEndpointX r ^ (-(1 / 2) : ℝ) ≤ K := by
    have h := endpoint_inverse_sqrt_le hr
    rw [hδr, hur, show r.logIndex = 43 by rfl] at h
    simpa [K] using h
  have hF : higherFactor 5 δ ≤ F := higherFactor_five_le hδ.le
  have hF0 := higherFactor_nonneg_S10 5 hδ.le
  have hExp : u / 2 ≤ Real.exp (u / 2) - 1 := by linarith [Real.add_one_le_exp (u / 2)]
  have hExp0 : 0 < Real.exp (u / 2) - 1 := hu.trans_le hExp
  have hquo : 2 * higherFactor 5 δ / ((Real.exp (u / 2) - 1) * δ ^ 5) ≤
      2 * F / (u / 2 * δ ^ 5) := by
    exact div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
  have hquo0 : 0 ≤ 2 * higherFactor 5 δ / ((Real.exp (u / 2) - 1) * δ ^ 5) := by positivity
  have hS0 : 0 ≤ S := by norm_num [S, T]
  have hK0 : 0 ≤ rowEndpointX r ^ (-(1 / 2) : ℝ) := by
    apply Real.rpow_nonneg
    unfold rowEndpointX
    apply div_nonneg
    · rw [show r.threshold = Real.exp 43 by norm_num [r, PrintedRow.threshold]]
      exact Real.exp_nonneg _
    · positivity
  have hmargin : (2 * F / (u / 2 * δ ^ 5)) * S * K ≤ 0.152266 := by
    norm_num [F, S, T, K, δ, u]
  have hmain := (mul_le_mul_of_nonneg_left hS2 hquo0).trans
    (mul_le_mul_of_nonneg_right hquo hS0)
  have h := ((mul_le_mul_of_nonneg_right hmain hK0).trans
    (mul_le_mul_of_nonneg_left hK (by positivity))).trans hmargin
  convert h using 1 <;> norm_num [r, T, δ, u, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB2BudgetS1k]

/-- Page 8 display 2.58 and page 13 Table 2. The third-band sum at
log threshold 43 fits its budget. CONDITIONAL ON the verified height
and Rosser's count. -/
theorem endpoint_sigma2_row43_le_budget (hRH : VerifiedHeight 30610000000)
    (hCount : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    let r : PrintedRow := ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩
    ∑ ρ ∈ s.filter (fun ρ => (r.height : ℝ) < |ρ.1.im| ∧ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ envelopeB2BudgetS1k r.logIndex := by
  dsimp only
  let r : PrintedRow := ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩
  have hmem : r ∈ tableTwo := by decide +kernel
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hmem
  have hX : 0 ≤ rowEndpointX r := by
    unfold rowEndpointX
    apply div_nonneg
    · rw [show r.threshold = Real.exp 43 by norm_num [r, PrintedRow.threshold]]
      exact Real.exp_nonneg _
    · positivity
  exact (sigma2_smoothing_sum_le (by decide : 2 ≤ r.m) hδ hu hX
    (by norm_num [r] : (1132491 : ℝ) ≤ r.height) (by norm_num [r]) hRH hCount s).trans
    row43_sigma2_derivative_le_budget

/-- Pages 7 and 8 displays 2.41 and 2.58. The degree-64 derivative
factor fits the separate third-band budget at the row with log threshold 150. -/
theorem row150_sigma2_derivative_le_budget :
    let r : PrintedRow := ⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩
    2 * higherFactor r.m r.deltaQ / ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
      zeroS2 r.m r.height * rowEndpointX r ^ (-(1 / 2) : ℝ) ≤ envelopeB2HighBudgetS1k r.logIndex := by
  dsimp only
  let r : PrintedRow := ⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩
  let δ : ℝ := 4685 / 10 ^ 12
  let u : ℝ := δ / 64
  let T : ℝ := 21029543983
  let F : ℝ := 2 * ((129 : ℕ).factorial : ℝ) / ((64 : ℕ).factorial : ℝ)
  let S : ℝ := 2 * ((1 + 64 * 25) / ((64 : ℝ) ^ 2 * T ^ 64)) + 20 / T ^ 65
  let K : ℝ := ((1 + δ / 2) / (1 - u / 2)) * (0.60653065975 : ℝ) ^ 150
  have hr : r ∈ tableTwo := by decide +kernel
  have hδ : 0 < δ := by norm_num [δ]
  have hu : 0 < u / 2 := by norm_num [u, δ]
  have hT : 0 < T := by norm_num [T]
  have hS2 : zeroS2 64 T ≤ S := by
    have hlog : Real.log T ≤ 25 := by
      rw [Real.log_le_iff_le_exp hT, show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num,
        ← Real.exp_one_pow]
      exact (by norm_num [T] : T ≤ (2.7 : ℝ) ^ 25).trans
        (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
    have hlog1 : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT).mpr
      (Real.exp_one_lt_three.le.trans (by norm_num [T]))
    have hπ : 1 ≤ (2 * π : ℝ) := by linarith [Real.pi_gt_d6]
    have hquot : T / (2 * π) ≤ T := div_le_self hT.le hπ
    have hL := (Real.log_le_log (by positivity) hquot).trans hlog
    have hL1 : 1 ≤ Real.log (T / (2 * π)) := by
      rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
      have hconst : Real.exp 1 * (2 * π) ≤ 3 * 8 :=
        mul_le_mul Real.exp_one_lt_three.le (by linarith [Real.pi_lt_four]) (by positivity) (by norm_num)
      exact hconst.trans (by norm_num [T])
    have hloglog : Real.log (Real.log T) ≤ 4 :=
      (Real.log_le_iff_le_exp (by linarith)).mpr (hlog.trans (by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
        exact (by norm_num : (25 : ℝ) ≤ 2.7 ^ 4).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)))
    have hR : countRemainder T ≤ 10 := by unfold countRemainder; linarith
    have hQ0 : 0 ≤ countQ T := by
      have : 0 < Real.log T := by linarith
      have : 0 < Real.log (T / (2 * π)) := by linarith
      unfold countQ
      positivity
    have hQ : countQ T ≤ 1 := by
      have h₁ : 0 < Real.log T := by linarith
      have h₂ : 0 < Real.log (T / (2 * π)) := by linarith
      unfold countQ
      rw [div_le_iff₀ (by positivity), one_mul]
      have hP : T ≤ T * Real.log T * Real.log (T / (2 * π)) := by
        exact (le_mul_of_one_le_right hT.le hlog1).trans
          (le_mul_of_one_le_right (by positivity) hL1)
      exact (show 0.137 * Real.log T + 0.443 ≤ T by norm_num [T]; linarith).trans hP
    have hA0 : 0 ≤ 1 / (2 * π) + countQ T := by positivity
    have hA : 1 / (2 * π) + countQ T ≤ 2 := by
      have := (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hπ)
      linarith
    have hHlog : 0 ≤ Real.log ((30610000000 : ℝ) / (2 * π)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (by positivity)]
      linarith [Real.pi_lt_four]
    have hB : (1 + 64 * Real.log (T / (2 * π))) / (64 ^ 2 * T ^ 64) -
        (1 + 64 * Real.log ((30610000000 : ℝ) / (2 * π))) / (64 ^ 2 * (30610000000 : ℝ) ^ 64) ≤
        (1 + 64 * 25) / (64 ^ 2 * T ^ 64) :=
      (sub_le_self _ (by positivity)).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hR' : 2 * countRemainder T / T ^ 65 ≤ 20 / T ^ 65 := by gcongr; linarith
    have htop := (mul_le_mul_of_nonneg_left hB hA0).trans
      (mul_le_mul_of_nonneg_right hA (by positivity))
    simpa [zeroS2, S] using add_le_add htop hR'
  have hF : higherFactor 64 δ ≤ F := by
    refine (higher_factor_bound 64 hδ).trans ?_
    have hQ : ((1 + δ) ^ (2 * 64 + 3 : ℕ) - 1) / (δ * (2 * (64 : ℝ) + 3)) ≤ 2 ^ 2 := by
      norm_num [δ]
    have hS := Real.sqrt_le_iff.mpr ⟨(by norm_num : (0 : ℝ) ≤ 2), hQ⟩
    have hD : (1 : ℝ) ≤ Real.sqrt (2 * 64 + 1) := by
      apply Real.le_sqrt_of_sq_le
      norm_num
    have hnum := mul_le_mul_of_nonneg_right hS
      (show (0 : ℝ) ≤ ((129 : ℕ).factorial : ℝ) by positivity)
    have hden : ((64 : ℕ).factorial : ℝ) ≤ ((64 : ℕ).factorial : ℝ) * Real.sqrt (2 * 64 + 1) :=
      le_mul_of_one_le_right (by positivity) hD
    unfold lambdaHigher F
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  have hF0 := higherFactor_nonneg_S10 64 hδ.le
  have hδr : (r.deltaQ : ℝ) = δ := by norm_num [r, δ, PrintedRow.deltaQ]
  have hur : (r.uQ : ℝ) = u := by norm_num [r, δ, u, PrintedRow.deltaQ, PrintedRow.uQ]
  have hK : rowEndpointX r ^ (-(1 / 2) : ℝ) ≤ K := by
    have h := endpoint_inverse_sqrt_le hr
    rw [hδr, hur, show r.logIndex = 150 by rfl] at h
    simpa [K] using h
  have hExp : u / 2 ≤ Real.exp (u / 2) - 1 := by linarith [Real.add_one_le_exp (u / 2)]
  have hExp0 : 0 < Real.exp (u / 2) - 1 := hu.trans_le hExp
  have hquo : 2 * higherFactor 64 δ / ((Real.exp (u / 2) - 1) * δ ^ 64) ≤
      2 * F / (u / 2 * δ ^ 64) := by
    exact div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
  have hquo0 : 0 ≤ 2 * higherFactor 64 δ / ((Real.exp (u / 2) - 1) * δ ^ 64) := by positivity
  have hS0 : 0 ≤ S := by positivity
  have hK0 : 0 ≤ rowEndpointX r ^ (-(1 / 2) : ℝ) := by
    apply Real.rpow_nonneg
    unfold rowEndpointX
    apply div_nonneg
    · rw [show r.threshold = Real.exp 150 by norm_num [r, PrintedRow.threshold]]
      exact Real.exp_nonneg _
    · positivity
  have hmargin : (2 * F / (u / 2 * δ ^ 64)) * S * K ≤ 0.000001 := by
    norm_num [F, S, T, K, δ, u, Nat.factorial]
  have hmain := (mul_le_mul_of_nonneg_left hS2 hquo0).trans
    (mul_le_mul_of_nonneg_right hquo hS0)
  have h := ((mul_le_mul_of_nonneg_right hmain hK0).trans
    (mul_le_mul_of_nonneg_left hK (by positivity))).trans hmargin
  convert h using 1 <;> norm_num [r, T, δ, u, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB2HighBudgetS1k]

/-- Page 8 display 2.58 and page 13 Table 2. The third-band sum at
log threshold 150 fits its budget. CONDITIONAL ON the verified height
and Rosser's count. -/
theorem endpoint_sigma2_row150_le_budget (hRH : VerifiedHeight 30610000000)
    (hCount : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    let r : PrintedRow := ⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩
    ∑ ρ ∈ s.filter (fun ρ => (r.height : ℝ) < |ρ.1.im| ∧ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ envelopeB2HighBudgetS1k r.logIndex := by
  dsimp only
  let r : PrintedRow := ⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩
  have hmem : r ∈ tableTwo := by decide +kernel
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hmem
  have hX : 0 ≤ rowEndpointX r := by
    unfold rowEndpointX
    apply div_nonneg
    · rw [show r.threshold = Real.exp 150 by norm_num [r, PrintedRow.threshold]]
      exact Real.exp_nonneg _
    · positivity
  exact (sigma2_smoothing_sum_le (by decide : 2 ≤ r.m) hδ hu hX
    (by norm_num [r] : (1132491 : ℝ) ≤ r.height) (by norm_num [r]) hRH hCount s).trans
    row150_sigma2_derivative_le_budget

end LeanLab.KadiriLumley2014.Task796
