/-
P0088 pages 11 and 12 display 42 in the unit first factor case.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.UpperHalfLemma34Clean788
import LeanLab.KumchevLiu2007.TypeTwoExponentTwo788

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory Filter LeanLab.KumchevLiu2007 Eq33RouteD Prep1122KLLemma31Cases
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 11 display 42 in Case 1 of Lemma 3.4 with the unit first
factor. The cutoff gives the logarithmic margin for the corrected Type I estimate. -/
theorem lemma34_case_one_clean (A : ℝ) (hA : 0 < A) :
    type_of% (Prep1122KLLemma34Cases.case_one A hA) := by
  obtain ⟨B1, hB1, h⟩ := upper_half_type_one_corrected_clean A hA
  refine ⟨B1, hB1, fun B hB => ?_⟩
  obtain ⟨C, x1, hC, hx1, k⟩ := h B hB
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (2 * B) (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (by norm_num : (0 : ℝ) < 1))
  refine ⟨C, max x1 (max T 3), hC, hx1.trans (le_max_left _ _), ?_⟩
  intro x y hx hy1 hy2 α q a hcop hqP hqQ happ z hz2 hz D hD1 hDL
  have hxa : x1 ≤ x := (le_max_left _ _).trans hx
  have hxT : T ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx3 : 3 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    linarith [Real.exp_one_lt_d9]
  have hL : 0 < Real.log x := lt_of_lt_of_le one_pos hL1
  have hPB : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hL B
  have hB0 : 0 < B := lt_of_lt_of_le hB1 hB
  have hP1 : 1 ≤ Real.log x ^ B := Real.one_le_rpow hL1 hB0.le
  have hPP : Real.log x ^ (2 * B) = Real.log x ^ B * Real.log x ^ B := by
    rw [show (2 : ℝ) * B = B + B by ring, Real.rpow_add hL]
  have h2B : Real.log x ^ (2 * B) ≤ x ^ (1 / 4 : ℝ) := by
    have h := hT x hxT
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL (2 * B)),
      abs_of_pos (Real.rpow_pos_of_pos hx0 (1 / 4 : ℝ)), one_mul] at h
    exact h
  have hDM : D ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ B := by
    rw [le_div_iff₀ hPB]
    calc
      D * Real.log x ^ B ≤ Real.log x ^ B * Real.log x ^ B :=
        mul_le_mul_of_nonneg_right hDL hPB.le
      _ = Real.log x ^ (2 * B) := hPP.symm
      _ ≤ x ^ (1 / 4 : ℝ) := h2B
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hyP : Real.sqrt x * Real.log x ^ B ≤ y := by
    have h1 : z * Real.log x ^ (2 * B) ≤ y / Real.sqrt x := by
      rwa [le_div_iff₀ (Real.rpow_pos_of_pos hL _)] at hz
    rw [le_div_iff₀ hsq] at h1
    have h2 : 2 * Real.log x ^ (2 * B) ≤ z * Real.log x ^ (2 * B) :=
      mul_le_mul_of_nonneg_right hz2 (Real.rpow_pos_of_pos hL _).le
    rw [hPP] at h1 h2
    nlinarith [mul_pos hPB hPB, mul_pos hsq hPB]
  have hk := k x y hxa hyP hy2 α q a hcop hqP hqQ happ
    (fun m => if Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) < z then
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0)
    (fun m => by simpa using Eq33RouteD.LargeRight1122.moebius_coeff_norm_le z m) D hD1 hDM
  refine le_of_eq_of_le ?_ hk
  refine intervalIntegral.integral_congr fun t _ => ?_
  refine congrArg (fun f : ℂ => ‖f‖ ^ 2) (Finset.sum_congr rfl fun n _ => ?_)
  rw [Eq33RouteD.LargeRight1122.moebius_block_eq z D n]


/-- P0088 page 11 display 42 in Case 2 of Lemma 3.4 with the unit first
factor. The two coefficients satisfy the divisor bound with exponent one. -/
theorem lemma34_case_two_clean (A : ℝ) (hA : 0 < A) :
    type_of% (Prep1122KLLemma34Cases.case_two A hA) := by
  obtain ⟨B1, hB1, h⟩ := lemma32_divisor_exponent_le_two A 1 hA one_pos (by norm_num)
  refine ⟨B1, hB1, fun B hB => ?_⟩
  obtain ⟨C, x1, hC, hx1, k⟩ := h B hB
  refine ⟨C, max x1 3, hC, hx1.trans (le_max_left _ _), ?_⟩
  intro x y hx hy1 hy2 α q a hcop hqP hqQ happ z hz2 hz D hDL hDU
  have hxa : x1 ≤ x := (le_max_left _ _).trans hx
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hPB : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hL B
  have hk := k x y hxa hy1 hy2 α q a hcop hqP hqQ happ
    (fun m => if Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) < z then
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0)
    (fun _ => 1)
    (fun m hm => mu_weight_bound z m hm)
    (fun k hk => by
      rw [norm_one, Real.rpow_one]
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk⟩)
    D hDL hDU
  refine le_of_eq_of_le ?_ hk
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (by linarith)] at ht
  simp only [mul_one]
  rw [integrand_eq hx0 hy2 ht.1 ht.2 (hPB.trans_le hDL)]

/-- P0088 pages 11 and 12 display 42 in Case 3 of Lemma 3.4 with the unit
first factor. Finite comparison removal gives a divisor bounded Type II
sum and costs twenty logarithmic powers. -/
theorem lemma34_case_three_clean (A : ℝ) (hA : 0 < A) :
    type_of% (Prep1122KLLemma34Cases.case_three A hA) := by
  obtain ⟨B0, hB0, h⟩ := upper_half_type_two (A + 20) (by linarith)
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x1, hC, hx1, hII⟩ := h B hB
  refine ⟨C, max x1 (max 6 (Real.exp 3)), hC, hx1.trans (le_max_left _ _), ?_⟩
  intro x y hx hyLo hyHi α q a hcop hqLo hqHi hdir z hz2 hz D hD
  have hx1' := (le_max_left x1 _).trans hx
  have hxRest := (le_max_right x1 _).trans hx
  have hx6 : 6 ≤ x := (le_max_left _ _).trans hxRest
  have hxpos : 0 < x := by linarith
  have hL3 : 3 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hxpos).mpr ((le_max_right _ _).trans hxRest)
  have hL : 0 < Real.log x := by linarith
  have hBpos := hB0.trans_le hB
  let P := Real.log x ^ B
  let V := y / Real.sqrt x / P
  have hP : 1 < P := Real.one_lt_rpow (by linarith) hBpos
  have hP0 : 0 < P := one_pos.trans hP
  have hV : 1 < V := by
    have hPP : Real.log x ^ (2 * B) = P * P := by
      rw [show (2 : ℝ) * B = B + B by ring, Real.rpow_add hL]
    have hz' := hz
    rw [hPP, le_div_iff₀ (mul_pos hP0 hP0)] at hz'
    dsimp only [V]
    rw [lt_div_iff₀ hP0, one_mul]
    nlinarith [mul_le_mul_of_nonneg_right hz2 (mul_pos hP0 hP0).le,
      mul_lt_mul_of_pos_right hP hP0]
  obtain ⟨M, hMP, hMV, u, v, hu, hv, hsep⟩ :=
    upper_half_case_three_general B x y z D α hBpos hx6 hL3 hyHi hz2 hz
  have hScale : Real.log x ^ (20 : ℝ) * (C * y ^ 2 / Real.log x ^ (A + 20)) =
      C * y ^ 2 / Real.log x ^ A := by
    rw [Real.rpow_add hL]
    field_simp
  have hBound := hII x y hx1' hyLo hyHi α q a hcop hqLo hqHi hdir u v hu hv M hMP hMV
  refine le_trans ?_ (hsep.trans ((mul_le_mul_of_nonneg_left hBound
    (Real.rpow_nonneg hL.le _)).trans hScale.le))
  apply le_of_eq
  refine intervalIntegral.integral_congr fun t _ => ?_
  refine congrArg (fun f : ℂ => ‖f‖ ^ 2) (Finset.sum_congr rfl fun n _ => ?_)
  congr 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Case3Core1122.moebius_block_case3_factor z V D hV hD n hn.ne'

end LeanLab.KumchevLiu2007.BlockSplit628
