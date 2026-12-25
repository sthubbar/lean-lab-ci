/- Job B1 unit 23: proof of LEAF_f8732_principal_upper_window_second. AI wrote the Lean code. -/
/-
The filter on the second upper window is empty, so the integrand is the squared reference term.
That reference integral is bounded by the proof already written in
SPLIT_LEAF_f8732_principal_upper_window_second_reference_bound, copied here with every helper made
private, so that the target file can import this file without an import cycle or a name clash.
-/
import LeanLab.BHP1997.SPLIT_LEAF_f8732_mean_square_sum_principal
import LeanLab.BHP1997.DQ517StrongPNTInput

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open LeanLab.BHP1997.LowerShortC165 LeanLab.BHP1997.Decomp514a
set_option maxHeartbeats 20000000
open MeasureTheory

private theorem theta_sum_eq_b1u23 (n : ℕ) : Chebyshev.theta (n : ℝ) = ∑ m ∈ Finset.Ioc 0 n, primeWeight m * Real.log m := by
  rw [Chebyshev.theta, Nat.floor_natCast, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold primeWeight
  split_ifs <;> simp
private theorem theta_error_sharp_b1u23 (N : ℝ) : ∃ C X : ℝ, 0 < C ∧ ∀ x : ℝ, X ≤ x → |Chebyshev.theta x - x| ≤ C * x * Real.exp (-N * Real.log x ^ (1 / 3 : ℝ)) := by
  obtain ⟨C1, X1, hC1, hψ⟩ := DQ517StrongPNTInput.psi_error_stretched N; set M := max 343 (max ((6 * |N|) ^ 3) 36) with hM
  refine ⟨max C1 0 + 4, Real.exp M + max X1 2 + 2, by positivity, fun x hx => ?_⟩
  have hXe : Real.exp M ≤ x := (by have h2 : (0 : ℝ) ≤ max X1 2 + 2 := (by positivity); linarith); have hXL : max X1 2 + 2 ≤ x := (by have h1 : (0 : ℝ) ≤ Real.exp M := (Real.exp_pos M).le; linarith); have hx1 : 1 < x := (by have h1 : (1 : ℝ) < Real.exp M := (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith [le_max_left (343:ℝ) (max ((6 * |N|) ^ 3) 36)])); linarith); have hx0 : 0 < x := (by linarith); have hxX1 : X1 ≤ x := (by have : X1 ≤ max X1 2 := le_max_left _ _; linarith); set L := Real.log x with hL; have hL0 : 0 < L := Real.log_pos hx1; have hMe : M ≤ L := (by have h := Real.log_le_log (Real.exp_pos M) hXe; rwa [Real.log_exp] at h); have h343M : (343 : ℝ) ≤ M := le_max_left _ _; have hL343 : 343 ≤ L := h343M.trans hMe
  have hcubeM : (6 * |N|) ^ 3 ≤ M :=
    (le_max_left ((6 * |N|) ^ 3) 36).trans (le_max_right 343 (max ((6 * |N|) ^ 3) 36))
  have hLcube : (6 * |N|) ^ 3 ≤ L := hcubeM.trans hMe
  have hu6 : 6 * |N| ≤ L ^ (1 / 3 : ℝ) := by
    have h1 : ((6 * |N|) ^ 3) ^ (1 / 3 : ℝ) ≤ L ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hLcube (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ 6 * |N|),
      show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h1
    exact h1
  have hu0 : 0 ≤ L ^ (1 / 3 : ℝ) := Real.rpow_nonneg hL0.le _
  have hNL : N * L ^ (1 / 3 : ℝ) ≤ L / 6 := by
    have h4 : 6 * (|N| * L ^ (1 / 3 : ℝ)) ≤ L := by
      have h5 : 6 * (|N| * L ^ (1 / 3 : ℝ)) ≤ L ^ (1 / 3 : ℝ) * L ^ (1 / 3 : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right hu6 hu0
        calc 6 * (|N| * L ^ (1 / 3 : ℝ)) = (6 * |N|) * L ^ (1 / 3 : ℝ) := by ring
          _ ≤ L ^ (1 / 3 : ℝ) * L ^ (1 / 3 : ℝ) := hm
      calc 6 * (|N| * L ^ (1 / 3 : ℝ)) ≤ L ^ (1 / 3 : ℝ) * L ^ (1 / 3 : ℝ) := h5
        _ = L ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hL0]; norm_num
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = L := Real.rpow_one L
    have h6 : N * L ^ (1 / 3 : ℝ) ≤ |N| * L ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self N) hu0
    linarith
  have hpoly : 2 * L ≤ Real.exp (L / 3) := (by have h := Real.pow_div_factorial_le_exp (L / 3) (by positivity) 2; have h2 : ((L / 3) ^ 2) / ((Nat.factorial 2 : ℕ) : ℝ) = L ^ 2 / 18 := (by norm_num [Nat.factorial]; ring); rw [h2] at h; nlinarith); have htwo : 2 * L ≤ Real.exp (L / 2 - N * L ^ (1 / 3 : ℝ)) := (by refine hpoly.trans (Real.exp_le_exp.mpr ?_); linarith); have hxexp : x = Real.exp L := (Real.exp_log hx0).symm; have hsq : Real.sqrt x = Real.exp (L / 2) := by rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0, hL]; congr 1; ring
  have hmain : 2 * Real.sqrt x * Real.log x ≤ x * Real.exp (-N * L ^ (1 / 3 : ℝ)) := by
    have hEN : Real.exp (L / 2) * Real.exp (L / 2 - N * L ^ (1 / 3 : ℝ)) =
        Real.exp (-N * L ^ (1 / 3 : ℝ)) * Real.exp L := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc 2 * Real.sqrt x * Real.log x = Real.exp (L / 2) * (2 * L) := by rw [hsq, hL]; ring
      _ ≤ Real.exp (L / 2) * Real.exp (L / 2 - N * L ^ (1 / 3 : ℝ)) := by gcongr
      _ = Real.exp (-N * L ^ (1 / 3 : ℝ)) * Real.exp L := hEN
      _ = x * Real.exp (-N * L ^ (1 / 3 : ℝ)) := by rw [hxexp, mul_comm]
  have hθ : |Chebyshev.theta x - x| ≤ |Chebyshev.theta x - Chebyshev.psi x| +
      |Chebyshev.psi x - x| := by
    rw [show Chebyshev.theta x - x = (Chebyshev.theta x - Chebyshev.psi x) +
      (Chebyshev.psi x - x) by ring]
    exact abs_add_le _ _
  have hψθ : |Chebyshev.theta x - Chebyshev.psi x| ≤ 2 * Real.sqrt x * Real.log x := (by rw [abs_sub_comm]; exact Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx1.le); have hpsi : |Chebyshev.psi x - x| ≤ C1 * x * Real.exp (-N * L ^ (1 / 3 : ℝ)) := by rw [hL]; exact hψ x hxX1
  calc |Chebyshev.theta x - x| ≤ 2 * Real.sqrt x * Real.log x + C1 * x *
        Real.exp (-N * L ^ (1 / 3 : ℝ)) := hθ.trans (add_le_add hψθ hpsi)
    _ ≤ x * Real.exp (-N * L ^ (1 / 3 : ℝ)) + C1 * x *
        Real.exp (-N * L ^ (1 / 3 : ℝ)) := by gcongr
    _ = (C1 + 1) * (x * Real.exp (-N * L ^ (1 / 3 : ℝ))) := by ring
    _ ≤ (max C1 0 + 4) * (x * Real.exp (-N * L ^ (1 / 3 : ℝ))) := by have h4 : C1 + 1 ≤ max C1 0 + 4 := (by have := le_max_left C1 0; linarith); exact mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = (max C1 0 + 4) * x * Real.exp (-N * L ^ (1 / 3 : ℝ)) := by ring
private theorem sum_Ico_telescope_b1u23 (f : ℕ → ℝ) (a : ℕ) : ∀ n : ℕ,
    ∑ k ∈ Finset.Ico a (a + n), (f k - f (k + 1)) = f a - f (a + n)
  | 0 => by simp
  | (n + 1) => by
    have h : a + (n + 1) = (a + n) + 1 := (by ring); rw [h, Finset.sum_Ico_succ_top (by omega), sum_Ico_telescope_b1u23 f a n]; ring
private theorem variation_inv_log_b1u23 (P i : ℕ) (hP : 3 ≤ P) (hPi : P ≤ i) : ∑ k ∈ Finset.Ico P i, |1 / Real.log ((k + 1 : ℕ) : ℝ) - 1 / Real.log (k : ℝ)| ≤ 1 := by
  have hmono : ∀ k : ℕ, 2 ≤ k → 1 / Real.log ((k + 1 : ℕ) : ℝ) ≤ 1 / Real.log (k : ℝ) := by intro k hk; have hk2 : (2 : ℝ) ≤ k := (by exact_mod_cast hk); have hk0 : (0 : ℝ) < k := (by linarith); have hlt : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := (by push_cast; linarith); have hlog : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith); have hlog' : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_le_log hk0 hlt; exact one_div_le_one_div_of_le hlog hlog'
  have hterm : ∀ k ∈ Finset.Ico P i,
      |1 / Real.log ((k + 1 : ℕ) : ℝ) - 1 / Real.log (k : ℝ)| =
        1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
    intro k hk; obtain ⟨hk1, -⟩ := Finset.mem_Ico.mp hk; have h2 : 2 ≤ k := (by omega); have hle := hmono k h2; have hnn : (0 : ℝ) ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := (by linarith); rw [abs_sub_comm, abs_of_nonneg hnn]
  rw [Finset.sum_congr rfl hterm]; have hi : P + (i - P) = i := Nat.add_sub_of_le hPi
  have htel := sum_Ico_telescope_b1u23 (fun k => 1 / Real.log (k : ℝ)) P (i - P)
  rw [hi] at htel; rw [htel]; have hfl : 1 / Real.log (P : ℝ) ≤ 1 := (by have h3 : (3 : ℝ) ≤ P := (by exact_mod_cast hP); have h1 : 1 ≤ Real.log (P : ℝ) := (by rw [← Real.log_exp 1]; refine Real.log_le_log (Real.exp_pos 1) ?_; have := Real.exp_one_lt_d9; linarith); have h0 : 0 < Real.log (P : ℝ) := (by linarith); rw [div_le_one h0]; exact h1); have hpos : 0 ≤ 1 / Real.log ((i : ℝ)) := (by have hi3 : (3 : ℝ) ≤ (i : ℝ) := (by have h1 : (3 : ℝ) ≤ (P : ℝ) := (by exact_mod_cast hP); have h2 : (P : ℝ) ≤ (i : ℝ) := (by exact_mod_cast hPi); linarith); have : 0 < Real.log (i : ℝ) := Real.log_pos (by linarith); positivity); linarith
private theorem mul_exp_rpow_le_max_b1u23 {N' : ℝ} (hN' : 0 < N') {t T : ℝ} (ht : 1 ≤ t) (htT : t ≤ T) : t * Real.exp (-N' * Real.log t ^ (1 / 3 : ℝ)) ≤ max 1 (T * Real.exp (-N' * Real.log T ^ (1 / 3 : ℝ))) := by
  have ht0 : 0 < t := (by linarith); have hT0 : 0 < T := (by linarith); set u := Real.log t with hu; set U := Real.log T with hU; set a := u ^ (1 / 3 : ℝ) with ha; set b := U ^ (1 / 3 : ℝ) with hb; have hu0 : 0 ≤ u := Real.log_nonneg ht; have hU0 : 0 ≤ U := Real.log_nonneg (by linarith); have ha0 : 0 ≤ a := Real.rpow_nonneg hu0 _; have hb0 : 0 ≤ b := Real.rpow_nonneg hU0 _; have huab : a ^ 3 = u := (by rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hu0]; norm_num); have hUab : b ^ 3 = U := (by rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hU0]; norm_num); have hle : a ≤ b := (by have h1 : u ≤ U := (by rw [hu, hU]; exact Real.log_le_log ht0 htT); exact Real.rpow_le_rpow hu0 h1 (by norm_num)); have ht_exp : t = Real.exp (a ^ 3) := (by rw [huab, Real.exp_log ht0]); have hT_exp : T = Real.exp (b ^ 3) := (by rw [hUab, Real.exp_log hT0]); have harg : -N' * Real.log t ^ (1 / 3 : ℝ) = -N' * a := (by rw [← hu, ← ha]); have hargT : -N' * Real.log T ^ (1 / 3 : ℝ) = -N' * b := (by rw [← hU, ← hb]); rw [ht_exp, harg, hT_exp, hargT]; rcases le_or_gt (N' / 3) (a ^ 2) with hcase | hcase
  ·
    have hmono : a ^ 3 - N' * a ≤ b ^ 3 - N' * b := by have h1 : b ^ 3 - a ^ 3 = (b - a) * (b ^ 2 + b * a + a ^ 2) := (by ring); have h2 : 3 * a ^ 2 ≤ b ^ 2 + b * a + a ^ 2 := (by nlinarith); have h3 : 0 ≤ b - a := (by linarith); have h4 : N' * (b - a) ≤ (b - a) * 3 * a ^ 2 := (by have : N' ≤ 3 * a ^ 2 := (by linarith); nlinarith); have h5 : (b - a) * (3 * a ^ 2) ≤ (b - a) * (b ^ 2 + b * a + a ^ 2) := (by exact mul_le_mul_of_nonneg_left h2 h3); nlinarith
    calc Real.exp (a ^ 3) * Real.exp (-N' * a)
        = Real.exp (a ^ 3 - N' * a) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (b ^ 3 - N' * b) := Real.exp_le_exp.mpr hmono
      _ = Real.exp (b ^ 3) * Real.exp (-N' * b) := by rw [← Real.exp_add]; ring_nf
      _ ≤ max 1 (Real.exp (b ^ 3) * Real.exp (-N' * b)) := le_max_right _ _
  ·
    have hsmall : a ^ 3 - N' * a ≤ 0 := by have h2 : a ^ 2 * a = a ^ 3 := (by ring); nlinarith
    calc Real.exp (a ^ 3) * Real.exp (-N' * a)
        = Real.exp (a ^ 3 - N' * a) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hsmall
      _ = 1 := Real.exp_zero
      _ ≤ max 1 (Real.exp (b ^ 3) * Real.exp (-N' * b)) := le_max_left _ _
private theorem prime_weight_small_b1u23 : ∀ k : ℕ, k ≤ 4 → |primeWeight k - 1 / Real.log (k : ℝ)| ≤ 3 := by
  intro k hk
  have hpk1 : primeWeight k ≤ 1 := by unfold primeWeight; split_ifs <;> norm_num
  have hpk0 : 0 ≤ primeWeight k := by unfold primeWeight; split_ifs <;> norm_num
  have hlog : |1 / Real.log (k : ℝ)| ≤ 2 := by
    interval_cases k
    · simp
    · simp
    · have h1 : (0.5 : ℝ) ≤ Real.log 2 := (by have := Real.log_two_gt_d9; linarith); have h2 : 0 < Real.log 2 := (by linarith); have h3 : (Real.log 2)⁻¹ ≤ 2 := (by rw [inv_le_iff_one_le_mul₀ h2]; nlinarith); rw [abs_of_pos (by positivity), one_div]; exact h3
    · have h1 : (1 : ℝ) ≤ Real.log 3 := by
        rw [Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 3)]; have := Real.exp_one_lt_d9; linarith
      have h2 : 0 < Real.log 3 := (by linarith); have h3 : 1 / Real.log (3 : ℝ) ≤ 2 := (div_le_iff₀ h2).mpr (by nlinarith); rw [abs_of_pos (by positivity)]; simpa using h3
    · have h1 : (1 : ℝ) ≤ Real.log 4 := by
        rw [Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 4)]; have := Real.exp_one_lt_d9; linarith
      have h2 : 0 < Real.log 4 := (by linarith); have h3 : 1 / Real.log (4 : ℝ) ≤ 2 := (div_le_iff₀ h2).mpr (by nlinarith); rw [abs_of_pos (by positivity)]; simpa using h3
  calc |primeWeight k - 1 / Real.log (k : ℝ)| ≤ |primeWeight k| + |1 / Real.log (k : ℝ)| :=
        abs_sub _ _
    _ ≤ 1 + 2 := by have : |primeWeight k| = primeWeight k := abs_of_nonneg hpk0; rw [this]; linarith
    _ = 3 := by norm_num
set_option maxHeartbeats 2000000 in
private theorem prime_prefix_level_exp_b1u23 {c : ℝ} (hc : 0 < c) (N : ℝ) (hN : 0 < N) : ∃ Cq : ℝ, 0 < Cq ∧ ∀ X : ℝ, Cq ≤ X → ∀ Y : ℝ, X ^ c ≤ Y → Y ≤ X → ∀ L i : ℕ, L ≤ i → (i : ℝ) ≤ Y → |∑ k ∈ Finset.Ioc L i, (primeWeight k - 1 / Real.log (k : ℝ))| ≤ Cq * Y * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
  set N' := N / c ^ (1 / 3 : ℝ) + 1 with hN'def; have hc3 : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc _; have hN'pos : 0 < N' := (by positivity); have hN'c : N ≤ N' * c ^ (1 / 3 : ℝ) := (by have h1 : (N / c ^ (1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) = N := (by field_simp); nlinarith [h1, hc3]); obtain ⟨C1, X1, hC1, hθ⟩ := theta_error_sharp_b1u23 N'; set K : ℝ := 16 * (C1 + (Real.log 4 + 5) * (|X1| + 1) + 3) + Real.exp (max 2 ((|N| / c + 1) ^ 3 + 1))
    with hK
  refine ⟨K, by positivity, fun X hX Y hY hYX L i hLi hiY => ?_⟩
  have hXe : Real.exp (max 2 ((|N| / c + 1) ^ 3 + 1)) ≤ X := (by have h1 : Real.exp (max 2 ((|N| / c + 1) ^ 3 + 1)) ≤ K := (by rw [hK]; have h2 : (0 : ℝ) ≤ 16 * (C1 + (Real.log 4 + 5) * (|X1| + 1) + 3) := (by positivity); linarith); linarith); have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXe
  have hL1 : 1 ≤ Real.log X := by
    have h1 : Real.exp 1 ≤ Real.exp (max 2 ((|N| / c + 1) ^ 3 + 1)) :=
      Real.exp_le_exp.mpr (le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_left (2 : ℝ) _))
    have h2 := Real.log_le_log (Real.exp_pos 1) (h1.trans hXe); rwa [Real.log_exp] at h2
  have hX3 : (3 : ℝ) ≤ X := by
    have h2 : (2 : ℝ) ≤ Real.log X := by
      have h2' : (2 : ℝ) ≤ max 2 ((|N| / c + 1) ^ 3 + 1) := le_max_left (2 : ℝ) _
      have h3 : Real.exp 2 ≤ Real.exp (max 2 ((|N| / c + 1) ^ 3 + 1)) :=
        Real.exp_le_exp.mpr h2'
      have h4 : Real.exp 2 ≤ X := le_trans h3 hXe; have h5 := Real.log_le_log (Real.exp_pos 2) h4; rwa [Real.log_exp] at h5
    have h3 : (7 : ℝ) ≤ Real.exp 2 := (by have h4 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9; have h5 : Real.exp 2 = Real.exp 1 * Real.exp 1 := (by rw [← Real.exp_add]; norm_num); nlinarith [Real.exp_pos 1]); have h4 : X = Real.exp (Real.log X) := (Real.exp_log hX0).symm; rw [h4]
    calc (3 : ℝ) ≤ Real.exp 2 := by linarith
      _ ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr h2
  set E := Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) with hE; have hE0 : 0 < E := Real.exp_pos _; have hY0 : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hX0 c) hY; have hY1 : 1 ≤ Y := le_trans (Real.one_le_rpow (by linarith) hc.le) hY
  have hLc : N * Real.log X ^ (1 / 3 : ℝ) ≤ c * Real.log X := by
    have hM : |N| / c + 1 ≤ Real.log X ^ (1 / 3 : ℝ) := by
      have h1 : max 2 ((|N| / c + 1) ^ 3 + 1) ≤ Real.log X := (by have h2 : Real.exp (max 2 ((|N| / c + 1) ^ 3 + 1)) ≤ X := hXe; have h3 := Real.log_le_log (Real.exp_pos _) h2; rwa [Real.log_exp] at h3); have h3 : (|N| / c + 1) ^ 3 ≤ max 2 ((|N| / c + 1) ^ 3 + 1) := (by have h4 : (|N| / c + 1) ^ 3 + 1 ≤ max 2 ((|N| / c + 1) ^ 3 + 1) := le_max_right _ _; linarith); have h4 : (|N| / c + 1) ^ 3 ≤ Real.log X := le_trans h3 h1
      have h5 : ((|N| / c + 1) ^ 3) ^ (1 / 3 : ℝ) ≤ Real.log X ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h4 (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ |N| / c + 1),
        show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h5
      exact h5
    set M := Real.log X ^ (1 / 3 : ℝ) with hMdef; have hM0 : 0 ≤ M := (by positivity); have hM1 : 1 ≤ M := (by have habs : (0 : ℝ) ≤ |N| / c := (by positivity); linarith); have hcM : |N| ≤ c * M := (by have h1 : |N| / c ≤ M := (by linarith); have h2 := mul_le_mul_of_nonneg_right h1 hc.le; have h3 : |N| / c * c = |N| := div_mul_cancel₀ _ hc.ne'; rw [h3] at h2; nlinarith); have hcube : M ^ 3 = Real.log X := (by rw [hMdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num); have habs : N * M ≤ |N| * M := (by have := le_abs_self N; nlinarith); have h1 : |N| * M ≤ (c * M) * M := mul_le_mul_of_nonneg_right hcM hM0
    have h2 : (c * M) * M ≤ c * M ^ 3 := by
      have h3 : M * M ≤ M ^ 3 := by nlinarith
      calc (c * M) * M = c * (M * M) := by ring
        _ ≤ c * M ^ 3 := by exact mul_le_mul_of_nonneg_left h3 hc.le
    calc N * M ≤ |N| * M := habs
      _ ≤ (c * M) * M := h1
      _ ≤ c * M ^ 3 := h2
      _ = c * Real.log X := by rw [hcube]
  have hYE : 1 ≤ Y * E := by
    have h1 : Real.exp (c * Real.log X) ≤ Y := (by rw [← Real.log_rpow hX0, Real.exp_log (Real.rpow_pos_of_pos hX0 c)]; exact hY); have h2 : Real.exp (-(c * Real.log X)) ≤ E := by rw [hE]; apply Real.exp_le_exp.mpr; linarith
    calc (1 : ℝ) = Real.exp (c * Real.log X) * Real.exp (-(c * Real.log X)) := by
          rw [← Real.exp_add]; ring_nf; simp
      _ ≤ Y * E := by refine mul_le_mul h1 h2 (by positivity) (by positivity)
  set EY := Real.exp (-N' * Real.log Y ^ (1 / 3 : ℝ)) with hEY
  have hEYE : EY ≤ E := by
    rw [hEY, hE]; apply Real.exp_le_exp.mpr; have hlogY : c * Real.log X ≤ Real.log Y := (by have h1 := Real.log_le_log (Real.rpow_pos_of_pos hX0 c) hY; rwa [Real.log_rpow hX0] at h1); have h2 : c ^ (1 / 3 : ℝ) * Real.log X ^ (1 / 3 : ℝ) ≤ Real.log Y ^ (1 / 3 : ℝ) := by rw [← Real.mul_rpow hc.le (by linarith : (0:ℝ) ≤ Real.log X)]; exact Real.rpow_le_rpow (by positivity) hlogY (by norm_num)
    have h3 : N * Real.log X ^ (1 / 3 : ℝ) ≤ N' * Real.log Y ^ (1 / 3 : ℝ) := by
      have h4 : N' * (c ^ (1 / 3 : ℝ) * Real.log X ^ (1 / 3 : ℝ)) ≤
          N' * Real.log Y ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left h2 hN'pos.le
      have h5 : N' * (c ^ (1 / 3 : ℝ) * Real.log X ^ (1 / 3 : ℝ)) =
          (N' * c ^ (1 / 3 : ℝ)) * Real.log X ^ (1 / 3 : ℝ) := by ring
      have h6 : N * Real.log X ^ (1 / 3 : ℝ) ≤
          (N' * c ^ (1 / 3 : ℝ)) * Real.log X ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right hN'c (by positivity)
      linarith
    linarith
  set BB := C1 * (Y * E) + (Real.log 4 + 5) * (|X1| + 1) + 3 with hBB; have hBB0 : 0 ≤ BB := by positivity
  have hth : ∀ t : ℝ, 0 ≤ t → t ≤ Y →
      |Chebyshev.theta t - t| ≤ BB := by
    intro t ht0 htY; have hBB3 : (3 : ℝ) ≤ BB := (by rw [hBB]; have h1 : (0 : ℝ) ≤ C1 * (Y * E) := (by positivity); have h2 : (0 : ℝ) ≤ (Real.log 4 + 5) * (|X1| + 1) := (by positivity); linarith); rcases le_or_gt 1 t with h1t | h1t
    · rcases le_or_gt X1 t with hcase | hcase
      ·
        have h1 := hθ t hcase
        have h3 : t * Real.exp (-N' * Real.log t ^ (1 / 3 : ℝ)) ≤ max 1 (Y * EY) :=
          mul_exp_rpow_le_max_b1u23 hN'pos h1t htY
        have h4 : max 1 (Y * EY) ≤ Y * E := by rw [max_le_iff]; exact ⟨hYE, mul_le_mul_of_nonneg_left hEYE hY0.le⟩
        calc |Chebyshev.theta t - t| ≤ C1 * t * Real.exp (-N' * Real.log t ^ (1 / 3 : ℝ)) := h1
          _ = C1 * (t * Real.exp (-N' * Real.log t ^ (1 / 3 : ℝ))) := by ring
          _ ≤ C1 * (Y * E) := by exact mul_le_mul_of_nonneg_left (h3.trans h4) hC1.le
          _ ≤ BB := by rw [hBB]; have hp : (0 : ℝ) ≤ (Real.log 4 + 5) * (|X1| + 1) := (by positivity); linarith
      ·
        have htX : t ≤ |X1| + 1 := (by have h5 : X1 ≤ |X1| := le_abs_self X1; linarith); have hlog4 : (0:ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num); have h1 : Chebyshev.theta t ≤ Real.log 4 * t := Chebyshev.theta_le_log4_mul_x ht0; have hK0 : (0 : ℝ) ≤ (Real.log 4 + 5) * (|X1| + 1) := (by positivity); have h2 : Chebyshev.theta t - t ≤ (Real.log 4 + 5) * (|X1| + 1) := (by nlinarith); have h3 : |Chebyshev.theta t - t| ≤ (Real.log 4 + 5) * (|X1| + 1) := by rw [abs_le]; refine ⟨?_, h2⟩; have h6 : (0:ℝ) ≤ Chebyshev.theta t := Chebyshev.theta_nonneg t; have h7 : |X1| + 1 ≤ (Real.log 4 + 5) * (|X1| + 1) := (by nlinarith); linarith
        calc |Chebyshev.theta t - t| ≤ (Real.log 4 + 5) * (|X1| + 1) := h3
          _ ≤ BB := by rw [hBB]; have hp : (0 : ℝ) ≤ C1 * (Y * E) := (by positivity); linarith
    ·
      have h1 : Chebyshev.theta t ≤ Real.log 4 * t := Chebyshev.theta_le_log4_mul_x ht0; have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num); have hlog42 : Real.log 4 ≤ 2 := (by rw [Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 4)]; have h5 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9; have h6 : Real.exp 2 = Real.exp 1 * Real.exp 1 := (by rw [← Real.exp_add]; norm_num); nlinarith [Real.exp_pos 1]); have h3 : (Real.log 4 + 1) * t ≤ 3 := by nlinarith
      have h4 : |Chebyshev.theta t - t| ≤ (Real.log 4 + 1) * t := by
        rw [abs_le]; constructor
        · have h6 : (0:ℝ) ≤ Chebyshev.theta t := Chebyshev.theta_nonneg t; nlinarith
        · nlinarith
      linarith
  rcases le_or_gt i 2 with hi2 | hi2
  ·
    have hb : |∑ k ∈ Finset.Ioc L i, (primeWeight k - 1 / Real.log (k : ℝ))| ≤ 6 := by
      have hsub : Finset.Ioc L i ⊆ Finset.Ioc L 2 := fun k hk => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hk; exact Finset.mem_Ioc.mpr ⟨h1, by omega⟩
      have h1 : |∑ k ∈ Finset.Ioc L i, (primeWeight k - 1 / Real.log (k : ℝ))| ≤
          ∑ k ∈ Finset.Ioc L 2, |primeWeight k - 1 / Real.log (k : ℝ)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => abs_nonneg _))
      have h2 : ∀ k ∈ Finset.Ioc L 2, |primeWeight k - 1 / Real.log (k : ℝ)| ≤ 3 := by intro k hk; exact prime_weight_small_b1u23 k (by have := (Finset.mem_Ioc.mp hk).2; omega)
      calc |_| ≤ ∑ k ∈ Finset.Ioc L 2, |primeWeight k - 1 / Real.log (k : ℝ)| := h1
        _ ≤ ∑ _k ∈ Finset.Ioc L 2, (3 : ℝ) := Finset.sum_le_sum h2
        _ ≤ 6 := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]; have hc2 : (2 - L : ℕ) ≤ 2 := (by omega); have h : ((2 - L : ℕ) : ℝ) ≤ 2 := (by exact_mod_cast hc2); nlinarith
    refine hb.trans ?_
    have h1 : (6 : ℝ) ≤ K * Y * E := by
      have h4 : (6 : ℝ) ≤ 16 * (C1 + (Real.log 4 + 5) * (|X1| + 1) + 3) := (by have : (0:ℝ) ≤ C1 + (Real.log 4 + 5) * (|X1| + 1) := (by positivity); linarith); have h5 : 16 * (C1 + (Real.log 4 + 5) * (|X1| + 1) + 3) ≤ K := (by rw [hK]; linarith [Real.exp_pos (max 2 ((|N| / c + 1) ^ 3 + 1))]); have h6 : (1 : ℝ) ≤ Y * E := hYE
      calc (6 : ℝ) ≤ 16 * (C1 + (Real.log 4 + 5) * (|X1| + 1) + 3) * (Y * E) := by
            nlinarith [h4, h6]
        _ ≤ K * (Y * E) := by gcongr
        _ = K * Y * E := by ring
    exact h1
  have hi3 : 3 ≤ i := (by omega); set a := max L 3 with ha; have hLa : L ≤ a := le_max_left _ _; have hai : a ≤ i := max_le hLi hi3; have ha3 : 3 ≤ a := le_max_right _ _
  have hsplit : ∑ k ∈ Finset.Ioc L i, (primeWeight k - 1 / Real.log (k : ℝ)) =
      ∑ k ∈ Finset.Ioc L a, (primeWeight k - 1 / Real.log (k : ℝ)) +
        ∑ k ∈ Finset.Ioc a i, (primeWeight k - 1 / Real.log (k : ℝ)) :=
    (Finset.sum_Ioc_consecutive _ hLa hai).symm
  have hsmall : |∑ k ∈ Finset.Ioc L a, (primeWeight k - 1 / Real.log (k : ℝ))| ≤ 9 := by
    rcases le_or_gt a 3 with ha3' | ha3'
    · have h1 : |∑ k ∈ Finset.Ioc L a, (primeWeight k - 1 / Real.log (k : ℝ))| ≤
          ∑ k ∈ Finset.Ioc L 3, |primeWeight k - 1 / Real.log (k : ℝ)| := by
        have hsub : Finset.Ioc L a ⊆ Finset.Ioc L 3 := fun k hk => by
          obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hk; exact Finset.mem_Ioc.mpr ⟨h1, by omega⟩
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => abs_nonneg _))
      have h2 : ∑ k ∈ Finset.Ioc L 3, |primeWeight k - 1 / Real.log (k : ℝ)| ≤ 9 := (by have h3 : ∀ k ∈ Finset.Ioc L 3, |primeWeight k - 1 / Real.log (k : ℝ)| ≤ 3 := (by intro k hk; exact prime_weight_small_b1u23 k (by have := (Finset.mem_Ioc.mp hk).2; omega)); refine (Finset.sum_le_sum h3).trans ?_; rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]; have hc2 : (3 - L : ℕ) ≤ 3 := (by omega); have h : ((3 - L : ℕ) : ℝ) ≤ 3 := (by exact_mod_cast hc2); nlinarith); linarith
    · have hemp : Finset.Ioc L a = ∅ := by
        rw [Finset.Ioc_eq_empty]; omega
      rw [hemp, Finset.sum_empty, abs_zero]; norm_num
  have hR : ∀ j : ℕ, a ≤ j → j ≤ i →
      |∑ n ∈ Finset.Ioc a j, (primeWeight n * Real.log (n : ℝ) - 1)| ≤ 2 * BB := by
    intro j haj hji; have hjY : (j : ℝ) ≤ Y := le_trans (by exact_mod_cast hji) hiY; have hja : (a : ℝ) ≤ j := by exact_mod_cast haj
    have hpref : ∑ n ∈ Finset.Ioc a j, (primeWeight n * Real.log (n : ℝ) - 1) =
        (Chebyshev.theta (j : ℝ) - Chebyshev.theta (a : ℝ)) - ((j : ℝ) - (a : ℝ)) := by
      have hsum : ∑ n ∈ Finset.Ioc a j, primeWeight n * Real.log (n : ℝ) =
          Chebyshev.theta (j : ℝ) - Chebyshev.theta (a : ℝ) := by
        have hc := Finset.sum_Ioc_consecutive (fun n => primeWeight n * Real.log (n : ℝ))
          (Nat.zero_le a) haj
        rw [theta_sum_eq_b1u23 j, theta_sum_eq_b1u23 a, ← hc]; ring
      rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one,
        Nat.cast_sub haj]
    rw [hpref]
    have h3a := hth (a : ℝ) (by positivity) (by
      have : (a : ℝ) ≤ i := (by exact_mod_cast hai); linarith)
    have h3j := hth (j : ℝ) (by positivity) hjY; rw [show (Chebyshev.theta (j : ℝ) - Chebyshev.theta (a : ℝ)) - ((j : ℝ) - (a : ℝ))
        = (Chebyshev.theta (j : ℝ) - (j : ℝ)) - (Chebyshev.theta (a : ℝ) - (a : ℝ)) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have habel := abel_Ioc_bound (fun k : ℕ => 1 / Real.log (k : ℝ))
    (fun k : ℕ => primeWeight k * Real.log (k : ℝ) - 1) hai hR
  have hconv : ∑ k ∈ Finset.Ioc a i,
        (1 / Real.log (k : ℝ)) * (primeWeight k * Real.log (k : ℝ) - 1) =
      ∑ k ∈ Finset.Ioc a i, (primeWeight k - 1 / Real.log (k : ℝ)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk1, -⟩ := Finset.mem_Ioc.mp hk; have hk3 : 3 ≤ k := le_trans ha3 hk1.le; have hlog : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k)); field_simp
  have hfi : |1 / Real.log (i : ℝ)| ≤ 1 := by have hi3' : (3 : ℝ) ≤ i := (by exact_mod_cast hi3); have h1 : 1 ≤ Real.log (i : ℝ) := (by rw [← Real.log_exp 1]; refine Real.log_le_log (Real.exp_pos 1) ?_; have := Real.exp_one_lt_d9; linarith); rw [abs_of_pos (by positivity)]; rw [div_le_one (by linarith)]; exact h1
  have hvar : ∑ k ∈ Finset.Ico a i, |1 / Real.log ((k + 1 : ℕ) : ℝ) - 1 / Real.log (k : ℝ)| ≤ 1 :=
    variation_inv_log_b1u23 a i ha3 hai
  have hbound : |∑ k ∈ Finset.Ioc a i,
      (1 / Real.log (k : ℝ)) * (primeWeight k * Real.log (k : ℝ) - 1)| ≤
        (1 + 1) * (2 * BB) := by
    refine habel.trans ?_
    have : (|1 / Real.log (i : ℝ)| + ∑ k ∈ Finset.Ico a i,
        |1 / Real.log ((k + 1 : ℕ) : ℝ) - 1 / Real.log (k : ℝ)|) ≤ 1 + 1 := by
      linarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  rw [hsplit, hconv] at *
  have htot : |∑ k ∈ Finset.Ioc L a, (primeWeight k - 1 / Real.log (k : ℝ)) +
      ∑ k ∈ Finset.Ioc a i, (primeWeight k - 1 / Real.log (k : ℝ))| ≤ 9 + 2 * (2 * BB) := by
    refine (abs_add_le _ _).trans ?_; linarith
  refine htot.trans ?_
  have hBBE : BB ≤ (C1 + (Real.log 4 + 5) * (|X1| + 1) + 3) * (Y * E) := by
    rw [hBB]; have hp : (0 : ℝ) ≤ (Real.log 4 + 5) * (|X1| + 1) := by positivity
    have h1 : (Real.log 4 + 5) * (|X1| + 1) + 3 ≤ ((Real.log 4 + 5) * (|X1| + 1) + 3) * (Y * E) := by
      have h2 : ((Real.log 4 + 5) * (|X1| + 1) + 3) * 1 ≤
          ((Real.log 4 + 5) * (|X1| + 1) + 3) * (Y * E) :=
        mul_le_mul_of_nonneg_left hYE (by positivity)
      linarith
    have h3 : C1 * (Y * E) ≤ C1 * (Y * E) * (Y * E) := by
      have h0 : (0 : ℝ) < C1 * (Y * E) := by positivity
      have h4 : C1 * (Y * E) * 1 ≤ C1 * (Y * E) * (Y * E) :=
        mul_le_mul_of_nonneg_left hYE h0.le
      linarith
    nlinarith
  have hfin : 9 + 2 * (2 * BB) ≤ K * Y * E := by
    have h6 : (1 : ℝ) ≤ Y * E := hYE; have h7 : 16 * (C1 + (Real.log 4 + 5) * (|X1| + 1) + 3) ≤ K := (by rw [hK]; linarith [Real.exp_pos (max 2 ((|N| / c + 1) ^ 3 + 1))]); have h8 : 9 + 2 * (2 * BB) ≤ 16 * (C1 + (Real.log 4 + 5) * (|X1| + 1) + 3) * (Y * E) := by have hp : (0 : ℝ) ≤ (Real.log 4 + 5) * (|X1| + 1) := (by positivity); have h9 := hBBE; have h10 := hYE; nlinarith
    calc 9 + 2 * (2 * BB) ≤ 16 * (C1 + (Real.log 4 + 5) * (|X1| + 1) + 3) * (Y * E) := h8
      _ ≤ K * (Y * E) := by gcongr
      _ = K * Y * E := by ring
  exact hfin
set_option maxHeartbeats 1000000 in
private theorem inv_le_scale_exp_b1u23 {c : ℝ} (hc : 0 < c) (N : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, C ≤ X → ∀ z : ℕ, X ^ c ≤ (z : ℝ) → 1 / (z : ℝ) ≤ Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
  refine ⟨Real.exp (max 2 ((|N| / c + 1) ^ 3 + 1)) + 2, by positivity, fun X hX z hzX => ?_⟩
  have hXe : Real.exp (max 2 ((|N| / c + 1) ^ 3 + 1)) ≤ X := (by have h1 : (0:ℝ) ≤ 2 := (by norm_num); linarith); have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXe; have h2 : (2 : ℝ) ≤ Real.log X := (by have h3 : max 2 ((|N| / c + 1) ^ 3 + 1) ≤ Real.log X := (by rw [← Real.log_exp (max 2 ((|N| / c + 1) ^ 3 + 1))]; exact Real.log_le_log (Real.exp_pos _) hXe); have h5 : (2 : ℝ) ≤ max 2 ((|N| / c + 1) ^ 3 + 1) := le_max_left (2:ℝ) _; linarith); set L := Real.log X with hL; have hL0 : 0 < L := by linarith
  have hNL : N * L ^ (1 / 3 : ℝ) ≤ c * L := by
    have hM : |N| / c + 1 ≤ L ^ (1 / 3 : ℝ) := by
      have h3 : (|N| / c + 1) ^ 3 ≤ max 2 ((|N| / c + 1) ^ 3 + 1) := (by have h4 : (|N| / c + 1) ^ 3 + 1 ≤ max 2 ((|N| / c + 1) ^ 3 + 1) := le_max_right _ _; linarith); have h4 : (|N| / c + 1) ^ 3 ≤ L := by have h5 : max 2 ((|N| / c + 1) ^ 3 + 1) ≤ L := (by rw [hL, ← Real.log_exp (max 2 ((|N| / c + 1) ^ 3 + 1))]; exact Real.log_le_log (Real.exp_pos _) hXe); linarith
      have h5 : ((|N| / c + 1) ^ 3) ^ (1 / 3 : ℝ) ≤ L ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h4 (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ |N| / c + 1),
        show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h5
      exact h5
    set M := L ^ (1 / 3 : ℝ) with hMdef; have hM0 : 0 ≤ M := (by positivity); have hM1 : 1 ≤ M := (by have habs : (0 : ℝ) ≤ |N| / c := (by positivity); linarith); have hcM : |N| ≤ c * M := (by have h1 : |N| / c ≤ M := (by linarith); have h2 := mul_le_mul_of_nonneg_right h1 hc.le; have h3 : |N| / c * c = |N| := div_mul_cancel₀ _ hc.ne'; rw [h3] at h2; nlinarith); have hcube : M ^ 3 = L := (by rw [hMdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num); have habs : N * M ≤ |N| * M := (by have := le_abs_self N; nlinarith); have h1 : |N| * M ≤ (c * M) * M := mul_le_mul_of_nonneg_right hcM hM0
    have h2 : (c * M) * M ≤ c * M ^ 3 := by
      have h3 : M * M ≤ M ^ 3 := by nlinarith
      calc (c * M) * M = c * (M * M) := by ring
        _ ≤ c * M ^ 3 := mul_le_mul_of_nonneg_left h3 hc.le
    calc N * M ≤ |N| * M := habs
      _ ≤ (c * M) * M := h1
      _ ≤ c * M ^ 3 := h2
      _ = c * L := by rw [hcube]
  have h1 : 1 / (z : ℝ) ≤ X ^ (-c) := (by rw [Real.rpow_neg hX0.le, one_div]; exact inv_anti₀ (Real.rpow_pos_of_pos hX0 c) hzX); have hNL' : N * Real.log X ^ (1 / 3 : ℝ) ≤ c * Real.log X := (by rw [hL] at hNL; exact hNL); have h3c : c * Real.log X = Real.log X * c := (by ring); have hexpX : Real.exp (N * Real.log X ^ (1 / 3 : ℝ)) ≤ X ^ c := by rw [Real.rpow_def_of_pos hX0]; apply Real.exp_le_exp.mpr; linarith
  have hEinv : Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) =
      (Real.exp (N * Real.log X ^ (1 / 3 : ℝ)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  calc 1 / (z : ℝ) ≤ X ^ (-c) := h1
    _ = (X ^ c)⁻¹ := Real.rpow_neg hX0.le c
    _ ≤ (Real.exp (N * Real.log X ^ (1 / 3 : ℝ)))⁻¹ :=
        inv_anti₀ (Real.exp_pos _) hexpX
    _ = Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := hEinv.symm
set_option maxHeartbeats 2000000 in
private theorem buchstab_telescope_exp_b1u23 (ω : ℝ → ℝ) (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω) (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) {c : ℝ} (hc : 0 < c) (N : ℝ) (hN : 0 < N) : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, C ≤ X → ∀ z : ℕ, X ^ c ≤ (z : ℝ) → ∀ a b : ℕ, 1 ≤ a → (b : ℝ) ≤ X → |∑ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log z) / Real.log z - ∑ n ∈ Finset.Ioc a b, ((if z ≤ n then 1 / Real.log n else 0) + ∑ k ∈ Finset.Ico z n, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2))| ≤ C * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
  obtain ⟨Cz, hCz, hzX⟩ := inv_le_scale_exp_b1u23 (c := c) hc N; have hc6 : 0 < 2 * (1 / c) + 6 := by positivity
  refine ⟨max ((3 : ℝ) ^ (1 / c)) 3 + (2 * (1 / c) + 6) + Cz + 2, by positivity,
    fun X hX z hzX0 a b ha hb => ?_⟩
  have hK2 : 0 < 2 * (1 / c) + 6 := hc6
  have hX3 : 3 ≤ X := by
    have h1 : (3:ℝ) ≤ max ((3 : ℝ) ^ (1 / c)) 3 := le_max_right _ _
    have h2 : max ((3 : ℝ) ^ (1 / c)) 3 + (2 * (1 / c) + 6) + Cz + 2 ≤ X := by
      have h3 : max ((3 : ℝ) ^ (1 / c)) 3 + (2 * (1 / c) + 6) + Cz + 2 ≤
          max ((3 : ℝ) ^ (1 / c)) 3 + (2 * (1 / c) + 6) + Cz + 2 := le_rfl
      linarith
    linarith
  have hXc : (3 : ℝ) ^ (1 / c) ≤ X := by
    have h1 : ((3 : ℝ) ^ (1 / c)) ≤ max ((3 : ℝ) ^ (1 / c)) 3 := le_max_left _ _
    have h2 : max ((3 : ℝ) ^ (1 / c)) 3 + (2 * (1 / c) + 6) + Cz + 2 ≤ X := by
      have h3 : max ((3 : ℝ) ^ (1 / c)) 3 + (2 * (1 / c) + 6) + Cz + 2 ≤
          max ((3 : ℝ) ^ (1 / c)) 3 + (2 * (1 / c) + 6) + Cz + 2 := le_rfl
      linarith
    linarith
  have hX0 : 0 < X := (by linarith); have hCzX : Cz ≤ X := by have : Cz ≤ max ((3 : ℝ) ^ (1 / c)) 3 + (2 * (1 / c) + 6) + Cz + 2 := (by have h1 : (0:ℝ) ≤ max ((3 : ℝ) ^ (1 / c)) 3 := (by positivity); have h2 : (0:ℝ) ≤ 2 * (1 / c) + 6 := (by positivity); linarith); linarith
  have h3z : (3 : ℝ) ≤ z := by
    calc (3 : ℝ) = ((3 : ℝ) ^ (1 / c)) ^ c := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hc.ne', Real.rpow_one]
      _ ≤ X ^ c := Real.rpow_le_rpow (by positivity) hXc hc.le
      _ ≤ z := hzX0
  have hz3 : 3 ≤ z := (by exact_mod_cast h3z); have hz0 : (0 : ℝ) < z := (by linarith); have hlz : 0 < Real.log z := Real.log_pos (by linarith); have hlogz : Real.log X ≤ 1 / c * Real.log z := (by have h1 := Real.log_le_log (Real.rpow_pos_of_pos hX0 c) hzX0; rw [Real.log_rpow hX0] at h1; have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / c); have e : 1 / c * (c * Real.log X) = Real.log X := (by field_simp); linarith); have hlogX : 0 < Real.log X := Real.log_pos (by linarith); rw [← Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.Ioc a b, |ω (Real.log n / Real.log z) / Real.log z -
      ((if z ≤ n then 1 / Real.log n else 0) +
        ∑ k ∈ Finset.Ico z n, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2))| ≤
      (2 * (1 / c) + 6) / (z : ℝ) := by
    intro n hn; obtain ⟨hna, hnb⟩ := Finset.mem_Ioc.mp hn; have hn0 : (0 : ℝ) < n := (by exact_mod_cast (by omega : 0 < n)); by_cases hzn : z ≤ n
    · rw [ite_eq_left hzn]; refine buchstab_telescope_term hω hz hz3 hzn ?_; exact (Real.log_le_log hn0 (le_trans (by exact_mod_cast hnb) hb)).trans hlogz
    · rw [ite_eq_right hzn, Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, add_zero,
        sub_zero]
      have hu : Real.log n / Real.log z < 1 := (by rw [div_lt_one hlz]; exact Real.log_lt_log hn0 (by exact_mod_cast (by omega : n < z))); rw [hz _ hu, zero_div, abs_zero]; positivity
  have hzinv : 1 / (z : ℝ) ≤ Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) :=
    hzX X hCzX z hzX0
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b; have hEpos : 0 < Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := Real.exp_pos _
  calc _ ≤ ∑ n ∈ Finset.Ioc a b, |ω (Real.log n / Real.log z) / Real.log z -
      ((if z ≤ n then 1 / Real.log n else 0) +
        ∑ k ∈ Finset.Ico z n, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Ioc a b, (2 * (1 / c) + 6) / (z : ℝ) := Finset.sum_le_sum hterm
    _ = ((b - a : ℕ) : ℝ) * ((2 * (1 / c) + 6) * (1 / (z : ℝ))) := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]; ring
    _ ≤ (b : ℝ) * ((2 * (1 / c) + 6) * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ))) := by
        have h1 : ((b - a : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.sub_le b a
        have h2 : (2 * (1 / c) + 6) * (1 / (z : ℝ)) ≤
            (2 * (1 / c) + 6) * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hzinv hc6.le
        have hp0 : (0 : ℝ) ≤ (2 * (1 / c) + 6) * (1 / (z : ℝ)) := by positivity
        calc ((b - a : ℕ) : ℝ) * ((2 * (1 / c) + 6) * (1 / (z : ℝ)))
            ≤ b * ((2 * (1 / c) + 6) * (1 / (z : ℝ))) := mul_le_mul_of_nonneg_right h1 hp0
          _ ≤ b * ((2 * (1 / c) + 6) * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ))) :=
              mul_le_mul_of_nonneg_left h2 hb0
    _ = (2 * (1 / c) + 6) * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by ring
    _ ≤ (max ((3 : ℝ) ^ (1 / c)) 3 + (2 * (1 / c) + 6) + Cz + 2) * b *
        Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
        have h1 : (2 * (1 / c) + 6) ≤ max ((3 : ℝ) ^ (1 / c)) 3 + (2 * (1 / c) + 6) + Cz + 2 := (by have h2 : (0:ℝ) ≤ max ((3 : ℝ) ^ (1 / c)) 3 := (by positivity); have h3 : (0:ℝ) ≤ Cz := hCz.le; linarith); have h4 : (0:ℝ) ≤ b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by positivity
        calc (2 * (1 / c) + 6) * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ))
            = (2 * (1 / c) + 6) * (b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ))) := by ring
          _ ≤ (max ((3 : ℝ) ^ (1 / c)) 3 + (2 * (1 / c) + 6) + Cz + 2) *
              (b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ))) :=
              mul_le_mul_of_nonneg_right h1 h4
          _ = _ := by ring
private theorem log_pow_mul_exp_le_b1u23 (N : ℝ) (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, C ≤ X → Real.log X ^ k * Real.exp (-(N + k + 1) * Real.log X ^ (1 / 3 : ℝ)) ≤ Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
  refine ⟨Real.exp 100000, by positivity, fun X hX => ?_⟩
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 100000) hX; set L := Real.log X with hLdef; have hL100 : 100000 ≤ L := (by have h1 := Real.log_le_log (Real.exp_pos 100000) hX; rwa [Real.log_exp] at h1); have hL0 : 0 < L := (by linarith); set u := L ^ (1 / 3 : ℝ) with hu; have hu0 : 0 < u := Real.rpow_pos_of_pos hL0 _; have hu3 : u ^ 3 = L := by rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hlog : (k : ℝ) * Real.log L ≤ ((k : ℝ) + 1) * u := by
    have h1 : Real.log L ≤ 6 * L ^ (1 / 6 : ℝ) := (by have h2 := Real.log_le_rpow_div hL0.le (by norm_num : (0:ℝ) < 1 / 6); have h3 : L ^ (1 / 6 : ℝ) / (1 / 6) = 6 * L ^ (1 / 6 : ℝ) := (by field_simp); linarith [h2, h3]); have h4 : L ^ (1 / 6 : ℝ) ≤ u := by rw [hu]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h6 : L ^ (1 / 6 : ℝ) ≥ 6 := by
      have h7 : (46656 : ℝ) ≤ L := by linarith
      calc (6 : ℝ) = (46656 : ℝ) ^ (1 / 6 : ℝ) := by
            rw [show (46656 : ℝ) = 6 ^ 6 by norm_num]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ L ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by norm_num) h7 (by norm_num)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; have h7 : 6 * (k : ℝ) ≤ ((k : ℝ) + 1) * L ^ (1 / 6 : ℝ) := by nlinarith
    have h8 : (k : ℝ) * Real.log L ≤ (k : ℝ) * (6 * L ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 hk0
    have h9 : (k : ℝ) * (6 * L ^ (1 / 6 : ℝ)) = 6 * (k : ℝ) * L ^ (1 / 6 : ℝ) := by ring
    have h10 : 6 * (k : ℝ) * L ^ (1 / 6 : ℝ) ≤ ((k : ℝ) + 1) * L ^ (1 / 6 : ℝ) * L ^ (1 / 6 : ℝ) :=
      mul_le_mul_of_nonneg_right h7 (by positivity)
    have h11 : L ^ (1 / 6 : ℝ) * L ^ (1 / 6 : ℝ) = L ^ (1 / 3 : ℝ) := (by rw [← Real.rpow_add hL0]; norm_num); have h12 : ((k : ℝ) + 1) * L ^ (1 / 6 : ℝ) * L ^ (1 / 6 : ℝ) = ((k : ℝ) + 1) * u := (by rw [mul_assoc, h11, hu]); linarith
  have hexp : L ^ k = Real.exp ((k : ℝ) * Real.log L) := (by rw [← Real.log_pow L k, Real.exp_log (by positivity)]); have hkey : L ^ k * Real.exp (-(N + k + 1) * u) ≤ Real.exp (-N * u) := (by rw [hexp, ← Real.exp_add]; apply Real.exp_le_exp.mpr; have hk1 : ((k : ℝ) + 1) * u = (k : ℝ) * u + u := (by ring); nlinarith); have hEu : Real.exp (-(N + k + 1) * Real.log X ^ (1 / 3 : ℝ)) = Real.exp (-(N + k + 1) * u) := (by rw [hu]); have hEN : Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) = Real.exp (-N * u) := (by rw [hu]); rw [hEu, hEN]; exact hkey
set_option maxHeartbeats 2000000 in
private theorem lattice_abel_exp_b1u23 (ω : ℝ → ℝ) (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω) (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) {c : ℝ} (hc : 0 < c) (N : ℝ) (hN : 0 < N) : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, C ≤ X → ∀ z : ℕ, X ^ c ≤ (z : ℝ) → ∀ a b : ℕ, 1 ≤ a → (b : ℝ) ≤ X → |∑ n ∈ Finset.Ioc a b, ∑ k ∈ Finset.Ico z n, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) - ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k), (∑ m ∈ Finset.Ioc (max (a / k) 1) (b / k), ω (Real.log m / Real.log k) / Real.log k) / Real.log k| ≤ C * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
  obtain ⟨Cz, hCz, hzX⟩ := inv_le_scale_exp_b1u23 (c := c) hc (N + 2); obtain ⟨CL, hCL, hLX⟩ := log_pow_mul_exp_le_b1u23 N 1
  refine ⟨max ((3 : ℝ) ^ (1 / c)) 3 + 8 + Cz + CL + 30, by positivity,
    fun X hX z hzX0 a b ha hb => ?_⟩
  have hX3 : 3 ≤ X := (by have h1 : (3:ℝ) ≤ max ((3 : ℝ) ^ (1 / c)) 3 := le_max_right _ _; have h0 : (0:ℝ) ≤ 8 + Cz + CL + 30 := (by positivity); linarith); have hXc : (3 : ℝ) ^ (1 / c) ≤ X := (by have h1 : ((3 : ℝ) ^ (1 / c)) ≤ max ((3 : ℝ) ^ (1 / c)) 3 := le_max_left _ _; have h0 : (0:ℝ) ≤ 8 + Cz + CL + 30 := (by positivity); linarith); have hX0 : 0 < X := (by linarith); have hCzX : Cz ≤ X := (by have h1 : (0:ℝ) ≤ max ((3 : ℝ) ^ (1 / c)) 3 := (by positivity); have h2 : (0:ℝ) ≤ CL + 30 := (by positivity); linarith); have hCLX : CL ≤ X := (by have h1 : (0:ℝ) ≤ max ((3 : ℝ) ^ (1 / c)) 3 := (by positivity); have h2 : (0:ℝ) ≤ 8 + Cz := (by positivity); linarith); have hz3 : 3 ≤ z := three_le_level hc hXc hzX0; have hz0 : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
  have hlog1 : 1 ≤ Real.log X :=
    (Real.le_log_iff_exp_le hX0).mpr (by linarith [Real.exp_one_lt_d9])
  have hlog0 : 0 < Real.log X := (by linarith); have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b; have hlogk : ∀ k : ℕ, 3 ≤ k → 1 ≤ Real.log k := by intro k hk; have h3 : (3 : ℝ) ≤ k := (by exact_mod_cast hk); exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hswap : ∑ n ∈ Finset.Ioc a b, ∑ k ∈ Finset.Ico z n,
        ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) =
      ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k), ∑ n ∈ Finset.Ioc a b,
        ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) := by
    calc _ = ∑ n ∈ Finset.Ioc a b, ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k),
          ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) := by
          refine Finset.sum_congr rfl fun n hn => Finset.sum_subset ?_ ?_
          · intro k hk; have h1 := Finset.mem_Ico.mp hk; have h2 := Finset.mem_Ioc.mp hn; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1.1⟩
          · intro k hk hnot
            obtain ⟨hk1, hzk⟩ := Finset.mem_filter.mp hk; have hnk : n ≤ k := (by by_contra h; exact hnot (Finset.mem_Ico.mpr ⟨hzk, by omega⟩)); have hn0 : (0 : ℝ) < n := (by exact_mod_cast (by have := (Finset.mem_Ioc.mp hn).1; omega : 0 < n)); have hl := hlogk k (by omega)
            have hu : Real.log n / Real.log k - 1 < 1 := by
              have h3 : Real.log n / Real.log k ≤ 1 :=
                (div_le_one (by linarith)).mpr (Real.log_le_log hn0 (by exact_mod_cast hnk))
              linarith
            rw [hz _ hu, zero_div]
      _ = _ := Finset.sum_comm
  have hlevel : ∀ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k),
      (∑ m ∈ Finset.Ioc (max (a / k) 1) (b / k),
          ω (Real.log m / Real.log k) / Real.log k) / Real.log k =
        ∑ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) *
          (if k ∣ n then (k : ℝ) else 0) := by
    intro k hk; obtain ⟨hk1, hzk⟩ := Finset.mem_filter.mp hk; have hkb : k ≤ b := (Finset.mem_Icc.mp hk1).2; have hk3 : 3 ≤ k := (by omega); have hl := hlogk k hk3; have hκ0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h1 : ∀ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) *
          (if k ∣ n then (k : ℝ) else 0) =
        if k ∣ n then ω (Real.log ((k * (n / k) : ℕ) : ℝ) / Real.log k - 1) /
          (k * Real.log k ^ 2) * k else 0 := by
      intro n _; by_cases hd : k ∣ n
      · simp only [hd, ite_true]; rw [Nat.mul_div_cancel' hd]
      · simp [hd]
    rw [Finset.sum_congr rfl h1, sum_dvd_reindex_real (by omega : 1 ≤ k) a b
      (fun m : ℕ => ω (Real.log ((k * m : ℕ) : ℝ) / Real.log k - 1) /
          (k * Real.log k ^ 2) * k),
      cofactor_one_split (by omega : 2 ≤ k) hkb]
    have h0 : ω (Real.log ((k * 1 : ℕ) : ℝ) / Real.log k - 1) / (k * Real.log k ^ 2) * k = 0 := (by rw [mul_one, div_self (by linarith), sub_self, hz 0 (by norm_num), zero_div, zero_mul]); rw [h0, ite_self, zero_add, Finset.sum_div]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : (0 : ℝ) < m := (by exact_mod_cast (by have := (Finset.mem_Ioc.mp hm).1; omega : 0 < m)); have e : Real.log ((k * m : ℕ) : ℝ) / Real.log k - 1 = Real.log m / Real.log k := (by push_cast; rw [Real.log_mul hκ0.ne' hm0.ne']; field_simp; ring); rw [e]; field_simp
  rw [hswap, Finset.sum_congr rfl hlevel, ← Finset.sum_sub_distrib]
  have hkbound : ∀ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k),
      |∑ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) -
        ∑ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) *
          (if k ∣ n then (k : ℝ) else 0)| ≤
        4 * Real.log X * (b * (1 / (k : ℝ) ^ 2)) := by
    intro k hk; obtain ⟨hk1, hzk⟩ := Finset.mem_filter.mp hk; have hk3 : 3 ≤ k := (by omega); have hl := hlogk k hk3; have hκ0 : (0 : ℝ) < k := (by exact_mod_cast (by omega : 0 < k)); have hrhs : 0 ≤ 4 * Real.log X * (b * (1 / (k : ℝ) ^ 2)) := by positivity
    have e : ∑ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) -
        ∑ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) *
          (if k ∣ n then (k : ℝ) else 0) =
        -∑ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) *
          ((if k ∣ n then (k : ℝ) else 0) - 1) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [e, abs_neg]; by_cases hkb : k ^ 2 ≤ b
    · have hab : a ≤ b ∨ b < a := le_or_gt a b
      rcases hab with hab | hab
      · have hkb' : (k : ℝ) ^ 2 ≤ b := by exact_mod_cast hkb
        have hbpos : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) hkb'; have h1 : 1 ≤ (b : ℝ) * (1 / (k : ℝ) ^ 2) := (by rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]; exact hkb'); have h2 : Real.log b ≤ Real.log X := Real.log_le_log hbpos hb
        calc _ ≤ 3 + Real.log b := lattice_level_bound hω hz hk3 ha hab
          _ ≤ 4 * Real.log X * 1 := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
      · rw [Finset.Ioc_eq_empty_of_le hab.le, Finset.sum_empty, abs_zero]; exact hrhs
    · have hzero : ∑ n ∈ Finset.Ioc a b,
          ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) *
            ((if k ∣ n then (k : ℝ) else 0) - 1) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        obtain ⟨hna, hnb⟩ := Finset.mem_Ioc.mp hn; have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hu : Real.log n / Real.log k - 1 < 1 := by
          have h2l : Real.log n < 2 * Real.log k := by
            have := Real.log_lt_log hn0
              (by exact_mod_cast (by omega : n < k ^ 2) : (n : ℝ) < (k : ℝ) ^ 2)
            rw [Real.log_pow] at this; push_cast at this; linarith
          have : Real.log n / Real.log k < 2 := (div_lt_iff₀ (by linarith)).mpr h2l; linarith
        rw [hz _ hu, zero_div, zero_mul]
      rw [hzero, abs_zero]; exact hrhs
  have hsum : ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k), 1 / (k : ℝ) ^ 2 ≤ 2 / (z : ℝ) := by
    refine le_trans ?_ (sum_inv_sq_Ico (by omega : 2 ≤ z) (max z (b + 1)) (le_max_left _ _))
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => by positivity)
    intro k hk; obtain ⟨hk1, hzk⟩ := Finset.mem_filter.mp hk; have hkb : k ≤ b := (Finset.mem_Icc.mp hk1).2; exact Finset.mem_Ico.mpr ⟨hzk, lt_of_lt_of_le (by omega : k < b + 1) (le_max_right _ _)⟩
  have hzinv : 1 / (z : ℝ) ≤ Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) :=
    hzX X hCzX z hzX0
  have hE2pos : 0 < Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) := Real.exp_pos _
  have habsorb : Real.log X * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) ≤
      Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
    have h := hLX X hCLX; rw [pow_one] at h; have he : (-(N + (1:ℕ) + 1) : ℝ) = -(N + 2) := (by push_cast; ring); rwa [he] at h
  calc _ ≤ ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k),
        |∑ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) -
          ∑ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) *
            (if k ∣ n then (k : ℝ) else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k),
        4 * Real.log X * (b * (1 / (k : ℝ) ^ 2)) := Finset.sum_le_sum hkbound
    _ = 4 * Real.log X * b * ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k),
        1 / (k : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ 4 * Real.log X * b * (2 * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ))) := by have h2 : 2 / (z : ℝ) = 2 * (1 / (z : ℝ)) := (by ring); have h3 : 2 / (z : ℝ) ≤ 2 * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) := (by rw [h2]; exact mul_le_mul_of_nonneg_left hzinv (by norm_num)); exact mul_le_mul_of_nonneg_left (hsum.trans h3) (by positivity)
    _ = 8 * (Real.log X * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ))) * b := by ring
    _ ≤ 8 * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) * b := by have h8 : (0:ℝ) ≤ 8 := (by norm_num); have h9 : (0:ℝ) ≤ b := Nat.cast_nonneg b; have := habsorb; nlinarith
    _ ≤ (max ((3 : ℝ) ^ (1 / c)) 3 + 8 + Cz + CL + 30) * b *
        Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
        have h1 : 8 ≤ max ((3 : ℝ) ^ (1 / c)) 3 + 8 + Cz + CL + 30 := (by have h2 : (0:ℝ) ≤ max ((3 : ℝ) ^ (1 / c)) 3 := (by positivity); have h3 : (0:ℝ) ≤ Cz := hCz.le; have h4 : (0:ℝ) ≤ CL := hCL.le; linarith); have h5 : (0:ℝ) ≤ b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by positivity
        calc 8 * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) * b
            = 8 * (b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ))) := by ring
          _ ≤ (max ((3 : ℝ) ^ (1 / c)) 3 + 8 + Cz + CL + 30) *
              (b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ))) :=
              mul_le_mul_of_nonneg_right h1 h5
          _ = _ := by ring
set_option maxHeartbeats 2000000 in
private theorem prime_weight_transfer_exp_b1u23 (ω : ℝ → ℝ) (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω) (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) {c : ℝ} (hc : 0 < c) (N : ℝ) (hN : 0 < N) : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, C ≤ X → ∀ z : ℕ, X ^ c ≤ (z : ℝ) → ∀ a b : ℕ, 1 ≤ a → (b : ℝ) ≤ X → |∑ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ z ≤ p), ((if a < p then (1 : ℝ) else 0) + ∑ m ∈ Finset.Ioc (max (a / p) 1) (b / p), ω (Real.log m / Real.log p) / Real.log p) - ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k), ((if a < k then (1 : ℝ) else 0) + ∑ m ∈ Finset.Ioc (max (a / k) 1) (b / k), ω (Real.log m / Real.log k) / Real.log k) / Real.log k| ≤ C * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
  obtain ⟨Cq, hCq, hpnt⟩ := prime_prefix_level_exp_b1u23 (c := c) hc (N + 3) (by linarith); obtain ⟨CL, hCL, hLX⟩ := log_pow_mul_exp_le_b1u23 N 2; have hE0 : (0 : ℝ) ≤ 2 / c + 1 := by positivity
  set K := max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) *
      ((3 + 4 * (2 / c + 1)) + 4) + 4 with hK
  refine ⟨K, by positivity, fun X hX z hzX a b ha hb => ?_⟩
  have hA0 : (0 : ℝ) ≤ max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) := by
    have h1 : (0 : ℝ) ≤ max ((4 : ℝ) ^ (1 / c)) 4 :=
      le_trans (by norm_num : (0:ℝ) ≤ 4) (le_max_right _ _)
    have h2 : (0 : ℝ) ≤ Cq + 4 := by linarith
    have h3 : (0 : ℝ) ≤ max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4) :=
      le_trans h1 (le_max_left _ _)
    exact le_trans h3 (le_max_left _ _)
  have hB1 : (1 : ℝ) ≤ (3 + 4 * (2 / c + 1)) + 4 := (by have h0 : (0 : ℝ) < 2 / c + 1 := (by positivity); linarith); have hAcq : Cq ≤ max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) := (by have ha1 : Cq ≤ Cq + 4 := (by linarith); have hb1 : Cq + 4 ≤ max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4) := le_max_right _ _; exact le_trans (le_trans ha1 hb1) (le_max_left _ _)); have hAc : (4 : ℝ) ^ (1 / c) ≤ max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) := (by have hb1 : ((4 : ℝ) ^ (1 / c)) ≤ max ((4 : ℝ) ^ (1 / c)) 4 := le_max_left _ _; exact le_trans (le_trans hb1 (le_max_left _ _)) (le_max_left _ _)); have hAl : CL ≤ max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) := by exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hK4 : (4 : ℝ) ≤ K := by
    rw [hK]
    have h0 : (0 : ℝ) ≤ max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) *
        (3 + 4 * (2 / c + 1) + 4) := mul_nonneg hA0 (by positivity)
    linarith
  have hX4 : 4 ≤ X := hK4.trans hX
  have hXc : (4 : ℝ) ^ (1 / c) ≤ X := by
    rw [hK] at hX
    have h1 : (4 : ℝ) ^ (1 / c) ≤ max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) *
        ((3 + 4 * (2 / c + 1)) + 4) := by
      have h2 : (4 : ℝ) ^ (1 / c) * 1 ≤
          max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) * ((3 + 4 * (2 / c + 1)) + 4) :=
        mul_le_mul hAc hB1 (by norm_num) hA0
      linarith
    linarith
  have hXq : Cq ≤ X := by
    rw [hK] at hX
    have h1 : Cq ≤ max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) *
        ((3 + 4 * (2 / c + 1)) + 4) := by
      have h2 : Cq * 1 ≤
          max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) * ((3 + 4 * (2 / c + 1)) + 4) :=
        mul_le_mul hAcq hB1 (by norm_num) hA0
      linarith
    linarith
  have hXl : CL ≤ X := by
    rw [hK] at hX
    have h1 : CL ≤ max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) *
        ((3 + 4 * (2 / c + 1)) + 4) := by
      have h2 : CL * 1 ≤
          max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) * ((3 + 4 * (2 / c + 1)) + 4) :=
        mul_le_mul hAl hB1 (by norm_num) hA0
      linarith
    linarith
  have hX0 : 0 < X := by linarith
  have hlog1 : 1 ≤ Real.log X :=
    (Real.le_log_iff_exp_le hX0).mpr (by linarith [Real.exp_one_lt_d9])
  have hlog0 : 0 < Real.log X := (by linarith); have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h4z : (4 : ℝ) ≤ z := by
    calc (4 : ℝ) = ((4 : ℝ) ^ (1 / c)) ^ c := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hc.ne', Real.rpow_one]
      _ ≤ X ^ c := Real.rpow_le_rpow (by positivity) hXc hc.le
      _ ≤ z := hzX
  have hz4 : 4 ≤ z := (by exact_mod_cast h4z); have hz0 : (0 : ℝ) < z := (by linarith); have hlogz : Real.log X ≤ 1 / c * Real.log z := (by have h1 := Real.log_le_log (Real.rpow_pos_of_pos hX0 c) hzX; rw [Real.log_rpow hX0] at h1; have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / c); have e : 1 / c * (c * Real.log X) = Real.log X := (by field_simp); linarith); have hlogk : ∀ k : ℕ, 3 ≤ k → 1 ≤ Real.log k := (by intro k hk; have h3 : (3 : ℝ) ≤ k := (by exact_mod_cast hk); exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])); set E := Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)) with hEdef; have hEpos : 0 < E := Real.exp_pos _; by_cases hzb : z ≤ b; swap
  · have hK : (Finset.Icc 1 b).filter (fun k => z ≤ k) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun k hk => by
        have := (Finset.mem_Icc.mp hk).2; omega)
    have hP : (Finset.Icc 1 b).filter (fun p => p.Prime ∧ z ≤ p) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun k hk => by
        have := (Finset.mem_Icc.mp hk).2; omega)
    rw [hK, hP, Finset.sum_empty, Finset.sum_empty, sub_zero, abs_zero]; positivity
  have hmain := prime_transfer_abstract
    (fun m k : ℕ => ω (Real.log m / Real.log k) / Real.log k) (a := a)
    (E := 2 / c + 1) (R := Cq * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)))
    (by omega : 2 ≤ z) hzb hE0 (by positivity)
    (by
      intro m k hm hmk; have hl := hlogk k (by omega); have hm0 : (0 : ℝ) < m := (by exact_mod_cast (by omega : 0 < m)); have hu : Real.log m / Real.log k < 1 := (by rw [div_lt_one (by linarith)]; exact Real.log_lt_log hm0 (by exact_mod_cast hmk)); rw [hz _ hu, zero_div])
    (by
      intro m i hzi him hmb; have hi3 : 3 ≤ i := (by omega); have hi0 : (0 : ℝ) < i := (by exact_mod_cast (by omega : 0 < i)); have hm0 : (0 : ℝ) < m := (by exact_mod_cast (by omega : 0 < m)); have hi2 : i + 1 ≤ i ^ 2 := (by nlinarith); have hzi2 : z ≤ i ^ 2 := le_trans (by omega) hi2; have h1 : Real.log z ≤ 2 * Real.log i := by have := Real.log_le_log hz0 (by exact_mod_cast hzi2 : (z : ℝ) ≤ (i : ℝ) ^ 2); rw [Real.log_pow] at this; push_cast at this; linarith
      have h2 : Real.log m ≤ Real.log X :=
        Real.log_le_log hm0 (le_trans (by exact_mod_cast hmb) hb)
      have h3 : 1 / c * Real.log z ≤ 1 / c * (2 * Real.log i) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have hM : Real.log m ≤ 2 / c * Real.log i := (by have e : 1 / c * (2 * Real.log i) = 2 / c * Real.log i := (by ring); linarith); exact density_level_step hω hz hi3 him hM)
    (by
      intro m k hzk; have hl := hlogk k (by omega); rw [abs_div, abs_of_pos (by linarith : 0 < Real.log k)]; exact (div_le_one (by linarith)).mpr ((abs_buchstab_le_one hω hz _).trans hl))
    (by
      intro Y hzY hYb L i hLi hiY; have h1 := hpnt X hXq Y (hzX.trans hzY) (hYb.trans hb) L i hLi hiY
      calc |∑ k ∈ Finset.Ioc L i, (primeWeight k - 1 / Real.log (k : ℝ))|
          ≤ Cq * Y * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)) := h1
        _ = Cq * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)) * Y := by ring)
  have hbpos : (0 : ℝ) < b := (by exact_mod_cast (by omega : 0 < b)); have hlb0 : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b)); have hlb : Real.log b ≤ Real.log X := Real.log_le_log hbpos hb; have h1 : 1 + Real.log b ≤ 2 * Real.log X := (by linarith); have h2 : 1 + (2 / c + 1) * (1 + Real.log b) ≤ (1 + 2 * (2 / c + 1)) * Real.log X := by nlinarith
  have h3 : (1 + (2 / c + 1) * (1 + Real.log b)) * (1 + Real.log b) ≤
      ((1 + 2 * (2 / c + 1)) * Real.log X) * (2 * Real.log X) :=
    mul_le_mul h2 h1 (by linarith) (by positivity)
  have h4 : 1 ≤ Real.log X ^ 2 := (by nlinarith); have hCb : 0 ≤ Cq * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)) * b := by positivity
  have hCqE : Cq * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)) * b *
      (1 + (1 + (2 / c + 1) * (1 + Real.log b)) * (1 + Real.log b)) ≤
      Cq * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)) * b *
        ((3 + 4 * (2 / c + 1)) * Real.log X ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hCb; nlinarith
  have habs : Real.log X ^ 2 * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)) ≤
      Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
    have h := hLX X hXl; have he : (-(N + (2:ℕ) + 1) : ℝ) = -(N + 3) := (by push_cast; ring); rwa [he] at h
  calc _ ≤ Cq * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)) * b +
        (1 + (2 / c + 1) * (1 + Real.log b)) *
          (Cq * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)) * b * (1 + Real.log b)) := hmain
    _ = Cq * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)) * b *
        (1 + (1 + (2 / c + 1) * (1 + Real.log b)) * (1 + Real.log b)) := by ring
    _ ≤ Cq * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)) * b *
        ((3 + 4 * (2 / c + 1)) * Real.log X ^ 2) := hCqE
    _ = (3 + 4 * (2 / c + 1)) * Cq * b *
        (Real.log X ^ 2 * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ))) := by ring
    _ ≤ (3 + 4 * (2 / c + 1)) * Cq * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by have h5 : (0:ℝ) ≤ (3 + 4 * (2 / c + 1)) * Cq * b := (by positivity); exact mul_le_mul_of_nonneg_left habs h5
    _ ≤ K * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
        have h6 : (3 + 4 * (2 / c + 1)) * Cq ≤ K := by
          rw [hK]; have h7 : (0:ℝ) ≤ (3 + 4 * (2 / c + 1)) := (by positivity); have h8 : (0:ℝ) ≤ Cq := hCq.le
          have h9 : Cq ≤ max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) := by
            have ha1 : Cq ≤ Cq + 4 := (by linarith); have hb1 : Cq + 4 ≤ max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4) := le_max_right _ _
            have hc1 : max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4) ≤
                max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) := le_max_left _ _
            linarith
          have h10 : (0:ℝ) ≤ max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) := (by positivity); nlinarith
        have h7 : (0:ℝ) ≤ Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := (Real.exp_pos _).le
        calc (3 + 4 * (2 / c + 1)) * Cq * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ))
            = ((3 + 4 * (2 / c + 1)) * Cq) * (b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ))) := by ring
          _ ≤ K * (b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ))) := by refine mul_le_mul_of_nonneg_right ?_ (by positivity); linarith
          _ = K * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by ring
set_option maxHeartbeats 2000000 in
private theorem buchstab_main_term_exp_b1u23 (ω : ℝ → ℝ) (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω) (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) {c : ℝ} (hc : 0 < c) (N : ℝ) (hN : 0 < N) : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, C ≤ X → ∀ z : ℕ, X ^ c ≤ (z : ℝ) → ∀ a b : ℕ, 1 ≤ a → (b : ℝ) ≤ X → |∑ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log z) / Real.log z - ∑ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ z ≤ p), ((if a < p then (1 : ℝ) else 0) + ∑ m ∈ Finset.Ioc (max (a / p) 1) (b / p), ω (Real.log m / Real.log p) / Real.log p)| ≤ C * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
  obtain ⟨CA, hCA, hA'⟩ := prime_weight_transfer_exp_b1u23 ω hω hz hc (N + 2) (by linarith); obtain ⟨C1, hC1, h1'⟩ := buchstab_telescope_exp_b1u23 ω hω hz hc (N + 2) (by linarith); obtain ⟨C2, hC2, h2'⟩ := lattice_abel_exp_b1u23 ω hω hz hc (N + 2) (by linarith)
  refine ⟨CA + C1 + C2 + 3, by positivity, fun X hX z hzX a b ha hb => ?_⟩
  have hAb := hA' X (by linarith) z hzX a b ha hb; have h1 := h1' X (by linarith) z hzX a b ha hb; have h2 := h2' X (by linarith) z hzX a b ha hb
  have hid : ∑ n ∈ Finset.Ioc a b, (if z ≤ n then 1 / Real.log (n : ℝ) else 0) =
      ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k),
        (if a < k then (1 : ℝ) else 0) / Real.log k := by
    have hI : Finset.Ioc a b = (Finset.Icc 1 b).filter (fun k => a < k) := by ext k; simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hI, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : a < k <;> by_cases h2 : z ≤ k <;> simp [h1, h2]
  have e1 : ∑ n ∈ Finset.Ioc a b, ((if z ≤ n then 1 / Real.log (n : ℝ) else 0) +
        ∑ k ∈ Finset.Ico z n, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2)) =
      ∑ n ∈ Finset.Ioc a b, (if z ≤ n then 1 / Real.log (n : ℝ) else 0) +
        ∑ n ∈ Finset.Ioc a b, ∑ k ∈ Finset.Ico z n,
          ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) := Finset.sum_add_distrib
  have e2 : ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k),
        ((if a < k then (1 : ℝ) else 0) +
          ∑ m ∈ Finset.Ioc (max (a / k) 1) (b / k),
            ω (Real.log m / Real.log k) / Real.log k) / Real.log k =
      ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k),
          (if a < k then (1 : ℝ) else 0) / Real.log k +
        ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k),
          (∑ m ∈ Finset.Ioc (max (a / k) 1) (b / k),
            ω (Real.log m / Real.log k) / Real.log k) / Real.log k := by
    simp only [add_div, Finset.sum_add_distrib]
  rw [e1, hid] at h1; rw [e2] at hAb; obtain ⟨hA1, hA2⟩ := abs_le.mp hAb; obtain ⟨h11, h12⟩ := abs_le.mp h1; obtain ⟨h21, h22⟩ := abs_le.mp h2; have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b; have hE0 : 0 < Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) := Real.exp_pos _; have hX3 : (3 : ℝ) ≤ X := by have h1 : (0 : ℝ) ≤ CA + C1 + C2 := (by positivity); linarith
  have hlog1 : 1 ≤ Real.log X :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hu0 : 0 ≤ Real.log X ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hEE : Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) ≤
      Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have hstep : (CA + C1 + C2) * b * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) ≤
      (CA + C1 + C2 + 3) * b * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) := by
    have h0 : (0 : ℝ) ≤ b * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) := (by positivity); have h1 : CA + C1 + C2 ≤ CA + C1 + C2 + 3 := by linarith
    calc (CA + C1 + C2) * b * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ))
        = (CA + C1 + C2) * (b * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ))) := by ring
      _ ≤ (CA + C1 + C2 + 3) * (b * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_right h1 h0
      _ = _ := by ring
  refine le_trans ?_ ((le_trans hstep (mul_le_mul_of_nonneg_left hEE (by positivity)))); rw [abs_le]
  constructor <;> linarith
set_option maxHeartbeats 2000000 in
private theorem rough_density_strip_exp_b1u23 (ω : ℝ → ℝ) (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω) (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) {c : ℝ} (hc : 0 < c) (k : ℕ) : ∀ N : ℝ, 0 < N → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, C ≤ X → ∀ z : ℕ, X ^ c ≤ (z : ℝ) → ∀ a b : ℕ, 1 ≤ a → (b : ℝ) ≤ X → b < z ^ (k + 1) → |∑ n ∈ Finset.Ioc a b, (Task308.roughIndicator n z - ω (Real.log n / Real.log z) / Real.log z)| ≤ C * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
  induction k with
  | zero =>
    intro N hN
    refine ⟨1, one_pos, fun X hX z hzX a b ha hb hbz => ?_⟩
    rw [zero_add, pow_one] at hbz
    have hzero : ∑ n ∈ Finset.Ioc a b, (Task308.roughIndicator n z -
        ω (Real.log n / Real.log z) / Real.log z) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      obtain ⟨hna, hnb⟩ := Finset.mem_Ioc.mp hn; have hnz : n < z := lt_of_le_of_lt hnb hbz
      have hr : Task308.roughIndicator n z = 0 := by
        unfold Task308.roughIndicator; rw [ite_eq_right]
        rintro (h | h)
        · omega
        · have := Nat.minFac_le (by omega : 0 < n); omega
      have hlz : 0 < Real.log z := Real.log_pos (by exact_mod_cast (by omega : 1 < z)); have hu : Real.log n / Real.log z < 1 := (by rw [div_lt_one hlz]; exact Real.log_lt_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnz)); rw [hr, hz _ hu]; simp
    rw [hzero, abs_zero]; positivity
  | succ k ih =>
    intro N hN; obtain ⟨C1, hC1, h1⟩ := ih (N + 2) (by linarith); obtain ⟨C2, hC2, h2⟩ := buchstab_main_term_exp_b1u23 ω hω hz hc N hN; obtain ⟨CL, hCL, hLX⟩ := log_pow_mul_exp_le_b1u23 N 1
    refine ⟨max (max (max C1 C2) 3) CL + 2 * C1 + C2 + 10, by positivity,
      fun X hX z hzX a b ha hb hbz => ?_⟩
    have hC1le : C1 ≤ max (max (max C1 C2) 3) CL :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    have hC2le : C2 ≤ max (max (max C1 C2) 3) CL :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    have hCLle : CL ≤ max (max (max C1 C2) 3) CL := le_max_right _ _; have hX1 : C1 ≤ X := (by linarith); have hX2 : C2 ≤ X := (by linarith); have hXL : CL ≤ X := by linarith
    have hX3 : 3 ≤ X := by
      have h3 : (3:ℝ) ≤ max (max (max C1 C2) 3) CL :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
    have hlog1 : 1 ≤ Real.log X :=
      (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
    have hlog0 : 0 < Real.log X := (by linarith); have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hsplit : ∀ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ z ≤ p),
        ∑ m ∈ Finset.Ioc (a / p) (b / p), Task308.roughIndicator m p =
          (if a < p then (1 : ℝ) else 0) +
            ∑ m ∈ Finset.Ioc (max (a / p) 1) (b / p), Task308.roughIndicator m p := by
      intro p hp; obtain ⟨hpI, hpp, -⟩ := Finset.mem_filter.mp hp
      rw [cofactor_one_split hpp.two_le (Finset.mem_Icc.mp hpI).2 (fun m => Task308.roughIndicator m p)]
      simp [Task308.roughIndicator]
    have key : ∑ n ∈ Finset.Ioc a b, (Task308.roughIndicator n z -
          ω (Real.log n / Real.log z) / Real.log z) =
        ∑ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ z ≤ p),
          ∑ m ∈ Finset.Ioc (max (a / p) 1) (b / p),
            (Task308.roughIndicator m p - ω (Real.log m / Real.log p) / Real.log p) -
        (∑ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log z) / Real.log z -
          ∑ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ z ≤ p),
            ((if a < p then (1 : ℝ) else 0) +
              ∑ m ∈ Finset.Ioc (max (a / p) 1) (b / p),
                ω (Real.log m / Real.log p) / Real.log p)) := by
      rw [Finset.sum_sub_distrib, rough_sum_decomp z a b ha, Finset.sum_congr rfl hsplit]; simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
    have hinner : ∀ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ z ≤ p),
        |∑ m ∈ Finset.Ioc (max (a / p) 1) (b / p),
            (Task308.roughIndicator m p - ω (Real.log m / Real.log p) / Real.log p)| ≤
          C1 * b * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) * (p : ℝ)⁻¹ := by
      intro p hp; obtain ⟨hpI, hpp, hzp⟩ := Finset.mem_filter.mp hp; have hp0 : 0 < p := hpp.pos; have hbp : b / p < p ^ (k + 1) := (by rw [Nat.div_lt_iff_lt_mul hp0, ← pow_succ]; exact lt_of_lt_of_le hbz (Nat.pow_le_pow_left hzp _)); have hcast : ((b / p : ℕ) : ℝ) ≤ (b : ℝ) / p := Nat.cast_div_le
      have hbpX : ((b / p : ℕ) : ℝ) ≤ X :=
        le_trans (by exact_mod_cast Nat.div_le_self b p) hb
      have h := h1 X hX1 p (hzX.trans (by exact_mod_cast hzp)) (max (a / p) 1) (b / p)
        (le_max_right _ _) hbpX hbp
      calc _ ≤ C1 * ((b / p : ℕ) : ℝ) * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) := h
        _ ≤ C1 * ((b : ℝ) / p) * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) := by gcongr
        _ = _ := by rw [div_eq_mul_inv]; ring
    have hharm : ∑ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ z ≤ p), ((p : ℝ))⁻¹ ≤
        2 * Real.log X := by
      have hs : ∑ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ z ≤ p), ((p : ℝ))⁻¹ ≤
          ∑ p ∈ Finset.Icc 1 b, ((p : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => by positivity)
      have hh : ∑ p ∈ Finset.Icc 1 b, ((p : ℝ))⁻¹ = (harmonic b : ℝ) := by simp [harmonic_eq_sum_Icc]
      have hl : Real.log b ≤ Real.log X := by
        rcases Nat.eq_zero_or_pos b with h0 | h0
        · subst h0; simpa using hlog0.le
        · exact Real.log_le_log (by exact_mod_cast h0) hb
      have := harmonic_le_one_add_log b; linarith
    have hleaf := h2 X hX2 z hzX a b ha hb
    have habs : Real.log X ^ 1 * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) ≤
        Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
      have h := hLX X hXL; have he : (-(N + (1:ℕ) + 1) : ℝ) = -(N + 2) := (by push_cast; ring); rwa [he] at h
    rw [pow_one] at habs
    have hbound1 : C1 * b * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) * (2 * Real.log X) ≤
        2 * C1 * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
      have h1' : Real.log X * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) ≤
          Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := habs
      have h2' : (0:ℝ) ≤ 2 * C1 * b := by positivity
      calc C1 * b * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) * (2 * Real.log X)
          = 2 * C1 * b * (Real.log X * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ))) := by ring
        _ ≤ 2 * C1 * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1' h2'
    have hEE : Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) ≤
        Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
      refine le_trans ?_ habs; have h1' : (0:ℝ) ≤ Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) := (Real.exp_pos _).le; have h2' : (1:ℝ) ≤ Real.log X := hlog1; nlinarith
    rw [key]
    calc _ ≤ |∑ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ z ≤ p),
              ∑ m ∈ Finset.Ioc (max (a / p) 1) (b / p),
                (Task308.roughIndicator m p - ω (Real.log m / Real.log p) / Real.log p)| +
            C2 * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := (abs_sub _ _).trans (by gcongr)
      _ ≤ ∑ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ z ≤ p),
              C1 * b * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) * (p : ℝ)⁻¹ +
            C2 * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
          gcongr; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hinner)
      _ ≤ C1 * b * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) * (2 * Real.log X) +
            C2 * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
          rw [← Finset.mul_sum]; gcongr
      _ ≤ 2 * C1 * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) +
            C2 * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by linarith
      _ ≤ (max (max (max C1 C2) 3) CL + 2 * C1 + C2 + 10) * b *
            Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
          have hcoef : 2 * C1 + C2 ≤ max (max (max C1 C2) 3) CL + 2 * C1 + C2 + 10 := (by linarith); have hpos : (0:ℝ) ≤ b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := (by positivity); nlinarith [mul_le_mul_of_nonneg_right hcoef hpos]
set_option maxHeartbeats 2000000 in
private theorem rough_interval_density_exp_b1u23 (ω : ℝ → ℝ) (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω) (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) {c : ℝ} (hc : 0 < c) (N : ℝ) (hN : 0 < N) : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, C ≤ X → ∀ z : ℕ, X ^ c ≤ (z : ℝ) → ∀ a b : ℕ, 1 ≤ a → (b : ℝ) ≤ X → |∑ n ∈ Finset.Ioc a b, (Task308.roughIndicator n z - ω (Real.log n / Real.log z) / Real.log z)| ≤ C * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := rough_density_strip_exp_b1u23 ω hω hz hc ⌈1 / c⌉₊ N hN
  refine ⟨C + 2, by linarith, fun X hX z hzX a b ha hb => ?_⟩
  have hX1 : 1 < X := (by linarith); have hk : 1 < c * ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) := by have h1 : 1 / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _; rw [div_le_iff₀ hc] at h1; push_cast; nlinarith
  have hbz : b < z ^ (⌈1 / c⌉₊ + 1) := by
    have h3 : X < (z : ℝ) ^ (⌈1 / c⌉₊ + 1) := by
      calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
        _ < X ^ (c * ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt hX1 hk
        _ = (X ^ c) ^ (⌈1 / c⌉₊ + 1) := by rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
        _ ≤ (z : ℝ) ^ (⌈1 / c⌉₊ + 1) :=
            pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hzX _
    exact_mod_cast lt_of_le_of_lt hb h3
  calc _ ≤ C * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) :=
        h X (by linarith) z hzX a b ha hb hbz
    _ ≤ (C + 2) * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b; have hE : (0:ℝ) ≤ Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := (Real.exp_pos _).le; have hcb : (0:ℝ) ≤ b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := (by positivity); nlinarith [mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 2) hcb]
private theorem norm_exp_I_sub_one_ge_b1u23 {x : ℝ} (hx : |x| ≤ 1) : |x| / 2 ≤ ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ := by
  have hxpi : |x| ≤ Real.pi / 2 := (by have hpi : (1 : ℝ) ≤ Real.pi / 2 := (by linarith [Real.pi_gt_three]); linarith); have hsin : (2 / Real.pi) * |x| ≤ |Real.sin x| := Real.mul_abs_le_abs_sin hxpi; have hcoef : (1 / 2 : ℝ) ≤ 2 / Real.pi := (by have hpi := Real.pi_lt_four; have hpi0 := Real.pi_pos; rw [div_le_div_iff₀ (by norm_num) hpi0]; nlinarith); have h1 : |x| / 2 ≤ |Real.sin x| := (by have hposx : 0 ≤ |x| := abs_nonneg x; have hm := mul_le_mul_of_nonneg_right hcoef hposx; linarith); have hIm : (Complex.exp ((x : ℂ) * Complex.I) - 1).im = Real.sin x := by have := Complex.exp_ofReal_mul_I_im x; simpa using this
  calc |x| / 2 ≤ |Real.sin x| := h1
    _ = |(Complex.exp ((x : ℂ) * Complex.I) - 1).im| := by rw [hIm]
    _ ≤ ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ := Complex.abs_im_le_norm _
private theorem norm_exp_I_sub_one_le_b1u23 {x : ℝ} (hx : |x| ≤ 1) : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ 2 * |x| := by have hxnorm : ‖((x : ℂ) * Complex.I)‖ ≤ 1 := (by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hx); have h := Complex.norm_exp_sub_one_le (x := ((x : ℂ) * Complex.I)) hxnorm; have hnorm : ‖(x : ℂ) * Complex.I‖ = |x| := (by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]); rw [hnorm] at h; simpa using h
private theorem log_succ_ratio_bounds_b1u23 {n : ℕ} (hn : 1 ≤ n) : (1 : ℝ) / ((n : ℝ) + 1) ≤ Real.log (((n : ℝ) + 1) / (n : ℝ)) ∧ Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := (by exact_mod_cast (by omega : 0 < n)); have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hupper : Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn1pos hnpos)
    have hsub : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
      field_simp <;> ring
    rwa [hsub] at h
  have hlower : (1 : ℝ) / ((n : ℝ) + 1) ≤ Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hnpos hn1pos)
    have hsub : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by
      field_simp <;> ring
    rw [hsub] at h
    have hlog : Real.log ((n : ℝ) / ((n : ℝ) + 1)) =
        - Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
      rw [Real.log_div hnpos.ne' hn1pos.ne', Real.log_div hn1pos.ne' hnpos.ne']; ring
    rw [hlog] at h; linarith
  exact ⟨hlower, hupper⟩
private theorem delta_step_formula_b1u23 {T : ℝ} {n : ℕ} (hn : 2 ≤ n) : (-T * Real.log ((((n : ℝ) + 1) + 1) / ((n : ℝ) + 1))) - (-T * Real.log (((n : ℝ) + 1) / (n : ℝ))) = -T * Real.log (1 - 1 / ((n : ℝ) + 1) ^ 2) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := (by exact_mod_cast (by omega : 0 < n)); have hn1 : (0 : ℝ) < (n : ℝ) + 1 := (by linarith); have hn2 : (0 : ℝ) < (n : ℝ) + 2 := (by linarith); have hne1 : ((n : ℝ) + 1) ≠ 0 := hn1.ne'; have hne0 : (n : ℝ) ≠ 0 := hn0.ne'; have hne2 : ((n : ℝ) + 1) + 1 ≠ 0 := by linarith
  have hratio :
      ((((n : ℝ) + 1) + 1) / ((n : ℝ) + 1)) / (((n : ℝ) + 1) / (n : ℝ)) =
        1 - 1 / ((n : ℝ) + 1) ^ 2 := by
    field_simp; ring
  have hlog : Real.log (((((n : ℝ) + 1) + 1) / ((n : ℝ) + 1)) /
        (((n : ℝ) + 1) / (n : ℝ))) =
      Real.log ((((n : ℝ) + 1) + 1) / ((n : ℝ) + 1)) -
      Real.log (((n : ℝ) + 1) / (n : ℝ)) :=
    Real.log_div (by positivity) (by positivity)
  rw [hratio] at hlog; rw [hlog]; ring
private theorem log_one_sub_inv_sq_abs_le_b1u23 {n : ℕ} (hn : 2 ≤ n) : |Real.log (1 - 1 / ((n : ℝ) + 1) ^ 2)| ≤ 2 / ((n : ℝ) + 1) ^ 2 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := (by exact_mod_cast (by omega : 0 < n)); have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := (by linarith); set x : ℝ := 1 / ((n : ℝ) + 1) ^ 2 with hx; have hxpos : 0 < x := (by positivity); have hxle : x ≤ 1 / 4 := (by have h3 : (3 : ℝ) ≤ (n : ℝ) + 1 := (by have : (2 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn); linarith); have hsq : (4 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := (by nlinarith); rw [hx]; exact one_div_le_one_div_of_le (by norm_num) hsq); have hxlt : x < 1 := (by linarith); have hpos : 0 < 1 - x := (by linarith); have h1 : -(Real.log (1 - x)) = Real.log (1 / (1 - x)) := by rw [Real.log_div one_ne_zero (by linarith), Real.log_one]; ring
  have h2 : Real.log (1 / (1 - x)) ≤ 1 / (1 - x) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h3 : 1 / (1 - x) - 1 = x / (1 - x) := (by field_simp; ring); have h4 : x / (1 - x) ≤ 2 * x := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hlogneg : Real.log (1 - x) ≤ 0 :=
    Real.log_nonpos (by linarith : 0 ≤ 1 - x) (by linarith : 1 - x ≤ 1)
  calc |Real.log (1 - x)| = -(Real.log (1 - x)) := by rw [abs_of_nonpos hlogneg]
    _ = Real.log (1 / (1 - x)) := h1
    _ ≤ x / (1 - x) := by rw [← h3]; exact h2
    _ ≤ 2 * x := h4
    _ = 2 / ((n : ℝ) + 1) ^ 2 := by rw [hx]; ring
private theorem theta_step_b1u23 {T y : ℝ} (hy : 0 < y) {n : ℕ} (hn : 1 ≤ n) : T * Real.log (y / ((n + 1 : ℕ) : ℝ)) = T * Real.log (y / (n : ℝ)) + (-T * Real.log (((n : ℝ) + 1) / (n : ℝ))) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := (by exact_mod_cast (by omega : 0 < n)); have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast, Real.log_div hy.ne' (by linarith : ((n : ℝ) + 1) ≠ 0),
    Real.log_div hy.ne' hnpos.ne', Real.log_div (by linarith : ((n : ℝ) + 1) ≠ 0) hnpos.ne']
  ring
private theorem phase_sin_partial_sum_b1u23 {A B : ℕ} {T y : ℝ} (hA : 2 ≤ A) (hAB : A ≤ B) (hB : B ≤ 8 * A) (hT : 0 < T) (hTA : T ≤ (A : ℝ)) (hlo : (9 / 8 : ℝ) ≤ y / (B : ℝ)) (hhi : y / (A : ℝ) ≤ 16) : ∀ i : ℕ, A ≤ i → i ≤ B → |∑ m ∈ Finset.Ioc A i, Real.sin (T * Real.log (y / (m : ℝ)))| ≤ 20000 * (A : ℝ) / T := by
  have hApos : (0 : ℝ) < (A : ℝ) := (by exact_mod_cast (by omega : 0 < A)); have hBpos : (0 : ℝ) < (B : ℝ) := (by have hAB' : (A : ℝ) ≤ (B : ℝ) := (by exact_mod_cast hAB); linarith); have hypos : 0 < y := by have h1 : (9 / 8 : ℝ) * (B : ℝ) ≤ y := (le_div_iff₀ hBpos).mp hlo; have h2 : (0 : ℝ) < (9 / 8 : ℝ) * (B : ℝ) := (by positivity); linarith
  let theta : ℕ → ℝ := fun n => T * Real.log (y / (n : ℝ))
  let delta : ℕ → ℝ := fun n => -T * Real.log (((n : ℝ) + 1) / (n : ℝ))
  let e : ℕ → ℂ := fun n => Complex.exp ((theta n : ℂ) * Complex.I)
  let r : ℕ → ℂ := fun n => Complex.exp ((delta n : ℂ) * Complex.I)
  let d : ℕ → ℂ := fun m => r (m - 1) / (r (m - 1) - 1)
  have hdelta_bounds : ∀ n : ℕ, A ≤ n → n ≤ B →
      T / (9 * (A : ℝ)) ≤ |delta n| ∧ |delta n| ≤ 1 := by
    intro n hnA hnB; have hn1 : 1 ≤ n := (by omega); have hlogb := log_succ_ratio_bounds_b1u23 hn1
    have hlogpos : 0 ≤ Real.log (((n : ℝ) + 1) / (n : ℝ)) :=
      le_trans (by positivity) hlogb.1
    have habs : |delta n| = T * Real.log (((n : ℝ) + 1) / (n : ℝ)) := (by dsimp [delta]; rw [abs_mul, abs_neg, abs_of_pos hT, abs_of_nonneg hlogpos]); constructor
    · rw [habs]
      have hlow := hlogb.1; have hden : (n : ℝ) + 1 ≤ 9 * (A : ℝ) := (by have hnB' : (n : ℝ) ≤ (B : ℝ) := (by exact_mod_cast hnB); have hB' : (B : ℝ) ≤ 8 * (A : ℝ) := (by exact_mod_cast hB); have hA2' : (2 : ℝ) ≤ (A : ℝ) := (by exact_mod_cast hA); linarith); have hstep : T / (9 * (A : ℝ)) ≤ T * (1 / ((n : ℝ) + 1)) := by rw [show T * (1 / ((n : ℝ) + 1)) = T / ((n : ℝ) + 1) by ring]; exact div_le_div_of_nonneg_left hT.le (by positivity) hden
      have h2 : T * (1 / ((n : ℝ) + 1)) ≤
          T * Real.log (((n : ℝ) + 1) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlow hT.le
      linarith [hstep, h2, habs]
    · rw [habs]
      have hup := hlogb.2; have hnpos : (0 : ℝ) < (n : ℝ) := (by exact_mod_cast (by omega : 0 < n)); have hnA' : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnA
      calc T * Real.log (((n : ℝ) + 1) / (n : ℝ))
          ≤ T * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hup hT.le
        _ = T / (n : ℝ) := by ring
        _ ≤ T / (A : ℝ) := div_le_div_of_nonneg_left hT.le hApos hnA'
        _ ≤ 1 := by rw [div_le_one hApos]; exact hTA
  have hdelta_diff : ∀ n : ℕ, A ≤ n →
      |delta (n + 1) - delta n| ≤ 2 * T / (A : ℝ) ^ 2 := by
    intro n hnA; have hn2 : 2 ≤ n := le_trans hA hnA; have hformula := delta_step_formula_b1u23 (T := T) hn2; have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hdeq : delta (n + 1) - delta n =
        -T * Real.log (1 - 1 / ((n : ℝ) + 1) ^ 2) := by
      dsimp [delta]; rw [hcast]; exact hformula
    have habs := log_one_sub_inv_sq_abs_le_b1u23 hn2; have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := (by have : (2 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn2); linarith); have hA2le : (A : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by have hAn : (A : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hnA); nlinarith [sq_nonneg ((n : ℝ) - (A : ℝ))]
    calc |delta (n + 1) - delta n|
        = |(-T) * Real.log (1 - 1 / ((n : ℝ) + 1) ^ 2)| := by rw [hdeq]
      _ = T * |Real.log (1 - 1 / ((n : ℝ) + 1) ^ 2)| := by rw [abs_mul, abs_neg, abs_of_pos hT]
      _ ≤ T * (2 / ((n : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left habs hT.le
      _ = 2 * T / ((n : ℝ) + 1) ^ 2 := by ring
      _ ≤ 2 * T / (A : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hA2le
  have hr_lower : ∀ n : ℕ, A ≤ n → n ≤ B →
      T / (18 * (A : ℝ)) ≤ ‖r n - 1‖ := by
    intro n hnA hnB; have hb := hdelta_bounds n hnA hnB; have hge := norm_exp_I_sub_one_ge_b1u23 hb.2; have h1 : T / (18 * (A : ℝ)) ≤ |delta n| / 2 := (by have h2 := div_le_div_of_nonneg_right hb.1 (by norm_num : (0 : ℝ) ≤ 2); have hdiv2 : (T / (9 * (A : ℝ))) / 2 = T / (18 * (A : ℝ)) := (by field_simp; ring); linarith [h2, hdiv2]); have h2 : |delta n| / 2 ≤ ‖r n - 1‖ := (by simpa [r] using hge); linarith
  have hr_ne_one : ∀ n : ℕ, A ≤ n → n ≤ B → r n - 1 ≠ 0 := (by intro n hnA hnB hzero; have hlow := hr_lower n hnA hnB; rw [hzero, norm_zero] at hlow; have hpos : (0 : ℝ) < T / (18 * (A : ℝ)) := (by positivity); linarith); have hd_bound : ∀ m : ℕ, A < m → m ≤ B → ‖d m‖ ≤ 18 * (A : ℝ) / T := by intro m hmA hmB; have hm1 : A ≤ m - 1 := (by omega); have hm2 : m - 1 ≤ B := (by omega); have hlow := hr_lower (m - 1) hm1 hm2; have hne := hr_ne_one (m - 1) hm1 hm2; have hdenpos : 0 < ‖r (m - 1) - 1‖ := norm_pos_iff.mpr hne; have hnum : ‖r (m - 1)‖ = 1 := Complex.norm_exp_ofReal_mul_I _; have hcoef : 0 ≤ 18 * (A : ℝ) / T := (by positivity); have hmul := mul_le_mul_of_nonneg_left hlow hcoef; have hcancel : (18 * (A : ℝ) / T) * (T / (18 * (A : ℝ))) = 1 := (by field_simp); rw [hcancel] at hmul; dsimp [d]; rw [norm_div, hnum, div_le_iff₀ hdenpos]; linarith
  have hd_diff : ∀ m : ℕ, A < m → m + 1 ≤ B → ‖d m - d (m + 1)‖ ≤ 1296 / T := by
    intro m hmA hmB; have hdiff0 := hdelta_diff (m - 1) (by omega); rw [show m - 1 + 1 = m by omega] at hdiff0; have hsmall : |delta m - delta (m - 1)| ≤ 1 := (by have hle' : 2 * T / (A : ℝ) ^ 2 ≤ 1 := (by have hA2' : (2 : ℝ) ≤ (A : ℝ) := (by exact_mod_cast hA); rw [div_le_one (by positivity)]; nlinarith [hT.le, hA2', hApos]); linarith); have hnum0 := norm_exp_I_sub_one_le_b1u23 hsmall
    have hnum_le : ‖r m - r (m - 1)‖ ≤ 4 * T / (A : ℝ) ^ 2 := by
      have hstepr : r m =
          r (m - 1) * Complex.exp ((((delta m - delta (m - 1)) : ℝ) : ℂ) * Complex.I) := by
        dsimp [r]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hsub : r m - r (m - 1) =
          r (m - 1) * (Complex.exp ((((delta m - delta (m - 1)) : ℝ) : ℂ) * Complex.I) - 1) := by
        rw [hstepr]; ring
      rw [hsub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      calc _ ≤ 2 * |delta m - delta (m - 1)| := hnum0
        _ ≤ 2 * (2 * T / (A : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hdiff0 (by norm_num)
        _ = 4 * T / (A : ℝ) ^ 2 := by ring
    have hlow1 := hr_lower (m - 1) (by omega) (by omega); have hlow2 := hr_lower m (by omega) (by omega); have hne1 := hr_ne_one (m - 1) (by omega) (by omega); have hne2 := hr_ne_one m (by omega) (by omega)
    have hd_eq : d m - d (m + 1) =
        (r m - r (m - 1)) / ((r (m - 1) - 1) * (r m - 1)) := by
      dsimp [d]; field_simp [hne1, hne2]; ring
    have hdenlower : (T / (18 * (A : ℝ))) ^ 2 ≤ ‖(r (m - 1) - 1) * (r m - 1)‖ := (by rw [norm_mul, sq]; exact mul_le_mul hlow1 hlow2 (by positivity) (norm_nonneg _)); have hdenpos : 0 < ‖(r (m - 1) - 1) * (r m - 1)‖ := (by have : (0 : ℝ) < (T / (18 * (A : ℝ))) ^ 2 := (by positivity); linarith); rw [hd_eq, norm_div, div_le_iff₀ hdenpos]
    have hcalc : (1296 / T) * (T / (18 * (A : ℝ))) ^ 2 =
        4 * T / (A : ℝ) ^ 2 := by
      field_simp <;> ring
    calc ‖r m - r (m - 1)‖ ≤ 4 * T / (A : ℝ) ^ 2 := hnum_le
      _ = (1296 / T) * (T / (18 * (A : ℝ))) ^ 2 := hcalc.symm
      _ ≤ (1296 / T) * ‖(r (m - 1) - 1) * (r m - 1)‖ :=
          mul_le_mul_of_nonneg_left hdenlower (by positivity)
  have hd_rel : ∀ m : ℕ, A < m → m ≤ B → e m = d m * (e m - e (m - 1)) := by
    intro m hmA hmB; have hm1 : 1 ≤ m - 1 := (by omega); have hst := theta_step_b1u23 (T := T) (y := y) hypos (n := m - 1) hm1; rw [show m - 1 + 1 = m by omega] at hst; have hst' : theta m = theta (m - 1) + delta (m - 1) := (by simpa [theta, delta] using hst); have he_step : e m = e (m - 1) * r (m - 1) := (by dsimp [e, r]; rw [← Complex.exp_add, hst']; congr 1; push_cast; ring); have hne := hr_ne_one (m - 1) (by omega) (by omega); have hsub : e m - e (m - 1) = e (m - 1) * (r (m - 1) - 1) := (by rw [he_step]; ring); rw [hsub, he_step]; dsimp [d]
    field_simp [hne] <;> ring
  intro i hiA hiB; rcases eq_or_lt_of_le hiA with hEq | hAlt
  · subst hEq; simp; positivity
  have hiA1 : A + 1 ≤ i := by omega
  have htel : ∀ j : ℕ, A + 1 ≤ j → j ≤ B →
      ∑ m ∈ Finset.Ioc A j, e m =
        d j * e j - d (A + 1) * e A +
          ∑ m ∈ Finset.Ioc A (j - 1), (d m - d (m + 1)) * e m := by
    intro j hj1
    induction j, hj1 using Nat.le_induction with
    | base =>
        intro _; have hIoc : Finset.Ioc A (A + 1) = {A + 1} := (by ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega); have hself : Finset.Ioc A (A + 1 - 1) = ∅ := (by rw [show A + 1 - 1 = A by omega]; exact Finset.Ioc_self A); have hsub : A + 1 - 1 = A := (by omega); have hrel := hd_rel (A + 1) (by omega) (by omega : A + 1 ≤ B); rw [hsub] at hrel
        calc ∑ m ∈ Finset.Ioc A (A + 1), e m
            = e (A + 1) := by rw [hIoc, Finset.sum_singleton]
          _ = d (A + 1) * (e (A + 1) - e A) := hrel
          _ = d (A + 1) * e (A + 1) - d (A + 1) * e A + 0 := by ring
          _ = d (A + 1) * e (A + 1) - d (A + 1) * e A +
                ∑ m ∈ Finset.Ioc A (A + 1 - 1), (d m - d (m + 1)) * e m := by
              rw [hself, Finset.sum_empty, add_zero]
    | succ j hj1 ih =>
        intro hjBsucc; have hjB : j ≤ B := (by omega); have ih' := ih hjB
        have hsum1 : ∑ m ∈ Finset.Ioc A (j + 1), e m =
            ∑ m ∈ Finset.Ioc A j, e m + e (j + 1) :=
          Finset.sum_Ioc_succ_top (show A ≤ j by omega) e
        have hsub2 : j + 1 - 1 = j := (by omega); have hrel := hd_rel (j + 1) (by omega) (by omega : j + 1 ≤ B); rw [hsub2] at hrel
        have hsplit : ∑ k ∈ Finset.Ioc A j, (d k - d (k + 1)) * e k =
            (∑ k ∈ Finset.Ioc A (j - 1), (d k - d (k + 1)) * e k) +
              (d j - d (j + 1)) * e j := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega]
          rw [Finset.sum_Ioc_succ_top (show A ≤ j - 1 by omega)
            (f := fun k => (d k - d (k + 1)) * e k)]
          simp only [show (j - 1) + 1 = j by omega]
        calc ∑ m ∈ Finset.Ioc A (j + 1), e m
            = (∑ m ∈ Finset.Ioc A j, e m) + e (j + 1) := hsum1
          _ = (d j * e j - d (A + 1) * e A +
                ∑ m ∈ Finset.Ioc A (j - 1), (d m - d (m + 1)) * e m) +
                d (j + 1) * (e (j + 1) - e j) := by
                conv_lhs => rw [ih', hrel]
          _ = d (j + 1) * e (j + 1) - d (A + 1) * e A +
                (∑ m ∈ Finset.Ioc A (j - 1), (d m - d (m + 1)) * e m +
                  (d j - d (j + 1)) * e j) := by ring
          _ = d (j + 1) * e (j + 1) - d (A + 1) * e A +
                ∑ m ∈ Finset.Ioc A j, (d m - d (m + 1)) * e m := by
              rw [hsplit]
  have hsum_eq := htel i hiA1 hiB
  have hsin_sum : (∑ m ∈ Finset.Ioc A i, e m).im =
      ∑ m ∈ Finset.Ioc A i, Real.sin (theta m) := by
    simp [e, Complex.exp_ofReal_mul_I_im]
  have he_norm : ∀ n, ‖e n‖ = 1 := fun n => Complex.norm_exp_ofReal_mul_I _
  have hnorm_le : ‖∑ m ∈ Finset.Ioc A i, e m‖ ≤ 20000 * (A : ℝ) / T := by
    rw [hsum_eq]; have hdi := hd_bound i (by omega) hiB; have hdA1 := hd_bound (A + 1) (by omega) (by omega : A + 1 ≤ B); have hpart1 : ‖d i * e i‖ ≤ 18 * (A : ℝ) / T := (by rw [norm_mul, he_norm i, mul_one]; exact hdi); have hpart2 : ‖d (A + 1) * e A‖ ≤ 18 * (A : ℝ) / T := by rw [norm_mul, he_norm A, mul_one]; exact hdA1
    have hpart3 : ‖∑ m ∈ Finset.Ioc A (i - 1), (d m - d (m + 1)) * e m‖ ≤
        (7 * (A : ℝ)) * (1296 / T) := by
      refine (norm_sum_le _ _).trans ?_
      have hsumle : ∑ m ∈ Finset.Ioc A (i - 1), ‖(d m - d (m + 1)) * e m‖ ≤
          ∑ m ∈ Finset.Ioc A (i - 1), (1296 / T) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [norm_mul, he_norm m, mul_one]; have hmA : A < m := (Finset.mem_Ioc.mp hm).1; have hmle : m ≤ i - 1 := (Finset.mem_Ioc.mp hm).2; exact hd_diff m hmA (by omega : m + 1 ≤ B)
      refine hsumle.trans ?_
      · rw [Finset.sum_const, nsmul_eq_mul]; have hcard : ((Finset.Ioc A (i - 1)).card : ℝ) ≤ 7 * (A : ℝ) := (by rw [Nat.card_Ioc]; have hcast : (((i - 1 - A : ℕ)) : ℝ) ≤ 7 * (A : ℝ) := (by have hnat : i - 1 - A ≤ 7 * A := (by omega); exact_mod_cast hnat); simpa using hcast); exact mul_le_mul_of_nonneg_right hcard (by positivity)
    have htot : ‖d i * e i - d (A + 1) * e A +
          ∑ m ∈ Finset.Ioc A (i - 1), (d m - d (m + 1)) * e m‖ ≤
        (18 * (A : ℝ) / T + 18 * (A : ℝ) / T) + (7 * (A : ℝ)) * (1296 / T) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ hpart3); exact (norm_sub_le _ _).trans (add_le_add hpart1 hpart2)
    refine htot.trans ?_
    have hcomb : (18 * (A : ℝ) / T + 18 * (A : ℝ) / T) +
        (7 * (A : ℝ)) * (1296 / T) = (36 + 9072) * (A : ℝ) / T := by
      field_simp <;> ring
    rw [hcomb]; have hcoef : (36 + 9072 : ℝ) ≤ 20000 := (by norm_num); exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef hApos.le) hT.le
  have hsinr : |∑ m ∈ Finset.Ioc A i, Real.sin (T * Real.log (y / (m : ℝ)))| =
      |(∑ m ∈ Finset.Ioc A i, e m).im| := by
    rw [hsin_sum]
  rw [hsinr]; exact (Complex.abs_im_le_norm _).trans hnorm_le
private theorem log_amp_bounds_b1u23 {t : ℝ} (ht1 : (9 / 8 : ℝ) ≤ t) (ht2 : t ≤ 16) : (1 / 9 : ℝ) ≤ Real.log t ∧ Real.log t ≤ 15 := by
  have htpos : 0 < t := (by linarith); have hlog_ge : Real.log (9 / 8 : ℝ) ≤ Real.log t := Real.log_le_log (by norm_num) ht1
  have hlog98 : (1 / 9 : ℝ) ≤ Real.log (9 / 8 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (8 : ℝ) / 9 by norm_num)
    have h1 : Real.log ((8 : ℝ) / 9) = Real.log (8 : ℝ) - Real.log (9 : ℝ) :=
      Real.log_div (by norm_num) (by norm_num)
    have h2 : Real.log ((9 : ℝ) / 8) = Real.log (9 : ℝ) - Real.log (8 : ℝ) :=
      Real.log_div (by norm_num) (by norm_num)
    have h3 : ((8 : ℝ) / 9) - 1 = -(1 / 9 : ℝ) := (by norm_num); rw [h3] at h; linarith
  have hlog_le : Real.log t ≤ Real.log (16 : ℝ) := Real.log_le_log htpos ht2; have h4 : Real.log (16 : ℝ) ≤ 15 := (by have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num); norm_num at this; exact this); exact ⟨hlog98.trans hlog_ge, hlog_le.trans h4⟩
private theorem sum_inv_telescope_b1u23 (A j : ℕ) (hA : 2 ≤ A) (hAj : A ≤ j) : ∑ m ∈ Finset.Ico A j, ((1 : ℝ) / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) = 1 / (A : ℝ) - 1 / (j : ℝ) := by
  induction j, hAj using Nat.le_induction with
  | base => simp
  | succ j hAj ih =>
      rw [Finset.sum_Ico_succ_top hAj
        (fun m : ℕ => (1 : ℝ) / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)), ih]
      have hApos : (0 : ℝ) < (A : ℝ) := (by exact_mod_cast (by omega : 0 < A)); have hjpos : (0 : ℝ) < (j : ℝ) := (by have : (A : ℝ) ≤ (j : ℝ) := (by exact_mod_cast hAj); linarith); have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := (by push_cast; ring); rw [hcast]; field_simp; ring
private theorem amp_lipschitz_b1u23 {r s : ℝ} (hr1 : (9 / 8 : ℝ) ≤ r) (hr2 : r ≤ 16) (hs1 : (9 / 8 : ℝ) ≤ s) (hs2 : s ≤ 16) : |Real.sqrt r / Real.log r - Real.sqrt s / Real.log s| ≤ 1000 * |r - s| := by
  have hrpos : 0 < r := (by linarith); have hspos : 0 < s := by linarith
  have hlog_lo : ∀ t : ℝ, (9 / 8 : ℝ) ≤ t → t ≤ 16 → (1 / 9 : ℝ) ≤ Real.log t := by
    intro t ht1 ht2; have htpos : 0 < t := (by linarith); have hlog_ge : Real.log (9 / 8 : ℝ) ≤ Real.log t := Real.log_le_log (by norm_num) ht1
    have hlog98 : (1 / 9 : ℝ) ≤ Real.log (9 / 8 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (8 : ℝ) / 9 by norm_num)
      have h1 : Real.log ((8 : ℝ) / 9) = Real.log (8 : ℝ) - Real.log (9 : ℝ) :=
        Real.log_div (by norm_num) (by norm_num)
      have h2 : Real.log ((9 : ℝ) / 8) = Real.log (9 : ℝ) - Real.log (8 : ℝ) :=
        Real.log_div (by norm_num) (by norm_num)
      have h3 : ((8 : ℝ) / 9) - 1 = -(1 / 9 : ℝ) := (by norm_num); rw [h3] at h; linarith
    linarith
  have hrlog_lo : (1 / 9 : ℝ) ≤ Real.log r := hlog_lo r hr1 hr2; have hslog_lo : (1 / 9 : ℝ) ≤ Real.log s := hlog_lo s hs1 hs2; have hrlog_pos : 0 < Real.log r := (by linarith); have hslog_pos : 0 < Real.log s := (by linarith); have hsqr : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hrpos.le; have hsqs : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hspos.le; have hsqrt_ge1_r : (1 : ℝ) ≤ Real.sqrt r := (by have h : (1 : ℝ) ^ 2 ≤ r := (by norm_num; linarith); have := (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) hrpos.le).mpr h; simpa using this); have hsqrt_ge1_s : (1 : ℝ) ≤ Real.sqrt s := (by have h : (1 : ℝ) ^ 2 ≤ s := (by norm_num; linarith); have := (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) hspos.le).mpr h; simpa using this); have hsqrt_le4_r : Real.sqrt r ≤ 4 := (by have h : r ≤ (4 : ℝ) ^ 2 := (by norm_num; linarith); have := Real.sqrt_le_sqrt h; simpa using this); have hsqrt_le4_s : Real.sqrt s ≤ 4 := by have h : s ≤ (4 : ℝ) ^ 2 := (by norm_num; linarith); have := Real.sqrt_le_sqrt h; simpa using this
  have hsqrtdiff : |Real.sqrt r - Real.sqrt s| ≤ |r - s| := by
    have hprod : (Real.sqrt r - Real.sqrt s) * (Real.sqrt r + Real.sqrt s) = r - s := by
      calc (Real.sqrt r - Real.sqrt s) * (Real.sqrt r + Real.sqrt s)
          = (Real.sqrt r * Real.sqrt r) - (Real.sqrt s * Real.sqrt s) := by ring
        _ = r - s := by rw [hsqr, hsqs]
    have hsumpos : 0 ≤ Real.sqrt r + Real.sqrt s := (by linarith [Real.sqrt_nonneg r, Real.sqrt_nonneg s]); have habs := congrArg abs hprod; rw [abs_mul, abs_of_nonneg hsumpos] at habs; have hsum1 : (1 : ℝ) ≤ Real.sqrt r + Real.sqrt s := (by linarith [hsqrt_ge1_r, hsqrt_ge1_s]); have hdiffnonneg : 0 ≤ |Real.sqrt r - Real.sqrt s| := abs_nonneg _; have hle := mul_le_mul_of_nonneg_left hsum1 hdiffnonneg; rw [mul_one] at hle; rw [habs] at hle; exact hle
  have hlogdiff_le : ∀ {a b : ℝ}, (0 : ℝ) < a → (0 : ℝ) < b →
      (9 / 8 : ℝ) ≤ a → a ≤ b →
      Real.log b - Real.log a ≤ 2 * (b - a) := by
    intro a b ha hb ha9 hab; have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha); have h2 : Real.log (b / a) = Real.log b - Real.log a := Real.log_div hb.ne' ha.ne'; have h3 : b / a - 1 = (b - a) / a := (by field_simp); have h4 : (b - a) / a ≤ 2 * (b - a) := (by have hnn : 0 ≤ b - a := (by linarith); rw [div_le_iff₀ ha]; nlinarith); linarith
  have hlogdiff : |Real.log r - Real.log s| ≤ 2 * |r - s| := by
    rcases le_total r s with hrs | hrs
    · have hle := hlogdiff_le hrpos hspos hr1 hrs; have hlogle : Real.log r ≤ Real.log s := Real.log_le_log hrpos hrs; have habs : |Real.log r - Real.log s| = Real.log s - Real.log r := (by rw [abs_of_nonpos (by linarith : Real.log r - Real.log s ≤ 0)]; ring); have habs2 : |r - s| = s - r := (by rw [abs_of_nonpos (by linarith : r - s ≤ 0)]; ring); rw [habs, habs2]; exact hle
    · have hle := hlogdiff_le hspos hrpos hs1 hrs; have hlogle : Real.log s ≤ Real.log r := Real.log_le_log hspos hrs; have habs : |Real.log r - Real.log s| = Real.log r - Real.log s := (by rw [abs_of_nonneg (by linarith : 0 ≤ Real.log r - Real.log s)]); have habs2 : |r - s| = r - s := (by rw [abs_of_nonneg (by linarith : 0 ≤ r - s)]); rw [habs, habs2]; exact hle
  have hdecomp : Real.sqrt r / Real.log r - Real.sqrt s / Real.log s =
      (Real.sqrt r - Real.sqrt s) / Real.log r +
        Real.sqrt s * (Real.log s - Real.log r) / (Real.log r * Real.log s) := by
    field_simp [hrlog_pos.ne', hslog_pos.ne']; ring
  rw [hdecomp]
  have hterm1 : |(Real.sqrt r - Real.sqrt s) / Real.log r| ≤ 9 * |r - s| := by
    rw [abs_div, abs_of_pos hrlog_pos, div_le_iff₀ hrlog_pos]; have hlog9 : (1 : ℝ) ≤ 9 * Real.log r := by linarith [hrlog_lo]
    have hmul : |r - s| ≤ (9 * |r - s|) * Real.log r := by
      have h := mul_le_mul_of_nonneg_left hlog9 (abs_nonneg (r - s))
      calc |r - s| = |r - s| * 1 := by ring
        _ ≤ |r - s| * (9 * Real.log r) := h
        _ = (9 * |r - s|) * Real.log r := by ring
    linarith [hsqrtdiff, hmul]
  have hterm2 : |Real.sqrt s * (Real.log s - Real.log r) / (Real.log r * Real.log s)|
      ≤ 648 * |r - s| := by
    have hdenpos : 0 < Real.log r * Real.log s := mul_pos hrlog_pos hslog_pos
    have hnum : |Real.sqrt s * (Real.log s - Real.log r)| ≤ 4 * (2 * |r - s|) := by
      rw [abs_mul, show |Real.sqrt s| = Real.sqrt s from abs_of_nonneg (Real.sqrt_nonneg s),
        abs_sub_comm]
      have hs0 : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s; have hd0 : 0 ≤ |r - s| := abs_nonneg _; have hlog' : |Real.log r - Real.log s| ≤ 2 * |r - s| := hlogdiff; nlinarith [hlog', hsqrt_le4_s, hs0, hd0]
    have hdenlo : (1 / 81 : ℝ) ≤ Real.log r * Real.log s := by nlinarith [hrlog_lo, hslog_lo, hrlog_pos, hslog_pos]
    calc |Real.sqrt s * (Real.log s - Real.log r) / (Real.log r * Real.log s)|
        = |Real.sqrt s * (Real.log s - Real.log r)| / (Real.log r * Real.log s) := by rw [abs_div, abs_of_pos hdenpos]
      _ ≤ 648 * |r - s| := by
          have h8 : 4 * (2 * |r - s|) = 8 * |r - s| := (by ring); rw [h8] at hnum; have h := mul_le_mul_of_nonneg_left hdenlo (by positivity : 0 ≤ 648 * |r - s|); have h2 : (648 * |r - s|) * (1 / 81 : ℝ) = 8 * |r - s| := by ring
          have hmain : |Real.sqrt s * (Real.log s - Real.log r)| ≤
              (648 * |r - s|) * (Real.log r * Real.log s) := by linarith [hnum, h, h2]
          exact (div_le_iff₀ hdenpos).mpr hmain
  calc |(Real.sqrt r - Real.sqrt s) / Real.log r +
        Real.sqrt s * (Real.log s - Real.log r) / (Real.log r * Real.log s)|
      ≤ |(Real.sqrt r - Real.sqrt s) / Real.log r| +
          |Real.sqrt s * (Real.log s - Real.log r) / (Real.log r * Real.log s)| := abs_add_le _ _
    _ ≤ 9 * |r - s| + 648 * |r - s| := add_le_add hterm1 hterm2
    _ ≤ 1000 * |r - s| := by have := abs_nonneg (r - s); nlinarith
private theorem phase_kernel_partial_sum_b1u23 {A B : ℕ} {T y : ℝ} (hA : 2 ≤ A) (hAB : A ≤ B) (hB : B ≤ 8 * A) (hT : 0 < T) (hTA : T ≤ (A : ℝ)) (hlo : (9 / 8 : ℝ) ≤ y / (B : ℝ)) (hhi : y / (A : ℝ) ≤ 16) : ∀ i : ℕ, A ≤ i → i ≤ B → |∑ m ∈ Finset.Ioc A i, Real.sqrt (y / (m : ℝ)) * (Real.sin (T * Real.log (y / (m : ℝ))) / Real.log (y / (m : ℝ)))| ≤ 1000000000 * (A : ℝ) / T := by
  intro i hiA hiB; have hApos : (0 : ℝ) < (A : ℝ) := (by exact_mod_cast (by omega : 0 < A)); have hAB' : (A : ℝ) ≤ (B : ℝ) := (by exact_mod_cast hAB); have hBpos : (0 : ℝ) < (B : ℝ) := (by linarith); have hypos : 0 < y := by have h1 : (9 / 8 : ℝ) * (B : ℝ) ≤ y := (le_div_iff₀ hBpos).mp hlo; have h2 : (0 : ℝ) < (9 / 8 : ℝ) * (B : ℝ) := (by positivity); linarith
  have hrange : ∀ m : ℕ, A ≤ m → m ≤ B →
      (9 / 8 : ℝ) ≤ y / (m : ℝ) ∧ y / (m : ℝ) ≤ 16 := by
    intro m hmA hmB; have hmpos : (0 : ℝ) < (m : ℝ) := (by have : (2 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast (le_trans hA hmA)); linarith); have hmB' : (m : ℝ) ≤ (B : ℝ) := (by exact_mod_cast hmB); have hmA' : (A : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmA
    have h1 : y / (B : ℝ) ≤ y / (m : ℝ) :=
      div_le_div_of_nonneg_left hypos.le hmpos hmB'
    have h2 : y / (m : ℝ) ≤ y / (A : ℝ) :=
      div_le_div_of_nonneg_left hypos.le hApos hmA'
    exact ⟨hlo.trans h1, h2.trans hhi⟩
  let amp : ℕ → ℝ := fun m => Real.sqrt (y / (m : ℝ)) / Real.log (y / (m : ℝ))
  have hrewrite :
      ∑ m ∈ Finset.Ioc A i, Real.sqrt (y / (m : ℝ)) *
          (Real.sin (T * Real.log (y / (m : ℝ))) / Real.log (y / (m : ℝ))) =
      ∑ m ∈ Finset.Ioc A i, amp m * Real.sin (T * Real.log (y / (m : ℝ))) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmA : A < m := (Finset.mem_Ioc.mp hm).1; have hmB : m ≤ B := le_trans (Finset.mem_Ioc.mp hm).2 hiB; have hr := hrange m (by omega) hmB; have hlr := log_amp_bounds_b1u23 hr.1 hr.2; have hlogpos : 0 < Real.log (y / (m : ℝ)) := (by linarith [hlr.1]); dsimp [amp]; field_simp [hlogpos.ne']; try ring
  rw [hrewrite]
  have hR : ∀ j : ℕ, A ≤ j → j ≤ i →
      |∑ n ∈ Finset.Ioc A j, Real.sin (T * Real.log (y / (n : ℝ)))| ≤
        20000 * (A : ℝ) / T := by
    intro j hjA hji; exact phase_sin_partial_sum_b1u23 (A := A) (B := B) (T := T) (y := y)
      hA hAB hB hT hTA hlo hhi j hjA (le_trans hji hiB)
  have habel := abel_Ioc_bound amp (fun m : ℕ => Real.sin (T * Real.log (y / (m : ℝ))))
    hiA hR
  have hfac : |amp i| + ∑ m ∈ Finset.Ico A i, |amp (m + 1) - amp m| ≤ 16036 := by
    have hnoni : |amp i| ≤ 36 := by have hr := hrange i hiA hiB; have hlr := log_amp_bounds_b1u23 hr.1 hr.2; have hlogpos : 0 < Real.log (y / (i : ℝ)) := (by linarith [hlr.1]); have hsqrt_nonneg : 0 ≤ Real.sqrt (y / (i : ℝ)) := Real.sqrt_nonneg _; have hsqrt_le : Real.sqrt (y / (i : ℝ)) ≤ 4 := (by have h : y / (i : ℝ) ≤ (4 : ℝ) ^ 2 := (by norm_num; linarith [hr.2]); have := Real.sqrt_le_sqrt h; simpa using this); dsimp [amp]; rw [abs_of_nonneg (div_nonneg hsqrt_nonneg hlogpos.le), div_le_iff₀ hlogpos]; nlinarith [hlr.1, hlogpos, hsqrt_le]
    have hvar : ∑ m ∈ Finset.Ico A i, |amp (m + 1) - amp m| ≤ 16000 := by
      have hterm : ∀ m ∈ Finset.Ico A i,
          |amp (m + 1) - amp m| ≤
            1000 * |y / ((m + 1 : ℕ) : ℝ) - y / (m : ℝ)| := by
        intro m hm; have hmA : A ≤ m := (Finset.mem_Ico.mp hm).1; have hmB : m + 1 ≤ B := (by have := (Finset.mem_Ico.mp hm).2; omega); have hr1 := hrange m hmA (by omega); have hr2 := hrange (m + 1) (by omega) hmB; exact amp_lipschitz_b1u23 hr2.1 hr2.2 hr1.1 hr1.2
      calc ∑ m ∈ Finset.Ico A i, |amp (m + 1) - amp m|
          ≤ ∑ m ∈ Finset.Ico A i,
              1000 * |y / ((m + 1 : ℕ) : ℝ) - y / (m : ℝ)| :=
            Finset.sum_le_sum hterm
        _ = 1000 * ∑ m ∈ Finset.Ico A i,
              |y / ((m + 1 : ℕ) : ℝ) - y / (m : ℝ)| := by
            rw [Finset.mul_sum]
        _ ≤ 1000 * (y / (A : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            have hterm2 : ∀ m ∈ Finset.Ico A i,
                |y / ((m + 1 : ℕ) : ℝ) - y / (m : ℝ)| =
                  y * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
              intro m hm; have hmA : A ≤ m := (Finset.mem_Ico.mp hm).1; have hmpos : (0 : ℝ) < (m : ℝ) := (by have : (2 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast (le_trans hA hmA)); linarith); have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := (by positivity); have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := (by push_cast; ring); rw [hcast]; have hle : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
              have hge : y / ((m : ℝ) + 1) ≤ y / (m : ℝ) :=
                div_le_div_of_nonneg_left hypos.le hmpos hle
              rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ y / (m : ℝ) - y / ((m : ℝ) + 1))]; field_simp [hmpos.ne', (show (m : ℝ) + 1 ≠ 0 by linarith)]; try ring
            calc ∑ m ∈ Finset.Ico A i,
                  |y / ((m + 1 : ℕ) : ℝ) - y / (m : ℝ)|
                = ∑ m ∈ Finset.Ico A i,
                    y * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) :=
                  Finset.sum_congr rfl hterm2
              _ = y * ∑ m ∈ Finset.Ico A i,
                    (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
                  rw [Finset.mul_sum]
              _ = y * (1 / (A : ℝ) - 1 / (i : ℝ)) := by rw [sum_inv_telescope_b1u23 A i hA hiA]
              _ ≤ y / (A : ℝ) := by
                  have hi0 : 0 ≤ y / (i : ℝ) :=
                    div_nonneg hypos.le (by positivity)
                  rw [mul_sub, mul_one_div, mul_one_div]; linarith
          _ ≤ 16000 := by nlinarith [hhi]
    linarith [hnoni, hvar]
  have hRnonneg : 0 ≤ 20000 * (A : ℝ) / T := (by positivity); refine habel.trans ?_
  calc (|amp i| + ∑ m ∈ Finset.Ico A i, |amp (m + 1) - amp m|) *
        (20000 * (A : ℝ) / T)
      ≤ 16036 * (20000 * (A : ℝ) / T) :=
        mul_le_mul_of_nonneg_right hfac hRnonneg
    _ = (16036 * 20000) * (A : ℝ) / T := by ring
    _ ≤ 1000000000 * (A : ℝ) / T := by apply div_le_div_of_nonneg_right ?_ hT.le; exact mul_le_mul_of_nonneg_right (by norm_num) hApos.le
private theorem intervalIntegral_cpow_half_add_I_b1u23 {r T : ℝ} (hr : 0 < r) (hlogpos : 0 < Real.log r) (hT : 0 < T) : ∫ t in (-T)..T, (r : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = ((Real.sqrt r * (2 * Real.sin (T * Real.log r) / Real.log r) : ℝ) : ℂ) := by
  have hlogne : (Real.log r : ℂ) ≠ 0 := by exact_mod_cast hlogpos.ne'
  have hcpow : ∀ t : ℝ,
      (r : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) =
        Complex.exp ((Real.log r / 2 : ℝ) : ℂ) *
          Complex.exp (((Real.log r : ℂ) * Complex.I) * (t : ℂ)) := by
    intro t; rw [route1129_523_cpow_pos_eq hr]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hcalc : ∀ t : ℝ,
      (r : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) =
        Complex.exp ((Real.log r / 2 : ℝ) : ℂ) *
          Complex.exp (((Real.log r : ℂ) * Complex.I) * (t : ℝ)) := by
    intro t; have := hcpow t; simpa using this
  have hswap :
      ∫ t in (-T)..T, (r : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) =
        Complex.exp ((Real.log r / 2 : ℝ) : ℂ) *
          ∫ t in (-T)..T,
            Complex.exp (((Real.log r : ℂ) * Complex.I) * (t : ℝ)) := by
    rw [show (fun t : ℝ => (r : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
        fun t => Complex.exp ((Real.log r / 2 : ℝ) : ℂ) *
          Complex.exp (((Real.log r : ℂ) * Complex.I) * (t : ℝ)) from funext hcalc]
    exact intervalIntegral.integral_const_mul _ _
  have hcne : ((Real.log r : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero hlogne Complex.I_ne_zero
  have hint := integral_exp_mul_complex (a := -T) (b := T)
    (c := ((Real.log r : ℂ) * Complex.I)) hcne
  rw [hswap, hint]
  have hexp1 : Complex.exp (((Real.log r : ℂ) * Complex.I) * (T : ℝ)) =
      ((Real.cos (T * Real.log r) : ℝ) : ℂ) +
        ((Real.sin (T * Real.log r) : ℝ) : ℂ) * Complex.I := by
    have h := Complex.exp_ofReal_mul_I (T * Real.log r)
    have harg : (((Real.log r : ℂ) * Complex.I) * (T : ℝ)) =
        ((T * Real.log r : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, h]
  have hexp2 : Complex.exp (((Real.log r : ℂ) * Complex.I) * ((-T : ℝ))) =
      ((Real.cos (T * Real.log r) : ℝ) : ℂ) -
        ((Real.sin (T * Real.log r) : ℝ) : ℂ) * Complex.I := by
    have h := Complex.exp_ofReal_mul_I (-(T * Real.log r))
    have harg : (((Real.log r : ℂ) * Complex.I) * ((-T : ℝ))) =
        ((-(T * Real.log r) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, h, Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [hexp1, hexp2]; have hsqrt : Complex.exp ((Real.log r / 2 : ℝ) : ℂ) = (Real.sqrt r : ℂ) := (by rw [← Complex.ofReal_exp]; congr 1; rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]; ring_nf); rw [hsqrt]
  have hquot : ((((Real.cos (T * Real.log r) : ℝ) : ℂ) +
        ((Real.sin (T * Real.log r) : ℝ) : ℂ) * Complex.I) -
      (((Real.cos (T * Real.log r) : ℝ) : ℂ) -
        ((Real.sin (T * Real.log r) : ℝ) : ℂ) * Complex.I)) /
        ((Real.log r : ℂ) * Complex.I) =
      ((2 * Real.sin (T * Real.log r) / Real.log r : ℝ) : ℂ) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hnum : ((((Real.cos (T * Real.log r) : ℝ) : ℂ) +
          ((Real.sin (T * Real.log r) : ℝ) : ℂ) * Complex.I) -
        (((Real.cos (T * Real.log r) : ℝ) : ℂ) -
          ((Real.sin (T * Real.log r) : ℝ) : ℂ) * Complex.I)) =
        2 * ((Real.sin (T * Real.log r) : ℝ) : ℂ) * Complex.I := by ring
    rw [hnum]; push_cast; field_simp [hlogne, hI]; try ring
  rw [hquot]; push_cast; ring
private theorem route1129H_eq_sum_b1u23 {ε : ℝ} (hε : 0 < ε) (v : ℝ) {D : ℝ → ℕ → ℝ} {x : ℝ} (hx : 1 ≤ x) (q : ℕ) {y : ℝ} (hy1 : 9 * x ^ (11 / 20 + ε) / 4 ≤ y) (hy2 : y ≤ 3 * x ^ (11 / 20 + ε)) : route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y = ((1 / Real.pi : ℝ) : ℂ) * ∑ m ∈ rightInterval ε x, (((upperNormCoeff ε (fun x m => v / D x m) x m) : ℂ) * ((1 : DirichletCharacter ℂ q) (m : ZMod q) : ℂ) * ((Real.sqrt (y / (m : ℝ)) : ℝ) : ℂ) * ((Real.sin (Real.exp (Real.log x ^ (1 / 3 : ℝ)) * Real.log (y / (m : ℝ))) / Real.log (y / (m : ℝ)) : ℝ) : ℂ)) := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx; have hexp0 : 0 < 11 / 20 + ε := (by linarith); have hYpos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxpos _; have hypos : 0 < y := (by have h1 : 0 < 9 * x ^ (11 / 20 + ε) / 4 := (by positivity); linarith); let T0 : ℝ := Real.exp (Real.log x ^ (1 / 3 : ℝ)); have hT0pos : 0 < T0 := Real.exp_pos _; have hbase : ∀ m ∈ rightInterval ε x, (0 : ℝ) < (m : ℝ) := (by intro m hm; have hmem := Finset.mem_Ioc.mp hm; have hY1 : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx hexp0.le; have hfl : 1 ≤ ⌊x ^ (11 / 20 + ε)⌋₊ := Nat.le_floor (by norm_num; linarith); have hm1 : 1 ≤ m := (by omega); exact_mod_cast hm1); have hratio : ∀ m ∈ rightInterval ε x, 1 < y / (m : ℝ) := (by intro m hm; have hmpos := hbase m hm; have hmem := Finset.mem_Ioc.mp hm; have hmle : (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := (by have h1 : ((m : ℕ) : ℝ) ≤ ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) := (by exact_mod_cast hmem.2); exact h1.trans (Nat.floor_le (by positivity))); rw [lt_div_iff₀ hmpos]; have h24 : 2 * x ^ (11 / 20 + ε) < 9 * x ^ (11 / 20 + ε) / 4 := (by have := hYpos; nlinarith); linarith); have hmne_of : ∀ m ∈ rightInterval ε x, (m : ℂ) ≠ 0 := (by intro m hm; exact_mod_cast (hbase m hm).ne'); have hyne : (y : ℂ) ≠ 0 := by exact_mod_cast hypos.ne'
  have hpt : ∀ m ∈ rightInterval ε x, ∀ t : ℝ,
      ((((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) *
          ((1 : DirichletCharacter ℂ q) (m : ZMod q) : ℂ) /
          ((m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
        ((y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) =
      (((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) *
          ((1 : DirichletCharacter ℂ q) (m : ZMod q) : ℂ)) *
        (((y / (m : ℝ) : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
    intro m hm t; have hmpos := hbase m hm; have hmne := hmne_of m hm; have hrmpos : 0 < y / (m : ℝ) := div_pos hypos hmpos
    have hmcne : (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h => hmne h.1
    have hlogdiv : (Real.log (y / (m : ℝ)) : ℂ) + (Real.log (m : ℝ) : ℂ) =
        (Real.log y : ℂ) := by
      have hR : Real.log (y / (m : ℝ)) = Real.log y - Real.log (m : ℝ) :=
        Real.log_div hypos.ne' hmpos.ne'
      have hcast : (Real.log (y / (m : ℝ)) : ℂ) =
          (Real.log y : ℂ) - (Real.log (m : ℝ) : ℂ) := by
        rw [hR]; push_cast; ring
      rw [hcast]; ring
    have hmcast : (m : ℂ) = ((m : ℝ) : ℂ) := by push_cast; ring
    have hyc : (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) =
        (((y / (m : ℝ) : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
          ((m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
      rw [hmcast, route1129_523_cpow_pos_eq hypos,
        route1129_523_cpow_pos_eq hrmpos,
        route1129_523_cpow_pos_eq hmpos, ← Complex.exp_add]
      congr 1; rw [← mul_add, hlogdiv]
    rw [hyc, div_eq_mul_inv]
    have hinv : ((m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))⁻¹ *
        ((m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) = 1 :=
      inv_mul_cancel₀ hmcne
    calc ((((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) *
          ((1 : DirichletCharacter ℂ q) (m : ZMod q) : ℂ)) *
          ((m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))⁻¹) *
          ((((y / (m : ℝ) : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
            ((m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))
        = ((((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) *
          ((1 : DirichletCharacter ℂ q) (m : ZMod q) : ℂ)) *
          (((y / (m : ℝ) : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
          (((m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))⁻¹ *
            ((m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) := by
            ring
      _ = (((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) *
          ((1 : DirichletCharacter ℂ q) (m : ZMod q) : ℂ)) *
          (((y / (m : ℝ) : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by rw [hinv, mul_one]
  have hcont : ∀ m ∈ rightInterval ε x,
      Continuous (fun t : ℝ =>
        (((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) *
          ((1 : DirichletCharacter ℂ q) (m : ZMod q) : ℂ) /
          ((m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
        ((y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) := by
    intro m hm; have hmne := hmne_of m hm
    have hscont : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I) :=
      route1129_523_half_line_continuous
    have hmc : Continuous (fun t : ℝ =>
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
      Continuous.const_cpow hscont (Or.inl hmne)
    have hyc : Continuous (fun t : ℝ =>
        (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
      Continuous.const_cpow hscont (Or.inl hyne)
    refine (continuous_const.div hmc (fun t => ?_)).mul hyc
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hmne h.1
  have hterm_int : ∀ m ∈ rightInterval ε x,
      ∫ t in (-T0)..T0,
        ((((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) *
          ((1 : DirichletCharacter ℂ q) (m : ZMod q) : ℂ) /
          ((m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
        ((y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) =
      (((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) *
          ((1 : DirichletCharacter ℂ q) (m : ZMod q) : ℂ)) *
        ((Real.sqrt (y / (m : ℝ)) *
            (2 * Real.sin (T0 * Real.log (y / (m : ℝ))) /
              Real.log (y / (m : ℝ))) : ℝ) : ℂ) := by
    intro m hm; have hmpos := hbase m hm; have hrmpos : 0 < y / (m : ℝ) := div_pos hypos hmpos; have hlogpos : 0 < Real.log (y / (m : ℝ)) := Real.log_pos (hratio m hm)
    have hcongr : (fun t : ℝ =>
        (((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) *
          ((1 : DirichletCharacter ℂ q) (m : ZMod q) : ℂ) /
          ((m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
        ((y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) =
        fun t : ℝ => (((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) *
          ((1 : DirichletCharacter ℂ q) (m : ZMod q) : ℂ)) *
          (((y / (m : ℝ) : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
      funext t; exact hpt m hm t
    rw [hcongr, intervalIntegral.integral_const_mul]; congr 1; exact intervalIntegral_cpow_half_add_I_b1u23 hrmpos hlogpos (by simpa [T0] using hT0pos)
  have hswap :
      ∫ t in (-T0)..T0,
          route1129G ε (upperNormCoeff ε (fun x m => v / D x m)) x q
              ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
            ((y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
        ∑ m ∈ rightInterval ε x,
          ∫ t in (-T0)..T0,
            ((((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) *
              ((1 : DirichletCharacter ℂ q) (m : ZMod q) : ℂ) /
              ((m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
            ((y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) := by
    have hfun : (fun t : ℝ =>
        route1129G ε (upperNormCoeff ε (fun x m => v / D x m)) x q
            ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) *
          ((y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) =
        fun t : ℝ => ∑ m ∈ rightInterval ε x,
          ((((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) *
            ((1 : DirichletCharacter ℂ q) (m : ZMod q) : ℂ) /
            ((m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
          ((y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) := by
      funext t; unfold route1129G; rw [Finset.sum_mul]
    rw [hfun]; exact intervalIntegral.integral_finsetSum
      (fun m hm => (hcont m hm).intervalIntegrable (-T0) T0)
  unfold route1129H; rw [hswap, Finset.mul_sum, Finset.mul_sum]
  have hfactor : ∀ m ∈ rightInterval ε x,
      (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
        (∫ t in (-T0)..T0,
          ((((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) *
            ((1 : DirichletCharacter ℂ q) (m : ZMod q) : ℂ) /
            ((m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
          ((y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))) =
      ((1 / Real.pi : ℝ) : ℂ) *
        ((((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) *
          ((1 : DirichletCharacter ℂ q) (m : ZMod q) : ℂ) *
          ((Real.sqrt (y / (m : ℝ)) : ℝ) : ℂ) *
          ((Real.sin (Real.exp (Real.log x ^ (1 / 3 : ℝ)) *
              Real.log (y / (m : ℝ))) / Real.log (y / (m : ℝ)) : ℝ) : ℂ))) := by
    intro m hm; rw [hterm_int m hm]; dsimp [T0]; have hlogpos : 0 < Real.log (y / (m : ℝ)) := Real.log_pos (hratio m hm); have hlogne : (Real.log (y / (m : ℝ)) : ℂ) ≠ 0 := (by exact_mod_cast hlogpos.ne'); have hpir : (Real.pi : ℂ) ≠ 0 := (by exact_mod_cast Real.pi_pos.ne'); push_cast; field_simp [hpir, hlogne]; try ring
  exact Finset.sum_congr rfl hfactor
private theorem exp_neg_cuberoot_le_rpow_neg_b1u23 {c B : ℝ} (hc : 0 < c) (hB : 0 < B) : ∃ X : ℝ, 1 ≤ X ∧ ∀ L : ℝ, X ≤ L → Real.exp (-c * L ^ (1 / 3 : ℝ)) ≤ L ^ (-B) := by
  have hO := (@isLittleO_log_rpow_rpow_atTop (1 / 3 : ℝ) (1 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 3)).bound
    (show (0 : ℝ) < c / B by positivity)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hO
  refine ⟨max X 1, le_max_right _ _, fun L hL => ?_⟩
  have hLX : X ≤ L := (le_max_left _ _).trans hL; have hL1 : (1 : ℝ) ≤ L := (le_max_right _ _).trans hL; have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1; have hb := hX L hLX
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one,
    abs_of_nonneg (Real.log_nonneg hL1), abs_of_nonneg (Real.rpow_nonneg hLpos.le _)] at hb
  have hkey : B * Real.log L ≤ c * L ^ (1 / 3 : ℝ) := by have hmul := mul_le_mul_of_nonneg_left hb hB.le; have hleft : B * ((c / B) * L ^ (1 / 3 : ℝ)) = c * L ^ (1 / 3 : ℝ) := (by field_simp); linarith
  have hexp : Real.exp (-c * L ^ (1 / 3 : ℝ)) ≤ Real.exp (-(B * Real.log L)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpow : Real.exp (-(B * Real.log L)) = L ^ (-B) := (by rw [Real.rpow_def_of_pos hLpos (-B)]; congr 1; ring); linarith [hexp, hpow]
private theorem T0_le_rpow_Y_fifth_b1u23 {ε x : ℝ} (hε0 : 0 < ε) (hx : Real.exp 1000 ≤ x) : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ (3 / 8 : ℝ) * (x ^ (11 / 20 + ε)) ^ (1 / 5 : ℝ) := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1000) hx; have hL1000 : (1000 : ℝ) ≤ Real.log x := (by have := Real.log_le_log (Real.exp_pos 1000) hx; rwa [Real.log_exp] at this); have hLpos : 0 < Real.log x := (by linarith); have hYpos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxpos _; have hexp0 : 0 < 11 / 20 + ε := (by linarith); have hlog38 : -(2 : ℝ) ≤ Real.log (3 / 8 : ℝ) := by have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (8 : ℝ) / 3 by norm_num); have h1 : Real.log ((8 : ℝ) / 3) = -Real.log (3 / 8 : ℝ) := (by rw [show (3 : ℝ) / 8 = ((8 : ℝ) / 3)⁻¹ by norm_num, Real.log_inv, neg_neg]); have h2 : ((8 : ℝ) / 3) - 1 = 5 / 3 := (by norm_num); rw [h2] at h; linarith
  have hu10 : (10 : ℝ) ≤ Real.log x ^ (1 / 3 : ℝ) := by
    have h1000r : (1000 : ℝ) ^ (1 / 3 : ℝ) = 10 := (by have h : (1000 : ℝ) = 10 ^ 3 := (by norm_num); rw [h, ← Real.rpow_natCast (10 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num); have := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1000) hL1000
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [h1000r] at this
  have hcube : (Real.log x ^ (1 / 3 : ℝ)) ^ 3 = Real.log x := (by rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num); have hu2 : (100 : ℝ) ≤ (Real.log x ^ (1 / 3 : ℝ)) ^ 2 := (by nlinarith); have hu0 : 0 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hLpos.le _; have hcuberoot_le : Real.log x ^ (1 / 3 : ℝ) ≤ Real.log x / 100 := by nlinarith [hcube, hu2, hu0, hLpos]
  have hlin : (11 / 100 : ℝ) * Real.log x ≤
      (1 / 5) * ((11 / 20 + ε) * Real.log x) := by nlinarith [hLpos, hε0]
  have harg : Real.log x ^ (1 / 3 : ℝ) ≤
      Real.log (3 / 8 : ℝ) + (1 / 5) * ((11 / 20 + ε) * Real.log x) := by
    nlinarith [hcuberoot_le, hlog38, hlin, hL1000]
  have hYpow : (x ^ (11 / 20 + ε)) ^ (1 / 5 : ℝ) =
      Real.exp ((1 / 5 : ℝ) * ((11 / 20 + ε) * Real.log x)) := by
    rw [Real.rpow_def_of_pos hYpos, Real.log_rpow hxpos]; congr 1; ring
  have hrhs : (3 / 8 : ℝ) * (x ^ (11 / 20 + ε)) ^ (1 / 5 : ℝ) =
      Real.exp (Real.log (3 / 8 : ℝ) + (1 / 5) * ((11 / 20 + ε) * Real.log x)) := by
    rw [hYpow, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 8)]
  rw [hrhs]; exact Real.exp_le_exp.mpr harg
private theorem kernel_abs_le_b1u23 {T y : ℝ} {m : ℕ} (hm : 0 < (m : ℝ)) (h1 : (9 / 8 : ℝ) ≤ y / (m : ℝ)) (h2 : y / (m : ℝ) ≤ 16) : |Real.sqrt (y / (m : ℝ)) * (Real.sin (T * Real.log (y / (m : ℝ))) / Real.log (y / (m : ℝ)))| ≤ 36 := by
  have hlog := log_amp_bounds_b1u23 h1 h2; have hlogpos : 0 < Real.log (y / (m : ℝ)) := (by linarith [hlog.1]); have hsqrt0 : 0 ≤ Real.sqrt (y / (m : ℝ)) := Real.sqrt_nonneg _; have hsqrtle : Real.sqrt (y / (m : ℝ)) ≤ 4 := (by have h : y / (m : ℝ) ≤ (4 : ℝ) ^ 2 := (by norm_num; linarith); have := Real.sqrt_le_sqrt h; simpa using this); have hsin : |Real.sin (T * Real.log (y / (m : ℝ)))| ≤ 1 := Real.abs_sin_le_one _; have hdiv : |Real.sin (T * Real.log (y / (m : ℝ))) / Real.log (y / (m : ℝ))| ≤ 9 := (by rw [abs_div, abs_of_pos hlogpos, div_le_iff₀ hlogpos]; have hlog9 : (1 : ℝ) ≤ 9 * Real.log (y / (m : ℝ)) := (by linarith [hlog.1]); linarith [hsin, hlog9]); rw [abs_mul, abs_of_nonneg hsqrt0]
  calc Real.sqrt (y / (m : ℝ)) *
        |Real.sin (T * Real.log (y / (m : ℝ))) / Real.log (y / (m : ℝ))|
      ≤ 4 * 9 := mul_le_mul hsqrtle hdiv (abs_nonneg _) (by norm_num)
    _ ≤ 36 := by norm_num
private theorem log_diff_abs_le_b1u23 {r s : ℝ} (hr1 : (9 / 8 : ℝ) ≤ r) (hr2 : r ≤ 16) (hs1 : (9 / 8 : ℝ) ≤ s) (hs2 : s ≤ 16) : |Real.log r - Real.log s| ≤ 2 * |r - s| := by
  have hrpos : 0 < r := (by linarith); have hspos : 0 < s := by linarith
  have hstep : ∀ {a b : ℝ}, (0 : ℝ) < a → (0 : ℝ) < b →
      (9 / 8 : ℝ) ≤ a → a ≤ b → Real.log b - Real.log a ≤ 2 * (b - a) := by
    intro a b ha hb ha9 hab; have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha); have h2 : Real.log (b / a) = Real.log b - Real.log a := Real.log_div hb.ne' ha.ne'; have h3 : b / a - 1 = (b - a) / a := (by field_simp); have h4 : (b - a) / a ≤ 2 * (b - a) := (by have hnn : 0 ≤ b - a := (by linarith); rw [div_le_iff₀ ha]; nlinarith); linarith
  rcases le_total r s with hrs | hrs
  · have hle := hstep hrpos hspos hr1 hrs; have hlogle : Real.log r ≤ Real.log s := Real.log_le_log hrpos hrs; have habs : |Real.log r - Real.log s| = Real.log s - Real.log r := (by rw [abs_of_nonpos (by linarith : Real.log r - Real.log s ≤ 0)]; ring); have habs2 : |r - s| = s - r := (by rw [abs_of_nonpos (by linarith : r - s ≤ 0)]; ring); rw [habs, habs2]; exact hle
  · have hle := hstep hspos hrpos hs1 hrs; have hlogle : Real.log s ≤ Real.log r := Real.log_le_log hspos hrs; have habs : |Real.log r - Real.log s| = Real.log r - Real.log s := (by rw [abs_of_nonneg (by linarith : 0 ≤ Real.log r - Real.log s)]); have habs2 : |r - s| = r - s := (by rw [abs_of_nonneg (by linarith : 0 ≤ r - s)]); rw [habs, habs2]; exact hle
private theorem kernel_step_le_b1u23 {T y : ℝ} (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m) (h1 : (9 / 8 : ℝ) ≤ y / (m : ℝ)) (h2 : y / (m : ℝ) ≤ 16) (h1' : (9 / 8 : ℝ) ≤ y / ((m + 1 : ℕ) : ℝ)) (h2' : y / ((m + 1 : ℕ) : ℝ) ≤ 16) : |Real.sqrt (y / ((m + 1 : ℕ) : ℝ)) * (Real.sin (T * Real.log (y / ((m + 1 : ℕ) : ℝ))) / Real.log (y / ((m + 1 : ℕ) : ℝ))) - Real.sqrt (y / (m : ℝ)) * (Real.sin (T * Real.log (y / (m : ℝ))) / Real.log (y / (m : ℝ)))| ≤ 16000 * (1 + T) / (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := (by exact_mod_cast (by omega : 0 < m)); have hmp1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := (by positivity); set r : ℝ := y / (m : ℝ) with hr; set s : ℝ := y / ((m + 1 : ℕ) : ℝ) with hs; have hrpos : 0 < r := (by linarith); have hspos : 0 < s := (by linarith); have hlogr : 0 < Real.log r := (by have := log_amp_bounds_b1u23 h1 h2; linarith [this.1]); have hlogs : 0 < Real.log s := (by have := log_amp_bounds_b1u23 h1' h2'; linarith [this.1]); have hamp_abs : |Real.sqrt r / Real.log r| ≤ 36 := (by have hrb := log_amp_bounds_b1u23 h1 h2; have hlogr9 : (1 / 9 : ℝ) ≤ Real.log r := hrb.1; have hsqrt0 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r; have hsqrtle : Real.sqrt r ≤ 4 := (by have h : r ≤ (4 : ℝ) ^ 2 := (by norm_num; linarith); have := Real.sqrt_le_sqrt h; simpa using this); rw [abs_div, abs_of_nonneg hsqrt0, abs_of_pos hlogr, div_le_iff₀ hlogr]; linarith [hsqrtle, hlogr9]); have hlip := amp_lipschitz_b1u23 h1 h2 h1' h2'; have hsin := Real.abs_sin_sub_sin_le (T * Real.log s) (T * Real.log r); have hlogdiff := log_diff_abs_le_b1u23 h1 h2 h1' h2'; have hlogdiff' : |Real.log s - Real.log r| ≤ 2 * |s - r| := by rw [abs_sub_comm (Real.log s) (Real.log r), abs_sub_comm s r]; exact hlogdiff
  have hdecomp :
      Real.sqrt s * (Real.sin (T * Real.log s) / Real.log s) -
        Real.sqrt r * (Real.sin (T * Real.log r) / Real.log r) =
      (Real.sqrt s / Real.log s - Real.sqrt r / Real.log r) * Real.sin (T * Real.log s) +
        (Real.sqrt r / Real.log r) * (Real.sin (T * Real.log s) - Real.sin (T * Real.log r)) := by
    field_simp [hlogr.ne', hlogs.ne']; ring
  rw [hdecomp]
  have hterm1 : |(Real.sqrt s / Real.log s - Real.sqrt r / Real.log r) *
      Real.sin (T * Real.log s)| ≤ 1000 * |s - r| := by
    rw [abs_mul, abs_sub_comm (Real.sqrt s / Real.log s) (Real.sqrt r / Real.log r)]; have hs1 : |Real.sin (T * Real.log s)| ≤ 1 := Real.abs_sin_le_one _; have hmul := mul_le_mul hlip hs1 (abs_nonneg _)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1000) (abs_nonneg (r - s)))
    rw [mul_one, show (1000 : ℝ) * |r - s| = 1000 * |s - r| by rw [abs_sub_comm]] at hmul; exact hmul
  have hterm2 : |(Real.sqrt r / Real.log r) *
      (Real.sin (T * Real.log s) - Real.sin (T * Real.log r))| ≤
      36 * (2 * T * |s - r|) := by
    rw [abs_mul]
    have h1'' : |Real.sin (T * Real.log s) - Real.sin (T * Real.log r)| ≤
        2 * T * |s - r| := by
      have harg : |T * Real.log s - T * Real.log r| = T * |Real.log s - Real.log r| := by
        rw [show T * Real.log s - T * Real.log r = T * (Real.log s - Real.log r) by ring,
          abs_mul, abs_of_pos hT]
      calc |Real.sin (T * Real.log s) - Real.sin (T * Real.log r)|
          ≤ |T * Real.log s - T * Real.log r| := hsin
        _ = T * |Real.log s - Real.log r| := harg
        _ ≤ T * (2 * |s - r|) := mul_le_mul_of_nonneg_left hlogdiff' hT.le
        _ = 2 * T * |s - r| := by ring
    exact mul_le_mul hamp_abs h1'' (abs_nonneg _) (by positivity)
  have hsr : |s - r| ≤ 16 / (m : ℝ) := by have hsr_eq : s - r = -y / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := (by dsimp [r, s]; rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]; field_simp [hmpos.ne', (show (m : ℝ) + 1 ≠ 0 by linarith)]; ring); rw [hsr_eq, abs_div, abs_neg, abs_of_pos (by positivity : 0 < (m : ℝ) * ((m + 1 : ℕ) : ℝ))]; have hy_le : y ≤ 16 * (m : ℝ) := (by have h2y : y / (m : ℝ) ≤ 16 := (by rw [← hr]; exact h2); exact (div_le_iff₀ hmpos).mp h2y); rw [div_le_iff₀ (mul_pos hmpos hmp1pos)]; have htarget : (16 / (m : ℝ)) * ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) = 16 * ((m + 1 : ℕ) : ℝ) := (by field_simp [hmpos.ne']); rw [htarget]; have hy_eq : y = r * (m : ℝ) := (by rw [hr]; field_simp [hmpos.ne']); have hypos : 0 < y := (by rw [hy_eq]; positivity); have hm1le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := (by push_cast; linarith); rw [abs_of_pos hypos]; nlinarith [hy_le, hm1le]
  have htot : |(Real.sqrt s / Real.log s - Real.sqrt r / Real.log r) * Real.sin (T * Real.log s) +
      (Real.sqrt r / Real.log r) * (Real.sin (T * Real.log s) - Real.sin (T * Real.log r))|
      ≤ (1000 + 72 * T) * |s - r| := by
    refine (abs_add_le _ _).trans ?_; have h2' : 36 * (2 * T * |s - r|) = 72 * T * |s - r| := (by ring); rw [h2'] at hterm2; nlinarith [hterm1, hterm2]
  have hcoef : (1000 + 72 * T) ≤ 1000 * (1 + T) := by nlinarith [hT]
  calc _ ≤ (1000 + 72 * T) * |s - r| := htot
    _ ≤ (1000 + 72 * T) * (16 / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hsr (by positivity)
    _ ≤ (1000 * (1 + T)) * (16 / (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = 16000 * (1 + T) / (m : ℝ) := by ring
private theorem twoY_twentieth_le_rpow_b1u23 {Y b : ℝ} (hY : 2 ≤ Y) (hb : (1 / 9 : ℝ) ≤ b) : (2 * Y) ^ (1 / 20 : ℝ) ≤ Y ^ b := by
  have hYpos : 0 < Y := (by linarith); have hY1 : 1 ≤ Y := (by linarith); rw [Real.mul_rpow (by norm_num) hYpos.le]
  have h2 : (2 : ℝ) ^ (1 / 20 : ℝ) ≤ Y ^ (11 / 180 : ℝ) := by
    have h1 : (2 : ℝ) ^ (1 / 20 : ℝ) ≤ (2 : ℝ) ^ (11 / 180 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2' : (2 : ℝ) ^ (11 / 180 : ℝ) ≤ Y ^ (11 / 180 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hY (by norm_num)
    linarith
  have hprod : (2 : ℝ) ^ (1 / 20 : ℝ) * Y ^ (1 / 20 : ℝ) ≤
      Y ^ (11 / 180 : ℝ) * Y ^ (1 / 20 : ℝ) :=
    mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hYpos.le _)
  refine hprod.trans ?_; rw [← Real.rpow_add hYpos]; have hsum : (11 / 180 : ℝ) + 1 / 20 = 1 / 9 := (by norm_num); rw [hsum]; exact Real.rpow_le_rpow_of_exponent_le hY1 hb
private theorem upperRough_eq_roughIndicator_b1u23 (n : ℕ) (hn : 1 ≤ n) (w : ℝ) : upperRough n w = Task308.roughIndicator n ⌈w⌉₊ := by
  unfold upperRough Task308.roughIndicator; by_cases h : n = 1
  · subst h; simp
  · have hn0 : n ≠ 0 := by omega
    have key : (∀ p ∈ n.primeFactors, w ≤ (p : ℝ)) ↔ ⌈w⌉₊ ≤ n.minFac := by
      constructor
      · intro h'
        have hmf : n.minFac ∈ n.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h, Nat.minFac_dvd n, hn0⟩
        exact Nat.ceil_le.mpr (h' _ hmf)
      · intro h' p hp; have hp' := Nat.mem_primeFactors.mp hp; have hle : n.minFac ≤ p := Nat.minFac_le_of_dvd hp'.1.two_le hp'.2.1; exact (Nat.ceil_le.mp h').trans (by exact_mod_cast hle)
    by_cases h2 : ⌈w⌉₊ ≤ n.minFac
    · rw [if_pos (key.mpr h2), if_pos (Or.inr h2)]
    · rw [if_neg (fun hh => h2 (key.mp hh)), if_neg (fun hh => hh.elim h h2)]
private theorem raw_eq_rough_add_deleted_b1u23 {ε Y : ℝ} (hY : 1 ≤ Y) (m : ℕ) : upperRawWeight ε Y m = upperRough m (Y ^ upperC4 ε) + (upperK ε Y m - upperKept ε Y m) := by have h := upper_rough_four_term ε hY m; unfold upperRawWeight; linarith
private theorem sieveQ_lt_rough_level_b1u23 {ε x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hx : 1 < x) : (sieveQ ε x : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε := by
  have hxpos : 0 < x := (by linarith); have hYpos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxpos _; have hx1 : 1 ≤ x := (by linarith); have hY1 : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx1 (by linarith)
  have hY1' : 1 < x ^ (11 / 20 + ε) := by
    have h := Real.rpow_lt_rpow (show (0 : ℝ) ≤ 1 by norm_num) hx
      (show (0 : ℝ) < 11 / 20 + ε by linarith)
    simpa using h
  have hQle : (sieveQ ε x : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ) := by
    unfold sieveQ; have hnonneg : 0 ≤ ((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^
        (1 / 2 : ℝ) :=
      Real.rpow_nonneg (Real.rpow_nonneg hYpos.le _) _
    refine le_trans (Nat.floor_le (by positivity)) ?_; refine le_trans (half_le_self hnonneg) ?_; rw [← Real.rpow_mul hYpos.le]; have hexp : (2 : ℝ) * (1 / 16 - 1 / 10 ^ 5) * (1 / 2) ≤ 1 / 16 := (by norm_num); exact Real.rpow_le_rpow_of_exponent_le hY1 hexp
  have hstrict : (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ) <
      (x ^ (11 / 20 + ε)) ^ (1 / 9 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hY1' (by norm_num : (1 / 16 : ℝ) < 1 / 9)
  have hle : (x ^ (11 / 20 + ε)) ^ (1 / 9 : ℝ) ≤
      (x ^ (11 / 20 + ε)) ^ upperC1 ε :=
    Real.rpow_le_rpow_of_exponent_le hY1 (upperC1_ge hε8)
  linarith
private theorem Hb_eventual_b1u23 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (Cd : ℝ) (hCd : 0 < Cd) : ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → let Y := x ^ (11 / 20 + ε); let T0 := Real.exp (Real.log x ^ (1 / 3 : ℝ)); let N := ⌊Y⌋₊; let M := ⌊2 * Y⌋₊; let Z := ⌈Y ^ upperC4 ε⌉₊; 4 ≤ Y ∧ Cd ≤ 2 * Y ∧ (2 * Y) ^ (1 / 20 : ℝ) ≤ (Z : ℝ) ∧ (sieveQ ε x : ℝ) < Y ^ upperC1 ε ∧ T0 ≤ (3 / 8 : ℝ) * Y ^ (1 / 5 : ℝ) ∧ (3 / 4 : ℝ) * Y ≤ (N : ℝ) ∧ (N : ℝ) ≤ Y ∧ (M : ℝ) ≤ 2 * Y ∧ (N : ℝ) ≤ (M : ℝ) ∧ (M : ℝ) ≤ 8 * (N : ℝ) ∧ 0 < (Z : ℝ) ∧ Real.log x / 8 ≤ Real.log (Z : ℝ) := by
  refine ⟨max (Real.exp 1000) (max (Cd ^ 2 + 4) (max 16 1)), ?_, fun x hx => ?_⟩
  ·
    have h1 : (1 : ℝ) ≤ Real.exp 1000 := by have := Real.add_one_le_exp (1000 : ℝ); linarith
    have h1' : (1 : ℝ) ≤ max (Real.exp 1000) (max (Cd ^ 2 + 4) (max 16 1)) :=
      le_trans h1 (le_max_left _ _)
    exact h1'
  intro hX
  have hxexp : Real.exp 1000 ≤ x :=
    le_trans (le_max_left _ _) hx
  have hxCd : Cd ^ 2 + 4 ≤ x := (by have h1 : Cd ^ 2 + 4 ≤ max (Cd ^ 2 + 4) (max 16 1) := le_max_left _ _; exact le_trans h1 (le_trans (le_max_right _ _) hx)); have hx16 : (16 : ℝ) ≤ x := (by have h1 : (16 : ℝ) ≤ max 16 1 := le_max_left _ _; have h2 : max 16 1 ≤ max (Cd ^ 2 + 4) (max 16 1) := le_max_right _ _; exact le_trans (le_trans h1 h2) (le_trans (le_max_right _ _) hx)); have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1000) hxexp; have hx1 : 1 ≤ x := (by linarith); have hL1000 : (1000 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxexp; have hLpos : 0 < Real.log x := (by linarith); have hexp0 : 0 < 11 / 20 + ε := (by linarith); dsimp only; set Y := x ^ (11 / 20 + ε) with hY; have hYpos : 0 < Y := Real.rpow_pos_of_pos hxpos _; have hY2 : 2 ≤ Y := (by have hlogY : Real.log Y = (11 / 20 + ε) * Real.log x := (by rw [hY, Real.log_rpow hxpos]); have hlogY550 : (550 : ℝ) ≤ Real.log Y := (by nlinarith); have hexp550 : (2 : ℝ) ≤ Real.exp 550 := (by have := Real.add_one_le_exp (550 : ℝ); linarith); have hYeq : Y = Real.exp (Real.log Y) := (Real.exp_log hYpos).symm; rw [hYeq]; exact le_trans hexp550 (Real.exp_le_exp.mpr hlogY550)); have hY4 : 4 ≤ Y := (by have hlogY : Real.log Y = (11 / 20 + ε) * Real.log x := (by rw [hY, Real.log_rpow hxpos]); have hlogY550 : (550 : ℝ) ≤ Real.log Y := (by nlinarith); have hexp550 : (4 : ℝ) ≤ Real.exp 550 := (by have := Real.add_one_le_exp (550 : ℝ); linarith); have hYeq : Y = Real.exp (Real.log Y) := (Real.exp_log hYpos).symm; rw [hYeq]; exact le_trans hexp550 (Real.exp_le_exp.mpr hlogY550)); have hCd2Y : Cd ≤ 2 * Y := (by have hCdle : Cd ≤ Real.sqrt x := (by have : Cd ^ 2 ≤ x := (by linarith); have h0 : 0 ≤ Cd := hCd.le; have h1 := (Real.le_sqrt h0 hxpos.le).mpr this; simpa using h1); have hsqrtY : Real.sqrt x ≤ Y := (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)); linarith); have hc1ge : (1 / 9 : ℝ) ≤ upperC1 ε := upperC1_ge hε8
  have hc4lo : (26562249 / 10 ^ 8 : ℝ) ≤ upperC4 ε :=
    (upper_grid_parameters hε.le hε8).2.2.2.2.1
  have hc4hi : upperC4 ε ≤ 106252 / 400000 :=
    le_of_lt (upper_grid_parameters hε.le hε8).2.1
  have hc4quarter : (1 / 4 : ℝ) ≤ upperC4 ε := by have h : (26562249 / 10 ^ 8 : ℝ) ≥ 1 / 4 := (by norm_num); linarith
  have hZge : (2 * Y) ^ (1 / 20 : ℝ) ≤ (⌈Y ^ upperC4 ε⌉₊ : ℝ) := by
    have h1 : (2 * Y) ^ (1 / 20 : ℝ) ≤ Y ^ upperC4 ε :=
      twoY_twentieth_le_rpow_b1u23 hY2
        (le_trans (by norm_num : (1 / 9 : ℝ) ≤ 1 / 4) hc4quarter)
    exact le_trans h1 (Nat.le_ceil _)
  have hZpos : 0 < (⌈Y ^ upperC4 ε⌉₊ : ℝ) := by have h1 : (0 : ℝ) < Y ^ upperC4 ε := Real.rpow_pos_of_pos hYpos _; have h2 : Y ^ upperC4 ε ≤ (⌈Y ^ upperC4 ε⌉₊ : ℝ) := Nat.le_ceil _; linarith
  have hx1' : (1 : ℝ) < x :=
    lt_of_lt_of_le (by have := Real.add_one_le_exp (1000 : ℝ); linarith) hxexp
  have hQlt := sieveQ_lt_rough_level_b1u23 hε hε8 hx1'; have hT0le := T0_le_rpow_Y_fifth_b1u23 (ε := ε) (x := x) hε hxexp; have hYle : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y; have hNleY : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hYpos.le; have hNge : (3 / 4 : ℝ) * Y ≤ (⌊Y⌋₊ : ℝ) := (by have h1 : Y - 1 < (⌊Y⌋₊ : ℝ) := (by linarith [Nat.lt_floor_add_one Y]); nlinarith); have hMle : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity); have hNM : (⌊Y⌋₊ : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) := (by exact_mod_cast Nat.floor_le_floor (by linarith : Y ≤ 2 * Y)); have hM8N : (⌊2 * Y⌋₊ : ℝ) ≤ 8 * (⌊Y⌋₊ : ℝ) := by nlinarith
  have hZlog_ge : Real.log x / 8 ≤ Real.log (⌈Y ^ upperC4 ε⌉₊ : ℝ) := by
    have h1 : Y ^ upperC4 ε ≤ (⌈Y ^ upperC4 ε⌉₊ : ℝ) := Nat.le_ceil _
    have hlog1 : Real.log (Y ^ upperC4 ε) ≤ Real.log (⌈Y ^ upperC4 ε⌉₊ : ℝ) :=
      Real.log_le_log (Real.rpow_pos_of_pos hYpos _) h1
    have hlogY : Real.log (Y ^ upperC4 ε) = upperC4 ε * Real.log Y := (by rw [hY, Real.log_rpow (Real.rpow_pos_of_pos hxpos _), Real.log_rpow hxpos]; try ring); have hlogY2 : Real.log Y = (11 / 20 + ε) * Real.log x := (by rw [hY, Real.log_rpow hxpos]); have hc4pos : 0 < upperC4 ε := by linarith
    have hge : (1 / 4 : ℝ) * Real.log Y ≤ upperC4 ε * Real.log Y :=
      mul_le_mul_of_nonneg_right hc4quarter (by rw [hlogY2]; positivity)
    have hlogYhalf : Real.log x / 2 ≤ Real.log Y := (by rw [hlogY2]; nlinarith); linarith
  refine ⟨hY4, hCd2Y, hZge, hQlt, hT0le, hNge, hNleY, hMle, hNM, hM8N, hZpos, hZlog_ge⟩
private theorem raw_coprime_b1u23 {ε Y : ℝ} (hε : 0 < ε) (hY : 2 ≤ Y) {m q : ℕ} (hm : m ≠ 0) (hq : 1 ≤ q) (hqY : (q : ℝ) < Y ^ upperC1 ε) (hraw : upperRawWeight ε Y m ≠ 0) : m.Coprime q := by
  apply Nat.coprime_of_dvd; intro p hp hpm hpq
  have hpY : (p : ℝ) < Y ^ upperC1 ε :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hq hpq)).trans_lt hqY
  have hc : Y ^ upperC1 ε ≤ Y ^ upperC4 ε := by apply Real.rpow_le_rpow_of_exponent_le (by linarith); unfold upperC1 upperC4; norm_num
  have hb : upperRough m (Y ^ upperC4 ε) = 0 := by
    unfold upperRough; rw [ite_eq_right]
    exact fun h => (not_le.mpr (hpY.trans_le hc)) (h p (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm⟩))
  have hcut : ∀ n : ℕ, (n : ℝ) < Y ^ upperC4 ε → n ≤ ⌊Y⌋₊ := by
    intro n hn; apply Nat.le_floor
    have h : Y ^ upperC4 ε ≤ Y := by
      conv_rhs => rw [← Real.rpow_one Y]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold upperC4; linarith)
    exact hn.le.trans h
  have hdel : upperK ε Y m - upperKept ε Y m = 0 := by
    rw [upper_deleted_eq_rough_family ε Y hm hcut]
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs with hd <;> try rfl
    obtain ⟨_, hp₁, hp₂, hp₃, hlow, h₃₂, h₂₁, _, _⟩ := Finset.mem_filter.mp hi; have h₃₂' : (i.2.2 : ℝ) ≤ i.2.1 := (by exact_mod_cast h₃₂.le); have h₂₁' : (i.2.1 : ℝ) ≤ i.1 := (by exact_mod_cast h₂₁.le); have hp₃Y : (p : ℝ) < (i.2.2 : ℝ) := hpY.trans_le hlow; have hp₂Y : (p : ℝ) < (i.2.1 : ℝ) := hp₃Y.trans_le h₃₂'; have hp₁Y : (p : ℝ) < (i.1 : ℝ) := hp₂Y.trans_le h₂₁'; have hnd₁ : ¬ p ∣ i.1 := (by intro hdvd; have he := (Nat.prime_dvd_prime_iff_eq hp hp₁).mp hdvd; exact (ne_of_lt hp₁Y) (by exact_mod_cast he)); have hnd₂ : ¬ p ∣ i.2.1 := (by intro hdvd; have he := (Nat.prime_dvd_prime_iff_eq hp hp₂).mp hdvd; exact (ne_of_lt hp₂Y) (by exact_mod_cast he)); have hnd₃ : ¬ p ∣ i.2.2 := (by intro hdvd; have he := (Nat.prime_dvd_prime_iff_eq hp hp₃).mp hdvd; exact (ne_of_lt hp₃Y) (by exact_mod_cast he)); have hnd : ¬ p ∣ i.1 * i.2.1 * i.2.2 := (by simp [hp.dvd_mul, hnd₁, hnd₂, hnd₃]); set dd : ℕ := i.1 * i.2.1 * i.2.2; have hdp : 0 < dd := Nat.mul_pos (Nat.mul_pos hp₁.pos hp₂.pos) hp₃.pos; have hn : m / dd ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd) hdp).ne'; have hdp' : p ∣ m / dd := (by have hh : p ∣ dd * (m / dd) := (by rwa [Nat.mul_div_cancel' hd]); exact (hp.dvd_mul.mp hh).resolve_left hnd); have hp' : p ∈ (m / dd).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdp', hn⟩
    have he : upperRough (m / dd) (i.2.2 : ℝ) = 0 := by
      unfold upperRough; rw [ite_eq_right]
      exact fun h => (not_le.mpr hp₃Y) (h p hp')
    have hrw : upperRough (m / dd) (i.2.2 : ℝ) = Task308.roughIndicator (m / dd) i.2.2 := (by rw [upperRough_eq_roughIndicator_b1u23 (m / dd) (Nat.pos_of_ne_zero hn) (i.2.2 : ℝ)]; simp [Nat.ceil_natCast]); rw [← hrw]; exact he
  apply hraw; rw [raw_eq_rough_add_deleted_b1u23 (by linarith : (1 : ℝ) ≤ Y) m, hb, hdel, add_zero]
private theorem chi_one_of_raw_ne_zero_b1u23 {ε Y : ℝ} (hε : 0 < ε) (hY : 2 ≤ Y) {q m : ℕ} (hq1 : 1 ≤ q) (hqY : (q : ℝ) < Y ^ upperC1 ε) (hm : m ≠ 0) (hraw : upperRawWeight ε Y m ≠ 0) : (1 : DirichletCharacter ℂ q) (m : ZMod q) = 1 := by have hcp : m.Coprime q := raw_coprime_b1u23 hε hY hm hq1 hqY hraw; have hunit : IsUnit ((m : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr hcp; exact MulChar.one_apply hunit
private theorem factor_diff_b1u23 {v c d e S : ℝ} (hc : 0 < c) (hd : c ≤ d) (he : c ≤ e) (hde : |d - e| ≤ S) : |v / d - v / e| ≤ (|v| / c ^ 2) * S := by
  have hd0 := hc.trans_le hd; have he0 := hc.trans_le he; have hprod : c ^ 2 ≤ d * e := (by rw [pow_two]; exact mul_le_mul hd he hc.le hd0.le); have hS0 : 0 ≤ S := le_trans (abs_nonneg _) hde
  rw [div_sub_div _ _ hd0.ne' he0.ne', abs_div,
    abs_of_pos (mul_pos hd0 he0), show v * e - d * v = v * (e - d) by ring,
    abs_mul, abs_sub_comm e d]
  calc |v| * |d - e| / (d * e) ≤ |v| * S / (d * e) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hde (abs_nonneg v))
          (mul_pos hd0 he0).le
    _ ≤ |v| * S / c ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg v) hS0) (pow_pos hc 2) hprod
    _ = _ := by ring
private theorem rough_part_bound_b1u23 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ} (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x, |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) {A : ℝ} (hA : 0 < A) : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ∀ y : ℝ, 9 * x ^ (11 / 20 + ε) / 4 ≤ y → y ≤ 3 * x ^ (11 / 20 + ε) → |∑ m ∈ rightInterval ε x, (v / D x m) * upperRough m ((x ^ (11 / 20 + ε)) ^ upperC4 ε) * (Real.sqrt (y / (m : ℝ)) * (Real.sin (Real.exp (Real.log x ^ (1 / 3 : ℝ)) * Real.log (y / (m : ℝ))) / Real.log (y / (m : ℝ))))| ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨ω, hω, hz⟩ := LeanLab.BHP1997.Task308.buchstab_model_exists; obtain ⟨Cρ, hCρpos, hρ⟩ := rough_interval_density_exp_b1u23 ω hω hz
    (c := 1 / 8) (N := 8) (by norm_num) (by norm_num)
  obtain ⟨Xe1, hXe1, hexp1⟩ := exp_neg_cuberoot_le_rpow_neg_b1u23 (c := 1) (B := A + 3)
    (by norm_num) (by linarith)
  obtain ⟨Xe2, hXe2, hexp2⟩ := exp_neg_cuberoot_le_rpow_neg_b1u23 (c := 2) (B := A + 3)
    (by norm_num) (by linarith)
  obtain ⟨Xh, hXh1, hHb⟩ := Hb_eventual_b1u23 hε hε8 ((max Cρ 1) ^ 5) (by positivity); let CvarOut : ℝ := 12 * (|v| / c) + 2 * (|v| * |K| / c ^ 2) + 1; let CvarK : ℝ := 400000 * (|v| / c) + 200 * (|v| * |K| / c ^ 2) + 1; let Cbnd : ℝ := 1000000000 * CvarOut + 2 * Cρ * CvarK + 1; let Xmax : ℝ := Xh + Real.exp 1000 + Real.exp Xe1 + Real.exp Xe2 + 1; have hCbnd0 : 0 ≤ Cbnd := by dsimp [Cbnd, CvarOut, CvarK]; positivity
  refine ⟨Xmax + Cbnd + 1, fun x hx q hq1 hqQ y hy1 hy2 => ?_⟩
  have hXmax_le : Xmax ≤ x := (by linarith); have hXh_le : Xh ≤ x := (by have h1 : Xh ≤ Xmax := (by dsimp [Xmax]; linarith [Real.exp_pos 1000, Real.exp_pos Xe1, Real.exp_pos Xe2]); linarith); have hExp1000 : Real.exp 1000 ≤ x := (by have h1 : Real.exp 1000 ≤ Xmax := (by dsimp [Xmax]; linarith [hXh1, Real.exp_pos Xe1, Real.exp_pos Xe2]); linarith); have hExpE1 : Real.exp Xe1 ≤ x := (by have h1 : Real.exp Xe1 ≤ Xmax := (by dsimp [Xmax]; linarith [hXh1, Real.exp_pos 1000, Real.exp_pos Xe2]); linarith); have hExpE2 : Real.exp Xe2 ≤ x := (by have h1 : Real.exp Xe2 ≤ Xmax := (by dsimp [Xmax]; linarith [hXh1, Real.exp_pos 1000, Real.exp_pos Xe1]); linarith); have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1000) hExp1000; have hexp1000_ge1 : (1 : ℝ) ≤ Real.exp 1000 := (by have := Real.add_one_le_exp (1000 : ℝ); linarith); have hx1 : 1 ≤ x := le_trans hexp1000_ge1 hExp1000; set L : ℝ := Real.log x with hLdef; have hL1000 : (1000 : ℝ) ≤ L := (Real.le_log_iff_exp_le hxpos).mpr hExp1000; have hLpos : 0 < L := (by linarith); set Y : ℝ := x ^ (11 / 20 + ε) with hYdef; set T : ℝ := Real.exp (L ^ (1 / 3 : ℝ)) with hTdef; set N : ℕ := ⌊Y⌋₊ with hNdef; set M : ℕ := ⌊2 * Y⌋₊ with hMdef; set Z : ℕ := ⌈Y ^ upperC4 ε⌉₊ with hZdef; have hHbf := hHb x hXh_le; simp only [← hLdef, ← hYdef, ← hTdef, ← hNdef, ← hMdef, ← hZdef] at hHbf; obtain ⟨hY4, hCd2Y, hZge, hQlt, hT0le, hNge, hNleY, hMle, hNM, hM8N, hZpos, hZlog⟩ := hHbf; have hYpos : 0 < Y := Real.rpow_pos_of_pos hxpos _; have hY1 : 1 ≤ Y := (by linarith); have hY2 : 2 ≤ Y := (by linarith); have hYlog : Real.log Y = (11 / 20 + ε) * L := (by rw [hYdef, hLdef, Real.log_rpow hxpos]); have hlogY550 : (550 : ℝ) ≤ Real.log Y := (by rw [hYlog]; nlinarith [hL1000, hε.le]); have hTpos : 0 < T := Real.exp_pos _; have hTge1 : 1 ≤ T := (by rw [hTdef]; have h0 : (0 : ℝ) ≤ L ^ (1 / 3 : ℝ) := Real.rpow_nonneg hLpos.le _; have := Real.exp_le_exp.mpr h0; simpa using this); have hlogZpos : 0 < Real.log (Z : ℝ) := (by linarith [hZlog, hL1000]); have hlogZ1 : 1 ≤ Real.log (Z : ℝ) := (by linarith [hZlog, hL1000]); have hNpos : 0 < N := (by have : (0 : ℝ) < (N : ℝ) := (by linarith [hNge, hYpos]); exact_mod_cast this); have hN2 : 2 ≤ N := (by have : (2 : ℝ) ≤ (N : ℝ) := (by linarith [hNge, hY4]); exact_mod_cast this); have hMpos : 0 < M := lt_of_lt_of_le hNpos (by exact_mod_cast hNM); have hN_lt_M : N < M := (by have h2N : 2 * N ≤ M := (by apply Nat.le_floor; have := mul_le_mul_of_nonneg_left hNleY (by norm_num : (0 : ℝ) ≤ 2); simpa using this); omega); have hM8Nn : M ≤ 8 * N := (by exact_mod_cast hM8N); have hNMn : N ≤ M := by exact_mod_cast hNM
  have hTN : T ≤ (N : ℝ) := by
    have hY15 : Y ^ (1 / 5 : ℝ) ≤ Y := by
      conv_rhs => rw [← Real.rpow_one Y]
      exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    linarith [hT0le, hNge]
  have hMposR : (0 : ℝ) < (M : ℝ) := (by exact_mod_cast hMpos); have hNposR : (0 : ℝ) < (N : ℝ) := (by exact_mod_cast hNpos); have hloM : (9 / 8 : ℝ) ≤ y / (M : ℝ) := (by rw [le_div_iff₀ hMposR]; have h := mul_le_mul_of_nonneg_left hMle (by norm_num : (0 : ℝ) ≤ 9 / 8); linarith [hy1]); have hyN : y / (N : ℝ) ≤ 16 := (by rw [div_le_iff₀ hNposR]; have h := mul_le_mul_of_nonneg_left hNge (by norm_num : (0 : ℝ) ≤ 16); linarith [hy2]); have hJeq : rightInterval ε x = Finset.Ioc N M := (by unfold rightInterval; rw [← hYdef, ← hNdef, ← hMdef]); have hgrid := upper_grid_parameters hε.le hε8; have hc4hi : upperC4 ε ≤ 106252 / 400000 := le_of_lt hgrid.2.1; have hc4half : upperC4 ε ≤ (1 / 2 : ℝ) := (by have h : (106252 / 400000 : ℝ) ≤ 1 / 2 := (by norm_num); linarith); have hc4quarter : (1 / 4 : ℝ) ≤ upperC4 ε := by have hlo : (26562249 / 10 ^ 8 : ℝ) ≤ upperC4 ε := hgrid.2.2.2.2.1; have h : (1 / 4 : ℝ) ≤ 26562249 / 10 ^ 8 := (by norm_num); linarith
  have hYc4_le_half : Y ^ upperC4 ε ≤ Y ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY1 hc4half
  have hsqrtge2 : (2 : ℝ) ≤ Real.sqrt Y := by have h : (2 : ℝ) ^ 2 ≤ Y := (by norm_num; linarith); have := (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 2) hYpos.le).mpr h; simpa using this
  have hhalf_le : Y ^ (1 / 2 : ℝ) ≤ (3 / 4) * Y := by
    rw [← Real.sqrt_eq_rpow Y]; have hsq := Real.mul_self_sqrt hYpos.le
    have hprod : 0 ≤ Real.sqrt Y * (Real.sqrt Y - 4 / 3) :=
      mul_nonneg (by linarith) (by linarith)
    have hlin : Real.sqrt Y * (Real.sqrt Y - 4 / 3) =
        Real.sqrt Y * Real.sqrt Y - (4 / 3) * Real.sqrt Y := by ring
    have h43 : (4 / 3) * Real.sqrt Y ≤ Y := (by linarith [hprod, hlin, hsq]); linarith [h43]
  have hYc4_le_N : Y ^ upperC4 ε ≤ (N : ℝ) :=
    le_trans (le_trans hYc4_le_half hhalf_le) hNge
  have hZleN_nat : Z ≤ N := (by rw [hZdef]; exact (Nat.ceil_le).mpr hYc4_le_N); have hZleN : (Z : ℝ) ≤ (N : ℝ) := (by exact_mod_cast hZleN_nat); have hYc4_le_Z : Y ^ upperC4 ε ≤ (Z : ℝ) := by rw [hZdef]; exact Nat.le_ceil _
  have hu_of : ∀ m : ℕ, N ≤ m → 1 ≤ Real.log (m : ℝ) / Real.log (Z : ℝ) := by
    intro m hm; have hmpos : (0 : ℝ) < (m : ℝ) := by have h1 : (0 : ℝ) < (N : ℝ) := hNposR; exact_mod_cast (by omega : 0 < m)
    have hZle_m : (Z : ℝ) ≤ (m : ℝ) :=
      le_trans hZleN (by exact_mod_cast hm)
    have hlog_le : Real.log (Z : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by linarith [hZpos]) hZle_m
    rw [le_div_iff₀ hlogZpos]; rw [one_mul]; exact hlog_le
  have hdens_abs : ∀ m : ℕ, N ≤ m → |ω (Real.log (m : ℝ) / Real.log (Z : ℝ)) / Real.log (Z : ℝ)| ≤ 1 := by
    intro m hm; have hu := hu_of m hm; have hb := (LeanLab.BHP1997.LowerShortC165.buchstab_bounds hω hu); have hωabs : |ω (Real.log (m : ℝ) / Real.log (Z : ℝ))| ≤ 1 := (by rw [abs_of_nonneg (by linarith [hb.1])]; exact hb.2); rw [abs_div, abs_of_pos hlogZpos]
    calc |ω (Real.log (m : ℝ) / Real.log (Z : ℝ))| / Real.log (Z : ℝ)
        ≤ 1 / Real.log (Z : ℝ) := div_le_div_of_nonneg_right hωabs hlogZpos.le
      _ ≤ 1 := by rw [div_le_one hlogZpos]; exact hlogZ1
  have hlam_abs : ∀ m : ℕ, |v / D x m| ≤ |v| / c := by intro m; have hDm : c ≤ D x m := hDc x m; have hDpos : 0 < D x m := lt_of_lt_of_le hc hDm; rw [abs_div, abs_of_pos hDpos]; exact div_le_div_of_nonneg_left (abs_nonneg v) hc hDm
  have hdens_diff : ∀ m : ℕ, N ≤ m → m + 1 ≤ M →
      |ω (Real.log ((m + 1 : ℕ) : ℝ) / Real.log (Z : ℝ)) / Real.log (Z : ℝ) -
        ω (Real.log (m : ℝ) / Real.log (Z : ℝ)) / Real.log (Z : ℝ)| ≤ 1 / (m : ℝ) := by
    intro m hmN hmM; have hmpos : (0 : ℝ) < (m : ℝ) := (by have h1 : (0 : ℝ) < (N : ℝ) := hNposR; exact_mod_cast (by omega : 0 < m)); let u1 : ℝ := Real.log (m : ℝ) / Real.log (Z : ℝ); let u2 : ℝ := Real.log ((m + 1 : ℕ) : ℝ) / Real.log (Z : ℝ); have hu1 : 1 ≤ u1 := hu_of m hmN; have hu2 : 1 ≤ u2 := hu_of (m + 1) (by omega)
    have hωd : |ω u2 - ω u1| ≤ |u2 - u1| :=
      LeanLab.BHP1997.LowerShortC165.buchstab_lipschitz_abs hω hz hu2 hu1
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := (by push_cast; ring); have hlogdiff_nonneg : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by rw [hcast]; exact sub_nonneg.mpr (Real.log_le_log hmpos (by linarith))
    have hsub_eq : u2 - u1 =
        (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) / Real.log (Z : ℝ) := by
      dsimp [u1, u2]; field_simp [hlogZpos.ne']; try ring
    have hstep1 : |ω u2 / Real.log (Z : ℝ) - ω u1 / Real.log (Z : ℝ)| =
        |ω u2 - ω u1| / Real.log (Z : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos hlogZpos]
    have hstep2 : |ω u2 - ω u1| / Real.log (Z : ℝ) ≤
        |Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)| /
          (Real.log (Z : ℝ) * Real.log (Z : ℝ)) := by
      calc |ω u2 - ω u1| / Real.log (Z : ℝ) ≤ |u2 - u1| / Real.log (Z : ℝ) :=
            div_le_div_of_nonneg_right hωd hlogZpos.le
        _ = |(Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) / Real.log (Z : ℝ)| /
              Real.log (Z : ℝ) := by rw [hsub_eq]
        _ = _ := by rw [abs_div, abs_of_pos hlogZpos]; field_simp [hlogZpos.ne']; try ring
    have hlog_le : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := (by rw [hcast, ← Real.log_div (by positivity : (m : ℝ) + 1 ≠ 0) hmpos.ne']; have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((m : ℝ) + 1) / (m : ℝ) by positivity); have hsub : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := (by field_simp [hmpos.ne']; try ring); rwa [hsub] at h); have habslog : |Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)| ≤ 1 / (m : ℝ) := (by rw [abs_of_nonneg hlogdiff_nonneg]; exact hlog_le); have hden1 : (1 : ℝ) ≤ Real.log (Z : ℝ) * Real.log (Z : ℝ) := by have h := mul_le_mul hlogZ1 hlogZ1 (by norm_num : (0 : ℝ) ≤ 1) hlogZpos.le; simpa using h
    have hle_self : |Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)| /
        (Real.log (Z : ℝ) * Real.log (Z : ℝ)) ≤
        |Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)| :=
      div_le_self (abs_nonneg _) hden1
    have hgoal : |ω u2 / Real.log (Z : ℝ) - ω u1 / Real.log (Z : ℝ)| ≤ 1 / (m : ℝ) := (by rw [hstep1]; linarith [hstep2, habslog, hle_self]); exact hgoal
  have hlam_diff : ∀ m : ℕ, N < m → m + 1 ≤ M →
      |v / D x (m + 1) - v / D x m| ≤ |v| * |K| / (c ^ 2 * Y) := by
    intro m hmN hmM; have hmem1 : m ∈ rightInterval ε x := (by rw [hJeq]; exact Finset.mem_Ioc.mpr ⟨hmN, by omega⟩); have hmem2 : m + 1 ∈ rightInterval ε x := (by rw [hJeq]; exact Finset.mem_Ioc.mpr ⟨by omega, hmM⟩); have hD := hDLip x m hmem1 (m + 1) hmem2; have hstep : |(m : ℝ) - ((m + 1 : ℕ) : ℝ)| = 1 := (by rw [Nat.cast_add, Nat.cast_one]; have h : (m : ℝ) - ((m : ℝ) + 1) = -1 := (by ring); rw [h]; norm_num); rw [hstep, ← hYdef, mul_one] at hD; have hD' : |D x (m + 1) - D x m| ≤ |K| / Y := (by rw [abs_sub_comm]; exact hD.trans (div_le_div_of_nonneg_right (le_abs_self K) hYpos.le)); have hfd := factor_diff_b1u23 (v := v) hc (hDc x (m + 1)) (hDc x m) hD'
    calc |v / D x (m + 1) - v / D x m| ≤ (|v| / c ^ 2) * (|K| / Y) := hfd
      _ = |v| * |K| / (c ^ 2 * Y) := by field_simp [hc.ne', hYpos.ne']; try ring
  have hy_range : ∀ m : ℕ, N ≤ m → m ≤ M →
      (9 / 8 : ℝ) ≤ y / (m : ℝ) ∧ y / (m : ℝ) ≤ 16 := by
    intro m hm1 hm2; have hmpos : (0 : ℝ) < (m : ℝ) := (by have h1 : (0 : ℝ) < (N : ℝ) := hNposR; exact_mod_cast (by omega : 0 < m)); constructor
    · rw [le_div_iff₀ hmpos]; have hmM : (m : ℝ) ≤ 2 * Y := le_trans (Nat.cast_le.mpr hm2) hMle; have := mul_le_mul_of_nonneg_left hmM (by norm_num : (0 : ℝ) ≤ 9 / 8); linarith [hy1]
    · rw [div_le_iff₀ hmpos]
      have hmN : (3 / 4 : ℝ) * Y ≤ (m : ℝ) := le_trans hNge (Nat.cast_le.mpr hm1)
      have h4 : 3 * Y ≤ 4 * (m : ℝ) := by
        calc 3 * Y = 4 * ((3 / 4 : ℝ) * Y) := by ring
          _ ≤ 4 * (m : ℝ) := mul_le_mul_of_nonneg_left hmN (by norm_num)
      have h16 : 4 * (m : ℝ) ≤ 16 * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 16) (Nat.cast_nonneg _)
      exact le_trans hy2 (le_trans h4 h16)
  have hK_abs : ∀ m : ℕ, N ≤ m → m ≤ M →
      |Real.sqrt (y / (m : ℝ)) *
        (Real.sin (T * Real.log (y / (m : ℝ))) / Real.log (y / (m : ℝ)))| ≤ 36 := by
    intro m hm1 hm2; have hmpos : (0 : ℝ) < (m : ℝ) := (by have h1 : (0 : ℝ) < (N : ℝ) := hNposR; exact_mod_cast (by omega : 0 < m)); have hr := hy_range m hm1 hm2; exact kernel_abs_le_b1u23 (T := T) (y := y) (m := m) hmpos hr.1 hr.2
  let Kf : ℕ → ℝ := fun m => Real.sqrt (y / (m : ℝ)) *
    (Real.sin (T * Real.log (y / (m : ℝ))) / Real.log (y / (m : ℝ)))
  have hKf_abs : ∀ m : ℕ, N ≤ m → m ≤ M → |Kf m| ≤ 36 := by intro m h1 h2; exact hK_abs m h1 h2
  have hKf_step : ∀ i : ℕ, N + 1 ≤ i → i + 1 ≤ M →
      |Kf (i + 1) - Kf i| ≤ 16000 * (1 + T) / (i : ℝ) := by
    intro i hi1 hi2; have hiN : N ≤ i := (by omega); have hiM : i ≤ M := (by omega); have hi_pos : (0 : ℝ) < (i : ℝ) := (by have h1 : (0 : ℝ) < (N : ℝ) := hNposR; exact_mod_cast (by omega : 0 < i)); have hr1 := hy_range i hiN hiM; have hr2 := hy_range (i + 1) (by omega) (by omega); have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := (by push_cast; ring); exact kernel_step_le_b1u23 (T := T) (y := y) hTpos (by omega : 1 ≤ i) hr1.1 hr1.2 hr2.1 hr2.2
  let dens : ℕ → ℝ := fun m => ω (Real.log (m : ℝ) / Real.log (Z : ℝ)) / Real.log (Z : ℝ)
  let e : ℕ → ℝ := fun m => Task308.roughIndicator m Z - dens m
  let fM : ℕ → ℝ := fun m => (v / D x m) * dens m
  let fE : ℕ → ℝ := fun m => (v / D x m) * Kf m
  have hKsum : ∀ i : ℕ, N ≤ i → i ≤ M →
      |∑ m ∈ Finset.Ioc N i, Kf m| ≤ 1000000000 * (N : ℝ) / T := by
    intro i hi1 hi2; exact phase_kernel_partial_sum_b1u23 (A := N) (B := M) (T := T) (y := y)
      hN2 hNMn hM8Nn hTpos hTN hloM hyN i hi1 hi2
  have hmain_abel := LeanLab.BHP1997.LowerShortC165.abel_Ioc_bound fM Kf
    (le_of_lt hN_lt_M) (R := 1000000000 * (N : ℝ) / T) hKsum
  have hsum1_raw : ∑ i ∈ Finset.Ico (N + 1) M, (1 : ℝ) / (i : ℝ) ≤ 8 := by
    calc ∑ i ∈ Finset.Ico (N + 1) M, (1 : ℝ) / (i : ℝ)
        ≤ ∑ i ∈ Finset.Ico (N + 1) M, (1 : ℝ) / (N : ℝ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hiN : (0 : ℝ) < (i : ℝ) := (by have h1 : 0 < i := lt_of_lt_of_le (Nat.succ_pos N) (Finset.mem_Ico.mp hi).1; exact_mod_cast h1); have hNi : (N : ℝ) ≤ (i : ℝ) := (by exact_mod_cast (le_of_lt (Finset.mem_Ico.mp hi).1)); exact one_div_le_one_div_of_le hNposR hNi
      _ = ((Finset.card (Finset.Ico (N + 1) M) : ℝ)) * (1 / (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (1 / (N : ℝ)) := by apply mul_le_mul_of_nonneg_right _ (by positivity); rw [Nat.card_Ico]; exact_mod_cast (by omega : M - (N + 1) ≤ M)
      _ ≤ 8 := by
          have hMN : (M : ℝ) ≤ (8 / 3) * (N : ℝ) := by linarith [hMle, hNge]
          calc (M : ℝ) * (1 / (N : ℝ)) ≤ ((8 / 3) * (N : ℝ)) * (1 / (N : ℝ)) :=
                mul_le_mul_of_nonneg_right hMN (by positivity)
            _ = 8 / 3 := by field_simp [hNposR.ne']; try ring
            _ ≤ 8 := by norm_num
  have hMbound_pt : ∀ m : ℕ, N ≤ m → |(v / D x m) * dens m| ≤ |v| / c := by intro m hm; rw [abs_mul]; have h1 := hlam_abs m; have h2 := hdens_abs m hm; have := mul_le_mul h1 h2 (abs_nonneg _) (by positivity : (0 : ℝ) ≤ |v| / c); simpa using this
  have hfM_var : |fM M| + ∑ i ∈ Finset.Ico N M, |fM (i + 1) - fM i| ≤ CvarOut := by
    have hMpt : |fM M| ≤ |v| / c := hMbound_pt M hNMn; have hI : Finset.Ico (N + 1) M = (Finset.Ico N M).erase N := (by ext k; simp only [Finset.mem_Ico, Finset.mem_erase]; omega); have hNmem : N ∈ Finset.Ico N M := Finset.mem_Ico.mpr ⟨le_rfl, hN_lt_M⟩
    have hsplit : ∑ i ∈ Finset.Ico N M, |fM (i + 1) - fM i| =
        |fM (N + 1) - fM N| + ∑ i ∈ Finset.Ico (N + 1) M, |fM (i + 1) - fM i| := by
      conv_lhs => rw [← Finset.sum_erase_add (Finset.Ico N M)
        (fun i => |fM (i + 1) - fM i|) hNmem]
      rw [← hI, add_comm]
    have hbd : |fM (N + 1) - fM N| ≤ 2 * (|v| / c) := by refine (abs_sub _ _).trans ?_; have h1 : |fM (N + 1)| ≤ |v| / c := hMbound_pt (N + 1) (by omega); have h2 : |fM N| ≤ |v| / c := hMbound_pt N le_rfl; linarith
    have hstep : ∀ i ∈ Finset.Ico (N + 1) M, |fM (i + 1) - fM i| ≤
        (|v| / c) * (1 / (i : ℝ)) + (|v| * |K| / (c ^ 2 * Y)) := by
      intro i hi; have hmem := Finset.mem_Ico.mp hi; have hNlt : N < i := (by omega); have hiM : i + 1 ≤ M := by omega
      have hdecomp : fM (i + 1) - fM i =
          (v / D x (i + 1)) * (dens (i + 1) - dens i) +
            dens i * (v / D x (i + 1) - v / D x i) := by
        dsimp [fM]; ring
      rw [hdecomp]
      have h1 : |(v / D x (i + 1)) * (dens (i + 1) - dens i)| ≤
          (|v| / c) * (1 / (i : ℝ)) := by
        rw [abs_mul]; exact mul_le_mul (hlam_abs (i + 1)) (hdens_diff i (by omega) hiM)
          (abs_nonneg _) (by positivity : (0 : ℝ) ≤ |v| / c)
      have h2 : |dens i * (v / D x (i + 1) - v / D x i)| ≤ |v| * |K| / (c ^ 2 * Y) := (by rw [abs_mul]; have hd1 := hdens_abs i (by omega); have hd2 := hlam_diff i hNlt hiM; have := mul_le_mul hd1 hd2 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1); simpa using this); exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hsum_var : ∑ i ∈ Finset.Ico N M, |fM (i + 1) - fM i| ≤
        10 * (|v| / c) + 2 * (|v| * |K| / c ^ 2) := by
      rw [hsplit]; have hss := Finset.sum_le_sum hstep
      have hadd : ∑ i ∈ Finset.Ico (N + 1) M,
          ((|v| / c) * (1 / (i : ℝ)) + (|v| * |K| / (c ^ 2 * Y))) =
          (∑ i ∈ Finset.Ico (N + 1) M, (|v| / c) * (1 / (i : ℝ))) +
            ∑ i ∈ Finset.Ico (N + 1) M, (|v| * |K| / (c ^ 2 * Y)) :=
        Finset.sum_add_distrib
      have hpart1 : ∑ i ∈ Finset.Ico (N + 1) M, (|v| / c) * (1 / (i : ℝ)) ≤
          (|v| / c) * 8 := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum1_raw (by positivity)
      have hpart2 : ∑ i ∈ Finset.Ico (N + 1) M, (|v| * |K| / (c ^ 2 * Y)) ≤
          2 * (|v| * |K| / c ^ 2) := by
        have hC0 : (0 : ℝ) ≤ |v| * |K| / (c ^ 2 * Y) := (by positivity); rw [Finset.sum_const, nsmul_eq_mul]; have hcard : ((Finset.card (Finset.Ico (N + 1) M) : ℝ)) ≤ (M : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast (by omega : M - (N + 1) ≤ M)
        calc (Finset.card (Finset.Ico (N + 1) M) : ℝ) * (|v| * |K| / (c ^ 2 * Y))
            ≤ (M : ℝ) * (|v| * |K| / (c ^ 2 * Y)) := mul_le_mul_of_nonneg_right hcard hC0
          _ ≤ (2 * Y) * (|v| * |K| / (c ^ 2 * Y)) := mul_le_mul_of_nonneg_right hMle hC0
          _ = 2 * (|v| * |K| / c ^ 2) := by field_simp [hc.ne', hYpos.ne']; try ring
      linarith [hbd, hss, hadd, hpart1, hpart2]
    dsimp only [CvarOut]; have hv0 : (0 : ℝ) ≤ |v| / c := (by positivity); linarith [hMpt, hsum_var, hv0]
  have hCvarOut0 : 0 ≤ CvarOut := (by dsimp [CvarOut]; positivity); have hL1ge : (1 : ℝ) ≤ L := (by linarith); have hL_le1 : Xe1 ≤ L := (Real.le_log_iff_exp_le hxpos).mpr hExpE1; have hL_le2 : Xe2 ≤ L := (Real.le_log_iff_exp_le hxpos).mpr hExpE2; have hinvT : 1 / T = Real.exp (-(L ^ (1 / 3 : ℝ))) := by rw [hTdef, one_div, ← Real.exp_neg]
  have hT_to_L : 1 / T ≤ L ^ (-A) := by
    rw [hinvT]; have h1 : Real.exp (-(L ^ (1 / 3 : ℝ))) ≤ L ^ (-(A + 3)) := by have h := hexp1 L hL_le1; simpa only [neg_one_mul] using h
    have h2 : L ^ (-(A + 3)) ≤ L ^ (-A) :=
      Real.rpow_le_rpow_of_exponent_le hL1ge (by linarith)
    exact h1.trans h2
  have hmain_bound :
      |∑ m ∈ Finset.Ioc N M, fM m * Kf m| ≤
        (1000000000 * CvarOut) * Y * L ^ (-A) := by
    refine hmain_abel.trans ?_; have hRnn : (0 : ℝ) ≤ 1000000000 * (N : ℝ) / T := by positivity
    calc (|fM M| + ∑ i ∈ Finset.Ico N M, |fM (i + 1) - fM i|) *
          (1000000000 * (N : ℝ) / T)
        ≤ CvarOut * (1000000000 * (N : ℝ) / T) :=
          mul_le_mul_of_nonneg_right hfM_var hRnn
      _ ≤ CvarOut * (1000000000 * (Y : ℝ) / T) := by apply mul_le_mul_of_nonneg_left _ hCvarOut0; apply div_le_div_of_nonneg_right _ hTpos.le; exact mul_le_mul_of_nonneg_left hNleY (by norm_num)
      _ = (1000000000 * CvarOut * Y) * (1 / T) := by ring
      _ ≤ (1000000000 * CvarOut * Y) * L ^ (-A) := by apply mul_le_mul_of_nonneg_left hT_to_L (by positivity)
      _ = _ := by ring
  have hCρ_le_X : Cρ ≤ 2 * Y := by
    have hmax1 : (1 : ℝ) ≤ max Cρ 1 := le_max_right _ _; have hCρmax : Cρ ≤ max Cρ 1 := le_max_left _ _
    have hpow1 : max Cρ 1 ≤ (max Cρ 1) ^ 5 := by
      calc max Cρ 1 = (max Cρ 1) ^ 1 := by ring
        _ ≤ (max Cρ 1) ^ 5 := pow_le_pow_right₀ hmax1 (by norm_num)
    exact le_trans (le_trans hCρmax hpow1) hCd2Y
  have hXpow : (2 * Y) ^ (1 / 8 : ℝ) ≤ (Z : ℝ) := by
    have hX_le : 2 * Y ≤ Y ^ 2 := by nlinarith [hY2, hYpos]
    have h1 : (2 * Y) ^ (1 / 8 : ℝ) ≤ (Y ^ 2) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hX_le (by norm_num)
    have hsq8 : (Y ^ 2) ^ (1 / 8 : ℝ) = Y ^ (1 / 4 : ℝ) := by rw [← Real.rpow_natCast Y 2, ← Real.rpow_mul hYpos.le]; norm_num
    have hquart_le : Y ^ (1 / 4 : ℝ) ≤ Y ^ upperC4 ε :=
      Real.rpow_le_rpow_of_exponent_le hY1 hc4quarter
    exact le_trans (h1.trans_eq hsq8) (le_trans hquart_le hYc4_le_Z)
  have hRe : ∀ i : ℕ, N ≤ i → i ≤ M →
      |∑ n ∈ Finset.Ioc N i, (Task308.roughIndicator n Z - dens n)| ≤
        Cρ * (2 * Y) * Real.exp (-8 * Real.log (2 * Y) ^ (1 / 3 : ℝ)) := by
    intro i hi1 hi2; have h := hρ (2 * Y) hCρ_le_X Z hXpow N i (by exact_mod_cast hNpos) (le_trans (by exact_mod_cast hi2) hMle)
    have h1 : |∑ n ∈ Finset.Ioc N i, (Task308.roughIndicator n Z - dens n)| ≤
        Cρ * (i : ℝ) * Real.exp (-8 * Real.log (2 * Y) ^ (1 / 3 : ℝ)) := by
      simpa only [dens] using h
    refine h1.trans ?_; have hle_i : (i : ℝ) ≤ 2 * Y := le_trans (by exact_mod_cast hi2) hMle; have hexpnn : 0 ≤ Real.exp (-8 * Real.log (2 * Y) ^ (1 / 3 : ℝ)) := (Real.exp_pos _).le; have hmul := mul_le_mul_of_nonneg_left hle_i (le_of_lt hCρpos); exact mul_le_mul_of_nonneg_right hmul hexpnn
  have herr_abel := LeanLab.BHP1997.LowerShortC165.abel_Ioc_bound fE e
    (le_of_lt hN_lt_M) (R := Cρ * (2 * Y) * Real.exp (-8 * Real.log (2 * Y) ^ (1 / 3 : ℝ))) hRe
  have hfE_var : |fE M| + ∑ i ∈ Finset.Ico N M, |fE (i + 1) - fE i| ≤ CvarK * T := by
    have hMpt : |fE M| ≤ 36 * (|v| / c) := (by dsimp [fE]; rw [abs_mul]; have h1 := hlam_abs M; have h2 := hKf_abs M hNMn le_rfl; have := mul_le_mul h1 h2 (abs_nonneg _) (by positivity : (0 : ℝ) ≤ |v| / c); linarith); have hI : Finset.Ico (N + 1) M = (Finset.Ico N M).erase N := (by ext k; simp only [Finset.mem_Ico, Finset.mem_erase]; omega); have hNmem : N ∈ Finset.Ico N M := Finset.mem_Ico.mpr ⟨le_rfl, hN_lt_M⟩
    have hsplit : ∑ i ∈ Finset.Ico N M, |fE (i + 1) - fE i| =
        |fE (N + 1) - fE N| + ∑ i ∈ Finset.Ico (N + 1) M, |fE (i + 1) - fE i| := by
      conv_lhs => rw [← Finset.sum_erase_add (Finset.Ico N M)
        (fun i => |fE (i + 1) - fE i|) hNmem]
      rw [← hI, add_comm]
    have hbd : |fE (N + 1) - fE N| ≤ 72 * (|v| / c) := by refine (abs_sub _ _).trans ?_; have h1 : |fE (N + 1)| ≤ 36 * (|v| / c) := (by dsimp [fE]; rw [abs_mul]; have ha := hlam_abs (N + 1); have hb := hKf_abs (N + 1) (by omega) (by omega); have := mul_le_mul ha hb (abs_nonneg _) (by positivity : (0 : ℝ) ≤ |v| / c); linarith); have h2 : |fE N| ≤ 36 * (|v| / c) := (by dsimp [fE]; rw [abs_mul]; have ha := hlam_abs N; have hb := hKf_abs N le_rfl hNMn; have := mul_le_mul ha hb (abs_nonneg _) (by positivity : (0 : ℝ) ≤ |v| / c); linarith); linarith
    have hstep : ∀ i ∈ Finset.Ico (N + 1) M, |fE (i + 1) - fE i| ≤
        (|v| / c) * (16000 * (1 + T) / (i : ℝ)) + 36 * (|v| * |K| / (c ^ 2 * Y)) := by
      intro i hi; have hmem := Finset.mem_Ico.mp hi; have hNlt : N < i := (by omega); have hiM : i + 1 ≤ M := by omega
      have hdecomp : fE (i + 1) - fE i =
          (v / D x (i + 1)) * (Kf (i + 1) - Kf i) +
            Kf i * (v / D x (i + 1) - v / D x i) := by
        dsimp [fE]; ring
      rw [hdecomp]
      have h1 : |(v / D x (i + 1)) * (Kf (i + 1) - Kf i)| ≤
          (|v| / c) * (16000 * (1 + T) / (i : ℝ)) := by
        rw [abs_mul]; exact mul_le_mul (hlam_abs (i + 1)) (hKf_step i (by omega) hiM)
          (abs_nonneg _) (by positivity : (0 : ℝ) ≤ |v| / c)
      have h2 : |Kf i * (v / D x (i + 1) - v / D x i)| ≤
          36 * (|v| * |K| / (c ^ 2 * Y)) := by
        rw [abs_mul]; have hk := hKf_abs i (by omega) (by omega); have hl := hlam_diff i hNlt hiM; have := mul_le_mul hk hl (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 36); simpa using this
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hsum_var : ∑ i ∈ Finset.Ico N M, |fE (i + 1) - fE i| ≤
        (|v| / c) * (16000 * (1 + T) * 8) + 72 * (|v| / c) +
          72 * (|v| * |K| / c ^ 2) := by
      rw [hsplit]; have hss := Finset.sum_le_sum hstep
      have hadd : ∑ i ∈ Finset.Ico (N + 1) M,
          ((|v| / c) * (16000 * (1 + T) / (i : ℝ)) + 36 * (|v| * |K| / (c ^ 2 * Y))) =
          (∑ i ∈ Finset.Ico (N + 1) M, (|v| / c) * (16000 * (1 + T) / (i : ℝ))) +
            ∑ i ∈ Finset.Ico (N + 1) M, 36 * (|v| * |K| / (c ^ 2 * Y)) :=
        Finset.sum_add_distrib
      have hpart1 : ∑ i ∈ Finset.Ico (N + 1) M, (|v| / c) * (16000 * (1 + T) / (i : ℝ)) ≤
          (|v| / c) * (16000 * (1 + T) * 8) := by
        have hrew : ∀ i : ℕ, (16000 * (1 + T) / (i : ℝ)) =
            16000 * (1 + T) * (1 / (i : ℝ)) := fun i => by ring
        simp_rw [hrew]; rw [← Finset.mul_sum, ← Finset.mul_sum]; have h1 : ∑ i ∈ Finset.Ico (N + 1) M, (1 : ℝ) / (i : ℝ) ≤ 8 := hsum1_raw; apply mul_le_mul_of_nonneg_left _ (by positivity); apply mul_le_mul_of_nonneg_left h1 (by positivity)
      have hpart2 : ∑ i ∈ Finset.Ico (N + 1) M, 36 * (|v| * |K| / (c ^ 2 * Y)) ≤
          72 * (|v| * |K| / c ^ 2) := by
        have hC0 : (0 : ℝ) ≤ |v| * |K| / (c ^ 2 * Y) := (by positivity); rw [Finset.sum_const, nsmul_eq_mul]; have hcard : ((Finset.card (Finset.Ico (N + 1) M) : ℝ)) ≤ (M : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast (by omega : M - (N + 1) ≤ M)
        have hstep1 : ((Finset.card (Finset.Ico (N + 1) M) : ℝ)) * (36 * (|v| * |K| / (c ^ 2 * Y))) =
            36 * ((Finset.card (Finset.Ico (N + 1) M) : ℝ) * (|v| * |K| / (c ^ 2 * Y))) := by ring
        rw [hstep1]
        have h1 : 36 * ((Finset.card (Finset.Ico (N + 1) M) : ℝ) * (|v| * |K| / (c ^ 2 * Y))) ≤
            36 * ((M : ℝ) * (|v| * |K| / (c ^ 2 * Y))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hC0) (by norm_num)
        have h2 : 36 * ((M : ℝ) * (|v| * |K| / (c ^ 2 * Y))) ≤
            36 * ((2 * Y) * (|v| * |K| / (c ^ 2 * Y))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMle hC0) (by norm_num)
        have h3 : 36 * ((2 * Y) * (|v| * |K| / (c ^ 2 * Y))) = 72 * (|v| * |K| / c ^ 2) := (by field_simp [hc.ne', hYpos.ne']; try ring); exact (h1.trans h2).trans_eq h3
      linarith [hbd, hss, hadd, hpart1, hpart2]
    have hT1 : 1 + T ≤ 2 * T := by linarith
    have hvarT : ∑ i ∈ Finset.Ico N M, |fE (i + 1) - fE i| ≤
        260000 * (|v| / c) * T + 72 * (|v| * |K| / c ^ 2) * T := by
      have h1 : (|v| / c) * (16000 * (1 + T) * 8) + 72 * (|v| / c) ≤
          260000 * (|v| / c) * T := by
        have h2 : 16000 * (1 + T) * 8 + 72 ≤ 260000 * T := by linarith [hT1, hTge1]
        calc (|v| / c) * (16000 * (1 + T) * 8) + 72 * (|v| / c)
            = (|v| / c) * (16000 * (1 + T) * 8 + 72) := by ring
          _ ≤ (|v| / c) * (260000 * T) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 260000 * (|v| / c) * T := by ring
      have h2 : 72 * (|v| * |K| / c ^ 2) ≤ 72 * (|v| * |K| / c ^ 2) * T := by
        calc 72 * (|v| * |K| / c ^ 2) = 72 * (|v| * |K| / c ^ 2) * 1 := by ring
          _ ≤ 72 * (|v| * |K| / c ^ 2) * T :=
              mul_le_mul_of_nonneg_left hTge1 (by positivity)
      linarith [hsum_var, h1, h2]
    have hMpt' : |fE M| ≤ 36 * (|v| / c) * T := by
      have hle : 36 * (|v| / c) ≤ 36 * (|v| / c) * T := by
        calc 36 * (|v| / c) = 36 * (|v| / c) * 1 := by ring
          _ ≤ 36 * (|v| / c) * T := mul_le_mul_of_nonneg_left hTge1 (by positivity)
      exact le_trans hMpt hle
    have hbd' : |fE (N + 1) - fE N| ≤ 72 * (|v| / c) * T := by
      have hle : 72 * (|v| / c) ≤ 72 * (|v| / c) * T := by
        calc 72 * (|v| / c) = 72 * (|v| / c) * 1 := by ring
          _ ≤ 72 * (|v| / c) * T := mul_le_mul_of_nonneg_left hTge1 (by positivity)
      exact le_trans hbd hle
    have hcomb : |fE M| + ∑ i ∈ Finset.Ico N M, |fE (i + 1) - fE i| ≤
        (36 + 260000 + 72) * (|v| / c) * T + 72 * (|v| * |K| / c ^ 2) * T := by
      rw [hsplit]; have hvarT' := hvarT; rw [hsplit] at hvarT'; have hAnn : (0 : ℝ) ≤ (|v| / c) * T := (by positivity); linarith [hMpt', hvarT', hAnn]
    have hcoef : (36 + 260000 + 72 : ℝ) ≤ 400000 := (by norm_num); have hcoef' : 72 * (|v| * |K| / c ^ 2) ≤ 200 * (|v| * |K| / c ^ 2) := (by have hnn : 0 ≤ |v| * |K| / c ^ 2 := (by positivity); exact mul_le_mul_of_nonneg_right (by norm_num : (72 : ℝ) ≤ 200) hnn); have hTposle : (0 : ℝ) ≤ T := hTpos.le
    have hmono : (36 + 260000 + 72) * (|v| / c) * T ≤ 400000 * (|v| / c) * T := by
      have hnn : (0 : ℝ) ≤ (|v| / c) * T := by positivity
      calc (36 + 260000 + 72) * (|v| / c) * T = (36 + 260000 + 72) * ((|v| / c) * T) := by ring
        _ ≤ 400000 * ((|v| / c) * T) := mul_le_mul_of_nonneg_right hcoef hnn
        _ = 400000 * (|v| / c) * T := by ring
    have hmono2 : 72 * (|v| * |K| / c ^ 2) * T ≤ 200 * (|v| * |K| / c ^ 2) * T := by
      calc 72 * (|v| * |K| / c ^ 2) * T = 72 * ((|v| * |K| / c ^ 2) * T) := by ring
        _ ≤ 200 * ((|v| * |K| / c ^ 2) * T) := by have h := mul_le_mul_of_nonneg_right hcoef' hTpos.le; simpa [mul_assoc] using h
        _ = 200 * (|v| * |K| / c ^ 2) * T := by ring
    dsimp only [CvarK]; linarith [hcomb, hmono, hmono2]
  have hlog2Y : (1 / 8) * L ≤ Real.log (2 * Y) := by
    have hlogmul : Real.log (2 * Y) = Real.log 2 + Real.log Y :=
      Real.log_mul (by norm_num) hYpos.ne'
    have hlogYge : (11 / 20 : ℝ) * L ≤ Real.log Y := (by rw [hYlog]; nlinarith [hε.le]); have hlog2pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); linarith
  have hlog2Y_pos : 0 < Real.log (2 * Y) := by linarith [hlog2Y, hLpos]
  have hcube : (1 / 2 : ℝ) * L ^ (1 / 3 : ℝ) ≤ Real.log (2 * Y) ^ (1 / 3 : ℝ) := by
    have h2 := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (1 / 8) * L) hlog2Y
      (by norm_num : (0 : ℝ) ≤ (1 / 3 : ℝ))
    have heq : ((1 / 8 : ℝ) * L) ^ (1 / 3 : ℝ) = (1 / 2) * L ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hLpos.le]; congr 1
      rw [show (1 / 8 : ℝ) = (1 / 2) ^ 3 by norm_num,
        ← Real.rpow_natCast ((1 / 2 : ℝ)) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))]
      norm_num
    rwa [heq] at h2
  have hExpT : T * Real.exp (-8 * Real.log (2 * Y) ^ (1 / 3 : ℝ)) ≤ L ^ (-A) := by
    have h1 : T * Real.exp (-8 * Real.log (2 * Y) ^ (1 / 3 : ℝ)) ≤
        Real.exp (-(2 * L ^ (1 / 3 : ℝ))) := by
      rw [hTdef, ← Real.exp_add]; apply Real.exp_le_exp.mpr; have hL13 : (0 : ℝ) ≤ L ^ (1 / 3 : ℝ) := Real.rpow_nonneg hLpos.le _; have h4 : 4 * L ^ (1 / 3 : ℝ) ≤ 8 * Real.log (2 * Y) ^ (1 / 3 : ℝ) := (by linarith [hcube, hL13]); linarith
    have h2 : Real.exp (-(2 * L ^ (1 / 3 : ℝ))) ≤ L ^ (-(A + 3)) := by have h := hexp2 L hL_le2; have heq : -(2 * L ^ (1 / 3 : ℝ)) = -2 * L ^ (1 / 3 : ℝ) := (by ring); rw [heq]; exact h
    have h3 : L ^ (-(A + 3)) ≤ L ^ (-A) :=
      Real.rpow_le_rpow_of_exponent_le hL1ge (by linarith)
    exact h1.trans (h2.trans h3)
  have herr_bound :
      |∑ m ∈ Finset.Ioc N M, fE m * e m| ≤
        (2 * Cρ * CvarK) * Y * L ^ (-A) := by
    refine herr_abel.trans ?_; have hRnn : (0 : ℝ) ≤ Cρ * (2 * Y) * Real.exp (-8 * Real.log (2 * Y) ^ (1 / 3 : ℝ)) := by have := hCρpos.le; positivity
    have h1 : (|fE M| + ∑ i ∈ Finset.Ico N M, |fE (i + 1) - fE i|) *
        (Cρ * (2 * Y) * Real.exp (-8 * Real.log (2 * Y) ^ (1 / 3 : ℝ)))
        ≤ (CvarK * T) * (Cρ * (2 * Y) * Real.exp (-8 * Real.log (2 * Y) ^ (1 / 3 : ℝ))) :=
      mul_le_mul_of_nonneg_right hfE_var hRnn
    have h2 : (CvarK * T) * (Cρ * (2 * Y) * Real.exp (-8 * Real.log (2 * Y) ^ (1 / 3 : ℝ)))
        = CvarK * ((Cρ * (2 * Y)) * (T * Real.exp (-8 * Real.log (2 * Y) ^ (1 / 3 : ℝ)))) := by ring
    have h3 : CvarK * ((Cρ * (2 * Y)) * (T * Real.exp (-8 * Real.log (2 * Y) ^ (1 / 3 : ℝ))))
        ≤ CvarK * ((Cρ * (2 * Y)) * L ^ (-A)) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [CvarK]; positivity); apply mul_le_mul_of_nonneg_left hExpT; have := hCρpos.le; positivity
    have h4 : CvarK * ((Cρ * (2 * Y)) * L ^ (-A)) = (2 * Cρ * CvarK) * Y * L ^ (-A) := by ring
    calc _ ≤ (CvarK * T) * (Cρ * (2 * Y) * Real.exp (-8 * Real.log (2 * Y) ^ (1 / 3 : ℝ))) := h1
      _ = CvarK * ((Cρ * (2 * Y)) * (T * Real.exp (-8 * Real.log (2 * Y) ^ (1 / 3 : ℝ)))) := h2
      _ ≤ CvarK * ((Cρ * (2 * Y)) * L ^ (-A)) := h3
      _ = (2 * Cρ * CvarK) * Y * L ^ (-A) := h4
  have hSR_eq : ∑ m ∈ rightInterval ε x,
      (v / D x m) * upperRough m (Y ^ upperC4 ε) * Kf m =
      ∑ m ∈ Finset.Ioc N M, fM m * Kf m + ∑ m ∈ Finset.Ioc N M, fE m * e m := by
    rw [hJeq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (by have := (Finset.mem_Ioc.mp hm).1; omega); have hrough : upperRough m (Y ^ upperC4 ε) = Task308.roughIndicator m Z := (by rw [upperRough_eq_roughIndicator_b1u23 m hm1 (Y ^ upperC4 ε), ← hZdef]); dsimp [fM, fE, e, dens]; rw [hrough]; ring
  rw [hSR_eq]; have hLnn : 0 ≤ Y * L ^ (-A) := by have hL0 : 0 ≤ L := hLpos.le; positivity
  calc |∑ m ∈ Finset.Ioc N M, fM m * Kf m + ∑ m ∈ Finset.Ioc N M, fE m * e m|
      ≤ |∑ m ∈ Finset.Ioc N M, fM m * Kf m| + |∑ m ∈ Finset.Ioc N M, fE m * e m| := abs_add_le _ _
    _ ≤ (1000000000 * CvarOut) * Y * L ^ (-A) + (2 * Cρ * CvarK) * Y * L ^ (-A) :=
        add_le_add hmain_bound herr_bound
    _ = (1000000000 * CvarOut + 2 * Cρ * CvarK) * (Y * L ^ (-A)) := by ring
    _ ≤ Cbnd * (Y * L ^ (-A)) := by apply mul_le_mul_of_nonneg_right _ hLnn; dsimp [Cbnd]; linarith
    _ ≤ (Xmax + Cbnd + 1) * (Y * L ^ (-A)) := by apply mul_le_mul_of_nonneg_right _ hLnn; have hX1 : (0 : ℝ) ≤ Xmax + 1 := (by dsimp [Xmax]; linarith [hXh1, Real.exp_pos 1000, Real.exp_pos Xe1, Real.exp_pos Xe2]); linarith
    _ = (Xmax + Cbnd + 1) * Y * L ^ (-A) := by ring
private theorem buchstab_dens_abs_b1u23 {ω : ℝ → ℝ} (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω) (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) {p n : ℕ} (hp2 : 2 ≤ p) (hlogp1 : 1 ≤ Real.log (p : ℝ)) (hn1 : 1 ≤ n) : |ω (Real.log (n : ℝ) / Real.log (p : ℝ)) / Real.log (p : ℝ)| ≤ 1 := by
  have hppos : 0 < (p : ℝ) := (by exact_mod_cast (by omega : 0 < p)); have hnp : 0 < (n : ℝ) := (by exact_mod_cast (by omega : 0 < n)); have hlogp_pos : 0 < Real.log (p : ℝ) := (by linarith); by_cases h : n < p
  · have hu : Real.log (n : ℝ) / Real.log (p : ℝ) < 1 := by
      rw [div_lt_one hlogp_pos]; exact Real.log_lt_log hnp (by exact_mod_cast h)
    rw [hz _ hu, zero_div, abs_zero]; norm_num
  · have hnge : p ≤ n := by omega
    have hlogpn : Real.log (p : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hppos (by exact_mod_cast hnge)
    have hu : 1 ≤ Real.log (n : ℝ) / Real.log (p : ℝ) := (by rw [le_div_iff₀ hlogp_pos, one_mul]; exact hlogpn); have hb := LeanLab.BHP1997.LowerShortC165.buchstab_bounds hω hu; have hωabs : |ω (Real.log (n : ℝ) / Real.log (p : ℝ))| ≤ 1 := (by rw [abs_of_nonneg (by linarith [hb.1])]; exact hb.2); rw [abs_div, abs_of_pos hlogp_pos]
    calc |ω (Real.log (n : ℝ) / Real.log (p : ℝ))| / Real.log (p : ℝ)
        ≤ 1 / Real.log (p : ℝ) := div_le_div_of_nonneg_right hωabs hlogp_pos.le
      _ ≤ 1 := by rw [div_le_one hlogp_pos]; exact hlogp1
private theorem buchstab_dens_var_b1u23 {ω : ℝ → ℝ} (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω) (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) {p : ℕ} (hp2 : 2 ≤ p) (hlogp1 : 1 ≤ Real.log (p : ℝ)) {a b : ℕ} (ha1 : 1 ≤ a) (hab : a ≤ b) (hlogb : Real.log (b : ℝ) ≤ 10 * Real.log (p : ℝ)) : ∑ n ∈ Finset.Ico a b, |ω (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (p : ℝ)) / Real.log (p : ℝ) - ω (Real.log (n : ℝ) / Real.log (p : ℝ)) / Real.log (p : ℝ)| ≤ 12 := by
  have hppos : 0 < (p : ℝ) := (by exact_mod_cast (by omega : 0 < p)); have hlogp_pos : 0 < Real.log (p : ℝ) := by linarith
  have hpoint : ∀ n : ℕ, 1 ≤ n →
      |ω (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (p : ℝ)) / Real.log (p : ℝ) -
        ω (Real.log (n : ℝ) / Real.log (p : ℝ)) / Real.log (p : ℝ)| ≤
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
            (Real.log (p : ℝ) * Real.log (p : ℝ)) +
          (if n + 1 = p then 1 / Real.log (p : ℝ) else 0) := by
    intro n hn1; have hnpos : (0 : ℝ) < (n : ℝ) := (by exact_mod_cast (by omega : 0 < n)); have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := (by push_cast; ring); have hlogdiff_nonneg : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := (by rw [hcast]; exact sub_nonneg.mpr (Real.log_le_log hnpos (by linarith))); let u1 : ℝ := Real.log (n : ℝ) / Real.log (p : ℝ); let u2 : ℝ := Real.log ((n + 1 : ℕ) : ℝ) / Real.log (p : ℝ)
    have hdens_eq : |ω u2 / Real.log (p : ℝ) - ω u1 / Real.log (p : ℝ)| =
        |ω u2 - ω u1| / Real.log (p : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos hlogp_pos]
    by_cases hcase : n + 1 < p
    · have hu1 : u1 < 1 := by
        dsimp [u1]; rw [div_lt_one hlogp_pos]; exact Real.log_lt_log hnpos (by exact_mod_cast (by omega : n < p))
      have hu2 : u2 < 1 := (by dsimp [u2]; rw [div_lt_one hlogp_pos]; exact Real.log_lt_log (by exact_mod_cast (by omega : 0 < n + 1)) (by exact_mod_cast hcase)); have hzero : |ω u2 - ω u1| / Real.log (p : ℝ) = 0 := (by rw [hz u2 hu2, hz u1 hu1, sub_zero, abs_zero, zero_div]); rw [hdens_eq, hzero]
      have h1 : 0 ≤ (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
          (Real.log (p : ℝ) * Real.log (p : ℝ)) :=
        div_nonneg hlogdiff_nonneg (mul_nonneg hlogp_pos.le hlogp_pos.le)
      have h2 : 0 ≤ (if n + 1 = p then (1 : ℝ) / Real.log (p : ℝ) else 0) := by
        split_ifs <;> positivity
      linarith
    · by_cases hpeq : n + 1 = p
      · have hnlt : n < p := by omega
        have hu1 : u1 < 1 := (by dsimp [u1]; rw [div_lt_one hlogp_pos]; exact Real.log_lt_log hnpos (by exact_mod_cast hnlt)); have hu2 : u2 = 1 := (by dsimp [u2]; rw [hpeq]; exact div_self hlogp_pos.ne'); have hω1 : ω 1 = 1 := (by have := hω.2.1 1 (le_refl 1) (by norm_num); simpa using this); have hL : |ω u2 - ω u1| / Real.log (p : ℝ) = 1 / Real.log (p : ℝ) := (by rw [hu2, hz u1 hu1, hω1, sub_zero, abs_one]); rw [hdens_eq, hL]
        have hif : (if n + 1 = p then (1 : ℝ) / Real.log (p : ℝ) else 0) =
            1 / Real.log (p : ℝ) := by simp [hpeq]
        have h1 : 0 ≤ (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
            (Real.log (p : ℝ) * Real.log (p : ℝ)) :=
          div_nonneg hlogdiff_nonneg (mul_nonneg hlogp_pos.le hlogp_pos.le)
        rw [hif]; linarith
      · have hnp : p ≤ n := by omega
        have hu1 : 1 ≤ u1 := (by dsimp [u1]; rw [le_div_iff₀ hlogp_pos, one_mul]; exact Real.log_le_log hppos (by exact_mod_cast hnp)); have hu2 : 1 ≤ u2 := by dsimp [u2]; rw [le_div_iff₀ hlogp_pos, one_mul]; exact Real.log_le_log hppos (by exact_mod_cast (by omega : p ≤ n + 1))
        have hωd : |ω u2 - ω u1| ≤ |u2 - u1| :=
          LeanLab.BHP1997.LowerShortC165.buchstab_lipschitz_abs hω hz hu2 hu1
        have hsub : u2 - u1 =
            (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log (p : ℝ) := by
          dsimp [u1, u2]; field_simp [hlogp_pos.ne']; try ring
        have h1 : |ω u2 - ω u1| / Real.log (p : ℝ) ≤
            (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
              (Real.log (p : ℝ) * Real.log (p : ℝ)) := by
          calc |ω u2 - ω u1| / Real.log (p : ℝ) ≤ |u2 - u1| / Real.log (p : ℝ) :=
                div_le_div_of_nonneg_right hωd hlogp_pos.le
            _ = |(Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log (p : ℝ)| /
                  Real.log (p : ℝ) := by rw [hsub]
            _ = _ := by rw [abs_div, abs_of_pos hlogp_pos, abs_of_nonneg hlogdiff_nonneg]; field_simp [hlogp_pos.ne']; try ring
        have hif : (if n + 1 = p then (1 : ℝ) / Real.log (p : ℝ) else 0) = 0 := (by simp [hpeq]); rw [hdens_eq, hif, add_zero]; exact h1
  have hstep := Finset.sum_le_sum (s := Finset.Ico a b)
    (fun n hn => hpoint n (le_trans ha1 (Finset.mem_Ico.mp hn).1))
  have htele : ∑ n ∈ Finset.Ico a b,
      (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) =
      Real.log (b : ℝ) - Real.log (a : ℝ) := by
    have h := sum_Ico_telescope_b1u23 (fun n : ℕ => -Real.log (n : ℝ)) a (b - a)
    have hb' : a + (b - a) = b := (by omega); rw [hb'] at h
    calc ∑ k ∈ Finset.Ico a b, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))
        = ∑ k ∈ Finset.Ico a b,
            ((-Real.log (k : ℝ)) - (-Real.log ((k + 1 : ℕ) : ℝ))) := by
            refine Finset.sum_congr rfl fun k hk => ?_; ring
      _ = -Real.log (a : ℝ) - (-Real.log (b : ℝ)) := h
      _ = Real.log (b : ℝ) - Real.log (a : ℝ) := by ring
  have hlogb_nonneg : 0 ≤ Real.log (b : ℝ) := (by have : (1 : ℝ) ≤ (b : ℝ) := (by exact_mod_cast le_trans ha1 hab); exact Real.log_nonneg this); have hloga_nonneg : 0 ≤ Real.log (a : ℝ) := by have : (1 : ℝ) ≤ (a : ℝ) := (by exact_mod_cast ha1); exact Real.log_nonneg this
  have hterm1 : ∑ n ∈ Finset.Ico a b,
      ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
        (Real.log (p : ℝ) * Real.log (p : ℝ))) ≤ 10 := by
    rw [← Finset.sum_div, htele]; have hdenpos : 0 < Real.log (p : ℝ) * Real.log (p : ℝ) := mul_pos hlogp_pos hlogp_pos
    calc (Real.log (b : ℝ) - Real.log (a : ℝ)) /
          (Real.log (p : ℝ) * Real.log (p : ℝ))
        ≤ Real.log (b : ℝ) / (Real.log (p : ℝ) * Real.log (p : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) hdenpos.le
      _ ≤ (10 * Real.log (p : ℝ)) / (Real.log (p : ℝ) * Real.log (p : ℝ)) :=
          div_le_div_of_nonneg_right hlogb hdenpos.le
      _ = 10 / Real.log (p : ℝ) := by field_simp [hlogp_pos.ne']
      _ ≤ 10 := by rw [div_le_iff₀ hlogp_pos]; linarith [hlogp1]
  have hind : ∑ n ∈ Finset.Ico a b,
      (if n + 1 = p then (1 : ℝ) / Real.log (p : ℝ) else 0) ≤ 1 := by
    have hcond : ∀ n : ℕ, (n + 1 = p) ↔ (n = p - 1) := fun n => by omega
    simp_rw [hcond]; rw [Finset.sum_ite_eq']; split_ifs
    · have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hlogp1; simpa using h
    · norm_num
  have hsplit := Finset.sum_add_distrib (s := Finset.Ico a b)
    (f := fun n => (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
      (Real.log (p : ℝ) * Real.log (p : ℝ)))
    (g := fun n => if n + 1 = p then (1 : ℝ) / Real.log (p : ℝ) else 0)
  linarith [hstep, hsplit, hterm1, hind]
private theorem nat_div_mul_lower_b1u23 {n d : ℕ} (hd : 0 < d) : (n : ℝ) - (d : ℝ) ≤ (d : ℝ) * ((n / d : ℕ) : ℝ) := by have h := Nat.div_add_mod n d; have hR : (d : ℝ) * ((n / d : ℕ) : ℝ) + ((n % d : ℕ) : ℝ) = (n : ℝ) := (by exact_mod_cast h); have hlt : ((n % d : ℕ) : ℝ) < (d : ℝ) := (by exact_mod_cast Nat.mod_lt n hd); linarith
private theorem nat_div_mul_upper_b1u23 {n d : ℕ} (hd : 0 < d) : (d : ℝ) * ((n / d : ℕ) : ℝ) ≤ (n : ℝ) := by have h := Nat.div_add_mod n d; have hR : (d : ℝ) * ((n / d : ℕ) : ℝ) + ((n % d : ℕ) : ℝ) = (n : ℝ) := (by exact_mod_cast h); have hnn : (0 : ℝ) ≤ ((n % d : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
private theorem deleted_part_bound_b1u23 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ} (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x, |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) {A : ℝ} (hA : 0 < A) : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ∀ y : ℝ, 9 * x ^ (11 / 20 + ε) / 4 ≤ y → y ≤ 3 * x ^ (11 / 20 + ε) → |∑ m ∈ rightInterval ε x, (v / D x m) * (upperK ε (x ^ (11 / 20 + ε)) m - upperKept ε (x ^ (11 / 20 + ε)) m) * (Real.sqrt (y / (m : ℝ)) * (Real.sin (Real.exp (Real.log x ^ (1 / 3 : ℝ)) * Real.log (y / (m : ℝ))) / Real.log (y / (m : ℝ))))| ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨ω, hω, hz⟩ := LeanLab.BHP1997.Task308.buchstab_model_exists; obtain ⟨Cρ, hCρpos, hρ⟩ := rough_interval_density_exp_b1u23 ω hω hz
    (c := 1 / 8) (N := 8) (by norm_num) (by norm_num)
  obtain ⟨Xe1, hXe1, hexp1⟩ := exp_neg_cuberoot_le_rpow_neg_b1u23 (c := 1) (B := A + 3)
    (by norm_num) (by linarith)
  obtain ⟨Xh, hXh1, hHb⟩ := Hb_eventual_b1u23 hε hε8 ((max Cρ 1) ^ 5) (by positivity); let CvarIn : ℝ := 16 * (|v| / c) + 2 * (|v| * |K| / c ^ 2) + 1; let CvarK : ℝ := 400000 * (|v| / c) + 200 * (|v| * |K| / c ^ 2) + 1; let Cper : ℝ := 1000000000 * CvarIn + 2 * Cρ * CvarK + 1; let Cbnd : ℝ := 27 * Cper + 1; let Xmax : ℝ := Xh + Real.exp 1000 + Real.exp Xe1 + 1; have hCbnd0 : 0 ≤ Cbnd := by dsimp [Cbnd, Cper, CvarIn, CvarK]; positivity
  refine ⟨Xmax + Cbnd + 1, fun x hx q hq1 hqQ y hy1 hy2 => ?_⟩
  have hXmax_le : Xmax ≤ x := (by linarith); have hXh_le : Xh ≤ x := (by have h1 : Xh ≤ Xmax := (by dsimp [Xmax]; linarith [Real.exp_pos 1000, Real.exp_pos Xe1]); linarith); have hExp1000 : Real.exp 1000 ≤ x := (by have h1 : Real.exp 1000 ≤ Xmax := (by dsimp [Xmax]; linarith [hXh1, Real.exp_pos Xe1]); linarith); have hExpE1 : Real.exp Xe1 ≤ x := (by have h1 : Real.exp Xe1 ≤ Xmax := (by dsimp [Xmax]; linarith [hXh1, Real.exp_pos 1000]); linarith); have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1000) hExp1000; have hx1 : 1 ≤ x := (by have h2000 : (1 : ℝ) ≤ Real.exp 1000 := (by have := Real.add_one_le_exp (1000 : ℝ); linarith); linarith); set L : ℝ := Real.log x with hLdef; have hL1000 : (1000 : ℝ) ≤ L := (Real.le_log_iff_exp_le hxpos).mpr hExp1000; have hLpos : 0 < L := (by linarith); have hL1ge : (1 : ℝ) ≤ L := (by linarith); have hL_le1 : Xe1 ≤ L := (Real.le_log_iff_exp_le hxpos).mpr hExpE1; set Y : ℝ := x ^ (11 / 20 + ε) with hYdef; set T : ℝ := Real.exp (L ^ (1 / 3 : ℝ)) with hTdef; set N : ℕ := ⌊Y⌋₊ with hNdef; set M : ℕ := ⌊2 * Y⌋₊ with hMdef; set Z : ℕ := ⌈Y ^ upperC4 ε⌉₊ with hZdef; have hHbf := hHb x hXh_le; simp only [← hLdef, ← hYdef, ← hTdef, ← hNdef, ← hMdef, ← hZdef] at hHbf; obtain ⟨hY4, hCd2Y, hZge, hQlt, hT0le, hNge, hNleY, hMle, hNM, hM8N, hZpos, hZlog⟩ := hHbf; have hYpos : 0 < Y := Real.rpow_pos_of_pos hxpos _; have hY1 : 1 ≤ Y := (by linarith); have hY2 : 2 ≤ Y := (by linarith); have hYlog : Real.log Y = (11 / 20 + ε) * L := (by rw [hYdef, hLdef, Real.log_rpow hxpos]); have hlogY550 : (550 : ℝ) ≤ Real.log Y := (by rw [hYlog]; nlinarith [hL1000, hε.le]); have hTpos : 0 < T := Real.exp_pos _; have hTge1 : 1 ≤ T := (by rw [hTdef]; have h0 : (0 : ℝ) ≤ L ^ (1 / 3 : ℝ) := Real.rpow_nonneg hLpos.le _; have := Real.exp_le_exp.mpr h0; simpa using this); have hlogZpos : 0 < Real.log (Z : ℝ) := (by linarith [hZlog, hL1000]); have hlogZ1 : 1 ≤ Real.log (Z : ℝ) := (by linarith [hZlog, hL1000]); have hNposR : (0 : ℝ) < (N : ℝ) := (by have : (0 : ℝ) < (3 / 4 : ℝ) * Y := (by positivity); linarith [hNge]); have hNpos : 0 < N := (by exact_mod_cast hNposR); have hMposR : (0 : ℝ) < (M : ℝ) := (by have h1 : (0 : ℝ) < (N : ℝ) := hNposR; have h2 : (N : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hNM); linarith); have hMpos : 0 < M := (by exact_mod_cast hMposR); have hN_lt_M : N < M := (by have h2N : 2 * N ≤ M := (by apply Nat.le_floor; have := mul_le_mul_of_nonneg_left hNleY (by norm_num : (0 : ℝ) ≤ 2); simpa using this); omega); have hM8Nn : M ≤ 8 * N := (by exact_mod_cast hM8N); have hJeq : rightInterval ε x = Finset.Ioc N M := (by unfold rightInterval; rw [← hYdef, ← hNdef, ← hMdef]); have hgrid := upper_grid_parameters hε.le hε8; have hc4hi : upperC4 ε ≤ 106252 / 400000 := le_of_lt hgrid.2.1; have hc4half : upperC4 ε ≤ (1 / 2 : ℝ) := (by have h : (106252 / 400000 : ℝ) ≤ 1 / 2 := (by norm_num); linarith); have hc4quarter : (1 / 4 : ℝ) ≤ upperC4 ε := (by have hlo : (26562249 / 10 ^ 8 : ℝ) ≤ upperC4 ε := hgrid.2.2.2.2.1; have h : (1 / 4 : ℝ) ≤ 26562249 / 10 ^ 8 := (by norm_num); linarith); have hc1ge : (1 / 9 : ℝ) ≤ upperC1 ε := upperC1_ge hε8; have hYc4_le_Z : Y ^ upperC4 ε ≤ (Z : ℝ) := by rw [hZdef]; exact Nat.le_ceil _
  have hYc4_le_half : Y ^ upperC4 ε ≤ Y ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY1 hc4half
  have hsqrtge2 : (2 : ℝ) ≤ Real.sqrt Y := by have h : (2 : ℝ) ^ 2 ≤ Y := (by norm_num; linarith); have := (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 2) hYpos.le).mpr h; simpa using this
  have hhalf_le : Y ^ (1 / 2 : ℝ) ≤ (3 / 4) * Y := by
    rw [← Real.sqrt_eq_rpow Y]; have hsq := Real.mul_self_sqrt hYpos.le
    have hprod : 0 ≤ Real.sqrt Y * (Real.sqrt Y - 4 / 3) :=
      mul_nonneg (by linarith) (by linarith)
    have hlin : Real.sqrt Y * (Real.sqrt Y - 4 / 3) =
        Real.sqrt Y * Real.sqrt Y - (4 / 3) * Real.sqrt Y := by ring
    have h43 : (4 / 3) * Real.sqrt Y ≤ Y := (by linarith [hprod, hlin, hsq]); linarith [h43]
  have hYc4_le_N : Y ^ upperC4 ε ≤ (N : ℝ) :=
    le_trans (le_trans hYc4_le_half hhalf_le) hNge
  have hZleN_nat : Z ≤ N := (by rw [hZdef]; exact (Nat.ceil_le).mpr hYc4_le_N); have hZleN : (Z : ℝ) ≤ (N : ℝ) := (by exact_mod_cast hZleN_nat); have hY15 : Y ^ (1 / 5 : ℝ) = Real.exp (Real.log Y / 5) := by rw [Real.rpow_def_of_pos hYpos]; congr 1; ring
  have hY15_ge8 : (8 : ℝ) ≤ Y ^ (1 / 5 : ℝ) := by
    rw [hY15]
    have hExp : Real.exp (110 : ℝ) ≤ Real.exp (Real.log Y / 5) :=
      Real.exp_le_exp.mpr (by linarith)
    have h110 : (8 : ℝ) ≤ Real.exp 110 := (by have := Real.add_one_le_exp (110 : ℝ); linarith); linarith
  have hCρ_le_2Y15 : Cρ ≤ 2 * Y ^ (1 / 5 : ℝ) := by
    have hmax1 : (1 : ℝ) ≤ max Cρ 1 := le_max_right _ _; have hmax0 : (0 : ℝ) ≤ max Cρ 1 := le_trans zero_le_one hmax1; have hCρmax : Cρ ≤ max Cρ 1 := le_max_left _ _
    have hpow1 : max Cρ 1 ≤ (max Cρ 1) ^ 5 := by
      calc max Cρ 1 = (max Cρ 1) ^ 1 := by ring
        _ ≤ (max Cρ 1) ^ 5 := pow_le_pow_right₀ hmax1 (by norm_num)
    have hle2Y : Cρ ≤ 2 * Y := le_trans (le_trans hCρmax hpow1) hCd2Y
    have h5 : ((max Cρ 1) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) ≤ (2 * Y) ^ (1 / 5 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hCd2Y (by norm_num)
    have hLHS : ((max Cρ 1) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) = max Cρ 1 := (by rw [← Real.rpow_natCast (max Cρ 1) 5, ← Real.rpow_mul hmax0]; norm_num); rw [hLHS] at h5
    have hsplit : (2 * Y) ^ (1 / 5 : ℝ) = (2 : ℝ) ^ (1 / 5 : ℝ) * Y ^ (1 / 5 : ℝ) :=
      Real.mul_rpow (by norm_num) hYpos.le
    have h2le : (2 : ℝ) ^ (1 / 5 : ℝ) ≤ 2 := by
      conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    calc Cρ ≤ max Cρ 1 := hCρmax
      _ ≤ (2 * Y) ^ (1 / 5 : ℝ) := h5
      _ = (2 : ℝ) ^ (1 / 5 : ℝ) * Y ^ (1 / 5 : ℝ) := hsplit
      _ ≤ 2 * Y ^ (1 / 5 : ℝ) := mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hYpos.le _)
  have hlogZ_le_2L : Real.log (Z : ℝ) ≤ 2 * L := by
    have hc4_le1 : upperC4 ε ≤ 1 := (by linarith [hc4half]); have hYc4_leY : Y ^ upperC4 ε ≤ Y := (by have h := Real.rpow_le_rpow_of_exponent_le hY1 hc4_le1; rwa [Real.rpow_one] at h); have hZle2Y : (Z : ℝ) ≤ 2 * Y := (by have hlt := Nat.ceil_lt_add_one (Real.rpow_nonneg hYpos.le (upperC4 ε)); rw [← hZdef] at hlt; linarith); have hlog_le := Real.log_le_log hZpos hZle2Y
    have hlog2Y : Real.log (2 * Y) = Real.log 2 + Real.log Y :=
      Real.log_mul (by norm_num) hYpos.ne'
    have hlogY_leL : Real.log Y ≤ L := by
      rw [hYlog]; have hpoly : (11 / 20 + ε : ℝ) ≤ 1 := by linarith [hε8]
      calc (11 / 20 + ε) * L ≤ 1 * L := mul_le_mul_of_nonneg_right hpoly hLpos.le
        _ = L := one_mul L
    have hlog2le : Real.log 2 ≤ L := (by have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith [hL1000]); linarith
  have hlogZ3 : (1 + Real.log (Z : ℝ)) ^ 3 ≤ 27 * L ^ 3 := by
    have hle : 1 + Real.log (Z : ℝ) ≤ 3 * L := (by linarith); have h0 : 0 ≤ 1 + Real.log (Z : ℝ) := by linarith [hlogZpos]
    calc (1 + Real.log (Z : ℝ)) ^ 3 ≤ (3 * L) ^ 3 := pow_le_pow_left₀ h0 hle 3
      _ = 27 * L ^ 3 := by ring
  have hcut : ∀ p : ℕ, (p : ℝ) < Y ^ upperC4 ε → p ≤ Z := (by intro p hp; have h1 : (p : ℝ) < (Z : ℝ) := lt_of_lt_of_le hp hYc4_le_Z; have h2 : p < Z := (by exact_mod_cast h1); omega); let Tset : Finset ((_ : ℕ) × (_ : ℕ) × ℕ) := upperDeletedTriples ε Y Z
  let dd : ((_ : ℕ) × (_ : ℕ) × ℕ) → ℕ := fun p => p.1 * p.2.1 * p.2.2
  have hrecip : ∑ p ∈ Tset, (1 / (dd p : ℝ)) ≤ (1 + Real.log (Z : ℝ)) ^ 3 := by
    let full : Finset ((_ : ℕ) × (_ : ℕ) × ℕ) :=
      (Finset.Icc 1 Z).sigma fun _ => (Finset.Icc 1 Z).sigma fun _ => Finset.Icc 1 Z
    have hsub : Tset ⊆ full := fun p hp => (Finset.mem_filter.mp hp).1
    have hfullnonneg : ∀ p ∈ full, 0 ≤ 1 / (dd p : ℝ) := (by intro p hp; have hp' : p.1 ∈ Finset.Icc 1 Z ∧ p.2.1 ∈ Finset.Icc 1 Z ∧ p.2.2 ∈ Finset.Icc 1 Z := (by simpa [full, Finset.mem_sigma] using hp); have a1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hp'.1).1; have a2 : 1 ≤ p.2.1 := (Finset.mem_Icc.mp hp'.2.1).1; have a3 : 1 ≤ p.2.2 := (Finset.mem_Icc.mp hp'.2.2).1; have hpos2 : 0 < p.1 * p.2.1 := Nat.mul_pos (by omega) (by omega); have hpos3 : 0 < dd p := (by dsimp [dd]; exact Nat.mul_pos hpos2 (by omega)); have hposR : (0 : ℝ) < (dd p : ℝ) := (by exact_mod_cast hpos3); positivity); have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p hp _ => hfullnonneg p hp)
    have hfullsum : ∑ p ∈ full, (1 / (dd p : ℝ)) =
        ∑ o1 ∈ Finset.Icc 1 Z, ∑ o2 ∈ Finset.Icc 1 Z, ∑ o3 ∈ Finset.Icc 1 Z,
          1 / ((o1 : ℝ) * (o2 : ℝ) * (o3 : ℝ)) := by
      simp only [full, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun o1 _ => Finset.sum_congr rfl fun o2 _ =>
        Finset.sum_congr rfl fun o3 _ => ?_
      dsimp [dd]; push_cast; ring
    calc ∑ p ∈ Tset, (1 / (dd p : ℝ)) ≤ ∑ p ∈ full, (1 / (dd p : ℝ)) := hle
      _ = _ := hfullsum
      _ ≤ (1 + Real.log (Z : ℝ)) ^ 3 :=
          LeanLab.BHP1997.LowerShortC165.four_triple_reciprocal Z
  have hdel_eq : ∀ m : ℕ, m ≠ 0 → upperK ε Y m - upperKept ε Y m =
      ∑ p ∈ Tset,
        if dd p ∣ m then Task308.roughIndicator (m / dd p) p.2.2 else 0 := by
    intro m hm; have := upper_deleted_eq_rough_family ε Y hm hcut; simpa only [Tset, dd] using this
  let Kf : ℕ → ℝ := fun m => Real.sqrt (y / (m : ℝ)) *
    (Real.sin (T * Real.log (y / (m : ℝ))) / Real.log (y / (m : ℝ)))
  have hSD_eq : ∑ m ∈ rightInterval ε x,
        (v / D x m) * (upperK ε Y m - upperKept ε Y m) * Kf m =
      ∑ p ∈ Tset, ∑ n ∈ Finset.Ioc (N / dd p) (M / dd p),
        (v / D x (dd p * n)) * Task308.roughIndicator n p.2.2 * Kf (dd p * n) := by
    rw [hJeq]
    have hstep1 : ∀ m ∈ Finset.Ioc N M,
        (v / D x m) * (upperK ε Y m - upperKept ε Y m) * Kf m =
        ∑ p ∈ Tset, if dd p ∣ m then
          (v / D x m) * Task308.roughIndicator (m / dd p) p.2.2 * Kf m else 0 := by
      intro m hm; have hm0 : m ≠ 0 := (by have h1 := (Finset.mem_Ioc.mp hm).1; omega); rw [hdel_eq m hm0, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hd : dd p ∣ m <;> simp [hd, mul_assoc]
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hprop := (Finset.mem_filter.mp hp).2; have hpri1 : p.1.Prime := hprop.1; have hpri2 : p.2.1.Prime := hprop.2.1; have hpri3 : p.2.2.Prime := hprop.2.2.1
    have hd1 : 1 ≤ dd p := by
      have hpos : 0 < dd p :=
        Nat.mul_pos (Nat.mul_pos hpri1.pos hpri2.pos) hpri3.pos
      omega
    rw [LeanLab.BHP1997.LowerShortC165.four_density_dvd_reindex hd1 N M
      (fun m => (v / D x m) * Task308.roughIndicator (m / dd p) p.2.2 * Kf m)]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hdiv : (dd p * n) / dd p = n := (by have hdpos : 0 < dd p := (by omega); exact Nat.mul_div_cancel_left n hdpos); simp only [hdiv]
  have hinner : ∀ p ∈ Tset,
      |∑ n ∈ Finset.Ioc (N / dd p) (M / dd p),
          (v / D x (dd p * n)) * Task308.roughIndicator n p.2.2 * Kf (dd p * n)|
        ≤ Cper * (Y / (dd p : ℝ)) * L ^ (-(A + 3)) := by
    intro p hp
    obtain ⟨hpfull, hpri1, hpri2, hpri3, hlow3, h32, h21, h1hi, hdelp⟩ :=
      Finset.mem_filter.mp hp
    set d : ℕ := dd p with hddef; set A0 : ℕ := N / d with hA0def; set B0 : ℕ := M / d with hB0def; set p3 : ℕ := p.2.2 with hp3def; have hd_pos : 0 < d := (by rw [hddef]; dsimp [dd]; exact Nat.mul_pos (Nat.mul_pos hpri1.pos hpri2.pos) hpri3.pos); have hdRpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hd_le : (d : ℝ) ≤ Y ^ (4 / 5 : ℝ) := by
      rw [hddef]; dsimp [dd]; have h23 : (p.2.1 : ℝ) * (p.2.2 : ℝ) ≤ (p.1 : ℝ) * (p.1 : ℝ) := by have hp2le : (p.2.2 : ℝ) ≤ (p.2.1 : ℝ) := (by exact_mod_cast (le_of_lt h32)); have hp1le : (p.2.1 : ℝ) ≤ (p.1 : ℝ) := (by exact_mod_cast (le_of_lt h21)); have hp3le1 : (p.2.2 : ℝ) ≤ (p.1 : ℝ) := le_trans hp2le hp1le; exact mul_le_mul hp1le hp3le1 (Nat.cast_nonneg (p.2.2 : ℕ)) (Nat.cast_nonneg (p.1 : ℕ))
      have h123 : (p.1 : ℝ) * ((p.2.1 : ℝ) * (p.2.2 : ℝ)) ≤
          (p.1 : ℝ) * ((p.1 : ℝ) * (p.1 : ℝ)) :=
        mul_le_mul_of_nonneg_left h23 (Nat.cast_nonneg (p.1 : ℕ))
      have hprod : (p.1 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ) ≤ (p.1 : ℝ) ^ 3 := by
        calc (p.1 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ) =
              (p.1 : ℝ) * ((p.2.1 : ℝ) * (p.2.2 : ℝ)) := by ring
          _ ≤ (p.1 : ℝ) * ((p.1 : ℝ) * (p.1 : ℝ)) := h123
          _ = (p.1 : ℝ) ^ 3 := by ring
      have hpow : (p.1 : ℝ) ^ 3 ≤ Y ^ (3 * upperC4 ε) := by
        calc (p.1 : ℝ) ^ 3 ≤ (Y ^ upperC4 ε) ^ 3 :=
              pow_le_pow_left₀ (Nat.cast_nonneg (p.1 : ℕ)) (le_of_lt h1hi) 3
          _ = Y ^ (3 * upperC4 ε) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; congr 1; ring
      have hexp_le : 3 * upperC4 ε ≤ (4 / 5 : ℝ) := by
        have h1 : 3 * upperC4 ε ≤ 3 * (106252 / 400000 : ℝ) :=
          mul_le_mul_of_nonneg_left hc4hi (by norm_num)
        have h2 : 3 * (106252 / 400000 : ℝ) ≤ 4 / 5 := (by norm_num); exact le_trans h1 h2
      have hYpow : Y ^ (3 * upperC4 ε) ≤ Y ^ (4 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY1 hexp_le
      push_cast; exact le_trans (le_trans hprod hpow) hYpow
    have hY45_le : Y ^ (4 / 5 : ℝ) ≤ Y / 8 := by
      have hmul : Y ^ (4 / 5 : ℝ) * Y ^ (1 / 5 : ℝ) = Y := by rw [← Real.rpow_add hYpos]; norm_num
      have h8 : Y ^ (4 / 5 : ℝ) * 8 ≤ Y ^ (4 / 5 : ℝ) * Y ^ (1 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_left hY15_ge8 (Real.rpow_nonneg hYpos.le _)
      rw [hmul] at h8; exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr (by simpa [mul_comm] using h8)
    have hd_le_Y : (d : ℝ) ≤ Y / 8 := le_trans hd_le hY45_le; have hdivA_lo : (N : ℝ) - (d : ℝ) ≤ (d : ℝ) * (A0 : ℝ) := (by have h := nat_div_mul_lower_b1u23 (n := N) (d := d) hd_pos; simpa only [← hA0def] using h); have hdivA_hi : (d : ℝ) * (A0 : ℝ) ≤ (N : ℝ) := (by have h := nat_div_mul_upper_b1u23 (n := N) (d := d) hd_pos; simpa only [← hA0def] using h); have hdivB_hi : (d : ℝ) * (B0 : ℝ) ≤ (M : ℝ) := (by have h := nat_div_mul_upper_b1u23 (n := M) (d := d) hd_pos; simpa only [← hB0def] using h); have hdivB_lo : (M : ℝ) - (d : ℝ) ≤ (d : ℝ) * (B0 : ℝ) := (by have h := nat_div_mul_lower_b1u23 (n := M) (d := d) hd_pos; simpa only [← hB0def] using h); have hYd_ge : Y ^ (1 / 5 : ℝ) ≤ Y / (d : ℝ) := (by rw [le_div_iff₀ hdRpos]; have h := mul_le_mul_of_nonneg_left hd_le (Real.rpow_nonneg hYpos.le (1 / 5 : ℝ)); have hmul : Y ^ (1 / 5 : ℝ) * Y ^ (4 / 5 : ℝ) = Y := (by rw [← Real.rpow_add hYpos]; norm_num); linarith); have hA0_ge_yd : Y / (2 * (d : ℝ)) ≤ (A0 : ℝ) := (by rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))]; have hYhalf : (1 / 2 : ℝ) * Y ≤ (N : ℝ) - (d : ℝ) := (by linarith [hNge, hd_le_Y]); nlinarith [hdivA_lo, hYhalf]); have hA0_ge_Y15 : (1 / 2) * Y ^ (1 / 5 : ℝ) ≤ (A0 : ℝ) := (by have h := mul_le_mul_of_nonneg_left hYd_ge (by norm_num : (0 : ℝ) ≤ 1 / 2); have heq : (1 / 2) * (Y / (d : ℝ)) = Y / (2 * (d : ℝ)) := (by field_simp [hdRpos.ne']; try ring); linarith [h, heq, hA0_ge_yd]); have hA0_ge2R : (2 : ℝ) ≤ (A0 : ℝ) := (by have := hA0_ge_Y15; nlinarith [hY15_ge8]); have hA0_ge2 : 2 ≤ A0 := (by exact_mod_cast hA0_ge2R); have hA0Rpos : (0 : ℝ) < (A0 : ℝ) := (by linarith); have hA0_pos : 0 < A0 := (by omega); have hB0_le_2Yd : (B0 : ℝ) ≤ (2 * Y) / (d : ℝ) := (by rw [le_div_iff₀ hdRpos]; nlinarith [hdivB_hi, hMle]); have hA0_lt_B0 : A0 < B0 := (by have hB0_lo : (M : ℝ) / (d : ℝ) - 1 ≤ (B0 : ℝ) := (by have heq : (M : ℝ) / (d : ℝ) - 1 = ((M : ℝ) - (d : ℝ)) / (d : ℝ) := (by field_simp [hdRpos.ne']; try ring); rw [heq]; rw [div_le_iff₀ hdRpos]; have h := hdivB_lo; nlinarith [hdivB_lo]); have hA0_up : (A0 : ℝ) ≤ (N : ℝ) / (d : ℝ) := (by rw [le_div_iff₀ hdRpos]; nlinarith [hdivA_hi]); have hMge2N : (2 : ℝ) * (N : ℝ) ≤ (M : ℝ) := (by have h2N : 2 * N ≤ M := (by apply Nat.le_floor; have := mul_le_mul_of_nonneg_left hNleY (by norm_num : (0 : ℝ) ≤ 2); simpa using this); exact_mod_cast h2N); have hNd_ge2 : (2 : ℝ) ≤ (N : ℝ) / (d : ℝ) := (by rw [le_div_iff₀ hdRpos]; nlinarith [hNge, hd_le_Y]); have hMdiv : (2 : ℝ) * ((N : ℝ) / (d : ℝ)) ≤ (M : ℝ) / (d : ℝ) := (by have heq : (2 : ℝ) * ((N : ℝ) / (d : ℝ)) = (2 * (N : ℝ)) / (d : ℝ) := (by ring); rw [heq]; exact div_le_div_of_nonneg_right hMge2N hdRpos.le); have hlt : (A0 : ℝ) < (B0 : ℝ) := (by linarith); exact_mod_cast hlt); have hA0_le_B0 : A0 ≤ B0 := le_of_lt hA0_lt_B0; have hB0_pos : 0 < B0 := lt_of_lt_of_le hA0_pos hA0_le_B0; have hB0Rpos : (0 : ℝ) < (B0 : ℝ) := (by exact_mod_cast hB0_pos); have hTA0 : T ≤ (A0 : ℝ) := (by linarith [hT0le, hA0_ge_Y15]); have hB0_le8 : B0 ≤ 8 * A0 := by have h1 : (2 * Y) / (d : ℝ) = 4 * (Y / (2 * (d : ℝ))) := (by field_simp [hdRpos.ne']; try ring); have hreal : (B0 : ℝ) ≤ 8 * (A0 : ℝ) := (by linarith [hB0_le_2Yd, h1, hA0_ge_yd]); exact_mod_cast hreal
    have hlo_d : (9 / 8 : ℝ) ≤ (y / (d : ℝ)) / (B0 : ℝ) := by
      rw [le_div_iff₀ hB0Rpos]
      have hy1d : (9 * Y / 4) / (d : ℝ) ≤ y / (d : ℝ) :=
        div_le_div_of_nonneg_right hy1 hdRpos.le
      have hmul : (9 / 8) * (B0 : ℝ) ≤ (9 / 8) * ((2 * Y) / (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hB0_le_2Yd (by norm_num)
      have heq : (9 / 8) * ((2 * Y) / (d : ℝ)) = (9 * Y / 4) / (d : ℝ) := (by field_simp [hdRpos.ne']; try ring); linarith [hmul, heq, hy1d]
    have hhi_d : (y / (d : ℝ)) / (A0 : ℝ) ≤ 16 := by
      rw [div_le_iff₀ hA0Rpos]
      have hy2d : y / (d : ℝ) ≤ (3 * Y) / (d : ℝ) :=
        div_le_div_of_nonneg_right hy2 hdRpos.le
      have h16 : (3 * Y) / (d : ℝ) ≤ 16 * (A0 : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hA0_ge_yd (by norm_num : (0 : ℝ) ≤ 16); have heq : (16 : ℝ) * (Y / (2 * (d : ℝ))) = (8 * Y) / (d : ℝ) := by field_simp [hdRpos.ne']; try ring
        have h3 : (3 * Y) / (d : ℝ) ≤ (8 * Y) / (d : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hdRpos.le
        linarith [h, heq, h3]
      linarith [hy2d, h16]
    let Kp : ℕ → ℝ := fun n => Real.sqrt ((y / (d : ℝ)) / (n : ℝ)) *
      (Real.sin (T * Real.log ((y / (d : ℝ)) / (n : ℝ))) /
        Real.log ((y / (d : ℝ)) / (n : ℝ)))
    have hKp_eq : ∀ n : ℕ, 1 ≤ n → Kp n = Kf (d * n) := by intro n hn; have hnRpos : (0 : ℝ) < (n : ℝ) := (by exact_mod_cast (by omega : 0 < n)); have harg : y / ((d * n : ℕ) : ℝ) = (y / (d : ℝ)) / (n : ℝ) := (by push_cast; field_simp [hdRpos.ne', hnRpos.ne']; try ring); dsimp [Kp, Kf]; rw [harg]
    have hKpsum : ∀ i, A0 ≤ i → i ≤ B0 →
        |∑ m ∈ Finset.Ioc A0 i, Kp m| ≤ 1000000000 * (A0 : ℝ) / T := by
      intro i hi1 hi2; exact phase_kernel_partial_sum_b1u23 (A := A0) (B := B0) (T := T)
        (y := y / (d : ℝ)) hA0_ge2 hA0_le_B0 hB0_le8 hTpos hTA0 hlo_d hhi_d i hi1 hi2
    have hKp_abs_mid : ∀ m : ℕ, 0 < m → (Y / 2 : ℝ) ≤ (m : ℝ) → (m : ℝ) ≤ (M : ℝ) →
        |Kf m| ≤ 36 := by
      intro m hmpos hm1 hm2; have hmRpos : (0 : ℝ) < (m : ℝ) := (by exact_mod_cast hmpos); have hr1 : (9 / 8 : ℝ) ≤ y / (m : ℝ) := (by rw [le_div_iff₀ hmRpos]; have hmM : (m : ℝ) ≤ 2 * Y := le_trans hm2 hMle; have := mul_le_mul_of_nonneg_left hmM (by norm_num : (0 : ℝ) ≤ 9 / 8); linarith [hy1]); have hr2 : y / (m : ℝ) ≤ 16 := (by rw [div_le_iff₀ hmRpos]; have := mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 16); linarith [hy2]); exact kernel_abs_le_b1u23 (T := T) (y := y) (m := m) hmRpos hr1 hr2
    have hNA_lo : (Y / 2 : ℝ) ≤ (d : ℝ) * (A0 : ℝ) := (by have hYhalf : (1 / 2 : ℝ) * Y ≤ (N : ℝ) - (d : ℝ) := (by linarith [hNge, hd_le_Y]); nlinarith [hdivA_lo, hYhalf]); have hNA_up : (d : ℝ) * (A0 : ℝ) ≤ (M : ℝ) := (by have hNM' : (N : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hNM); linarith [hdivA_hi, hNM']); have hNA_pos : 0 < d * A0 := Nat.mul_pos hd_pos hA0_pos; have hNB_pos : 0 < d * B0 := Nat.mul_pos hd_pos hB0_pos; have hNA1_leM : d * (A0 + 1) ≤ M := (by have h1 : A0 + 1 ≤ B0 := hA0_lt_B0; have h2 : d * (A0 + 1) ≤ d * B0 := Nat.mul_le_mul_left d h1; have h3 : d * B0 ≤ M := (by have h := Nat.mul_div_le M d; simpa only [hB0def] using h); exact le_trans h2 h3); have hNA1_gtN : N < d * (A0 + 1) := by have h := Nat.div_add_mod N d; have hR : d * A0 + N % d = N := (by have h' : d * (N / d) + N % d = N := h; simpa only [hA0def] using h'); have hlt : N % d < d := Nat.mod_lt N hd_pos; have hmul : d * (A0 + 1) = d * A0 + d := (by rw [Nat.mul_add, Nat.mul_one]); omega
    have hKp_abs_all : ∀ n : ℕ, A0 ≤ n → n ≤ B0 → |Kp n| ≤ 36 := by
      intro n hn1 hn2; rw [hKp_eq n (by omega)]; apply hKp_abs_mid (d * n) (Nat.mul_pos hd_pos (by omega))
      · have hcast : ((d * n : ℕ) : ℝ) = (d : ℝ) * (n : ℝ) := (by push_cast; ring); rw [hcast]; have hnR : (A0 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn1); have h2 := mul_le_mul_of_nonneg_left hnR hdRpos.le; linarith [hNA_lo, h2]
      · have hcast : ((d * n : ℕ) : ℝ) = (d : ℝ) * (n : ℝ) := (by push_cast; ring); rw [hcast]; have hnR : (n : ℝ) ≤ (B0 : ℝ) := (by exact_mod_cast hn2); have h2 := mul_le_mul_of_nonneg_left hnR hdRpos.le; linarith [hdivB_hi, h2]
    have hp3_ge2 : 2 ≤ p3 := (by rw [hp3def]; exact hpri3.two_le); have hp3Rpos : (0 : ℝ) < (p3 : ℝ) := by exact_mod_cast (by omega : 0 < p3)
    have hp3_ge_Y19 : Y ^ (1 / 9 : ℝ) ≤ (p3 : ℝ) := by
      rw [hp3def]
      calc Y ^ (1 / 9 : ℝ) ≤ Y ^ upperC1 ε := Real.rpow_le_rpow_of_exponent_le hY1 hc1ge
        _ ≤ (p.2.2 : ℝ) := hlow3
    have hlogp3_eq : Real.log (Y ^ (1 / 9 : ℝ)) = (1 / 9) * Real.log Y :=
      Real.log_rpow hYpos _
    have hlogp3_pos : 0 < Real.log (p3 : ℝ) := by
      have h1 : Real.log (Y ^ (1 / 9 : ℝ)) ≤ Real.log (p3 : ℝ) :=
        Real.log_le_log (Real.rpow_pos_of_pos hYpos _) hp3_ge_Y19
      rw [hlogp3_eq] at h1; nlinarith [hlogY550]
    have hlogp3_1 : 1 ≤ Real.log (p3 : ℝ) := by
      have h1 : Real.log (Y ^ (1 / 9 : ℝ)) ≤ Real.log (p3 : ℝ) :=
        Real.log_le_log (Real.rpow_pos_of_pos hYpos _) hp3_ge_Y19
      rw [hlogp3_eq] at h1; nlinarith [hlogY550]
    have hlogp3_lb : (1 / 9 : ℝ) * Real.log Y ≤ Real.log (p3 : ℝ) := by
      have h1 : Real.log (Y ^ (1 / 9 : ℝ)) ≤ Real.log (p3 : ℝ) :=
        Real.log_le_log (Real.rpow_pos_of_pos hYpos _) hp3_ge_Y19
      rwa [hlogp3_eq] at h1
    have hlogB0_le10 : Real.log (B0 : ℝ) ≤ 10 * Real.log (p3 : ℝ) := by
      have hB0_le2Y : (B0 : ℝ) ≤ 2 * Y := by
        calc (B0 : ℝ) ≤ (2 * Y) / (d : ℝ) := hB0_le_2Yd
          _ ≤ 2 * Y := by rw [div_le_iff₀ hdRpos]; have hd1 : (1 : ℝ) ≤ (d : ℝ) := (by exact_mod_cast hd_pos); nlinarith [hYpos]
      have hlogB := Real.log_le_log hB0Rpos hB0_le2Y
      have hlog2Y : Real.log (2 * Y) = Real.log 2 + Real.log Y :=
        Real.log_mul (by norm_num) hYpos.ne'
      have hlog2le : Real.log 2 ≤ (1 / 9 : ℝ) * Real.log Y := (by have h2 : Real.log 2 ≤ 1 := (by have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith); have : (1 : ℝ) ≤ (1 / 9) * Real.log Y := (by nlinarith [hlogY550]); linarith); linarith
    let Xd : ℝ := (2 * Y) / (d : ℝ)
    have hXd_ge_Cρ : Cρ ≤ Xd := by
      have h1 : 2 * Y ^ (1 / 5 : ℝ) ≤ Xd := by
        dsimp [Xd]
        have hmul : 2 * Y ^ (1 / 5 : ℝ) ≤ 2 * (Y / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hYd_ge (by norm_num)
        have heq : 2 * (Y / (d : ℝ)) = (2 * Y) / (d : ℝ) := (by ring); linarith
      linarith [hCρ_le_2Y15]
    have hXd_pow : Xd ^ (1 / 8 : ℝ) ≤ (p3 : ℝ) := by
      have hd_lower : Y ^ (1 / 3 : ℝ) ≤ (d : ℝ) := by
        rw [hddef]; dsimp [dd]; have hp2ge : (p.2.2 : ℝ) ≤ (p.2.1 : ℝ) := (by exact_mod_cast (le_of_lt h32)); have hp1ge : (p.2.2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (le_of_lt (lt_trans h32 h21))
        have hsq : (p.2.2 : ℝ) * (p.2.2 : ℝ) ≤ (p.2.1 : ℝ) * (p.1 : ℝ) :=
          mul_le_mul hp2ge hp1ge (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hcube := mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg (p.2.2 : ℕ))
        have hcube' : (p.2.2 : ℝ) ^ 3 ≤
            (p.1 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ) := by
          calc (p.2.2 : ℝ) ^ 3 = (p.2.2 : ℝ) * (p.2.2 : ℝ) * (p.2.2 : ℝ) := by ring
            _ ≤ (p.2.1 : ℝ) * (p.1 : ℝ) * (p.2.2 : ℝ) := hcube
            _ = _ := by ring
        have hp3cube_le : ((p.2.2 : ℝ) ^ 3) ≤ (p.2.2 : ℝ) ^ 3 := le_rfl
        have hbase : (Y ^ (1 / 9 : ℝ)) ^ 3 ≤ (p.2.2 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (Real.rpow_nonneg hYpos.le _) hp3_ge_Y19 3
        have hbase' : (Y ^ (1 / 9 : ℝ)) ^ 3 = Y ^ (1 / 3 : ℝ) := (by rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; norm_num); push_cast; linarith [hcube', hbase, hbase']
      have hXle : Xd ≤ 2 * Y ^ (2 / 3 : ℝ) := by
        dsimp [Xd]
        have h1 : (2 * Y) / (d : ℝ) ≤ (2 * Y) / (Y ^ (1 / 3 : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hYpos _) hd_lower
        have h2 : (2 * Y) / (Y ^ (1 / 3 : ℝ)) = 2 * Y ^ (2 / 3 : ℝ) := by
          have hYeq : Y = Y ^ (1 / 3 : ℝ) * Y ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hYpos]; norm_num
          calc (2 * Y) / (Y ^ (1 / 3 : ℝ))
            = (2 * (Y ^ (1 / 3 : ℝ) * Y ^ (2 / 3 : ℝ))) / (Y ^ (1 / 3 : ℝ)) := by
                have hnum : 2 * Y = 2 * (Y ^ (1 / 3 : ℝ) * Y ^ (2 / 3 : ℝ)) := congrArg (fun t : ℝ => 2 * t) hYeq
                rw [hnum]
            _ = 2 * Y ^ (2 / 3 : ℝ) := by have hpos : (Y ^ (1 / 3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hYpos _).ne'; field_simp [hpos]; try ring
        linarith
      have h1 : Xd ^ (1 / 8 : ℝ) ≤ (2 * Y ^ (2 / 3 : ℝ)) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hXle (by norm_num)
      have h2 : (2 * Y ^ (2 / 3 : ℝ)) ^ (1 / 8 : ℝ) = (2 : ℝ) ^ (1 / 8 : ℝ) * Y ^ (1 / 12 : ℝ) := by rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hYpos.le _)]; congr 1; rw [← Real.rpow_mul hYpos.le]; norm_num
      have h2r : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ Y ^ (1 / 36 : ℝ) := by
        have hbase : (2 : ℝ) ≤ Y ^ (1 / 36 : ℝ) := by
          rw [Real.rpow_def_of_pos hYpos]
          have hExp : Real.exp (15 : ℝ) ≤ Real.exp (Real.log Y * (1 / 36 : ℝ)) :=
            Real.exp_le_exp.mpr (by nlinarith [hlogY550])
          have h15 : (2 : ℝ) ≤ Real.exp 15 := (by have := Real.add_one_le_exp (15 : ℝ); linarith); linarith
        have hpow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) hbase
          (by norm_num : (0 : ℝ) ≤ 1 / 8)
        have hprod : (Y ^ (1 / 36 : ℝ)) ^ (1 / 8 : ℝ) = Y ^ (1 / 288 : ℝ) := (by rw [← Real.rpow_mul hYpos.le]; norm_num); rw [hprod] at hpow; exact le_trans hpow (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
      have h3 : (2 : ℝ) ^ (1 / 8 : ℝ) * Y ^ (1 / 12 : ℝ) ≤
          Y ^ (1 / 36 : ℝ) * Y ^ (1 / 12 : ℝ) :=
        mul_le_mul_of_nonneg_right h2r (Real.rpow_nonneg hYpos.le _)
      have h4 : Y ^ (1 / 36 : ℝ) * Y ^ (1 / 12 : ℝ) = Y ^ (1 / 9 : ℝ) := by rw [← Real.rpow_add hYpos]; norm_num
      calc Xd ^ (1 / 8 : ℝ) ≤ (2 * Y ^ (2 / 3 : ℝ)) ^ (1 / 8 : ℝ) := h1
        _ = (2 : ℝ) ^ (1 / 8 : ℝ) * Y ^ (1 / 12 : ℝ) := h2
        _ ≤ Y ^ (1 / 36 : ℝ) * Y ^ (1 / 12 : ℝ) := h3
        _ = Y ^ (1 / 9 : ℝ) := h4
        _ ≤ (p3 : ℝ) := hp3_ge_Y19
    let densp : ℕ → ℝ := fun n =>
      ω (Real.log (n : ℝ) / Real.log (p3 : ℝ)) / Real.log (p3 : ℝ)
    let ep : ℕ → ℝ := fun n => Task308.roughIndicator n p3 - densp n
    have hdensp_abs : ∀ n : ℕ, 1 ≤ n → |densp n| ≤ 1 := by intro n hn; exact buchstab_dens_abs_b1u23 hω hz hp3_ge2 hlogp3_1 hn
    have hpre_p : ∀ i : ℕ, A0 ≤ i → i ≤ B0 →
        |∑ n ∈ Finset.Ioc A0 i, ep n| ≤
          Cρ * Xd * Real.exp (-8 * Real.log Xd ^ (1 / 3 : ℝ)) := by
      intro i hi1 hi2; have hXB : (i : ℝ) ≤ Xd := (by have h1 : (i : ℝ) ≤ (B0 : ℝ) := (by exact_mod_cast hi2); have h2 : (B0 : ℝ) ≤ (2 * Y) / (d : ℝ) := hB0_le_2Yd; dsimp [Xd]; linarith); have h := hρ Xd hXd_ge_Cρ p3 hXd_pow A0 i (by omega) hXB
      have h1 : |∑ n ∈ Finset.Ioc A0 i, ep n| ≤
          Cρ * (i : ℝ) * Real.exp (-8 * Real.log Xd ^ (1 / 3 : ℝ)) := by
        simpa only [ep, densp] using h
      refine h1.trans ?_; have hexpnn : 0 ≤ Real.exp (-8 * Real.log Xd ^ (1 / 3 : ℝ)) := (Real.exp_pos _).le; have hmul := mul_le_mul_of_nonneg_left hXB (le_of_lt hCρpos); exact mul_le_mul_of_nonneg_right hmul hexpnn
    have hsum_split : ∑ n ∈ Finset.Ioc A0 B0,
          (v / D x (d * n)) * Task308.roughIndicator n p3 * Kf (d * n) =
        (∑ n ∈ Finset.Ioc A0 B0, (v / D x (d * n)) * densp n * Kp n) +
          ∑ n ∈ Finset.Ioc A0 B0, (v / D x (d * n)) * Kp n * ep n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (by have := (Finset.mem_Ioc.mp hn).1; omega); rw [← hKp_eq n hn1]; dsimp [densp, ep]; ring
    let fm : ℕ → ℝ := fun n => (v / D x (d * n)) * densp n
    let fe : ℕ → ℝ := fun n => (v / D x (d * n)) * Kp n
    have hlam_any : ∀ m : ℕ, |v / D x m| ≤ |v| / c := by intro m; have hDm : c ≤ D x m := hDc x m; have hDpos : 0 < D x m := lt_of_lt_of_le hc hDm; rw [abs_div, abs_of_pos hDpos]; exact div_le_div_of_nonneg_left (abs_nonneg v) hc hDm
    have hlamdiff_inner : ∀ i : ℕ, A0 + 1 ≤ i → i + 1 ≤ B0 →
        |v / D x (d * (i + 1)) - v / D x (d * i)| ≤
          |v| * |K| * (d : ℝ) / (c ^ 2 * Y) := by
      intro i hi1 hi2
      have hm1 : d * i ∈ rightInterval ε x := by
        rw [hJeq]
        refine Finset.mem_Ioc.mpr ⟨by
          have h1 : d * (A0 + 1) ≤ d * i := Nat.mul_le_mul_left d hi1; omega, ?_⟩
        have hle : d * i ≤ d * B0 := Nat.mul_le_mul_left d (by omega); have hBM : d * B0 ≤ M := (by simpa only [hB0def] using Nat.mul_div_le M d); exact le_trans hle hBM
      have hm2 : d * (i + 1) ∈ rightInterval ε x := by
        rw [hJeq]
        refine Finset.mem_Ioc.mpr ⟨by
          have h1 : d * (A0 + 1) ≤ d * i := Nat.mul_le_mul_left d hi1; have h2 : d * i ≤ d * (i + 1) := Nat.mul_le_mul_left d (by omega); omega, ?_⟩
        have hle : d * (i + 1) ≤ d * B0 := Nat.mul_le_mul_left d hi2; have hBM : d * B0 ≤ M := (by simpa only [hB0def] using Nat.mul_div_le M d); exact le_trans hle hBM
      have hD := hDLip x (d * i) hm1 (d * (i + 1)) hm2; have hstep : |((d * i : ℕ) : ℝ) - ((d * (i + 1) : ℕ) : ℝ)| = (d : ℝ) := (by push_cast; have h : (d : ℝ) * (i : ℝ) - (d : ℝ) * ((i : ℝ) + 1) = -(d : ℝ) := (by ring); rw [show (d:ℝ)*(i:ℝ) - (d:ℝ)*((i:ℝ)+1) = -(d:ℝ) from h]; rw [abs_neg, abs_of_pos hdRpos]); rw [hstep, ← hYdef] at hD
      have hD' : |D x (d * (i + 1)) - D x (d * i)| ≤ |K| * (d : ℝ) / Y := by
        rw [abs_sub_comm]
        calc |D x (d * i) - D x (d * (i + 1))| ≤ K * (d : ℝ) / Y := hD
          _ ≤ |K| * (d : ℝ) / Y := by apply div_le_div_of_nonneg_right _ hYpos.le; exact mul_le_mul_of_nonneg_right (le_abs_self K) hdRpos.le
      have hfd := factor_diff_b1u23 (v := v) hc (hDc x (d * (i + 1))) (hDc x (d * i)) hD'
      calc |v / D x (d * (i + 1)) - v / D x (d * i)|
          ≤ (|v| / c ^ 2) * (|K| * (d : ℝ) / Y) := hfd
        _ = |v| * |K| * (d : ℝ) / (c ^ 2 * Y) := by field_simp [hc.ne', hYpos.ne']; try ring
    have hfm_var : |fm B0| + ∑ i ∈ Finset.Ico A0 B0, |fm (i + 1) - fm i| ≤ CvarIn := by
      have hBpt : |fm B0| ≤ |v| / c := (by dsimp [fm]; rw [abs_mul]; have h1 := hlam_any (d * B0); have h2 := hdensp_abs B0 (by omega); have := mul_le_mul h1 h2 (abs_nonneg _) (by positivity : (0 : ℝ) ≤ |v| / c); simpa using this); have hI : Finset.Ico (A0 + 1) B0 = (Finset.Ico A0 B0).erase A0 := (by ext k; simp only [Finset.mem_Ico, Finset.mem_erase]; omega); have hNmem : A0 ∈ Finset.Ico A0 B0 := Finset.mem_Ico.mpr ⟨le_rfl, hA0_lt_B0⟩
      have hsplit : ∑ i ∈ Finset.Ico A0 B0, |fm (i + 1) - fm i| =
          |fm (A0 + 1) - fm A0| + ∑ i ∈ Finset.Ico (A0 + 1) B0, |fm (i + 1) - fm i| := by
        conv_lhs => rw [← Finset.sum_erase_add (Finset.Ico A0 B0)
          (fun i => |fm (i + 1) - fm i|) hNmem]
        rw [← hI, add_comm]
      have hbd : |fm (A0 + 1) - fm A0| ≤ 2 * (|v| / c) := by refine (abs_sub _ _).trans ?_; have h1 : |fm (A0 + 1)| ≤ |v| / c := (by dsimp [fm]; rw [abs_mul]; have ha := hlam_any (d * (A0 + 1)); have hb := hdensp_abs (A0 + 1) (by omega); have := mul_le_mul ha hb (abs_nonneg _) (by positivity : (0 : ℝ) ≤ |v| / c); simpa using this); have h2 : |fm A0| ≤ |v| / c := (by dsimp [fm]; rw [abs_mul]; have ha := hlam_any (d * A0); have hb := hdensp_abs A0 (by omega); have := mul_le_mul ha hb (abs_nonneg _) (by positivity : (0 : ℝ) ≤ |v| / c); simpa using this); linarith
      have hstep : ∀ i ∈ Finset.Ico (A0 + 1) B0, |fm (i + 1) - fm i| ≤
          (|v| / c) * |densp (i + 1) - densp i| +
            |v| * |K| * (d : ℝ) / (c ^ 2 * Y) := by
        intro i hi; have hmem := Finset.mem_Ico.mp hi
        have hdecomp : fm (i + 1) - fm i =
            (v / D x (d * (i + 1))) * (densp (i + 1) - densp i) +
              densp i * (v / D x (d * (i + 1)) - v / D x (d * i)) := by
          dsimp [fm]; ring
        rw [hdecomp]
        have h1 : |(v / D x (d * (i + 1))) * (densp (i + 1) - densp i)| ≤
            (|v| / c) * |densp (i + 1) - densp i| := by
          rw [abs_mul]; exact mul_le_mul (hlam_any _) le_rfl (abs_nonneg _) (by positivity)
        have h2 : |densp i * (v / D x (d * (i + 1)) - v / D x (d * i))| ≤
            |v| * |K| * (d : ℝ) / (c ^ 2 * Y) := by
          rw [abs_mul]; have hd1 := hdensp_abs i (by omega); have hd2 := hlamdiff_inner i (by omega) (by omega); have := mul_le_mul hd1 hd2 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1); simpa using this
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
      have hsumvar : ∑ i ∈ Finset.Ico A0 B0, |fm (i + 1) - fm i| ≤
          14 * (|v| / c) + 2 * (|v| * |K| / c ^ 2) := by
        rw [hsplit]; have hss := Finset.sum_le_sum hstep
        have hadd : ∑ i ∈ Finset.Ico (A0 + 1) B0,
            ((|v| / c) * |densp (i + 1) - densp i| +
              |v| * |K| * (d : ℝ) / (c ^ 2 * Y)) =
            (∑ i ∈ Finset.Ico (A0 + 1) B0, (|v| / c) * |densp (i + 1) - densp i|) +
              ∑ i ∈ Finset.Ico (A0 + 1) B0, |v| * |K| * (d : ℝ) / (c ^ 2 * Y) :=
          Finset.sum_add_distrib
        have hpart1 : ∑ i ∈ Finset.Ico (A0 + 1) B0, (|v| / c) * |densp (i + 1) - densp i| ≤
            (|v| / c) * 12 := by
          rw [← Finset.mul_sum]; apply mul_le_mul_of_nonneg_left _ (by positivity); have hdv := buchstab_dens_var_b1u23 (ω := ω) hω hz (p := p3) hp3_ge2 hlogp3_1
            (a := A0 + 1) (by omega) (by omega) hlogB0_le10
          simpa only [densp] using hdv
        have hpart2 : ∑ i ∈ Finset.Ico (A0 + 1) B0, |v| * |K| * (d : ℝ) / (c ^ 2 * Y) ≤
            2 * (|v| * |K| / c ^ 2) := by
          have hC0 : (0 : ℝ) ≤ |v| * |K| * (d : ℝ) / (c ^ 2 * Y) := (by positivity); rw [Finset.sum_const, nsmul_eq_mul]; have hcard : ((Finset.card (Finset.Ico (A0 + 1) B0) : ℝ)) ≤ (B0 : ℝ) := by rw [Nat.card_Ico]; have : B0 - (A0 + 1) ≤ B0 := (by omega); exact_mod_cast this
          calc (Finset.card (Finset.Ico (A0 + 1) B0) : ℝ) * (|v| * |K| * (d : ℝ) / (c ^ 2 * Y))
              ≤ (B0 : ℝ) * (|v| * |K| * (d : ℝ) / (c ^ 2 * Y)) :=
                mul_le_mul_of_nonneg_right hcard hC0
            _ ≤ ((2 * Y) / (d : ℝ)) * (|v| * |K| * (d : ℝ) / (c ^ 2 * Y)) :=
                mul_le_mul_of_nonneg_right hB0_le_2Yd hC0
            _ = 2 * (|v| * |K| / c ^ 2) := by field_simp [hc.ne', hYpos.ne', hdRpos.ne']; try ring
        linarith [hbd, hss, hadd, hpart1, hpart2]
      dsimp only [CvarIn]; have hv0 : (0 : ℝ) ≤ |v| / c := (by positivity); linarith [hBpt, hsumvar, hv0]
    have hCvarIn0 : 0 ≤ CvarIn := (by dsimp [CvarIn]; positivity); have hmain_abel := LeanLab.BHP1997.LowerShortC165.abel_Ioc_bound fm Kp hA0_le_B0
      (R := 1000000000 * (A0 : ℝ) / T) hKpsum
    have hinvT : 1 / T = Real.exp (-(L ^ (1 / 3 : ℝ))) := (by rw [hTdef, one_div, ← Real.exp_neg]); have hT_to_L3 : 1 / T ≤ L ^ (-(A + 3)) := (by rw [hinvT]; have h := hexp1 L hL_le1; simpa only [neg_one_mul] using h); have hA0_le_Yd : (A0 : ℝ) ≤ Y / (d : ℝ) := by rw [le_div_iff₀ hdRpos]; have h1 : (A0 : ℝ) * (d : ℝ) ≤ (N : ℝ) := (by rw [mul_comm]; exact hdivA_hi); exact le_trans h1 hNleY
    have hmain_bound : |∑ n ∈ Finset.Ioc A0 B0, fm n * Kp n| ≤
        (1000000000 * CvarIn) * (Y / (d : ℝ)) * L ^ (-(A + 3)) := by
      refine hmain_abel.trans ?_; have hRnn : (0 : ℝ) ≤ 1000000000 * (A0 : ℝ) / T := (by positivity); have hRle : 1000000000 * (A0 : ℝ) / T ≤ 1000000000 * (Y / (d : ℝ)) * (1 / T) := by have h1 : 1000000000 * (A0 : ℝ) / T = (1000000000 * (A0 : ℝ)) * (1 / T) := (by ring); rw [h1]; apply mul_le_mul_of_nonneg_right _ (by positivity : (0 : ℝ) ≤ 1 / T); exact mul_le_mul_of_nonneg_left hA0_le_Yd (by norm_num)
      calc (|fm B0| + ∑ i ∈ Finset.Ico A0 B0, |fm (i + 1) - fm i|) *
            (1000000000 * (A0 : ℝ) / T)
          ≤ CvarIn * (1000000000 * (A0 : ℝ) / T) :=
            mul_le_mul_of_nonneg_right hfm_var hRnn
        _ ≤ CvarIn * (1000000000 * (Y / (d : ℝ)) * (1 / T)) :=
            mul_le_mul_of_nonneg_left hRle hCvarIn0
        _ ≤ CvarIn * (1000000000 * (Y / (d : ℝ)) * L ^ (-(A + 3))) := by apply mul_le_mul_of_nonneg_left _ hCvarIn0; exact mul_le_mul_of_nonneg_left hT_to_L3 (by positivity)
        _ = _ := by ring
    have hKp_step : ∀ i : ℕ, A0 + 1 ≤ i → i + 1 ≤ B0 →
        |Kp (i + 1) - Kp i| ≤ 16000 * (1 + T) / (i : ℝ) := by
      intro i hi1 hi2; have hiRpos : (0 : ℝ) < (i : ℝ) := (by have h0 : 0 < i := (by omega); exact_mod_cast h0); have hle_di : d * i ≤ d * (i + 1) := Nat.mul_le_mul_left d (Nat.le_succ i); have htel := sum_Ico_telescope_b1u23 Kf (d * i) (d * (i + 1) - d * i); rw [Nat.add_sub_of_le hle_di] at htel
      have hval : |Kp (i + 1) - Kp i| =
          |∑ m ∈ Finset.Ico (d * i) (d * (i + 1)), (Kf (m + 1) - Kf m)| := by
        have hi1' : 1 ≤ i := Nat.succ_le_of_lt (lt_of_lt_of_le (Nat.succ_pos A0) hi1); rw [hKp_eq (i + 1) (Nat.succ_le_succ (Nat.zero_le i)), hKp_eq i hi1']
        have hneg : ∑ m ∈ Finset.Ico (d * i) (d * (i + 1)), (Kf (m + 1) - Kf m) =
            Kf (d * (i + 1)) - Kf (d * i) := by
          have h1 : ∑ m ∈ Finset.Ico (d * i) (d * (i + 1)), (Kf (m + 1) - Kf m) =
              -∑ m ∈ Finset.Ico (d * i) (d * (i + 1)), (Kf m - Kf (m + 1)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun m _ => ?_
            ring
          rw [h1, htel]; ring
        rw [hneg]
      rw [hval]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ m ∈ Finset.Ico (d * i) (d * (i + 1)),
          |Kf (m + 1) - Kf m| ≤ 16000 * (1 + T) / ((d * i : ℕ) : ℝ) := by
        intro m hm; have hmem := Finset.mem_Ico.mp hm; have hmge : d * i ≤ m := hmem.1
        have hmN : N ≤ m :=
          le_trans (le_of_lt hNA1_gtN) (le_trans (Nat.mul_le_mul_left d hi1) hmge)
        have hmM : m + 1 ≤ M := (by have h1 : m + 1 ≤ d * (i + 1) := Nat.succ_le_iff.mpr hmem.2; have h2 : d * (i + 1) ≤ d * B0 := Nat.mul_le_mul_left d hi2; have h3 : d * B0 ≤ M := (by simpa only [hB0def] using Nat.mul_div_le M d); exact le_trans h1 (le_trans h2 h3)); have hm1 : 1 ≤ m := (by have hi_pos : 0 < i := lt_of_lt_of_le (Nat.succ_pos A0) hi1; have hdi : 0 < d * i := Nat.mul_pos hd_pos hi_pos; exact le_trans (Nat.succ_le_of_lt hdi) hmge); have hmRpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
        have hratio1 : (9 / 8 : ℝ) ≤ y / (m : ℝ) ∧ y / (m : ℝ) ≤ 16 := by
          constructor
          · rw [le_div_iff₀ hmRpos]
            have hmM' : (m : ℝ) ≤ 2 * Y :=
              le_trans (Nat.cast_le.mpr (le_trans (Nat.le_succ m) hmM)) hMle
            have := mul_le_mul_of_nonneg_left hmM' (by norm_num : (0 : ℝ) ≤ 9 / 8); linarith [hy1]
          · rw [div_le_iff₀ hmRpos]; have hmN' : (3 / 4 : ℝ) * Y ≤ (m : ℝ) := le_trans hNge (by exact_mod_cast hmN); have := mul_le_mul_of_nonneg_left hmN' (by norm_num : (0 : ℝ) ≤ 16); linarith [hy2]
        have hratio2 : (9 / 8 : ℝ) ≤ y / ((m + 1 : ℕ) : ℝ) ∧
            y / ((m + 1 : ℕ) : ℝ) ≤ 16 := by
          have hm2Rpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := (by positivity); constructor
          · rw [le_div_iff₀ hm2Rpos]
            have hm2M : ((m + 1 : ℕ) : ℝ) ≤ 2 * Y :=
              le_trans (by exact_mod_cast hmM) hMle
            have := mul_le_mul_of_nonneg_left hm2M (by norm_num : (0 : ℝ) ≤ 9 / 8); linarith [hy1]
          · rw [div_le_iff₀ hm2Rpos]
            have hm2N : (3 / 4 : ℝ) * Y ≤ ((m + 1 : ℕ) : ℝ) :=
              le_trans hNge (by exact_mod_cast (le_trans hmN (by omega : m ≤ m + 1)))
            have := mul_le_mul_of_nonneg_left hm2N (by norm_num : (0 : ℝ) ≤ 16); linarith [hy2]
        have hstep := kernel_step_le_b1u23 (T := T) (y := y) hTpos hm1
          hratio1.1 hratio1.2 hratio2.1 hratio2.2
        refine hstep.trans ?_; have hdiRpos : (0 : ℝ) < ((d * i : ℕ) : ℝ) := (by have hpos : 0 < d * i := Nat.mul_pos hd_pos (by omega); exact_mod_cast hpos); have hmgeR : ((d * i : ℕ) : ℝ) ≤ (m : ℝ) := (by exact_mod_cast hmge); have hnum : (0 : ℝ) ≤ 16000 * (1 + T) := (by positivity); exact div_le_div_of_nonneg_left hnum hdiRpos hmgeR
      have hsum_const : ∑ m ∈ Finset.Ico (d * i) (d * (i + 1)),
          16000 * (1 + T) / ((d * i : ℕ) : ℝ) =
          ((Finset.card (Finset.Ico (d * i) (d * (i + 1))) : ℝ)) *
            (16000 * (1 + T) / ((d * i : ℕ) : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have hcardval : ((Finset.card (Finset.Ico (d * i) (d * (i + 1))) : ℝ)) = (d : ℝ) := by rw [Nat.card_Ico]; have hsub : d * (i + 1) - d * i = d := (by rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel_left]); rw [hsub]
      calc ∑ m ∈ Finset.Ico (d * i) (d * (i + 1)), |Kf (m + 1) - Kf m|
          ≤ ∑ m ∈ Finset.Ico (d * i) (d * (i + 1)),
              16000 * (1 + T) / ((d * i : ℕ) : ℝ) := Finset.sum_le_sum hterm
        _ = ((Finset.card (Finset.Ico (d * i) (d * (i + 1))) : ℝ)) *
              (16000 * (1 + T) / ((d * i : ℕ) : ℝ)) := hsum_const
        _ = (d : ℝ) * (16000 * (1 + T) / ((d * i : ℕ) : ℝ)) := by rw [hcardval]
        _ = 16000 * (1 + T) / (i : ℝ) := by have hcast : ((d * i : ℕ) : ℝ) = (d : ℝ) * (i : ℝ) := (by push_cast; ring); rw [hcast]; field_simp [hdRpos.ne', hiRpos.ne']; try ring
    have hfe_var : |fe B0| + ∑ i ∈ Finset.Ico A0 B0, |fe (i + 1) - fe i| ≤ CvarK * T := by
      have hBpt : |fe B0| ≤ 36 * (|v| / c) := (by dsimp [fe]; rw [abs_mul]; have h1 := hlam_any (d * B0); have h2 := hKp_abs_all B0 hA0_le_B0 le_rfl; have := mul_le_mul h1 h2 (abs_nonneg _) (by positivity : (0 : ℝ) ≤ |v| / c); linarith); have hI : Finset.Ico (A0 + 1) B0 = (Finset.Ico A0 B0).erase A0 := (by ext k; simp only [Finset.mem_Ico, Finset.mem_erase]; omega); have hNmem : A0 ∈ Finset.Ico A0 B0 := Finset.mem_Ico.mpr ⟨le_rfl, hA0_lt_B0⟩
      have hsplit : ∑ i ∈ Finset.Ico A0 B0, |fe (i + 1) - fe i| =
          |fe (A0 + 1) - fe A0| + ∑ i ∈ Finset.Ico (A0 + 1) B0, |fe (i + 1) - fe i| := by
        conv_lhs => rw [← Finset.sum_erase_add (Finset.Ico A0 B0)
          (fun i => |fe (i + 1) - fe i|) hNmem]
        rw [← hI, add_comm]
      have hbd : |fe (A0 + 1) - fe A0| ≤ 72 * (|v| / c) := by refine (abs_sub _ _).trans ?_; have h1 : |fe (A0 + 1)| ≤ 36 * (|v| / c) := (by dsimp [fe]; rw [abs_mul]; have ha := hlam_any (d * (A0 + 1)); have hb := hKp_abs_all (A0 + 1) (by omega) (by omega); have := mul_le_mul ha hb (abs_nonneg _) (by positivity : (0 : ℝ) ≤ |v| / c); linarith); have h2 : |fe A0| ≤ 36 * (|v| / c) := (by dsimp [fe]; rw [abs_mul]; have ha := hlam_any (d * A0); have hb := hKp_abs_all A0 le_rfl hA0_le_B0; have := mul_le_mul ha hb (abs_nonneg _) (by positivity : (0 : ℝ) ≤ |v| / c); linarith); linarith
      have hstep : ∀ i ∈ Finset.Ico (A0 + 1) B0, |fe (i + 1) - fe i| ≤
          (|v| / c) * (16000 * (1 + T) / (i : ℝ)) +
            36 * (|v| * |K| * (d : ℝ) / (c ^ 2 * Y)) := by
        intro i hi; have hmem := Finset.mem_Ico.mp hi; have hi_ge : A0 + 1 ≤ i := hmem.1; have hi_le : i + 1 ≤ B0 := Nat.succ_le_of_lt hmem.2; have hA0_le_i : A0 ≤ i := le_trans (Nat.le_succ A0) hi_ge; have hi_leB : i ≤ B0 := le_of_lt hmem.2
        have hdecomp : fe (i + 1) - fe i =
            (v / D x (d * (i + 1))) * (Kp (i + 1) - Kp i) +
              Kp i * (v / D x (d * (i + 1)) - v / D x (d * i)) := by
          dsimp [fe]; ring
        rw [hdecomp]
        have h1 : |(v / D x (d * (i + 1))) * (Kp (i + 1) - Kp i)| ≤
            (|v| / c) * (16000 * (1 + T) / (i : ℝ)) := by
          rw [abs_mul]; exact mul_le_mul (hlam_any _) (hKp_step i hi_ge hi_le)
            (abs_nonneg _) (by positivity)
        have h2 : |Kp i * (v / D x (d * (i + 1)) - v / D x (d * i))| ≤
            36 * (|v| * |K| * (d : ℝ) / (c ^ 2 * Y)) := by
          rw [abs_mul]; have hk := hKp_abs_all i hA0_le_i hi_leB; have hl := hlamdiff_inner i hi_ge hi_le; have := mul_le_mul hk hl (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 36); simpa using this
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
      have hsumvar : ∑ i ∈ Finset.Ico A0 B0, |fe (i + 1) - fe i| ≤
          (|v| / c) * (16000 * (1 + T) * 8) + 72 * (|v| / c) +
            72 * (|v| * |K| / c ^ 2) := by
        rw [hsplit]; have hss := Finset.sum_le_sum hstep
        have hadd : ∑ i ∈ Finset.Ico (A0 + 1) B0,
            ((|v| / c) * (16000 * (1 + T) / (i : ℝ)) +
              36 * (|v| * |K| * (d : ℝ) / (c ^ 2 * Y))) =
            (∑ i ∈ Finset.Ico (A0 + 1) B0, (|v| / c) * (16000 * (1 + T) / (i : ℝ))) +
              ∑ i ∈ Finset.Ico (A0 + 1) B0, 36 * (|v| * |K| * (d : ℝ) / (c ^ 2 * Y)) :=
          Finset.sum_add_distrib
        have hsum1i : ∑ i ∈ Finset.Ico (A0 + 1) B0, (1 : ℝ) / (i : ℝ) ≤ 8 := by
          calc ∑ i ∈ Finset.Ico (A0 + 1) B0, (1 : ℝ) / (i : ℝ)
              ≤ ∑ i ∈ Finset.Ico (A0 + 1) B0, (1 : ℝ) / (A0 : ℝ) := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hAi : (A0 : ℝ) ≤ (i : ℝ) := (by exact_mod_cast (le_of_lt (Finset.mem_Ico.mp hi).1)); exact one_div_le_one_div_of_le hA0Rpos hAi
            _ = ((Finset.card (Finset.Ico (A0 + 1) B0) : ℝ)) * (1 / (A0 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (B0 : ℝ) * (1 / (A0 : ℝ)) := by apply mul_le_mul_of_nonneg_right _ (by positivity); rw [Nat.card_Ico]; have : B0 - (A0 + 1) ≤ B0 := (by omega); exact_mod_cast this
            _ ≤ 8 := by
                have hBA : (B0 : ℝ) ≤ 8 * (A0 : ℝ) := by exact_mod_cast hB0_le8
                calc (B0 : ℝ) * (1 / (A0 : ℝ)) ≤ (8 * (A0 : ℝ)) * (1 / (A0 : ℝ)) :=
                      mul_le_mul_of_nonneg_right hBA (by positivity)
                  _ = 8 := by field_simp [hA0Rpos.ne']; try ring
        have hpart1 : ∑ i ∈ Finset.Ico (A0 + 1) B0, (|v| / c) * (16000 * (1 + T) / (i : ℝ)) ≤
            (|v| / c) * (16000 * (1 + T) * 8) := by
          have hrew : ∀ i : ℕ, (16000 * (1 + T) / (i : ℝ)) =
              16000 * (1 + T) * (1 / (i : ℝ)) := fun i => by ring
          simp_rw [hrew]; rw [← Finset.mul_sum, ← Finset.mul_sum]; apply mul_le_mul_of_nonneg_left _ (by positivity); exact mul_le_mul_of_nonneg_left hsum1i (by positivity)
        have hpart2 : ∑ i ∈ Finset.Ico (A0 + 1) B0, 36 * (|v| * |K| * (d : ℝ) / (c ^ 2 * Y)) ≤
            72 * (|v| * |K| / c ^ 2) := by
          have hC0 : (0 : ℝ) ≤ |v| * |K| * (d : ℝ) / (c ^ 2 * Y) := (by positivity); rw [Finset.sum_const, nsmul_eq_mul]; have hcard : ((Finset.card (Finset.Ico (A0 + 1) B0) : ℝ)) ≤ (B0 : ℝ) := by rw [Nat.card_Ico]; have : B0 - (A0 + 1) ≤ B0 := (by omega); exact_mod_cast this
          have hstep1 : ((Finset.card (Finset.Ico (A0 + 1) B0) : ℝ)) *
                (36 * (|v| * |K| * (d : ℝ) / (c ^ 2 * Y))) =
              36 * ((Finset.card (Finset.Ico (A0 + 1) B0) : ℝ) *
                  (|v| * |K| * (d : ℝ) / (c ^ 2 * Y))) := by ring
          rw [hstep1]
          have h1 : 36 * ((Finset.card (Finset.Ico (A0 + 1) B0) : ℝ) *
                (|v| * |K| * (d : ℝ) / (c ^ 2 * Y))) ≤
              36 * ((B0 : ℝ) * (|v| * |K| * (d : ℝ) / (c ^ 2 * Y))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hC0) (by norm_num)
          have h2 : 36 * ((B0 : ℝ) * (|v| * |K| * (d : ℝ) / (c ^ 2 * Y))) ≤
              36 * (((2 * Y) / (d : ℝ)) * (|v| * |K| * (d : ℝ) / (c ^ 2 * Y))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB0_le_2Yd hC0) (by norm_num)
          have h3 : 36 * (((2 * Y) / (d : ℝ)) * (|v| * |K| * (d : ℝ) / (c ^ 2 * Y))) =
              72 * (|v| * |K| / c ^ 2) := by
            field_simp [hc.ne', hYpos.ne', hdRpos.ne']; try ring
          exact (h1.trans h2).trans_eq h3
        linarith [hbd, hss, hadd, hpart1, hpart2]
      have hT1 : 1 + T ≤ 2 * T := by linarith
      have hvarT : ∑ i ∈ Finset.Ico A0 B0, |fe (i + 1) - fe i| ≤
          260000 * (|v| / c) * T + 72 * (|v| * |K| / c ^ 2) * T := by
        have h1 : (|v| / c) * (16000 * (1 + T) * 8) + 72 * (|v| / c) ≤
            260000 * (|v| / c) * T := by
          have h2 : 16000 * (1 + T) * 8 + 72 ≤ 260000 * T := by linarith [hT1, hTge1]
          calc (|v| / c) * (16000 * (1 + T) * 8) + 72 * (|v| / c)
              = (|v| / c) * (16000 * (1 + T) * 8 + 72) := by ring
            _ ≤ (|v| / c) * (260000 * T) := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = 260000 * (|v| / c) * T := by ring
        have h2 : 72 * (|v| * |K| / c ^ 2) ≤ 72 * (|v| * |K| / c ^ 2) * T := by
          calc 72 * (|v| * |K| / c ^ 2) = 72 * (|v| * |K| / c ^ 2) * 1 := by ring
            _ ≤ 72 * (|v| * |K| / c ^ 2) * T :=
                mul_le_mul_of_nonneg_left hTge1 (by positivity)
        linarith [hsumvar, h1, h2]
      have hMpt' : |fe B0| ≤ 36 * (|v| / c) * T := by
        have hle : 36 * (|v| / c) ≤ 36 * (|v| / c) * T := by
          calc 36 * (|v| / c) = 36 * (|v| / c) * 1 := by ring
            _ ≤ 36 * (|v| / c) * T := mul_le_mul_of_nonneg_left hTge1 (by positivity)
        exact le_trans hBpt hle
      have hbd' : |fe (A0 + 1) - fe A0| ≤ 72 * (|v| / c) * T := by
        have hle : 72 * (|v| / c) ≤ 72 * (|v| / c) * T := by
          calc 72 * (|v| / c) = 72 * (|v| / c) * 1 := by ring
            _ ≤ 72 * (|v| / c) * T := mul_le_mul_of_nonneg_left hTge1 (by positivity)
        exact le_trans hbd hle
      have hcomb : |fe B0| + ∑ i ∈ Finset.Ico A0 B0, |fe (i + 1) - fe i| ≤
          (36 + 260000 + 72) * (|v| / c) * T + 72 * (|v| * |K| / c ^ 2) * T := by
        rw [hsplit]; have hvarT' := hvarT; rw [hsplit] at hvarT'; have hAnn : (0 : ℝ) ≤ (|v| / c) * T := (by positivity); linarith [hMpt', hvarT', hAnn]
      have hcoef : (36 + 260000 + 72 : ℝ) ≤ 400000 := (by norm_num); have hcoef' : 72 * (|v| * |K| / c ^ 2) ≤ 200 * (|v| * |K| / c ^ 2) := by have hnn : 0 ≤ |v| * |K| / c ^ 2 := (by positivity); exact mul_le_mul_of_nonneg_right (by norm_num : (72 : ℝ) ≤ 200) hnn
      have hmono : (36 + 260000 + 72) * (|v| / c) * T ≤ 400000 * (|v| / c) * T := by
        have hnn : (0 : ℝ) ≤ (|v| / c) * T := by positivity
        calc (36 + 260000 + 72) * (|v| / c) * T =
              (36 + 260000 + 72) * ((|v| / c) * T) := by ring
          _ ≤ 400000 * ((|v| / c) * T) := mul_le_mul_of_nonneg_right hcoef hnn
          _ = 400000 * (|v| / c) * T := by ring
      have hmono2 : 72 * (|v| * |K| / c ^ 2) * T ≤ 200 * (|v| * |K| / c ^ 2) * T := by
        calc 72 * (|v| * |K| / c ^ 2) * T =
              72 * ((|v| * |K| / c ^ 2) * T) := by ring
          _ ≤ 200 * ((|v| * |K| / c ^ 2) * T) := by have h := mul_le_mul_of_nonneg_right hcoef' hTpos.le; simpa [mul_assoc] using h
          _ = 200 * (|v| * |K| / c ^ 2) * T := by ring
      dsimp only [CvarK]; linarith [hcomb, hmono, hmono2]
    have hlogXd_ge : (11 / 100 : ℝ) * L ≤ Real.log Xd := by
      have h2Y15 : 2 * Y ^ (1 / 5 : ℝ) ≤ Xd := (by dsimp [Xd]; have hmul := mul_le_mul_of_nonneg_left hYd_ge (by norm_num : (0 : ℝ) ≤ 2); have heq : 2 * (Y / (d : ℝ)) = (2 * Y) / (d : ℝ) := (by ring); linarith); have hpos2 : 0 < 2 * Y ^ (1 / 5 : ℝ) := (by positivity); have hlog_ge := Real.log_le_log hpos2 h2Y15
      have hlog2 : Real.log (2 * Y ^ (1 / 5 : ℝ)) =
          Real.log 2 + Real.log (Y ^ (1 / 5 : ℝ)) :=
        Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hYpos _).ne'
      have hlogY := Real.log_rpow hYpos (1 / 5 : ℝ); have hLlog : (11 / 20 : ℝ) * L ≤ Real.log Y := (by rw [hYlog]; nlinarith [hε.le]); have hlog2nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); nlinarith [hlog_ge, hlog2, hlogY, hLlog, hlog2nn, hLpos]
    have hcubeXd : (1 / 4 : ℝ) * L ^ (1 / 3 : ℝ) ≤ Real.log Xd ^ (1 / 3 : ℝ) := by
      have h64 : ((1 / 64 : ℝ) * L) ≤ Real.log Xd := (by nlinarith [hlogXd_ge, hLpos]); have hpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (1 / 64) * L) h64
        (by norm_num : (0 : ℝ) ≤ (1 / 3 : ℝ))
      have heq : ((1 / 64 : ℝ) * L) ^ (1 / 3 : ℝ) = (1 / 4) * L ^ (1 / 3 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hLpos.le]; congr 1
        rw [show (1 / 64 : ℝ) = (1 / 4) ^ 3 by norm_num,
          ← Real.rpow_natCast ((1 / 4 : ℝ)) 3,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ))]
        norm_num
      rwa [heq] at hpow
    have hExpTd : T * Real.exp (-8 * Real.log Xd ^ (1 / 3 : ℝ)) ≤ L ^ (-(A + 3)) := by
      have h1 : T * Real.exp (-8 * Real.log Xd ^ (1 / 3 : ℝ)) ≤
          Real.exp (-(L ^ (1 / 3 : ℝ))) := by
        rw [hTdef, ← Real.exp_add]; apply Real.exp_le_exp.mpr; have h4 : 2 * L ^ (1 / 3 : ℝ) ≤ 8 * Real.log Xd ^ (1 / 3 : ℝ) := (by linarith [hcubeXd]); linarith
      have h2 : Real.exp (-(L ^ (1 / 3 : ℝ))) ≤ L ^ (-(A + 3)) := (by have h := hexp1 L hL_le1; simpa only [neg_one_mul] using h); exact h1.trans h2
    have hherr_abel := LeanLab.BHP1997.LowerShortC165.abel_Ioc_bound fe ep hA0_le_B0
      (R := Cρ * Xd * Real.exp (-8 * Real.log Xd ^ (1 / 3 : ℝ))) hpre_p
    have hherr_bound : |∑ n ∈ Finset.Ioc A0 B0, fe n * ep n| ≤
        (2 * Cρ * CvarK) * (Y / (d : ℝ)) * L ^ (-(A + 3)) := by
      refine hherr_abel.trans ?_; have hRnn : 0 ≤ Cρ * Xd * Real.exp (-8 * Real.log Xd ^ (1 / 3 : ℝ)) := by have := hCρpos.le; positivity
      have h1 : (|fe B0| + ∑ i ∈ Finset.Ico A0 B0, |fe (i + 1) - fe i|) *
            (Cρ * Xd * Real.exp (-8 * Real.log Xd ^ (1 / 3 : ℝ)))
          ≤ (CvarK * T) * (Cρ * Xd * Real.exp (-8 * Real.log Xd ^ (1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_right hfe_var hRnn
      have h2 : (CvarK * T) * (Cρ * Xd * Real.exp (-8 * Real.log Xd ^ (1 / 3 : ℝ))) =
          (2 * Cρ * CvarK) * (Y / (d : ℝ)) *
            (T * Real.exp (-8 * Real.log Xd ^ (1 / 3 : ℝ))) := by
        dsimp [Xd]; ring
      have h3 : (2 * Cρ * CvarK) * (Y / (d : ℝ)) *
            (T * Real.exp (-8 * Real.log Xd ^ (1 / 3 : ℝ)))
          ≤ (2 * Cρ * CvarK) * (Y / (d : ℝ)) * L ^ (-(A + 3)) := by
        apply mul_le_mul_of_nonneg_left hExpTd; have := hCρpos.le; positivity
      calc _ ≤ (CvarK * T) * (Cρ * Xd * Real.exp (-8 * Real.log Xd ^ (1 / 3 : ℝ))) := h1
        _ = _ := h2
        _ ≤ _ := h3
    rw [hsum_split]; have hYd0 : (0 : ℝ) ≤ Y / (d : ℝ) := (by positivity); have hLp0 : (0 : ℝ) ≤ L ^ (-(A + 3)) := Real.rpow_nonneg hLpos.le _; have hCρ0 : 0 ≤ Cρ := hCρpos.le
    calc |(∑ n ∈ Finset.Ioc A0 B0, (v / D x (d * n)) * densp n * Kp n) +
          ∑ n ∈ Finset.Ioc A0 B0, (v / D x (d * n)) * Kp n * ep n|
        ≤ |∑ n ∈ Finset.Ioc A0 B0, (v / D x (d * n)) * densp n * Kp n| +
            |∑ n ∈ Finset.Ioc A0 B0, (v / D x (d * n)) * Kp n * ep n| := abs_add_le _ _
      _ ≤ (1000000000 * CvarIn) * (Y / (d : ℝ)) * L ^ (-(A + 3)) +
            (2 * Cρ * CvarK) * (Y / (d : ℝ)) * L ^ (-(A + 3)) :=
          add_le_add hmain_bound hherr_bound
      _ = (1000000000 * CvarIn + 2 * Cρ * CvarK) * (Y / (d : ℝ)) * L ^ (-(A + 3)) := by ring
      _ ≤ Cper * (Y / (d : ℝ)) * L ^ (-(A + 3)) := by
          have hcoef : 1000000000 * CvarIn + 2 * Cρ * CvarK ≤ Cper := by dsimp [Cper]; linarith
          calc (1000000000 * CvarIn + 2 * Cρ * CvarK) * (Y / (d : ℝ)) * L ^ (-(A + 3))
            = (1000000000 * CvarIn + 2 * Cρ * CvarK) * ((Y / (d : ℝ)) * L ^ (-(A + 3))) := by ring
            _ ≤ Cper * ((Y / (d : ℝ)) * L ^ (-(A + 3))) :=
                mul_le_mul_of_nonneg_right hcoef (by positivity)
            _ = _ := by ring
  have hSD_bound : |∑ p ∈ Tset, ∑ n ∈ Finset.Ioc (N / dd p) (M / dd p),
        (v / D x (dd p * n)) * Task308.roughIndicator n p.2.2 * Kf (dd p * n)| ≤
      Cbnd * Y * L ^ (-A) := by
    have hdd_pos : ∀ p ∈ Tset, (0 : ℝ) < (dd p : ℝ) := by
      intro p hp; have hprop := (Finset.mem_filter.mp hp).2; have hpri1 : p.1.Prime := hprop.1; have hpri2 : p.2.1.Prime := hprop.2.1; have hpri3 : p.2.2.Prime := hprop.2.2.1
      have hpos : 0 < dd p :=
        Nat.mul_pos (Nat.mul_pos hpri1.pos hpri2.pos) hpri3.pos
      exact_mod_cast hpos
    calc |∑ p ∈ Tset, ∑ n ∈ Finset.Ioc (N / dd p) (M / dd p),
          (v / D x (dd p * n)) * Task308.roughIndicator n p.2.2 * Kf (dd p * n)|
        ≤ ∑ p ∈ Tset, |∑ n ∈ Finset.Ioc (N / dd p) (M / dd p),
            (v / D x (dd p * n)) * Task308.roughIndicator n p.2.2 * Kf (dd p * n)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Tset, Cper * (Y / (dd p : ℝ)) * L ^ (-(A + 3)) := Finset.sum_le_sum hinner
      _ = Cper * Y * L ^ (-(A + 3)) * ∑ p ∈ Tset, (1 / (dd p : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hdR := hdd_pos p hp; field_simp [hdR.ne']; try ring
      _ ≤ Cper * Y * L ^ (-(A + 3)) * (1 + Real.log (Z : ℝ)) ^ 3 := by apply mul_le_mul_of_nonneg_left hrecip; have hL0 : 0 ≤ L ^ (-(A + 3)) := Real.rpow_nonneg hLpos.le _; positivity
      _ ≤ Cper * Y * L ^ (-(A + 3)) * (27 * L ^ 3) := by apply mul_le_mul_of_nonneg_left hlogZ3; have hL0 : 0 ≤ L ^ (-(A + 3)) := Real.rpow_nonneg hLpos.le _; positivity
      _ = 27 * Cper * Y * L ^ (-A) := by
          have hLpow : L ^ (-(A + 3)) * L ^ (3 : ℕ) = L ^ (-A) := by rw [← Real.rpow_natCast L 3, ← Real.rpow_add hLpos]; congr 1; ring
          calc Cper * Y * L ^ (-(A + 3)) * (27 * L ^ 3)
            = 27 * Cper * Y * (L ^ (-(A + 3)) * L ^ (3 : ℕ)) := by ring
            _ = 27 * Cper * Y * L ^ (-A) := by rw [hLpow]
      _ ≤ Cbnd * Y * L ^ (-A) := by
          have hcoef : 27 * Cper ≤ Cbnd := (by dsimp [Cbnd]; linarith); have hY0 : (0 : ℝ) ≤ Y := hYpos.le; have hL0 : (0 : ℝ) ≤ L ^ (-A) := Real.rpow_nonneg hLpos.le _
          calc 27 * Cper * Y * L ^ (-A) = (27 * Cper) * (Y * L ^ (-A)) := by ring
            _ ≤ Cbnd * (Y * L ^ (-A)) := mul_le_mul_of_nonneg_right hcoef (by positivity)
            _ = Cbnd * Y * L ^ (-A) := by ring
  change |∑ m ∈ rightInterval ε x,
      (v / D x m) * (upperK ε Y m - upperKept ε Y m) * Kf m| ≤
    (Xmax + Cbnd + 1) * Y * L ^ (-A)
  rw [hSD_eq]; refine hSD_bound.trans ?_; have hXnn : 0 ≤ Xmax := (by dsimp [Xmax]; linarith [hXh1, Real.exp_pos 1000, Real.exp_pos Xe1]); have hL0 : (0 : ℝ) ≤ L ^ (-A) := Real.rpow_nonneg hLpos.le _; have h1 : Cbnd ≤ Xmax + Cbnd + 1 := by linarith
  calc Cbnd * Y * L ^ (-A) = Cbnd * (Y * L ^ (-A)) := by ring
    _ ≤ (Xmax + Cbnd + 1) * (Y * L ^ (-A)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (Xmax + Cbnd + 1) * Y * L ^ (-A) := by ring
private theorem H_pointwise_bound_b1u23 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ} (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x, |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ∀ y : ℝ, 9 * x ^ (11 / 20 + ε) / 4 ≤ y → y ≤ 3 * x ^ (11 / 20 + ε) → ‖route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA; obtain ⟨CR, hCR⟩ := rough_part_bound_b1u23 hε hε8 v hc hDc hDLip hA; obtain ⟨CD, hCD⟩ := deleted_part_bound_b1u23 hε hε8 v hc hDc hDLip hA; let C1 : ℝ := max CR 0; let C2 : ℝ := max CD 0; let Cf : ℝ := max (max (C1 + C2) (Real.exp 1000)) 2; have hC1CR : CR ≤ C1 := le_max_left _ _; have hC2CD : CD ≤ C2 := le_max_left _ _; have hC1nn : 0 ≤ C1 := le_max_right _ _; have hC2nn : 0 ≤ C2 := le_max_right _ _; have hC1sum : C1 ≤ C1 + C2 := le_add_of_nonneg_right hC2nn; have hC2sum : C2 ≤ C1 + C2 := le_add_of_nonneg_left hC1nn
  have hCR_le_Cf : CR ≤ Cf :=
    le_trans (le_trans hC1CR hC1sum) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hCD_le_Cf : CD ≤ Cf :=
    le_trans (le_trans hC2CD hC2sum) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨Cf, fun x hx q hq1 hqQ y hy1 hy2 => ?_⟩
  have hxA : (max (C1 + C2) (Real.exp 1000)) ≤ x := le_trans (le_max_left _ _) hx; have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx; have hxCD : CD ≤ x := le_trans hCD_le_Cf hx; have hxCR : CR ≤ x := le_trans hCR_le_Cf hx; have hxexp : Real.exp 1000 ≤ x := le_trans (le_max_right _ _) hxA; have hx1 : 1 ≤ x := (by linarith); have hxgt1 : 1 < x := (by linarith); have hxpos : 0 < x := (by linarith); have hL1000 : (1000 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxexp; have hYpos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxpos _
  have hY2 : 2 ≤ x ^ (11 / 20 + ε) := by
    have hlogY : Real.log (x ^ (11 / 20 + ε)) = (11 / 20 + ε) * Real.log x :=
      Real.log_rpow hxpos _
    have hlogY550 : (550 : ℝ) ≤ Real.log (x ^ (11 / 20 + ε)) := (by rw [hlogY]; nlinarith [hL1000, hε.le]); have h : (2 : ℝ) ≤ Real.exp 550 := by have := Real.add_one_le_exp (550 : ℝ); linarith
    have hleq : Real.exp 550 ≤ Real.exp (Real.log (x ^ (11 / 20 + ε))) :=
      Real.exp_le_exp.mpr hlogY550
    rw [Real.exp_log hYpos] at hleq; linarith [h, hleq]
  let S : ℝ := ∑ m ∈ rightInterval ε x,
      (v / D x m) * upperRawWeight ε (x ^ (11 / 20 + ε)) m *
        (Real.sqrt (y / (m : ℝ)) *
          (Real.sin (Real.exp (Real.log x ^ (1 / 3 : ℝ)) *
              Real.log (y / (m : ℝ))) / Real.log (y / (m : ℝ))))
  have hHsub := @route1129H_eq_sum_b1u23 ε hε v D x hx1 q y hy1 hy2
  have hterm : ∀ m ∈ rightInterval ε x,
      (((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) *
        ((1 : DirichletCharacter ℂ q) (m : ZMod q) : ℂ) *
        ((Real.sqrt (y / (m : ℝ)) : ℝ) : ℂ) *
        ((Real.sin (Real.exp (Real.log x ^ (1 / 3 : ℝ)) *
            Real.log (y / (m : ℝ))) / Real.log (y / (m : ℝ)) : ℝ) : ℂ)) =
      (((v / D x m) * upperRawWeight ε (x ^ (11 / 20 + ε)) m *
        (Real.sqrt (y / (m : ℝ)) *
          (Real.sin (Real.exp (Real.log x ^ (1 / 3 : ℝ)) *
              Real.log (y / (m : ℝ))) / Real.log (y / (m : ℝ)))) : ℝ) : ℂ) := by
    intro m hm
    have hcoeff : upperNormCoeff ε (fun x m => v / D x m) x m =
        (v / D x m) * upperRawWeight ε (x ^ (11 / 20 + ε)) m := by
      unfold upperNormCoeff; rw [if_pos ⟨hY2, hm⟩]
    rw [hcoeff]; by_cases hraw : upperRawWeight ε (x ^ (11 / 20 + ε)) m = 0
    · rw [hraw]; simp
    · have hm0 : m ≠ 0 := by
        have hmem := Finset.mem_Ioc.mp (by simpa only [rightInterval] using hm); have hfl : 1 ≤ ⌊x ^ (11 / 20 + ε)⌋₊ := (by apply Nat.le_floor; have h1 : (1 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx1 (by linarith [hε.le]); simpa using h1); omega
      have hqY : (q : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε := (by have h1 : (q : ℝ) ≤ (sieveQ ε x : ℝ) := (by exact_mod_cast hqQ); have h2 := sieveQ_lt_rough_level_b1u23 hε hε8 hxgt1; linarith); have hchi := chi_one_of_raw_ne_zero_b1u23 hε hY2 hq1 hqY hm0 hraw; rw [hchi]; push_cast; ring
  have hHnorm : ‖route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ≤
      (1 / Real.pi) * |S| := by
    rw [hHsub]
    have hsum_eq : ∑ m ∈ rightInterval ε x,
        (((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ) *
          ((1 : DirichletCharacter ℂ q) (m : ZMod q) : ℂ) *
          ((Real.sqrt (y / (m : ℝ)) : ℝ) : ℂ) *
          ((Real.sin (Real.exp (Real.log x ^ (1 / 3 : ℝ)) *
              Real.log (y / (m : ℝ))) / Real.log (y / (m : ℝ)) : ℝ) : ℂ)) = ((S : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl hterm
    rw [hsum_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi), Complex.norm_real, Real.norm_eq_abs]
  let SR : ℝ := ∑ m ∈ rightInterval ε x,
      (v / D x m) * upperRough m ((x ^ (11 / 20 + ε)) ^ upperC4 ε) *
        (Real.sqrt (y / (m : ℝ)) *
          (Real.sin (Real.exp (Real.log x ^ (1 / 3 : ℝ)) *
              Real.log (y / (m : ℝ))) / Real.log (y / (m : ℝ))))
  let SD : ℝ := ∑ m ∈ rightInterval ε x,
      (v / D x m) * (upperK ε (x ^ (11 / 20 + ε)) m -
          upperKept ε (x ^ (11 / 20 + ε)) m) *
        (Real.sqrt (y / (m : ℝ)) *
          (Real.sin (Real.exp (Real.log x ^ (1 / 3 : ℝ)) *
              Real.log (y / (m : ℝ))) / Real.log (y / (m : ℝ))))
  have hS_split : S = SR + SD := by
    dsimp [S, SR, SD]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hY1 : (1 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx1 (by linarith [hε.le]); rw [raw_eq_rough_add_deleted_b1u23 hY1 m]; ring
  have hSR := hCR x hxCR q hq1 hqQ y hy1 hy2; have hSD := hCD x hxCD q hq1 hqQ y hy1 hy2
  have hS_abs : |S| ≤ (CR + CD) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
    rw [hS_split]; have htri := abs_add_le SR SD
    have h1 : |SR| ≤ CR * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
      calc |SR| ≤ CR * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := hSR
        _ = CR * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
    have h2 : |SD| ≤ CD * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
      calc |SD| ≤ CD * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := hSD
        _ = CD * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
    calc |SR + SD| ≤ |SR| + |SD| := htri
      _ ≤ CR * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) +
            CD * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := add_le_add h1 h2
      _ = (CR + CD) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
  have hpi1 : (1 : ℝ) ≤ Real.pi := (by linarith [Real.pi_gt_three]); have hinvpi : 1 / Real.pi ≤ 1 := (by rw [div_le_one Real.pi_pos]; exact hpi1); have hYLA : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) := (by have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1; positivity); have hCRCD_le : CR + CD ≤ Cf := (by have hsum1 : CR + CD ≤ C1 + C2 := add_le_add hC1CR hC2CD; exact le_trans hsum1 (le_trans (le_max_left _ _) (le_max_left _ _))); have hLAn : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _; have hYnn : 0 ≤ x ^ (11 / 20 + ε) := hYpos.le
  calc ‖route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖
      ≤ (1 / Real.pi) * |S| := hHnorm
    _ ≤ 1 * |S| := mul_le_mul_of_nonneg_right hinvpi (abs_nonneg S)
    _ = |S| := one_mul _
    _ ≤ (CR + CD) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := hS_abs
    _ ≤ Cf * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right hCRCD_le hYLA
    _ = Cf * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring
private theorem H_integral_of_pointwise_b1u23 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ} (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x, |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z → z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) → ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)), ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤ C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA; obtain ⟨CH, hCH⟩ := H_pointwise_bound_b1u23 hε hε8 v hc hDc hDLip (A + 1) (by linarith)
  refine ⟨max (108 * CH ^ 2) (max CH (Real.exp 1)),
    fun x hx q hq hqQ z hzl hzu => ?_⟩
  have hxC : CH ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx; have hxe : Real.exp 1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx; have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe; have hL1 : 1 ≤ Real.log x := (by have h := Real.log_le_log (Real.exp_pos 1) hxe; rwa [Real.log_exp] at h); have hLpos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hL1; set Y : ℝ := x ^ (11 / 20 + ε) with hYdef; set Q : ℝ := (q : ℝ) * (sieveQ ε x : ℝ) with hQdef; have hY0 : 0 < Y := Real.rpow_pos_of_pos hx0 _; have hQ0 : 0 ≤ Q := (by positivity); have hzl' : Q / (6 * Y) ≤ z := (by rw [hQdef, hYdef]; simpa only [Nat.cast_mul] using hzl); have hz0 : 0 ≤ z := le_trans (div_nonneg hQ0 (by positivity)) hzl'; have hzu' : z ≤ 6 * Q / Y := by rw [hQdef, hYdef]; simpa only [Nat.cast_mul, mul_assoc] using hzu
  have hzsq : z ^ 2 * Y ^ 2 ≤ 36 * Q ^ 2 := by
    have h1 : z ^ 2 ≤ (6 * Q / Y) ^ 2 := pow_le_pow_left₀ hz0 hzu' 2; have h2 : (6 * Q / Y) ^ 2 = 36 * Q ^ 2 / Y ^ 2 := (by field_simp; ring); rw [h2] at h1
    calc z ^ 2 * Y ^ 2 ≤ (36 * Q ^ 2 / Y ^ 2) * Y ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg Y)
      _ = 36 * Q ^ 2 := by field_simp
  have hL2 : (Real.log x ^ (-(A + 1))) ^ 2 ≤ Real.log x ^ (-A) := by
    have hsq : (Real.log x ^ (-(A + 1))) ^ 2 =
        Real.log x ^ (-(A + 1) + -(A + 1)) := by
      rw [sq, ← Real.rpow_add hLpos]
    rw [hsq]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hpt : ∀ y ∈ Set.Icc (9 * Y / 4) (3 * Y),
      ‖(z : ℂ) * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
        36 * CH ^ 2 * Q ^ 2 * Real.log x ^ (-A) := by
    intro y hy; have hy' : 9 * x ^ (11 / 20 + ε) / 4 ≤ y ∧ y ≤ 3 * x ^ (11 / 20 + ε) := (by rw [hYdef] at hy; exact ⟨hy.1, hy.2⟩); have hH := hCH x hxC q hq hqQ y hy'.1 hy'.2
    have hHsq : ‖route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
        (CH * Y * Real.log x ^ (-(A + 1))) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2; rw [hYdef]; exact hH
    have hnorm : ‖(z : ℂ) * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2
        = z ^ 2 * ‖route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz0, mul_pow]
    have hstep : z ^ 2 * ‖route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
        z ^ 2 * (CH * Y * Real.log x ^ (-(A + 1))) ^ 2 :=
      mul_le_mul_of_nonneg_left hHsq (sq_nonneg z)
    have hCH2 : 0 ≤ CH ^ 2 := sq_nonneg CH
    calc ‖(z : ℂ) * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2
        ≤ z ^ 2 * (CH * Y * Real.log x ^ (-(A + 1))) ^ 2 := by rw [hnorm]; exact hstep
      _ = CH ^ 2 * (z ^ 2 * Y ^ 2) * (Real.log x ^ (-(A + 1))) ^ 2 := by ring
      _ ≤ CH ^ 2 * (36 * Q ^ 2) * Real.log x ^ (-A) := by
            have h1 : CH ^ 2 * (z ^ 2 * Y ^ 2) ≤ CH ^ 2 * (36 * Q ^ 2) :=
              mul_le_mul_of_nonneg_left hzsq hCH2
            have h2 : 0 ≤ CH ^ 2 * (36 * Q ^ 2) := (by positivity); exact mul_le_mul h1 hL2 (sq_nonneg _) h2
      _ = 36 * CH ^ 2 * Q ^ 2 * Real.log x ^ (-A) := by ring
  have hab : 9 * Y / 4 ≤ 3 * Y := (by linarith); have hsub : Set.uIcc (9 * Y / 4) (3 * Y) ⊆ Set.Ioi (0 : ℝ) := (by rw [Set.uIcc_of_le hab]; intro y hy; have ha0 : 0 < 9 * Y / 4 := (by positivity); exact lt_of_lt_of_le ha0 hy.1); obtain ⟨_, hHc0⟩ := route1129_523_continuity ε
    (upperNormCoeff ε (fun x m => v / D x m)) x q hz0
  have hint : IntervalIntegrable
      (fun y => ‖(z : ℂ) * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2)
      volume (9 * Y / 4) (3 * Y) :=
    (((continuousOn_const.mul (hHc0.mono hsub)).norm).pow 2).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hab hint intervalIntegrable_const
    (fun y hy => hpt y hy)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; have hlen : 3 * Y - 9 * Y / 4 ≤ 3 * Y := (by linarith); have hfac : 0 ≤ 36 * CH ^ 2 * Q ^ 2 * Real.log x ^ (-A) := by positivity
  have hfin : (36 * CH ^ 2 * Q ^ 2 * Real.log x ^ (-A)) * (3 * Y - 9 * Y / 4) ≤
      108 * CH ^ 2 * Q ^ 2 * Y * Real.log x ^ (-A) := by
    calc (36 * CH ^ 2 * Q ^ 2 * Real.log x ^ (-A)) * (3 * Y - 9 * Y / 4)
        ≤ (36 * CH ^ 2 * Q ^ 2 * Real.log x ^ (-A)) * (3 * Y) :=
          mul_le_mul_of_nonneg_left hlen hfac
      _ = 108 * CH ^ 2 * Q ^ 2 * Y * Real.log x ^ (-A) := by ring
  have hmono' : ∫ y in (9 * Y / 4)..(3 * Y),
      ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
      (36 * CH ^ 2 * Q ^ 2 * Real.log x ^ (-A)) * (3 * Y - 9 * Y / 4) := by
    refine hmono.trans (le_of_eq ?_); ring
  have hcle : 108 * CH ^ 2 ≤ max (108 * CH ^ 2) (max CH (Real.exp 1)) := le_max_left _ _; have hnonneg : 0 ≤ Q ^ 2 * Y * Real.log x ^ (-A) := by positivity
  have hbig : ∫ y in (9 * Y / 4)..(3 * Y),
      ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
      max (108 * CH ^ 2) (max CH (Real.exp 1)) * Q ^ 2 * Y * Real.log x ^ (-A) := by
    calc ∫ y in (9 * Y / 4)..(3 * Y),
        ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2
        ≤ 108 * CH ^ 2 * (Q ^ 2 * Y * Real.log x ^ (-A)) := by refine (hmono'.trans hfin).trans (le_of_eq ?_); ring
      _ ≤ max (108 * CH ^ 2) (max CH (Real.exp 1)) *
            (Q ^ 2 * Y * Real.log x ^ (-A)) :=
          mul_le_mul_of_nonneg_right hcle hnonneg
      _ = max (108 * CH ^ 2) (max CH (Real.exp 1)) * Q ^ 2 * Y * Real.log x ^ (-A) := by ring
  simpa only [hYdef, hQdef] using hbig
/-- LEAF: Integral decomposition step. Splitting
`route1129W = (route1129W - z * route1129H) + z * route1129H` and integrating the
squared-norm triangle inequality over `[9Y/4, 3Y]` bounds the squared `W` integral by
twice the squared difference integral plus twice the squared `z * route1129H` integral. -/
private theorem b1u23_reference_integral_split
    {ε : ℝ} (v : ℝ) {D : ℝ → ℕ → ℝ} (x : ℝ) (hx : 1 ≤ x)
    (q : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
      2 * (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) +
      2 * (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) := by
  let Y := x ^ (11 / 20 + ε)
  let a := 9 * Y / 4
  let b := 3 * Y
  let W := fun y => route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z
  let H := fun y => (z : ℂ) * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y
  have hY : 0 < Y := Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hs : Set.uIcc a b ⊆ Set.Ioi (0 : ℝ) := by
    rw [Set.uIcc_of_le hab]
    exact fun _ hy => ha.trans_le hy.1
  obtain ⟨hW, hH⟩ := route1129_523_continuity ε
    (upperNormCoeff ε (fun x m => v / D x m)) x q hz
  have hWc : ContinuousOn W (Set.uIcc a b) := hW.mono hs
  have hHc : ContinuousOn H (Set.uIcc a b) := continuousOn_const.mul (hH.mono hs)
  have hW2 : IntervalIntegrable (fun y => ‖W y‖ ^ 2) volume a b :=
    (hWc.norm.pow 2).intervalIntegrable
  have hH2 : IntervalIntegrable (fun y => ‖H y‖ ^ 2) volume a b :=
    (hHc.norm.pow 2).intervalIntegrable
  have hD2 : IntervalIntegrable (fun y => ‖W y - H y‖ ^ 2) volume a b :=
    ((hWc.sub hHc).norm.pow 2).intervalIntegrable
  change (∫ y in a..b, ‖W y‖ ^ 2) ≤
    2 * (∫ y in a..b, ‖W y - H y‖ ^ 2) + 2 * (∫ y in a..b, ‖H y‖ ^ 2)
  calc
    _ ≤ ∫ y in a..b, 2 * ‖W y - H y‖ ^ 2 + 2 * ‖H y‖ ^ 2 := by
      apply intervalIntegral.integral_mono_on hab hW2 ((hD2.const_mul 2).add (hH2.const_mul 2))
      intro y _
      simpa only [sub_add_cancel] using upslack_norm_add_sq (W y - H y) (H y)
    _ = _ := by
      rw [intervalIntegral.integral_add (hD2.const_mul 2) (hH2.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- LEAF: Difference-term estimate on the second upper window. The squared integral of
`route1129W - z * route1129H` over `[9Y/4, 3Y]` is at most the stated size, with the
same shape of constant as the target. -/
private theorem b1u23_reference_diff_bound
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ)
    {D : ℝ → ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
            z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, hC⟩ := route1129_leaf_523 hε hε8 v hc hDc A hA
  refine ⟨max C 1, fun x hx q hq hqQ z hz1 hz2 => ?_⟩
  have hxC := (le_max_left C 1).trans hx
  have hx1 := (le_max_right C 1).trans hx
  obtain ⟨hint, hbound⟩ := hC x hxC q hq hqQ z hz1 hz2
  let Y := x ^ (11 / 20 + ε)
  have hY : 0 ≤ Y := Real.rpow_nonneg (zero_le_one.trans hx1) _
  have hscale : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hY) (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  refine (intervalIntegral.integral_mono_interval
    (show Y / 2 ≤ 9 * Y / 4 by linarith) (show 9 * Y / 4 ≤ 3 * Y by linarith)
    le_rfl (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) hint).trans (hbound.trans ?_)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_left C 1) hscale

/-- LEAF: Reference `H` term estimate on the second upper window. The squared integral of
`z * route1129H` over `[9Y/4, 3Y]` is at most the stated size. -/
private theorem b1u23_reference_H_bound
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  exact H_integral_of_pointwise_b1u23 hε hε8 v hc hDc hDLip

/-- LEAF: Nonnegativity of the common size factor
`((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)` for `x >= 1`,
so the constants in the two integral bounds can be compared after multiplication. -/
private theorem b1u23_reference_factor_nonneg
    {ε : ℝ} (x : ℝ) (hx : 1 ≤ x) (q : ℕ) (A : ℝ) :
    0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hx) _))
    (Real.rpow_nonneg (Real.log_nonneg hx) _)

/-- The second upper-window reference estimate, assembled from the integral decomposition,
the difference-term estimate, the `H`-term estimate and the nonnegativity of the common
factor. -/
private theorem b1u23_reference_bound_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, hC1⟩ :=
    b1u23_reference_diff_bound
      (ε := ε) (D := D) (c := c) hε hε8 v hc hDc A hA
  obtain ⟨C2, hC2⟩ :=
    b1u23_reference_H_bound
      h4 h9 hε hε8 v hc hDc hDLip A hA
  refine ⟨2 * |C1| + 2 * |C2| + 2, fun x hx q hq hqQ z hzlo hzhi => ?_⟩
  have hxC1 : C1 ≤ x := by
    linarith [le_abs_self C1, abs_nonneg C1, abs_nonneg C2]
  have hxC2 : C2 ≤ x := by
    linarith [le_abs_self C2, abs_nonneg C1, abs_nonneg C2]
  have hx1 : 1 ≤ x := by
    linarith [abs_nonneg C1, abs_nonneg C2]
  have hYpos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hz0 : 0 ≤ z := by
    refine le_trans (div_nonneg ?_ ?_) hzlo
    · positivity
    · linarith
  have htri :=
    b1u23_reference_integral_split
      (ε := ε) v (D := D) x hx1 q z hz0
  have hdiff0 := hC1 x hxC1 q hq hqQ z hzlo hzhi
  have hH0 := hC2 x hxC2 q hq hqQ z hzlo hzhi
  have hR : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    b1u23_reference_factor_nonneg
      (ε := ε) x hx1 q A
  have e : ∀ c' : ℝ,
      c' * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) =
        c' * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    fun c' => by ring
  rw [e] at hdiff0 hH0 ⊢
  have hdiff_abs :
      ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
          z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
        |C1| * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    hdiff0.trans (mul_le_mul_of_nonneg_right (le_abs_self C1) hR)
  have hH_abs :
      ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2 ≤
        |C2| * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    hH0.trans (mul_le_mul_of_nonneg_right (le_abs_self C2) hR)
  calc
    ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
        ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2
      ≤ 2 * (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z -
            z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) +
        2 * (∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖z * route1129H ε (upperNormCoeff ε (fun x m => v / D x m)) x q y‖ ^ 2) := htri
    _ ≤ 2 * (|C1| * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A))) +
        2 * (|C2| * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A))) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hdiff_abs (by norm_num))
        (mul_le_mul_of_nonneg_left hH_abs (by norm_num))
    _ = (2 * |C1| + 2 * |C2|) *
          (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
      ring
    _ ≤ (2 * |C1| + 2 * |C2| + 2) *
          (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
      exact mul_le_mul_of_nonneg_right (by linarith) hR
    _ = (2 * |C1| + 2 * |C2| + 2) *
          (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
      ring


private theorem b1u23_filter_empty
    {ε x y z : ℝ} (hY : 0 < x ^ (11 / 20 + ε))
    (hy : 9 * x ^ (11 / 20 + ε) / 4 ≤ y) :
    (rightInterval ε x).filter
      (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z) = ∅ := by
  ext m
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hmJ, hy_m, -⟩
    unfold rightInterval at hmJ
    rw [Finset.mem_Ioc] at hmJ
    have hm_le : (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := by
      have h1 : (m : ℝ) ≤ (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) := by exact_mod_cast hmJ.2
      exact h1.trans (Nat.floor_le (by linarith))
    linarith
  · intro h
    exact (Finset.notMem_empty m h).elim

private theorem b1u23_integrand_eq_reference
    {ε x v : ℝ} (hx : 1 ≤ x) {D : ℝ → ℕ → ℝ} (q : ℕ) (z : ℝ) :
    ∀ y ∈ Set.uIcc (9 * x ^ (11 / 20 + ε) / 4) (3 * x ^ (11 / 20 + ε)),
      ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
        route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 =
      ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 := by
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hle : 9 * x ^ (11 / 20 + ε) / 4 ≤ 3 * x ^ (11 / 20 + ε) := by linarith
  intro y hy
  have hy' : 9 * x ^ (11 / 20 + ε) / 4 ≤ y := by
    rw [Set.uIcc_of_le hle] at hy
    exact hy.1
  rw [b1u23_filter_empty
    (ε := ε) (x := x) (y := y) (z := z) hY hy']
  simp

private theorem b1u23_integral_eq_reference
    {ε x v : ℝ} (hx : 1 ≤ x) {D : ℝ → ℕ → ℝ} (q : ℕ) (z : ℝ) :
    ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
      ‖(∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
        route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 =
    ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
      ‖route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 :=
  intervalIntegral.integral_congr
    (fun y hy => b1u23_integrand_eq_reference hx q z y hy)

/-- Job B1 unit 23: the second upper-window estimate, from the empty filter and the copied
reference bound. -/
theorem LEAF_f8732_principal_upper_window_second_b1
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (9 * x ^ (11 / 20 + ε) / 4)..(3 * x ^ (11 / 20 + ε)),
          ‖(∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
            route1129W ε (upperNormCoeff ε (fun x m => v / D x m)) x q y z‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, hC⟩ :=
    b1u23_reference_bound_split h4 h9 hε hε8 v hc hDc hDLip A hA
  refine ⟨max C 1, fun x hx q hq hqQ z hzlo hzhi => ?_⟩
  have hxC : C ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hY : 0 ≤ x ^ (11 / 20 + ε) :=
    (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hx1) _).le
  have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL _
  have hR : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hY) hLA
  rw [b1u23_integral_eq_reference hx1 q z]
  calc
    _ ≤ C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
      hC x hxC q hq hqQ z hzlo hzhi
    _ = C * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
    _ ≤ max C 1 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
      mul_le_mul_of_nonneg_right (le_max_left C 1) hR
    _ = max C 1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring

end LeanLab.BHP1997.DecompF8732
