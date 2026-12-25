import Mathlib

open Filter Asymptotics

/-- The target `local_arc_core_unit_scale1622` is false as stated: the factor
`log N ^ 13 * (N ^ (-1/7) + N ^ (-1/14))` tends to `0`, so no constant `c` gives a lower bound
`C * N ≤ c * N * ...` for all large `N`. Witness `C = 1`. -/
theorem not_local_arc_core_unit_scale1622_plin :
    ¬ (∀ (C : ℝ), 0 < C →
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      C * (N : ℝ) ≤ c * (N : ℝ) * Real.log N ^ 13 *
        (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / Real.sqrt ((N : ℝ) ^ (1 / 7 : ℝ)))) := by
  intro h
  obtain ⟨c, hc, N0, hN⟩ := h 1 one_pos
  -- g x = log x ^ 13 * (x^(-1/7) + x^(-1/14)) → 0
  have hlog : Tendsto (fun x : ℝ => Real.log x ^ 13 / x ^ (1 / 14 : ℝ)) atTop (nhds 0) := by
    have := (isLittleO_log_rpow_rpow_atTop (s := 1/14) 13 (by norm_num)).tendsto_div_nhds_zero
    refine this.congr (fun x => ?_)
    have := Real.rpow_natCast (Real.log x) 13
    norm_num at this ⊢
  have hlim : Tendsto (fun x : ℝ => c * (Real.log x ^ 13 / x ^ (1 / 14 : ℝ)) * 2) atTop (nhds 0) := by
    simpa using (hlog.const_mul c).mul_const 2
  have hev := (hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  have hev2 := hev.and (eventually_gt_atTop (1:ℝ))
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev2
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℕ, N0 < N ∧ M < (N : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max M (N0 : ℝ))
    exact ⟨N, by exact_mod_cast lt_of_le_of_lt (le_max_right _ _) hN, lt_of_le_of_lt (le_max_left _ _) hN⟩
  have h1 := hN N hN1
  obtain ⟨hs, hx1⟩ := hM N hN2.le
  have hx0 : (0:ℝ) < N := by linarith
  have hp : (0:ℝ) < (N:ℝ) ^ (1/14:ℝ) := Real.rpow_pos_of_pos hx0 _
  have hsq : Real.sqrt ((N:ℝ) ^ (1/7:ℝ)) = (N:ℝ) ^ (1/14:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; norm_num
  have h7 : (N:ℝ) ^ (1/7:ℝ) = ((N:ℝ) ^ (1/14:ℝ)) * ((N:ℝ) ^ (1/14:ℝ)) := by
    rw [← Real.rpow_add hx0]; norm_num
  have hge : (1:ℝ) ≤ (N:ℝ) ^ (1/14:ℝ) := Real.one_le_rpow hx1.le (by norm_num)
  rw [hsq, h7] at h1
  -- 1/(a*a) ≤ 1/a since a ≥ 1
  set a := (N:ℝ) ^ (1/14:ℝ)
  have hA : 1 / (a * a) ≤ 1 / a := by
    apply one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have hL : 0 ≤ Real.log N ^ 13 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ N by linarith)
    positivity
  have h2 : 1 * (N:ℝ) ≤ c * (N:ℝ) * Real.log N ^ 13 * (2 / a) := by
    refine h1.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : 1 / (a * a) + 1 / a ≤ 2 / a := by linarith [hA, show 2 / a = 1 / a + 1 / a by ring]
    exact this
  have h3 : c * (Real.log N ^ 13 / a) * 2 < 1 := hs
  have : c * (N:ℝ) * Real.log N ^ 13 * (2 / a) = (N:ℝ) * (c * (Real.log N ^ 13 / a) * 2) := by
    field_simp
  rw [this] at h2
  nlinarith

#print axioms not_local_arc_core_unit_scale1622_plin
