import LeanLab.Cai2002.SPLIT_leaf_wu_R2_large_dyadic_pps_coprime_removal

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

private lemma priv_log_le_sqrt_of_256_q7x2_z8m4 {x : ℝ} (hx : 256 ≤ x) :
    Real.log x ≤ x ^ (1 / 2 : ℝ) := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have h1 : Real.log x ≤ x ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) :=
    Real.log_le_rpow_div hx0 (by norm_num)
  have h4pow : (4 : ℝ) ^ (4 : ℝ) = 256 := by
    rw [Real.rpow_ofNat]; norm_num
  have h4le : ((4 : ℝ) ^ (4 : ℝ)) ≤ x := by rw [h4pow]; linarith
  have h4r : ((4 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = 4 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
  have h4le' : (4 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
    calc (4 : ℝ) = ((4 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := h4r.symm
      _ ≤ x ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _) h4le (by norm_num)
  have hx14pos : (0 : ℝ) ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hx0 _
  have hmul : (4 : ℝ) * x ^ (1 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
    nlinarith [h4le', hx14pos]
  have hsq : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hxpos]
    norm_num
  have hdiv : x ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) = 4 * x ^ (1 / 4 : ℝ) := by ring
  rw [hdiv] at h1
  linarith [h1, hmul, hsq]

/-- The leaf statement is false: with theta = 1, epsilon = 1/10, A = C = B = 1 and
Q' at its upper bound, the left side grows like x^(19/10) log x while the right side
grows like x^(3/2) / log^7 x, so no constant K works. -/
theorem not_leaf_wu_R2_large_dyadic_pps_coprime_removal_error_algebra :
    ¬ (type_of% @leaf_wu_R2_large_dyadic_pps_coprime_removal_error_algebra) := by
  intro H
  obtain ⟨K, hK, x0, Hx⟩ :=
    H 1 (1 / 10) 1 1 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  set x : ℝ := max (max x0 (Real.exp 1)) (max 256 ((K / 4) ^ ((5 : ℝ) / 2) + 1)) with hxdef
  have hx0le : x0 ≤ x := by
    rw [hxdef]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hxe : Real.exp 1 ≤ x := by
    rw [hxdef]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hx256 : (256 : ℝ) ≤ x := by
    rw [hxdef]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hxKge : (K / 4) ^ ((5 : ℝ) / 2) + 1 ≤ x := by
    rw [hxdef]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hxKgt : (K / 4) ^ ((5 : ℝ) / 2) < x := by linarith
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hLpos : 0 < Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hxe
    rw [Real.log_exp] at h
    linarith
  have hL1 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hxe
    rw [Real.log_exp] at h
    exact h
  set L : ℝ := Real.log x with hLdef
  have hLpos' : 0 < L := by rwa [hLdef]
  have hL1' : 1 ≤ L := by rwa [hLdef]
  set Q' : ℝ := x ^ (1 / 2 : ℝ) / L with hQ'def
  have hQ'1 : 1 ≤ Q' := by
    have hlogs := priv_log_le_sqrt_of_256_q7x2_z8m4 hx256
    rw [hQ'def, le_div_iff₀ hLpos']
    simpa [hLdef] using hlogs
  have hQ'le : Q' ≤ x ^ (1 - 1 / 2 : ℝ) / Real.log x ^ (1 : ℝ) := by
    rw [hQ'def, hLdef, Real.rpow_one]
    norm_num
  have hineq := Hx x (le_trans hx0le le_rfl) Q' hQ'1 hQ'le
  set F : ℝ := ((⌊x ^ (9 / 10 : ℝ)⌋₊ : ℕ) : ℝ) with hFdef
  have hineq_simp : 4 * Q' ^ 2 * (L ^ 3 * (F + 1)) ≤ K * Q' * x / L ^ 6 := by
    have h1 := hineq
    simp only [one_mul, Real.rpow_one] at h1
    rw [show (5 * (1 : ℝ) - 3) / 2 - (1 / 10 : ℝ) = (9 / 10 : ℝ) by norm_num] at h1
    rw [show (1 : ℝ) + 5 = (6 : ℝ) by norm_num, Real.rpow_ofNat] at h1
    have hxdiv : x * F / x = F := by field_simp [hxpos.ne']
    rw [hxdiv] at h1
    simpa [hLdef] using h1
  have hQ'2 : Q' ^ 2 = x / L ^ 2 := by
    rw [hQ'def, div_pow]
    congr 1
    have h := Real.rpow_mul hxpos.le (1 / 2 : ℝ) (2 : ℝ)
    rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one] at h
    simpa using h.symm
  have hx32 : x ^ (1 / 2 : ℝ) * x = x ^ (3 / 2 : ℝ) := by
    calc x ^ (1 / 2 : ℝ) * x = x ^ (1 / 2 : ℝ) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ (1 / 2 + 1 : ℝ) := (Real.rpow_add hxpos _ _).symm
      _ = x ^ (3 / 2 : ℝ) := by norm_num
  have hLHS_eq : 4 * Q' ^ 2 * (L ^ 3 * (F + 1)) = 4 * x * L * (F + 1) := by
    rw [hQ'2]
    field_simp [hLpos'.ne']
  have hRHS_eq : K * Q' * x / L ^ 6 = K * x ^ (3 / 2 : ℝ) / L ^ 7 := by
    rw [hQ'def]
    calc K * (x ^ (1 / 2 : ℝ) / L) * x / L ^ 6
        = K * (x ^ (1 / 2 : ℝ) * x) / (L * L ^ 6) := by field_simp [hLpos'.ne']
      _ = K * x ^ (3 / 2 : ℝ) / (L * L ^ 6) := by rw [hx32]
      _ = K * x ^ (3 / 2 : ℝ) / L ^ 7 := by ring
  have hmain : 4 * x * L * (F + 1) ≤ K * x ^ (3 / 2 : ℝ) / L ^ 7 := by
    rw [← hLHS_eq, ← hRHS_eq]
    exact hineq_simp
  have hFge : x ^ (9 / 10 : ℝ) ≤ F + 1 := by
    rw [hFdef]
    exact (Nat.lt_floor_add_one (x ^ (9 / 10 : ℝ))).le
  have hxL_nonneg : 0 ≤ 4 * x * L := by positivity
  have hstep1 : 4 * x * L * x ^ (9 / 10 : ℝ) ≤ 4 * x * L * (F + 1) :=
    mul_le_mul_of_nonneg_left hFge hxL_nonneg
  have hx1910 : x * x ^ (9 / 10 : ℝ) = x ^ (19 / 10 : ℝ) := by
    calc x * x ^ (9 / 10 : ℝ) = x ^ (1 : ℝ) * x ^ (9 / 10 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ (1 + 9 / 10 : ℝ) := (Real.rpow_add hxpos _ _).symm
      _ = x ^ (19 / 10 : ℝ) := by norm_num
  have hstep2 : 4 * x ^ (19 / 10 : ℝ) * L ≤ K * x ^ (3 / 2 : ℝ) / L ^ 7 := by
    have h := le_trans hstep1 hmain
    calc 4 * x ^ (19 / 10 : ℝ) * L
        = 4 * (x * x ^ (9 / 10 : ℝ)) * L := by rw [hx1910]
      _ = 4 * x * L * x ^ (9 / 10 : ℝ) := by ring
      _ ≤ K * x ^ (3 / 2 : ℝ) / L ^ 7 := h
  have hL7pos : 0 < L ^ 7 := pow_pos hLpos' 7
  have hstep3 := mul_le_mul_of_nonneg_right hstep2 hL7pos.le
  have hstep4 : 4 * x ^ (19 / 10 : ℝ) * L ^ 8 ≤ K * x ^ (3 / 2 : ℝ) := by
    have h : (4 * x ^ (19 / 10 : ℝ) * L) * L ^ 7 ≤
        (K * x ^ (3 / 2 : ℝ) / L ^ 7) * L ^ 7 := hstep3
    rw [div_mul_cancel₀ _ (pow_ne_zero 7 hLpos'.ne')] at h
    calc 4 * x ^ (19 / 10 : ℝ) * L ^ 8
        = (4 * x ^ (19 / 10 : ℝ) * L) * L ^ 7 := by ring
      _ ≤ K * x ^ (3 / 2 : ℝ) := h
  have hx32pos : 0 < x ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hstep5 : 4 * x ^ (2 / 5 : ℝ) * L ^ 8 ≤ K := by
    have heq : (4 * x ^ (19 / 10 : ℝ) * L ^ 8) / x ^ (3 / 2 : ℝ) =
        4 * x ^ (2 / 5 : ℝ) * L ^ 8 := by
      have hxsub : x ^ (19 / 10 : ℝ) / x ^ (3 / 2 : ℝ) = x ^ (2 / 5 : ℝ) := by
        rw [← Real.rpow_sub hxpos]
        norm_num
      calc (4 * x ^ (19 / 10 : ℝ) * L ^ 8) / x ^ (3 / 2 : ℝ)
          = 4 * (x ^ (19 / 10 : ℝ) / x ^ (3 / 2 : ℝ)) * L ^ 8 := by ring
        _ = 4 * x ^ (2 / 5 : ℝ) * L ^ 8 := by rw [hxsub]
    rw [← heq, div_le_iff₀ hx32pos]
    exact hstep4
  have hL8ge1 : (1 : ℝ) ≤ L ^ 8 := one_le_pow₀ hL1'
  have hx25pos : 0 < x ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hlower : 4 * x ^ (2 / 5 : ℝ) ≤ 4 * x ^ (2 / 5 : ℝ) * L ^ 8 := by
    have h := mul_le_mul_of_nonneg_left hL8ge1 (by positivity : (0 : ℝ) ≤ 4 * x ^ (2 / 5 : ℝ))
    simpa using h
  have hKbound : K < 4 * x ^ (2 / 5 : ℝ) := by
    have hbase : ((K / 4) ^ ((5 : ℝ) / 2)) ^ (2 / 5 : ℝ) = K / 4 := by
      rw [← Real.rpow_mul ((div_pos hK (by norm_num : (0 : ℝ) < 4)).le)]
      rw [show ((5 : ℝ) / 2) * (2 / 5) = 1 by norm_num, Real.rpow_one]
    have hlt : ((K / 4) ^ ((5 : ℝ) / 2)) ^ (2 / 5 : ℝ) < x ^ (2 / 5 : ℝ) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg (div_pos hK (by norm_num : (0 : ℝ) < 4)).le _) hxKgt (by norm_num)
    rw [hbase] at hlt
    linarith
  linarith

end LeanLab.Cai2002
