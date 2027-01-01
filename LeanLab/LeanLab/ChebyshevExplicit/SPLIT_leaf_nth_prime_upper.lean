/-
Split of `leaf_nth_prime_upper` in this folder: for every natural m at least 6 the m-th
prime is below m (log m + log log m). The finite range from 6 to 29 is checked directly,
and above 30 the proof combines an explicit prime-counting lower bound, a logarithmic ratio
estimate, and the floor index of m (log m + log log m). Each step is one LEAF below and
`leaf_nth_prime_upper_split` assembles them without the parent.
-/
import LeanLab.ChebyshevExplicit.SPLIT_rs_pi_gt_div_log

namespace LeanLab.ChebyshevExplicit.Novelty1615

/-- LEAF: finite base range from 6 through 29, where the target inequality is checked directly. -/
theorem leaf_nth_prime_upper_finite (m : ℕ) (hm : 6 ≤ m) (hm30 : m < 30) :
    (Nat.nth Nat.Prime (m - 1) : ℝ) < (m : ℝ) * (Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))) := by
  sorry

/-- LEAF: explicit lower bound for the prime counting function, n / (log n - 1 / 2) ≤ π n for every natural n at least 100. -/
theorem leaf_prime_counting_lower (n : ℕ) (hn : 100 ≤ n) :
    (n : ℝ) / (Real.log (n : ℝ) - 1 / 2) ≤ (Nat.primeCounting n : ℝ) := by
  sorry

/-- LEAF: logarithmic ratio bound, log (log m) / log m ≤ 2 / 5 for every natural m at least 30. -/
theorem leaf_log_log_ratio_le_two_fifths (m : ℕ) (hm : 30 ≤ m) :
    Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ) ≤ 2 / 5 := by
  sorry

/-- LEAF: lower size estimate for the real index, 100 ≤ m (log m + log log m) - 1 for every natural m at least 30. -/
theorem leaf_index_ge_hundred (m : ℕ) (hm : 30 ≤ m) :
    (100 : ℝ) ≤ (m : ℝ) * (Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))) - 1 := by
  sorry

/-- Assembly of the split: the target statement of `leaf_nth_prime_upper` from the four leaf estimates above, without the parent. -/
theorem leaf_nth_prime_upper_split (m : ℕ) (hm : 6 ≤ m) : (Nat.nth Nat.Prime (m - 1) : ℝ) < (m : ℝ) * (Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))) := by
  by_cases hm30 : m < 30
  · exact leaf_nth_prime_upper_finite m hm hm30
  · have hm30ge : 30 ≤ m := by omega
    set A : ℝ := Real.log (m : ℝ) with hAdef
    set B : ℝ := Real.log A with hBdef
    set X : ℝ := (m : ℝ) * (A + B) with hXdef
    have hmR : (30 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm30ge
    have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1 : (1 : ℝ) < (m : ℝ) := by linarith
    have h3m : (3 : ℝ) ≤ (m : ℝ) := by linarith
    have hA_ge : Real.log 3 ≤ A := by
      rw [hAdef]
      exact Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3m
    have hA1 : (1 : ℝ) < A := by linarith [Real.log_three_gt_d9]
    have hApos : 0 < A := by linarith
    have hBpos : 0 < B := by
      rw [hBdef]
      exact Real.log_pos hA1
    have hSpos : 0 < A + B := by linarith
    have hratio : B / A ≤ 2 / 5 := by
      have h := leaf_log_log_ratio_le_two_fifths m hm30ge
      rw [hBdef, hAdef]
      exact h
    have hlog_arg : Real.log (A + B) ≤ B + 1 / 2 - 2 / (m : ℝ) := by
      have hfactor : A + B = A * (1 + B / A) := by
        field_simp [hApos.ne']
      have h1u : 0 < 1 + B / A := by positivity
      have hlog_split : Real.log (A + B) = Real.log A + Real.log (1 + B / A) := by
        rw [hfactor, Real.log_mul hApos.ne' h1u.ne']
      rw [hBdef.symm] at hlog_split
      have hlog1u : Real.log (1 + B / A) ≤ B / A := by
        have h := Real.log_le_sub_one_of_pos h1u
        linarith
      have hmge20 : (20 : ℝ) ≤ (m : ℝ) := by linarith
      have hsmall : 2 / (m : ℝ) ≤ 1 / 10 := by
        rw [div_le_iff₀ hmpos]
        nlinarith
      have hrhs : (2 / 5 : ℝ) ≤ 1 / 2 - 2 / (m : ℝ) := by linarith
      linarith [hlog_split, hlog1u, hratio, hrhs]
    have hXlow : (100 : ℝ) ≤ X - 1 := by
      have h := leaf_index_ge_hundred m hm30ge
      rw [hXdef, hAdef, hBdef]
      exact h
    set N : ℕ := Nat.floor (X - 1) with hNdef
    have hXm1_pos : (0 : ℝ) ≤ X - 1 := by linarith
    have hN100 : 100 ≤ N := by
      rw [hNdef]
      exact Nat.le_floor hXlow
    have hNle : (N : ℝ) ≤ X - 1 := by
      rw [hNdef]
      exact Nat.floor_le hXm1_pos
    have hNge : X - 2 ≤ (N : ℝ) := by
      rw [hNdef]
      have hlt := Nat.lt_floor_add_one (X - 1)
      linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
      linarith
    have hNltX : (N : ℝ) < X := by linarith
    have hlogN_le_X : Real.log (N : ℝ) ≤ Real.log X :=
      Real.log_le_log hNpos (le_of_lt hNltX)
    have hXpos : 0 < X := by linarith
    have hlogX : Real.log X = A + Real.log (A + B) := by
      rw [hXdef, Real.log_mul hmpos.ne' hSpos.ne']
    have hlogN_bound : Real.log (N : ℝ) ≤ A + B + 1 / 2 - 2 / (m : ℝ) := by
      calc Real.log (N : ℝ) ≤ Real.log X := hlogN_le_X
        _ = A + Real.log (A + B) := hlogX
        _ ≤ A + B + 1 / 2 - 2 / (m : ℝ) := by linarith [hlog_arg]
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by
      have : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
      linarith
    have hlogN_min : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) hN2
    have hdenpos : 0 < Real.log (N : ℝ) - 1 / 2 := by
      linarith [Real.log_two_gt_d9]
    have hm_le_frac : (m : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ) - 1 / 2) := by
      rw [le_div_iff₀ hdenpos]
      have h1 : (m : ℝ) * (Real.log (N : ℝ) - 1 / 2) ≤
          (m : ℝ) * (A + B - 2 / (m : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hmpos.le
        linarith
      have h2 : (m : ℝ) * (A + B - 2 / (m : ℝ)) = X - 2 := by
        rw [hXdef]
        field_simp [hmpos.ne']
      rw [h2] at h1
      linarith
    have hlpi := leaf_prime_counting_lower N hN100
    have hm_le_pi_real : (m : ℝ) ≤ (Nat.primeCounting N : ℝ) := le_trans hm_le_frac hlpi
    have hm_le_pi : m ≤ Nat.primeCounting N := by exact_mod_cast hm_le_pi_real
    have hcount : m ≤ Nat.count Nat.Prime (N + 1) := by
      exact hm_le_pi
    have hmlt : m - 1 < Nat.count Nat.Prime (N + 1) := by omega
    have hnth_lt : Nat.nth Nat.Prime (m - 1) < N + 1 :=
      (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mp hmlt
    have hnth_ltR : (Nat.nth Nat.Prime (m - 1) : ℝ) < ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnth_lt
    have hN1le : ((N + 1 : ℕ) : ℝ) ≤ X := by
      have hc : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      rw [hc]
      linarith
    linarith

end LeanLab.ChebyshevExplicit.Novelty1615
