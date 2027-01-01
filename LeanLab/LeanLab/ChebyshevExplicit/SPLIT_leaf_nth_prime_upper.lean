/-
Split of `leaf_nth_prime_upper` in this folder: for every natural m at least 6 the m-th
prime is below m (log m + log log m). The finite range from 6 to 29 is checked directly,
and above 30 the proof combines an explicit prime-counting lower bound, a logarithmic ratio
estimate, and the floor index of m (log m + log log m). Each step is one LEAF below and
`leaf_nth_prime_upper_split` assembles them without the parent.
-/
import LeanLab.ChebyshevExplicit.SPLIT_rs_pi_gt_div_log

namespace LeanLab.ChebyshevExplicit.Novelty1615

/-- For `x ≥ 1`, `2 (x - 1) / (x + 1) ≤ log x`: the integrand comparison `t⁻¹ ≥ 4 (t + 1)⁻²`
integrated on `[1, x]`, proved as monotonicity of `fun t ↦ log t - 2 * (t - 1) / (t + 1)`. -/
private theorem log_ge_two_sub_div_add_one_q7n3 {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ Real.log x := by
  have hD : Convex ℝ (Set.Ici (1 : ℝ)) := convex_Ici 1
  set g : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1) with hg
  have hcont : ContinuousOn g (Set.Ici 1) := by
    apply ContinuousOn.sub
    · exact Real.continuousOn_log.mono (fun y hy => by
        rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [Set.mem_Ici.mp hy])
    · apply ContinuousOn.div (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
        (continuousOn_id.add continuousOn_const)
      intro y hy
      show y + 1 ≠ 0
      linarith [Set.mem_Ici.mp hy]
  have hdiff : DifferentiableOn ℝ g (interior (Set.Ici (1 : ℝ))) := by
    rw [interior_Ici]
    intro t ht
    have ht1' : 1 < t := Set.mem_Ioi.mp ht
    have ht0 : t ≠ 0 := by linarith
    have ht1 : t + 1 ≠ 0 := by linarith
    exact DifferentiableWithinAt.sub
      ((Real.differentiableAt_log ht0).differentiableWithinAt)
      (((differentiableAt_id.sub_const (1 : ℝ)).const_mul 2).div
        (differentiableAt_id.add_const (1 : ℝ)) ht1 |>.differentiableWithinAt)
  have hderiv : ∀ t ∈ interior (Set.Ici (1 : ℝ)), 0 ≤ deriv g t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht1' : 1 < t := Set.mem_Ioi.mp ht
    have ht0 : 0 < t := by linarith
    have ht1 : t + 1 ≠ 0 := by linarith
    have hd1 : DifferentiableAt ℝ Real.log t := Real.differentiableAt_log ht0.ne'
    have hd2 : DifferentiableAt ℝ (fun t' => 2 * (t' - 1)) t := by
      exact (by fun_prop : DifferentiableAt ℝ (fun t' => t' - 1) t).const_mul 2
    have hd3 : DifferentiableAt ℝ (fun t' => t' + 1) t := by fun_prop
    have hd4 : DifferentiableAt ℝ (fun t' => 2 * (t' - 1) / (t' + 1)) t := hd2.div hd3 ht1
    have hd2' : deriv (fun t' => 2 * (t' - 1)) t = 2 := by
      rw [deriv_const_mul (2 : ℝ) (by fun_prop : DifferentiableAt ℝ (fun t' => t' - 1) t)]
      have h : deriv (fun t' => t' - 1) t = 1 := by
        rw [show (fun t' => t' - 1) = (fun t' => t' - (1 : ℝ)) from rfl, deriv_sub_const (1 : ℝ)]
        exact deriv_id t
      rw [h]; norm_num
    have hd3' : deriv (fun t' => t' + 1) t = 1 := by
      rw [deriv_add_const (1 : ℝ)]
      exact deriv_id t
    have key : deriv g t = t⁻¹ - (2 * (t + 1) - (2 * (t - 1)) * 1) / (t + 1) ^ 2 := by
      rw [hg, show (fun t => Real.log t - 2 * (t - 1) / (t + 1))
          = Real.log - (fun t' => 2 * (t' - 1) / (t' + 1)) from rfl,
        deriv_sub hd1 hd4, Real.deriv_log]
      congr 1
      change deriv ((fun t' => (2 : ℝ) * (t' - 1)) / (fun t' => t' + (1 : ℝ))) t = _
      rw [deriv_div hd2 hd3 ht1, hd2', hd3']
    rw [key]
    have ht1' : (0:ℝ) < t * (t + 1) ^ 2 := by positivity
    field_simp [ht0.ne', ht1]
    nlinarith [sq_nonneg (t - 1)]
  have hmono : MonotoneOn g (Set.Ici 1) :=
    monotoneOn_of_deriv_nonneg hD hcont hdiff hderiv
  have h1 : g 1 = 0 := by simp [hg]
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [hg, Real.log_one] at hle
  linarith

/-- `exp 3 ≤ 30` from `exp 1 < 2.7182818286`. -/
private theorem exp3_le_thirty_q7n3 : Real.exp 3 ≤ (30 : ℝ) := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h3]
  calc Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 3
    _ ≤ 30 := by norm_num

/-- For `30 ≤ m`, `3 ≤ log m`. -/
private theorem log_ge_three_q7n3 (m : ℕ) (hm : 30 ≤ m) : (3 : ℝ) ≤ Real.log (m : ℝ) := by
  have hmR : (30 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h30 : (3 : ℝ) ≤ Real.log 30 :=
    (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 30)).mpr exp3_le_thirty_q7n3
  exact le_trans h30 (Real.log_le_log (by norm_num) hmR)

/-- Integer dyadic lower bound for `log m`: with `2 ^ k ≤ m`,
`k * (69/100) + 2 (m - 2 ^ k) / (m + 2 ^ k) ≤ log m`, using `69/100 < log 2`. -/
private theorem log_lower_dyadic_q7n3 {m k : ℕ} (hk : (2 : ℝ) ^ k ≤ (m : ℝ)) :
    (k : ℝ) * (69 / 100) + 2 * ((m : ℝ) - (2 : ℝ) ^ k) / ((m : ℝ) + (2 : ℝ) ^ k)
      ≤ Real.log (m : ℝ) := by
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := by
    have h := Nat.one_le_pow k 2 (by norm_num)
    exact_mod_cast h
  have h1 : (1 : ℝ) ≤ (m : ℝ) := le_trans h2k hk
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hq : (1 : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ k := by
    rw [le_div_iff₀ hpowpos]
    linarith [hk]
  have hlog : Real.log (m : ℝ) = (k : ℝ) * Real.log 2 + Real.log ((m : ℝ) / (2 : ℝ) ^ k) := by
    have hpow : Real.log ((2 : ℝ) ^ k) = (k : ℝ) * Real.log 2 := by
      rw [Real.log_pow]
    have hmul : (2 : ℝ) ^ k * ((m : ℝ) / (2 : ℝ) ^ k) = m := by field_simp
    calc Real.log (m : ℝ) = Real.log ((2 : ℝ) ^ k * ((m : ℝ) / (2 : ℝ) ^ k)) := by rw [hmul]
      _ = Real.log ((2 : ℝ) ^ k) + Real.log ((m : ℝ) / (2 : ℝ) ^ k) := by
            rw [Real.log_mul hpowpos.ne' (div_pos hmpos hpowpos).ne']
      _ = (k : ℝ) * Real.log 2 + Real.log ((m : ℝ) / (2 : ℝ) ^ k) := by rw [hpow]
  rw [hlog]
  have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogt := log_ge_two_sub_div_add_one_q7n3 hq
  have hkey : 2 * (((m : ℝ) / (2 : ℝ) ^ k) - 1) / (((m : ℝ) / (2 : ℝ) ^ k) + 1)
      = 2 * ((m : ℝ) - (2 : ℝ) ^ k) / ((m : ℝ) + (2 : ℝ) ^ k) := by
    field_simp [hpowpos.ne']
  have hlogt' : 2 * ((m : ℝ) - (2 : ℝ) ^ k) / ((m : ℝ) + (2 : ℝ) ^ k)
      ≤ Real.log ((m : ℝ) / (2 : ℝ) ^ k) := le_trans (le_of_eq hkey.symm) hlogt
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hlog2 hk0
  linarith

/-- One explicit step of the finite check: with `2 ^ k ≤ m` and the prime `P` below the bound
`m (log m + log log m)`, the `(m - 1)`-th prime is below `m (log m + log log m)`. -/
private theorem nth_prime_upper_step_q7n3 {m k P : ℕ} (hk : (2 : ℝ) ^ k ≤ (m : ℝ))
    (hb1 : (1 : ℝ) ≤ (k : ℝ) * (69 / 100) + 2 * ((m : ℝ) - (2 : ℝ) ^ k) / ((m : ℝ) + (2 : ℝ) ^ k))
    (hfin : (P : ℝ) < (m : ℝ) *
        (((k : ℝ) * (69 / 100) + 2 * ((m : ℝ) - (2 : ℝ) ^ k) / ((m : ℝ) + (2 : ℝ) ^ k)) +
          2 * (((k : ℝ) * (69 / 100) + 2 * ((m : ℝ) - (2 : ℝ) ^ k) / ((m : ℝ) + (2 : ℝ) ^ k)) - 1) /
            (((k : ℝ) * (69 / 100) + 2 * ((m : ℝ) - (2 : ℝ) ^ k) / ((m : ℝ) + (2 : ℝ) ^ k)) + 1)))
    (hnth : Nat.nth Nat.Prime (m - 1) = P) :
    (Nat.nth Nat.Prime (m - 1) : ℝ) < (m : ℝ) * (Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))) := by
  rw [hnth]
  have hb := log_lower_dyadic_q7n3 hk
  have hbpos : (0 : ℝ) < (k : ℝ) * (69 / 100) + 2 * ((m : ℝ) - (2 : ℝ) ^ k) / ((m : ℝ) + (2 : ℝ) ^ k) := by
    linarith
  have hlogb : Real.log ((k : ℝ) * (69 / 100) + 2 * ((m : ℝ) - (2 : ℝ) ^ k) / ((m : ℝ) + (2 : ℝ) ^ k))
      ≤ Real.log (Real.log (m : ℝ)) := Real.log_le_log hbpos hb
  have hL := log_ge_two_sub_div_add_one_q7n3 hb1
  have hsum :
      ((k : ℝ) * (69 / 100) + 2 * ((m : ℝ) - (2 : ℝ) ^ k) / ((m : ℝ) + (2 : ℝ) ^ k)) +
          2 * (((k : ℝ) * (69 / 100) + 2 * ((m : ℝ) - (2 : ℝ) ^ k) / ((m : ℝ) + (2 : ℝ) ^ k)) - 1) /
            (((k : ℝ) * (69 / 100) + 2 * ((m : ℝ) - (2 : ℝ) ^ k) / ((m : ℝ) + (2 : ℝ) ^ k)) + 1)
        ≤ Real.log (m : ℝ) + Real.log (Real.log (m : ℝ)) := by
    linarith
  have hfin2 : (P : ℝ) < (m : ℝ) *
      (((k : ℝ) * (69 / 100) + 2 * ((m : ℝ) - (2 : ℝ) ^ k) / ((m : ℝ) + (2 : ℝ) ^ k)) +
        2 * (((k : ℝ) * (69 / 100) + 2 * ((m : ℝ) - (2 : ℝ) ^ k) / ((m : ℝ) + (2 : ℝ) ^ k)) - 1) /
          (((k : ℝ) * (69 / 100) + 2 * ((m : ℝ) - (2 : ℝ) ^ k) / ((m : ℝ) + (2 : ℝ) ^ k)) + 1)) := hfin
  have key : (P : ℝ) < (m : ℝ) *
      (Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))) := by
    have hmnn : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have h := mul_le_mul_of_nonneg_left hsum hmnn
    linarith [hfin2, h]
  exact key

/-- LEAF: finite base range from 6 through 29, where the target inequality is checked directly. -/
theorem leaf_nth_prime_upper_finite (m : ℕ) (hm : 6 ≤ m) (hm30 : m < 30) :
    (Nat.nth Nat.Prime (m - 1) : ℝ) < (m : ℝ) * (Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))) := by
  rcases show m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨ m = 26 ∨ m = 27 ∨ m = 28 ∨ m = 29 by omega with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 6) (k := 2) (P := 13)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 13 := by decide +kernel
            have hc : Nat.count Nat.Prime 13 = 5 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 7) (k := 2) (P := 17)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 17 := by decide +kernel
            have hc : Nat.count Nat.Prime 17 = 6 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 8) (k := 3) (P := 19)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 19 := by decide +kernel
            have hc : Nat.count Nat.Prime 19 = 7 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 9) (k := 3) (P := 23)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 23 := by decide +kernel
            have hc : Nat.count Nat.Prime 23 = 8 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 10) (k := 3) (P := 29)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 29 := by decide +kernel
            have hc : Nat.count Nat.Prime 29 = 9 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 11) (k := 3) (P := 31)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 31 := by decide +kernel
            have hc : Nat.count Nat.Prime 31 = 10 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 12) (k := 3) (P := 37)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 37 := by decide +kernel
            have hc : Nat.count Nat.Prime 37 = 11 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 13) (k := 3) (P := 41)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 41 := by decide +kernel
            have hc : Nat.count Nat.Prime 41 = 12 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 14) (k := 3) (P := 43)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 43 := by decide +kernel
            have hc : Nat.count Nat.Prime 43 = 13 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 15) (k := 3) (P := 47)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 47 := by decide +kernel
            have hc : Nat.count Nat.Prime 47 = 14 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 16) (k := 4) (P := 53)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 53 := by decide +kernel
            have hc : Nat.count Nat.Prime 53 = 15 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 17) (k := 4) (P := 59)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 59 := by decide +kernel
            have hc : Nat.count Nat.Prime 59 = 16 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 18) (k := 4) (P := 61)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 61 := by decide +kernel
            have hc : Nat.count Nat.Prime 61 = 17 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 19) (k := 4) (P := 67)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 67 := by decide +kernel
            have hc : Nat.count Nat.Prime 67 = 18 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 20) (k := 4) (P := 71)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 71 := by decide +kernel
            have hc : Nat.count Nat.Prime 71 = 19 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 21) (k := 4) (P := 73)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 73 := by decide +kernel
            have hc : Nat.count Nat.Prime 73 = 20 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 22) (k := 4) (P := 79)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 79 := by decide +kernel
            have hc : Nat.count Nat.Prime 79 = 21 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 23) (k := 4) (P := 83)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 83 := by decide +kernel
            have hc : Nat.count Nat.Prime 83 = 22 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 24) (k := 4) (P := 89)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 89 := by decide +kernel
            have hc : Nat.count Nat.Prime 89 = 23 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 25) (k := 4) (P := 97)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 97 := by decide +kernel
            have hc : Nat.count Nat.Prime 97 = 24 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 26) (k := 4) (P := 101)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 101 := by decide +kernel
            have hc : Nat.count Nat.Prime 101 = 25 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 27) (k := 4) (P := 103)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 103 := by decide +kernel
            have hc : Nat.count Nat.Prime 103 = 26 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 28) (k := 4) (P := 107)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 107 := by decide +kernel
            have hc : Nat.count Nat.Prime 107 = 27 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)
  · subst h
    exact nth_prime_upper_step_q7n3 (m := 29) (k := 4) (P := 109)
        (by norm_num) (by norm_num) (by norm_num)
        (by have hP : Nat.Prime 109 := by decide +kernel
            have hc : Nat.count Nat.Prime 109 = 28 := by decide +kernel
            have h := Nat.nth_count hP
            rwa [hc] at h)

/-- LEAF: explicit lower bound for the prime counting function, n / (log n - 1 / 2) ≤ π n for every natural n at least 100. -/
theorem leaf_prime_counting_lower (n : ℕ) (hn : 100 ≤ n) :
    (n : ℝ) / (Real.log (n : ℝ) - 1 / 2) ≤ (Nat.primeCounting n : ℝ) := by
  sorry

/-- LEAF: logarithmic ratio bound, log (log m) / log m ≤ 2 / 5 for every natural m at least 30. -/
theorem leaf_log_log_ratio_le_two_fifths (m : ℕ) (hm : 30 ≤ m) :
    Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ) ≤ 2 / 5 := by
  have hlogm3 : (3 : ℝ) ≤ Real.log (m : ℝ) := log_ge_three_q7n3 m hm
  have hlogm_pos : 0 < Real.log (m : ℝ) := by linarith
  have hlog3_ge1 : (1 : ℝ) ≤ Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)).mpr
      (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
  have hlog3_le : Real.log 3 ≤ 6 / 5 :=
    (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 3)).mpr (by
      have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have he05 : (6 / 5 : ℝ) ≤ Real.exp ((6 / 5 : ℝ) - 1) := by
        have h := Real.add_one_le_exp ((6 / 5 : ℝ) - 1)
        linarith
      have h65 : Real.exp (6 / 5 : ℝ) = Real.exp 1 * Real.exp ((6 / 5 : ℝ) - 1) := by
        rw [← Real.exp_add]; norm_num
      rw [h65]
      have h3 : (1.2 : ℝ) ≤ Real.exp ((6 / 5 : ℝ) - 1) := by linarith
      calc (3 : ℝ) ≤ 2.7182818283 * 1.2 := by norm_num
        _ ≤ Real.exp 1 * Real.exp ((6 / 5 : ℝ) - 1) :=
            mul_le_mul he1.le h3 (by norm_num) (by positivity))
  set u := Real.log (m : ℝ) with hu
  have hu3 : (3 : ℝ) ≤ u := hlogm3
  have hlogu : Real.log u ≤ Real.log 3 + (u - 3) / 3 := by
    have h1 : 0 < u / 3 := by linarith
    have h := Real.log_le_sub_one_of_pos h1
    rw [Real.log_div (by linarith : u ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)] at h
    linarith
  have hkey : 3 * Real.log u ≤ u * Real.log 3 := by
    have hprod : (0 : ℝ) ≤ (u - 3) * (Real.log 3 - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hlogu, hlog3_ge1]
  have hscale : (0 : ℝ) ≤ u := by linarith
  have hlogu2 : 3 * Real.log u ≤ u * (6 / 5) := by
    have := mul_le_mul_of_nonneg_left hlog3_le hscale
    linarith
  rw [div_le_iff₀ hlogm_pos]
  nlinarith [hlogu2]

/-- LEAF: lower size estimate for the real index, 100 ≤ m (log m + log log m) - 1 for every natural m at least 30. -/
theorem leaf_index_ge_hundred (m : ℕ) (hm : 30 ≤ m) :
    (100 : ℝ) ≤ (m : ℝ) * (Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))) - 1 := by
  have hmR : (30 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm3 : (3 : ℝ) ≤ Real.log (m : ℝ) := log_ge_three_q7n3 m hm
  have hexp1 : Real.exp 1 ≤ 3 :=
    le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have h3ge1 : Real.exp 1 ≤ Real.log (m : ℝ) := le_trans hexp1 hlogm3
  have hloglogm1 : (1 : ℝ) ≤ Real.log (Real.log (m : ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) h3ge1
  have hsum : (4 : ℝ) ≤ Real.log (m : ℝ) + Real.log (Real.log (m : ℝ)) := by linarith
  have hprod : (120 : ℝ) ≤ (m : ℝ) * (Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))) := by
    have := mul_le_mul hmR hsum (by norm_num : (0 : ℝ) ≤ 4) (by linarith)
    nlinarith [this]
  linarith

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
