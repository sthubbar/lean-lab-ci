import Mathlib

set_option maxRecDepth 4000

/-!
Schoenfeld 1976 page 339, equation 6.2 in the initial range.
Dyadic intervals for the logarithm of the least common multiple certify the values of psi.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.ChirreHagen2025.SchoenfeldFinite

open Finset

/-- An integer lower bound for the Schoenfeld budget in units of one billionth. -/
private def budgetUnits (n : ℕ) : ℕ :=
  if n < 90 then 6000000000
  else if n < 140 then 7600000000
  else n.sqrt * (n.log2 * 693147180) ^ 2 / (8 * 31416 * 100000)

/-- Check both endpoints of the unit interval using dyadic logarithm bounds. -/
private def windowOK (n L : ℕ) : Bool :=
  decide ((n + 1) * 1000000000 ≤ L.log2 * 693147180 + budgetUnits n ∧
    (L.log2 + 1) * 693147181 ≤ n * 1000000000 + budgetUnits n)

/-- Accumulate the least common multiple and all window checks through an endpoint. -/
private def windowAccum : ℕ → ℕ × Bool
  | 0 => (1, true)
  | n + 1 =>
      let prior := windowAccum n
      let L := n.succ.lcm prior.1
      (L, prior.2 && (if n.succ < 73 then true else windowOK n.succ L))

private theorem windowAccum_lcm (n : ℕ) : (windowAccum n).1 = n.lcmUpto := by
  induction n with
  | zero => simp [windowAccum, Nat.lcmUpto]
  | succ n ih =>
    have hs : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    rw [windowAccum, Nat.lcmUpto, hs, Finset.lcm_insert]
    rw [ih]
    rfl

private theorem window_of_accum {n N : ℕ} (hn : 73 ≤ n) (hN : n ≤ N)
    (hcert : (windowAccum N).2 = true) : windowOK n n.lcmUpto = true := by
  induction N with
  | zero => omega
  | succ N ih =>
    change ((windowAccum N).2 &&
      (if N + 1 < 73 then true else windowOK (N + 1) (Nat.lcm (N + 1) (windowAccum N).1))) =
      true at hcert
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hcert
    rcases lt_or_eq_of_le hN with hlt | rfl
    · exact ih (by omega) ha
    · rw [ite_eq_right (not_lt_of_ge hn)] at hb
      rw [← windowAccum_lcm (N + 1)]
      exact hb

/-- Schoenfeld page 339, the absolute psi error on a unit interval,
bounded by the rationally certified budget for its left endpoint. -/
private theorem psi_window_bound (x : ℝ) (hx : 73.2 < x) (hxt : x < 1400) :
    |Chebyshev.psi x - x| ≤ (budgetUnits ⌊x⌋₊ : ℝ) / 1000000000 := by
  let n := ⌊x⌋₊
  have hx0 : 0 ≤ x := by linarith
  have hn : 73 ≤ n := Nat.le_floor (by norm_num; linarith)
  have hnt : n ≤ 1399 := by
    have h := (Nat.floor_lt' (by norm_num : (1400 : ℕ) ≠ 0)).2 (by exact_mod_cast hxt)
    change ⌊x⌋₊ ≤ 1399
    omega
  have hacc : (windowAccum 1399).2 = true := by decide +kernel
  have hcert := window_of_accum hn hnt hacc
  change decide _ = true at hcert
  obtain ⟨hc1, hc2⟩ := of_decide_eq_true hcert
  let k := n.lcmUpto.log2
  have hc1' : ((n : ℝ) + 1) * 1000000000 ≤ (k : ℝ) * 693147180 + (budgetUnits n : ℝ) := by
    exact_mod_cast hc1
  have hc2' : ((k : ℝ) + 1) * 693147181 ≤ (n : ℝ) * 1000000000 + (budgetUnits n : ℝ) := by
    exact_mod_cast hc2
  have hψ : Chebyshev.psi x = Real.log (n.lcmUpto : ℝ) := by
    rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hlo := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ k)
    (by exact_mod_cast Nat.log2_self_le (Nat.lcmUpto_pos n).ne' : (2 : ℝ) ^ k ≤ n.lcmUpto)
  have hhi := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos n : (0 : ℝ) < n.lcmUpto)
    (by exact_mod_cast Nat.lt_log2_self (n := n.lcmUpto).le : (n.lcmUpto : ℝ) ≤ 2 ^ (k + 1))
  rw [Real.log_pow] at hlo hhi
  have hL := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hk0
  have hU := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (show (0 : ℝ) ≤ k + 1 by positivity)
  have hnlo : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hnhi : x < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [hψ, abs_le]
  push_cast at hhi
  norm_num at hlo hhi hL hU ⊢
  constructor <;> linarith only [hc1', hc2', hlo, hhi, hL, hU, hnlo, hnhi]


/-- Schoenfeld 1976 page 339, equation 6.2 through the finite cutoff 1400. -/
theorem schoenfeld_psi_through_1400 (x : ℝ) (hx : 73.2 < x) (hxt : x < 1400) :
    |Chebyshev.psi x - x| ≤ Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) := by
  have hψ := psi_window_bound x hx hxt
  let n := ⌊x⌋₊
  have hn : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hπ : 8 * Real.pi ≤ 8 * (3.1416 : ℝ) := by linarith [Real.pi_lt_d4]
  have hCompare (a b : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
      (ha : a ≤ Real.sqrt x) (hb : b ≤ Real.log x) :
      a * b ^ 2 / (8 * 3.1416) ≤ Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) := by
    have hprod := mul_le_mul ha (pow_le_pow_left₀ hb0 hb 2) (sq_nonneg _) (Real.sqrt_nonneg x)
    exact (div_le_div_of_nonneg_right hprod (by norm_num)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hπ)
  have hbound : (budgetUnits n : ℝ) / 1000000000 ≤
      Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) := by
    by_cases h90 : n < 90
    · have hroot : (8.5 : ℝ) ≤ Real.sqrt x :=
        (Real.le_sqrt (by norm_num) (by linarith)).2 (by norm_num; linarith)
      have hL : (4.25 : ℝ) ≤ Real.log x := by
        have h := Real.log_le_log (by norm_num : (0 : ℝ) < 72) (by linarith : (72 : ℝ) ≤ x)
        rw [show (72 : ℝ) = 2 ^ 3 * 3 ^ 2 by norm_num,
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
        norm_num at h
        linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
      rw [budgetUnits, ite_eq_left h90]
      exact (by norm_num : ((6000000000 : ℕ) : ℝ) / 1000000000 ≤
        8.5 * 4.25 ^ 2 / (8 * 3.1416)).trans (hCompare 8.5 4.25 (by norm_num) (by norm_num) hroot hL)
    by_cases h140 : n < 140
    · have hx90 : (90 : ℝ) ≤ x := (by exact_mod_cast (show 90 ≤ n by omega) : (90 : ℝ) ≤ n).trans hn
      have hroot : (9.48 : ℝ) ≤ Real.sqrt x :=
        (Real.le_sqrt (by norm_num) (by linarith)).2 (by norm_num; linarith)
      have hL : (4.49 : ℝ) ≤ Real.log x := by
        have h := Real.log_le_log (by norm_num : (0 : ℝ) < 90) hx90
        have hq := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
        rw [show (90 : ℝ) = 3 ^ 4 * (10 / 9) by norm_num,
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h
        norm_num at h hq
        linarith [Real.log_three_gt_d9]
      rw [budgetUnits, ite_eq_right h90, ite_eq_left h140]
      exact (by norm_num : ((7600000000 : ℕ) : ℝ) / 1000000000 ≤
        9.48 * 4.49 ^ 2 / (8 * 3.1416)).trans (hCompare 9.48 4.49 (by norm_num) (by norm_num) hroot hL)
    · have hn0 : n ≠ 0 := by omega
      have hroot : (n.sqrt : ℝ) ≤ Real.sqrt x := by
        apply (Real.le_sqrt (by positivity) (by linarith)).2
        exact (by exact_mod_cast Nat.sqrt_le' n : (n.sqrt : ℝ) ^ 2 ≤ n).trans hn
      have hlog2 := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ n.log2)
        ((by exact_mod_cast Nat.log2_self_le hn0 : (2 : ℝ) ^ n.log2 ≤ n).trans hn)
      rw [Real.log_pow] at hlog2
      have hL : (n.log2 : ℝ) * 0.693147180 ≤ Real.log x :=
        (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg _)).trans hlog2
      rw [budgetUnits, ite_eq_right h90, ite_eq_right h140]
      calc
        _ ≤ (((n.sqrt : ℝ) * ((n.log2 : ℝ) * 693147180) ^ 2) / (8 * 31416 * 100000)) /
            1000000000 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := n.sqrt * (n.log2 * 693147180) ^ 2)
            (n := 8 * 31416 * 100000))
        _ = (n.sqrt : ℝ) * ((n.log2 : ℝ) * 0.693147180) ^ 2 / (8 * 3.1416) := by ring
        _ ≤ _ := hCompare _ _ (by positivity) (by positivity) hroot hL
  exact hψ.trans hbound


/-- Rosser and Schoenfeld 1962 page 77, the finite linear psi bound needed for
the proper prime-power terms of equation 6.17. -/
private theorem psi_le_linear_through_208 (x : ℝ) (hx : 0 ≤ x) (hTop : x ≤ 208) :
    Chebyshev.psi x ≤ 1.04 * x := by
  let n := ⌊x⌋₊
  have hn : n ≤ 208 := Nat.floor_le_of_le (by exact_mod_cast hTop)
  have hcert : ((List.range 209).all (fun m => decide (m.lcmUpto * 500 ^ m ≤ 1414 ^ m))) =
      true := by decide +kernel
  have hD := (List.all_eq_true.mp hcert) n (List.mem_range.mpr (by omega))
  have hnum : (n.lcmUpto : ℝ) * 500 ^ n ≤ 1414 ^ n := by
    exact_mod_cast (of_decide_eq_true hD)
  have hq : (2.828 : ℝ) ≤ Real.exp 1.04 := by
    rw [show (1.04 : ℝ) = 1 + 0.04 by norm_num, Real.exp_add]
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.04) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    nlinarith [mul_le_mul Real.exp_one_gt_d9.le hs (by norm_num) (Real.exp_pos 1).le]
  have hcap : (n.lcmUpto : ℝ) ≤ (2.828 : ℝ) ^ n := by
    rw [show (2.828 : ℝ) = 1414 / 500 by norm_num, div_pow]
    exact (le_div_iff₀ (by positivity)).2 hnum
  have hp : (n.lcmUpto : ℝ) ≤ Real.exp ((n : ℝ) * 1.04) := by
    rw [Real.exp_nat_mul]
    exact hcap.trans (pow_le_pow_left₀ (by norm_num) hq _)
  have hlog := (Real.log_le_iff_le_exp (by exact_mod_cast Nat.lcmUpto_pos n)).2 hp
  rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
  nlinarith [Nat.floor_le hx]

/-- Schoenfeld 1976 page 339, the prime-power error used in equation 6.17.
The small arguments in the two Costa Pereira inequalities stay at most 208. -/
theorem psi_sub_theta_before_exp16 (x : ℝ) (hx : 1400 ≤ x) (hTop : x < Real.exp 16)
    (hθ : Chebyshev.theta (Real.sqrt x) ≤ Real.sqrt x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 2.04 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hTop' : x ≤ (208 : ℝ) ^ 3 := by
    have he : Real.exp 16 ≤ (208 : ℝ) ^ 3 := by
      rw [show (16 : ℝ) = ↑(16 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 16).trans (by norm_num)
    exact hTop.le.trans he
  have hroot : x ^ (1 / 3 : ℝ) ≤ 208 := by
    have hh := Real.rpow_le_rpow hx0.le hTop' (by norm_num : 0 ≤ (1 / 3 : ℝ))
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 208)] at hh
    norm_num at hh
    exact hh
  have hψ (a : ℝ) (ha : a ≤ 1 / 3) : Chebyshev.psi (x ^ a) ≤ 1.04 * x ^ a :=
    psi_le_linear_through_208 _ (Real.rpow_nonneg hx0.le _)
      ((Real.rpow_le_rpow_of_exponent_le hx1 ha).trans hroot)
  have hdivide {a b : ℝ} (ha : 0 ≤ a) (h : a + b = 1 / 2) (c : ℝ) (hc : 0 < c)
      (hcx : c ^ (1 / b) ≤ x) (hb : 0 < b) : x ^ a ≤ Real.sqrt x / c := by
    have hc' : c ≤ x ^ b := by
      have h' := Real.rpow_le_rpow (Real.rpow_nonneg hc.le _) hcx hb.le
      rwa [← Real.rpow_mul hc.le, one_div_mul_cancel hb.ne', Real.rpow_one] at h'
    apply (le_div_iff₀ hc).2
    calc
      _ ≤ x ^ a * x ^ b := mul_le_mul_of_nonneg_left hc' (Real.rpow_nonneg hx0.le _)
      _ = _ := by rw [← Real.rpow_add hx0, h, Real.sqrt_eq_rpow]
  have hthird : x ^ (1 / 3 : ℝ) ≤ Real.sqrt x / 3 :=
    hdivide (by norm_num) (b := 1 / 6) (by norm_num) 3 (by norm_num) (by norm_num; linarith) (by norm_num)
  have hquarter : x ^ (1 / 4 : ℝ) ≤ Real.sqrt x / 6 :=
    hdivide (by norm_num) (b := 1 / 4) (by norm_num) 6 (by norm_num) (by norm_num; linarith) (by norm_num)
  have hSmall (a : ℝ) (ha : a ≤ 1 / 4) : x ^ a ≤ Real.sqrt x / 6 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 ha).trans hquarter
  have hsplit1 := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  rw [← one_div, ← Real.sqrt_eq_rpow] at hsplit1
  simp only [← one_div] at hsplit1
  have hsplit2 := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (x ^ (1 / 2 : ℝ))
  rw [← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le] at hsplit2
  norm_num at hsplit2
  rw [← Real.sqrt_eq_rpow] at hsplit2
  linarith only [hsplit1, hsplit2, hθ, hthird, hquarter,
    hSmall (1 / 5) (by norm_num), hSmall (1 / 6) (by norm_num), hSmall (1 / 10) (by norm_num),
    hψ (1 / 3) (by norm_num), hψ (1 / 4) (by norm_num), hψ (1 / 5) (by norm_num),
    hψ (1 / 6) (by norm_num), hψ (1 / 10) (by norm_num)]

#print axioms budgetUnits
#print axioms windowOK
#print axioms windowAccum
#print axioms windowAccum_lcm
#print axioms window_of_accum
#print axioms psi_window_bound

#print axioms psi_le_linear_through_208

end LeanLab.ChirreHagen2025.SchoenfeldFinite
