/-
A finite obstruction to the printed tau route for BJS Table 1.
The first thirty terms already exceed 106 over odd indices and 107 over even indices.
This is a result about the recurrence of display 31, not a refutation of Theorem 6.
Source: BJS page 11 display 31 and page 5 Table 1.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.SieveFunctionData713

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- Rational lower certificates for the first thirty tau values of display 31.
Use only gamma_3 at least 3.6 and two branches of each maximum. -/
def tauLower713 (n : ℕ) : ℝ :=
  ([0, 3, 2591/250, 12137/1000, 6073/500, 1501/125, 11763/1000, 11251/1000, 10921/1000, 10271/1000, 9929/1000, 4629/500, 4463/500, 207/25, 7971/1000, 3689/500, 7097/1000, 1639/250, 3151/500, 2907/500, 5587/1000, 644/125, 4951/1000, 1141/250, 877/200, 4041/1000, 1941/500, 3577/1000, 859/250, 1583/500, 3041/1000] : List ℝ).getD n 0

/-- Two cleared branches of display 31 give a lower recurrence for nonnegative epsilon. -/
theorem tau_step_lower713 (ε : ℝ) (hε : 0 ≤ ε) (m : ℕ)
    (ht : 0 < bjsTau306 bjsC306 ε (m + 1)) :
    let t := bjsTau306 bjsC306 ε (m + 1)
    let cp := bjsC306 (m + 1) ^ m
    let cc := bjsC306 (m + 2) ^ (m + 1)
    (if Even (m + 2) then
      max (0.9607 * t + 2 * cp + 2 * cc) (0.8349 * t + 7.2 * cp + 2 * cc)
    else max (0.8349 * t + 7.2 * cp + 2 * cc) (0.9214 * t + 6 * cp + 4 * cc)) ≤
      bjsTau306 bjsC306 ε (m + 2) := by
  dsimp only
  set t := bjsTau306 bjsC306 ε (m + 1)
  set cp := bjsC306 (m + 1) ^ m
  set cc := bjsC306 (m + 2) ^ (m + 1)
  have hcp : 0 ≤ cp := pow_nonneg (bjsC306_pos _).le _
  have hcc : 0 ≤ cc := pow_nonneg (bjsC306_pos _).le _
  have hγ : (3.6 : ℝ) ≤ 4 * exp 1 / 3 := by nlinarith [Real.exp_one_gt_d9]
  have hxi (γ κ : ℝ) (hγκ : 0 ≤ γ + κ) :
      κ * t + 2 * γ * cp + 2 * cc ≤ t * bjsXi306 γ κ ε cp cc t := by
    have heq : t * bjsXi306 γ κ ε cp cc t =
        κ * t + 2 * γ * cp + 2 * cc + t * (γ + κ) * ε := by
      unfold bjsXi306; field_simp [ht.ne']; ring
    rw [heq]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg ht.le hγκ) hε)
  have hfirst : 0.9607 * t + 2 * cp + 2 * cc ≤
      t * bjsXi306 1 0.9607 ε cp cc t := by
    simpa using hxi 1 0.9607 (by norm_num)
  have hthird : 0.8349 * t + 7.2 * cp + 2 * cc ≤
      t * bjsXi306 (4 * exp 1 / 3) 0.8349 ε cp cc t := by
    refine le_trans ?_ (hxi _ _ (by positivity))
    nlinarith [mul_le_mul_of_nonneg_right hγ hcp]
  have htil : 0.9214 * t + 6 * cp + 4 * cc ≤
      t * (0.9214 + (5 + 4 * ε) * ε + 6 * (1 + ε) * cp / t +
        2 * (2 + ε) * cc / t) := by
    have heq : t * (0.9214 + (5 + 4 * ε) * ε + 6 * (1 + ε) * cp / t +
        2 * (2 + ε) * cc / t) =
      0.9214 * t + 6 * cp + 4 * cc + t * (5 + 4 * ε) * ε +
        6 * ε * cp + 2 * ε * cc := by field_simp [ht.ne']; ring
    rw [heq]
    have h1 : 0 ≤ t * (5 + 4 * ε) * ε := by positivity
    have h2 : 0 ≤ ε * cp := mul_nonneg hε hcp
    have h3 : 0 ≤ ε * cc := mul_nonneg hε hcc
    linarith
  rw [bjsTau306]
  split_ifs with he
  · apply max_le
    · exact hfirst.trans (mul_le_mul_of_nonneg_left
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) ht.le)
    · exact hthird.trans (mul_le_mul_of_nonneg_left
        (le_trans (le_max_right _ _) (le_max_right _ _)) ht.le)
  · exact max_le
      (hthird.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) ht.le))
      (htil.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.le))

/-- Each listed lower certificate satisfies the rational lower recurrence. -/
theorem tau_lower_certificate713 (m : ℕ) (hm : m ≤ 28) :
    tauLower713 (m + 2) ≤
      (if Even (m + 2) then
        max (0.9607 * tauLower713 (m + 1) + 2 * bjsC306 (m + 1) ^ m +
          2 * bjsC306 (m + 2) ^ (m + 1))
          (0.8349 * tauLower713 (m + 1) + 7.2 * bjsC306 (m + 1) ^ m +
            2 * bjsC306 (m + 2) ^ (m + 1))
      else max (0.8349 * tauLower713 (m + 1) + 7.2 * bjsC306 (m + 1) ^ m +
          2 * bjsC306 (m + 2) ^ (m + 1))
        (0.9214 * tauLower713 (m + 1) + 6 * bjsC306 (m + 1) ^ m +
          4 * bjsC306 (m + 2) ^ (m + 1))) := by
  interval_cases m <;> norm_num [tauLower713, bjsC306]

/-- The certificate bounds the first thirty actual tau terms from below. -/
theorem tau_lower713 (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) (hn : 1 ≤ n) (hn30 : n ≤ 30) :
    tauLower713 n ≤ bjsTau306 bjsC306 ε n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | m
    · omega
    · norm_num [tauLower713, bjsTau306]
    · have hm : m ≤ 28 := by omega
      have hp := ih (m + 1) (by omega) (by omega) (by omega)
      have hpos : 0 < tauLower713 (m + 1) := by
        interval_cases m <;> norm_num [tauLower713]
      have hs := tau_step_lower713 ε hε m (lt_of_lt_of_le hpos hp)
      dsimp only at hs
      refine (tau_lower_certificate713 m hm).trans (le_trans ?_ hs)
      split_ifs <;> apply max_le_max <;> gcongr

/-- Display 31 cannot supply the odd constant 106 in Table 1 row 100000. -/
theorem tau_odd_exceeds106_713 (ε : ℝ) (hε : 0 ≤ ε) :
    106 < ∑ n ∈ (Finset.Icc 1 30).filter Odd, bjsTau306 bjsC306 ε n := by
  have h := Finset.sum_le_sum (s := (Finset.Icc 1 30).filter Odd)
    (fun n hn => tau_lower713 ε hε n (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2)
  have hnum : (106 : ℝ) < ∑ n ∈ (Finset.Icc 1 30).filter Odd, tauLower713 n := by
    rw [show (Finset.Icc 1 30).filter Odd = {1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29} by decide]
    norm_num [tauLower713]
  exact hnum.trans_le h

/-- Display 31 cannot supply the even constant 107 in Table 1 row 100000. -/
theorem tau_even_exceeds107_713 (ε : ℝ) (hε : 0 ≤ ε) :
    107 < ∑ n ∈ (Finset.Icc 1 30).filter Even, bjsTau306 bjsC306 ε n := by
  have h := Finset.sum_le_sum (s := (Finset.Icc 1 30).filter Even)
    (fun n hn => tau_lower713 ε hε n (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2)
  have hnum : (107 : ℝ) < ∑ n ∈ (Finset.Icc 1 30).filter Even, tauLower713 n := by
    rw [show (Finset.Icc 1 30).filter Even = {2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30} by decide]
    norm_num [tauLower713]
  exact hnum.trans_le h

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.tau_step_lower713
#print axioms LeanLab.Cai2002.tau_lower_certificate713
#print axioms LeanLab.Cai2002.tau_lower713
#print axioms LeanLab.Cai2002.tau_odd_exceeds106_713
#print axioms LeanLab.Cai2002.tau_even_exceeds107_713
