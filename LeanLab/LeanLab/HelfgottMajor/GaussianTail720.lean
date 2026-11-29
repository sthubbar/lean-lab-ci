import LeanLab.HelfgottMajor.GaussianMajorant720

/-!
Certified tail constants for the Gaussian Mellin majorants in the small twist window estimates.
The Gaussian profile is P0014 page 43, proof of display 4.43.
These are derived bounds for the lab power series. They are not printed paper constants.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.GaussianMajorant720
open Real Finset

/-- Convexity of Gamma between one and two, followed by its recurrence, gives an elementary
rational upper bound for Gamma at every positive integer translate of an argument at most one.
Derived support for the Gaussian tail constants, P0014 page 43.
-/
theorem gamma_nat_add_upper (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (m : ℕ) :
    Real.Gamma (a + m) ≤ (1 / a) * ∏ j ∈ Finset.range m, (a + j) := by
  have hb : Real.Gamma a ≤ 1 / a := by
    have h := Real.convexOn_Gamma.le_max_of_mem_Icc
      (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
      (show a + 1 ∈ Set.Icc (1 : ℝ) 2 from ⟨by linarith, by linarith⟩)
    simp only [Real.Gamma_one, Real.Gamma_two, max_self,
      Real.Gamma_add_one ha.ne'] at h
    apply (le_div_iff₀ ha).mpr
    nlinarith
  induction m with
  | zero => simpa using hb
  | succ m ih =>
    have he : a + ((m + 1 : ℕ) : ℝ) = (a + m) + 1 := by push_cast; ring
    rw [he,
      Real.Gamma_add_one (by positivity : a + (m : ℝ) ≠ 0), Finset.prod_range_succ]
    calc (a + m) * Real.Gamma (a + m)
        ≤ (a + m) * ((1 / a) * ∏ j ∈ Finset.range m, (a + j)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by ring

/-- Both explicit real majorant tails used in the lab small twist window estimates.
The three pi over two series has tail from seventy at most one thousandth.
The pi series has tail from forty at most one ten thousandth.
Derived support for P0014 page 43. No discrete zero estimate is asserted.
-/
theorem gaussian_majorant_numeric_tails :
    (∑' n : ℕ, (3 * π / 2) ^ (n + 70) / ((n + 70).factorial : ℝ) *
      ((2 : ℝ) ^ (((n + 70 : ℕ) : ℝ) / 2 - 3 / 4) *
        Real.Gamma (((n + 70 : ℕ) : ℝ) / 2 + 1 / 4))) ≤ 1 / 1000 ∧
    (∑' n : ℕ, π ^ (n + 40) / ((n + 40).factorial : ℝ) *
      ((2 : ℝ) ^ (((n + 40 : ℕ) : ℝ) / 2 - 3 / 4) *
        Real.Gamma (((n + 40 : ℕ) : ℝ) / 2 + 1 / 4))) ≤ 1 / 10000 := by
  have hterm (c C a : ℝ) (hc : 0 ≤ c) (hC : c ≤ C) (ha : 0 < a) (ha1 : a ≤ 1)
      (n m K : ℕ) (harg : (n : ℝ) / 2 + 1 / 4 = a + m)
      (hexp : (n : ℝ) / 2 - 3 / 4 ≤ K) :
      c ^ n / (n.factorial : ℝ) *
        ((2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) * Real.Gamma ((n : ℝ) / 2 + 1 / 4)) ≤
      C ^ n / (n.factorial : ℝ) * ((2 : ℝ) ^ K *
        ((1 / a) * ∏ j ∈ Finset.range m, (a + j))) := by
    have hG := gamma_nat_add_upper a ha ha1 m
    rw [← harg] at hG
    have hp : (2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) ≤ (2 : ℝ) ^ K := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hg0 : 0 ≤ Real.Gamma ((n : ℝ) / 2 + 1 / 4) :=
      (Real.Gamma_pos_of_pos (by positivity)).le
    have hC0 : 0 ≤ C := hc.trans hC
    gcongr
  have hpi : π ≤ 22 / 7 := by linarith [Real.pi_lt_d4]
  have hpi2 : π ^ 2 ≤ (22 / 7 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi 2
  have h70 : (3 * π / 2) ^ 70 / ((70 : ℕ).factorial : ℝ) *
      ((2 : ℝ) ^ ((70 : ℝ) / 2 - 3 / 4) * Real.Gamma ((70 : ℝ) / 2 + 1 / 4)) ≤ 1 / 3000 := by
    have h := hterm (3 * π / 2) (33 / 7) (1 / 4) (by positivity) (by nlinarith)
      (by norm_num) (by norm_num) 70 35 35 (by norm_num) (by norm_num)
    refine h.trans ?_
    norm_num [Finset.prod_range_succ]
  have h71 : (3 * π / 2) ^ 71 / ((71 : ℕ).factorial : ℝ) *
      ((2 : ℝ) ^ ((71 : ℝ) / 2 - 3 / 4) * Real.Gamma ((71 : ℝ) / 2 + 1 / 4)) ≤ 1 / 8000 := by
    have h := hterm (3 * π / 2) (33 / 7) (3 / 4) (by positivity) (by nlinarith)
      (by norm_num) (by norm_num) 71 35 35 (by norm_num) (by norm_num)
    refine h.trans ?_
    norm_num [Finset.prod_range_succ]
  have h40 : (π) ^ 40 / ((40 : ℕ).factorial : ℝ) *
      ((2 : ℝ) ^ ((40 : ℝ) / 2 - 3 / 4) * Real.Gamma ((40 : ℝ) / 2 + 1 / 4)) ≤ 3 / 100000 := by
    have h := hterm (π) (22 / 7) (1 / 4) (by positivity) (by nlinarith)
      (by norm_num) (by norm_num) 40 20 20 (by norm_num) (by norm_num)
    refine h.trans ?_
    norm_num [Finset.prod_range_succ]
  have h41 : (π) ^ 41 / ((41 : ℕ).factorial : ℝ) *
      ((2 : ℝ) ^ ((41 : ℝ) / 2 - 3 / 4) * Real.Gamma ((41 : ℝ) / 2 + 1 / 4)) ≤ 1 / 100000 := by
    have h := hterm (π) (22 / 7) (3 / 4) (by positivity) (by nlinarith)
      (by norm_num) (by norm_num) 41 20 20 (by norm_num) (by norm_num)
    refine h.trans ?_
    norm_num [Finset.prod_range_succ]
  have h70tail := gaussian_majorant_tail_le (3 * π / 2) (by positivity) 70
    (by apply max_le <;> norm_num <;> nlinarith only [hpi2])
  have h40tail := gaussian_majorant_tail_le π Real.pi_pos.le 40
    (by apply max_le <;> norm_num <;> nlinarith only [hpi2])
  constructor
  · norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at h70tail
    linarith
  · norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at h40tail
    linarith

/-- Exact supply for the small twist lower window majorant leaf.
Both summability and its one ten thousandth tail are included.
Derived support for the Gaussian profile on P0014 page 43.
-/
theorem lower_window_majorant_tail :
    Summable (fun n : ℕ => π ^ n / (n.factorial : ℝ) * ((2 : ℝ) ^ (((1 / 2 : ℝ) + n) / 2 - 1) *
        Real.Gamma (((1 / 2 : ℝ) + n) / 2))) ∧
      ∑' n : ℕ, π ^ (n + 40) / ((n + 40).factorial : ℝ) *
          ((2 : ℝ) ^ (((1 / 2 : ℝ) + ((n + 40 : ℕ) : ℝ)) / 2 - 1) *
            Real.Gamma (((1 / 2 : ℝ) + ((n + 40 : ℕ) : ℝ)) / 2)) ≤ 1 / 10000 := by
  have hexp (x : ℝ) : x / 2 + 1 / 4 - 1 = x / 2 - 3 / 4 := by ring
  have harg (x : ℝ) : ((1 / 2 : ℝ) + x) / 2 = x / 2 + 1 / 4 := by ring
  simpa only [harg, hexp] using
    And.intro (gaussian_majorant_summable π Real.pi_pos.le) gaussian_majorant_numeric_tails.2

end LeanLab.HelfgottMajor.GaussianMajorant720
