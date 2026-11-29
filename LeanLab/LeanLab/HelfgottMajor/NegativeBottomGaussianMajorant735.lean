import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
Two geometric comparisons bound the real majorants of the Gaussian Mellin series.
The starting point is the Gaussian integral in Helfgott arXiv 1305.2897v4 page 12.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.NegativeBottomGaussianMajorant735
open Real

/-- The real terms that majorize the Gaussian Mellin expansion. -/
private noncomputable def majorant (c : ℝ) (n : ℕ) : ℝ :=
  c ^ n / (n.factorial : ℝ) *
    ((2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) * Gamma ((n : ℝ) / 2 + 1 / 4))

/-- The majorant is nonnegative when the expansion parameter is nonnegative. -/
private theorem majorant_nonneg {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : 0 ≤ majorant c n := by
  unfold majorant
  have : 0 < Gamma ((n : ℝ) / 2 + 1 / 4) := Gamma_pos_of_pos (by positivity)
  positivity

/-- The Gamma recurrence makes each term at most a third of its predecessor of the same parity
once the index plus two reaches three times the squared expansion parameter. -/
private theorem majorant_step {c : ℝ} (hc : 0 ≤ c) (n : ℕ)
    (hn : 3 * c ^ 2 ≤ (n : ℝ) + 2) :
    majorant c (n + 2) ≤ majorant c n * (1 / 3) := by
  have hpow : (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) / 2 - 3 / 4) =
      (2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) * 2 := by
    push_cast
    rw [show ((n : ℝ) + 2) / 2 - 3 / 4 = ((n : ℝ) / 2 - 3 / 4) + 1 by ring,
      Real.rpow_add (by norm_num), Real.rpow_one]
  have hgamma : Gamma (((n + 2 : ℕ) : ℝ) / 2 + 1 / 4) =
      ((n : ℝ) / 2 + 1 / 4) * Gamma ((n : ℝ) / 2 + 1 / 4) := by
    push_cast
    rw [show ((n : ℝ) + 2) / 2 + 1 / 4 = ((n : ℝ) / 2 + 1 / 4) + 1 by ring,
      Real.Gamma_add_one (by positivity)]
  have heq : majorant c (n + 2) = majorant c n *
      (c ^ 2 * ((n : ℝ) + 1 / 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
    unfold majorant
    rw [hpow, hgamma, pow_add _ n, Nat.factorial_succ (n + 1), Nat.factorial_succ n]
    push_cast
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [heq]
  refine mul_le_mul_of_nonneg_left ?_ (majorant_nonneg hc n)
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    c ^ 2 * ((n : ℝ) + 1 / 2) ≤ c ^ 2 * ((n : ℝ) + 1) := by
      gcongr
      norm_num
    _ ≤ _ := by
      have hprod := mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity) (sub_nonneg.mpr hn)
      nlinarith only [hprod]

/-- Each parity of the tail is bounded by a geometric sequence. -/
private theorem majorant_geometric {c : ℝ} (hc : 0 ≤ c) (k : ℕ)
    (hk : 3 * c ^ 2 ≤ (k : ℝ) + 2) (n : ℕ) :
    majorant c (2 * n + k) ≤ majorant c k * (1 / 3 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + k = (2 * n + k) + 2 by omega, pow_succ, ← mul_assoc]
    apply (majorant_step hc _ ?_).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
    push_cast
    linarith

/-- At a cutoff satisfying the two index step bound, summability and the tail estimate follow
by summing two geometric series. -/
private theorem majorant_tail_bound {c : ℝ} (hc : 0 ≤ c) (N : ℕ)
    (hN : 3 * c ^ 2 ≤ (N : ℝ) + 2) :
    Summable (majorant c) ∧
      (∑' n : ℕ, majorant c (n + N)) ≤ (majorant c N + majorant c (N + 1)) * (3 / 2) := by
  have hN₁ : 3 * c ^ 2 ≤ ((N + 1 : ℕ) : ℝ) + 2 := by push_cast; linarith
  have hgeo := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 3 : ℝ)) (by norm_num)
  have hs (k : ℕ) (hk : 3 * c ^ 2 ≤ (k : ℝ) + 2) :
      Summable (fun n : ℕ => majorant c (2 * n + k)) :=
    (hgeo.mul_left (majorant c k)).of_nonneg_of_le (fun n => majorant_nonneg hc _)
      (majorant_geometric hc k hk)
  have hpart (k : ℕ) (hk : 3 * c ^ 2 ≤ (k : ℝ) + 2) :
      (∑' n : ℕ, majorant c (2 * n + k)) ≤ majorant c k * (3 / 2) := by
    have h := (hs k hk).tsum_le_tsum (majorant_geometric hc k hk) (hgeo.mul_left (majorant c k))
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
    convert h using 1; norm_num
  have hsum := (hs N hN).hasSum.even_add_odd (f := fun n => majorant c (n + N))
    (by simpa only [Nat.add_assoc, Nat.add_comm 1 N] using (hs (N + 1) hN₁).hasSum)
  refine ⟨(summable_nat_add_iff N).mp hsum.summable, ?_⟩
  rw [hsum.tsum_eq, add_mul]
  exact add_le_add (hpart N hN) (hpart (N + 1) hN₁)

/-- The Gamma recurrence iterated at positive arguments. -/
private theorem gamma_add_nat (x : ℝ) (hx : 0 < x) (m : ℕ) :
    Gamma (x + m) = Gamma x * ∏ j ∈ Finset.range m, (x + (j : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one (by positivity), ih,
      Finset.prod_range_succ]
    ring

/-- A finite product bounds each initial term used in the geometric series comparison. -/
private theorem majorant_start_le {c C : ℝ} (hc : 0 ≤ c) (hC : c ≤ C) (m n : ℕ)
    {x : ℝ} (hx : x = (n : ℝ) / 2 - m + 1 / 4) (hx₀ : 0 < x) (hx₁ : x ≤ 1) :
    majorant c n ≤ C ^ n / (n.factorial : ℝ) *
      (2 ^ m * ((∏ j ∈ Finset.range m, (x + j)) / x)) := by
  have hconv : Gamma (x + 1) ≤ 1 := by
    have h := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (show 0 ≤ 1 - x by linarith) hx₀.le
      (show (1 - x) + x = 1 by ring)
    simpa only [smul_eq_mul, Gamma_one, Gamma_two, mul_one, sub_add_cancel,
      show 1 - x + x * 2 = x + 1 by ring] using h
  have hG : Gamma x ≤ 1 / x := by
    rw [Gamma_add_one hx₀.ne'] at hconv
    exact (le_div_iff₀ hx₀).2 (by linarith)
  have hp : 0 ≤ ∏ j ∈ Finset.range m, (x + (j : ℝ)) := by positivity
  have hGm : Gamma ((n : ℝ) / 2 + 1 / 4) ≤
      (∏ j ∈ Finset.range m, (x + (j : ℝ))) / x := by
    rw [show (n : ℝ) / 2 + 1 / 4 = x + (m : ℝ) by rw [hx]; ring,
      gamma_add_nat _ hx₀]
    calc
      _ ≤ (1 / x) * ∏ j ∈ Finset.range m, (x + (j : ℝ)) := mul_le_mul_of_nonneg_right hG hp
      _ = _ := by rw [one_div, div_eq_mul_inv, mul_comm]
  have hpow : (2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) ≤ (2 : ℝ) ^ m := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  have hC₀ : 0 ≤ C := hc.trans hC
  have hgp : 0 ≤ Gamma ((n : ℝ) / 2 + 1 / 4) := (Gamma_pos_of_pos (by positivity)).le
  unfold majorant
  apply mul_le_mul
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hc hC n) (by positivity)
  · exact mul_le_mul hpow hGm hgp (by positivity)
  · positivity
  · positivity

/-- The real majorant for absolute twist at most three quarters is summable. -/
theorem s2g8_maj_summable :
    Summable (fun n : ℕ => (3 * π / 2) ^ n / (n.factorial : ℝ) *
        ((2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) * Real.Gamma ((n : ℝ) / 2 + 1 / 4))) := by
  apply (majorant_tail_bound (c := 3 * π / 2) (by positivity) 70 ?_).1
  norm_num
  nlinarith [pi_pos, pi_lt_d4]

/-- The real majorant for absolute twist at most three quarters sums to at most one thousandth
from index 70 onward. -/
theorem s2g8_maj_tail :
    ∑' n : ℕ, (3 * π / 2) ^ (n + 70) / ((n + 70).factorial : ℝ) *
        ((2 : ℝ) ^ (((n + 70 : ℕ) : ℝ) / 2 - 3 / 4) * Real.Gamma (((n + 70 : ℕ) : ℝ) / 2 + 1 / 4)) ≤
      1 / 1000 := by
  change (∑' n : ℕ, majorant (3 * π / 2) (n + 70)) ≤ 1 / 1000
  have hcoef : 3 * π / 2 ≤ (4.713 : ℝ) := by linarith [pi_lt_d4]
  have h70 := majorant_start_le (by positivity) hcoef 35 70 (x := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have h71 := majorant_start_le (by positivity) hcoef 35 71 (x := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have h₀ : majorant (3 * π / 2) 70 ≤ 1 / 3000 := h70.trans (by
    norm_num [Finset.prod_range_succ, Nat.factorial])
  have h₁ : majorant (3 * π / 2) 71 ≤ 1 / 8000 := h71.trans (by
    norm_num [Finset.prod_range_succ, Nat.factorial])
  have hstep : 3 * (3 * π / 2) ^ 2 ≤ ((70 : ℕ) : ℝ) + 2 := by
    norm_num
    nlinarith [pi_pos, pi_lt_d4]
  exact (majorant_tail_bound (by positivity) 70 hstep).2.trans (by linarith)

/-- The real majorant for absolute twist at most one half is summable and its tail from index 40
is at most one ten thousandth. -/
theorem negative_bottom_gaussian_lower_window_high_small_delta_series_majorant_tail :
    Summable (fun n : ℕ => π ^ n / (n.factorial : ℝ) * ((2 : ℝ) ^ (((1 / 2 : ℝ) + n) / 2 - 1) *
        Real.Gamma (((1 / 2 : ℝ) + n) / 2))) ∧
      ∑' n : ℕ, π ^ (n + 40) / ((n + 40).factorial : ℝ) *
          ((2 : ℝ) ^ (((1 / 2 : ℝ) + ((n + 40 : ℕ) : ℝ)) / 2 - 1) *
            Real.Gamma (((1 / 2 : ℝ) + ((n + 40 : ℕ) : ℝ)) / 2)) ≤ 1 / 10000 := by
  have hEq (n : ℕ) : π ^ n / (n.factorial : ℝ) *
      ((2 : ℝ) ^ (((1 / 2 : ℝ) + n) / 2 - 1) * Gamma (((1 / 2 : ℝ) + n) / 2)) =
      majorant π n := by
    unfold majorant
    rw [show ((1 / 2 : ℝ) + n) / 2 - 1 = (n : ℝ) / 2 - 3 / 4 by ring,
      show ((1 / 2 : ℝ) + n) / 2 = (n : ℝ) / 2 + 1 / 4 by ring]
  simp_rw [hEq]
  have hcoef : π ≤ (3.142 : ℝ) := by linarith [pi_lt_d4]
  have h40 := majorant_start_le pi_pos.le hcoef 20 40 (x := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have h41 := majorant_start_le pi_pos.le hcoef 20 41 (x := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have h₀ : majorant π 40 ≤ 1 / 30000 := h40.trans (by
    norm_num [Finset.prod_range_succ, Nat.factorial])
  have h₁ : majorant π 41 ≤ 1 / 90000 := h41.trans (by
    norm_num [Finset.prod_range_succ, Nat.factorial])
  have hstep : 3 * π ^ 2 ≤ ((40 : ℕ) : ℝ) + 2 := by
    norm_num
    nlinarith [pi_pos, pi_lt_d4]
  rcases majorant_tail_bound pi_pos.le 40 hstep with ⟨hs, htail⟩
  exact ⟨hs, htail.trans (by linarith)⟩

end LeanLab.HelfgottMajor.NegativeBottomGaussianMajorant735
