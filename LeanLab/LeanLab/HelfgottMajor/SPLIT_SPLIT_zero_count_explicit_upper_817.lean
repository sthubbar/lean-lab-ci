import LeanLab.HelfgottMajor.BookZeroBW1123
import LeanLab.HelfgottMajor.BookZeroHonest1123
import LeanLab.HelfgottMajor.ZetaRectangle748
import LeanLab.HelfgottMajor.Decomp388a
import LeanLab.HelfgottMajor.ZeroCount1623
import Mathlib

/-!
Arithmetic for the explicit upper count from P0014 pages 37 and 38.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp388a
open Real ZeroCount1623
open scoped ComplexConjugate

/-- LEAF. Class EASY. P0014 pages 37 and 38, displays 4.25 and 4.26.
The stronger two sided count from book page 431, display 16.21, fits the short range budget. -/
theorem zero_count_short_budget_817 {q t : ℝ} (hq : 1 ≤ q) (ht : 1 ≤ t)
    (hqt : q * t ≤ 2 * π) :
    t / π * log (q * t / (2 * π * exp 1)) + 0.3 * log (q * t) + 6.778 ≤
      0.5 * log (q * t) + 17.7 - t / π * log (2 * π * exp 1) := by
  have ht0 : 0 < t := by linarith
  have hq0 : 0 < q := by linarith
  have hqt0 := mul_pos hq0 ht0
  have htle : t ≤ q * t := le_mul_of_one_le_left ht0.le hq
  have htpi : t / π ≤ 2 := (div_le_iff₀ pi_pos).mpr
    (by linarith [htle.trans hqt])
  have hlog0 : 0 ≤ log (q * t) := log_nonneg (ht.trans htle)
  have hlog : log (q * t) ≤ 5.2832 := by
    calc
      log (q * t) ≤ log (2 * π) := log_le_log hqt0 hqt
      _ ≤ 2 * π - 1 := log_le_sub_one_of_pos (by positivity)
      _ ≤ _ := by linarith [pi_lt_d4]
  have hprod := mul_le_mul htpi hlog hlog0 (by norm_num : (0 : ℝ) ≤ 2)
  rw [log_div hqt0.ne' (by positivity)]
  linarith

/-- LEAF. Class EASY. P0014 pages 37 and 38, displays 4.25 and 4.26.
The stronger two sided count from book page 431, display 16.21, fits the middle range budget. -/
theorem zero_count_mid_budget_817 {q t : ℝ} (hq : 1 ≤ q) (ht : 1 ≤ t)
    (hqt : q * t ≤ 2 * π * exp 1) :
    t / π * log (q * t / (2 * π * exp 1)) + 0.3 * log (q * t) + 6.778 ≤
      0.5 * log (q * t) + 17.7 - t / π := by
  have ht0 : 0 < t := by linarith
  have hq0 : 0 < q := by linarith
  have hqt0 := mul_pos hq0 ht0
  have htle : t ≤ q * t := le_mul_of_one_le_left ht0.le hq
  have htpi : t / π ≤ 2 * exp 1 := (div_le_iff₀ pi_pos).mpr
    (by convert htle.trans hqt using 1; ring)
  have hlog0 : 0 ≤ log (q * t) := log_nonneg (ht.trans htle)
  have hlog : log (q * t / (2 * π * exp 1)) ≤ 0 := by
    have hratio : q * t / (2 * π * exp 1) ≤ 1 := (div_le_one (by positivity)).mpr hqt
    exact log_nonpos (by positivity) hratio
  have hmain := mul_nonpos_of_nonneg_of_nonpos (div_nonneg ht0.le pi_pos.le) hlog
  have he := exp_one_lt_d9
  linarith

/-- LEAF. Class EASY. P0014 pages 37 and 38, displays 4.25 and 4.26.
At the short cutoff the paper upper budget admits the integer 16 and the short budget excludes it. -/
theorem arxiv_zero_count_short_witness_817 :
    (16 : ℝ) ≤ (2 * π) / π * log ((2 * π) / (2 * π * exp 1)) +
      0.5 * log (2 * π) + 17.7 ∧
    0.5 * log (2 * π) + 17.7 - (2 * π) / π * log (2 * π * exp 1) < 16 := by
  have hlog : 1 ≤ log (2 * π) := (le_log_iff_exp_le (by positivity)).mpr
    (by linarith [exp_one_lt_d9, pi_gt_three])
  have hp : 2 * π / π = 2 := by field_simp
  have hd : 2 * π / (2 * π * exp 1) = (exp 1)⁻¹ := by field_simp
  have hD : log (2 * π * exp 1) = log (2 * π) + 1 := by
    rw [log_mul (by positivity : 2 * π ≠ 0) (by positivity : exp 1 ≠ 0), log_exp]
  rw [hp, hd, log_inv, log_exp, hD]
  constructor <;> linarith

/-- LEAF. Class EASY. P0014 pages 37 and 38, displays 4.25 and 4.26.
At the middle cutoff the paper upper budget admits the integer 18 and the middle budget excludes it. -/
theorem arxiv_zero_count_mid_witness_817 :
    (18 : ℝ) ≤ (2 * π * exp 1) / π *
      log ((2 * π * exp 1) / (2 * π * exp 1)) + 0.5 * log (2 * π * exp 1) + 17.7 ∧
    0.5 * log (2 * π * exp 1) + 17.7 - (2 * π * exp 1) / π < 18 := by
  have hloglo : 0 ≤ log (2 * π) := log_nonneg (by linarith [pi_gt_three])
  have hloghi : log (2 * π) ≤ 5.2832 :=
    (log_le_sub_one_of_pos (by positivity)).trans (by linarith [pi_lt_d4])
  have hp : (2 * π * exp 1) / π = 2 * exp 1 := by field_simp
  rw [div_self (by positivity : 2 * π * exp 1 ≠ 0), log_one, mul_zero, zero_add, hp,
    log_mul (by positivity) (by positivity), log_exp]
  constructor <;> linarith [exp_one_gt_d9]

/-- LEAF. Class EASY. P0014 page 38, display 4.26.
The plane indexed count equals the finite sum of all strip zero multiplicities. -/
theorem zero_count_eq_strip_sum_817 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    zeroCount χ t = ∑ ρ ∈ (stripZeros_finite χ t).toFinset, (mult χ ρ : ℝ) := by
  unfold zeroCount zeroWeight
  exact (tsum_subtype (stripZeros χ t) _).symm.trans
    (tsum_zeroIdx χ t (fun ρ => (mult χ ρ : ℝ)))

/-- LEAF. Class EASY. P0014 page 38, display 4.26.
The full conductor one count vanishes through height ten, using the zero exclusion in the strip. -/
theorem zero_count_level_one_eq_zero_at_most_ten_817 (χ : DirichletCharacter ℂ 1)
    {t : ℝ} (ht : t ≤ 10) : zeroCount χ t = 0 := by
  rw [zero_count_eq_strip_sum_817]
  apply Finset.sum_eq_zero
  intro ρ hρ
  obtain ⟨hz, h0, h1, him⟩ := (stripZeros_finite χ t).mem_toFinset.mp hρ
  rw [DirichletCharacter.LFunction_modOne_eq] at hz
  exact (not_lt_of_ge (him.trans ht) (zeta_zero_height_above_ten hz h0 h1)).elim

/-- LEAF. Class EASY. P0014 pages 37 and 38, displays 4.25 and 4.26.
At level one the strip is zero free in the short range. -/
theorem zero_count_short_height_level_one_817 (χ : DirichletCharacter ℂ 1)
    (t : ℝ) (ht : 1 ≤ t) (hqt : t ≤ 2 * π) :
    zeroCount χ t ≤ 0.5 * log t + 17.7 - t / π * log (2 * π * exp 1) := by
  have hzero := zero_count_level_one_eq_zero_at_most_ten_817 χ
    (hqt.trans (by linarith [pi_lt_d4] : 2 * π ≤ 10))
  have hlog : log (2 * π * exp 1) ≤ 6.2832 := by
    rw [log_mul (by positivity : 2 * π ≠ 0) (by positivity : exp 1 ≠ 0), log_exp]
    linarith [log_le_sub_one_of_pos (by positivity : 0 < 2 * π), pi_lt_d4]
  have hlog0 : 0 ≤ log (2 * π * exp 1) := by
    rw [log_mul (by positivity : 2 * π ≠ 0) (by positivity : exp 1 ≠ 0), log_exp]
    have h := log_nonneg (show 1 ≤ 2 * π by linarith [pi_gt_three])
    linarith
  have htpi : t / π ≤ 2 := (div_le_iff₀ pi_pos).mpr (by linarith)
  have hprod := mul_le_mul htpi hlog hlog0 (by norm_num : (0 : ℝ) ≤ 2)
  rw [hzero]
  linarith [log_nonneg ht]

/-- LEAF. Class EASY. P0014 page 38, display 4.26.
The full count divides into the positive count of chi and the nonnegative count of its inverse.
The real zeros belong to the second count and the outer heights keep full weight. -/
theorem zero_count_eq_positive_add_inverse_817 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    zeroCount χ t =
      (∑ ρ ∈ (stripZeros_finite χ t).toFinset.filter (fun ρ => 0 < ρ.im), (mult χ ρ : ℝ)) +
      ∑ ρ ∈ (stripZeros_finite χ⁻¹ t).toFinset.filter (fun ρ => 0 ≤ ρ.im), (mult χ⁻¹ ρ : ℝ) := by
  classical
  rw [zero_count_eq_strip_sum_817]
  let S := (stripZeros_finite χ t).toFinset
  have hsum :
      (∑ ρ ∈ S.filter (fun ρ => ¬ 0 < ρ.im), (mult χ ρ : ℝ)) =
      ∑ ρ ∈ (stripZeros_finite χ⁻¹ t).toFinset.filter (fun ρ => 0 ≤ ρ.im), (mult χ⁻¹ ρ : ℝ) := by
    refine Finset.sum_nbij' (fun ρ => conj ρ) (fun ρ => conj ρ) ?_ ?_ ?_ ?_ ?_
    · intro ρ hρ
      simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset] at hρ ⊢
      exact ⟨stripZeros_conj χ hρ.1, by simpa [Complex.conj_im] using hρ.2⟩
    · intro ρ hρ
      simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset] at hρ ⊢
      have hs := stripZeros_conj χ⁻¹ hρ.1
      rw [inv_inv] at hs
      exact ⟨hs, by simpa [Complex.conj_im] using hρ.2⟩
    · intro ρ _
      simp
    · intro ρ _
      simp
    · intro ρ hρ
      have hs : ρ ∈ stripZeros χ t :=
        (stripZeros_finite χ t).mem_toFinset.mp (Finset.mem_filter.mp hρ).1
      have hne : ρ ≠ 1 := by
        intro e
        simpa [e] using hs.2.2.1
      exact_mod_cast (mult_inv_conj χ hne).symm
  rw [← hsum]
  exact (Finset.sum_filter_add_sum_filter_not S (fun ρ => 0 < ρ.im)
    (fun ρ => (mult χ ρ : ℝ))).symm

/-- LEAF. Class EASY. P0014 page 38, display 4.26.
At level one the full count is twice the positive count, with full weight at both outer heights. -/
theorem zero_count_level_one_eq_twice_positive_817 (χ : DirichletCharacter ℂ 1) (t : ℝ) :
    zeroCount χ t = 2 * ∑ ρ ∈ (stripZeros_finite χ t).toFinset.filter (fun ρ => 0 < ρ.im),
      (mult χ ρ : ℝ) := by
  have hinv : χ⁻¹ = χ := by rw [DirichletCharacter.level_one χ, inv_one]
  have hfilter : (stripZeros_finite χ t).toFinset.filter (fun ρ => 0 ≤ ρ.im) =
      (stripZeros_finite χ t).toFinset.filter (fun ρ => 0 < ρ.im) := by
    ext ρ
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨hρ, hr⟩
      have hz := hρ.1
      rw [DirichletCharacter.LFunction_modOne_eq] at hz
      have hheight := zeta_zero_height_above_ten hz hρ.2.1 hρ.2.2.1
      rw [abs_of_nonneg hr] at hheight
      exact ⟨hρ, by linarith⟩
    · exact fun ⟨hρ, hr⟩ => ⟨hρ, hr.le⟩
  rw [zero_count_eq_positive_add_inverse_817 χ t, hinv, hfilter, two_mul]

/-- LEAF. Class MEDIUM. P0014 pages 37 and 38, displays 4.25 and 4.26.
CONDITIONAL ON Bennett et al Corollary 1.2 at conductors above one. -/
theorem zero_count_upper_from_bmor_817
    (hB : type_of% @BookZeroHonest1123.bmor_two_sided) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : 1 < q) (t : ℝ) (ht : 1 ≤ t) :
    zeroCount χ t ≤ t / π * log (q * t / (2 * π * exp 1)) +
      0.3 * log (q * t) + 6.778 := by
  have h := (abs_le.mp (hB χ hχ hq (by linarith : (5 / 7 : ℝ) ≤ t))).2
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have ht0 : 0 ≤ t := by linarith
  have hlog : 0 ≤ log (q * t) := log_nonneg (ht.trans (le_mul_of_one_le_left ht0 hqR))
  rw [zero_count_eq_strip_sum_817]
  linarith

/-- LEAF. Class MEDIUM. P0014 pages 37 and 38, displays 4.25 and 4.26.
CONDITIONAL ON Bellotti and Wong Theorem 1.1 at level one. -/
theorem zero_count_upper_from_bw_817
    (hBW : type_of% @BookZeroBW1123.bw_count) (χ : DirichletCharacter ℂ 1) (t : ℝ)
    (ht : exp 1 ≤ t) :
    zeroCount χ t ≤ t / π * log (t / (2 * π * exp 1)) + 0.47534 * log t + 7.54834 := by
  have h := (abs_le.mp (hBW χ ht)).2
  have ht0 : 0 < t := (exp_pos 1).trans_le ht
  have hlog : 1 ≤ log t := by simpa using log_le_log (exp_pos 1) ht
  have hll := log_le_sub_one_of_pos (show 0 < log t by linarith)
  have hmain : 2 * (t / (2 * π) * log (t / (2 * π * exp 1))) =
      t / π * log (t / (2 * π * exp 1)) := by ring
  rw [zero_count_level_one_eq_twice_positive_817]
  linarith

end LeanLab.HelfgottMajor.Decomp388a
