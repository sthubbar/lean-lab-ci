import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Scalar support for the Gaussian Mellin series in P0014 page 43 display 4.43.
AI wrote this Lean code. Binary Goldbach is open.
-/
namespace LeanLab.HelfgottMajor.GaussianSeriesTail721
open Real

/-- The real Gamma majorant is summable with tail from forty at most one ten thousandth.
Derived support for the small shift series in P0014 page 43 display 4.43. -/
theorem gaussian_series_majorant_tail :
    Summable (fun n : ℕ => π ^ n / (n.factorial : ℝ) * ((2 : ℝ) ^ (((1 / 2 : ℝ) + n) / 2 - 1) *
        Real.Gamma (((1 / 2 : ℝ) + n) / 2))) ∧
      ∑' n : ℕ, π ^ (n + 40) / ((n + 40).factorial : ℝ) *
          ((2 : ℝ) ^ (((1 / 2 : ℝ) + ((n + 40 : ℕ) : ℝ)) / 2 - 1) *
            Real.Gamma (((1 / 2 : ℝ) + ((n + 40 : ℕ) : ℝ)) / 2)) ≤ 1 / 10000 := by
  let a : ℕ → ℝ := fun n => π ^ n / (n.factorial : ℝ) *
    (2 ^ (((1 / 2 : ℝ) + n) / 2 - 1) * Gamma (((1 / 2 : ℝ) + n) / 2))
  have ha (n : ℕ) : 0 ≤ a n := by dsimp [a]; positivity
  have hrec (n : ℕ) : a (n + 2) =
      (π ^ 2 * ((n : ℝ) + 1 / 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * a n := by
    have hg : ((1 / 2 : ℝ) + (n + 2 : ℕ)) / 2 = ((1 / 2 : ℝ) + n) / 2 + 1 := by push_cast; ring
    have hp : ((1 / 2 : ℝ) + (n + 2 : ℕ)) / 2 - 1 =
        (((1 / 2 : ℝ) + n) / 2 - 1) + 1 := by push_cast; ring
    dsimp [a]
    rw [hp, hg, Gamma_add_one (by positivity : ((1 / 2 : ℝ) + n) / 2 ≠ 0), rpow_add (by norm_num), rpow_one, pow_add]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp <;> ring
  have hstep (n : ℕ) (hn : 40 ≤ n) : a (n + 2) ≤ a n / 4 := by
    rw [hrec]
    have hn0 : (40 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
    have hr : π ^ 2 * ((n : ℝ) + 1 / 2) /
        (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ 1 / 4 := by
      apply (div_le_iff₀ (by positivity : 0 < ((n : ℝ) + 1) * ((n : ℝ) + 2))).mpr
      have hm := mul_le_mul_of_nonneg_right hp (show 0 ≤ (n : ℝ) + 1 / 2 by positivity)
      have hh := mul_nonneg (sub_nonneg.mpr hn0) (show 0 ≤ (n : ℝ) + 3 by positivity)
      nlinarith
    simpa only [div_eq_mul_inv, mul_comm, one_mul] using mul_le_mul_of_nonneg_right hr (ha n)
  have h20 : Gamma 20 = ((19).factorial : ℝ) := by
    convert Gamma_nat_eq_factorial 19 using 1 <;> norm_num
  have h21 : Gamma 21 = ((20).factorial : ℝ) := by
    convert Gamma_nat_eq_factorial 20 using 1 <;> norm_num
  have hg40 : Gamma (((1 / 2 : ℝ) + 40) / 2) ≤ (23 / 4) * ((19).factorial : ℝ) := by
    have h := convexOn_Gamma.2
      (by norm_num : (20 : ℝ) ∈ Set.Ioi 0) (by norm_num : (21 : ℝ) ∈ Set.Ioi 0)
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (3 / 4 : ℝ) + 1 / 4 = 1)
    norm_num [smul_eq_mul, h20, h21, Nat.factorial] at h ⊢
    exact h
  have hg41 : Gamma (((1 / 2 : ℝ) + 41) / 2) ≤ (61 / 4) * ((19).factorial : ℝ) := by
    have h := convexOn_Gamma.2
      (by norm_num : (20 : ℝ) ∈ Set.Ioi 0) (by norm_num : (21 : ℝ) ∈ Set.Ioi 0)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (1 / 4 : ℝ) + 3 / 4 = 1)
    norm_num [smul_eq_mul, h20, h21, Nat.factorial] at h ⊢
    exact h
  have hquarter (z x : ℝ) (hz : 0 ≤ z) (hx : 0 ≤ x) (h : z ≤ x ^ 4) : z ^ (1 / 4 : ℝ) ≤ x := by
    calc
      _ ≤ (x ^ 4) ^ (1 / 4 : ℝ) := rpow_le_rpow hz h (by norm_num)
      _ = x := by rw [← rpow_natCast, ← rpow_mul hx]; norm_num
  have hp40 : (2 : ℝ) ^ (((1 / 2 : ℝ) + 40) / 2 - 1) ≤ 2 ^ 19 * (6 / 5) := by
    have h := hquarter 2 (6 / 5) (by norm_num) (by norm_num) (by norm_num)
    calc
      _ = (2 : ℝ) ^ (19 : ℕ) * (2 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← rpow_natCast, ← rpow_add (by norm_num)]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have hp41 : (2 : ℝ) ^ (((1 / 2 : ℝ) + 41) / 2 - 1) ≤ 2 ^ 19 * (17 / 10) := by
    have h := hquarter 8 (17 / 10) (by norm_num) (by norm_num) (by norm_num)
    have h8 : (8 : ℝ) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (3 / 4 : ℝ) := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← rpow_natCast, ← rpow_mul (by norm_num)]
      norm_num
    rw [h8] at h
    calc
      _ = (2 : ℝ) ^ (19 : ℕ) * (2 : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← rpow_natCast, ← rpow_add (by norm_num)]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have h40 : a 40 ≤ 43 / 1000000 := by
    calc
      _ ≤ (22 / 7 : ℝ) ^ 40 / ((40).factorial : ℝ) *
          (2 ^ 19 * (6 / 5) * ((23 / 4) * ((19).factorial : ℝ))) := by
        dsimp [a]
        gcongr
        exact (by linarith [pi_lt_d4] : π ≤ 22 / 7)
      _ ≤ _ := by norm_num [Nat.factorial]
  have h41 : a 41 ≤ 13 / 1000000 := by
    calc
      _ ≤ (22 / 7 : ℝ) ^ 41 / ((41).factorial : ℝ) *
          (2 ^ 19 * (17 / 10) * ((61 / 4) * ((19).factorial : ℝ))) := by
        dsimp [a]
        gcongr
        exact (by linarith [pi_lt_d4] : π ≤ 22 / 7)
      _ ≤ _ := by norm_num [Nat.factorial]
  have hgeom (e n : ℕ) : a (2 * n + 40 + e) ≤ a (40 + e) * (1 / 4 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) + 40 + e = (2 * n + 40 + e) + 2 by omega]
      calc
        _ ≤ a (2 * n + 40 + e) / 4 := hstep _ (by omega)
        _ ≤ (a (40 + e) * (1 / 4 : ℝ) ^ n) / 4 := div_le_div_of_nonneg_right ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  have hs (e : ℕ) : Summable (fun n => a (2 * n + 40 + e)) :=
    Summable.of_nonneg_of_le (fun n => ha _) (hgeom e)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_left _)
  have htail : Summable (fun n => a (n + 40)) := by
    apply Summable.even_add_odd
    · simpa using hs 0
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs 1
  have ht (e : ℕ) : (∑' n : ℕ, a (2 * n + 40 + e)) ≤ a (40 + e) * (4 / 3) := by
    have h := (hs e).tsum_le_tsum (hgeom e)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_left _)
    simpa only [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1), show (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 by norm_num] using h
  refine ⟨(summable_nat_add_iff 40).mp htail, ?_⟩
  change (∑' n : ℕ, a (n + 40)) ≤ _
  have heq := tsum_even_add_odd (f := fun n => a (n + 40))
    (by simpa using hs 0) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs 1)
  rw [← heq]
  have h0 := ht 0
  have h1 := ht 1
  simp only [Nat.add_zero, Nat.reduceAdd] at h0 h1
  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] at h0 h1 ⊢
  linarith


/-- For every nonnegative radius the scalar Gamma majorant series converges.
Derived support for the Gaussian Mellin expansion in P0014 Section 4. -/
theorem gaussian_series_majorant_summable (r : ℝ) (hr : 0 ≤ r) :
    Summable (fun n : ℕ => r ^ n / (n.factorial : ℝ) * ((2 : ℝ) ^ (((1 / 2 : ℝ) + n) / 2 - 1) *
      Real.Gamma (((1 / 2 : ℝ) + n) / 2))) := by
  let a : ℕ → ℝ := fun n => r ^ n / (n.factorial : ℝ) *
    (2 ^ (((1 / 2 : ℝ) + n) / 2 - 1) * Gamma (((1 / 2 : ℝ) + n) / 2))
  have ha (n : ℕ) : 0 ≤ a n := by dsimp [a]; positivity
  have hrec (n : ℕ) : a (n + 2) =
      (r ^ 2 * ((n : ℝ) + 1 / 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * a n := by
    have hg : ((1 / 2 : ℝ) + (n + 2 : ℕ)) / 2 = ((1 / 2 : ℝ) + n) / 2 + 1 := by push_cast; ring
    have hp : ((1 / 2 : ℝ) + (n + 2 : ℕ)) / 2 - 1 =
        (((1 / 2 : ℝ) + n) / 2 - 1) + 1 := by push_cast; ring
    dsimp [a]
    rw [hp, hg, Gamma_add_one (by positivity : ((1 / 2 : ℝ) + n) / 2 ≠ 0),
      rpow_add (by norm_num), rpow_one, pow_add]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  let N : ℕ := ⌈4 * r ^ 2⌉₊
  have hstep (n : ℕ) (hn : N ≤ n) : a (n + 2) ≤ a n / 2 := by
    have hnR : 4 * r ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have hrn : r ^ 2 * ((n : ℝ) + 1 / 2) ≤ ((n : ℝ) / 4) * ((n : ℝ) + 1 / 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    have hratio : r ^ 2 * ((n : ℝ) + 1 / 2) /
        (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ 1 / 2 := by
      apply (div_le_iff₀ (by positivity : 0 < ((n : ℝ) + 1) * ((n : ℝ) + 2))).mpr
      nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
    rw [hrec]
    simpa only [div_eq_mul_inv, mul_comm, one_mul] using mul_le_mul_of_nonneg_right hratio (ha n)
  have hgeom (e n : ℕ) : a (2 * n + N + e) ≤ a (N + e) * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) + N + e = (2 * n + N + e) + 2 by omega]
      calc
        _ ≤ a (2 * n + N + e) / 2 := hstep _ (by omega)
        _ ≤ (a (N + e) * (1 / 2 : ℝ) ^ n) / 2 := div_le_div_of_nonneg_right ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  have hs (e : ℕ) : Summable (fun n => a (2 * n + N + e)) :=
    Summable.of_nonneg_of_le (fun n => ha _) (hgeom e)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left _)
  change Summable a
  apply (summable_nat_add_iff N).mp
  apply Summable.even_add_odd
  · simpa using hs 0
  · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs 1

/-- The real Gamma majorant is summable with tail from seventy at most one thousandth.
Derived support for the small shift series in P0014 page 43 display 4.43. -/
theorem gaussian_series_majorant_tail_seventy :
    Summable (fun n : ℕ => (3 * π / 2) ^ n / (n.factorial : ℝ) * ((2 : ℝ) ^ (((1 / 2 : ℝ) + n) / 2 - 1) *
        Real.Gamma (((1 / 2 : ℝ) + n) / 2))) ∧
      ∑' n : ℕ, (3 * π / 2) ^ (n + 70) / ((n + 70).factorial : ℝ) *
          ((2 : ℝ) ^ (((1 / 2 : ℝ) + ((n + 70 : ℕ) : ℝ)) / 2 - 1) *
            Real.Gamma (((1 / 2 : ℝ) + ((n + 70 : ℕ) : ℝ)) / 2)) ≤ 1 / 1000 := by
  let a : ℕ → ℝ := fun n => (3 * π / 2) ^ n / (n.factorial : ℝ) *
    (2 ^ (((1 / 2 : ℝ) + n) / 2 - 1) * Gamma (((1 / 2 : ℝ) + n) / 2))
  have ha (n : ℕ) : 0 ≤ a n := by dsimp [a]; positivity
  have hrec (n : ℕ) : a (n + 2) =
      ((3 * π / 2) ^ 2 * ((n : ℝ) + 1 / 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * a n := by
    have hg : ((1 / 2 : ℝ) + (n + 2 : ℕ)) / 2 = ((1 / 2 : ℝ) + n) / 2 + 1 := by push_cast; ring
    have hp : ((1 / 2 : ℝ) + (n + 2 : ℕ)) / 2 - 1 =
        (((1 / 2 : ℝ) + n) / 2 - 1) + 1 := by push_cast; ring
    dsimp [a]
    rw [hp, hg, Gamma_add_one (by positivity : ((1 / 2 : ℝ) + n) / 2 ≠ 0), rpow_add (by norm_num), rpow_one, pow_add]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp <;> ring
  have hstep (n : ℕ) (hn : 70 ≤ n) : a (n + 2) ≤ a n / 3 := by
    rw [hrec]
    have hn0 : (70 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : (3 * π / 2) ^ 2 ≤ 45 / 2 := by nlinarith [pi_lt_d2, pi_pos]
    have hr : (3 * π / 2) ^ 2 * ((n : ℝ) + 1 / 2) /
        (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ 1 / 3 := by
      apply (div_le_iff₀ (by positivity : 0 < ((n : ℝ) + 1) * ((n : ℝ) + 2))).mpr
      have hm := mul_le_mul_of_nonneg_right hp (show 0 ≤ (n : ℝ) + 1 / 2 by positivity)
      have hh := mul_nonneg (sub_nonneg.mpr hn0) (show 0 ≤ (n : ℝ) + 5 by positivity)
      nlinarith
    simpa only [div_eq_mul_inv, mul_comm, one_mul] using mul_le_mul_of_nonneg_right hr (ha n)
  have hgunit (x : ℝ) (hx : x ∈ Set.Icc 1 2) : Gamma x ≤ 1 := by
    have h := convexOn_Gamma.le_max_of_mem_Icc
      (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) hx
    simpa only [Gamma_one, Gamma_two, max_self] using h
  have hgq : Gamma (1 / 4) ≤ 4 := by
    have h := hgunit (5 / 4) (by norm_num)
    have he : Gamma (5 / 4) = (1 / 4) * Gamma (1 / 4) := by
      convert Gamma_add_one (by norm_num : (1 / 4 : ℝ) ≠ 0) using 1 <;> norm_num
    linarith
  have hgt : Gamma (3 / 4) ≤ 4 / 3 := by
    have h := hgunit (7 / 4) (by norm_num)
    have he : Gamma (7 / 4) = (3 / 4) * Gamma (3 / 4) := by
      convert Gamma_add_one (by norm_num : (3 / 4 : ℝ) ≠ 0) using 1 <;> norm_num
    linarith
  have hgn (n : ℕ) (x : ℝ) (hx : 0 < x) :
      Gamma (x + n) = (∏ k ∈ Finset.range n, (x + k)) * Gamma x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add_one, ← add_assoc, Gamma_add_one (by positivity : x + n ≠ 0), ih,
        Finset.prod_range_succ]
      ring
  have hg70 : Gamma (((1 / 2 : ℝ) + 70) / 2) ≤
      (∏ k ∈ Finset.range 35, ((1 / 4 : ℝ) + k)) * 4 := by
    rw [show ((1 / 2 : ℝ) + 70) / 2 = 1 / 4 + (35 : ℕ) by norm_num, hgn 35 (1 / 4) (by norm_num)]
    exact mul_le_mul_of_nonneg_left hgq (Finset.prod_nonneg fun k _ => by positivity)
  have hg71 : Gamma (((1 / 2 : ℝ) + 71) / 2) ≤
      (∏ k ∈ Finset.range 35, ((3 / 4 : ℝ) + k)) * (4 / 3) := by
    rw [show ((1 / 2 : ℝ) + 71) / 2 = 3 / 4 + (35 : ℕ) by norm_num, hgn 35 (3 / 4) (by norm_num)]
    exact mul_le_mul_of_nonneg_left hgt (Finset.prod_nonneg fun k _ => by positivity)
  have hquarter (z x : ℝ) (hz : 0 ≤ z) (hx : 0 ≤ x) (h : z ≤ x ^ 4) : z ^ (1 / 4 : ℝ) ≤ x := by
    calc
      _ ≤ (x ^ 4) ^ (1 / 4 : ℝ) := rpow_le_rpow hz h (by norm_num)
      _ = x := by rw [← rpow_natCast, ← rpow_mul hx]; norm_num
  have hp70 : (2 : ℝ) ^ (((1 / 2 : ℝ) + 70) / 2 - 1) ≤ 2 ^ 34 * (6 / 5) := by
    have h := hquarter 2 (6 / 5) (by norm_num) (by norm_num) (by norm_num)
    calc
      _ = (2 : ℝ) ^ (34 : ℕ) * (2 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← rpow_natCast, ← rpow_add (by norm_num)]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have hp71 : (2 : ℝ) ^ (((1 / 2 : ℝ) + 71) / 2 - 1) ≤ 2 ^ 34 * (17 / 10) := by
    have h := hquarter 8 (17 / 10) (by norm_num) (by norm_num) (by norm_num)
    have h8 : (8 : ℝ) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (3 / 4 : ℝ) := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← rpow_natCast, ← rpow_mul (by norm_num)]
      norm_num
    rw [h8] at h
    calc
      _ = (2 : ℝ) ^ (34 : ℕ) * (2 : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← rpow_natCast, ← rpow_add (by norm_num)]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have h70 : a 70 ≤ 19 / 100000 := by
    calc
      _ ≤ (33 / 7 : ℝ) ^ 70 / ((70).factorial : ℝ) *
          (2 ^ 34 * (6 / 5) * ((∏ k ∈ Finset.range 35, ((1 / 4 : ℝ) + k)) * 4)) := by
        have hradius : 3 * π / 2 ≤ (33 / 7 : ℝ) := by linarith [pi_lt_d4]
        have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 3 * π / 2) hradius 70
        have hd := div_le_div_of_nonneg_right hp (by positivity : (0 : ℝ) ≤ (70).factorial)
        have hm := mul_le_mul hp70 hg70 (by positivity) (by positivity)
        exact mul_le_mul hd hm (by positivity) (by positivity)
      _ ≤ _ := by norm_num [Nat.factorial, Finset.prod_range_succ]
  have h71 : a 71 ≤ 11 / 100000 := by
    calc
      _ ≤ (33 / 7 : ℝ) ^ 71 / ((71).factorial : ℝ) *
          (2 ^ 34 * (17 / 10) * ((∏ k ∈ Finset.range 35, ((3 / 4 : ℝ) + k)) * (4 / 3))) := by
        have hradius : 3 * π / 2 ≤ (33 / 7 : ℝ) := by linarith [pi_lt_d4]
        have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 3 * π / 2) hradius 71
        have hd := div_le_div_of_nonneg_right hp (by positivity : (0 : ℝ) ≤ (71).factorial)
        have hm := mul_le_mul hp71 hg71 (by positivity) (by positivity)
        exact mul_le_mul hd hm (by positivity) (by positivity)
      _ ≤ _ := by norm_num [Nat.factorial, Finset.prod_range_succ]
  have hgeom (e n : ℕ) : a (2 * n + 70 + e) ≤ a (70 + e) * (1 / 3 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) + 70 + e = (2 * n + 70 + e) + 2 by omega]
      calc
        _ ≤ a (2 * n + 70 + e) / 3 := hstep _ (by omega)
        _ ≤ (a (70 + e) * (1 / 3 : ℝ) ^ n) / 3 := div_le_div_of_nonneg_right ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  have hs (e : ℕ) : Summable (fun n => a (2 * n + 70 + e)) :=
    Summable.of_nonneg_of_le (fun n => ha _) (hgeom e)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)).mul_left _)
  have htail : Summable (fun n => a (n + 70)) := by
    apply Summable.even_add_odd
    · simpa using hs 0
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs 1
  have ht (e : ℕ) : (∑' n : ℕ, a (2 * n + 70 + e)) ≤ a (70 + e) * (3 / 2) := by
    have h := (hs e).tsum_le_tsum (hgeom e)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)).mul_left _)
    simpa only [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 1), show (1 - (1 / 3 : ℝ))⁻¹ = 3 / 2 by norm_num] using h
  refine ⟨(summable_nat_add_iff 70).mp htail, ?_⟩
  change (∑' n : ℕ, a (n + 70)) ≤ _
  have heq := tsum_even_add_odd (f := fun n => a (n + 70))
    (by simpa using hs 0) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs 1)
  rw [← heq]
  have h0 := ht 0
  have h1 := ht 1
  simp only [Nat.add_zero, Nat.reduceAdd] at h0 h1
  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] at h0 h1 ⊢
  linarith


end LeanLab.HelfgottMajor.GaussianSeriesTail721

#print axioms LeanLab.HelfgottMajor.GaussianSeriesTail721.gaussian_series_majorant_tail
#print axioms LeanLab.HelfgottMajor.GaussianSeriesTail721.gaussian_series_majorant_summable
#print axioms LeanLab.HelfgottMajor.GaussianSeriesTail721.gaussian_series_majorant_tail_seventy
