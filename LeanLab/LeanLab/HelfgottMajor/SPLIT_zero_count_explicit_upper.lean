import LeanLab.HelfgottMajor.Decomp388a
import LeanLab.HelfgottMajor.SPLIT_SPLIT_zero_count_explicit_upper_817

/-!
Split of the explicit upper count for the nontrivial zeros of a primitive Dirichlet
`L`-function below a height `t`.  The single inequality is cut along the three height
ranges on which the main term `(t / π) * log (q * t / (2 * π * exp 1))` behaves
differently: for `q * t` at most `2 * π` that term is bounded below by its value at
`q * t = 1`, for `q * t` between `2 * π` and `2 * π * exp 1` it is bounded below by
`-t / π`, and for larger `q * t` it is kept as it stands.  The assembly at the end of
the file is exactly that case split.
-/

namespace LeanLab.HelfgottMajor.Decomp388a
open Real DecompJ1153

/-- LEAF. Short heights, `q * t ≤ 2 * π`. On this range the main term of the count
is at its worst at `q * t = 1`, so the count is bounded by the height term alone,
shifted down by the value of the main term there: the estimate is
`log (q * t) / 2 + 17.7 - (t / π) * log (2 * π * exp 1)`.
CONDITIONAL ON Bennett et al Corollary 1.2 for conductors above one. -/
theorem zero_count_short_height (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (t : ℝ) (ht : 1 ≤ t) (hqt : q * t ≤ 2 * π) :
    zeroCount χ t ≤ 0.5 * log (q * t) + 17.7 - (t / π) * log (2 * π * exp 1) := by
  rcases eq_or_ne q 1 with rfl | hq
  · simp only [Nat.cast_one, one_mul] at hqt ⊢
    exact zero_count_short_height_level_one_817 χ t ht hqt
  · have hq1 : 1 < q := by have := NeZero.pos q; omega
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1.le
    exact (zero_count_upper_from_bmor_817 BookZeroHonest1123.bmor_two_sided q χ hχ hq1 t ht).trans
      (zero_count_short_budget_817 hqR ht hqt)

/-- LEAF. Middle heights, `2 * π ≤ q * t ≤ 2 * π * exp 1`.  On this range the main
term of the count lies between `-t / π` and `0`, so it is dropped and the count is
bounded by `log (q * t) / 2 + 17.7 - t / π`.
CONDITIONAL ON Bennett et al Corollary 1.2 and Bellotti and Wong Theorem 1.1. -/
theorem zero_count_mid_height (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (t : ℝ) (ht : 1 ≤ t)
    (hlo : 2 * π ≤ q * t) (hhi : q * t ≤ 2 * π * exp 1) :
    zeroCount χ t ≤ 0.5 * log (q * t) + 17.7 - t / π := by
  rcases eq_or_ne q 1 with rfl | hq
  · simp only [Nat.cast_one, one_mul] at hlo hhi ⊢
    have he : exp 1 ≤ t := by linarith [exp_one_lt_d9, pi_gt_three]
    have hcount := zero_count_upper_from_bw_817 BookZeroBW1123.bw_count χ t he
    have hlog : 0 ≤ log t := log_nonneg ht
    have htpi : t / π ≤ 6 := (div_le_iff₀ pi_pos).mpr (by
      have hcoeff : 2 * exp 1 ≤ 6 := by linarith [exp_one_lt_d9]
      have := mul_le_mul_of_nonneg_left hcoeff pi_pos.le
      nlinarith)
    have hratio : t / (2 * π * exp 1) ≤ 1 := (div_le_one (by positivity)).mpr hhi
    have hmain := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ t / π by positivity) (log_nonpos (by positivity) hratio)
    linarith
  · have hq1 : 1 < q := by have := NeZero.pos q; omega
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1.le
    exact (zero_count_upper_from_bmor_817 BookZeroHonest1123.bmor_two_sided q χ hχ hq1 t ht).trans
      (zero_count_mid_budget_817 hqR ht hhi)

/-- LEAF. Tall heights, `2 * π * exp 1 ≤ q * t`.  This leaf keeps the main term and
carries the counting of the zeros in the critical strip up to height `t`, including
the contribution of the archimedean factor and the halving of the height term.
CONDITIONAL ON Bennett et al Corollary 1.2 and Bellotti and Wong Theorem 1.1. -/
theorem zero_count_tall_height (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (t : ℝ) (ht : 1 ≤ t) (hqt : 2 * π * exp 1 ≤ q * t) :
    zeroCount χ t ≤ t / π * log (q * t / (2 * π * exp 1)) +
      0.5 * log (q * t) + 17.7 := by
  rcases eq_or_ne q 1 with rfl | hq
  · simp only [Nat.cast_one, one_mul] at hqt ⊢
    have he : exp 1 ≤ t := by
      have hh := mul_le_mul_of_nonneg_right (show 1 ≤ 2 * π by linarith [pi_gt_three])
        (exp_pos 1).le
      linarith
    linarith [zero_count_upper_from_bw_817 BookZeroBW1123.bw_count χ t he, log_nonneg ht]
  · have hq1 : 1 < q := by have := NeZero.pos q; omega
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1.le
    have ht0 : 0 ≤ t := by linarith
    have hlog : 0 ≤ log (q * t) := log_nonneg (ht.trans (le_mul_of_one_le_left ht0 hqR))
    linarith [zero_count_upper_from_bmor_817 BookZeroHonest1123.bmor_two_sided q χ hχ hq1 t ht, hlog]

/-- The explicit upper count, assembled from the three height ranges.
CONDITIONAL ON Bennett et al Corollary 1.2 and Bellotti and Wong Theorem 1.1. -/
theorem zero_count_explicit_upper_split (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (t : ℝ) (ht : 1 ≤ t) :
    zeroCount χ t ≤ t / π * log (q * t / (2 * π * exp 1)) +
      0.5 * log (q * t) + 17.7 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have ht0 : 0 < t := by linarith
  have hqt : (0 : ℝ) < q * t := mul_pos hq ht0
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hqt1 : (1 : ℝ) ≤ q * t := by nlinarith
  have htp : 0 ≤ t / π := div_nonneg ht0.le pi_pos.le
  have hsplit : log (q * t / (2 * π * exp 1)) = log (q * t) - log (2 * π * exp 1) :=
    log_div hqt.ne' (by positivity)
  have hlogqt : 0 ≤ log (q * t) := log_nonneg hqt1
  have hCm : log (2 * π * exp 1) = log (2 * π) + 1 := by
    rw [log_mul (by positivity) (exp_pos 1).ne', log_exp]
  rcases le_total (q * t) (2 * π) with hsmall | hbig
  · have h1 := zero_count_short_height q χ hχ t ht hsmall
    have hlog_ge : -log (2 * π * exp 1) ≤ log (q * t / (2 * π * exp 1)) := by
      rw [hsplit]; linarith
    have hmain : -(t / π) * log (2 * π * exp 1) ≤
        (t / π) * log (q * t / (2 * π * exp 1)) := by
      have hm := mul_le_mul_of_nonneg_left hlog_ge htp
      linarith
    linarith [h1, hmain]
  · rcases le_total (q * t) (2 * π * exp 1) with hmid | hbig2
    · have h2 := zero_count_mid_height q χ hχ t ht hbig hmid
      have hlog2 : log (2 * π) ≤ log (q * t) := log_le_log (by positivity) hbig
      have hlog_ge : -(1 : ℝ) ≤ log (q * t / (2 * π * exp 1)) := by
        rw [hsplit]; linarith
      have hmain : -(t / π) * 1 ≤ (t / π) * log (q * t / (2 * π * exp 1)) := by
        have hm := mul_le_mul_of_nonneg_left hlog_ge htp
        linarith
      linarith [h2, hmain]
    · exact zero_count_tall_height q χ hχ t ht hbig2
