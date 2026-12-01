import LeanLab.HelfgottMajor.BandExactCount746
import LeanLab.HelfgottMajor.BookZeroHonest1123

/-!
The first tall band from the precise two-sided count of Bennett, Martin, O'Bryant and Rechnitzer.
Helfgott arXiv pages 37 and 38 displays 4.25 and 4.26.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp388a
open Real ZeroCount1623

/-- For conductors two through twenty-three, the published Bennett count gives the endpoint
bound of thirteen. CONDITIONAL ON Bennett et al. Corollary 1.2, page 1456. -/
theorem band_endpoint_count_le_thirteen_of_bmor
    (hB : type_of% @BookZeroHonest1123.bmor_two_sided) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq2 : 2 ≤ q) (hq23 : q ≤ 23) :
    zeroCount χ (2 * π * exp 1 * exp 1 / (q : ℝ)) ≤ 13 := by
  let D := 2 * π * exp 1 * exp 1
  let T := D / (q : ℝ)
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hq2' : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hq23' : (q : ℝ) ≤ 23 := by exact_mod_cast hq23
  have hD : (46 : ℝ) < D := by simpa [D] using RefuteLevelOne.top_height_gt_46
  have hT : 5 / 7 ≤ T := by
    dsimp only [T]
    rw [le_div_iff₀ hq0]
    linarith
  have hqt : (q : ℝ) * T = D := by
    dsimp only [T]
    field_simp
  have hratio : D / (2 * π * exp 1) = exp 1 := by
    refine (div_eq_iff (by positivity)).2 ?_
    dsimp [D]
    ring
  have hEle : (exp 1) ^ (2 : ℕ) ≤ (7.4 : ℝ) := by
    have h := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 2
    linarith
  have hmain : T / π ≤ 7.4 := by
    have he : T / π = 2 * (exp 1) ^ (2 : ℕ) / (q : ℝ) := by
      dsimp [T, D]
      field_simp
    rw [he, div_le_iff₀ hq0]
    calc
      _ ≤ 2 * (7.4 : ℝ) := mul_le_mul_of_nonneg_left hEle (by norm_num)
      _ ≤ _ := by linarith
  have hlog : log D ≤ 4 := by
    have he : 2 * π ≤ (exp 1) ^ (2 : ℕ) := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) exp_one_gt_d9.le 2
      linarith [pi_lt_d4]
    have h := log_le_log (by positivity) he
    rw [log_pow, log_exp] at h
    rw [show D = (2 * π) * (exp 1) ^ (2 : ℕ) by dsimp [D]; ring,
      log_mul (by positivity) (by positivity), log_pow, log_exp]
    norm_num at h ⊢
    linarith
  have hcount := (abs_le.mp (hB (q := q) χ hχ (by omega) (T := T) hT)).2
  rw [hqt, hratio, log_exp, mul_one] at hcount
  have he : zeroCount χ T = ∑' ρ : ZeroIdx χ T, (mult χ ρ.val : ℝ) := by
    unfold zeroCount zeroWeight
    exact (tsum_subtype _ _).symm
  rw [tsum_zeroIdx χ T (fun ρ => (mult χ ρ : ℝ))] at he
  change zeroCount χ T ≤ 13
  rw [he]
  linarith

/-- The full first tall-band statement follows from the conductor one certificate and the
Bennett bound at the other endpoints. CONDITIONAL ON Bennett et al. Corollary 1.2, page 1456. -/
theorem zero_count_tall_band_low_of_bmor
    (hB : type_of% @BookZeroHonest1123.bmor_two_sided) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (t : ℝ) (ht : 1 ≤ t) (ht2 : 2 ≤ t)
    (hlo : 2 * π * exp 1 ≤ q * t) (hhi : q * t ≤ 2 * π * exp 1 * exp 1) :
    zeroCount χ t ≤ t / π * log (q * t / (2 * π * exp 1)) + 0.5 * log (q * t) + 17.7 := by
  by_cases hq : q = 1
  · subst q
    simp only [Nat.cast_one, one_mul] at hlo hhi ⊢
    exact HardySample746.band_upper_level_one_verified χ ht hlo hhi
  · have hq2 : 2 ≤ q := by have hq0 := NeZero.pos q; omega
    have hq23 := leaf_band_conductor_le q t ht2 hhi
    exact (leaf_band_zero_count_mono q χ (leaf_band_height_le_endpoint q t ht2 hhi)).trans
      ((band_endpoint_count_le_thirteen_of_bmor hB q χ hχ hq2 hq23).trans
        (leaf_band_budget_nonneg q t ht hlo))

example : type_of% @zero_count_tall_band_low_of_bmor =
    ((type_of% @BookZeroHonest1123.bmor_two_sided) → (type_of% @zero_count_tall_band_low)) := rfl

end LeanLab.HelfgottMajor.Decomp388a
