import LeanLab.ChirreHagen2025.Summability272
import LeanLab.ChirreHagen2025.PrimePowers272
import LeanLab.ChirreHagen2025.Statements
import LeanLab.ChirreHagen2025.Additional122
import LeanLab.ChebyshevExplicit.Psi30Quadratic

/-!
Decomposition of P0075 Lemma A.1 part 2, pages 13 and 14.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.DecompJ207

open Real

/-- LEAF. P0075 page 14, equality of sums.
Equality between the sum of Λ(n)^2/n^2 and sum over primes. -/
theorem mangoldt_sum_eq_prime_sum :
    (∑' n : ℕ, ArithmeticFunction.vonMangoldt (n + 1) ^ 2 / ((n : ℝ) + 1) ^ 2) =
    (∑' p : Nat.Primes, Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) := by
  exact PrimePowers272.mangoldt_sum_eq_prime_sum

/-- LEAF. P0075 page 14, inequality.
1 / (p^2 - 1) ≤ 1 / (p^2 - p). -/
theorem prime_fraction_le (p : ℕ) (hp : p.Prime) :
    1 / ((p : ℝ) ^ 2 - 1) ≤ 1 / ((p : ℝ) ^ 2 - (p : ℝ)) := by
  have hp_ge : (2 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast hp.two_le
  have h1 : 0 < (p : ℝ) ^ 2 - (p : ℝ) := by
    calc
      0 < (2 : ℝ) ^ 2 - (2 : ℝ) := by norm_num
      _ ≤ (p : ℝ) ^ 2 - (p : ℝ) := by
        nlinarith
  apply one_div_le_one_div_of_le h1
  linarith

/-- LEAF. P0075 page 14, sum comparison. -/
theorem prime_sum_le_part3 :
    (∑' (p : Nat.Primes), log (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) ≤
    (∑' (p : Nat.Primes), log (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - (p : ℝ))) := by
  exact Summability272.prime_sum_le_part3

private theorem log_sub_log_ge4_k7q2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log (1 + t) - Real.log (1 - t) ≥
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) := by
  have habs : |t| < 1 := by rwa [abs_of_nonneg ht0]
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one habs
  have hnonneg : ∀ j : ℕ, 0 ≤ 2 * (1 / (2 * (j : ℝ) + 1)) * t ^ (2 * j + 1) := by
    intro j
    positivity
  have hpart := hs.summable.sum_le_tsum (Finset.range 4) (fun j hj => hnonneg j)
  rw [hs.tsum_eq] at hpart
  have hsum4 : (∑ j ∈ Finset.range 4,
      2 * (1 / (2 * (j : ℝ) + 1)) * t ^ (2 * j + 1))
      = 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) := by
    simp [Finset.sum_range_succ]
    ring
  rw [hsum4] at hpart
  exact hpart

private theorem log_ge_pow2_k7q2 (n k p2 : ℕ) (hk : p2 = 2 ^ k) (hp2pos : 0 < p2)
    (hpn : p2 ≤ n) (hlt : n < 2 * p2) (hn : 2 ≤ n) :
    (k : ℝ) * (6931471803 / 10000000000 : ℝ)
      + 2 * ((((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ)))
          + (((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ))) ^ 3 / 3
          + (((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ))) ^ 5 / 5
          + (((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ))) ^ 7 / 7)
      ≤ Real.log (n : ℝ) := by
  have hp2R : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast hp2pos
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hleR : (p2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn
  have hltR : (n : ℝ) < 2 * (p2 : ℝ) := by exact_mod_cast hlt
  let t : ℝ := ((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ))
  have hden : (0 : ℝ) < (n : ℝ) + (p2 : ℝ) := by linarith
  have ht0 : 0 ≤ t := by
    dsimp only [t]
    exact div_nonneg (by linarith) hden.le
  have ht1 : t < 1 := by
    dsimp only [t]
    rw [div_lt_one hden]
    linarith
  have hratio : ((1 + t) / (1 - t)) = (n : ℝ) / (p2 : ℝ) := by
    dsimp only [t]
    have h1 : (1 - ((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ)))
        = (2 * (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ)) := by
      field_simp [ne_of_gt hden]
      ring
    have h2 : (1 + ((n : ℝ) - (p2 : ℝ)) / ((n : ℝ) + (p2 : ℝ)))
        = (2 * (n : ℝ)) / ((n : ℝ) + (p2 : ℝ)) := by
      field_simp [ne_of_gt hden]
      ring
    rw [h1, h2]
    field_simp [ne_of_gt hden, ne_of_gt hp2R]
  have hpart := log_sub_log_ge4_k7q2 t ht0 ht1
  have hp2cast : (p2 : ℝ) = (2 : ℝ) ^ k := by
    rw [hk]
    push_cast
    rfl
  have hlogp2 : Real.log (p2 : ℝ) = (k : ℝ) * Real.log 2 := by
    rw [hp2cast, Real.log_pow]
  have hn_eq : (n : ℝ) = (p2 : ℝ) * ((1 + t) / (1 - t)) := by
    rw [hratio]
    field_simp [ne_of_gt hp2R]
  have hlogN : Real.log (n : ℝ)
      = Real.log (p2 : ℝ) + (Real.log (1 + t) - Real.log (1 - t)) := by
    rw [hn_eq, Real.log_mul (ne_of_gt hp2R) (by positivity)]
    rw [Real.log_div (by linarith) (by linarith)]
  have hlog2 : (6931471803 / 10000000000 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hklog2 : (k : ℝ) * (6931471803 / 10000000000 : ℝ) ≤ Real.log (p2 : ℝ) := by
    rw [hlogp2]
    exact mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)
  have hgoal : (k : ℝ) * (6931471803 / 10000000000 : ℝ)
      + 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7)
      ≤ Real.log (n : ℝ) := by linarith
  simpa only [t] using hgoal



/-- Combine a lower bound for `log p` with a rational term lower bound. -/
private theorem prime_term_div_ge_k7q2 (p : ℕ) (hp : 2 ≤ p) (l t : ℝ)
    (hl0 : 0 ≤ l) (hl : l ≤ Real.log (p : ℝ))
    (ht : t ≤ l ^ 2 / ((p : ℝ) ^ 3 - (p : ℝ))) :
    t ≤ Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ 3 - (p : ℝ)) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hden : (0 : ℝ) < (p : ℝ) ^ 3 - (p : ℝ) := by
    nlinarith [mul_pos (show (0 : ℝ) < (p : ℝ) - 1 by linarith)
      (show (0 : ℝ) < (p : ℝ) ^ 2 + (p : ℝ) - 1 by nlinarith)]
  have hsq : l ^ 2 ≤ Real.log (p : ℝ) ^ 2 := pow_le_pow_left₀ hl0 hl 2
  have hdiv := div_le_div_of_nonneg_right hsq hden.le
  linarith
private theorem prime_term_ge_2_k7q2 : ((80075460601 : ℝ) / 1000000000000) ≤ Real.log (2 : ℝ) ^ 2 / ((2 : ℝ) ^ 3 - (2 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 2 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 2 (by norm_num) (693147 / 1000000 : ℝ) ((80075460601 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (693147 / 1000000 : ℝ) ≤ (1 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((2 : ℝ) - (2 : ℝ)) / ((2 : ℝ) + (2 : ℝ))) + (((2 : ℝ) - (2 : ℝ)) / ((2 : ℝ) + (2 : ℝ))) ^ 3 / 3 + (((2 : ℝ) - (2 : ℝ)) / ((2 : ℝ) + (2 : ℝ))) ^ 5 / 5 + (((2 : ℝ) - (2 : ℝ)) / ((2 : ℝ) + (2 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_3_k7q2 : ((25144756803 : ℝ) / 500000000000) ≤ Real.log (3 : ℝ) ^ 2 / ((3 : ℝ) ^ 3 - (3 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 3 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 3 (by norm_num) (274653 / 250000 : ℝ) ((25144756803 : ℝ) / 500000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (274653 / 250000 : ℝ) ≤ (1 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((3 : ℝ) - (2 : ℝ)) / ((3 : ℝ) + (2 : ℝ))) + (((3 : ℝ) - (2 : ℝ)) / ((3 : ℝ) + (2 : ℝ))) ^ 3 / 3 + (((3 : ℝ) - (2 : ℝ)) / ((3 : ℝ) + (2 : ℝ))) ^ 5 / 5 + (((3 : ℝ) - (2 : ℝ)) / ((3 : ℝ) + (2 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_5_k7q2 : ((2698216101 : ℝ) / 125000000000) ≤ Real.log (5 : ℝ) ^ 2 / ((5 : ℝ) ^ 3 - (5 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 5 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 5 (by norm_num) (1609437 / 1000000 : ℝ) ((2698216101 : ℝ) / 125000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (1609437 / 1000000 : ℝ) ≤ (2 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((5 : ℝ) - (4 : ℝ)) / ((5 : ℝ) + (4 : ℝ))) + (((5 : ℝ) - (4 : ℝ)) / ((5 : ℝ) + (4 : ℝ))) ^ 3 / 3 + (((5 : ℝ) - (4 : ℝ)) / ((5 : ℝ) + (4 : ℝ))) ^ 5 / 5 + (((5 : ℝ) - (4 : ℝ)) / ((5 : ℝ) + (4 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_7_k7q2 : ((11269517691 : ℝ) / 1000000000000) ≤ Real.log (7 : ℝ) ^ 2 / ((7 : ℝ) ^ 3 - (7 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 7 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 7 (by norm_num) (486477 / 250000 : ℝ) ((11269517691 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (486477 / 250000 : ℝ) ≤ (2 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((7 : ℝ) - (4 : ℝ)) / ((7 : ℝ) + (4 : ℝ))) + (((7 : ℝ) - (4 : ℝ)) / ((7 : ℝ) + (4 : ℝ))) ^ 3 / 3 + (((7 : ℝ) - (4 : ℝ)) / ((7 : ℝ) + (4 : ℝ))) ^ 5 / 5 + (((7 : ℝ) - (4 : ℝ)) / ((7 : ℝ) + (4 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_11_k7q2 : ((174239407 : ℝ) / 40000000000) ≤ Real.log (11 : ℝ) ^ 2 / ((11 : ℝ) ^ 3 - (11 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 11 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 11 (by norm_num) (479579 / 200000 : ℝ) ((174239407 : ℝ) / 40000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (479579 / 200000 : ℝ) ≤ (3 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((11 : ℝ) - (8 : ℝ)) / ((11 : ℝ) + (8 : ℝ))) + (((11 : ℝ) - (8 : ℝ)) / ((11 : ℝ) + (8 : ℝ))) ^ 3 / 3 + (((11 : ℝ) - (8 : ℝ)) / ((11 : ℝ) + (8 : ℝ))) ^ 5 / 5 + (((11 : ℝ) - (8 : ℝ)) / ((11 : ℝ) + (8 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_13_k7q2 : ((3012343517 : ℝ) / 1000000000000) ≤ Real.log (13 : ℝ) ^ 2 / ((13 : ℝ) ^ 3 - (13 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 13 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 13 (by norm_num) (641237 / 250000 : ℝ) ((3012343517 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (641237 / 250000 : ℝ) ≤ (3 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((13 : ℝ) - (8 : ℝ)) / ((13 : ℝ) + (8 : ℝ))) + (((13 : ℝ) - (8 : ℝ)) / ((13 : ℝ) + (8 : ℝ))) ^ 3 / 3 + (((13 : ℝ) - (8 : ℝ)) / ((13 : ℝ) + (8 : ℝ))) ^ 5 / 5 + (((13 : ℝ) - (8 : ℝ)) / ((13 : ℝ) + (8 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_17_k7q2 : ((819760611 : ℝ) / 500000000000) ≤ Real.log (17 : ℝ) ^ 2 / ((17 : ℝ) ^ 3 - (17 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 17 4 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 17 (by norm_num) (2833213 / 1000000 : ℝ) ((819760611 : ℝ) / 500000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (2833213 / 1000000 : ℝ) ≤ (4 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((17 : ℝ) - (16 : ℝ)) / ((17 : ℝ) + (16 : ℝ))) + (((17 : ℝ) - (16 : ℝ)) / ((17 : ℝ) + (16 : ℝ))) ^ 3 / 3 + (((17 : ℝ) - (16 : ℝ)) / ((17 : ℝ) + (16 : ℝ))) ^ 5 / 5 + (((17 : ℝ) - (16 : ℝ)) / ((17 : ℝ) + (16 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_19_k7q2 : ((316875553 : ℝ) / 250000000000) ≤ Real.log (19 : ℝ) ^ 2 / ((19 : ℝ) ^ 3 - (19 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 19 4 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 19 (by norm_num) (1472219 / 500000 : ℝ) ((316875553 : ℝ) / 250000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (1472219 / 500000 : ℝ) ≤ (4 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((19 : ℝ) - (16 : ℝ)) / ((19 : ℝ) + (16 : ℝ))) + (((19 : ℝ) - (16 : ℝ)) / ((19 : ℝ) + (16 : ℝ))) ^ 3 / 3 + (((19 : ℝ) - (16 : ℝ)) / ((19 : ℝ) + (16 : ℝ))) ^ 5 / 5 + (((19 : ℝ) - (16 : ℝ)) / ((19 : ℝ) + (16 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_23_k7q2 : ((809562139 : ℝ) / 1000000000000) ≤ Real.log (23 : ℝ) ^ 2 / ((23 : ℝ) ^ 3 - (23 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 23 4 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 23 (by norm_num) (1567747 / 500000 : ℝ) ((809562139 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (1567747 / 500000 : ℝ) ≤ (4 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((23 : ℝ) - (16 : ℝ)) / ((23 : ℝ) + (16 : ℝ))) + (((23 : ℝ) - (16 : ℝ)) / ((23 : ℝ) + (16 : ℝ))) ^ 3 / 3 + (((23 : ℝ) - (16 : ℝ)) / ((23 : ℝ) + (16 : ℝ))) ^ 5 / 5 + (((23 : ℝ) - (16 : ℝ)) / ((23 : ℝ) + (16 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_29_k7q2 : ((116365511 : ℝ) / 250000000000) ≤ Real.log (29 : ℝ) ^ 2 / ((29 : ℝ) ^ 3 - (29 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 29 4 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 29 (by norm_num) (841823 / 250000 : ℝ) ((116365511 : ℝ) / 250000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (841823 / 250000 : ℝ) ≤ (4 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((29 : ℝ) - (16 : ℝ)) / ((29 : ℝ) + (16 : ℝ))) + (((29 : ℝ) - (16 : ℝ)) / ((29 : ℝ) + (16 : ℝ))) ^ 3 / 3 + (((29 : ℝ) - (16 : ℝ)) / ((29 : ℝ) + (16 : ℝ))) ^ 5 / 5 + (((29 : ℝ) - (16 : ℝ)) / ((29 : ℝ) + (16 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_31_k7q2 : ((99060861 : ℝ) / 250000000000) ≤ Real.log (31 : ℝ) ^ 2 / ((31 : ℝ) ^ 3 - (31 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 31 4 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 31 (by norm_num) (1716989 / 500000 : ℝ) ((99060861 : ℝ) / 250000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (1716989 / 500000 : ℝ) ≤ (4 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((31 : ℝ) - (16 : ℝ)) / ((31 : ℝ) + (16 : ℝ))) + (((31 : ℝ) - (16 : ℝ)) / ((31 : ℝ) + (16 : ℝ))) ^ 3 / 3 + (((31 : ℝ) - (16 : ℝ)) / ((31 : ℝ) + (16 : ℝ))) ^ 5 / 5 + (((31 : ℝ) - (16 : ℝ)) / ((31 : ℝ) + (16 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_37_k7q2 : ((257600789 : ℝ) / 1000000000000) ≤ Real.log (37 : ℝ) ^ 2 / ((37 : ℝ) ^ 3 - (37 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 37 5 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 37 (by norm_num) (3610917 / 1000000 : ℝ) ((257600789 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (3610917 / 1000000 : ℝ) ≤ (5 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((37 : ℝ) - (32 : ℝ)) / ((37 : ℝ) + (32 : ℝ))) + (((37 : ℝ) - (32 : ℝ)) / ((37 : ℝ) + (32 : ℝ))) ^ 3 / 3 + (((37 : ℝ) - (32 : ℝ)) / ((37 : ℝ) + (32 : ℝ))) ^ 5 / 5 + (((37 : ℝ) - (32 : ℝ)) / ((37 : ℝ) + (32 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_41_k7q2 : ((200212209 : ℝ) / 1000000000000) ≤ Real.log (41 : ℝ) ^ 2 / ((41 : ℝ) ^ 3 - (41 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 41 5 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 41 (by norm_num) (928393 / 250000 : ℝ) ((200212209 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (928393 / 250000 : ℝ) ≤ (5 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((41 : ℝ) - (32 : ℝ)) / ((41 : ℝ) + (32 : ℝ))) + (((41 : ℝ) - (32 : ℝ)) / ((41 : ℝ) + (32 : ℝ))) ^ 3 / 3 + (((41 : ℝ) - (32 : ℝ)) / ((41 : ℝ) + (32 : ℝ))) ^ 5 / 5 + (((41 : ℝ) - (32 : ℝ)) / ((41 : ℝ) + (32 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_43_k7q2 : ((178025589 : ℝ) / 1000000000000) ≤ Real.log (43 : ℝ) ^ 2 / ((43 : ℝ) ^ 3 - (43 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 43 5 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 43 (by norm_num) (9403 / 2500 : ℝ) ((178025589 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (9403 / 2500 : ℝ) ≤ (5 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((43 : ℝ) - (32 : ℝ)) / ((43 : ℝ) + (32 : ℝ))) + (((43 : ℝ) - (32 : ℝ)) / ((43 : ℝ) + (32 : ℝ))) ^ 3 / 3 + (((43 : ℝ) - (32 : ℝ)) / ((43 : ℝ) + (32 : ℝ))) ^ 5 / 5 + (((43 : ℝ) - (32 : ℝ)) / ((43 : ℝ) + (32 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_47_k7q2 : ((142842583 : ℝ) / 1000000000000) ≤ Real.log (47 : ℝ) ^ 2 / ((47 : ℝ) ^ 3 - (47 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 47 5 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 47 (by norm_num) (3850147 / 1000000 : ℝ) ((142842583 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (3850147 / 1000000 : ℝ) ≤ (5 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((47 : ℝ) - (32 : ℝ)) / ((47 : ℝ) + (32 : ℝ))) + (((47 : ℝ) - (32 : ℝ)) / ((47 : ℝ) + (32 : ℝ))) ^ 3 / 3 + (((47 : ℝ) - (32 : ℝ)) / ((47 : ℝ) + (32 : ℝ))) ^ 5 / 5 + (((47 : ℝ) - (32 : ℝ)) / ((47 : ℝ) + (32 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_53_k7q2 : ((105918471 : ℝ) / 1000000000000) ≤ Real.log (53 : ℝ) ^ 2 / ((53 : ℝ) ^ 3 - (53 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 53 5 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 53 (by norm_num) (3970291 / 1000000 : ℝ) ((105918471 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (3970291 / 1000000 : ℝ) ≤ (5 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((53 : ℝ) - (32 : ℝ)) / ((53 : ℝ) + (32 : ℝ))) + (((53 : ℝ) - (32 : ℝ)) / ((53 : ℝ) + (32 : ℝ))) ^ 3 / 3 + (((53 : ℝ) - (32 : ℝ)) / ((53 : ℝ) + (32 : ℝ))) ^ 5 / 5 + (((53 : ℝ) - (32 : ℝ)) / ((53 : ℝ) + (32 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_59_k7q2 : ((40488689 : ℝ) / 500000000000) ≤ Real.log (59 : ℝ) ^ 2 / ((59 : ℝ) ^ 3 - (59 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 59 5 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 59 (by norm_num) (4077533 / 1000000 : ℝ) ((40488689 : ℝ) / 500000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (4077533 / 1000000 : ℝ) ≤ (5 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((59 : ℝ) - (32 : ℝ)) / ((59 : ℝ) + (32 : ℝ))) + (((59 : ℝ) - (32 : ℝ)) / ((59 : ℝ) + (32 : ℝ))) ^ 3 / 3 + (((59 : ℝ) - (32 : ℝ)) / ((59 : ℝ) + (32 : ℝ))) ^ 5 / 5 + (((59 : ℝ) - (32 : ℝ)) / ((59 : ℝ) + (32 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_61_k7q2 : ((74472181 : ℝ) / 1000000000000) ≤ Real.log (61 : ℝ) ^ 2 / ((61 : ℝ) ^ 3 - (61 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 61 5 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 61 (by norm_num) (4110867 / 1000000 : ℝ) ((74472181 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (4110867 / 1000000 : ℝ) ≤ (5 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((61 : ℝ) - (32 : ℝ)) / ((61 : ℝ) + (32 : ℝ))) + (((61 : ℝ) - (32 : ℝ)) / ((61 : ℝ) + (32 : ℝ))) ^ 3 / 3 + (((61 : ℝ) - (32 : ℝ)) / ((61 : ℝ) + (32 : ℝ))) ^ 5 / 5 + (((61 : ℝ) - (32 : ℝ)) / ((61 : ℝ) + (32 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_67_k7q2 : ((14698761 : ℝ) / 250000000000) ≤ Real.log (67 : ℝ) ^ 2 / ((67 : ℝ) ^ 3 - (67 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 67 6 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 67 (by norm_num) (1051173 / 250000 : ℝ) ((14698761 : ℝ) / 250000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (1051173 / 250000 : ℝ) ≤ (6 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((67 : ℝ) - (64 : ℝ)) / ((67 : ℝ) + (64 : ℝ))) + (((67 : ℝ) - (64 : ℝ)) / ((67 : ℝ) + (64 : ℝ))) ^ 3 / 3 + (((67 : ℝ) - (64 : ℝ)) / ((67 : ℝ) + (64 : ℝ))) ^ 5 / 5 + (((67 : ℝ) - (64 : ℝ)) / ((67 : ℝ) + (64 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_71_k7q2 : ((50778091 : ℝ) / 1000000000000) ≤ Real.log (71 : ℝ) ^ 2 / ((71 : ℝ) ^ 3 - (71 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 71 6 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 71 (by norm_num) (4262679 / 1000000 : ℝ) ((50778091 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (4262679 / 1000000 : ℝ) ≤ (6 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((71 : ℝ) - (64 : ℝ)) / ((71 : ℝ) + (64 : ℝ))) + (((71 : ℝ) - (64 : ℝ)) / ((71 : ℝ) + (64 : ℝ))) ^ 3 / 3 + (((71 : ℝ) - (64 : ℝ)) / ((71 : ℝ) + (64 : ℝ))) ^ 5 / 5 + (((71 : ℝ) - (64 : ℝ)) / ((71 : ℝ) + (64 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_73_k7q2 : ((5916031 : ℝ) / 125000000000) ≤ Real.log (73 : ℝ) ^ 2 / ((73 : ℝ) ^ 3 - (73 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 73 6 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 73 (by norm_num) (4290459 / 1000000 : ℝ) ((5916031 : ℝ) / 125000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (4290459 / 1000000 : ℝ) ≤ (6 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((73 : ℝ) - (64 : ℝ)) / ((73 : ℝ) + (64 : ℝ))) + (((73 : ℝ) - (64 : ℝ)) / ((73 : ℝ) + (64 : ℝ))) ^ 3 / 3 + (((73 : ℝ) - (64 : ℝ)) / ((73 : ℝ) + (64 : ℝ))) ^ 5 / 5 + (((73 : ℝ) - (64 : ℝ)) / ((73 : ℝ) + (64 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_79_k7q2 : ((9682361 : ℝ) / 250000000000) ≤ Real.log (79 : ℝ) ^ 2 / ((79 : ℝ) ^ 3 - (79 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 79 6 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 79 (by norm_num) (4369447 / 1000000 : ℝ) ((9682361 : ℝ) / 250000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (4369447 / 1000000 : ℝ) ≤ (6 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((79 : ℝ) - (64 : ℝ)) / ((79 : ℝ) + (64 : ℝ))) + (((79 : ℝ) - (64 : ℝ)) / ((79 : ℝ) + (64 : ℝ))) ^ 3 / 3 + (((79 : ℝ) - (64 : ℝ)) / ((79 : ℝ) + (64 : ℝ))) ^ 5 / 5 + (((79 : ℝ) - (64 : ℝ)) / ((79 : ℝ) + (64 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_83_k7q2 : ((17077147 : ℝ) / 500000000000) ≤ Real.log (83 : ℝ) ^ 2 / ((83 : ℝ) ^ 3 - (83 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 83 6 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 83 (by norm_num) (110471 / 25000 : ℝ) ((17077147 : ℝ) / 500000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (110471 / 25000 : ℝ) ≤ (6 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((83 : ℝ) - (64 : ℝ)) / ((83 : ℝ) + (64 : ℝ))) + (((83 : ℝ) - (64 : ℝ)) / ((83 : ℝ) + (64 : ℝ))) ^ 3 / 3 + (((83 : ℝ) - (64 : ℝ)) / ((83 : ℝ) + (64 : ℝ))) ^ 5 / 5 + (((83 : ℝ) - (64 : ℝ)) / ((83 : ℝ) + (64 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_89_k7q2 : ((1429169 : ℝ) / 50000000000) ≤ Real.log (89 : ℝ) ^ 2 / ((89 : ℝ) ^ 3 - (89 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 89 6 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 89 (by norm_num) (1122159 / 250000 : ℝ) ((1429169 : ℝ) / 50000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (1122159 / 250000 : ℝ) ≤ (6 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((89 : ℝ) - (64 : ℝ)) / ((89 : ℝ) + (64 : ℝ))) + (((89 : ℝ) - (64 : ℝ)) / ((89 : ℝ) + (64 : ℝ))) ^ 3 / 3 + (((89 : ℝ) - (64 : ℝ)) / ((89 : ℝ) + (64 : ℝ))) ^ 5 / 5 + (((89 : ℝ) - (64 : ℝ)) / ((89 : ℝ) + (64 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_97_k7q2 : ((22932853 : ℝ) / 1000000000000) ≤ Real.log (97 : ℝ) ^ 2 / ((97 : ℝ) ^ 3 - (97 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 97 6 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 97 (by norm_num) (457471 / 100000 : ℝ) ((22932853 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (457471 / 100000 : ℝ) ≤ (6 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((97 : ℝ) - (64 : ℝ)) / ((97 : ℝ) + (64 : ℝ))) + (((97 : ℝ) - (64 : ℝ)) / ((97 : ℝ) + (64 : ℝ))) ^ 3 / 3 + (((97 : ℝ) - (64 : ℝ)) / ((97 : ℝ) + (64 : ℝ))) ^ 5 / 5 + (((97 : ℝ) - (64 : ℝ)) / ((97 : ℝ) + (64 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_101_k7q2 : ((20674949 : ℝ) / 1000000000000) ≤ Real.log (101 : ℝ) ^ 2 / ((101 : ℝ) ^ 3 - (101 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 101 6 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 101 (by norm_num) (57689 / 12500 : ℝ) ((20674949 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (57689 / 12500 : ℝ) ≤ (6 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((101 : ℝ) - (64 : ℝ)) / ((101 : ℝ) + (64 : ℝ))) + (((101 : ℝ) - (64 : ℝ)) / ((101 : ℝ) + (64 : ℝ))) ^ 3 / 3 + (((101 : ℝ) - (64 : ℝ)) / ((101 : ℝ) + (64 : ℝ))) ^ 5 / 5 + (((101 : ℝ) - (64 : ℝ)) / ((101 : ℝ) + (64 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_103_k7q2 : ((19659739 : ℝ) / 1000000000000) ≤ Real.log (103 : ℝ) ^ 2 / ((103 : ℝ) ^ 3 - (103 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 103 6 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 103 (by norm_num) (579341 / 125000 : ℝ) ((19659739 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (579341 / 125000 : ℝ) ≤ (6 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((103 : ℝ) - (64 : ℝ)) / ((103 : ℝ) + (64 : ℝ))) + (((103 : ℝ) - (64 : ℝ)) / ((103 : ℝ) + (64 : ℝ))) ^ 3 / 3 + (((103 : ℝ) - (64 : ℝ)) / ((103 : ℝ) + (64 : ℝ))) ^ 5 / 5 + (((103 : ℝ) - (64 : ℝ)) / ((103 : ℝ) + (64 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_107_k7q2 : ((713027 : ℝ) / 40000000000) ≤ Real.log (107 : ℝ) ^ 2 / ((107 : ℝ) ^ 3 - (107 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 107 6 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 107 (by norm_num) (4672827 / 1000000 : ℝ) ((713027 : ℝ) / 40000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (4672827 / 1000000 : ℝ) ≤ (6 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((107 : ℝ) - (64 : ℝ)) / ((107 : ℝ) + (64 : ℝ))) + (((107 : ℝ) - (64 : ℝ)) / ((107 : ℝ) + (64 : ℝ))) ^ 3 / 3 + (((107 : ℝ) - (64 : ℝ)) / ((107 : ℝ) + (64 : ℝ))) ^ 5 / 5 + (((107 : ℝ) - (64 : ℝ)) / ((107 : ℝ) + (64 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_109_k7q2 : ((8498103 : ℝ) / 500000000000) ≤ Real.log (109 : ℝ) ^ 2 / ((109 : ℝ) ^ 3 - (109 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 109 6 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 109 (by norm_num) (2345673 / 500000 : ℝ) ((8498103 : ℝ) / 500000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (2345673 / 500000 : ℝ) ≤ (6 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((109 : ℝ) - (64 : ℝ)) / ((109 : ℝ) + (64 : ℝ))) + (((109 : ℝ) - (64 : ℝ)) / ((109 : ℝ) + (64 : ℝ))) ^ 3 / 3 + (((109 : ℝ) - (64 : ℝ)) / ((109 : ℝ) + (64 : ℝ))) ^ 5 / 5 + (((109 : ℝ) - (64 : ℝ)) / ((109 : ℝ) + (64 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_113_k7q2 : ((3097923 : ℝ) / 200000000000) ≤ Real.log (113 : ℝ) ^ 2 / ((113 : ℝ) ^ 3 - (113 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 113 6 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 113 (by norm_num) (945477 / 200000 : ℝ) ((3097923 : ℝ) / 200000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (945477 / 200000 : ℝ) ≤ (6 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((113 : ℝ) - (64 : ℝ)) / ((113 : ℝ) + (64 : ℝ))) + (((113 : ℝ) - (64 : ℝ)) / ((113 : ℝ) + (64 : ℝ))) ^ 3 / 3 + (((113 : ℝ) - (64 : ℝ)) / ((113 : ℝ) + (64 : ℝ))) ^ 5 / 5 + (((113 : ℝ) - (64 : ℝ)) / ((113 : ℝ) + (64 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_127_k7q2 : ((11456591 : ℝ) / 1000000000000) ≤ Real.log (127 : ℝ) ^ 2 / ((127 : ℝ) ^ 3 - (127 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 127 6 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 127 (by norm_num) (193767 / 40000 : ℝ) ((11456591 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (193767 / 40000 : ℝ) ≤ (6 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((127 : ℝ) - (64 : ℝ)) / ((127 : ℝ) + (64 : ℝ))) + (((127 : ℝ) - (64 : ℝ)) / ((127 : ℝ) + (64 : ℝ))) ^ 3 / 3 + (((127 : ℝ) - (64 : ℝ)) / ((127 : ℝ) + (64 : ℝ))) ^ 5 / 5 + (((127 : ℝ) - (64 : ℝ)) / ((127 : ℝ) + (64 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_131_k7q2 : ((10572939 : ℝ) / 1000000000000) ≤ Real.log (131 : ℝ) ^ 2 / ((131 : ℝ) ^ 3 - (131 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 131 7 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 131 (by norm_num) (4875197 / 1000000 : ℝ) ((10572939 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (4875197 / 1000000 : ℝ) ≤ (7 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((131 : ℝ) - (128 : ℝ)) / ((131 : ℝ) + (128 : ℝ))) + (((131 : ℝ) - (128 : ℝ)) / ((131 : ℝ) + (128 : ℝ))) ^ 3 / 3 + (((131 : ℝ) - (128 : ℝ)) / ((131 : ℝ) + (128 : ℝ))) ^ 5 / 5 + (((131 : ℝ) - (128 : ℝ)) / ((131 : ℝ) + (128 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_137_k7q2 : ((9414301 : ℝ) / 1000000000000) ≤ Real.log (137 : ℝ) ^ 2 / ((137 : ℝ) ^ 3 - (137 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 137 7 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 137 (by norm_num) (245999 / 50000 : ℝ) ((9414301 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (245999 / 50000 : ℝ) ≤ (7 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((137 : ℝ) - (128 : ℝ)) / ((137 : ℝ) + (128 : ℝ))) + (((137 : ℝ) - (128 : ℝ)) / ((137 : ℝ) + (128 : ℝ))) ^ 3 / 3 + (((137 : ℝ) - (128 : ℝ)) / ((137 : ℝ) + (128 : ℝ))) ^ 5 / 5 + (((137 : ℝ) - (128 : ℝ)) / ((137 : ℝ) + (128 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_139_k7q2 : ((2266729 : ℝ) / 250000000000) ≤ Real.log (139 : ℝ) ^ 2 / ((139 : ℝ) ^ 3 - (139 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 139 7 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 139 (by norm_num) (4934473 / 1000000 : ℝ) ((2266729 : ℝ) / 250000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (4934473 / 1000000 : ℝ) ≤ (7 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((139 : ℝ) - (128 : ℝ)) / ((139 : ℝ) + (128 : ℝ))) + (((139 : ℝ) - (128 : ℝ)) / ((139 : ℝ) + (128 : ℝ))) ^ 3 / 3 + (((139 : ℝ) - (128 : ℝ)) / ((139 : ℝ) + (128 : ℝ))) ^ 5 / 5 + (((139 : ℝ) - (128 : ℝ)) / ((139 : ℝ) + (128 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_149_k7q2 : ((7569827 : ℝ) / 1000000000000) ≤ Real.log (149 : ℝ) ^ 2 / ((149 : ℝ) ^ 3 - (149 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 149 7 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 149 (by norm_num) (2501973 / 500000 : ℝ) ((7569827 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (2501973 / 500000 : ℝ) ≤ (7 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((149 : ℝ) - (128 : ℝ)) / ((149 : ℝ) + (128 : ℝ))) + (((149 : ℝ) - (128 : ℝ)) / ((149 : ℝ) + (128 : ℝ))) ^ 3 / 3 + (((149 : ℝ) - (128 : ℝ)) / ((149 : ℝ) + (128 : ℝ))) ^ 5 / 5 + (((149 : ℝ) - (128 : ℝ)) / ((149 : ℝ) + (128 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_151_k7q2 : ((3655903 : ℝ) / 500000000000) ≤ Real.log (151 : ℝ) ^ 2 / ((151 : ℝ) ^ 3 - (151 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 151 7 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 151 (by norm_num) (5017279 / 1000000 : ℝ) ((3655903 : ℝ) / 500000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (5017279 / 1000000 : ℝ) ≤ (7 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((151 : ℝ) - (128 : ℝ)) / ((151 : ℝ) + (128 : ℝ))) + (((151 : ℝ) - (128 : ℝ)) / ((151 : ℝ) + (128 : ℝ))) ^ 3 / 3 + (((151 : ℝ) - (128 : ℝ)) / ((151 : ℝ) + (128 : ℝ))) ^ 5 / 5 + (((151 : ℝ) - (128 : ℝ)) / ((151 : ℝ) + (128 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_157_k7q2 : ((825819 : ℝ) / 125000000000) ≤ Real.log (157 : ℝ) ^ 2 / ((157 : ℝ) ^ 3 - (157 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 157 7 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 157 (by norm_num) (1011249 / 200000 : ℝ) ((825819 : ℝ) / 125000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (1011249 / 200000 : ℝ) ≤ (7 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((157 : ℝ) - (128 : ℝ)) / ((157 : ℝ) + (128 : ℝ))) + (((157 : ℝ) - (128 : ℝ)) / ((157 : ℝ) + (128 : ℝ))) ^ 3 / 3 + (((157 : ℝ) - (128 : ℝ)) / ((157 : ℝ) + (128 : ℝ))) ^ 5 / 5 + (((157 : ℝ) - (128 : ℝ)) / ((157 : ℝ) + (128 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_163_k7q2 : ((2995703 : ℝ) / 500000000000) ≤ Real.log (163 : ℝ) ^ 2 / ((163 : ℝ) ^ 3 - (163 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 163 7 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 163 (by norm_num) (163 / 32 : ℝ) ((2995703 : ℝ) / 500000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (163 / 32 : ℝ) ≤ (7 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((163 : ℝ) - (128 : ℝ)) / ((163 : ℝ) + (128 : ℝ))) + (((163 : ℝ) - (128 : ℝ)) / ((163 : ℝ) + (128 : ℝ))) ^ 3 / 3 + (((163 : ℝ) - (128 : ℝ)) / ((163 : ℝ) + (128 : ℝ))) ^ 5 / 5 + (((163 : ℝ) - (128 : ℝ)) / ((163 : ℝ) + (128 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_167_k7q2 : ((5624261 : ℝ) / 1000000000000) ≤ Real.log (167 : ℝ) ^ 2 / ((167 : ℝ) ^ 3 - (167 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 167 7 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 167 (by norm_num) (5117993 / 1000000 : ℝ) ((5624261 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (5117993 / 1000000 : ℝ) ≤ (7 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((167 : ℝ) - (128 : ℝ)) / ((167 : ℝ) + (128 : ℝ))) + (((167 : ℝ) - (128 : ℝ)) / ((167 : ℝ) + (128 : ℝ))) ^ 3 / 3 + (((167 : ℝ) - (128 : ℝ)) / ((167 : ℝ) + (128 : ℝ))) ^ 5 / 5 + (((167 : ℝ) - (128 : ℝ)) / ((167 : ℝ) + (128 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_173_k7q2 : ((5129151 : ℝ) / 1000000000000) ≤ Real.log (173 : ℝ) ^ 2 / ((173 : ℝ) ^ 3 - (173 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 173 7 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 173 (by norm_num) (5153291 / 1000000 : ℝ) ((5129151 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (5153291 / 1000000 : ℝ) ≤ (7 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((173 : ℝ) - (128 : ℝ)) / ((173 : ℝ) + (128 : ℝ))) + (((173 : ℝ) - (128 : ℝ)) / ((173 : ℝ) + (128 : ℝ))) ^ 3 / 3 + (((173 : ℝ) - (128 : ℝ)) / ((173 : ℝ) + (128 : ℝ))) ^ 5 / 5 + (((173 : ℝ) - (128 : ℝ)) / ((173 : ℝ) + (128 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_179_k7q2 : ((586491 : ℝ) / 125000000000) ≤ Real.log (179 : ℝ) ^ 2 / ((179 : ℝ) ^ 3 - (179 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 179 7 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 179 (by norm_num) (1037477 / 200000 : ℝ) ((586491 : ℝ) / 125000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (1037477 / 200000 : ℝ) ≤ (7 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((179 : ℝ) - (128 : ℝ)) / ((179 : ℝ) + (128 : ℝ))) + (((179 : ℝ) - (128 : ℝ)) / ((179 : ℝ) + (128 : ℝ))) ^ 3 / 3 + (((179 : ℝ) - (128 : ℝ)) / ((179 : ℝ) + (128 : ℝ))) ^ 5 / 5 + (((179 : ℝ) - (128 : ℝ)) / ((179 : ℝ) + (128 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_181_k7q2 : ((4557567 : ℝ) / 1000000000000) ≤ Real.log (181 : ℝ) ^ 2 / ((181 : ℝ) ^ 3 - (181 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 181 7 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 181 (by norm_num) (5198497 / 1000000 : ℝ) ((4557567 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (5198497 / 1000000 : ℝ) ≤ (7 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((181 : ℝ) - (128 : ℝ)) / ((181 : ℝ) + (128 : ℝ))) + (((181 : ℝ) - (128 : ℝ)) / ((181 : ℝ) + (128 : ℝ))) ^ 3 / 3 + (((181 : ℝ) - (128 : ℝ)) / ((181 : ℝ) + (128 : ℝ))) ^ 5 / 5 + (((181 : ℝ) - (128 : ℝ)) / ((181 : ℝ) + (128 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_191_k7q2 : ((395919 : ℝ) / 100000000000) ≤ Real.log (191 : ℝ) ^ 2 / ((191 : ℝ) ^ 3 - (191 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 191 7 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 191 (by norm_num) (5252273 / 1000000 : ℝ) ((395919 : ℝ) / 100000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (5252273 / 1000000 : ℝ) ≤ (7 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((191 : ℝ) - (128 : ℝ)) / ((191 : ℝ) + (128 : ℝ))) + (((191 : ℝ) - (128 : ℝ)) / ((191 : ℝ) + (128 : ℝ))) ^ 3 / 3 + (((191 : ℝ) - (128 : ℝ)) / ((191 : ℝ) + (128 : ℝ))) ^ 5 / 5 + (((191 : ℝ) - (128 : ℝ)) / ((191 : ℝ) + (128 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_193_k7q2 : ((963153 : ℝ) / 250000000000) ≤ Real.log (193 : ℝ) ^ 2 / ((193 : ℝ) ^ 3 - (193 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 193 7 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 193 (by norm_num) (526269 / 100000 : ℝ) ((963153 : ℝ) / 250000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (526269 / 100000 : ℝ) ≤ (7 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((193 : ℝ) - (128 : ℝ)) / ((193 : ℝ) + (128 : ℝ))) + (((193 : ℝ) - (128 : ℝ)) / ((193 : ℝ) + (128 : ℝ))) ^ 3 / 3 + (((193 : ℝ) - (128 : ℝ)) / ((193 : ℝ) + (128 : ℝ))) ^ 5 / 5 + (((193 : ℝ) - (128 : ℝ)) / ((193 : ℝ) + (128 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_197_k7q2 : ((45637 : ℝ) / 12500000000) ≤ Real.log (197 : ℝ) ^ 2 / ((197 : ℝ) ^ 3 - (197 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 197 7 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 197 (by norm_num) (5283203 / 1000000 : ℝ) ((45637 : ℝ) / 12500000000) (by norm_num) ?_ (by norm_num)
  have hrat : (5283203 / 1000000 : ℝ) ≤ (7 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((197 : ℝ) - (128 : ℝ)) / ((197 : ℝ) + (128 : ℝ))) + (((197 : ℝ) - (128 : ℝ)) / ((197 : ℝ) + (128 : ℝ))) ^ 3 / 3 + (((197 : ℝ) - (128 : ℝ)) / ((197 : ℝ) + (128 : ℝ))) ^ 5 / 5 + (((197 : ℝ) - (128 : ℝ)) / ((197 : ℝ) + (128 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_199_k7q2 : ((1777769 : ℝ) / 500000000000) ≤ Real.log (199 : ℝ) ^ 2 / ((199 : ℝ) ^ 3 - (199 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 199 7 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 199 (by norm_num) (661663 / 125000 : ℝ) ((1777769 : ℝ) / 500000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (661663 / 125000 : ℝ) ≤ (7 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((199 : ℝ) - (128 : ℝ)) / ((199 : ℝ) + (128 : ℝ))) + (((199 : ℝ) - (128 : ℝ)) / ((199 : ℝ) + (128 : ℝ))) ^ 3 / 3 + (((199 : ℝ) - (128 : ℝ)) / ((199 : ℝ) + (128 : ℝ))) ^ 5 / 5 + (((199 : ℝ) - (128 : ℝ)) / ((199 : ℝ) + (128 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_211_k7q2 : ((1524549 : ℝ) / 500000000000) ≤ Real.log (211 : ℝ) ^ 2 / ((211 : ℝ) ^ 3 - (211 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 211 7 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 211 (by norm_num) (5351857 / 1000000 : ℝ) ((1524549 : ℝ) / 500000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (5351857 / 1000000 : ℝ) ≤ (7 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((211 : ℝ) - (128 : ℝ)) / ((211 : ℝ) + (128 : ℝ))) + (((211 : ℝ) - (128 : ℝ)) / ((211 : ℝ) + (128 : ℝ))) ^ 3 / 3 + (((211 : ℝ) - (128 : ℝ)) / ((211 : ℝ) + (128 : ℝ))) ^ 5 / 5 + (((211 : ℝ) - (128 : ℝ)) / ((211 : ℝ) + (128 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_223_k7q2 : ((2636537 : ℝ) / 1000000000000) ≤ Real.log (223 : ℝ) ^ 2 / ((223 : ℝ) ^ 3 - (223 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 223 7 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 223 (by norm_num) (5407169 / 1000000 : ℝ) ((2636537 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (5407169 / 1000000 : ℝ) ≤ (7 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((223 : ℝ) - (128 : ℝ)) / ((223 : ℝ) + (128 : ℝ))) + (((223 : ℝ) - (128 : ℝ)) / ((223 : ℝ) + (128 : ℝ))) ^ 3 / 3 + (((223 : ℝ) - (128 : ℝ)) / ((223 : ℝ) + (128 : ℝ))) ^ 5 / 5 + (((223 : ℝ) - (128 : ℝ)) / ((223 : ℝ) + (128 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_227_k7q2 : ((78627 : ℝ) / 31250000000) ≤ Real.log (227 : ℝ) ^ 2 / ((227 : ℝ) ^ 3 - (227 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 227 7 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 227 (by norm_num) (5424947 / 1000000 : ℝ) ((78627 : ℝ) / 31250000000) (by norm_num) ?_ (by norm_num)
  have hrat : (5424947 / 1000000 : ℝ) ≤ (7 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((227 : ℝ) - (128 : ℝ)) / ((227 : ℝ) + (128 : ℝ))) + (((227 : ℝ) - (128 : ℝ)) / ((227 : ℝ) + (128 : ℝ))) ^ 3 / 3 + (((227 : ℝ) - (128 : ℝ)) / ((227 : ℝ) + (128 : ℝ))) ^ 5 / 5 + (((227 : ℝ) - (128 : ℝ)) / ((227 : ℝ) + (128 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_229_k7q2 : ((2458647 : ℝ) / 1000000000000) ≤ Real.log (229 : ℝ) ^ 2 / ((229 : ℝ) ^ 3 - (229 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 229 7 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 229 (by norm_num) (5433719 / 1000000 : ℝ) ((2458647 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (5433719 / 1000000 : ℝ) ≤ (7 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((229 : ℝ) - (128 : ℝ)) / ((229 : ℝ) + (128 : ℝ))) + (((229 : ℝ) - (128 : ℝ)) / ((229 : ℝ) + (128 : ℝ))) ^ 3 / 3 + (((229 : ℝ) - (128 : ℝ)) / ((229 : ℝ) + (128 : ℝ))) ^ 5 / 5 + (((229 : ℝ) - (128 : ℝ)) / ((229 : ℝ) + (128 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_233_k7q2 : ((2349081 : ℝ) / 1000000000000) ≤ Real.log (233 : ℝ) ^ 2 / ((233 : ℝ) ^ 3 - (233 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 233 7 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 233 (by norm_num) (2725517 / 500000 : ℝ) ((2349081 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (2725517 / 500000 : ℝ) ≤ (7 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((233 : ℝ) - (128 : ℝ)) / ((233 : ℝ) + (128 : ℝ))) + (((233 : ℝ) - (128 : ℝ)) / ((233 : ℝ) + (128 : ℝ))) ^ 3 / 3 + (((233 : ℝ) - (128 : ℝ)) / ((233 : ℝ) + (128 : ℝ))) ^ 5 / 5 + (((233 : ℝ) - (128 : ℝ)) / ((233 : ℝ) + (128 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_239_k7q2 : ((439383 : ℝ) / 200000000000) ≤ Real.log (239 : ℝ) ^ 2 / ((239 : ℝ) ^ 3 - (239 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 239 7 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 239 (by norm_num) (2738229 / 500000 : ℝ) ((439383 : ℝ) / 200000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (2738229 / 500000 : ℝ) ≤ (7 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((239 : ℝ) - (128 : ℝ)) / ((239 : ℝ) + (128 : ℝ))) + (((239 : ℝ) - (128 : ℝ)) / ((239 : ℝ) + (128 : ℝ))) ^ 3 / 3 + (((239 : ℝ) - (128 : ℝ)) / ((239 : ℝ) + (128 : ℝ))) ^ 5 / 5 + (((239 : ℝ) - (128 : ℝ)) / ((239 : ℝ) + (128 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_241_k7q2 : ((1074599 : ℝ) / 500000000000) ≤ Real.log (241 : ℝ) ^ 2 / ((241 : ℝ) ^ 3 - (241 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 241 7 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 241 (by norm_num) (5484791 / 1000000 : ℝ) ((1074599 : ℝ) / 500000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (5484791 / 1000000 : ℝ) ≤ (7 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((241 : ℝ) - (128 : ℝ)) / ((241 : ℝ) + (128 : ℝ))) + (((241 : ℝ) - (128 : ℝ)) / ((241 : ℝ) + (128 : ℝ))) ^ 3 / 3 + (((241 : ℝ) - (128 : ℝ)) / ((241 : ℝ) + (128 : ℝ))) ^ 5 / 5 + (((241 : ℝ) - (128 : ℝ)) / ((241 : ℝ) + (128 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_251_k7q2 : ((965361 : ℝ) / 500000000000) ≤ Real.log (251 : ℝ) ^ 2 / ((251 : ℝ) ^ 3 - (251 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 251 7 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 251 (by norm_num) (5525443 / 1000000 : ℝ) ((965361 : ℝ) / 500000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (5525443 / 1000000 : ℝ) ≤ (7 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((251 : ℝ) - (128 : ℝ)) / ((251 : ℝ) + (128 : ℝ))) + (((251 : ℝ) - (128 : ℝ)) / ((251 : ℝ) + (128 : ℝ))) ^ 3 / 3 + (((251 : ℝ) - (128 : ℝ)) / ((251 : ℝ) + (128 : ℝ))) ^ 5 / 5 + (((251 : ℝ) - (128 : ℝ)) / ((251 : ℝ) + (128 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_257_k7q2 : ((1814047 : ℝ) / 1000000000000) ≤ Real.log (257 : ℝ) ^ 2 / ((257 : ℝ) ^ 3 - (257 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 257 8 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 257 (by norm_num) (1387269 / 250000 : ℝ) ((1814047 : ℝ) / 1000000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (1387269 / 250000 : ℝ) ≤ (8 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((257 : ℝ) - (256 : ℝ)) / ((257 : ℝ) + (256 : ℝ))) + (((257 : ℝ) - (256 : ℝ)) / ((257 : ℝ) + (256 : ℝ))) ^ 3 / 3 + (((257 : ℝ) - (256 : ℝ)) / ((257 : ℝ) + (256 : ℝ))) ^ 5 / 5 + (((257 : ℝ) - (256 : ℝ)) / ((257 : ℝ) + (256 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_263_k7q2 : ((170681 : ℝ) / 100000000000) ≤ Real.log (263 : ℝ) ^ 2 / ((263 : ℝ) ^ 3 - (263 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 263 8 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 263 (by norm_num) (2786077 / 500000 : ℝ) ((170681 : ℝ) / 100000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (2786077 / 500000 : ℝ) ≤ (8 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((263 : ℝ) - (256 : ℝ)) / ((263 : ℝ) + (256 : ℝ))) + (((263 : ℝ) - (256 : ℝ)) / ((263 : ℝ) + (256 : ℝ))) ^ 3 / 3 + (((263 : ℝ) - (256 : ℝ)) / ((263 : ℝ) + (256 : ℝ))) ^ 5 / 5 + (((263 : ℝ) - (256 : ℝ)) / ((263 : ℝ) + (256 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_269_k7q2 : ((402017 : ℝ) / 250000000000) ≤ Real.log (269 : ℝ) ^ 2 / ((269 : ℝ) ^ 3 - (269 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 269 8 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 269 (by norm_num) (5594711 / 1000000 : ℝ) ((402017 : ℝ) / 250000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (5594711 / 1000000 : ℝ) ≤ (8 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((269 : ℝ) - (256 : ℝ)) / ((269 : ℝ) + (256 : ℝ))) + (((269 : ℝ) - (256 : ℝ)) / ((269 : ℝ) + (256 : ℝ))) ^ 3 / 3 + (((269 : ℝ) - (256 : ℝ)) / ((269 : ℝ) + (256 : ℝ))) ^ 5 / 5 + (((269 : ℝ) - (256 : ℝ)) / ((269 : ℝ) + (256 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_271_k7q2 : ((788447 : ℝ) / 500000000000) ≤ Real.log (271 : ℝ) ^ 2 / ((271 : ℝ) ^ 3 - (271 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 271 8 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 271 (by norm_num) (2801059 / 500000 : ℝ) ((788447 : ℝ) / 500000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (2801059 / 500000 : ℝ) ≤ (8 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((271 : ℝ) - (256 : ℝ)) / ((271 : ℝ) + (256 : ℝ))) + (((271 : ℝ) - (256 : ℝ)) / ((271 : ℝ) + (256 : ℝ))) ^ 3 / 3 + (((271 : ℝ) - (256 : ℝ)) / ((271 : ℝ) + (256 : ℝ))) ^ 5 / 5 + (((271 : ℝ) - (256 : ℝ)) / ((271 : ℝ) + (256 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_277_k7q2 : ((744097 : ℝ) / 500000000000) ≤ Real.log (277 : ℝ) ^ 2 / ((277 : ℝ) ^ 3 - (277 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 277 8 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 277 (by norm_num) (5624017 / 1000000 : ℝ) ((744097 : ℝ) / 500000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (5624017 / 1000000 : ℝ) ≤ (8 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((277 : ℝ) - (256 : ℝ)) / ((277 : ℝ) + (256 : ℝ))) + (((277 : ℝ) - (256 : ℝ)) / ((277 : ℝ) + (256 : ℝ))) ^ 3 / 3 + (((277 : ℝ) - (256 : ℝ)) / ((277 : ℝ) + (256 : ℝ))) ^ 5 / 5 + (((277 : ℝ) - (256 : ℝ)) / ((277 : ℝ) + (256 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_281_k7q2 : ((716409 : ℝ) / 500000000000) ≤ Real.log (281 : ℝ) ^ 2 / ((281 : ℝ) ^ 3 - (281 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 281 8 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 281 (by norm_num) (2819177 / 500000 : ℝ) ((716409 : ℝ) / 500000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (2819177 / 500000 : ℝ) ≤ (8 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((281 : ℝ) - (256 : ℝ)) / ((281 : ℝ) + (256 : ℝ))) + (((281 : ℝ) - (256 : ℝ)) / ((281 : ℝ) + (256 : ℝ))) ^ 3 / 3 + (((281 : ℝ) - (256 : ℝ)) / ((281 : ℝ) + (256 : ℝ))) ^ 5 / 5 + (((281 : ℝ) - (256 : ℝ)) / ((281 : ℝ) + (256 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_283_k7q2 : ((281237 : ℝ) / 200000000000) ≤ Real.log (283 : ℝ) ^ 2 / ((283 : ℝ) ^ 3 - (283 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 283 8 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 283 (by norm_num) (2822723 / 500000 : ℝ) ((281237 : ℝ) / 200000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (2822723 / 500000 : ℝ) ≤ (8 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((283 : ℝ) - (256 : ℝ)) / ((283 : ℝ) + (256 : ℝ))) + (((283 : ℝ) - (256 : ℝ)) / ((283 : ℝ) + (256 : ℝ))) ^ 3 / 3 + (((283 : ℝ) - (256 : ℝ)) / ((283 : ℝ) + (256 : ℝ))) ^ 5 / 5 + (((283 : ℝ) - (256 : ℝ)) / ((283 : ℝ) + (256 : ℝ))) ^ 7 / 7) := by norm_num
  linarith

private theorem prime_term_ge_293_k7q2 : ((12827 : ℝ) / 10000000000) ≤ Real.log (293 : ℝ) ^ 2 / ((293 : ℝ) ^ 3 - (293 : ℝ)) := by
  have hdy := log_ge_pow2_k7q2 293 8 256 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine prime_term_div_ge_k7q2 293 (by norm_num) (1420043 / 250000 : ℝ) ((12827 : ℝ) / 10000000000) (by norm_num) ?_ (by norm_num)
  have hrat : (1420043 / 250000 : ℝ) ≤ (8 : ℝ) * (6931471803 / 10000000000 : ℝ) + 2 * ((((293 : ℝ) - (256 : ℝ)) / ((293 : ℝ) + (256 : ℝ))) + (((293 : ℝ) - (256 : ℝ)) / ((293 : ℝ) + (256 : ℝ))) ^ 3 / 3 + (((293 : ℝ) - (256 : ℝ)) / ((293 : ℝ) + (256 : ℝ))) ^ 5 / 5 + (((293 : ℝ) - (256 : ℝ)) / ((293 : ℝ) + (256 : ℝ))) ^ 7 / 7) := by norm_num
  linarith


private theorem prime_g_sum_ge_k7q2 :
    (1767 : ℝ) / 10000 ≤
      ∑' p : Nat.Primes, Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ 3 - (p : ℝ)) := by
  let g : Nat.Primes → ℝ := fun p => Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ 3 - (p : ℝ))
  let pOf : Fin 62 → Nat.Primes := ![⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩, ⟨7, by norm_num⟩, ⟨11, by norm_num⟩, ⟨13, by norm_num⟩, ⟨17, by norm_num⟩, ⟨19, by norm_num⟩, ⟨23, by norm_num⟩, ⟨29, by norm_num⟩, ⟨31, by norm_num⟩, ⟨37, by norm_num⟩, ⟨41, by norm_num⟩, ⟨43, by norm_num⟩, ⟨47, by norm_num⟩, ⟨53, by norm_num⟩, ⟨59, by norm_num⟩, ⟨61, by norm_num⟩, ⟨67, by norm_num⟩, ⟨71, by norm_num⟩, ⟨73, by norm_num⟩, ⟨79, by norm_num⟩, ⟨83, by norm_num⟩, ⟨89, by norm_num⟩, ⟨97, by norm_num⟩, ⟨101, by norm_num⟩, ⟨103, by norm_num⟩, ⟨107, by norm_num⟩, ⟨109, by norm_num⟩, ⟨113, by norm_num⟩, ⟨127, by norm_num⟩, ⟨131, by norm_num⟩, ⟨137, by norm_num⟩, ⟨139, by norm_num⟩, ⟨149, by norm_num⟩, ⟨151, by norm_num⟩, ⟨157, by norm_num⟩, ⟨163, by norm_num⟩, ⟨167, by norm_num⟩, ⟨173, by norm_num⟩, ⟨179, by norm_num⟩, ⟨181, by norm_num⟩, ⟨191, by norm_num⟩, ⟨193, by norm_num⟩, ⟨197, by norm_num⟩, ⟨199, by norm_num⟩, ⟨211, by norm_num⟩, ⟨223, by norm_num⟩, ⟨227, by norm_num⟩, ⟨229, by norm_num⟩, ⟨233, by norm_num⟩, ⟨239, by norm_num⟩, ⟨241, by norm_num⟩, ⟨251, by norm_num⟩, ⟨257, by norm_num⟩, ⟨263, by norm_num⟩, ⟨269, by norm_num⟩, ⟨271, by norm_num⟩, ⟨277, by norm_num⟩, ⟨281, by norm_num⟩, ⟨283, by norm_num⟩, ⟨293, by norm_num⟩]
  let tOf : Fin 62 → ℚ := ![(80075460601 / 1000000000000 : ℚ), (25144756803 / 500000000000 : ℚ), (2698216101 / 125000000000 : ℚ), (11269517691 / 1000000000000 : ℚ), (174239407 / 40000000000 : ℚ), (3012343517 / 1000000000000 : ℚ), (819760611 / 500000000000 : ℚ), (316875553 / 250000000000 : ℚ), (809562139 / 1000000000000 : ℚ), (116365511 / 250000000000 : ℚ), (99060861 / 250000000000 : ℚ), (257600789 / 1000000000000 : ℚ), (200212209 / 1000000000000 : ℚ), (178025589 / 1000000000000 : ℚ), (142842583 / 1000000000000 : ℚ), (105918471 / 1000000000000 : ℚ), (40488689 / 500000000000 : ℚ), (74472181 / 1000000000000 : ℚ), (14698761 / 250000000000 : ℚ), (50778091 / 1000000000000 : ℚ), (5916031 / 125000000000 : ℚ), (9682361 / 250000000000 : ℚ), (17077147 / 500000000000 : ℚ), (1429169 / 50000000000 : ℚ), (22932853 / 1000000000000 : ℚ), (20674949 / 1000000000000 : ℚ), (19659739 / 1000000000000 : ℚ), (713027 / 40000000000 : ℚ), (8498103 / 500000000000 : ℚ), (3097923 / 200000000000 : ℚ), (11456591 / 1000000000000 : ℚ), (10572939 / 1000000000000 : ℚ), (9414301 / 1000000000000 : ℚ), (2266729 / 250000000000 : ℚ), (7569827 / 1000000000000 : ℚ), (3655903 / 500000000000 : ℚ), (825819 / 125000000000 : ℚ), (2995703 / 500000000000 : ℚ), (5624261 / 1000000000000 : ℚ), (5129151 / 1000000000000 : ℚ), (586491 / 125000000000 : ℚ), (4557567 / 1000000000000 : ℚ), (395919 / 100000000000 : ℚ), (963153 / 250000000000 : ℚ), (45637 / 12500000000 : ℚ), (1777769 / 500000000000 : ℚ), (1524549 / 500000000000 : ℚ), (2636537 / 1000000000000 : ℚ), (78627 / 31250000000 : ℚ), (2458647 / 1000000000000 : ℚ), (2349081 / 1000000000000 : ℚ), (439383 / 200000000000 : ℚ), (1074599 / 500000000000 : ℚ), (965361 / 500000000000 : ℚ), (1814047 / 1000000000000 : ℚ), (170681 / 100000000000 : ℚ), (402017 / 250000000000 : ℚ), (788447 / 500000000000 : ℚ), (744097 / 500000000000 : ℚ), (716409 / 500000000000 : ℚ), (281237 / 200000000000 : ℚ), (12827 / 10000000000 : ℚ)]
  have hf2 : Summable (fun p : Nat.Primes =>
      Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - (p : ℝ))) := Summability272.part3_summable
  have hg_nonneg : ∀ p : Nat.Primes, 0 ≤ g p := by
    intro p
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.property.two_le
    have hden : (0 : ℝ) < (p : ℝ) ^ 3 - (p : ℝ) := by
      have hp : (0 : ℝ) < (p : ℝ) := by linarith
      nlinarith [mul_pos (show (0 : ℝ) < (p : ℝ) - 1 by linarith)
        (show (0 : ℝ) < (p : ℝ) ^ 2 + (p : ℝ) - 1 by nlinarith)]
    exact div_nonneg (sq_nonneg _) hden.le
  have hg : Summable g := by
    refine hf2.of_nonneg_of_le (fun p => hg_nonneg p) ?_
    intro p
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.property.two_le
    have hden2 : (0 : ℝ) < (p : ℝ) ^ 2 - (p : ℝ) := by nlinarith
    calc
      g p = Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ 3 - (p : ℝ)) := rfl
      _ ≤ Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - (p : ℝ)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden2 (by nlinarith)
  have hterm_i : ∀ i : Fin 62, ((tOf i : ℚ) : ℝ) ≤ g (pOf i) := by
    intro i
    fin_cases i
    · simpa [pOf, tOf, g] using prime_term_ge_2_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_3_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_5_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_7_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_11_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_13_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_17_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_19_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_23_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_29_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_31_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_37_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_41_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_43_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_47_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_53_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_59_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_61_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_67_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_71_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_73_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_79_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_83_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_89_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_97_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_101_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_103_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_107_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_109_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_113_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_127_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_131_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_137_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_139_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_149_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_151_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_157_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_163_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_167_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_173_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_179_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_181_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_191_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_193_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_197_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_199_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_211_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_223_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_227_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_229_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_233_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_239_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_241_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_251_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_257_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_263_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_269_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_271_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_277_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_281_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_283_k7q2
    · simpa [pOf, tOf, g] using prime_term_ge_293_k7q2
  have hinj : Function.Injective pOf := by decide +kernel
  have hsum_ge : (1767 : ℝ) / 10000 ≤ ∑ i : Fin 62, ((tOf i : ℚ) : ℝ) := by
    have hQ : (1767 : ℚ) / 10000 ≤ ∑ i : Fin 62, tOf i := by decide +kernel
    have hcast : ((∑ i : Fin 62, tOf i : ℚ) : ℝ) =
        ∑ i : Fin 62, ((tOf i : ℚ) : ℝ) := by push_cast; rfl
    have hcastL : (((1767 : ℚ) / 10000 : ℚ) : ℝ) = (1767 : ℝ) / 10000 := by norm_num
    have hQr : (1767 : ℝ) / 10000 ≤ ((∑ i : Fin 62, tOf i : ℚ) : ℝ) := by
      rw [← hcastL]
      exact (Rat.cast_le (K := ℝ)).mpr hQ
    rw [hcast] at hQr
    exact hQr
  have hsum_le_g : (∑ i : Fin 62, ((tOf i : ℚ) : ℝ)) ≤
      ∑ i : Fin 62, g (pOf i) := Finset.sum_le_sum (fun i hi => hterm_i i)
  let T : Finset Nat.Primes := Finset.univ.image pOf
  have hTsum : (∑ i : Fin 62, g (pOf i)) = ∑ p ∈ T, g p := by
    dsimp only [T]
    rw [Finset.sum_image]
    intro x hx y hy hxy
    exact hinj hxy
  have hTle : (∑ p ∈ T, g p) ≤ ∑' p : Nat.Primes, g p :=
    hg.sum_le_tsum T (fun p hp => hg_nonneg p)
  calc
    (1767 : ℝ) / 10000 ≤ ∑ i : Fin 62, ((tOf i : ℚ) : ℝ) := hsum_ge
    _ ≤ ∑ i : Fin 62, g (pOf i) := hsum_le_g
    _ = ∑ p ∈ T, g p := hTsum
    _ ≤ ∑' p : Nat.Primes, g p := hTle

/-- LEAF. P0075 page 14, final numerical bound for part 2. -/
theorem mangoldt_sum_bound
    (h_eq : (∑' n : ℕ, ArithmeticFunction.vonMangoldt (n + 1) ^ 2 / ((n : ℝ) + 1) ^ 2) =
      (∑' p : Nat.Primes, Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)))
    (h_le : (∑' p : Nat.Primes, Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) ≤
      (∑' p : Nat.Primes, Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - (p : ℝ))))
    (h_part3 : (∑' p : Nat.Primes, Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - (p : ℝ))) < 0.982) :
    (∑' n : ℕ, ArithmeticFunction.vonMangoldt (n + 1) ^ 2 / ((n : ℝ) + 1) ^ 2) < 0.8053 := by
  rw [h_eq]
  let f1 : Nat.Primes → ℝ := fun p => Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)
  let f2 : Nat.Primes → ℝ := fun p => Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - (p : ℝ))
  let g : Nat.Primes → ℝ := fun p => Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ 3 - (p : ℝ))
  have hf2 : Summable f2 := Summability272.part3_summable
  have hf1_nonneg : ∀ p : Nat.Primes, 0 ≤ f1 p := by
    intro p
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.property.two_le
    have hden : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
    exact div_nonneg (sq_nonneg _) hden.le
  have hf1 : Summable f1 := by
    refine hf2.of_nonneg_of_le (fun p => hf1_nonneg p) ?_
    intro p
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.property.two_le
    have hden : (0 : ℝ) < (p : ℝ) ^ 2 - (p : ℝ) := by nlinarith
    exact div_le_div_of_nonneg_left (sq_nonneg _) hden (by linarith)
  have hg_nonneg : ∀ p : Nat.Primes, 0 ≤ g p := by
    intro p
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.property.two_le
    have hden : (0 : ℝ) < (p : ℝ) ^ 3 - (p : ℝ) := by
      have hp : (0 : ℝ) < (p : ℝ) := by linarith
      nlinarith [mul_pos (show (0 : ℝ) < (p : ℝ) - 1 by linarith)
        (show (0 : ℝ) < (p : ℝ) ^ 2 + (p : ℝ) - 1 by nlinarith)]
    exact div_nonneg (sq_nonneg _) hden.le
  have hg : Summable g := by
    refine hf2.of_nonneg_of_le (fun p => hg_nonneg p) ?_
    intro p
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.property.two_le
    have hden2 : (0 : ℝ) < (p : ℝ) ^ 2 - (p : ℝ) := by nlinarith
    calc
      g p = Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ 3 - (p : ℝ)) := rfl
      _ ≤ Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - (p : ℝ)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden2 (by nlinarith)
  have hsplit : ∀ p : Nat.Primes, f2 p = f1 p + g p := by
    intro p
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.property.two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp1p : (0 : ℝ) < (p : ℝ) + 1 := by linarith
    have hd1 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have hd2 : (p : ℝ) ^ 2 - (p : ℝ) ≠ 0 := by nlinarith
    have hd3 : (p : ℝ) ^ 3 - (p : ℝ) ≠ 0 := by
      have h : (p : ℝ) ^ 3 - (p : ℝ) = (p : ℝ) * ((p : ℝ) - 1) * ((p : ℝ) + 1) := by ring
      rw [h]
      positivity
    dsimp only [f1, f2, g]
    field_simp
    ring
  have htsum : (∑' p : Nat.Primes, f2 p) =
      (∑' p : Nat.Primes, f1 p) + (∑' p : Nat.Primes, g p) := by
    have h := hf1.tsum_add hg
    rw [← h]
    exact tsum_congr (fun p => hsplit p)
  have hglb := prime_g_sum_ge_k7q2
  linarith


/-- Pointwise logarithmic majorant on `[0, 1/3]` from the alternating series of `log((1+t)/(1-t))`. -/
private theorem log_le_R_t_m4x9 (t : ℝ) (ht0 : 0 ≤ t) (ht3 : t ≤ 1 / 3) :
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9)
        + 2 * t ^ 11 / (11 * (1 - t ^ 2)) := by
  let f : ℝ → ℝ := fun s =>
    2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / 7 + s ^ 9 / 9)
      + 2 * s ^ 11 / (11 * (1 - s ^ 2)) - (Real.log (1 + s) - Real.log (1 - s))
  have hderiv : ∀ s : ℝ, 0 ≤ s → s < 1 →
      HasDerivAt f (4 * s ^ 12 / (11 * (1 - s ^ 2) ^ 2)) s := by
    intro s hs0 hs1
    have h1ps : (0 : ℝ) < 1 + s := by linarith
    have h1ms : (0 : ℝ) < 1 - s := by linarith
    have hsq : (0 : ℝ) < 1 - s ^ 2 := by nlinarith
    have hlin : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
    have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (s ^ 2) s := by
      have h := (hasDerivAt_pow 3 s).div_const 3
      convert h using 1
      ring
    have h5 : HasDerivAt (fun x : ℝ => x ^ 5 / 5) (s ^ 4) s := by
      have h := (hasDerivAt_pow 5 s).div_const 5
      convert h using 1
      ring
    have h7 : HasDerivAt (fun x : ℝ => x ^ 7 / 7) (s ^ 6) s := by
      have h := (hasDerivAt_pow 7 s).div_const 7
      convert h using 1
      ring
    have h9 : HasDerivAt (fun x : ℝ => x ^ 9 / 9) (s ^ 8) s := by
      have h := (hasDerivAt_pow 9 s).div_const 9
      convert h using 1
      ring
    have hpoly0 : HasDerivAt
        (fun x : ℝ => x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9)
        (1 + s ^ 2 + s ^ 4 + s ^ 6 + s ^ 8) s :=
      (((hlin.add h3).add h5).add h7).add h9
    have hpoly : HasDerivAt
        (fun x : ℝ => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9))
        (2 * (1 + s ^ 2 + s ^ 4 + s ^ 6 + s ^ 8)) s :=
      hpoly0.const_mul 2
    have hnum : HasDerivAt (fun x : ℝ => 2 * x ^ 11) (22 * s ^ 10) s := by
      have h := (hasDerivAt_pow 11 s).const_mul (2 : ℝ)
      convert h using 1
      ring
    have hden0 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * s)) s := by
      have h := (hasDerivAt_pow 2 s).const_sub 1
      convert h using 1
      ring
    have hden : HasDerivAt (fun x : ℝ => 11 * (1 - x ^ 2)) (11 * (-(2 * s))) s :=
      hden0.const_mul 11
    have hden_ne : 11 * (1 - s ^ 2) ≠ 0 := by positivity
    have htail : HasDerivAt (fun x : ℝ => 2 * x ^ 11 / (11 * (1 - x ^ 2)))
        ((22 * s ^ 10 * (11 * (1 - s ^ 2)) - (2 * s ^ 11) * (11 * (-(2 * s)))) /
          (11 * (1 - s ^ 2)) ^ 2) s :=
      hnum.div hden hden_ne
    have hlog1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + s)) s := by
      have hg : HasDerivAt (fun x : ℝ => 1 + x) 1 s := by
        simpa [add_comm] using (hasDerivAt_id s).const_add (1 : ℝ)
      have h := (Real.hasDerivAt_log (x := 1 + s) (ne_of_gt h1ps)).comp s hg
      simpa [Function.comp_def, one_div] using h
    have hlog2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 / (1 - s))) s := by
      have hg : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
        have h := (hasDerivAt_const (x := s) (c := (1 : ℝ))).sub (hasDerivAt_id s)
        have hfeq : ((fun _ : ℝ => (1 : ℝ)) - id) = (fun x : ℝ => 1 - x) := by
          funext x
          simp
        rw [hfeq] at h
        simpa using h
      have h := (Real.hasDerivAt_log (x := 1 - s) (ne_of_gt h1ms)).comp s hg
      have : (1 - s)⁻¹ * (-1) = -(1 / (1 - s)) := by
        rw [one_div]; ring
      rwa [this] at h
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x) - Real.log (1 - x))
        (1 / (1 + s) + 1 / (1 - s)) s := by
      have h := hlog1.sub hlog2
      convert h using 1
      ring
    have htot := (hpoly.add htail).sub hlog
    convert htot using 1
    field_simp [ne_of_gt h1ps, ne_of_gt h1ms, ne_of_gt hsq]
    ring
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) (1 / 3)) := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 / 3 := hs.2
    have h1ps : (0 : ℝ) < 1 + s := by linarith
    have h1ms : (0 : ℝ) < 1 - s := by linarith
    apply ContinuousAt.continuousWithinAt
    have hpolyc : ContinuousAt (fun x : ℝ =>
        2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9)) s := by fun_prop
    have htailc : ContinuousAt (fun x : ℝ => 2 * x ^ 11 / (11 * (1 - x ^ 2))) s := by
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      have : (0 : ℝ) < 1 - s ^ 2 := by nlinarith
      positivity
    have hlog1c : ContinuousAt (fun x : ℝ => Real.log (1 + x)) s :=
      (Real.continuousAt_log (ne_of_gt h1ps)).comp (by fun_prop)
    have hlog2c : ContinuousAt (fun x : ℝ => Real.log (1 - x)) s :=
      (Real.continuousAt_log (ne_of_gt h1ms)).comp (by fun_prop)
    exact (hpolyc.add htailc).sub (hlog1c.sub hlog2c)
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc (0 : ℝ) (1 / 3))) := by
    intro s hs
    have hs' : s ∈ Set.Ioo (0 : ℝ) (1 / 3) := by simpa [interior_Icc] using hs
    exact (hderiv s hs'.1.le (by linarith [hs'.2])).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ s ∈ interior (Set.Icc (0 : ℝ) (1 / 3)), 0 ≤ deriv f s := by
    intro s hs
    have hs' : s ∈ Set.Ioo (0 : ℝ) (1 / 3) := by simpa [interior_Icc] using hs
    have hs0 : 0 < s := hs'.1
    have hs1 : s < 1 / 3 := hs'.2
    rw [(hderiv s hs0.le (by linarith)).deriv]
    have hsq : (0 : ℝ) < 1 - s ^ 2 := by nlinarith
    have hpos : (0 : ℝ) < 11 * (1 - s ^ 2) ^ 2 := by positivity
    exact div_nonneg (by positivity) (le_of_lt hpos)
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) (1 / 3)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 3)) hcont hdiff hnonneg
  have hf0 : f 0 = 0 := by simp [f]
  have hle := hmono (by simp : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 3)) ⟨ht0, ht3⟩ ht0
  rw [hf0] at hle
  have hlogeq : Real.log ((1 + t) / (1 - t)) = Real.log (1 + t) - Real.log (1 - t) := by
    rw [Real.log_div (by linarith) (by linarith)]
  rw [hlogeq]
  dsimp only [f] at hle
  linarith


/-- Discrete telescoping majorant: `log n/(n²−n) ≤ G(n)-G(n+1)` with `G(s) = (log s+3)/s`. -/
private theorem log_div_den_le_Gdiff_m4x9 (n : ℕ) (hn : 2 ≤ n) :
    Real.log (n : ℝ) / ((n : ℝ) ^ 2 - (n : ℝ)) ≤
      (Real.log (n : ℝ) + 3) / (n : ℝ)
        - (Real.log ((n : ℝ) + 1) + 3) / ((n : ℝ) + 1) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn1p : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hlog1 : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hn0
  have hD : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) / (n : ℝ) := by positivity
    have h := Real.log_le_sub_one_of_pos hpos
    have heq : Real.log (((n : ℝ) + 1) / (n : ℝ)) =
        Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) :=
      Real.log_div (by positivity) (ne_of_gt hn0)
    rw [heq] at h
    have hcalc : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
      field_simp
      ring
    linarith
  have hDmul : (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hD (le_of_lt hn0)
    rwa [mul_one_div_cancel (ne_of_gt hn0)] at this
  set L : ℝ := Real.log (n : ℝ)
  set D : ℝ := Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)
  have hE : ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) - 1)) *
      ((L + 3) / (n : ℝ) - (L + D + 3) / ((n : ℝ) + 1)
        - L / ((n : ℝ) ^ 2 - (n : ℝ)))
      = 3 * ((n : ℝ) - 1) - 2 * L - (n : ℝ) * ((n : ℝ) - 1) * D := by
    field_simp [ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hn1p]
    ring
  have hE_nonneg : 0 ≤ ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) - 1)) *
      ((L + 3) / (n : ℝ) - (L + D + 3) / ((n : ℝ) + 1)
        - L / ((n : ℝ) ^ 2 - (n : ℝ))) := by
    rw [hE]
    have hDmul' : (n : ℝ) * D ≤ 1 := by simpa [D] using hDmul
    have hprod : (n : ℝ) * ((n : ℝ) - 1) * D ≤ (n : ℝ) - 1 := by
      nlinarith [mul_le_mul_of_nonneg_right hDmul' (le_of_lt hn1)]
    nlinarith [hlog1]
  have hMpos : 0 < (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) - 1) := by positivity
  have hgoal : 0 ≤ (L + 3) / (n : ℝ) - (L + D + 3) / ((n : ℝ) + 1)
        - L / ((n : ℝ) ^ 2 - (n : ℝ)) := by
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_pos_of_neg hMpos hneg
    linarith
  have hDs : L + D = Real.log ((n : ℝ) + 1) := by
    simp [L, D]
  have hgoal' : 0 ≤ (Real.log (n : ℝ) + 3) / (n : ℝ)
      - (Real.log ((n : ℝ) + 1) + 3) / ((n : ℝ) + 1)
      - Real.log (n : ℝ) / ((n : ℝ) ^ 2 - (n : ℝ)) := by
    simpa [L, D, hDs] using hgoal
  linarith

/-- Tail telescope over the integers. -/
private theorem sum_log_den_le_G_m4x9 (M N : ℕ) (hM : 2 ≤ M) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ico M (N + 1), Real.log (n : ℝ) / ((n : ℝ) ^ 2 - (n : ℝ))
      ≤ (Real.log (M : ℝ) + 3) / (M : ℝ) := by
  have hterm : ∀ n ∈ Finset.Ico M (N + 1),
      Real.log (n : ℝ) / ((n : ℝ) ^ 2 - (n : ℝ))
        ≤ (Real.log (n : ℝ) + 3) / (n : ℝ)
          - (Real.log ((n : ℝ) + 1) + 3) / ((n : ℝ) + 1) := by
    intro n hn
    have hnM : M ≤ n := (Finset.mem_Ico.mp hn).1
    exact log_div_den_le_Gdiff_m4x9 n (le_trans hM hnM)
  have htel : ∀ k : ℕ,
      ∑ n ∈ Finset.Ico M (M + k + 1),
        ((Real.log (n : ℝ) + 3) / (n : ℝ)
          - (Real.log ((n : ℝ) + 1) + 3) / ((n : ℝ) + 1))
        = (Real.log (M : ℝ) + 3) / (M : ℝ)
          - (Real.log ((M + k + 1 : ℕ) : ℝ) + 3) / ((M + k + 1 : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [show M + (k + 1) + 1 = (M + k + 1) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega), ih]
        push_cast
        ring
  have hstep := Finset.sum_le_sum hterm
  have hidx : M + (N - M) + 1 = N + 1 := by omega
  have hsum := htel (N - M)
  rw [hidx] at hsum
  rw [hsum] at hstep
  have hGnonneg : 0 ≤ (Real.log ((N + 1 : ℕ) : ℝ) + 3) / ((N + 1 : ℕ) : ℝ) := by
    have hN1 : (2 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ N + 1 by omega)
    have : (0 : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) := Real.log_nonneg (by linarith)
    positivity
  linarith

/-- Discrete Abel summation on `[a, N]`. -/
private theorem abel_Ico_m4x9 (h θ : ℕ → ℝ) (a N : ℕ) (ha : 1 ≤ a) (haN : a ≤ N) :
    ∑ n ∈ Finset.Ico a (N + 1), h n * (θ n - θ (n - 1))
      = h N * θ N - h a * θ (a - 1)
        + ∑ n ∈ Finset.Ico a N, θ n * (h n - h (n + 1)) := by
  induction N, haN using Nat.le_induction with
  | base =>
      have hsum : Finset.Ico a (a + 1) = {a} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hsum, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty]
      ring
  | succ N hN ih =>
      have hstep : Finset.Ico a (N + 1 + 1) = insert (N + 1) (Finset.Ico a (N + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : N + 1 ∉ Finset.Ico a (N + 1) := by simp
      rw [hstep, Finset.sum_insert hnot, ih]
      have hstep2 : Finset.Ico a (N + 1) = insert N (Finset.Ico a N) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot2 : N ∉ Finset.Ico a N := by simp
      rw [hstep2, Finset.sum_insert hnot2]
      simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
      ring

/-- `theta_succ` with tag. -/
private theorem theta_succ_m4x9 (n : ℕ) :
    Chebyshev.theta (((n + 1 : ℕ) : ℝ)) = Chebyshev.theta (n : ℝ) +
      (if (n + 1).Prime then Real.log (((n + 1 : ℕ) : ℝ)) else 0) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
    Nat.primesLE_succ]
  split_ifs with hp
  · rw [Finset.sum_insert]
    · ring
    · exact Nat.notMem_primesLE n
  · simp

/-- Difference of Chebyshev's theta at consecutive integers. -/
private theorem theta_diff_m4x9 (n : ℕ) (hn : 1 ≤ n) :
    Chebyshev.theta ((n : ℕ) : ℝ) - Chebyshev.theta (((n - 1 : ℕ) : ℝ))
      = if n.Prime then Real.log (n : ℝ) else 0 := by
  have h := theta_succ_m4x9 (n - 1)
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1] at h
  linarith

/-- `h n = log n/(n²−n)` is nonincreasing for `n ≥ 2`. -/
private theorem h_anti_m4x9 (n : ℕ) (hn : 2 ≤ n) :
    Real.log ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2 - ((n + 1 : ℕ) : ℝ))
      ≤ Real.log (n : ℝ) / ((n : ℝ) ^ 2 - (n : ℝ)) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hD : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) / (n : ℝ) := by positivity
    have h := Real.log_le_sub_one_of_pos hpos
    have heq : Real.log (((n : ℝ) + 1) / (n : ℝ)) =
        Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) :=
      Real.log_div (by positivity) (ne_of_gt hn0)
    rw [heq] at h
    have hcalc : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
      field_simp
      ring
    linarith
  have hlog2 : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le
  have hL : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hnR
  have hnD : (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hD (le_of_lt hn0)
    rwa [mul_one_div_cancel (ne_of_gt hn0)] at this
  have hkey : ((n : ℝ) - 1) * Real.log ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) * Real.log (n : ℝ) := by
    set D : ℝ := Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)
    have hprod : ((n : ℝ) - 1) * D ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_right hnD (le_of_lt hnm1)]
    have hlognext : Real.log ((n : ℝ) + 1) = Real.log (n : ℝ) + D := by simp [D]
    rw [hlognext]
    nlinarith [hlog2, hL]
  have hdenL : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 - ((n + 1 : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hdenR : (0 : ℝ) < (n : ℝ) ^ 2 - (n : ℝ) := by nlinarith
  rw [div_le_div_iff₀ hdenL hdenR]
  push_cast
  have hmul := mul_le_mul_of_nonneg_left hkey (le_of_lt hn0)
  nlinarith [hmul]


/-- Uniform rational upper bound for the tail of the alternating series on `[0,1/3]`. -/
private theorem tail_const_le_m4x9 (t : ℝ) (ht0 : 0 ≤ t) (ht3 : t ≤ 1 / 3) :
    2 * t ^ 11 / (11 * (1 - t ^ 2)) ≤ 2 / 1732104 := by
  have ht11 : t ^ 11 ≤ (1 / 3 : ℝ) ^ 11 := pow_le_pow_left₀ ht0 ht3 11
  have hden : (8 : ℝ) / 9 ≤ 1 - t ^ 2 := by nlinarith
  have hpos1 : (0 : ℝ) < 11 * (1 - t ^ 2) := by nlinarith
  have hpos2 : (0 : ℝ) < 11 * ((8 : ℝ) / 9) := by norm_num
  have hnum : 2 * t ^ 11 ≤ 2 * (1 / 3 : ℝ) ^ 11 := by gcongr
  calc 2 * t ^ 11 / (11 * (1 - t ^ 2))
      ≤ 2 * (1 / 3 : ℝ) ^ 11 / (11 * ((8 : ℝ) / 9)) := by
        rw [div_le_div_iff₀ hpos1 hpos2]
        nlinarith [ht11, hden]
    _ = 2 / 1732104 := by norm_num

/-- Logarithmic majorant with a constant tail term. -/
private theorem log_le_R_const_m4x9 (t : ℝ) (ht0 : 0 ≤ t) (ht3 : t ≤ 1 / 3) :
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9) + 2 / 1732104 := by
  have h := log_le_R_t_m4x9 t ht0 ht3
  have ht := tail_const_le_m4x9 t ht0 ht3
  linarith

/-- Real algebra: the constant-tail rational bound. -/
private theorem R_num_den_identity_m4x9 (n p k : ℝ) (hn : 0 < n) (hp : 0 < p) :
    (let a := n - p
     let b := n + p
     let P1 := 2 * (315 * a * b ^ 8 + 105 * a ^ 3 * b ^ 6 + 63 * a ^ 5 * b ^ 4
       + 45 * a ^ 7 * b ^ 2 + 35 * a ^ 9)
     let Den := 10000000 * 315 * 1732104 * b ^ 9
     let Num := k * 6931472 * (315 * 1732104 * b ^ 9)
       + (P1 * 1732104 + 2 * 315 * b ^ 9) * 10000000
     Num / Den) =
      k * (6931472 / 10000000)
        + 2 * ((n - p) / (n + p) + (n - p) ^ 3 / (3 * (n + p) ^ 3)
          + (n - p) ^ 5 / (5 * (n + p) ^ 5)
          + (n - p) ^ 7 / (7 * (n + p) ^ 7)
          + (n - p) ^ 9 / (9 * (n + p) ^ 9))
        + 2 / 1732104 := by
  dsimp only
  have hb : 0 < n + p := by positivity
  field_simp [ne_of_gt hn, ne_of_gt hp, ne_of_gt hb]
  ring

/-- The logarithmic majorant in real form (constant-tail version). -/
private theorem log_le_num_den_real_m4x9 (n p k : ℝ) (hn : 0 < n) (hp : 0 < p)
    (hpn : p ≤ n) (hnp : n < 2 * p)
    (hlogp : Real.log p ≤ k * (6931472 / 10000000)) :
    Real.log n ≤
      (let a := n - p
       let b := n + p
       let P1 := 2 * (315 * a * b ^ 8 + 105 * a ^ 3 * b ^ 6 + 63 * a ^ 5 * b ^ 4
         + 45 * a ^ 7 * b ^ 2 + 35 * a ^ 9)
       let Den := 10000000 * 315 * 1732104 * b ^ 9
       let Num := k * 6931472 * (315 * 1732104 * b ^ 9)
         + (P1 * 1732104 + 2 * 315 * b ^ 9) * 10000000
       Num / Den) := by
  have hb : 0 < n + p := by positivity
  let t : ℝ := (n - p) / (n + p)
  have ht0 : 0 ≤ t := by
    have hnp0 : 0 ≤ n - p := by linarith
    exact div_nonneg hnp0 hb.le
  have ht3 : t ≤ 1 / 3 := by
    dsimp only [t]
    rw [div_le_iff₀ hb]
    nlinarith
  have hratio : (1 + t) / (1 - t) = n / p := by
    dsimp only [t]
    have hbne : n + p ≠ 0 := ne_of_gt hb
    have hpne : p ≠ 0 := ne_of_gt hp
    field_simp [hbne, hpne]
    ring
  have hlogx := log_le_R_const_m4x9 t ht0 ht3
  rw [hratio] at hlogx
  dsimp only [t] at hlogx
  have hshape : (2 * ((n - p) / (n + p) + ((n - p) / (n + p)) ^ 3 / 3
        + ((n - p) / (n + p)) ^ 5 / 5 + ((n - p) / (n + p)) ^ 7 / 7
        + ((n - p) / (n + p)) ^ 9 / 9) + 2 / 1732104)
    = 2 * ((n - p) / (n + p) + (n - p) ^ 3 / (3 * (n + p) ^ 3)
        + (n - p) ^ 5 / (5 * (n + p) ^ 5)
        + (n - p) ^ 7 / (7 * (n + p) ^ 7)
        + (n - p) ^ 9 / (9 * (n + p) ^ 9)) + 2 / 1732104 := by
    simp only [div_pow]
    field_simp [ne_of_gt hb]
  rw [hshape] at hlogx
  have hlogmul : Real.log n = Real.log p + Real.log (n / p) := by
    rw [← Real.log_mul (ne_of_gt hp) (div_ne_zero (ne_of_gt hn) (ne_of_gt hp))]
    congr 1
    field_simp [ne_of_gt hp]
  have hident := R_num_den_identity_m4x9 n p k hn hp
  calc Real.log n = Real.log p + Real.log (n / p) := hlogmul
    _ ≤ k * (6931472 / 10000000) +
        (2 * ((n - p) / (n + p) + (n - p) ^ 3 / (3 * (n + p) ^ 3)
          + (n - p) ^ 5 / (5 * (n + p) ^ 5)
          + (n - p) ^ 7 / (7 * (n + p) ^ 7)
          + (n - p) ^ 9 / (9 * (n + p) ^ 9))
        + 2 / 1732104) := by linarith [hlogp, hlogx]
    _ = (let a := n - p
         let b := n + p
         let P1 := 2 * (315 * a * b ^ 8 + 105 * a ^ 3 * b ^ 6 + 63 * a ^ 5 * b ^ 4
           + 45 * a ^ 7 * b ^ 2 + 35 * a ^ 9)
         let Den := 10000000 * 315 * 1732104 * b ^ 9
         let Num := k * 6931472 * (315 * 1732104 * b ^ 9)
           + (P1 * 1732104 + 2 * 315 * b ^ 9) * 10000000
         Num / Den) := by linarith [hident.symm]

/-- Natural-cast version of the constant-tail algebraic identity. -/
private theorem R_num_den_nat_eq_m4x9 (n pow2 k : ℕ) (hn : 2 ≤ n)
    (hle : pow2 ≤ n) (hpow : 0 < pow2) :
    (let a : ℕ := n - pow2
     let b : ℕ := n + pow2
     let a2 := a * a
     let a4 := a2 * a2
     let a8 := a4 * a4
     let a3 := a2 * a
     let a5 := a4 * a
     let a6 := a4 * a2
     let a7 := a6 * a
     let a9 := a8 * a
     let b2 := b * b
     let b4 := b2 * b2
     let b6 := b4 * b2
     let b8 := b4 * b4
     let b9 := b8 * b
     let P1 := 2 * (315 * a * b8 + 105 * a3 * b6 + 63 * a5 * b4 + 45 * a7 * b2 + 35 * a9)
     let Den := 10000000 * 315 * 1732104 * b9
     let Num := k * 6931472 * (315 * 1732104 * b9)
       + (P1 * 1732104 + 2 * 315 * b9) * 10000000
     ((Num : ℕ) : ℝ) / ((Den : ℕ) : ℝ)) =
      (k : ℝ) * (6931472 / 10000000)
        + 2 * (((n : ℝ) - (pow2 : ℝ)) / ((n : ℝ) + (pow2 : ℝ))
          + ((n : ℝ) - (pow2 : ℝ)) ^ 3 / (3 * ((n : ℝ) + (pow2 : ℝ)) ^ 3)
          + ((n : ℝ) - (pow2 : ℝ)) ^ 5 / (5 * ((n : ℝ) + (pow2 : ℝ)) ^ 5)
          + ((n : ℝ) - (pow2 : ℝ)) ^ 7 / (7 * ((n : ℝ) + (pow2 : ℝ)) ^ 7)
          + ((n : ℝ) - (pow2 : ℝ)) ^ 9 / (9 * ((n : ℝ) + (pow2 : ℝ)) ^ 9))
        + 2 / 1732104 := by
  dsimp only
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpR : (0 : ℝ) < (pow2 : ℝ) := by exact_mod_cast hpow
  have hbR : (0 : ℝ) < ((n + pow2 : ℕ) : ℝ) := by push_cast; positivity
  have hcast : ((n - pow2 : ℕ) : ℝ) = (n : ℝ) - (pow2 : ℝ) :=
    Nat.cast_sub hle
  push_cast
  rw [hcast]
  field_simp [ne_of_gt hnR, ne_of_gt hpR, ne_of_gt hbR]
  ring

/-- The checker's rational bound dominates `log n` for a correctly tracked dyadic block. -/
private theorem log_le_num_den_nat_m4x9 (n pow2 k : ℕ) (hn : 2 ≤ n)
    (hp2 : pow2 = 2 ^ k) (hle : pow2 ≤ n) (hlt : n < 2 * pow2) :
    Real.log (n : ℝ) ≤
      (let a : ℕ := n - pow2
       let b : ℕ := n + pow2
       let a2 := a * a
       let a4 := a2 * a2
       let a8 := a4 * a4
       let a3 := a2 * a
       let a5 := a4 * a
       let a6 := a4 * a2
       let a7 := a6 * a
       let a9 := a8 * a
       let b2 := b * b
       let b4 := b2 * b2
       let b6 := b4 * b2
       let b8 := b4 * b4
       let b9 := b8 * b
       let P1 := 2 * (315 * a * b8 + 105 * a3 * b6 + 63 * a5 * b4 + 45 * a7 * b2 + 35 * a9)
       let Den := 10000000 * 315 * 1732104 * b9
       let Num := k * 6931472 * (315 * 1732104 * b9)
         + (P1 * 1732104 + 2 * 315 * b9) * 10000000
       ((Num : ℕ) : ℝ) / ((Den : ℕ) : ℝ)) := by
  have hpow : 0 < pow2 := by rw [hp2]; positivity
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpR : (0 : ℝ) < (pow2 : ℝ) := by exact_mod_cast hpow
  have hpn : (pow2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
  have hnp : (n : ℝ) < 2 * (pow2 : ℝ) := by
    have := hlt
    exact_mod_cast this
  have hlogp : Real.log (pow2 : ℝ) ≤ (k : ℝ) * (6931472 / 10000000) := by
    rw [hp2]
    have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; ring
    rw [hcast, Real.log_pow]
    have h2 : Real.log 2 ≤ 6931472 / 10000000 := by
      have h := Real.log_two_lt_d9
      norm_num at h ⊢
      linarith
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)
  have hreal := log_le_num_den_real_m4x9 (n : ℝ) (pow2 : ℝ) (k : ℝ) hnR hpR hpn hnp hlogp
  have heq := R_num_den_nat_eq_m4x9 n pow2 k hn hle hpow
  have hident := R_num_den_identity_m4x9 (n : ℝ) (pow2 : ℝ) (k : ℝ) hnR hpR
  have heq' := heq.trans hident.symm
  rw [heq']
  exact hreal

/-- A floor-plus-one Nat division is an upper bound for the corresponding real quotient. -/
private theorem div_bound_of_nat_m4x9 (a b M T : ℕ) (hb : 0 < b) (hM : 0 < M)
    (hT : T = (M * a) / b + 1) :
    (a : ℝ) / (b : ℝ) ≤ (T : ℝ) / (M : ℝ) := by
  have hkey : M * a < T * b := by
    rw [hT, Nat.add_mul, one_mul]
    exact Nat.lt_div_mul_add (a := M * a) hb
  have hkeyR : (M : ℝ) * (a : ℝ) < (T : ℝ) * (b : ℝ) := by exact_mod_cast hkey
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rw [div_le_div_iff₀ hbR hMR]
  nlinarith [hkeyR]


/-- Natural-cast compact rational identity (used by the kernel certificate). -/
private theorem compact_R_num_den_nat_eq_m4x9 (n pow2 k : ℕ) (hn : 2 ≤ n)
    (hle : pow2 ≤ n) (hpow : 0 < pow2) :
    (let a : ℕ := n - pow2
     let b : ℕ := n + pow2
     let u := a * a
     let v := b * b
     let v2 := v * v
     let v3 := v2 * v
     let v4 := v2 * v2
     let P := 315 * v4 + u * (105 * v3 + u * (63 * v2 + u * (45 * v + 35 * u)))
     let b9 := b * v4
     let Den := 5456127600000000 * b9
     let Num := b9 * (k * 3781899568782720 + 6300000000) + a * P * 34642080000000
     ((Num : ℕ) : ℝ) / ((Den : ℕ) : ℝ)) =
      (k : ℝ) * (6931472 / 10000000)
        + 2 * (((n : ℝ) - (pow2 : ℝ)) / ((n : ℝ) + (pow2 : ℝ))
          + ((n : ℝ) - (pow2 : ℝ)) ^ 3 / (3 * ((n : ℝ) + (pow2 : ℝ)) ^ 3)
          + ((n : ℝ) - (pow2 : ℝ)) ^ 5 / (5 * ((n : ℝ) + (pow2 : ℝ)) ^ 5)
          + ((n : ℝ) - (pow2 : ℝ)) ^ 7 / (7 * ((n : ℝ) + (pow2 : ℝ)) ^ 7)
          + ((n : ℝ) - (pow2 : ℝ)) ^ 9 / (9 * ((n : ℝ) + (pow2 : ℝ)) ^ 9))
        + 2 / 1732104 := by
  dsimp only
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpR : (0 : ℝ) < (pow2 : ℝ) := by exact_mod_cast hpow
  have hbR : (0 : ℝ) < ((n + pow2 : ℕ) : ℝ) := by push_cast; positivity
  have hcast : ((n - pow2 : ℕ) : ℝ) = (n : ℝ) - (pow2 : ℝ) :=
    Nat.cast_sub hle
  push_cast
  rw [hcast]
  field_simp [ne_of_gt hnR, ne_of_gt hpR, ne_of_gt hbR] <;> ring


/-- Linear logarithmic majorant on `[0,1/3]`: `log((1+t)/(1-t)) ≤ 2t + 1/36`. -/
private theorem log_le_linear_t_m4x9 (t : ℝ) (ht0 : 0 ≤ t) (ht3 : t ≤ 1 / 3) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * t + 1 / 36 := by
  have hlogeq : Real.log ((1 + t) / (1 - t)) = Real.log (1 + t) - Real.log (1 - t) := by
    rw [Real.log_div (by linarith) (by linarith)]
  let f : ℝ → ℝ := fun s =>
    Real.log (1 + s) - Real.log (1 - s) - (2 * s + (3 / 4) * s ^ 3)
  have hderiv : ∀ s : ℝ, 0 ≤ s → s < 1 →
      HasDerivAt f (s ^ 2 * (9 * s ^ 2 - 1) / (4 * (1 - s ^ 2))) s := by
    intro s hs0 hs1
    have h1ps : (0 : ℝ) < 1 + s := by linarith
    have h1ms : (0 : ℝ) < 1 - s := by linarith
    have hsq : (0 : ℝ) < 1 - s ^ 2 := by nlinarith
    have hlog1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + s)) s := by
      have hg : HasDerivAt (fun x : ℝ => 1 + x) 1 s := by
        simpa [add_comm] using (hasDerivAt_id s).const_add (1 : ℝ)
      have h := (Real.hasDerivAt_log (x := 1 + s) (ne_of_gt h1ps)).comp s hg
      simpa [Function.comp_def, one_div] using h
    have hlog2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 / (1 - s))) s := by
      have hg : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
        have h := (hasDerivAt_const (x := s) (c := (1 : ℝ))).sub (hasDerivAt_id s)
        have hfeq : ((fun _ : ℝ => (1 : ℝ)) - id) = (fun x : ℝ => 1 - x) := by
          funext x
          simp
        rw [hfeq] at h
        simpa using h
      have h := (Real.hasDerivAt_log (x := 1 - s) (ne_of_gt h1ms)).comp s hg
      have : (1 - s)⁻¹ * (-1) = -(1 / (1 - s)) := by
        rw [one_div]; ring
      rwa [this] at h
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x) - Real.log (1 - x))
        (1 / (1 + s) + 1 / (1 - s)) s := by
      have h := hlog1.sub hlog2
      convert h using 1
      ring
    have hpoly : HasDerivAt (fun x : ℝ => 2 * x + (3 / 4) * x ^ 3)
        (2 + (9 / 4) * s ^ 2) s := by
      have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * s ^ 2) s := by
        simpa using hasDerivAt_pow 3 s
      have h := ((hasDerivAt_id s).const_mul 2).add (h3.const_mul (3 / 4))
      convert h using 1
      · funext x
        simp [id]
      · ring
    have htot := hlog.sub hpoly
    convert htot using 1
    field_simp [ne_of_gt h1ps, ne_of_gt h1ms, ne_of_gt hsq] <;> ring
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) (1 / 3)) := by
    intro s hs
    apply ContinuousAt.continuousWithinAt
    have h1ps : (0 : ℝ) < 1 + s := by linarith [hs.1]
    have h1ms : (0 : ℝ) < 1 - s := by linarith [hs.2]
    have hlog1c : ContinuousAt (fun x : ℝ => Real.log (1 + x)) s :=
      (Real.continuousAt_log (ne_of_gt h1ps)).comp (by fun_prop)
    have hlog2c : ContinuousAt (fun x : ℝ => Real.log (1 - x)) s :=
      (Real.continuousAt_log (ne_of_gt h1ms)).comp (by fun_prop)
    exact (hlog1c.sub hlog2c).sub (by fun_prop)
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc (0 : ℝ) (1 / 3))) := by
    intro s hs
    have hs' : s ∈ Set.Ioo (0 : ℝ) (1 / 3) := by simpa [interior_Icc] using hs
    exact (hderiv s hs'.1.le (by linarith [hs'.2])).differentiableAt.differentiableWithinAt
  have hnonpos : ∀ s ∈ interior (Set.Icc (0 : ℝ) (1 / 3)), deriv f s ≤ 0 := by
    intro s hs
    have hs' : s ∈ Set.Ioo (0 : ℝ) (1 / 3) := by simpa [interior_Icc] using hs
    rw [(hderiv s hs'.1.le (by linarith [hs'.2])).deriv]
    have hs2le : s ^ 2 ≤ 1 / 9 := by
      have := pow_le_pow_left₀ (le_of_lt hs'.1) (le_of_lt hs'.2) 2
      norm_num at this ⊢
      exact this
    have hsq : (0 : ℝ) < 1 - s ^ 2 := by linarith
    have hnum : s ^ 2 * (9 * s ^ 2 - 1) ≤ 0 := by
      have h9 : 9 * s ^ 2 ≤ 1 := by linarith
      have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
      exact mul_nonpos_of_nonneg_of_nonpos hs2 (by linarith)
    exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  have hanti : AntitoneOn f (Set.Icc (0 : ℝ) (1 / 3)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) (1 / 3)) hcont hdiff hnonpos
  have hf0 : f 0 = 0 := by simp [f]
  have hle := hanti (by simp : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 3)) ⟨ht0, ht3⟩ ht0
  rw [hf0] at hle
  have ht3pow : t ^ 3 ≤ 1 / 27 := by
    have := pow_le_pow_left₀ ht0 ht3 3
    norm_num at this ⊢
    exact this
  have h34 : (3 / 4 : ℝ) * t ^ 3 ≤ 1 / 36 := by linarith
  rw [hlogeq]
  dsimp only [f] at hle
  linarith

/-- Crude linear rational bound on `log n`. -/
private theorem log_le_crude_real_m4x9 (n pow2 k : ℝ) (hn : 0 < n) (hp : 0 < pow2)
    (hpn : pow2 ≤ n) (hnp : n < 2 * pow2)
    (hlogp : Real.log pow2 ≤ k * (6931472 / 10000000)) :
    Real.log n ≤
      (let a := n - pow2
       let b := n + pow2
       let Num := k * 31191624 * b + 90000000 * a + 1250000 * b
       let Den := 45 * b
       Num / Den) / 1000000 := by
  have hb : 0 < n + pow2 := by positivity
  let t : ℝ := (n - pow2) / (n + pow2)
  have ht0 : 0 ≤ t := by
    have hnp0 : 0 ≤ n - pow2 := by linarith
    exact div_nonneg hnp0 hb.le
  have ht3 : t ≤ 1 / 3 := by
    dsimp only [t]
    rw [div_le_iff₀ hb]
    nlinarith
  have hratio : (1 + t) / (1 - t) = n / pow2 := by
    dsimp only [t]
    have hbne : n + pow2 ≠ 0 := ne_of_gt hb
    have hpne : pow2 ≠ 0 := ne_of_gt hp
    field_simp [hbne, hpne] <;> ring
  have hlogx := log_le_linear_t_m4x9 t ht0 ht3
  rw [hratio] at hlogx
  dsimp only [t] at hlogx
  have hlogmul : Real.log n = Real.log pow2 + Real.log (n / pow2) := by
    rw [← Real.log_mul (ne_of_gt hp) (div_ne_zero (ne_of_gt hn) (ne_of_gt hp))]
    congr 1
    field_simp [ne_of_gt hp] <;> ring
  calc Real.log n = Real.log pow2 + Real.log (n / pow2) := hlogmul
    _ ≤ k * (6931472 / 10000000) + (2 * ((n - pow2) / (n + pow2)) + 1 / 36) := by
        linarith [hlogp, hlogx]
    _ = (let a := n - pow2
         let b := n + pow2
         let Num := k * 31191624 * b + 90000000 * a + 1250000 * b
         let Den := 45 * b
         Num / Den) / 1000000 := by
        dsimp only
        field_simp [ne_of_gt hb] <;> ring

private theorem log_le_crude_num_den_m4x9 (n pow2 k : ℕ) (hn : 2 ≤ n)
    (hp2 : pow2 = 2 ^ k) (hle : pow2 ≤ n) (hlt : n < 2 * pow2) :
    Real.log (n : ℝ) ≤
      (let a : ℕ := n - pow2
       let b : ℕ := n + pow2
       let Num := k * 31191624 * b + 90000000 * a + 1250000 * b
       let Den := 45 * b
       ((Num : ℕ) : ℝ) / ((Den : ℕ) : ℝ)) / 1000000 := by
  have hpow : 0 < pow2 := by rw [hp2]; positivity
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpR : (0 : ℝ) < (pow2 : ℝ) := by exact_mod_cast hpow
  have hpn : (pow2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
  have hnp : (n : ℝ) < 2 * (pow2 : ℝ) := by
    have := hlt
    exact_mod_cast this
  have hlogp : Real.log (pow2 : ℝ) ≤ (k : ℝ) * (6931472 / 10000000) := by
    rw [hp2]
    have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; ring
    rw [hcast, Real.log_pow]
    have h2 : Real.log 2 ≤ 6931472 / 10000000 := by
      have h := Real.log_two_lt_d9
      norm_num at h ⊢
      linarith
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)
  have hreal := log_le_crude_real_m4x9 (n : ℝ) (pow2 : ℝ) (k : ℝ) hnR hpR hpn hnp hlogp
  have hcast : ((n - pow2 : ℕ) : ℝ) = (n : ℝ) - (pow2 : ℝ) := Nat.cast_sub hle
  dsimp only
  push_cast
  rw [hcast]
  exact hreal

/-- Each term's checker value (floor plus one, scale `10^12`) dominates the real term. -/
private theorem log_sq_div_le_term_m4x9 (n pow2 k d : ℕ) (hn : 2 ≤ n)
    (hp2 : pow2 = 2 ^ k) (hle : pow2 ≤ n) (hlt : n < 2 * pow2) (hd : 0 < d) :
    Real.log (n : ℝ) ^ 2 / (d : ℝ) ≤
      (let a : ℕ := n - pow2
       let b : ℕ := n + pow2
       let u := a * a
       let v := b * b
       let v2 := v * v
       let v3 := v2 * v
       let v4 := v2 * v2
       let P := 315 * v4 + u * (105 * v3 + u * (63 * v2 + u * (45 * v + 35 * u)))
       let b9 := b * v4
       let Den := 5456127600000000 * b9
       let Num := b9 * (k * 3781899568782720 + 6300000000) + a * P * 34642080000000
       let U := (1000000 * Num) / Den + 1
       ((((U * U) / d + 1 : ℕ)) : ℝ) / 1000000000000) := by
  dsimp only
  have hpow : 0 < pow2 := by rw [hp2]; positivity
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpR : (0 : ℝ) < (pow2 : ℝ) := by exact_mod_cast hpow
  have hlogOld := log_le_num_den_nat_m4x9 n pow2 k hn hp2 hle hlt
  have hold := R_num_den_nat_eq_m4x9 n pow2 k hn hle hpow
  have hnew := compact_R_num_den_nat_eq_m4x9 n pow2 k hn hle hpow
  have hlogNew := hlogOld.trans_eq (hold.trans hnew.symm)
  dsimp only at hlogNew
  set a : ℕ := n - pow2 with haDef
  set b : ℕ := n + pow2 with hbDef
  set u : ℕ := a * a with huDef
  set v : ℕ := b * b with hvDef
  set v2 : ℕ := v * v with hv2Def
  set v3 : ℕ := v2 * v with hv3Def
  set v4 : ℕ := v2 * v2 with hv4Def
  set P : ℕ := 315 * v4 + u * (105 * v3 + u * (63 * v2 + u * (45 * v + 35 * u))) with hPDef
  set b9 : ℕ := b * v4 with hb9Def
  set Den : ℕ := 5456127600000000 * b9 with hDenDef
  set Num : ℕ := b9 * (k * 3781899568782720 + 6300000000) + a * P * 34642080000000 with hNumDef
  set U : ℕ := (1000000 * Num) / Den + 1 with hUDef
  set T : ℕ := (U * U) / d + 1 with hTDef
  have hDenPos : 0 < Den := by
    rw [hDenDef]
    positivity
  have hDenR : (0 : ℝ) < (Den : ℝ) := by exact_mod_cast hDenPos
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hUDiv : ((Num : ℕ) : ℝ) / ((Den : ℕ) : ℝ) ≤ ((U : ℕ) : ℝ) / 1000000 :=
    div_bound_of_nat_m4x9 Num Den 1000000 U hDenPos (by norm_num) hUDef
  have hlogU : Real.log (n : ℝ) ≤ ((U : ℕ) : ℝ) / 1000000 := hlogNew.trans hUDiv
  have hsq := pow_le_pow_left₀ hlog0 hlogU 2
  have hsq1 : Real.log (n : ℝ) ^ 2 / (d : ℝ)
      ≤ (((U : ℕ) : ℝ) ^ 2 / (1000000000000 * (d : ℝ))) := by
    have h1 : Real.log (n : ℝ) ^ 2 / (d : ℝ)
        ≤ (((U : ℕ) : ℝ) / 1000000) ^ 2 / (d : ℝ) :=
      div_le_div_of_nonneg_right hsq hdR.le
    have hmill : ((1000000 : ℝ) ^ 2) = 1000000000000 := by norm_num
    refine h1.trans_eq ?_
    calc (((U : ℕ) : ℝ) / 1000000) ^ 2 / (d : ℝ)
        = (((U : ℕ) : ℝ) ^ 2 / (1000000 : ℝ) ^ 2) / (d : ℝ) := by rw [div_pow]
      _ = (((U : ℕ) : ℝ) ^ 2) / ((1000000 : ℝ) ^ 2 * (d : ℝ)) := by rw [div_div]
      _ = (((U : ℕ) : ℝ) ^ 2) / (1000000000000 * (d : ℝ)) := by rw [hmill]
  have hdivU : (((U : ℕ) : ℝ) ^ 2) / (d : ℝ) ≤ (T : ℝ) := by
    have h := div_bound_of_nat_m4x9 (U * U) d 1 T hd (by norm_num) (by simpa using hTDef)
    have hcast : ((U * U : ℕ) : ℝ) = ((U : ℕ) : ℝ) ^ 2 := by push_cast; ring
    simpa [hcast] using h
  have hU0 : (0 : ℝ) ≤ ((U : ℕ) : ℝ) ^ 2 := by positivity
  have hsq2 : Real.log (n : ℝ) ^ 2 / (d : ℝ)
      ≤ (((U : ℕ) : ℝ) ^ 2 / (d : ℝ)) / 1000000000000 := by
    refine hsq1.trans_eq ?_
    rw [div_div, mul_comm]
  refine hsq2.trans ?_
  exact div_le_div_of_nonneg_right hdivU (by norm_num)

private theorem log_sq_div_le_term_low_m4x9 (n pow2 k d : ℕ) (hn : 2 ≤ n)
    (hp2 : pow2 = 2 ^ k) (hle : pow2 ≤ n) (hlt : n < 2 * pow2) (hd : 0 < d) :
    Real.log (n : ℝ) ^ 2 / (d : ℝ) ≤
      (let a : ℕ := n - pow2
       let b : ℕ := n + pow2
       let Num := k * 31191624 * b + 90000000 * a + 1250000 * b
       let Den := 45 * b
       let W := Num / Den + 1
       ((((W * W) / d + 1 : ℕ)) : ℝ) / 1000000000000) := by
  dsimp only
  have hlog := log_le_crude_num_den_m4x9 n pow2 k hn hp2 hle hlt
  dsimp only at hlog
  set a : ℕ := n - pow2 with haDef
  set b : ℕ := n + pow2 with hbDef
  set Num : ℕ := k * 31191624 * b + 90000000 * a + 1250000 * b with hNumDef
  set Den : ℕ := 45 * b with hDenDef
  set W : ℕ := Num / Den + 1 with hWDef
  set T : ℕ := (W * W) / d + 1 with hTDef
  have hbPos : 0 < b := by
    rw [hbDef]
    omega
  have hDenPos : 0 < Den := by
    rw [hDenDef]
    positivity
  have hDenR : (0 : ℝ) < (Den : ℝ) := by exact_mod_cast hDenPos
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hWDiv : ((Num : ℕ) : ℝ) / ((Den : ℕ) : ℝ) ≤ (W : ℝ) := by
    have h := div_bound_of_nat_m4x9 Num Den 1 W hDenPos (by norm_num) (by simpa using hWDef)
    simpa using h
  have hlogW : Real.log (n : ℝ) ≤ (W : ℝ) / 1000000 := by
    refine hlog.trans ?_
    have hlog' : ((Num : ℕ) : ℝ) / ((Den : ℕ) : ℝ) / 1000000
        ≤ (W : ℝ) / 1000000 := by
      exact div_le_div_of_nonneg_right hWDiv (by norm_num)
    simpa [div_div] using hlog'
  have hsq := pow_le_pow_left₀ hlog0 hlogW 2
  have hsq1 : Real.log (n : ℝ) ^ 2 / (d : ℝ)
      ≤ ((W : ℝ) ^ 2 / (1000000000000 * (d : ℝ))) := by
    have h1 : Real.log (n : ℝ) ^ 2 / (d : ℝ)
        ≤ ((W : ℝ) / 1000000) ^ 2 / (d : ℝ) :=
      div_le_div_of_nonneg_right hsq hdR.le
    have hmill : ((1000000 : ℝ) ^ 2) = 1000000000000 := by norm_num
    refine h1.trans_eq ?_
    calc ((W : ℝ) / 1000000) ^ 2 / (d : ℝ)
        = ((W : ℝ) ^ 2 / (1000000 : ℝ) ^ 2) / (d : ℝ) := by rw [div_pow]
      _ = ((W : ℝ) ^ 2) / ((1000000 : ℝ) ^ 2 * (d : ℝ)) := by rw [div_div]
      _ = ((W : ℝ) ^ 2) / (1000000000000 * (d : ℝ)) := by rw [hmill]
  have hdivW : (((W : ℕ) : ℝ) ^ 2) / (d : ℝ) ≤ (T : ℝ) := by
    have h := div_bound_of_nat_m4x9 (W * W) d 1 T hd (by norm_num) (by simpa using hTDef)
    have hcast : ((W * W : ℕ) : ℝ) = ((W : ℕ) : ℝ) ^ 2 := by push_cast; ring
    simpa [hcast] using h
  have hsq2 : Real.log (n : ℝ) ^ 2 / (d : ℝ)
      ≤ (((W : ℕ) : ℝ) ^ 2 / (d : ℝ)) / 1000000000000 := by
    refine hsq1.trans_eq ?_
    rw [div_div, mul_comm]
  refine hsq2.trans ?_
  exact div_le_div_of_nonneg_right hdivW (by norm_num)


/-- Completeness of the lab primality checker `primeB` on primes. -/
private theorem noDivFrom_prime_m4x9 {n : ℕ} (hn : n.Prime) :
    ∀ fuel d : ℕ, 1 ≤ fuel → 2 ≤ d → fuel + d = n + 2 → LeanLab.noDivFrom n fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro d h1; omega
  | succ fuel ih =>
      intro d hfuel hd hsum
      simp only [LeanLab.noDivFrom]
      by_cases hlt : n < d * d
      · rw [if_pos hlt]
      · rw [if_neg hlt]
        have hdle : d * d ≤ n := le_of_not_gt hlt
        have hmod : n % d ≠ 0 := by
          intro h0
          have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h0
          have hcases := hn.eq_one_or_self_of_dvd d hdvd
          rcases hcases with h1 | hnd
          · omega
          · have hd_le_n : d ≤ n := by
              have := Nat.mul_le_mul_left d (show 1 ≤ d by omega)
              have h1 : d ≤ d * d := by simpa using this
              omega
            have hn2 : n * 2 ≤ n * n := Nat.mul_le_mul_left n hn.two_le
            rw [hnd] at hdle
            omega
        rw [if_neg hmod]
        have hd_le_n : d ≤ n := by
          have := Nat.mul_le_mul_left d (show 1 ≤ d by omega)
          have h1 : d ≤ d * d := by simpa using this
          omega
        exact ih (d + 1) (by omega) (by omega) (by omega)

/-- Completeness of the lab primality checker `primeB`. -/
private theorem primeB_complete_m4x9 {n : ℕ} (hn : n.Prime) : LeanLab.primeB n = true := by
  simp only [LeanLab.primeB, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact hn.two_le
  · exact noDivFrom_prime_m4x9 hn n 2 hn.one_lt.le (by norm_num) rfl


/-- A number divisible by a smaller integer `> 1` is composite. -/
private theorem not_prime_of_dvd_m4x9 {p n : ℕ} (hp : 2 ≤ p) (hd : p ∣ n) (hpn : p < n) :
    ¬ n.Prime := by
  intro hn
  have hcases := hn.eq_one_or_self_of_dvd p hd
  rcases hcases with h1 | h2
  · omega
  · omega

/-- Expanding a six-term interval. -/
private theorem sum_Ico_six_m4x9 (g : ℕ → ℝ) (a : ℕ) :
    ∑ n ∈ Finset.Ico a (a + 6), g n
      = g a + g (a + 1) + g (a + 2) + g (a + 3) + g (a + 4) + g (a + 5) := by
  have h1 : Finset.Ico a (a + 6) = insert a (Finset.Ico (a + 1) (a + 6)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot1 : a ∉ Finset.Ico (a + 1) (a + 6) := by simp
  rw [h1, Finset.sum_insert hnot1]
  have h2 : Finset.Ico (a + 1) (a + 6) = insert (a + 1) (Finset.Ico (a + 2) (a + 6)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot2 : a + 1 ∉ Finset.Ico (a + 2) (a + 6) := by simp
  rw [h2, Finset.sum_insert hnot2]
  have h3 : Finset.Ico (a + 2) (a + 6) = insert (a + 2) (Finset.Ico (a + 3) (a + 6)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot3 : a + 2 ∉ Finset.Ico (a + 3) (a + 6) := by simp
  rw [h3, Finset.sum_insert hnot3]
  have h4 : Finset.Ico (a + 3) (a + 6) = insert (a + 3) (Finset.Ico (a + 4) (a + 6)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot4 : a + 3 ∉ Finset.Ico (a + 4) (a + 6) := by simp
  rw [h4, Finset.sum_insert hnot4]
  have h5 : Finset.Ico (a + 4) (a + 6) = insert (a + 4) (Finset.Ico (a + 5) (a + 6)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot5 : a + 4 ∉ Finset.Ico (a + 5) (a + 6) := by simp
  rw [h5, Finset.sum_insert hnot5]
  have h6 : Finset.Ico (a + 5) (a + 6) = {a + 5} := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [h6, Finset.sum_singleton]
  ring

/-- Advancing the block sum by one six-block adds the two residues `6m+5` and `6m+7`. -/
private theorem block_step_sum_m4x9 (f : ℕ → ℝ) (m : ℕ) :
    ∑ n ∈ Finset.Ico 2 (6 * m + 11), (if n.Prime then f n else 0)
      = ∑ n ∈ Finset.Ico 2 (6 * m + 5), (if n.Prime then f n else 0)
        + (if (6 * m + 5).Prime then f (6 * m + 5) else 0)
        + (if (6 * m + 7).Prime then f (6 * m + 7) else 0) := by
  have hsplit : ∑ n ∈ Finset.Ico 2 (6 * m + 11), (if n.Prime then f n else 0)
      = ∑ n ∈ Finset.Ico 2 (6 * m + 5), (if n.Prime then f n else 0)
        + ∑ n ∈ Finset.Ico (6 * m + 5) (6 * m + 11),
            (if n.Prime then f n else 0) := by
    rw [← Finset.sum_Ico_consecutive (f := fun n => if n.Prime then f n else 0)
      (show 2 ≤ 6 * m + 5 by omega) (show 6 * m + 5 ≤ 6 * m + 11 by omega)]
  rw [hsplit]
  have h6 := sum_Ico_six_m4x9 (fun n => if n.Prime then f n else 0) (6 * m + 5)
  have hidx : 6 * m + 5 + 6 = 6 * m + 11 := by ring
  rw [hidx] at h6
  rw [h6]
  have hn6 : ¬ (6 * m + 6).Prime :=
    not_prime_of_dvd_m4x9 (p := 2) (by norm_num) ⟨3 * m + 3, by ring⟩ (by omega)
  have hn8 : ¬ (6 * m + 8).Prime :=
    not_prime_of_dvd_m4x9 (p := 2) (by norm_num) ⟨3 * m + 4, by ring⟩ (by omega)
  have hn9 : ¬ (6 * m + 9).Prime :=
    not_prime_of_dvd_m4x9 (p := 3) (by norm_num) ⟨2 * m + 3, by ring⟩ (by omega)
  have hn10 : ¬ (6 * m + 10).Prime :=
    not_prime_of_dvd_m4x9 (p := 2) (by norm_num) ⟨3 * m + 5, by ring⟩ (by omega)
  have e1 : 6 * m + 5 + 1 = 6 * m + 6 := by ring
  have e2 : 6 * m + 5 + 2 = 6 * m + 7 := by ring
  have e3 : 6 * m + 5 + 3 = 6 * m + 8 := by ring
  have e4 : 6 * m + 5 + 4 = 6 * m + 9 := by ring
  have e5 : 6 * m + 5 + 5 = 6 * m + 10 := by ring
  rw [e1, e2, e3, e4, e5, if_neg hn6, if_neg hn8, if_neg hn9, if_neg hn10]
  ring

/-- Base block sum: primes below `5` are `2` and `3`. -/
private theorem base_sum_m4x9 (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Ico 2 5, (if n.Prime then f n else 0) = f 2 + f 3 := by
  have h : Finset.Ico 2 5 = {2, 3, 4} := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [h]
  have h4 : ¬ (4 : ℕ).Prime :=
    not_prime_of_dvd_m4x9 (p := 2) (by norm_num) ⟨2, by norm_num⟩ (by norm_num)
  simp [Nat.prime_two, Nat.prime_three, h4]

/-- Updating the dyadic power across a gap of at most four. -/
private theorem update_pow_m4x9 (p k n n' : ℕ) (hp : p = 2 ^ k) (h1 : p ≤ n)
    (h2 : n < 2 * p) (h4 : 4 ≤ p) (hd : n' ≤ n + 4) (hn' : n ≤ n') :
    (let pk := if 2 * p ≤ n' then (2 * p, k + 1) else (p, k);
     pk.1 = 2 ^ pk.2 ∧ pk.1 ≤ n' ∧ n' < 2 * pk.1) := by
  dsimp only
  split_ifs with hc
  · refine ⟨?_, ?_, ?_⟩
    · show 2 * p = 2 ^ (k + 1)
      rw [pow_succ, ← hp]
      ring
    · omega
    · omega
  · have hlt : n' < 2 * p := by omega
    exact ⟨hp, by omega, hlt⟩

/-- A power of two at least three is at least four. -/
private theorem pow2_ge4_of_ge3_m4x9 {k : ℕ} (h : 3 ≤ 2 ^ k) : 4 ≤ 2 ^ k := by
  by_contra hlt
  push_neg at hlt
  have hk : k ≤ 1 := by
    by_contra hk2
    have h2 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at h2
    omega
  interval_cases k <;> norm_num at h


/-- Chebyshev theta upper bound with linear coefficient `1.11` for `x ≥ 200000`. -/
private theorem theta_le_111_k7q2 (x : ℝ) (hx : 200000 ≤ x) :
    Chebyshev.theta x ≤ 1.11 * x := by
  have hx0 : 0 < x := by linarith
  have hexp2_lt9 : Real.exp 2 < 9 := by
    have h : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [h]
    have h1 : 0 < Real.exp 1 := Real.exp_pos 1
    have h3 := Real.exp_one_lt_three
    nlinarith
  have hexp2_le : Real.exp 2 ≤ x := by linarith
  have hexp2_200 : Real.exp 2 ≤ (200000 : ℝ) := by linarith
  have hexp1_le : Real.exp 1 ≤ x := by
    have h12 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hexp1_200 : Real.exp 1 ≤ (200000 : ℝ) := by
    have h12 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hs_sqrt : Real.log x / Real.sqrt x ≤
      Real.log (200000 : ℝ) / Real.sqrt (200000 : ℝ) :=
    Real.log_div_sqrt_antitoneOn hexp2_200 hexp2_le hx
  have hs_self : Real.log x / x ≤ Real.log (200000 : ℝ) / (200000 : ℝ) :=
    Real.log_div_self_antitoneOn hexp1_200 hexp1_le hx
  have hlog200_le : Real.log (200000 : ℝ) ≤ 13 := by
    have hpow : (200000 : ℝ) ≤ (2 : ℝ) ^ 18 := by norm_num
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 200000) hpow
    rw [Real.log_pow] at h
    have h2 := Real.log_two_lt_d9
    norm_num at h ⊢
    linarith
  have hsqrt200_ge : (400 : ℝ) ≤ Real.sqrt (200000 : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have hlog200_nonneg : 0 ≤ Real.log (200000 : ℝ) :=
    Real.log_nonneg (by norm_num)
  have hratio_sqrt : Real.log (200000 : ℝ) / Real.sqrt (200000 : ℝ) ≤
      (13 : ℝ) / 400 := by
    have hsp : (0 : ℝ) < Real.sqrt (200000 : ℝ) := by positivity
    rw [div_le_iff₀ hsp]
    have : (13 : ℝ) / 400 * Real.sqrt (200000 : ℝ) ≥ 13 := by
      have h1 : Real.sqrt (200000 : ℝ) ≥ 400 := hsqrt200_ge
      nlinarith
    linarith
  have hratio_self : Real.log (200000 : ℝ) / (200000 : ℝ) ≤
      (13 : ℝ) / 200000 := by
    rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 200000)]
    exact hlog200_le
  have hsqrt_nonneg : 0 ≤ Real.log x / Real.sqrt x :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg x)
  have hsq_sqrt : (Real.log x / Real.sqrt x) ^ 2 ≤ ((13 : ℝ) / 400) ^ 2 := by
    have h1 : Real.log x / Real.sqrt x ≤ (13 : ℝ) / 400 :=
      le_trans hs_sqrt hratio_sqrt
    exact pow_le_pow_left₀ hsqrt_nonneg h1 2
  have hlogsqdiv : (Real.log x) ^ 2 / x = (Real.log x / Real.sqrt x) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hx0.le]
  have hlogdiv_le : Real.log x / x ≤ (13 : ℝ) / 200000 :=
    le_trans hs_self hratio_self
  have hlog6_ge1 : (1 : ℝ) ≤ Real.log 6 := by
    have h1 : Real.exp 1 < 6 := by
      have := Real.exp_one_lt_three
      linarith
    have h := Real.log_le_log (Real.exp_pos 1) h1.le
    rwa [Real.log_exp] at h
  have hlog6_pos : (0 : ℝ) < Real.log 6 := by linarith
  have hcoef : 5 / (4 * Real.log 6) ≤ 5 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hterm1 : (5 / (4 * Real.log 6)) * ((Real.log x) ^ 2 / x) ≤
      (5 / 4) * ((13 : ℝ) / 400) ^ 2 := by
    have h1 : (Real.log x) ^ 2 / x ≤ ((13 : ℝ) / 400) ^ 2 := by
      rwa [hlogsqdiv]
    have h2 : 0 ≤ (Real.log x) ^ 2 / x := by positivity
    have h3 : 0 ≤ (5 / 4 : ℝ) := by norm_num
    calc
      (5 / (4 * Real.log 6)) * ((Real.log x) ^ 2 / x)
        ≤ (5 / 4) * ((Real.log x) ^ 2 / x) := by
          exact mul_le_mul_of_nonneg_right hcoef h2
      _ ≤ (5 / 4) * ((13 : ℝ) / 400) ^ 2 := by
          exact mul_le_mul_of_nonneg_left h1 h3
  have hterm2 : (5 / 4) * (Real.log x / x) ≤
      (5 / 4) * ((13 : ℝ) / 200000) :=
    mul_le_mul_of_nonneg_left hlogdiv_le (by norm_num)
  have hEdiv : (5 / (4 * Real.log 6)) * ((Real.log x) ^ 2 / x)
        + (5 / 4) * (Real.log x / x) ≤ 0.00444 := by
    nlinarith [hterm1, hterm2]
  have hExpand : (5 / (4 * Real.log 6)) * (Real.log x) ^ 2
        + (5 / 4) * Real.log x
      = x * ((5 / (4 * Real.log 6)) * ((Real.log x) ^ 2 / x)
        + (5 / 4) * (Real.log x / x)) := by
    field_simp [ne_of_gt hx0, ne_of_gt hlog6_pos]
  have hEquad : (5 / (4 * Real.log 6)) * (Real.log x) ^ 2
        + (5 / 4) * Real.log x ≤ 0.00444 * x := by
    rw [hExpand]
    have := mul_le_mul_of_nonneg_left hEdiv hx0.le
    nlinarith
  have hquad := LeanLab.ChebyshevExplicit.theta_le_110556_quadratic_real
    (le_trans (by norm_num : (2 : ℝ) ≤ 200000) hx)
  have hlin : 1.10556 * x + 0.00444 * x = 1.11 * x := by ring
  linarith

/-- Crude lower bound for `log n` from the first term of the atanh series. -/
private theorem log_ge_crude_k7q2 (n pow2 k : ℕ) (hn : 2 ≤ n)
    (hp2 : pow2 = 2 ^ k) (hle : pow2 ≤ n) (hlt : n < 2 * pow2) :
    (k : ℝ) * (693147 / 1000000)
      + 2 * (((n : ℝ) - (pow2 : ℝ)) / ((n : ℝ) + (pow2 : ℝ)))
      ≤ Real.log (n : ℝ) := by
  have hpow : 0 < pow2 := by rw [hp2]; positivity
  have hp2R : (0 : ℝ) < (pow2 : ℝ) := by exact_mod_cast hpow
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hleR : (pow2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
  have hltR : (n : ℝ) < 2 * (pow2 : ℝ) := by exact_mod_cast hlt
  let t : ℝ := ((n : ℝ) - (pow2 : ℝ)) / ((n : ℝ) + (pow2 : ℝ))
  have hden : (0 : ℝ) < (n : ℝ) + (pow2 : ℝ) := by linarith
  have ht0 : 0 ≤ t := by
    dsimp only [t]
    exact div_nonneg (by linarith) hden.le
  have ht1 : t < 1 := by
    dsimp only [t]
    rw [div_lt_one hden]
    linarith
  have habs : |t| < 1 := by rwa [abs_of_nonneg ht0]
  have hser := Real.hasSum_log_sub_log_of_abs_lt_one habs
  have hnonneg : ∀ j : ℕ, 0 ≤ 2 * (1 / (2 * (j : ℝ) + 1)) * t ^ (2 * j + 1) := by
    intro j; positivity
  have hpart := hser.summable.sum_le_tsum (Finset.range 1) (fun j hj => hnonneg j)
  rw [hser.tsum_eq] at hpart
  have hsum1 : (∑ j ∈ Finset.range 1,
      2 * (1 / (2 * (j : ℝ) + 1)) * t ^ (2 * j + 1)) = 2 * t := by
    simp
  rw [hsum1] at hpart
  have hratio : ((1 + t) / (1 - t)) = (n : ℝ) / (pow2 : ℝ) := by
    dsimp only [t]
    have h1 : (1 - ((n : ℝ) - (pow2 : ℝ)) / ((n : ℝ) + (pow2 : ℝ)))
        = (2 * (pow2 : ℝ)) / ((n : ℝ) + (pow2 : ℝ)) := by
      field_simp [ne_of_gt hden]
      ring
    have h2 : (1 + ((n : ℝ) - (pow2 : ℝ)) / ((n : ℝ) + (pow2 : ℝ)))
        = (2 * (n : ℝ)) / ((n : ℝ) + (pow2 : ℝ)) := by
      field_simp [ne_of_gt hden]
      ring
    rw [h1, h2]
    field_simp [ne_of_gt hden, ne_of_gt hp2R]
  have hn_eq : (n : ℝ) = (pow2 : ℝ) * ((1 + t) / (1 - t)) := by
    rw [hratio]
    field_simp [ne_of_gt hp2R]
  have hlogN : Real.log (n : ℝ)
      = Real.log (pow2 : ℝ) + (Real.log (1 + t) - Real.log (1 - t)) := by
    rw [hn_eq, Real.log_mul (ne_of_gt hp2R) (by positivity)]
    rw [Real.log_div (by linarith) (by linarith)]
  have hp2cast : (pow2 : ℝ) = (2 : ℝ) ^ k := by
    rw [hp2]
    push_cast
    rfl
  have hlogp2 : Real.log (pow2 : ℝ) = (k : ℝ) * Real.log 2 := by
    rw [hp2cast, Real.log_pow]
  have hlog2 : (693147 / 1000000 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hklog2 : (k : ℝ) * (693147 / 1000000 : ℝ) ≤ Real.log (pow2 : ℝ) := by
    rw [hlogp2]
    exact mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)
  have hgoal : (k : ℝ) * (693147 / 1000000)
      + 2 * t ≤ Real.log (n : ℝ) := by linarith
  simpa only [t] using hgoal

/-- The integer-division theta checker term dominates `log n`. -/
private theorem thetaL_le_log_k7q2 (n pow2 k : ℕ) (hn : 2 ≤ n)
    (hp2 : pow2 = 2 ^ k) (hle : pow2 ≤ n) (hlt : n < 2 * pow2) :
    ((((k * 693147 * (n + pow2) + 2000000 * (n - pow2)) / (n + pow2) : ℕ)) : ℝ)
        / 1000000
      ≤ Real.log (n : ℝ) := by
  have hpow : 0 < pow2 := by rw [hp2]; positivity
  have hn0 : 0 < n := by omega
  let a : ℕ := n - pow2
  let b : ℕ := n + pow2
  let N : ℕ := k * 693147 * b + 2000000 * a
  let T : ℕ := N / b
  have hbpos : 0 < b := by dsimp only [b]; omega
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbpos
  have hTb : T * b ≤ N := by
    dsimp only [T]
    exact Nat.div_mul_le_self N b
  have hTbR : (T : ℝ) * (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast hTb
  have hTle : (T : ℝ) ≤ (N : ℝ) / (b : ℝ) := by
    rw [le_div_iff₀ hbR]
    nlinarith
  have hcastN : (N : ℝ) = (k : ℝ) * 693147 * (b : ℝ) + 2000000 * (a : ℝ) := by
    dsimp only [N]
    push_cast
    ring
  have hcast_ab : (a : ℝ) = (n : ℝ) - (pow2 : ℝ) := by
    dsimp only [a]
    exact Nat.cast_sub hle
  have hcast_b : (b : ℝ) = (n : ℝ) + (pow2 : ℝ) := by
    dsimp only [b]
    push_cast
    rfl
  have hNdiv : (N : ℝ) / (b : ℝ)
      = (k : ℝ) * 693147 + 2 * 1000000 * (a : ℝ) / (b : ℝ) := by
    rw [hcastN, hcast_b]
    field_simp [ne_of_gt hbR]
    ring
  have hTdiv : (T : ℝ) / 1000000
      ≤ (k : ℝ) * (693147 / 1000000)
        + 2 * ((a : ℝ) / (b : ℝ)) := by
    have h1 : (T : ℝ) / 1000000 ≤ ((N : ℝ) / (b : ℝ)) / 1000000 := by
      exact div_le_div_of_nonneg_right hTle (by norm_num)
    rw [hNdiv] at h1
    have h2 : ((k : ℝ) * 693147 + 2 * 1000000 * (a : ℝ) / (b : ℝ)) / 1000000
        = (k : ℝ) * (693147 / 1000000) + 2 * ((a : ℝ) / (b : ℝ)) := by
      field_simp
    linarith
  have hlog := log_ge_crude_k7q2 n pow2 k hn hp2 hle hlt
  have hcast_ratio : (a : ℝ) / (b : ℝ) =
      ((n : ℝ) - (pow2 : ℝ)) / ((n : ℝ) + (pow2 : ℝ)) := by
    rw [hcast_ab, hcast_b]
  rw [hcast_ratio] at hTdiv
  change (T : ℝ) / 1000000 ≤ Real.log (n : ℝ)
  linarith

/-- The kernel sieve modulus: product of primes at most `450`. -/
private theorem primorial450_eq_k7q2 :
    primorial 450 = 47952908052796135760256600170199578387740533448517890811411728517171138658867337095151452769077564443190074989606933241597341551376625294861617115261811011811910212652094403655944384810 := by
  unfold primorial
  have hfilter : (Finset.range (450 + 1)).filter (fun p : ℕ => p.Prime)
      = (Finset.range (450 + 1)).filter (fun p : ℕ => LeanLab.primeB p = true) := by
    apply Finset.filter_congr
    intro p hp
    constructor
    · intro hpr
      exact primeB_complete_m4x9 hpr
    · intro hpb
      exact LeanLab.primeB_sound hpb
  rw [hfilter]
  decide +kernel

/-- Soundness of the cage primality test on `[5, 200000]`. -/
private theorem good_sound_k7q2 (FAC : ℕ)
    (hFAC : FAC = primorial 450) :
    ∀ n : ℕ, 5 ≤ n → n ≤ 200000 →
      (if n ≤ 500 then LeanLab.primeB n else (Nat.gcd FAC n == 1)) = true →
      n.Prime := by
  intro n hn5 hnM hg
  by_cases h500 : n ≤ 500
  · rw [if_pos h500] at hg
    exact LeanLab.primeB_sound hg
  · rw [if_neg h500] at hg
    have hg1 : Nat.gcd FAC n = 1 := by simpa using hg
    by_contra hnp
    have hn1 : n ≠ 1 := by omega
    have hmin_prime : (Nat.minFac n).Prime := Nat.minFac_prime hn1
    have hmin_dvd : Nat.minFac n ∣ n := Nat.minFac_dvd n
    have hmin_ge2 : 2 ≤ Nat.minFac n := hmin_prime.two_le
    have hmin_le_div : Nat.minFac n ≤ n / Nat.minFac n :=
      Nat.minFac_le_div (by omega) hnp
    have hdivmul : (n / Nat.minFac n) * Nat.minFac n ≤ n :=
      Nat.div_mul_le_self n (Nat.minFac n)
    have hsq_le : Nat.minFac n * Nat.minFac n ≤ n := by
      have h1 : Nat.minFac n * Nat.minFac n ≤
          (n / Nat.minFac n) * Nat.minFac n := by
        exact Nat.mul_le_mul_right (Nat.minFac n) hmin_le_div
      exact le_trans h1 hdivmul
    have hmin_le449 : Nat.minFac n ≤ 449 := by
      by_contra hgt
      have h450 : 450 ≤ Nat.minFac n := by omega
      have hsq : 450 * 450 ≤ Nat.minFac n * Nat.minFac n :=
        Nat.mul_le_mul h450 h450
      omega
    have hdvd_prim : Nat.minFac n ∣ primorial 450 :=
      hmin_prime.dvd_primorial_iff.mpr (by omega : Nat.minFac n ≤ 450)
    have hdvd_FAC : Nat.minFac n ∣ FAC := by
      rw [hFAC]
      exact hdvd_prim
    have hdvd_gcd : Nat.minFac n ∣ Nat.gcd FAC n :=
      Nat.dvd_gcd hdvd_FAC hmin_dvd
    rw [hg1] at hdvd_gcd
    have := Nat.le_of_dvd (by norm_num : 0 < 1) hdvd_gcd
    omega

/-- Block invariant for the 200000 kernel sieve (sum and theta accumulators). -/
private theorem block_ind_B_k7q2
    (good : ℕ → Bool) (termS thetaL : ℕ → ℕ → ℕ → ℕ)
    (hgood : ∀ p : ℕ, p.Prime → good p = true)
    (hgood_sound : ∀ n : ℕ, 5 ≤ n → n ≤ 200000 → good n = true → n.Prime)
    (htermS : ∀ n pow2 k : ℕ, 2 ≤ n → pow2 = 2 ^ k → pow2 ≤ n → n < 2 * pow2 →
      Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - (n : ℝ)) ≤ (termS n pow2 k : ℝ) / 1000000000000)
    (htermTh : ∀ n pow2 k : ℕ, 2 ≤ n → pow2 = 2 ^ k → pow2 ≤ n → n < 2 * pow2 →
      ((thetaL n pow2 k : ℕ) : ℝ) / 1000000 ≤ Real.log (n : ℝ))
    (accS0 accTh0 : ℕ)
    (hbaseS : (∑ n ∈ Finset.Ico (2 : ℕ) 5,
        (if n.Prime then Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - (n : ℝ)) else 0))
      ≤ (accS0 : ℝ) / 1000000000000)
    (hbaseTh : (accTh0 : ℝ) / 1000000 ≤
        ∑ n ∈ Finset.Ico (2 : ℕ) 5, (if n.Prime then Real.log (n : ℝ) else 0))
    (S : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ)
    (hS0 : S 0 = (accS0, accTh0, 5, 4, 2))
    (hSstep : ∀ m : ℕ, S (m + 1) =
      (let st := S m;
       let asx := st.1;
       let th := st.2.1;
       let n := st.2.2.1;
       let pw := st.2.2.2.1;
       let kk := st.2.2.2.2;
       let pk2 := if 2 * pw ≤ n + 2 then (2 * pw, kk + 1) else (pw, kk);
       let p2 := pk2.1;
       let k2 := pk2.2;
       let pkn := if 2 * p2 ≤ n + 6 then (2 * p2, k2 + 1) else (p2, k2);
       let pn := pkn.1;
       let kn := pkn.2;
       let ts1 := if good n then termS n pw kk else 0;
       let th1 := if good n then thetaL n pw kk else 0;
       let ts2 := if good (n + 2) then termS (n + 2) p2 k2 else 0;
       let th2 := if good (n + 2) then thetaL (n + 2) p2 k2 else 0;
       (asx + ts1 + ts2, th + th1 + th2, n + 6, pn, kn)))
    : ∀ m : ℕ, m ≤ 33333 →
        (S m).2.2.1 = 6 * m + 5 ∧
        (S m).2.2.2.1 = 2 ^ (S m).2.2.2.2 ∧
        (S m).2.2.2.1 ≤ (S m).2.2.1 ∧ (S m).2.2.1 < 2 * (S m).2.2.2.1 ∧
        (∑ n ∈ Finset.Ico (2 : ℕ) (6 * m + 5),
            (if n.Prime then Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - (n : ℝ)) else 0))
          ≤ ((S m).1 : ℝ) / 1000000000000 ∧
        ((S m).2.1 : ℝ) / 1000000 ≤
          ∑ n ∈ Finset.Ico (2 : ℕ) (6 * m + 5),
            (if n.Prime then Real.log (n : ℝ) else 0) := by
  intro m
  induction m with
  | zero =>
      intro hm
      rw [hS0]
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
      · simpa using hbaseS
      · simpa using hbaseTh
  | succ m ih =>
      intro hm
      have hmle : m ≤ 33333 := by omega
      have hmlt : m ≤ 33332 := by omega
      rcases ih hmle with ⟨hn_eq, hpow_eq, hvalid_le, hvalid_lt, hIS, hITh⟩
      obtain ⟨asx, th, n, pw, kk, hSm⟩ :
          ∃ asx th n pw kk, S m = (asx, th, n, pw, kk) :=
        ⟨(S m).1, (S m).2.1, (S m).2.2.1, (S m).2.2.2.1, (S m).2.2.2.2, rfl⟩
      rw [hSm] at hn_eq hpow_eq hvalid_le hvalid_lt hIS hITh
      dsimp only at hn_eq hpow_eq hvalid_le hvalid_lt hIS hITh
      subst n
      have hstepm := hSstep m
      rw [hSm] at hstepm
      rw [hstepm]
      dsimp only
      set pk2 : ℕ × ℕ := if 2 * pw ≤ 6 * m + 5 + 2 then (2 * pw, kk + 1) else (pw, kk) with hpk2
      set p2 : ℕ := pk2.1 with hp2
      set k2 : ℕ := pk2.2 with hk2
      set pkn : ℕ × ℕ := if 2 * p2 ≤ 6 * m + 5 + 6 then (2 * p2, k2 + 1) else (p2, k2) with hpkn
      set pn : ℕ := pkn.1 with hpn
      set kn : ℕ := pkn.2 with hkn
      set ts1 : ℕ := if good (6 * m + 5) then termS (6 * m + 5) pw kk else 0 with hts1
      set th1 : ℕ := if good (6 * m + 5) then thetaL (6 * m + 5) pw kk else 0 with hth1
      set ts2 : ℕ := if good (6 * m + 7) then termS (6 * m + 7) p2 k2 else 0 with hts2
      set th2 : ℕ := if good (6 * m + 7) then thetaL (6 * m + 7) p2 k2 else 0 with hth2
      have hn5 : 5 ≤ 6 * m + 5 := by omega
      have hM5 : 6 * m + 5 ≤ 200000 := by omega
      have hM7 : 6 * m + 7 ≤ 200000 := by omega
      have hval' : pw ≤ 6 * m + 5 ∧ 6 * m + 5 < 2 * pw := by
        exact ⟨hvalid_le, hvalid_lt⟩
      have hp4 : 4 ≤ pw := by
        have h3 : 3 ≤ pw := by omega
        rw [hpow_eq]
        exact pow2_ge4_of_ge3_m4x9 (by simpa [hpow_eq] using h3)
      have hupd2 : p2 = 2 ^ k2 ∧ p2 ≤ 6 * m + 5 + 2 ∧ 6 * m + 5 + 2 < 2 * p2 := by
        have h := update_pow_m4x9 pw kk (6 * m + 5) (6 * m + 5 + 2) hpow_eq
          hval'.1 hval'.2 hp4 (by omega) (by omega)
        simpa [hp2, hk2, hpk2] using h
      have hp2_4 : 4 ≤ p2 := by
        have h3 : 3 ≤ p2 := by omega
        rw [hupd2.1]
        exact pow2_ge4_of_ge3_m4x9 (by simpa [hupd2.1] using h3)
      have hupdn : pn = 2 ^ kn ∧ pn ≤ 6 * m + 5 + 6 ∧ 6 * m + 5 + 6 < 2 * pn := by
        have h := update_pow_m4x9 p2 k2 (6 * m + 5 + 2) (6 * m + 5 + 6) hupd2.1
          hupd2.2.1 hupd2.2.2 hp2_4 (by omega) (by omega)
        simpa [hpn, hkn, hpkn] using h
      have hcand1S : (if (6 * m + 5).Prime then
          Real.log ((6 * m + 5 : ℕ) : ℝ) ^ 2
            / (((6 * m + 5 : ℕ) : ℝ) ^ 2 - ((6 * m + 5 : ℕ) : ℝ)) else 0)
          ≤ (ts1 : ℝ) / 1000000000000 := by
        by_cases hp : (6 * m + 5).Prime
        · have hg := hgood (6 * m + 5) hp
          have hb := htermS (6 * m + 5) pw kk (by omega) hpow_eq hval'.1 hval'.2
          rw [if_pos hp]
          have hts : ts1 = termS (6 * m + 5) pw kk := by
            rw [hts1, if_pos hg]
          rw [hts]
          exact hb
        · rw [if_neg hp]
          exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
      have hcand2S : (if (6 * m + 7).Prime then
          Real.log ((6 * m + 7 : ℕ) : ℝ) ^ 2
            / (((6 * m + 7 : ℕ) : ℝ) ^ 2 - ((6 * m + 7 : ℕ) : ℝ)) else 0)
          ≤ (ts2 : ℝ) / 1000000000000 := by
        by_cases hp : (6 * m + 7).Prime
        · have hg := hgood (6 * m + 7) hp
          have hb := htermS (6 * m + 7) p2 k2 (by omega) hupd2.1
            (by omega) (by omega)
          rw [if_pos hp]
          have hts : ts2 = termS (6 * m + 7) p2 k2 := by
            rw [hts2, if_pos hg]
          rw [hts]
          exact hb
        · rw [if_neg hp]
          exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
      have hcand1Th : ((th1 : ℕ) : ℝ) / 1000000 ≤
          (if (6 * m + 5).Prime then Real.log ((6 * m + 5 : ℕ) : ℝ) else 0) := by
        by_cases hp : (6 * m + 5).Prime
        · have hg := hgood (6 * m + 5) hp
          have hb := htermTh (6 * m + 5) pw kk (by omega) hpow_eq hval'.1 hval'.2
          rw [if_pos hp]
          have hth : th1 = thetaL (6 * m + 5) pw kk := by
            rw [hth1, if_pos hg]
          rw [hth]
          exact hb
        · have hnotg : good (6 * m + 5) = false := by
            cases hg : good (6 * m + 5)
            · rfl
            · exact absurd (hgood_sound (6 * m + 5) hn5 hM5 hg) hp
          have hth0 : th1 = 0 := by rw [hth1, hnotg]; rfl
          rw [if_neg hp, hth0]
          simp
      have hcand2Th : ((th2 : ℕ) : ℝ) / 1000000 ≤
          (if (6 * m + 7).Prime then Real.log ((6 * m + 7 : ℕ) : ℝ) else 0) := by
        by_cases hp : (6 * m + 7).Prime
        · have hg := hgood (6 * m + 7) hp
          have hb := htermTh (6 * m + 7) p2 k2 (by omega) hupd2.1
            (by omega) (by omega)
          rw [if_pos hp]
          have hth : th2 = thetaL (6 * m + 7) p2 k2 := by
            rw [hth2, if_pos hg]
          rw [hth]
          exact hb
        · have hnotg : good (6 * m + 7) = false := by
            cases hg : good (6 * m + 7)
            · rfl
            · exact absurd (hgood_sound (6 * m + 7) (by omega) hM7 hg) hp
          have hth0 : th2 = 0 := by rw [hth2, hnotg]; rfl
          rw [if_neg hp, hth0]
          simp
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · show 6 * m + 5 + 6 = 6 * (m + 1) + 5
        ring
      · show pn = 2 ^ kn
        exact hupdn.1
      · show pn ≤ 6 * m + 5 + 6
        exact hupdn.2.1
      · show 6 * m + 5 + 6 < 2 * pn
        exact hupdn.2.2
      · have hblock := block_step_sum_m4x9
          (fun n : ℕ => Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - (n : ℝ))) m
        have hidx : 6 * (m + 1) + 5 = 6 * m + 11 := by ring
        rw [hidx, hblock]
        have hcast : (((asx + ts1 + ts2 : ℕ)) : ℝ) / 1000000000000
            = (asx : ℝ) / 1000000000000 + (ts1 : ℝ) / 1000000000000
              + (ts2 : ℝ) / 1000000000000 := by
          push_cast
          ring
        rw [hcast]
        linarith
      · have hblock := block_step_sum_m4x9
          (fun n : ℕ => Real.log (n : ℝ)) m
        have hidx : 6 * (m + 1) + 5 = 6 * m + 11 := by ring
        rw [hidx, hblock]
        have hcast : (((th + th1 + th2 : ℕ)) : ℝ) / 1000000
            = (th : ℝ) / 1000000 + (th1 : ℝ) / 1000000
              + (th2 : ℝ) / 1000000 := by
          push_cast
          ring
        rw [hcast]
        linarith

/-- Tail bound for the `p^2-p` prime sum past `200000` using the theta lower bound. -/
private theorem tail_sum_B_k7q2 (θLB : ℝ)
    (hθLB : θLB ≤ Chebyshev.theta (200000 : ℝ)) (K : ℕ) (hK : 200002 ≤ K) :
    ∑ n ∈ Finset.Ico 200001 (K + 1),
        (if n.Prime then Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - (n : ℝ)) else 0)
      ≤ (1.11 * 200001 - θLB) *
          (Real.log (200001 : ℝ) / ((200001 : ℝ) ^ 2 - 200001))
        + 1.11 * ((Real.log (200002 : ℝ) + 3) / 200002) := by
  let h : ℕ → ℝ := fun n => Real.log (n : ℝ) / ((n : ℝ) ^ 2 - (n : ℝ))
  let θ : ℕ → ℝ := fun n => Chebyshev.theta (n : ℝ)
  have hh_nonneg : ∀ n : ℕ, 2 ≤ n → 0 ≤ h n := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hden : (0 : ℝ) < (n : ℝ) ^ 2 - (n : ℝ) := by
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    exact div_nonneg (Real.log_nonneg hn1) hden.le
  have hf_eq : ∀ n ∈ Finset.Ico 200001 (K + 1),
      (if n.Prime then Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - (n : ℝ)) else 0)
        = h n * (θ n - θ (n - 1)) := by
    intro n hn
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
    have hδ := theta_diff_m4x9 n hn1
    dsimp only [θ]
    rw [hδ]
    by_cases hp : n.Prime
    · rw [if_pos hp, if_pos hp]
      have hnp2 : 2 ≤ n := hp.two_le
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnp2
      have hden : (0 : ℝ) < (n : ℝ) ^ 2 - (n : ℝ) := by nlinarith
      dsimp only [h]
      field_simp [ne_of_gt hden]
    · rw [if_neg hp, if_neg hp]
      ring
  have hsum_eq : ∑ n ∈ Finset.Ico 200001 (K + 1),
      (if n.Prime then Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - (n : ℝ)) else 0)
      = ∑ n ∈ Finset.Ico 200001 (K + 1), h n * (θ n - θ (n - 1)) :=
    Finset.sum_congr rfl hf_eq
  have hdrop : -(h 200001 * θ (200001 - 1)) ≤ -(h 200001 * θLB) := by
    have hnon : 0 ≤ h 200001 := hh_nonneg 200001 (by norm_num)
    have h200 : 200001 - 1 = 200000 := by norm_num
    rw [h200]
    have hprod : h 200001 * θLB ≤ h 200001 * θ 200000 :=
      mul_le_mul_of_nonneg_left hθLB hnon
    linarith
  have hKnon : 0 ≤ h K := hh_nonneg K (by omega)
  have hboundary : h K * θ K ≤ 1.11 * ((K : ℝ) * h K) := by
    have ht := theta_le_111_k7q2 (K : ℝ) (by exact_mod_cast (by omega : 200000 ≤ K))
    calc h K * θ K ≤ h K * (1.11 * (K : ℝ)) :=
          mul_le_mul_of_nonneg_left ht hKnon
      _ = 1.11 * ((K : ℝ) * h K) := by ring
  have hdiffnonneg : ∀ n ∈ Finset.Ico 200001 K, 0 ≤ h n - h (n + 1) := by
    intro n hn
    have hn2 : 2 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
    have := h_anti_m4x9 n hn2
    linarith
  have hsumθ : ∑ n ∈ Finset.Ico 200001 K, θ n * (h n - h (n + 1))
      ≤ 1.11 * ∑ n ∈ Finset.Ico 200001 K, (n : ℝ) * (h n - h (n + 1)) := by
    have hterm : ∀ n ∈ Finset.Ico 200001 K,
        θ n * (h n - h (n + 1))
          ≤ (1.11 * (n : ℝ)) * (h n - h (n + 1)) := by
      intro n hn
      have hnM : 200000 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
      have ht := theta_le_111_k7q2 (n : ℝ) (by exact_mod_cast hnM)
      exact mul_le_mul_of_nonneg_right ht (hdiffnonneg n hn)
    calc ∑ n ∈ Finset.Ico 200001 K, θ n * (h n - h (n + 1))
        ≤ ∑ n ∈ Finset.Ico 200001 K, (1.11 * (n : ℝ)) * (h n - h (n + 1)) :=
          Finset.sum_le_sum hterm
      _ = 1.11 * ∑ n ∈ Finset.Ico 200001 K, (n : ℝ) * (h n - h (n + 1)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n hn
          ring
  have htel : ∀ b : ℕ, 200001 ≤ b →
      ∑ n ∈ Finset.Ico 200001 (b + 1), (n : ℝ) * (h n - h (n + 1))
        = (200001 : ℝ) * h 200001
          + ∑ n ∈ Finset.Ico 200002 (b + 1), h n - (b : ℝ) * h (b + 1) := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base =>
        have hsum : Finset.Ico 200001 (200001 + 1) = {200001} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        have hsum2 : Finset.Ico 200002 (200001 + 1) = ∅ := by
          ext x; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
        rw [hsum, hsum2, Finset.sum_singleton, Finset.sum_empty]
        ring
    | succ b hb ih =>
        have hsum : Finset.Ico 200001 (b + 1 + 1) = insert (b + 1) (Finset.Ico 200001 (b + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot : b + 1 ∉ Finset.Ico 200001 (b + 1) := by simp
        rw [hsum, Finset.sum_insert hnot, ih]
        have hsum2 : Finset.Ico 200002 (b + 1 + 1) = insert (b + 1) (Finset.Ico 200002 (b + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot2 : b + 1 ∉ Finset.Ico 200002 (b + 1) := by simp
        rw [hsum2, Finset.sum_insert hnot2]
        push_cast
        ring
  have htelN := htel (K - 1) (by omega)
  have hK1 : K - 1 + 1 = K := by omega
  rw [hK1] at htelN
  have hGbound : ∑ n ∈ Finset.Ico 200002 (K + 1), h n
      ≤ (Real.log (200002 : ℝ) + 3) / 200002 := by
    have hg := sum_log_den_le_G_m4x9 200002 K (by norm_num) (by omega)
    dsimp only [h]
    simpa using hg
  have hc : (0 : ℝ) ≤ 1.11 := by norm_num
  have hKm1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ K)]
    push_cast
    ring
  have hsumN : ∑ n ∈ Finset.Ico 200002 (K + 1), h n
      = h K + ∑ n ∈ Finset.Ico 200002 K, h n := by
    rw [Finset.sum_Ico_succ_top hK h, add_comm]
  have hcomb : h K * θ K - h 200001 * θLB + 1.11 *
        (∑ n ∈ Finset.Ico 200001 K, (n : ℝ) * (h n - h (n + 1)))
      ≤ (1.11 * 200001 - θLB) * (Real.log (200001 : ℝ) /
          ((200001 : ℝ) ^ 2 - 200001))
        + 1.11 * ((Real.log (200002 : ℝ) + 3) / 200002) := by
    rw [htelN, hKm1]
    have h1 : h K * θ K - h 200001 * θLB + 1.11 *
        ((200001 : ℝ) * h 200001 + ∑ n ∈ Finset.Ico 200002 K, h n
          - ((K : ℝ) - 1) * h K)
        ≤ 1.11 * ((K : ℝ) * h K) - h 200001 * θLB + 1.11 *
        ((200001 : ℝ) * h 200001 + ∑ n ∈ Finset.Ico 200002 K, h n
          - ((K : ℝ) - 1) * h K) := by
      linarith [hboundary]
    refine le_trans h1 ?_
    have h2 : 1.11 * ((K : ℝ) * h K) - h 200001 * θLB + 1.11 *
        ((200001 : ℝ) * h 200001 + ∑ n ∈ Finset.Ico 200002 K, h n
          - ((K : ℝ) - 1) * h K)
        = 1.11 * ((200001 : ℝ) * h 200001) + 1.11 *
            (h K + ∑ n ∈ Finset.Ico 200002 K, h n) - h 200001 * θLB := by ring
    rw [h2]
    have h3 : h K + ∑ n ∈ Finset.Ico 200002 K, h n
        ≤ (Real.log (200002 : ℝ) + 3) / 200002 := by
      rw [← hsumN]
      exact hGbound
    have hsumle2 : 1.11 * (h K + ∑ n ∈ Finset.Ico 200002 K, h n)
        ≤ 1.11 * ((Real.log (200002 : ℝ) + 3) / 200002) :=
      mul_le_mul_of_nonneg_left h3 hc
    have htarget : 1.11 * ((200001 : ℝ) * h 200001) + 1.11 *
            (h K + ∑ n ∈ Finset.Ico 200002 K, h n) - h 200001 * θLB
        = (1.11 * 200001 - θLB) * h 200001 + 1.11 *
            (h K + ∑ n ∈ Finset.Ico 200002 K, h n) := by ring
    rw [htarget]
    have hlogval : Real.log (200001 : ℝ) / ((200001 : ℝ) ^ 2 - 200001)
        = h 200001 := rfl
    rw [hlogval]
    linarith
  rw [hsum_eq, abel_Ico_m4x9 h θ 200001 K (by norm_num) (by omega)]
  calc
    h K * θ K - h 200001 * θ (200001 - 1)
        + ∑ n ∈ Finset.Ico 200001 K, θ n * (h n - h (n + 1))
      ≤ h K * θ K - h 200001 * θLB
          + 1.11 * ∑ n ∈ Finset.Ico 200001 K, (n : ℝ) * (h n - h (n + 1)) := by
        linarith [hdrop, hsumθ]
    _ ≤ (1.11 * 200001 - θLB) * (Real.log (200001 : ℝ) /
          ((200001 : ℝ) ^ 2 - 200001))
        + 1.11 * ((Real.log (200002 : ℝ) + 3) / 200002) := hcomb

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Head bounds from the kernel certificate: the `p^2-p` sum through `200000`
and a lower bound for `theta(200000)`. -/
private theorem head_bounds_S_k7q2 :
    (∑ n ∈ Finset.Ico (2 : ℕ) 200003,
        (if n.Prime then Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - (n : ℝ)) else 0))
      ≤ (981897330485 : ℝ) / 1000000000000 ∧
    (199410838289 : ℝ) / 1000000 ≤ Chebyshev.theta (200000 : ℝ) := by
  let FAC : ℕ := 47952908052796135760256600170199578387740533448517890811411728517171138658867337095151452769077564443190074989606933241597341551376625294861617115261811011811910212652094403655944384810
  let termS : ℕ → ℕ → ℕ → ℕ := (fun n pow2 k => if n ≤ 10000 then (let a := n - pow2; let b := n + pow2; let u := a * a; let v := b * b; let v2 := v * v; let v3 := v2 * v; let v4 := v2 * v2; let P := 315 * v4 + u * (105 * v3 + u * (63 * v2 + u * (45 * v + 35 * u))); let b9 := b * v4; let Den := 5456127600000000 * b9; let Num := b9 * (k * 3781899568782720 + 6300000000) + a * P * 34642080000000; let U := (1000000 * Num) / Den + 1; (U * U) / (n * n - n) + 1) else (let a := n - pow2; let b := n + pow2; let Num := k * 31191624 * b + 90000000 * a + 1250000 * b; let Den := 45 * b; let W := Num / Den + 1; (W * W) / (n * n - n) + 1))
  let thetaL : ℕ → ℕ → ℕ → ℕ := (fun n pow2 k => let a := n - pow2; let b := n + pow2; (k * 693147 * b + 2000000 * a) / b)
  let good : ℕ → Bool := fun n =>
    if n ≤ 500 then LeanLab.primeB n else (Nat.gcd FAC n == 1)
  let step : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ × ℕ := fun st =>
    (let asx := st.1; let th := st.2.1; let n := st.2.2.1;
     let pw := st.2.2.2.1; let kk := st.2.2.2.2;
     let pk2 := if 2 * pw ≤ n + 2 then (2 * pw, kk + 1) else (pw, kk);
     let p2 := pk2.1; let k2 := pk2.2;
     let pkn := if 2 * p2 ≤ n + 6 then (2 * p2, k2 + 1) else (p2, k2);
     let pn := pkn.1; let kn := pkn.2;
     let ts1 := if good n then termS n pw kk else 0;
     let th1 := if good n then thetaL n pw kk else 0;
     let ts2 := if good (n + 2) then termS (n + 2) p2 k2 else 0;
     let th2 := if good (n + 2) then thetaL (n + 2) p2 k2 else 0;
     (asx + ts1 + ts2, th + th1 + th2, n + 6, pn, kn))
  let scan : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ × ℕ := fun count st =>
    Nat.rec (motive := fun _ => ℕ × ℕ × ℕ × ℕ × ℕ) st
      (fun _ ih => step ih) count
  have hgood : ∀ p : ℕ, p.Prime → good p = true := by
    intro p hp
    dsimp only [good]
    by_cases hle : p ≤ 500
    · rw [if_pos hle]
      exact primeB_complete_m4x9 hp
    · rw [if_neg hle]
      have hpgt : 500 < p := by omega
      have hdvd : p ∣ primorial 450 ↔ p ≤ 450 := hp.dvd_primorial_iff
      have hnot : ¬ p ∣ primorial 450 := by
        rw [hdvd]
        omega
      have hcop : Nat.Coprime p (primorial 450) := hp.coprime_iff_not_dvd.2 hnot
      have hFACeq : FAC = primorial 450 := primorial450_eq_k7q2.symm
      have hg : Nat.gcd FAC p = 1 := by
        rw [hFACeq]
        exact hcop.symm.gcd_eq_one
      simp [hg]
  have hgood_sound : ∀ n : ℕ, 5 ≤ n → n ≤ 200000 →
      good n = true → n.Prime :=
    good_sound_k7q2 FAC primorial450_eq_k7q2.symm
  have htermS : ∀ n pow2 k : ℕ, 2 ≤ n → pow2 = 2 ^ k → pow2 ≤ n → n < 2 * pow2 →
      Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - (n : ℝ)) ≤ (termS n pow2 k : ℝ) / 1000000000000 := by
    intro n pow2 k hn hp2 hle hlt
    have he : n * n - n = n * (n - 1) := by
      calc
        n * n - n = n * n - n * 1 := by rw [Nat.mul_one]
        _ = n * (n - 1) := by rw [← Nat.mul_sub_left_distrib]
    have hd : 0 < n * n - n := by
      rw [he]
      exact Nat.mul_pos (by omega) (by omega)
    have hden_eq : ((n * n - n : ℕ) : ℝ) = (n : ℝ) ^ 2 - (n : ℝ) := by
      rw [he, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      ring
    dsimp only [termS]
    by_cases hle10 : n ≤ 10000
    · rw [if_pos hle10]
      have hb := log_sq_div_le_term_m4x9 n pow2 k (n * n - n) hn hp2 hle hlt hd
      rwa [hden_eq] at hb
    · rw [if_neg hle10]
      have hb := log_sq_div_le_term_low_m4x9 n pow2 k (n * n - n) hn hp2 hle hlt hd
      rwa [hden_eq] at hb
  have htermTh : ∀ n pow2 k : ℕ, 2 ≤ n → pow2 = 2 ^ k → pow2 ≤ n → n < 2 * pow2 →
      ((thetaL n pow2 k : ℕ) : ℝ) / 1000000 ≤ Real.log (n : ℝ) := by
    intro n pow2 k hn hp2 hle hlt
    dsimp only [thetaL]
    exact thetaL_le_log_k7q2 n pow2 k hn hp2 hle hlt
  have hbaseS : (∑ n ∈ Finset.Ico (2 : ℕ) 5,
        (if n.Prime then Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - (n : ℝ)) else 0))
      ≤ ((termS 2 2 1 + termS 3 2 1 : ℕ) : ℝ) / 1000000000000 := by
    rw [base_sum_m4x9 (fun n : ℕ => Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - (n : ℝ)))]
    have h2 := htermS 2 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h3 := htermS 3 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2' : Real.log ((2 : ℕ) : ℝ) ^ 2 / (((2 : ℕ) : ℝ) ^ 2 - ((2 : ℕ) : ℝ)) ≤
        (termS 2 2 1 : ℝ) / 1000000000000 := by
      simpa using h2
    have h3' : Real.log ((3 : ℕ) : ℝ) ^ 2 / (((3 : ℕ) : ℝ) ^ 2 - ((3 : ℕ) : ℝ)) ≤
        (termS 3 2 1 : ℝ) / 1000000000000 := by
      simpa using h3
    have hcast : (((termS 2 2 1 + termS 3 2 1 : ℕ)) : ℝ) / 1000000000000
        = (termS 2 2 1 : ℝ) / 1000000000000 + (termS 3 2 1 : ℝ) / 1000000000000 := by
      push_cast
      ring
    rw [hcast]
    linarith
  have hbaseTh : (((thetaL 2 2 1 + thetaL 3 2 1 : ℕ)) : ℝ) / 1000000 ≤
      ∑ n ∈ Finset.Ico (2 : ℕ) 5, (if n.Prime then Real.log (n : ℝ) else 0) := by
    rw [base_sum_m4x9 (fun n : ℕ => Real.log (n : ℝ))]
    have h2 := htermTh 2 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h3 := htermTh 3 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2' : ((thetaL 2 2 1 : ℕ) : ℝ) / 1000000 ≤ Real.log ((2 : ℕ) : ℝ) := by
      simpa using h2
    have h3' : ((thetaL 3 2 1 : ℕ) : ℝ) / 1000000 ≤ Real.log ((3 : ℕ) : ℝ) := by
      simpa using h3
    have hcast : (((thetaL 2 2 1 + thetaL 3 2 1 : ℕ)) : ℝ) / 1000000
        = (thetaL 2 2 1 : ℝ) / 1000000 + (thetaL 3 2 1 : ℝ) / 1000000 := by
      push_cast
      ring
    rw [hcast]
    linarith
  have hS0 : (fun m : ℕ => scan m (termS 2 2 1 + termS 3 2 1,
      thetaL 2 2 1 + thetaL 3 2 1, 5, 4, 2)) 0 =
      (termS 2 2 1 + termS 3 2 1, thetaL 2 2 1 + thetaL 3 2 1, 5, 4, 2) := rfl
  have hSstep : ∀ m : ℕ,
      (fun m : ℕ => scan m (termS 2 2 1 + termS 3 2 1,
        thetaL 2 2 1 + thetaL 3 2 1, 5, 4, 2)) (m + 1) =
      (let st := (fun m : ℕ => scan m (termS 2 2 1 + termS 3 2 1,
          thetaL 2 2 1 + thetaL 3 2 1, 5, 4, 2)) m;
       let asx := st.1;
       let th := st.2.1;
       let n := st.2.2.1;
       let pw := st.2.2.2.1;
       let kk := st.2.2.2.2;
       let pk2 := if 2 * pw ≤ n + 2 then (2 * pw, kk + 1) else (pw, kk);
       let p2 := pk2.1;
       let k2 := pk2.2;
       let pkn := if 2 * p2 ≤ n + 6 then (2 * p2, k2 + 1) else (p2, k2);
       let pn := pkn.1;
       let kn := pkn.2;
       let ts1 := if good n then termS n pw kk else 0;
       let th1 := if good n then thetaL n pw kk else 0;
       let ts2 := if good (n + 2) then termS (n + 2) p2 k2 else 0;
       let th2 := if good (n + 2) then thetaL (n + 2) p2 k2 else 0;
       (asx + ts1 + ts2, th + th1 + th2, n + 6, pn, kn)) := by
    intro m
    rfl
  have hind := block_ind_B_k7q2 good termS thetaL hgood hgood_sound htermS htermTh
    (termS 2 2 1 + termS 3 2 1) (thetaL 2 2 1 + thetaL 3 2 1)
    hbaseS hbaseTh
    (fun m : ℕ => scan m (termS 2 2 1 + termS 3 2 1,
      thetaL 2 2 1 + thetaL 3 2 1, 5, 4, 2))
    hS0 hSstep 33333 (by norm_num)
  have hcert : scan 33333 (termS 2 2 1 + termS 3 2 1,
      thetaL 2 2 1 + thetaL 3 2 1, 5, 4, 2) =
      (981897330485, 199410838289, 200003, 131072, 17) := by
    decide +kernel
  have hidx : 6 * 33333 + 5 = 200003 := by norm_num
  rw [hidx] at hind
  rw [hcert] at hind
  rcases hind with ⟨_, _, _, _, hIS, hITh⟩
  constructor
  · exact hIS
  · have htheta_eq : Chebyshev.theta (200000 : ℝ) =
        ∑ n ∈ Finset.Ico (2 : ℕ) 200003,
          (if n.Prime then Real.log (n : ℝ) else 0) := by
      rw [Chebyshev.theta_eq_sum_Icc]
      rw [Nat.floor_ofNat]
      have hfilter : (Finset.Icc (0 : ℕ) 200000).filter Nat.Prime =
          (Finset.Ico (2 : ℕ) 200003).filter Nat.Prime := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
        constructor
        · intro h
          have h2 : 2 ≤ n := h.2.two_le
          exact ⟨⟨h2, by omega⟩, h.2⟩
        · intro h
          have hle : n ≤ 200000 := by
            by_contra hgt
            have hn1 : n = 200001 ∨ n = 200002 := by omega
            rcases hn1 with rfl | rfl
            · exact (not_prime_of_dvd_m4x9 (p := 3) (by norm_num)
                ⟨66667, by norm_num⟩ (by norm_num)) h.2
            · exact (not_prime_of_dvd_m4x9 (p := 2) (by norm_num)
                ⟨100001, by norm_num⟩ (by norm_num)) h.2
          exact ⟨⟨by omega, hle⟩, h.2⟩
      rw [hfilter]
      simp only [Finset.sum_filter]
    rw [htheta_eq]
    exact hITh

private theorem not_prime_200001_k7q2 : ¬ (200001 : ℕ).Prime :=
  not_prime_of_dvd_m4x9 (p := 3) (by norm_num) ⟨66667, by norm_num⟩ (by norm_num)

private theorem not_prime_200002_k7q2 : ¬ (200002 : ℕ).Prime :=
  not_prime_of_dvd_m4x9 (p := 2) (by norm_num) ⟨100001, by norm_num⟩ (by norm_num)

/-- Finite head bound for the prime sum with denominator `p²−p`. -/
private theorem primes_le_head_S_k7q2
    (hheadS : (∑ n ∈ Finset.Ico (2 : ℕ) 200003,
        (if n.Prime then Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - (n : ℝ)) else 0))
      ≤ (981897330485 : ℝ) / 1000000000000)
    (U : Finset Nat.Primes) :
    ∑ p ∈ U.filter (fun p : Nat.Primes => (p : ℕ) ≤ 200000),
        Real.log ((p : ℕ) : ℝ) ^ 2 / (((p : ℕ) : ℝ) ^ 2 - ((p : ℕ) : ℝ))
      ≤ (981897330485 : ℝ) / 1000000000000 := by
  let g : ℕ → ℝ := fun n =>
    if n.Prime then Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - (n : ℝ)) else 0
  let emb : Nat.Primes → ℕ := fun p => (p : ℕ)
  let V : Finset ℕ := (U.filter (fun p : Nat.Primes => (p : ℕ) ≤ 200000)).image emb
  have hmap : ∑ p ∈ U.filter (fun p : Nat.Primes => (p : ℕ) ≤ 200000),
        Real.log ((p : ℕ) : ℝ) ^ 2 / (((p : ℕ) : ℝ) ^ 2 - ((p : ℕ) : ℝ))
      = ∑ n ∈ V, g n := by
    dsimp only [V]
    rw [Finset.sum_image (f := g) (g := emb)
      (fun p hp q hq hpq => Nat.Primes.coe_nat_injective hpq)]
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only [g, emb]
    rw [if_pos p.property]
  have hsub : V ⊆ Finset.Ico 2 200003 := by
    intro n hn
    simp only [V, emb, Finset.mem_image, Finset.mem_filter] at hn
    obtain ⟨p, hp, rfl⟩ := hn
    exact Finset.mem_Ico.mpr ⟨p.property.two_le, by omega⟩
  have hnonneg : ∀ n ∈ Finset.Ico 2 200003, n ∉ V → 0 ≤ g n := by
    intro n hn hnot
    dsimp only [g]
    split_ifs with hpn
    · have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
      have hden : (0 : ℝ) < (n : ℝ) ^ 2 - (n : ℝ) := by nlinarith
      exact div_nonneg (sq_nonneg _) hden.le
    · exact le_rfl
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  rw [hmap]
  exact hle.trans hheadS

/-- Finite tail bound for the prime sum with denominator `p²−p`. -/
private theorem primes_gt_tail_S_k7q2 (θLB : ℝ)
    (hθLB : θLB ≤ Chebyshev.theta (200000 : ℝ)) (U : Finset Nat.Primes) :
    ∑ p ∈ U.filter (fun p : Nat.Primes => ¬ ((p : ℕ) ≤ 200000)),
        Real.log ((p : ℕ) : ℝ) ^ 2 / (((p : ℕ) : ℝ) ^ 2 - ((p : ℕ) : ℝ))
      ≤ (1.11 * 200001 - θLB) *
          (Real.log (200001 : ℝ) / ((200001 : ℝ) ^ 2 - 200001))
        + 1.11 * ((Real.log (200002 : ℝ) + 3) / 200002) := by
  classical
  let U2 : Finset Nat.Primes := U.filter (fun p : Nat.Primes => ¬ ((p : ℕ) ≤ 200000))
  have hU2eq : U.filter (fun p : Nat.Primes => ¬ ((p : ℕ) ≤ 200000)) = U2 := rfl
  let g : ℕ → ℝ := fun n =>
    if n.Prime then Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - (n : ℝ)) else 0
  by_cases hne : U2.Nonempty
  · obtain ⟨p0, hp0⟩ := hne
    have hp0prime : (p0 : ℕ).Prime := p0.property
    have hp0mem : p0 ∈ U.filter (fun p : Nat.Primes => ¬ ((p : ℕ) ≤ 200000)) := hp0
    have hp0not : ¬ ((p0 : ℕ) ≤ 200000) := (Finset.mem_filter.mp hp0mem).2
    have hp0gt : 200000 < (p0 : ℕ) := by omega
    have hp0ne1 : (p0 : ℕ) ≠ 200001 := by
      intro h
      exact not_prime_200001_k7q2 (h ▸ hp0prime)
    have hp0ne2 : (p0 : ℕ) ≠ 200002 := by
      intro h
      exact not_prime_200002_k7q2 (h ▸ hp0prime)
    have hp0ge : 200003 ≤ (p0 : ℕ) := by omega
    let N : ℕ := ∑ p ∈ U2, (p : ℕ)
    have hNge : 200002 ≤ N := by
      have hle := Finset.single_le_sum (f := fun p : Nat.Primes => (p : ℕ))
        (fun _ _ => Nat.zero_le _) hp0
      dsimp only [N]
      omega
    let emb : Nat.Primes → ℕ := fun p => (p : ℕ)
    let V : Finset ℕ := U2.image emb
    have hmap : ∑ p ∈ U2,
        Real.log ((p : ℕ) : ℝ) ^ 2 / (((p : ℕ) : ℝ) ^ 2 - ((p : ℕ) : ℝ))
        = ∑ n ∈ V, g n := by
      dsimp only [V]
      rw [Finset.sum_image (f := g) (g := emb)
        (fun p hp q hq hpq => Nat.Primes.coe_nat_injective hpq)]
      apply Finset.sum_congr rfl
      intro p hp
      dsimp only [g, emb]
      rw [if_pos p.property]
    have hsub : V ⊆ Finset.Ico 200001 (N + 1) := by
      intro n hn
      simp only [V, emb, Finset.mem_image] at hn
      obtain ⟨p, hp, rfl⟩ := hn
      have hmem := Finset.mem_filter.mp hp
      have hgt : 200000 < (p : ℕ) := by omega
      have hpN : (p : ℕ) ≤ N := by
        dsimp only [N]
        exact Finset.single_le_sum (f := fun q : Nat.Primes => (q : ℕ))
          (fun _ _ => Nat.zero_le _) hp
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hnonneg : ∀ n ∈ Finset.Ico 200001 (N + 1), n ∉ V → 0 ≤ g n := by
      intro n hn hnot
      dsimp only [g]
      split_ifs with hpn
      · have hn2 : 2 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
        have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
        have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
        have hden : (0 : ℝ) < (n : ℝ) ^ 2 - (n : ℝ) := by nlinarith
        exact div_nonneg (sq_nonneg _) hden.le
      · exact le_rfl
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
    have htail := tail_sum_B_k7q2 θLB hθLB N hNge
    rw [hU2eq, hmap]
    exact hle.trans htail
  · have hempty : U2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hU2eq, hempty]
    simp only [Finset.sum_empty]
    have htheta200 : Chebyshev.theta (200000 : ℝ) ≤ 1.11 * 200000 :=
      theta_le_111_k7q2 200000 (le_refl _)
    have hcoef : 0 ≤ 1.11 * 200001 - θLB := by linarith
    have hlog1 : 0 < Real.log (200001 : ℝ) := Real.log_pos (by norm_num)
    have hlog2 : 0 < Real.log (200002 : ℝ) := Real.log_pos (by norm_num)
    have hdenpos : (0 : ℝ) < (200001 : ℝ) ^ 2 - 200001 := by norm_num
    have h1 : 0 ≤ (1.11 * 200001 - θLB) *
        (Real.log (200001 : ℝ) / ((200001 : ℝ) ^ 2 - 200001)) :=
      mul_nonneg hcoef (div_nonneg hlog1.le hdenpos.le)
    have h2 : 0 ≤ 1.11 * ((Real.log (200002 : ℝ) + 3) / 200002) := by positivity
    linarith

/-- Total prime sum bound for the `p²−p` series. -/
private theorem prime_tsum_S_le_B_k7q2 (θLB : ℝ)
    (hθLB : θLB ≤ Chebyshev.theta (200000 : ℝ))
    (hheadS : (∑ n ∈ Finset.Ico (2 : ℕ) 200003,
        (if n.Prime then Real.log (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - (n : ℝ)) else 0))
      ≤ (981897330485 : ℝ) / 1000000000000) :
    (∑' p : Nat.Primes, Real.log ((p : ℕ) : ℝ) ^ 2 / (((p : ℕ) : ℝ) ^ 2 - ((p : ℕ) : ℝ)))
      ≤ (981897330485 : ℝ) / 1000000000000
        + ((1.11 * 200001 - θLB) *
            (Real.log (200001 : ℝ) / ((200001 : ℝ) ^ 2 - 200001))
          + 1.11 * ((Real.log (200002 : ℝ) + 3) / 200002)) := by
  apply Real.tsum_le_of_sum_le
  · intro p
    have hp2 : 2 ≤ (p : ℕ) := p.property.two_le
    have hpR : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp2
    have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
    have hlog : 0 ≤ Real.log ((p : ℕ) : ℝ) := Real.log_nonneg (by linarith)
    have hden : (0 : ℝ) < ((p : ℕ) : ℝ) ^ 2 - ((p : ℕ) : ℝ) := by nlinarith
    exact div_nonneg (sq_nonneg _) hden.le
  · intro U
    have hsplit := Finset.sum_filter_add_sum_filter_not U
      (fun p : Nat.Primes => (p : ℕ) ≤ 200000)
      (f := fun p : Nat.Primes =>
        Real.log ((p : ℕ) : ℝ) ^ 2 / (((p : ℕ) : ℝ) ^ 2 - ((p : ℕ) : ℝ)))
    rw [← hsplit]
    have hhead := primes_le_head_S_k7q2 hheadS U
    have htail := primes_gt_tail_S_k7q2 θLB hθLB U
    linarith

/-- Explicit numerical upper bound for the `200000` tail constant. -/
private theorem tail_bound_le_B_k7q2 :
    (1.11 * 200001 - (199410838289 / 1000000 : ℝ)) *
        (Real.log (200001 : ℝ) / ((200001 : ℝ) ^ 2 - 200001))
      + 1.11 * ((Real.log (200002 : ℝ) + 3) / 200002)
      ≤ (93 : ℝ) / 1000000 := by
  have hL1 : Real.log (200001 : ℝ) ≤ 12.48 := by
    have hpow : (200001 : ℝ) ≤ (2 : ℝ) ^ 18 := by norm_num
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 200001) hpow
    rw [Real.log_pow] at h
    have h2 := Real.log_two_lt_d9
    norm_num at h ⊢
    linarith
  have hL2 : Real.log (200002 : ℝ) ≤ 12.48 := by
    have hpow : (200002 : ℝ) ≤ (2 : ℝ) ^ 18 := by norm_num
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 200002) hpow
    rw [Real.log_pow] at h
    have h2 := Real.log_two_lt_d9
    norm_num at h ⊢
    linarith
  have hcpos : (0 : ℝ) ≤ 1.11 * 200001 - (199410838289 / 1000000 : ℝ) := by norm_num
  have hdenpos : (0 : ℝ) < (200001 : ℝ) ^ 2 - 200001 := by norm_num
  have hterm1 : (1.11 * 200001 - (199410838289 / 1000000 : ℝ)) *
        (Real.log (200001 : ℝ) / ((200001 : ℝ) ^ 2 - 200001))
      ≤ (1.11 * 200001 - (199410838289 / 1000000 : ℝ)) *
        ((12.48 : ℝ) / ((200001 : ℝ) ^ 2 - 200001)) := by
    apply mul_le_mul_of_nonneg_left _ hcpos
    exact div_le_div_of_nonneg_right hL1 hdenpos.le
  have hterm2 : 1.11 * ((Real.log (200002 : ℝ) + 3) / 200002)
      ≤ 1.11 * (((12.48 : ℝ) + 3) / 200002) := by
    gcongr
  have hrat : (1.11 * 200001 - (199410838289 / 1000000 : ℝ)) *
        ((12.48 : ℝ) / ((200001 : ℝ) ^ 2 - 200001))
      + 1.11 * (((12.48 : ℝ) + 3) / 200002)
      ≤ (93 : ℝ) / 1000000 := by
    norm_num
  linarith

/-- LEAF. P0075 page 14. -/
theorem lemmaA1_part3_assumed : Additional122.lemmaA1_part3 := by
  change Summable (fun p : Nat.Primes =>
      Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - (p : ℝ))) ∧
    (∑' p : Nat.Primes,
      Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - (p : ℝ))) < 0.982
  constructor
  · exact Summability272.part3_summable
  · have hhead := head_bounds_S_k7q2
    have htsum := prime_tsum_S_le_B_k7q2 (199410838289 / 1000000 : ℝ) hhead.2 hhead.1
    have htail := tail_bound_le_B_k7q2
    have hnum : (981897330485 : ℝ) / 1000000000000 + (93 : ℝ) / 1000000 < 0.982 := by
      norm_num
    linarith


/-- P0075 Lemma A.1 part 2 assembled. -/
theorem lemmaA1_part2_assembled : Additional122.lemmaA1_part2 := by
  exact ⟨Additional122.mangoldt_sq_summable, mangoldt_sum_bound mangoldt_sum_eq_prime_sum prime_sum_le_part3 lemmaA1_part3_assumed.2⟩

end LeanLab.ChirreHagen2025.DecompJ207
