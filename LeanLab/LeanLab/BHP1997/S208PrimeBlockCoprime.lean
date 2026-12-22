import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.DirichletCharacter.Basic

namespace LeanLab.BHP1997.DecompC165d

open Complex

/-- LEAF: P0069 page 20, Lemma 5, auxiliary count for removing the principal character.
Each distinct prime factor contributes at least two to the product of the prime factors. -/
theorem s208_primeFactors_card_le_log {q : ℕ} (hq : 0 < q) :
    (q.primeFactors.card : ℝ) ≤ Real.log (q : ℝ) / Real.log 2 := by
  have hprod : 2 ^ q.primeFactors.card ≤ q :=
    (Finset.pow_card_le_prod q.primeFactors id 2
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)).trans
        (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))
  have hprod' : (2 : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) := by exact_mod_cast hprod
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ q.primeFactors.card) hprod'
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).2 hlog

/-- LEAF: P0069 page 20, Lemma 5, principal character removal for its prime sum.
Only primes dividing the modulus contribute to the difference. -/
theorem s208_prime_block_principal_difference {q : ℕ} (hq : 0 < q) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) {u : ℝ} (hu : 0 < u)
    (huS : ∀ p ∈ S, u ≤ (p : ℝ)) (t : ℝ) :
    ‖(∑ p ∈ S, (1 : DirichletCharacter ℂ q) (p : ZMod q) /
        (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
      (∑ p ∈ S, 1 / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
      (q.primeFactors.card : ℝ) * u ^ (-1 / 2 : ℝ) := by
  classical
  let s : ℂ := 1 / 2 + (t : ℂ) * I
  let f (p : ℕ) : ℂ := 1 / (p : ℂ) ^ s
  change ‖(∑ p ∈ S, _) - ∑ p ∈ S, f p‖ ≤ _
  have hdiff : (∑ p ∈ S, (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ s) -
      (∑ p ∈ S, f p) = -∑ p ∈ S.filter (fun p => p ∣ q), f p := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hdvd : p ∣ q
    · have hunit : ¬ IsUnit (p : ZMod q) :=
        fun h => (ZMod.isUnit_prime_iff_not_dvd (hS p hp)).mp h hdvd
      simp [hdvd, f, MulChar.map_nonunit _ hunit]
    · simp [hdvd, f, MulChar.one_apply (ZMod.isUnit_prime_of_not_dvd (hS p hp) hdvd)]
  rw [hdiff, norm_neg]
  have hcard : (S.filter (fun p => p ∣ q)).card ≤ q.primeFactors.card := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hpS, hpq⟩ := Finset.mem_filter.mp hp
    exact (hS p hpS).mem_primeFactors hpq hq.ne'
  have hs : s.re = 1 / 2 := by norm_num [s, Complex.mul_re]
  calc
    _ ≤ ∑ p ∈ S.filter (fun p => p ∣ q), ‖f p‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ S.filter (fun p => p ∣ q), u ^ (-1 / 2 : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpS := (Finset.mem_filter.mp hp).1
      change ‖1 / (p : ℂ) ^ s‖ ≤ _
      rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (hS p hpS).pos, hs,
        one_div, ← Real.rpow_neg (Nat.cast_nonneg p), neg_div]
      exact Real.rpow_le_rpow_of_nonpos hu (huS p hpS) (by norm_num)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.rpow_nonneg hu.le _)

/-- LEAF: P0069 page 20, final prime polynomial estimate in Lemma 5.
For polynomially large blocks the character removal error is smaller than the
desired logarithmic saving. -/
theorem s208_prime_block_principal_difference_eventually {δ : ℝ} (hδ : 0 < δ) (A : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ q : ℕ, 0 < q → (q : ℝ) ≤ x →
      ∀ P u : ℝ, x ^ δ / 2 ≤ P → P ≤ u →
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ u ≤ (p : ℝ)) → ∀ t : ℝ,
      ‖(∑ p ∈ S, (1 : DirichletCharacter ℂ q) (p : ZMod q) /
          (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
        (∑ p ∈ S, 1 / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
        P ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ho := (isLittleO_log_rpow_rpow_atTop (A + 1) hδ).bound
    (show 0 < Real.log 2 / 2 by positivity)
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), ho] with x hx hpow
  intro q hq hqx P u hxP hPu S hS t
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hP : 0 < P := (div_pos (Real.rpow_pos_of_pos hx0 _) two_pos).trans_le hxP
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogx.le _),
    abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at hpow
  have hlog_bound : Real.log x / Real.log 2 ≤ P * Real.log x ^ (-A) := by
    rw [div_le_iff₀ hlog2]
    calc
      Real.log x = Real.log x ^ (A + 1) * Real.log x ^ (-A) := by
        rw [← Real.rpow_add hlogx, show A + 1 + -A = 1 by ring, Real.rpow_one]
      _ ≤ (Real.log 2 / 2 * x ^ δ) * Real.log x ^ (-A) :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hlogx.le _)
      _ = (x ^ δ / 2 * Real.log x ^ (-A)) * Real.log 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hxP (Real.rpow_nonneg hlogx.le _)) hlog2.le
  have hcard : (q.primeFactors.card : ℝ) ≤ Real.log x / Real.log 2 :=
    (s208_primeFactors_card_le_log hq).trans <|
      div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hq) hqx) hlog2.le
  calc
    _ ≤ (q.primeFactors.card : ℝ) * u ^ (-1 / 2 : ℝ) :=
      s208_prime_block_principal_difference hq S (fun p hp => (hS p hp).1)
        (hP.trans_le hPu) (fun p hp => (hS p hp).2) t
    _ ≤ (Real.log x / Real.log 2) * P ^ (-1 / 2 : ℝ) := by
      exact mul_le_mul hcard (Real.rpow_le_rpow_of_nonpos hP hPu (by norm_num))
        (Real.rpow_nonneg (hP.trans_le hPu).le _) (div_nonneg hlogx.le hlog2.le)
    _ ≤ (P * Real.log x ^ (-A)) * P ^ (-1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hlog_bound (Real.rpow_nonneg hP.le _)
    _ = _ := by
      have hpowers : P * P ^ (-1 / 2 : ℝ) = P ^ (1 / 2 : ℝ) := by
        calc
          _ = P ^ (1 : ℝ) * P ^ (-1 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hP]; norm_num
      rw [mul_right_comm, hpowers]

end LeanLab.BHP1997.DecompC165d
