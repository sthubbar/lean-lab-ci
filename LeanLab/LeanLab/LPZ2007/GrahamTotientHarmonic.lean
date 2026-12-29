import LeanLab.LPZ2007.GrahamCoprimeMoebius
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
The squarefree reciprocal totient sum in Graham 1978, page 83.
AI wrote this Lean code. Goldbach is open.
-/

open ArithmeticFunction Finset Nat
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace LeanLab.LPZ2007.SplitDensity837

/-- The squarefree reciprocal totient has a divisor convolution with
the reciprocal function. Its other factor is supported at prime powers
of exponent at most two. Graham 1978, page 83, display 2. -/
theorem graham_mu_totient_convolution :
    ∃ g : ArithmeticFunction ℝ, g.IsMultiplicative ∧
      (∀ n : ℕ, (∑ d ∈ n.divisors, g d) = (μ n : ℝ) ^ 2 * n / n.totient) ∧
      ∀ p : ℕ, p.Prime →
        g p = 1 / ((p : ℝ) - 1) ∧
        g (p ^ 2) = -(p : ℝ) / ((p : ℝ) - 1) ∧
        ∀ k : ℕ, 3 ≤ k → g (p ^ k) = 0 := by
  let A : ArithmeticFunction ℝ :=
    ⟨fun n => (μ n : ℝ) ^ 2 * n / n.totient, by simp⟩
  have hA : A.IsMultiplicative := by
    refine ⟨by simp [A], ?_⟩
    intro m n hmn
    simp only [A, coe_mk, Nat.totient_mul hmn, isMultiplicative_moebius.map_mul_of_coprime hmn,
      Int.cast_mul, Nat.cast_mul, mul_pow]
    ring
  let g := A * (μ : ArithmeticFunction ℝ)
  have hgM : g.IsMultiplicative := hA.mul isMultiplicative_moebius.intCast
  have hgz : g * ζ = A := by
    dsimp [g]
    rw [mul_assoc, coe_moebius_mul_coe_zeta, mul_one]
  have hg (n : ℕ) : (∑ d ∈ n.divisors, g d) = A n := by
    rw [← coe_mul_zeta_apply, hgz]
  refine ⟨g, hgM, hg, ?_⟩
  intro p hp
  have hpp (k : ℕ) : (∑ j ∈ range (k + 1), g (p ^ j)) = A (p ^ k) := by
    rw [← Nat.sum_divisors_prime_pow hp, hg]
  have hrec (k : ℕ) : g (p ^ (k + 1)) = A (p ^ (k + 1)) - A (p ^ k) := by
    have h := hpp (k + 1)
    rw [sum_range_succ, hpp] at h
    linarith
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hAp : A p = (p : ℝ) / ((p : ℝ) - 1) := by
    simp [A, moebius_apply_prime hp, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le]
  have hApow (k : ℕ) (hk : 2 ≤ k) : A (p ^ k) = 0 := by
    have hz := moebius_apply_prime_pow hp (k := k) (by omega)
    rw [ite_eq_right (show k ≠ 1 by omega)] at hz
    simp [A, hz]
  refine ⟨?_, ?_, ?_⟩
  · have h := hrec 0
    simp only [zero_add, pow_one, pow_zero, hA.map_one, hAp] at h
    rw [h]
    field_simp
    ring
  · rw [show (2 : ℕ) = 1 + 1 by decide, hrec, hApow _ (by decide), pow_one, hAp, zero_sub, neg_div]
  · intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [hrec, hApow _ (by omega), hApow _ (by omega), sub_zero]

/-- The divisor convolution coefficients for the reciprocal totient
have a finite absolute moment and total reciprocal mass one. Graham
1978, page 83, display 2. -/
theorem graham_mu_totient_coefficients :
    ∃ g : ℕ → ℝ, (∀ n : ℕ, (∑ d ∈ n.divisors, g d) = (μ n : ℝ) ^ 2 * n / n.totient) ∧
      Summable (fun n : ℕ => |g n| * (n : ℝ) ^ (-(3 / 4) : ℝ)) ∧
      HasSum (fun n : ℕ => g n / n) 1 := by
  obtain ⟨g, hgm, hg, hpw⟩ := graham_mu_totient_convolution
  have hs : Summable (fun n : ℕ => |g n| * (n : ℝ) ^ (-(3 / 4) : ℝ)) := by
    let F (n : ℕ) := |g n| * (n : ℝ) ^ (-(3 / 4) : ℝ)
    have hF (n : ℕ) : 0 ≤ F n := by dsimp [F]; positivity
    have hF₁ : F 1 = 1 := by simp [F, hgm.map_one]
    have hmul {m n : ℕ} (h : m.Coprime n) : F (m * n) = F m * F n := by
      dsimp [F]
      rw [hgm.map_mul_of_coprime h, abs_mul, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
      ring
    have hlocal {p : ℕ} (hp : p.Prime) :
        HasSum (fun j : ℕ => F (p ^ j)) (1 + F p + F (p ^ 2)) := by
      have H : HasSum (fun j : ℕ => F (p ^ j)) (∑ j ∈ range 3, F (p ^ j)) :=
        hasSum_sum_of_ne_finset_zero fun j hj => by
          have hj₃ : 3 ≤ j := Nat.le_of_not_gt fun h => hj (mem_range.mpr h)
          simp [F, (hpw p hp).2.2 j hj₃]
      simpa only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one, hF₁] using H
    have hbnd (p : ℕ) (hp : p.Prime) : F p + F (p ^ 2) ≤ 4 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
      have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp₀ : (0 : ℝ) < p := by linarith
      obtain ⟨hgp, hgp2, _⟩ := hpw p hp
      have h₁ : (1 : ℝ) / ((p : ℝ) - 1) ≤ 2 / p := by
        apply (div_le_div_iff₀ (by linarith) hp₀).2
        linarith
      have h₂ : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
        apply (div_le_iff₀ (by linarith)).2
        linarith
      have hfirst : F p ≤ 2 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
        rw [show F p = |g p| * (p : ℝ) ^ (-(3 / 4) : ℝ) by rfl, hgp,
          abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1))]
        calc
          _ ≤ (2 / (p : ℝ)) * (p : ℝ) ^ (-(3 / 4) : ℝ) :=
            mul_le_mul_of_nonneg_right h₁ (by positivity)
          _ = 2 * (p : ℝ) ^ (-(7 / 4) : ℝ) := by
            rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hp₀]
            norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hp₁.le (by norm_num)) (by norm_num)
      have hsecond : F (p ^ 2) ≤ 2 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
        dsimp only [F]
        rw [hgp2, neg_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (p : ℝ) / ((p : ℝ) - 1)),
          Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp₀.le]
        norm_num
        exact mul_le_mul_of_nonneg_right h₂ (by positivity)
      linarith
    let B (p : ℕ) := 4 * (p : ℝ) ^ (-(3 / 2) : ℝ)
    have hB : Summable B := (Real.summable_nat_rpow.mpr (by norm_num)).mul_left 4
    have hB₀ (p : ℕ) : 0 ≤ B p := by dsimp [B]; positivity
    apply summable_of_sum_le (c := Real.exp (∑' p, B p)) hF
    intro T
    classical
    let S := (T.erase 0).biUnion (fun n => n.primeFactors)
    let D := Nat.factoredNumbers S
    have hD (n : ℕ) (hn : n ∈ T.erase 0) : n ∈ D := by
      refine Nat.mem_factoredNumbers.mpr ⟨ne_of_mem_erase hn, ?_⟩
      intro p hp
      exact mem_biUnion.mpr ⟨n, hn, Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp⟩
    have hprod := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
      hF₁ hmul (fun {p} hp => (hlocal hp).summable.congr
        (fun j => (Real.norm_of_nonneg (hF (p ^ j))).symm)) S
    have hfinite : (∑ n ∈ T, F n) ≤ ∑' n : D, F n := by
      have hz : F 0 = 0 := by simp [F]
      rw [← sum_erase T hz, ← sum_subtype_of_mem F hD]
      exact (hprod.2.summable).sum_le_tsum _ fun n _ => hF n
    refine hfinite.trans ?_
    rw [hprod.2.tsum_eq]
    calc
      _ ≤ ∏ p ∈ S.filter Nat.Prime, (1 + B p) := by
        apply prod_le_prod₀
        · intro p _
          exact tsum_nonneg fun j => hF (p ^ j)
        · intro p hp
          rw [(hlocal (mem_filter.mp hp).2).tsum_eq]
          have hb := hbnd p (mem_filter.mp hp).2
          change F p + F (p ^ 2) ≤ B p at hb
          linarith
      _ ≤ Real.exp (∑ p ∈ S.filter Nat.Prime, B p) := Real.prod_one_add_le_exp_sum _ hB₀
      _ ≤ Real.exp (∑' p, B p) := Real.exp_le_exp.mpr (hB.sum_le_tsum _ fun p _ => hB₀ p)
  refine ⟨g, hg, hs, ?_⟩
  let V (n : ℕ) := g n / (n : ℝ)
  have hV₁ : V 1 = 1 := by simp [V, hgm.map_one]
  have hV₀ : V 0 = 0 := by simp [V]
  have hmul {m n : ℕ} (h : m.Coprime n) : V (m * n) = V m * V n := by
    simp [V, hgm.map_mul_of_coprime h, Nat.cast_mul, mul_div_mul_comm]
  have hprod_local {p : ℕ} (hp : p.Prime) : HasSum (fun j : ℕ => V (p ^ j)) 1 := by
    have H : HasSum (fun j : ℕ => V (p ^ j)) (∑ j ∈ range 3, V (p ^ j)) :=
      hasSum_sum_of_ne_finset_zero fun j hj => by
        have hj₃ : 3 ≤ j := Nat.le_of_not_gt fun h => hj (mem_range.mpr h)
        simp [V, (hpw p hp).2.2 j hj₃]
    have hlocal : (∑ j ∈ range 3, V (p ^ j)) = 1 := by
      simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one, hV₁]
      dsimp [V]
      rw [(hpw p hp).1, (hpw p hp).2.1, Nat.cast_pow]
      have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      field_simp
      ring
    rwa [hlocal] at H
  have habs : Summable (fun n : ℕ => ‖V n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hs
    intro n
    by_cases hn : n = 0
    · simp [hn, V]
    · have hnR : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      rw [Real.norm_eq_abs, show V n = g n / n by rfl, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
        div_eq_mul_inv, ← Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)) (abs_nonneg _)
  have heuler := EulerProduct.eulerProduct_tprod hV₁ hmul habs hV₀
  simp only [fun p : Nat.Primes => (hprod_local p.property).tsum_eq, tprod_one] at heuler
  exact heuler ▸ habs.of_norm.hasSum

/-- The squarefree reciprocal totient sum differs from the logarithm
by a uniform bounded error. Graham 1978, page 83, display 2. -/
theorem graham_mu_totient_harmonic :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
      |(∑ n ∈ Icc 1 ⌊X⌋₊, (μ n : ℝ) ^ 2 / n.totient) - Real.log X| ≤ C := by
  obtain ⟨g, hg, hnorm, htotal⟩ := graham_mu_totient_coefficients
  let N (n : ℕ) := |g n| * (n : ℝ) ^ (-(3 / 4) : ℝ)
  have hN (n : ℕ) : 0 ≤ N n := by dsimp [N]; positivity
  refine ⟨5 * ∑' n, N n, mul_nonneg (by norm_num) (tsum_nonneg hN), ?_⟩
  intro X hX
  have hXP : 0 < X := by linarith
  let S := Icc 1 ⌊X⌋₊
  let H (Y : ℝ) := (harmonic ⌊Y⌋₊ : ℝ)
  let U (n : ℕ) := (g n / (n : ℝ)) * (if n ∈ S then H (X / n) else 0)
  have hU : HasSum U (∑ n ∈ S, (μ n : ℝ) ^ 2 / n.totient) := by
    have hs : HasSum U (∑ n ∈ S, U n) :=
      hasSum_sum_of_ne_finset_zero fun n hn => by simp [U, hn]
    convert hs using 1
    simp only [U]
    have heq : (∑ n ∈ S, (μ n : ℝ) ^ 2 / n.totient) =
        ∑ n ∈ S, (g n / (n : ℝ)) * H (X / n) := by
      calc
        _ = ∑ n ∈ S, ∑ de ∈ n.divisorsAntidiagonal,
            (g de.1 / (de.1 : ℝ)) * (de.2 : ℝ)⁻¹ := by
          refine sum_congr rfl fun n hn => ?_
          have hn₁ := (mem_Icc.mp hn).1
          have hnP : 0 < (n : ℝ) := by exact_mod_cast hn₁
          rw [Nat.sum_divisorsAntidiagonal (fun d e => g d / (d : ℝ) * (e : ℝ)⁻¹)]
          calc
            _ = ((μ n : ℝ) ^ 2 * n / n.totient) / n := by field_simp
            _ = ∑ d ∈ n.divisors, g d / n := by rw [← sum_div, hg]
            _ = _ := by
              refine sum_congr rfl fun d hd => ?_
              have hdv := Nat.dvd_of_mem_divisors hd
              have heq : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
                exact_mod_cast Nat.mul_div_cancel' hdv
              conv_rhs => rw [div_eq_mul_inv, mul_assoc, ← mul_inv, heq]
              exact div_eq_mul_inv _ _
        _ = _ := by
          rw [LeanLab.PNTPort.BV.sum_Icc_divisorsAntidiagonal]
          refine sum_congr rfl fun n _ => ?_
          dsimp only [H]
          rw [Nat.floor_div_natCast, ← mul_sum]
          push_cast [harmonic_eq_sum_Icc]
          rfl
    exact heq.trans (sum_congr rfl fun n hn => by rw [ite_eq_left hn])
  have hmain : HasSum (fun n : ℕ => Real.log X * (g n / (n : ℝ))) (Real.log X) :=
    by simpa only [mul_one] using htotal.mul_left (Real.log X)
  have herr (n : ℕ) : ‖U n - Real.log X * (g n / (n : ℝ))‖ ≤ 5 * N n := by
    by_cases hn : n = 0
    · simp [hn, U, hN]
    have hnP : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hlogn := Real.log_nonneg hn₁
    have hl : |(if n ∈ S then H (X / n) else 0) - Real.log X| ≤ 1 + Real.log n := by
      by_cases hnS : n ∈ S
      · have hnX : (n : ℝ) ≤ X := (Nat.le_floor_iff hXP.le).mp (mem_Icc.mp hnS).2
        have hY : 1 ≤ X / n := by rwa [le_div_iff₀ hnP, one_mul]
        have hlo := log_le_harmonic_floor (X / n) (by linarith)
        have hhi := harmonic_floor_le_one_add_log (X / n) hY
        rw [Real.log_div hXP.ne' hnP.ne'] at hlo hhi
        rw [ite_eq_left hnS, abs_le]
        exact ⟨by dsimp [H]; linarith, by dsimp [H]; linarith⟩
      · have hXn : X ≤ n := by
          by_contra! h
          exact hnS (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn, Nat.le_floor h.le⟩)
        have hlogX := Real.log_le_log hXP hXn
        have hlogX₀ := Real.log_nonneg hX
        rw [ite_eq_right hnS, zero_sub, abs_neg, abs_of_nonneg hlogX₀]
        linarith
    have hpow : 1 + Real.log n ≤ 5 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnP (1 / 4 : ℝ))
      rw [Real.log_rpow hnP] at h
      have hge : 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hn₁ (by norm_num)
      linarith
    change ‖(g n / n) * _ - Real.log X * (g n / n)‖ ≤ _
    rw [mul_comm (Real.log X), ← mul_sub, Real.norm_eq_abs, abs_mul,
      abs_div, abs_of_pos hnP]
    calc
      _ ≤ (|g n| / n) * (5 * (n : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hl.trans hpow) (by positivity)
      _ = 5 * N n := by
        dsimp [N]
        rw [div_eq_mul_inv, ← Real.rpow_neg_one]
        rw [show |g n| * (n : ℝ) ^ (-1 : ℝ) * (5 * (n : ℝ) ^ (1 / 4 : ℝ)) =
            5 * (|g n| * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ))) by ring,
          ← Real.rpow_add hnP]
        norm_num
  have hd := hU.sub hmain
  have hb : Summable (fun n : ℕ => 5 * N n) := hnorm.mul_left 5
  change ‖(∑ n ∈ S, (μ n : ℝ) ^ 2 / n.totient) - Real.log X‖ ≤ _
  rw [← hd.tsum_eq, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hd.summable.norm).trans
    (Summable.tsum_le_tsum herr hd.summable.norm hb)

end LeanLab.LPZ2007.SplitDensity837
