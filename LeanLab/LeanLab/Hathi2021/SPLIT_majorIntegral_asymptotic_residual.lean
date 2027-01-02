/-
Split of the residual major arc asymptotic of Decomp570aLeavesMajor.
The proof separates the assembled major arc approximation to the explicit
local main sum, the evaluation of the local phase integral against the
finite singular coefficient sum, the middle singular series tail up to n,
and the outer singular series tail beyond n.
AI wrote this Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Hathi2021.Decomp570aLeavesMajor
import LeanLab.Hathi2021.SPLIT_majorIntegral_aux_k7q2

open Finset Real MeasureTheory

namespace LeanLab.Hathi2021.Decomp570aLeavesMajor

open Decomp319a Decomp570a

private theorem singularCoefficient_zero_residue_h8w3p (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    singularCoefficient 0 p =
      -(((gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ))
          ZMod.stdAddChar) ^ 2 + 1) /
        (Nat.totient p : ℂ) ^ 2) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let χ : MulChar (ZMod p) ℂ :=
    (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  let G := gaussSum χ ZMod.stdAddChar
  have hF : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  have hχ1 : χ ≠ 1 := by
    apply (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ)
      (by intro x y h; change (x : ℂ) = (y : ℂ) at h; exact_mod_cast h)).mpr
    exact quadraticChar_ne_one hF
  have hχsq (a : (ZMod p)ˣ) : (χ (a : ZMod p)) ^ 2 = 1 := by
    rcases quadraticChar_dichotomy (Units.ne_zero a) with h | h <;> simp [χ, h]
  have hsumχ : (∑ a : (ZMod p)ˣ, χ (a : ZMod p)) = 0 := by
    rw [sum_units_eq_sum_isUnit p (fun x : ZMod p => χ x)]
    have : (∑ x : ZMod p, if IsUnit x then χ x else 0) = ∑ x : ZMod p, χ x := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hxu : IsUnit x
      · exact (if_pos hxu)
      · rw [if_neg hxu, MulChar.map_nonunit χ hxu]
    rw [this]
    exact MulChar.sum_eq_zero_of_ne_one hχ1
  have hsumsq : (∑ a : (ZMod p)ˣ, (χ (a : ZMod p)) ^ 2) = (Nat.totient p : ℂ) := by
    calc (∑ a : (ZMod p)ˣ, (χ (a : ZMod p)) ^ 2)
        = ∑ _a : (ZMod p)ˣ, (1 : ℂ) := by
          apply Finset.sum_congr rfl
          intro a ha
          exact hχsq a
      _ = (Nat.totient p : ℂ) := by simp [ZMod.card_units_eq_totient]
  have hlin (a : (ZMod p)ˣ) :
      (∑ x : (ZMod p)ˣ, ZMod.stdAddChar ((a : ZMod p) * (x : ZMod p))) = -1 := by
    simpa only [unitExpSum, pow_one] using unitExpSum_linear_nonzero p (a : ZMod p) (Units.ne_zero a)
  have hquad (a : (ZMod p)ˣ) :
      (∑ y : (ZMod p)ˣ, ZMod.stdAddChar ((a : ZMod p) * (y : ZMod p) ^ 2)) =
        χ (a : ZMod p) * G - 1 := by
    have hsum : (∑ y : (ZMod p)ˣ, ZMod.stdAddChar ((a : ZMod p) * (y : ZMod p) ^ 2))
        = unitExpSum p (a : ZMod p) 2 := rfl
    rw [hsum, unitExpSum_quadratic_char p hp a]
    rfl
  rw [singularCoefficient_eq_units p (Fact.out : p.Prime).two_le 0]
  simp only [hlin, hquad]
  simp only [Int.cast_zero, mul_zero, AddChar.map_zero_eq_one, mul_one]
  have hfactor (a : (ZMod p)ˣ) :
      (-1) * (χ (a : ZMod p) * G - 1) ^ 2 =
        -( (χ (a : ZMod p)) ^ 2 * G ^ 2 - 2 * G * χ (a : ZMod p) + 1) := by ring
  simp_rw [hfactor]
  rw [Finset.sum_neg_distrib]
  have hinner : (∑ a : (ZMod p)ˣ,
      ((χ (a : ZMod p)) ^ 2 * G ^ 2 - 2 * G * χ (a : ZMod p) + 1))
      = (Nat.totient p : ℂ) * G ^ 2 + (Nat.totient p : ℂ) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hlin2 : (∑ a : (ZMod p)ˣ, 2 * G * χ (a : ZMod p))
        = 2 * G * ∑ a : (ZMod p)ˣ, χ (a : ZMod p) := by
      rw [Finset.mul_sum]
    rw [hlin2, hsumsq, hsumχ]
    simp [ZMod.card_units_eq_totient]
  rw [hinner]
  have hphi : (Nat.totient p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Fact.out : p.Prime).pos).ne'
  field_simp [hphi]
  ring

private theorem singularCoefficient_mod_eq_h8w3p (p : ℕ) [Fact p.Prime]
    (r₁ r₂ : ℤ) (hr : (r₁ : ZMod p) = (r₂ : ZMod p)) :
    singularCoefficient r₁ p = singularCoefficient r₂ p := by
  classical
  have hp2 := (Fact.out : p.Prime).two_le
  rw [singularCoefficient_eq_units p hp2 r₁, singularCoefficient_eq_units p hp2 r₂]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  have hph : ZMod.stdAddChar (-(a : ZMod p) * (r₁ : ZMod p)) =
      ZMod.stdAddChar (-(a : ZMod p) * (r₂ : ZMod p)) := by rw [hr]
  rw [hph]

private theorem prime_coefficient_norm_le_four_div_h8w3p (r : ℤ) (p : ℕ) [Fact p.Prime] :
    ‖singularCoefficient r p‖ ≤ 4 / (p : ℝ) := by
  classical
  by_cases hptwo : p = 2
  · subst p
    have h := prime_local_factor_two r
    have hcoeff : singularCoefficient r 2 = 1 ∨ singularCoefficient r 2 = -1 := by
      by_cases hc : (r : ZMod 2) = 1
      · rw [if_pos hc] at h
        left
        linear_combination h
      · rw [if_neg hc] at h
        right
        linear_combination h
    rcases hcoeff with hc | hc <;> rw [hc] <;> norm_num
  · have hp3 : 3 ≤ p := by
      have hp2 := (Fact.out : p.Prime).two_le
      omega
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have hp3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hposden : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hden : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.totient_prime (Fact.out : p.Prime)]
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
      rw [Nat.cast_sub hp1, Nat.cast_one]
    by_cases hr : (r : ZMod p) = 0
    · rw [singularCoefficient_mod_eq_h8w3p p r 0 (by simpa using hr),
        singularCoefficient_zero_residue_h8w3p p hptwo]
      have hG := quadratic_gauss_sq_norm p hptwo
      have hnum : ‖(gaussSum ((quadraticChar (ZMod p)).ringHomComp
            (Int.castRingHom ℂ)) ZMod.stdAddChar) ^ 2 + 1‖ ≤ (p : ℝ) + 1 := by
        calc _ ≤ ‖(gaussSum ((quadraticChar (ZMod p)).ringHomComp
              (Int.castRingHom ℂ)) ZMod.stdAddChar) ^ 2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ = (p : ℝ) + 1 := by rw [hG, norm_one]
      rw [norm_neg, norm_div, norm_pow, Complex.norm_natCast, hden]
      calc ‖(gaussSum ((quadraticChar (ZMod p)).ringHomComp
              (Int.castRingHom ℂ)) ZMod.stdAddChar) ^ 2 + 1‖ / ((p : ℝ) - 1) ^ 2
          ≤ ((p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 :=
            div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ ≤ 4 / (p : ℝ) := by
          rw [div_le_div_iff₀ (pow_pos hposden 2) hppos]
          nlinarith [hp3r]
    · have h := prime_coefficient_norm_bound p hptwo r hr
      rw [hden] at h
      refine h.trans ?_
      rw [div_le_div_iff₀ (pow_pos hposden 3) hppos]
      nlinarith [hp3r, sq_nonneg ((p : ℝ) - 3)]

private theorem coeff_norm_product_of_squarefree_h8w3p (r : ℤ) {q : ℕ}
    (hq : Squarefree q) :
    ‖singularCoefficient r q‖ = ∏ p ∈ q.primeFactors, ‖singularCoefficient r p‖ := by
  classical
  let F : ArithmeticFunction ℝ :=
    ⟨fun n => ‖singularCoefficient r n‖, by simp [singularCoefficient_zero r]⟩
  have hF : F.IsMultiplicative := by
    constructor
    · change ‖singularCoefficient r 1‖ = 1
      rw [singularCoefficient_one, norm_one]
    · intro m n hmn
      change ‖singularCoefficient r (m * n)‖ =
        ‖singularCoefficient r m‖ * ‖singularCoefficient r n‖
      rw [singularCoefficient_multiplicative r m n hmn, norm_mul]
  exact (ArithmeticFunction.IsMultiplicative.prod_primeFactors hF hq).symm

private theorem coeff_eq_zero_of_not_squarefree_h8w3p (r : ℤ) {q : ℕ}
    (hq : ¬ Squarefree q) : singularCoefficient r q = 0 := by
  classical
  by_cases hq0 : q = 0
  · simpa [hq0] using singularCoefficient_zero r
  have hnot : ¬ ∀ p, q.factorization p ≤ 1 := by
    intro h
    exact hq ((Nat.squarefree_iff_factorization_le_one hq0).mpr h)
  push_neg at hnot
  obtain ⟨p, hk2⟩ := hnot
  have hpfac : p.Prime := by
    by_contra hnp
    rw [Nat.factorization_eq_zero_of_not_prime q hnp] at hk2
    omega
  letI : Fact p.Prime := ⟨hpfac⟩
  set k := q.factorization p with hk
  have hk0 : 2 ≤ k := hk2
  obtain ⟨l, hl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
  set m := q / p ^ k with hm
  have hqeq : p ^ k * m = q := by
    simpa [k, m] using Nat.ordProj_mul_ordCompl_eq_self q p
  have hcop : Nat.Coprime (p ^ k) m := by
    have hc := Nat.coprime_ordCompl hpfac hq0
    simpa [k, m] using hc.pow_left k
  have hzero : singularCoefficient r (p ^ k) = 0 := by
    rw [hl]
    exact singularCoefficient_prime_power p l r
  calc singularCoefficient r q
      = singularCoefficient r (p ^ k * m) := by rw [hqeq]
    _ = singularCoefficient r (p ^ k) * singularCoefficient r m :=
        singularCoefficient_multiplicative r (p ^ k) m hcop
    _ = 0 := by rw [hzero, zero_mul]

private theorem one_add_four_div_sqrt_le_rpow_h8w3p {x : ℝ} (hx : 256 ≤ x) :
    1 + 4 / Real.sqrt x ≤ x ^ (1 / 24 : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  set y := x ^ (1 / 24 : ℝ) with hydef
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx0 _
  have hy24 : y ^ 24 = x := by
    rw [hydef]
    have h := Real.rpow_inv_natCast_pow hx0 (by norm_num : (24 : ℕ) ≠ 0)
    norm_num at h
    exact h
  have hy12sqrt : y ^ 12 = Real.sqrt x := by
    rw [hydef, Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul_natCast hx0 (1 / 24 : ℝ) 12]
    norm_num
  have hy12 : (16 : ℝ) ≤ y ^ 12 := by
    rw [hy12sqrt]
    have h16sq : (16 : ℝ) ^ 2 ≤ x := by norm_num; exact hx
    calc (16 : ℝ) = Real.sqrt ((16 : ℝ) ^ 2) := by rw [Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt h16sq
  have hpow : ((5 / 4 : ℝ) ^ 24) ≤ (256 : ℝ) := by norm_num
  have hle1 : (5 / 4 : ℝ) ≤ (256 : ℝ) ^ (1 / 24 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (5 / 4 : ℝ) ^ 24) hpow
      (by norm_num : (0 : ℝ) ≤ (1 / 24 : ℝ))
    have heq : (((5 / 4 : ℝ) ^ 24) ^ (1 / 24 : ℝ)) = 5 / 4 := by
      have h := Real.pow_rpow_inv_natCast (x := (5 / 4 : ℝ)) (n := 24)
        (by norm_num) (by norm_num)
      norm_num at h ⊢
    rwa [heq] at h1
  have hyge : (5 / 4 : ℝ) ≤ y := by
    have h256 : (256 : ℝ) ^ (1 / 24 : ℝ) ≤ y :=
      Real.rpow_le_rpow (by norm_num) hx (by norm_num)
    linarith
  have hmul : (4 : ℝ) ≤ y ^ 12 * (y - 1) := by
    have h1 : (1 / 4 : ℝ) ≤ y - 1 := by linarith
    have h2 := mul_le_mul hy12 h1 (by norm_num) (by positivity : (0 : ℝ) ≤ y ^ 12)
    norm_num at h2
    linarith
  have hy12pos : 0 < y ^ 12 := by linarith
  rw [← hy12sqrt]
  have hdiv : 4 / y ^ 12 ≤ y - 1 := by
    rw [div_le_iff₀ hy12pos]
    linarith
  linarith

private theorem prime_factors_weight_le_h8w3p (R : ℕ) :
    (∏ p ∈ R.primeFactors, (1 + 4 / Real.sqrt (p : ℝ))) ≤
      (5 ^ 256 : ℝ) * ((R : ℝ) + 1) ^ (1 / 24 : ℝ) := by
  classical
  let small := R.primeFactors.filter (fun p => p < 256)
  let large := R.primeFactors.filter (fun p => ¬ p < 256)
  have hsplit := Finset.prod_filter_mul_prod_filter_not R.primeFactors (fun p => p < 256)
    (fun p => 1 + 4 / Real.sqrt (p : ℝ))
  have hfac_nonneg : ∀ p ∈ R.primeFactors, 0 ≤ 1 + 4 / Real.sqrt (p : ℝ) := by
    intro p hp
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpprime.two_le
    have hsq1 : (1 : ℝ) ≤ Real.sqrt p := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsqpos : 0 < Real.sqrt p := by linarith
    have : 0 ≤ 4 / Real.sqrt p := by positivity
    linarith
  have hsmall : (∏ p ∈ small, (1 + 4 / Real.sqrt (p : ℝ))) ≤ (5 : ℝ) ^ 256 := by
    have hle5 : ∀ p ∈ small, (1 + 4 / Real.sqrt (p : ℝ)) ≤ 5 := by
      intro p hp
      have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpprime.two_le
      have hsq1 : (1 : ℝ) ≤ Real.sqrt p := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by linarith)
      have hsqpos : 0 < Real.sqrt p := by linarith
      have h4 : 4 / Real.sqrt p ≤ 4 := by
        rw [div_le_iff₀ hsqpos]
        linarith
      linarith
    have hnonneg : ∀ p ∈ small, 0 ≤ 1 + 4 / Real.sqrt (p : ℝ) := by
      intro p hp
      exact hfac_nonneg p (Finset.mem_filter.mp hp).1
    calc (∏ p ∈ small, (1 + 4 / Real.sqrt (p : ℝ)))
        ≤ ∏ _p ∈ small, (5 : ℝ) := Finset.prod_le_prod₀ hnonneg hle5
      _ = (5 : ℝ) ^ small.card := by simp
      _ ≤ (5 : ℝ) ^ 256 := by
        apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5)
        have hsub : small ⊆ Finset.range 256 := by
          intro p hp
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
        have := Finset.card_le_card hsub
        simpa using this
  have hlarge : (∏ p ∈ large, (1 + 4 / Real.sqrt (p : ℝ))) ≤
      ((R : ℝ) + 1) ^ (1 / 24 : ℝ) := by
    have hterm : ∀ p ∈ large, (1 + 4 / Real.sqrt (p : ℝ)) ≤ (p : ℝ) ^ (1 / 24 : ℝ) := by
      intro p hp
      have hpbig : 256 ≤ p := by
        have hnot := (Finset.mem_filter.mp hp).2
        omega
      have hpr : (256 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpbig
      exact one_add_four_div_sqrt_le_rpow_h8w3p hpr
    have hnonneg : ∀ p ∈ large, 0 ≤ 1 + 4 / Real.sqrt (p : ℝ) := by
      intro p hp
      exact hfac_nonneg p (Finset.mem_filter.mp hp).1
    have hcalc1 : (∏ p ∈ large, (1 + 4 / Real.sqrt (p : ℝ)))
        ≤ ∏ p ∈ large, (p : ℝ) ^ (1 / 24 : ℝ) := Finset.prod_le_prod₀ hnonneg hterm
    have hprod_sub : (∏ p ∈ large, p) ≤ ∏ p ∈ R.primeFactors, p := by
      refine Finset.prod_le_prod_of_subset_of_one_le (s := large)
        (t := R.primeFactors) (f := fun p => p) ?_ ?_
      · intro p hp; exact (Finset.mem_filter.mp hp).1
      · intro p hp hnot
        exact Nat.one_le_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
    have hprod : (∏ p ∈ large, p) ≤ R + 1 := by
      by_cases hR : R = 0
      · subst R
        simp [large]
      · have h1 : (∏ p ∈ large, p) ≤ R :=
          hprod_sub.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hR) (Nat.prod_primeFactors_dvd R))
        omega
    have hcalc2 : (∏ p ∈ large, (p : ℝ) ^ (1 / 24 : ℝ))
        = (∏ p ∈ large, (p : ℝ)) ^ (1 / 24 : ℝ) :=
      Real.finsetProd_rpow large (fun p => (p : ℝ))
        (by intro p hp; exact Nat.cast_nonneg p) (1 / 24 : ℝ)
    have hcalc3 : (∏ p ∈ large, (p : ℝ)) ≤ (R : ℝ) + 1 := by
      have hcast : (∏ p ∈ large, (p : ℝ)) = ((∏ p ∈ large, p : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hcast]
      have hcast2 : ((∏ p ∈ large, p : ℕ) : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by
        exact_mod_cast hprod
      simpa using hcast2
    have hcalc4 : (∏ p ∈ large, (p : ℝ)) ^ (1 / 24 : ℝ) ≤
        ((R : ℝ) + 1) ^ (1 / 24 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hcalc3 (by norm_num : (0 : ℝ) ≤ (1 / 24 : ℝ))
    calc (∏ p ∈ large, (1 + 4 / Real.sqrt (p : ℝ)))
        ≤ ∏ p ∈ large, (p : ℝ) ^ (1 / 24 : ℝ) := hcalc1
      _ = (∏ p ∈ large, (p : ℝ)) ^ (1 / 24 : ℝ) := hcalc2
      _ ≤ ((R : ℝ) + 1) ^ (1 / 24 : ℝ) := hcalc4
  have hlarge_nonneg : 0 ≤ ∏ p ∈ large, (1 + 4 / Real.sqrt (p : ℝ)) := by
    apply Finset.prod_nonneg
    intro p hp
    exact hfac_nonneg p (Finset.mem_filter.mp hp).1
  calc (∏ p ∈ R.primeFactors, (1 + 4 / Real.sqrt (p : ℝ)))
      = (∏ p ∈ small, (1 + 4 / Real.sqrt (p : ℝ))) *
          (∏ p ∈ large, (1 + 4 / Real.sqrt (p : ℝ))) := by
        simpa [small, large] using hsplit.symm
    _ ≤ (5 : ℝ) ^ 256 * ((R : ℝ) + 1) ^ (1 / 24 : ℝ) := by
        exact mul_le_mul hsmall hlarge hlarge_nonneg (by positivity)

private theorem four_div_sq_le_rpow_h8w3p {x : ℝ} (hx : 17 ≤ x) :
    4 / x ^ 2 ≤ 1 / x ^ (3 / 2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have h16 : (16 : ℝ) ≤ x := by linarith
  have hs : (4 : ℝ) ≤ Real.sqrt x := by
    calc (4 : ℝ) = Real.sqrt ((4 : ℝ) ^ 2) := by rw [Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt x := by
        apply Real.sqrt_le_sqrt
        norm_num
        exact h16
  have hsqpos : 0 < Real.sqrt x := by linarith
  have hx32 : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
    rw [Real.rpow_add hx0, Real.rpow_one, Real.sqrt_eq_rpow]
  have hmul : 4 * Real.sqrt x ≤ x := by
    rw [← Real.sq_sqrt hx0.le]
    have h := mul_le_mul_of_nonneg_right hs hsqpos.le
    simpa [pow_two] using h
  have hfin : 4 * (x * Real.sqrt x) ≤ x ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hmul hx0.le
    nlinarith
  rw [hx32, div_le_div_iff₀ (pow_pos hx0 2) (by positivity : 0 < x * Real.sqrt x)]
  nlinarith

private theorem minor_product_le_h8w3p {e : ℕ} (he : Squarefree e) :
    (∏ p ∈ e.primeFactors,
        (if p < 17 then (4 : ℝ) / (p : ℝ) else (4 : ℝ) / (p : ℝ) ^ 2))
      ≤ ((2 ^ 17 : ℝ) * ((16 ^ 17 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) /
          (e : ℝ) ^ (3 / 2 : ℝ) := by
  classical
  have he0 : e ≠ 0 := he.ne_zero
  let small := e.primeFactors.filter (fun p => p < 17)
  let large := e.primeFactors.filter (fun p => ¬ p < 17)
  let f : ℕ → ℝ := fun p => if p < 17 then (4 : ℝ) / (p : ℝ) else (4 : ℝ) / (p : ℝ) ^ 2
  have hsplit := Finset.prod_filter_mul_prod_filter_not e.primeFactors (fun p => p < 17) f
  have hsmall_nonneg : ∀ p ∈ small, 0 ≤ f p := by
    intro p hp
    have hp17 := (Finset.mem_filter.mp hp).2
    simp only [f, if_pos hp17]
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
    positivity
  have hsmall : (∏ p ∈ small, f p) ≤ (2 : ℝ) ^ 17 := by
    have hle2 : ∀ p ∈ small, f p ≤ 2 := by
      intro p hp
      have hp17 := (Finset.mem_filter.mp hp).2
      simp only [f, if_pos hp17]
      have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpprime.two_le
      have hp0 : (0 : ℝ) < p := by linarith
      rw [div_le_iff₀ hp0]
      linarith
    calc (∏ p ∈ small, f p)
        ≤ ∏ _p ∈ small, (2 : ℝ) := Finset.prod_le_prod₀ hsmall_nonneg hle2
      _ = (2 : ℝ) ^ small.card := by simp
      _ ≤ (2 : ℝ) ^ 17 := by
        apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        have hsub : small ⊆ Finset.range 17 := by
          intro p hp
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
        have := Finset.card_le_card hsub
        simpa using this
  have hlarge_nonneg : ∀ p ∈ large, 0 ≤ f p := by
    intro p hp
    have hpnot := (Finset.mem_filter.mp hp).2
    simp only [f, if_neg hpnot]
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
    positivity
  have hlarge_step : (∏ p ∈ large, f p) ≤
      ∏ p ∈ large, (1 / (p : ℝ) ^ (3 / 2 : ℝ)) := by
    apply Finset.prod_le_prod₀ hlarge_nonneg
    intro p hp
    have hpnot := (Finset.mem_filter.mp hp).2
    simp only [f, if_neg hpnot]
    have hp17 : 17 ≤ p := by omega
    have hp17r : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp17
    exact four_div_sq_le_rpow_h8w3p hp17r
  have hlarge_eq : (∏ p ∈ large, (1 / (p : ℝ) ^ (3 / 2 : ℝ))) =
      1 / (∏ p ∈ large, (p : ℝ)) ^ (3 / 2 : ℝ) := by
    simp only [one_div]
    rw [Finset.prod_inv_distrib]
    congr 1
    exact Real.finsetProd_rpow large (fun p => (p : ℝ))
      (by intro p hp; exact Nat.cast_nonneg p) (3 / 2 : ℝ)
  have hlarge : (∏ p ∈ large, f p) ≤
      1 / (∏ p ∈ large, (p : ℝ)) ^ (3 / 2 : ℝ) := hlarge_step.trans_eq hlarge_eq
  have hnat_split : (∏ p ∈ small, p) * (∏ p ∈ large, p) = e := by
    have h := Finset.prod_filter_mul_prod_filter_not e.primeFactors (fun p => p < 17) (fun p => p)
    have hp := Nat.prod_primeFactors_of_squarefree he
    simpa [small, large] using h.trans hp
  have hsmall_nat : (∏ p ∈ small, p) ≤ 16 ^ 17 := by
    have hle16 : ∀ p ∈ small, p ≤ 16 := by
      intro p hp
      have := (Finset.mem_filter.mp hp).2
      omega
    calc (∏ p ∈ small, p)
        ≤ ∏ _p ∈ small, (16 : ℕ) := Finset.prod_le_prod hle16
      _ = 16 ^ small.card := by simp
      _ ≤ 16 ^ 17 := by
        apply pow_le_pow_right₀ (by norm_num : 1 ≤ 16)
        have hsub : small ⊆ Finset.range 17 := by
          intro p hp
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
        have := Finset.card_le_card hsub
        simpa using this
  have hsmall_real : (∏ p ∈ small, (p : ℝ)) ≤ ((16 ^ 17 : ℕ) : ℝ) := by
    have hcast : (∏ p ∈ small, (p : ℝ)) = ((∏ p ∈ small, p : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast]
    exact_mod_cast hsmall_nat
  have hnat_ineq : (e : ℝ) ≤ ((16 ^ 17 : ℕ) : ℝ) * (∏ p ∈ large, (p : ℝ)) := by
    have hcast : (e : ℝ) = ((∏ p ∈ small, p : ℕ) : ℝ) * ((∏ p ∈ large, p : ℕ) : ℝ) := by
      rw [← hnat_split]; push_cast; rfl
    have hcast2 : ((∏ p ∈ small, p : ℕ) : ℝ) * ((∏ p ∈ large, p : ℕ) : ℝ) =
        (∏ p ∈ small, (p : ℝ)) * (∏ p ∈ large, (p : ℝ)) := by
      push_cast; rfl
    rw [hcast, hcast2]
    exact mul_le_mul_of_nonneg_right hsmall_real
      (Finset.prod_nonneg (fun p hp => Nat.cast_nonneg p))
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he0
  let K : ℝ := ((16 ^ 17 : ℕ) : ℝ)
  have hKpos : (0 : ℝ) < K := by positivity
  have hlarge_pos : 0 < (∏ p ∈ large, (p : ℝ)) := by
    apply Finset.prod_pos
    intro p hp
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    exact_mod_cast hpprime.pos
  have hl32 : 1 / (∏ p ∈ large, (p : ℝ)) ^ (3 / 2 : ℝ)
      ≤ K ^ (3 / 2 : ℝ) / (e : ℝ) ^ (3 / 2 : ℝ) := by
    have hpow := Real.rpow_le_rpow (le_of_lt hepos) hnat_ineq
      (by norm_num : (0 : ℝ) ≤ (3 / 2 : ℝ))
    have hmulrpow : (K * (∏ p ∈ large, (p : ℝ))) ^ (3 / 2 : ℝ) =
        K ^ (3 / 2 : ℝ) * (∏ p ∈ large, (p : ℝ)) ^ (3 / 2 : ℝ) :=
      Real.mul_rpow (le_of_lt hKpos) (le_of_lt hlarge_pos)
    rw [hmulrpow] at hpow
    have hK32pos : 0 < K ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hKpos _
    have hl32pos : 0 < (∏ p ∈ large, (p : ℝ)) ^ (3 / 2 : ℝ) :=
      Real.rpow_pos_of_pos hlarge_pos _
    have he32pos : 0 < (e : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hepos _
    rw [div_le_div_iff₀ hl32pos he32pos]
    simpa using hpow
  have hlarge_comb : (∏ p ∈ large, f p) ≤
      K ^ (3 / 2 : ℝ) / (e : ℝ) ^ (3 / 2 : ℝ) := hlarge.trans hl32
  have hlarge_prod_nonneg : 0 ≤ ∏ p ∈ large, f p :=
    Finset.prod_nonneg hlarge_nonneg
  have hsmall_prod_nonneg : 0 ≤ ∏ p ∈ small, f p :=
    Finset.prod_nonneg hsmall_nonneg
  calc (∏ p ∈ e.primeFactors, f p)
      = (∏ p ∈ small, f p) * (∏ p ∈ large, f p) := by
        simpa [small, large, f] using hsplit.symm
    _ ≤ (2 : ℝ) ^ 17 * (K ^ (3 / 2 : ℝ) / (e : ℝ) ^ (3 / 2 : ℝ)) :=
        mul_le_mul hsmall hlarge_comb hlarge_prod_nonneg (by positivity)
    _ = ((2 ^ 17 : ℝ) * ((16 ^ 17 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) /
          (e : ℝ) ^ (3 / 2 : ℝ) := by
        simp only [K]; ring

private theorem sum_rpow_neg_three_half_tail_h8w3p (E : Finset ℕ) {X : ℝ} (hX : 0 < X)
    (hE : ∀ e ∈ E, X ≤ (e : ℝ)) :
    (∑ e ∈ E, (e : ℝ) ^ (-(3 / 2) : ℝ)) ≤ 3 / Real.sqrt X := by
  classical
  let N := Nat.ceil X
  have hNpos : 1 ≤ N := Nat.ceil_pos.mpr hX
  have hXN : X ≤ (N : ℝ) := Nat.le_ceil X
  have hNe : ∀ e ∈ E, N ≤ e := by
    intro e he
    exact Nat.ceil_le.mpr (hE e he)
  rcases E.eq_empty_or_nonempty with hE0 | hEn
  · subst E
    simp only [Finset.sum_empty]
    have : (0 : ℝ) ≤ 3 / Real.sqrt X := by positivity
    exact this
  let B := E.max' hEn
  have hB : ∀ e ∈ E, e ≤ B := fun e he => Finset.le_max' E e he
  have hBmem : B ∈ E := Finset.max'_mem E hEn
  have hNleB : N ≤ B := le_trans (hNe B hBmem) (hB B hBmem)
  have hsub : E ⊆ Finset.Ico N (B + 1) := by
    intro e he
    exact Finset.mem_Ico.mpr ⟨hNe e he, by have := hB e he; omega⟩
  have hsum_le : (∑ e ∈ E, (e : ℝ) ^ (-(3 / 2) : ℝ))
      ≤ ∑ e ∈ Finset.Ico N (B + 1), (e : ℝ) ^ (-(3 / 2) : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro e he _ 
    exact Real.rpow_nonneg (Nat.cast_nonneg e) _
  have hsplitIco : Finset.Ico N (B + 1) =
      insert N (Finset.Ico (N + 1) (B + 1)) := by
    ext e
    simp only [Finset.mem_Ico, Finset.mem_insert]
    constructor
    · intro h
      by_cases he : e = N
      · left; exact he
      · right; omega
    · intro h
      rcases h with rfl | h
      · omega
      · omega
  have hNnot : N ∉ Finset.Ico (N + 1) (B + 1) := by simp
  have hsplit_sum : (∑ e ∈ Finset.Ico N (B + 1), (e : ℝ) ^ (-(3 / 2) : ℝ))
      = (N : ℝ) ^ (-(3 / 2) : ℝ) +
        ∑ e ∈ Finset.Ico (N + 1) (B + 1), (e : ℝ) ^ (-(3 / 2) : ℝ) := by
    rw [hsplitIco, Finset.sum_insert hNnot]
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
  have hNposR : (0 : ℝ) < (N : ℝ) := by linarith
  have hNterm : (N : ℝ) ^ (-(3 / 2) : ℝ) ≤ 1 / Real.sqrt X := by
    have hpow_le : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
    have hpos1 : 0 < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hNposR _
    have hinv : ((N : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ :=
      inv_le_inv₀ (Real.rpow_pos_of_pos hNposR _) hpos1 |>.mpr hpow_le
    have hstep1 : (N : ℝ) ^ (-(3 / 2) : ℝ) ≤ ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hNposR)]
      exact hinv
    have hsqrtN : ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ = 1 / Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact (one_div ((N : ℝ) ^ (1 / 2 : ℝ))).symm
    have hsqrt_le : Real.sqrt X ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hXN
    have hsqrtposX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
    have hstep2 : 1 / Real.sqrt (N : ℝ) ≤ 1 / Real.sqrt X :=
      one_div_le_one_div_of_le hsqrtposX hsqrt_le
    linarith
  have htail_shift : (∑ e ∈ Finset.Ico (N + 1) (B + 1),
        (e : ℝ) ^ (-(3 / 2) : ℝ))
      = ∑ i ∈ Finset.Ico N B, ((i + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := by
    have hrange : B + 1 - (N + 1) = B - N := by omega
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, hrange]
    apply Finset.sum_congr rfl
    intro k hk
    have hidx : N + 1 + k = N + k + 1 := by omega
    rw [hidx]
  let g : ℝ → ℝ := fun x => x ^ (-(3 / 2) : ℝ)
  have hanti : AntitoneOn g (Set.Icc (N : ℝ) (B : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by norm_num)
  have hint_le : (∑ i ∈ Finset.Ico N B, g ((i + 1 : ℕ) : ℝ))
      ≤ ∫ x in (N : ℝ)..(B : ℝ), g x :=
    hanti.sum_le_integral_Ico hNleB
  have hint_eval : (∫ x in (N : ℝ)..(B : ℝ), g x) =
      (((B : ℝ) ^ (-(1 / 2) : ℝ) - (N : ℝ) ^ (-(1 / 2) : ℝ)) / (-(1 / 2) : ℝ)) := by
    dsimp [g]
    have hnot0 : (0 : ℝ) ∉ Set.uIcc (N : ℝ) (B : ℝ) := by
      have hNB : (N : ℝ) ≤ (B : ℝ) := by exact_mod_cast hNleB
      rw [Set.mem_uIcc]
      intro h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    rw [integral_rpow (Or.inr ⟨by norm_num, hnot0⟩)]
    norm_num
  have hBterm_nonneg : 0 ≤ (B : ℝ) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_nonneg (Nat.cast_nonneg B) _
  have hNhalf : (N : ℝ) ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt (N : ℝ) := by
    rw [Real.rpow_neg (le_of_lt hNposR), Real.sqrt_eq_rpow]
    exact (one_div ((N : ℝ) ^ (1 / 2 : ℝ))).symm
  have hint_bound : (∫ x in (N : ℝ)..(B : ℝ), g x) ≤ 2 / Real.sqrt (N : ℝ) := by
    rw [hint_eval]
    rw [hNhalf]
    have hdiv : ((B : ℝ) ^ (-(1 / 2) : ℝ) - 1 / Real.sqrt (N : ℝ)) / (-(1 / 2) : ℝ)
        = 2 * (1 / Real.sqrt (N : ℝ) - (B : ℝ) ^ (-(1 / 2) : ℝ)) := by ring
    rw [hdiv]
    have hsqrtposN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNposR
    have hle : 1 / Real.sqrt (N : ℝ) - (B : ℝ) ^ (-(1 / 2) : ℝ) ≤
        1 / Real.sqrt (N : ℝ) := by linarith [hBterm_nonneg]
    have hmul := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2)
    have hgoal : 2 * (1 / Real.sqrt (N : ℝ)) = 2 / Real.sqrt (N : ℝ) := by ring
    linarith
  have hsqrtNpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNposR
  have hsqrt_le : Real.sqrt X ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hXN
  have hsqrtposX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have hfinalN : 2 / Real.sqrt (N : ℝ) ≤ 2 / Real.sqrt X :=
    div_le_div_of_nonneg_left (by norm_num) hsqrtposX hsqrt_le
  calc (∑ e ∈ E, (e : ℝ) ^ (-(3 / 2) : ℝ))
      ≤ ∑ e ∈ Finset.Ico N (B + 1), (e : ℝ) ^ (-(3 / 2) : ℝ) := hsum_le
    _ = (N : ℝ) ^ (-(3 / 2) : ℝ) +
          ∑ e ∈ Finset.Ico (N + 1) (B + 1), (e : ℝ) ^ (-(3 / 2) : ℝ) := hsplit_sum
    _ = (N : ℝ) ^ (-(3 / 2) : ℝ) +
          ∑ i ∈ Finset.Ico N B, g ((i + 1 : ℕ) : ℝ) := by
        rw [htail_shift]
    _ ≤ 1 / Real.sqrt X + 2 / Real.sqrt X := by
        apply add_le_add hNterm _ 
        exact hint_le.trans (hint_bound.trans hfinalN)
    _ ≤ 3 / Real.sqrt X := by
        have h3 : (1 : ℝ) / Real.sqrt X + 2 / Real.sqrt X = 3 / Real.sqrt X := by ring
        linarith

private theorem prime_coefficient_norm_le_four_div_sq_h8w3p (r : ℤ) (p : ℕ) [Fact p.Prime]
    (hp17 : 17 ≤ p) (hr : ¬ ((p : ℤ) ∣ r)) :
    ‖singularCoefficient r p‖ ≤ 4 / (p : ℝ) ^ 2 := by
  have hptwo : p ≠ 2 := by omega
  have hr0 : (r : ZMod p) ≠ 0 := by
    intro h
    exact hr ((ZMod.intCast_zmod_eq_zero_iff_dvd r p).mp h)
  have h := prime_coefficient_norm_bound p hptwo r hr0
  have hp1 : 1 ≤ p := by omega
  have hden : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.totient_prime (Fact.out : p.Prime)]
    rw [Nat.cast_sub hp1, Nat.cast_one]
  rw [hden] at h
  refine h.trans ?_
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hposden : (0 : ℝ) < (p : ℝ) - 1 := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
    linarith
  rw [div_le_div_iff₀ (pow_pos hposden 3) (pow_pos hppos 2)]
  have hp17r : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp17
  nlinarith [hp17r, sq_nonneg ((p : ℝ)),
    mul_nonneg (sq_nonneg ((p : ℝ))) (by linarith : (0 : ℝ) ≤ (p : ℝ) - 17)]

private theorem coeff_norm_le_weight_h8w3p (r : ℤ) (q : ℕ) :
    ‖singularCoefficient r q‖ ≤
      ∏ p ∈ q.primeFactors,
        (if ((p : ℤ) ∣ r) then (4 : ℝ) / (p : ℝ) else
          if p < 17 then (4 : ℝ) / (p : ℝ) else (4 : ℝ) / (p : ℝ) ^ 2) := by
  classical
  by_cases hsq : Squarefree q
  · rw [coeff_norm_product_of_squarefree_h8w3p r hsq]
    apply Finset.prod_le_prod₀ (fun p hp => norm_nonneg _)
    intro p hp
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    letI : Fact p.Prime := ⟨hpprime⟩
    by_cases hdiv : ((p : ℤ) ∣ r)
    · rw [if_pos hdiv]
      exact prime_coefficient_norm_le_four_div_h8w3p r p
    · rw [if_neg hdiv]
      by_cases hp17 : p < 17
      · rw [if_pos hp17]
        exact prime_coefficient_norm_le_four_div_h8w3p r p
      · rw [if_neg hp17]
        exact prime_coefficient_norm_le_four_div_sq_h8w3p r p (by omega) hdiv
  · rw [coeff_eq_zero_of_not_squarefree_h8w3p r hsq, norm_zero]
    apply Finset.prod_nonneg
    intro p hp
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
    split_ifs <;> positivity

private lemma four_mul_sqrt_mul_rpow_neg_three_half_h8w3p {p : ℝ} (hp : 0 < p) :
    4 * p ^ (1 / 2 : ℝ) * p ^ (-(3 / 2) : ℝ) = 4 / p := by
  have hcomb : p ^ (1 / 2 : ℝ) * p ^ (-(3 / 2) : ℝ) = p ^ (-(1) : ℝ) := by
    rw [← Real.rpow_add hp (1 / 2 : ℝ) (-(3 / 2) : ℝ)]
    norm_num
  have hneg : p ^ (-(1) : ℝ) = p⁻¹ := by
    rw [Real.rpow_neg hp.le (1 : ℝ), Real.rpow_one]
  calc 4 * p ^ (1 / 2 : ℝ) * p ^ (-(3 / 2) : ℝ)
      = 4 * (p ^ (1 / 2 : ℝ) * p ^ (-(3 / 2) : ℝ)) := by ring
    _ = 4 * p ^ (-(1) : ℝ) := by rw [hcomb]
    _ = 4 * p⁻¹ := by rw [hneg]
    _ = 4 / p := by rw [div_eq_mul_inv]

private theorem coeff_norm_le_rpow_weight_h8w3p (r : ℤ) (q : ℕ) :
    ‖singularCoefficient r q‖ ≤
      ((2 ^ 17 : ℝ) * ((16 ^ 17 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) *
        (q : ℝ) ^ (-(3 / 2) : ℝ) *
        ∏ p ∈ q.primeFactors,
          (if ((p : ℤ) ∣ r) then 4 * (p : ℝ) ^ (1 / 2 : ℝ) else 1) := by
  classical
  by_cases hsq : Squarefree q
  · set w : ℕ → ℝ := fun p =>
        (if ((p : ℤ) ∣ r) then (4 : ℝ) / (p : ℝ) else
          if p < 17 then (4 : ℝ) / (p : ℝ) else (4 : ℝ) / (p : ℝ) ^ 2)
    set B : ℕ → ℝ := fun p =>
        (if ((p : ℤ) ∣ r) then 4 * (p : ℝ) ^ (1 / 2 : ℝ) else 1)
    have hbound := coeff_norm_le_weight_h8w3p r q
    have hprodle : ‖singularCoefficient r q‖ ≤ ∏ p ∈ q.primeFactors, w p := hbound
    let s := q.primeFactors.filter (fun p : ℕ => ((p : ℤ) ∣ r))
    let t := q.primeFactors.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ r))
    have hsplit := Finset.prod_filter_mul_prod_filter_not q.primeFactors
      (fun p : ℕ => ((p : ℤ) ∣ r)) w
    have hprod_w : (∏ p ∈ q.primeFactors, w p) =
        (∏ p ∈ s, w p) * (∏ p ∈ t, w p) := by
      simpa [s, t] using hsplit.symm
    have hw_nonneg : ∀ p ∈ q.primeFactors, 0 ≤ w p := by
      intro p hp
      have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
      dsimp [w]
      split_ifs <;> positivity
    have hsmall : (∏ p ∈ s, w p) ≤ ∏ p ∈ s, ((4 : ℝ) / (p : ℝ)) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        exact hw_nonneg p (Finset.mem_filter.mp hp).1
      · intro p hp
        have hpdiv := (Finset.mem_filter.mp hp).2
        simp only [w, if_pos hpdiv]
        exact le_rfl
    have hminor : (∏ p ∈ t, w p) ≤
        ((2 ^ 17 : ℝ) * ((16 ^ 17 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) *
          ∏ p ∈ t, ((p : ℝ) ^ (-(3 / 2) : ℝ)) := by
      let ts := t.filter (fun p : ℕ => p < 17)
      let tl := t.filter (fun p : ℕ => ¬ p < 17)
      have hsplit_t := Finset.prod_filter_mul_prod_filter_not t (fun p : ℕ => p < 17) w
      have hts_nonneg : ∀ p ∈ ts, 0 ≤ w p := by
        intro p hp
        exact hw_nonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have hts : (∏ p ∈ ts, w p) ≤ (2 : ℝ) ^ 17 := by
        have hle2 : ∀ p ∈ ts, w p ≤ 2 := by
          intro p hp
          have hpnotdiv : ¬ ((p : ℤ) ∣ r) := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have hp17 := (Finset.mem_filter.mp hp).2
          simp only [w, if_neg hpnotdiv, if_pos hp17]
          have hpprime : Nat.Prime p :=
            Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
          have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
          rw [div_le_iff₀ hp0]
          linarith
        calc (∏ p ∈ ts, w p)
            ≤ ∏ _p ∈ ts, (2 : ℝ) := Finset.prod_le_prod₀ hts_nonneg hle2
          _ = (2 : ℝ) ^ ts.card := by simp
          _ ≤ (2 : ℝ) ^ 17 := by
            apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
            have hsub : ts ⊆ Finset.range 17 := by
              intro p hp
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
            have := Finset.card_le_card hsub
            simpa using this
      have htl_nonneg : ∀ p ∈ tl, 0 ≤ w p := by
        intro p hp
        exact hw_nonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have htl : (∏ p ∈ tl, w p) ≤ ∏ p ∈ tl, ((p : ℝ) ^ (-(3 / 2) : ℝ)) := by
        apply Finset.prod_le_prod₀ htl_nonneg
        intro p hp
        have hpnotdiv : ¬ ((p : ℤ) ∣ r) :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hp17 : ¬ p < 17 := (Finset.mem_filter.mp hp).2
        simp only [w, if_neg hpnotdiv, if_neg hp17]
        have hp17le : 17 ≤ p := by omega
        have hp17r : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp17le
        have hle := four_div_sq_le_rpow_h8w3p hp17r
        -- 4/p^2 ≤ 1 / p^(3/2) = p^(-(3/2))
        have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
        have hrw : (1 : ℝ) / (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) ^ (-(3 / 2) : ℝ) := by
          rw [Real.rpow_neg (le_of_lt hp0), one_div]
        rw [hrw] at hle
        exact hle
      have hprod_t : (∏ p ∈ t, w p) = (∏ p ∈ ts, w p) * (∏ p ∈ tl, w p) := by
        simpa [ts, tl] using hsplit_t.symm
      have hprod_lower : ((16 : ℝ) ^ (-(3 / 2) : ℝ)) ^ 17 ≤
          ∏ p ∈ ts, ((p : ℝ) ^ (-(3 / 2) : ℝ)) := by
        have hcard : ts.card ≤ 17 := by
          have hsub : ts ⊆ Finset.range 17 := by
            intro p hp
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
          have := Finset.card_le_card hsub
          simpa using this
        have hterm : ∀ p ∈ ts, ((16 : ℝ) ^ (-(3 / 2) : ℝ)) ≤
            (p : ℝ) ^ (-(3 / 2) : ℝ) := by
          intro p hp
          have hp16 : p ≤ 16 := by
            have := (Finset.mem_filter.mp hp).2
            omega
          have hp0 : (0 : ℝ) < (p : ℝ) := by
            have hpprime : Nat.Prime p :=
              Nat.prime_of_mem_primeFactors
                (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
            exact_mod_cast hpprime.pos
          have h16r : (p : ℝ) ≤ 16 := by exact_mod_cast hp16
          exact Real.rpow_le_rpow_of_nonpos hp0 h16r (by norm_num)
        have hprod_ge : (∏ _p ∈ ts, ((16 : ℝ) ^ (-(3 / 2) : ℝ))) ≤
            ∏ p ∈ ts, ((p : ℝ) ^ (-(3 / 2) : ℝ)) := by
          apply Finset.prod_le_prod₀
          · intro p hp
            exact Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 16) _
          · intro p hp
            exact hterm p hp
        have hc0 : (0 : ℝ) ≤ (16 : ℝ) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg (by norm_num) _
        have hc1 : (16 : ℝ) ^ (-(3 / 2) : ℝ) ≤ 1 := by
          have h16rpow : (1 : ℝ) ≤ (16 : ℝ) ^ (3 / 2 : ℝ) := by
            have h1 : (1 : ℝ) ^ (3 / 2 : ℝ) ≤ (16 : ℝ) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
            simpa using h1
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16)]
          exact inv_le_one_of_one_le₀ h16rpow
        calc ((16 : ℝ) ^ (-(3 / 2) : ℝ)) ^ 17
            ≤ ((16 : ℝ) ^ (-(3 / 2) : ℝ)) ^ ts.card :=
              pow_le_pow_of_le_one hc0 hc1 hcard
          _ = ∏ _p ∈ ts, ((16 : ℝ) ^ (-(3 / 2) : ℝ)) := by simp
          _ ≤ ∏ p ∈ ts, ((p : ℝ) ^ (-(3 / 2) : ℝ)) := hprod_ge
      have hsmall_fac : (∏ p ∈ ts, w p) ≤
          ((2 ^ 17 : ℝ) * ((16 ^ 17 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) *
            ∏ p ∈ ts, ((p : ℝ) ^ (-(3 / 2) : ℝ)) := by
        let C : ℝ := ((16 ^ 17 : ℕ) : ℝ) ^ (3 / 2 : ℝ)
        have hCpos : 0 < C := by positivity
        have hmulC : C * (((16 : ℝ) ^ (-(3 / 2) : ℝ)) ^ 17) = 1 := by
          dsimp [C]
          change (295147905179352825856 : ℝ) ^ (3 / 2 : ℝ) *
            ((16 : ℝ) ^ (-(3 / 2) : ℝ)) ^ 17 = 1
          have hbase : (295147905179352825856 : ℝ) = (16 : ℝ) ^ 17 := by norm_num
          rw [hbase]
          have hpow_eq : ((16 : ℝ) ^ 17) ^ (3 / 2 : ℝ) =
              ((16 : ℝ) ^ (3 / 2 : ℝ)) ^ 17 := by
            have hb : (0 : ℝ) ≤ 16 := by norm_num
            have hL : ((16 : ℝ) ^ 17) = (16 : ℝ) ^ (17 : ℝ) :=
              (Real.rpow_natCast (16 : ℝ) 17).symm
            have hR : ((16 : ℝ) ^ (3 / 2 : ℝ)) ^ 17 =
                ((16 : ℝ) ^ (3 / 2 : ℝ)) ^ (17 : ℝ) :=
              (Real.rpow_natCast ((16 : ℝ) ^ (3 / 2 : ℝ)) 17).symm
            rw [hL, hR]
            rw [← Real.rpow_mul hb (17 : ℝ) (3 / 2 : ℝ)]
            rw [← Real.rpow_mul hb (3 / 2 : ℝ) (17 : ℝ)]
            congr 1
            ring
          rw [hpow_eq, ← mul_pow]
          have h1 : (16 : ℝ) ^ (3 / 2 : ℝ) * (16 : ℝ) ^ (-(3 / 2) : ℝ) = 1 := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 16)]
            norm_num
          rw [h1, one_pow]
        have h2 := mul_le_mul_of_nonneg_left hprod_lower (le_of_lt hCpos)
        have hone : (1 : ℝ) ≤ C * ∏ p ∈ ts, ((p : ℝ) ^ (-(3 / 2) : ℝ)) := by
          rw [← hmulC]
          exact h2
        calc (∏ p ∈ ts, w p)
            ≤ (2 : ℝ) ^ 17 := hts
          _ = (2 : ℝ) ^ 17 * 1 := by rw [mul_one]
          _ ≤ (2 : ℝ) ^ 17 * (C * ∏ p ∈ ts, ((p : ℝ) ^ (-(3 / 2) : ℝ))) :=
              mul_le_mul_of_nonneg_left hone (by positivity)
          _ = ((2 ^ 17 : ℝ) * C) * ∏ p ∈ ts, ((p : ℝ) ^ (-(3 / 2) : ℝ)) := by ring
          _ = ((2 ^ 17 : ℝ) * ((16 ^ 17 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) *
              ∏ p ∈ ts, ((p : ℝ) ^ (-(3 / 2) : ℝ)) := by rfl
      have hprod_all_t : (∏ p ∈ t, w p) ≤
          ((2 ^ 17 : ℝ) * ((16 ^ 17 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) *
            ∏ p ∈ t, ((p : ℝ) ^ (-(3 / 2) : ℝ)) := by
        have hsplit_rhs : (∏ p ∈ t, ((p : ℝ) ^ (-(3 / 2) : ℝ))) =
            (∏ p ∈ ts, ((p : ℝ) ^ (-(3 / 2) : ℝ))) *
              (∏ p ∈ tl, ((p : ℝ) ^ (-(3 / 2) : ℝ))) := by
          rw [← Finset.prod_filter_mul_prod_filter_not t (fun p => p < 17) (fun p => (p : ℝ) ^ (-(3 / 2) : ℝ))]
        rw [hprod_t, hsplit_rhs]
        have htl_nonneg' : 0 ≤ ∏ p ∈ tl, ((p : ℝ) ^ (-(3 / 2) : ℝ)) := by
          apply Finset.prod_nonneg
          intro p hp
          exact Real.rpow_nonneg (Nat.cast_nonneg p) _
        calc (∏ p ∈ ts, w p) * (∏ p ∈ tl, w p)
            ≤ (((2 ^ 17 : ℝ) * ((16 ^ 17 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) *
                ∏ p ∈ ts, ((p : ℝ) ^ (-(3 / 2) : ℝ))) *
              (∏ p ∈ tl, ((p : ℝ) ^ (-(3 / 2) : ℝ))) := by
                apply mul_le_mul hsmall_fac htl (by
                  apply Finset.prod_nonneg
                  intro p hp
                  exact htl_nonneg p hp) (by positivity)
          _ = ((2 ^ 17 : ℝ) * ((16 ^ 17 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) *
              ((∏ p ∈ ts, ((p : ℝ) ^ (-(3 / 2) : ℝ))) *
                (∏ p ∈ tl, ((p : ℝ) ^ (-(3 / 2) : ℝ)))) := by ring
      simpa [ts, tl] using hprod_all_t
    -- relate q^{-3/2} * B to product over s/t
    have hqprod : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
      have h := Nat.prod_primeFactors_of_squarefree hsq
      calc (q : ℝ) = ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by exact_mod_cast h.symm
        _ = ∏ p ∈ q.primeFactors, (p : ℝ) := by push_cast; rfl
    have hqpow : (q : ℝ) ^ (-(3 / 2) : ℝ) =
        ∏ p ∈ q.primeFactors, ((p : ℝ) ^ (-(3 / 2) : ℝ)) := by
      rw [hqprod, Real.finsetProd_rpow]
      intro p hp
      exact Nat.cast_nonneg p
    have hBprod : (∏ p ∈ q.primeFactors,
        (if ((p : ℤ) ∣ r) then 4 * (p : ℝ) ^ (1 / 2 : ℝ) else 1)) =
        ∏ p ∈ s, (4 * (p : ℝ) ^ (1 / 2 : ℝ)) := by
      calc (∏ p ∈ q.primeFactors,
            (if ((p : ℤ) ∣ r) then 4 * (p : ℝ) ^ (1 / 2 : ℝ) else 1))
          = (∏ p ∈ q.primeFactors,
              (if ((p : ℤ) ∣ r) then 4 * (p : ℝ) ^ (1 / 2 : ℝ) else 1)) := rfl
        _ = (∏ p ∈ s, (4 * (p : ℝ) ^ (1 / 2 : ℝ))) *
              (∏ p ∈ t, (1 : ℝ)) := by
            rw [← Finset.prod_filter_mul_prod_filter_not q.primeFactors
              (fun p : ℕ => ((p : ℤ) ∣ r)) (fun p => if ((p : ℤ) ∣ r) then 4 * (p : ℝ) ^ (1 / 2 : ℝ) else 1)]
            congr 1
            · change (∏ p ∈ q.primeFactors.filter (fun p : ℕ => ((p : ℤ) ∣ r)),
                  (if ((p : ℤ) ∣ r) then 4 * (p : ℝ) ^ (1 / 2 : ℝ) else 1)) = _
              apply Finset.prod_congr rfl
              intro p hp
              have hpdiv : ((p : ℤ) ∣ r) := (Finset.mem_filter.mp hp).2
              simp [hpdiv]
            · change (∏ p ∈ q.primeFactors.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ r)),
                  (if ((p : ℤ) ∣ r) then 4 * (p : ℝ) ^ (1 / 2 : ℝ) else 1)) = _
              apply Finset.prod_congr rfl
              intro p hp
              have hnot : ¬ ((p : ℤ) ∣ r) := (Finset.mem_filter.mp hp).2
              simp [hnot]
        _ = ∏ p ∈ s, (4 * (p : ℝ) ^ (1 / 2 : ℝ)) := by simp
    have hprod_combine : (∏ p ∈ q.primeFactors, ((p : ℝ) ^ (-(3 / 2) : ℝ))) *
        (∏ p ∈ q.primeFactors,
          (if ((p : ℤ) ∣ r) then 4 * (p : ℝ) ^ (1 / 2 : ℝ) else 1)) =
        (∏ p ∈ s, ((4 : ℝ) / (p : ℝ))) *
          (∏ p ∈ t, ((p : ℝ) ^ (-(3 / 2) : ℝ))) := by
      rw [hBprod]
      have hpow_split : (∏ p ∈ q.primeFactors, ((p : ℝ) ^ (-(3 / 2) : ℝ))) =
          (∏ p ∈ s, ((p : ℝ) ^ (-(3 / 2) : ℝ))) *
            (∏ p ∈ t, ((p : ℝ) ^ (-(3 / 2) : ℝ))) := by
        rw [← Finset.prod_filter_mul_prod_filter_not q.primeFactors
          (fun p : ℕ => ((p : ℤ) ∣ r)) (fun p => (p : ℝ) ^ (-(3 / 2) : ℝ))]
      calc (∏ p ∈ q.primeFactors, ((p : ℝ) ^ (-(3 / 2) : ℝ))) *
            (∏ p ∈ s, (4 * (p : ℝ) ^ (1 / 2 : ℝ)))
          = ((∏ p ∈ s, ((p : ℝ) ^ (-(3 / 2) : ℝ))) *
              (∏ p ∈ t, ((p : ℝ) ^ (-(3 / 2) : ℝ)))) *
              (∏ p ∈ s, (4 * (p : ℝ) ^ (1 / 2 : ℝ))) := by rw [hpow_split]
        _ = ((∏ p ∈ s, ((p : ℝ) ^ (-(3 / 2) : ℝ))) *
              (∏ p ∈ s, (4 * (p : ℝ) ^ (1 / 2 : ℝ)))) *
              (∏ p ∈ t, ((p : ℝ) ^ (-(3 / 2) : ℝ))) := by ring
        _ = (∏ p ∈ s, ((p : ℝ) ^ (-(3 / 2) : ℝ) *
              (4 * (p : ℝ) ^ (1 / 2 : ℝ)))) *
              (∏ p ∈ t, ((p : ℝ) ^ (-(3 / 2) : ℝ))) := by
            rw [← Finset.prod_mul_distrib]
        _ = (∏ p ∈ s, ((4 : ℝ) / (p : ℝ))) *
              (∏ p ∈ t, ((p : ℝ) ^ (-(3 / 2) : ℝ))) := by
            congr 1
            apply Finset.prod_congr rfl
            intro p hp
            have hpdiv : ((p : ℤ) ∣ r) := (Finset.mem_filter.mp hp).2
            have hpprime : Nat.Prime p :=
              Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
            have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
            have h := four_mul_sqrt_mul_rpow_neg_three_half_h8w3p hp0
            linear_combination h
    calc ‖singularCoefficient r q‖
        ≤ (∏ p ∈ s, w p) * (∏ p ∈ t, w p) := by rw [← hprod_w]; exact hprodle
      _ ≤ (∏ p ∈ s, ((4 : ℝ) / (p : ℝ))) *
            (((2 ^ 17 : ℝ) * ((16 ^ 17 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) *
              ∏ p ∈ t, ((p : ℝ) ^ (-(3 / 2) : ℝ))) := by
          apply mul_le_mul hsmall hminor
          · exact Finset.prod_nonneg (fun p hp =>
              hw_nonneg p (Finset.mem_filter.mp hp).1)
          · positivity
      _ = ((2 ^ 17 : ℝ) * ((16 ^ 17 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) *
            ((∏ p ∈ q.primeFactors, ((p : ℝ) ^ (-(3 / 2) : ℝ))) *
              ∏ p ∈ q.primeFactors,
                (if ((p : ℤ) ∣ r) then 4 * (p : ℝ) ^ (1 / 2 : ℝ) else 1)) := by
          rw [hprod_combine]
          ring
      _ = ((2 ^ 17 : ℝ) * ((16 ^ 17 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) *
            (q : ℝ) ^ (-(3 / 2) : ℝ) *
            ∏ p ∈ q.primeFactors,
              (if ((p : ℤ) ∣ r) then 4 * (p : ℝ) ^ (1 / 2 : ℝ) else 1) := by
          rw [hqpow]; ring
  · rw [coeff_eq_zero_of_not_squarefree_h8w3p r hsq, norm_zero]
    apply mul_nonneg
    · apply mul_nonneg (by positivity)
      exact Real.rpow_nonneg (Nat.cast_nonneg q) _
    · apply Finset.prod_nonneg
      intro p hp
      split_ifs
      · positivity
      · norm_num

private theorem rpow_weight_eq_A_e_h8w3p (r : ℤ) {q : ℕ} (hq : Squarefree q) :
    (q : ℝ) ^ (-(3 / 2) : ℝ) *
      (∏ p ∈ q.primeFactors,
        (if ((p : ℤ) ∣ r) then 4 * (p : ℝ) ^ (1 / 2 : ℝ) else 1)) =
    (∏ p ∈ q.primeFactors.filter (fun p : ℕ => ((p : ℤ) ∣ r)),
        (4 : ℝ) / (p : ℝ)) *
      ((((q.primeFactors.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ r))).prod id : ℕ)) : ℝ) ^
        (-(3 / 2) : ℝ) := by
  classical
  let s := q.primeFactors.filter (fun p : ℕ => ((p : ℤ) ∣ r))
  let t := q.primeFactors.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ r))
  have hqprod : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
    have h := Nat.prod_primeFactors_of_squarefree hq
    calc (q : ℝ) = ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by exact_mod_cast h.symm
      _ = ∏ p ∈ q.primeFactors, (p : ℝ) := by push_cast; rfl
  have hqpow : (q : ℝ) ^ (-(3 / 2) : ℝ) =
      ∏ p ∈ q.primeFactors, ((p : ℝ) ^ (-(3 / 2) : ℝ)) := by
    rw [hqprod, Real.finsetProd_rpow]
    intro p hp
    exact Nat.cast_nonneg p
  have hBprod : (∏ p ∈ q.primeFactors,
      (if ((p : ℤ) ∣ r) then 4 * (p : ℝ) ^ (1 / 2 : ℝ) else 1)) =
      ∏ p ∈ s, (4 * (p : ℝ) ^ (1 / 2 : ℝ)) := by
    have hsplitB := Finset.prod_filter_mul_prod_filter_not q.primeFactors
      (fun p : ℕ => ((p : ℤ) ∣ r))
      (fun p => if ((p : ℤ) ∣ r) then 4 * (p : ℝ) ^ (1 / 2 : ℝ) else 1)
    have h1 : (∏ p ∈ s,
        (if ((p : ℤ) ∣ r) then 4 * (p : ℝ) ^ (1 / 2 : ℝ) else 1)) =
        ∏ p ∈ s, (4 * (p : ℝ) ^ (1 / 2 : ℝ)) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hpdiv : ((p : ℤ) ∣ r) := (Finset.mem_filter.mp hp).2
      simp [hpdiv]
    have h2 : (∏ p ∈ t,
        (if ((p : ℤ) ∣ r) then 4 * (p : ℝ) ^ (1 / 2 : ℝ) else 1)) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      have hnot : ¬ ((p : ℤ) ∣ r) := (Finset.mem_filter.mp hp).2
      simp [hnot]
    rw [← hsplitB]
    simp only [s, t]
    rw [show (∏ p ∈ q.primeFactors.filter (fun p : ℕ => ((p : ℤ) ∣ r)),
          (if ((p : ℤ) ∣ r) then 4 * (p : ℝ) ^ (1 / 2 : ℝ) else 1)) = _ from h1]
    rw [h2, mul_one]
  have hpow_split : (∏ p ∈ q.primeFactors, ((p : ℝ) ^ (-(3 / 2) : ℝ))) =
      (∏ p ∈ s, ((p : ℝ) ^ (-(3 / 2) : ℝ))) *
        (∏ p ∈ t, ((p : ℝ) ^ (-(3 / 2) : ℝ))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not q.primeFactors
      (fun p : ℕ => ((p : ℤ) ∣ r)) (fun p => (p : ℝ) ^ (-(3 / 2) : ℝ))]
  have hcombine : (∏ p ∈ q.primeFactors, ((p : ℝ) ^ (-(3 / 2) : ℝ))) *
      (∏ p ∈ q.primeFactors,
        (if ((p : ℤ) ∣ r) then 4 * (p : ℝ) ^ (1 / 2 : ℝ) else 1)) =
      (∏ p ∈ s, ((4 : ℝ) / (p : ℝ))) *
        (∏ p ∈ t, ((p : ℝ) ^ (-(3 / 2) : ℝ))) := by
    rw [hBprod]
    calc (∏ p ∈ q.primeFactors, ((p : ℝ) ^ (-(3 / 2) : ℝ))) *
          (∏ p ∈ s, (4 * (p : ℝ) ^ (1 / 2 : ℝ)))
        = ((∏ p ∈ s, ((p : ℝ) ^ (-(3 / 2) : ℝ))) *
            (∏ p ∈ t, ((p : ℝ) ^ (-(3 / 2) : ℝ)))) *
            (∏ p ∈ s, (4 * (p : ℝ) ^ (1 / 2 : ℝ))) := by rw [hpow_split]
      _ = ((∏ p ∈ s, ((p : ℝ) ^ (-(3 / 2) : ℝ))) *
            (∏ p ∈ s, (4 * (p : ℝ) ^ (1 / 2 : ℝ)))) *
            (∏ p ∈ t, ((p : ℝ) ^ (-(3 / 2) : ℝ))) := by ring
      _ = (∏ p ∈ s, ((p : ℝ) ^ (-(3 / 2) : ℝ) *
            (4 * (p : ℝ) ^ (1 / 2 : ℝ)))) *
            (∏ p ∈ t, ((p : ℝ) ^ (-(3 / 2) : ℝ))) := by
          rw [← Finset.prod_mul_distrib]
      _ = (∏ p ∈ s, ((4 : ℝ) / (p : ℝ))) *
            (∏ p ∈ t, ((p : ℝ) ^ (-(3 / 2) : ℝ))) := by
          congr 1
          apply Finset.prod_congr rfl
          intro p hp
          have hpprime : Nat.Prime p :=
            Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
          have h := four_mul_sqrt_mul_rpow_neg_three_half_h8w3p hp0
          linear_combination h
  have ht_cast : (((t.prod id : ℕ)) : ℝ) =
      ∏ p ∈ t, (p : ℝ) := by push_cast; rfl
  have ht_rpow : (((t.prod id : ℕ)) : ℝ) ^ (-(3 / 2) : ℝ) =
      ∏ p ∈ t, ((p : ℝ) ^ (-(3 / 2) : ℝ)) := by
    rw [ht_cast, Real.finsetProd_rpow]
    intro p hp
    exact Nat.cast_nonneg p
  rw [hqpow, hcombine]
  simp only [s, t]
  rw [ht_rpow]

private theorem singularCoeff_sum_tail_h8w3p (r : ℤ) (hr0 : r ≠ 0) (E : Finset ℕ)
    {X : ℝ} (hX : 0 < X) (hE : ∀ q ∈ E, X ≤ (q : ℝ)) :
    (∑ q ∈ E, ‖singularCoefficient r q‖) ≤
      ((2 ^ 17 : ℝ) * ((16 ^ 17 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) *
        ((3 * (5 ^ 256 : ℝ)) * (((r.natAbs : ℝ) + 1) ^ (1 / 24 : ℝ))) /
        Real.sqrt X := by
  classical
  let C0 : ℝ := (2 ^ 17 : ℝ) * ((16 ^ 17 : ℕ) : ℝ) ^ (3 / 2 : ℝ)
  let C1 : ℝ := (5 ^ 256 : ℝ)
  let R : ℕ := r.natAbs
  have hR0 : R ≠ 0 := by
    dsimp [R]
    exact Int.natAbs_ne_zero.mpr hr0
  let sOf : ℕ → Finset ℕ := fun q =>
    q.primeFactors.filter (fun p : ℕ => ((p : ℤ) ∣ r))
  let tOf : ℕ → Finset ℕ := fun q =>
    q.primeFactors.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ r))
  let eOf : ℕ → ℕ := fun q => (tOf q).prod id
  let A : Finset ℕ → ℝ := fun s => ∏ p ∈ s, (4 : ℝ) / (p : ℝ)
  let Esq : Finset ℕ := E.filter (fun q : ℕ => Squarefree q)
  let divs : Finset (Finset ℕ) := R.primeFactors.powerset
  -- remove non-squarefree terms
  have hEsq_eq : (∑ q ∈ Esq, ‖singularCoefficient r q‖) =
      ∑ q ∈ E, ‖singularCoefficient r q‖ := by
    apply Finset.sum_subset
    · intro q hq
      exact (Finset.mem_filter.mp hq).1
    · intro q hqE hqnot
      have hnotsq : ¬ Squarefree q := by
        intro hsq
        exact hqnot (Finset.mem_filter.mpr ⟨hqE, hsq⟩)
      rw [coeff_eq_zero_of_not_squarefree_h8w3p r hnotsq, norm_zero]
  -- subset map
  have hmap : ∀ q ∈ Esq, sOf q ∈ divs := by
    intro q hq
    have hqsq : Squarefree q := (Finset.mem_filter.mp hq).2
    apply Finset.mem_powerset.mpr
    intro p hp
    have hpq : p ∈ q.primeFactors := (Finset.mem_filter.mp hp).1
    have hpdiv : (p : ℤ) ∣ r := (Finset.mem_filter.mp hp).2
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hpq
    exact Nat.mem_primeFactors.mpr
      ⟨hpprime, Int.natCast_dvd_natCast.1 (Int.dvd_natAbs.2 hpdiv), hR0⟩
  -- pointwise bound
  have hpt : ∀ q ∈ Esq, ‖singularCoefficient r q‖ ≤ C0 * (A (sOf q) * (eOf q : ℝ) ^ (-(3 / 2) : ℝ)) := by
    intro q hq
    have hqsq : Squarefree q := (Finset.mem_filter.mp hq).2
    have hp := coeff_norm_le_rpow_weight_h8w3p r q
    rw [mul_assoc] at hp
    rw [rpow_weight_eq_A_e_h8w3p r hqsq] at hp
    simpa [C0, A, eOf, sOf, tOf] using hp
  have hsum_le : (∑ q ∈ Esq, ‖singularCoefficient r q‖) ≤
      C0 * ∑ q ∈ Esq, A (sOf q) * (eOf q : ℝ) ^ (-(3 / 2) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    exact hpt q hq
  -- fiberwise
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Esq) (t := divs)
    (g := sOf) (f := fun q => A (sOf q) * (eOf q : ℝ) ^ (-(3 / 2) : ℝ)) hmap
  -- bound fiber sums
  have hfiber_le : ∀ s ∈ divs,
      (∑ q ∈ Esq.filter (fun q => sOf q = s),
          A (sOf q) * (eOf q : ℝ) ^ (-(3 / 2) : ℝ)) ≤
        A s * (3 * Real.sqrt ((s.prod id : ℕ) : ℝ)) / Real.sqrt X := by
    intro s hs
    let d : ℕ := s.prod id
    let fiber := Esq.filter (fun q => sOf q = s)
    have hdpos : 0 < d := by
      dsimp [d]
      apply Finset.prod_pos
      intro p hp
      have hpR : p ∈ R.primeFactors := Finset.mem_powerset.mp hs hp
      exact (Nat.prime_of_mem_primeFactors hpR).pos
    have hdposR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
    have hsub : fiber ⊆ Esq := by
      intro q hq; exact (Finset.mem_filter.mp hq).1
    have hA_nonneg : 0 ≤ A s := by
      dsimp [A]
      apply Finset.prod_nonneg
      intro p hp
      have hpR : p ∈ R.primeFactors := Finset.mem_powerset.mp hs hp
      have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hpR
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
      positivity
    have hf_nonneg : ∀ q ∈ fiber, 0 ≤ A (sOf q) * (eOf q : ℝ) ^ (-(3 / 2) : ℝ) := by
      intro q hq
      have hqE : q ∈ Esq := (Finset.mem_filter.mp hq).1
      have hss : sOf q = s := (Finset.mem_filter.mp hq).2
      rw [hss]
      apply mul_nonneg hA_nonneg
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    -- each q fiber: q = d * eOf q
    have hqde : ∀ q ∈ fiber, q = d * eOf q := by
      intro q hq
      have hqEsq : q ∈ Esq := (Finset.mem_filter.mp hq).1
      have hqsq : Squarefree q := (Finset.mem_filter.mp hqEsq).2
      have hss : sOf q = s := (Finset.mem_filter.mp hq).2
      have hp1 := Nat.prod_primeFactors_of_squarefree hqsq
      have hp2 := Finset.prod_filter_mul_prod_filter_not q.primeFactors
        (fun p : ℕ => ((p : ℤ) ∣ r)) (fun p => p)
      have hprod_eq : q = (sOf q).prod id * (tOf q).prod id := by
        calc q = ∏ p ∈ q.primeFactors, p := hp1.symm
          _ = (∏ p ∈ q.primeFactors.filter (fun p : ℕ => ((p : ℤ) ∣ r)), p) *
              (∏ p ∈ q.primeFactors.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ r)), p) :=
                hp2.symm
      simpa [d, eOf, sOf, tOf, hss] using hprod_eq
    have hepos : ∀ q ∈ fiber, 0 < eOf q := by
      intro q hq
      have hqpos : 0 < q := by
        have hqE : q ∈ E := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        have hqX := hE q hqE
        have : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le hX hqX
        exact_mod_cast this
      by_contra hzero
      have he0 : eOf q = 0 := Nat.eq_zero_of_not_pos hzero
      have := hqde q hq
      rw [he0, mul_zero] at this
      omega
    have heX : ∀ q ∈ fiber, X / (d : ℝ) ≤ (eOf q : ℝ) := by
      intro q hq
      have hqE : q ∈ E := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have hqge := hE q hqE
      have hde : (q : ℝ) = (d : ℝ) * (eOf q : ℝ) := by
        have := hqde q hq
        have hcast : (q : ℝ) = ((d * eOf q : ℕ) : ℝ) := by exact_mod_cast this
        simpa using hcast
      rw [div_le_iff₀ hdposR, mul_comm]
      rwa [← hde]
    have hinj : Set.InjOn eOf (↑fiber : Set ℕ) := by
      intro q1 hq1 q2 hq2 heq
      have h1 := hqde q1 hq1
      have h2 := hqde q2 hq2
      calc q1 = d * eOf q1 := h1
        _ = d * eOf q2 := by rw [heq]
        _ = q2 := h2.symm
    have hXdiv : 0 < X / (d : ℝ) := div_pos hX hdposR
    have himgE : ∀ e ∈ fiber.image eOf, X / (d : ℝ) ≤ (e : ℝ) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨q, hq, rfl⟩
      exact heX q hq
    have hsum_fiber : (∑ q ∈ fiber, (eOf q : ℝ) ^ (-(3 / 2) : ℝ)) =
        ∑ e ∈ fiber.image eOf, (e : ℝ) ^ (-(3 / 2) : ℝ) := by
      exact (Finset.sum_image (f := fun e : ℕ => (e : ℝ) ^ (-(3 / 2) : ℝ))
        (g := eOf) hinj).symm
    have htail_img := sum_rpow_neg_three_half_tail_h8w3p (fiber.image eOf) hXdiv himgE
    have hfiber_rewrite : (∑ q ∈ fiber,
        A (sOf q) * (eOf q : ℝ) ^ (-(3 / 2) : ℝ)) =
        A s * ∑ q ∈ fiber, (eOf q : ℝ) ^ (-(3 / 2) : ℝ) := by
      have hcongr : (∑ q ∈ fiber,
          A (sOf q) * (eOf q : ℝ) ^ (-(3 / 2) : ℝ)) =
          ∑ q ∈ fiber, A s * (eOf q : ℝ) ^ (-(3 / 2) : ℝ) := by
        apply Finset.sum_congr rfl
        intro q hq
        have hss : sOf q = s := (Finset.mem_filter.mp hq).2
        rw [hss]
      rw [hcongr, Finset.mul_sum]
    have hsqrt_eq : 3 / Real.sqrt (X / (d : ℝ)) =
        3 * Real.sqrt (d : ℝ) / Real.sqrt X := by
      rw [Real.sqrt_div hX.le]
      have hsX : Real.sqrt X ≠ 0 := Real.sqrt_ne_zero'.mpr hX
      have hsd : Real.sqrt (d : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hdposR
      field_simp [hsX, hsd]
    rw [hfiber_rewrite]
    calc A s * (∑ q ∈ fiber, (eOf q : ℝ) ^ (-(3 / 2) : ℝ))
        = A s * (∑ e ∈ fiber.image eOf, (e : ℝ) ^ (-(3 / 2) : ℝ)) := by
          rw [hsum_fiber]
      _ ≤ A s * (3 / Real.sqrt (X / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left htail_img hA_nonneg
      _ = A s * (3 * Real.sqrt (d : ℝ) / Real.sqrt X) := by rw [hsqrt_eq]
      _ = A s * (3 * Real.sqrt ((s.prod id : ℕ) : ℝ)) / Real.sqrt X := by
          simp [d]; ring
  -- sum over divs
  have hsum_div : (∑ s ∈ divs,
        A s * (3 * Real.sqrt ((s.prod id : ℕ) : ℝ)) / Real.sqrt X) ≤
      (3 * C1 * ((R : ℝ) + 1) ^ (1 / 24 : ℝ)) / Real.sqrt X := by
    have hfactor : (∑ s ∈ divs,
          A s * (3 * Real.sqrt ((s.prod id : ℕ) : ℝ)) / Real.sqrt X) =
        (3 / Real.sqrt X) * ∑ s ∈ divs, A s * Real.sqrt ((s.prod id : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      ring
    rw [hfactor]
    have hbinom : (∑ s ∈ divs, A s * Real.sqrt ((s.prod id : ℕ) : ℝ)) =
        ∏ p ∈ R.primeFactors, (1 + (4 : ℝ) / Real.sqrt (p : ℝ)) := by
      have hsum_prod : (∑ s ∈ divs, A s * Real.sqrt ((s.prod id : ℕ) : ℝ)) =
          ∑ s ∈ divs, ∏ p ∈ s, ((4 : ℝ) / Real.sqrt (p : ℝ)) := by
        apply Finset.sum_congr rfl
        intro s hs
        have hsprime : ∀ p ∈ s, p.Prime := by
          intro p hp
          have hpR : p ∈ R.primeFactors := Finset.mem_powerset.mp hs hp
          exact Nat.prime_of_mem_primeFactors hpR
        have hs_nonneg : ∀ p ∈ s, 0 ≤ (p : ℝ) := by
          intro p hp; exact Nat.cast_nonneg p
        have hsqrtprod : Real.sqrt ((s.prod id : ℕ) : ℝ) =
            ∏ p ∈ s, Real.sqrt (p : ℝ) := by
          have hcast : ((s.prod id : ℕ) : ℝ) = ∏ p ∈ s, (p : ℝ) := by push_cast; rfl
          rw [hcast, Real.sqrt_prod s hs_nonneg]
        dsimp [A]
        rw [hsqrtprod, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro p hp
        have hp0 : (0 : ℝ) < (p : ℝ) := by
          have := hsprime p hp
          exact_mod_cast this.pos
        have hspos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
        have hspsq : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt hp0.le
        field_simp [hp0.ne', hspos.ne']
        nlinarith [hspsq]
      rw [hsum_prod]
      have hpa := Finset.prod_add (f := fun p : ℕ => (4 : ℝ) / Real.sqrt (p : ℝ))
        (g := fun _ : ℕ => (1 : ℝ)) (s := R.primeFactors)
      have hpa_simp : (∏ p ∈ R.primeFactors, ((4 : ℝ) / Real.sqrt (p : ℝ) + 1)) =
          ∑ s ∈ divs, ∏ p ∈ s, ((4 : ℝ) / Real.sqrt (p : ℝ)) := by
        rw [hpa]
        simp only [Finset.prod_const_one, mul_one]
        rfl
      have hpa_order : (∏ p ∈ R.primeFactors, (1 + (4 : ℝ) / Real.sqrt (p : ℝ))) =
          ∏ p ∈ R.primeFactors, ((4 : ℝ) / Real.sqrt (p : ℝ) + 1) := by
        apply Finset.prod_congr rfl
        intro p hp
        ring
      exact hpa_simp.symm.trans hpa_order.symm
    have hweight := prime_factors_weight_le_h8w3p R
    -- hweight: prod (1 + 4/sqrt p) ≤ 5^256 * (R+1)^(1/24)
    have hRnonneg : (0 : ℝ) ≤ 3 / Real.sqrt X := by positivity
    calc (3 / Real.sqrt X) * (∑ s ∈ divs, A s * Real.sqrt ((s.prod id : ℕ) : ℝ))
        = (3 / Real.sqrt X) *
            ∏ p ∈ R.primeFactors, (1 + (4 : ℝ) / Real.sqrt (p : ℝ)) := by rw [hbinom]
      _ ≤ (3 / Real.sqrt X) * (C1 * ((R : ℝ) + 1) ^ (1 / 24 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hRnonneg
          simpa [C1] using hweight
      _ = (3 * C1 * ((R : ℝ) + 1) ^ (1 / 24 : ℝ)) / Real.sqrt X := by ring
  calc (∑ q ∈ E, ‖singularCoefficient r q‖)
      = ∑ q ∈ Esq, ‖singularCoefficient r q‖ := hEsq_eq.symm
    _ ≤ C0 * ∑ q ∈ Esq, A (sOf q) * (eOf q : ℝ) ^ (-(3 / 2) : ℝ) := hsum_le
    _ = C0 * ∑ s ∈ divs,
          (∑ q ∈ Esq.filter (fun q => sOf q = s),
            A (sOf q) * (eOf q : ℝ) ^ (-(3 / 2) : ℝ)) := by rw [hfib]
    _ ≤ C0 * ∑ s ∈ divs,
          A s * (3 * Real.sqrt ((s.prod id : ℕ) : ℝ)) / Real.sqrt X := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro s hs
        exact hfiber_le s hs
    _ ≤ C0 * ((3 * C1 * ((R : ℝ) + 1) ^ (1 / 24 : ℝ)) / Real.sqrt X) := by
        apply mul_le_mul_of_nonneg_left hsum_div (by positivity)
    _ = ((2 ^ 17 : ℝ) * ((16 ^ 17 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) *
          ((3 * (5 ^ 256 : ℝ)) * (((r.natAbs : ℝ) + 1) ^ (1 / 24 : ℝ))) /
          Real.sqrt X := by
        dsimp [C0, C1, R]
        ring

private theorem sum_range_sub_range_h8w3p (f : ℕ → ℂ) {K n : ℕ} (h : K + 1 ≤ n + 1) :
    (∑ q ∈ Finset.range (n + 1), f q) - (∑ q ∈ Finset.range (K + 1), f q) =
      ∑ q ∈ Finset.Ico (K + 1) (n + 1), f q := by
  classical
  have hsub : Finset.range (K + 1) ⊆ Finset.range (n + 1) := by
    intro q hq
    simp only [Finset.mem_range] at hq ⊢
    omega
  have hdiff := Finset.sum_sdiff hsub (f := f)
  have hset : Finset.range (n + 1) \ Finset.range (K + 1) =
      Finset.Ico (K + 1) (n + 1) := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hset] at hdiff
  rw [← hdiff]
  ring

private theorem eventually_loglog_bound_h8w3p :
    ∃ N₀ : ℕ, ∀ x : ℝ, (N₀ : ℝ) ≤ x →
      1 < Real.log x ∧ 0 < Real.log (Real.log x) ∧
        Real.log (Real.log x) ≤ x ^ (1 / 48 : ℝ) := by
  obtain ⟨N1, hN1⟩ := loglog_sq_le_log (1 : ℝ) one_pos
  have hlittle := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 24 by norm_num)
  have hbound := hlittle.bound (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hbound
  have hlogev : ∀ᶠ x : ℝ in Filter.atTop, (1 : ℝ) < Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop 1)
  obtain ⟨N3, hN3⟩ := Filter.eventually_atTop.mp hlogev
  let M : ℝ := max (max N1 N2) (max N3 16)
  refine ⟨Nat.ceil M, ?_⟩
  intro x hx
  have hMx : M ≤ x := (Nat.le_ceil M).trans hx
  have hx1 : N1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hMx
  have hx2 : N2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hMx
  have hx3 : N3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hMx
  have hx16 : (16 : ℝ) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hMx
  have hxpos : 0 < x := by linarith
  have hlog := hN3 x hx3
  have hlogpos : 0 < Real.log x := by linarith
  have hll_pos : 0 < Real.log (Real.log x) := Real.log_pos hlog
  have hll_nonneg : 0 ≤ Real.log (Real.log x) := le_of_lt hll_pos
  have hb := hN2 x hx2
  have hb' : Real.log x ≤ x ^ (1 / 24 : ℝ) := by
    have h1 : Real.log x ≤ ‖x ^ (1 / 24 : ℝ)‖ := by
      have hn1 : ‖Real.log x‖ = Real.log x := Real.norm_of_nonneg hlogpos.le
      simpa [hn1] using hb
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hxpos.le _)] at h1
    exact h1
  have hsq0 := hN1 x hx1
  have hsq' : (Real.log (Real.log x)) ^ 2 ≤ x ^ (1 / 24 : ℝ) := by
    simp only [one_mul] at hsq0
    exact hsq0.trans hb'
  have h48sq : (x ^ (1 / 48 : ℝ)) ^ 2 = x ^ (1 / 24 : ℝ) := by
    calc (x ^ (1 / 48 : ℝ)) ^ 2
        = (x ^ (1 / 48 : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = x ^ ((1 / 48 : ℝ) * 2) := (Real.rpow_mul hxpos.le (1 / 48 : ℝ) (2 : ℝ)).symm
      _ = x ^ (1 / 24 : ℝ) := by congr 1; norm_num
  have hll_le : Real.log (Real.log x) ≤ x ^ (1 / 48 : ℝ) := by
    have hsq2 : (Real.log (Real.log x)) ^ 2 ≤ (x ^ (1 / 48 : ℝ)) ^ 2 := by
      rw [h48sq]
      exact hsq'
    have h48nonneg : 0 ≤ x ^ (1 / 48 : ℝ) := Real.rpow_nonneg hxpos.le _
    nlinarith
  exact ⟨hlog, hll_pos, hll_le⟩

private theorem eventual_leaf_n1_h8w3p (C : ℝ) (hC : 1 < C) :
    ∃ N₀ : ℕ, ∀ n n₁ : ℕ, N₀ ≤ n → n ≤ n₁ → (n₁ : ℝ) ≤ C * n →
      164 * C ≤ Real.log n₁ ∧ 0 < Real.log (Real.log n₁) ∧
        Real.log (Real.log n₁) ≤ C ^ (1 / 48 : ℝ) * (n : ℝ) ^ (1 / 48 : ℝ) := by
  obtain ⟨N1, hN1⟩ := eventually_loglog_bound_h8w3p
  have hlogev : ∀ᶠ x : ℝ in Filter.atTop, 164 * C ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (164 * C))
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hlogev
  let M : ℝ := max (N1 : ℝ) (max N2 16)
  refine ⟨max (Nat.ceil M) 16, ?_⟩
  intro n n₁ hn hle hratio
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
  have hMn : M ≤ (n : ℝ) := by
    have h1 : (Nat.ceil M : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) hn
    exact (Nat.le_ceil M).trans h1
  have hnN1 : (N1 : ℝ) ≤ (n : ℝ) := le_trans (le_max_left _ _) hMn
  have hnN2 : N2 ≤ (n : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hMn
  have hn1N1 : (N1 : ℝ) ≤ (n₁ : ℝ) :=
    le_trans hnN1 (by exact_mod_cast hle)
  have hn1N2 : N2 ≤ (n₁ : ℝ) :=
    le_trans hnN2 (by exact_mod_cast hle)
  have hlogC := hN2 (n₁ : ℝ) hn1N2
  obtain ⟨hlog1, hllpos, hllle⟩ := hN1 (n₁ : ℝ) hn1N1
  have hn1pow : (n₁ : ℝ) ^ (1 / 48 : ℝ) ≤
      C ^ (1 / 48 : ℝ) * (n : ℝ) ^ (1 / 48 : ℝ) := by
    calc (n₁ : ℝ) ^ (1 / 48 : ℝ)
        ≤ (C * (n : ℝ)) ^ (1 / 48 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hratio (by norm_num)
      _ = C ^ (1 / 48 : ℝ) * (n : ℝ) ^ (1 / 48 : ℝ) :=
          Real.mul_rpow (le_of_lt (by linarith : (0 : ℝ) < C)) (Nat.cast_nonneg n)
  exact ⟨hlogC, hllpos, hllle.trans hn1pow⟩

private theorem exists_const_mul_rpow_le_h8w3p {a b K : ℝ} (hK : 0 < K) (hab : a < b) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have hdiff : 0 < b - a := sub_pos.mpr hab
  have ht : Filter.Tendsto (fun x : ℝ => x ^ (b - a)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hdiff
  have hev : ∀ᶠ x : ℝ in Filter.atTop, K ≤ x ^ (b - a) :=
    ht.eventually (Filter.eventually_ge_atTop K)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max (Nat.ceil M) 1, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hMn : M ≤ (n : ℝ) := by
    have h1 : (Nat.ceil M : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) hn
    exact (Nat.le_ceil M).trans h1
  have hnb := hM (n : ℝ) hMn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn1
  calc K * (n : ℝ) ^ a
      ≤ (n : ℝ) ^ (b - a) * (n : ℝ) ^ a :=
        mul_le_mul_of_nonneg_right hnb (Real.rpow_nonneg hnpos.le _)
    _ = (n : ℝ) ^ ((b - a) + a) := (Real.rpow_add hnpos (b - a) a).symm
    _ = (n : ℝ) ^ b := by congr 1; ring

/-- LEAF: Step one of the major arc evaluation, assembly of the local main
integrals over the distinct major arcs. For parameters C above one and a
positive tolerance eta, beyond some point the one dimensional major arc
integral differs by at most a quarter of the target tolerance from the finite
sum over reduced fractions with denominator at most the arc numerator bound
arcP n of the local phase integral, each local phase integral built from the
two explicit cutoff integrals for primes and prime squares and the residual
phase. -/
theorem majorIntegral_localMain_approx (C η : ℝ) (hC : 1 < C) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ n₁ n : ℕ, N₀ ≤ n → n ≤ n₁ → (n₁ : ℝ) ≤ C * n →
      ∀ m : ℤ, (n : ℝ) - 82 * ((n₁ : ℝ) / Real.log n₁) ≤ m → m ≤ (n : ℤ) →
        ‖majorIntegral n₁ n m -
          (∑ q ∈ Finset.Icc 1 ⌊arcP n⌋₊,
            ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              (residueSum q a 1 * residueSum q a 2 ^ 2 *
                  e (-(a : ℝ) * (m : ℝ) / q) / (Nat.totient q : ℂ) ^ 3) *
                ∫ β in Set.Icc (-(1 / ((q : ℝ) * arcQ n₁ n)))
                    (1 / ((q : ℝ) * arcQ n₁ n)),
                  (∫ t in Set.Icc (cutoff n₁ n) (n : ℝ), e (β * t)) *
                    (∫ t in Set.Icc (Real.sqrt (cutoff n₁ n))
                        (Real.sqrt (n : ℝ)), e (β * t ^ 2)) ^ 2 *
                    e (-(β * (m : ℝ))))‖ ≤ η / 4 * n / Real.log (Real.log n₁) := by
  sorry
private theorem sum_local_phase_eq_singularCoefficient_k7q2 (q : ℕ) (m : ℤ) (J : ℂ) :
    (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
      (residueSum q a 1 * residueSum q a 2 ^ 2 *
        e (-(a : ℝ) * (m : ℝ) / q) / (Nat.totient q : ℂ) ^ 3) * J) =
      singularCoefficient m q * J := by
  rw [← Finset.sum_mul, ← Finset.sum_div, singularCoefficient]
private theorem norm_linear_cutoff_phase_le_k7q2 {M X β : ℝ} (hMX : M ≤ X) (hβ : β ≠ 0) :
    ‖∫ t in Set.Icc M X, e (β * t)‖ ≤ (Real.pi * |β|)⁻¹ := by
  let c : ℂ := ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hβ)) Complex.I_ne_zero
  have hform : (fun t : ℝ => e (β * t)) = fun t : ℝ => Complex.exp (c * t) := by
    funext t
    unfold e c
    push_cast
    congr 1
    ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hMX,
    hform, integral_exp_mul_complex hc, norm_div]
  have hnorm : ‖c‖ = 2 * (Real.pi * |β|) := by
    rw [show c = ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I from rfl, norm_mul,
      Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos Real.pi_pos, mul_assoc]
  have hphase (t : ℝ) : ‖Complex.exp (c * t)‖ = 1 := by
    rw [← congrFun hform t, norm_e]
  have hd : 0 < Real.pi * |β| := mul_pos Real.pi_pos (abs_pos.mpr hβ)
  calc
    _ ≤ (‖Complex.exp (c * X)‖ + ‖Complex.exp (c * M)‖) / ‖c‖ :=
      div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
    _ = _ := by
      rw [hphase, hphase, hnorm]
      field_simp [hd.ne']
      ring
private theorem norm_quadratic_cutoff_phase_le_k7q2 {A B β : ℝ}
    (hA : 0 < A) (hAB : A ≤ B) (hβ : β ≠ 0) :
    ‖∫ t in Set.Icc A B, e (β * t ^ 2)‖ ≤ (2 * Real.pi * |β| * A)⁻¹ := by
  let c : ℂ := ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I
  let d : ℂ := 2 * c
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hβ)) Complex.I_ne_zero
  have hd : d ≠ 0 := mul_ne_zero (by norm_num) hc
  let u (t : ℝ) : ℂ := ((t⁻¹ : ℝ) : ℂ) / d
  let du (t : ℝ) : ℂ := ((-(t ^ 2)⁻¹ : ℝ) : ℂ) / d
  let v (t : ℝ) : ℂ := Complex.exp (c * ((t ^ 2 : ℝ) : ℂ))
  let dv (t : ℝ) : ℂ := d * t * v t
  have hpos (t : ℝ) (ht : t ∈ Set.uIcc A B) : 0 < t :=
    hA.trans_le ((Set.uIcc_of_le hAB ▸ ht).1)
  have hdu (t : ℝ) (ht : t ∈ Set.uIcc A B) : HasDerivAt u (du t) t :=
    ((hasDerivAt_inv (hpos t ht).ne').ofReal_comp).div_const d
  have hdv (t : ℝ) : HasDerivAt v (dv t) t := by
    have h := (Complex.hasDerivAt_exp _).comp t
      (((hasDerivAt_pow 2 t).ofReal_comp).const_mul c)
    convert h using 1
    · rfl
    · simp [dv, d, v]
      ring
  have hvform (t : ℝ) : v t = e (β * t ^ 2) := by
    unfold v c e
    push_cast
    congr 1
    ring
  have hvnorm (t : ℝ) : ‖v t‖ = 1 := by rw [hvform, norm_e]
  have hucont : ContinuousOn u (Set.uIcc A B) :=
    fun t ht => (hdu t ht).continuousAt.continuousWithinAt
  have hvcont : Continuous v := continuous_iff_continuousAt.mpr fun t => (hdv t).continuousAt
  have hducont : ContinuousOn du (Set.uIcc A B) := by
    have hinv : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc A B) :=
      (continuousOn_id.pow 2).inv₀ (fun t ht => pow_ne_zero _ (hpos t ht).ne')
    exact (Complex.continuous_ofReal.comp_continuousOn hinv.neg).div_const d
  have hdvcont : Continuous dv := by unfold dv; fun_prop
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    hucont hvcont.continuousOn
    (fun t ht => hdu t (Set.Ioo_subset_Icc_self ht))
    (fun t _ => hdv t) hducont.intervalIntegrable (hdvcont.intervalIntegrable A B)
  have huv (t : ℝ) (ht : t ∈ Set.uIcc A B) : u t * dv t = v t := by
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos t ht).ne'
    simp only [u, dv, Complex.ofReal_inv]
    field_simp
  have hleft : IntervalIntegrable (fun t => du t * v t) volume A B :=
    (hducont.mul hvcont.continuousOn).intervalIntegrable
  have hright : IntervalIntegrable (fun t => u t * dv t) volume A B :=
    (hucont.mul hdvcont.continuousOn).intervalIntegrable
  rw [intervalIntegral.integral_add hleft hright, intervalIntegral.integral_congr huv] at hparts
  have hformula : (∫ t in A..B, v t) =
      u B * v B - u A * v A - ∫ t in A..B, du t * v t := by
    linear_combination hparts
  have hu_norm (t : ℝ) (ht : 0 < t) : ‖u t * v t‖ = t⁻¹ / ‖d‖ := by
    rw [norm_mul, hvnorm, mul_one]
    simp [u, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hdu_norm (t : ℝ) : ‖du t * v t‖ = (t ^ 2)⁻¹ / ‖d‖ := by
    rw [norm_mul, hvnorm, mul_one]
    simp [du, Complex.norm_real, Real.norm_eq_abs]
  have hprimitive : (∫ t in A..B, (t ^ 2)⁻¹) = A⁻¹ - B⁻¹ := by
    have hdiff : ∀ t ∈ Set.uIcc A B, HasDerivAt (fun t : ℝ => -t⁻¹) ((t ^ 2)⁻¹) t :=
      fun t ht => by
        change HasDerivAt (-(fun x : ℝ => x⁻¹)) ((t ^ 2)⁻¹) t
        simpa only [neg_neg] using (hasDerivAt_inv (hpos t ht).ne').neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff
      ((continuousOn_id.pow 2).inv₀ (fun t ht => pow_ne_zero _ (hpos t ht).ne')).intervalIntegrable]
    ring
  have herr : ‖∫ t in A..B, du t * v t‖ ≤ (A⁻¹ - B⁻¹) / ‖d‖ := by
    calc
      _ ≤ ∫ t in A..B, ‖du t * v t‖ := intervalIntegral.norm_integral_le_integral_norm hAB
      _ = _ := by simp_rw [hdu_norm, intervalIntegral.integral_div, hprimitive]
  have hd_norm : ‖d‖ = 4 * Real.pi * |β| := by
    simp only [d, c, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hAB]
  simp_rw [← hvform]
  rw [hformula]
  calc
    _ ≤ ‖u B * v B‖ + ‖u A * v A‖ + ‖∫ t in A..B, du t * v t‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ B⁻¹ / ‖d‖ + A⁻¹ / ‖d‖ + (A⁻¹ - B⁻¹) / ‖d‖ := by
      rw [hu_norm B (hA.trans_le hAB), hu_norm A hA]
      exact add_le_add le_rfl herr
    _ = _ := by
      rw [hd_norm]
      field_simp [hA.ne', (abs_pos.mpr hβ).ne', Real.pi_ne_zero, (hA.trans_le hAB).ne']
      ring
private theorem quadratic_cutoff_phase_eq_sqrt_density_k7q2 {M X : ℝ} (hM : 0 < M)
    (hMX : M ≤ X) (β : ℝ) :
    (∫ t in Set.Icc (Real.sqrt M) (Real.sqrt X), e (β * t ^ 2)) =
      ∫ t in Set.Icc M X, (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ) * e (β * t) := by
  have hpos (t : ℝ) (ht : t ∈ Set.Icc M X) : 0 < t := hM.trans_le ht.1
  have himage : Real.sqrt '' Set.Icc M X = Set.Icc (Real.sqrt M) (Real.sqrt X) := by
    apply Real.continuous_sqrt.continuousOn.image_Icc_of_monotoneOn hMX
    intro x _ y _ hxy
    exact Real.sqrt_le_sqrt hxy
  have hinj : Set.InjOn Real.sqrt (Set.Icc M X) :=
    Real.strictMonoOn_sqrt.injOn.mono fun t ht => (hpos t ht).le
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (fun t ht => (Real.hasDerivAt_sqrt (hpos t ht).ne').hasDerivWithinAt) hinj]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [Real.sq_sqrt (hpos t ht).le, abs_of_nonneg (by positivity), one_div,
    Complex.real_smul]
private theorem norm_local_phase_kernel_le_k7q2 {M X β m : ℝ}
    (hM : 0 < M) (hMX : M ≤ X) (hβ : β ≠ 0) :
    ‖(∫ t in Set.Icc M X, e (β * t)) *
      (∫ t in Set.Icc (Real.sqrt M) (Real.sqrt X), e (β * t ^ 2)) ^ 2 *
      e (-(β * m))‖ ≤ (4 * Real.pi ^ 3 * M * |β| ^ 3)⁻¹ := by
  have hs : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  have hβpos : 0 < |β| := abs_pos.mpr hβ
  have hlin := norm_linear_cutoff_phase_le_k7q2 hMX hβ
  have hquad := norm_quadratic_cutoff_phase_le_k7q2 hs (Real.sqrt_le_sqrt hMX) hβ
  rw [norm_mul, norm_mul, norm_pow, norm_e, mul_one]
  calc
    _ ≤ (Real.pi * |β|)⁻¹ * ((2 * Real.pi * |β| * Real.sqrt M)⁻¹) ^ 2 := by
      gcongr
    _ = _ := by
      rw [inv_pow, ← mul_inv]
      congr 1
      rw [mul_pow, Real.sq_sqrt hM.le]
      ring
private theorem local_phase_kernel_half_tail_k7q2 {M X δ m s : ℝ}
    (hM : 0 < M) (hMX : M ≤ X) (hδ : 0 < δ) (hs : |s| = 1) :
    let f (β : ℝ) :=
      (∫ t in Set.Icc M X, e (s * β * t)) *
        (∫ t in Set.Icc (Real.sqrt M) (Real.sqrt X), e (s * β * t ^ 2)) ^ 2 *
        e (-(s * β * m))
    Continuous f ∧ IntegrableOn f (Set.Ioi δ) ∧
      ‖∫ β in Set.Ioi δ, f β‖ ≤ (8 * Real.pi ^ 3 * M * δ ^ 2)⁻¹ := by
  dsimp only
  let f (β : ℝ) :=
    (∫ t in Set.Icc M X, e (s * β * t)) *
      (∫ t in Set.Icc (Real.sqrt M) (Real.sqrt X), e (s * β * t ^ 2)) ^ 2 *
      e (-(s * β * m))
  change Continuous f ∧ IntegrableOn f (Set.Ioi δ) ∧
    ‖∫ β in Set.Ioi δ, f β‖ ≤ (8 * Real.pi ^ 3 * M * δ ^ 2)⁻¹
  have he : Continuous e := by unfold e; fun_prop
  have h₁ : Continuous (fun β : ℝ => ∫ t in Set.Icc M X, e (s * β * t)) :=
    continuous_parametric_integral_of_continuous (by unfold Function.uncurry; fun_prop)
      isCompact_Icc
  have h₂ : Continuous (fun β : ℝ =>
      ∫ t in Set.Icc (Real.sqrt M) (Real.sqrt X), e (s * β * t ^ 2)) :=
    continuous_parametric_integral_of_continuous (by unfold Function.uncurry; fun_prop)
      isCompact_Icc
  have hf : Continuous f := by unfold f; fun_prop
  let K : ℝ := (4 * Real.pi ^ 3 * M)⁻¹
  have hbound (β : ℝ) (hβ : β ∈ Set.Ioi δ) : ‖f β‖ ≤ K * β ^ (-3 : ℝ) := by
    have hβpos : 0 < β := hδ.trans hβ
    have hs0 : s ≠ 0 := by intro hh; simp [hh] at hs
    have h := norm_local_phase_kernel_le_k7q2 (m := m) hM hMX (mul_ne_zero hs0 hβpos.ne')
    have hpow : β ^ (3 : ℝ) = β ^ (3 : ℕ) := Real.rpow_natCast β 3
    simpa only [f, abs_mul, hs, one_mul, abs_of_pos hβpos, mul_inv, K,
      Real.rpow_neg hβpos.le, hpow] using h
  have hg : IntegrableOn (fun β : ℝ => K * β ^ (-3 : ℝ)) (Set.Ioi δ) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hδ).const_mul K
  have hae : ∀ᵐ β ∂volume.restrict (Set.Ioi δ), ‖f β‖ ≤ K * β ^ (-3 : ℝ) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hbound)
  have hfi : IntegrableOn f (Set.Ioi δ) := hg.mono' hf.aestronglyMeasurable hae
  refine ⟨hf, hfi, (norm_integral_le_integral_norm f).trans ?_⟩
  calc
    _ ≤ ∫ β in Set.Ioi δ, K * β ^ (-3 : ℝ) := integral_mono_ae hfi.norm hg hae
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hδ]
      norm_num [K, Real.rpow_neg hδ.le, Real.rpow_natCast]
      field_simp [hM.ne', hδ.ne', Real.pi_ne_zero]
      ring
private theorem norm_truncated_local_phase_sub_full_le_k7q2 {M X δ m : ℝ}
    (hM : 0 < M) (hMX : M ≤ X) (hδ : 0 < δ) :
    let f (β : ℝ) :=
      (∫ t in Set.Icc M X, e (β * t)) *
        (∫ t in Set.Icc (Real.sqrt M) (Real.sqrt X), e (β * t ^ 2)) ^ 2 *
        e (-(β * m))
    Integrable f ∧ ‖(∫ β in Set.Icc (-δ) δ, f β) - ∫ β, f β‖ ≤
      (4 * Real.pi ^ 3 * M * δ ^ 2)⁻¹ := by
  let f (β : ℝ) :=
    (∫ t in Set.Icc M X, e (β * t)) *
      (∫ t in Set.Icc (Real.sqrt M) (Real.sqrt X), e (β * t ^ 2)) ^ 2 *
      e (-(β * m))
  change Integrable f ∧ ‖(∫ β in Set.Icc (-δ) δ, f β) - ∫ β, f β‖ ≤ _
  obtain ⟨hf, hri, hr⟩ : Continuous f ∧ IntegrableOn f (Set.Ioi δ) ∧
      ‖∫ β in Set.Ioi δ, f β‖ ≤ (8 * Real.pi ^ 3 * M * δ ^ 2)⁻¹ := by
    simpa only [f, one_mul] using local_phase_kernel_half_tail_k7q2 (m := m) hM hMX hδ (abs_one)
  obtain ⟨_, hli, hl⟩ : Continuous (f ∘ Neg.neg) ∧ IntegrableOn (f ∘ Neg.neg) (Set.Ioi δ) ∧
      ‖∫ β in Set.Ioi δ, f (-β)‖ ≤ (8 * Real.pi ^ 3 * M * δ ^ 2)⁻¹ := by
    simpa only [f, Function.comp_def, neg_one_mul] using
      local_phase_kernel_half_tail_k7q2 (m := m) (s := -1) hM hMX hδ (by norm_num)
  have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iio (-δ) = Set.Ioi δ := by
    ext x
    simp
  have hli' : IntegrableOn f (Set.Iio (-δ)) := by
    apply ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mp
    rwa [hpre]
  have hl' : ‖∫ β in Set.Iio (-δ), f β‖ ≤ (8 * Real.pi ^ 3 * M * δ ^ 2)⁻¹ := by
    rwa [integral_comp_neg_Ioi, integral_Iic_eq_integral_Iio] at hl
  have hcompl : (Set.Icc (-δ) δ)ᶜ = Set.Iio (-δ) ∪ Set.Ioi δ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor <;> intro h
    · by_cases hx : -δ ≤ x
      · exact Or.inr (lt_of_not_ge fun hy => h ⟨hx, hy⟩)
      · exact Or.inl (lt_of_not_ge hx)
    · rintro ⟨hx, hy⟩
      rcases h with h | h <;> linarith
  have hti : IntegrableOn f (Set.Icc (-δ) δ)ᶜ := by
    rw [hcompl, integrableOn_union]
    exact ⟨hli', hri⟩
  have hfi : Integrable f := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-δ) δ), integrableOn_union]
    exact ⟨hf.continuousOn.integrableOn_compact isCompact_Icc, hti⟩
  refine ⟨hfi, ?_⟩
  rw [← norm_neg, neg_sub, ← setIntegral_compl measurableSet_Icc hfi, hcompl,
    setIntegral_union (by
      rw [Set.disjoint_left]
      intro x hx hy
      exact (not_lt_of_ge (show -δ ≤ δ by linarith)) ((show δ < x from hy).trans hx))
      measurableSet_Ioi hli' hri]
  calc
    _ ≤ ‖∫ β in Set.Iio (-δ), f β‖ + ‖∫ β in Set.Ioi δ, f β‖ := norm_add_le _ _
    _ ≤ (8 * Real.pi ^ 3 * M * δ ^ 2)⁻¹ + (8 * Real.pi ^ 3 * M * δ ^ 2)⁻¹ :=
      add_le_add hl' hr
    _ = _ := by
      field_simp [hM.ne', hδ.ne', Real.pi_ne_zero]
      ring
open scoped FourierTransform Convolution in
private theorem full_local_phase_eq_cutoff_convolution_k7q2 {M X : ℝ} (hM : 0 < M) (hMX : M ≤ X)
    (m : ℝ) :
    let a := (Set.Icc M X).indicator (fun _ : ℝ => (1 : ℂ))
    let b := (Set.Icc M X).indicator (fun t : ℝ => (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ))
    (∫ β : ℝ, (∫ t in Set.Icc M X, e (β * t)) *
        (∫ t in Set.Icc (Real.sqrt M) (Real.sqrt X), e (β * t ^ 2)) ^ 2 *
        e (-(β * m))) =
      ((b ⋆[ContinuousLinearMap.mul ℂ ℂ] b) ⋆[ContinuousLinearMap.mul ℂ ℂ] a) m := by
  let a := (Set.Icc M X).indicator (fun _ : ℝ => (1 : ℂ))
  let b := (Set.Icc M X).indicator (fun t : ℝ => (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ))
  let μmul := ContinuousLinearMap.mul ℂ ℂ
  let w := b ⋆[μmul] b
  let F := w ⋆[μmul] a
  let V (β : ℝ) :=
    (∫ t in Set.Icc M X, e (β * t)) *
      (∫ t in Set.Icc (Real.sqrt M) (Real.sqrt X), e (β * t ^ 2)) ^ 2
  change (∫ β : ℝ, V β * e (-(β * m))) = F m
  have ha : Integrable a :=
    (continuousOn_const.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  have hb : Integrable b := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Icc
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply Complex.continuous_ofReal.comp_continuousOn
    exact (Real.continuous_sqrt.const_mul 2).continuousOn.inv₀ fun t ht =>
      mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (hM.trans_le ht.1)).ne'
  have hw : Integrable w := hb.integrable_convolution μmul hb
  have hF : Integrable F := hw.integrable_convolution μmul ha
  have hcont : ContinuousAt F m := by
    change ContinuousAt (fun x : ℝ => ∫ t, w t * a (x - t)) m
    apply continuousAt_of_dominated (bound := fun t : ℝ => ‖w t‖)
    · exact Filter.Eventually.of_forall fun x => by
        have hat : Measurable (fun t : ℝ => a (x - t)) :=
          ((measurable_const.indicator measurableSet_Icc).comp (measurable_const.sub measurable_id))
        exact hw.aestronglyMeasurable.mul hat.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => Filter.Eventually.of_forall fun t => by
        by_cases ht : x - t ∈ Set.Icc M X <;> simp [a, ht]
    · exact hw.norm
    · filter_upwards [(volume : Measure ℝ).ae_ne (m - M),
        (volume : Measure ℝ).ae_ne (m - X)] with t htM htX
      have hmem : m - t ∉ frontier (Set.Icc M X) := by
        rw [frontier_Icc hMX]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        constructor <;> intro h
        · apply htM
          linarith
        · apply htX
          linarith
      have hat : ContinuousAt a (m - t) :=
        (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℂ)) _).continuousAt_indicator hmem
      have hsub : ContinuousAt (fun x : ℝ => x - t) m := continuousAt_id.sub continuousAt_const
      have hcomp : ContinuousAt (fun x : ℝ => a (x - t)) m :=
        hat.comp_of_eq hsub rfl
      exact continuousAt_const.mul hcomp
  have hchar (x y : ℝ) : Complex.exp (↑(-2 * Real.pi * x * y) * Complex.I) = e (-(x * y)) := by
    unfold e
    push_cast
    congr 1
    ring
  have hind (g : ℝ → ℂ) (β : ℝ) :
      𝓕 ((Set.Icc M X).indicator g) β = ∫ t in Set.Icc M X, e (-(t * β)) * g t := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp_rw [hchar, smul_eq_mul]
    rw [← integral_indicator measurableSet_Icc]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
      (Set.indicator_mul_right (Set.Icc M X) (fun x => e (-(x * β))) g).symm)
  have hFourier (β : ℝ) : 𝓕 F β = V (-β) := by
    change 𝓕 ((b ⋆[μmul] b) ⋆[μmul] a) β = V (-β)
    rw [Real.fourier_mul_convolution_eq hw ha,
      Real.fourier_mul_convolution_eq hb hb]
    unfold a b V
    rw [hind, hind, quadratic_cutoff_phase_eq_sqrt_density_k7q2 hM hMX]
    simp only [mul_one]
    have hphase (t : ℝ) : e (-(t * β)) = e (-β * t) := by congr 1; ring
    simp_rw [hphase]
    have hmul (t : ℝ) : e (-β * t) * (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ) =
        (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ) * e (-β * t) := mul_comm _ _
    simp_rw [hmul]
    ring
  have hV : Integrable V := by
    obtain ⟨h, _⟩ := norm_truncated_local_phase_sub_full_le_k7q2
      (m := 0) hM hMX (δ := 1) one_pos
    simpa [V, e] using h
  have hFourierI : Integrable (𝓕 F) := by
    have hh := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hV
    exact hh.congr (Filter.Eventually.of_forall fun β => (hFourier β).symm)
  have hInv (β : ℝ) : 𝓕⁻ F β = V β := by
    rw [Real.fourierInv_eq_fourier_neg, hFourier, neg_neg]
  rw [← hF.fourier_fourierInv_eq hFourierI hcont, Real.fourier_real_eq_integral_exp_smul]
  simp_rw [hInv, hchar, smul_eq_mul, mul_comm (e _)]
private theorem singularCoeff_sum_le_loglog_k7q2 :
    ∃ Ksum : ℝ, 0 ≤ Ksum ∧
      ∀ (r : ℤ) (E : Finset ℕ), r ≠ 0 → 3 ≤ r.natAbs →
        (∀ q ∈ E, 1 ≤ q) →
        (∑ q ∈ E, ‖singularCoefficient r q‖) ≤
          Ksum * (Real.log (Real.log ((r.natAbs : ℝ) + 3))) ^ 4 := by
  classical
  obtain ⟨K, hKnonneg, hKbound⟩ := primeFactors_product_le_loglog
  let C0 : ℝ := (2 ^ 17 : ℝ) * ((16 ^ 17 : ℕ) : ℝ) ^ (3 / 2 : ℝ)
  let Ksum : ℝ := C0 * 3 * K ^ 4
  have hC0 : 0 ≤ Ksum := by dsimp [Ksum]; positivity
  refine ⟨Ksum, hC0, ?_⟩
  intro r E hr0 hR hE
  let R : ℕ := r.natAbs
  have hR0 : R ≠ 0 := by
    dsimp [R]
    exact Int.natAbs_ne_zero.mpr hr0
  let sOf : ℕ → Finset ℕ := fun q =>
    q.primeFactors.filter (fun p : ℕ => ((p : ℤ) ∣ r))
  let tOf : ℕ → Finset ℕ := fun q =>
    q.primeFactors.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ r))
  let eOf : ℕ → ℕ := fun q => (tOf q).prod id
  let A : Finset ℕ → ℝ := fun s => ∏ p ∈ s, (4 : ℝ) / (p : ℝ)
  let Esq : Finset ℕ := E.filter (fun q : ℕ => Squarefree q)
  let divs : Finset (Finset ℕ) := R.primeFactors.powerset
  have hEsq_eq : (∑ q ∈ Esq, ‖singularCoefficient r q‖) =
      ∑ q ∈ E, ‖singularCoefficient r q‖ := by
    apply Finset.sum_subset
    · intro q hq
      exact (Finset.mem_filter.mp hq).1
    · intro q hqE hqnot
      have hnotsq : ¬ Squarefree q := by
        intro hsq
        exact hqnot (Finset.mem_filter.mpr ⟨hqE, hsq⟩)
      rw [coeff_eq_zero_of_not_squarefree_h8w3p r hnotsq, norm_zero]
  have hmap : ∀ q ∈ Esq, sOf q ∈ divs := by
    intro q hq
    have hqsq : Squarefree q := (Finset.mem_filter.mp hq).2
    apply Finset.mem_powerset.mpr
    intro p hp
    have hpq : p ∈ q.primeFactors := (Finset.mem_filter.mp hp).1
    have hpdiv : (p : ℤ) ∣ r := (Finset.mem_filter.mp hp).2
    have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hpq
    exact Nat.mem_primeFactors.mpr
      ⟨hpprime, Int.natCast_dvd_natCast.1 (Int.dvd_natAbs.2 hpdiv), hR0⟩
  have hpt : ∀ q ∈ Esq, ‖singularCoefficient r q‖ ≤
      C0 * (A (sOf q) * (eOf q : ℝ) ^ (-(3 / 2) : ℝ)) := by
    intro q hq
    have hqsq : Squarefree q := (Finset.mem_filter.mp hq).2
    have hp := coeff_norm_le_rpow_weight_h8w3p r q
    rw [mul_assoc] at hp
    rw [rpow_weight_eq_A_e_h8w3p r hqsq] at hp
    simpa [C0, A, eOf, sOf, tOf] using hp
  have hsum_le : (∑ q ∈ Esq, ‖singularCoefficient r q‖) ≤
      C0 * ∑ q ∈ Esq, A (sOf q) * (eOf q : ℝ) ^ (-(3 / 2) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    exact hpt q hq
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Esq) (t := divs)
    (g := sOf) (f := fun q => A (sOf q) * (eOf q : ℝ) ^ (-(3 / 2) : ℝ)) hmap
  have hfiber_le_alt : ∀ s ∈ divs,
      (∑ q ∈ Esq.filter (fun q => sOf q = s),
          A (sOf q) * (eOf q : ℝ) ^ (-(3 / 2) : ℝ)) ≤
        A s * 3 := by
    intro s hs
    let d : ℕ := s.prod id
    let fiber := Esq.filter (fun q => sOf q = s)
    have hdpos : 0 < d := by
      dsimp [d]
      apply Finset.prod_pos
      intro p hp
      have hpR : p ∈ R.primeFactors := Finset.mem_powerset.mp hs hp
      exact (Nat.prime_of_mem_primeFactors hpR).pos
    have hA_nonneg : 0 ≤ A s := by
      dsimp [A]
      apply Finset.prod_nonneg
      intro p hp
      have hpR : p ∈ R.primeFactors := Finset.mem_powerset.mp hs hp
      have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hpR
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
      positivity
    have hqde : ∀ q ∈ fiber, q = d * eOf q := by
      intro q hq
      have hqEsq : q ∈ Esq := (Finset.mem_filter.mp hq).1
      have hqsq : Squarefree q := (Finset.mem_filter.mp hqEsq).2
      have hss : sOf q = s := (Finset.mem_filter.mp hq).2
      have hp1 := Nat.prod_primeFactors_of_squarefree hqsq
      have hp2 := Finset.prod_filter_mul_prod_filter_not q.primeFactors
        (fun p : ℕ => ((p : ℤ) ∣ r)) (fun p => p)
      have hprod_eq : q = (sOf q).prod id * (tOf q).prod id := by
        calc q = ∏ p ∈ q.primeFactors, p := hp1.symm
          _ = (∏ p ∈ q.primeFactors.filter (fun p : ℕ => ((p : ℤ) ∣ r)), p) *
              (∏ p ∈ q.primeFactors.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ r)), p) :=
                hp2.symm
      simpa [d, eOf, sOf, tOf, hss] using hprod_eq
    have hepos : ∀ q ∈ fiber, 0 < eOf q := by
      intro q hq
      have hqE : q ∈ E := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have hq1 := hE q hqE
      by_contra hzero
      have he0 : eOf q = 0 := Nat.eq_zero_of_not_pos hzero
      have := hqde q hq
      rw [he0, mul_zero] at this
      omega
    have he1 : ∀ q ∈ fiber, (1 : ℝ) ≤ (eOf q : ℝ) := by
      intro q hq
      exact_mod_cast hepos q hq
    have hinj : Set.InjOn eOf (↑fiber : Set ℕ) := by
      intro q1 hq1 q2 hq2 heq
      have h1 := hqde q1 hq1
      have h2 := hqde q2 hq2
      calc q1 = d * eOf q1 := h1
        _ = d * eOf q2 := by rw [heq]
        _ = q2 := h2.symm
    have himgE : ∀ e ∈ fiber.image eOf, (1 : ℝ) ≤ (e : ℝ) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨q, hq, rfl⟩
      exact he1 q hq
    have hsum_fiber : (∑ q ∈ fiber, (eOf q : ℝ) ^ (-(3 / 2) : ℝ)) =
        ∑ e ∈ fiber.image eOf, (e : ℝ) ^ (-(3 / 2) : ℝ) := by
      exact (Finset.sum_image (f := fun e : ℕ => (e : ℝ) ^ (-(3 / 2) : ℝ))
        (g := eOf) hinj).symm
    have htail_img := sum_rpow_neg_three_half_tail_h8w3p (fiber.image eOf)
      (one_pos : (0 : ℝ) < 1) himgE
    have hfiber_rewrite : (∑ q ∈ fiber,
        A (sOf q) * (eOf q : ℝ) ^ (-(3 / 2) : ℝ)) =
        A s * ∑ q ∈ fiber, (eOf q : ℝ) ^ (-(3 / 2) : ℝ) := by
      have hcongr : (∑ q ∈ fiber,
          A (sOf q) * (eOf q : ℝ) ^ (-(3 / 2) : ℝ)) =
          ∑ q ∈ fiber, A s * (eOf q : ℝ) ^ (-(3 / 2) : ℝ) := by
        apply Finset.sum_congr rfl
        intro q hq
        have hss : sOf q = s := (Finset.mem_filter.mp hq).2
        rw [hss]
      rw [hcongr, Finset.mul_sum]
    rw [hfiber_rewrite]
    have hsum_le3 : (∑ q ∈ fiber, (eOf q : ℝ) ^ (-(3 / 2) : ℝ)) ≤ 3 := by
      rw [hsum_fiber]
      simpa using htail_img
    exact mul_le_mul_of_nonneg_left hsum_le3 hA_nonneg
  have hsum_div_le : (∑ q ∈ Esq, A (sOf q) * (eOf q : ℝ) ^ (-(3 / 2) : ℝ)) ≤
      ∑ s ∈ divs, A s * 3 := by
    rw [← hfib]
    apply Finset.sum_le_sum
    intro s hs
    have hf := hfiber_le_alt
    exact hf s hs
  have hsum_div : (∑ s ∈ divs, A s * 3) ≤
      3 * (K * Real.log (Real.log (R : ℝ))) ^ 4 := by
    have hbinom : (∑ s ∈ divs, A s) =
        ∏ p ∈ R.primeFactors, (1 + (4 : ℝ) / (p : ℝ)) := by
      have hsum_prod : (∑ s ∈ divs, A s) =
          ∑ s ∈ divs, ∏ p ∈ s, ((4 : ℝ) / (p : ℝ)) := rfl
      rw [hsum_prod]
      have hpa := Finset.prod_add (f := fun p : ℕ => (4 : ℝ) / (p : ℝ))
        (g := fun _ : ℕ => (1 : ℝ)) (s := R.primeFactors)
      have hpa_simp : (∏ p ∈ R.primeFactors, ((4 : ℝ) / (p : ℝ) + 1)) =
          ∑ s ∈ divs, ∏ p ∈ s, ((4 : ℝ) / (p : ℝ)) := by
        rw [hpa]
        simp only [Finset.prod_const_one, mul_one]
        rfl
      have hpa_order : (∏ p ∈ R.primeFactors, (1 + (4 : ℝ) / (p : ℝ))) =
          ∏ p ∈ R.primeFactors, ((4 : ℝ) / (p : ℝ) + 1) := by
        apply Finset.prod_congr rfl
        intro p hp
        ring
      exact (hpa_order.trans hpa_simp).symm
    have hratio_bound : (∏ p ∈ R.primeFactors, (1 + (4 : ℝ) / (p : ℝ))) ≤
        (∏ p ∈ R.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) ^ 4 := by
      rw [← Finset.prod_pow]
      apply Finset.prod_le_prod₀
      · intro p hp
        have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
        have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
        have hfac : 0 ≤ 1 + (4 : ℝ) / (p : ℝ) := by positivity
        exact hfac
      · intro p hp
        have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
        exact one_add_four_div_le_ratio_pow_k7q2 hp2
    have hprod_bound : (∏ p ∈ R.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) ≤
        K * Real.log (Real.log (R : ℝ)) := by
      have hRR : 3 ≤ R := hR
      have := hKbound R hRR
      have hcast : (R : ℝ) = (r.natAbs : ℝ) := rfl
      simpa [R] using this
    have hlog_nonneg : 0 ≤ Real.log (Real.log (R : ℝ)) := by
      have hR3 : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      have hlogR : 1 ≤ Real.log (R : ℝ) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        have hexp : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        linarith
      exact Real.log_nonneg hlogR
    have hpow : (∏ p ∈ R.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) ^ 4 ≤
        (K * Real.log (Real.log (R : ℝ))) ^ 4 :=
      pow_le_pow_left₀ (Finset.prod_nonneg (fun p hp => by
        have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpprime.two_le
        exact div_nonneg (by linarith) (by linarith : 0 ≤ (p : ℝ) - 1))) hprod_bound 4
    have hcomb : (∑ s ∈ divs, A s * 3) = 3 * ∑ s ∈ divs, A s := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      ring
    rw [hcomb]
    calc 3 * ∑ s ∈ divs, A s
        = 3 * ∏ p ∈ R.primeFactors, (1 + (4 : ℝ) / (p : ℝ)) := by rw [hbinom]
      _ ≤ 3 * (∏ p ∈ R.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) ^ 4 := by
          gcongr
      _ ≤ 3 * (K * Real.log (Real.log (R : ℝ))) ^ 4 := by gcongr
  have htotal : (∑ q ∈ Esq, ‖singularCoefficient r q‖) ≤
      C0 * (∑ s ∈ divs, A s * 3) := by
    calc (∑ q ∈ Esq, ‖singularCoefficient r q‖)
        ≤ C0 * ∑ q ∈ Esq, A (sOf q) * (eOf q : ℝ) ^ (-(3 / 2) : ℝ) := hsum_le
      _ ≤ C0 * ∑ s ∈ divs, A s * 3 :=
          mul_le_mul_of_nonneg_left hsum_div_le (by dsimp [C0]; positivity)
  have hboundtotal : (∑ q ∈ E, ‖singularCoefficient r q‖) ≤
      C0 * (3 * K ^ 4 * (Real.log (Real.log (R : ℝ))) ^ 4) := by
    rw [← hEsq_eq]
    calc (∑ q ∈ Esq, ‖singularCoefficient r q‖)
        ≤ C0 * (∑ s ∈ divs, A s * 3) := htotal
      _ ≤ C0 * (3 * (K * Real.log (Real.log (R : ℝ))) ^ 4) := by
          apply mul_le_mul_of_nonneg_left _ (by dsimp [C0]; positivity)
          exact hsum_div
      _ = C0 * (3 * K ^ 4 * (Real.log (Real.log (R : ℝ))) ^ 4) := by ring
  have hRpos : (0 : ℝ) < (R : ℝ) := by
    have : 3 ≤ R := hR
    exact_mod_cast (show 0 < R by omega)
  have hloglog_mono : Real.log (Real.log (R : ℝ)) ≤
      Real.log (Real.log ((R : ℝ) + 3)) := by
    have hR3 : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hlogpos : 0 < Real.log (R : ℝ) := by
      rw [Real.log_pos_iff (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hlogle : Real.log (R : ℝ) ≤ Real.log ((R : ℝ) + 3) :=
      Real.log_le_log hRpos (by linarith)
    exact Real.log_le_log hlogpos hlogle
  have hll_nonneg : 0 ≤ Real.log (Real.log (R : ℝ)) := by
    have hR3 : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hlogR : 1 ≤ Real.log (R : ℝ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have hexp : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      linarith
    exact Real.log_nonneg hlogR
  have hpow_mono : (Real.log (Real.log (R : ℝ))) ^ 4 ≤
      (Real.log (Real.log ((R : ℝ) + 3))) ^ 4 :=
    pow_le_pow_left₀ hll_nonneg hloglog_mono 4
  have hfin : (∑ q ∈ E, ‖singularCoefficient r q‖) ≤
      Ksum * (Real.log (Real.log ((r.natAbs : ℝ) + 3))) ^ 4 := by
    have hK4 : 0 ≤ 3 * K ^ 4 := by positivity
    have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
    calc (∑ q ∈ E, ‖singularCoefficient r q‖)
        ≤ C0 * (3 * K ^ 4 * (Real.log (Real.log (R : ℝ))) ^ 4) := hboundtotal
      _ ≤ C0 * (3 * K ^ 4 * (Real.log (Real.log ((R : ℝ) + 3))) ^ 4) := by
          gcongr
      _ = Ksum * (Real.log (Real.log ((r.natAbs : ℝ) + 3))) ^ 4 := by
          dsimp [Ksum, R]
          ring
  exact hfin
private theorem singularCoefficient_real_k7q2 (r : ℤ) (q : ℕ) :
    singularCoefficient r q = ((singularCoefficient r q).re : ℂ) := by
  classical
  have him : (singularCoefficient r q).im = 0 := by
    by_cases hq0 : q = 0
    · subst q; simp [singularCoefficient_zero]
    by_cases hsq : Squarefree q
    · have hprod : singularCoefficient r q = ∏ p ∈ q.primeFactors, singularCoefficient r p := by
        let F : ArithmeticFunction ℂ := ⟨fun n => singularCoefficient r n, by simp [singularCoefficient_zero r]⟩
        have hF : F.IsMultiplicative := by
          constructor
          · change singularCoefficient r 1 = 1
            rw [singularCoefficient_one]
          · intro m n hmn
            change singularCoefficient r (m * n) = singularCoefficient r m * singularCoefficient r n
            rw [singularCoefficient_multiplicative r m n hmn]
        exact (ArithmeticFunction.IsMultiplicative.prod_primeFactors hF hsq).symm
      have hrealp : ∀ p ∈ q.primeFactors, singularCoefficient r p = ((singularCoefficient r p).re : ℂ) := by
        intro p hp
        have hpprime := Nat.prime_of_mem_primeFactors hp
        letI : Fact p.Prime := ⟨hpprime⟩
        have h := prime_local_factor_real p r
        have hsub := congrArg (fun z : ℂ => z - 1) h
        simpa using hsub
      have hcast : (∏ p ∈ q.primeFactors, ((singularCoefficient r p).re : ℂ)) =
          ((∏ p ∈ q.primeFactors, (singularCoefficient r p).re : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hprod, Finset.prod_congr rfl hrealp, hcast]
      simp only [Complex.ofReal_im]
    · have hzero := coeff_eq_zero_of_not_squarefree_h8w3p r hsq
      rw [hzero]; simp
  apply Complex.ext
  · simp
  · simp [him]
set_option maxHeartbeats 800000

/-- LEAF: Step two of the major arc evaluation, evaluation of the local phase
integral. The symmetric local integral of the two explicit phase integrals
against the residual phase is the singular integral pi m over four up to a
summable error, so the finite local main sum lies within a quarter of the
target tolerance of pi m over four times the finite singular coefficient sum
up to the arc numerator bound arcP n. -/
theorem localMain_truncatedSeries_eval (C η : ℝ) (hC : 1 < C) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ n₁ n : ℕ, N₀ ≤ n → n ≤ n₁ → (n₁ : ℝ) ≤ C * n →
      ∀ m : ℤ, (n : ℝ) - 82 * ((n₁ : ℝ) / Real.log n₁) ≤ m → m ≤ (n : ℤ) →
        ‖(∑ q ∈ Finset.Icc 1 ⌊arcP n⌋₊,
            ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              (residueSum q a 1 * residueSum q a 2 ^ 2 *
                  e (-(a : ℝ) * (m : ℝ) / q) / (Nat.totient q : ℂ) ^ 3) *
                ∫ β in Set.Icc (-(1 / ((q : ℝ) * arcQ n₁ n)))
                    (1 / ((q : ℝ) * arcQ n₁ n)),
                  (∫ t in Set.Icc (cutoff n₁ n) (n : ℝ), e (β * t)) *
                    (∫ t in Set.Icc (Real.sqrt (cutoff n₁ n))
                        (Real.sqrt (n : ℝ)), e (β * t ^ 2)) ^ 2 *
                    e (-(β * (m : ℝ)))) -
          ((Real.pi / 4 * m *
              (∑ q ∈ Finset.range (⌊arcP n⌋₊ + 1),
                singularCoefficient m q).re : ℝ) : ℂ)‖ ≤
            η / 4 * n / Real.log (Real.log n₁) := by
  classical
  obtain ⟨Nset, hNset⟩ := eventual_leaf_n1_h8w3p C hC
  obtain ⟨Ksum, hKsum_nonneg, hKsum⟩ := singularCoeff_sum_le_loglog_k7q2
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let Kerr : ℝ := (Ksum + 1) * (Real.pi + 3)
  have hKerr_nonneg : 0 ≤ Kerr := by dsimp [Kerr]; positivity
  let cη : ℝ := η / (16 * (Real.log 2) ^ 2)
  have hcη : 0 < cη := by dsimp [cη]; positivity
  let Kabs : ℝ := Kerr * 2 * 8 ^ 5
  have hKabs_nonneg : 0 ≤ Kabs := by dsimp [Kabs]; positivity
  obtain ⟨Nabs, hNabs⟩ := exists_log_absorption_k7q2 Kabs cη hKabs_nonneg hcη
  refine ⟨max (max Nset Nabs) (max 4096 (Nat.ceil (2 * C))), ?_⟩
  intro n₁ n hN hle hratio m hlo hhi
  have hNset_le : Nset ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hNabs_le : Nabs ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hn4096 : 4096 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hn2Cceil : Nat.ceil (2 * C) ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hn4096R : (4096 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4096
  have hnpos : 0 < n := by omega
  have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hnC : 2 * C ≤ (n : ℝ) := by
    have h1 : (Nat.ceil (2 * C) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2Cceil
    have h2 : 2 * C ≤ (Nat.ceil (2 * C) : ℝ) := Nat.le_ceil (2 * C)
    linarith
  have hnnR : (n : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hle
  obtain ⟨hlogC, hllpos0, _⟩ := hNset n n₁ hNset_le hle hratio
  set Lv : ℝ := L n₁ with hLvdef
  have hLv_eq : Lv = Real.log ((n₁ : ℝ) / Real.log (n₁ : ℝ)) / Real.log 2 := by
    dsimp [Lv, L, Decomp115.logScale]
  have hmleR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhi
  obtain ⟨hm_ge, hLv_lower, hLv_ge2, hLvpos, hloglog_n1_le_expr, hllpos, hloglog_m_le_expr, hloglog_m_pos_expr, _⟩ :=
    prelim_bounds_k7q2 hC hn4096R hnnR hratio hnC hlogC hlo hmleR hLv_eq
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog_n_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hlog4_ge1 : (1 : ℝ) ≤ Real.log (4 : ℝ) := by
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_gt_d9]
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
    exact hlog4_ge1.trans (Real.log_le_log (by norm_num) hn4)
  let B : ℝ := 8 * (2 * Real.log (n : ℝ)) ^ (1 / 8 : ℝ)
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hB_def : B = 8 * (2 * Real.log (n : ℝ)) ^ (1 / 8 : ℝ) := rfl
  have hloglog_n1_le_B : Real.log (Real.log (n₁ : ℝ)) ≤ B := by simpa [B] using hloglog_n1_le_expr
  have hmposR : 0 < (m : ℝ) := by linarith [hm_ge, hnposR]
  have hmpos : 0 < m := by exact_mod_cast hmposR
  have hm_nonneg : (0 : ℤ) ≤ m := le_of_lt hmpos
  have hnatAbs : (m.natAbs : ℝ) = (m : ℝ) := by
    have h1 : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_nonneg
    have h2 : ((m.natAbs : ℤ) : ℝ) = (m : ℝ) := by exact_mod_cast h1
    simpa using h2
  have hloglog_m_le_B : Real.log (Real.log ((m.natAbs : ℝ) + 3)) ≤ B := by
    rw [hnatAbs]; simpa [B] using hloglog_m_le_expr
  have hloglog_m_pos : 0 < Real.log (Real.log ((m.natAbs : ℝ) + 3)) := by
    rwa [hnatAbs]
  let Q : ℕ := ⌊arcP n⌋₊
  have hPpos : 0 < arcP n := Real.rpow_pos_of_pos hnposR _
  have hQle : (Q : ℝ) ≤ arcP n := Nat.floor_le (Real.rpow_nonneg hnposR.le _)
  let J : ℕ → ℂ := fun q =>
    ∫ β in Set.Icc (-(1 / ((q : ℝ) * arcQ n₁ n))) (1 / ((q : ℝ) * arcQ n₁ n)),
      (∫ t in Set.Icc (cutoff n₁ n) (n : ℝ), e (β * t)) *
        (∫ t in Set.Icc (Real.sqrt (cutoff n₁ n)) (Real.sqrt (n : ℝ)), e (β * t ^ 2)) ^ 2 *
        e (-(β * (m : ℝ)))
  have hL_eq : (∑ q ∈ Finset.Icc 1 Q,
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        (residueSum q a 1 * residueSum q a 2 ^ 2 *
            e (-(a : ℝ) * (m : ℝ) / q) / (Nat.totient q : ℂ) ^ 3) * J q) =
      ∑ q ∈ Finset.Icc 1 Q, singularCoefficient m q * J q := by
    apply Finset.sum_congr rfl
    intro q hq
    exact sum_local_phase_eq_singularCoefficient_k7q2 q m (J q)
  have hS_range : (∑ q ∈ Finset.range (Q + 1), singularCoefficient m q) =
      ∑ q ∈ Finset.Icc 1 Q, singularCoefficient m q := by
    have hrange : Finset.range (Q + 1) = insert 0 (Finset.Icc 1 Q) := by
      ext q; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), singularCoefficient_zero, zero_add]
  have hSc_re : (∑ q ∈ Finset.Icc 1 Q, singularCoefficient m q) =
      (((∑ q ∈ Finset.Icc 1 Q, singularCoefficient m q).re : ℝ) : ℂ) := by
    have hcast : (∑ q ∈ Finset.Icc 1 Q, singularCoefficient m q) =
        ((∑ q ∈ Finset.Icc 1 Q, (singularCoefficient m q).re : ℝ) : ℂ) := by
      push_cast
      apply Finset.sum_congr rfl
      intro q hq
      exact singularCoefficient_real_k7q2 m q
    have hre : (∑ q ∈ Finset.Icc 1 Q, singularCoefficient m q).re =
        ∑ q ∈ Finset.Icc 1 Q, (singularCoefficient m q).re := by
      rw [hcast]; simp
    rw [hre, ← hcast]
  have hMain : (((Real.pi / 4 * m * (∑ q ∈ Finset.range (Q + 1), singularCoefficient m q).re : ℝ) : ℂ)) =
      ((Real.pi / 4 * (m : ℝ) : ℝ) : ℂ) * (∑ q ∈ Finset.Icc 1 Q, singularCoefficient m q) := by
    rw [hS_range, hSc_re]; simp only [Complex.ofReal_re]; push_cast; ring
  let W : ℂ := ∫ β : ℝ,
    (∫ t in Set.Icc (cutoff n₁ n) (n : ℝ), e (β * t)) *
      (∫ t in Set.Icc (Real.sqrt (cutoff n₁ n)) (Real.sqrt (n : ℝ)), e (β * t ^ 2)) ^ 2 *
      e (-(β * (m : ℝ)))
  have hJ_bound : ∀ q ∈ Finset.Icc 1 Q,
      ‖J q - ((Real.pi / 4 * (m : ℝ) : ℝ) : ℂ)‖ ≤ (Real.pi + 3) * (n : ℝ) / Lv ^ 2 := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
    have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hqP : (q : ℝ) ≤ arcP n := le_trans (by exact_mod_cast hqQ) hQle
    have harcQunfold : arcQ n₁ n = (n : ℝ) * Lv ^ (-10 : ℤ) / arcP n := by
      dsimp [arcQ]
    have harcQpos : 0 < arcQ n₁ n := by
      rw [harcQunfold]; exact div_pos (mul_pos hnposR (zpow_pos hLvpos (-10))) hPpos
    let δ : ℝ := 1 / ((q : ℝ) * arcQ n₁ n)
    have hδpos : 0 < δ := by dsimp [δ]; positivity
    have hcutoff_unfold : cutoff n₁ n = (n : ℝ) * Lv ^ (-9 : ℤ) := by
      dsimp [cutoff]
    have hcutoff_pos : 0 < cutoff n₁ n := by
      rw [hcutoff_unfold]; exact mul_pos hnposR (zpow_pos hLvpos (-9))
    have hz9le : Lv ^ (-9 : ℤ) ≤ 1 := by
      rw [show (-9 : ℤ) = -(9 : ℤ) by norm_num, zpow_neg]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : (1 : ℝ) ≤ Lv))
    have hMleN : cutoff n₁ n ≤ (n : ℝ) := by
      rw [hcutoff_unfold]; nlinarith [hz9le, hnposR]
    have htail := norm_truncated_local_phase_sub_full_le_k7q2
      (M := cutoff n₁ n) (X := (n : ℝ)) (δ := δ) (m := (m : ℝ))
      hcutoff_pos hMleN hδpos
    have htail_bound : ‖J q - W‖ ≤ (4 * Real.pi ^ 3 * cutoff n₁ n * δ ^ 2)⁻¹ := by
      have h := htail.2
      simpa [J, W, δ] using h
    have hconv_eq := full_local_phase_eq_cutoff_convolution_k7q2
      (M := cutoff n₁ n) (X := (n : ℝ)) (m := (m : ℝ)) hcutoff_pos hMleN
    have hm3M : 3 * cutoff n₁ n < (m : ℝ) := by
      rw [hcutoff_unfold]
      have hL9ge : (12 : ℝ) ≤ Lv ^ 9 := by
        have h : (2 : ℝ) ^ 9 ≤ Lv ^ 9 := pow_le_pow_left₀ (by norm_num) hLv_ge2 9
        norm_num at h; linarith
      have hz9small : Lv ^ (-9 : ℤ) ≤ 1 / 12 := by
        rw [show (-9 : ℤ) = -(9 : ℤ) by norm_num, zpow_neg]
        have hpos9 : (0 : ℝ) < Lv ^ 9 := by positivity
        simpa [one_div] using (inv_le_inv₀ hpos9 (by norm_num : (0 : ℝ) < 12)).mpr hL9ge
      have hle1 : 3 * ((n : ℝ) * Lv ^ (-9 : ℤ)) ≤ (n : ℝ) / 4 := by
        nlinarith [hz9small, hnposR]
      linarith [hm_ge, hle1, hnposR]
    have hconv_bound := conv_area_bound_k7q2
      (M := cutoff n₁ n) (X := (n : ℝ)) (m := (m : ℝ))
      hcutoff_pos hMleN hmleR hm3M
    have hgeom : ‖W - ((Real.pi / 4 * (m : ℝ) : ℝ) : ℂ)‖ ≤
        2 * Real.sqrt (cutoff n₁ n * (m : ℝ)) + Real.pi * cutoff n₁ n / 4 := by
      have hW : W = _ := hconv_eq
      rw [hW]
      exact hconv_bound
    have hcutoff_eq : cutoff n₁ n = (n : ℝ) / Lv ^ 9 := by
      rw [hcutoff_unfold, show (-9 : ℤ) = -(9 : ℤ) by norm_num, zpow_neg]
      field_simp [hLvpos.ne']
    have hδ_lower : Lv ^ 10 / (n : ℝ) ≤ δ := by
      have hqarc : (q : ℝ) * arcQ n₁ n ≤ (n : ℝ) * Lv ^ (-10 : ℤ) := by
        rw [harcQunfold, mul_div_assoc', div_le_iff₀ hPpos]
        have hnonneg : 0 ≤ (n : ℝ) * Lv ^ (-10 : ℤ) :=
          mul_nonneg hnposR.le (le_of_lt (zpow_pos hLvpos (-10)))
        have h1 := mul_le_mul_of_nonneg_right hqP hnonneg
        rwa [mul_comm (arcP n) ((n : ℝ) * Lv ^ (-10 : ℤ))] at h1
      have hposden : 0 < (q : ℝ) * arcQ n₁ n := mul_pos hqposR harcQpos
      have hinv := one_div_le_one_div_of_le hposden hqarc
      have heq : 1 / ((n : ℝ) * Lv ^ (-10 : ℤ)) = Lv ^ 10 / (n : ℝ) := by
        rw [show (-10 : ℤ) = -(10 : ℤ) by norm_num, zpow_neg]
        field_simp [hnposR.ne', hLvpos.ne']
      rw [heq] at hinv
      simpa [δ] using hinv
    have hE := local_error_bound_k7q2 (M := cutoff n₁ n) (m := (m : ℝ)) (n := (n : ℝ))
      (Lv := Lv) (δ := δ) hLv_ge2 hnposR hcutoff_pos hcutoff_eq hm_ge hmleR hδpos hδ_lower
    have hsplit : J q - ((Real.pi / 4 * (m : ℝ) : ℝ) : ℂ) = (J q - W) + (W - ((Real.pi / 4 * (m : ℝ) : ℝ) : ℂ)) := by ring
    rw [hsplit]
    have hE' : (4 * Real.pi ^ 3 * cutoff n₁ n * δ ^ 2)⁻¹ +
        (2 * Real.sqrt (cutoff n₁ n * (m : ℝ)) + Real.pi * cutoff n₁ n / 4) ≤
        (Real.pi + 3) * (n : ℝ) / Lv ^ 2 := by
      simpa [add_comm, add_left_comm, add_assoc] using hE
    exact (norm_add_le _ _).trans ((add_le_add htail_bound hgeom).trans hE')
  have hSc_bound : (∑ q ∈ Finset.Icc 1 Q, ‖singularCoefficient m q‖) ≤ Ksum * B ^ 4 := by
    have hR3 : 3 ≤ m.natAbs := by
      have h3R : (3 : ℝ) ≤ (m : ℝ) := by linarith [hm_ge, hn4096R]
      have h3 : (3 : ℝ) ≤ (m.natAbs : ℝ) := by rwa [hnatAbs]
      exact_mod_cast h3
    have hcoeff := hKsum m (Finset.Icc 1 Q) (ne_of_gt hmpos) hR3 (fun q hq => (Finset.mem_Icc.mp hq).1)
    have hpow : (Real.log (Real.log ((m.natAbs : ℝ) + 3))) ^ 4 ≤ B ^ 4 :=
      pow_le_pow_left₀ hloglog_m_pos.le hloglog_m_le_B 4
    exact hcoeff.trans (mul_le_mul_of_nonneg_left hpow hKsum_nonneg)
  have hB5 : Kerr * B ^ 5 ≤ η / 4 * Lv ^ 2 := by
    apply B_absorption_k7q2 hKerr_nonneg hη hlog_n_ge1 hLv_lower hB_def
    have habs := hNabs n hNabs_le
    simpa [Kabs, cη, mul_assoc] using habs
  have hB5 : Kerr * B ^ 5 ≤ η / 4 * Lv ^ 2 := by
    apply B_absorption_k7q2 hKerr_nonneg hη hlog_n_ge1 hLv_lower hB_def
    simpa [Kabs, cη, mul_assoc] using hNabs n hNabs_le
  have hfin := final_sum_bound_k7q2 (I := Finset.Icc 1 Q) (c := singularCoefficient m) (J := J)
    (a := ((Real.pi / 4 * (m : ℝ) : ℝ) : ℂ)) hJ_bound hSc_bound hKsum_nonneg hη hnposR
    hBpos hLvpos hllpos hloglog_n1_le_B hB5
  have hgoal : (∑ q ∈ Finset.Icc 1 Q,
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        (residueSum q a 1 * residueSum q a 2 ^ 2 *
            e (-(a : ℝ) * (m : ℝ) / q) / (Nat.totient q : ℂ) ^ 3) * J q) -
      (((Real.pi / 4 * m * (∑ q ∈ Finset.range (Q + 1), singularCoefficient m q).re : ℝ) : ℂ)) =
      (∑ q ∈ Finset.Icc 1 Q, singularCoefficient m q * J q) -
        ((Real.pi / 4 * (m : ℝ) : ℝ) : ℂ) * (∑ q ∈ Finset.Icc 1 Q, singularCoefficient m q) := by
    rw [hL_eq, hMain]
  change ‖(∑ q ∈ Finset.Icc 1 Q,
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        (residueSum q a 1 * residueSum q a 2 ^ 2 *
            e (-(a : ℝ) * (m : ℝ) / q) / (Nat.totient q : ℂ) ^ 3) * J q) -
      (((Real.pi / 4 * m * (∑ q ∈ Finset.range (Q + 1), singularCoefficient m q).re : ℝ) : ℂ))‖ ≤
      η / 4 * (n : ℝ) / Real.log (Real.log (n₁ : ℝ))
  rw [hgoal]
  exact hfin
/-- LEAF: Step three of the major arc evaluation, the middle singular series
tail. The difference between the finite singular coefficient sum up to n and
the finite singular coefficient sum up to the arc numerator bound arcP n,
multiplied by pi m over four and viewed as a complex number, is at most a
quarter of the target tolerance. -/
theorem truncatedSeries_middle_tail (C η : ℝ) (hC : 1 < C) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ n₁ n : ℕ, N₀ ≤ n → n ≤ n₁ → (n₁ : ℝ) ≤ C * n →
      ∀ m : ℤ, (n : ℝ) - 82 * ((n₁ : ℝ) / Real.log n₁) ≤ m → m ≤ (n : ℤ) →
        ‖((Real.pi / 4 * m *
              (∑ q ∈ Finset.range (⌊arcP n⌋₊ + 1),
                singularCoefficient m q).re : ℝ) : ℂ) -
          ((Real.pi / 4 * m *
              (∑ q ∈ Finset.range (n + 1),
                singularCoefficient m q).re : ℝ) : ℂ)‖ ≤
            η / 4 * n / Real.log (Real.log n₁) := by
  classical
  obtain ⟨Nset, hNset⟩ := eventual_leaf_n1_h8w3p C hC
  let Cabs : ℝ := ((2 ^ 17 : ℝ) * ((16 ^ 17 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) *
    (3 * (5 ^ 256 : ℝ))
  let Kp : ℝ := (Real.pi / 4) * Cabs * (2 ^ (1 / 24 : ℝ)) * (4 / η) * C ^ (1 / 48 : ℝ)
  have hKp : 0 < Kp := by
    dsimp [Kp, Cabs]
    positivity
  have hexp : (1 / 48 : ℝ) < 5 / 168 := by norm_num
  obtain ⟨Npow, hNpow⟩ := exists_const_mul_rpow_le_h8w3p hKp hexp
  refine ⟨max (max Nset Npow) 16, ?_⟩
  intro n₁ n hN hle hratio m hlo hhi
  have hNset_le : Nset ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNpow_le : Npow ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hN
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hlogbig, hllpos, hllle⟩ := hNset n n₁ hNset_le hle hratio
  have hlogpos : 0 < Real.log n₁ := by linarith [hC]
  have hCpos : (0 : ℝ) < C := by linarith
  have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- m positive and bounded
  have hratio_le : 82 * ((n₁ : ℝ) / Real.log n₁) ≤ (n : ℝ) / 2 := by
    have h82 : 82 * (n₁ : ℝ) ≤ 82 * (C * (n : ℝ)) := by nlinarith
    have hdiv : 82 * ((n₁ : ℝ) / Real.log n₁) =
        (82 * (n₁ : ℝ)) / Real.log n₁ := by ring
    rw [hdiv]
    have hmid : (82 * (n₁ : ℝ)) / Real.log n₁ ≤ (82 * (C * (n : ℝ))) / Real.log n₁ :=
      div_le_div_of_nonneg_right h82 hlogpos.le
    have hlast : (82 * (C * (n : ℝ))) / Real.log n₁ ≤ (n : ℝ) / 2 := by
      rw [div_le_iff₀ hlogpos]
      have hmul : 164 * C * (n : ℝ) ≤ Real.log n₁ * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_right hlogbig hnposR.le
        linarith
      nlinarith
    exact hmid.trans hlast
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm0 : m ≠ 0 := by
    intro hz
    rw [hz] at hm_real_pos
    norm_num at hm_real_pos
  have hm_nonneg : (0 : ℤ) ≤ m := by exact_mod_cast le_of_lt hm_real_pos
  have habs_int : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_nonneg
  have hnat_le_n : m.natAbs ≤ n := by
    have h2 : (m.natAbs : ℤ) ≤ (n : ℤ) := by rwa [habs_int]
    exact_mod_cast h2
  have hmabs_le : (m.natAbs : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat_le_n
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hsum_m_plus : (m.natAbs : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
  -- arc floor K
  let K := ⌊arcP n⌋₊
  have h10pow : (42 : ℝ) ≤ (10 : ℝ) ^ 20 := by norm_num
  have htermpow : (1 : ℝ) / (10 : ℝ) ^ 20 ≤ 1 / 42 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    simpa using h10pow
  have hexp1 : (1 / 6 - 1 / 10 ^ 20 : ℝ) ≤ 1 := by
    have h1 : (1 / 6 : ℝ) ≤ 1 := by norm_num
    have h2 : (0 : ℝ) ≤ 1 / (10 : ℝ) ^ 20 := by positivity
    linarith
  have hexp2 : (1 / 7 : ℝ) ≤ 1 / 6 - 1 / 10 ^ 20 := by
    have h1 : (1 : ℝ) / 6 - 1 / 42 = 1 / 7 := by norm_num
    linarith
  have harc_le_n : arcP n ≤ (n : ℝ) := by
    unfold arcP
    conv_rhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1R hexp1
  have hKle_n : K ≤ n := by
    have hmono := Nat.floor_mono harc_le_n
    simpa [K] using hmono
  have hKle : K + 1 ≤ n + 1 := by omega
  let S_Q : ℂ := ∑ q ∈ Finset.range (K + 1), singularCoefficient m q
  let S_n : ℂ := ∑ q ∈ Finset.range (n + 1), singularCoefficient m q
  -- difference identity
  have hdiff_sum : S_n - S_Q =
      ∑ q ∈ Finset.Ico (K + 1) (n + 1), singularCoefficient m q := by
    dsimp [S_n, S_Q]
    exact sum_range_sub_range_h8w3p (fun q => singularCoefficient m q) hKle
  -- tail estimate with X = n^(1/7)
  have hXpos : (0 : ℝ) < (n : ℝ) ^ (1 / 7 : ℝ) := Real.rpow_pos_of_pos hnposR _
  have hEge : ∀ q ∈ Finset.Ico (K + 1) (n + 1),
      (n : ℝ) ^ (1 / 7 : ℝ) ≤ (q : ℝ) := by
    intro q hq
    have hqK : K + 1 ≤ q := (Finset.mem_Ico.mp hq).1
    have harc_ge : (n : ℝ) ^ (1 / 7 : ℝ) ≤ arcP n := by
      unfold arcP
      exact Real.rpow_le_rpow_of_exponent_le hn1R hexp2
    have hlt : arcP n < (K : ℝ) + 1 := by
      dsimp [K]
      exact Nat.lt_floor_add_one (arcP n)
    have hKle_q : (K : ℝ) + 1 ≤ (q : ℝ) := by
      have : ((K + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqK
      simpa using this
    linarith
  have htail_sum := singularCoeff_sum_tail_h8w3p m hm0 (Finset.Ico (K + 1) (n + 1))
    hXpos hEge
  have hsqrtX : Real.sqrt ((n : ℝ) ^ (1 / 7 : ℝ)) = (n : ℝ) ^ (1 / 14 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul hnposR.le (1 / 7 : ℝ) (1 / 2 : ℝ)]
    norm_num
  have htail_bound : ‖∑ q ∈ Finset.Ico (K + 1) (n + 1), singularCoefficient m q‖ ≤
      Cabs * ((m.natAbs : ℝ) + 1) ^ (1 / 24 : ℝ) / (n : ℝ) ^ (1 / 14 : ℝ) := by
    rw [hsqrtX] at htail_sum
    calc ‖∑ q ∈ Finset.Ico (K + 1) (n + 1), singularCoefficient m q‖
        ≤ ∑ q ∈ Finset.Ico (K + 1) (n + 1), ‖singularCoefficient m q‖ :=
          norm_sum_le _ _
      _ ≤ ((2 ^ 17 : ℝ) * ((16 ^ 17 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) *
            ((3 * (5 ^ 256 : ℝ)) * ((m.natAbs : ℝ) + 1) ^ (1 / 24 : ℝ)) /
            (n : ℝ) ^ (1 / 14 : ℝ) := htail_sum
      _ = Cabs * ((m.natAbs : ℝ) + 1) ^ (1 / 24 : ℝ) / (n : ℝ) ^ (1 / 14 : ℝ) := by
          dsimp [Cabs]; ring
  -- complex difference bound
  have hnorm_eq : ‖((Real.pi / 4 * m * (S_Q).re : ℝ) : ℂ) -
      ((Real.pi / 4 * m * (S_n).re : ℝ) : ℂ)‖ =
      |Real.pi / 4 * (m : ℝ) * ((S_Q).re - (S_n).re)| := by
    rw [← Complex.ofReal_sub]
    rw [Complex.norm_real]
    congr 1
    push_cast
    ring
  have hnorm_le : ‖((Real.pi / 4 * m * (S_Q).re : ℝ) : ℂ) -
      ((Real.pi / 4 * m * (S_n).re : ℝ) : ℂ)‖ ≤
      (Real.pi / 4 * (m : ℝ)) *
        ‖∑ q ∈ Finset.Ico (K + 1) (n + 1), singularCoefficient m q‖ := by
    rw [hnorm_eq]
    have hcoef : 0 ≤ Real.pi / 4 * (m : ℝ) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    have hre : |(S_Q).re - (S_n).re| ≤ ‖S_Q - S_n‖ := by
      have h := Complex.abs_re_le_norm (S_Q - S_n)
      simpa [Complex.sub_re] using h
    have hdiffnorm : ‖S_Q - S_n‖ =
        ‖∑ q ∈ Finset.Ico (K + 1) (n + 1), singularCoefficient m q‖ := by
      rw [show S_Q - S_n = -(S_n - S_Q) by ring, norm_neg, hdiff_sum]
    calc |Real.pi / 4 * (m : ℝ) * ((S_Q).re - (S_n).re)|
        = |Real.pi / 4 * (m : ℝ)| * |(S_Q).re - (S_n).re| := abs_mul _ _
      _ = (Real.pi / 4 * (m : ℝ)) * |(S_Q).re - (S_n).re| := by
          rw [abs_of_nonneg hcoef]
      _ ≤ (Real.pi / 4 * (m : ℝ)) * ‖S_Q - S_n‖ :=
          mul_le_mul_of_nonneg_left hre hcoef
      _ = _ := by rw [hdiffnorm]
  -- power simplifications
  have h_plus_bound : ((m.natAbs : ℝ) + 1) ^ (1 / 24 : ℝ) ≤
      (2 : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ) := by
    have hnonneg : 0 ≤ (m.natAbs : ℝ) + 1 := by positivity
    have h1 : ((m.natAbs : ℝ) + 1) ^ (1 / 24 : ℝ) ≤
        (2 * (n : ℝ)) ^ (1 / 24 : ℝ) :=
      Real.rpow_le_rpow hnonneg hsum_m_plus (by norm_num)
    have h2 : (2 * (n : ℝ)) ^ (1 / 24 : ℝ) =
        (2 : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ) :=
      Real.mul_rpow (by norm_num) hnposR.le
    exact h1.trans_eq h2
  have hn_power_mul : (n : ℝ) * ((n : ℝ) ^ (1 / 24 : ℝ) / (n : ℝ) ^ (1 / 14 : ℝ)) =
      (n : ℝ) ^ (163 / 168 : ℝ) := by
    have hdiv : (n : ℝ) ^ (1 / 24 : ℝ) / (n : ℝ) ^ (1 / 14 : ℝ) =
        (n : ℝ) ^ ((1 / 24 : ℝ) - (1 / 14 : ℝ)) :=
      (Real.rpow_sub hnposR (1 / 24 : ℝ) (1 / 14 : ℝ)).symm
    calc (n : ℝ) * ((n : ℝ) ^ (1 / 24 : ℝ) / (n : ℝ) ^ (1 / 14 : ℝ))
        = (n : ℝ) * (n : ℝ) ^ ((1 / 24 : ℝ) - (1 / 14 : ℝ)) := by rw [hdiv]
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((1 / 24 : ℝ) - (1 / 14 : ℝ)) := by
            rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 : ℝ) + ((1 / 24 : ℝ) - (1 / 14 : ℝ))) :=
            (Real.rpow_add hnposR (1 : ℝ) ((1 / 24 : ℝ) - (1 / 14 : ℝ))).symm
      _ = (n : ℝ) ^ (163 / 168 : ℝ) := by congr 1; norm_num
  -- crude LHS bound
  have hLHS_crude : ‖((Real.pi / 4 * m * (S_Q).re : ℝ) : ℂ) -
      ((Real.pi / 4 * m * (S_n).re : ℝ) : ℂ)‖ ≤
      ((Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ)) * (n : ℝ) ^ (163 / 168 : ℝ) := by
    calc _ ≤ (Real.pi / 4 * (m : ℝ)) *
          (Cabs * ((m.natAbs : ℝ) + 1) ^ (1 / 24 : ℝ) / (n : ℝ) ^ (1 / 14 : ℝ)) :=
          hnorm_le.trans (mul_le_mul_of_nonneg_left htail_bound (by positivity))
      _ ≤ (Real.pi / 4 * (n : ℝ)) *
          (Cabs * ((2 : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ)) /
            (n : ℝ) ^ (1 / 14 : ℝ)) := by
          have hmle_real : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhi
          have hmle : (Real.pi / 4 * (m : ℝ)) ≤ Real.pi / 4 * (n : ℝ) := by
            have hpi : 0 ≤ Real.pi / 4 := by positivity
            exact mul_le_mul_of_nonneg_left hmle_real hpi
          have hinner := mul_le_mul_of_nonneg_left h_plus_bound
            (show 0 ≤ Cabs / (n : ℝ) ^ (1 / 14 : ℝ) by positivity)
          -- easier nlinarith-style with exact factor
          have hinner2 : Cabs * ((m.natAbs : ℝ) + 1) ^ (1 / 24 : ℝ) / (n : ℝ) ^ (1 / 14 : ℝ)
              ≤ Cabs * ((2 : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ)) /
                (n : ℝ) ^ (1 / 14 : ℝ) := by
            apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hnposR.le _)
            exact mul_le_mul_of_nonneg_left h_plus_bound (by positivity)
          exact mul_le_mul hmle hinner2 (by positivity) (by positivity)
      _ = ((Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ)) * (n : ℝ) ^ (163 / 168 : ℝ) := by
          have h1 : (Real.pi / 4 * (n : ℝ)) *
              (Cabs * ((2 : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ)) /
                (n : ℝ) ^ (1 / 14 : ℝ)) =
              (Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ) *
                ((n : ℝ) * ((n : ℝ) ^ (1 / 24 : ℝ) / (n : ℝ) ^ (1 / 14 : ℝ))) := by
            ring
          rw [h1, hn_power_mul]
  -- final power comparison
  have hKp_pos_calc : 0 < (Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ) * (4 / η) *
      C ^ (1 / 48 : ℝ) := by
    dsimp [Cabs]
    positivity
  have hpow_cmp := hNpow n hNpow_le
  have hpow_cmp' : Kp * (n : ℝ) ^ (1 / 48 : ℝ) ≤ (n : ℝ) ^ (5 / 168 : ℝ) := hpow_cmp
  have hD_bound : Real.log (Real.log n₁) ≤ C ^ (1 / 48 : ℝ) * (n : ℝ) ^ (1 / 48 : ℝ) := hllle
  have hKdn : ((Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ)) *
        Real.log (Real.log n₁) * (4 / η) ≤ (n : ℝ) ^ (5 / 168 : ℝ) := by
    have hcoefnonneg : 0 ≤ (Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ) * (4 / η) := by
      dsimp [Cabs]; positivity
    have h1 := mul_le_mul_of_nonneg_left hD_bound hcoefnonneg
    have h2 : ((Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ) * (4 / η)) *
          (C ^ (1 / 48 : ℝ) * (n : ℝ) ^ (1 / 48 : ℝ)) =
        Kp * (n : ℝ) ^ (1 / 48 : ℝ) := by
      dsimp [Kp]; ring
    calc ((Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ)) *
          Real.log (Real.log n₁) * (4 / η)
        = ((Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ) * (4 / η)) *
            Real.log (Real.log n₁) := by ring
      _ ≤ ((Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ) * (4 / η)) *
            (C ^ (1 / 48 : ℝ) * (n : ℝ) ^ (1 / 48 : ℝ)) := h1
      _ = Kp * (n : ℝ) ^ (1 / 48 : ℝ) := h2
      _ ≤ (n : ℝ) ^ (5 / 168 : ℝ) := hpow_cmp'
  have hDpos : 0 < Real.log (Real.log n₁) := hllpos
  have hfinal_pow : ((Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ)) *
        (n : ℝ) ^ (163 / 168 : ℝ) ≤ η / 4 * (n : ℝ) / Real.log (Real.log n₁) := by
    have hpow_div : (n : ℝ) ^ (163 / 168 : ℝ) =
        (n : ℝ) / (n : ℝ) ^ (5 / 168 : ℝ) := by
      have hd : (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (5 / 168 : ℝ) =
          (n : ℝ) ^ (1 - 5 / 168 : ℝ) :=
        (Real.rpow_sub hnposR (1 : ℝ) (5 / 168 : ℝ)).symm
      have h1 : (n : ℝ) ^ (1 : ℝ) = (n : ℝ) := Real.rpow_one (n : ℝ)
      have h2 : (1 : ℝ) - 5 / 168 = 163 / 168 := by norm_num
      rw [← h2, ← hd, Real.rpow_one]
    rw [hpow_div]
    rw [le_div_iff₀ hDpos]
    have hpow5pos : 0 < (n : ℝ) ^ (5 / 168 : ℝ) := Real.rpow_pos_of_pos hnposR _
    have hprod := mul_le_mul_of_nonneg_right hKdn
      (show 0 ≤ (n : ℝ) / (n : ℝ) ^ (5 / 168 : ℝ) by positivity)
    have hcancel : (n : ℝ) ^ (5 / 168 : ℝ) * ((n : ℝ) / (n : ℝ) ^ (5 / 168 : ℝ)) = (n : ℝ) := by
      field_simp [hpow5pos.ne']
    have hprod2 : ((Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ)) *
        Real.log (Real.log n₁) * (4 / η) *
          ((n : ℝ) / (n : ℝ) ^ (5 / 168 : ℝ)) ≤ (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hKdn
        (show 0 ≤ (n : ℝ) / (n : ℝ) ^ (5 / 168 : ℝ) by positivity)
      rw [hcancel] at this
      exact this
    have hmul2 := mul_le_mul_of_nonneg_right hprod2
      (show 0 ≤ η / 4 by positivity)
    -- (K*D*(4/η))*(n/n5)*(η/4) ≤ n*(η/4)
    have hsimp : ((Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ)) *
        Real.log (Real.log n₁) * (4 / η) *
          ((n : ℝ) / (n : ℝ) ^ (5 / 168 : ℝ)) * (η / 4) =
        (Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ) *
          ((n : ℝ) / (n : ℝ) ^ (5 / 168 : ℝ)) * Real.log (Real.log n₁) := by
      field_simp [hη.ne']
    have hgoal2 : (Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ) *
          ((n : ℝ) / (n : ℝ) ^ (5 / 168 : ℝ)) * Real.log (Real.log n₁) ≤
        η / 4 * (n : ℝ) := by
      calc _ = ((Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ)) *
            Real.log (Real.log n₁) * (4 / η) *
              ((n : ℝ) / (n : ℝ) ^ (5 / 168 : ℝ)) * (η / 4) := by
            rw [hsimp]
        _ ≤ (n : ℝ) * (η / 4) := hmul2
        _ = η / 4 * (n : ℝ) := by ring
    calc (Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ) *
          ((n : ℝ) / (n : ℝ) ^ (5 / 168 : ℝ)) * Real.log (Real.log n₁)
        = (Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ) *
            ((n : ℝ) / (n : ℝ) ^ (5 / 168 : ℝ)) * Real.log (Real.log n₁) := rfl
      _ ≤ η / 4 * (n : ℝ) := hgoal2
  have hfinal := hLHS_crude.trans hfinal_pow
  simpa [S_Q, S_n, K] using hfinal
/-- Hu page 193. The defining series is absolutely summable for a nonzero residual. -/
theorem singularCoefficient_norm_summable_of_ne_zero (r : ℤ) (hr0 : r ≠ 0) :
    Summable (fun q : ℕ => ‖singularCoefficient r (q + 1)‖) := by
  classical
  let Ctail1 : ℝ := ((2 ^ 17 : ℝ) * ((16 ^ 17 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) *
      ((3 * (5 ^ 256 : ℝ)) * ((r.natAbs : ℝ) + 1) ^ (1 / 24 : ℝ)) / Real.sqrt 1
  apply summable_of_sum_le (f := fun q : ℕ => ‖singularCoefficient r (q + 1)‖) (c := Ctail1)
  · intro q
    exact norm_nonneg _
  · intro u
    let E := u.image (fun q : ℕ => q + 1)
    have hinj : Set.InjOn (fun q : ℕ => q + 1) (↑u : Set ℕ) := by
      intro a ha b hb hab
      change a + 1 = b + 1 at hab
      omega
    have hEq : (∑ q ∈ u, ‖singularCoefficient r (q + 1)‖) =
        ∑ e ∈ E, ‖singularCoefficient r e‖ := by
      exact (Finset.sum_image (f := fun e : ℕ => ‖singularCoefficient r e‖)
        (g := fun q : ℕ => q + 1) hinj).symm
    have hEge : ∀ e ∈ E, (1 : ℝ) ≤ (e : ℝ) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨q, hq, rfl⟩
      norm_num
    have htail := singularCoeff_sum_tail_h8w3p r hr0 E one_pos hEge
    calc (∑ q ∈ u, ‖singularCoefficient r (q + 1)‖)
        = ∑ e ∈ E, ‖singularCoefficient r e‖ := hEq
      _ ≤ ((2 ^ 17 : ℝ) * ((16 ^ 17 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) *
            ((3 * (5 ^ 256 : ℝ)) * ((r.natAbs : ℝ) + 1) ^ (1 / 24 : ℝ)) /
            Real.sqrt 1 := htail
      _ = Ctail1 := by dsimp [Ctail1]
#print axioms singularCoefficient_norm_summable_of_ne_zero
/-- LEAF: Step four of the major arc evaluation, the outer singular series
tail. The difference between the infinite singular series and the finite
singular coefficient sum up to n, multiplied by pi m over four and viewed as
a complex number, is at most a quarter of the target tolerance. -/
theorem truncatedSeries_outer_tail (C η : ℝ) (hC : 1 < C) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ n₁ n : ℕ, N₀ ≤ n → n ≤ n₁ → (n₁ : ℝ) ≤ C * n →
      ∀ m : ℤ, (n : ℝ) - 82 * ((n₁ : ℝ) / Real.log n₁) ≤ m → m ≤ (n : ℤ) →
        ‖((Real.pi / 4 * m *
              (∑ q ∈ Finset.range (n + 1),
                singularCoefficient m q).re : ℝ) : ℂ) -
          ((Real.pi / 4 * m * singularSeries m : ℝ) : ℂ)‖ ≤
            η / 4 * n / Real.log (Real.log n₁) := by
  classical
  obtain ⟨Nset, hNset⟩ := eventual_leaf_n1_h8w3p C hC
  let Cabs : ℝ := ((2 ^ 17 : ℝ) * ((16 ^ 17 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) *
    (3 * (5 ^ 256 : ℝ))
  let Kp : ℝ := (Real.pi / 4) * Cabs * (2 ^ (1 / 24 : ℝ)) * (4 / η) * C ^ (1 / 48 : ℝ)
  have hKp : 0 < Kp := by
    dsimp [Kp, Cabs]
    positivity
  have hexp : (1 / 48 : ℝ) < 11 / 24 := by norm_num
  obtain ⟨Npow, hNpow⟩ := exists_const_mul_rpow_le_h8w3p hKp hexp
  refine ⟨max (max Nset Npow) 16, ?_⟩
  intro n₁ n hN hle hratio m hlo hhi
  have hNset_le : Nset ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNpow_le : Npow ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hN
  have hn1 : 1 ≤ n := by omega
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  obtain ⟨hlogbig, hllpos, hllle⟩ := hNset n n₁ hNset_le hle hratio
  have hlogpos : 0 < Real.log n₁ := by linarith [hC]
  have hCpos : (0 : ℝ) < C := by linarith
  have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hratio_le : 82 * ((n₁ : ℝ) / Real.log n₁) ≤ (n : ℝ) / 2 := by
    have h82 : 82 * (n₁ : ℝ) ≤ 82 * (C * (n : ℝ)) := by nlinarith
    have hdiv : 82 * ((n₁ : ℝ) / Real.log n₁) =
        (82 * (n₁ : ℝ)) / Real.log n₁ := by ring
    rw [hdiv]
    have hmid : (82 * (n₁ : ℝ)) / Real.log n₁ ≤ (82 * (C * (n : ℝ))) / Real.log n₁ :=
      div_le_div_of_nonneg_right h82 hlogpos.le
    have hlast : (82 * (C * (n : ℝ))) / Real.log n₁ ≤ (n : ℝ) / 2 := by
      rw [div_le_iff₀ hlogpos]
      have hmul : 164 * C * (n : ℝ) ≤ Real.log n₁ * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_right hlogbig hnposR.le
        linarith
      nlinarith
    exact hmid.trans hlast
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm0 : m ≠ 0 := by
    intro hz
    rw [hz] at hm_real_pos
    norm_num at hm_real_pos
  have hm_nonneg : (0 : ℤ) ≤ m := by exact_mod_cast le_of_lt hm_real_pos
  have hmle_real : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhi
  have habs_int : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_nonneg
  have hnat_le_n : m.natAbs ≤ n := by
    have h2 : (m.natAbs : ℤ) ≤ (n : ℤ) := by rwa [habs_int]
    exact_mod_cast h2
  have hmabs_le : (m.natAbs : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat_le_n
  have hsum_m_plus : (m.natAbs : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
  have hsum_norm := singularCoefficient_norm_summable_of_ne_zero m hm0
  have hsum : Summable (fun q : ℕ => singularCoefficient m (q + 1)) := hsum_norm.of_norm
  -- finite sum equals zero-index shifted
  have hfin_eq : (∑ q ∈ Finset.range (n + 1), singularCoefficient m q) =
      ∑ q ∈ Finset.range n, singularCoefficient m (q + 1) := by
    rw [Finset.sum_range_succ']
    simp [singularCoefficient_zero]
  -- tail tsum bound
  let Ctailn : ℝ := Cabs * ((m.natAbs : ℝ) + 1) ^ (1 / 24 : ℝ) / Real.sqrt (n : ℝ)
  have htsum_tail_bound : ‖∑' q : ℕ, singularCoefficient m (q + n + 1)‖ ≤ Ctailn := by
    have hfnonneg : ∀ q : ℕ, 0 ≤ ‖singularCoefficient m (q + n + 1)‖ := fun q => norm_nonneg _
    have hfbound : ∀ u : Finset ℕ,
        (∑ q ∈ u, ‖singularCoefficient m (q + n + 1)‖) ≤ Ctailn := by
      intro u
      let E := u.image (fun q : ℕ => q + n + 1)
      have hinj : Set.InjOn (fun q : ℕ => q + n + 1) (↑u : Set ℕ) := by
        intro a ha b hb hab
        change a + n + 1 = b + n + 1 at hab
        omega
      have hEq : (∑ q ∈ u, ‖singularCoefficient m (q + n + 1)‖) =
          ∑ e ∈ E, ‖singularCoefficient m e‖ := by
        exact (Finset.sum_image (f := fun e : ℕ => ‖singularCoefficient m e‖)
          (g := fun q : ℕ => q + n + 1) hinj).symm
      have hEge : ∀ e ∈ E, (n : ℝ) ≤ (e : ℝ) := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨q, hq, rfl⟩
        have hcast : ((q + n + 1 : ℕ) : ℝ) = (q : ℝ) + (n : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith [show (0 : ℝ) ≤ (q : ℝ) by exact Nat.cast_nonneg q]
      have htail := singularCoeff_sum_tail_h8w3p m hm0 E hnposR hEge
      calc (∑ q ∈ u, ‖singularCoefficient m (q + n + 1)‖)
          = ∑ e ∈ E, ‖singularCoefficient m e‖ := hEq
        _ ≤ ((2 ^ 17 : ℝ) * ((16 ^ 17 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) *
              ((3 * (5 ^ 256 : ℝ)) * ((m.natAbs : ℝ) + 1) ^ (1 / 24 : ℝ)) /
              Real.sqrt (n : ℝ) := htail
        _ = Ctailn := by dsimp [Cabs, Ctailn]; ring
    have hle := Real.tsum_le_of_sum_le hfnonneg hfbound
    have hshift_summ : Summable (fun q : ℕ => ‖singularCoefficient m (q + n + 1)‖) := by
      have h1 : Summable (fun q : ℕ => ‖singularCoefficient m ((q + n) + 1)‖) :=
        (summable_nat_add_iff n).mpr hsum_norm
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1
    exact (norm_tsum_le_tsum_norm hshift_summ).trans hle
  -- tsum subtraction
  have htsum_split := hsum.sum_add_tsum_nat_add n
  have htsum_diff : (∑' q : ℕ, singularCoefficient m (q + 1)) -
      (∑ q ∈ Finset.range n, singularCoefficient m (q + 1)) =
      ∑' q : ℕ, singularCoefficient m (q + n + 1) := by
    have hsplit2 : (∑' q : ℕ, singularCoefficient m (q + 1)) =
        (∑ q ∈ Finset.range n, singularCoefficient m (q + 1)) +
          ∑' q : ℕ, singularCoefficient m (q + n + 1) := by
      rw [← htsum_split]
    rw [hsplit2]
    abel
  -- complex difference bound
  let SN : ℂ := ∑ q ∈ Finset.range (n + 1), singularCoefficient m q
  let TS : ℂ := ∑' q : ℕ, singularCoefficient m (q + 1)
  have hnorm_eq : ‖((Real.pi / 4 * m * (SN).re : ℝ) : ℂ) -
      ((Real.pi / 4 * m * singularSeries m : ℝ) : ℂ)‖ =
      |Real.pi / 4 * (m : ℝ) * ((SN).re - (TS).re)| := by
    have hser : singularSeries m = (TS).re := rfl
    rw [hser]
    rw [← Complex.ofReal_sub]
    rw [Complex.norm_real]
    congr 1
    push_cast
    ring
  have hnorm_le : ‖((Real.pi / 4 * m * (SN).re : ℝ) : ℂ) -
      ((Real.pi / 4 * m * singularSeries m : ℝ) : ℂ)‖ ≤
      (Real.pi / 4 * (m : ℝ)) * Ctailn := by
    rw [hnorm_eq]
    have hcoef : 0 ≤ Real.pi / 4 * (m : ℝ) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    have hdiff_eq : (SN) - (TS) =
        -(∑' q : ℕ, singularCoefficient m (q + n + 1)) := by
      have h1 : (SN) = ∑ q ∈ Finset.range n, singularCoefficient m (q + 1) := by
        dsimp [SN]; exact hfin_eq
      dsimp [TS]
      rw [h1]
      linear_combination -htsum_diff
    have hre : |(SN).re - (TS).re| ≤ ‖(SN) - (TS)‖ := by
      have h := Complex.abs_re_le_norm ((SN) - (TS))
      simpa [Complex.sub_re] using h
    have hdiffnorm : ‖(SN) - (TS)‖ =
        ‖∑' q : ℕ, singularCoefficient m (q + n + 1)‖ := by
      rw [hdiff_eq, norm_neg]
    calc |Real.pi / 4 * (m : ℝ) * ((SN).re - (TS).re)|
        = |Real.pi / 4 * (m : ℝ)| * |(SN).re - (TS).re| := abs_mul _ _
      _ = (Real.pi / 4 * (m : ℝ)) * |(SN).re - (TS).re| := by rw [abs_of_nonneg hcoef]
      _ ≤ (Real.pi / 4 * (m : ℝ)) * ‖(SN) - (TS)‖ :=
          mul_le_mul_of_nonneg_left hre hcoef
      _ = (Real.pi / 4 * (m : ℝ)) *
            ‖∑' q : ℕ, singularCoefficient m (q + n + 1)‖ := by rw [hdiffnorm]
      _ ≤ (Real.pi / 4 * (m : ℝ)) * Ctailn :=
          mul_le_mul_of_nonneg_left htsum_tail_bound hcoef
  -- power algebra
  have hsqrtn : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (n : ℝ)
  have h_plus_bound : ((m.natAbs : ℝ) + 1) ^ (1 / 24 : ℝ) ≤
      (2 : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ) := by
    have hnonneg : 0 ≤ (m.natAbs : ℝ) + 1 := by positivity
    have h1 : ((m.natAbs : ℝ) + 1) ^ (1 / 24 : ℝ) ≤
        (2 * (n : ℝ)) ^ (1 / 24 : ℝ) :=
      Real.rpow_le_rpow hnonneg hsum_m_plus (by norm_num)
    have h2 : (2 * (n : ℝ)) ^ (1 / 24 : ℝ) =
        (2 : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ) :=
      Real.mul_rpow (by norm_num) hnposR.le
    exact h1.trans_eq h2
  have hn_power_mul : (n : ℝ) * ((n : ℝ) ^ (1 / 24 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) =
      (n : ℝ) ^ (13 / 24 : ℝ) := by
    have hdiv : (n : ℝ) ^ (1 / 24 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) =
        (n : ℝ) ^ ((1 / 24 : ℝ) - (1 / 2 : ℝ)) :=
      (Real.rpow_sub hnposR (1 / 24 : ℝ) (1 / 2 : ℝ)).symm
    calc (n : ℝ) * ((n : ℝ) ^ (1 / 24 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ))
        = (n : ℝ) * (n : ℝ) ^ ((1 / 24 : ℝ) - (1 / 2 : ℝ)) := by rw [hdiv]
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((1 / 24 : ℝ) - (1 / 2 : ℝ)) := by
            rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 : ℝ) + ((1 / 24 : ℝ) - (1 / 2 : ℝ))) :=
            (Real.rpow_add hnposR (1 : ℝ) ((1 / 24 : ℝ) - (1 / 2 : ℝ))).symm
      _ = (n : ℝ) ^ (13 / 24 : ℝ) := by congr 1; norm_num
  have hLHS_crude : ‖((Real.pi / 4 * m * (SN).re : ℝ) : ℂ) -
      ((Real.pi / 4 * m * singularSeries m : ℝ) : ℂ)‖ ≤
      ((Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ)) * (n : ℝ) ^ (13 / 24 : ℝ) := by
    have hmle : (Real.pi / 4 * (m : ℝ)) ≤ Real.pi / 4 * (n : ℝ) := by
      have hpi : 0 ≤ Real.pi / 4 := by positivity
      exact mul_le_mul_of_nonneg_left hmle_real hpi
    calc _ ≤ (Real.pi / 4 * (m : ℝ)) * Ctailn := hnorm_le
      _ ≤ (Real.pi / 4 * (n : ℝ)) * Ctailn := by
          have hposC : 0 ≤ Ctailn := by
            dsimp [Ctailn]
            positivity
          exact mul_le_mul_of_nonneg_right hmle hposC
      _ = (Real.pi / 4 * (n : ℝ)) *
          (Cabs * ((m.natAbs : ℝ) + 1) ^ (1 / 24 : ℝ) / Real.sqrt (n : ℝ)) := by
          dsimp [Ctailn]
      _ ≤ (Real.pi / 4 * (n : ℝ)) *
          (Cabs * ((2 : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ)) /
            (n : ℝ) ^ (1 / 2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hsqrtn]
          apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hnposR.le _)
          exact mul_le_mul_of_nonneg_left h_plus_bound (by positivity)
      _ = ((Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ)) * (n : ℝ) ^ (13 / 24 : ℝ) := by
          have h1 : (Real.pi / 4 * (n : ℝ)) *
              (Cabs * ((2 : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ)) /
                (n : ℝ) ^ (1 / 2 : ℝ)) =
              (Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ) *
                ((n : ℝ) * ((n : ℝ) ^ (1 / 24 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ))) := by ring
          rw [h1, hn_power_mul]
  have hpow_cmp := hNpow n hNpow_le
  have hKdn : ((Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ)) *
        Real.log (Real.log n₁) * (4 / η) ≤ (n : ℝ) ^ (11 / 24 : ℝ) := by
    have hcoefnonneg : 0 ≤ (Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ) * (4 / η) := by
      dsimp [Cabs]; positivity
    have h1 := mul_le_mul_of_nonneg_left hllle hcoefnonneg
    have h2 : ((Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ) * (4 / η)) *
          (C ^ (1 / 48 : ℝ) * (n : ℝ) ^ (1 / 48 : ℝ)) =
        Kp * (n : ℝ) ^ (1 / 48 : ℝ) := by
      dsimp [Kp]; ring
    calc ((Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ)) *
          Real.log (Real.log n₁) * (4 / η)
        = ((Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ) * (4 / η)) *
            Real.log (Real.log n₁) := by ring
      _ ≤ ((Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ) * (4 / η)) *
            (C ^ (1 / 48 : ℝ) * (n : ℝ) ^ (1 / 48 : ℝ)) := h1
      _ = Kp * (n : ℝ) ^ (1 / 48 : ℝ) := h2
      _ ≤ (n : ℝ) ^ (11 / 24 : ℝ) := hpow_cmp
  have hfinal_pow : ((Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ)) *
        (n : ℝ) ^ (13 / 24 : ℝ) ≤ η / 4 * (n : ℝ) / Real.log (Real.log n₁) := by
    have hpow_div : (n : ℝ) ^ (13 / 24 : ℝ) =
        (n : ℝ) / (n : ℝ) ^ (11 / 24 : ℝ) := by
      have hd : (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (11 / 24 : ℝ) =
          (n : ℝ) ^ (1 - 11 / 24 : ℝ) :=
        (Real.rpow_sub hnposR (1 : ℝ) (11 / 24 : ℝ)).symm
      have h2 : (1 : ℝ) - 11 / 24 = 13 / 24 := by norm_num
      rw [← h2, ← hd, Real.rpow_one]
    rw [hpow_div]
    rw [le_div_iff₀ hllpos]
    have hpow5pos : 0 < (n : ℝ) ^ (11 / 24 : ℝ) := Real.rpow_pos_of_pos hnposR _
    have hcancel : (n : ℝ) ^ (11 / 24 : ℝ) * ((n : ℝ) / (n : ℝ) ^ (11 / 24 : ℝ)) = (n : ℝ) := by
      field_simp [hpow5pos.ne']
    have hprod2 : ((Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ)) *
        Real.log (Real.log n₁) * (4 / η) *
          ((n : ℝ) / (n : ℝ) ^ (11 / 24 : ℝ)) ≤ (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hKdn
        (show 0 ≤ (n : ℝ) / (n : ℝ) ^ (11 / 24 : ℝ) by positivity)
      rw [hcancel] at this
      exact this
    have hmul2 := mul_le_mul_of_nonneg_right hprod2 (show 0 ≤ η / 4 by positivity)
    have hsimp : ((Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ)) *
        Real.log (Real.log n₁) * (4 / η) *
          ((n : ℝ) / (n : ℝ) ^ (11 / 24 : ℝ)) * (η / 4) =
        (Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ) *
          ((n : ℝ) / (n : ℝ) ^ (11 / 24 : ℝ)) * Real.log (Real.log n₁) := by
      field_simp [hη.ne']
    have hgoal2 : (Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ) *
          ((n : ℝ) / (n : ℝ) ^ (11 / 24 : ℝ)) * Real.log (Real.log n₁) ≤
        η / 4 * (n : ℝ) := by
      calc _ = ((Real.pi / 4) * Cabs * (2 : ℝ) ^ (1 / 24 : ℝ)) *
            Real.log (Real.log n₁) * (4 / η) *
              ((n : ℝ) / (n : ℝ) ^ (11 / 24 : ℝ)) * (η / 4) := by
            rw [hsimp]
        _ ≤ (n : ℝ) * (η / 4) := hmul2
        _ = η / 4 * (n : ℝ) := by ring
    exact hgoal2
  have hfinal := hLHS_crude.trans hfinal_pow
  simpa [SN] using hfinal
/-- The residual major arc asymptotic assembled from the four leaves. -/
theorem majorIntegral_asymptotic_residual_split (C η : ℝ) (hC : 1 < C) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ n₁ n : ℕ, N₀ ≤ n → n ≤ n₁ → (n₁ : ℝ) ≤ C * n →
      ∀ m : ℤ, (n : ℝ) - 82 * ((n₁ : ℝ) / Real.log n₁) ≤ m → m ≤ (n : ℤ) →
        ‖majorIntegral n₁ n m - ((Real.pi / 4 * m * singularSeries m : ℝ) : ℂ)‖ ≤
          η * n / Real.log (Real.log n₁) := by
  obtain ⟨N₁, h₁⟩ := majorIntegral_localMain_approx C η hC hη
  obtain ⟨N₂, h₂⟩ := localMain_truncatedSeries_eval C η hC hη
  obtain ⟨N₃, h₃⟩ := truncatedSeries_middle_tail C η hC hη
  obtain ⟨N₄, h₄⟩ := truncatedSeries_outer_tail C η hC hη
  refine ⟨max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro n₁ n hN hle hratio m hlo hhi
  have hN₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN₃ : N₃ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₄ : N₄ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  let L : ℂ :=
    ∑ q ∈ Finset.Icc 1 ⌊arcP n⌋₊,
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        (residueSum q a 1 * residueSum q a 2 ^ 2 *
            e (-(a : ℝ) * (m : ℝ) / q) / (Nat.totient q : ℂ) ^ 3) *
          ∫ β in Set.Icc (-(1 / ((q : ℝ) * arcQ n₁ n)))
              (1 / ((q : ℝ) * arcQ n₁ n)),
            (∫ t in Set.Icc (cutoff n₁ n) (n : ℝ), e (β * t)) *
              (∫ t in Set.Icc (Real.sqrt (cutoff n₁ n))
                  (Real.sqrt (n : ℝ)), e (β * t ^ 2)) ^ 2 *
              e (-(β * (m : ℝ)))
  let MQ : ℂ :=
    ((Real.pi / 4 * m *
        (∑ q ∈ Finset.range (⌊arcP n⌋₊ + 1),
          singularCoefficient m q).re : ℝ) : ℂ)
  let MN : ℂ :=
    ((Real.pi / 4 * m *
        (∑ q ∈ Finset.range (n + 1),
          singularCoefficient m q).re : ℝ) : ℂ)
  let MI : ℂ := ((Real.pi / 4 * m * singularSeries m : ℝ) : ℂ)
  have e₁ : ‖majorIntegral n₁ n m - L‖ ≤ η / 4 * n / Real.log (Real.log n₁) := by
    simpa only [L] using h₁ n₁ n hN₁ hle hratio m hlo hhi
  have e₂ : ‖L - MQ‖ ≤ η / 4 * n / Real.log (Real.log n₁) := by
    simpa only [L, MQ] using h₂ n₁ n hN₂ hle hratio m hlo hhi
  have e₃ : ‖MQ - MN‖ ≤ η / 4 * n / Real.log (Real.log n₁) := by
    simpa only [MN, MQ] using h₃ n₁ n hN₃ hle hratio m hlo hhi
  have e₄ : ‖MN - MI‖ ≤ η / 4 * n / Real.log (Real.log n₁) := by
    simpa only [MN, MI] using h₄ n₁ n hN₄ hle hratio m hlo hhi
  have hsplit : majorIntegral n₁ n m - MI =
      (majorIntegral n₁ n m - L) + (L - MQ) + (MQ - MN) + (MN - MI) := by
    abel
  have ht : ‖(majorIntegral n₁ n m - L) + (L - MQ) + (MQ - MN) + (MN - MI)‖ ≤
      ‖majorIntegral n₁ n m - L‖ + ‖L - MQ‖ + ‖MQ - MN‖ + ‖MN - MI‖ := by
    calc ‖(majorIntegral n₁ n m - L) + (L - MQ) + (MQ - MN) + (MN - MI)‖
        ≤ ‖(majorIntegral n₁ n m - L) + (L - MQ) + (MQ - MN)‖ + ‖MN - MI‖ :=
          norm_add_le _ _
      _ ≤ ‖(majorIntegral n₁ n m - L) + (L - MQ)‖ + ‖MQ - MN‖ + ‖MN - MI‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ ‖majorIntegral n₁ n m - L‖ + ‖L - MQ‖ + ‖MQ - MN‖ + ‖MN - MI‖ := by
          gcongr
          exact norm_add_le _ _
  rw [← show MI = ((Real.pi / 4 * m * singularSeries m : ℝ) : ℂ) from rfl, hsplit]
  calc ‖(majorIntegral n₁ n m - L) + (L - MQ) + (MQ - MN) + (MN - MI)‖
      ≤ ‖majorIntegral n₁ n m - L‖ + ‖L - MQ‖ + ‖MQ - MN‖ + ‖MN - MI‖ := ht
    _ ≤ η / 4 * n / Real.log (Real.log n₁) + η / 4 * n / Real.log (Real.log n₁) +
          η / 4 * n / Real.log (Real.log n₁) + η / 4 * n / Real.log (Real.log n₁) := by
        linarith [e₁, e₂, e₃, e₄]
    _ = η * n / Real.log (Real.log n₁) := by ring
end LeanLab.Hathi2021.Decomp570aLeavesMajor
