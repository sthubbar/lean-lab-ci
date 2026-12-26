import LeanLab.HelfgottMajor.SPLIT_LEAF_main_term_lower_bound

/-!
# Negation of `LEAF_partial_sum_lower_bound`

The leaf asserts a lower bound for the finite partial sum at every primitive
character modulo seven and every point of the half box. For the quadratic
character modulo seven at the boundary point with real part one half and
imaginary part tending to zero, the left side tends to a value strictly below
the claimed right side, so the leaf is false.
-/

namespace LeanLab.HelfgottMajor.DecompF8919
open Complex

private lemma z65579_sq_k7q2 : (3 : ZMod 7) ^ 2 = 2 := by decide
private lemma z65579_sq2_k7q2 : (2 : ZMod 7) ^ 2 = 4 := by decide
private lemma z65579_3_ne0_k7q2 : (3 : ZMod 7) ≠ 0 := by decide
private lemma z65579_2_ne0_k7q2 : (2 : ZMod 7) ≠ 0 := by decide
private lemma z65579_nsq3_k7q2 : ¬ IsSquare (3 : ZMod 7) := by decide
private lemma z65579_nsq5_k7q2 : ¬ IsSquare (5 : ZMod 7) := by decide
private lemma z65579_nsq6_k7q2 : ¬ IsSquare (6 : ZMod 7) := by decide

private lemma real_rpow_neg_half_k7q2 {m : ℕ} (hm : 0 < m) :
    (((m : ℝ) / 7) ^ (-(1/2 : ℝ))) = Real.sqrt 7 / Real.sqrt (m : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [Real.rpow_neg (by positivity) (1 / 2), ← Real.sqrt_eq_rpow]
  rw [Real.sqrt_div hm0.le]
  rw [inv_div]

private lemma complex_rpow_half_k7q2 {m : ℕ} (hm : 0 < m) :
    (((m : ℂ) / 7) ^ (-(1/2 : ℂ))) = Complex.ofReal (Real.sqrt 7 / Real.sqrt (m : ℝ)) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpos : (0 : ℝ) ≤ (m : ℝ) / 7 := by positivity
  have hcp : ((((m : ℝ) / 7 : ℝ) : ℂ) ^ (-(1/2 : ℂ))) =
      Complex.ofReal (((m : ℝ) / 7) ^ (-(1/2 : ℝ))) := by
    have h := (Complex.ofReal_cpow hpos (-(1/2 : ℝ))).symm
    simpa using h
  have hbase : (m : ℂ) / 7 = (((m : ℝ) / 7 : ℝ) : ℂ) := by push_cast; ring
  rw [hbase, hcp]
  congr 1
  exact real_rpow_neg_half_k7q2 hm

private lemma le_sqrt7_div_sqrt_iff_k7q2 {m : ℝ} (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r) :
    r ≤ Real.sqrt 7 / Real.sqrt m ↔ r ^ 2 * (m / 7) ≤ 1 := by
  have hs : 0 < Real.sqrt (m / 7) := Real.sqrt_pos.mpr (by positivity)
  have heq : Real.sqrt 7 / Real.sqrt m = 1 / Real.sqrt (m / 7) := by
    rw [Real.sqrt_div hm.le]
    rw [one_div, inv_div]
  rw [heq, le_div_iff₀ hs]
  constructor
  · intro h
    have h1 : (r * Real.sqrt (m / 7)) ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, Real.sq_sqrt (by positivity), one_pow] at h1
    exact h1
  · intro h
    have h1 : (r * Real.sqrt (m / 7)) ^ 2 ≤ (1 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
      exact h
    have := (sq_le_sq₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 1)).mp h1
    simpa using this

private lemma sqrt7_div_sqrt_le_iff_k7q2 {m : ℝ} (hm : 0 < m) {r : ℝ} (hr : 0 < r) :
    Real.sqrt 7 / Real.sqrt m ≤ r ↔ 1 ≤ r ^ 2 * (m / 7) := by
  have hs : 0 < Real.sqrt (m / 7) := Real.sqrt_pos.mpr (by positivity)
  have heq : Real.sqrt 7 / Real.sqrt m = 1 / Real.sqrt (m / 7) := by
    rw [Real.sqrt_div hm.le]
    rw [one_div, inv_div]
  rw [heq, div_le_iff₀ hs]
  constructor
  · intro h
    have h1 : (1 : ℝ) ^ 2 ≤ (r * Real.sqrt (m / 7)) ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
    rw [mul_pow, Real.sq_sqrt (by positivity), one_pow] at h1
    exact h1
  · intro h
    have h1 : (1 : ℝ) ^ 2 ≤ (r * Real.sqrt (m / 7)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
      exact h
    have := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (by positivity)).mp h1
    simpa using this

theorem not_LEAF_partial_sum_lower_bound :
    ¬ (type_of% @LeanLab.HelfgottMajor.DecompF8919.LEAF_partial_sum_lower_bound) := by
  intro H
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  haveI : NeZero 7 := ⟨by decide⟩
  let χ : DirichletCharacter ℂ 7 := (quadraticChar (ZMod 7)).ringHomComp (Int.castRingHom ℂ)
  have hprim : χ.IsPrimitive := by
    have hne : χ ≠ 1 := by
      intro h
      have h3 : χ ((3 : ℕ) : ZMod 7) = 1 := by
        rw [h]
        exact MulChar.one_apply (isUnit_iff_ne_zero.mpr z65579_3_ne0_k7q2)
      have hq : quadraticChar (ZMod 7) (3 : ZMod 7) = -1 := by
        rw [quadraticChar_neg_one_iff_not_isSquare]
        exact z65579_nsq3_k7q2
      simp [χ, MulChar.ringHomComp_apply, hq] at h3
      norm_num at h3
    rcases (Nat.dvd_prime (Fact.out : Nat.Prime 7)).mp χ.conductor_dvd_level with h | h
    · exact False.elim (hne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h))
    · exact h
  have hm3z : quadraticChar (ZMod 7) (3 : ZMod 7) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare]; exact z65579_nsq3_k7q2
  have hm5z : quadraticChar (ZMod 7) (5 : ZMod 7) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare]; exact z65579_nsq5_k7q2
  have hm6z : quadraticChar (ZMod 7) (6 : ZMod 7) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare]; exact z65579_nsq6_k7q2
  have h2z : quadraticChar (ZMod 7) (2 : ZMod 7) = 1 := by
    have := quadraticChar_sq_one' (F := ZMod 7) (a := (3 : ZMod 7)) z65579_3_ne0_k7q2
    rwa [z65579_sq_k7q2] at this
  have h4z : quadraticChar (ZMod 7) (4 : ZMod 7) = 1 := by
    have := quadraticChar_sq_one' (F := ZMod 7) (a := (2 : ZMod 7)) z65579_2_ne0_k7q2
    rwa [z65579_sq2_k7q2] at this
  have v1 : χ (1 : ℕ) = 1 := by simp [χ, MulChar.ringHomComp_apply]
  have v2 : χ (2 : ℕ) = 1 := by simp [χ, MulChar.ringHomComp_apply, h2z]
  have v3 : χ (3 : ℕ) = -1 := by simp [χ, MulChar.ringHomComp_apply, hm3z]
  have v4 : χ (4 : ℕ) = 1 := by simp [χ, MulChar.ringHomComp_apply, h4z]
  have v5 : χ (5 : ℕ) = -1 := by simp [χ, MulChar.ringHomComp_apply, hm5z]
  have v6 : χ (6 : ℕ) = -1 := by simp [χ, MulChar.ringHomComp_apply, hm6z]
  let sfun : ℝ → ℂ := fun t => (⟨(1/2 : ℝ), t⟩ : ℂ)
  let F : ℝ → ℂ := fun t =>
    ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
      (∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-(sfun t)))
  let C : ℝ := (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-(1/2 : ℝ))) / 2 + 1
  let S : ℝ :=
    (Real.sqrt 7 / Real.sqrt (1 : ℝ) + Real.sqrt 7 / Real.sqrt (2 : ℝ) - Real.sqrt 7 / Real.sqrt (3 : ℝ) + Real.sqrt 7 / Real.sqrt (4 : ℝ) - Real.sqrt 7 / Real.sqrt (5 : ℝ) - Real.sqrt 7 / Real.sqrt (6 : ℝ))
    + (Real.sqrt 7 / Real.sqrt (8 : ℝ) + Real.sqrt 7 / Real.sqrt (9 : ℝ) - Real.sqrt 7 / Real.sqrt (10 : ℝ) + Real.sqrt 7 / Real.sqrt (11 : ℝ) - Real.sqrt 7 / Real.sqrt (12 : ℝ) - Real.sqrt 7 / Real.sqrt (13 : ℝ))
    + (Real.sqrt 7 / Real.sqrt (15 : ℝ) + Real.sqrt 7 / Real.sqrt (16 : ℝ) - Real.sqrt 7 / Real.sqrt (17 : ℝ) + Real.sqrt 7 / Real.sqrt (18 : ℝ) - Real.sqrt 7 / Real.sqrt (19 : ℝ) - Real.sqrt 7 / Real.sqrt (20 : ℝ))
  have hbound : ∀ t : ℝ, 0 < t → t ≤ 1 → C ≤ ‖F t‖ := by
    intro t ht0 ht1
    have hres := H χ hprim (sfun t) (by norm_num [sfun]) (by norm_num [sfun])
      (by simpa [sfun] using ht0) (by simpa [sfun] using ht1)
    simpa [F, C, sfun] using hres
  have hterm0 : ∀ a n : ℕ, 1 ≤ a →
      χ a * ((n : ℂ) + (a : ℂ) / 7) ^ (-(sfun 0))
        = χ a * Complex.ofReal (Real.sqrt 7 / Real.sqrt ((7 * n + a : ℕ) : ℝ)) := by
    intro a n ha1
    have hposnat : 0 < 7 * n + a := by omega
    have hs0 : -(sfun 0) = -(1/2 : ℂ) := by
      rw [Complex.ext_iff]
      simp [sfun]
    have hbase : ((n : ℂ) + (a : ℂ) / 7) = ((((7 * n + a : ℕ) : ℕ) : ℂ) / 7) := by
      push_cast
      ring
    rw [hs0, hbase, complex_rpow_half_k7q2 hposnat]
  have hF0_eq : F 0 = Complex.ofReal S := by
    dsimp only [F]
    rw [show (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
        (∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-(sfun 0))))
        = ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
          Complex.ofReal (∑ n ∈ Finset.range 3, Real.sqrt 7 / Real.sqrt ((7 * n + a : ℕ) : ℝ)) from ?_]
    · dsimp only [S]
      rw [Finset.sum_Icc_succ_top (a := 1) (b := 5) (by norm_num),
        Finset.sum_Icc_succ_top (a := 1) (b := 4) (by norm_num),
        Finset.sum_Icc_succ_top (a := 1) (b := 3) (by norm_num),
        Finset.sum_Icc_succ_top (a := 1) (b := 2) (by norm_num),
        Finset.sum_Icc_succ_top (a := 1) (b := 1) (by norm_num),
        Finset.sum_Icc_succ_top (a := 1) (b := 0) (by norm_num)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
        Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat]
      rw [v1, v2, v3, v4, v5, v6]
      simp [Complex.ofReal_sub, Complex.ofReal_neg]
      ring_nf
    · apply Finset.sum_congr rfl
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      calc
        χ a * (∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-(sfun 0)))
            = ∑ n ∈ Finset.range 3, χ a * ((n : ℂ) + (a : ℂ) / 7) ^ (-(sfun 0)) := by
                rw [Finset.mul_sum]
        _ = ∑ n ∈ Finset.range 3, χ a * Complex.ofReal (Real.sqrt 7 / Real.sqrt ((7 * n + a : ℕ) : ℝ)) := by
                apply Finset.sum_congr rfl
                intro n hn
                rw [hterm0 a n ha1]
        _ = χ a * (∑ n ∈ Finset.range 3, Complex.ofReal (Real.sqrt 7 / Real.sqrt ((7 * n + a : ℕ) : ℝ))) := by
                rw [Finset.mul_sum]
        _ = χ a * Complex.ofReal (∑ n ∈ Finset.range 3, Real.sqrt 7 / Real.sqrt ((7 * n + a : ℕ) : ℝ)) := by
                rw [Complex.ofReal_sum]
  have hm1_lo : (2645 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (1 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (1 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm1_hi : Real.sqrt 7 / Real.sqrt (1 : ℝ) ≤ (2646 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (1 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm2_lo : (1870 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (2 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (2 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm2_hi : Real.sqrt 7 / Real.sqrt (2 : ℝ) ≤ (1871 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (2 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm3_lo : (1527 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (3 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (3 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm3_hi : Real.sqrt 7 / Real.sqrt (3 : ℝ) ≤ (1528 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (3 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm4_lo : (1322 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (4 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (4 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm4_hi : Real.sqrt 7 / Real.sqrt (4 : ℝ) ≤ (1323 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (4 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm5_lo : (1183 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (5 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (5 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm5_hi : Real.sqrt 7 / Real.sqrt (5 : ℝ) ≤ (1184 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (5 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm6_lo : (1080 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (6 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (6 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm6_hi : Real.sqrt 7 / Real.sqrt (6 : ℝ) ≤ (1081 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (6 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm8_lo : (935 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (8 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (8 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm8_hi : Real.sqrt 7 / Real.sqrt (8 : ℝ) ≤ (936 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (8 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm9_lo : (881 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (9 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (9 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm9_hi : Real.sqrt 7 / Real.sqrt (9 : ℝ) ≤ (882 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (9 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm10_lo : (836 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (10 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (10 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm10_hi : Real.sqrt 7 / Real.sqrt (10 : ℝ) ≤ (837 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (10 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm11_lo : (797 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (11 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (11 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm11_hi : Real.sqrt 7 / Real.sqrt (11 : ℝ) ≤ (798 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (11 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm12_lo : (763 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (12 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (12 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm12_hi : Real.sqrt 7 / Real.sqrt (12 : ℝ) ≤ (764 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (12 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm13_lo : (733 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (13 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (13 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm13_hi : Real.sqrt 7 / Real.sqrt (13 : ℝ) ≤ (734 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (13 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm15_lo : (683 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (15 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (15 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm15_hi : Real.sqrt 7 / Real.sqrt (15 : ℝ) ≤ (684 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (15 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm16_lo : (661 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (16 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (16 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm16_hi : Real.sqrt 7 / Real.sqrt (16 : ℝ) ≤ (662 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (16 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm17_lo : (641 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (17 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (17 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm17_hi : Real.sqrt 7 / Real.sqrt (17 : ℝ) ≤ (642 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (17 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm18_lo : (623 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (18 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (18 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm18_hi : Real.sqrt 7 / Real.sqrt (18 : ℝ) ≤ (624 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (18 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm19_lo : (606 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (19 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (19 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm19_hi : Real.sqrt 7 / Real.sqrt (19 : ℝ) ≤ (607 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (19 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm20_lo : (591 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (20 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (20 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm20_hi : Real.sqrt 7 / Real.sqrt (20 : ℝ) ≤ (592 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (20 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm22_lo : (564 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (22 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (22 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm22_hi : Real.sqrt 7 / Real.sqrt (22 : ℝ) ≤ (565 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (22 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm23_lo : (551 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (23 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (23 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm23_hi : Real.sqrt 7 / Real.sqrt (23 : ℝ) ≤ (552 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (23 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm24_lo : (540 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (24 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (24 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm24_hi : Real.sqrt 7 / Real.sqrt (24 : ℝ) ≤ (541 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (24 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm25_lo : (529 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (25 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (25 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm25_hi : Real.sqrt 7 / Real.sqrt (25 : ℝ) ≤ (530 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (25 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm26_lo : (518 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (26 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (26 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm26_hi : Real.sqrt 7 / Real.sqrt (26 : ℝ) ≤ (519 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (26 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm27_lo : (509 / 1000 : ℝ) ≤ Real.sqrt 7 / Real.sqrt (27 : ℝ) := by
    rw [le_sqrt7_div_sqrt_iff_k7q2 (m := (27 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hm27_hi : Real.sqrt 7 / Real.sqrt (27 : ℝ) ≤ (510 / 1000 : ℝ) := by
    rw [sqrt7_div_sqrt_le_iff_k7q2 (m := (27 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hS_lo : (-(247 / 100) : ℝ) ≤ S := by
    dsimp only [S]
    linarith [hm1_lo, hm8_lo, hm15_lo, hm2_lo, hm9_lo, hm16_lo, hm3_hi, hm10_hi, hm17_hi, hm4_lo, hm11_lo, hm18_lo, hm5_hi, hm12_hi, hm19_hi, hm6_hi, hm13_hi, hm20_hi]
  have hS_hi : S ≤ (247 / 100 : ℝ) := by
    dsimp only [S]
    linarith [hm1_hi, hm8_hi, hm15_hi, hm2_hi, hm9_hi, hm16_hi, hm3_lo, hm10_lo, hm17_lo, hm4_hi, hm11_hi, hm18_hi, hm5_lo, hm12_lo, hm19_lo, hm6_lo, hm13_lo, hm20_lo]
  have hC_eq : C = (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), Real.sqrt 7 / Real.sqrt ((21 + a : ℕ) : ℝ)) / 2 + 1 := by
    dsimp only [C]
    have hsum : (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-(1/2 : ℝ)))
        = ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), Real.sqrt 7 / Real.sqrt ((21 + a : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have hposnat : 0 < 21 + a := by omega
      have hbase : (3 : ℝ) + (a : ℝ) / 7 = (((21 + a : ℕ) : ℕ) : ℝ) / 7 := by
        push_cast
        ring
      rw [hbase]
      exact real_rpow_neg_half_k7q2 hposnat
    rw [hsum]
  have hC_ge : (26 / 10 : ℝ) ≤ C := by
    rw [hC_eq]
    rw [Finset.sum_Icc_succ_top (a := 1) (b := 5) (by norm_num),
      Finset.sum_Icc_succ_top (a := 1) (b := 4) (by norm_num),
      Finset.sum_Icc_succ_top (a := 1) (b := 3) (by norm_num),
      Finset.sum_Icc_succ_top (a := 1) (b := 2) (by norm_num),
      Finset.sum_Icc_succ_top (a := 1) (b := 1) (by norm_num)]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd, Nat.cast_ofNat]
    linarith [hm22_lo, hm23_lo, hm24_lo, hm25_lo, hm26_lo, hm27_lo]
  have hF0_norm : ‖F 0‖ ≤ (247 / 100 : ℝ) := by
    rw [hF0_eq, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨hS_lo, hS_hi⟩
  have hF0_lt : ‖F 0‖ < C := by
    linarith
  -- continuity
  have hterm_cont : ∀ a n : ℕ, 1 ≤ a →
      ContinuousAt (fun t : ℝ => ((n : ℂ) + (a : ℂ) / 7) ^ (-(sfun t))) 0 := by
    intro a n ha1
    have hpos : (0 : ℝ) < (n : ℝ) + (a : ℝ) / 7 := by
      have ha : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one ha1)
      positivity
    have hbase_ne : ((n : ℂ) + (a : ℂ) / 7) ≠ 0 := by
      have hbase : ((n : ℂ) + (a : ℂ) / 7) = (((n : ℝ) + (a : ℝ) / 7 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hbase]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
    have hexp : ContinuousAt (fun t : ℝ => -(sfun t)) 0 := by
      have hsfun : (fun t : ℝ => (⟨(1/2 : ℝ), t⟩ : ℂ)) = fun t : ℝ => ((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
        funext t
        rw [Complex.ext_iff]
        simp
      have hs : ContinuousAt sfun 0 := by
        change ContinuousAt (fun t : ℝ => (⟨(1/2 : ℝ), t⟩ : ℂ)) 0
        rw [hsfun]
        fun_prop
      exact hs.neg
    have hpow : ContinuousAt (fun t : ℝ => ((n : ℂ) + (a : ℂ) / 7) ^ (-(sfun t))) 0 :=
      ContinuousAt.comp (f := fun t : ℝ => -(sfun t))
        (g := fun z : ℂ => ((n : ℂ) + (a : ℂ) / 7) ^ z)
        (continuousAt_const_cpow (a := ((n : ℂ) + (a : ℂ) / 7)) (b := -(sfun 0)) hbase_ne) hexp
    exact hpow
  have hcontF : ContinuousAt (fun t : ℝ => ‖F t‖) 0 := by
    have hFc : ContinuousAt F 0 := by
      dsimp only [F]
      refine tendsto_finsetSum (Finset.Icc 1 6) (fun a ha => ?_)
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have hinner : ContinuousAt (fun t : ℝ =>
          ∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-(sfun t))) 0 := by
        refine tendsto_finsetSum (Finset.range 3) (fun n hn => ?_)
        exact hterm_cont a n ha1
      exact ContinuousAt.const_mul hinner (χ a)
    exact hFc.norm
  -- contradiction via continuity
  have hcont := hcontF
  have heps_pos : (0 : ℝ) < C - ‖F 0‖ := by linarith
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont (C - ‖F 0‖) heps_pos
  let t : ℝ := min (δ / 2) (1 / 2)
  have ht0 : 0 < t := by
    apply lt_min
    · linarith
    · norm_num
  have htlt : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    have : t ≤ δ / 2 := min_le_left _ _
    linarith
  have ht1 : t ≤ 1 := by
    have : t ≤ 1 / 2 := min_le_right _ _
    linarith
  have hclose := hδ htlt
  rw [Real.dist_eq] at hclose
  have hboundt := hbound t ht0 ht1
  have habs : |‖F t‖ - ‖F 0‖| < C - ‖F 0‖ := by simpa [Real.dist_eq] using hclose
  linarith [abs_lt.mp habs]

end LeanLab.HelfgottMajor.DecompF8919
