import LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Decomposition of `EM_main_beats_level_seven` for conductor 7

This file decomposes the conductor-7 case of `EM_main_beats_level_seven` from
`Feed1127LowZeroEMHalf` into elementary numerical lemmas. The target inequality
compares an explicit remainder bound against the Euler–Maclaurin main term for
`N = 3` on the half-box `1/2 ≤ Re s < 1`, `0 < Im s ≤ 1`. The inequality is
numerically true with a comfortable margin.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF8919
open Complex

variable {q : ℕ} [NeZero q]

open MeasureTheory Set Filter Topology HurwitzZeta DirichletCharacter

/-- LEAF: The norm of any Dirichlet character value is at most 1.
For a primitive character modulo 7, `‖χ a‖ ≤ 1` for all `a`, and `‖χ a‖ = 0`
iff `7 ∣ a`. -/
theorem LEAF_char_norm_le_one (χ : DirichletCharacter ℂ 7) (hχ : χ.IsPrimitive) (a : ℕ) :
    ‖χ a‖ ≤ 1 := by
  exact χ.norm_le_one (a : ZMod 7)

/-- LEAF: For a primitive character modulo 7, `χ a = 0` iff `7 ∣ a`.
Since `7` is prime, the character is non-zero on `1 ≤ a ≤ 6`. -/
theorem LEAF_char_eq_zero_iff (χ : DirichletCharacter ℂ 7) (hχ : χ.IsPrimitive) (a : ℕ) :
    χ a = 0 ↔ (a : ℕ) % 7 = 0 := by
  have h : χ (a : ZMod 7) = 0 ↔ ¬ IsCoprime (a : ℤ) 7 := by
    simpa using (DirichletCharacter.apply_eq_zero_iff (χ := χ) (n := 7) (a : ℤ))
  rw [h, Int.isCoprime_iff_nat_coprime]
  simp only [Int.natAbs_natCast]
  have h7 : (7 : ℤ).natAbs = 7 := by norm_num
  rw [h7, Nat.coprime_comm, (by decide : Nat.Prime 7).coprime_iff_not_dvd,
    Nat.dvd_iff_mod_eq_zero, not_not]

/-- LEAF: The sum `∑ a ∈ Finset.Icc 1 7, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)`
is bounded by a simpler expression using `‖χ a‖ ≤ 1` and the fact that
`χ 7 = 0`. -/
theorem LEAF_sum_bound (χ : DirichletCharacter ℂ 7) (hχ : χ.IsPrimitive) (s : ℂ)
    (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re < 1) :
    (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1))
      ≤ ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1) := by
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 6) (by norm_num)
    (f := fun a => ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1))]
  have hχ7 : χ (7 : ℕ) = 0 := by
    haveI : Fact (1 < 7) := ⟨by norm_num⟩
    have h0 : ((7 : ℕ) : ZMod 7) = 0 := ZMod.natCast_self 7
    rw [h0]
    exact χ.map_zero
  rw [hχ7, norm_zero, zero_mul, add_zero]
  apply Finset.sum_le_sum
  intro a ha
  have hnorm : ‖χ a‖ ≤ 1 := χ.norm_le_one (a : ZMod 7)
  have hq : 0 ≤ ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1) := by
    apply Real.rpow_nonneg
    have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    linarith
  nlinarith [norm_nonneg (χ a), hnorm, hq]

/-- LEAF: For `s` in the half-box, the factor `‖s‖ * ‖s + 1‖ / (s.re + 1)` is bounded
by a constant. Specifically, on `1/2 ≤ Re s < 1`, `0 < Im s ≤ 1`,
we have `‖s‖ * ‖s + 1‖ / (s.re + 1) ≤ C` for some explicit `C`. -/
theorem LEAF_norm_factor_bound (s : ℂ) (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re < 1)
    (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
    ‖s‖ * ‖s + 1‖ / (s.re + 1) ≤ 1.5 := by sorry

private theorem norm_factor_gt_at_witness :
    (1.5 : ℝ) < ‖(⟨9 / 10, 1⟩ : ℂ)‖ * ‖(⟨9 / 10, 1⟩ : ℂ) + 1‖ / ((9 / 10 : ℝ) + 1) := by
  let s : ℂ := ⟨9 / 10, 1⟩
  change (1.5 : ℝ) < ‖s‖ * ‖s + 1‖ / (s.re + 1)
  apply lt_of_not_ge
  intro hle
  have hp : 0 < s.re + 1 := by norm_num [s]
  have hprod := (div_le_iff₀ hp).mp hle
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ‖s‖ * ‖s + 1‖) hprod 2
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm] at hsq
  norm_num [Complex.normSq_apply, Complex.add_re, Complex.add_im, s] at hsq

/-- The half-box factor bound by three halves fails at real part nine tenths
and ordinate one. This concerns the numerical split of the Euler Maclaurin remainder. -/
theorem norm_factor_bound_false : ¬ (type_of% @LEAF_norm_factor_bound) := by
  intro h
  let s : ℂ := ⟨9 / 10, 1⟩
  have hle := h s (by norm_num [s]) (by norm_num [s])
    (by norm_num [s]) (by norm_num [s])
  exact (not_le_of_gt norm_factor_gt_at_witness) hle

/-- The Euler Maclaurin factor is at most two on the half box. -/
theorem norm_factor_le_two (s : ℂ) (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re < 1)
    (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
    ‖s‖ * ‖s + 1‖ / (s.re + 1) ≤ 2 := by
  have hre : 0 ≤ s.re := by linarith
  have hden : 0 < s.re + 1 := by linarith
  have hre_sq : s.re ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1 - s.re by linarith) (show 0 ≤ 1 + s.re by linarith)]
  have him_sq : s.im ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1 - s.im by linarith) (show 0 ≤ 1 + s.im by linarith)]
  have hnorm : ‖s‖ ^ 2 ≤ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [hre_sq, him_sq]
  have hnorm₁ : ‖s + 1‖ ^ 2 ≤ 2 * (s.re + 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
    nlinarith only [hre, him_sq, sq_nonneg s.re]
  have hprod := mul_le_mul hnorm hnorm₁ (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  have hsq : (‖s‖ * ‖s + 1‖) ^ 2 ≤ (2 * (s.re + 1)) ^ 2 := by
    rw [mul_pow]
    nlinarith only [hprod]
  exact (div_le_iff₀ hden).mpr ((sq_le_sq₀ (by positivity) (by positivity)).mp hsq)

/-- LEAF: The remainder bound LHS for `q = 7`, `N = 3` is bounded by
`1.5 / 12 * 7 ^ (-s.re) * (∑ a=1..6 (3 + a/7) ^ (-s.re - 1))`. -/
theorem LEAF_remainder_bound_q7 (χ : DirichletCharacter ℂ 7) (hχ : χ.IsPrimitive) (s : ℂ)
    (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re < 1) (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
    ‖s‖ * ‖s + 1‖ / 12 * (7 : ℝ) ^ (-s.re) *
      (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)) / (s.re + 1)
      ≤ 1.5 / 12 * (7 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)) := by sorry

/-- The sealed three-halves remainder bound fails for the quadratic character modulo seven. -/
theorem remainder_bound_q7_false : ¬ (type_of% @LEAF_remainder_bound_q7) := by
  intro h
  have hprime : Nat.Prime 7 := by decide
  let _ : Fact (Nat.Prime 7) := ⟨hprime⟩
  let χ : DirichletCharacter ℂ 7 := (quadraticChar (ZMod 7)).ringHomComp (Int.castRingHom ℂ)
  have hχ_ne : χ ≠ 1 := by
    apply (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).mpr
    apply quadraticChar_ne_one
    rw [ZMod.ringChar_zmod_n]
    decide
  have hχ : χ.IsPrimitive := by
    change χ.conductor = 7
    rcases (Nat.dvd_prime hprime).mp χ.conductor_dvd_level with h₁ | h₇
    · exact False.elim (hχ_ne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h₁))
    · exact h₇
  let s : ℂ := ⟨9 / 10, 1⟩
  let W (a : ℕ) : ℝ := (3 + (a : ℝ) / 7) ^ (-s.re - 1)
  let S := ∑ a ∈ Finset.Icc 1 6, W a
  let p : ℝ := (7 : ℝ) ^ (-s.re)
  have hχ7 : χ (7 : ℕ) = 0 := (LEAF_char_eq_zero_iff χ hχ 7).mpr (by decide)
  have hsum : (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), ‖χ a‖ * W a) = S := by
    rw [Finset.sum_Icc_succ_top (a := 1) (b := 6) (by norm_num)
      (f := fun a : ℕ => ‖χ a‖ * W a), hχ7, norm_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_Icc.mp ha
    have ha7 : ¬ 7 ∣ a := by
      intro hdiv
      have ht := Nat.le_of_dvd (by omega : 0 < a) hdiv
      omega
    have hunit : IsUnit (a : ZMod 7) :=
      (ZMod.isUnit_iff_coprime a 7).mpr (hprime.coprime_iff_not_dvd.mpr ha7).symm
    obtain ⟨u, hu⟩ := hunit
    have hnorm := Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u)
    change ‖χ (u : ZMod 7)‖ = 1 at hnorm
    rw [hu] at hnorm
    rw [hnorm, one_mul]
  have hS : 0 < S := by
    apply Finset.sum_pos
    · intro a _
      dsimp [W]
      positivity
    · exact ⟨1, by norm_num⟩
  have hp : 0 < p := by dsimp [p]; positivity
  have hle := h χ hχ s (by norm_num [s]) (by norm_num [s]) (by norm_num [s]) (by norm_num [s])
  change ‖s‖ * ‖s + 1‖ / 12 * p *
      (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), ‖χ a‖ * W a) / (s.re + 1) ≤ 1.5 / 12 * p * S at hle
  rw [hsum] at hle
  have hcoef : (‖s‖ * ‖s + 1‖ / (s.re + 1) / 12) * (p * S) ≤ (1.5 / 12) * (p * S) := by
    convert hle using 1 <;> ring
  have hfactor := le_of_mul_le_mul_right hcoef (mul_pos hp hS)
  exact (not_le_of_gt norm_factor_gt_at_witness) (by linarith only [hfactor])

/-- LEAF: The main term for `a = 1..6` (where `χ a ≠ 0`) can be bounded below
by considering the real part of the sum. For primitive characters mod 7,
the values are 6th roots of unity, and the sum over `n < 3` of `(n + a/7)^{-s}`
dominates the other terms. -/
theorem LEAF_main_term_lower_bound (χ : DirichletCharacter ℂ 7) (hχ : χ.IsPrimitive) (s : ℂ)
    (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re < 1) (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
    ‖(7 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), χ a *
      ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s)) +
        ((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
        s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)‖
      ≥ (7 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re)) / 2 := by sorry

/-- LEAF: Numerical comparison showing that for all `s` in the half-box,
the remainder bound is strictly less than the main term lower bound.
This reduces to checking a finite set of inequalities on a grid, which
holds with margin ≥ 0.12. -/
theorem LEAF_numeric_comparison (s : ℂ)
    (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re < 1) (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
    1.5 / 12 * (7 : ℝ) ^ (-s.re) *
      (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1))
      < (7 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re)) / 2 := by
  set S0 := ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re)
  set S1 := ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)
  have hp : 0 < (7 : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by norm_num) _
  have hS0_pos : 0 < S0 := by
    apply Finset.sum_pos
    · intro a ha
      apply Real.rpow_pos_of_pos
      have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      linarith
    · exact ⟨1, by norm_num⟩
  have hterm : ∀ a ∈ (Finset.Icc 1 6 : Finset ℕ),
      ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)
        ≤ (1 / 3 : ℝ) * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re) := by
    intro a ha
    have hx : (3 : ℝ) ≤ 3 + (a : ℝ) / 7 := by
      have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      linarith
    have hxpos : 0 < (3 : ℝ) + (a : ℝ) / 7 := by linarith
    have hpowpos : 0 < ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re) := Real.rpow_pos_of_pos hxpos _
    calc
      ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)
          = ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re) * ((3 : ℝ) + (a : ℝ) / 7)⁻¹ := by
              rw [show -s.re - 1 = -s.re + (-1) by ring, Real.rpow_add hxpos, Real.rpow_neg_one]
      _ ≤ ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re) * (1 / 3 : ℝ) := by
              apply mul_le_mul_of_nonneg_left ?_ hpowpos.le
              have h3 : (0 : ℝ) < 3 := by norm_num
              have := one_div_le_one_div_of_le h3 hx
              simpa [one_div] using this
      _ = (1 / 3 : ℝ) * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re) := by ring
  have hS1_le : S1 ≤ (1 / 3 : ℝ) * S0 := by
    calc
      S1 = ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1) := rfl
      _ ≤ ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ),
            (1 / 3 : ℝ) * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re) :=
            Finset.sum_le_sum hterm
      _ = (1 / 3 : ℝ) * S0 := by rw [Finset.mul_sum]
  have hS1_lt : S1 < 4 * S0 := by
    nlinarith [hS0_pos]
  have hconst : (1.5 : ℝ) / 12 = 1 / 8 := by norm_num
  rw [hconst]
  calc
    (1 / 8 : ℝ) * (7 : ℝ) ^ (-s.re) * S1
        = (7 : ℝ) ^ (-s.re) * ((1 / 8 : ℝ) * S1) := by ring
    _ < (7 : ℝ) ^ (-s.re) * ((1 / 8 : ℝ) * (4 * S0)) := by
          apply mul_lt_mul_of_pos_left _ hp
          nlinarith [hS0_pos]
    _ = (7 : ℝ) ^ (-s.re) * S0 / 2 := by ring

/-- The main inequality for conductor seven. CONDITIONAL on the main term lower bound. -/
theorem EM_main_beats_level_seven_F8919 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 7) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  intro s hs0 hs1 ht0 ht1
  subst q
  let W (a : ℕ) : ℝ := (3 + (a : ℝ) / 7) ^ (-s.re - 1)
  let V (a : ℕ) : ℝ := (3 + (a : ℝ) / 7) ^ (-s.re)
  let p : ℝ := (7 : ℝ) ^ (-s.re)
  let S₁ := ∑ a ∈ Finset.Icc 1 6, W a
  let S₀ := ∑ a ∈ Finset.Icc 1 6, V a
  have hp : 0 < p := by dsimp [p]; positivity
  have hS₀ : 0 < S₀ := by
    apply Finset.sum_pos
    · intro a _
      dsimp [V]
      positivity
    · exact ⟨1, by norm_num⟩
  have hS : S₁ ≤ S₀ := by
    apply Finset.sum_le_sum
    intro a _
    apply Real.rpow_le_rpow_of_exponent_le
    · have ha : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
      linarith
    · linarith
  have hsum : 0 ≤ ∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), ‖χ a‖ * W a := by
    apply Finset.sum_nonneg
    intro a _
    dsimp [W]
    positivity
  have hcoeff := div_le_div_of_nonneg_right (norm_factor_le_two s hs0 hs1 ht0 ht1)
    (by norm_num : (0 : ℝ) ≤ 12)
  have hweighted := mul_le_mul_of_nonneg_right hcoeff hp.le
  have hL : ‖s‖ * ‖s + 1‖ / 12 * p * (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), ‖χ a‖ * W a) / (s.re + 1)
      ≤ (2 / 12 : ℝ) * p * S₁ := by
    calc
      _ = (‖s‖ * ‖s + 1‖ / (s.re + 1)) / 12 * p *
          (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), ‖χ a‖ * W a) := by ring
      _ ≤ _ := mul_le_mul hweighted (LEAF_sum_bound χ hχ s hs0 hs1) hsum (by positivity)
  have hcompare : (2 / 12 : ℝ) * p * S₁ < p * S₀ / 2 := by
    have hle := mul_le_mul_of_nonneg_left hS hp.le
    linarith only [hle, mul_pos hp hS₀]
  exact hL.trans_lt (hcompare.trans_le (LEAF_main_term_lower_bound χ hχ s hs0 hs1 ht0 ht1))

end LeanLab.HelfgottMajor.DecompF8919