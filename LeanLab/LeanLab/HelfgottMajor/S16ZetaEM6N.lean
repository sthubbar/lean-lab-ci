import LeanLab.HelfgottMajor.ZetaLineEMN1129

/-!
# Euler Maclaurin for zeta started at `N` with three Bernoulli terms, burst fable-20261129 S16

Book Part I, section 3.7.3.3, page 86, cites [Gra03] and [Edw74, section 6.1] for the first
zero of zeta at height 14.13472... The method of Edwards 1974 Chapter 6, Section 6.4 display
(1), is the Euler Maclaurin formula started at an integer `N` with `ν` Bernoulli terms. The lab
has `ν = 2` at any `N`, `ZetaLineEMN1129.riemannZeta_eq_EM4N`, and `ν = 3` at `N = 1` only,
`SplitZetaEM6.riemannZeta_eq_EM6`. Next to the first zero `|ζ|` is small, and the `ν = 2`
remainder is too large there at every small `N`; the notes of the steps zetaline-p3 and
zetaline-p4 name the formula with more Bernoulli terms at `N > 1` as the missing tool.

This file PROVES it for `ν = 3`:

* `ibp5N`, `ibp6N`: the two further integrations by parts on `(N, ∞)`;
* `riemannZeta_eq_EM6N`: the formula;
* `riemannZeta_ne_zero_of_EM6N_main_gt`: the nonvanishing criterion with remainder bound
  `|s||s+1||s+2||s+3||s+4||s+5| N^{-Re s - 5} / (30240 (Re s + 5))`;
* `riemannZeta_ne_zero_of_EM6N_rot_gt`: the same criterion for the real part of the main term
  after a rotation, the sign certificate that fits a point next to a zero.

At `s = 1/2 + 14.13 i` the bound is `0.0030` for `N = 6`, `6.1e-4` for `N = 8` and `1.8e-4`
for `N = 10`, against `|ζ(s)| = 0.0037`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16ZetaEM6N
open Complex Set MeasureTheory
open LeanLab.HelfgottMajor.Feed1122ZetaEM4
open LeanLab.HelfgottMajor.SplitZetaEM6
open LeanLab.HelfgottMajor.ZetaLineEMN1129

/-- Step five on `(N, ∞)`, Edwards 1974 Section 6.2: `∫ (B₄/12) x^(-s-4) = (s+4) ∫ (B₅/60)
x^(-s-5)`; `SplitZetaEM6.ibp5` with lower limit `N`. -/
lemma ibp5N {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 +
        (Int.fract x) ^ 2 - 1 / 30) / 12 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 4)) =
      (s + 4) * ∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
        5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 5) := by
  have hc : Continuous fun x : ℝ => ((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
      5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60 := by
    have := ContinuousOn.comp_fract''
      (f := fun y : ℝ => (y ^ 5 - 5 / 2 * y ^ 4 + 5 / 3 * y ^ 3 - 1 / 6 * y) / 60)
      (by fun_prop) (by norm_num)
    exact this
  have hd : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ => ((Int.fract x) ^ 5 -
      5 / 2 * (Int.fract x) ^ 4 + 5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60)
      (((Int.fract x) ^ 4 - 2 * (Int.fract x) ^ 3 + (Int.fract x) ^ 2 - 1 / 30) / 12)
      (Ioi x) x := by
    intro x
    have hf := hasDerivWithinAt_fract x
    have := (((((hf.pow 5).sub ((hf.pow 4).const_mul (5 / 2))).add
      ((hf.pow 3).const_mul (5 / 3))).sub (hf.const_mul (1 / 6)))).div_const 60
    convert this using 1
    simp
    ring
  have h := ibp_genN hN hc hd (by fun_prop) (by fun_prop) abs_B5_le abs_B4_le
    (P0 := 0) (by intro n; simp) (a := -s - 4) (by simp; linarith)
  have e : (-s - 4 - 1) = -s - 5 := by ring
  rw [e] at h
  push_cast at h ⊢
  linear_combination h

/-- Step six on `(N, ∞)`, Edwards 1974 Section 6.2: `∫ (B₅/60) x^(-s-5) = -N^(-s-5)/15120 +
(s+5) ∫ (B₆/360) x^(-s-6)`; `SplitZetaEM6.ibp6` with lower limit `N`. -/
lemma ibp6N {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 +
        5 / 3 * (Int.fract x) ^ 3 - 1 / 6 * Int.fract x) / 60 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 5)) =
      -1 / 15120 * (N : ℂ) ^ (-s - 5) + (s + 5) * ∫ x in Ioi (N : ℝ), ((((Int.fract x) ^ 6 -
        3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 +
        1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6) := by
  have hc : Continuous fun x : ℝ => ((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 +
      5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360 := by
    have := ContinuousOn.comp_fract''
      (f := fun y : ℝ => (y ^ 6 - 3 * y ^ 5 + 5 / 2 * y ^ 4 - 1 / 2 * y ^ 2 + 1 / 42) / 360)
      (by fun_prop) (by norm_num)
    exact this
  have hd : ∀ x : ℝ, HasDerivWithinAt (fun x : ℝ => ((Int.fract x) ^ 6 -
      3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 - 1 / 2 * (Int.fract x) ^ 2 +
      1 / 42) / 360)
      (((Int.fract x) ^ 5 - 5 / 2 * (Int.fract x) ^ 4 + 5 / 3 * (Int.fract x) ^ 3 -
        1 / 6 * Int.fract x) / 60) (Ioi x) x := by
    intro x
    have hf := hasDerivWithinAt_fract x
    have := ((((((hf.pow 6).sub ((hf.pow 5).const_mul 3)).add
      ((hf.pow 4).const_mul (5 / 2))).sub ((hf.pow 2).const_mul (1 / 2))).add_const
      (1 / 42 : ℝ))).div_const 360
    convert this using 1
    simp
    ring
  have h := ibp_genN hN hc hd (by fun_prop) (by fun_prop) abs_B6_le abs_B5_le
    (P0 := 1 / 15120) (by intro n; simp; norm_num) (a := -s - 5) (by simp; linarith)
  have e : (-s - 5 - 1) = -s - 6 := by ring
  rw [e] at h
  push_cast at h ⊢
  linear_combination h

/-- Euler Maclaurin summation for `ζ` started at `N ≥ 1` with three Bernoulli terms, Edwards
1974 Section 6.4 display (1) with `ν = 3`: for `Re s > 0`, `s ≠ 1`,
`ζ(s) = Σ_{n ≤ N} n^{-s} + N^{1-s}/(s-1) - N^{-s}/2 + s N^{-s-1}/12 - s(s+1)(s+2) N^{-s-3}/720
+ s(s+1)(s+2)(s+3)(s+4) N^{-s-5}/30240 - s⋯(s+5)/2 · ∫_N^∞ (B₆({x})/360) x^{-s-6} dx`.
The term `n = 0` of the sum over `range (N + 1)` is `1 / 0^s = 0`. -/
theorem riemannZeta_eq_EM6N {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
      (N : ℂ) ^ (1 - s) / (s - 1) - (N : ℂ) ^ (-s) / 2 + s * (N : ℂ) ^ (-s - 1) / 12 -
      s * (s + 1) * (s + 2) / 720 * (N : ℂ) ^ (-s - 3) +
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) / 30240 * (N : ℂ) ^ (-s - 5) -
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) / 2 * ∫ x in Ioi (N : ℝ),
        ((((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 -
          1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-s - 6) := by
  rw [riemannZeta_eq_EM4N hN hs h1, ibp5N hN hs, ibp6N hN hs]
  ring

/-- The nonvanishing criterion of the formula started at `N` with three Bernoulli terms,
Edwards 1974 Section 6.4: if at `s`, `Re s > 0`, `s ≠ 1`, the main term of
`riemannZeta_eq_EM6N` is larger in norm than the remainder bound
`|s||s+1||s+2||s+3||s+4||s+5| N^{-Re s - 5} / (30240 (Re s + 5))`, then `ζ(s) ≠ 0`. -/
theorem riemannZeta_ne_zero_of_EM6N_main_gt {N : ℕ} (hN : 1 ≤ N) (ρ : ℂ) (h0 : 0 < ρ.re)
    (hρ1 : ρ ≠ 1)
    (hlt : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ * (N : ℝ) ^ (-ρ.re - 5) /
        (30240 * (ρ.re + 5)) <
      ‖(∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ ρ) +
        (N : ℂ) ^ (1 - ρ) / (ρ - 1) - (N : ℂ) ^ (-ρ) / 2 + ρ * (N : ℂ) ^ (-ρ - 1) / 12 -
        ρ * (ρ + 1) * (ρ + 2) / 720 * (N : ℂ) ^ (-ρ - 3) +
        ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 30240 * (N : ℂ) ^ (-ρ - 5)‖) :
    riemannZeta ρ ≠ 0 := by
  intro hz
  have hEM := riemannZeta_eq_EM6N hN h0 hρ1
  set J := ∫ x in Ioi (N : ℝ),
    ((((Int.fract x) ^ 6 - 3 * (Int.fract x) ^ 5 + 5 / 2 * (Int.fract x) ^ 4 -
      1 / 2 * (Int.fract x) ^ 2 + 1 / 42) / 360 : ℝ) : ℂ) * (x : ℂ) ^ (-ρ - 6) with hJ
  have hmain : (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ ρ) +
        (N : ℂ) ^ (1 - ρ) / (ρ - 1) - (N : ℂ) ^ (-ρ) / 2 + ρ * (N : ℂ) ^ (-ρ - 1) / 12 -
        ρ * (ρ + 1) * (ρ + 2) / 720 * (N : ℂ) ^ (-ρ - 3) +
        ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 30240 * (N : ℂ) ^ (-ρ - 5) =
      ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) * (ρ + 5) / 2 * J := by
    rw [hz] at hEM; linear_combination -hEM
  have hJle : ‖J‖ ≤ 1 / 15120 * (N : ℝ) ^ ((-ρ - 6).re + 1) / (-(-ρ - 6).re - 1) :=
    norm_weight_int_le_N hN (by fun_prop) abs_B6_le (by simp; linarith)
  have hre1 : (-ρ - 6).re + 1 = -ρ.re - 5 := by simp; ring
  have hre2 : (-(-ρ - 6).re - 1) = ρ.re + 5 := by simp; ring
  rw [hre1, hre2] at hJle
  rw [hmain, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat] at hlt
  have hpos : 0 ≤ ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ / 2 := by positivity
  have := mul_le_mul_of_nonneg_left hJle hpos
  have hσ : 0 < ρ.re + 5 := by linarith
  have e : ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ / 2 *
      (1 / 15120 * (N : ℝ) ^ (-ρ.re - 5) / (ρ.re + 5)) =
      ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ * (N : ℝ) ^ (-ρ.re - 5) /
        (30240 * (ρ.re + 5)) := by
    field_simp
    ring
  linarith

/-- The sign form of the criterion, the certificate that fits a point next to a zero, as in
Gram 1903 and Edwards 1974 Section 6.5 where the sign of the rotated value `Z(t)` is read off:
if for some `w` the real part of `w` times the main term of `riemannZeta_eq_EM6N` exceeds
`|w|` times the remainder bound, then `ζ(s) ≠ 0`. -/
theorem riemannZeta_ne_zero_of_EM6N_rot_gt {N : ℕ} (hN : 1 ≤ N) (ρ : ℂ) (h0 : 0 < ρ.re)
    (hρ1 : ρ ≠ 1) (w : ℂ)
    (hlt : ‖w‖ * (‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ *
        (N : ℝ) ^ (-ρ.re - 5) / (30240 * (ρ.re + 5))) <
      (w * ((∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ ρ) +
        (N : ℂ) ^ (1 - ρ) / (ρ - 1) - (N : ℂ) ^ (-ρ) / 2 + ρ * (N : ℂ) ^ (-ρ - 1) / 12 -
        ρ * (ρ + 1) * (ρ + 2) / 720 * (N : ℂ) ^ (-ρ - 3) +
        ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 30240 * (N : ℂ) ^ (-ρ - 5))).re) :
    riemannZeta ρ ≠ 0 := by
  refine riemannZeta_ne_zero_of_EM6N_main_gt hN ρ h0 hρ1 ?_
  set M := (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ ρ) +
        (N : ℂ) ^ (1 - ρ) / (ρ - 1) - (N : ℂ) ^ (-ρ) / 2 + ρ * (N : ℂ) ^ (-ρ - 1) / 12 -
        ρ * (ρ + 1) * (ρ + 2) / 720 * (N : ℂ) ^ (-ρ - 3) +
        ρ * (ρ + 1) * (ρ + 2) * (ρ + 3) * (ρ + 4) / 30240 * (N : ℂ) ^ (-ρ - 5) with hM
  set B := ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖ * ‖ρ + 3‖ * ‖ρ + 4‖ * ‖ρ + 5‖ *
        (N : ℝ) ^ (-ρ.re - 5) / (30240 * (ρ.re + 5)) with hB
  have h1 : (w * M).re ≤ ‖w‖ * ‖M‖ := by
    rw [← norm_mul]
    exact le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
  have hw : 0 < ‖w‖ := by
    by_contra hc
    have hw0 : ‖w‖ = 0 := le_antisymm (not_lt.mp hc) (norm_nonneg w)
    rw [hw0] at hlt h1
    linarith
  have h2 : ‖w‖ * B < ‖w‖ * ‖M‖ := lt_of_lt_of_le hlt h1
  exact lt_of_mul_lt_mul_left h2 hw.le

end LeanLab.HelfgottMajor.S16ZetaEM6N

#print axioms LeanLab.HelfgottMajor.S16ZetaEM6N.ibp5N
#print axioms LeanLab.HelfgottMajor.S16ZetaEM6N.ibp6N
#print axioms LeanLab.HelfgottMajor.S16ZetaEM6N.riemannZeta_eq_EM6N
#print axioms LeanLab.HelfgottMajor.S16ZetaEM6N.riemannZeta_ne_zero_of_EM6N_main_gt
#print axioms LeanLab.HelfgottMajor.S16ZetaEM6N.riemannZeta_ne_zero_of_EM6N_rot_gt
