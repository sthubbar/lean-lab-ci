import LeanLab.HelfgottMajor.S16Backlund362Wired
import LeanLab.HelfgottMajor.SPLIT_S1_theta_limit_wired
import LeanLab.HelfgottMajor.SPLIT_S1_digamma_stirling6
import LeanLab.HelfgottMajor.BookZeroS1127d

/-!
# S16Book362Wired: book display 3.62 in its weak form, with no open input

FABLE RESET BURST fable-20261129, session S16, step book362-wired-p6.

Source: Helfgott, The ternary Goldbach problem, book draft Part I, page 73, display 3.62, the
Riemann von Mangoldt formula with Stirling remainder,
N of T = T over 2 pi log of T over 2 pi e + 7/8 + S of T + O star of 5 over 48 pi T + 0.068 over
T cubed, in the weakened form of the LEAF `BookZeroS1127.book_362_weak`, off ordinates and for T
at least 14.

Sessions S1 and S16 proved every piece of the split tree of that LEAF, on four unmerged branches:
* the argument principle step `BookZeroS1127b.backlund_362`: `S16Backlund362Wired.backlund_362_wired`,
  branch claude/HelfgottMajor-S16-xi-rect-factor-p5;
* the limit `BookZeroS1127c.theta_limit`: `SPLIT_S1_theta_limit_wired.theta_limit_wired`, branch
  claude/HelfgottMajor-theta-limit-split-p4;
* the Stirling series `BookZeroS1127d.digamma_stirling6`:
  `SPLIT_S1_digamma_stirling6.digamma_stirling6_of`, branch claude/HelfgottMajor-digamma6-split-p2.
The LEAFs in between cannot be closed in place. As session S1 did in `SPLIT_S1_theta_limit_wired`,
this file repeats the proofs of the assemblies word for word with the proved twins in place of the
LEAFs:
* `digamma_line_wired`, the proof of `BookZeroS1127d.digamma_line_of`;
* `theta_stirling_wired`, the proof of `BookZeroS1127c.theta_stirling_of`;
* `book_362_weak_wired`, the proof of `BookZeroS1127b.book_362_weak_of`.
Each has an rfl type check against its LEAF and no sorry in its dependencies.

Then `count_of_S_wired` and `zeta_362_363_first_of_tru12` repeat `BookZeroS1127.count_of_S` and
`BookZeroS1127.zeta_362_363_first_of_S`: the statement of the HARD LEAF
`BookZeroSplit1122.zeta_362_363_first`, one of the five leaves of the upper side of
`book_zero_count`, now CONDITIONAL ON the single LEAF `BookZeroS1127.tru12_S`, the bound of
Trudgian 2012 on S of T. See the QUESTION on that bound in
notes/fable-20261129/HelfgottMajor-S16-book-upper-p2.md on branch
claude/HelfgottMajor-S16-book-upper-p2. In the same way `zeta_362_363_second_of_bw` repeats
`BookZeroS1127.zeta_362_363_second_of_S`: the HARD LEAF `BookZeroSplit1122.zeta_362_363_second`
CONDITIONAL ON the two Bellotti and Wong LEAFs `bw_S_low` and `bw_S_high` only.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16Book362Wired

section
open Complex Filter Topology
open LeanLab.HelfgottMajor.BookZeroS1127d

set_option maxHeartbeats 1600000 in
/-- PROVED, no open input: the statement of the LEAF `BookZeroS1127c.digamma_line`, book Part I
page 73, Stirling 3.41 differentiated, for digamma at 1/4 + it/2. Same proof as
`BookZeroS1127d.digamma_line_of` with `SPLIT_S1_digamma_stirling6.digamma_stirling6_of` in place
of the LEAF. -/
theorem digamma_line_wired {t : ℝ} (ht : 14 ≤ t) :
    |(logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re - Real.log (t / 2) +
      1 / (24 * t ^ 2)| ≤ 0.01 / t ^ 4 := by
  have hL0 := SPLIT_S1_digamma_stirling6.digamma_stirling6_of (s := t / 2) (by linarith)
  have hR0 := rat_bound (s := t / 2) (by linarith)
  have ht2 : t = 2 * (t / 2) := by ring
  rw [show 1 / (24 * t ^ 2) = 1 / (96 * (t / 2) ^ 2) by rw [ht2]; ring,
    show 0.01 / t ^ 4 = 0.000625 / (t / 2) ^ 4 by rw [ht2]; ring]
  set s := t / 2 with hsdef
  have hs : 7 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  set z : ℂ := 1 / 4 + (s : ℂ) * I with hz
  set N := s ^ 2 + 1 / 16 with hN
  have hN0 : 0 < N := by positivity
  set a := 1 / (4 * N) with ha
  set b := -s / N with hb
  have hz0 : z ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hz] at this
  have hinv : z⁻¹ = (a : ℂ) + (b : ℂ) * I := by
    apply Complex.ext
    · simp only [Complex.inv_re, Complex.normSq_apply, hz, ha, hN, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      norm_num
      field_simp
      ring
    · simp only [Complex.inv_im, Complex.normSq_apply, hz, hb, hN, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      norm_num
      field_simp
      ring
  set w : ℂ := (a : ℂ) + (b : ℂ) * I with hw
  have hw1 : w.re = a := by simp [hw]
  have hw2 : (w ^ 2).re = a ^ 2 - b ^ 2 := by
    simp [hw, pow_succ, Complex.mul_re, Complex.mul_im]; try ring
  have hw4 : (w ^ 4).re = (a ^ 2 - b ^ 2) ^ 2 - 4 * a ^ 2 * b ^ 2 := by
    simp [hw, pow_succ, Complex.mul_re, Complex.mul_im]; try ring
  have hw6 : (w ^ 6).re = a ^ 6 - 15 * a ^ 4 * b ^ 2 + 15 * a ^ 2 * b ^ 4 - b ^ 6 := by
    simp [hw, pow_succ, Complex.mul_re, Complex.mul_im]; try ring
  have e1 : 1 / (2 * z) = w / 2 := by rw [← hinv]; field_simp
  have e2 : 1 / (12 * z ^ 2) = w ^ 2 / 12 := by rw [← hinv]; field_simp
  have e4 : 1 / (120 * z ^ 4) = w ^ 4 / 120 := by rw [← hinv]; field_simp
  have e6 : 1 / (252 * z ^ 6) = w ^ 6 / 252 := by rw [← hinv]; field_simp
  rw [e1, e2, e4, e6] at hL0
  have hre := (Complex.abs_re_le_norm _).trans hL0
  simp only [Complex.sub_re, Complex.add_re, Complex.div_ofNat_re, hw1, hw2, hw4, hw6] at hre
  -- the logarithm
  set x := 1 / (16 * s ^ 2) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 784 := by
    rw [hx, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hlog : (Complex.log z).re = Real.log s + Real.log (1 + x) / 2 := by
    rw [Complex.log_re]
    have hn : ‖z‖ ^ 2 = N := by
      rw [Complex.sq_norm, Complex.normSq_apply, hz, hN]; simp; ring
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have h2 : Real.log (‖z‖ ^ 2) = 2 * Real.log ‖z‖ := by rw [Real.log_pow]; push_cast; ring
    have hNs : N = s ^ 2 * (1 + x) := by rw [hN, hx]; field_simp
    rw [hn, hNs, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    push_cast at h2
    linarith
  rw [hlog] at hre
  have hlb : |Real.log (1 + x) - x + x ^ 2 / 2| ≤ x ^ 3 / (1 - x) := by
    have := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg, abs_of_pos hx0]; linarith) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    rw [abs_neg, abs_of_pos hx0, sub_neg_eq_add] at this
    have e : (0 : ℝ) + (-x) ^ (0 + 1) / ((0 : ℕ) + 1 : ℝ) + (-x) ^ (1 + 1) / ((1 : ℕ) + 1 : ℝ) +
        Real.log (1 + x) = Real.log (1 + x) - x + x ^ 2 / 2 := by push_cast; ring
    rw [e] at this
    exact this
  have hx3 : x ^ 3 / (1 - x) ≤ 2 * x ^ 3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_pos hx0 3]
  have hs4 : 0 < s ^ 4 := by positivity
  have hxs : x ^ 3 ≤ 1 / 200000 / s ^ 4 := by
    rw [hx, div_pow, one_pow, div_le_div_iff₀ (by positivity) hs4]
    have : (16 * s ^ 2) ^ 3 = 4096 * s ^ 6 := by ring
    have h49 : 49 ≤ s ^ 2 := by nlinarith
    have h6 : s ^ 6 = s ^ 4 * s ^ 2 := by ring
    rw [this, h6]; nlinarith [mul_le_mul_of_nonneg_left h49 hs4.le]
  have hs8 : 0.005 / s ^ 8 ≤ 1 / 400000 / s ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) hs4]
    have : s ^ 8 = s ^ 4 * s ^ 4 := by ring
    rw [this]
    have h74 : (7 : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by norm_num) hs 4
    have := mul_le_mul_of_nonneg_left h74 hs4.le
    norm_num at this ⊢
    linarith
  set P := Real.log s + Real.log (1 + x) / 2 - a / 2 - (a ^ 2 - b ^ 2) / 12 +
      ((a ^ 2 - b ^ 2) ^ 2 - 4 * a ^ 2 * b ^ 2) / 120 -
      (a ^ 6 - 15 * a ^ 4 * b ^ 2 + 15 * a ^ 2 * b ^ 4 - b ^ 6) / 252 -
      (logDeriv Complex.Gamma z).re with hP
  set M := Real.log (1 + x) - x + x ^ 2 / 2 with hM
  set RR := x / 2 - x ^ 2 / 4 - a / 2 - (a ^ 2 - b ^ 2) / 12 +
      ((a ^ 2 - b ^ 2) ^ 2 - 4 * a ^ 2 * b ^ 2) / 120 -
      (a ^ 6 - 15 * a ^ 4 * b ^ 2 + 15 * a ^ 2 * b ^ 4 - b ^ 6) / 252 + 1 / (96 * s ^ 2) with hRR
  have key : (logDeriv Complex.Gamma z).re - Real.log s + 1 / (96 * s ^ 2) = M / 2 + RR - P := by
    rw [hP, hM, hRR]; ring
  rw [key]
  set u := 1 / s ^ 4 with hu
  have c1 : 0.0006 / s ^ 4 = 0.0006 * u := by rw [hu]; ring
  have c2 : 1 / 200000 / s ^ 4 = 1 / 200000 * u := by rw [hu]; ring
  have c3 : 1 / 400000 / s ^ 4 = 1 / 400000 * u := by rw [hu]; ring
  have c4 : 0.000625 / s ^ 4 = 0.000625 * u := by rw [hu]; ring
  rw [c1] at hR0
  rw [c2] at hxs
  rw [c3] at hs8
  rw [c4]
  rw [abs_le] at hre hlb hR0 ⊢
  constructor <;> linarith [hre.1, hre.2, hlb.1, hlb.2, hR0.1, hR0.2]

example : type_of% @digamma_line_wired =
    type_of% @LeanLab.HelfgottMajor.BookZeroS1127c.digamma_line := rfl

end

section
open Complex Filter Topology LeanLab.HelfgottMajor.BookZeroS1127b
open LeanLab.HelfgottMajor.BookZeroS1127c

/-- PROVED, no open input: the statement of the LEAF `BookZeroS1127b.theta_stirling`, book Part I
page 73, the Stirling step of display 3.62. Same proof as `BookZeroS1127c.theta_stirling_of` with
`SPLIT_S1_theta_limit_wired.theta_limit_wired` and `digamma_line_wired` in place of the LEAFs. -/
theorem theta_stirling_wired {T : ℝ} (hT : 14 ≤ T) :
    |rsTheta T - (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8) - 1 / (48 * T)| ≤
      0.002 / T ^ 3 := by
  have hpi := Real.pi_pos
  set g : ℝ → ℝ := fun t => rsTheta t -
    (t / 2 * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8 + 1 / (48 * t)) with hg
  set g' : ℝ → ℝ := fun t =>
    ((logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re / 2 - Real.log Real.pi / 2) -
      (Real.log (t / (2 * Real.pi)) / 2 - 1 / (48 * t ^ 2)) with hg'
  have hgd : ∀ t, 0 < t → HasDerivAt g (g' t) t := fun t ht =>
    (theta_hasDerivAt t).sub (theta0_hasDerivAt ht)
  have hgb : ∀ t, 14 ≤ t → |g' t| ≤ 0.005 / t ^ 4 := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hd := digamma_line_wired ht
    have hlog : Real.log (t / (2 * Real.pi)) + Real.log Real.pi = Real.log (t / 2) := by
      rw [← Real.log_mul (by positivity) hpi.ne']
      congr 1; field_simp
    have e : g' t = ((logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re -
        Real.log (t / 2) + 1 / (24 * t ^ 2)) / 2 := by
      rw [hg']; simp only
      rw [← hlog]; field_simp; ring
    rw [e, abs_div, abs_two]
    have : 0.01 / t ^ 4 / 2 = 0.005 / t ^ 4 := by ring
    linarith [div_le_div_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 2)]
  have hglim : Tendsto g atTop (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => 1 / (48 * t)) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := (1 / 48 : ℝ))).mul tendsto_inv_atTop_zero
      simp only [mul_zero] at this
      refine this.congr' (Eventually.of_forall fun t => ?_)
      field_simp
    have := SPLIT_S1_theta_limit_wired.theta_limit_wired.sub h2
    rw [sub_zero] at this
    refine this.congr' (Eventually.of_forall fun t => ?_)
    simp only [hg]; ring
  have hc3 : Tendsto (fun t : ℝ => 0.002 / t ^ 3) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (0.002 : ℝ))).mul
      ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).inv_tendsto_atTop)
    simp only [mul_zero] at this
    refine this.congr' (Eventually.of_forall fun t => ?_)
    simp only [div_eq_mul_inv, Pi.inv_apply]
  have hD : interior (Set.Ici (14 : ℝ)) = Set.Ioi 14 := interior_Ici
  -- the upper function is monotone
  have hmono : MonotoneOn (fun t => g t - 0.002 / t ^ 3) (Set.Ici 14) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => g' t - (-(3 * 0.002) / t ^ 4))
      (convex_Ici 14) ?_ ?_ ?_
    · intro t ht
      have ht0 : 0 < t := by have := Set.mem_Ici.mp ht; linarith
      exact ((hgd t ht0).sub (cube_hasDerivAt ht0 0.002)).continuousAt.continuousWithinAt
    · intro t ht
      rw [hD] at ht
      have ht0 : 0 < t := by have := Set.mem_Ioi.mp ht; linarith
      exact ((hgd t ht0).sub (cube_hasDerivAt ht0 0.002)).hasDerivWithinAt
    · intro t ht
      rw [hD] at ht
      have ht14 : 14 ≤ t := (Set.mem_Ioi.mp ht).le
      have := (abs_le.mp (hgb t ht14)).1
      have e : -(3 * 0.002) / t ^ 4 = -(0.006 / t ^ 4) := by ring
      have e2 : -(0.005 / t ^ 4) ≥ -(0.006 / t ^ 4) := by
        have : 0 < t ^ 4 := by positivity
        have : 0.005 / t ^ 4 ≤ 0.006 / t ^ 4 := div_le_div_of_nonneg_right (by norm_num) this.le
        linarith
      rw [e]; linarith
  have hanti : AntitoneOn (fun t => g t + 0.002 / t ^ 3) (Set.Ici 14) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => g' t + (-(3 * 0.002) / t ^ 4))
      (convex_Ici 14) ?_ ?_ ?_
    · intro t ht
      have ht0 : 0 < t := by have := Set.mem_Ici.mp ht; linarith
      exact ((hgd t ht0).add (cube_hasDerivAt ht0 0.002)).continuousAt.continuousWithinAt
    · intro t ht
      rw [hD] at ht
      have ht0 : 0 < t := by have := Set.mem_Ioi.mp ht; linarith
      exact ((hgd t ht0).add (cube_hasDerivAt ht0 0.002)).hasDerivWithinAt
    · intro t ht
      rw [hD] at ht
      have ht14 : 14 ≤ t := (Set.mem_Ioi.mp ht).le
      have := (abs_le.mp (hgb t ht14)).2
      have e : -(3 * 0.002) / t ^ 4 = -(0.006 / t ^ 4) := by ring
      have e2 : 0.005 / t ^ 4 ≤ 0.006 / t ^ 4 := by
        have : 0 < t ^ 4 := by positivity
        exact div_le_div_of_nonneg_right (by norm_num) this.le
      rw [e]; linarith
  have hup : g T - 0.002 / T ^ 3 ≤ 0 := by
    have hl : Tendsto (fun t => g t - 0.002 / t ^ 3) atTop (𝓝 0) := by
      simpa using hglim.sub hc3
    refine ge_of_tendsto hl ?_
    filter_upwards [eventually_ge_atTop T] with X hX
    exact hmono (Set.mem_Ici.mpr hT) (Set.mem_Ici.mpr (hT.trans hX)) hX
  have hlo : 0 ≤ g T + 0.002 / T ^ 3 := by
    have hl : Tendsto (fun t => g t + 0.002 / t ^ 3) atTop (𝓝 0) := by
      simpa using hglim.add hc3
    refine le_of_tendsto hl ?_
    filter_upwards [eventually_ge_atTop T] with X hX
    exact hanti (Set.mem_Ici.mpr hT) (Set.mem_Ici.mpr (hT.trans hX)) hX
  have e : rsTheta T - (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8) -
      1 / (48 * T) = g T := by simp only [hg]; ring
  rw [e, abs_le]
  constructor <;> linarith

example : type_of% @theta_stirling_wired =
    type_of% @LeanLab.HelfgottMajor.BookZeroS1127b.theta_stirling := rfl

end

section
open LeanLab.HelfgottMajor.ZeroCount1623 LeanLab.HelfgottMajor.BookZeroS1127
open LeanLab.HelfgottMajor.BookZeroS1127b
open Complex

/-- PROVED, no open input: the statement of the LEAF `BookZeroS1127.book_362_weak`, book Part I
page 73, display 3.62, the Riemann von Mangoldt formula with Stirling remainder in its weak form.
Same proof as `BookZeroS1127b.book_362_weak_of` with `S16Backlund362Wired.backlund_362_wired` and
`theta_stirling_wired` in place of the LEAFs. -/
theorem book_362_weak_wired (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |bookCount χ T - bookMain 1 T - 7 / 8 - zetaS T| ≤
      5 / (48 * Real.pi * T) + 0.068 / T ^ 3 := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hT0 : 0 < T := by linarith
  have hb := S16Backlund362Wired.backlund_362_wired χ hT hord
  have hs := theta_stirling_wired hT
  have hmain : bookMain 1 T = (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2) / Real.pi := by
    unfold bookMain
    rw [Nat.cast_one, one_mul,
      show T / (2 * Real.pi * Real.exp 1) = T / (2 * Real.pi) / Real.exp 1 by rw [div_div],
      Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    field_simp
  set D := rsTheta T - (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8) -
    1 / (48 * T) with hD
  have hval : bookCount χ T - bookMain 1 T - 7 / 8 - zetaS T =
      (D + 1 / (48 * T)) / Real.pi := by
    rw [hb, hmain, hD]
    field_simp
    ring
  rw [hval, abs_div, abs_of_pos hpi, div_le_iff₀ hpi]
  have h1 : (5 / (48 * Real.pi * T) + 0.068 / T ^ 3) * Real.pi =
      5 / (48 * T) + 0.068 * Real.pi / T ^ 3 := by
    field_simp
  rw [h1]
  have hT3 : 0 < T ^ 3 := by positivity
  have h2 : 0.002 / T ^ 3 ≤ 0.068 * Real.pi / T ^ 3 :=
    div_le_div_of_nonneg_right (by nlinarith) hT3.le
  have h3 : 1 / (48 * T) ≤ 5 / (48 * T) :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have h4 : 0 ≤ 1 / (48 * T) := by positivity
  calc |D + 1 / (48 * T)| ≤ |D| + |1 / (48 * T)| := abs_add_le _ _
    _ = |D| + 1 / (48 * T) := by rw [abs_of_nonneg h4]
    _ ≤ 5 / (48 * T) + 0.068 * Real.pi / T ^ 3 := by linarith

example : type_of% @book_362_weak_wired =
    type_of% @LeanLab.HelfgottMajor.BookZeroS1127.book_362_weak := rfl

end

section
open LeanLab.HelfgottMajor.ZeroCount1623 LeanLab.HelfgottMajor.BookZeroSplit1122
open LeanLab.HelfgottMajor.BookZeroHonest1123 LeanLab.HelfgottMajor.BookZeroBW1123
open LeanLab.HelfgottMajor.BookZeroS1127
open Complex Set Filter Topology

/-- Same statement and proof as `BookZeroS1127.count_of_S`, with `book_362_weak_wired` in place
of the LEAF: from display 3.62 and a bound on S of T to a bound on the count, off ordinates. -/
theorem count_of_S_wired (χ : DirichletCharacter ℂ 1) {t s : ℝ} (ht : 14 ≤ t)
    (ho : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ t)
    (hS : |zetaS t| ≤ s) :
    |bookCount χ t - bookMain 1 t - 7 / 8| ≤ s + (5 / (48 * Real.pi * t) + 0.068 / t ^ 3) := by
  have h := book_362_weak_wired χ ht ho
  rw [abs_le] at h hS ⊢
  constructor <;> linarith [h.1, h.2, hS.1, hS.2]

/-- The statement of the HARD LEAF `BookZeroSplit1122.zeta_362_363_first`, book display 3.62 with
the first line of display 3.63, CONDITIONAL ON the single LEAF `BookZeroS1127.tru12_S`, Trudgian
2012 Theorem 1. Same proof as `BookZeroS1127.zeta_362_363_first_of_S` with `count_of_S_wired`. -/
theorem zeta_362_363_first_of_tru12 (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14.13 ≤ T) :
    |bookCount χ T - bookMain 1 T - 7 / 8| ≤
      0.17 * Real.log T + 1.998 + 5 / (48 * Real.pi * T) + 0.068 / T ^ 3 := by
  have hT0 : 0 < T := by linarith
  have hB : ContinuousAt (fun t : ℝ => 0.17 * Real.log t + 1.998 +
      (5 / (48 * Real.pi * t) + 0.068 / t ^ 3)) T :=
    ((continuousAt_const.mul (Real.continuousAt_log hT0.ne')).add continuousAt_const).add
      (continuousAt_err hT0)
  have := (bound_at χ hT0 (show (14 : ℝ) < T by linarith) (lt_add_one T) _ hB
    (fun t ht _ ho => count_of_S_wired χ ht.le ho (tru12_S ht.le ho))).1
  linarith

example : type_of% @zeta_362_363_first_of_tru12 =
    type_of% @LeanLab.HelfgottMajor.BookZeroSplit1122.zeta_362_363_first := rfl

/-- The statement of the HARD LEAF `BookZeroSplit1122.zeta_362_363_second`, book display 3.62 with
the second line of display 3.63, CONDITIONAL ON the two LEAFs `BookZeroS1127.bw_S_low` and
`BookZeroS1127.bw_S_high`, Bellotti and Wong, only. Same proof as
`BookZeroS1127.zeta_362_363_second_of_S` with `count_of_S_wired`. -/
theorem zeta_362_363_second_of_bw (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14.13 ≤ T) :
    |bookCount χ T - bookMain 1 T - 7 / 8| ≤
      0.112 * Real.log T + 0.278 * Real.log (Real.log T) + 2.51 +
        5 / (48 * Real.pi * T) + 0.068 / T ^ 3 := by
  have hT0 : 0 < T := by linarith
  have hlog1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]; linarith [Real.exp_one_lt_d9]
  have hll : 0 ≤ Real.log (Real.log T) := Real.log_nonneg hlog1
  rcases lt_or_ge T 30610046000 with hlo | hhi
  · have hB : ContinuousAt (fun t : ℝ => 2.5167 +
        (5 / (48 * Real.pi * t) + 0.068 / t ^ 3)) T :=
      continuousAt_const.add (continuousAt_err hT0)
    have := (bound_at χ hT0 (show (14 : ℝ) < T by linarith) hlo _ hB
      (fun t ht ht2 ho => count_of_S_wired χ ht.le ho (bw_S_low ht.le ht2.le ho))).1
    nlinarith
  · have hB := (continuousAt_loglog (show 1 < T by linarith) 0.112 0.12567 2.89916).add
      (continuousAt_err hT0)
    have := (bound_at χ hT0 (show (30610046000 - 1 : ℝ) < T by linarith) (lt_add_one T) _ hB
      (fun t ht _ ho => by
        have ht14 : 14 ≤ t := by linarith
        rcases lt_or_ge t 30610046000 with h1 | h1
        · have hS := bw_S_low ht14 h1.le ho
          have hlt : 1 ≤ Real.log t := by
            rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
          have := Real.log_nonneg hlt
          exact count_of_S_wired χ ht14 ho (by nlinarith)
        · exact count_of_S_wired χ ht14 ho (bw_S_high h1 ho))).1
    simp only [Pi.add_apply] at this
    obtain ⟨h24, h3⟩ := log_bounds_T0 hhi
    nlinarith

example : type_of% @zeta_362_363_second_of_bw =
    type_of% @LeanLab.HelfgottMajor.BookZeroSplit1122.zeta_362_363_second := rfl

end

end LeanLab.HelfgottMajor.S16Book362Wired

#print axioms LeanLab.HelfgottMajor.S16Book362Wired.digamma_line_wired
#print axioms LeanLab.HelfgottMajor.S16Book362Wired.theta_stirling_wired
#print axioms LeanLab.HelfgottMajor.S16Book362Wired.book_362_weak_wired
#print axioms LeanLab.HelfgottMajor.S16Book362Wired.count_of_S_wired
#print axioms LeanLab.HelfgottMajor.S16Book362Wired.zeta_362_363_first_of_tru12
#print axioms LeanLab.HelfgottMajor.S16Book362Wired.zeta_362_363_second_of_bw
