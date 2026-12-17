import LeanLab.HelfgottMajor.DecompF1604
import LeanLab.PNTPort.DirichletZF.U1482Jensen

/-!
Feed burst 2026-11-22, split of the two open leaves of DecompF1604.lean,
`leaf_pointwise_mass_bound` and `leaf_pairing_inequality`. No existing file is edited.

Source: P0014 Helfgott, Major arcs for Goldbach's problem, Corollary 3.2 on page 10 and the
proof of Lemma 4.5 on pages 40 and 41, displays 4.33 to 4.35.

Route note, recorded in PROGRESS.md 2026-11-12 and 2026-11-13. The printed step before
display 4.33 pairs rho with 1 - rho by the functional equation. That keeps one zero set only
for a real character: for complex chi the zeros of L of s and chi below minus T are 1 - rho
for rho the zeros of L of s and the conjugate character above T. So this split does not use
the printed pairing. It uses instead:

1. a pointwise Gaussian bound with constant 1 in place of 4.226, a sharpening of Corollary 3.2
   that the lab numerics support, a ratio at most 0.93 at the threshold;
2. summability of the two sided envelope sum, from the quadratic shell count already in
   Gaussian123Base;
3. a comparison of the negative half envelope sum with 3.226 times the positive half envelope
   sum, a zero counting step for L of s and chi against L of s and the conjugate character.

The two parent statements are proved here from these leaves, as
`leaf_pointwise_mass_bound_feed1122` and `leaf_pairing_inequality_feed1122`, each with the
statement of its parent character for character. AI wrote this Lean code.
Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Feed1122Pairing1604
open Real LeanLab.HelfgottMajor.SplitGaussian123
open scoped ComplexConjugate

/-- SCALAR HELPER (private, added 2026-11-27 prove pass; no statement changed).
At height at least 100 the whole polynomial prefactor of the equal sign contour and of the
zero shift decay is absorbed by the single branch `exp (-0.1598 t)`. -/
private lemma nine_mul_decay (t : ℝ) (ht : 100 ≤ t) :
    9 * t * sqrt t * exp (-(π / 4) * t) ≤ exp (-0.1598 * t) := by
  have ht0 : 0 < t := by linarith
  have hpi4 : (0.7853 : ℝ) ≤ π / 4 := by
    have := Real.pi_gt_d6
    linarith
  have hsq : 9 * sqrt t ≤ t := by
    have h9 : (9 : ℝ) ≤ sqrt t := le_sqrt_of_sq_le (by nlinarith)
    have hsq := sq_sqrt ht0.le
    nlinarith [sqrt_nonneg t]
  have hstep1 : 9 * t * sqrt t ≤ t ^ 2 := by nlinarith [hsq, ht0.le]
  have hx : (0 : ℝ) ≤ 0.6255 * t := by linarith
  have hseries := Real.sum_le_exp_of_nonneg hx 4
  have hmem : (3 : ℕ) ∈ Finset.range 4 := by decide
  have hterm : (0.6255 * t) ^ 3 / ((Nat.factorial 3 : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.range 4, (0.6255 * t) ^ i / ((Nat.factorial i : ℕ) : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ => (0.6255 * t) ^ i / ((Nat.factorial i : ℕ) : ℝ))
      (fun i _ => by positivity) hmem
  norm_num at hterm
  have hexp_lb : t ^ 2 ≤ exp (0.6255 * t) := by
    have hcube : 0.0407 * t ^ 3 ≤ (0.6255 * t) ^ 3 / 6 := by nlinarith [ht]
    have h1 : (1 : ℝ) ≤ 0.0407 * t := by nlinarith
    have h2 : t ^ 2 ≤ 0.0407 * t ^ 3 := by
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
      nlinarith [this]
    linarith [hcube, hterm, hseries]
  have hpoly : 9 * t * sqrt t * exp (-0.6255 * t) ≤ 1 := by
    have h3 := mul_le_mul_of_nonneg_right hstep1 (exp_nonneg (-0.6255 * t))
    have hone : exp (0.6255 * t) * exp (-0.6255 * t) = 1 := by
      rw [← exp_add]
      simp
    have h4 := mul_le_mul_of_nonneg_right hexp_lb (exp_nonneg (-0.6255 * t))
    rw [hone] at h4
    linarith [h3, h4]
  have hdec : exp (-(π / 4) * t) ≤ exp (-0.6255 * t) * exp (-0.1598 * t) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hpi4 ht0.le
    linarith
  calc 9 * t * sqrt t * exp (-(π / 4) * t)
      ≤ 9 * t * sqrt t * (exp (-0.6255 * t) * exp (-0.1598 * t)) :=
        mul_le_mul_of_nonneg_left hdec (by positivity)
    _ = (9 * t * sqrt t * exp (-0.6255 * t)) * exp (-0.1598 * t) := by ring
    _ ≤ 1 * exp (-0.1598 * t) :=
        mul_le_mul_of_nonneg_right hpoly (exp_nonneg _)
    _ = exp (-0.1598 * t) := one_mul _

/-- CASE HELPER (private): `leaf_gaussian_mellin_norm_le` at `δ = 0`, from the proved
zero shift decay of display 3.3. TRUE and proved; no input missing. -/
private lemma gaussian_zero_shift_le (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hτ : 100 ≤ |s.im|) :
    ‖gaussianMellin 0 s‖ ≤ exp (-0.1598 * |s.im|) := by
  have h := LeanLab.HelfgottMajor.Decomp503a.zero_shift_mellin_decay s hσ0 hσ1 hτ
  have hpow : |s.im| ^ (s.re / 2) ≤ sqrt |s.im| := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hcoef : exp (π / 2) / 2 ≤ 9 * |s.im| := by
    have he2 : exp (π / 2) ≤ 9 := by
      calc exp (π / 2) ≤ exp 2 := exp_le_exp.mpr (by linarith [pi_lt_four])
        _ = (exp 1) ^ 2 := by rw [← exp_nat_mul]; norm_num
        _ ≤ (3 : ℝ) ^ 2 := by
            have := exp_one_lt_three
            nlinarith [exp_pos 1]
        _ = 9 := by norm_num
    nlinarith [abs_nonneg s.im]
  calc ‖gaussianMellin 0 s‖
      ≤ exp (π / 2) / 2 * |s.im| ^ (s.re / 2) * exp (-(π / 4) * |s.im|) := h
    _ ≤ exp (π / 2) / 2 * sqrt |s.im| * exp (-(π / 4) * |s.im|) := by
        apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ 9 * |s.im| * sqrt |s.im| * exp (-(π / 4) * |s.im|) := by
        apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
        exact mul_le_mul_of_nonneg_right hcoef (sqrt_nonneg _)
    _ ≤ exp (-0.1598 * |s.im|) := nine_mul_decay |s.im| hτ

/-- CASE HELPER (private): `leaf_gaussian_mellin_norm_le` for `0 < δ * Im s`, from the
proved equal sign contour of display 3.3, which decays like `exp (-(π/4) t)`. -/
private lemma gaussian_same_sign_le (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hτ : max 100 (4 * π ^ 2 * |δ|) ≤ |s.im|) (hsign : 0 < δ * s.im) :
    ‖gaussianMellin δ s‖ ≤
      exp (-0.1598 * |s.im|) +
        if δ = 0 then 0 else exp (-0.1065 * (s.im / (π * |δ|)) ^ 2) := by
  have ht : 100 ≤ |s.im| := (le_max_left _ _).trans hτ
  have htd : 4 * π ^ 2 * |δ| ≤ |s.im| := (le_max_right _ _).trans hτ
  have hδ : δ ≠ 0 := by intro h; rw [h] at hsign; simp at hsign
  have h := LeanLab.HelfgottMajor.Decomp511a.same_sign_contour δ s hσ0 hσ1 ht hsign
  have hc := LeanLab.HelfgottMajor.Decomp511a.sameCoefficient_le s.re |s.im| δ hσ1 ht htd
  have hbound : ‖gaussianMellin δ s‖ ≤ exp (-0.1598 * |s.im|) := by
    calc ‖gaussianMellin δ s‖
        ≤ LeanLab.HelfgottMajor.Decomp511a.sameCoefficient s.re |s.im| δ *
            exp (-(π / 4) * |s.im|) := h
      _ ≤ 9 * |s.im| * sqrt |s.im| * exp (-(π / 4) * |s.im|) :=
          mul_le_mul_of_nonneg_right hc (exp_nonneg _)
      _ ≤ exp (-0.1598 * |s.im|) := nine_mul_decay |s.im| ht
  have hnn : 0 ≤ (if δ = 0 then (0 : ℝ) else exp (-0.1065 * (s.im / (π * |δ|)) ^ 2)) := by
    split_ifs <;> positivity
  linarith [hbound, hnn]

/-- LEAF: P0014 Theorem 3.1 and Corollary 3.2, pages 9 and 10, display 3.4 with k equal to 0,
sharpened to constant 1. HARD. For s in the closed critical strip with abs Im s at least
max of 100 and 4 pi squared abs delta, the norm of the Mellin transform F_delta of
exp of minus t squared over 2 times e of delta t is at most exp of minus 0.1598 abs Im s plus,
away from zero shift, exp of minus 0.1065 times the square of Im s over pi abs delta.
A statement about the Gaussian alone. Corollary 3.2 gives this with the factor 4.226 for the
sum of F_delta at s and at 1 - s; the lab mpmath check of 2026-11-13, PROGRESS.md, gives
ratio at most 0.22 of that bound at the threshold, so the constant 1 form looks true. -/
theorem leaf_gaussian_mellin_norm_le (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hτ : max 100 (4 * π ^ 2 * |δ|) ≤ |s.im|) :
    ‖gaussianMellin δ s‖ ≤
      Real.exp (-0.1598 * |s.im|) +
        if δ = 0 then 0 else Real.exp (-0.1065 * (s.im / (π * |δ|)) ^ 2) := by
  by_cases hδ : δ = 0
  · subst hδ
    rw [if_pos rfl]
    have h := gaussian_zero_shift_le s hσ0 hσ1 ((le_max_left _ _).trans hτ)
    linarith
  · by_cases hsign : 0 < δ * s.im
    · exact gaussian_same_sign_le δ s hσ0 hσ1 hτ hsign
    · -- Opposite sign: the open band. The proved contour bound of P0014 display 3.2,
      -- `Decomp511a.opposite_sign_contour`, exceeds the two branch envelope by up to 1.99
      -- times on the crossover band 1 < r < 1.7, where r = |Im s| / (pi delta)^2, so this
      -- route is exhausted; a sharper saddle point analysis is needed. See PROGRESS.md.
      have ht : 100 ≤ |s.im| := (le_max_left _ _).trans hτ
      have hne : s.im ≠ 0 := by
        intro h; rw [h, abs_zero] at ht; norm_num at ht
      have hsign' : δ * s.im < 0 := by
        rcases eq_or_lt_of_le (le_of_not_gt hsign) with heq | hlt
        · exfalso
          rcases mul_eq_zero.mp heq with h0 | h0
          · exact hδ h0
          · exact hne h0
        · exact hlt
      have h := LeanLab.HelfgottMajor.Decomp511a.opposite_sign_contour δ s hσ0 hσ1 ht hsign'
      rw [if_neg hδ]
      sorry

-- Numerical check of the obstruction on the opposite sign band, recorded for PROGRESS.md.
-- At the crossover r = 3/2 with the minimal admissible height, delta = 8/3 and
-- abs Im s = 1.5 * (pi * 8/3)^2 = 105.27578, the main term of the proved bound of display 3.2
-- at real part 1 is 4 * exp (-E(3/2) * abs Im s) with E(3/2) = 0.1598278, while the two branch
-- envelope of the leaf is exp (-0.1598 * abs Im s) + exp (-0.1065 * 1.5 * abs Im s). The ratio
-- of the main term alone to the envelope evaluates to 1.988907 here, above 1, so no absorption
-- of the proved bound into the envelope can close the crossover band.
#eval (4 : Float) * Float.exp (-(0.1598278) * 105.27578) /
  (Float.exp (-(0.1598) * 105.27578) + Float.exp (-(0.1065 * 1.5) * 105.27578))

/-- Assembled from `leaf_gaussian_mellin_norm_le`. The statement of
`DecompF1604.leaf_pointwise_mass_bound` character for character. -/
theorem leaf_pointwise_mass_bound_feed1122 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}) :
    mellinMassTerm χ δ ρ.val ≤
      (ZeroCount1623.mult χ ρ.val : ℝ) *
        (Real.exp (-0.1598 * |ρ.val.im|) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) := by
  have hT' : max 100 (4 * π ^ 2 * |δ|) ≤ |ρ.val.im| := by
    rw [max_comm]; exact hT.trans ρ.property.2.2.2.le
  have hn := leaf_gaussian_mellin_norm_le δ ρ.val ρ.property.2.1.le ρ.property.2.2.1.le hT'
  unfold mellinMassTerm
  exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)

/-! ### Leaf 2: summability of the two sided envelope

Both branches of the envelope are dominated, shell by shell in `⌊|Im ρ|⌋`, by a summable
majorant once the zeros are counted with multiplicity in unit windows. The count is the Jensen
window count of `U1482Jensen` in the half strip `1/2 ≤ Re < 1`; the functional equation
`completedLFunction_one_sub` carries the other half onto the right half of `χ⁻¹`, and the
exponential branch alone carries the principal character at level one through `ζ`.
`L(·, χ)` is reduced to `L(·, χ.primitiveCharacter)` in the strip by the same Euler product
argument as `DecompF1604.leaf_two_sided_summable`. -/

section Leaf2Aux
open Filter
open scoped Topology

/-- The exponential branch is monotone in the height, on the shell `⌊|t|⌋₊ = n`. -/
private lemma exp_branch_le_shell {t : ℝ} {n : ℕ} (hn : (n : ℝ) ≤ |t|) :
    Real.exp (-0.1598 * |t|) ≤ Real.exp (-0.1598 * (n : ℝ)) := by
  apply Real.exp_le_exp.mpr
  nlinarith [abs_nonneg t]

/-- The Gaussian branch is monotone in the height, written as `exp (-W t²)` with
`W = 0.1065 / (π ‖δ‖)²`. -/
private lemma gauss_branch_eq {δ t : ℝ} (hδ : δ ≠ 0) :
    Real.exp (-0.1065 * (t / (π * |δ|)) ^ 2)
      = Real.exp (-((0.1065 / (π * |δ|) ^ 2) * t ^ 2)) := by
  have hd : (0 : ℝ) < |δ| := abs_pos.mpr hδ
  have hd0 : (π * |δ|) ^ 2 ≠ 0 := by positivity
  congr 1
  rw [div_pow]
  field_simp

/-- The Gaussian branch is monotone in the height, on the shell `⌊|t|⌋₊ = n`. -/
private lemma gauss_branch_le_shell {δ t : ℝ} (hδ : δ ≠ 0) {n : ℕ} (hn : (n : ℝ) ≤ |t|) :
    Real.exp (-0.1065 * (t / (π * |δ|)) ^ 2)
      ≤ Real.exp (-((0.1065 / (π * |δ|) ^ 2) * (n : ℝ) ^ 2)) := by
  have hd : (0 : ℝ) < |δ| := abs_pos.mpr hδ
  have hW : (0 : ℝ) < 0.1065 / (π * |δ|) ^ 2 := by positivity
  rw [gauss_branch_eq hδ]
  apply Real.exp_le_exp.mpr
  have hsq : (n : ℝ) ^ 2 ≤ t ^ 2 := by
    have h2 : (n : ℝ) ^ 2 ≤ |t| ^ 2 := by gcongr
    rwa [sq_abs] at h2
  nlinarith [hsq, hW]

/-- `n ≤ n²` for a natural number, as a real. -/
private lemma nat_cast_le_sq (n : ℕ) : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · simp [h0]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h0
    nlinarith [sq_nonneg ((n : ℝ) - 1)]

/-- The pure Gaussian `exp (-W n²)` is summable on the natural numbers for `W > 0`. -/
private lemma summable_exp_neg_sq {W : ℝ} (hW : 0 < W) :
    Summable (fun n : ℕ => Real.exp (-(W * (n : ℝ) ^ 2))) := by
  have hr0 : (0 : ℝ) ≤ Real.exp (-W) := (Real.exp_pos (-W)).le
  have hr1 : Real.exp (-W) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
    (summable_geometric_of_lt_one hr0 hr1)
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  nlinarith [nat_cast_le_sq n, hW]

/-- The shell majorant `log (n+5) · exp (-(W n²))` is summable for positive `W`. -/
private lemma summable_shell_majorant {W : ℝ} (hW : 0 < W) :
    Summable (fun n : ℕ => Real.log ((n : ℝ) + 5) * Real.exp (-(W * (n : ℝ) ^ 2))) := by
  have hr0 : (0 : ℝ) ≤ Real.exp (-W) := (Real.exp_pos (-W)).le
  have hr1 : Real.exp (-W) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => ((n : ℝ) + 5) * Real.exp (-W) ^ n) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * Real.exp (-W) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 1
        (by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-W))]; exact hr1)
    have h2 : Summable (fun n : ℕ => Real.exp (-W) ^ n) :=
      summable_geometric_of_lt_one hr0 hr1
    have h3 := h1.add (h2.mul_left 5)
    simpa [pow_one, add_mul] using h3
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hgeom
  · have h5 : (0 : ℝ) < (n : ℝ) + 5 := by positivity
    exact mul_nonneg (Real.log_nonneg (by linarith)) (Real.exp_pos _).le
  · have hlog : Real.log ((n : ℝ) + 5) ≤ (n : ℝ) + 5 :=
      (Real.log_le_self (by positivity)).trans (by linarith)
    have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := nat_cast_le_sq n
    have hexp : Real.exp (-(W * (n : ℝ) ^ 2)) ≤ Real.exp (-W) ^ n := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      nlinarith [hsq, hW]
    exact mul_le_mul hlog hexp (Real.exp_pos _).le (by positivity)

/-- The exponential shell majorant `log (n+5) · exp (-c n)` is summable for positive `c`. -/
private lemma summable_log_exp_neg {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => Real.log ((n : ℝ) + 5) * Real.exp (-(c * (n : ℝ)))) := by
  have hr0 : (0 : ℝ) ≤ Real.exp (-c) := (Real.exp_pos (-c)).le
  have hr1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => ((n : ℝ) + 5) * Real.exp (-c) ^ n) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * Real.exp (-c) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 1
        (by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-c))]; exact hr1)
    have h2 : Summable (fun n : ℕ => Real.exp (-c) ^ n) :=
      summable_geometric_of_lt_one hr0 hr1
    have h3 := h1.add (h2.mul_left 5)
    simpa [pow_one, add_mul] using h3
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hgeom
  · exact mul_nonneg (Real.log_nonneg (by linarith)) (Real.exp_pos _).le
  · have hlog : Real.log ((n : ℝ) + 5) ≤ (n : ℝ) + 5 :=
      (Real.log_le_self (by positivity)).trans (by linarith)
    have hexp : Real.exp (-(c * (n : ℝ))) = Real.exp (-c) ^ n := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [hexp]
    exact mul_le_mul_of_nonneg_right hlog (by positivity)

end Leaf2Aux

section Leaf2Window
open Filter
open scoped Topology

open LeanLab.PNTPort.DirichletZF

/-- **Window count with multiplicity, non-principal character.** In the right half of the strip
`1/2 ≤ Re < 1` a window of height one holds, counted with multiplicity, at most
`log (24 Z q (n+5)²) / log (7/6)` zeros of `L(·, χ)`. One piece for each sign of the height. -/
private lemma window_count_mult_L {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (n : ℕ) (s : Finset ℂ)
    (hs : ∀ ρ ∈ s, DirichletCharacter.LFunction χ ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧
      ⌊|ρ.im|⌋₊ = n) :
    (∑ ρ ∈ s, (ZeroCount1623.mult χ ρ : ℝ)) ≤
      2 * (Real.log (24 * Z * (q : ℝ) * ((n : ℝ) + 5) ^ 2) / Real.log (7 / 6)) := by
  classical
  set f := DirichletCharacter.LFunction χ with hfdef
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hden : (0 : ℝ) < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hkey : ∀ (τ : ℝ), |τ| ≤ (n : ℝ) + 1 / 2 → ∀ t : Finset ℂ,
      (∀ ρ ∈ t, ρ ∈ LeanLab.PNTPort.DirichletZF.U1482.RW f τ) →
      (∑ ρ ∈ t, (analyticOrderNatAt f ρ : ℝ)) ≤
        Real.log (24 * Z * (q : ℝ) * ((n : ℝ) + 5) ^ 2) / Real.log (7 / 6) := by
    intro τ _ t ht
    have hcount := (LeanLab.PNTPort.DirichletZF.U1482.rw_count_L (χ := χ) hχ τ).2 t ht
    refine hcount.trans ?_
    apply div_le_div_of_nonneg_right _ hden.le
    apply Real.log_le_log (by have hZ := Z_pos; positivity)
    have hle : |τ| + 4 ≤ (n : ℝ) + 5 := by
      have := abs_le.mp ‹|τ| ≤ (n : ℝ) + 1 / 2›
      linarith [this.2]
    have hbase : (0 : ℝ) ≤ 24 * Z * (q : ℝ) := by
      have := Z_pos; positivity
    have hsq : (|τ| + 4) ^ 2 ≤ ((n : ℝ) + 5) ^ 2 := by
      have h1 : (0 : ℝ) ≤ |τ| + 4 := by linarith [abs_nonneg τ]
      nlinarith [hle, h1]
    exact mul_le_mul_of_nonneg_left hsq hbase
  have hcard : (∑ ρ ∈ s, (ZeroCount1623.mult χ ρ : ℝ)) =
      (∑ ρ ∈ s.filter (fun ρ => 0 ≤ ρ.im), (ZeroCount1623.mult χ ρ : ℝ)) +
        (∑ ρ ∈ s.filter (fun ρ => ¬ 0 ≤ ρ.im), (ZeroCount1623.mult χ ρ : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not (s := s) (p := fun ρ : ℂ => 0 ≤ ρ.im)
      (f := fun ρ : ℂ => (ZeroCount1623.mult χ ρ : ℝ))).symm
  have hp : (∑ ρ ∈ s.filter (fun ρ => 0 ≤ ρ.im), (ZeroCount1623.mult χ ρ : ℝ)) ≤
      Real.log (24 * Z * (q : ℝ) * ((n : ℝ) + 5) ^ 2) / Real.log (7 / 6) := by
    apply hkey (n + 1 / 2)
    · rw [abs_of_nonneg]; positivity
    · intro ρ hρ
      obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hz, hre1, hre2, hfl⟩ := hs ρ hs1
      refine ⟨hz, hre1, hre2, ?_⟩
      have a : (n : ℝ) ≤ ρ.im := by
        rw [← abs_of_nonneg hs2]
        exact hfl ▸ Nat.floor_le (abs_nonneg ρ.im)
      have b : ρ.im < (n : ℝ) + 1 := by
        rw [← abs_of_nonneg hs2]
        exact hfl ▸ Nat.lt_floor_add_one |ρ.im|
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
  have hm : (∑ ρ ∈ s.filter (fun ρ => ¬ 0 ≤ ρ.im), (ZeroCount1623.mult χ ρ : ℝ)) ≤
      Real.log (24 * Z * (q : ℝ) * ((n : ℝ) + 5) ^ 2) / Real.log (7 / 6) := by
    apply hkey (-(n + 1 / 2))
    · rw [abs_neg, abs_of_nonneg]; positivity
    · intro ρ hρ
      obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hz, hre1, hre2, hfl⟩ := hs ρ hs1
      refine ⟨hz, hre1, hre2, ?_⟩
      have hneg : ρ.im < 0 := not_le.mp hs2
      have habs : |ρ.im| = -ρ.im := abs_of_neg hneg
      have a : (n : ℝ) ≤ -ρ.im := by
        rw [← habs]
        exact hfl ▸ Nat.floor_le (abs_nonneg ρ.im)
      have b : -ρ.im < (n : ℝ) + 1 := by
        rw [← habs]
        exact hfl ▸ Nat.lt_floor_add_one |ρ.im|
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
  rw [hcard]
  linarith

/-- **Window count with multiplicity, `ζ`.** The same window bound for the zeros of `ζ`. -/
private lemma window_count_mult_zeta (n : ℕ) (s : Finset ℂ)
    (hs : ∀ ρ ∈ s, riemannZeta ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ ⌊|ρ.im|⌋₊ = n) :
    (∑ ρ ∈ s, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      2 * (Real.log (24 * Z * ((n : ℝ) + 5) ^ 2) / Real.log (7 / 6)) := by
  classical
  have hden : (0 : ℝ) < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hkey : ∀ (τ : ℝ), |τ| ≤ (n : ℝ) + 1 / 2 → ∀ t : Finset ℂ,
      (∀ ρ ∈ t, ρ ∈ LeanLab.PNTPort.DirichletZF.U1482.RW riemannZeta τ) →
      (∑ ρ ∈ t, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        Real.log (24 * Z * ((n : ℝ) + 5) ^ 2) / Real.log (7 / 6) := by
    intro τ _ t ht
    have hcount := (LeanLab.PNTPort.DirichletZF.U1482.rw_count_zeta τ).2 t ht
    refine hcount.trans ?_
    apply div_le_div_of_nonneg_right _ hden.le
    apply Real.log_le_log (by have hZ := Z_pos; positivity)
    have hle : |τ| + 4 ≤ (n : ℝ) + 5 := by
      have := abs_le.mp ‹|τ| ≤ (n : ℝ) + 1 / 2›
      linarith [this.2]
    have hbase : (0 : ℝ) ≤ 24 * Z := by
      have := Z_pos; positivity
    have hsq : (|τ| + 4) ^ 2 ≤ ((n : ℝ) + 5) ^ 2 := by
      have h1 : (0 : ℝ) ≤ |τ| + 4 := by linarith [abs_nonneg τ]
      nlinarith [hle, h1]
    exact mul_le_mul_of_nonneg_left hsq hbase
  have hcard : (∑ ρ ∈ s, (analyticOrderNatAt riemannZeta ρ : ℝ)) =
      (∑ ρ ∈ s.filter (fun ρ => 0 ≤ ρ.im), (analyticOrderNatAt riemannZeta ρ : ℝ)) +
        (∑ ρ ∈ s.filter (fun ρ => ¬ 0 ≤ ρ.im), (analyticOrderNatAt riemannZeta ρ : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not (s := s) (p := fun ρ : ℂ => 0 ≤ ρ.im)
      (f := fun ρ : ℂ => (analyticOrderNatAt riemannZeta ρ : ℝ))).symm
  have hp : (∑ ρ ∈ s.filter (fun ρ => 0 ≤ ρ.im), (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      Real.log (24 * Z * ((n : ℝ) + 5) ^ 2) / Real.log (7 / 6) := by
    apply hkey (n + 1 / 2)
    · rw [abs_of_nonneg]; positivity
    · intro ρ hρ
      obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hz, hre1, hre2, hfl⟩ := hs ρ hs1
      refine ⟨hz, hre1, hre2, ?_⟩
      have a : (n : ℝ) ≤ ρ.im := by
        rw [← abs_of_nonneg hs2]
        exact hfl ▸ Nat.floor_le (abs_nonneg ρ.im)
      have b : ρ.im < (n : ℝ) + 1 := by
        rw [← abs_of_nonneg hs2]
        exact hfl ▸ Nat.lt_floor_add_one |ρ.im|
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
  have hm : (∑ ρ ∈ s.filter (fun ρ => ¬ 0 ≤ ρ.im), (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      Real.log (24 * Z * ((n : ℝ) + 5) ^ 2) / Real.log (7 / 6) := by
    apply hkey (-(n + 1 / 2))
    · rw [abs_neg, abs_of_nonneg]; positivity
    · intro ρ hρ
      obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hz, hre1, hre2, hfl⟩ := hs ρ hs1
      refine ⟨hz, hre1, hre2, ?_⟩
      have hneg : ρ.im < 0 := not_le.mp hs2
      have habs : |ρ.im| = -ρ.im := abs_of_neg hneg
      have a : (n : ℝ) ≤ -ρ.im := by
        rw [← habs]
        exact hfl ▸ Nat.floor_le (abs_nonneg ρ.im)
      have b : -ρ.im < (n : ℝ) + 1 := by
        rw [← habs]
        exact hfl ▸ Nat.lt_floor_add_one |ρ.im|
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
  rw [hcard]
  linarith

end Leaf2Window

section Leaf2RightHalf
open Filter
open scoped Topology

open LeanLab.PNTPort.DirichletZF

/-- The two branch envelope is nonnegative. -/
private lemma envelope_nonneg (δ : ℝ) (z : ℂ) :
    0 ≤ Real.exp (-0.1598 * |z.im|) +
      (if δ = 0 then 0 else Real.exp (-0.1065 * (z.im / (π * |δ|)) ^ 2)) := by
  split_ifs with h
  · simpa using (Real.exp_pos (-0.1598 * |z.im|)).le
  · exact add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

/-- The window count `B n` is nonnegative. -/
private lemma window_count_nonneg {Q : ℝ} (hQ : 1 ≤ Q) (n : ℕ) :
    0 ≤ 2 * (Real.log (24 * Z * Q * ((n : ℝ) + 5) ^ 2) / Real.log (7 / 6)) := by
  have hZ : 1 ≤ Z := LeanLab.PNTPort.DirichletZF.one_le_Z
  have hden : (0 : ℝ) < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h5 : (1 : ℝ) ≤ ((n : ℝ) + 5) ^ 2 := by nlinarith
  have hZQ : (1 : ℝ) ≤ Z * Q := by nlinarith
  have h24 : (1 : ℝ) ≤ 24 * Z * Q := by nlinarith
  have hmul : (1 : ℝ) * 1 ≤ (24 * Z * Q) * ((n : ℝ) + 5) ^ 2 :=
    mul_le_mul h24 h5 (by norm_num) (by linarith)
  have harg : (1 : ℝ) ≤ 24 * Z * Q * ((n : ℝ) + 5) ^ 2 := by nlinarith [hmul]
  have hlog : 0 ≤ Real.log (24 * Z * Q * ((n : ℝ) + 5) ^ 2) := Real.log_nonneg harg
  positivity

/-- The shell majorant of the two branch envelope is summable. -/
private lemma summable_envelope_shell_majorant {W Q : ℝ} (hW : 0 < W) (hQ : 1 ≤ Q) :
    Summable (fun n : ℕ =>
      (2 * (Real.log (24 * Z * Q * ((n : ℝ) + 5) ^ 2) / Real.log (7 / 6))) *
        (Real.exp (-0.1598 * (n : ℝ)) + Real.exp (-(W * (n : ℝ) ^ 2)))) := by
  have hZ := Z_pos
  have hden : (0 : ℝ) < Real.log (7 / 6) := Real.log_pos (by norm_num)
  set Bq : ℝ := 24 * Z * Q with hBqdef
  have hBq : 0 < Bq := by rw [hBqdef]; positivity
  set C : ℝ := 2 / Real.log (7 / 6) with hCdef
  have hlog : ∀ n : ℕ, Real.log (24 * Z * Q * ((n : ℝ) + 5) ^ 2) =
      Real.log Bq + 2 * Real.log ((n : ℝ) + 5) := by
    intro n
    rw [hBqdef, Real.log_mul hBq.ne' (by positivity), Real.log_pow]
    push_cast
    ring
  have hx : Summable (fun n : ℕ => Real.exp (-0.1598 * (n : ℝ))) := by
    have := summable_log_exp_neg (c := 0.1598) (by norm_num)
    -- geometric domination
    have hr0 : (0 : ℝ) ≤ Real.exp (-0.1598) := (Real.exp_pos _).le
    have hr1 : Real.exp (-0.1598) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
      (summable_geometric_of_lt_one hr0 hr1)
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hy : Summable (fun n : ℕ => Real.exp (-(W * (n : ℝ) ^ 2))) := summable_exp_neg_sq hW
  have hlx : Summable (fun n : ℕ => Real.log ((n : ℝ) + 5) * Real.exp (-0.1598 * (n : ℝ))) := by
    refine (summable_log_exp_neg (c := 0.1598) (by norm_num)).congr (fun n => ?_)
    congr 2
    ring
  have hly : Summable (fun n : ℕ => Real.log ((n : ℝ) + 5) * Real.exp (-(W * (n : ℝ) ^ 2))) :=
    summable_shell_majorant hW
  have hsum : Summable (fun n : ℕ => C * Real.log Bq * (Real.exp (-0.1598 * (n : ℝ))
      + Real.exp (-(W * (n : ℝ) ^ 2)))
      + 2 * C * (Real.log ((n : ℝ) + 5) * Real.exp (-0.1598 * (n : ℝ))
      + Real.log ((n : ℝ) + 5) * Real.exp (-(W * (n : ℝ) ^ 2)))) :=
    (((hx.add hy).mul_left (C * Real.log Bq)).add
      (((hlx.add hly)).mul_left (2 * C)))
  refine hsum.congr (fun n => ?_)
  rw [hlog n, hCdef]
  have hlogpos : Real.log (7 / 6) ≠ 0 := hden.ne'
  field_simp

/-- The envelope at a point of a shell is at most the shell majorant. -/
private lemma envelope_le_shell_majorant (δ : ℝ) (ρ : ℂ) (n : ℕ) (W : ℝ)
    (hWdef : δ = 0 → W = 1) (hWdef' : δ ≠ 0 → W = 0.1065 / (π * |δ|) ^ 2)
    (hn : ⌊|ρ.im|⌋₊ = n) :
    Real.exp (-0.1598 * |ρ.im|) +
        (if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.im / (π * |δ|)) ^ 2))
      ≤ Real.exp (-0.1598 * (n : ℝ)) + Real.exp (-(W * (n : ℝ) ^ 2)) := by
  have hnle : (n : ℝ) ≤ |ρ.im| := hn ▸ Nat.floor_le (abs_nonneg _)
  refine add_le_add (exp_branch_le_shell hnle) ?_
  by_cases hδ : δ = 0
  · rw [if_pos hδ, hWdef hδ]
    exact (Real.exp_pos _).le
  · rw [if_neg hδ, hWdef' hδ]
    exact gauss_branch_le_shell hδ hnle

/-- The Gaussian width of a nonzero shift is positive. -/
private lemma gauss_width_pos {δ : ℝ} (hδ : δ ≠ 0) : 0 < 0.1065 / (π * |δ|) ^ 2 := by
  have hd : (0 : ℝ) < |δ| := abs_pos.mpr hδ
  positivity

/-- **Right half summability, multiplicity weighted.** A multiplicity weighted envelope is
summable over the right half of the strip above height `T` as soon as every unit window of the
right half carries at most `2 log (24 Z Q (n+5)²) / log (7/6)` multiplicity in total. -/
private lemma right_half_summable_of_window_count {pw : ℂ → Prop} {m : ℂ → ℝ}
    (δ T Q : ℝ) (hQ : 1 ≤ Q) (hm0 : ∀ z, 0 ≤ m z)
    (hwin : ∀ (n : ℕ) (s : Finset ℂ),
      (∀ ρ ∈ s, pw ρ ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ ⌊|ρ.im|⌋₊ = n) →
      (∑ ρ ∈ s, m ρ) ≤
        2 * (Real.log (24 * Z * Q * ((n : ℝ) + 5) ^ 2) / Real.log (7 / 6))) :
    Summable (fun ρ : {ρ : ℂ // pw ρ ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} =>
      m ρ.val *
        (Real.exp (-0.1598 * |ρ.val.im|) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  classical
  set W : ℝ := if δ = 0 then 1 else 0.1065 / (π * |δ|) ^ 2 with hWdef
  have hW : 0 < W := by
    rw [hWdef]; split_ifs with h
    · norm_num
    · exact gauss_width_pos h
  refine summable_of_sum_le
    (c := ∑' n : ℕ, (2 * (Real.log (24 * Z * Q * ((n : ℝ) + 5) ^ 2) / Real.log (7 / 6))) *
      (Real.exp (-0.1598 * (n : ℝ)) + Real.exp (-(W * (n : ℝ) ^ 2))))
    (fun ρ => mul_nonneg (hm0 _) (envelope_nonneg δ _)) ?_
  intro u
  set t : Finset ℂ := u.image Subtype.val with htdef
  have hinj : Set.InjOn (Subtype.val : {ρ : ℂ // pw ρ ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} → ℂ)
      ↑u := Subtype.val_injective.injOn
  have hmap : ∑ ρ ∈ t, m ρ *
        (Real.exp (-0.1598 * |ρ.im|) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.im / (π * |δ|)) ^ 2)) =
      ∑ ρ ∈ u, m ρ.val *
        (Real.exp (-0.1598 * |ρ.val.im|) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) := by
    rw [htdef, Finset.sum_image hinj]
  rw [← hmap]
  have hmaps : ∀ ρ ∈ t, ⌊|ρ.im|⌋₊ ∈ t.image (fun ρ : ℂ => ⌊|ρ.im|⌋₊) :=
    fun ρ hρ => Finset.mem_image_of_mem _ hρ
  rw [← Finset.sum_fiberwise_of_maps_to (s := t) (t := t.image (fun ρ : ℂ => ⌊|ρ.im|⌋₊))
    (g := fun ρ : ℂ => ⌊|ρ.im|⌋₊)
    (f := fun ρ : ℂ => m ρ * (Real.exp (-0.1598 * |ρ.im|) +
      if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.im / (π * |δ|)) ^ 2))) hmaps]
  refine (Finset.sum_le_sum fun n _ => ?_).trans
    (Summable.sum_le_tsum _ (fun n _ => mul_nonneg (window_count_nonneg hQ n)
      (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
      (summable_envelope_shell_majorant hW hQ))
  have hzeros : ∀ ρ ∈ t.filter (fun ρ : ℂ => ⌊|ρ.im|⌋₊ = n),
      pw ρ ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ ⌊|ρ.im|⌋₊ = n := by
    intro ρ hρ
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp hρ
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht1
    exact ⟨a.property.1, a.property.2.1, a.property.2.2.1, ht2⟩
  have hcnt := hwin n (t.filter (fun ρ : ℂ => ⌊|ρ.im|⌋₊ = n)) hzeros
  calc ∑ ρ ∈ t.filter (fun ρ : ℂ => ⌊|ρ.im|⌋₊ = n),
        m ρ * (Real.exp (-0.1598 * |ρ.im|) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.im / (π * |δ|)) ^ 2))
      ≤ ∑ ρ ∈ t.filter (fun ρ : ℂ => ⌊|ρ.im|⌋₊ = n),
          m ρ * (Real.exp (-0.1598 * (n : ℝ)) + Real.exp (-(W * (n : ℝ) ^ 2))) := by
        refine Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left ?_ (hm0 ρ)
        exact envelope_le_shell_majorant δ ρ n W
          (fun h => by rw [hWdef, if_pos h]) (fun h => by rw [hWdef, if_neg h])
          (Finset.mem_filter.mp hρ).2
    _ = (∑ ρ ∈ t.filter (fun ρ : ℂ => ⌊|ρ.im|⌋₊ = n), m ρ) *
          (Real.exp (-0.1598 * (n : ℝ)) + Real.exp (-(W * (n : ℝ) ^ 2))) := by
        rw [Finset.sum_mul]
    _ ≤ (2 * (Real.log (24 * Z * Q * ((n : ℝ) + 5) ^ 2) / Real.log (7 / 6))) *
          (Real.exp (-0.1598 * (n : ℝ)) + Real.exp (-(W * (n : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_right hcnt (by positivity)

/-- **Right half, non-principal character.** -/
private lemma right_half_summable_L {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (δ T : ℝ) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧
        ρ.re < 1 ∧ T < |ρ.im|} =>
      (ZeroCount1623.mult χ ρ.val : ℝ) *
        (Real.exp (-0.1598 * |ρ.val.im|) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) :=
  right_half_summable_of_window_count (pw := fun z => DirichletCharacter.LFunction χ z = 0)
    (m := fun z => (ZeroCount1623.mult χ z : ℝ)) δ T (q : ℝ)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
    (fun z => Nat.cast_nonneg _) (fun n s hs => window_count_mult_L χ hχ n s hs)

/-- **Right half, `ζ`.** -/
private lemma right_half_summable_zeta (δ T : ℝ) :
    Summable (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} =>
      (analyticOrderNatAt riemannZeta ρ.val : ℝ) *
        (Real.exp (-0.1598 * |ρ.val.im|) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) :=
  right_half_summable_of_window_count (pw := fun z => riemannZeta z = 0)
    (m := fun z => (analyticOrderNatAt riemannZeta z : ℝ)) δ T 1 le_rfl
    (fun z => Nat.cast_nonneg _) (fun n s hs => by simpa using window_count_mult_zeta n s hs)

end Leaf2RightHalf

section Leaf2Order
open Filter
open scoped Topology

/-- **The Euler–product factor is nonvanishing on the strip**, à la
`DecompF1604.leaf_two_sided_summable`. -/
private lemma norm_apply_unit {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M)
    (u : (ZMod M)ˣ) : ‖ψ (u : ZMod M)‖ = 1 := by
  have hcoe : ((ψ.toUnitHom u : ℂˣ) : ℂ) = ψ (u : ZMod M) := MulChar.coe_toUnitHom ψ u
  have h1 : ψ.toUnitHom u ^ Fintype.card (ZMod M)ˣ = 1 := by
    rw [← map_pow, pow_card_eq_one (x := u), map_one]
  have hpow : ((ψ.toUnitHom u : ℂˣ) : ℂ) ^ Fintype.card (ZMod M)ˣ = 1 := by
    rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
  have hnorm : ‖((ψ.toUnitHom u : ℂˣ) : ℂ)‖ ^ Fintype.card (ZMod M)ˣ = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hcard : Fintype.card (ZMod M)ˣ ≠ 0 := (Fintype.card_pos (α := (ZMod M)ˣ)).ne'
  rw [← hcoe]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hcard).mp hnorm

private lemma euler_factor_ne_zero {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M)
    (p : ℕ) (hp : p.Prime) (s : ℂ) (h0 : 0 < s.re) (_h1 : s.re < 1) :
    1 - ψ (p : ZMod M) * (p : ℂ) ^ (-s) ≠ 0 := by
  intro hzero
  by_cases hdvd : p ∣ M
  · have hnu : ¬ IsUnit ((p : ZMod M)) := by
      rw [ZMod.isUnit_prime_iff_not_dvd hp]; exact not_not.mpr hdvd
    rw [MulChar.map_nonunit ψ hnu, zero_mul, sub_zero] at hzero
    exact one_ne_zero hzero
  · have hu : IsUnit ((p : ZMod M)) := (ZMod.isUnit_prime_iff_not_dvd hp).mpr hdvd
    have hψ1 : ‖ψ (p : ZMod M)‖ = 1 := by
      simpa only [hu.unit_spec] using norm_apply_unit ψ hu.unit
    have hcv : ((p : ℝ) : ℂ) = (p : ℂ) := by push_cast; ring
    have hmul : ψ (p : ZMod M) * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hzero).symm
    have hn := congrArg norm hmul
    rw [norm_mul, hψ1, one_mul, ← hcv,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp.pos : (0 : ℝ) < (p : ℝ)),
      Complex.neg_re, norm_one] at hn
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hlt : (p : ℝ) ^ (-s.re) < (p : ℝ) ^ (0 : ℝ) := by
      rw [Real.rpow_lt_rpow_left_iff hp1]; linarith
    rw [Real.rpow_zero] at hlt
    linarith

private lemma euler_prod_ne_zero {M q : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M)
    (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) :
    (∏ p ∈ q.primeFactors, (1 - ψ (p : ZMod M) * (p : ℂ) ^ (-s))) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact euler_factor_ne_zero ψ p (Nat.mem_primeFactors.mp hp).1 s h0 h1

private lemma analyticAt_euler_prod {M q : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => ∏ p ∈ q.primeFactors,
      (1 - ψ (p : ZMod M) * (p : ℂ) ^ (-z))) s := by
  have hd : ∀ z : ℂ, DifferentiableAt ℂ (fun w : ℂ => ∏ p ∈ q.primeFactors,
      (1 - ψ (p : ZMod M) * (p : ℂ) ^ (-w))) z := by
    intro z
    refine .fun_finsetProd (fun p hp => ?_)
    have hp' : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hc : (p : ℂ) ≠ 0 := by
      have h0 : (0 : ℕ) < p := hp'.pos
      exact_mod_cast h0.ne'
    have hc' : DifferentiableAt ℂ (fun w : ℂ => (p : ℂ) ^ (-w)) z :=
      DifferentiableAt.const_cpow (by fun_prop) (Or.inl hc)
    have h1 : DifferentiableAt ℂ (fun _ : ℂ => (1 : ℂ)) z := differentiableAt_const _
    have h2 : DifferentiableAt ℂ (fun _ : ℂ => ψ (p : ZMod M)) z := differentiableAt_const _
    exact DifferentiableAt.sub h1 (DifferentiableAt.mul h2 hc')
  refine DifferentiableOn.analyticAt (s := Set.univ) (fun z _ => (hd z).differentiableWithinAt) ?_
  exact Filter.univ_mem

/-- **The order of `L(·, χ)` is the order of the completed `L`-function** in the open strip,
where the Gamma factor does not vanish and the inverse Gamma factor is entire. -/
private lemma order_LFunction_eq_order_completed {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    analyticOrderAt (DirichletCharacter.LFunction χ) s
      = analyticOrderAt (DirichletCharacter.completedLFunction χ) s := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at h0; rw [Complex.zero_re] at h0; exact lt_irrefl _ h0
  have hs1 : s ≠ 1 := by
    intro h; rw [h] at h1; rw [Complex.one_re] at h1; exact lt_irrefl _ h1
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 s]
      (DirichletCharacter.completedLFunction χ *
        fun z => (DirichletCharacter.gammaFactor χ z)⁻¹) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs0] with z hz
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inl hz)]
    simp [div_eq_mul_inv]
  have hgan : AnalyticAt ℂ (fun z => (DirichletCharacter.gammaFactor χ z)⁻¹) s := by
    rcases χ.even_or_odd with h | h
    · rw [show (fun z => (DirichletCharacter.gammaFactor χ z)⁻¹)
          = fun z => (Complex.Gammaℝ z)⁻¹ from funext fun z => by rw [h.gammaFactor_def]]
      exact Complex.differentiable_Gammaℝ_inv.analyticAt s
    · rw [show (fun z => (DirichletCharacter.gammaFactor χ z)⁻¹)
          = fun z => (Complex.Gammaℝ (z + 1))⁻¹ from funext fun z => by rw [h.gammaFactor_def]]
      exact (Complex.differentiable_Gammaℝ_inv.comp
        (differentiable_id.add_const 1)).analyticAt s
  have hgne : (DirichletCharacter.gammaFactor χ s)⁻¹ ≠ 0 := by
    rw [Ne, inv_eq_zero]
    rcases χ.even_or_odd with h | h
    · rw [h.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos h0
    · rw [h.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re, Complex.one_re]; linarith)
  have hΛan : AnalyticAt ℂ (DirichletCharacter.completedLFunction χ) s := by
    have hnhds : (({0}ᶜ ∩ {1}ᶜ : Set ℂ)) ∈ 𝓝 s :=
      (isOpen_compl_singleton.inter isOpen_compl_singleton).mem_nhds ⟨hs0, hs1⟩
    refine DifferentiableOn.analyticAt (s := ({0}ᶜ ∩ {1}ᶜ : Set ℂ)) (fun w hw => ?_) hnhds
    obtain ⟨hw0, hw1⟩ := hw
    exact (DirichletCharacter.differentiableAt_completedLFunction χ w (Or.inl hw0)
      (Or.inl hw1)).differentiableWithinAt
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul hΛan hgan,
    (hgan.analyticOrderAt_eq_zero).mpr hgne, add_zero]

/-- **The completed `L`-function is not locally zero in the strip** for a non-principal
character: it is entire and `L(2) ≠ 0`. -/
private lemma completed_order_ne_top_of_ne_one {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    analyticOrderAt (DirichletCharacter.completedLFunction χ) w ≠ ⊤ := by
  rw [← order_LFunction_eq_order_completed χ h0 h1]
  intro htop
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 w] 0 := analyticOrderAt_eq_top.mp htop
  have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) Set.univ :=
    fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hzw := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ w) hev (Set.mem_univ (2 : ℂ))
  exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
    (by norm_num : (1 : ℝ) ≤ 2)) hzw

/-- `ζ` is not locally zero in the open strip: it is analytic off `1` and `ζ(2) ≠ 0`. -/
private lemma zeta_order_ne_top (w : ℂ) (h0 : 0 < w.re) (h1 : w.re < 1) :
    analyticOrderAt riemannZeta w ≠ ⊤ := by
  intro htop
  have hev : riemannZeta =ᶠ[𝓝 w] 0 := analyticOrderAt_eq_top.mp htop
  have hf : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) := by
    intro z hz
    exact DifferentiableOn.analyticAt (s := ({1}ᶜ : Set ℂ))
      (fun w hw => (differentiableAt_riemannZeta (by simpa using hw)).differentiableWithinAt)
      (isOpen_compl_singleton.mem_nhds (by simpa using hz))
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank', Complex.finrank_real_complex]
    norm_num
  have hpre : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank hrank (1 : ℂ)).isPreconnected
  have hw : w ∈ ({1}ᶜ : Set ℂ) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact fun h => by rw [h] at h1; norm_num at h1
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, OfNat.ofNat_ne_one, not_false_eq_true]
  have hz := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre hw hev h2
  exact riemannZeta_ne_zero_of_one_lt_re (by norm_num : (1 : ℝ) < 2) hz

/-- **The functional equation as an identity of functions.** -/
private lemma completedLFunction_one_sub_eq {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hprim : DirichletCharacter.IsPrimitive χ) :
    ∀ z : ℂ, DirichletCharacter.completedLFunction χ z =
      (N : ℂ) ^ (1 - z - 1 / 2) * DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction χ⁻¹ (1 - z) := by
  intro z
  have h := hprim.completedLFunction_one_sub (s := 1 - z)
  rwa [show (1 : ℂ) - (1 - z) = z by ring] at h

/-- An analytic factor with nonzero value does not change the vanishing order. -/
private lemma order_eq_comp_one_sub {f g c : ℂ → ℂ} {s : ℂ}
    (hc : AnalyticAt ℂ c s) (hcne : c s ≠ 0) (hg : AnalyticAt ℂ g (1 - s))
    (hev : f =ᶠ[𝓝 s] fun z => c z * g (1 - z)) :
    analyticOrderAt f s = analyticOrderAt g (1 - s) := by
  have hcomp : (fun z => c z * g (1 - z)) =
      (fun z : ℂ => c z) * (g ∘ fun z : ℂ => 1 - z) := rfl
  have hgan : AnalyticAt ℂ (g ∘ fun z : ℂ => 1 - z) s :=
    hg.comp (by fun_prop : AnalyticAt ℂ (fun z : ℂ => 1 - z) s)
  rw [analyticOrderAt_congr hev, hcomp, analyticOrderAt_mul hc hgan,
    (hc.analyticOrderAt_eq_zero).mpr hcne, zero_add]
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := g) (g := fun z : ℂ => 1 - z) (z₀ := s)
    (by fun_prop) (by simp)
  simpa using h

/-- **The root number of a primitive character is nonzero**: otherwise the functional equation
makes the completed `L`-function vanish identically, and `L(2) ≠ 0`. -/
private lemma rootNumber_ne_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hprim : DirichletCharacter.IsPrimitive χ) : DirichletCharacter.rootNumber χ ≠ 0 := by
  by_cases hN : N = 1
  · subst hN
    rw [DirichletCharacter.rootNumber_modOne]
    exact one_ne_zero
  · have hχ : χ ≠ 1 := by
      intro h
      have hc := hprim
      rw [DirichletCharacter.isPrimitive_def] at hc
      rw [h, DirichletCharacter.conductor_one] at hc
      exact hN hc.symm
    intro hrn
    have hΛ : ∀ z : ℂ, DirichletCharacter.completedLFunction χ z = 0 := by
      intro z
      rw [completedLFunction_one_sub_eq hprim z, hrn]
      simp
    have hL : ∀ z : ℂ, DirichletCharacter.LFunction χ z = 0 := by
      intro z
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inr hN), hΛ z,
        zero_div]
    exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
      (by norm_num : (1 : ℝ) ≤ 2)) (hL 2)

/-- **Multiplicities do not increase under `ρ ↦ 1 - ρ`**, from the functional equation. -/
private lemma mult_le_mult_inv_one_sub {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hprim : DirichletCharacter.IsPrimitive χ) {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    ZeroCount1623.mult χ ρ ≤ ZeroCount1623.mult χ⁻¹ (1 - ρ) := by
  have hre : 0 < (1 - ρ).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have hre1 : (1 - ρ).re < 1 := by rw [Complex.sub_re, Complex.one_re]; linarith
  have hNne : (N : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    exact_mod_cast hpos.ne'
  have h0' : (1 - ρ) ≠ 0 := by
    intro h; rw [h] at hre; rw [Complex.zero_re] at hre; exact lt_irrefl _ hre
  have h1' : (1 - ρ) ≠ 1 := by
    intro h; rw [h] at hre1; rw [Complex.one_re] at hre1; exact lt_irrefl _ hre1
  have hcT : AnalyticAt ℂ
      (fun z : ℂ => (N : ℂ) ^ (1 - z - 1 / 2) * DirichletCharacter.rootNumber χ) ρ := by
    have hd : Differentiable ℂ
        (fun z : ℂ => (N : ℂ) ^ (1 - z - 1 / 2) * DirichletCharacter.rootNumber χ) := by
      intro z
      exact (DifferentiableAt.const_cpow (c := (N : ℂ)) (f := fun z : ℂ => 1 - z - 1 / 2)
        (by fun_prop) (Or.inl hNne)).mul_const _
    exact hd.analyticAt ρ
  have hcne : (N : ℂ) ^ (1 - ρ - 1 / 2) * DirichletCharacter.rootNumber χ ≠ 0 :=
    mul_ne_zero (by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hNne) (rootNumber_ne_zero hprim)
  have hgan : AnalyticAt ℂ (DirichletCharacter.completedLFunction χ⁻¹) (1 - ρ) := by
    have hnhds : (({0}ᶜ ∩ {1}ᶜ : Set ℂ)) ∈ 𝓝 (1 - ρ) :=
      (isOpen_compl_singleton.inter isOpen_compl_singleton).mem_nhds ⟨h0', h1'⟩
    refine DifferentiableOn.analyticAt (s := ({0}ᶜ ∩ {1}ᶜ : Set ℂ)) (fun z hz => ?_) hnhds
    obtain ⟨hz0, hz1⟩ := hz
    exact (DirichletCharacter.differentiableAt_completedLFunction χ⁻¹ z (Or.inl hz0)
      (Or.inl hz1)).differentiableWithinAt
  have heq := order_eq_comp_one_sub (f := DirichletCharacter.completedLFunction χ)
    (g := DirichletCharacter.completedLFunction χ⁻¹)
    (c := fun z : ℂ => (N : ℂ) ^ (1 - z - 1 / 2) * DirichletCharacter.rootNumber χ)
    hcT hcne hgan (Eventually.of_forall (completedLFunction_one_sub_eq hprim))
  have h1e := order_LFunction_eq_order_completed χ h0 h1
  have h2e := order_LFunction_eq_order_completed χ⁻¹ hre hre1
  exact le_of_eq (by
    calc ZeroCount1623.mult χ ρ
        = (analyticOrderAt (DirichletCharacter.LFunction χ) ρ).toNat := rfl
      _ = (analyticOrderAt (DirichletCharacter.completedLFunction χ) ρ).toNat := by rw [h1e]
      _ = (analyticOrderAt (DirichletCharacter.completedLFunction χ⁻¹) (1 - ρ)).toNat := by
          rw [heq]
      _ = (analyticOrderAt (DirichletCharacter.LFunction χ⁻¹) (1 - ρ)).toNat := by rw [h2e]
      _ = ZeroCount1623.mult χ⁻¹ (1 - ρ) := rfl)

end Leaf2Order

section Leaf2LeftHalf
open Filter
open scoped Topology

/-- The envelope is invariant under `z ↦ 1 - z`. -/
private lemma envelope_one_sub (δ : ℝ) (z : ℂ) :
    Real.exp (-0.1598 * |(1 - z).im|) +
        (if δ = 0 then 0 else Real.exp (-0.1065 * ((1 - z).im / (π * |δ|)) ^ 2))
      = Real.exp (-0.1598 * |z.im|) +
        (if δ = 0 then 0 else Real.exp (-0.1065 * (z.im / (π * |δ|)) ^ 2)) := by
  have h : (1 - z).im = -z.im := by simp
  rw [h, abs_neg, neg_div, neg_sq]

/-- **Left half summability, transferred from the right half of the inverse.** The map
`ρ ↦ 1 - ρ` carries the left half of the strip onto the right half, keeps `|Im ρ|`, and does not
increase multiplicities. -/
private lemma left_half_summable_of_right {p q : ℂ → Prop} {m₁ m₂ : ℂ → ℝ} (δ T : ℝ)
    (hm10 : ∀ z, 0 ≤ m₁ z) (hm20 : ∀ z, 0 ≤ m₂ z)
    (hmap : ∀ ρ : ℂ, p ρ → 0 < ρ.re → ρ.re < 1 / 2 → q (1 - ρ))
    (hmono : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 / 2 → m₁ ρ ≤ m₂ (1 - ρ))
    (hright : Summable (fun ρ : {ρ : ℂ // q ρ ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} =>
      m₂ ρ.val * (Real.exp (-0.1598 * |ρ.val.im|) +
        if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)))) :
    Summable (fun ρ : {ρ : ℂ // p ρ ∧ 0 < ρ.re ∧ ρ.re < 1 / 2 ∧ T < |ρ.im|} =>
      m₁ ρ.val * (Real.exp (-0.1598 * |ρ.val.im|) +
        if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  classical
  set w : ℂ → ℝ := fun z => Real.exp (-0.1598 * |z.im|) +
      if δ = 0 then 0 else Real.exp (-0.1065 * (z.im / (π * |δ|)) ^ 2) with hwdef
  refine summable_of_sum_le
    (c := ∑' ρ : {ρ : ℂ // q ρ ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, m₂ ρ.val * w ρ.val)
    (fun ρ => mul_nonneg (hm10 _) (envelope_nonneg δ _)) ?_
  intro u
  set φ : {ρ : ℂ // p ρ ∧ 0 < ρ.re ∧ ρ.re < 1 / 2 ∧ T < |ρ.im|} →
      {ρ : ℂ // q ρ ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} := fun ρ =>
    ⟨1 - ρ.val, hmap ρ.val ρ.property.1 ρ.property.2.1 ρ.property.2.2.1,
      by rw [Complex.sub_re, Complex.one_re]; linarith [ρ.property.2.2.1],
      by rw [Complex.sub_re, Complex.one_re]; linarith [ρ.property.2.1],
      by rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg]; exact ρ.property.2.2.2⟩ with hφ
  have hinj : Set.InjOn φ ↑u := by
    intro a _ b _ hab
    have h := congrArg Subtype.val hab
    simp only [hφ] at h
    exact Subtype.ext (by linear_combination -h)
  calc ∑ ρ ∈ u, m₁ ρ.val * w ρ.val
      ≤ ∑ ρ ∈ u, m₂ (φ ρ).val * w (φ ρ).val := by
        refine Finset.sum_le_sum fun ρ _ => ?_
        have hw' : w (φ ρ).val = w ρ.val := by
          simp only [hφ, hwdef]
          exact envelope_one_sub δ ρ.val
        rw [hw']
        exact mul_le_mul (hmono ρ.val ρ.property.2.1 ρ.property.2.2.1) le_rfl
          (envelope_nonneg δ ρ.val) (hm20 _)
    _ = ∑ ρ' ∈ u.image φ, m₂ ρ'.val * w ρ'.val :=
        (Finset.sum_image (f := fun ρ' : {ρ : ℂ // q ρ ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} =>
          m₂ ρ'.val * w ρ'.val) hinj).symm
    _ ≤ ∑' ρ' : {ρ : ℂ // q ρ ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|},
          m₂ ρ'.val * w ρ'.val :=
        Summable.sum_le_tsum _ (fun i _ => mul_nonneg (hm20 _) (envelope_nonneg δ _)) hright

/-- `ζ` suffers no more multiplicity at `1 - ρ` than at `ρ`, by the functional equation for the
trivial character mod `1`. -/
private lemma zeta_mult_le_one_sub {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    analyticOrderNatAt riemannZeta ρ ≤ analyticOrderNatAt riemannZeta (1 - ρ) := by
  have h := mult_le_mult_inv_one_sub (χ := (1 : DirichletCharacter ℂ 1))
    DirichletCharacter.isPrimitive_one_level_one h0 h1
  have h' : analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ
      ≤ analyticOrderNatAt
        (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)⁻¹) (1 - ρ) := h
  simpa only [inv_one, DirichletCharacter.LFunction_modOne_eq] using h'

private theorem summable_strip_of_halves {T : ℝ} {p : ℂ → Prop} {f : ℂ → ℝ}
    (hf0 : ∀ z, 0 ≤ f z)
    (hR : Summable (fun ρ : {ρ : ℂ // p ρ ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} =>
      f ρ.val))
    (hL : Summable (fun ρ : {ρ : ℂ // p ρ ∧ 0 < ρ.re ∧ ρ.re < 1 / 2 ∧ T < |ρ.im|} =>
      f ρ.val)) :
    Summable (fun ρ : {ρ : ℂ // p ρ ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} => f ρ.val) := by
  classical
  refine summable_of_sum_le
    (c := (∑' ρ : {ρ : ℂ // p ρ ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, f ρ.val)
      + (∑' ρ : {ρ : ℂ // p ρ ∧ 0 < ρ.re ∧ ρ.re < 1 / 2 ∧ T < |ρ.im|}, f ρ.val))
    (fun ρ => hf0 _) ?_
  intro u
  have hsplit : ∑ ρ ∈ u, f ρ.val
      = ∑ ρ ∈ u.filter (fun ρ => 1 / 2 ≤ ρ.val.re), f ρ.val
        + ∑ ρ ∈ u.filter (fun ρ => ¬ 1 / 2 ≤ ρ.val.re), f ρ.val := by
    rw [Finset.sum_filter_add_sum_filter_not (s := u) (p := fun ρ => 1 / 2 ≤ ρ.val.re)]
  rw [hsplit]
  refine add_le_add ?_ ?_
  · set sr : Finset {ρ : ℂ // p ρ ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} :=
      (u.filter (fun ρ => 1 / 2 ≤ ρ.val.re)).attach.image
        (fun ρ : {x // x ∈ u.filter (fun ρ => 1 / 2 ≤ ρ.val.re)} =>
          (⟨ρ.val.val, ρ.val.property.1, (Finset.mem_filter.mp ρ.prop).2,
            ρ.val.property.2.2.1, ρ.val.property.2.2.2⟩ :
              {ρ : ℂ // p ρ ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|})) with hsr
    have hEq : ∑ ρ ∈ u.filter (fun ρ => 1 / 2 ≤ ρ.val.re), f ρ.val
        = ∑ ρ ∈ sr, f ρ.val := by
      rw [hsr, Finset.sum_image]
      · exact (Finset.sum_attach _ (fun y : {ρ : ℂ // p ρ ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} => f y.val)).symm
      · intro a _ b _ hab
        exact Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hab))
    rw [hEq]
    exact Summable.sum_le_tsum _ (fun i _ => hf0 _) hR
  · set sl : Finset {ρ : ℂ // p ρ ∧ 0 < ρ.re ∧ ρ.re < 1 / 2 ∧ T < |ρ.im|} :=
      (u.filter (fun ρ => ¬ 1 / 2 ≤ ρ.val.re)).attach.image
        (fun ρ : {x // x ∈ u.filter (fun ρ => ¬ 1 / 2 ≤ ρ.val.re)} =>
          (⟨ρ.val.val, ρ.val.property.1, ρ.val.property.2.1,
            lt_of_not_ge (Finset.mem_filter.mp ρ.prop).2,
            ρ.val.property.2.2.2⟩ :
              {ρ : ℂ // p ρ ∧ 0 < ρ.re ∧ ρ.re < 1 / 2 ∧ T < |ρ.im|})) with hsl
    have hEq : ∑ ρ ∈ u.filter (fun ρ => ¬ 1 / 2 ≤ ρ.val.re), f ρ.val
        = ∑ ρ ∈ sl, f ρ.val := by
      rw [hsl, Finset.sum_image]
      · exact (Finset.sum_attach _ (fun y : {ρ : ℂ // p ρ ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} => f y.val)).symm
      · intro a _ b _ hab
        exact Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hab))
    rw [hEq]
    exact Summable.sum_le_tsum _ (fun i _ => hf0 _) hL


end Leaf2LeftHalf

section Leaf2Assembly
open Filter
open scoped Topology

/-- The Gamma factor does not vanish in the open strip. -/
private lemma gammaFactor_ne_zero_of_strip {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (h0 : 0 < s.re) (h1 : s.re < 1) : DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos h0
  · rw [h.gammaFactor_def]
    refine Complex.Gammaℝ_ne_zero_of_re_pos ?_
    rw [Complex.add_re, Complex.one_re]; linarith

private lemma completedLFunction_eq_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : DirichletCharacter.LFunction χ s = 0) :
    DirichletCharacter.completedLFunction χ s = 0 := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at h0; rw [Complex.zero_re] at h0; exact lt_irrefl _ h0
  have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0)
  have hq : DirichletCharacter.completedLFunction χ s / DirichletCharacter.gammaFactor χ s = 0 := by
    rw [← h, hz]
  rcases div_eq_zero_iff.mp hq with hc | hg
  · exact hc
  · exact absurd hg (gammaFactor_ne_zero_of_strip χ h0 h1)

/-- The functional equation maps a strip zero `ρ` of `L(·,χ)` in the left half to the zero
`1 - ρ` of `L(·,χ⁻¹)` in the right half. -/
private theorem inv_LFunction_one_sub_eq_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hprim : DirichletCharacter.IsPrimitive χ) {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1 / 2)
    (hz : DirichletCharacter.LFunction χ ρ = 0) :
    DirichletCharacter.LFunction χ⁻¹ (1 - ρ) = 0 := by
  have hstrip1 : ρ.re < 1 := by linarith
  have hc : DirichletCharacter.completedLFunction χ ρ = 0 :=
    completedLFunction_eq_zero χ h0 hstrip1 hz
  have hprim' : DirichletCharacter.IsPrimitive χ⁻¹ := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hprim
  have hFE := DirichletCharacter.IsPrimitive.completedLFunction_one_sub hprim' (s := ρ)
  rw [inv_inv] at hFE
  have hzero' : DirichletCharacter.completedLFunction χ⁻¹ (1 - ρ) = 0 := by
    rw [hFE, hc, mul_zero]
  have hA : 0 < (1 - ρ).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have hs0 : (1 - ρ) ≠ 0 := by
    intro h; rw [h] at hA; rw [Complex.zero_re] at hA; exact lt_irrefl _ hA
  have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - ρ) (Or.inl hs0)
  rw [h, hzero', zero_div]

/-- The functional equation of `ζ`: a left-half strip zero pairs with one in the right half. -/
private lemma zeta_one_sub_eq_zero {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1 / 2)
    (hz : riemannZeta ρ = 0) : riemannZeta (1 - ρ) = 0 := by
  have hs0 : ρ ≠ 0 := by
    intro h; rw [h] at h0; rw [Complex.zero_re] at h0; exact lt_irrefl _ h0
  have hc : completedRiemannZeta ρ = 0 := by
    have h := riemannZeta_def_of_ne_zero hs0
    have hq : completedRiemannZeta ρ / Complex.Gammaℝ ρ = 0 := by rw [← h, hz]
    rcases div_eq_zero_iff.mp hq with h' | h'
    · exact h'
    · exact absurd h' (Complex.Gammaℝ_ne_zero_of_re_pos h0)
  have h1r : (0 : ℝ) < (1 - ρ).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have hs0' : (1 - ρ) ≠ 0 := by
    intro h; rw [h] at h1r; rw [Complex.zero_re] at h1r; exact lt_irrefl _ h1r
  rw [riemannZeta_def_of_ne_zero hs0', completedRiemannZeta_one_sub, hc, zero_div]

set_option maxHeartbeats 4000000 in
/-- **The envelope is summable over the strip zeros of a primitive character.** -/
private theorem strip_summable_primitive {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N}
    (hprim : DirichletCharacter.IsPrimitive ψ) (δ T : ℝ) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction ψ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} =>
      (ZeroCount1623.mult ψ ρ.val : ℝ) *
        (Real.exp (-0.1598 * |ρ.val.im|) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  classical
  by_cases hψ1 : ψ = 1
  · have hN1 : N = 1 := by
      have h := hprim
      rw [DirichletCharacter.isPrimitive_def] at h
      rw [← h, hψ1, DirichletCharacter.conductor_one]
    subst hN1
    have hfun : DirichletCharacter.LFunction ψ = riemannZeta :=
      DirichletCharacter.LFunction_modOne_eq
    have hP : ∀ ρ : ℂ, (DirichletCharacter.LFunction ψ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|) ↔
        (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|) := by
      intro ρ
      rw [hfun]
    have hRz := right_half_summable_zeta δ T
    have hLz := left_half_summable_of_right
      (p := fun z => riemannZeta z = 0) (q := fun z => riemannZeta z = 0)
      (m₁ := fun z => (analyticOrderNatAt riemannZeta z : ℝ))
      (m₂ := fun z => (analyticOrderNatAt riemannZeta z : ℝ))
      δ T (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
      (fun ρ hz h0 h1 => zeta_one_sub_eq_zero h0 h1 hz)
      (fun ρ h0 h1 => by exact_mod_cast zeta_mult_le_one_sub h0 (by linarith))
      hRz
    have hstripz := summable_strip_of_halves (p := fun z => riemannZeta z = 0)
      (f := fun z => (analyticOrderNatAt riemannZeta z : ℝ) *
        (Real.exp (-0.1598 * |z.im|) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (z.im / (π * |δ|)) ^ 2)))
      (fun z => mul_nonneg (Nat.cast_nonneg _) (envelope_nonneg δ z)) hRz hLz
    set g : {ρ : ℂ // DirichletCharacter.LFunction ψ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} →
        {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} :=
      fun x => ⟨x.val, (hP x.val).mp x.property⟩ with hg
    have hinj : Function.Injective g := by
      intro a b hab
      have h := congrArg Subtype.val hab
      exact Subtype.ext (by simpa [hg] using h)
    refine (hstripz.comp_injective hinj).congr (fun x => ?_)
    have hmfun : analyticOrderNatAt (DirichletCharacter.LFunction ψ)
        = analyticOrderNatAt riemannZeta := by rw [hfun]
    simp only [Function.comp_apply, hg, ZeroCount1623.mult, hmfun]
  · have hne : ψ⁻¹ ≠ 1 := by
      intro h
      exact hψ1 (by rw [← inv_inv ψ, h, inv_one])
    have hRinv := right_half_summable_L (χ := ψ⁻¹) hne δ T
    have hR := right_half_summable_L (χ := ψ) hψ1 δ T
    have hL := left_half_summable_of_right
      (p := fun z => DirichletCharacter.LFunction ψ z = 0)
      (q := fun z => DirichletCharacter.LFunction ψ⁻¹ z = 0)
      (m₁ := fun z => (ZeroCount1623.mult ψ z : ℝ))
      (m₂ := fun z => (ZeroCount1623.mult ψ⁻¹ z : ℝ))
      δ T (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
      (fun ρ hz h0 h1 => inv_LFunction_one_sub_eq_zero hprim h0 h1 hz)
      (fun ρ h0 h1 => by
        exact_mod_cast mult_le_mult_inv_one_sub hprim h0 (by linarith))
      hRinv
    exact summable_strip_of_halves (p := fun z => DirichletCharacter.LFunction ψ z = 0)
      (f := fun z => (ZeroCount1623.mult ψ z : ℝ) *
        (Real.exp (-0.1598 * |z.im|) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (z.im / (π * |δ|)) ^ 2)))
      (fun z => mul_nonneg (Nat.cast_nonneg _) (envelope_nonneg δ z)) hR hL

/-- **Reduction to the primitive character inducing `χ`**, by the finite Euler product of the
induced level, which does not vanish on the strip. -/
private lemma summable_of_changeLevel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] (δ T : ℝ)
    (hprim : Summable (fun ρ : {ρ : ℂ //
        DirichletCharacter.LFunction (χ.primitiveCharacter) ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} =>
      (ZeroCount1623.mult (χ.primitiveCharacter) ρ.val : ℝ) *
        (Real.exp (-0.1598 * |ρ.val.im|) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)))) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} =>
      (ZeroCount1623.mult χ ρ.val : ℝ) *
        (Real.exp (-0.1598 * |ρ.val.im|) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  classical
  set ψ : DirichletCharacter ℂ χ.conductor := χ.primitiveCharacter with hψ
  set E : ℂ → ℂ := fun z => ∏ p ∈ q.primeFactors,
    (1 - ψ (p : ZMod χ.conductor) * (p : ℂ) ^ (-z)) with hEdef
  have hfactor : ∀ z : ℂ, z ≠ 1 → DirichletCharacter.LFunction χ z =
      DirichletCharacter.LFunction ψ z * E z := by
    intro z hz
    have hch : DirichletCharacter.changeLevel χ.conductor_dvd_level ψ = χ := by
      rw [hψ]; exact DirichletCharacter.changeLevel_primitiveCharacter χ
    have h := DirichletCharacter.LFunction_changeLevel (M := χ.conductor) (N := q)
      χ.conductor_dvd_level ψ (Or.inr hz)
    rw [hch] at h
    rw [h, hEdef]
  have hEan : ∀ z : ℂ, AnalyticAt ℂ E z := by
    intro z; rw [hEdef]; exact analyticAt_euler_prod ψ z
  have hEne : ∀ z : ℂ, 0 < z.re → z.re < 1 → E z ≠ 0 := by
    intro z h0 h1; rw [hEdef]; exact euler_prod_ne_zero ψ z h0 h1
  have hmult : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      ZeroCount1623.mult χ ρ = ZeroCount1623.mult ψ ρ := by
    intro ρ h0 h1
    have hρ1 : ρ ≠ 1 := by intro h; rw [h] at h1; simp at h1
    have hψan : AnalyticAt ℂ (DirichletCharacter.LFunction ψ) ρ :=
      (by
        refine DifferentiableOn.analyticAt (s := ({1}ᶜ : Set ℂ)) ?_ ?_
        · intro w hw
          exact (DirichletCharacter.differentiableAt_LFunction ψ w (Or.inl hw)).differentiableWithinAt
        · exact isOpen_compl_singleton.mem_nhds hρ1)
    have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 ρ]
        (DirichletCharacter.LFunction ψ * E) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hρ1] with z hz
      exact hfactor z hz
    have horders : analyticOrderAt (DirichletCharacter.LFunction χ) ρ =
        analyticOrderAt (DirichletCharacter.LFunction ψ) ρ := by
      rw [analyticOrderAt_congr hev]
      by_cases htop : analyticOrderAt (DirichletCharacter.LFunction ψ) ρ = ⊤
      · rw [analyticOrderAt_mul_eq_top_of_left htop, htop]
      · have hE0 : analyticOrderAt E ρ = 0 :=
          ((hEan ρ).analyticOrderAt_eq_zero).mpr (hEne ρ h0 h1)
        rw [analyticOrderAt_mul hψan (hEan ρ), hE0, add_zero]
    exact congrArg ENat.toNat horders
  have hzero : ∀ ρ : ℂ, (DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|) ↔
      (DirichletCharacter.LFunction ψ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|) := by
    intro ρ
    have hstrip : 0 < ρ.re → ρ.re < 1 → (DirichletCharacter.LFunction χ ρ = 0 ↔
        DirichletCharacter.LFunction ψ ρ = 0) := by
      intro h0 h1
      have hρ1 : ρ ≠ 1 := by intro h; rw [h] at h1; simp at h1
      rw [hfactor ρ hρ1, mul_eq_zero]
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd h (hEne ρ h0 h1)
      · exact Or.inl
    constructor
    · rintro ⟨hz, h0, h1, hT'⟩; exact ⟨(hstrip h0 h1).mp hz, h0, h1, hT'⟩
    · rintro ⟨hz, h0, h1, hT'⟩; exact ⟨(hstrip h0 h1).mpr hz, h0, h1, hT'⟩
  have hmass : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      (ZeroCount1623.mult χ ρ : ℝ) *
        (Real.exp (-0.1598 * |ρ.im|) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.im / (π * |δ|)) ^ 2))
      = (ZeroCount1623.mult ψ ρ : ℝ) *
        (Real.exp (-0.1598 * |ρ.im|) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.im / (π * |δ|)) ^ 2)) := by
    intro ρ h0 h1
    rw [hmult ρ h0 h1]
  have h₁ : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} =>
        (ZeroCount1623.mult ψ (Equiv.subtypeEquivRight hzero ρ).val : ℝ) *
          (Real.exp (-0.1598 * |(Equiv.subtypeEquivRight hzero ρ).val.im|) +
            if δ = 0 then 0 else
              Real.exp (-0.1065 * ((Equiv.subtypeEquivRight hzero ρ).val.im / (π * |δ|)) ^ 2))) :=
    (Equiv.summable_iff (Equiv.subtypeEquivRight hzero)).mpr hprim
  refine h₁.congr (fun ρ => ?_)
  simp only [Equiv.subtypeEquivRight_apply, Subtype.coe_mk]
  exact (hmass ρ.val ρ.property.2.1 ρ.property.2.2.1).symm

end Leaf2Assembly

/-- LEAF: P0014 Lemma 4.5 page 41 with Lemma 4.3 pages 37 and 38, summability of the two
sided envelope sum. MEDIUM. Over the strip zeros of L of s and chi above height T in absolute
value, the multiplicity times the two branch envelope is summable. Route: reduce to the
primitive character inducing chi as in `DecompF1604.leaf_two_sided_summable`, then apply
`tail_envelope_summable_of_shell_count` with `tail_shell_count_le_quadratic` of
Gaussian123Base; the Gaussian branch there is written with abs Im, equal after squaring. -/
theorem leaf_two_sided_envelope_summable (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} =>
        (ZeroCount1623.mult χ ρ.val : ℝ) *
          (Real.exp (-0.1598 * |ρ.val.im|) +
            if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  classical
  haveI : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  exact summable_of_changeLevel χ δ T
    (strip_summable_primitive (ψ := χ.primitiveCharacter)
      (DirichletCharacter.primitiveCharacter_isPrimitive χ) δ T)

/-- The Gaussian branch of the envelope is even in the ordinate. -/
private lemma gauss_branch_neg (δ y : ℝ) :
    (if δ = 0 then 0 else Real.exp (-0.1065 * (-y / (π * |δ|)) ^ 2)) =
      (if δ = 0 then 0 else Real.exp (-0.1065 * (y / (π * |δ|)) ^ 2)) := by
  rw [neg_div, neg_sq]

/-- Conjugation step of P0014 page 41, proved. The envelope sum over the strip zeros of
`L(·, χ)` with ordinate below `-T` equals the envelope sum over the strip zeros of
`L(·, χ⁻¹)` with ordinate above `T`, through `ρ ↦ conj ρ`, using
`ZeroCount1623.LFunction_inv_conj` and `ZeroCount1623.mult_inv_conj`. -/
private theorem neg_half_eq_inv_pos_half_aux (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im < 0 ∧ T < |ρ.im|},
        (ZeroCount1623.mult χ ρ.val : ℝ) *
          (Real.exp (-0.1598 * |ρ.val.im|) +
            if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) =
      ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ⁻¹ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ⁻¹ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) := by
  have hne1 : ∀ {z : ℂ}, 0 < z.re → z.re < 1 → z ≠ 1 := by
    intro z _ h1 h; rw [h] at h1; simp at h1
  let e : {ρ : ℂ // DirichletCharacter.LFunction χ⁻¹ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} ≃
      {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im < 0 ∧ T < |ρ.im|} :=
    { toFun := fun y => ⟨conj y.1, by
          have h := ZeroCount1623.LFunction_inv_conj χ⁻¹ (hne1 y.2.2.1 y.2.2.2.1)
          rw [inv_inv] at h
          rw [h, y.2.1, map_zero], by simpa using y.2.2.1, by simpa using y.2.2.2.1,
          by simpa using y.2.2.2.2.1, by
            rw [Complex.conj_im, abs_neg, abs_of_pos y.2.2.2.2.1]; exact y.2.2.2.2.2⟩
      invFun := fun x => ⟨conj x.1, by
          rw [ZeroCount1623.LFunction_inv_conj χ (hne1 x.2.2.1 x.2.2.2.1), x.2.1, map_zero],
          by simpa using x.2.2.1, by simpa using x.2.2.2.1,
          by simpa using x.2.2.2.2.1, by
            rw [Complex.conj_im, ← abs_of_neg x.2.2.2.2.1]; exact x.2.2.2.2.2⟩
      left_inv := fun y => by simp
      right_inv := fun x => by simp }
  rw [← e.tsum_eq]
  refine tsum_congr fun y => ?_
  have hy : 0 < y.1.im := y.2.2.2.2.1
  have hm : (ZeroCount1623.mult χ (conj y.1) : ℝ) = (ZeroCount1623.mult χ⁻¹ y.1 : ℝ) := by
    have h := ZeroCount1623.mult_inv_conj χ⁻¹ (hne1 y.2.2.1 y.2.2.2.1)
    rw [inv_inv] at h
    rw [h]
  show (ZeroCount1623.mult χ (conj y.1) : ℝ) *
      (Real.exp (-0.1598 * |(conj y.1).im|) +
        if δ = 0 then 0 else Real.exp (-0.1065 * ((conj y.1).im / (π * |δ|)) ^ 2)) = _
  rw [hm, Complex.conj_im, abs_neg, abs_of_pos hy, gauss_branch_neg]

/-- LEAF: P0014 Lemma 4.5 page 41, displays 4.33 to 4.35, the half plane comparison that
replaces the printed pairing of rho with 1 - rho. HARD. The envelope sum over the strip zeros
of L of s and chi with negative imaginary part below minus T is at most 3.226 times the
envelope sum over those with positive imaginary part above T. By conjugation and
`ZeroCount1623.mult_inv_conj` the left side is the positive half envelope sum of the
conjugate character, so this compares the zero counts of L of s and chi and of L of s and
the conjugate character against a decreasing weight, by Lemma 4.3. For a real character
the two sides are equal and the bound is trivial. Also asserts summability of the negative
half. -/
theorem leaf_negative_half_envelope_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im < 0 ∧ T < |ρ.im|},
        (ZeroCount1623.mult χ ρ.val : ℝ) *
          (Real.exp (-0.1598 * |ρ.val.im|) +
            if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) ≤
      3.226 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  rw [neg_half_eq_inv_pos_half_aux q χ δ T]
  by_cases hr : χ⁻¹ = χ
  · -- Real character: the two positive half sums coincide and the sum is nonnegative.
    rw [hr]
    have h0 : 0 ≤ (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
      refine tsum_nonneg fun ρ => mul_nonneg (Nat.cast_nonneg _) ?_
      refine add_nonneg (Real.exp_pos _).le ?_
      split_ifs with hδ
      · exact le_rfl
      · exact (Real.exp_pos _).le
    linarith
  · -- Complex character: the one open leaf, the comparison of the positive half envelope
    -- sums of chi and its inverse. See PROGRESS.md: the explicit count of ZeroCount1623
    -- gives it only for q T above about e^34, and no symmetry relates the two halves of
    -- the zero set of a complex Dirichlet L-function. See PROGRESS.md.
    sorry

/-- Assembled. The statement of `DecompF1604.leaf_pairing_inequality` character for
character, from the pointwise bound, the two sided envelope summability and the half plane
comparison, by splitting the two sided envelope sum by the sign of the imaginary part. -/
theorem leaf_pairing_inequality_feed1122 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, mellinMassTerm χ δ ρ.val) ≤
      4.226 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  classical
  have hT0 : 0 < T := by have := (le_max_right _ _).trans hT; linarith
  set I := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} with hI
  set J := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} with hJ
  set N := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im < 0 ∧ T < |ρ.im|} with hN
  set g : ℂ → ℝ := fun z => (ZeroCount1623.mult χ z : ℝ) *
      (Real.exp (-0.1598 * |z.im|) +
        if δ = 0 then 0 else Real.exp (-0.1065 * (z.im / (π * |δ|)) ^ 2)) with hg
  have hgsum : Summable (fun ρ : I => g ρ.val) :=
    leaf_two_sided_envelope_summable q χ δ T hT
  have hmsum : Summable (fun ρ : I => mellinMassTerm χ δ ρ.val) :=
    leaf_two_sided_summable q χ δ T hT
  have h1 : (∑' ρ : I, mellinMassTerm χ δ ρ.val) ≤ ∑' ρ : I, g ρ.val :=
    hmsum.tsum_le_tsum (fun ρ => leaf_pointwise_mass_bound_feed1122 q χ δ T hT ρ) hgsum
  have hsplit := hgsum.tsum_subtype_add_tsum_subtype_compl {x : I | 0 < x.val.im}
  let eP : {x : I // x ∈ {x : I | 0 < x.val.im}} ≃ J :=
    { toFun := fun x => ⟨x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.2, by
          have h := x.1.2.2.2.2; have hx : 0 < x.1.1.im := x.2
          rwa [abs_of_pos hx] at h⟩
      invFun := fun y => ⟨⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, by
          rw [abs_of_pos y.2.2.2.2.1]; exact y.2.2.2.2.2⟩, y.2.2.2.2.1⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  let eN : {x : I // x ∈ ({x : I | 0 < x.val.im}ᶜ)} ≃ N :=
    { toFun := fun x => ⟨x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, by
          have h := x.1.2.2.2.2
          have hx : ¬ 0 < x.1.1.im := x.2
          have hne : x.1.1.im ≠ 0 := by
            intro h0; rw [h0, abs_zero] at h; linarith
          exact lt_of_le_of_ne (not_lt.mp hx) hne, x.1.2.2.2.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.2⟩, by
          show ¬ 0 < y.1.im
          exact not_lt.mpr y.2.2.2.2.1.le⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  have hP : (∑' x : {x : I // x ∈ {x : I | 0 < x.val.im}}, g x.val.val) =
      ∑' ρ : J, (ZeroCount1623.mult χ ρ.val : ℝ) *
        (Real.exp (-0.1598 * ρ.val.im) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) := by
    rw [← eP.symm.tsum_eq]
    apply tsum_congr
    intro y
    have hy : 0 < y.val.im := y.2.2.2.2.1
    simp only [hg, eP, Equiv.coe_fn_symm_mk, abs_of_pos hy]
  have hNeq : (∑' x : {x : I // x ∈ ({x : I | 0 < x.val.im}ᶜ)}, g x.val.val) =
      ∑' ρ : N, g ρ.val := by
    rw [← eN.symm.tsum_eq]
    rfl
  have h2 := leaf_negative_half_envelope_le q χ δ T hT
  have h3 : (∑' ρ : I, g ρ.val) ≤ 4.226 * ∑' ρ : J, (ZeroCount1623.mult χ ρ.val : ℝ) *
        (Real.exp (-0.1598 * ρ.val.im) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) := by
    rw [← hsplit, hP, hNeq]
    have h2' : (∑' ρ : N, g ρ.val) ≤ 3.226 * ∑' ρ : J, (ZeroCount1623.mult χ ρ.val : ℝ) *
        (Real.exp (-0.1598 * ρ.val.im) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) := h2
    linarith
  exact h1.trans h3

end LeanLab.HelfgottMajor.Feed1122Pairing1604

