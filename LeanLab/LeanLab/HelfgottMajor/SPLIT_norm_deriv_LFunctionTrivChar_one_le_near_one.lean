import LeanLab.HelfgottMajor.Feed1122ZetaEM4
import Mathlib

/-!
# Split of `norm_deriv_LFunctionTrivChar₁_one_le_near_one` (`HelfgottMajor/SPLIT_border_principal_logDeriv_le_near_one`)

The target bounds `‖g'(u)‖` by `5` for `g(s) = (s - 1) ζ(s)`, Mathlib's `LFunctionTrivChar₁ 1`,
on the two short pieces `1 ≤ Re u ≤ 6/5`, `Im u = ± 3/2`.

The cut is Cauchy's estimate for the derivative, Titchmarsh, The Theory of Functions, section
2.5, in Mathlib `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`: `g` is entire, Mathlib
`DirichletCharacter.differentiable_LFunctionTrivChar₁`, so on the circle of radius `1/2` about
`u` a bound `‖g‖ ≤ 5/2` gives `‖g'(u)‖ ≤ (5/2) / (1/2) = 5`.  Those circles lie in the two boxes
`1/2 ≤ Re w ≤ 17/10`, `1 ≤ |Im w| ≤ 2`, proved below, and the one leaf is the size of `g` there:

* `norm_LFunctionTrivChar₁_one_le_box`: `‖(w - 1) ζ(w)‖ ≤ 5/2` on the two boxes; mpmath on a
  61 by 51 grid per box gives a maximum of `1.8286`.

The twin `norm_deriv_LFunctionTrivChar₁_one_le_near_one_of_leaves` proves the target statement
verbatim from the leaf.

AI wrote this Lean code.  Binary Goldbach is OPEN.
-/

namespace LeanLab.HelfgottMajor.SplitPrincipalNearOne
open Complex MeasureTheory Set Feed1122ZetaEM4

private noncomputable def quad (s : ℂ) := (s+2)*(s+3)/12
private noncomputable def rem (s : ℂ) := DirichletCharacter.LFunctionTrivChar₁ 1 s - quad s

private theorem remainder_le {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    ‖rem s‖ ≤ ‖s-1‖*‖s‖*‖s+1‖*‖s+2‖/720 * (1 + ‖s+3‖/(s.re+3)) := by
  have h0 := riemannZeta_eq_EM4 hs h1
  let J := ∫ x in Ioi (1 : ℝ), ((((Int.fract x)^4-2*(Int.fract x)^3+(Int.fract x)^2-1/30)/12:ℝ):ℂ) *
    (x:ℂ)^(-s-4)
  have hJ : ‖J‖ ≤ 1/360/(s.re+3) := by
    have h := norm_weight_int_le (a := -s-4) (by fun_prop) abs_B4_le (by simp; linarith)
    convert h using 2
    simp
    ring
  have hident : rem s = -((s-1)*s*(s+1)*(s+2)/720) -
      ((s-1)*s*(s+1)*(s+2)*(s+3)/2)*J := by
    unfold rem quad DirichletCharacter.LFunctionTrivChar₁
    rw [Function.update_of_ne h1]
    change (s-1)*DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s - _ = _
    rw [DirichletCharacter.LFunction_modOne_eq, h0]
    dsimp [J]
    field_simp [sub_ne_zero.mpr h1]
    ring
  rw [hident]
  apply (norm_sub_le _ _).trans
  simp only [norm_neg, norm_mul, norm_div, Complex.norm_ofNat]
  calc _ ≤ ‖s-1‖*‖s‖*‖s+1‖*‖s+2‖/720 +
      ‖s-1‖*‖s‖*‖s+1‖*‖s+2‖*‖s+3‖/2*(1/360/(s.re+3)) := by gcongr
    _ = _ := by ring

private theorem center_norms (u : ℂ) (h1 : 1 ≤ u.re) (h2 : u.re ≤ 6/5)
    (hy : u.im = 3/2 ∨ u.im = -(3/2)) : ‖u‖ ≤ 2 ∧ ‖u-1‖ ≤ 2 ∧ u ≠ 1 := by
  have him : u.im^2 = 9/4 := by rcases hy with h|h <;> rw [h] <;> norm_num
  have hr : u.re^2 ≤ (6/5:ℝ)^2 := by gcongr
  have hs : (u.re-1)^2 ≤ (1/5:ℝ)^2 := by gcongr <;> linarith
  have hn (w : ℂ) : ‖w‖^2 = w.re^2+w.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  refine ⟨by nlinarith [hn u], ?_, ?_⟩
  · have hh := hn (u-1)
    simp only [sub_re, one_re, sub_im, one_im, sub_zero] at hh
    nlinarith
  · intro h
    rcases hy with hy|hy <;> norm_num [h] at hy

/-- LEAF: the lower bound `‖(u - 1) ζ(u)‖ ≥ 1/2` on the two short pieces `1 ≤ Re u ≤ 6/5`,
`Im u = ± 3/2`, the denominator step of the target `border_principal_logDeriv_le_near_one`;
MEDIUM: provable from the Euler Maclaurin formula
`ζ(s) = ∑_{n < N} n^{-s} + N^{1-s}/(s - 1) + N^{-s}/2 - s ∫_N^∞ ({x} - 1/2) x^{-s-1} dx`,
Titchmarsh, The Theory of the Riemann Zeta Function, display 2.1.5 to 2.1.6 and section 4.2, with
a small `N` and interval arithmetic on the two segments.  mpmath gives the minimum `1.2149`. -/
theorem norm_LFunctionTrivChar₁_one_ge_near_one (u : ℂ) (h1 : 1 ≤ u.re) (h2 : u.re ≤ 6 / 5)
    (him : u.im = 3 / 2 ∨ u.im = -(3 / 2)) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunctionTrivChar₁ 1 u‖ := by
  obtain ⟨hu,hm,hn⟩ := center_norms u h1 h2 him
  have ha (n : ℕ) : ‖u+n‖ ≤ 2+n := (norm_add_le _ _).trans (by simp; linarith)
  have ha' (n : ℕ) : 1+n ≤ ‖u+n‖ := by
    apply le_trans _ (le_abs_self _ |>.trans (Complex.abs_re_le_norm (u+n)))
    simp; linarith
  have hq : 1 ≤ ‖quad u‖ := by
    rw [quad, norm_div, norm_mul, Complex.norm_ofNat]
    have ha2 := ha' 2
    have ha3 := ha' 3
    norm_num at ha2 ha3
    nlinarith [mul_le_mul ha2 ha3 (by norm_num) (norm_nonneg _)]
  have he : ‖rem u‖ ≤ 1/2 := by
    have a := ha 1
    have b := ha 2
    have c := ha 3
    norm_num at a b c
    calc ‖rem u‖ ≤ _ := remainder_le (by linarith) hn
      _ ≤ (2*2*3*4/720:ℝ)*(1+5/(1+3)) := by gcongr
      _ ≤ _ := by norm_num
  have ht := norm_sub_norm_le (quad u) (DirichletCharacter.LFunctionTrivChar₁ 1 u)
  rw [norm_sub_rev] at ht
  change _ ≤ ‖rem u‖ at ht
  linarith

end LeanLab.HelfgottMajor.SplitPrincipalNearOne

namespace LeanLab.HelfgottMajor.SplitPrincipalDerivCauchy

open Real Complex Metric SplitPrincipalNearOne

/-- LEAF: the size of `g(s) = (s - 1) ζ(s)` on the boxes `1/2 ≤ Re w ≤ 17/10`, `1 ≤ |Im w| ≤ 2`,
the input of Cauchy's estimate for the numerator step of `border_principal_logDeriv_le_near_one`;
MEDIUM: from the Euler Maclaurin formula
`ζ(s) = ∑_{n < N} n^{-s} + N^{1-s}/(s - 1) - s ∫_N^∞ {x} x^{-s-1} dx`, Titchmarsh, The Theory of
the Riemann Zeta Function, display 2.1.5 and section 4.2, with a small `N`, each term bounded
in norm by elementary estimates.  mpmath gives the maximum `1.8286`. -/
theorem norm_LFunctionTrivChar₁_one_le_box (w : ℂ) (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 17 / 10)
    (h3 : 1 ≤ |w.im|) (h4 : |w.im| ≤ 2) :
    ‖DirichletCharacter.LFunctionTrivChar₁ 1 w‖ ≤ 5 / 2 := by
  have hi : w.im^2 ≤ 4 := by nlinarith [sq_le_sq₀ (abs_nonneg w.im) (by norm_num : (0 : ℝ)≤2) |>.mpr h4, sq_abs w.im]
  have hw (z:ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn (a b : ℝ) (h0 : 0 ≤ w.re+a) (h : (17/10+a)^2+4 ≤ b^2) (hb : 0 ≤ b) :
      ‖w+a‖ ≤ b := by
    have ha : w.re+a ≤ 17/10+a := by linarith
    have hx := sq_le_sq₀ h0 (by linarith : 0 ≤ 17/10+a) |>.mpr ha
    have hy := hw (w+a)
    simp at hy
    nlinarith
  have h0 : ‖w‖ ≤ 27/10 := by simpa using hn 0 (27/10) (by linarith) (by norm_num) (by norm_num)
  have ha : ‖w+1‖ ≤ 34/10 := by simpa using hn 1 (34/10) (by linarith) (by norm_num) (by norm_num)
  have hb : ‖w+2‖ ≤ 43/10 := by simpa using hn 2 (43/10) (by linarith) (by norm_num) (by norm_num)
  have hc : ‖w+3‖ ≤ 52/10 := by simpa using hn 3 (52/10) (by linarith) (by norm_num) (by norm_num)
  have hm : ‖w-1‖ ≤ 22/10 := by
    have hs : (w.re-1)^2 ≤ (7/10 : ℝ)^2 := by
      have hb := mul_nonneg (by linarith : 0 ≤ w.re-1+7/10) (by linarith : 0 ≤ 7/10-(w.re-1))
      nlinarith
    have hx := hw (w-1)
    simp only [sub_re, one_re, sub_im, one_im, sub_zero] at hx
    nlinarith
  have hn1 : w ≠ 1 := by intro h; norm_num [h] at h3
  have hrem : ‖rem w‖ ≤ 1/2 := by
    calc ‖rem w‖ ≤ _ := remainder_le (by linarith) hn1
      _ ≤ (22/10*(27/10)*(34/10)*(43/10)/720 : ℝ)*(1+(52/10)/(1/2+3)) := by gcongr
      _ ≤ _ := by norm_num
  have hquad : ‖quad w‖ ≤ 2 := by
    rw [quad, norm_div, norm_mul, Complex.norm_ofNat]
    nlinarith [mul_le_mul hb hc (norm_nonneg _) (by norm_num)]
  have ht := norm_le_norm_sub_add (DirichletCharacter.LFunctionTrivChar₁ 1 w) (quad w)
  change _ ≤ ‖rem w‖ + _ at ht
  linarith

/-- Points of the circle of radius `1/2` about a point of the two short pieces lie in the two
boxes of the leaf.  Proved. -/
theorem sphere_subset_box {u w : ℂ} (h1 : 1 ≤ u.re) (h2 : u.re ≤ 6 / 5)
    (him : u.im = 3 / 2 ∨ u.im = -(3 / 2)) (hw : w ∈ sphere u (1 / 2)) :
    1 / 2 ≤ w.re ∧ w.re ≤ 17 / 10 ∧ 1 ≤ |w.im| ∧ |w.im| ≤ 2 := by
  rw [mem_sphere, dist_eq_norm] at hw
  have hre := Complex.abs_re_le_norm (w - u)
  have him' := Complex.abs_im_le_norm (w - u)
  rw [hw, Complex.sub_re] at hre
  rw [hw, Complex.sub_im] at him'
  rw [abs_le] at hre him'
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rcases him with h | h
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_le]
    rcases him with h | h <;> constructor <;> linarith

/-- The target `SplitPrincipalNearOne.norm_deriv_LFunctionTrivChar₁_one_le_near_one`, verbatim,
from the leaf by Cauchy's estimate on the circle of radius `1/2`. -/
theorem norm_deriv_LFunctionTrivChar₁_one_le_near_one_of_leaves (u : ℂ) (h1 : 1 ≤ u.re)
    (h2 : u.re ≤ 6 / 5) (him : u.im = 3 / 2 ∨ u.im = -(3 / 2)) :
    ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) u‖ ≤ 5 := by
  have hd : DiffContOnCl ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) (ball u (1 / 2)) :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).diffContOnCl
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 2)
    hd (C := 5 / 2) (fun w hw => by
      obtain ⟨a, b, c, d⟩ := sphere_subset_box h1 h2 him hw
      exact norm_LFunctionTrivChar₁_one_le_box w a b c d)
  calc _ ≤ (5 / 2 : ℝ) / (1 / 2) := h
    _ = 5 := by norm_num

end LeanLab.HelfgottMajor.SplitPrincipalDerivCauchy

namespace LeanLab.HelfgottMajor.SplitPrincipalNearOne
open Complex Metric
private theorem rem_small {w : ℂ} (hw : ‖w-1‖ ≤ 7/10) (hne : w ≠ 1) :
    ‖rem w‖ ≤ 1/20 := by
  have hre := (abs_le.mp (abs_re_le_norm (w-1))).1
  simp only [sub_re,one_re] at hre
  have h1 : 3/10 ≤ w.re := by linarith
  have hn : ‖w‖ ≤ 17/10 := by
    have h := norm_le_norm_sub_add w 1
    simp only [norm_one] at h
    linarith
  have ha (k : ℕ) : ‖w+k‖ ≤ 17/10 + k := by
    calc ‖w+k‖ ≤ ‖w‖ + ‖(k:ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by simp; linarith
  have a := ha 1
  have b := ha 2
  have c := ha 3
  norm_num at a b c
  calc ‖rem w‖ ≤ _ := remainder_le (by linarith) hne
    _ ≤ (7/10*(17/10)*(27/10)*(37/10)/720 : ℝ)*(1+(47/10)/(3/10+3)) := by
      gcongr <;> linarith
    _ ≤ _ := by norm_num

/-- On the real segment from one to six fifths, excluding one, the logarithmic derivative
of the pole removed zeta function has norm at most one. Titchmarsh section 2.1. -/
theorem regular_logDeriv_real {x : ℝ} (h1 : 1 < x) (h2 : x ≤ 6/5) :
    ‖logDeriv (DirichletCharacter.LFunctionTrivChar₁ 1) (x : ℂ)‖ ≤ 1 := by
  have hx : ‖(x:ℂ)-1‖ = x-1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hx1 : (x:ℂ) ≠ 1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hdiff : Differentiable ℂ rem := by
    unfold rem quad
    exact (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).sub (by fun_prop)
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1/2)
    (hdiff.diffContOnCl (s := ball (x:ℂ) (1/2))) (C := 1/20) (fun w hw => by
      rw [mem_sphere, dist_eq_norm] at hw
      apply rem_small
      · have ht : ‖w-1‖ ≤ ‖w-(x:ℂ)‖ + ‖(x:ℂ)-1‖ := by simpa [dist_eq_norm] using dist_triangle w (x:ℂ) 1
        linarith
      · intro he
        rw [he, norm_sub_rev, hx] at hw
        linarith)
  have hquad : HasDerivAt quad ((2*(x:ℂ)+5)/12) (x:ℂ) := by
    unfold quad
    convert (((hasDerivAt_id (x:ℂ)).add_const 2).mul ((hasDerivAt_id (x:ℂ)).add_const 3)).div_const 12 using 1 <;> simp <;> ring
  have hq : ‖deriv quad (x:ℂ)‖ ≤ 2/3 := by
    rw [hquad.deriv, show (2*(x:ℂ)+5)/12 = (((2*x+5)/12:ℝ):ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hd := (hdiff.differentiableAt (x := (x:ℂ))).hasDerivAt.add hquad
  have heq : rem + quad = DirichletCharacter.LFunctionTrivChar₁ 1 := by funext z; simp [Pi.add_apply, rem]
  rw [heq, ← hquad.deriv] at hd
  have hg : ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) (x:ℂ)‖ ≤ 4/5 := by
    rw [hd.deriv]
    have ht := norm_add_le (deriv rem (x:ℂ)) (deriv quad (x:ℂ))
    linarith
  have he := rem_small (w := (x:ℂ)) (by rw [hx]; linarith) hx1
  have hq0 : 1 ≤ ‖quad (x:ℂ)‖ := by
    rw [quad, show ((x:ℂ)+2)*((x:ℂ)+3)/12 = ((((x+2)*(x+3)/12):ℝ):ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (x-1)]
  have ht := norm_sub_norm_le (quad (x:ℂ)) (DirichletCharacter.LFunctionTrivChar₁ 1 x)
  rw [norm_sub_rev] at ht
  change _ ≤ ‖rem (x:ℂ)‖ at ht
  rw [logDeriv_apply, norm_div, div_le_iff₀ (by linarith)]
  linarith
end LeanLab.HelfgottMajor.SplitPrincipalNearOne
