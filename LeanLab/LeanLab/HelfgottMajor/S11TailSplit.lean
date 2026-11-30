import LeanLab.HelfgottMajor.Gaussian123Base

/-!
S11 tail unit, split of `SplitGaussian123.tail_mass_of_corollary` in Gaussian123Base.lean.
P0014, Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, Lemma 4.5, page 41,
displays 4.33 to 4.35, with Theorem 3.1, pages 9 and 10, display 3.3, and Lemma 4.3, page 38.

The printed proof pairs a zero rho with 1 - rho in display 4.33. For complex chi that is a zero
of L of s and chi bar, so the pairing is not available, see the QUESTION in Gaussian123Base.
This split replaces the pairing by the one sided smallness of display 3.3: if sgn delta equals
sgn tau, or delta = 0, then the norm of F_delta at sigma + i tau with sigma in [0, 1] and
abs tau at least 2 is at most e^(pi/2) abs tau^(sigma/2) / 2 times
1 + 2 pi^(3/2) abs delta / sqrt abs tau, times e^(- pi abs tau / 4).
So the zeros on that SMALL side carry a negligible mass, and only the zeros of the other half
plane, the LARGE side, carry the main term of display 4.35.

Split:
* LEAF `display_3_3`: Theorem 3.1, display 3.3, at sigma in [0, 1], verbatim.
* LEAF `lemma_4_3_small_env`: Lemma 4.3 for the decreasing majorant `smallEnv` of display 3.3,
  over both half planes, against the one sided book count of ZeroCount1623, boundary term kept.
* PROVED `small_side_mass_le` from these two LEAFs.
* LEAF `large_side_mass_le`: the one sided main step of displays 4.33 to 4.35 for the large side,
  with the small side allowance subtracted from the budget.
* PROVED `tail_mass_of_corollary_S11`, the sealed statement verbatim, from the two leaves and the
  proved summability `SplitGaussian123.tail_mass_summable_of_corollary`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S11TailSplit
open Real LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123

/-- The index type of the sealed sum: zeros in the open strip above height T, both signs,
P0014 page 41, the left side of display 4.33. -/
abbrev TailIdx {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Type :=
  {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}

/-- The majorant of display 3.3, P0014 page 10, Theorem 3.1, at sigma in [0, 1], with
abs tau^(sigma/2) bounded by abs tau^(1/2) for abs tau at least 1:
e^(pi/2) sqrt t / 2 times (1 + 2 pi^(3/2) abs delta / sqrt t) times e^(- pi t / 4). -/
noncomputable def smallEnv (δ t : ℝ) : ℝ :=
  exp (π / 2) * sqrt t / 2 * (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt t) * exp (-(π / 4) * t)

/-- The small side allowance: display 3.3 summed by Lemma 4.3, page 38, with the boundary term
2 f(T) E(T) kept, E the book error ZeroCount1623.bookError of the one sided count, and a
factor 2 for the two half planes, both small when delta = 0. -/
noncomputable def smallBound (q : ℕ) (δ T : ℝ) : ℝ :=
  2 * ((∫ t in Set.Ioi T, smallEnv δ t * TailIntegral123.countDensity q t) +
    2 * smallEnv δ T * ZeroCount1623.bookError q T)

/-- The large side of the tail, P0014 Theorem 3.1: zeros whose ordinate has sign opposite to
delta, the case sgn(delta) not equal to sgn(tau) of display 3.1. Empty when delta = 0. -/
def largeSide {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    Set (TailIdx χ T) :=
  {ρ | δ ≠ 0 ∧ δ * ρ.val.im < 0}

/-- LEAF: P0014 Theorem 3.1, display 3.3, page 10, for sigma in [0, 1]. HARD.
If sgn(delta) = sgn(tau), or delta = 0, and abs tau >= 2, then
abs F_delta(s) <= C' e^(- pi abs tau / 4) with
C' <= e^(pi/2) abs tau^(sigma/2) / 2 times (1 + 2 pi^(3/2) abs delta / sqrt abs tau).
Here sgn delta = sgn tau with delta nonzero is written 0 < delta tau. At real part 0 the Lean
Mellin integral is not integrable and takes the value 0, which only weakens the claim.
Proof in the paper: section 3, the saddle point analysis, case sgn delta = sgn tau, where
there is no saddle on the positive axis and the contour is rotated. -/
theorem display_3_3 (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1) (hτ : 2 ≤ |s.im|)
    (hsgn : δ = 0 ∨ 0 < δ * s.im) :
    ‖gaussianMellin δ s‖ ≤
      exp (π / 2) * |s.im| ^ (s.re / 2) / 2 *
        (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt |s.im|) * exp (-(π / 4) * |s.im|) := by
  sorry

/-- LEAF: P0014 Lemma 4.3, page 38, displays 4.26 to 4.28, applied to the decreasing function
f = `smallEnv delta` of display 3.3, with the boundary term 2 f(T) E(T) KEPT, in place of the
printed step after 4.28 that drops it. MEDIUM.
Route: partial summation on each half plane against ZeroCount1623.bookCount, zeros of chi below
-T going to zeros of chi inverse above T by ZeroCount1623.mult_inv_conj; N(t) is within bookError
of bookMain by ZeroCount1623.book_zero_count; bookMain' + bookError' is at most countDensity;
f(X) N(X) tends to 0, and smallEnv is decreasing on t at least 1. -/
theorem lemma_4_3_small_env (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Summable (fun ρ : TailIdx χ T =>
      (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im|) ∧
    (∑' ρ : TailIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im|) ≤
      smallBound q δ T := by
  sorry

/-- PROVED. The majorant of display 3.3 is nonnegative for t >= 0. -/
theorem smallEnv_nonneg (δ : ℝ) {t : ℝ} (_ht : 0 ≤ t) : 0 ≤ smallEnv δ t := by
  unfold smallEnv
  have h1 : 0 ≤ 1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt t := by positivity
  have h2 : 0 ≤ exp (π / 2) * sqrt t / 2 := by positivity
  exact mul_nonneg (mul_nonneg h2 h1) (exp_pos _).le

/-- PROVED from the LEAF `display_3_3`: on the small side, the multiplicity weighted Mellin norm
of a zero above height T is at most its multiplicity times `smallEnv` at its height,
using abs tau^(sigma/2) <= abs tau^(1/2) for abs tau >= 1 and sigma <= 1. -/
theorem small_side_pointwise {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) (ρ : TailIdx χ T)
    (hρ : ρ ∈ (largeSide χ δ T)ᶜ) :
    mellinMassTerm χ δ ρ.val ≤ (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im| := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have him : T < |ρ.val.im| := ρ.property.2.2.2
  have h2 : (2 : ℝ) ≤ |ρ.val.im| := by linarith
  have hsgn : δ = 0 ∨ 0 < δ * ρ.val.im := by
    simp only [largeSide, Set.mem_compl_iff, Set.mem_setOf_eq, not_and, not_lt] at hρ
    by_cases hδ : δ = 0
    · exact Or.inl hδ
    · right
      have hle := hρ hδ
      have hne : ρ.val.im ≠ 0 := by
        intro h; rw [h, abs_zero] at him; linarith
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exact absurd h.symm (mul_ne_zero hδ hne)
  have hF := display_3_3 δ ρ.val ρ.property.2.1.le ρ.property.2.2.1.le h2 hsgn
  have hpow : |ρ.val.im| ^ (ρ.val.re / 2) ≤ sqrt |ρ.val.im| := by
    rw [sqrt_eq_rpow]
    apply rpow_le_rpow_of_exponent_le (by linarith)
    linarith [ρ.property.2.2.1]
  have hF' : ‖gaussianMellin δ ρ.val‖ ≤ smallEnv δ |ρ.val.im| := by
    refine hF.trans ?_
    unfold smallEnv
    have h1 : 0 ≤ 1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt |ρ.val.im| := by positivity
    have he := (exp_pos (-(π / 4) * |ρ.val.im|)).le
    have hc : 0 ≤ exp (π / 2) / 2 := by positivity
    have := mul_le_mul_of_nonneg_left hpow hc
    calc exp (π / 2) * |ρ.val.im| ^ (ρ.val.re / 2) / 2 *
          (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt |ρ.val.im|) * exp (-(π / 4) * |ρ.val.im|)
        = (exp (π / 2) / 2 * |ρ.val.im| ^ (ρ.val.re / 2)) *
          (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt |ρ.val.im|) * exp (-(π / 4) * |ρ.val.im|) := by
          ring
      _ ≤ (exp (π / 2) / 2 * sqrt |ρ.val.im|) *
          (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt |ρ.val.im|) * exp (-(π / 4) * |ρ.val.im|) := by
          gcongr
      _ = _ := by ring
  unfold mellinMassTerm
  exact mul_le_mul_of_nonneg_left hF' (Nat.cast_nonneg _)

/-- PROVED from the LEAFs `display_3_3` and `lemma_4_3_small_env`: the statement of
the small side of the tail, the zeros off `largeSide`. Numerics: smallBound is below 3e-26 of the sealed budget at q = 1, 5, 100, T = 100, delta = 0, and below 1e-6 of it in every tested case, see route-tail.md. -/
theorem small_side_mass_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : TailIdx χ T,
      Set.indicator (largeSide χ δ T)ᶜ (fun ρ => mellinMassTerm χ δ ρ.val) ρ) ≤
      smallBound q δ T := by
  obtain ⟨hs, hb⟩ := lemma_4_3_small_env q χ hχ δ T hT
  have hle : ∀ ρ : TailIdx χ T,
      Set.indicator (largeSide χ δ T)ᶜ (fun ρ => mellinMassTerm χ δ ρ.val) ρ ≤
        (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im| := by
    intro ρ
    by_cases hρ : ρ ∈ (largeSide χ δ T)ᶜ
    · rw [Set.indicator_of_mem hρ]
      exact small_side_pointwise χ δ T hT ρ hρ
    · rw [Set.indicator_of_notMem hρ]
      exact mul_nonneg (Nat.cast_nonneg _) (smallEnv_nonneg δ (abs_nonneg _))
  have hnn : ∀ ρ : TailIdx χ T,
      0 ≤ Set.indicator (largeSide χ δ T)ᶜ (fun ρ => mellinMassTerm χ δ ρ.val) ρ := by
    intro ρ
    apply Set.indicator_nonneg
    intro ρ _
    unfold mellinMassTerm
    positivity
  have hsi := Summable.of_nonneg_of_le hnn hle hs
  exact (hsi.tsum_le_tsum hle hs).trans hb

/-- LEAF: P0014 Lemma 4.5, page 41, displays 4.33 to 4.35, one sided, for the large half plane
sgn Im rho opposite to sgn delta, with the small side allowance of display 3.3 subtracted. HARD.
Each zero costs at most 4.226 times the envelope by hcor, Corollary 3.2 display 3.4, and the
zeros are counted by Lemma 4.3 on one half plane only. Believed TRUE: at most 0.54 of the budget
with true Mellin norms and an adversarial count. QUESTION: display 3.1 with the one sided count
overshoots the budget by up to 1.67; see notes/fable-20261129/HelfgottMajor-S11-tail-split.md. -/
theorem large_side_mass_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2)
    (hcor : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → max 100 (4 * π ^ 2 * |δ|) ≤ |s.im| →
      ‖gaussianMellin δ s‖ + ‖gaussianMellin δ (1 - s)‖ ≤ 4.226 * corEnvelope δ s.im) :
    (∑' ρ : TailIdx χ T,
      Set.indicator (largeSide χ δ T) (fun ρ => mellinMassTerm χ δ ρ.val) ρ) ≤
      4.226 * (TailIntegral123.expTailIntegral q T +
        TailIntegral123.gaussianTailIntegral q δ T) - smallBound q δ T := by
  sorry

/-- PROVED from the two LEAFs and the proved summability
`SplitGaussian123.tail_mass_summable_of_corollary`, which is CONDITIONAL ON
ZeroCount1623.book_zero_count. The sealed statement of `tail_mass_of_corollary`, verbatim:
the tail sum splits into its large side and its small side. -/
theorem tail_mass_of_corollary_S11 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2)
    (hcor : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → max 100 (4 * π ^ 2 * |δ|) ≤ |s.im| →
      ‖gaussianMellin δ s‖ + ‖gaussianMellin δ (1 - s)‖ ≤ 4.226 * corEnvelope δ s.im) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} => mellinMassTerm χ δ ρ.val) ∧
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, mellinMassTerm χ δ ρ.val) ≤
      4.226 * (TailIntegral123.expTailIntegral q T +
        TailIntegral123.gaussianTailIntegral q δ T) := by
  have hs := tail_mass_summable_of_corollary χ hχ δ T hT hcor
  refine ⟨hs, ?_⟩
  have h1 := large_side_mass_le q χ hχ δ T hT hzeros hcor
  have h2 := small_side_mass_le q χ hχ δ T hT
  have hsplit : (∑' ρ : TailIdx χ T, mellinMassTerm χ δ ρ.val) =
      (∑' ρ : TailIdx χ T,
        Set.indicator (largeSide χ δ T) (fun ρ => mellinMassTerm χ δ ρ.val) ρ) +
      (∑' ρ : TailIdx χ T,
        Set.indicator (largeSide χ δ T)ᶜ (fun ρ => mellinMassTerm χ δ ρ.val) ρ) := by
    rw [← (hs.indicator _).tsum_add (hs.indicator _)]
    apply tsum_congr
    intro ρ
    exact (Set.indicator_self_add_compl_apply (largeSide χ δ T)
      (fun ρ : TailIdx χ T => mellinMassTerm χ δ ρ.val) ρ).symm
  change (∑' ρ : TailIdx χ T, mellinMassTerm χ δ ρ.val) ≤ _
  rw [hsplit]
  linarith

/-- Match check: the assembly has exactly the type of the sealed statement. -/
example : type_of% @SplitGaussian123.tail_mass_of_corollary =
    type_of% @tail_mass_of_corollary_S11 := rfl

end LeanLab.HelfgottMajor.S11TailSplit

#print axioms LeanLab.HelfgottMajor.S11TailSplit.tail_mass_of_corollary_S11
#print axioms LeanLab.HelfgottMajor.S11TailSplit.small_side_mass_le
#print axioms LeanLab.HelfgottMajor.S11TailSplit.small_side_pointwise
#print axioms LeanLab.HelfgottMajor.S11TailSplit.smallEnv_nonneg
