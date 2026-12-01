import LeanLab.HelfgottMajor.S16LargeSide

/-!
S16 large side unit, second pass, built on S16LargeSide, branch large-side-p5. Split of the two
MEDIUM LEAFs `S16LargeSide.lemma_16_9_large_side` and `S16LargeSide.lemma_16_9_large_side_zeta`,
book Part IV draft of 2020-04-01, Lemma 16.9, page 431, on the large half plane, for the
function phi = `S16LargeSide.bookEnv` of display 16.34, boundary term kept.

* PROVED `large_hasSum_of_neg`, `large_hasSum_of_pos`: for delta below 0 the large side of the
  tail is the upper half plane, for delta above 0 the lower one, and the lower half plane sum
  for chi is the upper half plane sum for chi inverse, `S11TailLemma43.lower_to_upper`.
* LEAF `lemma_16_9_one_sided`, MEDIUM: Lemma 16.9 on ONE half plane for ANY nonnegative
  antitone f, with the boundary term 2 f(T) g(T) kept, against the book count.
* LEAF `lemma_16_9_one_sided_zeta`, MEDIUM: the same for q = 1 with the count of Trudgian 2012.
* LEAF `bookEnv_antitone`, MEDIUM: phi decreases, the last claim of book Lemma 16.14.
* LEAF `bookEnv_integrable`, MEDIUM: phi times the zero density is integrable on the tail.
* PROVED `bookEnv_nonneg`.
* PROVED `lemma_16_9_large_side_S16` and `lemma_16_9_large_side_zeta_S16`, the exact statements
  of the two LEAFs, rfl checks.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16LargeCount
open Real MeasureTheory LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123 LeanLab.HelfgottMajor.S11TailSplit
open LeanLab.HelfgottMajor.S11TailLemma43 LeanLab.HelfgottMajor.S16LargeSide

/-- LEAF: book Part IV, Lemma 16.9, page 431, display 16.20 with its decreasing clause, on one
half plane, for any nonnegative antitone f on [T, oo), T >= 100, boundary term 2 f(T) g(T) KEPT.
MEDIUM.
Route: for a finite set of zeros above T, sorted by height, Abel summation against
N = ZeroCount1623.bookCount gives at most the sum of (f(g_k) - f(g_(k+1))) U(g_k), with
U(t) = M(t) - M(T) + E(t) + E(T) from ZeroCount1623.book_zero_count at t and at T; summing back
by parts and using f antitone gives 2 f(T) E(T) plus the integral of f U', and
U' = log(q t / 2 pi) / 2 pi + 0.15 / t is positive for t >= 100 and at most countDensity. -/
theorem lemma_16_9_one_sided {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T : ℝ} (hT : 100 ≤ T) (f : ℝ → ℝ)
    (hanti : AntitoneOn f (Set.Ici T)) (hnn : ∀ t, T ≤ t → 0 ≤ f t)
    (hint : IntegrableOn (fun t => f t * TailIntegral123.countDensity q t) (Set.Ioi T)) :
    Summable (fun ρ : UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ∧
    (∑' ρ : UpIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ≤
      (∫ t in Set.Ioi T, f t * TailIntegral123.countDensity q t) +
        2 * f T * ZeroCount1623.bookError q T := by
  sorry

/-- LEAF: book Part IV, Lemma 16.9, page 431, on one half plane for q = 1, zeta, any
nonnegative antitone f on [T, oo), T >= 100, boundary term kept, with the count of book Part I
display 3.62 and the first line of 3.63, Trudgian 2012 Theorem 1, the LEAF
`BookZeroSplit1122.zeta_362_363_first`: N(t) = M(t) + 7/8 up to
e(t) = 0.17 log t + 1.998 + 5/(48 pi t) + 0.068/t^3. MEDIUM. Route as for
`lemma_16_9_one_sided`; e(T) is at most 0.17 log T + 2 for T >= 100 and e' is at most 0.17/t,
below the 1/(4t) of countDensity. -/
theorem lemma_16_9_one_sided_zeta (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 100 ≤ T)
    (f : ℝ → ℝ) (hanti : AntitoneOn f (Set.Ici T)) (hnn : ∀ t, T ≤ t → 0 ≤ f t)
    (hint : IntegrableOn (fun t => f t * TailIntegral123.countDensity ((1 : ℕ) : ℝ) t)
      (Set.Ioi T)) :
    Summable (fun ρ : UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ∧
    (∑' ρ : UpIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ≤
      (∫ t in Set.Ioi T, f t * TailIntegral123.countDensity ((1 : ℕ) : ℝ) t) +
        2 * f T * (0.17 * log T + 2) := by
  sorry

/-- LEAF: book Part IV, Lemma 16.14, page 437, last claim, proof on pages 438 and 439: the
function phi of display 16.34 is decreasing for t >= T when T >= max(4 pi abs delta, 40). MEDIUM.
Route in the book: for t >= (2 pi delta)^2 the min is 1 and E is increasing; below that,
(log(sqrt t e^(- E(r) t)))' = 1/(2t) - g'(t) with g'(t) t >= 0.11198 t^2 / (pi delta)^2 > 1/2,
`BookL1614.decreasing_step`; 1 + 5.6/t decreases. Numerics: the slope of log phi is negative on
201 values of delta from 10^(-4) to 10^6 and 400 heights each. -/
theorem bookEnv_antitone (δ T : ℝ) (hδ : δ ≠ 0) (hT : max (4 * π * |δ|) 40 ≤ T) :
    AntitoneOn (bookEnv δ) (Set.Ici T) := by
  sorry

/-- LEAF: book Part IV, Lemma 16.14, page 437, displays 16.35 and 16.36 at c = 0, finiteness
only: phi of display 16.34 times the zero density log(q t / 2 pi) / 2 pi + 1/(4t) is integrable
on (T, oo), T >= max(4 pi abs delta, 40). MEDIUM. Route: phi is measurable, and by
`bookEnv_antitone` and E(r) t >= E(r(T)) t for t >= T it is at most a constant times
e^(- c t) with c = E(T / (pi delta)^2) > 0, while the density is at most q t. -/
theorem bookEnv_integrable (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π * |δ|) 40 ≤ T) :
    IntegrableOn (fun t => bookEnv δ t * TailIntegral123.countDensity q t) (Set.Ioi T) := by
  sorry

/-- PROVED. The function phi of display 16.34 is nonnegative for t above 0. -/
theorem bookEnv_nonneg (δ : ℝ) {t : ℝ} (ht : 0 < t) : 0 ≤ bookEnv δ t := by
  unfold bookEnv
  have h1 : 0 ≤ 1 + 5.6 / t := by positivity
  have h2 : 0 ≤ min 1 (sqrt t / (2 * π * |δ|)) := le_min zero_le_one (by positivity)
  have h3 : 0 ≤ sqrt (2 * π) := sqrt_nonneg _
  exact mul_nonneg (mul_nonneg h1 (mul_nonneg h3 h2)) (exp_pos _).le

/-- PROVED. For delta below 0 the large side of the tail is its upper half plane: a sum over
the zeros of chi above T is the indicator sum over the large side. P0014 page 41. -/
theorem large_hasSum_of_neg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {δ T : ℝ}
    (hδ : δ < 0) (hT0 : 0 ≤ T) (f : ℝ → ℝ) (a : ℝ)
    (h : HasSum (fun ρ : UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) a) :
    HasSum (fun ρ : TailIdx χ T => Set.indicator (largeSide χ δ T)
      (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * f |ρ.val.im|) ρ) a := by
  rw [← hasSum_subtype_iff_indicator]
  let e : ↥(largeSide χ δ T) ≃ UpIdx χ T :=
    { toFun := fun x => ⟨x.val.val, x.val.property.1, x.val.property.2.1, x.val.property.2.2.1, by
        have h1 : δ * x.val.val.im < 0 := x.property.2
        have h2 : T < |x.val.val.im| := x.val.property.2.2.2
        have h3 : 0 < x.val.val.im := by
          by_contra hc
          push_neg at hc
          have := mul_nonneg_of_nonpos_of_nonpos hδ.le hc
          linarith
        rwa [abs_of_pos h3] at h2⟩
      invFun := fun y => ⟨⟨y.val, y.property.1, y.property.2.1, y.property.2.2.1,
        lt_abs.mpr (Or.inl y.property.2.2.2)⟩, show δ ≠ 0 ∧ δ * y.val.im < 0 from ⟨hδ.ne,
          mul_neg_of_neg_of_pos hδ (lt_of_le_of_lt hT0 y.property.2.2.2)⟩⟩
      left_inv := fun x => by rfl
      right_inv := fun y => by rfl }
  rw [← e.hasSum_iff] at h
  convert h using 1
  funext x
  have h1 : δ * x.val.val.im < 0 := x.property.2
  have h3 : 0 < x.val.val.im := by
    by_contra hc
    push_neg at hc
    have := mul_nonneg_of_nonpos_of_nonpos hδ.le hc
    linarith
  change (ZeroCount1623.mult χ x.val.val : ℝ) * f |x.val.val.im| =
    (ZeroCount1623.mult χ x.val.val : ℝ) * f x.val.val.im
  rw [abs_of_pos h3]

/-- PROVED. For delta above 0 the large side of the tail is its lower half plane, and by
conjugation, `S11TailLemma43.lower_to_upper`, a sum over the zeros of chi inverse above T is the
indicator sum over the large side for chi. P0014 page 41, the reflection behind display 4.33. -/
theorem large_hasSum_of_pos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {δ T : ℝ}
    (hδ : 0 < δ) (hT0 : 0 ≤ T) (f : ℝ → ℝ) (a : ℝ)
    (h : HasSum (fun ρ : UpIdx χ⁻¹ T => (ZeroCount1623.mult χ⁻¹ ρ.val : ℝ) * f ρ.val.im) a) :
    HasSum (fun ρ : TailIdx χ T => Set.indicator (largeSide χ δ T)
      (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * f |ρ.val.im|) ρ) a := by
  have hd := lower_to_upper χ hT0 f a h
  rw [← hasSum_subtype_iff_indicator]
  let e : ↥(largeSide χ δ T) ≃ ↥(downSet χ T) :=
    { toFun := fun x => ⟨x.val.val, x.val.property.1, x.val.property.2.1, x.val.property.2.2.1, by
        have h1 : δ * x.val.val.im < 0 := x.property.2
        have h2 : T < |x.val.val.im| := x.val.property.2.2.2
        have h3 : x.val.val.im < 0 := by
          by_contra hc
          push_neg at hc
          have := mul_nonneg hδ.le hc
          linarith
        rw [abs_of_neg h3] at h2
        show x.val.val.im < -T
        linarith⟩
      invFun := fun y => ⟨⟨y.val, y.property.1, y.property.2.1, y.property.2.2.1,
        lt_abs.mpr (Or.inr (by
          have h5 : y.val.im < -T := y.property.2.2.2
          linarith))⟩, show δ ≠ 0 ∧ δ * y.val.im < 0 from ⟨hδ.ne', by
          have h5 : y.val.im < -T := y.property.2.2.2
          exact mul_neg_of_pos_of_neg hδ (by linarith)⟩⟩
      left_inv := fun x => by rfl
      right_inv := fun y => by rfl }
  rw [← e.hasSum_iff] at hd
  exact hd

/-- PROVED from the LEAFs `lemma_16_9_one_sided`, `bookEnv_antitone`, `bookEnv_integrable`,
applied to chi for delta below 0 and to chi inverse for delta above 0. The exact statement of
the MEDIUM LEAF `S16LargeSide.lemma_16_9_large_side`: book Lemma 16.9 on the large half plane. -/
theorem lemma_16_9_large_side_S16 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hδ : δ ≠ 0) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Summable (fun ρ : TailIdx χ T => Set.indicator (largeSide χ δ T)
      (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im|) ρ) ∧
    (∑' ρ : TailIdx χ T, Set.indicator (largeSide χ δ T)
      (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im|) ρ) ≤
      (∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity q t) +
        2 * bookEnv δ T * ZeroCount1623.bookError q T := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hTδ : 4 * π ^ 2 * |δ| ≤ T := (le_max_left _ _).trans hT
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hd0 : 0 < |δ| := abs_pos.mpr hδ
  have hpi3 : 3 < π := pi_gt_three
  have hpd : 0 < π * |δ| := mul_pos pi_pos hd0
  have hcond : max (4 * π * |δ|) 40 ≤ T := max_le (by nlinarith) (by linarith)
  have hχ' : χ⁻¹.IsPrimitive := by
    simpa only [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv] using hχ
  have hanti := bookEnv_antitone δ T hδ hcond
  have hnn : ∀ t, T ≤ t → 0 ≤ bookEnv δ t := fun t ht => bookEnv_nonneg δ (by linarith)
  have hint := bookEnv_integrable q δ T hδ hcond
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · obtain ⟨hs, hb⟩ := lemma_16_9_one_sided χ hχ hT100 (bookEnv δ) hanti hnn hint
    have hS := large_hasSum_of_neg χ hneg hT0 (bookEnv δ) _ hs.hasSum
    exact ⟨hS.summable, by rw [hS.tsum_eq]; exact hb⟩
  · obtain ⟨hs, hb⟩ := lemma_16_9_one_sided χ⁻¹ hχ' hT100 (bookEnv δ) hanti hnn hint
    have hS := large_hasSum_of_pos χ hpos hT0 (bookEnv δ) _ hs.hasSum
    exact ⟨hS.summable, by rw [hS.tsum_eq]; exact hb⟩

/-- Match check: the assembly has exactly the type of the MEDIUM LEAF it splits. -/
example : type_of% @S16LargeSide.lemma_16_9_large_side =
    type_of% @lemma_16_9_large_side_S16 := rfl

/-- PROVED from the LEAFs `lemma_16_9_one_sided_zeta`, `bookEnv_antitone`,
`bookEnv_integrable`. The exact statement of the MEDIUM LEAF
`S16LargeSide.lemma_16_9_large_side_zeta`: book Lemma 16.9 on the large half plane for q = 1. -/
theorem lemma_16_9_large_side_zeta_S16 (χ : DirichletCharacter ℂ 1)
    (δ T : ℝ) (hδ : δ ≠ 0) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Summable (fun ρ : TailIdx χ T => Set.indicator (largeSide χ δ T)
      (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im|) ρ) ∧
    (∑' ρ : TailIdx χ T, Set.indicator (largeSide χ δ T)
      (fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ) * bookEnv δ |ρ.val.im|) ρ) ≤
      (∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity ((1 : ℕ) : ℝ) t) +
        2 * bookEnv δ T * (0.17 * log T + 2) := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hTδ : 4 * π ^ 2 * |δ| ≤ T := (le_max_left _ _).trans hT
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hd0 : 0 < |δ| := abs_pos.mpr hδ
  have hpi3 : 3 < π := pi_gt_three
  have hpd : 0 < π * |δ| := mul_pos pi_pos hd0
  have hcond : max (4 * π * |δ|) 40 ≤ T := max_le (by nlinarith) (by linarith)
  have hanti := bookEnv_antitone δ T hδ hcond
  have hnn : ∀ t, T ≤ t → 0 ≤ bookEnv δ t := fun t ht => bookEnv_nonneg δ (by linarith)
  have hint := bookEnv_integrable 1 δ T hδ hcond
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · obtain ⟨hs, hb⟩ := lemma_16_9_one_sided_zeta χ hT100 (bookEnv δ) hanti hnn hint
    have hS := large_hasSum_of_neg χ hneg hT0 (bookEnv δ) _ hs.hasSum
    exact ⟨hS.summable, by rw [hS.tsum_eq]; exact hb⟩
  · obtain ⟨hs, hb⟩ := lemma_16_9_one_sided_zeta χ⁻¹ hT100 (bookEnv δ) hanti hnn hint
    have hS := large_hasSum_of_pos χ hpos hT0 (bookEnv δ) _ hs.hasSum
    exact ⟨hS.summable, by rw [hS.tsum_eq]; exact hb⟩

/-- Match check: the assembly has exactly the type of the MEDIUM LEAF it splits. -/
example : type_of% @S16LargeSide.lemma_16_9_large_side_zeta =
    type_of% @lemma_16_9_large_side_zeta_S16 := rfl

end LeanLab.HelfgottMajor.S16LargeCount

#print axioms LeanLab.HelfgottMajor.S16LargeCount.bookEnv_nonneg
#print axioms LeanLab.HelfgottMajor.S16LargeCount.large_hasSum_of_neg
#print axioms LeanLab.HelfgottMajor.S16LargeCount.large_hasSum_of_pos
#print axioms LeanLab.HelfgottMajor.S16LargeCount.lemma_16_9_large_side_S16
#print axioms LeanLab.HelfgottMajor.S16LargeCount.lemma_16_9_large_side_zeta_S16
