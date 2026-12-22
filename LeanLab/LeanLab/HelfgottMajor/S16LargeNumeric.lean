import LeanLab.HelfgottMajor.S16SmallBound
import LeanLab.HelfgottMajor.BookT143All

/-!
S16 large side unit, fourth pass, built on S16SmallBound, branch large-small-p6. Split of the two
HARD numeric LEAFs `S16LargeSide.large_budget_numeric` and
`S16LargeSide.large_budget_numeric_zeta`, the step of P0014 Lemma 4.5, page 41, after display
4.35, with the function phi = `S16LargeSide.bookEnv` of the book, display 16.34.

The integrals are replaced by closed forms, each a separate LEAF, and what is left is one
inequality between elementary functions of q, delta and T:

* LEAF `bookEnv_integral_le`, HARD: the integral of phi against the zero density is at most
  phi(T) (L / (2 pi R) + 1 / (4 T R1)), L = log(q T / 2 pi), by book Lemma 16.12, page 436,
  as applied on pages 437 to 439, with R = `rateMain` and R1 = `rateInv`.
* PROVED `expTail_lower`: the exponential tail integral is at least
  e^(-0.1598 T) L / (2 pi 0.1598).
* LEAF `gaussTail_lower`, MEDIUM: the Gaussian tail integral is at least
  e^(-a T^2) L / (2 pi) times (1 - 1/(2 a T^2)) / (2 a T), a = 0.1065 / (pi delta)^2.
* the small side allowance is at most 10^(-6) expTail, the PROVED
  `S16SmallBound.smallBound_le_expTail`.
* LEAF `large_scalar`, HARD: the inequality between the closed forms for q at least 3.
* LEAF `large_scalar_zeta`, HARD: the same for q = 1 with the boundary 2 phi(T) (0.17 log T + 2).
* PROVED `large_budget_numeric_S16`, `large_budget_numeric_zeta_S16`, rfl checks.

QUESTION on the book, page 438: the display for R = g'(T) - f2'(T)/f2(T) subtracts 1/(2T) when
T is above (2 pi delta)^2 and nothing below it. The factor min(1, sqrt t / (2 pi abs delta)) of
f2 has logarithmic derivative 1/(2t) BELOW (2 pi delta)^2 and 0 above, so the two cases are
swapped. `rateMain` and `rateInv` use the corrected cases. The printed constants of displays
16.35 and 16.36 are not used here.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16LargeNumeric
open Real MeasureTheory LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.S11TailSplit LeanLab.HelfgottMajor.S16LargeSide

/-- The rate R1 = g'(T) - f2'(T)/f2(T) of book Lemma 16.12, page 436, for the second integral
of Lemma 16.14, page 439, f2 = min(1, sqrt t / (2 pi abs delta)), g = E(r) t:
g'(T) = (1/2) arccos(1 / upsilon(r)), r = T / (pi delta)^2, by book Lemma 15.21, and
f2'/f2 = 1/(2T) for T below (2 pi delta)^2, 0 above. Cases as corrected in the header. -/
noncomputable def rateInv (δ T : ℝ) : ℝ :=
  arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 - if T < (2 * π * δ) ^ 2 then 1 / (2 * T) else 0

/-- The rate R = g'(T) - f2'(T)/f2(T) of book Lemma 16.12 for the first integral of Lemma 16.14,
page 438, at c = 0, f2 = min(1, sqrt t / (2 pi abs delta)) log(q t / 2 pi): `rateInv` minus
1 / (T log(q T / 2 pi)). -/
noncomputable def rateMain (q δ T : ℝ) : ℝ :=
  rateInv δ T - 1 / (T * log (q * T / (2 * π)))

-- BEGIN TRANSPLANTED HELPERS (from LeanLab/HelfgottMajor/S16LargeSide.lean on branch
-- omos/HelfgottMajor-S16LargeSide-b, commit 6965895e26, where they are private and hence cannot be
-- imported; copied verbatim here. They are the analytic core of book Lemmas 16.12 and 16.14:
-- the tangent line of r E(r), the monotonicity of phi of display 16.34, and the integrability of
-- phi times the zero density. Credited to that chat's pass; nothing in their statements changed.)

private theorem H_hasDeriv_hc (c : ℝ) {x : ℝ} (hc : 0 < cos x) :
    HasDerivAt (fun y : ℝ => ((y - c) * sin y - cos y) / cos y ^ 2)
      (((1 * sin x + (x - c) * cos x - -sin x) * cos x ^ 2 -
      ((x - c) * sin x - cos x) * (2 * cos x ^ (2 - 1) * -sin x)) / (cos x ^ 2) ^ 2) x :=
  (((((hasDerivAt_id x).sub_const c).mul (hasDerivAt_sin x)).sub (hasDerivAt_cos x)).div
    ((hasDerivAt_cos x).pow 2) (by positivity))

/-- PROVED. H_c is nondecreasing on [c, pi/2): its derivative is
(x - c) cos x (cos^2 x + 2 sin^2 x) / cos^4 x. -/
private theorem H_mono_hc (c : ℝ) (hc0 : 0 ≤ c) :
    MonotoneOn (fun y : ℝ => ((y - c) * sin y - cos y) / cos y ^ 2) (Set.Ico c (π / 2)) := by
  have hcos : ∀ x ∈ Set.Ico c (π / 2), 0 < cos x := fun x hx =>
    cos_pos_of_mem_Ioo ⟨by have := pi_pos; linarith [hx.1], hx.2⟩
  apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
  · intro x hx
    exact (H_hasDeriv_hc c (hcos x hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    exact (H_hasDeriv_hc c (hcos x ⟨hx.1.le, hx.2⟩)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    have hc := hcos x ⟨hx.1.le, hx.2⟩
    rw [(H_hasDeriv_hc c hc).deriv]
    apply div_nonneg _ (by positivity)
    have h1 : (1 * sin x + (x - c) * cos x - -sin x) * cos x ^ 2 -
        ((x - c) * sin x - cos x) * (2 * cos x ^ (2 - 1) * -sin x) =
        (x - c) * cos x * (cos x ^ 2 + 2 * sin x ^ 2) := by
      norm_num
      ring
    rw [h1]
    have := hx.1
    have h2 : 0 ≤ x - c := by linarith
    positivity

/-- PROVED. Angle form: with x = arccos(1/upsilon(r)), cos x > 0,
r = 2 sin x / cos^2 x and r E(r) = (x sin x - cos x) / cos^2 x + 1. -/
private theorem ang_hc {r : ℝ} (hr : 0 < r) :
    0 < cos (arccos (1 / BookE.ups r)) ∧
    r = 2 * sin (arccos (1 / BookE.ups r)) / cos (arccos (1 / BookE.ups r)) ^ 2 ∧
    r * BookE.E r = (arccos (1 / BookE.ups r) * sin (arccos (1 / BookE.ups r)) -
      cos (arccos (1 / BookE.ups r))) / cos (arccos (1 / BookE.ups r)) ^ 2 + 1 := by
  have hu : 1 < BookE.ups r := by
    unfold BookE.ups
    have hw : 1 < √(1 + r ^ 2) := by
      rw [lt_sqrt (by norm_num)]
      nlinarith
    rw [lt_sqrt (by norm_num)]
    linarith
  have hE : BookE.E r = arccos (1 / BookE.ups r) / 2 - (BookE.ups r - 1) / r := rfl
  have hw0 : (0 : ℝ) ≤ √(1 + r ^ 2) := sqrt_nonneg _
  have hw2 : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := sq_sqrt (by positivity)
  have hu2 : BookE.ups r ^ 2 = (1 + √(1 + r ^ 2)) / 2 := by
    unfold BookE.ups
    exact sq_sqrt (by positivity)
  generalize BookE.ups r = u at *
  generalize √(1 + r ^ 2) = w at *
  have hu0 : 0 < u := by linarith
  have hinv1 : 1 / u ≤ 1 := by rw [div_le_one hu0]; exact hu.le
  have hinv0 : 0 < 1 / u := by positivity
  have hcos : cos (arccos (1 / u)) = 1 / u := Real.cos_arccos (by linarith) hinv1
  have hsin : sin (arccos (1 / u)) = √(1 - (1 / u) ^ 2) := Real.sin_arccos _
  have hpos : 0 ≤ 1 - (1 / u) ^ 2 := by
    have : (1 / u) ^ 2 ≤ 1 := by nlinarith
    linarith
  have hs2 : √(1 - (1 / u) ^ 2) ^ 2 = 1 - (1 / u) ^ 2 := sq_sqrt hpos
  have hs0 : 0 ≤ √(1 - (1 / u) ^ 2) := sqrt_nonneg _
  rw [hE, hcos, hsin]
  generalize arccos (1 / u) = θ at *
  generalize √(1 - (1 / u) ^ 2) = σ at *
  have hw : w = 2 * u ^ 2 - 1 := by linarith
  have hrus : r = 2 * σ * u ^ 2 := by
    have h1 : r ^ 2 = (2 * σ * u ^ 2) ^ 2 := by
      have h3 : r ^ 2 = w ^ 2 - 1 := by linarith
      rw [h3, hw]
      have h4 : (2 * σ * u ^ 2) ^ 2 = 4 * u ^ 4 * σ ^ 2 := by ring
      rw [h4, hs2]
      field_simp
      ring
    exact (sq_eq_sq₀ hr.le (by positivity)).mp h1
  refine ⟨hinv0, ?_, ?_⟩
  · rw [hrus]; field_simp
  · rw [hrus]
    have hσ : 0 < σ := by
      rcases hs0.lt_or_eq with h | h
      · exact h
      · rw [← h] at hrus; simp at hrus; linarith
    field_simp
    ring

/-- PROVED. Book Part IV, Lemma 16.14, proof, page 438: g(t) = E(r) t has
g'(t) = arccos(1/upsilon(r))/2, nondecreasing; in integrated form, r E(r) lies above its
tangent line at r1, for r1 <= r2. -/
private theorem rE_tangent_hc {r1 r2 : ℝ} (h1 : 0 < r1) (h : r1 ≤ r2) :
    arccos (1 / BookE.ups r1) / 2 * (r2 - r1) ≤ r2 * BookE.E r2 - r1 * BookE.E r1 := by
  have h2 : 0 < r2 := lt_of_lt_of_le h1 h
  obtain ⟨c1, e1, f1⟩ := ang_hc h1
  obtain ⟨c2, e2, f2⟩ := ang_hc h2
  have hups : BookE.ups r1 ≤ BookE.ups r2 := by
    unfold BookE.ups
    have h2 : r1 ^ 2 ≤ r2 ^ 2 := pow_le_pow_left₀ h1.le h 2
    apply sqrt_le_sqrt
    have h3 : √(1 + r1 ^ 2) ≤ √(1 + r2 ^ 2) := sqrt_le_sqrt (by linarith)
    linarith
  have hu1 : 0 < BookE.ups r1 := by
    unfold BookE.ups
    apply sqrt_pos.mpr
    have := sqrt_nonneg (1 + r1 ^ 2)
    linarith
  have hx : arccos (1 / BookE.ups r1) ≤ arccos (1 / BookE.ups r2) :=
    Real.arccos_le_arccos (one_div_le_one_div_of_le hu1 hups)
  have hx2 : arccos (1 / BookE.ups r2) < π / 2 := by
    by_contra hcon
    have hge : π / 2 ≤ arccos (1 / BookE.ups r2) := not_lt.mp hcon
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hge
      (by have := Real.arccos_le_pi (1 / BookE.ups r2); linarith [pi_pos])
    linarith
  have hx0 : 0 ≤ arccos (1 / BookE.ups r1) := arccos_nonneg _
  have hm := H_mono_hc (arccos (1 / BookE.ups r1)) hx0
    (⟨le_refl _, lt_of_le_of_lt hx hx2⟩) (⟨hx, hx2⟩) hx
  simp only at hm
  rw [f1, f2]
  generalize arccos (1 / BookE.ups r1) = x1 at *
  generalize arccos (1 / BookE.ups r2) = x2 at *
  rw [e1, e2]
  have k1 : ((x1 - x1) * sin x1 - cos x1) / cos x1 ^ 2 =
      (x1 * sin x1 - cos x1) / cos x1 ^ 2 - x1 / 2 * (2 * sin x1 / cos x1 ^ 2) := by
    field_simp; ring
  have k2 : ((x2 - x1) * sin x2 - cos x2) / cos x2 ^ 2 =
      (x2 * sin x2 - cos x2) / cos x2 ^ 2 - x1 / 2 * (2 * sin x2 / cos x2 ^ 2) := by
    field_simp; ring
  rw [k1, k2] at hm
  linarith

/-- PROVED. Book Part IV, Lemma 16.14, proof, page 438, the lower bound for g'(t) on r <= 4 in
the weaker form that suffices: arccos(1/upsilon(r)) >= r/16. -/
private theorem arccos_ups_lower_hc {r : ℝ} (h0 : 0 < r) (h4 : r ≤ 4) :
    r / 16 ≤ arccos (1 / BookE.ups r) := by
  have hw0 : (0 : ℝ) ≤ √(1 + r ^ 2) := sqrt_nonneg _
  have hw2 : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := sq_sqrt (by positivity)
  have hu2 : BookE.ups r ^ 2 = (1 + √(1 + r ^ 2)) / 2 := by
    unfold BookE.ups
    exact sq_sqrt (by positivity)
  generalize BookE.ups r = u at *
  generalize √(1 + r ^ 2) = w at *
  have hw1 : 1 ≤ w := by nlinarith
  have hw5 : w ≤ 5 := by nlinarith
  have hU1 : 1 ≤ u ^ 2 := by linarith
  have hU3 : u ^ 2 ≤ 3 := by linarith
  have hr2 : r ^ 2 = 4 * u ^ 2 * (u ^ 2 - 1) := by
    have : w = 2 * u ^ 2 - 1 := by linarith
    rw [this] at hw2
    nlinarith
  refine le_trans ?_ (Real.sin_le (arccos_nonneg _))
  rw [Real.sin_arccos, Real.le_sqrt' (by positivity), div_pow, div_pow, one_pow, hr2]
  generalize u ^ 2 = U at *
  have hU0 : 0 < U := by linarith
  have h1 : 1 - 1 / U = (U - 1) / U := by field_simp
  rw [h1, div_le_div_iff₀ (by norm_num) hU0]
  nlinarith [mul_nonneg (sub_nonneg.mpr hU1) (by nlinarith : (0:ℝ) ≤ 256 - 4 * U ^ 2)]

/-- PROVED from the tangent line and the lower bound for g'. Book Part IV, Lemma 16.14,
pages 438, 439: sqrt t e^(- E(r) t) decreases on 4 pi abs delta <= t <= (2 pi delta)^2. -/
private theorem sqrt_exp_antitone_low_hc (δ : ℝ) (hδ : δ ≠ 0) {a b : ℝ}
    (ha : 4 * π * |δ| ≤ a) (hab : a ≤ b) (hb : b ≤ (2 * π * |δ|) ^ 2) :
    √b * exp (-BookE.E (b / (π * δ) ^ 2) * b) ≤
      √a * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by
  have hd0 : 0 < |δ| := abs_pos.mpr hδ
  have hpi := pi_pos
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hp : 0 < (π * δ) ^ 2 := by positivity
  have hb4 : b ≤ 4 * (π * δ) ^ 2 := by
    have : (2 * π * |δ|) ^ 2 = 4 * (π * δ) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
    linarith
  have ha16 : 16 * (π * δ) ^ 2 ≤ a ^ 2 := by
    have h1 : (4 * π * |δ|) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
    have : (4 * π * |δ|) ^ 2 = 16 * (π * δ) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
    linarith
  set p : ℝ := (π * δ) ^ 2 with hp_def
  have hr1 : 0 < a / p := div_pos ha0 hp
  have hr4 : a / p ≤ 4 := by
    rw [div_le_iff₀ hp]; linarith
  have hA := rE_tangent_hc hr1 (div_le_div_of_nonneg_right hab hp.le)
  have hB := arccos_ups_lower_hc hr1 hr4
  set x : ℝ := arccos (1 / BookE.ups (a / p)) with hx_def
  have hx : 1 / a ≤ x := by
    refine le_trans ?_ hB
    rw [div_div, div_le_div_iff₀ ha0 (by positivity)]
    nlinarith
  have h1 : BookE.E (a / p) * a = (a / p * BookE.E (a / p)) * p := by field_simp
  have h2 : BookE.E (b / p) * b = (b / p * BookE.E (b / p)) * p := by field_simp
  have h3 : x / 2 * (b - a) ≤ BookE.E (b / p) * b - BookE.E (a / p) * a := by
    have := mul_le_mul_of_nonneg_right hA hp.le
    have h4 : x / 2 * (b / p - a / p) * p = x / 2 * (b - a) := by field_simp
    rw [h1, h2]
    linarith
  have h5 : (b / a - 1) / 2 ≤ x / 2 * (b - a) := by
    have h6 : (b / a - 1) / 2 = 1 / a / 2 * (b - a) := by field_simp
    rw [h6]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hsb : √b ≤ √a * exp ((b / a - 1) / 2) := by
    rw [Real.exp_half, ← Real.sqrt_mul ha0.le]
    apply Real.sqrt_le_sqrt
    have h7 := Real.add_one_le_exp (b / a - 1)
    have h8 : b = a * (b / a) := by field_simp
    calc b = a * (b / a) := h8
      _ ≤ a * exp (b / a - 1) := mul_le_mul_of_nonneg_left (by linarith) ha0.le
  calc √b * exp (-BookE.E (b / p) * b)
      ≤ √a * exp ((b / a - 1) / 2) * exp (-BookE.E (b / p) * b) :=
        mul_le_mul_of_nonneg_right hsb (exp_pos _).le
    _ = √a * exp ((b / a - 1) / 2 + -BookE.E (b / p) * b) := by rw [mul_assoc, ← exp_add]
    _ ≤ √a * exp (-BookE.E (a / p) * a) := by
        apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
        apply exp_le_exp.mpr
        linarith

/-- PROVED from the tangent line: r E(r) is nondecreasing on r > 0, book Part IV,
display 15.2, the content of "E is increasing" used on page 438. -/
private theorem rE_mono_hc {r1 r2 : ℝ} (h1 : 0 < r1) (h : r1 ≤ r2) :
    r1 * BookE.E r1 ≤ r2 * BookE.E r2 := by
  have ht := rE_tangent_hc h1 h
  have ha : 0 ≤ arccos (1 / BookE.ups r1) / 2 :=
    div_nonneg (arccos_nonneg _) (by norm_num)
  have hm : 0 ≤ arccos (1 / BookE.ups r1) / 2 * (r2 - r1) := mul_nonneg ha (by linarith)
  linarith

/-- PROVED from `rE_mono_hc`. For p > 0 the factor e^(- E(t/p) t) decreases in t > 0. -/
private theorem exp_E_antitone_hc {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hab : a ≤ b) :
    exp (-BookE.E (b / p) * b) ≤ exp (-BookE.E (a / p) * a) := by
  have h := rE_mono_hc (div_pos ha hp) (div_le_div_of_nonneg_right hab hp.le)
  have h1 : BookE.E (a / p) * a = (a / p * BookE.E (a / p)) * p := by field_simp
  have h2 : BookE.E (b / p) * b = (b / p * BookE.E (b / p)) * p := by field_simp
  have h3 := mul_le_mul_of_nonneg_right h hp.le
  apply exp_le_exp.mpr
  linarith

/-- PROVED from `rE_mono_hc` and `sqrt_exp_antitone_low_hc`. Book Part IV, Lemma 16.14,
page 437, last claim: phi of display 16.34 decreases for t >= T. -/
private theorem bookEnv_antitone_hc (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π * |δ|) 40 ≤ T) :
    AntitoneOn (bookEnv δ) (Set.Ici T) := by
  intro a ha b hb hab
  have haT : T ≤ a := ha
  have hT40 : (40 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hTδ : 4 * π * |δ| ≤ T := (le_max_left _ _).trans hT
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hd0 : 0 < |δ| := abs_pos.mpr hδ
  have hd : 0 < 2 * π * |δ| := by have := pi_pos; positivity
  have hp : 0 < (π * δ) ^ 2 := by have := pi_pos; positivity
  set d : ℝ := 2 * π * |δ| with hd_def
  have hk := exp_E_antitone_hc hp ha0 hab
  have hka : 0 < exp (-BookE.E (a / (π * δ) ^ 2) * a) := exp_pos _
  have hkb : 0 < exp (-BookE.E (b / (π * δ) ^ 2) * b) := exp_pos _
  have hmb1 : min 1 (√b / d) ≤ 1 := min_le_left _ _
  have hmb0 : 0 ≤ min 1 (√b / d) := le_min zero_le_one (by positivity)
  have hcore : min 1 (√b / d) * exp (-BookE.E (b / (π * δ) ^ 2) * b) ≤
      min 1 (√a / d) * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by
    rcases le_or_gt (d ^ 2) a with hcase | hcase
    · have hma : min 1 (√a / d) = 1 := by
        apply min_eq_left
        rw [le_div_iff₀ hd, one_mul]
        exact Real.le_sqrt_of_sq_le hcase
      rw [hma, one_mul]
      calc min 1 (√b / d) * exp (-BookE.E (b / (π * δ) ^ 2) * b)
          ≤ 1 * exp (-BookE.E (b / (π * δ) ^ 2) * b) :=
            mul_le_mul_of_nonneg_right hmb1 hkb.le
        _ ≤ exp (-BookE.E (a / (π * δ) ^ 2) * a) := by rw [one_mul]; exact hk
    · have hma : min 1 (√a / d) = √a / d := by
        apply min_eq_right
        rw [div_le_one hd]
        exact Real.sqrt_le_iff.mpr ⟨hd.le, hcase.le⟩
      rw [hma]
      rcases le_or_gt b (d ^ 2) with hcb | hcb
      · have hB := sqrt_exp_antitone_low_hc δ hδ (hTδ.trans haT) hab hcb
        calc min 1 (√b / d) * exp (-BookE.E (b / (π * δ) ^ 2) * b)
            ≤ √b / d * exp (-BookE.E (b / (π * δ) ^ 2) * b) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hkb.le
          _ = (√b * exp (-BookE.E (b / (π * δ) ^ 2) * b)) / d := by ring
          _ ≤ (√a * exp (-BookE.E (a / (π * δ) ^ 2) * a)) / d :=
              div_le_div_of_nonneg_right hB hd.le
          _ = √a / d * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by ring
      · have hB := sqrt_exp_antitone_low_hc δ hδ (hTδ.trans haT) hcase.le (le_refl (d ^ 2))
        have hk2 := exp_E_antitone_hc hp (by positivity : 0 < d ^ 2) hcb.le
        have hsq : √(d ^ 2) = d := Real.sqrt_sq hd.le
        rw [hsq] at hB
        calc min 1 (√b / d) * exp (-BookE.E (b / (π * δ) ^ 2) * b)
            ≤ 1 * exp (-BookE.E (b / (π * δ) ^ 2) * b) :=
              mul_le_mul_of_nonneg_right hmb1 hkb.le
          _ ≤ exp (-BookE.E (d ^ 2 / (π * δ) ^ 2) * d ^ 2) := by rw [one_mul]; exact hk2
          _ = (d * exp (-BookE.E (d ^ 2 / (π * δ) ^ 2) * d ^ 2)) / d := by field_simp
          _ ≤ (√a * exp (-BookE.E (a / (π * δ) ^ 2) * a)) / d :=
              div_le_div_of_nonneg_right hB hd.le
          _ = √a / d * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by ring
  have h56 : 1 + 5.6 / b ≤ 1 + 5.6 / a := by
    have : (5.6 : ℝ) / b ≤ 5.6 / a := div_le_div_of_nonneg_left (by norm_num) ha0 hab
    linarith
  have h56b : 0 ≤ 1 + 5.6 / b := by positivity
  have hs0 : 0 ≤ √(2 * π) := sqrt_nonneg _
  have hma0 : 0 ≤ min 1 (√a / d) := le_min zero_le_one (by positivity)
  show bookEnv δ b ≤ bookEnv δ a
  unfold bookEnv
  calc (1 + 5.6 / b) * (√(2 * π) * min 1 (√b / d)) * exp (-BookE.E (b / (π * δ) ^ 2) * b)
      = (1 + 5.6 / b) * (√(2 * π) * (min 1 (√b / d) * exp (-BookE.E (b / (π * δ) ^ 2) * b))) := by
        ring
    _ ≤ (1 + 5.6 / a) * (√(2 * π) * (min 1 (√a / d) * exp (-BookE.E (a / (π * δ) ^ 2) * a))) :=
        mul_le_mul h56 (mul_le_mul_of_nonneg_left hcore hs0)
          (mul_nonneg hs0 (mul_nonneg hmb0 hkb.le)) (by positivity)
    _ = (1 + 5.6 / a) * (√(2 * π) * min 1 (√a / d)) * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by
        ring

/-- PROVED. The function upsilon of book display 15.3 exceeds 1 at r above 0. -/
private theorem ups_gt_one_hc {r : ℝ} (hr : 0 < r) : 1 < BookE.ups r := by
  unfold BookE.ups
  have hw : 1 < √(1 + r ^ 2) := by
    rw [lt_sqrt (by norm_num)]
    nlinarith
  rw [lt_sqrt (by norm_num)]
  linarith

/-- PROVED. The function upsilon of book display 15.3 is monotone on r >= 0. -/
private theorem ups_mono_hc {r0 r : ℝ} (h0 : 0 ≤ r0) (h : r0 ≤ r) :
    BookE.ups r0 ≤ BookE.ups r := by
  unfold BookE.ups
  have h2 : r0 ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ h0 h 2
  apply sqrt_le_sqrt
  have h3 : √(1 + r0 ^ 2) ≤ √(1 + r ^ 2) := sqrt_le_sqrt (by linarith)
  linarith

/-- PROVED. A positive floor for E of book display 15.2: for r >= r0 > 0,
E(r) >= (1 - 1/upsilon(r0))/2. From arctan s >= sin(arctan s) = s / sqrt(1 + s^2). -/
private theorem E_ge_hc {r0 r : ℝ} (h0 : 0 < r0) (h : r0 ≤ r) :
    (1 - 1 / BookE.ups r0) / 2 ≤ BookE.E r := by
  have hr : 0 < r := lt_of_lt_of_le h0 h
  have hu0 : 1 < BookE.ups r0 := ups_gt_one_hc h0
  have hu : 1 < BookE.ups r := ups_gt_one_hc hr
  have hmono : BookE.ups r0 ≤ BookE.ups r := ups_mono_hc h0.le h
  have hE : BookE.E r = arccos (1 / BookE.ups r) / 2 - (BookE.ups r - 1) / r := rfl
  have hw0 : (0 : ℝ) ≤ √(1 + r ^ 2) := sqrt_nonneg _
  have hw2 : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := sq_sqrt (by positivity)
  have hu2 : BookE.ups r ^ 2 = (1 + √(1 + r ^ 2)) / 2 := by
    unfold BookE.ups
    exact sq_sqrt (by positivity)
  generalize BookE.ups r = u at *
  generalize √(1 + r ^ 2) = w at *
  have hs2 : √(u ^ 2 - 1) ^ 2 = u ^ 2 - 1 := sq_sqrt (by nlinarith)
  have hs0 : 0 < √(u ^ 2 - 1) := sqrt_pos.mpr (by nlinarith)
  have hacos : arccos (1 / u) = arctan √(u ^ 2 - 1) := BookE.arccos_inv hu.le
  have hsqu : √(1 + √(u ^ 2 - 1) ^ 2) = u := by
    rw [hs2]
    have : 1 + (u ^ 2 - 1) = u ^ 2 := by ring
    rw [this]
    exact sqrt_sq (by linarith)
  have hsin : √(u ^ 2 - 1) / u ≤ arctan √(u ^ 2 - 1) := by
    have h1 := Real.sin_arctan √(u ^ 2 - 1)
    rw [hsqu] at h1
    rw [← h1]
    exact Real.sin_le (Real.arctan_nonneg.mpr hs0.le)
  generalize √(u ^ 2 - 1) = s at *
  have hw : w = 2 * u ^ 2 - 1 := by linarith
  have hrus : r = 2 * u * s := by
    have h1 : r ^ 2 = (2 * u * s) ^ 2 := by
      have : r ^ 2 = w ^ 2 - 1 := by linarith
      rw [this, hw]
      have : (2 * u * s) ^ 2 = 4 * u ^ 2 * s ^ 2 := by ring
      rw [this, hs2]
      ring
    exact (sq_eq_sq₀ hr.le (by positivity)).mp h1
  have hu_pos : 0 < u := by linarith
  have hsu : s ≤ u := by nlinarith
  rw [hE, hacos, hrus]
  have hkey : s / u / 2 - (u - 1) / (2 * u * s) = (u - 1) / (2 * s) := by
    field_simp
    nlinarith
  have h3 : (u - 1) / (2 * u) ≤ (u - 1) / (2 * s) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  have h4 : (u - 1) / (2 * u) = (1 - 1 / u) / 2 := by
    field_simp
  have h5 : 1 / u ≤ 1 / BookE.ups r0 := one_div_le_one_div_of_le (by linarith) hmono
  linarith

/-- PROVED from `E_ge_hc`: phi of display 16.34 times the zero density is integrable on
(T, oo) for T >= max(4 pi abs delta, 40). Domination by a multiple of e^(-(c/2) t). -/
private theorem bookEnv_integrable_hc (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π * |δ|) 40 ≤ T) :
    IntegrableOn (fun t => bookEnv δ t * TailIntegral123.countDensity q t) (Set.Ioi T) := by
  have hT40 : (40 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hpd : 0 < (π * δ) ^ 2 := by have := pi_pos; positivity
  have hr0 : 0 < T / (π * δ) ^ 2 := div_pos hT0 hpd
  have hu0 : 1 < BookE.ups (T / (π * δ) ^ 2) := ups_gt_one_hc hr0
  set c : ℝ := (1 - 1 / BookE.ups (T / (π * δ) ^ 2)) / 2 with hc
  have hc0 : 0 < c := by
    have : 1 / BookE.ups (T / (π * δ) ^ 2) < 1 := by
      rw [div_lt_one (by linarith)]
      exact hu0
    rw [hc]
    linarith
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hpi3 : 3 < π := pi_gt_three
  have hpi4 : π < 4 := pi_lt_four
  have hs0 : 0 ≤ √(2 * π) := sqrt_nonneg _
  have hmeas : Measurable (fun t => bookEnv δ t * TailIntegral123.countDensity q t) := by
    unfold bookEnv TailIntegral123.countDensity BookE.E BookE.ups
    have hcos : Measurable arccos := Real.continuous_arccos.measurable
    have hsq : Measurable Real.sqrt := Real.continuous_sqrt.measurable
    apply Measurable.mul
    · apply Measurable.mul
      · apply Measurable.mul
        · exact measurable_const.add (measurable_const.div measurable_id)
        · exact measurable_const.mul
            (measurable_const.min ((hsq.comp measurable_id).div measurable_const))
      · apply Real.measurable_exp.comp
        apply Measurable.mul _ measurable_id
        apply Measurable.neg
        have hr : Measurable (fun t : ℝ => t / (π * δ) ^ 2) := measurable_id.div measurable_const
        have hups : Measurable (fun t : ℝ => √((1 + √(1 + (t / (π * δ) ^ 2) ^ 2)) / 2)) :=
          hsq.comp ((measurable_const.add
            (hsq.comp (measurable_const.add (hr.pow_const 2)))).div_const 2)
        exact ((hcos.comp (measurable_const.div hups)).div_const 2).sub
          ((hups.sub measurable_const).div hr)
    · exact (measurable_const.mul (Real.measurable_log.comp
        ((measurable_const.mul measurable_id).div_const _))).add
        (measurable_const.div (measurable_const.mul measurable_id))
  have hg : IntegrableOn (fun t : ℝ => 2 * √(2 * π) * (2 * q / c + 1) * exp (-(c / 2) * t))
      (Set.Ioi T) :=
    (exp_neg_integrableOn_Ioi T (by positivity : 0 < c / 2)).const_mul _
  refine Integrable.mono' hg hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall ?_)
  intro t ht
  have htT : T < t := ht
  have ht0 : 0 < t := by linarith
  have hnn : 0 ≤ bookEnv δ t := by
    unfold bookEnv
    have h1 : 0 ≤ 1 + 5.6 / t := by positivity
    have h2 : 0 ≤ min 1 (sqrt t / (2 * π * |δ|)) := le_min zero_le_one (by positivity)
    have h3 : 0 ≤ sqrt (2 * π) := sqrt_nonneg _
    exact mul_nonneg (mul_nonneg h1 (mul_nonneg h3 h2)) (exp_pos _).le
  have hE : c ≤ BookE.E (t / (π * δ) ^ 2) :=
    E_ge_hc hr0 (div_le_div_of_nonneg_right htT.le hpd.le)
  have hexp : exp (-BookE.E (t / (π * δ) ^ 2) * t) ≤ exp (-c * t) := by
    apply exp_le_exp.mpr
    nlinarith
  have hmin0 : 0 ≤ min 1 (√t / (2 * π * |δ|)) := le_min zero_le_one (by positivity)
  have hmin1 : min 1 (√t / (2 * π * |δ|)) ≤ 1 := min_le_left _ _
  have h56 : 1 + 5.6 / t ≤ 2 := by
    have : 5.6 / t ≤ 1 := by
      rw [div_le_one ht0]
      linarith
    linarith
  have h56' : 0 ≤ 1 + 5.6 / t := by positivity
  have henv : bookEnv δ t ≤ 2 * √(2 * π) * exp (-c * t) := by
    unfold bookEnv
    have h1 : (1 + 5.6 / t) * (√(2 * π) * min 1 (√t / (2 * π * |δ|))) ≤ 2 * √(2 * π) := by
      have : √(2 * π) * min 1 (√t / (2 * π * |δ|)) ≤ √(2 * π) := by nlinarith
      have h0 : 0 ≤ √(2 * π) * min 1 (√t / (2 * π * |δ|)) := mul_nonneg hs0 hmin0
      nlinarith
    exact mul_le_mul h1 hexp (exp_pos _).le (by positivity)
  have hx1 : 1 ≤ (q : ℝ) * t / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hlog0 : 0 ≤ log ((q : ℝ) * t / (2 * π)) := log_nonneg hx1
  have hlog1 : log ((q : ℝ) * t / (2 * π)) ≤ (q : ℝ) * t := by
    have h1 := log_le_sub_one_of_pos (by positivity : 0 < (q : ℝ) * t / (2 * π))
    have h2 : (q : ℝ) * t / (2 * π) ≤ (q : ℝ) * t := by
      apply div_le_self (by positivity)
      linarith
    linarith
  have hdnn : 0 ≤ TailIntegral123.countDensity q t := by
    unfold TailIntegral123.countDensity
    positivity
  have hdle : TailIntegral123.countDensity q t ≤ (q : ℝ) * t + 1 := by
    unfold TailIntegral123.countDensity
    have h1 : 1 / (2 * π) * log ((q : ℝ) * t / (2 * π)) ≤ log ((q : ℝ) * t / (2 * π)) := by
      have : 1 / (2 * π) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      nlinarith
    have h2 : 1 / (4 * t) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hexp2 : (q : ℝ) * t + 1 ≤ (2 * q / c + 1) * exp (c / 2 * t) := by
    have h1 : c / 2 * t + 1 ≤ exp (c / 2 * t) := add_one_le_exp _
    have h2 : (1 : ℝ) ≤ exp (c / 2 * t) := by
      have : 0 ≤ c / 2 * t := by positivity
      linarith
    have h3 : t ≤ 2 / c * exp (c / 2 * t) := by
      have : t = 2 / c * (c / 2 * t) := by field_simp
      have h4 : 2 / c * (c / 2 * t) ≤ 2 / c * exp (c / 2 * t) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h5 : (q : ℝ) * t ≤ q * (2 / c * exp (c / 2 * t)) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have h6 : (2 * (q : ℝ) / c + 1) * exp (c / 2 * t) =
        q * (2 / c * exp (c / 2 * t)) + exp (c / 2 * t) := by ring
    linarith
  have hcomb : exp (-c * t) * exp (c / 2 * t) = exp (-(c / 2) * t) := by
    rw [← exp_add]
    congr 1
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn hdnn)]
  calc bookEnv δ t * TailIntegral123.countDensity q t
      ≤ (2 * √(2 * π) * exp (-c * t)) * ((2 * q / c + 1) * exp (c / 2 * t)) :=
        mul_le_mul henv (hdle.trans hexp2) hdnn (by positivity)
    _ = 2 * √(2 * π) * (2 * q / c + 1) * exp (-(c / 2) * t) := by
        rw [← hcomb]
        ring

private theorem sqrt_ratio_le_exp {T t : ℝ} (hT : 0 < T) (ht : T ≤ t) :
    √t / √T ≤ exp ((t - T) / (2 * T)) := by
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hT ht
  have hq : (0 : ℝ) < t / T := div_pos ht0 hT
  have h1 : log (t / T) ≤ (t - T) / T := by
    have h := log_le_sub_one_of_pos hq
    have e : t / T - 1 = (t - T) / T := by field_simp
    linarith
  have hs : √(t / T) = exp (log (t / T) / 2) := by
    calc √(t / T) = exp (log (√(t / T))) := (Real.exp_log (Real.sqrt_pos.mpr hq)).symm
      _ = exp (log (t / T) / 2) := by rw [Real.log_sqrt hq.le]
  rw [← Real.sqrt_div ht0.le, hs]
  apply exp_le_exp.mpr
  have e2 : (t - T) / T / 2 = (t - T) / (2 * T) := by field_simp
  linarith

/-- PROVED. The `min 1 (√t / (2 π abs delta))` of the book's display 16.34 grows at most like
`e^((t-T)/(2T))`, for `0 < T ≤ t` and `d > 0`. -/
private theorem f2_ratio_le (d : ℝ) (hd : 0 < d) {T t : ℝ} (hT : 0 < T) (ht : T ≤ t) :
    min 1 (√t / (2 * π * d)) ≤ min 1 (√T / (2 * π * d)) * exp ((t - T) / (2 * T)) := by
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hT ht
  have hkey : √t / √T ≤ exp ((t - T) / (2 * T)) := sqrt_ratio_le_exp hT ht
  have hexp : (1 : ℝ) ≤ exp ((t - T) / (2 * T)) := one_le_exp (by positivity)
  by_cases hb : √t / (2 * π * d) ≤ 1
  · rw [min_eq_right hb]
    by_cases hc : √T / (2 * π * d) ≤ 1
    · rw [min_eq_right hc]
      have e : √t / (2 * π * d) = (√T / (2 * π * d)) * (√t / √T) := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left hkey (by positivity)
    · rw [min_eq_left (le_of_lt (not_le.mp hc))]
      calc √t / (2 * π * d) ≤ 1 := hb
        _ ≤ 1 * exp ((t - T) / (2 * T)) := by rw [one_mul]; exact hexp
  · rw [min_eq_left (le_of_lt (not_le.mp hb))]
    by_cases hc : √T / (2 * π * d) ≤ 1
    · rw [min_eq_right hc]
      have hge : √t / (2 * π * d) ≤ (√T / (2 * π * d)) * exp ((t - T) / (2 * T)) := by
        have e : (√T / (2 * π * d)) * (√t / √T) = √t / (2 * π * d) := by field_simp
        calc √t / (2 * π * d) = (√T / (2 * π * d)) * (√t / √T) := e.symm
          _ ≤ (√T / (2 * π * d)) * exp ((t - T) / (2 * T)) :=
              mul_le_mul_of_nonneg_left hkey (by positivity)
      linarith [not_le.mp hb]
    · rw [min_eq_left (le_of_lt (not_le.mp hc))]
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ 1 * exp ((t - T) / (2 * T)) := by
            exact mul_le_mul_of_nonneg_left hexp zero_le_one

/-- PROVED. `min 1 (√u / (2 π abs delta)) = 1` for `u ≥ (2 π abs delta)²`: the decreasing clause
of Lemma 16.14 has no effect above `(2 π abs delta)²`. -/
private theorem min_eq_one_of_ge {δ u : ℝ} (hδ : δ ≠ 0) (hu : (2 * π * |δ|) ^ 2 ≤ u) :
    min 1 (√u / (2 * π * |δ|)) = 1 := by
  have hd : (0 : ℝ) < 2 * π * |δ| := by positivity
  have h1 : 2 * π * |δ| ≤ √u := by
    have h2 : (2 * π * |δ|) = √((2 * π * |δ|) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    rw [h2]
    exact Real.sqrt_le_sqrt hu
  exact min_eq_left ((one_le_div hd).mpr h1)

/-- PROVED. Book Part IV, Lemma 16.14, pages 438 and 439, in the integrated form used there:
`g(t) = E(t/(πδ)²) t` lies above its tangent line at `T`,
`arccos(1/υ(T/(πδ)²))/2 (t - T) ≤ g(t) - g(T)`, from `rE_tangent_hc`. -/
private theorem E_mul_tangent (δ T t : ℝ) (hδ : δ ≠ 0) (hT : 0 < T) (ht : T ≤ t) :
    arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 * (t - T) ≤
      BookE.E (t / (π * δ) ^ 2) * t - BookE.E (T / (π * δ) ^ 2) * T := by
  have hp : (0 : ℝ) < (π * δ) ^ 2 := by positivity
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hT ht
  have hr1 : 0 < T / (π * δ) ^ 2 := by positivity
  have hr2 : T / (π * δ) ^ 2 ≤ t / (π * δ) ^ 2 :=
    div_le_div_of_nonneg_right ht hp.le
  have h := rE_tangent_hc (r1 := T / (π * δ) ^ 2) (r2 := t / (π * δ) ^ 2) hr1 hr2
  have hm := mul_le_mul_of_nonneg_left h hp.le
  have e1 : (π * δ) ^ 2 * (t / (π * δ) ^ 2 - T / (π * δ) ^ 2) = t - T := by field_simp
  have e2 : (π * δ) ^ 2 * (t / (π * δ) ^ 2 * BookE.E (t / (π * δ) ^ 2) -
      T / (π * δ) ^ 2 * BookE.E (T / (π * δ) ^ 2)) =
      BookE.E (t / (π * δ) ^ 2) * t - BookE.E (T / (π * δ) ^ 2) * T := by
    field_simp
  have hm1 : (π * δ) ^ 2 * (arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 *
      (t / (π * δ) ^ 2 - T / (π * δ) ^ 2)) =
      arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 * (t - T) := by
    rw [← mul_assoc, mul_comm ((π * δ) ^ 2) (arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2), mul_assoc, e1]
  rw [hm1, e2] at hm
  exact hm

/-- PROVED. Book Part IV, Lemma 16.14, display 16.34: the majorant `phi = bookEnv δ` obeys
`phi t ≤ phi T e^(-R (t - T))` for `t ≥ T`, with the rate `R` of Lemma 16.12,
`R = arccos(1/υ(T/(πδ)²))/2` above `(2πδ)²` and minus `1/(2T)` below it. Above `(2πδ)²` the
`min` is `1` on all of `[T, oo)` and the rate is the tangent line `E_mul_tangent`; below it the
extra `√t` of the `min` is absorbed by `f2_ratio_le`, which leaves exactly `1/(2T)`. -/
private theorem bookEnv_le_majorant (δ T R : ℝ) (hδ : δ ≠ 0) (hT : 0 < T)
    (hR : R = arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 -
      (if T < (2 * π * δ) ^ 2 then 1 / (2 * T) else 0))
    {t : ℝ} (ht : T ≤ t) :
    bookEnv δ t ≤ bookEnv δ T * exp (-R * (t - T)) := by
  have ht0 : 0 < t := lt_of_lt_of_le hT ht
  have hd0 : 0 < |δ| := abs_pos.mpr hδ
  have hsq : (2 * π * δ) ^ 2 = (2 * π * |δ|) ^ 2 := by
    have h : δ ^ 2 = |δ| ^ 2 := (sq_abs δ).symm
    calc (2 * π * δ) ^ 2 = (2 * π) ^ 2 * δ ^ 2 := by ring
      _ = (2 * π) ^ 2 * |δ| ^ 2 := by rw [h]
      _ = (2 * π * |δ|) ^ 2 := by ring
  have htan := E_mul_tangent δ T t hδ hT ht
  have hf1 : 1 + 5.6 / t ≤ 1 + 5.6 / T := by
    have h : 5.6 / t ≤ 5.6 / T := div_le_div_of_nonneg_left (by norm_num) hT ht
    linarith
  have hC : exp (-BookE.E (t / (π * δ) ^ 2) * t) ≤
      exp (-BookE.E (T / (π * δ) ^ 2) * T) *
        exp (-(arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2) * (t - T)) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    nlinarith [htan]
  have hA1 : (0 : ℝ) ≤ 1 + 5.6 / T := by positivity
  have hB0 : (0 : ℝ) ≤ √(2 * π) := by positivity
  have hC0 : (0 : ℝ) ≤ exp (-BookE.E (t / (π * δ) ^ 2) * t) := (exp_pos _).le
  by_cases hcase : T < (2 * π * δ) ^ 2
  · have hRT : R = arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 - 1 / (2 * T) := by
      rw [hR, if_pos hcase]
    have hf2 : min 1 (√t / (2 * π * |δ|)) ≤
        min 1 (√T / (2 * π * |δ|)) * exp ((t - T) / (2 * T)) := f2_ratio_le |δ| hd0 hT ht
    have hB : √(2 * π) * min 1 (√t / (2 * π * |δ|)) ≤
        √(2 * π) * (min 1 (√T / (2 * π * |δ|)) * exp ((t - T) / (2 * T))) :=
      mul_le_mul_of_nonneg_left hf2 hB0
    have hB1 : (0 : ℝ) ≤ √(2 * π) * min 1 (√t / (2 * π * |δ|)) := by positivity
    have hR1 : (0 : ℝ) ≤ (1 + 5.6 / T) * (√(2 * π) *
        (min 1 (√T / (2 * π * |δ|)) * exp ((t - T) / (2 * T)))) := by positivity
    calc bookEnv δ t
        = (1 + 5.6 / t) * (√(2 * π) * min 1 (√t / (2 * π * |δ|))) *
            exp (-BookE.E (t / (π * δ) ^ 2) * t) := rfl
      _ ≤ (1 + 5.6 / T) * (√(2 * π) *
              (min 1 (√T / (2 * π * |δ|)) * exp ((t - T) / (2 * T)))) *
            (exp (-BookE.E (T / (π * δ) ^ 2) * T) *
              exp (-(arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2) * (t - T))) :=
          mul_le_mul (mul_le_mul hf1 hB hB1 hA1) hC hC0 hR1
      _ = bookEnv δ T * exp ((t - T) / (2 * T)) *
            exp (-(arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2) * (t - T)) := by
          unfold bookEnv
          ring
      _ = bookEnv δ T * exp (-R * (t - T)) := by
          rw [hRT, mul_assoc (bookEnv δ T), ← exp_add]
          rw [show (t - T) / (2 * T) +
                -(arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2) * (t - T) =
              -(arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 - 1 / (2 * T)) * (t - T) by ring]
  · have hRT : R = arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 := by
      rw [hR, if_neg hcase]
      simp
    have hτT : (2 * π * |δ|) ^ 2 ≤ T := by rw [← hsq]; exact not_lt.mp hcase
    have hminT : min 1 (√T / (2 * π * |δ|)) = 1 := min_eq_one_of_ge hδ hτT
    have hmint : min 1 (√t / (2 * π * |δ|)) = 1 := min_eq_one_of_ge hδ (le_trans hτT ht)
    have hB : √(2 * π) * min 1 (√t / (2 * π * |δ|)) ≤ √(2 * π) * min 1 (√T / (2 * π * |δ|)) := by
      rw [hmint, hminT]
    have hB1 : (0 : ℝ) ≤ √(2 * π) * min 1 (√t / (2 * π * |δ|)) := by positivity
    have hR1 : (0 : ℝ) ≤ (1 + 5.6 / T) * (√(2 * π) * min 1 (√T / (2 * π * |δ|))) := by positivity
    calc bookEnv δ t
        = (1 + 5.6 / t) * (√(2 * π) * min 1 (√t / (2 * π * |δ|))) *
            exp (-BookE.E (t / (π * δ) ^ 2) * t) := rfl
      _ ≤ (1 + 5.6 / T) * (√(2 * π) * min 1 (√T / (2 * π * |δ|))) *
            (exp (-BookE.E (T / (π * δ) ^ 2) * T) *
              exp (-(arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2) * (t - T))) :=
          mul_le_mul (mul_le_mul hf1 hB hB1 hA1) hC hC0 hR1
      _ = bookEnv δ T * exp (-(arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2) * (t - T)) := by
          unfold bookEnv
          ring
      _ = bookEnv δ T * exp (-R * (t - T)) := by
          rw [hRT]

/-- PROVED. Book Part IV, page 438: the density `log(qt/2π)/2π + 1/(4t)` of display 4.35 is at
most its value at `T` plus the linear growth of the logarithm, for `t ≥ T > 0`. -/
private theorem countDensity_le_majorant (q : ℕ) [NeZero q] {T t : ℝ} (hT : 0 < T) (ht : T ≤ t) :
    TailIntegral123.countDensity q t ≤
      (1 / (2 * π)) * (log (q * T / (2 * π)) + (t - T) / T) + 1 / (4 * T) := by
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hT ht
  have hq : (0 : ℝ) < (q : ℝ) := by
    have h := NeZero.pos q
    exact_mod_cast h
  have h1 : log (q * t / (2 * π)) ≤ log (q * T / (2 * π)) + (t - T) / T := by
    have hsplit : log (q * t / (2 * π)) = log (q * T / (2 * π)) + log (t / T) := by
      rw [← log_mul (ne_of_gt (by positivity : (0 : ℝ) < q * T / (2 * π)))
        (ne_of_gt (by positivity : (0 : ℝ) < t / T))]
      congr 1
      field_simp [ne_of_gt hT]
    rw [hsplit]
    have h2 : log (t / T) ≤ (t - T) / T := by
      have h3 := log_le_sub_one_of_pos (show (0 : ℝ) < t / T by positivity)
      have e : t / T - 1 = (t - T) / T := by field_simp [ne_of_gt hT]
      linarith
    linarith
  have h4 : 1 / (4 * t) ≤ 1 / (4 * T) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith
  have h5 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / (2 * π) by positivity)
  unfold TailIntegral123.countDensity
  linarith

/-- PROVED. The majorant `phi = bookEnv δ` is positive above `0`. -/
private theorem bookEnv_pos_s16 (δ : ℝ) (hδ : δ ≠ 0) {t : ℝ} (ht : 0 < t) :
    0 < bookEnv δ t := by
  unfold bookEnv
  have h1 : (0 : ℝ) < 1 + 5.6 / t := by positivity
  have hmin : (0 : ℝ) < min 1 (√t / (2 * π * |δ|)) :=
    lt_min zero_lt_one
      (div_pos (Real.sqrt_pos.mpr ht) (mul_pos (by positivity) (abs_pos.mpr hδ)))
  have h2 : (0 : ℝ) < √(2 * π) * min 1 (√t / (2 * π * |δ|)) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) hmin
  exact mul_pos (mul_pos h1 h2) (exp_pos _)

/-- PROVED. The rate `R` of book Lemma 16.12 is positive under the hypotheses of Lemma 4.5:
above `(2πδ)²` it is `arccos(1/υ)/2`, and below it the `1/(2T)` of the growing `sqrt` of the
`min` is beaten by `arccos(1/υ)/2 ≥ r/32`, from `r T > 16 π²`. -/
private theorem rate_pos (δ T : ℝ) (hδ : δ ≠ 0) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    0 < arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 -
      (if T < (2 * π * δ) ^ 2 then 1 / (2 * T) else 0) := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hT4 : 4 * π ^ 2 * |δ| ≤ T := (le_max_left _ _).trans hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hd0 : (0 : ℝ) < |δ| := abs_pos.mpr hδ
  have hp : (0 : ℝ) < (π * δ) ^ 2 := by positivity
  have hr : (0 : ℝ) < T / (π * δ) ^ 2 := div_pos hT0 hp
  have hrge : 4 / |δ| ≤ T / (π * δ) ^ 2 := by
    rw [div_le_div_iff₀ hd0 hp]
    have h : |δ| ^ 2 = δ ^ 2 := sq_abs δ
    nlinarith [hT4, hd0, h, pi_pos, mul_pos pi_pos hd0]
  have hrT : (16 : ℝ) < T / (π * δ) ^ 2 * T := by
    have h1 : 4 / |δ| * (4 * π ^ 2 * |δ|) ≤ T / (π * δ) ^ 2 * T :=
      mul_le_mul hrge hT4 (by positivity) (by positivity)
    have h2 : 4 / |δ| * (4 * π ^ 2 * |δ|) = 16 * π ^ 2 := by
      rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt hd0)]
      ring
    have h3 : (16 : ℝ) < 16 * π ^ 2 := by nlinarith [pi_gt_three]
    linarith
  by_cases hcase : T < (2 * π * δ) ^ 2
  · rw [if_pos hcase]
    have hr4 : T / (π * δ) ^ 2 ≤ 4 := by
      rw [div_le_iff₀ hp]
      have h : (2 * π * δ) ^ 2 = 4 * (π * δ) ^ 2 := by ring
      rw [h] at hcase
      linarith
    have hlow := arccos_ups_lower_hc hr hr4
    have hkey : 1 / (2 * T) < T / (π * δ) ^ 2 / 32 := by
      rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * T) (by norm_num : (0 : ℝ) < 32)]
      nlinarith [hrT]
    linarith
  · rw [if_neg hcase]
    have hu : 1 < BookE.ups (T / (π * δ) ^ 2) := ups_gt_one_hc hr
    have h1 : 1 / BookE.ups (T / (π * δ) ^ 2) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have h2 : 0 < arccos (1 / BookE.ups (T / (π * δ) ^ 2)) := by
      rw [Real.arccos_pos]
      linarith
    linarith

-- END TRANSPLANTED HELPERS

-- BEGIN THIS CHAT'S LEMMAS (private helpers for `bookEnv_integral_le`)

/-- PROVED. `1 + x ≤ 1/(1 - x)` for `0 ≤ x < 1`. -/
private theorem one_add_le_one_div_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    1 + x ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- PROVED. The comparison of the rates of book Lemma 16.12 that the sharp form of display 4.35
needs: for `R1, L, T > 0` and `R = R1 - 1/(T L)` positive, `L/R1 + 1/(T R1²) ≤ L/R`. This is
`1/(1 - x) ≥ 1 + x` at `x = 1/(T L R1)`, and it is exactly what turns the exact integrals
`∫ e^(-R1 s) = 1/R1` and `∫ s e^(-R1 s) = 1/R1²` over `(T, oo)` into the book's single `L/R`. -/
private theorem rate_recip_le {R1 R L T : ℝ} (hR1 : 0 < R1) (hL : 0 < L) (hT : 0 < T)
    (hR : R = R1 - 1 / (T * L)) (hx : 0 < R) :
    L / R1 + 1 / (T * R1 ^ 2) ≤ L / R := by
  have hTL : 0 < T * L := mul_pos hT hL
  have hTLR : 0 < T * L * R1 := by positivity
  set x : ℝ := 1 / (T * L * R1) with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hxform : R = R1 * (1 - x) := by
    rw [hR, hxdef]
    field_simp
  have hxlt : x < 1 := by
    rw [hxform] at hx
    nlinarith
  have hkey : 1 + x ≤ 1 / (1 - x) := one_add_le_one_div_one_sub hx0 hxlt
  have hpos : 0 ≤ L / R1 := le_of_lt (div_pos hL hR1)
  have h1 : L / R1 + 1 / (T * R1 ^ 2) = (L / R1) * (1 + x) := by
    rw [hxdef]
    field_simp
  have h2 : L / R = (L / R1) * (1 / (1 - x)) := by
    rw [hxform]
    field_simp
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left hkey hpos

/-- PROVED. `exp (-R (t - T))` tends to `0` at `+∞` for `R > 0`. -/
private theorem tendsto_exp_shift {R T : ℝ} (hR : 0 < R) :
    Filter.Tendsto (fun t : ℝ => exp (-R * (t - T))) Filter.atTop (nhds 0) := by
  have hb : Filter.Tendsto (fun t : ℝ => exp (-R * t)) Filter.atTop (nhds 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 R hR
    simpa using h
  have h2 : Filter.Tendsto (fun t : ℝ => exp (R * T) * exp (-R * t)) Filter.atTop (nhds 0) := by
    have h := hb.const_mul (exp (R * T))
    simpa using h
  refine h2.congr' ?_
  filter_upwards with t
  rw [← exp_add]
  congr 1
  ring

/-- PROVED. `(t - T) exp (-R (t - T))` tends to `0` at `+∞` for `R > 0`. -/
private theorem tendsto_mul_exp_shift {R T : ℝ} (hR : 0 < R) :
    Filter.Tendsto (fun t : ℝ => (t - T) * exp (-R * (t - T))) Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun t : ℝ => exp (-R * t)) Filter.atTop (nhds 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 R hR
    simpa using h
  have hlin : Filter.Tendsto (fun t : ℝ => t * exp (-R * t)) Filter.atTop (nhds 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 R hR
    simpa using h
  have h2 : Filter.Tendsto (fun t : ℝ => (t - T) * exp (-R * t)) Filter.atTop (nhds 0) := by
    have h := hlin.sub (hexp.const_mul T)
    have h0 : (0 : ℝ) - T * 0 = 0 := by ring
    rw [h0] at h
    refine h.congr' ?_
    filter_upwards with t
    ring
  have h3 : Filter.Tendsto (fun t : ℝ => exp (R * T) * ((t - T) * exp (-R * t)))
      Filter.atTop (nhds 0) := by
    have h := h2.const_mul (exp (R * T))
    simpa using h
  refine h3.congr' ?_
  filter_upwards with t
  have e : exp (R * T) * exp (-R * t) = exp (-R * (t - T)) := by
    rw [← exp_add]
    congr 1
    ring
  calc exp (R * T) * ((t - T) * exp (-R * t)) = (t - T) * (exp (R * T) * exp (-R * t)) := by
        ring
    _ = (t - T) * exp (-R * (t - T)) := by rw [e]

/-- PROVED. `∫_{(T, oo)} e^{-R (t - T)} = 1/R` and the integrand is integrable, for `R > 0`. -/
private theorem exp_shift_Ioi {R T : ℝ} (hR : 0 < R) :
    IntegrableOn (fun t : ℝ => exp (-R * (t - T))) (Set.Ioi T) ∧
      (∫ t in Set.Ioi T, exp (-R * (t - T))) = 1 / R := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -(exp (-R * (t - T)) / R))
      (exp (-R * (x - T))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -R * (t - T)) (-R) x := by
      have h := ((hasDerivAt_id x).sub_const T).const_mul (-R)
      simpa using h
    have h2 : HasDerivAt (fun t : ℝ => exp (-R * (t - T))) (exp (-R * (x - T)) * (-R)) x :=
      h1.exp
    have h3 : HasDerivAt (fun t : ℝ => exp (-R * (t - T)) / R)
        (exp (-R * (x - T)) * (-R) / R) x := h2.div_const R
    have h4 : HasDerivAt (fun t : ℝ => -(exp (-R * (t - T)) / R))
        (-(exp (-R * (x - T)) * (-R) / R)) x := h3.neg
    refine HasDerivAt.congr_deriv h4 ?_
    field_simp
  have hcont : ContinuousWithinAt (fun t : ℝ => -(exp (-R * (t - T)) / R)) (Set.Ici T) T :=
    (hderiv T).continuousAt.continuousWithinAt
  have hderivI : ∀ x ∈ Set.Ioi T, HasDerivAt (fun t : ℝ => -(exp (-R * (t - T)) / R))
      (exp (-R * (x - T))) x := fun x _ => hderiv x
  have hpos : ∀ x ∈ Set.Ioi T, 0 ≤ exp (-R * (x - T)) := fun x _ => (exp_pos _).le
  have htend : Filter.Tendsto (fun t : ℝ => -(exp (-R * (t - T)) / R)) Filter.atTop (nhds 0) := by
    have h := (tendsto_exp_shift (T := T) hR).div_const R
    have h0 : (0 : ℝ) / R = 0 := by ring
    rw [h0] at h
    have h' := h.neg
    have h1 : (-0 : ℝ) = 0 := by ring
    rw [h1] at h'
    refine h'.congr' ?_
    filter_upwards with t
    ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderivI hpos htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderivI hpos htend]
  have key : (0 : ℝ) - -(exp (-R * (T - T)) / R) = 1 / R := by
    rw [show -R * (T - T) = 0 by ring, exp_zero]
    ring
  rw [key]

/-- PROVED. `∫_{(T, oo)} (t - T) e^{-R (t - T)} = 1/R²` and the integrand is integrable, for
`R > 0`; one integration by parts, as in book Lemma 16.12. -/
private theorem mul_exp_shift_Ioi {R T : ℝ} (hR : 0 < R) :
    IntegrableOn (fun t : ℝ => (t - T) * exp (-R * (t - T))) (Set.Ioi T) ∧
      (∫ t in Set.Ioi T, (t - T) * exp (-R * (t - T))) = 1 / R ^ 2 := by
  have hR0 : R ≠ 0 := hR.ne'
  have hE : ∀ x : ℝ, HasDerivAt (fun t : ℝ => exp (-R * (t - T))) (exp (-R * (x - T)) * (-R)) x := by
    intro x
    have h := (((hasDerivAt_id x).sub_const T).const_mul (-R)).exp
    simpa using h
  have hderiv : ∀ x : ℝ, HasDerivAt
      (fun t : ℝ => -((t - T) / R * exp (-R * (t - T))) - exp (-R * (t - T)) / R ^ 2)
      ((x - T) * exp (-R * (x - T))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => (t - T) / R) (1 / R) x := by
      have h := ((hasDerivAt_id x).sub_const T).div_const R
      simpa using h
    have h2 := h1.mul (hE x)
    have h3 := (hE x).div_const (R ^ 2)
    have h4 := h2.neg.sub h3
    refine HasDerivAt.congr_deriv h4 ?_
    field_simp
    ring
  have hcont : ContinuousWithinAt
      (fun t : ℝ => -((t - T) / R * exp (-R * (t - T))) - exp (-R * (t - T)) / R ^ 2)
      (Set.Ici T) T := (hderiv T).continuousAt.continuousWithinAt
  have hderivI : ∀ x ∈ Set.Ioi T, HasDerivAt
      (fun t : ℝ => -((t - T) / R * exp (-R * (t - T))) - exp (-R * (t - T)) / R ^ 2)
      ((x - T) * exp (-R * (x - T))) x := fun x _ => hderiv x
  have hpos : ∀ x ∈ Set.Ioi T, 0 ≤ (x - T) * exp (-R * (x - T)) := by
    intro x hx
    have hxT : T < x := hx
    have h0 : 0 ≤ x - T := by linarith
    exact mul_nonneg h0 (exp_pos _).le
  have htend : Filter.Tendsto
      (fun t : ℝ => -((t - T) / R * exp (-R * (t - T))) - exp (-R * (t - T)) / R ^ 2)
      Filter.atTop (nhds 0) := by
    have h1 := (tendsto_mul_exp_shift (T := T) hR).div_const R
    have h2 := (tendsto_exp_shift (T := T) hR).div_const (R ^ 2)
    have h := h1.neg.sub h2
    have h0 : (-(0 / R)) - 0 / R ^ 2 = 0 := by ring
    rw [h0] at h
    refine h.congr' ?_
    filter_upwards with t
    ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderivI hpos htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderivI hpos htend]
  have e2 : exp (-R * (T - T)) = 1 := by
    rw [show -R * (T - T) = 0 by ring, exp_zero]
  rw [e2, show T - T = 0 by ring]
  ring

/-- LEAF: book Part IV, Lemma 16.14, pages 437 to 439, at c = 0 and c0 = 5.6, in the sharp form
that Lemma 16.12 gives before the rates are rounded: the integral of phi against the density
log(q t / 2 pi) / 2 pi + 1/(4t) over (T, oo) is at most
phi(T) (log(q T / 2 pi) / (2 pi R) + 1 / (4 T R1)). HARD.
Route: Lemma 16.12 with f1 = sqrt(2 pi)(1 + c0/t), then with f1 divided by t; log f2 concave;
g convex by book Lemma 15.23. Numerics: left over right between 0.975 and 1 on 7245 points,
the bound is sharp as T grows; six points rechecked with 40 digits, largest 0.99999992. -/
theorem bookEnv_integral_le (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity q t) ≤
      bookEnv δ T * (log (q * T / (2 * π)) / (2 * π * rateMain q δ T) +
        1 / (4 * T * rateInv δ T)) := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hT4 : 4 * π ^ 2 * |δ| ≤ T := (le_max_left _ _).trans hT
  have hT40 : 40 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hpi0 : 0 < π := pi_pos
  have hpi3 : 3 < π := pi_gt_three
  have hpi4 : π < 4 := pi_lt_four
  -- the logarithm is at least 2
  have hL2 : 2 ≤ log (q * T / (2 * π)) := by
    have harg : (25 / 2 : ℝ) ≤ q * T / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hexp2 : Real.exp 2 ≤ 25 / 2 := by
      have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have h2 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h3 := Real.exp_pos 1
      rw [h1]
      nlinarith
    calc (2 : ℝ) = Real.log (Real.exp 2) := by rw [Real.log_exp]
      _ ≤ Real.log (q * T / (2 * π)) := Real.log_le_log (Real.exp_pos 2) (hexp2.trans harg)
  have hL0 : 0 < log (q * T / (2 * π)) := by linarith
  -- the rate R1 = rateInv is positive (transplanted `rate_pos`)
  have hR1pos : 0 < rateInv δ T := rate_pos δ T hδ hT
  have hR1eq : rateInv δ T = arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 -
      (if T < (2 * π * δ) ^ 2 then 1 / (2 * T) else 0) := rfl
  -- the numeric estimate T log(qT/2pi) R1 > 1
  have hTLR1 : 1 < T * log (q * T / (2 * π)) * rateInv δ T := by
    have hp : 0 < (π * δ) ^ 2 := by positivity
    set r : ℝ := T / (π * δ) ^ 2 with hr
    have hr0 : 0 < r := div_pos hT0 hp
    have hTr : T * r = T ^ 2 / (π * δ) ^ 2 := by
      rw [hr]
      field_simp
    have hT2 : 16 * π ^ 2 * (π * δ) ^ 2 ≤ T ^ 2 := by
      have h1 : (4 * π ^ 2 * |δ|) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hT4 2
      have e : (4 * π ^ 2 * |δ|) ^ 2 = 16 * π ^ 2 * (π * δ) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]
        ring
      linarith
    by_cases hcase : T < (2 * π * δ) ^ 2
    · rw [hR1eq, if_pos hcase]
      have hr4 : r ≤ 4 := by
        have h : (2 * π * δ) ^ 2 = 4 * (π * δ) ^ 2 := by ring
        rw [hr, div_le_iff₀ hp]
        linarith
      have hlow := arccos_ups_lower_hc hr0 hr4
      have hTr16 : 16 * π ^ 2 ≤ T * r := by
        rw [hTr, le_div_iff₀ hp]
        linarith
      have hstep : 4 ≤ T * r / 32 - 1 / 2 := by
        have h : (16 * π ^ 2) / 32 - 1 / 2 = π ^ 2 / 2 - 1 / 2 := by ring
        nlinarith
      have hmain : T * (arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 - 1 / (2 * T)) ≥ 4 := by
        have h1 : T * (r / 32 - 1 / (2 * T)) ≤
            T * (arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 - 1 / (2 * T)) := by
          refine mul_le_mul_of_nonneg_left ?_ hT0.le
          nlinarith
        have e : T * (r / 32 - 1 / (2 * T)) = T * r / 32 - 1 / 2 := by
          field_simp
        rw [e] at h1
        linarith
      have hLge2 : 2 ≤ log (q * T / (2 * π)) := hL2
      nlinarith
    · rw [hR1eq, if_neg hcase]
      have hge : (2 * π * δ) ^ 2 ≤ T := not_lt.mp hcase
      have hr4 : 4 ≤ r := by
        have h : (2 * π * δ) ^ 2 = 4 * (π * δ) ^ 2 := by ring
        rw [hr, le_div_iff₀ hp]
        linarith
      have hup2 : Real.sqrt 2 ≤ BookE.ups r := by
        have h16 : (16 : ℝ) ≤ 1 + r ^ 2 := by nlinarith
        have hs : 4 ≤ Real.sqrt (1 + r ^ 2) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
          exact Real.sqrt_le_sqrt (by linarith)
        unfold BookE.ups
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt 2)]
        apply Real.sqrt_le_sqrt
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      have hu0 : 0 < BookE.ups r := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hup2
      have hinv : 1 / BookE.ups r ≤ Real.sqrt 2 / 2 := by
        have h1 : 1 / BookE.ups r ≤ 1 / Real.sqrt 2 :=
          one_div_le_one_div_of_le (by positivity) hup2
        have h2 : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
          rw [div_eq_div_iff (by positivity) (by norm_num), one_mul,
            Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      have hcos : Real.arccos (Real.sqrt 2 / 2) = π / 4 := by
        rw [← Real.cos_pi_div_four, Real.arccos_cos (by positivity) (by linarith)]
      have hlow : π / 4 ≤ Real.arccos (1 / BookE.ups r) := by
        calc π / 4 = Real.arccos (Real.sqrt 2 / 2) := hcos.symm
          _ ≤ Real.arccos (1 / BookE.ups r) := Real.arccos_le_arccos hinv
      have hR1ge : π / 8 ≤ arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2 := by
        rw [hr] at hlow
        linarith
      have hTL : 200 ≤ T * log (q * T / (2 * π)) := by nlinarith
      nlinarith
  -- the main rate R = rateMain is positive
  have hRmain : rateMain q δ T =
      rateInv δ T - 1 / (T * log (q * T / (2 * π))) := rfl
  have hRpos : 0 < rateMain q δ T := by
    rw [hRmain]
    have h1 : 1 / (T * log (q * T / (2 * π))) < rateInv δ T := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  -- the elementary integrals over (T, oo)
  obtain ⟨hI1int, hI1val⟩ := exp_shift_Ioi (T := T) hR1pos
  obtain ⟨hI2int, hI2val⟩ := mul_exp_shift_Ioi (T := T) hR1pos
  -- the three pieces of the majorant
  set FA : ℝ → ℝ := fun t => (bookEnv δ T * (log (q * T / (2 * π)) / (2 * π))) *
    exp (-rateInv δ T * (t - T)) with hFA
  set FB : ℝ → ℝ := fun t => (bookEnv δ T * (1 / (2 * π * T))) *
    ((t - T) * exp (-rateInv δ T * (t - T))) with hFB
  set FC : ℝ → ℝ := fun t => (bookEnv δ T * (1 / (4 * T))) *
    exp (-rateInv δ T * (t - T)) with hFC
  have hFAint : IntegrableOn FA (Set.Ioi T) := by
    have h := hI1int.const_mul (bookEnv δ T * (log (q * T / (2 * π)) / (2 * π)))
    simpa only [hFA, IntegrableOn] using h
  have hFBint : IntegrableOn FB (Set.Ioi T) := by
    have h := hI2int.const_mul (bookEnv δ T * (1 / (2 * π * T)))
    simpa only [hFB, IntegrableOn] using h
  have hFCint : IntegrableOn FC (Set.Ioi T) := by
    have h := hI1int.const_mul (bookEnv δ T * (1 / (4 * T)))
    simpa only [hFC, IntegrableOn] using h
  have hAval : (∫ t in Set.Ioi T, FA t) =
      bookEnv δ T * (log (q * T / (2 * π)) / (2 * π)) * (1 / rateInv δ T) := by
    simp only [hFA]
    rw [integral_const_mul, hI1val]
  have hBval : (∫ t in Set.Ioi T, FB t) =
      bookEnv δ T * (1 / (2 * π * T)) * (1 / rateInv δ T ^ 2) := by
    simp only [hFB]
    rw [integral_const_mul, hI2val]
  have hCval : (∫ t in Set.Ioi T, FC t) =
      bookEnv δ T * (1 / (4 * T)) * (1 / rateInv δ T) := by
    simp only [hFC]
    rw [integral_const_mul, hI1val]
  have hsplit : (fun t : ℝ => bookEnv δ T * exp (-rateInv δ T * (t - T)) *
        (log (q * T / (2 * π)) / (2 * π) + (t - T) / (2 * π * T) + 1 / (4 * T))) =
      fun t => FA t + FB t + FC t := by
    funext t
    simp only [hFA, hFB, hFC]
    ring
  have hsplit2 : (fun t : ℝ => FA t + FB t + FC t) = fun t => (FA + FB) t + FC t := rfl
  have hstep1 : (∫ t in Set.Ioi T, ((FA + FB) t + FC t)) =
      (∫ t in Set.Ioi T, (FA + FB) t) + (∫ t in Set.Ioi T, FC t) :=
    integral_add (hFAint.add hFBint) hFCint
  have hstep2 : (∫ t in Set.Ioi T, (FA + FB) t) =
      (∫ t in Set.Ioi T, FA t) + (∫ t in Set.Ioi T, FB t) :=
    integral_add hFAint hFBint
  have hCint : IntegrableOn (fun t : ℝ => bookEnv δ T * exp (-rateInv δ T * (t - T)) *
        (log (q * T / (2 * π)) / (2 * π) + (t - T) / (2 * π * T) + 1 / (4 * T)))
      (Set.Ioi T) := by
    rw [hsplit]
    exact (hFAint.add hFBint).add hFCint
  -- the pointwise bound
  have hpt : ∀ t ∈ Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity q t ≤
      bookEnv δ T * exp (-rateInv δ T * (t - T)) *
        (log (q * T / (2 * π)) / (2 * π) + (t - T) / (2 * π * T) + 1 / (4 * T)) := by
    intro t ht
    have hle : T ≤ t := ht.le
    have hmaj : bookEnv δ t ≤ bookEnv δ T * exp (-rateInv δ T * (t - T)) :=
      bookEnv_le_majorant δ T (rateInv δ T) hδ hT0 hR1eq hle
    have hden := countDensity_le_majorant q hT0 hle
    have hden' : TailIntegral123.countDensity q t ≤
        log (q * T / (2 * π)) / (2 * π) + (t - T) / (2 * π * T) + 1 / (4 * T) := by
      have e : (1 / (2 * π)) * (log (q * T / (2 * π)) + (t - T) / T) + 1 / (4 * T) =
          log (q * T / (2 * π)) / (2 * π) + (t - T) / (2 * π * T) + 1 / (4 * T) := by
        field_simp
      linarith
    have hC0 : 0 ≤ log (q * T / (2 * π)) / (2 * π) + (t - T) / (2 * π * T) + 1 / (4 * T) := by
      have h1 : 0 ≤ log (q * T / (2 * π)) / (2 * π) := by positivity
      have h2 : 0 ≤ (t - T) / (2 * π * T) := by
        apply div_nonneg _ (by positivity)
        linarith
      have h3 : 0 ≤ 1 / (4 * T) := by positivity
      linarith
    have hphi0 : 0 ≤ bookEnv δ t := (bookEnv_pos_s16 δ hδ (hT0.trans ht)).le
    calc bookEnv δ t * TailIntegral123.countDensity q t
        ≤ bookEnv δ t * (log (q * T / (2 * π)) / (2 * π) + (t - T) / (2 * π * T) + 1 / (4 * T)) :=
          mul_le_mul_of_nonneg_left hden' hphi0
      _ ≤ (bookEnv δ T * exp (-rateInv δ T * (t - T))) *
            (log (q * T / (2 * π)) / (2 * π) + (t - T) / (2 * π * T) + 1 / (4 * T)) :=
          mul_le_mul_of_nonneg_right hmaj hC0
      _ = bookEnv δ T * exp (-rateInv δ T * (t - T)) *
            (log (q * T / (2 * π)) / (2 * π) + (t - T) / (2 * π * T) + 1 / (4 * T)) := rfl
  -- integrability of the left side
  have hLint : IntegrableOn (fun t : ℝ => bookEnv δ t * TailIntegral123.countDensity q t)
      (Set.Ioi T) := by
    refine bookEnv_integrable_hc q δ T hδ (max_le ?_ hT40)
    have hpi1 : (1 : ℝ) ≤ π := by linarith
    nlinarith
  have hmono := setIntegral_mono_on hLint hCint measurableSet_Ioi hpt
  -- the value of the integral of the majorant
  have hval : (∫ t in Set.Ioi T, bookEnv δ T * exp (-rateInv δ T * (t - T)) *
        (log (q * T / (2 * π)) / (2 * π) + (t - T) / (2 * π * T) + 1 / (4 * T))) =
      bookEnv δ T * (log (q * T / (2 * π)) / (2 * π)) * (1 / rateInv δ T) +
        bookEnv δ T * (1 / (2 * π * T)) * (1 / rateInv δ T ^ 2) +
        bookEnv δ T * (1 / (4 * T)) * (1 / rateInv δ T) := by
    rw [hsplit, hsplit2, hstep1, hstep2, hAval, hBval, hCval]
  -- the sharp rate comparison
  have hcmp : bookEnv δ T * (log (q * T / (2 * π)) / (2 * π)) * (1 / rateInv δ T) +
      bookEnv δ T * (1 / (2 * π * T)) * (1 / rateInv δ T ^ 2) ≤
      bookEnv δ T * (log (q * T / (2 * π)) / (2 * π * rateMain q δ T)) := by
    have hrec := rate_recip_le hR1pos hL0 hT0 hRmain hRpos
    have hphi0 : 0 ≤ bookEnv δ T := (bookEnv_pos_s16 δ hδ hT0).le
    have hm := mul_le_mul_of_nonneg_left hrec
      (div_nonneg hphi0 (by positivity : (0 : ℝ) ≤ 2 * π))
    have e1 : (bookEnv δ T / (2 * π)) *
        (log (q * T / (2 * π)) / rateInv δ T + 1 / (T * rateInv δ T ^ 2)) =
        bookEnv δ T * (log (q * T / (2 * π)) / (2 * π)) * (1 / rateInv δ T) +
          bookEnv δ T * (1 / (2 * π * T)) * (1 / rateInv δ T ^ 2) := by
      field_simp
    have e2 : (bookEnv δ T / (2 * π)) *
        (log (q * T / (2 * π)) / rateMain q δ T) =
        bookEnv δ T * (log (q * T / (2 * π)) / (2 * π * rateMain q δ T)) := by
      field_simp
    rw [e1, e2] at hm
    exact hm
  have hfold : bookEnv δ T * (log (q * T / (2 * π)) / (2 * π * rateMain q δ T)) +
      bookEnv δ T * (1 / (4 * T)) * (1 / rateInv δ T) =
      bookEnv δ T * (log (q * T / (2 * π)) / (2 * π * rateMain q δ T) +
        1 / (4 * T * rateInv δ T)) := by
    field_simp
  calc (∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity q t)
      ≤ ∫ t in Set.Ioi T, bookEnv δ T * exp (-rateInv δ T * (t - T)) *
          (log (q * T / (2 * π)) / (2 * π) + (t - T) / (2 * π * T) + 1 / (4 * T)) := hmono
    _ = bookEnv δ T * (log (q * T / (2 * π)) / (2 * π)) * (1 / rateInv δ T) +
          bookEnv δ T * (1 / (2 * π * T)) * (1 / rateInv δ T ^ 2) +
          bookEnv δ T * (1 / (4 * T)) * (1 / rateInv δ T) := hval
    _ ≤ bookEnv δ T * (log (q * T / (2 * π)) / (2 * π * rateMain q δ T)) +
          bookEnv δ T * (1 / (4 * T)) * (1 / rateInv δ T) := by linarith
    _ = bookEnv δ T * (log (q * T / (2 * π)) / (2 * π * rateMain q δ T) +
        1 / (4 * T * rateInv δ T)) := hfold


/-- PROVED. P0014 page 41, display 4.36, from below: the exponential tail integral of display
4.35 is at least e^(-0.1598 T) log(q T / 2 pi) / (2 pi 0.1598), for T >= 100. The density is at
least log(q T / 2 pi) / 2 pi on (T, oo), and the integral of e^(-0.1598 t) over (T, oo) is
e^(-0.1598 T) / 0.1598, Mathlib `integral_exp_mul_Ioi`. -/
theorem expTail_lower (q : ℕ) [NeZero q] (T : ℝ) (hT : 100 ≤ T) :
    exp (-0.1598 * T) * log (q * T / (2 * π)) / (2 * π * 0.1598) ≤
      TailIntegral123.expTailIntegral q T := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hb : ∀ t, T ≤ t → |TailIntegral123.countDensity q t| ≤ ((q : ℝ) + 8) * t ^ 2 :=
    fun t ht => Prep1121TailRepair.countDensity_bound q (hT1.trans ht)
  have h0 := (Prep1121TailRepair.integrable_env_mul 0 hT1 _
    (Prep1121TailRepair.continuousOn_countDensity q hT1) hb).1
  have e0 : (fun t => Prep1121TailRepair.tailEnv 0 t * TailIntegral123.countDensity q t) =
      fun t => exp (-0.1598 * t) * TailIntegral123.countDensity q t := by
    funext t
    simp [Prep1121TailRepair.tailEnv]
  rw [e0] at h0
  have hD : ∀ t, T ≤ t →
      1 / (2 * π) * log (q * T / (2 * π)) ≤ TailIntegral123.countDensity q t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hmono : 1 / (2 * π) * log (q * T / (2 * π)) ≤ 1 / (2 * π) * log (q * t / (2 * π)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply log_le_log (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h4 : 0 ≤ 1 / (4 * t) := by positivity
    unfold TailIntegral123.countDensity
    linarith
  have hi := integrableOn_exp_mul_Ioi (a := -0.1598) (by norm_num) T
  have hm := setIntegral_mono_on (hi.mul_const (1 / (2 * π) * log (q * T / (2 * π)))) h0
    measurableSet_Ioi (fun t ht => mul_le_mul_of_nonneg_left (hD t ht.le) (exp_pos _).le)
  rw [integral_mul_const, integral_exp_mul_Ioi (by norm_num) T] at hm
  unfold TailIntegral123.expTailIntegral
  refine le_trans (le_of_eq ?_) hm
  ring

/-- PROVED. Transplanted from `S16GaussTail.hasDerivAt_K` (a later pass in the same folder, which
imports this file, so it cannot be imported here): the antiderivative of the Gaussian integrand,
-K(t) with K(t) = - e^(-a t^2) (1/(2 a t) - 1/(4 a^2 t^3)), has derivative
e^(-a x^2) (1 - 3/(4 a^2 x^4)) at x above 0. The function is written out as a lambda, since a new
`def` is not allowed here. -/
private theorem hasDerivAt_gaussTail {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => -(exp (-a * t ^ 2) * ((2 * a * t)⁻¹ - (4 * a ^ 2 * t ^ 3)⁻¹)))
      (exp (-a * x ^ 2) * (1 - 3 / (4 * a ^ 2 * x ^ 4))) x := by
  have h1 := ((hasDerivAt_pow 2 x).const_mul (-a)).exp
  have h2 := ((hasDerivAt_id' x).const_mul (2 * a)).inv (by positivity)
  have h3 := ((hasDerivAt_pow 3 x).const_mul (4 * a ^ 2)).inv (by positivity)
  have h := (h1.mul (h2.sub h3)).neg
  show HasDerivAt (fun t => -(exp (-a * t ^ 2) * ((2 * a * t)⁻¹ - (4 * a ^ 2 * t ^ 3)⁻¹))) _ x
  refine HasDerivAt.congr_deriv h ?_
  have hx' := hx.ne'
  have ha' := ha.ne'
  simp only [Pi.sub_apply, Pi.inv_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  field_simp
  ring

/-- PROVED. Transplanted from `S16GaussTail.K_tendsto`: the antiderivative above tends to 0. -/
private theorem tendsto_gaussTail {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto
      (fun t : ℝ => -(exp (-a * t ^ 2) * ((2 * a * t)⁻¹ - (4 * a ^ 2 * t ^ 3)⁻¹)))
      Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun t : ℝ => a * t ^ 2) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by norm_num)).const_mul_atTop ha
  have hneg : Filter.Tendsto (fun t : ℝ => -(a * t ^ 2)) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hsq
  have h1 : Filter.Tendsto (fun t : ℝ => exp (-a * t ^ 2)) Filter.atTop (nhds 0) := by
    have e : (fun t : ℝ => exp (-a * t ^ 2)) = fun t => exp (-(a * t ^ 2)) := by
      funext t
      congr 1
      ring
    rw [e]
    exact tendsto_exp_atBot.comp hneg
  have h2a : Filter.Tendsto (fun t : ℝ => (2 * a * t)⁻¹) Filter.atTop (nhds 0) :=
    Filter.Tendsto.comp tendsto_inv_atTop_zero (Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_id)
  have h2b : Filter.Tendsto (fun t : ℝ => (4 * a ^ 2 * t ^ 3)⁻¹) Filter.atTop (nhds 0) :=
    Filter.Tendsto.comp tendsto_inv_atTop_zero
      ((Filter.tendsto_pow_atTop (by norm_num)).const_mul_atTop (by positivity))
  have h := (h1.mul (h2a.sub h2b)).neg
  have h0 : -((0 : ℝ) * (0 - 0)) = 0 := by norm_num
  rw [h0] at h
  exact h

/-- PROVED. Transplanted from `S16GaussTail.gauss_tail_lower`: for a above 0, T above 0 and a T^2
at least 1, the integral of e^(-a t^2) over (T, oo) is at least
e^(-a T^2) (1 - 1/(2 a T^2)) / (2 a T), by one integration by parts. -/
private theorem gauss_tail_lower {a T : ℝ} (ha : 0 < a) (hT : 0 < T) (haT : 1 ≤ a * T ^ 2) :
    exp (-a * T ^ 2) * ((1 - 1 / (2 * a * T ^ 2)) / (2 * a * T)) ≤
      ∫ t in Set.Ioi T, exp (-a * t ^ 2) := by
  have hpos : ∀ x ∈ Set.Ioi T,
      0 ≤ exp (-a * x ^ 2) * (1 - 3 / (4 * a ^ 2 * x ^ 4)) := by
    intro x hx
    have hx0 : 0 < x := hT.trans hx
    have hTx : T ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hT.le (le_of_lt hx) 2
    have hax : 1 ≤ a * x ^ 2 := haT.trans (mul_le_mul_of_nonneg_left hTx ha.le)
    have hsq : 1 ≤ (a * x ^ 2) ^ 2 := one_le_pow₀ hax
    have h4 : 3 / (4 * a ^ 2 * x ^ 4) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    exact mul_nonneg (exp_pos _).le (by linarith)
  have hcont : ContinuousWithinAt
      (fun t : ℝ => -(exp (-a * t ^ 2) * ((2 * a * t)⁻¹ - (4 * a ^ 2 * t ^ 3)⁻¹)))
      (Set.Ici T) T :=
    (hasDerivAt_gaussTail ha hT).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ Set.Ioi T, HasDerivAt
      (fun t : ℝ => -(exp (-a * t ^ 2) * ((2 * a * t)⁻¹ - (4 * a ^ 2 * t ^ 3)⁻¹)))
      (exp (-a * x ^ 2) * (1 - 3 / (4 * a ^ 2 * x ^ 4))) x :=
    fun x hx => hasDerivAt_gaussTail ha (hT.trans hx)
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hcont hd hpos (tendsto_gaussTail ha)
  have hi := integrableOn_Ioi_deriv_of_nonneg hcont hd hpos (tendsto_gaussTail ha)
  have hg : IntegrableOn (fun t : ℝ => exp (-a * t ^ 2)) (Set.Ioi T) :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  have hle : (∫ x in Set.Ioi T, exp (-a * x ^ 2) * (1 - 3 / (4 * a ^ 2 * x ^ 4))) ≤
      ∫ t in Set.Ioi T, exp (-a * t ^ 2) := by
    apply setIntegral_mono_on hi hg measurableSet_Ioi
    intro x hx
    have hx0 : 0 < x := hT.trans hx
    have h3 : 0 ≤ 3 / (4 * a ^ 2 * x ^ 4) := by positivity
    have he := exp_pos (-a * x ^ 2)
    nlinarith
  rw [hint] at hle
  refine le_trans (le_of_eq ?_) hle
  have hT' := hT.ne'
  have ha' := ha.ne'
  field_simp
  ring

/-- LEAF: P0014 page 42, display 4.40, from below: with a = 0.1065 / (pi delta)^2, the Gaussian
tail integral is at least e^(-a T^2) log(q T / 2 pi) / (2 pi) times (1 - 1/(2 a T^2)) / (2 a T).
MEDIUM. Route: the density is at least log(q T / 2 pi) / 2 pi, and the integral of e^(-a t^2)
over (T, oo) is at least e^(-a T^2) (1 - 1/(2 a T^2)) / (2 a T) by one integration by parts.
Numerics: left over right at most 0.99993. -/
theorem gaussTail_lower (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    exp (-(0.1065 / (π * δ) ^ 2) * T ^ 2) * (log (q * T / (2 * π)) / (2 * π)) *
        ((1 - 1 / (2 * (0.1065 / (π * δ) ^ 2) * T ^ 2)) / (2 * (0.1065 / (π * δ) ^ 2) * T)) ≤
      TailIntegral123.gaussianTailIntegral q δ T := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hTδ : 4 * π ^ 2 * |δ| ≤ T := (le_max_left _ _).trans hT
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hpd : 0 < (π * δ) ^ 2 := by positivity
  set a : ℝ := 0.1065 / (π * δ) ^ 2 with ha_def
  have ha : 0 < a := by positivity
  have haT : 1 ≤ a * T ^ 2 := by
    have h16 : (4 * π ^ 2 * |δ|) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hTδ 2
    have e16 : (4 * π ^ 2 * |δ|) ^ 2 = 16 * π ^ 2 * (π * δ) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
      ring
    have hpi : (9 : ℝ) ≤ π ^ 2 := by
      have := pi_gt_three
      nlinarith
    have h1 : (π * δ) ^ 2 ≤ 0.1065 * T ^ 2 := by nlinarith
    rw [ha_def, div_mul_eq_mul_div, le_div_iff₀ hpd]
    linarith
  have hm0 : 0 ≤ log (q * T / (2 * π)) / (2 * π) := by
    have h1 : (1 : ℝ) ≤ q * T / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]
      have := pi_le_four
      nlinarith
    exact div_nonneg (log_nonneg h1) (by positivity)
  have hD : ∀ t, T ≤ t →
      log (q * T / (2 * π)) / (2 * π) ≤ TailIntegral123.countDensity q t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hmono : log (q * T / (2 * π)) ≤ log (q * t / (2 * π)) := by
      apply log_le_log (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left ht (by linarith)
    have h4 : 0 ≤ 1 / (4 * t) := by positivity
    have e : log (q * t / (2 * π)) / (2 * π) = 1 / (2 * π) * log (q * t / (2 * π)) := by ring
    have hdiv : log (q * T / (2 * π)) / (2 * π) ≤ log (q * t / (2 * π)) / (2 * π) :=
      div_le_div_of_nonneg_right hmono (by positivity)
    unfold TailIntegral123.countDensity
    linarith
  have hb : ∀ t, T ≤ t → |TailIntegral123.countDensity q t| ≤ ((q : ℝ) + 8) * t ^ 2 :=
    fun t ht => Prep1121TailRepair.countDensity_bound q (hT1.trans ht)
  have h0 := (Prep1121TailRepair.integrable_env_mul 0 hT1 _ 
    (Prep1121TailRepair.continuousOn_countDensity q hT1) hb).1
  have hδI := (Prep1121TailRepair.integrable_env_mul δ hT1 _ 
    (Prep1121TailRepair.continuousOn_countDensity q hT1) hb).1
  have hgD : IntegrableOn (fun t => exp (-0.1065 * (t / (π * |δ|)) ^ 2) *
      TailIntegral123.countDensity q t) (Set.Ioi T) := by
    have := hδI.sub h0
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, Prep1121TailRepair.tailEnv, hδ, ite_false, ite_true]
    ring
  have hexp : ∀ t : ℝ, exp (-0.1065 * (t / (π * |δ|)) ^ 2) = exp (-a * t ^ 2) := by
    intro t
    congr 1
    rw [ha_def, div_pow, mul_pow, sq_abs, mul_pow]
    ring
  have hg : IntegrableOn (fun t : ℝ => exp (-a * t ^ 2)) (Set.Ioi T) :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  have hmono : (∫ t in Set.Ioi T, exp (-a * t ^ 2) * (log (q * T / (2 * π)) / (2 * π))) ≤
      ∫ t in Set.Ioi T, exp (-0.1065 * (t / (π * |δ|)) ^ 2) *
        TailIntegral123.countDensity q t := by
    apply setIntegral_mono_on (hg.mul_const _) hgD measurableSet_Ioi
    intro t ht
    rw [hexp t]
    exact mul_le_mul_of_nonneg_left (hD t ht.le) (exp_pos _).le
  rw [integral_mul_const] at hmono
  have hG := gauss_tail_lower ha hT0 haT
  unfold TailIntegral123.gaussianTailIntegral
  rw [if_neg hδ]
  refine le_trans ?_ hmono
  have hstep := mul_le_mul_of_nonneg_right hG hm0
  refine le_trans (le_of_eq ?_) hstep
  ring

-- BEGIN THIS CHAT'S LEMMAS FOR `large_scalar`: the region `r >= 3/2` of the comparison
-- `E(r) >= 0.1598` of the exponential tail, and the numeric value `E(3/2) >= 0.15981`.

/-- PROVED. The alternating Taylor polynomial of `arctan` of degree 15, whose last term is
subtracted, is a lower bound for `arctan` on `w ≥ 0`. `BookE.P17` is the matching upper bound
(its last term is added); the derivative here is `x^16/(1 + x^2) ≥ 0` of `arctan - P15`. -/
private theorem arctan_ge_poly15 {w : ℝ} (hw : 0 ≤ w) :
    w - w ^ 3 / 3 + w ^ 5 / 5 - w ^ 7 / 7 + w ^ 9 / 9 - w ^ 11 / 11 + w ^ 13 / 13 - w ^ 15 / 15 ≤
      Real.arctan w := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.arctan x - (x - x ^ 3 / 3 + x ^ 5 / 5 -
      x ^ 7 / 7 + x ^ 9 / 9 - x ^ 11 / 11 + x ^ 13 / 13 - x ^ 15 / 15))
      (x ^ 16 / (1 + x ^ 2)) x := by
    intro x
    have h1 := hasDerivAt_arctan x
    have h2 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 -
        x ^ 11 / 11 + x ^ 13 / 13 - x ^ 15 / 15)
        (1 - x ^ 2 + x ^ 4 - x ^ 6 + x ^ 8 - x ^ 10 + x ^ 12 - x ^ 14) x := by
      have h := (((((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)).add
        ((hasDerivAt_pow 5 x).div_const 5)).sub ((hasDerivAt_pow 7 x).div_const 7)).add
        ((hasDerivAt_pow 9 x).div_const 9)).sub ((hasDerivAt_pow 11 x).div_const 11)).add
        ((hasDerivAt_pow 13 x).div_const 13)).sub ((hasDerivAt_pow 15 x).div_const 15)
      convert h using 1
      · funext y
        simp
      · push_cast
        ring
    refine HasDerivAt.congr_deriv (h1.sub h2) ?_
    have hx : (0 : ℝ) < 1 + x ^ 2 := by positivity
    field_simp
    ring
  have hdiff : Differentiable ℝ (fun x : ℝ => Real.arctan x - (x - x ^ 3 / 3 + x ^ 5 / 5 -
      x ^ 7 / 7 + x ^ 9 / 9 - x ^ 11 / 11 + x ^ 13 / 13 - x ^ 15 / 15)) :=
    fun x => (hd x).differentiableAt
  have hmono := monotone_of_deriv_nonneg hdiff (fun x => by rw [(hd x).deriv]; positivity)
  have h0 : Real.arctan 0 - (0 - 0 ^ 3 / 3 + 0 ^ 5 / 5 - 0 ^ 7 / 7 + 0 ^ 9 / 9 - 0 ^ 11 / 11 +
      0 ^ 13 / 13 - 0 ^ 15 / 15) = 0 := by norm_num
  have h := hmono hw
  simp only [h0] at h
  linarith

/-- PROVED. `arctan 0.63355174 ≥ 0.5647067`, from the degree 15 lower polynomial; value
0.56470677, and `0.63355174` is a lower bound for `√(υ(3/2)² - 1)`. -/
private theorem arctan_63355174_ge : (0.5647067 : ℝ) ≤ Real.arctan 0.63355174 := by
  have ha := arctan_ge_poly15 (w := 0.63355174) (by norm_num)
  have hp : (0.5647067 : ℝ) ≤ 0.63355174 - 0.63355174 ^ 3 / 3 + 0.63355174 ^ 5 / 5 -
      0.63355174 ^ 7 / 7 + 0.63355174 ^ 9 / 9 - 0.63355174 ^ 11 / 11 + 0.63355174 ^ 13 / 13 -
      0.63355174 ^ 15 / 15 := by norm_num
  linarith

/-- PROVED. `E(3/2) ≥ 0.15981`, value 0.15982779: `BookE.E_lower` with the witnesses
`sL = 1.80277563`, `sU = 1.80277564`, `XL = 0.63355174`, `uU = 1.18380228` for
`r = 3/2`, the arctan through `arctan_63355174_ge`. -/
private theorem three_halves_E_ge : 0.15981 ≤ BookE.E (3 / 2) := by
  have hE := BookE.E_lower (r := 3 / 2) (rL := 3 / 2) (rU := 3 / 2) (sL := 1.80277563)
    (sU := 1.80277564) (XL := 0.63355174) (uU := 1.18380228)
    (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have ha := arctan_63355174_ge
  linarith

/-- PROVED from `three_halves_E_ge` and the tangent line `rE_tangent_hc` at `r1 = 3/2`:
`E(r) ≥ 0.1598` for every `r ≥ 3/2`. The tangent gives
`r E(r) ≥ (3/2) E(3/2) + c (r - 3/2)` with `c = arccos(1/υ(3/2))/2`, so
`E(r) ≥ c + ((3/2)E(3/2) - (3/2)c)/r`, which is increasing in `r` while
`c > E(3/2)`; its infimum on `r ≥ 3/2` is `E(3/2)`. `c` is bounded below through
`BookE.arccos_inv` and `arctan_63355174_ge`. -/
private theorem E_ge_of_three_halves {r : ℝ} (hr : 3 / 2 ≤ r) : 0.1598 ≤ BookE.E r := by
  have hE15 : 0.15981 ≤ BookE.E (3 / 2) := three_halves_E_ge
  have hr0 : (0 : ℝ) < r := by linarith
  have htan := rE_tangent_hc (r1 := 3 / 2) (r2 := r) (by norm_num) hr
  -- the lower bound for c = arccos(1/υ(3/2))/2
  have hc : (0.2823533 : ℝ) ≤ arccos (1 / BookE.ups (3 / 2)) / 2 := by
    have hups : (1 : ℝ) ≤ BookE.ups (3 / 2) := by
      have h := ups_mono_hc (r0 := 0) (r := 3 / 2) (le_refl (0 : ℝ)) (by norm_num)
      have h0 : BookE.ups 0 = 1 := by
        unfold BookE.ups
        norm_num
      rwa [h0] at h
    have hups2 : BookE.ups (3 / 2) ^ 2 = (1 + Real.sqrt (1 + (3 / 2 : ℝ) ^ 2)) / 2 := by
      unfold BookE.ups
      exact Real.sq_sqrt (by positivity)
    have hs : (1.80277563 : ℝ) ≤ Real.sqrt (1 + (3 / 2 : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.80277563)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hx2 : (0.63355174 : ℝ) ^ 2 ≤ BookE.ups (3 / 2) ^ 2 - 1 := by
      rw [hups2]
      nlinarith
    have hxle : (0.63355174 : ℝ) ≤ Real.sqrt (BookE.ups (3 / 2) ^ 2 - 1) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.63355174)]
      exact Real.sqrt_le_sqrt hx2
    have hacos := BookE.arccos_inv hups
    rw [hacos]
    have hmono := Real.arctan_le_arctan_iff.mpr hxle
    have ha := arctan_63355174_ge
    linarith
  have h1 : (3 / 2 : ℝ) * BookE.E (3 / 2) ≥ 0.239715 := by linarith
  have h2 : arccos (1 / BookE.ups (3 / 2)) / 2 * (r - 3 / 2) ≥ 0.2823533 * (r - 3 / 2) :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  have h4 : r * BookE.E r ≥ 0.239715 + 0.2823533 * (r - 3 / 2) := by linarith
  have h5 : (0.239715 + 0.2823533 * (r - 3 / 2)) / r ≥ 0.1598 := by
    rw [ge_iff_le, le_div_iff₀ hr0]
    nlinarith [hr]
  have h6 : BookE.E r = r * BookE.E r / r := by
    field_simp
  rw [h6]
  exact le_trans h5 (by rw [div_le_div_iff_of_pos_right hr0]; linarith)


-- TRANSPLANTED NON-CIRCULAR SCALAR PROOF HELPERS (BookTail*757; private, no parent citation).

private theorem book_tail_rates_pos (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    0 < rateMain q δ T ∧ 0 < rateInv δ T := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hTδ : 4 * π ^ 2 * |δ| ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  let P : ℝ := (π * δ) ^ 2
  have hP : 0 < P := by dsimp [P]; positivity
  let r := T / P
  have hr : 0 < r := div_pos hT0 hP
  let w := arccos (1 / BookE.ups r) / 2
  have hTw : 4 < T * w := by
    rcases le_or_gt r 4 with hr4 | hr4
    · have hsquare : 16 * π ^ 2 * P ≤ T ^ 2 := by
        calc
          _ = (4 * π ^ 2 * |δ|) ^ 2 := by
            dsimp only [P]
            rw [mul_pow (4 * π ^ 2) |δ|, sq_abs]
            ring
          _ ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hTδ 2
      have hangle : r / 32 ≤ w := by
        dsimp [w]
        linarith [arccos_ups_lower_hc hr hr4]
      have htr : T * (r / 32) = T ^ 2 / (32 * P) := by dsimp [r]; ring
      have hw := mul_le_mul_of_nonneg_left hangle hT0.le
      rw [htr] at hw
      have hpi : (8 : ℝ) < π ^ 2 := by nlinarith [Real.pi_gt_three, sq_nonneg (π - 3)]
      have hscale : 4 < T ^ 2 / (32 * P) := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith only [hsquare, mul_lt_mul_of_pos_right hpi hP]
      exact hscale.trans_le hw
    · have hu4 : 0 < BookE.ups 4 := by
        linarith [ups_gt_one_hc (show (0 : ℝ) < 4 by norm_num)]
      have hu := ups_mono_hc (show (0 : ℝ) ≤ 4 by norm_num) hr4.le
      have hangle := arccos_le_arccos (one_div_le_one_div_of_le hu4 hu)
      have h4 := arccos_ups_lower_hc (show (0 : ℝ) < 4 by norm_num) le_rfl
      have hw : 1 / 8 ≤ w := by dsimp [w]; linarith
      linarith [mul_le_mul_of_nonneg_left hw hT0.le]
  let a : ℝ := if T < (2 * π * δ) ^ 2 then 1 / (2 * T) else 0
  have hTa : T * a ≤ 1 / 2 := by
    dsimp only [a]
    split_ifs
    · apply le_of_eq
      field_simp
    · simp
  let L := log ((q : ℝ) * T / (2 * π))
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hL : 1 ≤ L := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < (q : ℝ) * T / (2 * π))).2
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ 3 * (2 * π) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (by positivity)
      _ ≤ T := by linarith [Real.pi_lt_four]
      _ ≤ (q : ℝ) * T := by simpa using mul_le_mul_of_nonneg_right hq hT0.le
  have hL0 : 0 < L := by linarith
  have hTl : T * (1 / (T * L)) ≤ 1 := by
    rw [show T * (1 / (T * L)) = 1 / L by field_simp [hT0.ne', hL0.ne'], div_le_one hL0]
    exact hL
  have hm : 0 < T * (w - a - 1 / (T * L)) := by
    rw [mul_sub, mul_sub]
    linarith
  have hmain : 0 < rateMain q δ T := by
    change 0 < w - a - 1 / (T * L)
    exact (mul_pos_iff_of_pos_left hT0).mp hm
  have hsub : rateMain q δ T ≤ rateInv δ T := by
    change rateInv δ T - 1 / (T * L) ≤ rateInv δ T
    exact sub_le_self _ (div_nonneg zero_le_one (mul_nonneg hT0.le hL0.le))
  exact ⟨hmain, hmain.trans_le hsub⟩

private theorem large_scalar_gauss_of_low_ratio (q : ℕ) [NeZero q] (δ T B : ℝ)
    (hδ : δ ≠ 0) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hr : T ≤ (π * δ) ^ 2) (hB : 2 * B ≤ 4.2 * log ((q : ℝ) * T / (2 * π))) :
    bookEnv δ T * (log ((q : ℝ) * T / (2 * π)) / (2 * π * rateMain q δ T) +
        1 / (4 * T * rateInv δ T)) + 2 * bookEnv δ T * B ≤
      4.226 * (exp (-(0.1065 / (π * δ) ^ 2) * T ^ 2) *
        (log ((q : ℝ) * T / (2 * π)) / (2 * π)) *
        ((1 - 1 / (2 * (0.1065 / (π * δ) ^ 2) * T ^ 2)) /
          (2 * (0.1065 / (π * δ) ^ 2) * T))) := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  let p := (π * δ) ^ 2
  have hp : 0 < p := by dsimp [p]; positivity
  let r := T / p
  have hr0 : 0 < r := div_pos hT0 hp
  have hr1 : r ≤ 1 := (div_le_one hp).2 hr
  have hTr : 144 ≤ T * r := by
    have hs : 16 * π ^ 2 * p ≤ T ^ 2 := by
      calc
        _ = (4 * π ^ 2 * |δ|) ^ 2 := by
          dsimp only [p]
          rw [mul_pow (4 * π ^ 2) |δ|, sq_abs]
          ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) ((le_max_left _ _).trans hT) 2
    have hp144 : 144 * p ≤ 16 * π ^ 2 * p := by
      apply mul_le_mul_of_nonneg_right _ hp.le
      nlinarith [Real.pi_gt_three, sq_nonneg (π - 3)]
    have hdiv := (le_div_iff₀ hp).2 (hp144.trans hs)
    change 144 ≤ T * (T / p)
    rwa [show T * (T / p) = T ^ 2 / p by ring]
  let L := log ((q : ℝ) * T / (2 * π))
  have hL : 2 ≤ L := by
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
    apply (Real.le_log_iff_exp_le (by positivity : 0 < (q : ℝ) * T / (2 * π))).2
    rw [le_div_iff₀ (by positivity)]
    have he : exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      calc
        _ ≤ (3 : ℝ) * 3 := mul_le_mul (by linarith [exp_one_lt_d9])
          (by linarith [exp_one_lt_d9]) (exp_pos _).le (by norm_num)
        _ = _ := by norm_num
    calc
      _ ≤ 9 * (2 * π) := mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ T := by linarith [pi_lt_four]
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hq hT0.le
  have hL0 : 0 < L := by linarith
  have hw : r / 5 ≤ arccos (1 / BookE.ups r) / 2 := by
    have hs : √(1 + r ^ 2) ≤ 1.5 := by
      apply sqrt_le_iff.2
      refine ⟨by norm_num, ?_⟩
      linarith [pow_le_pow_left₀ hr0.le hr1 2]
    have hs2 : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := sq_sqrt (by positivity)
    have hu2 : BookE.ups r ^ 2 = (1 + √(1 + r ^ 2)) / 2 := by
      unfold BookE.ups
      exact sq_sqrt (by positivity)
    have hu1 : 1 ≤ BookE.ups r := (ups_gt_one_hc hr0).le
    have hu1sq : 1 ≤ BookE.ups r ^ 2 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hu1 2
    have hident : r ^ 2 = 4 * BookE.ups r ^ 2 * (BookE.ups r ^ 2 - 1) := by
      rw [hu2]
      nlinarith only [hs2]
    have hangle : r / 2.5 ≤ arccos (1 / BookE.ups r) := by
      refine le_trans ?_ (Real.sin_le (arccos_nonneg _))
      rw [Real.sin_arccos, Real.le_sqrt' (by positivity),
        show (r / 2.5) ^ 2 = r ^ 2 / 2.5 ^ 2 by ring,
        show (1 / BookE.ups r) ^ 2 = 1 / BookE.ups r ^ 2 by ring, hident]
      generalize BookE.ups r ^ 2 = U at *
      have hU0 : 0 < U := by linarith
      have hUm : U ≤ 1.25 := by linarith
      rw [show 1 - 1 / U = (U - 1) / U by field_simp, div_le_div_iff₀ (by norm_num) hU0]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu1sq)
        (show 0 ≤ 2.5 ^ 2 - 4 * U ^ 2 by
          linarith [pow_le_pow_left₀ hU0.le hUm 2])]
    calc
      _ = (r / 2.5) / 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hangle (by norm_num)
  have hiT : 1 / T ≤ r / 144 := by
    apply (div_le_iff₀ hT0).2
    calc
      _ ≤ T * r / 144 := by linarith
      _ = _ := by ring
  have hinv : 0.19 * r ≤ rateInv δ T := by
    change 0.19 * r ≤ arccos (1 / BookE.ups r) / 2 - _
    have hs : 1 / (2 * T) = (1 / T) / 2 := by ring
    split_ifs
    · rw [hs]
      linarith
    · linarith
  have hm : 0.19 * r ≤ rateMain q δ T := by
    have hqT : 1 / (T * L) ≤ (1 / T) / 2 := by
      rw [show (1 / T) / 2 = 1 / (T * 2) by ring]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hL hT0.le)
    have hw' : 0.2 * r ≤ arccos (1 / BookE.ups r) / 2 := by linarith
    change _ ≤ arccos (1 / BookE.ups r) / 2 -
      (if T < (2 * π * δ) ^ 2 then 1 / (2 * T) else 0) - 1 / (T * L)
    have hs : 1 / (2 * T) = (1 / T) / 2 := by ring
    split_ifs
    · rw [hs]
      linarith
    · linarith
  have hRm : 0 < rateMain q δ T := (by positivity : 0 < 0.19 * r).trans_le hm
  have hRi : 0 < rateInv δ T := (by positivity : 0 < 0.19 * r).trans_le hinv
  have hMain : L / (2 * π * rateMain q δ T) ≤ 0.88 * (L / r) := by
    have hrecip : 1 / (2 * π * rateMain q δ T) ≤ 0.88 / r := by
      rw [div_le_div_iff₀ (by positivity) hr0]
      have hden : 6 * (0.19 * r) ≤ 2 * π * rateMain q δ T :=
        mul_le_mul (by linarith [pi_gt_three]) hm (by positivity) (by positivity)
      linarith
    calc
      _ = L * (1 / (2 * π * rateMain q δ T)) := by ring
      _ ≤ L * (0.88 / r) := mul_le_mul_of_nonneg_left hrecip hL0.le
      _ = _ := by ring
  have hLdiv : L ≤ L / r :=
    (le_div_iff₀ hr0).mpr (mul_le_of_le_one_right hL0.le hr1)
  have hInv : 1 / (4 * T * rateInv δ T) ≤ 0.01 * (L / r) := by
    have hden : 100 ≤ 4 * T * rateInv δ T := by
      have hm := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 4 * T)
      nlinarith only [hm, hTr]
    have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100) hden
    linarith
  have hBracket : L / (2 * π * rateMain q δ T) + 1 / (4 * T * rateInv δ T) + 2 * B ≤
      5.09 * (L / r) := by
    change 2 * B ≤ 4.2 * L at hB
    linarith
  have hE : 0.114 * r ≤ BookE.E r := by
    have ht : (0.42706 : ℝ) ≤ arctan 0.45508 :=
      BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])
    have hs := BookT143Range.E_at (b := 1) (sL := 1.41421) (sU := 1.41422)
      (XL := 0.45508) (uU := 1.09869) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ht
    have h := BookL1523.lemma_15_23 (show r ∈ Set.Ioi (0 : ℝ) from hr0)
      (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) hr1
    change BookE.E 1 / 1 ≤ BookE.E r / r at h
    apply (le_div_iff₀ hr0).mp
    rw [div_one] at h
    linarith
  have hframe : (1 + 5.6 / T) * (√(2 * π) * min 1 (√T / (2 * π * |δ|))) ≤ 1.33 := by
    have hcoef : 1 + 5.6 / T ≤ 1.056 := by
      have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5.6)
        (by norm_num : (0 : ℝ) < 100) hT100
      linarith
    have hs : √(2 * π) ≤ 2.51 := sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_lt_d2]⟩
    have hm : min 1 (√T / (2 * π * |δ|)) ≤ 0.5 := by
      apply (min_le_right _ _).trans
      rw [div_le_iff₀ (by positivity)]
      have hh := sqrt_le_sqrt hr
      rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos Real.pi_pos] at hh
      simpa only [show (0.5 : ℝ) * (2 * π * |δ|) = π * |δ| by ring] using hh
    have hpos : 0 ≤ min 1 (√T / (2 * π * |δ|)) := le_min zero_le_one (by positivity)
    exact (mul_le_mul hcoef (mul_le_mul hs hm hpos (by norm_num)) (by positivity)
      (by norm_num)).trans (by norm_num)
  have hExp : exp (-BookE.E r * T) ≤ 0.38 * exp (-0.1065 * r * T) := by
    rw [show -BookE.E r * T = -0.1065 * r * T + -((BookE.E r - 0.1065 * r) * T) by ring, exp_add, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    have ha : 1.08 ≤ (BookE.E r - 0.1065 * r) * T := by
      nlinarith only [hTr, mul_le_mul_of_nonneg_right hE hT0.le]
    refine (exp_le_exp.2 (show -((BookE.E r - 0.1065 * r) * T) ≤ -1.08 by linarith)).trans ?_
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1.08 by norm_num)]
  have hEnv : bookEnv δ T ≤ (1.33 * 0.38) * exp (-0.1065 * r * T) := by
    unfold bookEnv
    have h := mul_le_mul hframe hExp (exp_pos _).le (by norm_num : (0 : ℝ) ≤ 1.33)
    exact h.trans_eq (by ring)
  have hGauss :
      3 * (L / r) * exp (-0.1065 * r * T) ≤
        4.226 * (exp (-(0.1065 / p) * T ^ 2) * (L / (2 * π)) *
          ((1 - 1 / (2 * (0.1065 / p) * T ^ 2)) / (2 * (0.1065 / p) * T))) := by
    have e1 : -(0.1065 / p) * T ^ 2 = -0.1065 * r * T := by dsimp [r]; ring
    have e2 : 2 * (0.1065 / p) * T = 0.213 * r := by dsimp [r]; ring
    have e3 : 2 * (0.1065 / p) * T ^ 2 = 0.213 * (T * r) := by dsimp [r]; ring
    have hj : 0.96 ≤ 1 - 1 / (0.213 * (T * r)) := by
      have hden : 30 ≤ 0.213 * (T * r) := by linarith
      have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 30) hden
      linarith
    have hk : (3 : ℝ) ≤ 4.226 / (2 * π) * (0.96 / 0.213) := by
      rw [show 4.226 / (2 * π) * (0.96 / 0.213) =
        (4.226 * (0.96 / 0.213)) / (2 * π) by ring, le_div_iff₀ (by positivity)]
      linarith [pi_lt_d2]
    rw [e1, e2, e3]
    calc
      _ = 3 * ((L / r) * exp (-0.1065 * r * T)) := by ring
      _ ≤ (4.226 / (2 * π) * (0.96 / 0.213)) * ((L / r) * exp (-0.1065 * r * T)) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      _ = 4.226 * (exp (-0.1065 * r * T) * (L / (2 * π)) * (0.96 / (0.213 * r))) := by ring
      _ ≤ _ := by
        have hf := div_le_div_of_nonneg_right hj (show 0 ≤ 0.213 * r by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (by positivity)) (by norm_num)
  calc
    _ = bookEnv δ T * (L / (2 * π * rateMain q δ T) + 1 / (4 * T * rateInv δ T) + 2 * B) := by ring
    _ ≤ bookEnv δ T * (5.09 * (L / r)) := mul_le_mul_of_nonneg_left hBracket ((bookEnv_pos_s16 δ hδ hT0).le)
    _ ≤ ((1.33 * 0.38) * exp (-0.1065 * r * T)) * (5.09 * (L / r)) :=
      mul_le_mul_of_nonneg_right hEnv (by positivity)
    _ ≤ 3 * (L / r) * exp (-0.1065 * r * T) := by
      calc
        _ = (1.33 * 0.38 * 5.09) * ((L / r) * exp (-0.1065 * r * T)) := by ring
        _ ≤ 3 * ((L / r) * exp (-0.1065 * r * T)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = _ := by ring
    _ ≤ _ := hGauss

private theorem large_scalar_exp_of_high_ratio (q : ℕ) [NeZero q] (δ T B : ℝ)
    (hδ : δ ≠ 0) (hT : 100 ≤ T) (hr : 2 * (π * δ) ^ 2 ≤ T)
    (hB : 2 * B ≤ 4.2 * log ((q : ℝ) * T / (2 * π))) :
    bookEnv δ T * (log ((q : ℝ) * T / (2 * π)) / (2 * π * rateMain q δ T) +
        1 / (4 * T * rateInv δ T)) + 2 * bookEnv δ T * B ≤
      (4.226 - 1 / 10 ^ 6) * (exp (-0.1598 * T) * log ((q : ℝ) * T / (2 * π)) / (2 * π * 0.1598)) := by
  have hT0 : 0 < T := by linarith
  let r := T / (π * δ) ^ 2
  have hr2 : 2 ≤ r := (le_div_iff₀ (by positivity)).2 hr
  let L := log ((q : ℝ) * T / (2 * π))
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hL : 2 ≤ L := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < (q : ℝ) * T / (2 * π))).2
    rw [le_div_iff₀ (by positivity)]
    have he2 : exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      have he := Real.exp_one_lt_d9
      nlinarith [mul_nonneg (show 0 ≤ 3 - exp 1 by linarith) (show 0 ≤ 3 + exp 1 by positivity)]
    calc
      _ ≤ 9 * (2 * π) := mul_le_mul_of_nonneg_right he2 (by positivity)
      _ ≤ T := by linarith [Real.pi_lt_four]
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hq hT0.le
  have hL0 : 0 < L := by linarith
  have hu2 : 0 < BookE.ups 2 :=
    zero_lt_one.trans (ups_gt_one_hc (show (0 : ℝ) < 2 by norm_num))
  have hangle : 1 / 8 ≤ arccos (1 / BookE.ups r) := by
    have hm := ups_mono_hc (show (0 : ℝ) ≤ 2 by norm_num) hr2
    have ha := arccos_le_arccos (one_div_le_one_div_of_le hu2 hm)
    linarith [arccos_ups_lower_hc (show (0 : ℝ) < 2 by norm_num)
      (show (2 : ℝ) ≤ 4 by norm_num)]
  have hInv : 0.0575 ≤ rateInv δ T := by
    change 0.0575 ≤ arccos (1 / BookE.ups r) / 2 -
      (if T < (2 * π * δ) ^ 2 then 1 / (2 * T) else 0)
    have hbound : 1 / (2 * T) ≤ 0.005 := by
      apply (div_le_iff₀ (by positivity)).2
      linarith
    split_ifs <;> linarith
  have hden : 100 ≤ T * L := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ L by linarith) hT0.le]
  have hMain : 0.0475 ≤ rateMain q δ T := by
    change 0.0475 ≤ rateInv δ T - 1 / (T * L)
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100) hden
    linarith
  have hMain0 : 0 < rateMain q δ T := (show (0 : ℝ) < 0.0475 by norm_num).trans_le hMain
  have hInv0 : 0 < rateInv δ T := (show (0 : ℝ) < 0.0575 by norm_num).trans_le hInv
  have hMainPart : L / (2 * π * rateMain q δ T) ≤ 3.6 * L := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * π * rateMain q δ T)).2
    have hdenom : 0.285 ≤ 2 * π * rateMain q δ T := by
      calc
        _ = 6 * 0.0475 := by norm_num
        _ ≤ _ := mul_le_mul (by linarith [Real.pi_gt_three]) hMain (by norm_num) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hdenom hL0.le]
  have hInvPart : 1 / (4 * T * rateInv δ T) ≤ 0.025 * L := by
    have hdenom : 23 ≤ 4 * T * rateInv δ T := by
      calc
        _ = (400 : ℝ) * 0.0575 := by norm_num
        _ ≤ _ := mul_le_mul (by linarith) hInv (by norm_num) (by positivity)
    have hf := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 23) hdenom
    linarith
  have hEnv : bookEnv δ T ≤ 3 * exp (-0.19 * T) := by
    have hE : 0.19 ≤ BookE.E r := by
      have ht : (0.665 : ℝ) ≤ arctan 0.78614 :=
        BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])
      have hb := BookT143Range.E_at (b := 2) (sL := 2.23606) (sU := 2.23607)
        (XL := 0.78614) (uU := 1.27203) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht
      have hm := BookT143All.E_mono (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
        (show r ∈ Set.Ioi (0 : ℝ) from (by linarith : 0 < r)) hr2
      linarith
    have hcoef : 1 + 5.6 / T ≤ 1.056 := by
      have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5.6) (by norm_num : (0 : ℝ) < 100) hT
      linarith
    have hroot : √(2 * π) ≤ 2.83 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
    have hmin : min 1 (√T / (2 * π * |δ|)) ≤ 1 := min_le_left _ _
    have hmult : √(2 * π) * min 1 (√T / (2 * π * |δ|)) ≤ 2.83 := by
      exact (mul_le_mul_of_nonneg_left hmin (sqrt_nonneg _)).trans (by simpa using hroot)
    unfold bookEnv
    have htop : (1 + 5.6 / T) * (√(2 * π) * min 1 (√T / (2 * π * |δ|))) ≤ 3 := by
      have hm : 0 ≤ min 1 (√T / (2 * π * |δ|)) := le_min zero_le_one (by positivity)
      exact (mul_le_mul hcoef hmult (by positivity) (by norm_num)).trans (by norm_num)
    have hExp : exp (-BookE.E (T / (π * δ) ^ 2) * T) ≤ exp (-0.19 * T) := by
      apply exp_le_exp.2
      change -BookE.E r * T ≤ -0.19 * T
      nlinarith [mul_le_mul_of_nonneg_right hE hT0.le]
    exact mul_le_mul htop hExp (exp_pos _).le (by norm_num)
  have hExp : exp (-0.19 * T) ≤ 0.051 * exp (-0.1598 * T) := by
    rw [show -0.19 * T = -0.0302 * T + -0.1598 * T by ring, exp_add]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    have h := (exp_le_exp.2 (show -0.0302 * T ≤ -3 by linarith))
    refine h.trans ?_
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have h3 : (2.7 : ℝ) ^ 3 ≤ exp 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    linarith
  have hE : bookEnv δ T ≤ 3 * (0.051 * exp (-0.1598 * T)) :=
    hEnv.trans (mul_le_mul_of_nonneg_left hExp (by norm_num))
  have hbudget : L / (2 * π * rateMain q δ T) + 1 / (4 * T * rateInv δ T) + 2 * B ≤ 8 * L := by
    linarith
  calc
    _ = bookEnv δ T * (L / (2 * π * rateMain q δ T) + 1 / (4 * T * rateInv δ T) + 2 * B) := by ring
    _ ≤ bookEnv δ T * (8 * L) := mul_le_mul_of_nonneg_left hbudget ((bookEnv_pos_s16 δ hδ hT0).le)
    _ ≤ (3 * (0.051 * exp (-0.1598 * T))) * (8 * L) := mul_le_mul_of_nonneg_right hE (by positivity)
    _ ≤ _ := by
      have hdiv : (1.224 : ℝ) ≤ (4.226 - 1 / 10 ^ 6) / (2 * π * 0.1598) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [Real.pi_lt_four]
      change _ ≤ (4.226 - 1 / 10 ^ 6) * (exp (-0.1598 * T) * L / (2 * π * 0.1598))
      calc
        _ = 1.224 * (exp (-0.1598 * T) * L) := by ring
        _ ≤ ((4.226 - 1 / 10 ^ 6) / (2 * π * 0.1598)) * (exp (-0.1598 * T) * L) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = _ := by ring

private theorem book_tail_boundary_error_le (q : ℕ) [NeZero q] {T : ℝ} (hT : 100 ≤ T) :
    max (2 * ZeroCount1623.bookError q T) (2 * (0.17 * log ((q : ℝ) * T) + 2)) ≤
      4.2 * log ((q : ℝ) * T / (2 * π)) := by
  have hT0 : 0 < T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hq0 : 0 < (q : ℝ) := by linarith
  have hqT : T ≤ (q : ℝ) * T := by simpa using mul_le_mul_of_nonneg_right hq hT0.le
  have hexp : exp 2 = exp 1 * exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
  have hL : 2 ≤ log ((q : ℝ) * T / (2 * π)) := by
    apply (le_log_iff_exp_le (by positivity)).2
    rw [le_div_iff₀ (by positivity)]
    have he : exp 2 ≤ 9 := by
      rw [hexp]
      exact (mul_le_mul (le_of_lt exp_one_lt_three) (le_of_lt exp_one_lt_three)
        (exp_pos _).le (by norm_num)).trans (by norm_num)
    calc
      _ ≤ 9 * (2 * π) := mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ T := by linarith [pi_lt_four]
      _ ≤ _ := hqT
  have hπ : log (2 * π) ≤ 2 := by
    apply (log_le_iff_le_exp (by positivity)).2
    rw [hexp]
    calc
      _ ≤ (2.7 : ℝ) * 2.7 := by linarith [pi_lt_d2]
      _ ≤ _ := mul_le_mul (by linarith [exp_one_gt_d9]) (by linarith [exp_one_gt_d9])
        (by norm_num) (exp_pos _).le
  have hlog : log ((q : ℝ) * T) = log ((q : ℝ) * T / (2 * π)) + log (2 * π) := by
    rw [log_div (by positivity) (by positivity)]
    ring
  rw [max_le_iff, ZeroCount1623.bookError, hlog]
  constructor <;> linarith
private theorem large_scalar_of_outer_ratio (q : ℕ) [NeZero q] (δ T B : ℝ)
    (hδ : δ ≠ 0) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hr : T ≤ (π * δ) ^ 2 ∨ 2 * (π * δ) ^ 2 ≤ T)
    (hB : 2 * B ≤ 4.2 * log ((q : ℝ) * T / (2 * π))) :
    let L := log ((q : ℝ) * T / (2 * π))
    let a := 0.1065 / (π * δ) ^ 2
    bookEnv δ T * (L / (2 * π * rateMain q δ T) + 1 / (4 * T * rateInv δ T)) +
      2 * bookEnv δ T * B ≤
      (4.226 - 1 / 10 ^ 6) * (exp (-0.1598 * T) * L / (2 * π * 0.1598)) +
        4.226 * (exp (-a * T ^ 2) * (L / (2 * π)) *
          ((1 - 1 / (2 * a * T ^ 2)) / (2 * a * T))) := by
  dsimp only
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 0 ≤ log ((q : ℝ) * T / (2 * π)) := by
    apply log_nonneg
    rw [le_div_iff₀ (by positivity), one_mul]
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
    have hqT : T ≤ (q : ℝ) * T := by simpa using mul_le_mul_of_nonneg_right hq hT0.le
    linarith [pi_lt_four]
  rcases hr with hlow | hhigh
  · apply (large_scalar_gauss_of_low_ratio q δ T B hδ hT hlow hB).trans
    apply le_add_of_nonneg_left
    exact mul_nonneg (by norm_num) (by positivity)
  · apply (large_scalar_exp_of_high_ratio q δ T B hδ hT100 hhigh hB).trans
    apply le_add_of_nonneg_right
    have hR : 2 ≤ T / (π * δ) ^ 2 := (le_div_iff₀ (by positivity)).2 hhigh
    have hProd : 1 ≤ 2 * (0.1065 / (π * δ) ^ 2) * T ^ 2 := by
      have hs := mul_le_mul_of_nonneg_right hR hT0.le
      rw [show 2 * (0.1065 / (π * δ) ^ 2) * T ^ 2 = 0.213 * ((T / (π * δ) ^ 2) * T) by ring]
      linarith
    have hpart : 0 ≤ 1 - 1 / (2 * (0.1065 / (π * δ) ^ 2) * T ^ 2) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      exact hProd
    positivity

private theorem book_tail_scalar_left_bound (q : ℕ) [NeZero q] (δ T B t₀ L₀ w₀ f₀ m n U : ℝ)
    (hδ : δ ≠ 0) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (ht : 0 < t₀) (htT : t₀ ≤ T) (hL₀ : 0 < L₀)
    (hL : L₀ ≤ log ((q : ℝ) * T / (2 * π)))
    (hw : w₀ ≤ arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2)
    (hr₀ : 0 < w₀ - 1 / (2 * t₀) - 1 / (t₀ * L₀))
    (hf : (1 + 5.6 / T) * (√(2 * π) * min 1 (√T / (2 * π * |δ|))) ≤ f₀)
    (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hB : 2 * B ≤ m * log ((q : ℝ) * T / (2 * π)) + n)
    (hU : f₀ * (1 / (w₀ - 1 / (2 * t₀) - 1 / (t₀ * L₀)) +
      π / (2 * t₀ * (w₀ - 1 / (2 * t₀)) * L₀) +
      2 * π * (m + n / L₀)) ≤ U) :
    bookEnv δ T * (log ((q : ℝ) * T / (2 * π)) / (2 * π * rateMain q δ T) +
        1 / (4 * T * rateInv δ T)) + 2 * bookEnv δ T * B ≤
      U * (log ((q : ℝ) * T / (2 * π)) / (2 * π) *
        exp (-BookE.E (T / (π * δ) ^ 2) * T)) := by
  let L := log ((q : ℝ) * T / (2 * π))
  let E := BookE.E (T / (π * δ) ^ 2)
  let F := (1 + 5.6 / T) * (√(2 * π) * min 1 (√T / (2 * π * |δ|)))
  let K := L / (2 * π) * exp (-E * T)
  have hT0 := ht.trans_le htT
  have hL0 : 0 < L := hL₀.trans_le hL
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hf₀ := hF.trans hf
  let v₀ := w₀ - 1 / (2 * t₀)
  let u₀ := v₀ - 1 / (t₀ * L₀)
  have hv₀ : 0 < v₀ := hr₀.trans_le (sub_le_self _ (by positivity))
  have hv : v₀ ≤ rateInv δ T := by
    have ha : 1 / (2 * T) ≤ 1 / (2 * t₀) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left htT (by norm_num))
    unfold rateInv
    change w₀ - 1 / (2 * t₀) ≤ _
    have hb : 0 ≤ 1 / (2 * t₀) := by positivity
    split_ifs <;> linarith
  have hTL := mul_le_mul htT hL hL₀.le hT0.le
  have hu : u₀ ≤ rateMain q δ T := by
    have ha : 1 / (T * L) ≤ 1 / (t₀ * L₀) := one_div_le_one_div_of_le (by positivity) hTL
    change v₀ - 1 / (t₀ * L₀) ≤ rateInv δ T - 1 / (T * L)
    exact sub_le_sub hv ha
  obtain ⟨hR, hV⟩ := book_tail_rates_pos q δ T hδ hT
  have hA := one_div_le_one_div_of_le hr₀ hu
  have hden : 2 * t₀ * v₀ * L₀ ≤ 2 * T * rateInv δ T * L :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left htT (by norm_num)) hv hv₀.le
      (by positivity)) hL hL₀.le (by positivity)
  have hI := div_le_div_of_nonneg_left pi_pos.le (show 0 < 2 * t₀ * v₀ * L₀ by positivity) hden
  have hB' : 2 * B / L ≤ m + n / L₀ := by
    calc
      _ ≤ (m * L + n) / L := div_le_div_of_nonneg_right hB hL0.le
      _ = m + n / L := by field_simp [hL0.ne']
      _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left hn hL₀ hL) m
  have hB'' : 4 * π * B / L ≤ 2 * π * (m + n / L₀) := by
    convert mul_le_mul_of_nonneg_left hB' (show 0 ≤ 2 * π by positivity) using 1
    ring
  have hcoeff : 1 / rateMain q δ T + π / (2 * T * rateInv δ T * L) + 4 * π * B / L ≤
      1 / u₀ + π / (2 * t₀ * v₀ * L₀) + 2 * π * (m + n / L₀) :=
    add_le_add (add_le_add hA hI) hB''
  have hconst : 0 ≤ 1 / u₀ + π / (2 * t₀ * v₀ * L₀) + 2 * π * (m + n / L₀) := by
    have hu₀ : 0 < u₀ := hr₀
    positivity
  have henv : bookEnv δ T = F * exp (-E * T) := rfl
  calc
    _ = (F * (1 / rateMain q δ T + π / (2 * T * rateInv δ T * L) + 4 * π * B / L)) * K := by
      rw [henv]
      dsimp only [K]
      change F * exp (-E * T) * (L / (2 * π * rateMain q δ T) +
        1 / (4 * T * rateInv δ T)) + 2 * (F * exp (-E * T)) * B = _
      field_simp [hR.ne', hV.ne', hL0.ne', hT0.ne', pi_ne_zero]
      ring
    _ ≤ (F * (1 / u₀ + π / (2 * t₀ * v₀ * L₀) + 2 * π * (m + n / L₀))) * K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff hF) hK
    _ ≤ (f₀ * (1 / u₀ + π / (2 * t₀ * v₀ * L₀) + 2 * π * (m + n / L₀))) * K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf hconst) hK
    _ ≤ U * K := mul_le_mul_of_nonneg_right hU hK
private theorem two_tail_exp_ge_tangent {A D a b C G H T : ℝ}
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hA : C ≤ A * exp (a * H)) (hD : G ≤ D * exp (b * H)) :
    C + G + (C * a + G * b) * (T - H) ≤ A * exp (a * T) + D * exp (b * T) := by
  have hfirst := mul_le_mul_of_nonneg_left (add_one_le_exp (a * (T - H))) hC
  have hsecond := mul_le_mul_of_nonneg_left (add_one_le_exp (b * (T - H))) hG
  have ha' := mul_le_mul_of_nonneg_right hA (exp_pos (a * (T - H))).le
  have hb' := mul_le_mul_of_nonneg_right hD (exp_pos (b * (T - H))).le
  rw [mul_assoc, ← exp_add, show a * H + a * (T - H) = a * T by ring] at ha'
  rw [mul_assoc, ← exp_add, show b * H + b * (T - H) = b * T by ring] at hb'
  calc
    _ = C * (a * (T - H) + 1) + G * (b * (T - H) + 1) := by ring
    _ ≤ _ := add_le_add (hfirst.trans ha') (hsecond.trans hb')
private theorem book_tail_scalar_cell (q : ℕ) [NeZero q] (δ T B : ℝ)
    {rl rh t₀ L₀ w₀ f₀ m n U a b d : ℝ}
    (hδ : δ ≠ 0) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hrl : 0 < rl) (hl : rl ≤ T / (π * δ) ^ 2) (hh : T / (π * δ) ^ 2 ≤ rh)
    (ht : 0 < t₀) (htT : t₀ ≤ T) (hL₀ : 0 < L₀)
    (hL : L₀ ≤ log ((q : ℝ) * T / (2 * π)))
    (hw : w₀ ≤ arccos (1 / BookE.ups (T / (π * δ) ^ 2)) / 2)
    (hr₀ : 0 < w₀ - 1 / (2 * t₀) - 1 / (t₀ * L₀))
    (hf : √(2 * π) * √rh / 2 ≤ f₀)
    (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hB : 2 * B ≤ m * log ((q : ℝ) * T / (2 * π)) + n)
    (hU : ((1 + 5.6 / t₀) * f₀) *
      (1 / (w₀ - 1 / (2 * t₀) - 1 / (t₀ * L₀)) +
        π / (2 * t₀ * (w₀ - 1 / (2 * t₀)) * L₀) +
        2 * π * (m + n / L₀)) ≤ U)
    (ha : a ≤ BookE.E (T / (π * δ) ^ 2) - 0.1598)
    (hb : b ≤ BookE.E (T / (π * δ) ^ 2) - 0.1065 * (T / (π * δ) ^ 2))
    (hd₀ : 0 ≤ d)
    (hd : d ≤ 4.226 / (0.213 * rh) * (1 - 1 / (0.213 * (rl * t₀))))
    (hbound : U ≤ ((4.226 - 1 / 10 ^ 6) / 0.1598) * exp (a * T) + d * exp (b * T)) :
    let L := log ((q : ℝ) * T / (2 * π))
    let c := 0.1065 / (π * δ) ^ 2
    bookEnv δ T * (L / (2 * π * rateMain q δ T) + 1 / (4 * T * rateInv δ T)) +
      2 * bookEnv δ T * B ≤
      (4.226 - 1 / 10 ^ 6) * (exp (-0.1598 * T) * L / (2 * π * 0.1598)) +
        4.226 * (exp (-c * T ^ 2) * (L / (2 * π)) *
          ((1 - 1 / (2 * c * T ^ 2)) / (2 * c * T))) := by
  dsimp only
  let p := (π * δ) ^ 2
  let r := T / p
  let L := log ((q : ℝ) * T / (2 * π))
  let E := BookE.E r
  let K := L / (2 * π) * exp (-E * T)
  let A : ℝ := (4.226 - 1 / 10 ^ 6) / 0.1598
  let D := 4.226 / (0.213 * r) * (1 - 1 / (0.213 * (r * T)))
  have hT0 := ht.trans_le htT
  have hL0 : 0 < L := hL₀.trans_le hL
  have hr := hrl.trans_le hl
  have hrh := hr.trans_le hh
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hratio : √T / (2 * π * |δ|) = √r / 2 := by
    have he : √r = √T / (π * |δ|) := by
      dsimp [r, p]
      rw [sqrt_div hT0.le, sqrt_sq_eq_abs, abs_mul, abs_of_pos pi_pos]
    rw [he]
    ring
  have hs : √(2 * π) * min 1 (√T / (2 * π * |δ|)) ≤ f₀ := by
    rw [hratio]
    calc
      _ ≤ √(2 * π) * (√r / 2) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = √(2 * π) * √r / 2 := by ring
      _ ≤ _ := (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hh) (by positivity)) (by norm_num)).trans hf
  have hframe : (1 + 5.6 / T) * (√(2 * π) * min 1 (√T / (2 * π * |δ|))) ≤
      (1 + 5.6 / t₀) * f₀ := by
    have hf' := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 5.6 by norm_num) ht htT
    exact mul_le_mul (add_le_add_right hf' 1) hs (by positivity) (by positivity)
  have hleft := book_tail_scalar_left_bound q δ T B t₀ L₀ w₀ _ m n U
    hδ hT ht htT hL₀ hL hw hr₀ hframe hm hn hB hU
  have hd' : d ≤ D := by
    have hpred : 0 ≤ 1 - 1 / (0.213 * (rl * t₀)) :=
      nonneg_of_mul_nonneg_right (hd₀.trans hd) (show 0 < 4.226 / (0.213 * rh) by positivity)
    have hf₁ : 4.226 / (0.213 * rh) ≤ 4.226 / (0.213 * r) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hh (by norm_num))
    have hf₂ : 1 - 1 / (0.213 * (rl * t₀)) ≤ 1 - 1 / (0.213 * (r * T)) := by
      apply sub_le_sub_left
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (mul_le_mul hl htT ht.le hr.le) (by norm_num))
    exact hd.trans (mul_le_mul hf₁ hf₂ hpred (by positivity))
  have hcoef : U ≤ A * exp ((E - 0.1598) * T) + D * exp ((E - 0.1065 * r) * T) := by
    apply hbound.trans
    exact add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_right ha hT0.le))
      (by norm_num [A])) (mul_le_mul hd' (exp_le_exp.2 (mul_le_mul_of_nonneg_right hb hT0.le))
      (exp_pos _).le (hd₀.trans hd'))
  have hrightExp : exp (-0.1598 * T) = exp ((E - 0.1598) * T) * exp (-E * T) := by
    rw [← exp_add]
    congr 1
    ring
  have hrightGauss : exp (-(0.1065 / p) * T ^ 2) =
      exp ((E - 0.1065 * r) * T) * exp (-E * T) := by
    rw [← exp_add]
    congr 1
    dsimp [r]
    ring
  have hright₁ : 2 * (0.1065 / p) * T = 0.213 * r := by dsimp [r]; ring
  have hright₂ : 2 * (0.1065 / p) * T ^ 2 = 0.213 * (r * T) := by dsimp [r]; ring
  calc
    _ ≤ U * K := hleft
    _ ≤ (A * exp ((E - 0.1598) * T) + D * exp ((E - 0.1065 * r) * T)) * K :=
      mul_le_mul_of_nonneg_right hcoef hK
    _ = _ := by
      change _ = (4.226 - 1 / 10 ^ 6) * (exp (-0.1598 * T) * L / (2 * π * 0.1598)) +
        4.226 * (exp (-(0.1065 / p) * T ^ 2) * (L / (2 * π)) *
          ((1 - 1 / (2 * (0.1065 / p) * T ^ 2)) / (2 * (0.1065 / p) * T)))
      rw [hrightExp, hrightGauss, hright₁, hright₂]
      dsimp only [A, D, K]
      ring
private theorem exp_scaled_enclosure {x : ℝ} (hx : |x| ≤ 8)
    (hn : 0 ≤ expNear 10 (x / 8) 0 - 0.00000031) :
    (expNear 10 (x / 8) 0 - 0.00000031) ^ 8 ≤ exp x ∧
      exp x ≤ (expNear 10 (x / 8) 0 + 0.00000031) ^ 8 := by
  have hdiv : |x / 8| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8), div_le_iff₀ (by norm_num)]
    linarith
  have he := Real.exp_bound hdiv (n := 10) (by norm_num)
  have hpow : |x / 8| ^ 10 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hdiv 10
  have herr : |exp (x / 8) - expNear 10 (x / 8) 0| ≤ 0.00000031 := by
    rw [Real.expNear, mul_zero, add_zero]
    refine he.trans ?_
    norm_num
    linarith
  have hlow : expNear 10 (x / 8) 0 - 0.00000031 ≤ exp (x / 8) := by
    linarith only [(abs_le.mp herr).1]
  have hhigh : exp (x / 8) ≤ expNear 10 (x / 8) 0 + 0.00000031 := by
    linarith only [(abs_le.mp herr).2]
  have hs : exp x = exp (x / 8) ^ 8 := by rw [← exp_nat_mul]; congr 1; ring
  rw [hs]
  exact ⟨pow_le_pow_left₀ hn hlow 8, pow_le_pow_left₀ (exp_pos _).le hhigh 8⟩
private theorem tail_angle_ge_of_witness {r l s X w : ℝ}
    (hl : 0 < l) (hr : l ≤ r) (hs : s ^ 2 ≤ 1 + l ^ 2)
    (hX : 0 ≤ X) (hsX : X ^ 2 ≤ (s - 1) / 2) (hw : 2 * w ≤ BookT143Range.P19 X) :
    w ≤ arccos (1 / BookE.ups r) / 2 := by
  have hsu : s ≤ √(1 + l ^ 2) := le_sqrt_of_sq_le hs
  have hu := (ups_gt_one_hc hl)
  have hrU := ups_mono_hc hl.le hr
  have hAngle := arccos_le_arccos (one_div_le_one_div_of_le (zero_lt_one.trans hu) hrU)
  have hsq : BookE.ups l ^ 2 = (1 + √(1 + l ^ 2)) / 2 := by
    unfold BookE.ups
    exact sq_sqrt (by positivity)
  have hxr : X ≤ √(BookE.ups l ^ 2 - 1) :=
    le_sqrt_of_sq_le (by linarith only [hsu, hsX, hsq])
  have hlow := (BookT143Range.atanA_19 hX hw).trans (arctan_strictMono.monotone hxr)
  rw [← BookE.arccos_inv hu.le] at hlow
  linarith
private theorem tail_exp_slope_ge {r l e a : ℝ} (hl : 0 < l) (hr : l ≤ r)
    (he : e ≤ BookE.E l) (ha : a ≤ e - 0.1598) : a ≤ BookE.E r - 0.1598 :=
  ha.trans (sub_le_sub_right (he.trans
    (BookT143All.E_mono (show l ∈ Set.Ioi (0 : ℝ) from hl)
      (show r ∈ Set.Ioi (0 : ℝ) from hl.trans_le hr) hr)) _)
private theorem tail_gauss_slope_ge {r l u e b : ℝ} (hl : 0 < l) (hrl : l ≤ r) (hru : r ≤ u)
    (he : e ≤ BookE.E u)
    (hb : b ≤ min ((e / u - 0.1065) * l) ((e / u - 0.1065) * u)) :
    b ≤ BookE.E r - 0.1065 * r := by
  have hr : 0 < r := hl.trans_le hrl
  have hu := hr.trans_le hru
  have hEr := BookL1523.lemma_15_23 (show r ∈ Set.Ioi (0 : ℝ) from hr)
      (show u ∈ Set.Ioi (0 : ℝ) from hu) hru
  have hdiv := (div_le_div_of_nonneg_right he hu.le).trans hEr
  have hE := (le_div_iff₀ hr).1 hdiv
  have hb' : b ≤ (e / u - 0.1065) * r := by
    rcases le_or_gt 0 (e / u - 0.1065) with hp | hp
    · exact (hb.trans (min_le_left _ _)).trans (mul_le_mul_of_nonneg_left hrl hp)
    · exact (hb.trans (min_le_right _ _)).trans (mul_le_mul_of_nonpos_left hru hp.le)
  nlinarith only [hb', hE]
private theorem tail_cell_height_ge {δ T u t₀ : ℝ} (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) (hru : T / (π * δ) ^ 2 ≤ u)
    (ht : t₀ * u ≤ 16 * (3.141592 : ℝ) ^ 2) :
    t₀ ≤ T := by
  have hT0 : 0 < T := by linarith [(le_max_right (4 * π ^ 2 * |δ|) (100 : ℝ)).trans hT]
  have hp : 0 < (π * δ) ^ 2 := by positivity
  have hu := (div_pos hT0 hp).trans_le hru
  have hscale : 16 * π ^ 2 * (π * δ) ^ 2 ≤ T ^ 2 := by
    calc
      _ = (4 * π ^ 2 * |δ|) ^ 2 := by rw [mul_pow (4 * π ^ 2) |δ|, sq_abs]; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) ((le_max_left _ _).trans hT) 2
  have hTprod : 16 * π ^ 2 ≤ T * (T / (π * δ) ^ 2) := by
    rw [show T * (T / (π * δ) ^ 2) = T ^ 2 / (π * δ) ^ 2 by ring, le_div_iff₀ hp]
    exact hscale
  apply le_of_mul_le_mul_right _ hu
  calc
    _ ≤ 16 * (3.141592 : ℝ) ^ 2 := ht
    _ ≤ 16 * π ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_d20]) 2) (by norm_num)
    _ ≤ T * (T / (π * δ) ^ 2) := hTprod
    _ ≤ _ := mul_le_mul_of_nonneg_left hru hT0.le
private theorem two_tail_exp_ge_on_box {A D a b C G H J T U : ℝ}
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hA : C ≤ A * exp (a * H)) (hD : G ≤ D * exp (b * H))
    (hHT : H ≤ T) (hTJ : T ≤ J)
    (hU : U ≤ C + G + min 0 (C * a + G * b) * (J - H)) :
    U ≤ A * exp (a * T) + D * exp (b * T) := by
  apply hU.trans
  apply le_trans _ (two_tail_exp_ge_tangent hC hG hA hD)
  apply add_le_add_right
  calc
    _ ≤ min 0 (C * a + G * b) * (T - H) :=
      mul_le_mul_of_nonpos_left (sub_le_sub_right hTJ H) (min_le_left _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hHT)
private theorem two_tail_exp_ge_on_tail {A D a b C G H J T U : ℝ}
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hA : C ≤ A * exp (a * H)) (hD : G ≤ D * exp (b * H))
    (hJT : J ≤ T) (hslope : 0 ≤ C * a + G * b)
    (hU : U ≤ C + G + (C * a + G * b) * (J - H)) :
    U ≤ A * exp (a * T) + D * exp (b * T) := by
  apply hU.trans
  apply le_trans _ (two_tail_exp_ge_tangent hC hG hA hD)
  exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hJT H) hslope) _
private theorem tail_log_ge {q : ℕ} [NeZero q] {J T L : ℝ}
    (hJ : 0 < J) (hT : J ≤ T) (hL : exp L ≤ (q : ℝ) * J / (2 * 3.141593)) :
    L ≤ log ((q : ℝ) * T / (2 * π)) := by
  have hT0 := hJ.trans_le hT
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  apply (le_log_iff_exp_le (by positivity)).2
  calc
    _ ≤ (q : ℝ) * J / (2 * 3.141593) := hL
    _ ≤ (q : ℝ) * T / (2 * 3.141593) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT hq.le) (by norm_num)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left pi_lt_d6.le (by norm_num))
private theorem tail_sqrt_frame_le {r f : ℝ} (hr : 0 ≤ r) (hf : 0 ≤ f)
    (hsq : (3.141593 : ℝ) * r / 2 ≤ f ^ 2) :
    √(2 * π) * √r / 2 ≤ f := by
  apply (sq_le_sq₀ (by positivity) hf).1
  rw [div_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt hr]
  nlinarith only [hsq, mul_le_mul_of_nonneg_right pi_lt_d6.le hr]
private theorem tail_upper_coeff {J L w f m n U : ℝ}
    (hJ : 0 < J) (hL : 0 < L) (hf : 0 ≤ f) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hw : 0 < w - 1 / (2 * J) - 1 / (J * L))
    (hU : ((1 + 5.6 / J) * f) *
      (1 / (w - 1 / (2 * J) - 1 / (J * L)) +
        3.141593 / (2 * J * (w - 1 / (2 * J)) * L) +
        (2 * 3.141593) * (m + n / L)) ≤ U) :
    ((1 + 5.6 / J) * f) *
      (1 / (w - 1 / (2 * J) - 1 / (J * L)) +
        π / (2 * J * (w - 1 / (2 * J)) * L) +
        2 * π * (m + n / L)) ≤ U := by
  have hv : 0 < w - 1 / (2 * J) := hw.trans_le (sub_le_self _ (by positivity))
  apply le_trans _ hU
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · exact add_le_add_right (div_le_div_of_nonneg_right pi_lt_d6.le (by positivity)) _
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pi_lt_d6.le (by norm_num)) (by positivity)
private theorem book_tail_scalar_mid_from_certificate (q : ℕ) [NeZero q] (δ T B : ℝ)
    (rl rh t₀ t₁ m n f a b : ℝ)
    (sLL xL AL eL eH : ℝ)
    (L₀ U₀ d₀ C₀ G₀ L₁ U₁ d₁ H₁ C₁ G₁ : ℝ)
    (hδ : δ ≠ 0) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hl : rl ≤ T / (π * δ) ^ 2) (hh : T / (π * δ) ^ 2 ≤ rh)
    (hB : 2 * B ≤ m * log ((q : ℝ) * T / (2 * π)) + n)
    (hEL : eL ≤ BookE.E rl) (hEH : eH ≤ BookE.E rh)
    (hRl : 0 < rl := by norm_num)
    (hFloor : t₀ ≤ 100 ∨ t₀ * rh ≤ 16 * (3.141592 : ℝ) ^ 2 := by norm_num)
    (hAngle : sLL ^ 2 ≤ 1 + rl ^ 2 ∧ 0 ≤ xL ∧ xL ^ 2 ≤ (sLL - 1) / 2 ∧
        2 * (AL / 2) ≤ BookT143Range.P19 xL := by norm_num [BookT143Range.P19])
    (hsA : a ≤ eL - 0.1598 := by norm_num)
    (hsB : b ≤ min ((eH / rh - 0.1065) * rl) ((eH / rh - 0.1065) * rh) := by norm_num [min_def])
    (hFrame : √(2 * π) * √rh / 2 ≤ f := by
      exact tail_sqrt_frame_le (by norm_num) (by norm_num) (by norm_num))
    (hM : 0 ≤ m := by norm_num) (hN : 0 ≤ n := by norm_num)
    (ht0 : 0 < t₀ := by norm_num) (ht1 : 0 < t₁ := by norm_num)
    (hl0 : 0 < L₀ := by norm_num) (hl1 : 0 < L₁ := by norm_num)
    (hLog0 : exp L₀ ≤ (q : ℝ) * t₀ / (2 * 3.141593) := by
      refine le_trans (exp_scaled_enclosure (by norm_num)
        (by norm_num [Real.expNear, Finset.sum_range_succ])).2 ?_
      norm_num [Real.expNear, Finset.sum_range_succ])
    (hLog1 : exp L₁ ≤ (q : ℝ) * t₁ / (2 * 3.141593) := by
      refine le_trans (exp_scaled_enclosure (by norm_num)
        (by norm_num [Real.expNear, Finset.sum_range_succ])).2 ?_
      norm_num [Real.expNear, Finset.sum_range_succ])
    (hR0 : 0 < AL / 2 - 1 / (2 * t₀) - 1 / (t₀ * L₀) := by norm_num)
    (hR1 : 0 < AL / 2 - 1 / (2 * t₁) - 1 / (t₁ * L₁) := by norm_num)
    (hU0 : ((1 + 5.6 / t₀) * f) *
      (1 / (AL / 2 - 1 / (2 * t₀) - 1 / (t₀ * L₀)) +
        π / (2 * t₀ * (AL / 2 - 1 / (2 * t₀)) * L₀) +
        2 * π * (m + n / L₀)) ≤ U₀ := by
      exact tail_upper_coeff (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (hU1 : ((1 + 5.6 / t₁) * f) *
      (1 / (AL / 2 - 1 / (2 * t₁) - 1 / (t₁ * L₁)) +
        π / (2 * t₁ * (AL / 2 - 1 / (2 * t₁)) * L₁) +
        2 * π * (m + n / L₁)) ≤ U₁ := by
      exact tail_upper_coeff (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (hd0 : 0 ≤ d₀ := by norm_num) (hd1 : 0 ≤ d₁ := by norm_num)
    (hD0 : d₀ ≤ 4.226 / (0.213 * rh) * (1 - 1 / (0.213 * (rl * t₀))) := by norm_num)
    (hD1 : d₁ ≤ 4.226 / (0.213 * rh) * (1 - 1 / (0.213 * (rl * t₁))) := by norm_num)
    (hc0 : 0 ≤ C₀ := by norm_num) (hg0 : 0 ≤ G₀ := by norm_num)
    (hc1 : 0 ≤ C₁ := by norm_num) (hg1 : 0 ≤ G₁ := by norm_num)
    (hA0 : C₀ ≤ ((4.226 - 1 / 10 ^ 6) / 0.1598) * exp (a * t₀) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_scaled_enclosure (by norm_num)
        (by norm_num [Real.expNear, Finset.sum_range_succ])).1 (by norm_num))
      norm_num [Real.expNear, Finset.sum_range_succ])
    (hG0 : G₀ ≤ d₀ * exp (b * t₀) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_scaled_enclosure (by norm_num)
        (by norm_num [Real.expNear, Finset.sum_range_succ])).1 (by norm_num))
      norm_num [Real.expNear, Finset.sum_range_succ])
    (hA1 : C₁ ≤ ((4.226 - 1 / 10 ^ 6) / 0.1598) * exp (a * H₁) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_scaled_enclosure (by norm_num)
        (by norm_num [Real.expNear, Finset.sum_range_succ])).1 (by norm_num))
      norm_num [Real.expNear, Finset.sum_range_succ])
    (hG1 : G₁ ≤ d₁ * exp (b * H₁) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_scaled_enclosure (by norm_num)
        (by norm_num [Real.expNear, Finset.sum_range_succ])).1 (by norm_num))
      norm_num [Real.expNear, Finset.sum_range_succ])
    (hEarly : U₀ ≤ C₀ + G₀ + min 0 (C₀ * a + G₀ * b) * (t₁ - t₀) := by norm_num [min_def])
    (hLateSlope : 0 ≤ C₁ * a + G₁ * b := by norm_num)
    (hLate : U₁ ≤ C₁ + G₁ + (C₁ * a + G₁ * b) * (t₁ - H₁) := by norm_num) :
    let L := log ((q : ℝ) * T / (2 * π))
    let c := 0.1065 / (π * δ) ^ 2
    bookEnv δ T * (L / (2 * π * rateMain q δ T) + 1 / (4 * T * rateInv δ T)) +
      2 * bookEnv δ T * B ≤
      (4.226 - 1 / 10 ^ 6) * (exp (-0.1598 * T) * L / (2 * π * 0.1598)) +
        4.226 * (exp (-c * T ^ 2) * (L / (2 * π)) *
          ((1 - 1 / (2 * c * T ^ 2)) / (2 * c * T))) := by
  obtain ⟨hsLL, hx0, hxL, hA⟩ := hAngle
  have hfloor : t₀ ≤ T := hFloor.elim
    (fun h => h.trans ((le_max_right _ _).trans hT))
    (fun h => tail_cell_height_ge hδ hT hh h)
  have hangle := tail_angle_ge_of_witness hRl hl hsLL hx0 hxL hA
  have ha := tail_exp_slope_ge hRl hl hEL hsA
  have hb := tail_gauss_slope_ge hRl hl hh hEH hsB
  by_cases hnear : T ≤ t₁
  · exact book_tail_scalar_cell q δ T B hδ hT hRl hl hh ht0 hfloor hl0
      (tail_log_ge ht0 hfloor hLog0) hangle hR0 hFrame hM hN hB hU0 ha hb hd0 hD0
      (two_tail_exp_ge_on_box hc0 hg0 hA0 hG0 hfloor hnear hEarly)
  · have hfar := (le_of_not_ge hnear)
    exact book_tail_scalar_cell q δ T B hδ hT hRl hl hh ht1 hfar hl1
      (tail_log_ge ht1 hfar hLog1) hangle hR1 hFrame hM hN hB hU1 ha hb hd1 hD1
      (two_tail_exp_ge_on_tail hc1 hg1 hA1 hG1 hfar hLateSlope hLate)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
private theorem book_tail_scalar_mid_three (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hrl : 1 ≤ T / (π * δ) ^ 2) (hru : T / (π * δ) ^ 2 ≤ 2) :
    let L := log (3 * T / (2 * π))
    let a := 0.1065 / (π * δ) ^ 2
    bookEnv δ T * (L / (2 * π * rateMain 3 δ T) + 1 / (4 * T * rateInv δ T)) +
      2 * bookEnv δ T * (ZeroCount1623.bookError 3 T) ≤
      (4.226 - 1 / 10 ^ 6) * (exp (-0.1598 * T) * L / (2 * π * 0.1598)) +
        4.226 * (exp (-a * T ^ 2) * (L / (2 * π)) *
          ((1 - 1 / (2 * a * T ^ 2)) / (2 * a * T))) := by
  let r := T / (π * δ) ^ 2
  have hpos : 0 < T := by linarith [(le_max_right (4 * π ^ 2 * |δ|) (100 : ℝ)).trans hT]
  have hpi : log (2 * π) ≤ 1.838 := by
    apply (log_le_iff_le_exp (by positivity)).2
    apply (show 2 * π ≤ (6.283186 : ℝ) by linarith [pi_lt_d6]).trans
    refine le_trans ?_ (exp_scaled_enclosure (by norm_num) (by norm_num [Real.expNear, Finset.sum_range_succ])).1
    norm_num [Real.expNear, Finset.sum_range_succ]
  have hs : log (3 * T) = log (3 * T / (2 * π)) + log (2 * π) := by
    rw [log_div (by positivity) (by positivity)]
    ring
  have hb : 2 * (ZeroCount1623.bookError 3 T) ≤ 0.3 * log (3 * T / (2 * π)) + 7.3294 := by
    norm_num only [ZeroCount1623.bookError, Nat.cast_ofNat]
    linarith
  rcases le_or_gt r 1.4140625 with hhi2 | hlo2
  · rcases le_or_gt r 1.3671875 with hhi4 | hlo4
    · rcases le_or_gt r 1.3125 with hhi6 | hlo6
      · rcases le_or_gt r 1.25 with hhi8 | hlo8
        · rcases le_or_gt r 1.125 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1 1.125 140.3676 145.3676 0.3 7.3294 1.329341 (-0.044944823) 0.006307023 1.4142135623 0.4550898605 0.427078583 0.114855177 0.126907902 4.20498 24.39971 17.04602 0.048136 41.31461 4.23999 24.23574 17.06631 145.3676 0.038448 42.688985 hδ hT hrl hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1) (sL := 1.4142135623) (sU := 1.4142135624) (XL := 0.4550898605) (uU := 1.0986841135) (A := 0.427078583) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.125) (sL := 1.5051993223) (sU := 1.5051993224) (XL := 0.5025929378) (uU := 1.1191959888) (A := 0.465719786) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.125 1.25 126.3308 131.3308 0.3 7.3294 1.401248 (-0.032892098) 0.004753043 1.5051993223 0.5025929378 0.465719786 0.126907902 0.138406159 4.09962 25.66341 15.34797 0.414699 27.978507 4.13844 25.46022 15.36793 131.3308 0.35181 28.688648 hδ hT hlo10.le hhi8 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.125) (sL := 1.5051993223) (sU := 1.5051993224) (XL := 0.5025929378) (uU := 1.1191959888) (A := 0.465719786) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.25) (sL := 1.6007810593) (sU := 1.6007810594) (XL := 0.5480789447) (uU := 1.1403466709) (A := 0.501366993) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.28125 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.25 1.28125 123.2496 128.2496 0.3 7.3294 1.418656 (-0.021393841) 0.004627632 1.6007810593 0.5480789447 0.501366993 0.138406159 0.141196448 4.07493 25.63808 15.01328 1.893263 26.556821 4.1147 25.42571 15.03167 128.2496 1.701198 27.211752 hδ hT hlo8.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.25) (sL := 1.6007810593) (sU := 1.6007810594) (XL := 0.5480789447) (uU := 1.1403466709) (A := 0.501366993) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.28125) (sL := 1.6253004529) (sU := 1.625300453) (XL := 0.5591513448) (uU := 1.1457094861) (A := 0.50984185) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.28125 1.3125 120.3151 125.3151 0.3 7.3294 1.435852 (-0.018603552) 0.004073149 1.6253004529 0.5591513448 0.50984185 0.141196448 0.143953745 4.05083 25.97693 14.65609 2.820167 23.924784 4.09155 25.75368 14.67446 125.3151 2.569672 24.44763 hδ hT hlo10.le hhi6 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.28125) (sL := 1.6253004529) (sU := 1.625300453) (XL := 0.5591513448) (uU := 1.1457094861) (A := 0.50984185) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3125) (sL := 1.6500473478) (sU := 1.6500473479) (XL := 0.5701084755) (uU := 1.1510967266) (A := 0.518150123) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
      · rcases le_or_gt r 1.34375 with hhi8 | hlo8
        · rcases le_or_gt r 1.328125 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.3125 1.328125 118.8996 123.8996 0.3 7.3294 1.444374 (-0.015846255) 0.003829243 1.6500473478 0.5701084755 0.518150123 0.143953745 0.145320142 4.039 26.09727 14.48921 4.018752 22.844202 4.08019 25.86869 14.50735 123.8996 3.712628 23.314949 hδ hT hlo6.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3125) (sL := 1.6500473478) (sU := 1.6500473479) (XL := 0.5701084755) (uU := 1.1510967266) (A := 0.518150123) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.328125) (sL := 1.662502937) (sU := 1.6625029371) (XL := 0.5755444974) (uU := 1.1537987124) (A := 0.522243052) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.328125 1.34375 117.5171 122.5171 0.3 7.3294 1.452845 (-0.014479858) 0.003527559 1.662502937 0.5755444974 0.522243052 0.145320142 0.146678435 4.0273 26.26829 14.32079 4.823278 21.677144 4.06897 26.03405 14.33892 122.5171 4.486418 22.090805 hδ hT hlo10.le hhi8 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.328125) (sL := 1.662502937) (sU := 1.6625029371) (XL := 0.5755444974) (uU := 1.1537987124) (A := 0.522243052) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.34375) (sL := 1.6750116604) (sU := 1.6750116605) (XL := 0.5809525197) (uU := 1.1565058713) (A := 0.526295843) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.3515625 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.34375 1.3515625 116.8378 121.8378 0.3 7.3294 1.457062 (-0.013121565) 0.003393422 1.6750116604 0.5809525197 0.526295843 0.146678435 0.147354558 4.02151 26.33026 14.24061 5.708693 21.169793 4.06341 26.09331 14.25863 121.8378 5.34618 21.559295 hδ hT hlo8.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.34375) (sL := 1.6750116604) (sU := 1.6750116605) (XL := 0.5809525197) (uU := 1.1565058713) (A := 0.526295843) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3515625) (sL := 1.6812855769) (sU := 1.681285577) (XL := 0.5836461157) (uU := 1.1578612994) (A := 0.528307341) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · rcases le_or_gt r 1.359375 with hhi12 | hlo12
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.3515625 1.359375 116.1663 121.1663 0.3 7.3294 1.461268 (-0.012445442) 0.003236528 1.6812855769 0.5836461157 0.528307341 0.147354558 0.148028674 4.01574 26.41616 14.15878 6.229798 20.62096 4.05788 26.17633 14.17679 125.6433 5.536699 21.290305 hδ hT hlo10.le hhi12 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3515625) (sL := 1.6812855769) (sU := 1.681285577) (XL := 0.5836461157) (uU := 1.1578612994) (A := 0.528307341) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.359375) (sL := 1.6875723364) (sU := 1.6875723365) (XL := 0.5863328135) (uU := 1.1592179124) (A := 0.53030899) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.359375 1.3671875 115.5025 120.5025 0.3 7.3294 1.465461 (-0.011771326) 0.003077631 1.6875723364 0.5863328135 0.53030899 0.148028674 0.148700788 4.01001 26.50207 14.07789 6.790111 20.087087 4.05239 26.25933 14.0959 132.717 5.544625 21.20709 hδ hT hlo12.le hhi4 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.359375) (sL := 1.6875723364) (sU := 1.6875723365) (XL := 0.5863328135) (uU := 1.1592179124) (A := 0.53030899) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3671875) (sL := 1.6938717956) (sU := 1.6938717957) (XL := 0.5890126465) (uU := 1.1605756752) (A := 0.532300851) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
    · rcases le_or_gt r 1.390625 with hhi6 | hlo6
      · rcases le_or_gt r 1.37890625 with hhi8 | hlo8
        · rcases le_or_gt r 1.375 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.3671875 1.375 114.8462 119.8462 0.3 7.3294 1.469642 (-0.011099212) 0.00291674 1.6938717956 0.5890126465 0.532300851 0.148700788 0.149370908 4.00431 26.58803 13.99792 7.391884 19.567751 4.04693 26.34238 14.01592 140.647 5.551199 21.124261 hδ hT hlo4.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3671875) (sL := 1.6938717956) (sU := 1.6938717957) (XL := 0.5890126465) (uU := 1.1605756752) (A := 0.532300851) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.375) (sL := 1.7001838135) (sU := 1.7001838136) (XL := 0.5916856485) (uU := 1.1619345536) (A := 0.534282985) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.375 1.37890625 114.5209 119.5209 0.3 7.3294 1.471728 (-0.010429092) 0.002843626 1.7001838135 0.5916856485 0.534282985 0.149370908 0.149705221 4.00148 26.61968 13.95949 8.010362 19.332967 4.04421 26.37266 13.97744 145.9507 5.771613 21.167594 hδ hT hlo10.le hhi8 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.375) (sL := 1.7001838135) (sU := 1.7001838136) (XL := 0.5916856485) (uU := 1.1619345536) (A := 0.534282985) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.37890625) (sL := 1.7033444884) (sU := 1.7033444885) (XL := 0.5930195984) (uU := 1.1626144006) (A := 0.535270423) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.3828125 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.37890625 1.3828125 114.1974 119.1974 0.3 7.3294 1.473811 (-0.010094779) 0.002761683 1.7033444884 0.5930195984 0.535270423 0.149705221 0.150039038 3.99865 26.66274 13.92006 8.350217 19.081238 4.0415 26.41425 13.93801 150.636 5.780255 21.12857 hδ hT hlo8.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.37890625) (sL := 1.7033444884) (sU := 1.7033444885) (XL := 0.5930195984) (uU := 1.1626144006) (A := 0.535270423) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3828125) (sL := 1.7065082508) (sU := 1.7065082509) (XL := 0.5943518531) (uU := 1.1632945137) (A := 0.536255452) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · rcases le_or_gt r 1.38671875 with hhi12 | hlo12
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.3828125 1.38671875 113.8757 123.8757 0.3 7.3294 1.475891 (-0.009760962) 0.002679243 1.7065082508 0.5943518531 0.536255452 0.150039038 0.150372359 3.99583 26.70581 13.88085 8.701963 18.832959 4.08 26.22304 13.91529 155.5405 5.794214 21.109362 hδ hT hlo10.le hhi12 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3828125) (sL := 1.7065082508) (sU := 1.7065082509) (XL := 0.5943518531) (uU := 1.1632945137) (A := 0.536255452) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.38671875) (sL := 1.7096750836) (sU := 1.7096750837) (XL := 0.5956824168) (uU := 1.1639748889) (A := 0.53723808) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.38671875 1.390625 113.5558 123.5558 0.3 7.3294 1.477968 (-0.009427641) 0.002596309 1.7096750836 0.5956824168 0.53723808 0.150372359 0.150705186 3.99301 26.74891 13.84187 9.065915 18.5881 4.07741 26.26334 13.87629 160.884 5.802729 21.070708 hδ hT hlo12.le hhi6 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.38671875) (sL := 1.7096750836) (sU := 1.7096750837) (XL := 0.5956824168) (uU := 1.1639748889) (A := 0.53723808) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.390625) (sL := 1.7128449698) (sU := 1.7128449699) (XL := 0.5970112937) (uU := 1.1646555221) (A := 0.538218314) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
      · rcases le_or_gt r 1.3984375 with hhi8 | hlo8
        · rcases le_or_gt r 1.39453125 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.390625 1.39453125 113.2377 123.2377 0.3 7.3294 1.480043 (-0.009094814) 0.002512881 1.7128449698 0.5970112937 0.538218314 0.150705186 0.151037518 3.99021 26.79199 13.8031 9.442391 18.346589 4.07484 26.3036 13.83752 166.6117 5.811172 21.032245 hδ hT hlo6.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.390625) (sL := 1.7128449698) (sU := 1.7128449699) (XL := 0.5970112937) (uU := 1.1646555221) (A := 0.538218314) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.39453125) (sL := 1.7160178924) (sU := 1.7160178925) (XL := 0.5983384879) (uU := 1.1653364091) (A := 0.539196161) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.39453125 1.3984375 112.9214 122.9214 0.3 7.3294 1.482114 (-0.008762482) 0.002428959 1.7160178924 0.5983384879 0.539196161 0.151037518 0.151369357 3.98741 26.8351 13.76454 9.831715 18.108379 4.07227 26.34388 13.79895 172.767 5.819516 20.993945 hδ hT hlo10.le hhi8 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.39453125) (sL := 1.7160178924) (sU := 1.7160178925) (XL := 0.5983384879) (uU := 1.1653364091) (A := 0.539196161) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3984375) (sL := 1.7191938347) (sU := 1.7191938348) (XL := 0.5996640037) (uU := 1.166017546) (A := 0.540171629) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.40234375 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.3984375 1.40234375 112.6069 127.6069 0.3 7.3294 1.484183 (-0.008430643) 0.002344544 1.7191938347 0.5996640037 0.540171629 0.151369357 0.151700703 3.98462 26.87822 13.72621 10.234215 17.873453 4.10967 26.16193 13.77579 179.2968 5.832801 20.973916 hδ hT hlo8.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3984375) (sL := 1.7191938347) (sU := 1.7191938348) (XL := 0.5996640037) (uU := 1.166017546) (A := 0.540171629) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.40234375) (sL := 1.7223727799) (sU := 1.72237278) (XL := 0.600987845) (uU := 1.1666989287) (A := 0.541144726) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · rcases le_or_gt r 1.40625 with hhi12 | hlo12
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.40234375 1.40625 112.2941 127.2941 0.3 7.3294 1.486248 (-0.008099297) 0.002259638 1.7223727799 0.600987845 0.541144726 0.151700703 0.152031558 3.98184 26.92133 13.68808 10.650234 17.641727 4.10722 26.20098 13.73765 186.4593 5.840963 20.935963 hδ hT hlo10.le hhi12 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.40234375) (sL := 1.7223727799) (sU := 1.72237278) (XL := 0.600987845) (uU := 1.1666989287) (A := 0.541144726) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.40625) (sL := 1.7255547115) (sU := 1.7255547116) (XL := 0.6023100163) (uU := 1.1673805532) (A := 0.542115459) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.40625 1.4140625 111.6737 131.6737 0.3 7.3294 1.490371 (-0.007768442) 0.002082569 1.7255547115 0.6023100163 0.542115459 0.152031558 0.152691796 3.9763 27.01848 13.6113 11.106766 17.175193 4.14105 26.0784 13.67501 200.587 5.566889 20.765729 hδ hT hlo12.le hhi2 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.40625) (sL := 1.7255547115) (sU := 1.7255547116) (XL := 0.6023100163) (uU := 1.1673805532) (A := 0.542115459) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4140625) (sL := 1.7319274678) (sU := 1.7319274679) (XL := 0.6049493647) (uU := 1.1687445119) (A := 0.544049863) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
  · rcases le_or_gt r 1.4765625 with hhi4 | hlo4
    · rcases le_or_gt r 1.4453125 with hhi6 | hlo6
      · rcases le_or_gt r 1.4296875 with hhi8 | hlo8
        · rcases le_or_gt r 1.421875 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.4140625 1.421875 111.0601 136.0601 0.3 7.3294 1.494482 (-0.007108204) 0.001909835 1.7319274678 0.6049493647 0.544049863 0.152691796 0.153350075 3.97079 27.1047 13.53653 12.008891 16.734894 4.17382 25.95378 13.61317 219.3695 5.560909 20.697127 hδ hT hlo2.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4140625) (sL := 1.7319274678) (sU := 1.7319274679) (XL := 0.6049493647) (uU := 1.1687445119) (A := 0.544049863) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.421875) (sL := 1.738311973) (sU := 1.7383119731) (XL := 0.6075820821) (uU := 1.1701093909) (A := 0.545974899) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.421875 1.4296875 110.4532 140.4532 0.3 7.3294 1.498583 (-0.006449925) 0.001735151 1.738311973 0.6075820821 0.545974899 0.153350075 0.154006404 3.96531 27.19099 13.46257 12.970406 16.306499 4.20559 25.83725 13.55118 242.0977 5.548751 20.625895 hδ hT hlo10.le hhi8 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.421875) (sL := 1.738311973) (sU := 1.7383119731) (XL := 0.6075820821) (uU := 1.1701093909) (A := 0.545974899) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4296875) (sL := 1.7447080981) (sU := 1.7447080982) (XL := 0.6102082013) (uU := 1.1714751595) (A := 0.547890627) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.4375 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.4296875 1.4375 109.8529 144.8529 0.3 7.3294 1.502671 (-0.005793596) 0.00155852 1.7447080981 0.6102082013 0.547890627 0.154006404 0.154660787 3.95986 27.27728 13.38941 13.994185 15.889676 4.23644 25.72798 13.4891 270.1565 5.528448 20.551294 hδ hT hlo8.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4296875) (sL := 1.7447080981) (sU := 1.7447080982) (XL := 0.6102082013) (uU := 1.1714751595) (A := 0.547890627) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4375) (sL := 1.7511157157) (sU := 1.7511157158) (XL := 0.6128277554) (uU := 1.1728417873) (A := 0.549797105) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.4375 1.4453125 109.2591 159.2591 0.3 7.3294 1.506749 (-0.005139213) 0.001379951 1.7511157157 0.6128277554 0.549797105 0.154660787 0.155313232 3.95444 27.36364 13.31705 15.083168 15.484119 4.33125 25.30709 13.44588 305.4482 5.503154 20.494856 hδ hT hlo10.le hhi6 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4375) (sL := 1.7511157157) (sU := 1.7511157158) (XL := 0.6128277554) (uU := 1.1728417873) (A := 0.549797105) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4453125) (sL := 1.7575347002) (sU := 1.7575347003) (XL := 0.615440777) (uU := 1.1742092447) (A := 0.551694392) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
      · rcases le_or_gt r 1.4609375 with hhi8 | hlo8
        · rcases le_or_gt r 1.453125 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.4453125 1.453125 108.6717 168.6717 0.3 7.3294 1.510816 (-0.004486768) 0.001199447 1.7575347002 0.615440777 0.551694392 0.155313232 0.155963744 3.94905 27.45003 13.24547 16.240377 15.089499 4.38867 25.0832 13.39064 351.6933 5.458197 20.417473 hδ hT hlo6.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4453125) (sL := 1.7575347002) (sU := 1.7575347003) (XL := 0.615440777) (uU := 1.1742092447) (A := 0.551694392) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.453125) (sL := 1.7639649275) (sU := 1.7639649276) (XL := 0.6180472989) (uU := 1.1755775023) (A := 0.553582546) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.453125 1.4609375 108.0905 168.0905 0.3 7.3294 1.514872 (-0.003836256) 0.001017018 1.7639649275 0.6180472989 0.553582546 0.155963744 0.15661233 3.94369 27.53646 13.17465 17.468905 14.705507 4.38522 25.14663 13.31954 414.87 5.384569 20.310947 hδ hT hlo10.le hhi8 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.453125) (sL := 1.7639649275) (sU := 1.7639649276) (XL := 0.6180472989) (uU := 1.1755775023) (A := 0.553582546) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4609375) (sL := 1.770406275) (sU := 1.7704062751) (XL := 0.6206473535) (uU := 1.1769465314) (A := 0.555461624) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.46875 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.4609375 1.46875 107.5156 167.5156 0.3 7.3294 1.518917 (-0.00318767) 0.000832668 1.770406275 0.6206473535 0.555461624 0.15661233 0.157258996 3.93836 27.62292 13.10458 18.7719 14.331847 4.3818 25.20998 13.2492 505.8184 5.273544 20.188509 hδ hT hlo8.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4609375) (sL := 1.770406275) (sU := 1.7704062751) (XL := 0.6206473535) (uU := 1.1769465314) (A := 0.555461624) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.46875) (sL := 1.7768586219) (sU := 1.776858622) (XL := 0.6232409734) (uU := 1.1783163035) (A := 0.557331683) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · rcases le_or_gt r 1.47265625 with hhi12 | hlo12
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.46875 1.47265625 107.2304 167.2304 0.3 7.3294 1.520936 (-0.002541004) 0.000741747 1.7768586219 0.6232409734 0.557331683 0.157258996 0.157581611 3.9357 27.65602 13.0709 20.138078 14.152959 4.38009 25.23189 13.21499 586.4113 5.959648 20.415986 hδ hT hlo10.le hhi12 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.46875) (sL := 1.7768586219) (sU := 1.776858622) (XL := 0.6232409734) (uU := 1.1783163035) (A := 0.557331683) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.47265625) (sL := 1.7800888827) (sU := 1.7800888828) (XL := 0.6245353803) (uU := 1.1790014595) (A := 0.558263348) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.47265625 1.4765625 106.9467 166.9467 0.3 7.3294 1.522951 (-0.002218389) 0.000648123 1.7800888827 0.6245353803 0.558263348 0.157581611 0.157903749 3.93305 27.69931 13.03632 20.860053 13.971946 4.37839 25.26357 13.18027 672.1838 5.953145 20.376381 hδ hT hlo12.le hhi4 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.47265625) (sL := 1.7800888827) (sU := 1.7800888828) (XL := 0.6245353803) (uU := 1.1790014595) (A := 0.558263348) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4765625) (sL := 1.7833218487) (sU := 1.7833218488) (XL := 0.6258281907) (uU := 1.1796867909) (A := 0.559192781) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
    · rcases le_or_gt r 1.49609375 with hhi6 | hlo6
      · rcases le_or_gt r 1.484375 with hhi8 | hlo8
        · rcases le_or_gt r 1.48046875 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.4765625 1.48046875 106.6645 166.6645 0.3 7.3294 1.524964 (-0.001896251) 0.000554021 1.7833218487 0.6258281907 0.559192781 0.157903749 0.158225409 3.93041 27.74262 13.00193 21.602795 13.793393 4.3767 25.29524 13.14574 787.4316 5.941234 20.335111 hδ hT hlo4.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4765625) (sL := 1.7833218487) (sU := 1.7833218488) (XL := 0.6258281907) (uU := 1.1796867909) (A := 0.559192781) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.48046875) (sL := 1.7865575052) (sU := 1.7865575053) (XL := 0.6271194085) (uU := 1.1803722941) (A := 0.560119986) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.48046875 1.484375 106.3839 166.3839 0.3 7.3294 1.526975 (-0.001574591) 0.000459443 1.7865575052 0.6271194085 0.560119986 0.158225409 0.158546593 3.92777 27.78597 12.96771 22.366722 13.617248 4.37502 25.32689 13.11139 950.4966 5.920622 20.29101 hδ hT hlo10.le hhi8 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.48046875) (sL := 1.7865575052) (sU := 1.7865575053) (XL := 0.6271194085) (uU := 1.1803722941) (A := 0.560119986) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.484375) (sL := 1.7897958376) (sU := 1.7897958377) (XL := 0.6284090378) (uU := 1.181057966) (A := 0.561044973) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.48828125 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.484375 1.48828125 106.1046 166.1046 0.3 7.3294 1.528983 (-0.001253407) 0.000364389 1.7897958376 0.6284090378 0.561044973 0.158546593 0.158867302 3.92515 27.82927 12.93368 23.152277 13.443498 4.37334 25.35854 13.07722 1198.9242 5.884636 20.241687 hδ hT hlo8.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.484375) (sL := 1.7897958376) (sU := 1.7897958377) (XL := 0.6284090378) (uU := 1.181057966) (A := 0.561044973) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.48828125) (sL := 1.7930368314) (sU := 1.7930368315) (XL := 0.6296970824) (uU := 1.181743803) (A := 0.561967747) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · rcases le_or_gt r 1.4921875 with hhi12 | hlo12
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.48828125 1.4921875 105.8269 165.8269 0.3 7.3294 1.530988 (-0.000932698) 0.000268862 1.7930368314 0.6296970824 0.561967747 0.158867302 0.159187537 3.92252 27.87265 12.89982 23.959882 13.272095 4.37166 25.39019 13.04323 1623.4744 5.817517 20.18132 hδ hT hlo10.le hhi12 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.48828125) (sL := 1.7930368314) (sU := 1.7930368315) (XL := 0.6296970824) (uU := 1.181743803) (A := 0.561967747) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4921875) (sL := 1.7962804722) (sU := 1.7962804723) (XL := 0.6309835466) (uU := 1.1824298018) (A := 0.562888317) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.4921875 1.49609375 105.5506 165.5506 0.3 7.3294 1.532991 (-0.000612463) 0.000172861 1.7962804722 0.6309835466 0.562888317 0.159187537 0.159507298 3.91991 27.91599 12.86615 24.789981 13.103022 4.37 25.42179 13.00941 2514.1415 5.670437 20.090912 hδ hT hlo12.le hhi6 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4921875) (sL := 1.7962804722) (sU := 1.7962804723) (XL := 0.6309835466) (uU := 1.1824298018) (A := 0.562888317) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.49609375) (sL := 1.7995267457) (sU := 1.7995267458) (XL := 0.6322684341) (uU := 1.1831159592) (A := 0.563806688) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
      · rcases le_or_gt r 1.5 with hhi8 | hlo8
        · rcases le_or_gt r 1.498046875 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.49609375 1.498046875 105.4129 165.4129 0.3 7.3294 1.533991 (-0.000292702) 0.000124844 1.7995267457 0.6322684341 0.563806688 0.159507298 0.159667 3.91861 27.9327 12.84989 25.64198 13.020082 4.36916 25.43288 12.9929 3742.7611 8.842515 20.731659 hδ hT hlo6.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.49609375) (sL := 1.7995267457) (sU := 1.7995267458) (XL := 0.6322684341) (uU := 1.1831159592) (A := 0.563806688) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.498046875) (sL := 1.8011508653) (sU := 1.8011508654) (XL := 0.6329102879) (uU := 1.1834590964) (A := 0.564265051) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.498046875 1.5 105.2757 165.2757 0.3 7.3294 1.534991 (-0.000133) 0.000076485 1.8011508653 0.6329102879 0.564265051 0.159667 0.159826585 3.9173 27.95444 12.83316 26.077784 12.936877 4.36834 25.44865 12.9761 6039.7317 11.843756 20.595152 hδ hT hlo10.le hhi8 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.498046875) (sL := 1.8011508653) (sU := 1.8011508654) (XL := 0.6329102879) (uU := 1.1834590964) (A := 0.564265051) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.5) (sL := 1.8027756377) (sU := 1.8027756378) (XL := 0.6335517491) (uU := 1.1838022719) (A := 0.564722867) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.625 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.5 1.625 100 160 0.3 7.3294 1.597669 0.000026585 (-0.003263942) 1.8027756377 0.6335517491 0.564722867 0.159826585 0.169798558 3.86589 29.44283 11.82731 26.515883 8.533627 4.33589 26.64584 11.97062 1220.9932 27.317992 0.222506 hδ hT hlo8.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.5) (sL := 1.8027756377) (sU := 1.8027756378) (XL := 0.6335517491) (uU := 1.1838022719) (A := 0.564722867) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.625) (sL := 1.9080421903) (sU := 1.9080421904) (XL := 0.6738108749) (uU := 1.2058279709) (A := 0.59292385) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · rcases le_or_gt r 1.75 with hhi12 | hlo12
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.625 1.75 100 105 0.3 7.3294 1.657979 0.009998558 (-0.007064647) 1.9080421903 0.6738108749 0.59292385 0.169798558 0.179310354 3.86589 30.242 11.0098 71.875937 5.432059 3.91468 29.89668 11.0254 105 75.560551 5.25096 hδ hT hlo10.le hhi12 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.625) (sL := 1.9080421903) (sU := 1.9080421904) (XL := 0.6738108749) (uU := 1.2058279709) (A := 0.59292385) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.75) (sL := 2.015564437) (sU := 2.0155644371) (XL := 0.7125883934) (uU := 1.2279178387) (A := 0.619098238) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
            · exact book_tail_scalar_mid_from_certificate 3 δ T (ZeroCount1623.bookError 3 T) 1.75 2 100 105 0.3 7.3294 1.772454 0.019510354 (-0.0159875) 2.015564437 0.7125883934 0.619098238 0.179310354 0.1970125 3.86589 32.04812 9.65405 186.069709 1.951551 3.91468 31.68048 9.66672 105 205.136 1.803985 hδ hT hlo12.le hru hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.75) (sL := 2.015564437) (sU := 2.0155644371) (XL := 0.7125883934) (uU := 1.2279178387) (A := 0.619098238) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 2) (sL := 2.2360679774) (sU := 2.2360679775) (XL := 0.7861513777) (uU := 1.2720196496) (A := 0.666044651) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
private theorem book_tail_scalar_mid_one (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hrl : 1 ≤ T / (π * δ) ^ 2) (hru : T / (π * δ) ^ 2 ≤ 2) :
    let L := log (((1 : ℕ) : ℝ) * T / (2 * π))
    let a := 0.1065 / (π * δ) ^ 2
    bookEnv δ T * (L / (2 * π * rateMain ((1 : ℕ) : ℝ) δ T) + 1 / (4 * T * rateInv δ T)) +
      2 * bookEnv δ T * ((0.17 * log T + 2)) ≤
      (4.226 - 1 / 10 ^ 6) * (exp (-0.1598 * T) * L / (2 * π * 0.1598)) +
        4.226 * (exp (-a * T ^ 2) * (L / (2 * π)) *
          ((1 - 1 / (2 * a * T ^ 2)) / (2 * a * T))) := by
  let r := T / (π * δ) ^ 2
  have hpos : 0 < T := by linarith [(le_max_right (4 * π ^ 2 * |δ|) (100 : ℝ)).trans hT]
  have hpi : log (2 * π) ≤ 1.838 := by
    apply (log_le_iff_le_exp (by positivity)).2
    apply (show 2 * π ≤ (6.283186 : ℝ) by linarith [pi_lt_d6]).trans
    refine le_trans ?_ (exp_scaled_enclosure (by norm_num) (by norm_num [Real.expNear, Finset.sum_range_succ])).1
    norm_num [Real.expNear, Finset.sum_range_succ]
  have hs : log (((1 : ℕ) : ℝ) * T) = log (((1 : ℕ) : ℝ) * T / (2 * π)) + log (2 * π) := by
    rw [log_div (by positivity) (by positivity)]
    ring
  have hb : 2 * ((0.17 * log T + 2)) ≤ 0.34 * log (((1 : ℕ) : ℝ) * T / (2 * π)) + 4.625 := by
    simp only [Nat.cast_one, one_mul] at hs ⊢
    linarith
  rcases le_or_gt r 1.4140625 with hhi2 | hlo2
  · rcases le_or_gt r 1.3671875 with hhi4 | hlo4
    · rcases le_or_gt r 1.3125 with hhi6 | hlo6
      · rcases le_or_gt r 1.25 with hhi8 | hlo8
        · rcases le_or_gt r 1.125 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1 1.125 140.3676 145.3676 0.34 4.625 1.329341 (-0.044944823) 0.006307023 1.4142135623 0.4550898605 0.427078583 0.114855177 0.126907902 3.10637 22.56498 17.04602 0.048136 41.31461 3.14137 22.383 17.06631 145.3676 0.038448 42.688985 hδ hT hrl hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1) (sL := 1.4142135623) (sU := 1.4142135624) (XL := 0.4550898605) (uU := 1.0986841135) (A := 0.427078583) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.125) (sL := 1.5051993223) (sU := 1.5051993224) (XL := 0.5025929378) (uU := 1.1191959888) (A := 0.465719786) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.125 1.25 126.3308 131.3308 0.34 4.625 1.401248 (-0.032892098) 0.004753043 1.5051993223 0.5025929378 0.465719786 0.126907902 0.138406159 3.00101 23.79035 15.34797 0.414699 27.978507 3.03983 23.56181 15.36793 131.3308 0.35181 28.688648 hδ hT hlo10.le hhi8 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.125) (sL := 1.5051993223) (sU := 1.5051993224) (XL := 0.5025929378) (uU := 1.1191959888) (A := 0.465719786) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.25) (sL := 1.6007810593) (sU := 1.6007810594) (XL := 0.5480789447) (uU := 1.1403466709) (A := 0.501366993) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.28125 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.25 1.28125 123.2496 128.2496 0.34 4.625 1.418656 (-0.021393841) 0.004627632 1.6007810593 0.5480789447 0.501366993 0.138406159 0.141196448 2.97632 23.75553 15.01328 1.893263 26.556821 3.01609 23.51588 15.03167 128.2496 1.701198 27.211752 hδ hT hlo8.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.25) (sL := 1.6007810593) (sU := 1.6007810594) (XL := 0.5480789447) (uU := 1.1403466709) (A := 0.501366993) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.28125) (sL := 1.6253004529) (sU := 1.625300453) (XL := 0.5591513448) (uU := 1.1457094861) (A := 0.50984185) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.28125 1.3125 120.3151 125.3151 0.34 4.625 1.435852 (-0.018603552) 0.004073149 1.6253004529 0.5591513448 0.50984185 0.141196448 0.143953745 2.95222 24.08853 14.65609 2.820167 23.924784 2.99294 23.83581 14.67446 125.3151 2.569672 24.44763 hδ hT hlo10.le hhi6 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.28125) (sL := 1.6253004529) (sU := 1.625300453) (XL := 0.5591513448) (uU := 1.1457094861) (A := 0.50984185) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3125) (sL := 1.6500473478) (sU := 1.6500473479) (XL := 0.5701084755) (uU := 1.1510967266) (A := 0.518150123) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
      · rcases le_or_gt r 1.34375 with hhi8 | hlo8
        · rcases le_or_gt r 1.328125 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.3125 1.328125 118.8996 123.8996 0.34 4.625 1.444374 (-0.015846255) 0.003829243 1.6500473478 0.5701084755 0.518150123 0.143953745 0.145320142 2.94039 24.20595 14.48921 4.018752 22.844202 2.98158 23.94678 14.50735 123.8996 3.712628 23.314949 hδ hT hlo6.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3125) (sL := 1.6500473478) (sU := 1.6500473479) (XL := 0.5701084755) (uU := 1.1510967266) (A := 0.518150123) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.328125) (sL := 1.662502937) (sU := 1.6625029371) (XL := 0.5755444974) (uU := 1.1537987124) (A := 0.522243052) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.328125 1.34375 117.5171 122.5171 0.34 4.625 1.452845 (-0.014479858) 0.003527559 1.662502937 0.5755444974 0.522243052 0.145320142 0.146678435 2.92869 24.37469 14.32079 4.823278 21.677144 2.97036 24.10869 14.33892 122.5171 4.486418 22.090805 hδ hT hlo10.le hhi8 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.328125) (sL := 1.662502937) (sU := 1.6625029371) (XL := 0.5755444974) (uU := 1.1537987124) (A := 0.522243052) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.34375) (sL := 1.6750116604) (sU := 1.6750116605) (XL := 0.5809525197) (uU := 1.1565058713) (A := 0.526295843) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.3515625 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.34375 1.3515625 116.8378 121.8378 0.34 4.625 1.457062 (-0.013121565) 0.003393422 1.6750116604 0.5809525197 0.526295843 0.146678435 0.147354558 2.92289 24.43548 14.24061 5.708693 21.169793 2.9648 24.16613 14.25863 121.8378 5.34618 21.559295 hδ hT hlo8.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.34375) (sL := 1.6750116604) (sU := 1.6750116605) (XL := 0.5809525197) (uU := 1.1565058713) (A := 0.526295843) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3515625) (sL := 1.6812855769) (sU := 1.681285577) (XL := 0.5836461157) (uU := 1.1578612994) (A := 0.528307341) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · rcases le_or_gt r 1.359375 with hhi12 | hlo12
            · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.3515625 1.359375 116.1663 121.1663 0.34 4.625 1.461268 (-0.012445442) 0.003236528 1.6812855769 0.5836461157 0.528307341 0.147354558 0.148028674 2.91713 24.52035 14.15878 6.229798 20.62096 2.95927 24.24757 14.17679 125.6433 5.536699 21.290305 hδ hT hlo10.le hhi12 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3515625) (sL := 1.6812855769) (sU := 1.681285577) (XL := 0.5836461157) (uU := 1.1578612994) (A := 0.528307341) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.359375) (sL := 1.6875723364) (sU := 1.6875723365) (XL := 0.5863328135) (uU := 1.1592179124) (A := 0.53030899) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
            · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.359375 1.3671875 115.5025 120.5025 0.34 4.625 1.465461 (-0.011771326) 0.003077631 1.6875723364 0.5863328135 0.53030899 0.148028674 0.148700788 2.9114 24.60533 14.07789 6.790111 20.087087 2.95378 24.32904 14.0959 132.717 5.544625 21.20709 hδ hT hlo12.le hhi4 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.359375) (sL := 1.6875723364) (sU := 1.6875723365) (XL := 0.5863328135) (uU := 1.1592179124) (A := 0.53030899) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3671875) (sL := 1.6938717956) (sU := 1.6938717957) (XL := 0.5890126465) (uU := 1.1605756752) (A := 0.532300851) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
    · rcases le_or_gt r 1.390625 with hhi6 | hlo6
      · rcases le_or_gt r 1.37890625 with hhi8 | hlo8
        · rcases le_or_gt r 1.375 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.3671875 1.375 114.8462 119.8462 0.34 4.625 1.469642 (-0.011099212) 0.00291674 1.6938717956 0.5890126465 0.532300851 0.148700788 0.149370908 2.9057 24.69043 13.99792 7.391884 19.567751 2.94832 24.4106 14.01592 140.647 5.551199 21.124261 hδ hT hlo4.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3671875) (sL := 1.6938717956) (sU := 1.6938717957) (XL := 0.5890126465) (uU := 1.1605756752) (A := 0.532300851) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.375) (sL := 1.7001838135) (sU := 1.7001838136) (XL := 0.5916856485) (uU := 1.1619345536) (A := 0.534282985) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.375 1.37890625 114.5209 119.5209 0.34 4.625 1.471728 (-0.010429092) 0.002843626 1.7001838135 0.5916856485 0.534282985 0.149370908 0.149705221 2.90287 24.72158 13.95949 8.010362 19.332967 2.9456 24.44008 13.97744 145.9507 5.771613 21.167594 hδ hT hlo10.le hhi8 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.375) (sL := 1.7001838135) (sU := 1.7001838136) (XL := 0.5916856485) (uU := 1.1619345536) (A := 0.534282985) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.37890625) (sL := 1.7033444884) (sU := 1.7033444885) (XL := 0.5930195984) (uU := 1.1626144006) (A := 0.535270423) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.3828125 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.37890625 1.3828125 114.1974 119.1974 0.34 4.625 1.473811 (-0.010094779) 0.002761683 1.7033444884 0.5930195984 0.535270423 0.149705221 0.150039038 2.90004 24.76426 13.92006 8.350217 19.081238 2.94289 24.48097 13.93801 150.636 5.780255 21.12857 hδ hT hlo8.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.37890625) (sL := 1.7033444884) (sU := 1.7033444885) (XL := 0.5930195984) (uU := 1.1626144006) (A := 0.535270423) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3828125) (sL := 1.7065082508) (sU := 1.7065082509) (XL := 0.5943518531) (uU := 1.1632945137) (A := 0.536255452) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · rcases le_or_gt r 1.38671875 with hhi12 | hlo12
            · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.3828125 1.38671875 113.8757 123.8757 0.34 4.625 1.475891 (-0.009760962) 0.002679243 1.7065082508 0.5943518531 0.536255452 0.150039038 0.150372359 2.89722 24.80694 13.88085 8.701963 18.832959 2.98139 24.25791 13.91529 155.5405 5.794214 21.109362 hδ hT hlo10.le hhi12 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3828125) (sL := 1.7065082508) (sU := 1.7065082509) (XL := 0.5943518531) (uU := 1.1632945137) (A := 0.536255452) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.38671875) (sL := 1.7096750836) (sU := 1.7096750837) (XL := 0.5956824168) (uU := 1.1639748889) (A := 0.53723808) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
            · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.38671875 1.390625 113.5558 123.5558 0.34 4.625 1.477968 (-0.009427641) 0.002596309 1.7096750836 0.5956824168 0.53723808 0.150372359 0.150705186 2.8944 24.8497 13.84187 9.065915 18.5881 2.9788 24.29726 13.87629 160.884 5.802729 21.070708 hδ hT hlo12.le hhi6 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.38671875) (sL := 1.7096750836) (sU := 1.7096750837) (XL := 0.5956824168) (uU := 1.1639748889) (A := 0.53723808) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.390625) (sL := 1.7128449698) (sU := 1.7128449699) (XL := 0.5970112937) (uU := 1.1646555221) (A := 0.538218314) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
      · rcases le_or_gt r 1.3984375 with hhi8 | hlo8
        · rcases le_or_gt r 1.39453125 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.390625 1.39453125 113.2377 123.2377 0.34 4.625 1.480043 (-0.009094814) 0.002512881 1.7128449698 0.5970112937 0.538218314 0.150705186 0.151037518 2.8916 24.89243 13.8031 9.442391 18.346589 2.97622 24.33662 13.83752 166.6117 5.811172 21.032245 hδ hT hlo6.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.390625) (sL := 1.7128449698) (sU := 1.7128449699) (XL := 0.5970112937) (uU := 1.1646555221) (A := 0.538218314) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.39453125) (sL := 1.7160178924) (sU := 1.7160178925) (XL := 0.5983384879) (uU := 1.1653364091) (A := 0.539196161) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.39453125 1.3984375 112.9214 122.9214 0.34 4.625 1.482114 (-0.008762482) 0.002428959 1.7160178924 0.5983384879 0.539196161 0.151037518 0.151369357 2.8888 24.93521 13.76454 9.831715 18.108379 2.97365 24.37598 13.79895 172.767 5.819516 20.993945 hδ hT hlo10.le hhi8 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.39453125) (sL := 1.7160178924) (sU := 1.7160178925) (XL := 0.5983384879) (uU := 1.1653364091) (A := 0.539196161) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3984375) (sL := 1.7191938347) (sU := 1.7191938348) (XL := 0.5996640037) (uU := 1.166017546) (A := 0.540171629) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.40234375 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.3984375 1.40234375 112.6069 127.6069 0.34 4.625 1.484183 (-0.008430643) 0.002344544 1.7191938347 0.5996640037 0.540171629 0.151369357 0.151700703 2.88601 24.97802 13.72621 10.234215 17.873453 3.01106 24.16433 13.77579 179.2968 5.832801 20.973916 hδ hT hlo8.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.3984375) (sL := 1.7191938347) (sU := 1.7191938348) (XL := 0.5996640037) (uU := 1.166017546) (A := 0.540171629) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.40234375) (sL := 1.7223727799) (sU := 1.72237278) (XL := 0.600987845) (uU := 1.1666989287) (A := 0.541144726) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · rcases le_or_gt r 1.40625 with hhi12 | hlo12
            · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.40234375 1.40625 112.2941 127.2941 0.34 4.625 1.486248 (-0.008099297) 0.002259638 1.7223727799 0.600987845 0.541144726 0.151700703 0.152031558 2.88323 25.02082 13.68808 10.650234 17.641727 3.00861 24.20224 13.73765 186.4593 5.840963 20.935963 hδ hT hlo10.le hhi12 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.40234375) (sL := 1.7223727799) (sU := 1.72237278) (XL := 0.600987845) (uU := 1.1666989287) (A := 0.541144726) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.40625) (sL := 1.7255547115) (sU := 1.7255547116) (XL := 0.6023100163) (uU := 1.1673805532) (A := 0.542115459) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
            · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.40625 1.4140625 111.6737 131.6737 0.34 4.625 1.490371 (-0.007768442) 0.002082569 1.7255547115 0.6023100163 0.542115459 0.152031558 0.152691796 2.87769 25.11751 13.6113 11.106766 17.175193 3.04243 24.05119 13.67501 200.587 5.566889 20.765729 hδ hT hlo12.le hhi2 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.40625) (sL := 1.7255547115) (sU := 1.7255547116) (XL := 0.6023100163) (uU := 1.1673805532) (A := 0.542115459) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4140625) (sL := 1.7319274678) (sU := 1.7319274679) (XL := 0.6049493647) (uU := 1.1687445119) (A := 0.544049863) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
  · rcases le_or_gt r 1.4765625 with hhi4 | hlo4
    · rcases le_or_gt r 1.4453125 with hhi6 | hlo6
      · rcases le_or_gt r 1.4296875 with hhi8 | hlo8
        · rcases le_or_gt r 1.421875 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.4140625 1.421875 111.0601 136.0601 0.34 4.625 1.494482 (-0.007108204) 0.001909835 1.7319274678 0.6049493647 0.544049863 0.152691796 0.153350075 2.87218 25.20324 13.53653 12.008891 16.734894 3.0752 23.89996 13.61317 219.3695 5.560909 20.697127 hδ hT hlo2.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4140625) (sL := 1.7319274678) (sU := 1.7319274679) (XL := 0.6049493647) (uU := 1.1687445119) (A := 0.544049863) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.421875) (sL := 1.738311973) (sU := 1.7383119731) (XL := 0.6075820821) (uU := 1.1701093909) (A := 0.545974899) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.421875 1.4296875 110.4532 140.4532 0.34 4.625 1.498583 (-0.006449925) 0.001735151 1.738311973 0.6075820821 0.545974899 0.153350075 0.154006404 2.8667 25.28911 13.46257 12.970406 16.306499 3.10698 23.75851 13.55118 242.0977 5.548751 20.625895 hδ hT hlo10.le hhi8 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.421875) (sL := 1.738311973) (sU := 1.7383119731) (XL := 0.6075820821) (uU := 1.1701093909) (A := 0.545974899) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4296875) (sL := 1.7447080981) (sU := 1.7447080982) (XL := 0.6102082013) (uU := 1.1714751595) (A := 0.547890627) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.4375 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.4296875 1.4375 109.8529 144.8529 0.34 4.625 1.502671 (-0.005793596) 0.00155852 1.7447080981 0.6102082013 0.547890627 0.154006404 0.154660787 2.86125 25.37504 13.38941 13.994185 15.889676 3.13783 23.62594 13.4891 270.1565 5.528448 20.551294 hδ hT hlo8.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4296875) (sL := 1.7447080981) (sU := 1.7447080982) (XL := 0.6102082013) (uU := 1.1714751595) (A := 0.547890627) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4375) (sL := 1.7511157157) (sU := 1.7511157158) (XL := 0.6128277554) (uU := 1.1728417873) (A := 0.549797105) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.4375 1.4453125 109.2591 159.2591 0.34 4.625 1.506749 (-0.005139213) 0.001379951 1.7511157157 0.6128277554 0.549797105 0.154660787 0.155313232 2.85583 25.4611 13.31705 15.083168 15.484119 3.23264 23.15141 13.44588 305.4482 5.503154 20.494856 hδ hT hlo10.le hhi6 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4375) (sL := 1.7511157157) (sU := 1.7511157158) (XL := 0.6128277554) (uU := 1.1728417873) (A := 0.549797105) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4453125) (sL := 1.7575347002) (sU := 1.7575347003) (XL := 0.615440777) (uU := 1.1742092447) (A := 0.551694392) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
      · rcases le_or_gt r 1.4609375 with hhi8 | hlo8
        · rcases le_or_gt r 1.453125 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.4453125 1.453125 108.6717 168.6717 0.34 4.625 1.510816 (-0.004486768) 0.001199447 1.7575347002 0.615440777 0.551694392 0.155313232 0.155963744 2.85044 25.54725 13.24547 16.240377 15.089499 3.29006 22.89668 13.39064 351.6933 5.458197 20.417473 hδ hT hlo6.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4453125) (sL := 1.7575347002) (sU := 1.7575347003) (XL := 0.615440777) (uU := 1.1742092447) (A := 0.551694392) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.453125) (sL := 1.7639649275) (sU := 1.7639649276) (XL := 0.6180472989) (uU := 1.1755775023) (A := 0.553582546) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.453125 1.4609375 108.0905 168.0905 0.34 4.625 1.514872 (-0.003836256) 0.001017018 1.7639649275 0.6180472989 0.553582546 0.155963744 0.15661233 2.84508 25.6335 13.17465 17.468905 14.705507 3.28661 22.95558 13.31954 414.87 5.384569 20.310947 hδ hT hlo10.le hhi8 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.453125) (sL := 1.7639649275) (sU := 1.7639649276) (XL := 0.6180472989) (uU := 1.1755775023) (A := 0.553582546) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4609375) (sL := 1.770406275) (sU := 1.7704062751) (XL := 0.6206473535) (uU := 1.1769465314) (A := 0.555461624) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.46875 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.4609375 1.46875 107.5156 167.5156 0.34 4.625 1.518917 (-0.00318767) 0.000832668 1.770406275 0.6206473535 0.555461624 0.15661233 0.157258996 2.83974 25.71989 13.10458 18.7719 14.331847 3.28318 23.01446 13.2492 505.8184 5.273544 20.188509 hδ hT hlo8.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4609375) (sL := 1.770406275) (sU := 1.7704062751) (XL := 0.6206473535) (uU := 1.1769465314) (A := 0.555461624) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.46875) (sL := 1.7768586219) (sU := 1.776858622) (XL := 0.6232409734) (uU := 1.1783163035) (A := 0.557331683) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · rcases le_or_gt r 1.47265625 with hhi12 | hlo12
            · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.46875 1.47265625 107.2304 167.2304 0.34 4.625 1.520936 (-0.002541004) 0.000741747 1.7768586219 0.6232409734 0.557331683 0.157258996 0.157581611 2.83709 25.75282 13.0709 20.138078 14.152959 3.28148 23.03404 13.21499 586.4113 5.959648 20.415986 hδ hT hlo10.le hhi12 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.46875) (sL := 1.7768586219) (sU := 1.776858622) (XL := 0.6232409734) (uU := 1.1783163035) (A := 0.557331683) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.47265625) (sL := 1.7800888827) (sU := 1.7800888828) (XL := 0.6245353803) (uU := 1.1790014595) (A := 0.558263348) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
            · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.47265625 1.4765625 106.9467 166.9467 0.34 4.625 1.522951 (-0.002218389) 0.000648123 1.7800888827 0.6245353803 0.558263348 0.157581611 0.157903749 2.83444 25.79609 13.03632 20.860053 13.971946 3.27978 23.06349 13.18027 672.1838 5.953145 20.376381 hδ hT hlo12.le hhi4 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.47265625) (sL := 1.7800888827) (sU := 1.7800888828) (XL := 0.6245353803) (uU := 1.1790014595) (A := 0.558263348) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4765625) (sL := 1.7833218487) (sU := 1.7833218488) (XL := 0.6258281907) (uU := 1.1796867909) (A := 0.559192781) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
    · rcases le_or_gt r 1.49609375 with hhi6 | hlo6
      · rcases le_or_gt r 1.484375 with hhi8 | hlo8
        · rcases le_or_gt r 1.48046875 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.4765625 1.48046875 106.6645 166.6645 0.34 4.625 1.524964 (-0.001896251) 0.000554021 1.7833218487 0.6258281907 0.559192781 0.157903749 0.158225409 2.8318 25.83939 13.00193 21.602795 13.793393 3.27809 23.09292 13.14574 787.4316 5.941234 20.335111 hδ hT hlo4.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4765625) (sL := 1.7833218487) (sU := 1.7833218488) (XL := 0.6258281907) (uU := 1.1796867909) (A := 0.559192781) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.48046875) (sL := 1.7865575052) (sU := 1.7865575053) (XL := 0.6271194085) (uU := 1.1803722941) (A := 0.560119986) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.48046875 1.484375 106.3839 166.3839 0.34 4.625 1.526975 (-0.001574591) 0.000459443 1.7865575052 0.6271194085 0.560119986 0.158225409 0.158546593 2.82916 25.88276 12.96771 22.366722 13.617248 3.27641 23.12234 13.11139 950.4966 5.920622 20.29101 hδ hT hlo10.le hhi8 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.48046875) (sL := 1.7865575052) (sU := 1.7865575053) (XL := 0.6271194085) (uU := 1.1803722941) (A := 0.560119986) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.484375) (sL := 1.7897958376) (sU := 1.7897958377) (XL := 0.6284090378) (uU := 1.181057966) (A := 0.561044973) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.48828125 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.484375 1.48828125 106.1046 166.1046 0.34 4.625 1.528983 (-0.001253407) 0.000364389 1.7897958376 0.6284090378 0.561044973 0.158546593 0.158867302 2.82653 25.92613 12.93368 23.152277 13.443498 3.27473 23.15177 13.07722 1198.9242 5.884636 20.241687 hδ hT hlo8.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.484375) (sL := 1.7897958376) (sU := 1.7897958377) (XL := 0.6284090378) (uU := 1.181057966) (A := 0.561044973) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.48828125) (sL := 1.7930368314) (sU := 1.7930368315) (XL := 0.6296970824) (uU := 1.181743803) (A := 0.561967747) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · rcases le_or_gt r 1.4921875 with hhi12 | hlo12
            · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.48828125 1.4921875 105.8269 165.8269 0.34 4.625 1.530988 (-0.000932698) 0.000268862 1.7930368314 0.6296970824 0.561967747 0.158867302 0.159187537 2.82391 25.9695 12.89982 23.959882 13.272095 3.27305 23.18121 13.04323 1623.4744 5.817517 20.18132 hδ hT hlo10.le hhi12 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.48828125) (sL := 1.7930368314) (sU := 1.7930368315) (XL := 0.6296970824) (uU := 1.181743803) (A := 0.561967747) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4921875) (sL := 1.7962804722) (sU := 1.7962804723) (XL := 0.6309835466) (uU := 1.1824298018) (A := 0.562888317) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
            · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.4921875 1.49609375 105.5506 165.5506 0.34 4.625 1.532991 (-0.000612463) 0.000172861 1.7962804722 0.6309835466 0.562888317 0.159187537 0.159507298 2.8213 26.01289 12.86615 24.789981 13.103022 3.27138 23.21063 13.00941 2514.1415 5.670437 20.090912 hδ hT hlo12.le hhi6 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.4921875) (sL := 1.7962804722) (sU := 1.7962804723) (XL := 0.6309835466) (uU := 1.1824298018) (A := 0.562888317) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.49609375) (sL := 1.7995267457) (sU := 1.7995267458) (XL := 0.6322684341) (uU := 1.1831159592) (A := 0.563806688) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
      · rcases le_or_gt r 1.5 with hhi8 | hlo8
        · rcases le_or_gt r 1.498046875 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.49609375 1.498046875 105.4129 165.4129 0.34 4.625 1.533991 (-0.000292702) 0.000124844 1.7995267457 0.6322684341 0.563806688 0.159507298 0.159667 2.81999 26.02966 12.84989 25.64198 13.020082 3.27055 23.22056 12.9929 3742.7611 8.842515 20.731659 hδ hT hlo6.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.49609375) (sL := 1.7995267457) (sU := 1.7995267458) (XL := 0.6322684341) (uU := 1.1831159592) (A := 0.563806688) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.498046875) (sL := 1.8011508653) (sU := 1.8011508654) (XL := 0.6329102879) (uU := 1.1834590964) (A := 0.564265051) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.498046875 1.5 105.2757 165.2757 0.34 4.625 1.534991 (-0.000133) 0.000076485 1.8011508653 0.6329102879 0.564265051 0.159667 0.159826585 2.81869 26.05137 12.83316 26.077784 12.936877 3.26972 23.23527 12.9761 6039.7317 11.843756 20.595152 hδ hT hlo10.le hhi8 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.498046875) (sL := 1.8011508653) (sU := 1.8011508654) (XL := 0.6329102879) (uU := 1.1834590964) (A := 0.564265051) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.5) (sL := 1.8027756377) (sU := 1.8027756378) (XL := 0.6335517491) (uU := 1.1838022719) (A := 0.564722867) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
        · rcases le_or_gt r 1.625 with hhi10 | hlo10
          · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.5 1.625 100 160 0.34 4.625 1.597669 0.000026585 (-0.003263942) 1.8027756377 0.6335517491 0.564722867 0.159826585 0.169798558 2.76728 27.51881 11.82731 26.515883 8.533627 3.23728 24.35712 11.97062 1220.9932 27.317992 0.222506 hδ hT hlo8.le hhi10 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.5) (sL := 1.8027756377) (sU := 1.8027756378) (XL := 0.6335517491) (uU := 1.1838022719) (A := 0.564722867) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.625) (sL := 1.9080421903) (sU := 1.9080421904) (XL := 0.6738108749) (uU := 1.2058279709) (A := 0.59292385) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
          · rcases le_or_gt r 1.75 with hhi12 | hlo12
            · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.625 1.75 100 105 0.34 4.625 1.657979 0.009998558 (-0.007064647) 1.9080421903 0.6738108749 0.59292385 0.169798558 0.179310354 2.76728 28.24258 11.0098 71.875937 5.432059 2.81607 27.84143 11.0254 105 75.560551 5.25096 hδ hT hlo10.le hhi12 hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.625) (sL := 1.9080421903) (sU := 1.9080421904) (XL := 0.6738108749) (uU := 1.2058279709) (A := 0.59292385) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 1.75) (sL := 2.015564437) (sU := 2.0155644371) (XL := 0.7125883934) (uU := 1.2279178387) (A := 0.619098238) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))
            · exact book_tail_scalar_mid_from_certificate 1 δ T ((0.17 * log T + 2)) 1.75 2 100 105 0.34 4.625 1.772454 0.019510354 (-0.0159875) 2.015564437 0.7125883934 0.619098238 0.179310354 0.1970125 2.76728 29.90824 9.65405 186.069709 1.951551 2.81607 29.48111 9.66672 105 205.136 1.803985 hδ hT hlo12.le hru hb (le_trans (by norm_num) (BookT143Range.E_at (b := 1.75) (sL := 2.015564437) (sU := 2.0155644371) (XL := 0.7125883934) (uU := 1.2279178387) (A := 0.619098238) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19])))) (le_trans (by norm_num) (BookT143Range.E_at (b := 2) (sL := 2.2360679774) (sU := 2.2360679775) (XL := 0.7861513777) (uU := 1.2720196496) (A := 0.666044651) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BookT143Range.atanA_19 (by norm_num) (by norm_num [BookT143Range.P19]))))

private theorem large_scalar_conductor_reduction_s16
    (hThree : ∀ (δ T : ℝ), δ ≠ 0 → max (4 * π ^ 2 * |δ|) 100 ≤ T →
    bookEnv δ T * (log (3 * T / (2 * π)) / (2 * π * rateMain 3 δ T) +
        1 / (4 * T * rateInv δ T)) + 2 * bookEnv δ T * ZeroCount1623.bookError 3 T ≤
      (4.226 - 1 / 10 ^ 6) * (exp (-0.1598 * T) * log (3 * T / (2 * π)) / (2 * π * 0.1598)) +
        4.226 * (exp (-(0.1065 / (π * δ) ^ 2) * T ^ 2) * (log (3 * T / (2 * π)) / (2 * π)) *
          ((1 - 1 / (2 * (0.1065 / (π * δ) ^ 2) * T ^ 2)) /
            (2 * (0.1065 / (π * δ) ^ 2) * T))))
    (q : ℕ) (hq : 3 ≤ q) (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    bookEnv δ T * (log (q * T / (2 * π)) / (2 * π * rateMain q δ T) +
        1 / (4 * T * rateInv δ T)) + 2 * bookEnv δ T * ZeroCount1623.bookError q T ≤
      (4.226 - 1 / 10 ^ 6) * (exp (-0.1598 * T) * log (q * T / (2 * π)) / (2 * π * 0.1598)) +
        4.226 * (exp (-(0.1065 / (π * δ) ^ 2) * T ^ 2) * (log (q * T / (2 * π)) / (2 * π)) *
          ((1 - 1 / (2 * (0.1065 / (π * δ) ^ 2) * T ^ 2)) /
            (2 * (0.1065 / (π * δ) ^ 2) * T))) := by
    have : NeZero q := ⟨by omega⟩
    have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
    have hT0 : 0 < T := by linarith
    let L (n : ℕ) := log ((n : ℝ) * T / (2 * π))
    let leftover := 1 / (4 * T * rateInv δ T) + 0.3 * log (2 * π) + 6.778
    let lhs (n : ℕ) := bookEnv δ T * (L n / (2 * π * rateMain n δ T) +
      1 / (4 * T * rateInv δ T)) + 2 * bookEnv δ T * ZeroCount1623.bookError n T
    let α := 0.1065 / (π * δ) ^ 2
    let coeff := (4.226 - 1 / 10 ^ 6) * exp (-0.1598 * T) / (2 * π * 0.1598) +
      4.226 * exp (-α * T ^ 2) / (2 * π) * ((1 - 1 / (2 * α * T ^ 2)) / (2 * α * T))
    have hconst (n : ℕ) :
        (4.226 - 1 / 10 ^ 6) * (exp (-0.1598 * T) * L n / (2 * π * 0.1598)) +
        4.226 * (exp (-α * T ^ 2) * (L n / (2 * π)) *
          ((1 - 1 / (2 * α * T ^ 2)) / (2 * α * T))) = L n * coeff := by
      dsimp only [coeff]
      ring
    have hsmall : lhs 3 ≤ L 3 * coeff := by
      have h := hThree δ T hδ hT
      change lhs 3 ≤ _ at h
      exact h.trans_eq (hconst 3)
    change lhs q ≤ _
    rw [hconst q]
    have hLpos (n : ℕ) (hn : 1 ≤ n) : 0 < L n := by
      dsimp only [L]
      apply Real.log_pos
      rw [lt_div_iff₀ (by positivity), one_mul]
      have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hnt : T ≤ (n : ℝ) * T := by simpa using mul_le_mul_of_nonneg_right hnr hT0.le
      linarith [Real.pi_lt_four]
    have hL3 := hLpos 3 (by norm_num)
    have hLq := hLpos q (by omega)
    have hLmono : L 3 ≤ L q := by
      have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hq
      exact Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqr hT0.le) (by positivity))
    obtain ⟨hR3, hRi⟩ := book_tail_rates_pos 3 δ T hδ hT
    have hRq := (book_tail_rates_pos q δ T hδ hT).1
    have hRmono : rateMain 3 δ T ≤ rateMain q δ T := by
      change rateInv δ T - 1 / (T * L 3) ≤ rateInv δ T - 1 / (T * L q)
      exact sub_le_sub_left (one_div_le_one_div_of_le (mul_pos hT0 hL3)
        (mul_le_mul_of_nonneg_left hLmono hT0.le)) _
    have hrem : 0 ≤ leftover := by
      have hlog : 0 ≤ log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
      dsimp [leftover]
      positivity
    have hnormalize (n : ℕ) (hn : 0 < (n : ℝ)) (hLn : 0 < L n)
        (hRn : 0 < rateMain n δ T) :
        lhs n / L n = bookEnv δ T * (1 / (2 * π * rateMain n δ T) + 0.3 + leftover / L n) := by
      have hlog : log ((n : ℝ) * T) = L n + log (2 * π) := by
        dsimp only [L]
        rw [Real.log_div (by positivity) (by positivity)]
        ring
      dsimp only [lhs, leftover, ZeroCount1623.bookError]
      rw [hlog]
      field_simp [hLn.ne', hRn.ne', hRi.ne', hT0.ne', Real.pi_ne_zero]
      ring
    have hnorm : lhs q / L q ≤ lhs 3 / L 3 := by
      rw [hnormalize q (by positivity) hLq hRq, hnormalize 3 (by norm_num) hL3 hR3]
      apply mul_le_mul_of_nonneg_left _ ((bookEnv_pos_s16 δ hδ hT0).le)
      apply add_le_add
      · have hcoef : 0 < 2 * π := by positivity
        exact add_le_add_left
          (one_div_le_one_div_of_le (mul_pos hcoef hR3)
            (mul_le_mul_of_nonneg_left hRmono hcoef.le)) 0.3
      · exact div_le_div_of_nonneg_left hrem hL3 hLmono
    have hfinal : lhs q / L q ≤ coeff := hnorm.trans ((div_le_iff₀ hL3).2 (by
      rwa [mul_comm coeff]))
    exact (div_le_iff₀ hLq).mp hfinal |>.trans_eq (mul_comm coeff (L q))

/-- LEAF: the scalar inequality behind P0014 Lemma 4.5, page 41, for q >= 3, between closed
forms only: phi(T) (L / (2 pi R) + 1 / (4 T R1) + 2 (0.15 log(q T) + 3.389)) is at most
4.226 - 10^(-6) times the lower bound of expTail plus 4.226 times that of gaussTail. HARD.
No integrals, no zeros. Numerics: left over right at most 0.964, at q = 3, delta 2.92,
T 115.3, r 1.37; scan delta 0.001 to 10^5, T up to 100 times its floor, q up to 10^12. -/
theorem large_scalar (q : ℕ) (hq : 3 ≤ q) (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    bookEnv δ T * (log (q * T / (2 * π)) / (2 * π * rateMain q δ T) +
        1 / (4 * T * rateInv δ T)) + 2 * bookEnv δ T * ZeroCount1623.bookError q T ≤
      (4.226 - 1 / 10 ^ 6) * (exp (-0.1598 * T) * log (q * T / (2 * π)) / (2 * π * 0.1598)) +
        4.226 * (exp (-(0.1065 / (π * δ) ^ 2) * T ^ 2) * (log (q * T / (2 * π)) / (2 * π)) *
          ((1 - 1 / (2 * (0.1065 / (π * δ) ^ 2) * T ^ 2)) / (2 * (0.1065 / (π * δ) ^ 2) * T))) := by
  refine large_scalar_conductor_reduction_s16 ?_ q hq δ T hδ hT
  intro δ T hδ hT
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hp : 0 < (π * δ) ^ 2 := by positivity
  have hB := (le_max_left _ _).trans (book_tail_boundary_error_le 3 hT100)
  by_cases hlow : T ≤ (π * δ) ^ 2
  · exact large_scalar_of_outer_ratio 3 δ T _ hδ hT (Or.inl hlow) hB
  by_cases hhigh : 2 * (π * δ) ^ 2 ≤ T
  · exact large_scalar_of_outer_ratio 3 δ T _ hδ hT (Or.inr hhigh) hB
  exact book_tail_scalar_mid_three δ T hδ hT
    ((le_div_iff₀ hp).mpr (by linarith)) ((div_le_iff₀ hp).mpr (le_of_not_ge hhigh))

/-- LEAF: the scalar inequality behind P0014 Lemma 4.5, page 41, for q = 1, with the boundary
term 2 phi(T) (0.17 log T + 2) of the count of Trudgian 2012. HARD. No integrals, no zeros.
Numerics: left over right at most 0.895, at delta 2.92, T 115.3. -/
theorem large_scalar_zeta (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    bookEnv δ T * (log (((1 : ℕ) : ℝ) * T / (2 * π)) / (2 * π * rateMain ((1 : ℕ) : ℝ) δ T) +
        1 / (4 * T * rateInv δ T)) + 2 * bookEnv δ T * (0.17 * log T + 2) ≤
      (4.226 - 1 / 10 ^ 6) *
          (exp (-0.1598 * T) * log (((1 : ℕ) : ℝ) * T / (2 * π)) / (2 * π * 0.1598)) +
        4.226 * (exp (-(0.1065 / (π * δ) ^ 2) * T ^ 2) *
          (log (((1 : ℕ) : ℝ) * T / (2 * π)) / (2 * π)) *
          ((1 - 1 / (2 * (0.1065 / (π * δ) ^ 2) * T ^ 2)) / (2 * (0.1065 / (π * δ) ^ 2) * T))) := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hp : 0 < (π * δ) ^ 2 := by positivity
  have hB' := (le_max_right _ _).trans (book_tail_boundary_error_le 1 hT100)
  have hB : 2 * (0.17 * log T + 2) ≤ 4.2 * log (((1 : ℕ) : ℝ) * T / (2 * π)) := by
    simpa only [Nat.cast_one, one_mul] using hB'
  by_cases hlow : T ≤ (π * δ) ^ 2
  · exact large_scalar_of_outer_ratio 1 δ T _ hδ hT (Or.inl hlow) hB
  by_cases hhigh : 2 * (π * δ) ^ 2 ≤ T
  · exact large_scalar_of_outer_ratio 1 δ T _ hδ hT (Or.inr hhigh) hB
  exact book_tail_scalar_mid_one δ T hδ hT
    ((le_div_iff₀ hp).mpr (by linarith)) ((div_le_iff₀ hp).mpr (le_of_not_ge hhigh))

/-- PROVED from the LEAFs `bookEnv_integral_le`, `gaussTail_lower` and `large_scalar`, with
the proved `expTail_lower` and `S16SmallBound.smallBound_le_expTail`. The exact statement of
the HARD LEAF `S16LargeSide.large_budget_numeric`. -/
theorem large_budget_numeric_S16 (q : ℕ) (hq : 3 ≤ q) (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity q t) +
        2 * bookEnv δ T * ZeroCount1623.bookError q T ≤
      4.226 * (TailIntegral123.expTailIntegral q T +
        TailIntegral123.gaussianTailIntegral q δ T) - smallBound q δ T := by
  haveI : NeZero q := ⟨by omega⟩
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have h1 := bookEnv_integral_le q δ T hδ hT
  have h2 := expTail_lower q T hT100
  have h3 := gaussTail_lower q δ T hδ hT
  have h4 := S16SmallBound.smallBound_le_expTail q δ T hT
  have h5 := large_scalar q hq δ T hδ hT
  linarith

/-- Match check: the assembly has exactly the type of the HARD LEAF it splits. -/
example : type_of% @S16LargeSide.large_budget_numeric =
    type_of% @large_budget_numeric_S16 := rfl

/-- PROVED from the LEAFs `bookEnv_integral_le`, `gaussTail_lower` and `large_scalar_zeta`,
with the proved `expTail_lower` and `S16SmallBound.smallBound_le_expTail`. The exact statement
of the HARD LEAF `S16LargeSide.large_budget_numeric_zeta`. -/
theorem large_budget_numeric_zeta_S16 (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∫ t in Set.Ioi T, bookEnv δ t * TailIntegral123.countDensity ((1 : ℕ) : ℝ) t) +
        2 * bookEnv δ T * (0.17 * log T + 2) ≤
      4.226 * (TailIntegral123.expTailIntegral ((1 : ℕ) : ℝ) T +
        TailIntegral123.gaussianTailIntegral ((1 : ℕ) : ℝ) δ T) - smallBound 1 δ T := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have h1 := bookEnv_integral_le 1 δ T hδ hT
  have h2 := expTail_lower 1 T hT100
  have h3 := gaussTail_lower 1 δ T hδ hT
  have h4 := S16SmallBound.smallBound_le_expTail 1 δ T hT
  have h5 := large_scalar_zeta δ T hδ hT
  linarith

/-- Match check: the assembly has exactly the type of the HARD LEAF it splits. -/
example : type_of% @S16LargeSide.large_budget_numeric_zeta =
    type_of% @large_budget_numeric_zeta_S16 := rfl

end LeanLab.HelfgottMajor.S16LargeNumeric

#print axioms LeanLab.HelfgottMajor.S16LargeNumeric.gaussTail_lower
#print axioms LeanLab.HelfgottMajor.S16LargeNumeric.expTail_lower
#print axioms LeanLab.HelfgottMajor.S16LargeNumeric.large_budget_numeric_S16
#print axioms LeanLab.HelfgottMajor.S16LargeNumeric.large_budget_numeric_zeta_S16
