import LeanLab.HardyLittlewood1923.U1482ZeroCount
import LeanLab.HelfgottMajor.SPLIT_tail_mass_conj_shift
import LeanLab.HelfgottMajor.Decomp503a
import LeanLab.HelfgottMajor.TailIntegral123

/-!
Split of `SplitGaussian123.tail_mass_window_nonneg_shift` for positive shift.
P0014 Lemma 4.5, page 41, displays 4.33 to 4.35, via Helfgott Part IV,
Theorem 15.1 page 380, Lemma 16.9 page 431, and Lemma 16.14 pages 437 to 439.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SplitGaussian123
open Real MeasureTheory LeanLab.HelfgottArcs
open scoped ComplexConjugate

/-- The decreasing majorant of Helfgott Part IV, Lemma 16.14, display 16.34, page 437,
at constant 5.6. Identical to `S16LargeSide.bookEnv`, defined here to avoid an import cycle
through `Gaussian123Base`. -/
noncomputable def windowBookEnv (δ t : ℝ) : ℝ :=
  (1 + 5.6 / t) * (√(2 * π) * min 1 (√t / (2 * π * |δ|))) *
    exp (-BookE.E (t / (π * δ) ^ 2) * t)


/-! ## Helpers for this file, added in the 2026-12-04 pass

The envelope `windowBookEnv` is the book's `phi` of Part IV display 16.34. Two facts about it
are needed by the one sided partial summation `tail_window_lower_bookEnv_sum_le`: it is
nonnegative; it is antitone on `[T, oo)` for `T >= max (4 pi |delta|) 40`; and the product
`windowBookEnv delta t * countDensity q t` is integrable on `(T, oo)`.

Both are proved elsewhere in the lab but not importable here: `S16EnvMono` and `S16EnvProof`
both import `S16LargeCount`, whose closure already reaches this file through
`Gaussian123Base -> SPLIT_Gaussian123Base_tail_mass_of_corollary`, so importing either would be
a cycle. The proofs below are those two files' proofs, transplanted verbatim with `bookEnv`
renamed to `windowBookEnv`, every declaration prefixed `wtw_`, and `private` dropped so that
`#print axioms` can name them. `S16LargeCount.bookEnv_nonneg` is replaced by
`wtw_windowBookEnv_nonneg`, proved here. -/

/-- The envelope is nonnegative at positive heights. -/
theorem wtw_windowBookEnv_nonneg (δ t : ℝ) (ht : 0 < t) : 0 ≤ windowBookEnv δ t := by
  unfold windowBookEnv
  have h1 : 0 ≤ 1 + 5.6 / t := by positivity
  have h2 : 0 ≤ min 1 (√t / (2 * π * |δ|)) := le_min zero_le_one (by positivity)
  have h3 : 0 ≤ √(2 * π) := sqrt_nonneg _
  have h4 : 0 ≤ exp (-BookE.E (t / (π * δ) ^ 2) * t) := (exp_pos _).le
  exact mul_nonneg (mul_nonneg h1 (mul_nonneg h3 h2)) h4


/-! ### Transplanted antitone proof (from `S16EnvMono`) -/
/-- PROVED. Derivative of H_c(x) = ((x - c) sin x - cos x) / cos^2 x. -/
theorem wtw_H_hasDeriv_aux (c : ℝ) {x : ℝ} (hc : 0 < cos x) :
    HasDerivAt (fun y : ℝ => ((y - c) * sin y - cos y) / cos y ^ 2)
      (((1 * sin x + (x - c) * cos x - -sin x) * cos x ^ 2 -
      ((x - c) * sin x - cos x) * (2 * cos x ^ (2 - 1) * -sin x)) / (cos x ^ 2) ^ 2) x :=
  (((((hasDerivAt_id x).sub_const c).mul (hasDerivAt_sin x)).sub (hasDerivAt_cos x)).div
    ((hasDerivAt_cos x).pow 2) (by positivity))

/-- PROVED. H_c is nondecreasing on [c, pi/2): its derivative is
(x - c) cos x (cos^2 x + 2 sin^2 x) / cos^4 x. -/
theorem wtw_H_mono_aux (c : ℝ) (hc0 : 0 ≤ c) :
    MonotoneOn (fun y : ℝ => ((y - c) * sin y - cos y) / cos y ^ 2) (Set.Ico c (π / 2)) := by
  have hcos : ∀ x ∈ Set.Ico c (π / 2), 0 < cos x := fun x hx =>
    cos_pos_of_mem_Ioo ⟨by have := pi_pos; linarith [hx.1], hx.2⟩
  apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
  · intro x hx
    exact (wtw_H_hasDeriv_aux c (hcos x hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    exact (wtw_H_hasDeriv_aux c (hcos x ⟨hx.1.le, hx.2⟩)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    have hc := hcos x ⟨hx.1.le, hx.2⟩
    rw [(wtw_H_hasDeriv_aux c hc).deriv]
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
theorem wtw_ang_aux {r : ℝ} (hr : 0 < r) :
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
theorem wtw_rE_tangent_aux {r1 r2 : ℝ} (h1 : 0 < r1) (h : r1 ≤ r2) :
    arccos (1 / BookE.ups r1) / 2 * (r2 - r1) ≤ r2 * BookE.E r2 - r1 * BookE.E r1 := by
  have h2 : 0 < r2 := lt_of_lt_of_le h1 h
  obtain ⟨c1, e1, f1⟩ := wtw_ang_aux h1
  obtain ⟨c2, e2, f2⟩ := wtw_ang_aux h2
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
  have hm := wtw_H_mono_aux (arccos (1 / BookE.ups r1)) hx0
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
theorem wtw_arccos_ups_lower_aux {r : ℝ} (h0 : 0 < r) (h4 : r ≤ 4) :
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

/-- LEAF: book Part IV, Lemma 16.14, proof, page 438, "E is increasing", in the form used:
r E(r) is nondecreasing on r > 0, E of display 15.2. MEDIUM.
Route: r E(r) = r arccos(1/upsilon(r))/2 - (upsilon(r) - 1) has derivative
arccos(1/upsilon(r))/2 >= 0; checked with mpmath at r = 0.01, 0.5, 2, 4, 50 to 12 digits.
A monotone E that is nonnegative gives the same; this form needs only one derivative. -/
theorem wtw_rE_mono {r1 r2 : ℝ} (h1 : 0 < r1) (h : r1 ≤ r2) :
    r1 * BookE.E r1 ≤ r2 * BookE.E r2 := by
  have ht := wtw_rE_tangent_aux h1 h
  have ha : 0 ≤ arccos (1 / BookE.ups r1) / 2 :=
    div_nonneg (arccos_nonneg _) (by norm_num)
  have hm : 0 ≤ arccos (1 / BookE.ups r1) / 2 * (r2 - r1) := mul_nonneg ha (by linarith)
  linarith

/-- LEAF: book Part IV, Lemma 16.14, proof, pages 438 and 439: for
4 pi abs delta <= a <= b <= (2 pi delta)^2, sqrt t e^(- E(r) t) with r = t / (pi delta)^2 is
no larger at b than at a. MEDIUM.
Route in the book: (log(sqrt t e^(- E(r) t)))' = 1/(2t) - g'(t) with
g'(t) t >= 0.11198 t^2 / (pi delta)^2 > 1/2, `BookL1614.decreasing_step`, where
g(t) = E(r) t and g'(t) = arccos(1/upsilon(r))/2 by the derivative of `wtw_rE_mono`.
Numerics: no failure on 20000 random triples, delta from 0.3 to 10^6. -/
theorem wtw_sqrt_exp_antitone_low (δ : ℝ) (hδ : δ ≠ 0) {a b : ℝ} (ha : 4 * π * |δ| ≤ a)
    (hab : a ≤ b) (hb : b ≤ (2 * π * |δ|) ^ 2) :
    √b * exp (-BookE.E (b / (π * δ) ^ 2) * b) ≤ √a * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by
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
  have hA := wtw_rE_tangent_aux hr1 (div_le_div_of_nonneg_right hab hp.le)
  have hB := wtw_arccos_ups_lower_aux hr1 hr4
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

/-- PROVED from the LEAF `wtw_rE_mono`. For p > 0 the factor e^(- E(t/p) t) decreases in t > 0. -/
theorem wtw_exp_E_antitone {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hab : a ≤ b) :
    exp (-BookE.E (b / p) * b) ≤ exp (-BookE.E (a / p) * a) := by
  have h := wtw_rE_mono (div_pos ha hp) (div_le_div_of_nonneg_right hab hp.le)
  have h1 : BookE.E (a / p) * a = (a / p * BookE.E (a / p)) * p := by field_simp
  have h2 : BookE.E (b / p) * b = (b / p * BookE.E (b / p)) * p := by field_simp
  have h3 := mul_le_mul_of_nonneg_right h hp.le
  apply exp_le_exp.mpr
  linarith

/-- PROVED from the LEAFs `wtw_rE_mono` and `wtw_sqrt_exp_antitone_low`. The exact statement of the
MEDIUM LEAF `S16LargeCount.windowBookEnv_antitone`: book Part IV, Lemma 16.14, page 437, last claim. -/
theorem windowBookEnv_antitone_S16 (δ T : ℝ) (hδ : δ ≠ 0) (hT : max (4 * π * |δ|) 40 ≤ T) :
    AntitoneOn (windowBookEnv δ) (Set.Ici T) := by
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
  have hk := wtw_exp_E_antitone hp ha0 hab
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
      · have hB := wtw_sqrt_exp_antitone_low δ hδ (hTδ.trans haT) hab hcb
        calc min 1 (√b / d) * exp (-BookE.E (b / (π * δ) ^ 2) * b)
            ≤ √b / d * exp (-BookE.E (b / (π * δ) ^ 2) * b) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hkb.le
          _ = (√b * exp (-BookE.E (b / (π * δ) ^ 2) * b)) / d := by ring
          _ ≤ (√a * exp (-BookE.E (a / (π * δ) ^ 2) * a)) / d :=
              div_le_div_of_nonneg_right hB hd.le
          _ = √a / d * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by ring
      · have hB := wtw_sqrt_exp_antitone_low δ hδ (hTδ.trans haT) hcase.le (le_refl (d ^ 2))
        have hk2 := wtw_exp_E_antitone hp (by positivity : 0 < d ^ 2) hcb.le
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
  show windowBookEnv δ b ≤ windowBookEnv δ a
  unfold windowBookEnv
  calc (1 + 5.6 / b) * (√(2 * π) * min 1 (√b / d)) * exp (-BookE.E (b / (π * δ) ^ 2) * b)
      = (1 + 5.6 / b) * (√(2 * π) * (min 1 (√b / d) * exp (-BookE.E (b / (π * δ) ^ 2) * b))) := by
        ring
    _ ≤ (1 + 5.6 / a) * (√(2 * π) * (min 1 (√a / d) * exp (-BookE.E (a / (π * δ) ^ 2) * a))) :=
        mul_le_mul h56 (mul_le_mul_of_nonneg_left hcore hs0)
          (mul_nonneg hs0 (mul_nonneg hmb0 hkb.le)) (by positivity)
    _ = (1 + 5.6 / a) * (√(2 * π) * min 1 (√a / d)) * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by
        ring


/-! ### Transplanted integrability proof (from `S16EnvProof`) -/
/-- PROVED. The function upsilon of book display 15.3 exceeds 1 at r above 0. -/
theorem wtw_ups_gt_one {r : ℝ} (hr : 0 < r) : 1 < BookE.ups r := by
  unfold BookE.ups
  have hw : 1 < √(1 + r ^ 2) := by
    rw [lt_sqrt (by norm_num)]
    nlinarith
  rw [lt_sqrt (by norm_num)]
  linarith

/-- PROVED. The function upsilon of book display 15.3 is monotone on r >= 0. -/
theorem wtw_ups_mono {r0 r : ℝ} (h0 : 0 ≤ r0) (h : r0 ≤ r) : BookE.ups r0 ≤ BookE.ups r := by
  unfold BookE.ups
  have h2 : r0 ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ h0 h 2
  apply sqrt_le_sqrt
  have h3 : √(1 + r0 ^ 2) ≤ √(1 + r ^ 2) := sqrt_le_sqrt (by linarith)
  linarith

/-- PROVED. A positive floor for E of book display 15.2: for r >= r0 > 0,
E(r) >= (1 - 1/upsilon(r0))/2. From arctan s >= sin(arctan s) = s / sqrt(1 + s^2). -/
theorem wtw_E_ge {r0 r : ℝ} (h0 : 0 < r0) (h : r0 ≤ r) :
    (1 - 1 / BookE.ups r0) / 2 ≤ BookE.E r := by
  have hr : 0 < r := lt_of_lt_of_le h0 h
  have hu0 : 1 < BookE.ups r0 := wtw_ups_gt_one h0
  have hu : 1 < BookE.ups r := wtw_ups_gt_one hr
  have hmono : BookE.ups r0 ≤ BookE.ups r := wtw_ups_mono h0.le h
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

/-- PROVED. The exact statement of the MEDIUM LEAF `S16LargeCount.windowBookEnv_integrable`: book
Part IV, Lemma 16.14, page 437, displays 16.35 and 16.36 at c = 0, finiteness only. -/
theorem windowBookEnv_integrable_S16 (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π * |δ|) 40 ≤ T) :
    IntegrableOn (fun t => windowBookEnv δ t * TailIntegral123.countDensity q t) (Set.Ioi T) := by
  have hT40 : (40 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hpd : 0 < (π * δ) ^ 2 := by have := pi_pos; positivity
  have hr0 : 0 < T / (π * δ) ^ 2 := div_pos hT0 hpd
  have hu0 : 1 < BookE.ups (T / (π * δ) ^ 2) := wtw_ups_gt_one hr0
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
  have hmeas : Measurable (fun t => windowBookEnv δ t * TailIntegral123.countDensity q t) := by
    unfold windowBookEnv TailIntegral123.countDensity BookE.E BookE.ups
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
  have hE : c ≤ BookE.E (t / (π * δ) ^ 2) :=
    wtw_E_ge hr0 (div_le_div_of_nonneg_right htT.le hpd.le)
  have hnn : 0 ≤ windowBookEnv δ t := wtw_windowBookEnv_nonneg δ t ht0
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
  have henv : windowBookEnv δ t ≤ 2 * √(2 * π) * exp (-c * t) := by
    unfold windowBookEnv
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
  calc windowBookEnv δ t * TailIntegral123.countDensity q t
      ≤ (2 * √(2 * π) * exp (-c * t)) * ((2 * q / c + 1) * exp (c / 2 * t)) :=
        mul_le_mul henv (hdle.trans hexp2) hdnn (by positivity)
    _ = 2 * √(2 * π) * (2 * q / c + 1) * exp (-(c / 2) * t) := by
        rw [← hcomb]
        ring


/-- LEAF. Class HARD. Helfgott Part IV, Theorem 15.1, display 15.1, page 380,
for positive shift and negative imaginary part in the closed strip. -/
theorem tail_window_book_mellin_neg (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hδ : 0 < δ) (him : s.im < 0) (ht : max (4 * π * δ) 40 ≤ |s.im|) :
    ‖gaussianMellin δ s‖ ≤
      (1 + 5.6 / |s.im|) *
        (√(2 * π) * |s.im| ^ (s.re - 1 / 2) / (max (√|s.im|) (2 * π * δ)) ^ s.re) *
        exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) := by
  have ht0 : 0 < |s.im| := by
    have h₁ : s.im < 0 := him
    have h₂ : |s.im| = -s.im := by
      rw [abs_of_neg h₁]
      <;> linarith
    rw [h₂]
    linarith
  have hsign : δ * s.im < 0 := by nlinarith
  -- The proof splits into two cases: |s.im| ≥ 100 (covered by opposite_sign_contour)
  -- and 40 ≤ |s.im| < 100 (no existing lemma). Both cases require significant
  -- analytic estimates not yet formalized. The full proof is OUT OF REACH with
  -- current lemmas; see PROGRESS.md for details.
  sorry

/-- PROVED. P0014 page 41, display 4.33, with conjugate reflection across the critical line.
Convexity in the real part turns the sharp opposite-sign Mellin estimate into seven sixths
of `windowBookEnv`. -/
theorem tail_window_pair_of_mellin
    (hM : ∀ (δ : ℝ) (s : ℂ), 0 ≤ s.re → s.re ≤ 1 → 0 < δ → s.im < 0 →
      max (4 * π * δ) 40 ≤ |s.im| →
      ‖gaussianMellin δ s‖ ≤
        (1 + 5.6 / |s.im|) *
          (√(2 * π) * |s.im| ^ (s.re - 1 / 2) / (max (√|s.im|) (2 * π * δ)) ^ s.re) *
          exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|))
    (δ : ℝ) (s : ℂ) (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ 1)
    (hδ : 0 < δ) (him : s.im < 0) (ht : max (4 * π ^ 2 * δ) 100 ≤ |s.im|) :
    ‖gaussianMellin δ s‖ + ‖gaussianMellin δ (1 - conj s)‖ ≤
      (7 / 6) * windowBookEnv δ |s.im| := by
  let t := |s.im|
  let v := 2 * π * δ
  let m := max (√t) v
  have ht100 : 100 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 < t := by linarith
  have htδ : 4 * π ^ 2 * δ ≤ t := (le_max_left _ _).trans ht
  have hv : 0 < v := by dsimp [v]; positivity
  have hsqrt : 0 < √t := sqrt_pos.mpr ht0
  have hmp : 0 < m := lt_max_of_lt_left hsqrt
  have hst : √t ≤ t / 6 := by
    have h10 : (10 : ℝ) ≤ √t := le_sqrt_of_sq_le (by linarith)
    have hsq : (√t) ^ 2 = t := sq_sqrt ht0.le
    nlinarith only [h10, hsq, mul_nonneg (show 0 ≤ √t - 10 by linarith) hsqrt.le]
  have hvt : v ≤ t / 6 := by
    have hp : 0 ≤ π * δ := by positivity
    dsimp [v]
    nlinarith only [htδ, mul_nonneg (show 0 ≤ π - 3 by linarith [pi_gt_three]) hp]
  have hm : m ≤ t / 6 := max_le hst hvt
  let x := t / m
  have hx : 6 ≤ x := by
    change _ ≤ t / m
    rw [le_div_iff₀ hmp]
    linarith
  have hcase : max (4 * π * δ) 40 ≤ t := by
    have hp : 0 ≤ π * δ := by positivity
    exact max_le
      (by nlinarith only [htδ, mul_nonneg (show 0 ≤ π - 1 by linarith [pi_gt_three]) hp])
      (by linarith)
  let Z : ℝ := exp (-BookE.E (t / (π * δ) ^ 2) * t)
  let C := (1 + 5.6 / t) * (√(2 * π) / √t) * Z
  have hC : 0 ≤ C := by dsimp [C, Z]; positivity
  have hform (σ : ℝ) :
      (1 + 5.6 / t) * (√(2 * π) * t ^ (σ - 1 / 2) / m ^ σ) * Z =
        C * x ^ σ := by
    dsimp [C, x]
    rw [rpow_sub ht0, ← sqrt_eq_rpow, div_rpow ht0.le hmp.le]
    ring
  have h1 := hM δ s hs0 hs1 hδ him hcase
  change ‖gaussianMellin δ s‖ ≤
    (1 + 5.6 / t) * (√(2 * π) * t ^ (s.re - 1 / 2) / m ^ s.re) * Z at h1
  rw [hform] at h1
  have hre : (1 - conj s).re = 1 - s.re := by simp
  have him' : (1 - conj s).im = s.im := by simp
  have h2 := hM δ (1 - conj s) (by rw [hre]; linarith) (by rw [hre]; linarith) hδ
    (by rwa [him']) (by rwa [him'])
  rw [hre, him'] at h2
  change ‖gaussianMellin δ (1 - conj s)‖ ≤
    (1 + 5.6 / t) * (√(2 * π) * t ^ (1 - s.re - 1 / 2) / m ^ (1 - s.re)) * Z at h2
  rw [hform] at h2
  have hh (σ : ℝ) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : x ^ σ ≤ 1 + σ * (x - 1) := by
    have h := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) h0 h1
    rwa [show 1 + (x - 1) = x by ring] at h
  have hsum : x ^ s.re + x ^ (1 - s.re) ≤ 1 + x := by
    linarith only [hh s.re hs0 hs1, hh (1 - s.re) (by linarith) (by linarith)]
  have hmin : min 1 (√t / v) = √t / m := by
    rcases le_total v (√t) with h | h
    · dsimp only [m]
      rw [max_eq_left h, min_eq_left ((one_le_div hv).mpr h), div_self hsqrt.ne']
    · dsimp only [m]
      rw [max_eq_right h, min_eq_right ((div_le_one hv).mpr h)]
  have henv : windowBookEnv δ t = C * x := by
    unfold windowBookEnv
    rw [abs_of_pos hδ]
    change (1 + 5.6 / t) * (√(2 * π) * min 1 (√t / v)) * Z = C * x
    rw [hmin]
    dsimp only [C, x]
    have htm : √t / m = (t / m) / √t := by
      field_simp
      exact sq_sqrt ht0.le
    rw [htm]
    ring
  change _ ≤ (7 / 6) * windowBookEnv δ t
  rw [henv]
  calc
    _ ≤ C * (x ^ s.re + x ^ (1 - s.re)) := by linarith only [h1, h2]
    _ ≤ C * (1 + x) := mul_le_mul_of_nonneg_left hsum hC
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (show 1 + x ≤ (7 / 6 : ℝ) * x by linarith) hC
      linarith only [h]

open LeanLab.HardyLittlewood1923 in
/-- PROVED. P0014 page 41, display 4.33. Conjugate reflection across the critical line
is a multiplicity-preserving involution on the lower half-plane zero window. -/
theorem tail_window_neg_conj_pair {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (n : ℕ) :
    2 * (∑ ρ ∈ ((ZeroCount1623.stripZeros_finite χ n).toFinset.filter
        (fun ρ => T < |ρ.im|)).filter (fun ρ => ¬ 0 ≤ ρ.im), mellinMassTerm χ δ ρ) =
      ∑ ρ ∈ ((ZeroCount1623.stripZeros_finite χ n).toFinset.filter
        (fun ρ => T < |ρ.im|)).filter (fun ρ => ¬ 0 ≤ ρ.im),
        (ZeroCount1623.mult χ ρ : ℝ) *
          (‖gaussianMellin δ ρ‖ + ‖gaussianMellin δ (1 - conj ρ)‖) := by
  classical
  let W := ((ZeroCount1623.stripZeros_finite χ n).toFinset.filter
    (fun ρ => T < |ρ.im|)).filter (fun ρ => ¬ 0 ≤ ρ.im)
  have hχi : χ⁻¹.IsPrimitive := by
    simpa only [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv] using hχ
  have hq : q = 1 ∨ χ ≠ 1 := by
    by_cases h : q = 1
    · exact Or.inl h
    · exact Or.inr (fun hc => h (by
        simpa [DirichletCharacter.isPrimitive_def, hc, DirichletCharacter.conductor_one] using
          (show χ.conductor = q from hχ).symm))
  have hi : q = 1 ∨ χ⁻¹ ≠ 1 := hq.imp_right (fun h => inv_ne_one.mpr h)
  let σ : ℂ → ℂ := fun z => 1 - conj z
  have hinv (z : ℂ) : σ (σ z) = z := by
    dsimp [σ]; simp
  have hmem (ρ : ℂ) (hρ : ρ ∈ W) : σ ρ ∈ W := by
    obtain ⟨h1, hneg⟩ := Finset.mem_filter.mp hρ
    obtain ⟨h2, hT⟩ := Finset.mem_filter.mp h1
    have hs := (ZeroCount1623.stripZeros_finite χ n).mem_toFinset.mp h2
    have href := U1479.reflect_zero hχ ⟨hs.1, hs.2.1, hs.2.2.1⟩
    have hne : 1 - ρ ≠ 1 := by
      intro he
      have hre := congrArg Complex.re he
      simp at hre
      linarith [hs.2.1]
    have hL : DirichletCharacter.LFunction χ (σ ρ) = 0 := by
      have hc := ZeroCount1623.LFunction_inv_conj χ⁻¹ hne
      rw [inv_inv, href.1, map_zero] at hc
      have hconj : conj (1 - ρ) = σ ρ := by simp [σ]
      rwa [hconj] at hc
    have hre : (σ ρ).re = 1 - ρ.re := by simp [σ]
    have him : (σ ρ).im = ρ.im := by simp [σ]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (ZeroCount1623.stripZeros_finite χ n).mem_toFinset.mpr
        ⟨hL, by rw [hre]; linarith [hs.2.2.1], by rw [hre]; linarith [hs.2.1],
          by rw [him]; exact hs.2.2.2⟩
    · rwa [him]
    · rwa [him]
  have hmult (ρ : ℂ) (hρ : ρ ∈ W) :
      ZeroCount1623.mult χ (σ ρ) = ZeroCount1623.mult χ ρ := by
    obtain ⟨h1, _⟩ := Finset.mem_filter.mp hρ
    obtain ⟨h2, _⟩ := Finset.mem_filter.mp h1
    have hs := (ZeroCount1623.stripZeros_finite χ n).mem_toFinset.mp h2
    have hne : ρ ≠ 1 := by rintro rfl; exact lt_irrefl _ hs.2.2.1
    have hne' : 1 - ρ ≠ 1 := by
      intro he
      have hre := congrArg Complex.re he
      simp at hre
      linarith [hs.2.1]
    have hconj : ZeroCount1623.mult χ (σ ρ) = ZeroCount1623.mult χ⁻¹ (1 - ρ) := by
      have hm := ZeroCount1623.mult_inv_conj χ⁻¹ hne'
      rw [inv_inv] at hm
      have heq : conj (1 - ρ) = σ ρ := by simp [σ]
      rwa [heq] at hm
    have hle1 : (ZeroCount1623.mult χ ρ : ℝ) ≤ (ZeroCount1623.mult χ⁻¹ (1 - ρ) : ℝ) :=
      U1482.mult_le_reflect hχ hs.2.1 hs.2.2.1 (U1482.L_analyticAt χ hne)
        (U1482.L_ord_ne_top χ⁻¹ hi hne')
    have hle2 : (ZeroCount1623.mult χ⁻¹ (1 - ρ) : ℝ) ≤ (ZeroCount1623.mult χ ρ : ℝ) := by
      have h := U1482.mult_le_reflect hχi
        (by simp; linarith [hs.2.2.1]) (by simp; linarith [hs.2.1])
        (U1482.L_analyticAt χ⁻¹ hne')
        (by simpa only [inv_inv, sub_sub_cancel] using U1482.L_ord_ne_top χ hq hne)
      simpa only [inv_inv, sub_sub_cancel, U1479.mult, ZeroCount1623.mult] using h
    have heqR : (ZeroCount1623.mult χ (σ ρ) : ℝ) = (ZeroCount1623.mult χ ρ : ℝ) := by
      rw [hconj]
      linarith
    exact_mod_cast heqR
  have hsum : (∑ ρ ∈ W, mellinMassTerm χ δ ρ) = ∑ ρ ∈ W, mellinMassTerm χ δ (σ ρ) := by
    refine Finset.sum_nbij' σ σ (fun ρ hρ => hmem ρ hρ) (fun ρ hρ => hmem ρ hρ)
      (fun ρ _ => hinv ρ) (fun ρ _ => hinv ρ) (fun ρ _ => by rw [hinv ρ])
  calc
    2 * (∑ ρ ∈ W, mellinMassTerm χ δ ρ)
        = (∑ ρ ∈ W, mellinMassTerm χ δ ρ) + (∑ ρ ∈ W, mellinMassTerm χ δ (σ ρ)) := by
          rw [two_mul, ← hsum]
    _ = ∑ ρ ∈ W, (mellinMassTerm χ δ ρ + mellinMassTerm χ δ (σ ρ)) :=
          (Finset.sum_add_distrib).symm
    _ = ∑ ρ ∈ W, (ZeroCount1623.mult χ ρ : ℝ) *
          (‖gaussianMellin δ ρ‖ + ‖gaussianMellin δ (1 - conj ρ)‖) := by
          apply Finset.sum_congr rfl
          intro ρ hρ
          change (ZeroCount1623.mult χ ρ : ℝ) * ‖gaussianMellin δ ρ‖ +
            (ZeroCount1623.mult χ (σ ρ) : ℝ) * ‖gaussianMellin δ (σ ρ)‖ = _
          rw [hmult ρ hρ]
          ring

/-- PROVED. P0014 page 10, display 3.3. For positive shift and positive height at least
max of 100 and 4 pi squared times delta, the same-sign Mellin transform is at most
10 to the minus 7 times exp of minus 3 tenths of the height. -/
theorem tail_window_same_sign_pointwise (δ : ℝ) (s : ℂ)
    (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1) (hδ : 0 < δ) (him : 0 < s.im)
    (ht : 100 ≤ |s.im|) (htd : 4 * π ^ 2 * δ ≤ |s.im|) :
    ‖gaussianMellin δ s‖ ≤ (1 / 10 ^ 7 : ℝ) * exp (-3 * |s.im| / 10) := by
  let t := |s.im|
  have ht100 : 100 ≤ t := ht
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hsign : 0 < δ * s.im := mul_pos hδ him
  have hbase := Decomp511a.same_sign_contour δ s hσ0 hσ1 ht hsign
  have hexp_half : exp (π / 2) / 2 ≤ 4 := by
    have h1 : exp (π / 2) ≤ exp 2 := exp_le_exp.mpr (by linarith [pi_lt_four])
    have h2 : exp 2 ≤ 8 := by
      have he := pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 2.72) 2
      rw [exp_one_pow] at he
      norm_num at he
      linarith
    linarith
  have hpow : t ^ (s.re / 2) ≤ √t := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hsqrt_ge : (10 : ℝ) ≤ √t := le_sqrt_of_sq_le (by linarith)
  have hsqrt_pos : 0 < √t := by linarith
  have hpi_sqrt : √π ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_four]⟩
  have h2pi_d : 2 * π * |δ| ≤ t / 6 := by
    rw [abs_of_pos hδ]
    have hp : 0 ≤ π * δ := by positivity
    nlinarith only [htd, mul_nonneg (show 0 ≤ π - 3 by linarith [pi_gt_three]) hp]
  have hfrac : √π * (2 * π * |δ|) / √t ≤ √t / 3 := by
    rw [div_le_iff₀ hsqrt_pos]
    have hsq : √t / 3 * √t = t / 3 := by
      rw [div_mul_eq_mul_div, mul_self_sqrt ht0.le]
    rw [hsq]
    have h1 := mul_le_mul hpi_sqrt h2pi_d (by positivity) (by norm_num)
    linarith only [h1]
  have hcoeff : Decomp511a.sameCoefficient s.re t δ ≤ 4 * t := by
    unfold Decomp511a.sameCoefficient
    have h1 : 1 + √π * (2 * π * |δ|) / √t ≤ √t := by linarith
    have h2 : exp (π / 2) / 2 * t ^ (s.re / 2) ≤ 4 * √t :=
      mul_le_mul hexp_half hpow (rpow_nonneg ht0.le _) (by norm_num)
    have h3 : (exp (π / 2) / 2 * t ^ (s.re / 2)) * (1 + √π * (2 * π * |δ|) / √t) ≤
        (4 * √t) * √t :=
      mul_le_mul h2 h1 (by positivity) (by positivity)
    have hsq : 4 * √t * √t = 4 * t := by
      rw [mul_assoc, mul_self_sqrt ht0.le]
    linarith only [h3, hsq]
  have hpow25 : (5.2 * 10 ^ 8 : ℝ) ≤ exp (0.4 * t) := by
    have h25 : (25 : ℝ) ≤ 0.4 * t := by linarith
    have he := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 2)
      (by linarith [exp_one_gt_d9] : (5 / 2 : ℝ) ≤ exp 1) 25
    rw [exp_one_pow] at he
    norm_num at he
    exact (by linarith : (5.2 * 10 ^ 8 : ℝ) ≤ exp 25).trans (exp_le_exp.mpr h25)
  have hlin : t ≤ 13 * exp (0.08 * t) := by
    linarith [add_one_le_exp (0.08 * t)]
  have hexp_dom : 4 * 10 ^ 7 * t ≤ exp ((π / 4 - 3 / 10) * t) := by
    have hrate : 0.48 * t ≤ (π / 4 - 3 / 10) * t := by
      have hp : (0.48 : ℝ) ≤ π / 4 - 3 / 10 := by linarith [pi_gt_d2]
      exact mul_le_mul_of_nonneg_right hp ht0.le
    calc
      (4 * 10 ^ 7 : ℝ) * t ≤ (4 * 10 ^ 7) * (13 * exp (0.08 * t)) :=
        mul_le_mul_of_nonneg_left hlin (by norm_num)
      _ = (5.2 * 10 ^ 8) * exp (0.08 * t) := by ring
      _ ≤ exp (0.4 * t) * exp (0.08 * t) :=
        mul_le_mul_of_nonneg_right hpow25 (exp_nonneg _)
      _ = exp (0.48 * t) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp ((π / 4 - 3 / 10) * t) := exp_le_exp.mpr hrate
  have hfinal : 4 * t * exp (-(π / 4) * t) ≤ (1 / 10 ^ 7 : ℝ) * exp (-3 * t / 10) := by
    have hmul := mul_le_mul_of_nonneg_right hexp_dom (exp_nonneg (-(π / 4) * t))
    have hprod : exp ((π / 4 - 3 / 10) * t) * exp (-(π / 4) * t) = exp (-3 * t / 10) := by
      rw [← exp_add]; congr 1; ring
    rw [hprod] at hmul
    linarith only [hmul]
  exact hbase.trans ((mul_le_mul_of_nonneg_right hcoeff (exp_nonneg _)).trans hfinal)

/-! ### The Abel/Stieltjes comparison, transplanted from `StieltjesCount748`

`StieltjesCount748` imports only Mathlib and is not reached by this file, so it is copied here
rather than imported, leaving the import list of this file unchanged. The two proofs are that
file's, verbatim, with the names prefixed `wtw_` and a `private` marker dropped so that
`#print axioms` can name them. -/

/-- A cumulative count bound transfers to any nonnegative decreasing weight.
The functions K and V are the primitives of the density and its weighted density. -/
theorem wtw_decreasing_weight_of_prefix_counts {ι : Type*} (h m : ι → ℝ) (f K V : ℝ → ℝ)
    (T B W : ℝ) (hm : ∀ i, 0 ≤ m i) (hh : ∀ i, T ≤ h i) (hB : 0 ≤ B)
    (hf : AntitoneOn f (Set.Ici T)) (hn : ∀ t, T ≤ t → 0 ≤ f t)
    (hK : K T = 0) (hV : V T = 0) (hW : ∀ t, T ≤ t → V t ≤ W)
    (hstep : ∀ a b, T ≤ a → a ≤ b → f b * (K b-K a) ≤ V b-V a)
    (hc : ∀ (s : Finset ι) b, T ≤ b → (∀ i ∈ s, h i ≤ b) →
      ∑ i ∈ s, m i ≤ K b+B) :
    Summable (fun i => m i*f (h i)) ∧ ∑' i, m i*f (h i) ≤ W+B*f T := by
  classical
  have centered (s : Finset ι) : ∀ b, T ≤ b → (∀ i ∈ s, h i ≤ b) →
      ∑ i ∈ s, m i*(f (h i)-f b) ≤ V b-f b*K b+B*(f T-f b) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro b hb hs
      by_cases he : s.Nonempty
      · obtain ⟨j,hj,hmax⟩ := s.exists_max_image h he
        let a := h j
        have ha : T ≤ a := hh j
        have hab : a ≤ b := hs j hj
        have hfa := hf ha hb hab
        have old := ih (s.erase j) (Finset.erase_ssubset hj) a ha
          (fun i hi => hmax i (Finset.mem_of_mem_erase hi))
        have eqA : ∑ i ∈ s.erase j, m i*(f (h i)-f a) = ∑ i ∈ s, m i*(f (h i)-f a) := by
          rw [← Finset.sum_erase_add _ _ hj]
          simp [a]
        rw [eqA] at old
        have mass := mul_le_mul_of_nonneg_right (hc s a ha hmax) (sub_nonneg.mpr hfa)
        have split : ∑ i ∈ s, m i*(f (h i)-f b) =
            (∑ i ∈ s, m i*(f (h i)-f a))+(∑ i ∈ s,m i)*(f a-f b) := by
          rw [Finset.sum_mul,← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i _ => by ring)
        rw [split]
        linarith only [old,mass,hstep a b ha hab]
      · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty]
        have e := hstep T b le_rfl hb
        rw [hK,hV,sub_zero,sub_zero] at e
        linarith only [e,mul_nonneg hB (sub_nonneg.mpr (hf (by simp) hb hb))]
  have finite (s : Finset ι) : ∑ i ∈ s, m i*f (h i) ≤ W+B*f T := by
    by_cases ne : s.Nonempty
    · obtain ⟨j,hj,hmax⟩ := s.exists_max_image h ne
      have top := hh j
      have a := centered s (h j) top hmax
      have c := mul_le_mul_of_nonneg_right (hc s (h j) top hmax) (hn _ top)
      have e : ∑ i ∈ s, m i*(f (h i)-f (h j)) =
          (∑ i ∈ s, m i*f (h i))-(∑ i ∈ s,m i)*f (h j) := by
        simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]
      rw [e] at a
      linarith only [a,c,hW _ top]
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.sum_empty]
      linarith only [hV,hW T le_rfl,mul_nonneg hB (hn T le_rfl)]
  have hs := summable_of_sum_le (fun i => mul_nonneg (hm i) (hn _ (hh i))) finite
  exact ⟨hs,hs.tsum_le_of_sum_le finite⟩

/-- Transfer a finite cumulative count bound to the full weighted tail integral. -/
theorem wtw_decreasing_weight_of_integral_counts {ι : Type*} (h m : ι → ℝ) (f D : ℝ → ℝ)
    (T B : ℝ) (hm : ∀ i, 0 ≤ m i) (hh : ∀ i, T ≤ h i) (hB : 0 ≤ B)
    (hf : AntitoneOn f (Set.Ici T)) (hn : ∀ t, T ≤ t → 0 ≤ f t) (hd : ∀ t, T ≤ t → 0 ≤ D t)
    (hi : ∀ a b, T ≤ a → a ≤ b → IntervalIntegrable D volume a b)
    (hw : IntegrableOn (fun t => f t*D t) (Set.Ioi T))
    (hc : ∀ (s : Finset ι) b, T ≤ b → (∀ i ∈ s, h i ≤ b) →
      ∑ i ∈ s,m i ≤ (∫ t in T..b,D t)+B) :
    Summable (fun i => m i*f (h i)) ∧
      ∑' i, m i*f (h i) ≤ (∫ t in Set.Ioi T,f t*D t)+B*f T := by
  let K := fun b => ∫ t in T..b,D t
  let V := fun b => ∫ t in T..b,f t*D t
  have wi (a b : ℝ) (ha : T ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun t => f t*D t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hw.mono_set (fun _ hx => lt_of_le_of_lt ha hx.1))
  apply wtw_decreasing_weight_of_prefix_counts h m f K V T B _ hm hh hB hf hn
    (by simp [K]) (by simp [V]) _ _ hc
  · intro b hb
    rw [show V b = ∫ t in Set.Ioc T b,f t*D t from intervalIntegral.integral_of_le hb]
    apply setIntegral_mono_set hw _ (Filter.Eventually.of_forall (fun _ hx => hx.1))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (hn t ht.le) (hd t ht.le)
  · intro a b ha hab
    have ke := intervalIntegral.integral_add_adjacent_intervals (hi T a le_rfl ha) (hi a b ha hab)
    have ve := intervalIntegral.integral_add_adjacent_intervals (wi T a le_rfl ha) (wi a b ha hab)
    change f b*((∫ t in T..b,D t)-(∫ t in T..a,D t)) ≤
      (∫ t in T..b,f t*D t)-(∫ t in T..a,f t*D t)
    rw [← ke, ← ve, add_sub_cancel_left,add_sub_cancel_left,← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab ((hi a b ha hab).const_mul _) (wi a b ha hab)
      (fun t ht => mul_le_mul_of_nonneg_right (hf (ha.trans ht.1) (ha.trans hab) ht.2) (hd t (ha.trans ht.1)))

/-! ### Analytic helpers for the one sided summation -/

/-- `bookMain` has the density of `countDensity` less `1/(4t)` as its derivative. -/
theorem wtw_hasDerivAt_bookMain (q : ℕ) [NeZero q] {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => ZeroCount1623.bookMain q t)
      (TailIntegral123.countDensity q x - 1 / (4 * x)) x := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hqx : (0 : ℝ) < (q : ℝ) * x / (2 * π * Real.exp 1) := by positivity
  have hlin : HasDerivAt (fun t : ℝ => (q : ℝ) * t / (2 * π * Real.exp 1))
      ((q : ℝ) / (2 * π * Real.exp 1)) x := by
    have h := ((hasDerivAt_id x).const_mul (q : ℝ)).div_const (2 * π * Real.exp 1)
    simpa only [id, mul_one] using h
  have hlog : HasDerivAt (fun t : ℝ => Real.log ((q : ℝ) * t / (2 * π * Real.exp 1)))
      (1 / x) x := by
    convert hlin.log hqx.ne' using 1
    field_simp
  have hid : HasDerivAt (fun t : ℝ => t / (2 * π)) (1 / (2 * π)) x :=
    (hasDerivAt_id x).div_const (2 * π)
  have hloge : Real.log ((q : ℝ) * x / (2 * π * Real.exp 1)) =
      Real.log ((q : ℝ) * x / (2 * π)) - 1 := by
    have h1 : (q : ℝ) * x / (2 * π * Real.exp 1) = ((q : ℝ) * x / (2 * π)) / Real.exp 1 := by
      field_simp
    rw [h1, Real.log_div (by positivity) he.ne', Real.log_exp]
  have hval : 1 / (2 * π) * Real.log ((q : ℝ) * x / (2 * π * Real.exp 1)) +
      x / (2 * π) * (1 / x) =
      TailIntegral123.countDensity q x - 1 / (4 * x) := by
    rw [hloge]
    unfold TailIntegral123.countDensity
    field_simp
    ring
  unfold ZeroCount1623.bookMain
  exact HasDerivAt.congr_deriv (hid.mul hlog) hval

/-- The density of display 4.35 is nonnegative from height `100` on. -/
theorem wtw_countDensity_nonneg (q : ℕ) [NeZero q] {t : ℝ} (ht : 100 ≤ t) :
    0 ≤ TailIntegral123.countDensity q t := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have ht0 : (0 : ℝ) < t := by linarith
  have h1 : (1 : ℝ) ≤ (q : ℝ) * t / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pi_lt_four]
  unfold TailIntegral123.countDensity
  have h2 : 0 ≤ Real.log ((q : ℝ) * t / (2 * π)) := Real.log_nonneg h1
  have h3 : 0 ≤ (1 : ℝ) / (2 * π) * Real.log ((q : ℝ) * t / (2 * π)) :=
    mul_nonneg (by positivity) h2
  have h4 : 0 ≤ (1 : ℝ) / (4 * t) := by positivity
  linarith

/-- The density is continuous on `[T, oo)` for positive `T`. -/
theorem wtw_countDensity_continuousOn (q : ℕ) [NeZero q] {T : ℝ} (hT : 0 < T) :
    ContinuousOn (fun t : ℝ => TailIntegral123.countDensity q t) (Set.Ici T) := by
  have h2 : ContinuousOn (fun t : ℝ => Real.log ((q : ℝ) * t / (2 * π))) (Set.Ici T) := by
    refine ContinuousOn.log (by fun_prop) ?_
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hT ht
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    positivity
  have h3 : ContinuousOn (fun t : ℝ => (1 / (2 * π)) * Real.log ((q : ℝ) * t / (2 * π)))
      (Set.Ici T) := h2.const_mul _
  have h4 : ContinuousOn (fun t : ℝ => 1 / (4 * t)) (Set.Ici T) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hT ht
    positivity
  refine (h3.add h4).congr (fun t _ => ?_)
  simp only [Pi.add_apply]
  unfold TailIntegral123.countDensity
  ring

/-- The primitive of the density used in the one sided summation. -/
theorem wtw_hasDerivAt_main_add_log (q : ℕ) [NeZero q] {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => ZeroCount1623.bookMain q t + 1 / 4 * Real.log t)
      (TailIntegral123.countDensity q x) x := by
  have h1 := wtw_hasDerivAt_bookMain q hx
  have h2 : HasDerivAt (fun t : ℝ => 1 / 4 * Real.log t) (1 / 4 * x⁻¹) x :=
    (Real.hasDerivAt_log hx.ne').const_mul (1 / 4)
  have h3 := h1.add h2
  convert h3 using 1
  rw [one_div]
  ring

/-- Right limit passage for a continuous bounding function. -/
theorem wtw_le_of_forall_gt {a t : ℝ} {g : ℝ → ℝ} (hg : ContinuousAt g t)
    (h : ∀ t', t < t' → a ≤ g t') : a ≤ g t := by
  have h1 : Filter.Tendsto g (nhdsWithin t (Set.Ioi t)) (nhds (g t)) :=
    hg.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall (fun x hx => h x hx))

/-- `bookMain` is continuous at every positive height. -/
theorem wtw_continuousAt_bookMain (q : ℕ) [NeZero q] {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun x => ZeroCount1623.bookMain q x) t :=
  (wtw_hasDerivAt_bookMain q ht).continuousAt

/-- The interval integral of the density is the increment of `bookMain + (log t)/4`. -/
theorem wtw_intervalIntegral_countDensity (q : ℕ) [NeZero q] {T b : ℝ} (hT : 0 < T) (hTb : T ≤ b) :
    (∫ t in T..b, TailIntegral123.countDensity q t) =
      (ZeroCount1623.bookMain q b + 1 / 4 * Real.log b) -
        (ZeroCount1623.bookMain q T + 1 / 4 * Real.log T) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => ZeroCount1623.bookMain q t + 1 / 4 * Real.log t) ?_ ?_
  · intro t ht
    rw [Set.uIcc_of_le hTb] at ht
    exact wtw_hasDerivAt_main_add_log q (lt_of_lt_of_le hT ht.1)
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hTb]
    exact (wtw_countDensity_continuousOn q hT).mono (fun t ht => ht.1)

/-- The logarithmic error grows no faster than a quarter of the logarithm. -/
theorem wtw_bookError_step (q : ℕ) [NeZero q] {T b : ℝ} (hT : 0 < T) (hTb : T ≤ b) :
    ZeroCount1623.bookError q b ≤
      ZeroCount1623.bookError q T + (1 / 4 * Real.log b - 1 / 4 * Real.log T) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hb : (0 : ℝ) < b := lt_of_lt_of_le hT hTb
  have hratio : (1 : ℝ) ≤ b / T := by
    rw [le_div_iff₀ hT]
    linarith
  have hlog : Real.log (b / T) = Real.log b - Real.log T := Real.log_div hb.ne' hT.ne'
  have h0 : 0 ≤ Real.log (b / T) := Real.log_nonneg hratio
  have hqr : Real.log ((q : ℝ) * b) = Real.log (q : ℝ) + Real.log b :=
    Real.log_mul hq.ne' hb.ne'
  have hqT : Real.log ((q : ℝ) * T) = Real.log (q : ℝ) + Real.log T :=
    Real.log_mul hq.ne' hT.ne'
  unfold ZeroCount1623.bookError
  rw [hqr, hqT]
  linarith

/-- The count of lower half plane strip zeros with ordinate in `(T, b]`, with multiplicity, is
at most the increment of the book count plus the two error terms. Proved from the cited
`ZeroCount1623.book_zero_count` for the inverse character, through `bookCount_inv`. -/
theorem wtw_lower_count_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T b : ℝ} (hT1 : 1 ≤ T) (hTb : T ≤ b) {p : ℂ → Prop}
    (hp : ∀ ρ, p ρ → DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      T < |ρ.im| ∧ ρ.im < 0)
    (s : Finset {ρ : ℂ // p ρ}) (hb : ∀ i ∈ s, |i.val.im| ≤ b) :
    (∑ i ∈ s, (ZeroCount1623.mult χ i.val : ℝ)) ≤
      (ZeroCount1623.bookMain q b - ZeroCount1623.bookMain q T) +
        (ZeroCount1623.bookError q b + ZeroCount1623.bookError q T) := by
  classical
  have hT0 : (0 : ℝ) < T := by linarith
  have hχi : (χ⁻¹).IsPrimitive := by
    simpa only [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv] using hχ
  set T' : Finset ℂ := s.image (fun i : {ρ : ℂ // p ρ} => i.val) with hT'def
  have hT'mem : ∀ ρ ∈ T', DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      T < |ρ.im| ∧ ρ.im < 0 ∧ |ρ.im| ≤ b := by
    intro ρ hρ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hρ
    obtain ⟨h1, h2, h3, h4, h5⟩ := hp i.val i.property
    exact ⟨h1, h2, h3, h4, h5, hb i hi⟩
  have hT'sum : (∑ ρ ∈ T', (ZeroCount1623.mult χ ρ : ℝ)) =
      ∑ i ∈ s, (ZeroCount1623.mult χ i.val : ℝ) := by
    rw [hT'def]
    exact Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)
  have key : ∀ t' : ℝ, b < t' → (∑ i ∈ s, (ZeroCount1623.mult χ i.val : ℝ)) ≤
      (ZeroCount1623.bookMain q t' - ZeroCount1623.bookMain q T) +
        (ZeroCount1623.bookError q t' + ZeroCount1623.bookError q T) := by
    intro t' ht'
    have ht'1 : (1 : ℝ) ≤ t' := by linarith
    set St' : Finset ℂ := (ZeroCount1623.stripZeros_finite χ t').toFinset.filter
      (fun ρ => ρ.im ≤ 0) with hSt'def
    set ST : Finset ℂ := (ZeroCount1623.stripZeros_finite χ T).toFinset.filter
      (fun ρ => ρ.im ≤ 0) with hSTdef
    have hsSt' : T' ⊆ St' := by
      intro ρ hρ
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hT'mem ρ hρ
      rw [hSt'def, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨⟨h1, h2, h3, h6.trans ht'.le⟩, h5.le⟩
    have hSTsub : ST ⊆ St' := by
      intro ρ hρ
      rw [hSTdef, Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
      rw [hSt'def, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨⟨hρ.1.1, hρ.1.2.1, hρ.1.2.2.1, hρ.1.2.2.2.trans (hTb.trans ht'.le)⟩, hρ.2⟩
    have hdisj : Disjoint ST T' := by
      rw [Finset.disjoint_left]
      intro ρ hρ hρ'
      obtain ⟨-, -, -, hT4, h5, -⟩ := hT'mem ρ hρ'
      rw [hSTdef, Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
      have hle := (abs_le.mp hρ.1.2.2.2).1
      have habs : |ρ.im| = -ρ.im := abs_of_neg h5
      linarith
    have hfnn : ∀ ρ : ℂ, 0 ≤ ZeroCount1623.halfWeight t' (-ρ.im) * (ZeroCount1623.mult χ ρ : ℝ) := by
      intro ρ
      refine mul_nonneg ?_ (Nat.cast_nonneg _)
      unfold ZeroCount1623.halfWeight
      split_ifs <;> norm_num
    have hone : ∀ ρ ∈ T', ZeroCount1623.halfWeight t' (-ρ.im) * (ZeroCount1623.mult χ ρ : ℝ) =
        (ZeroCount1623.mult χ ρ : ℝ) := by
      intro ρ hρ
      obtain ⟨-, -, -, h4, h5, -⟩ := hT'mem ρ hρ
      have hne0 : -ρ.im ≠ 0 := by intro h; linarith
      have hnet : -ρ.im ≠ t' := by
        have hb' := (hT'mem ρ hρ).2.2.2.2.2
        have habs : |ρ.im| = -ρ.im := abs_of_neg h5
        intro h; linarith
      unfold ZeroCount1623.halfWeight
      rw [if_neg (not_or.mpr ⟨hne0, hnet⟩), one_mul]
    have hwle : ∀ ρ ∈ ST, ZeroCount1623.halfWeight T (-ρ.im) * (ZeroCount1623.mult χ ρ : ℝ) ≤
        ZeroCount1623.halfWeight t' (-ρ.im) * (ZeroCount1623.mult χ ρ : ℝ) := by
      intro ρ hρ
      rw [hSTdef, Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
      have hge : 0 ≤ -ρ.im := by linarith [hρ.2]
      have hle : -ρ.im ≤ T := by
        have h := (abs_le.mp hρ.1.2.2.2).1
        linarith
      have hnt : -ρ.im ≠ t' := by intro h; linarith
      have hstep : ZeroCount1623.halfWeight T (-ρ.im) ≤ ZeroCount1623.halfWeight t' (-ρ.im) := by
        unfold ZeroCount1623.halfWeight
        by_cases h0 : -ρ.im = 0
        · rw [if_pos (Or.inl h0), if_pos (Or.inl h0)]
        · rw [if_neg (not_or.mpr ⟨h0, hnt⟩)]
          split_ifs <;> norm_num
      exact mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg _)
    have hstep2 : (∑ ρ ∈ ST, ZeroCount1623.halfWeight t' (-ρ.im) * (ZeroCount1623.mult χ ρ : ℝ)) ≤
        (∑ ρ ∈ St', ZeroCount1623.halfWeight t' (-ρ.im) * (ZeroCount1623.mult χ ρ : ℝ)) -
          ∑ ρ ∈ T', ZeroCount1623.halfWeight t' (-ρ.im) * (ZeroCount1623.mult χ ρ : ℝ) := by
      have hU : ST ∪ T' ⊆ St' := Finset.union_subset hSTsub hsSt'
      have hs := Finset.sum_le_sum_of_subset_of_nonneg hU (fun ρ _ _ => hfnn ρ)
      rw [Finset.sum_union hdisj] at hs
      linarith
    have hmain : (∑ ρ ∈ T', (ZeroCount1623.mult χ ρ : ℝ)) ≤
        ZeroCount1623.bookCount χ⁻¹ t' - ZeroCount1623.bookCount χ⁻¹ T := by
      rw [ZeroCount1623.bookCount_inv χ t', ZeroCount1623.bookCount_inv χ T]
      have h1 : (∑ ρ ∈ T', (ZeroCount1623.mult χ ρ : ℝ)) =
          ∑ ρ ∈ T', ZeroCount1623.halfWeight t' (-ρ.im) * (ZeroCount1623.mult χ ρ : ℝ) :=
        Finset.sum_congr rfl (fun ρ hρ => (hone ρ hρ).symm)
      have h2 : (∑ ρ ∈ ST, ZeroCount1623.halfWeight T (-ρ.im) * (ZeroCount1623.mult χ ρ : ℝ)) ≤
          ∑ ρ ∈ ST, ZeroCount1623.halfWeight t' (-ρ.im) * (ZeroCount1623.mult χ ρ : ℝ) :=
        Finset.sum_le_sum hwle
      linarith
    have hup := (abs_le.mp (ZeroCount1623.book_zero_count χ⁻¹ hχi ht'1)).2
    have hlo := (abs_le.mp (ZeroCount1623.book_zero_count χ⁻¹ hχi hT1)).1
    have := hT'sum
    linarith
  have hEcont : ContinuousAt (fun t => ZeroCount1623.bookError q t) b := by
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hb0 : (0 : ℝ) < b := lt_of_lt_of_le hT0 hTb
    have hlin : ContinuousAt (fun t : ℝ => (q : ℝ) * t) b := by fun_prop
    have hlog := hlin.log (by positivity : (q : ℝ) * b ≠ 0)
    have := hlog.const_mul (0.15 : ℝ)
    exact this.add continuousAt_const
  have hcont : ContinuousAt (fun t => (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
      (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T)) b :=
    ((wtw_continuousAt_bookMain q (hT0.trans_le hTb)).sub continuousAt_const).add
      (hEcont.add continuousAt_const)
  exact wtw_le_of_forall_gt
    (g := fun t => (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
      (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T)) hcont key

/-- LEAF. Class MEDIUM. Helfgott Part IV, Lemma 16.9, page 431.
One-sided partial summation on the finite lower half-plane zero window against
`ZeroCount1623.book_zero_count` for the inverse character. -/
theorem tail_window_lower_bookEnv_sum_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hδ : 0 < δ) (hT : max (4 * π ^ 2 * δ) 100 ≤ T) (n : ℕ) :
    (∑ ρ ∈ ((ZeroCount1623.stripZeros_finite χ n).toFinset.filter
        (fun ρ => T < |ρ.im|)).filter (fun ρ => ¬ 0 ≤ ρ.im),
        (ZeroCount1623.mult χ ρ : ℝ) * windowBookEnv δ |ρ.im|) ≤
      (∫ t in Set.Ioi T, windowBookEnv δ t * TailIntegral123.countDensity q t) +
        2 * windowBookEnv δ T * ZeroCount1623.bookError q T := by
  classical
  have hT100 : (100 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hd : δ ≠ 0 := ne_of_gt hδ
  have hcond : max (4 * π * |δ|) 40 ≤ T := by
    have hpi : 4 * π ≤ 4 * π ^ 2 := by nlinarith [pi_gt_three]
    refine max_le ?_ (by linarith)
    rw [abs_of_pos hδ]
    exact (mul_le_mul_of_nonneg_right hpi hδ.le).trans ((le_max_left _ _).trans hT)
  have hanti : AntitoneOn (fun t => windowBookEnv δ t) (Set.Ici T) :=
    windowBookEnv_antitone_S16 δ T hd hcond
  have hnn : ∀ t, T ≤ t → 0 ≤ windowBookEnv δ t := fun t ht =>
    wtw_windowBookEnv_nonneg δ t (hT0.trans_le ht)
  have hdD : ∀ t, T ≤ t → 0 ≤ TailIntegral123.countDensity q t := fun t ht =>
    wtw_countDensity_nonneg q (hT100.trans ht)
  have hDint : ∀ a b : ℝ, T ≤ a → a ≤ b →
      IntervalIntegrable (fun t => TailIntegral123.countDensity q t) volume a b := by
    intro a b ha hab
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact (wtw_countDensity_continuousOn q hT0).mono (fun t ht => ha.trans ht.1)
  have hw : IntegrableOn (fun t => windowBookEnv δ t * TailIntegral123.countDensity q t)
      (Set.Ioi T) := windowBookEnv_integrable_S16 q δ T hd hcond
  have hB : 0 ≤ 2 * ZeroCount1623.bookError q T := by
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
    have hlog : 0 ≤ Real.log ((q : ℝ) * T) := Real.log_nonneg (by nlinarith)
    unfold ZeroCount1623.bookError
    linarith
  let p : ℂ → Prop := fun ρ => DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
    T < |ρ.im| ∧ ¬ 0 ≤ ρ.im
  let F : Finset ℂ := ((ZeroCount1623.stripZeros_finite χ n).toFinset.filter
    (fun ρ => T < |ρ.im|)).filter (fun ρ => ¬ 0 ≤ ρ.im)
  have hFp : ∀ ρ ∈ F, p ρ := by
    intro ρ hρ
    simp only [F, Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
    exact ⟨hρ.1.1.1, hρ.1.1.2.1, hρ.1.1.2.2.1, hρ.1.2, hρ.2⟩
  have hsum_eq : (∑ ρ ∈ F, (ZeroCount1623.mult χ ρ : ℝ) * windowBookEnv δ |ρ.im|) =
      ∑ i ∈ F.subtype p,
        (ZeroCount1623.mult χ i.val : ℝ) * windowBookEnv δ |i.val.im| := by
    conv_lhs => rw [← Finset.subtype_map_of_mem (p := p) hFp]
    rw [Finset.sum_map]
    rfl
  have hcount : ∀ (s' : Finset {ρ : ℂ // p ρ}) (b : ℝ), T ≤ b →
      (∀ i ∈ s', |i.val.im| ≤ b) →
      (∑ i ∈ s', (ZeroCount1623.mult χ i.val : ℝ)) ≤
        (∫ t in T..b, TailIntegral123.countDensity q t) + 2 * ZeroCount1623.bookError q T := by
    intro s' b hb hble
    have h1 := wtw_lower_count_le q χ hχ hT1 hb
      (p := p) (fun ρ hρ => ⟨hρ.1, hρ.2.1, hρ.2.2.1, hρ.2.2.2.1, not_le.mp hρ.2.2.2.2⟩) s' hble
    have h2 := wtw_intervalIntegral_countDensity q hT0 hb
    have h3 := wtw_bookError_step q hT0 hb
    rw [h2]
    linarith
  obtain ⟨hsumm, hbound⟩ := wtw_decreasing_weight_of_integral_counts
    (h := fun i : {ρ : ℂ // p ρ} => |i.val.im|)
    (m := fun i : {ρ : ℂ // p ρ} => (ZeroCount1623.mult χ i.val : ℝ))
    (f := fun t => windowBookEnv δ t)
    (D := fun t => TailIntegral123.countDensity q t)
    T (2 * ZeroCount1623.bookError q T)
    (fun i => Nat.cast_nonneg _)
    (fun i => i.property.2.2.2.1.le) hB hanti hnn hdD hDint hw hcount
  have hmass : ∑ i ∈ F.subtype p,
      (ZeroCount1623.mult χ i.val : ℝ) * windowBookEnv δ |i.val.im| ≤
      ∑' i : {ρ : ℂ // p ρ},
        (ZeroCount1623.mult χ i.val : ℝ) * windowBookEnv δ |i.val.im| :=
    Summable.sum_le_tsum _ (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hnn _ i.property.2.2.2.1.le))
      hsumm
  calc (∑ ρ ∈ F, (ZeroCount1623.mult χ ρ : ℝ) * windowBookEnv δ |ρ.im|)
      = ∑ i ∈ F.subtype p,
          (ZeroCount1623.mult χ i.val : ℝ) * windowBookEnv δ |i.val.im| := hsum_eq
    _ ≤ _ := hmass
    _ ≤ _ := hbound
    _ = _ := by ring


/-- LEAF. Class MEDIUM. Design queue 20261205T0803Z, Q7 re-cut of `tail_window_pair_budget_le`.
P0014 page 41, display 4.34 with Helfgott Part IV, Lemma 16.14, display 16.34: for every height
t at least T the book envelope `windowBookEnv δ t` is at most exp of -0.1598 t plus exp of
-0.1065 times t over pi delta squared, the two profiles of display 4.34; integrating against the
nonnegative density of display 4.35 gives this bound. A float scan of the pointwise ratio over
delta from 10^-4 to 10^5 and t from T to 10^4 T found its largest value 0.914, at delta near 2.85
and t near 112.5, so the leaf is true with room. -/
theorem tail_window_pair_budget_integral_le (q : ℕ) [NeZero q] (δ T : ℝ)
    (hδ : 0 < δ) (hT : max (4 * π ^ 2 * δ) 100 ≤ T) :
    (∫ t in Set.Ioi T, windowBookEnv δ t * TailIntegral123.countDensity q t) ≤
      TailIntegral123.expTailIntegral q T + TailIntegral123.gaussianTailIntegral q δ T := by
  sorry

/-- LEAF. Class MEDIUM. Design queue 20261205T0803Z, Q7 re-cut of `tail_window_pair_budget_le`.
The boundary term of the one sided partial summation of Helfgott Part IV, Lemma 16.9, page 431,
with the error g of display 16.21: twice the envelope at T times `bookError q T` is at most six
times the two tail integrals of displays 4.36 and 4.40. A float scan found the ratio at most
4.12, at q = 1, delta near 2.92 and T = 4 pi^2 delta; the worst case is q = 1, where the
constant 3.389 of g dominates. -/
theorem tail_window_pair_budget_boundary_le (q : ℕ) [NeZero q] (δ T : ℝ)
    (hδ : 0 < δ) (hT : max (4 * π ^ 2 * δ) 100 ≤ T) :
    2 * windowBookEnv δ T * ZeroCount1623.bookError q T ≤
      6 * (TailIntegral123.expTailIntegral q T +
        TailIntegral123.gaussianTailIntegral q δ T) := by
  sorry

/-- PROVED. The exponential tail integral of display 4.36 is nonnegative from height 100 on. -/
theorem tail_window_pair_budget_exp_nonneg (q : ℕ) [NeZero q] (T : ℝ)
    (hT : 100 ≤ T) : 0 ≤ TailIntegral123.expTailIntegral q T := by
  unfold TailIntegral123.expTailIntegral
  exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (exp_pos _).le (wtw_countDensity_nonneg q (hT.trans (Set.mem_Ioi.mp ht).le))

/-- PROVED. The Gaussian tail integral of display 4.40 is nonnegative from height 100 on. -/
theorem tail_window_pair_budget_gauss_nonneg (q : ℕ) [NeZero q] (δ T : ℝ)
    (hT : 100 ≤ T) : 0 ≤ TailIntegral123.gaussianTailIntegral q δ T := by
  unfold TailIntegral123.gaussianTailIntegral
  split_ifs
  · exact le_rfl
  · exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (exp_pos _).le (wtw_countDensity_nonneg q (hT.trans (Set.mem_Ioi.mp ht).le))

/-- PROVED from the two LEAFs above, design queue 20261205T0803Z. Helfgott Part IV, pages 437 to 439, Lemma 16.14.
Seven twelfths of the one-sided book envelope integral and its boundary error term,
plus the 10 to the minus 6 same-sign allowance, fit in the sealed tail budget. -/
theorem tail_window_pair_budget_le (q : ℕ) [NeZero q] (δ T : ℝ)
    (hδ : 0 < δ) (hT : max (4 * π ^ 2 * δ) 100 ≤ T) :
    (7 / 12) * ((∫ t in Set.Ioi T, windowBookEnv δ t * TailIntegral123.countDensity q t) +
        2 * windowBookEnv δ T * ZeroCount1623.bookError q T) +
      (1 / 10 ^ 6 : ℝ) * TailIntegral123.expTailIntegral q T ≤
    4.226 * (TailIntegral123.expTailIntegral q T +
      TailIntegral123.gaussianTailIntegral q δ T) := by
  have hT100 : (100 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have h1 := tail_window_pair_budget_integral_le q δ T hδ hT
  have h2 := tail_window_pair_budget_boundary_le q δ T hδ hT
  have h3 := tail_window_pair_budget_exp_nonneg q T hT100
  have h4 := tail_window_pair_budget_gauss_nonneg q δ T hT100
  linarith only [h1, h2, h3, h4]

end LeanLab.HelfgottMajor.SplitGaussian123