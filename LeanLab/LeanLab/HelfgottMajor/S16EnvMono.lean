import LeanLab.HelfgottMajor.S16LargeCount

/-!
S16 large side unit, step CLOUD-S16-large-envmono, built on branch large-closed-p9. Split of the
MEDIUM LEAF `S16LargeCount.bookEnv_antitone`: the function phi of book Part IV draft of
2020-04-01, Lemma 16.14, display 16.34, page 437, decreases for t >= T >= max(4 pi abs delta, 40),
the last claim of the lemma, proof on pages 438 and 439.

* LEAF `rE_mono`, MEDIUM: r E(r) is nondecreasing on r > 0, the content of "E is increasing"
  that the book uses on the range where the min is 1.
* LEAF `sqrt_exp_antitone_low`, MEDIUM: sqrt t e^(- E(r) t) decreases on
  4 pi abs delta <= t <= (2 pi delta)^2, the range where the min is sqrt t / (2 pi abs delta).
* PROVED `exp_E_antitone`: e^(- E(r) t) decreases in t > 0, from `rE_mono`.
* PROVED `bookEnv_antitone_S16`, the exact statement of the LEAF, rfl check, from the two
  LEAFs by the three cases of the book: both points above (2 pi delta)^2, both below, or one on
  each side, chained through (2 pi delta)^2; the factor 1 + 5.6/t decreases.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16EnvMono
open Real
open LeanLab.HelfgottMajor.S16LargeSide

/-- LEAF: book Part IV, Lemma 16.14, proof, page 438, "E is increasing", in the form used:
r E(r) is nondecreasing on r > 0, E of display 15.2. MEDIUM.
Route: r E(r) = r arccos(1/upsilon(r))/2 - (upsilon(r) - 1) has derivative
arccos(1/upsilon(r))/2 >= 0; checked with mpmath at r = 0.01, 0.5, 2, 4, 50 to 12 digits.
A monotone E that is nonnegative gives the same; this form needs only one derivative. -/
theorem rE_mono {r1 r2 : ℝ} (h1 : 0 < r1) (h : r1 ≤ r2) :
    r1 * BookE.E r1 ≤ r2 * BookE.E r2 := by
  sorry

/-- LEAF: book Part IV, Lemma 16.14, proof, pages 438 and 439: for
4 pi abs delta <= a <= b <= (2 pi delta)^2, sqrt t e^(- E(r) t) with r = t / (pi delta)^2 is
no larger at b than at a. MEDIUM.
Route in the book: (log(sqrt t e^(- E(r) t)))' = 1/(2t) - g'(t) with
g'(t) t >= 0.11198 t^2 / (pi delta)^2 > 1/2, `BookL1614.decreasing_step`, where
g(t) = E(r) t and g'(t) = arccos(1/upsilon(r))/2 by the derivative of `rE_mono`.
Numerics: no failure on 20000 random triples, delta from 0.3 to 10^6. -/
theorem sqrt_exp_antitone_low (δ : ℝ) (hδ : δ ≠ 0) {a b : ℝ} (ha : 4 * π * |δ| ≤ a)
    (hab : a ≤ b) (hb : b ≤ (2 * π * |δ|) ^ 2) :
    √b * exp (-BookE.E (b / (π * δ) ^ 2) * b) ≤ √a * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by
  sorry

/-- PROVED from the LEAF `rE_mono`. For p > 0 the factor e^(- E(t/p) t) decreases in t > 0. -/
theorem exp_E_antitone {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hab : a ≤ b) :
    exp (-BookE.E (b / p) * b) ≤ exp (-BookE.E (a / p) * a) := by
  have h := rE_mono (div_pos ha hp) (div_le_div_of_nonneg_right hab hp.le)
  have h1 : BookE.E (a / p) * a = (a / p * BookE.E (a / p)) * p := by field_simp
  have h2 : BookE.E (b / p) * b = (b / p * BookE.E (b / p)) * p := by field_simp
  have h3 := mul_le_mul_of_nonneg_right h hp.le
  apply exp_le_exp.mpr
  linarith

/-- PROVED from the LEAFs `rE_mono` and `sqrt_exp_antitone_low`. The exact statement of the
MEDIUM LEAF `S16LargeCount.bookEnv_antitone`: book Part IV, Lemma 16.14, page 437, last claim. -/
theorem bookEnv_antitone_S16 (δ T : ℝ) (hδ : δ ≠ 0) (hT : max (4 * π * |δ|) 40 ≤ T) :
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
  have hk := exp_E_antitone hp ha0 hab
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
      · have hB := sqrt_exp_antitone_low δ hδ (hTδ.trans haT) hab hcb
        calc min 1 (√b / d) * exp (-BookE.E (b / (π * δ) ^ 2) * b)
            ≤ √b / d * exp (-BookE.E (b / (π * δ) ^ 2) * b) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hkb.le
          _ = (√b * exp (-BookE.E (b / (π * δ) ^ 2) * b)) / d := by ring
          _ ≤ (√a * exp (-BookE.E (a / (π * δ) ^ 2) * a)) / d :=
              div_le_div_of_nonneg_right hB hd.le
          _ = √a / d * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by ring
      · have hB := sqrt_exp_antitone_low δ hδ (hTδ.trans haT) hcase.le (le_refl (d ^ 2))
        have hk2 := exp_E_antitone hp (by positivity : 0 < d ^ 2) hcb.le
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

/-- Match check: the assembly has exactly the type of the MEDIUM LEAF it splits. -/
example : type_of% @S16LargeCount.bookEnv_antitone =
    type_of% @bookEnv_antitone_S16 := rfl

end LeanLab.HelfgottMajor.S16EnvMono

#print axioms LeanLab.HelfgottMajor.S16EnvMono.exp_E_antitone
#print axioms LeanLab.HelfgottMajor.S16EnvMono.bookEnv_antitone_S16
