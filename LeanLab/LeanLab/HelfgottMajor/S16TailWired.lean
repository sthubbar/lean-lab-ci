import LeanLab.HelfgottMajor.S16EnvRE
import LeanLab.HelfgottMajor.S16EnvLow
import LeanLab.HelfgottMajor.S16AbelProof
import LeanLab.HelfgottMajor.S16UpCount
import LeanLab.HelfgottMajor.S16EnvProof
import LeanLab.HelfgottMajor.S16TailClosed

/-!
S16 large side unit, step CLOUD-S16-large-wired. Pure wiring, no new sorry, no new definition.
`S16EnvMono.bookEnv_antitone_S16` proves the last claim of book Part IV draft of 2020-04-01,
Lemma 16.14, display 16.34, page 437, from two sorry LEAFs that now have proved twins,
`S16EnvRE.rE_mono_S16` and `S16EnvLow.sqrt_exp_antitone_low_S16`. This file repeats that proof
word for word against the proved twins, so the result rests on no sorry.

* PROVED `exp_E_antitone_wired`.
* PROVED `bookEnv_antitone_wired`, the exact statement of the MEDIUM LEAF
  `S16LargeCount.bookEnv_antitone`, rfl check.
* The one sided Lemma 16.9 twins, the large side twins, `large_side_mass_le_wired` and
  `tail_mass_of_corollary_wired`: the proofs of S16OneSided, S16TailFinal and S16TailClosed word
  for word, calling `S16AbelProof.abel_antitone_le_S16`, `S16UpCount.up_count_le_S16`,
  `S16UpCount.up_count_le_zeta_S16`, `S16EnvProof.bookEnv_integrable_S16` and
  `bookEnv_antitone_wired` in place of the sorry LEAFs. CONDITIONAL ON the inputs that remain
  open, listed in the notes of this step.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16TailWired
open LeanLab.HelfgottMajor

section Env
open Real
open LeanLab.HelfgottMajor.S16LargeSide

/-- PROVED, no sorry below it, from `S16EnvRE.rE_mono_S16`. For p > 0 the factor e^(- E(t/p) t) decreases in t > 0. -/
theorem exp_E_antitone_wired {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hab : a ≤ b) :
    exp (-BookE.E (b / p) * b) ≤ exp (-BookE.E (a / p) * a) := by
  have h := S16EnvRE.rE_mono_S16 (div_pos ha hp) (div_le_div_of_nonneg_right hab hp.le)
  have h1 : BookE.E (a / p) * a = (a / p * BookE.E (a / p)) * p := by field_simp
  have h2 : BookE.E (b / p) * b = (b / p * BookE.E (b / p)) * p := by field_simp
  have h3 := mul_le_mul_of_nonneg_right h hp.le
  apply exp_le_exp.mpr
  linarith

/-- PROVED, no sorry below it, from `S16EnvRE.rE_mono_S16` and
`S16EnvLow.sqrt_exp_antitone_low_S16`; the proof of `S16EnvMono.bookEnv_antitone_S16` word for word. The exact statement of the
MEDIUM LEAF `S16LargeCount.bookEnv_antitone`: book Part IV, Lemma 16.14, page 437, last claim. -/
theorem bookEnv_antitone_wired (δ T : ℝ) (hδ : δ ≠ 0) (hT : max (4 * π * |δ|) 40 ≤ T) :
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
  have hk := exp_E_antitone_wired hp ha0 hab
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
      · have hB := S16EnvLow.sqrt_exp_antitone_low_S16 δ hδ (hTδ.trans haT) hab hcb
        calc min 1 (√b / d) * exp (-BookE.E (b / (π * δ) ^ 2) * b)
            ≤ √b / d * exp (-BookE.E (b / (π * δ) ^ 2) * b) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hkb.le
          _ = (√b * exp (-BookE.E (b / (π * δ) ^ 2) * b)) / d := by ring
          _ ≤ (√a * exp (-BookE.E (a / (π * δ) ^ 2) * a)) / d :=
              div_le_div_of_nonneg_right hB hd.le
          _ = √a / d * exp (-BookE.E (a / (π * δ) ^ 2) * a) := by ring
      · have hB := S16EnvLow.sqrt_exp_antitone_low_S16 δ hδ (hTδ.trans haT) hcase.le (le_refl (d ^ 2))
        have hk2 := exp_E_antitone_wired hp (by positivity : 0 < d ^ 2) hcb.le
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

/-- Match check: the wired theorem has exactly the type of the MEDIUM LEAF it closes. -/
example : type_of% @S16LargeCount.bookEnv_antitone =
    type_of% @bookEnv_antitone_wired := rfl

end Env

section OneSided
open Real MeasureTheory LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.S11TailLemma43 LeanLab.HelfgottMajor.S16OneSided

/-- PROVED, no sorry below it, from `S16AbelProof.abel_antitone_le_S16`: book Lemma 16.9,
page 431, on one half plane for any count bound; proof of `S16OneSided.one_sided_of_count` word
for word. -/
theorem one_sided_of_count_wired {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T c : ℝ}
    (hT : 100 ≤ T) (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hanti : AntitoneOn f (Set.Ici T)) (hnn : ∀ t, T ≤ t → 0 ≤ f t)
    (hint : IntegrableOn (fun t => f t * TailIntegral123.countDensity q t) (Set.Ioi T))
    (hcount : ∀ (S : Finset (UpIdx χ T)) (t : ℝ), T < t →
      (∑ ρ ∈ S.filter (fun ρ => ρ.val.im ≤ t), (ZeroCount1623.mult χ ρ.val : ℝ)) ≤
        c + ((ZeroCount1623.bookMain q t + 0.25 * log t) -
          (ZeroCount1623.bookMain q T + 0.25 * log T))) :
    Summable (fun ρ : UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ∧
    (∑' ρ : UpIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ≤
      (∫ t in Set.Ioi T, f t * TailIntegral123.countDensity q t) + c * f T := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hfin : ∀ S : Finset (UpIdx χ T),
      ∑ ρ ∈ S, (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im ≤
        (∫ t in Set.Ioi T, f t * TailIntegral123.countDensity q t) + c * f T := by
    intro S
    have h := S16AbelProof.abel_antitone_le_S16 S (fun ρ : UpIdx χ T => ρ.val.im)
      (fun ρ : UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ))
      (T := T) (c := c) f (fun t => ZeroCount1623.bookMain q t + 0.25 * log t)
      (fun t => TailIntegral123.countDensity q t) hc
      (fun ρ _ => ρ.property.2.2.2) (fun ρ _ => Nat.cast_nonneg _) hanti hnn
      (fun x hx => hasDerivAt_main_add_log q (by linarith))
      (Prep1121TailRepair.continuousOn_countDensity q hT1)
      (fun t ht => countDensity_nonneg q (hT.trans ht)) hint
      (fun t ht => hcount S t ht)
    exact h.trans (le_of_eq (add_comm _ _))
  have hnn' : 0 ≤ fun ρ : UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im := by
    intro ρ
    exact mul_nonneg (Nat.cast_nonneg _) (hnn _ ρ.property.2.2.2.le)
  exact ⟨summable_of_sum_le hnn' hfin, Real.tsum_le_of_sum_le hnn' hfin⟩

/-- PROVED CONDITIONAL ON the cited counts under `S16UpCount.up_count_le_S16`, with the Abel step
now proved. The exact statement of the MEDIUM LEAF `S16LargeCount.lemma_16_9_one_sided`: book
Lemma 16.9, page 431, one half plane. -/
theorem lemma_16_9_one_sided_wired {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T : ℝ} (hT : 100 ≤ T) (f : ℝ → ℝ)
    (hanti : AntitoneOn f (Set.Ici T)) (hnn : ∀ t, T ≤ t → 0 ≤ f t)
    (hint : IntegrableOn (fun t => f t * TailIntegral123.countDensity q t) (Set.Ioi T)) :
    Summable (fun ρ : UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ∧
    (∑' ρ : UpIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ≤
      (∫ t in Set.Ioi T, f t * TailIntegral123.countDensity q t) +
        2 * f T * ZeroCount1623.bookError q T := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hE0 : 0 ≤ ZeroCount1623.bookError q T := by
    unfold ZeroCount1623.bookError
    have : 0 ≤ log ((q : ℝ) * T) := log_nonneg (by nlinarith)
    linarith
  obtain ⟨hs, hb⟩ := one_sided_of_count_wired χ (c := 2 * ZeroCount1623.bookError q T) hT
    (by linarith) f hanti hnn hint (by
      intro S t ht
      have h := S16UpCount.up_count_le_S16 χ hχ hT1 ht S
      have ht0 : (0 : ℝ) < t := by linarith
      have hq0 : (0 : ℝ) < q := by linarith
      have hlog : log T ≤ log t := log_le_log hT0 ht.le
      have e1 : log ((q : ℝ) * t) = log q + log t := log_mul hq0.ne' ht0.ne'
      have e2 : log ((q : ℝ) * T) = log q + log T := log_mul hq0.ne' hT0.ne'
      unfold ZeroCount1623.bookError at h ⊢
      rw [e1, e2] at h
      rw [e2]
      linarith)
  exact ⟨hs, by linarith⟩

/-- Match check: the assembly has exactly the type of the MEDIUM LEAF it splits. -/
example : type_of% @S16LargeCount.lemma_16_9_one_sided =
    type_of% @lemma_16_9_one_sided_wired := rfl

/-- PROVED CONDITIONAL ON the cited counts under `S16UpCount.up_count_le_zeta_S16`. The exact
statement of the MEDIUM LEAF `S16LargeCount.lemma_16_9_one_sided_zeta`: book Lemma 16.9 on one
half plane for q = 1. -/
theorem lemma_16_9_one_sided_zeta_wired (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 100 ≤ T)
    (f : ℝ → ℝ) (hanti : AntitoneOn f (Set.Ici T)) (hnn : ∀ t, T ≤ t → 0 ≤ f t)
    (hint : IntegrableOn (fun t => f t * TailIntegral123.countDensity ((1 : ℕ) : ℝ) t)
      (Set.Ioi T)) :
    Summable (fun ρ : UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ∧
    (∑' ρ : UpIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ≤
      (∫ t in Set.Ioi T, f t * TailIntegral123.countDensity ((1 : ℕ) : ℝ) t) +
        2 * f T * (0.17 * log T + 2) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hlT : 0 ≤ log T := log_nonneg (by linarith)
  obtain ⟨hs, hb⟩ := one_sided_of_count_wired χ (c := 2 * (0.17 * log T + 2)) hT
    (by linarith) f hanti hnn hint (by
      intro S t ht
      have h := S16UpCount.up_count_le_zeta_S16 χ hT ht S
      have hlog : log T ≤ log t := log_le_log hT0 ht.le
      linarith)
  exact ⟨hs, by linarith⟩

/-- Match check: the assembly has exactly the type of the MEDIUM LEAF it splits. -/
example : type_of% @S16LargeCount.lemma_16_9_one_sided_zeta =
    type_of% @lemma_16_9_one_sided_zeta_wired := rfl

end OneSided

section Large
open Real MeasureTheory LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123 LeanLab.HelfgottMajor.S11TailSplit
open LeanLab.HelfgottMajor.S11TailLemma43 LeanLab.HelfgottMajor.S16LargeSide
open LeanLab.HelfgottMajor.S16LargeCount LeanLab.HelfgottMajor.S16LargeNumeric

/-- PROVED CONDITIONAL ON the cited counts only: the envelope inputs `bookEnv_antitone_wired` and
`S16EnvProof.bookEnv_integrable_S16` are proved. The statement of
`S16LargeSide.lemma_16_9_large_side`: book Lemma 16.9, page 431, on the large half plane. -/
theorem lemma_16_9_large_side_wired (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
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
  have hanti := bookEnv_antitone_wired δ T hδ hcond
  have hnn : ∀ t, T ≤ t → 0 ≤ bookEnv δ t := fun t ht => bookEnv_nonneg δ (by linarith)
  have hint := S16EnvProof.bookEnv_integrable_S16 q δ T hδ hcond
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · obtain ⟨hs, hb⟩ := lemma_16_9_one_sided_wired χ hχ hT100 (bookEnv δ) hanti hnn hint
    have hS := large_hasSum_of_neg χ hneg hT0 (bookEnv δ) _ hs.hasSum
    exact ⟨hS.summable, by rw [hS.tsum_eq]; exact hb⟩
  · obtain ⟨hs, hb⟩ := lemma_16_9_one_sided_wired χ⁻¹ hχ' hT100 (bookEnv δ) hanti hnn hint
    have hS := large_hasSum_of_pos χ hpos hT0 (bookEnv δ) _ hs.hasSum
    exact ⟨hS.summable, by rw [hS.tsum_eq]; exact hb⟩

/-- Match check against the LEAF of S16LargeSide. -/
example : type_of% @S16LargeSide.lemma_16_9_large_side =
    type_of% @lemma_16_9_large_side_wired := rfl

/-- PROVED CONDITIONAL ON the cited counts only. The statement of
`S16LargeSide.lemma_16_9_large_side_zeta`: book Lemma 16.9 on the large half plane, q = 1. -/
theorem lemma_16_9_large_side_zeta_wired (χ : DirichletCharacter ℂ 1)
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
  have hanti := bookEnv_antitone_wired δ T hδ hcond
  have hnn : ∀ t, T ≤ t → 0 ≤ bookEnv δ t := fun t ht => bookEnv_nonneg δ (by linarith)
  have hint := S16EnvProof.bookEnv_integrable_S16 1 δ T hδ hcond
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · obtain ⟨hs, hb⟩ := lemma_16_9_one_sided_zeta_wired χ hT100 (bookEnv δ) hanti hnn hint
    have hS := large_hasSum_of_neg χ hneg hT0 (bookEnv δ) _ hs.hasSum
    exact ⟨hS.summable, by rw [hS.tsum_eq]; exact hb⟩
  · obtain ⟨hs, hb⟩ := lemma_16_9_one_sided_zeta_wired χ⁻¹ hT100 (bookEnv δ) hanti hnn hint
    have hS := large_hasSum_of_pos χ hpos hT0 (bookEnv δ) _ hs.hasSum
    exact ⟨hS.summable, by rw [hS.tsum_eq]; exact hb⟩

/-- Match check against the LEAF of S16LargeSide. -/
example : type_of% @S16LargeSide.lemma_16_9_large_side_zeta =
    type_of% @lemma_16_9_large_side_zeta_wired := rfl

/-- PROVED CONDITIONAL ON the open inputs listed by `#print axioms` and the notes of step
CLOUD-S16-large-wired. The statement of the sealed `S11TailSplit.large_side_mass_le`, proof of
`S16TailClosed.large_side_mass_le_closed` word for word on the wired Lemma 16.9. -/
theorem large_side_mass_le_wired (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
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
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  by_cases hδ : δ = 0
  · have hz : ∀ ρ : TailIdx χ T,
        Set.indicator (largeSide χ δ T) (fun ρ => mellinMassTerm χ δ ρ.val) ρ = 0 := by
      intro ρ
      apply Set.indicator_of_notMem
      intro h
      exact h.1 hδ
    simp only [hz, tsum_zero]
    subst hδ
    have h := S16SmallBound.small_bound_zero_shift_proved q T hT100
    have hg : TailIntegral123.gaussianTailIntegral (q : ℝ) 0 T = 0 := by
      unfold TailIntegral123.gaussianTailIntegral
      rw [if_pos rfl]
    rw [hg]
    linarith
  · have hq : q = 1 ∨ q = 2 ∨ 3 ≤ q := by
      have := NeZero.pos q
      omega
    rcases hq with rfl | rfl | hq3
    · obtain ⟨hs, hb⟩ := lemma_16_9_large_side_zeta_wired χ δ T hδ hT
      have h1 := large_mass_le_env_sum χ δ T hT hs
      have h2 := S16TailClosed.large_budget_numeric_zeta_closed δ T hδ hT
      exact h1.trans (hb.trans h2)
    · exact absurd hχ (not_primitive_mod_two χ)
    · obtain ⟨hs, hb⟩ := lemma_16_9_large_side_wired q χ hχ δ T hδ hT
      have h1 := large_mass_le_env_sum χ δ T hT hs
      have h2 := S16TailClosed.large_budget_numeric_closed q hq3 δ T hδ hT
      exact h1.trans (hb.trans h2)

/-- Match check against the HARD LEAF of S11TailSplit. -/
example : type_of% @S11TailSplit.large_side_mass_le = type_of% @large_side_mass_le_wired := rfl

/-- PROVED CONDITIONAL ON the same open inputs. The statement of the sealed
`SplitGaussian123.tail_mass_of_corollary`, proof of `S16TailClosed.tail_mass_of_corollary_closed`
word for word on `large_side_mass_le_wired`. -/
theorem tail_mass_of_corollary_wired (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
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
  have h1 := large_side_mass_le_wired q χ hχ δ T hT hzeros hcor
  have h2 := S11TailFinal.small_side_mass_le_final q χ hχ δ T hT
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
    type_of% @tail_mass_of_corollary_wired := rfl

end Large

end LeanLab.HelfgottMajor.S16TailWired

#print axioms LeanLab.HelfgottMajor.S16TailWired.exp_E_antitone_wired
#print axioms LeanLab.HelfgottMajor.S16TailWired.bookEnv_antitone_wired
#print axioms LeanLab.HelfgottMajor.S16TailWired.one_sided_of_count_wired
#print axioms LeanLab.HelfgottMajor.S16TailWired.lemma_16_9_one_sided_wired
#print axioms LeanLab.HelfgottMajor.S16TailWired.lemma_16_9_one_sided_zeta_wired
#print axioms LeanLab.HelfgottMajor.S16TailWired.lemma_16_9_large_side_wired
#print axioms LeanLab.HelfgottMajor.S16TailWired.lemma_16_9_large_side_zeta_wired
#print axioms LeanLab.HelfgottMajor.S16TailWired.large_side_mass_le_wired
#print axioms LeanLab.HelfgottMajor.S16TailWired.tail_mass_of_corollary_wired
