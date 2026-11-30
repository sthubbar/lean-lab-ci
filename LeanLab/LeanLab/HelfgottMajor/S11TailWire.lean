import LeanLab.HelfgottMajor.S11TailLemma43
import LeanLab.HelfgottMajor.Decomp511a

/-!
S11 third pass on the tail unit, built on S11TailLemma43, branch tail-split-p2.
Wiring: the HARD LEAF `S11TailSplit.display_3_3`, P0014 Theorem 3.1 display 3.3 page 10, is
needed by the tail route only at height abs tau above T, and T is at least 100. At that height
display 3.3 is already PROVED in the lab: `Decomp511a.same_sign_contour` for nonzero delta of the
sign of tau, from the contour rotation of section 3.8, and `Decomp503a.zero_shift_mellin_decay`
for delta equal to 0. So `display_3_3_high` below is PROVED, and the tail assembly
`tail_mass_of_corollary_S11b` proves the sealed `SplitGaussian123.tail_mass_of_corollary` from
the MEDIUM LEAF `S11TailLemma43.one_sided_small_env` and the HARD LEAF
`S11TailSplit.large_side_mass_le` only, plus ZeroCount1623.book_zero_count through the proved
summability. No new sorry.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S11TailWire
open Real LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123 LeanLab.HelfgottMajor.S11TailSplit

/-- PROVED. P0014 Theorem 3.1, display 3.3, page 10, for sigma in the closed unit interval and
abs tau at least 100, in the form of the LEAF `S11TailSplit.display_3_3`: the case of delta of
the sign of tau is `Decomp511a.same_sign_contour`, where sqrt pi times 2 pi abs delta equals the
printed 2 pi^(3/2) abs delta; the case delta equal to 0 is `Decomp503a.zero_shift_mellin_decay`. -/
theorem display_3_3_high (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hτ : 100 ≤ |s.im|) (hsgn : δ = 0 ∨ 0 < δ * s.im) :
    ‖gaussianMellin δ s‖ ≤
      exp (π / 2) * |s.im| ^ (s.re / 2) / 2 *
        (1 + 2 * π ^ ((3 : ℝ) / 2) * |δ| / sqrt |s.im|) * exp (-(π / 4) * |s.im|) := by
  rcases hsgn with h0 | hpos
  · subst h0
    have h := Decomp503a.zero_shift_mellin_decay s hσ0 hσ1 hτ
    simp only [abs_zero, mul_zero, zero_div, add_zero, mul_one]
    calc ‖gaussianMellin 0 s‖ ≤ _ := h
      _ = _ := by ring
  · have h := Decomp511a.same_sign_contour δ s hσ0 hσ1 hτ hpos
    have hpi : sqrt π * (2 * π * |δ|) = 2 * π ^ ((3 : ℝ) / 2) * |δ| := by
      have : π ^ ((3 : ℝ) / 2) = π * sqrt π := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add pi_pos, rpow_one, sqrt_eq_rpow]
      rw [this]; ring
    calc ‖gaussianMellin δ s‖ ≤ _ := h
      _ = _ := by unfold Decomp511a.sameCoefficient; rw [hpi]; ring

/-- PROVED from `display_3_3_high`: the same pointwise bound as
`S11TailSplit.small_side_pointwise`, without the LEAF `display_3_3`. -/
theorem small_side_pointwise_high {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) (ρ : TailIdx χ T)
    (hρ : ρ ∈ (largeSide χ δ T)ᶜ) :
    mellinMassTerm χ δ ρ.val ≤ (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im| := by
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have him : T < |ρ.val.im| := ρ.property.2.2.2
  have h2 : (2 : ℝ) ≤ |ρ.val.im| := by linarith
  have hsgn : δ = 0 ∨ 0 < δ * ρ.val.im := by
    simp only [largeSide, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_lt] at hρ
    by_cases hδ : δ = 0
    · exact Or.inl hδ
    · right
      have hle := hρ hδ
      have hne : ρ.val.im ≠ 0 := by
        intro h; rw [h, abs_zero] at him; linarith
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exact absurd h.symm (mul_ne_zero hδ hne)
  have h100 : (100 : ℝ) ≤ |ρ.val.im| := by linarith
  have hF := display_3_3_high δ ρ.val ρ.property.2.1.le ρ.property.2.2.1.le h100 hsgn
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

/-- PROVED CONDITIONAL ON the MEDIUM LEAF `S11TailLemma43.one_sided_small_env`: the statement
of `S11TailSplit.small_side_mass_le`, without the LEAF `display_3_3`. -/
theorem small_side_mass_le_wired (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : TailIdx χ T,
      Set.indicator (largeSide χ δ T)ᶜ (fun ρ => mellinMassTerm χ δ ρ.val) ρ) ≤
      smallBound q δ T := by
  obtain ⟨hs, hb⟩ := S11TailLemma43.lemma_4_3_small_env_S11 q χ hχ δ T hT
  have hle : ∀ ρ : TailIdx χ T,
      Set.indicator (largeSide χ δ T)ᶜ (fun ρ => mellinMassTerm χ δ ρ.val) ρ ≤
        (ZeroCount1623.mult χ ρ.val : ℝ) * smallEnv δ |ρ.val.im| := by
    intro ρ
    by_cases hρ : ρ ∈ (largeSide χ δ T)ᶜ
    · rw [Set.indicator_of_mem hρ]
      exact small_side_pointwise_high χ δ T hT ρ hρ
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

/-- PROVED CONDITIONAL ON the LEAFs `S11TailLemma43.one_sided_small_env`, MEDIUM, and
`S11TailSplit.large_side_mass_le`, HARD, and on ZeroCount1623.book_zero_count through the proved
summability: the sealed statement of P0014 Lemma 4.5, displays 4.33 to 4.35. -/
theorem tail_mass_of_corollary_S11b (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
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
  have h1 := S11TailSplit.large_side_mass_le q χ hχ δ T hT hzeros hcor
  have h2 := small_side_mass_le_wired q χ hχ δ T hT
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

/-- Match check: the rewired assembly has exactly the type of the sealed statement. -/
example : type_of% @SplitGaussian123.tail_mass_of_corollary =
    type_of% @tail_mass_of_corollary_S11b := rfl

end LeanLab.HelfgottMajor.S11TailWire

#print axioms LeanLab.HelfgottMajor.S11TailWire.display_3_3_high
#print axioms LeanLab.HelfgottMajor.S11TailWire.small_side_pointwise_high
#print axioms LeanLab.HelfgottMajor.S11TailWire.small_side_mass_le_wired
#print axioms LeanLab.HelfgottMajor.S11TailWire.tail_mass_of_corollary_S11b
