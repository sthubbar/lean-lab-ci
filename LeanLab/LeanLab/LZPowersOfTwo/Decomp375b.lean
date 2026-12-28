/-
P0079 page 9, display 33 and the two separate replacement errors.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.LZPowersOfTwo.Decomp418b

open Real Finset MeasureTheory Filter
noncomputable section
namespace LeanLab.LZPowersOfTwo

/-- LEAF. P0079 page 9, display 33, the J3 estimate ending before display 35.
Only the second prime sum is replaced. The written proof uses partial summation,
Cauchy Schwarz, Lemmas 6 and 7, and the prime second moment. See also Saffari
and Vaughan, Section 6, pages 24 to 25, Lemma 6 and its written proof.
CONDITIONAL ON saffari_vaughan_lemma7_p2. -/
theorem major_second_replacement375 (s : ℕ) (l1 l2 : ℝ) (μ : ℕ → ℝ) (γ η ε : ℝ)
    (hs : 2 ≤ s) (h1 : 1 < l1) (h2 : l2 < -1) (hr : 1 ≤ |l1 / l2|)
    (hμ : ∀ i, μ i ≠ 0) (hη : 0 < η) (hε : 0 < ε) (hε' : ε < 1 / (8 * l1)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℝ in atTop,
      ‖(∫ α in major293 X, integrand293 s l1 l2 μ γ η ε X α) -
        (∫ α in major293 X, mixedModel375 s l1 l2 μ γ η ε X α)‖ ≤
          δ * X * (cutoff293 s μ ε X) ^ s := by
  exact major_second_replacement_l2418 s l1 l2 μ γ η ε hs h1 h2 hr hμ hη hε hε'

/-- LEAF. P0079 page 9, after display 35, the analogous J2 estimate.
Only the first prime sum is replaced and the second factor is already continuous.
The written proof uses display 32 instead of the prime number theorem.
Saffari and Vaughan, Section 6, pages 24 to 25, gives the cited Selberg step.
CONDITIONAL ON saffari_vaughan_lemma7_p2. -/
theorem major_first_replacement375 (s : ℕ) (l1 l2 : ℝ) (μ : ℕ → ℝ) (γ η ε : ℝ)
    (hs : 2 ≤ s) (h1 : 1 < l1) (h2 : l2 < -1) (hr : 1 ≤ |l1 / l2|)
    (hμ : ∀ i, μ i ≠ 0) (hη : 0 < η) (hε : 0 < ε) (hε' : ε < 1 / (8 * l1)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℝ in atTop,
      ‖(∫ α in major293 X, mixedModel375 s l1 l2 μ γ η ε X α) -
        (∫ α in major293 X, majorModel353 s l1 l2 μ γ η ε X α)‖ ≤
          δ * X * (cutoff293 s μ ε X) ^ s := by
  exact major_first_replacement418 s l1 l2 μ γ η ε hs h1 h2 hr hμ hη hε hε'

/-- P0079 page 9, display 35. CONDITIONAL ON major_second_replacement375
and major_first_replacement375. This is the exact sealed replacement target. -/
theorem major_replacement375 (s : ℕ) (l1 l2 : ℝ) (μ : ℕ → ℝ) (γ η ε : ℝ)
    (hs : 2 ≤ s) (h1 : 1 < l1) (h2 : l2 < -1) (hr : 1 ≤ |l1 / l2|)
    (hμ : ∀ i, μ i ≠ 0) (hη : 0 < η) (hε : 0 < ε) (hε' : ε < 1 / (8 * l1)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℝ in atTop,
      ‖(∫ α in major293 X, integrand293 s l1 l2 μ γ η ε X α) -
        (∫ α in major293 X, majorModel353 s l1 l2 μ γ η ε X α)‖ ≤
          δ * X * (cutoff293 s μ ε X) ^ s := by
  intro δ hδ
  filter_upwards [major_second_replacement375 s l1 l2 μ γ η ε hs h1 h2 hr hμ hη hε hε' (δ / 2) (by positivity),
    major_first_replacement375 s l1 l2 μ γ η ε hs h1 h2 hr hμ hη hε hε' (δ / 2) (by positivity)] with X hsecond hfirst
  calc
    _ ≤ ‖(∫ α in major293 X, integrand293 s l1 l2 μ γ η ε X α) -
          (∫ α in major293 X, mixedModel375 s l1 l2 μ γ η ε X α)‖ +
        ‖(∫ α in major293 X, mixedModel375 s l1 l2 μ γ η ε X α) -
          (∫ α in major293 X, majorModel353 s l1 l2 μ γ η ε X α)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith only [hsecond, hfirst]

end LeanLab.LZPowersOfTwo
