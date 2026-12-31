import LeanLab.KumchevLiu2007.SPLIT_leaf_P09_factor_fourth_small_B_t372

/-!
Split of the sealed OPEN leaf `leaf_P09_small_B_band_inclusion_t372_x7k4` of
KumchevLiu2007. The inclusion of the frequency band in the symmetric interval
is separated into continuity of the fourth-power integrand, nonnegativity of
that integrand, containment of the band in the symmetric interval, and the
general set-integral monotonicity inequality, followed by the pointwise
assembly.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. First step of `leaf_P09_small_B_band_inclusion_t372_x7k4`: the
fourth power of the norm of the log polynomial is continuous in the frequency
variable `t` for every finite support `S` and every coefficient sequence `c`,
hence integrable on any closed bounded interval. -/
theorem leaf_P09_band_cont_k7q2 (S : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (fun t : ℝ => ‖logPolynomial S c t‖ ^ 4) := by
  have hcont : Continuous (fun t : ℝ => logPolynomial S c t) := by
    unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  exact hcont.norm.pow 4

/-- LEAF. Second step of `leaf_P09_small_B_band_inclusion_t372_x7k4`: the
fourth power of the norm of the log polynomial is nonnegative at every real
frequency `t`. -/
theorem leaf_P09_band_nonneg_k7q2 (S : Finset ℕ) (c : ℕ → ℂ) :
    ∀ t : ℝ, 0 ≤ ‖logPolynomial S c t‖ ^ 4 := by
  intro t
  exact pow_nonneg (norm_nonneg _) 4

/-- LEAF. Third step of `leaf_P09_small_B_band_inclusion_t372_x7k4`: the
frequency band `{t | P ^ 64 / 2 ≤ |t| ∧ |t| ≤ 2 * T'}` is contained in the
symmetric interval `Icc (-(2 * T')) (2 * T')` for every real `P` and `T'`. -/
theorem leaf_P09_band_subset_k7q2 (P T' : ℝ) :
    {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'} ⊆
      Set.Icc (-(2 * T')) (2 * T') := by
  intro t ht
  exact abs_le.mp ht.2

/-- LEAF. Fourth step of `leaf_P09_small_B_band_inclusion_t372_x7k4`: a
general set-integral monotonicity estimate, namely that for a continuous
nonnegative real function on the line the integral over any subset of a
closed interval is at most the integral over the whole interval. -/
theorem leaf_P09_band_mono_k7q2 (f : ℝ → ℝ) (a b : ℝ) (s : Set ℝ)
    (hf_cont : Continuous f) (hf_nonneg : ∀ t : ℝ, 0 ≤ f t)
    (hsub : s ⊆ Set.Icc a b) :
    (∫ t in s, f t) ≤ (∫ t in Set.Icc a b, f t) := by
  exact setIntegral_mono_set hf_cont.integrableOn_Icc
    (Filter.Eventually.of_forall hf_nonneg)
    (Filter.Eventually.of_forall fun t ht => hsub ht)

/-- Assembly of `leaf_P09_small_B_band_inclusion_t372_x7k4` from the four
leaves, applying the general set-integral monotonicity inequality to the
fourth-power integrand on the band contained in the symmetric interval. -/
theorem leaf_P09_small_B_band_inclusion_t372_x7k4_split (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (c : ℕ → ℂ),
        (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
          ‖logPolynomial S c t‖ ^ 4) ≤
        (∫ t in Set.Icc (-(2 * T')) (2 * T'), ‖logPolynomial S c t‖ ^ 4) := by
  refine Filter.Eventually.of_forall ?_
  intro X Y P T' S c
  exact leaf_P09_band_mono_k7q2
    (fun t : ℝ => ‖logPolynomial S c t‖ ^ 4)
    (-(2 * T')) (2 * T')
    {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'}
    (leaf_P09_band_cont_k7q2 S c)
    (leaf_P09_band_nonneg_k7q2 S c)
    (leaf_P09_band_subset_k7q2 P T')

end

end LeanLab.KumchevLiu2007.BlockSplit628
