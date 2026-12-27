/-
Job BHPS, Opus wave. Proof of the leaf `route1129_leaf_522_regular` of
LeanLab.BHP1997.SPLIT_route1129_leaf_522_bound, stated in namespace
LeanLab.BHP1997.DecompC165d.

VERBATIM COPY: the target module has an import closure of 189 modules, too long to build
here. This file imports DecompC165dBase312, which defines `upperRawWeight` and imports
SieveConditionsC165 for `rightInterval` and `sieveQ`, and copies the one remaining
definition, `upperNormCoeff` of UpperSlackDensityCore, character for character into the
namespace LeanLab.BHP1997.OpusBHPS. The statement is repeated character for character
under the name `route1129_leaf_522_regular_BHPS`.

Proof: the integrand of both height integrals is jointly continuous in the window
variable y and the height t, because the base of each complex power is real and the
exponent 1/2 + i t has positive real part; so both height integrals are continuous in y,
the whole integrand is continuous, and a continuous function is interval integrable.
The proof does not use the hypothesis ranges on x, q and z.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DecompC165dBase312

namespace LeanLab.BHP1997.OpusBHPS
open Classical Complex LeanLab.BHP1997.Decomp132 LeanLab.BHP1997.DecompC165b
open LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- Verbatim copy of `upperNormCoeff` of LeanLab.BHP1997.UpperSlackDensityCore. -/
noncomputable def upperNormCoeff (ε : ℝ) (lam : ℝ → ℕ → ℝ) (x : ℝ) (m : ℕ) : ℝ :=
  if 2 ≤ x ^ (11 / 20 + ε) ∧ m ∈ rightInterval ε x then
    lam x m * upperRawWeight ε (x ^ (11 / 20 + ε)) m
  else 0


theorem cont_ofReal_cpow_half_BHPS :
    Continuous (fun p : ℝ × ℝ => ((p.1 : ℂ)) ^ ((1 / 2 : ℂ) + (p.2 : ℂ) * I)) := by
  have h : Continuous (fun p : ℝ × ℝ => ((p.1, (1 / 2 : ℂ) + (p.2 : ℂ) * I) : ℝ × ℂ)) := by
    fun_prop
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hre : 0 < ((1 / 2 : ℂ) + (p.2 : ℂ) * I).re := by simp
  exact ContinuousAt.comp (x := p) (g := fun q : ℝ × ℂ => (q.1 : ℂ) ^ q.2)
    (continuousAt_ofReal_cpow p.1 _ (Or.inl hre)) h.continuousAt

theorem regular_generic_BHPS (P : ℝ → ℂ) (hP : Continuous P) (T z a b : ℝ) :
    IntervalIntegrable (fun y => ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
      P t * ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
        (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) -
      (z : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
        P t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2) volume a b := by
  apply Continuous.intervalIntegrable
  have hc := cont_ofReal_cpow_half_BHPS
  have hs : ∀ t : ℝ, ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp at this
  have h1 : Continuous (fun p : ℝ × ℝ =>
      P p.2 * ((((p.1 + p.1 * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (p.2 : ℂ) * I) -
        (p.1 : ℂ) ^ ((1 / 2 : ℂ) + (p.2 : ℂ) * I)) / ((1 / 2 : ℂ) + (p.2 : ℂ) * I)) := by
    have hA : Continuous (fun p : ℝ × ℝ =>
        (((p.1 + p.1 * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (p.2 : ℂ) * I)) :=
      hc.comp (by fun_prop : Continuous (fun p : ℝ × ℝ => (p.1 + p.1 * z, p.2)))
    refine Continuous.div ((hP.comp continuous_snd).mul (hA.sub hc)) (by fun_prop) ?_
    intro p; exact hs p.2
  have h2 : Continuous (fun p : ℝ × ℝ =>
      P p.2 * (p.1 : ℂ) ^ ((1 / 2 : ℂ) + (p.2 : ℂ) * I)) :=
    (hP.comp continuous_snd).mul hc
  have i1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (y : ℝ) (t : ℝ) => P t * ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
        (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) h1 (-T) T
  have i2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (y : ℝ) (t : ℝ) => P t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) h2 (-T) T
  exact (((continuous_const.mul i1).sub (continuous_const.mul (continuous_const.mul i2))).norm).pow 2

theorem route1129_leaf_522_regular_BHPS
    {ε : ℝ} (hε : 0 < ε) (v : ℝ) {D : ℝ → ℕ → ℝ} :
    ∀ x : ℝ, 1 ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ∀ z : ℝ, 0 ≤ z →
      IntervalIntegrable (fun y => ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))), (∑ m ∈ rightInterval ε x, (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * I))) * ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) - (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) - (z : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))), (∑ m ∈ rightInterval ε x, (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * I))) * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2) volume
        (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) := by
  intro x _ q _ _ z _
  have hP : Continuous (fun t : ℝ => ∑ m ∈ rightInterval ε x,
      (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
        (m : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * I))) := by
    refine continuous_finsetSum _ fun m hm => ?_
    have hm1 : (m : ℂ) ≠ 0 := by
      have : 0 < m := by
        unfold rightInterval at hm
        rw [Finset.mem_Ioc] at hm
        omega
      exact_mod_cast this.ne'
    have hcp : Continuous (fun t : ℝ => (m : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * I))) :=
      Continuous.const_cpow (by fun_prop) (Or.inl hm1)
    refine continuous_const.div hcp fun t => ?_
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl hm1)
  exact regular_generic_BHPS _ hP _ z _ _

end LeanLab.BHP1997.OpusBHPS

#print axioms LeanLab.BHP1997.OpusBHPS.route1129_leaf_522_regular_BHPS
