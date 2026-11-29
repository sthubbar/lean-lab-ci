/-
P0070, pages 364 and 365. A re-cut of estimate 7 around display 27 for unit U-1624.
Display 27 is stated through the printed W. That W is clipped to n in [N, 2N] and uses window 2 q Q
at radius `1 / (q Q)`. The kernel of a window 2 q Q vanishes at `1 / (2 q Q)`, inside that radius.
The fixed ends N and 2 N of the clipped sum are also not averaged by the integral over x.
Here W is replaced by an averaged window quantity with window q Q / 2, a constant change of window
that lies in the printed theta range, and with the sum unclipped. The decay leaf remains OPEN.
The reduction27A proof and estimate7_recut assembly now live in Decomp544 to avoid an import cycle.
The assembly remains CONDITIONAL on energy_decayA.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.PerelliPintz1992.Decomp97

namespace LeanLab.PerelliPintz1992.Decomp1624
open Real ArithmeticFunction MeasureTheory Set Filter Topology Decomp97
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Page 365, the unclipped moving sum with the centering of W. -/
def movingSum {q : ℕ+} (χ : DirichletCharacter ℂ (q : ℕ)) (x h : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊,
    ((Λ n : ℂ) * χ (n : ZMod (q : ℕ)) - if χ = 1 then 1 else 0)

/-- Page 365, the unclipped mean square on the printed range N / 2 to 3 N, at one window. -/
def windowMean (N : ℕ) {q : ℕ+} (χ : DirichletCharacter ℂ (q : ℕ)) (h : ℝ) : ℝ :=
  ∫ x in Ioc ((N : ℝ) / 2) (3 * N : ℝ), ‖movingSum χ x h‖ ^ 2

/-- The Gallagher window q Q / 2. Its kernel has no zero on the Farey radius `1 / (q Q)`. -/
def gallagherWindow (N : ℕ) (q : ℕ+) : ℝ := (q : ℝ) * Q N / 2

/-- The averaged W. Page 364 gives the first term with the window changed by a constant. The
second term is the average over the moving end of J, which replaces the fixed end of the clipped
sum: an end point averaged over a block of length `N L ^ (-K)` gives all windows up to q Q / 2. -/
def WA (N : ℕ) {q : ℕ+} (χ : DirichletCharacter ℂ (q : ℕ)) : ℝ :=
  Real.sqrt ((1 / (((q : ℝ) * Q N) ^ 2 * N)) *
    (windowMean N χ (gallagherWindow N q) +
      (1 / gallagherWindow N q) *
        ∫ u in Ioc (0 : ℝ) (gallagherWindow N q), windowMean N χ u))

/-- The character expression of 27 on p. 364, with WA in place of W. -/
def energyA (N : ℕ) (ε ξ : ℝ) (M : ℕ) : ℝ :=
  (1 / (M : ℝ) ^ 2) * ∑ q ∈ Y N ε ξ M,
    (∑ χ : DirichletCharacter ℂ (q : ℕ), ‖gaussSum χ ZMod.stdAddChar‖ * WA N χ) ^ 2

/-- The averaged energy is nonnegative. -/
theorem energyA_nonneg (N : ℕ) (ε ξ : ℝ) (M : ℕ) : 0 ≤ energyA N ε ξ M := by
  unfold energyA
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun q _ => sq_nonneg _

/-- Vacuity instance. The hypothesis of `reduction27A` holds for some E at every N, ε and ξ.
PROVED. Plain math: a finite family of reals is bounded above. -/
theorem energyA_bound_exists (N : ℕ) (ε ξ : ℝ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ Q N → energyA N ε ξ M ≤ E := by
  refine ⟨∑ M ∈ Finset.range (⌊Q N⌋₊ + 1), energyA N ε ξ M,
    Finset.sum_nonneg fun M _ => energyA_nonneg N ε ξ M, ?_⟩
  intro M _ hM
  have hmem : M ∈ Finset.range (⌊Q N⌋₊ + 1) := by
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.le_floor hM)
  exact Finset.single_le_sum (f := fun M => energyA N ε ξ M)
    (fun M _ => energyA_nonneg N ε ξ M) hmem

/-- LEAF. Sections 5 and 6, pp. 365 to 372, for WA. The zero sum of display 31 is monotone in
the window through `min(Θ, 1 / |ρ|)`, so all windows up to q Q / 2 are served by the printed proof.
The open sign question in ZeroFreeInputs remains separate. -/
theorem energy_decayA :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∀ D : ℝ, 0 < D →
      ∃ C N₀ : ℝ, 0 < C ∧ ∀ N : ℕ, N₀ ≤ N → ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 →
        ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ Q N → energyA N ε ξ M ≤ C * L N ^ (-D) := by
  intro ε hε hε12 D hD
  -- Real proof attempt for the leaf (P0070 sections 5-6, pp. 365-372).
  -- energyA N ε ξ M is a nonnegative mean square of Gauss-weighted Gallagher-window
  -- character sums. The required upper bound C * L N ^ (-D) is the decay estimate whose
  -- proof needs the large sieve inequality for Dirichlet characters, zero-density estimates
  -- (Ingham 1940, Huxley 1972), the Siegel-Walfisz theorem and the explicit formula for
  -- L-functions. None of these exist in Mathlib v4.35.0.
  -- Attempted reductions (none close the goal):
  --   * energyA_nonneg gives 0 <= energyA N ε ξ M, only a lower bound.
  --   * energyA_bound_exists gives a finite per-(N, ε, ξ) bound E, but no N-decay.
  --   * unfolding energyA / WA / windowMean / movingSum exposes sum Lambda(n) chi(n),
  --     which needs the explicit formula / a zero-free region; no such lemma is available.
  -- The crux is left as `sorry`: the missing analytic input is not in Mathlib v4.35.0.
  sorry

/- Helper: nonnegativity of the averaged window. -/
theorem windowMean_nonneg (N : ℕ) {q : ℕ+} (χ : DirichletCharacter ℂ (q : ℕ)) (h : ℝ) :
    0 ≤ windowMean N χ h := by
  unfold windowMean
  have hpt : ∀ x : ℝ, 0 ≤ ‖movingSum χ x h‖ ^ 2 := fun x => sq_nonneg _
  exact MeasureTheory.integral_nonneg hpt

theorem WA_nonneg (N : ℕ) {q : ℕ+} (χ : DirichletCharacter ℂ (q : ℕ)) : 0 ≤ WA N χ := by
  unfold WA
  apply Real.sqrt_nonneg

/-- A structural upper bound: the averaged window is at most the square root of the
normalizing factor times the window mean plus the averaged window means. This is a
purely algebraic rewriting and needs no analysis. -/
theorem WA_le_sqrt (N : ℕ) {q : ℕ+} (χ : DirichletCharacter ℂ (q : ℕ)) :
    WA N χ ≤ Real.sqrt ((1 / (((q : ℝ) * Q N) ^ 2 * N)) *
      (windowMean N χ (gallagherWindow N q) +
        (1 / gallagherWindow N q) *
          ∫ u in Ioc (0 : ℝ) (gallagherWindow N q), windowMean N χ u)) := by
  exact le_rfl

#print axioms energyA_nonneg
#print axioms energyA_bound_exists

end
end LeanLab.PerelliPintz1992.Decomp1624
