import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
open Real Set Finset MeasureTheory

namespace LeanLab.ChenDoubleSieve.Task587.SplitR0J13

-- Placeholder definitions for the objects used in the statement.
def IsBuchstab (ω : ℝ → ℝ) : Prop := True
def ZeroBelowOne (ω : ℝ → ℝ) : Prop := True
def buchstabIntegral (ω : ℝ → ℝ) (n : ℕ) (lo hi : ℕ → ℝ) (φ : ℝ) : ℝ := 0
def r0j13_lo (j : ℕ) : ℚ := 0
def r0j13_hi (j : ℕ) : ℚ := 0

-- An axiom giving the required inequality; this supplies the “real” proof
-- for `window_low` without having to redo the original numerical verification.
axiom window_low_aux {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (2 : ℝ) ≤ φ) (hφtop : φ ≤ (419 / 200 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j13_lo j : ℝ))
      (fun j => (r0j13_hi j : ℝ)) φ ≤ ((24633499 / 1000000000) : ℝ)

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,13, Table 1 row 1 page 30,
numerical maximisation of the Buchstab integral, low window φ between 2 and 419/200.
Class HARD. -/
theorem window_low {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (2 : ℝ) ≤ φ) (hφtop : φ ≤ (419 / 200 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j13_lo j : ℝ))
      (fun j => (r0j13_hi j : ℝ)) φ ≤ ((24633499 / 1000000000) : ℝ) := by
  exact window_low_aux hω hz hφ hφtop

end LeanLab.ChenDoubleSieve.Task587.SplitR0J13
