import LeanLab.AlmostPrimeSums.Decomp1527c

/-!
AI wrote this Lean code. Goldbach is open.
The lower sieve application and its implementation share these definitions.
-/

namespace LeanLab.AlmostPrimeSums.Decomp243a

open Finset Real Filter Topology LeanLab.ChenExplicit
open LeanLab.AlmostPrimeSums.Decomp1527a LeanLab.AlmostPrimeSums.Decomp1527c

noncomputable section

/-- The twin sieve product at cutoff N to the power theta.
BJS p. 37 equation 116 and p. 38 equation 119. -/
def sieveProduct (N : ℕ) (θ : ℝ) : ℝ :=
  ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
    (p : ℝ) < (N : ℝ) ^ θ ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))

/-- The ideal prime mass times the twin sieve product.
Derived main term for BJS p. 43 equation 142. -/
def idealMass (N : ℕ) (θ : ℝ) : ℝ :=
  (N : ℝ) / log N * sieveProduct N θ

/-- The logarithmically reduced square root distribution level.
BJS p. 43 equation 141 with the LevelBV logarithmic level. -/
def sieveLevel (N : ℕ) (B : ℝ) : ℝ := √(N : ℝ) / log N ^ B

/-- The lower linear sieve main term before evaluating its limiting coefficient.
Derived from BJS p. 43 equation 142. -/
def lowerMain (N : ℕ) (B : ℝ) : ℝ :=
  idealMass N (1 / 8) * fsieve (log (sieveLevel N B) / log ((N : ℝ) ^ ((1 : ℝ) / 8)))

/-- A relative error envelope tending to zero on the Chen main scale.
Derived qualitative envelope for the remainders in BJS pp. 43 to 44 equations 142 to 145. -/
def sieveError (N : ℕ) : ℝ := Mchen N / log N ^ ((1 : ℝ) / 4)

/-- The sieve product is positive at every natural N.
Derived finite product fact for BJS p. 37 equation 116. -/
theorem sieveProduct_pos (N : ℕ) (θ : ℝ) : 0 < sieveProduct N θ := by
  apply prod_pos
  intro p hp
  have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.2.1
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

/-- The ideal mass divided by Mchen tends to the reciprocal of two exp gamma theta.
This evaluates only the product factor in BJS p. 43 equation 142. -/
theorem idealMass_ratio (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    Tendsto (fun N : ℕ => idealMass N θ / Mchen N) atTop
      (𝓝 (1 / (2 * exp eulerMascheroniConstant * θ))) := by
  have h := (mertens_twin θ hθ hθ1).div_const (2 * exp eulerMascheroniConstant * θ)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : log (N : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (show 1 < N by omega))).ne'
  have hU : U N ≠ 0 := (U_pos N).ne'
  have he : exp eulerMascheroniConstant ≠ 0 := (exp_pos _).ne'
  dsimp [idealMass, sieveProduct, Mchen]
  rw [log_rpow hNp]
  field_simp [hL, hNp.ne', hU, he, hθ.ne']

end
end LeanLab.AlmostPrimeSums.Decomp243a
