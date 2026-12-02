/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.CofactorTypeIIVariation628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open LeanLab.PNTPort.LargeSieve LeanLab.PNTPort.Vinogradov
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Liu and Zhan 1997 page 382 before the square of the phase rows.
One fixed first-factor term with the clipped overlap and phase. -/
noncomputable def cofactorTypeIIRowTerm (Q : ℕ) (x H α : ℝ) (m r n : ℕ) : ℂ :=
  cofactorTypeIIOverlap Q x H m r n •
    e (α * (((m * (n + r) : ℕ) : ℝ) ^ 2 - ((m * n : ℕ) : ℝ) ^ 2))

/-- Liu and Zhan 1997 page 382. The product cap can be placed in the
weight so the phase row is summed over the full first-factor block. -/
theorem cofactor_typeII_row_eq_sum (Q : ℕ) (x H α R : ℝ) (r n : ℕ) :
    cofactorTypeIIRow Q x H α R r n =
      ∑ m ∈ cofactorTypeIIBlock R, cofactorTypeIIRowTerm Q x H α m r n := by
  rw [cofactorTypeIIRow, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  by_cases h : m * (n + r) < Q <;> simp [cofactorTypeIIRowTerm, cofactorTypeIIOverlap, h]

/-- Liu and Zhan 1997 page 383. The phase after differencing the first
factor is linear in the lower second factor. The product of the two
clipped overlap weights is estimated by partial summation. -/
theorem cofactor_typeII_pair_sum_le (Q m m' r U : ℕ) (x H α : ℝ) (hH : 0 ≤ H)
    (hm : m ≤ m') :
    ‖∑ n ∈ Finset.Icc 1 U,
      cofactorTypeIIRowTerm Q x H α m' r n * (starRingEnd ℂ) (cofactorTypeIIRowTerm Q x H α m r n)‖ ≤
      7 * H ^ 2 * G U (α * (2 * (r * (m' - m) * (m' + m) : ℕ) : ℝ)) := by
  let p := r * (m' - m) * (m' + m)
  let θ := α * (2 * (p : ℝ))
  let β := α * ((p : ℝ) * (2 + r))
  have hset : Finset.Icc 1 U = (Finset.range U).map (addLeftEmbedding 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
    constructor
    · intro h
      exact ⟨n - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  have hp : (p : ℝ) = (r : ℝ) * ((m' : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
    dsimp [p]
    push_cast [Nat.cast_sub hm]
    ring
  have he (j : ℕ) :
      cofactorTypeIIRowTerm Q x H α m' r (1 + j) *
          (starRingEnd ℂ) (cofactorTypeIIRowTerm Q x H α m r (1 + j)) =
        (cofactorTypeIIOverlap Q x H m r (1 + j) * cofactorTypeIIOverlap Q x H m' r (1 + j)) •
          e (β + (j : ℝ) * θ) := by
    let A (v : ℕ) := α * (((v * (1 + j + r) : ℕ) : ℝ) ^ 2 - ((v * (1 + j) : ℕ) : ℝ) ^ 2)
    have hphase : A m' + -A m = β + (j : ℝ) * θ := by
      dsimp only [A, β, θ]
      rw [hp]
      push_cast
      ring
    change (cofactorTypeIIOverlap Q x H m' r (1 + j) • e (A m')) *
        (starRingEnd ℂ) (cofactorTypeIIOverlap Q x H m r (1 + j) • e (A m)) = _
    rw [← hphase, e_add, e_neg]
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [hset, Finset.sum_map]
  simp only [addLeftEmbedding_apply, he]
  simpa only [θ, p, Nat.cast_mul, Nat.cast_ofNat] using
    cofactor_typeII_pair_geometric Q m m' r 1 U x H β θ hH

end LeanLab.KumchevLiu2007.BlockSplit628
