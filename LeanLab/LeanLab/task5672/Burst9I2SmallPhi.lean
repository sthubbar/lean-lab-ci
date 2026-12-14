import LeanLab.ChenDoubleSieve.Task587R0J11

/-!
# task5672: the small-phi half of the row 1 `I2,11` bound

Wu 2004, arXiv 0705.1652, Lemma 5.2, page 26 and Table 1 row 1 page 30: the Buchstab
integral over `D_{2,11}` is at most `0.004545138` for every `phi >= 2`.

Above `phi = 12/5` the kernel argument `(phi - sum x) / x 1` is at least three, so the
cap `5644/10000` and the exact reciprocal polynomial moment close the bound; that half is
`I2_r0_11_large_phi` in `LeanLab.ChenDoubleSieve.Burst9I2Tail5594`. Below `phi = 12/5`
the argument can fall under three, where omega reaches `0.5671` at about `2.8`, so the
same cap does not apply and the range needs its own certified quadrature. This file is
that piece, split out of `LeanLab.ChenDoubleSieve.Burst9I2.I2_r0_11` by the task5672
branch repair so that the open step is a named leaf instead of a bare `sorry`.

AI wrote the Lean code. Binary Goldbach is open.
-/

noncomputable section
open Real Set Finset MeasureTheory
namespace LeanLab.ChenDoubleSieve.Burst9Psi2
open Wu04Functional

/-- LEAF: Wu 2004 Lemma 5.2, page 26, Table 1 row 1 page 30: for `2 <= phi < 12/5` the
Buchstab integral over `D_{2,11}` is at most `0.004545138`. A certified quadrature over the
two-dimensional ordered domain, with the exact omega, is the missing input. -/
theorem I2_r0_11_small_phi {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω) {φ : ℝ}
    (hφ : 2 ≤ φ) (hφtop : φ < (12 / 5 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (Task587.r0j11_lo j : ℝ))
      (fun j => (Task587.r0j11_hi j : ℝ)) φ ≤ (2272569/500000000 : ℝ) := by
  sorry

end LeanLab.ChenDoubleSieve.Burst9Psi2
