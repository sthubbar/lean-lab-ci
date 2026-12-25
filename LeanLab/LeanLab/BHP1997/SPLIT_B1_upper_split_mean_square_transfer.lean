/- Job B1 unit 27: proof of upper_split_mean_square_transfer. AI wrote the Lean code. -/
/-
The target is false as stated. The checked refutation
upper_split_mean_square_transfer_false_task794 in RefuteUpperSlackTransferTask794 takes the zero
profile, epsilon equal to nine twentieths and a spike rescaling; the density is then zero, the
distribution hypothesis holds, and the modulus one window violates the mean square conclusion.
This file restates the negation with the target's exact binders and hypotheses. No wiring.
Goldbach is open.
-/
import LeanLab.BHP1997.RefuteUpperSlackTransferTask794

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

theorem upper_split_mean_square_transfer_b1_false :
    ¬ (∀ {ω : ℝ → ℝ} {ε : ℝ} (lam : ℝ → ℕ → ℝ)
      (_hdist : Task308.ShortDistribution ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε) (upperNormCoeff ε lam)),
      Task308.ShortMeanSquare ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε) (upperNormCoeff ε lam)) :=
  upper_split_mean_square_transfer_false_task794

end LeanLab.BHP1997.DecompC165d
