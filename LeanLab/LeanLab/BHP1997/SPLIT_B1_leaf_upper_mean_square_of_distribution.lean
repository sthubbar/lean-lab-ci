/- Job B1 unit 45: proof of leaf_upper_mean_square_of_distribution. AI wrote the Lean code. -/
/-
Outcome: the target leaf is FALSE conditional on its own sealed inputs `Thm4.Theorem4Paper` and
`MeanValue132.Lemma9`. This file imports the target file, since the negation must mention the
target declaration, and re-exports the existing refutation
`leaf_upper_mean_square_of_distribution_false_task895` under the B1 name. No wiring: the target
cannot be proved while its inputs hold. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upper_short_coefficient
import LeanLab.BHP1997.RefuteUpperBoundedTransferTask895

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- CONDITIONAL on the sealed inputs `h4` and `h9`. For every nonnegative divisor exponent the
universal distribution to mean square transfer stated by `leaf_upper_mean_square_of_distribution`
fails: the positive Buchstab profile gives a divisor bounded family at the exact density, and an
oscillating perturbation keeps the distribution clause and the divisor bound while the base and the
perturbed family cannot both satisfy the mean square clause. -/
theorem leaf_upper_mean_square_of_distribution_b1_false
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ¬ (∀ {b1 : ℝ → ℕ → ℝ},
      (∃ C : ℝ, ∀ x k, |b1 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) →
      Task308.ShortDistribution ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε) b1 →
      Task308.ShortMeanSquare ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε) b1) :=
  leaf_upper_mean_square_of_distribution_false_task895 h4 h9 hω hz hB hε hε8

end LeanLab.BHP1997.DecompC165d
