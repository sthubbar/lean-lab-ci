/- AI wrote this Lean code for CODEX task887.
Journal pp. 1221 and 1222. Goldbach is open. -/
import LeanLab.BS2022GRH.Decomp374c

namespace LeanLab.BS2022GRH.Decomp138
open Real Finset Classical ChenThresholdGRH

/-- Display 9, p. 1222. The exact interval estimate comes from the
existing assembly of the cited Lemma 6 numerical inputs. -/
theorem reciprocal_sum_lt (z u : ℝ) (hz : exp 2753 < z) (hu : 400 ≤ u) (huz : u < z) :
    ∑ p ∈ band u z, (1 : ℝ) / p < log (log z) - log (log u) + 1.131e-7 := by
  exact Decomp374c.reciprocal_sum_lt z u hz hu huz

/-- Lemma 7 with display 6, p. 1221. OPEN only at the cited reciprocal sum leaf. -/
theorem lemma7J : Lemma7J := lemma7J_of_reciprocal reciprocal_sum_lt

end LeanLab.BS2022GRH.Decomp138

#print axioms LeanLab.BS2022GRH.Decomp138.reciprocal_sum_lt
#print axioms LeanLab.BS2022GRH.Decomp138.lemma7J
