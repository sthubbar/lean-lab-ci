import LeanLab.HelfgottMajor.ZetaLineSevenHalf1129
import LeanLab.HelfgottMajor.ZetaLineThirteen1129
import LeanLab.HelfgottMajor.ZetaLineThirteenCertificates1129

/-!
# The critical line range `(13, 14]`: split at `27/2` and `55/4`

Burst fable-20261129 S3, step zetaline-p3. Source: Gram 1903 as cited in Helfgott arXiv
1305.2897v4 Section 4.6 page 56.

* PROVED in `ZetaLineThirteen1129.lean`: the range `(13, 27/2]`.
* LEAF `riemannZeta_critical_line_ne_zero_27_2_55_4`: the range `(27/2, 55/4]`.
* LEAF `riemannZeta_critical_line_ne_zero_55_4_fourteen`: the range `(55/4, 14]`.
* Assembly twin `riemannZeta_critical_line_ne_zero_thirteen_fourteen_of_split`, exactly the
  statement of `ZetaLineSevenHalf1129.riemannZeta_critical_line_ne_zero_thirteen_fourteen`,
  from the proved range and the two leaves.

The two leaves use the certificates in `ZetaLineThirteenCertificates1129`.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ZetaLineThirteenSplit1129
open Complex

/-- LEAF: Gram, Acta Math. 27 1903, cited in Helfgott arXiv 1305.2897v4 Section 4.6 page 56
through Platt's verification [Pla11], the range `(27/2, 55/4]` of the critical line. Class
MEDIUM: mpmath on 201 points gives `|ζ(1/2+it)| ≥ 0.294` on the range; the formula
`ZetaLineEMN1129.riemannZeta_eq_EM4N` started at `N = 4` has main term of norm at least `0.293`,
with minus its imaginary part at least `0.282`, against the remainder bound `0.117` of
`riemannZeta_ne_zero_of_EM4N_main_gt`. At `N = 3` the bound `0.32` is too large. For
`27/2 < t ≤ 55/4`, `ζ(1/2 + it) ≠ 0`. -/
theorem riemannZeta_critical_line_ne_zero_27_2_55_4 {t : ℝ} (ht0 : 27 / 2 < t)
    (ht : t ≤ 55 / 4) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by
  exact ZetaLine27Half1129.riemannZeta_critical_line_ne_zero_27_2_55_4_proved ht0 ht

/-- LEAF: Gram, Acta Math. 27 1903, cited in Helfgott arXiv 1305.2897v4 Section 4.6 page 56
through Platt's verification [Pla11], the range `(55/4, 14]` of the critical line. Class HARD:
mpmath on 201 points gives `|ζ(1/2+it)| ≥ 0.1056` on the range, the minimum at `t = 14`; the
formula `ZetaLineEMN1129.riemannZeta_eq_EM4N` started at `N = 6` has main term of norm at
least `0.1061`, with minus its imaginary part at least `0.104`, against the remainder bound
`0.0304`; at `N = 5` the numbers are `0.1065`, `0.103` and `0.0575`. The main term moves with
speed about 3 in `t`, so the margin `0.07` asks for nodes at spacing about `1/50` or a
derivative bound of the imaginary part. For `55/4 < t ≤ 14`, `ζ(1/2 + it) ≠ 0`. -/
theorem riemannZeta_critical_line_ne_zero_55_4_fourteen {t : ℝ} (ht0 : 55 / 4 < t)
    (ht : t ≤ 14) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by
  exact S16ZetaLine55Fourteen.riemannZeta_critical_line_ne_zero_55_4_fourteen_proved ht0 ht

/-- `ZetaLineSevenHalf1129.riemannZeta_critical_line_ne_zero_thirteen_fourteen`, exactly its
statement: Gram 1903 through Helfgott arXiv 1305.2897v4 Section 4.6 page 56, the range
`(13, 14]`, from the proved range `(13, 27/2]` and the two leaves above. -/
theorem riemannZeta_critical_line_ne_zero_thirteen_fourteen_of_split {t : ℝ} (ht0 : 13 < t)
    (ht : t ≤ 14) :
    riemannZeta (1 / 2 + t * I) ≠ 0 := by
  rcases le_or_gt t (27 / 2) with h1 | h1
  · exact ZetaLineThirteen1129.riemannZeta_critical_line_ne_zero_thirteen_27_2 ht0 h1
  rcases le_or_gt t (55 / 4) with h2 | h2
  · exact riemannZeta_critical_line_ne_zero_27_2_55_4 h1 h2
  · exact riemannZeta_critical_line_ne_zero_55_4_fourteen h2 ht

example : type_of% @riemannZeta_critical_line_ne_zero_thirteen_fourteen_of_split =
    type_of% @ZetaLineSevenHalf1129.riemannZeta_critical_line_ne_zero_thirteen_fourteen := rfl

end LeanLab.HelfgottMajor.ZetaLineThirteenSplit1129

#print axioms LeanLab.HelfgottMajor.ZetaLineThirteenSplit1129.riemannZeta_critical_line_ne_zero_27_2_55_4
#print axioms LeanLab.HelfgottMajor.ZetaLineThirteenSplit1129.riemannZeta_critical_line_ne_zero_55_4_fourteen
#print axioms LeanLab.HelfgottMajor.ZetaLineThirteenSplit1129.riemannZeta_critical_line_ne_zero_thirteen_fourteen_of_split
