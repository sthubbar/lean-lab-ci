import LeanLab.ExceptionalSet.UpJ200.CaseIIdFromLemma3
import LeanLab.ExceptionalSet.SPLIT_near_zero_character_bounds728
import LeanLab.ExceptionalSet.SPLIT_near_zero_integral_route728
import LeanLab.ExceptionalSet.SPLIT_near_zero_cross_series728
import LeanLab.ExceptionalSet.RealZeroLower672

/-!
P0082 pages 358 to 364, Lemma 7 case ii d.
Source: https://doi.org/10.5802/aif.1621
The existing proof split supplies the singular series and weighted deficit steps.
The zero distance input is supplied by the existing ineffective Siegel theorem.
The continuous major arc expansion remains an analytic input.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

/-- Assembly. P0082 page 364 case ii d and page 358 display 10.
Use the existing character expansion split and the proved zero distance bound.
CONDITIONAL ON the existing deeper expansion leaves of Lemma3MV617Integral
and the exceptional mean square estimate Lemma3MVSplit.mv_71_tilde.
This theorem closes no analytic estimate. -/
theorem near_zero_character_route728 :
    type_of% @LeanLab.ExceptionalSet.UpJ200.Decomp559b.leaf_near_zero_selected := by
  exact DQLeafNearZeroSelected.leaf_near_zero_selected_of_hyps
    (CaseIIdFromLemma3.caseIIdMajorLowerHyp_of_lemma3
      (NearZeroBounds728.bpLemma3Hyp_from_bounds728
        (NearZeroBounds728.expansion_from_integral728
          (NearZeroIntegral728.integral_from_bounds728
            Lemma3MV617Integral.mv_64_tilde_remainder
            Lemma3MV617Integral.mv_615_absorbed
            NearZeroCrossSeries728.cross_series_bound728))
        Lemma3MVSplit.mv_71_tilde))
    LeanLab.ExceptionalSet.Task672.realZeroDistanceHyp_proved672

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
