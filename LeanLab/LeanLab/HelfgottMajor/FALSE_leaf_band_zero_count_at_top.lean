import LeanLab.HelfgottMajor.SPLIT_zero_count_tall_band_low
import LeanLab.HelfgottMajor.BandEndpointCertificate746

/-!
Kernel checked refutation of `leaf_band_zero_count_at_top` of
`SPLIT_zero_count_tall_band_low`.

At conductor one the certified Hardy signs of `BandEndpointCertificate746` give sixteen
multiplicity weighted zeros of `zeta` at the band endpoint `2 * pi * exp 1 * exp 1`, so the
claimed bound of thirteen fails.  The certified theorem
`HardySample746.not_leaf_band_zero_count_at_top_verified` is axiom clean, with no `sorryAx`,
and has exactly the negation of the sealed leaf as its type.  No statement is changed and the
target file is untouched.
-/

namespace LeanLab.HelfgottMajor.Decomp388a

theorem not_leaf_band_zero_count_at_top :
    ¬ (type_of% @leaf_band_zero_count_at_top) :=
  HardySample746.not_leaf_band_zero_count_at_top_verified

end LeanLab.HelfgottMajor.Decomp388a

#print axioms LeanLab.HelfgottMajor.Decomp388a.not_leaf_band_zero_count_at_top
