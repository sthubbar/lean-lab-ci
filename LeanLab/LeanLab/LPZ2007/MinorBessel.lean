import LeanLab.LPZ2007.ExceptionalOfSup
import LeanLab.LPZ2007.MinorBesselCore839

namespace LeanLab.LPZ2007.MinorBessel

noncomputable section

/-- (7) and the L² bound CONDITIONAL ON the cited `minorBound` only. -/
theorem eq7_from_cited : Eq7 := eq7_of_minorBound minorBound
theorem minorL2_from_cited : MinorL2 := minorL2_of_minorBound minorBound

end

end LeanLab.LPZ2007.MinorBessel
