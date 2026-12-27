/-
L28, claude/prove-L28: kernel windows 10 to 14 of the `θ x < x` certificate on
(10^4, 10^6]. Each window is 18000 steps checked by `decide +kernel`, no native_decide. Windows of
30000 steps or more hit a sharp slowdown in the kernel. AI-written Lean code, Claude.
Binary Goldbach is OPEN.
-/
import LeanLab.HelfgottMajor.ThetaCert6528Defs

namespace LeanLab.HelfgottMajor.ThetaCert6528Defs

theorem win10 : run (fac 1000) (10 ^ 12) 9902220000000000 12245341683426 197570652225898932
    18000 190000 12154827439070 179708478280160900 = true := by decide +kernel

theorem win11 : run (fac 1000) (10 ^ 12) 9902220000000000 12328338803507 215633010981293593
    18000 208000 12245341683426 197570652225898932 = true := by decide +kernel

theorem win12 : run (fac 1000) (10 ^ 12) 9902220000000000 12404972201733 233453862030943804
    18000 226000 12328338803507 215633010981293593 = true := by decide +kernel

theorem win13 : run (fac 1000) (10 ^ 12) 9902220000000000 12476148629998 251392969494584391
    18000 244000 12404972201733 233453862030943804 = true := by decide +kernel

theorem win14 : run (fac 1000) (10 ^ 12) 9902220000000000 12542593861057 269468968405752106
    18000 262000 12476148629998 251392969494584391 = true := by decide +kernel

end LeanLab.HelfgottMajor.ThetaCert6528Defs
