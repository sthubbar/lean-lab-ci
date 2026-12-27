/-
L28, claude/prove-L28: kernel windows 20 to 24 of the `θ x < x` certificate on
(10^4, 10^6]. Each window is 18000 steps checked by `decide +kernel`, no native_decide. Windows of
30000 steps or more hit a sharp slowdown in the kernel. AI-written Lean code, Claude.
Binary Goldbach is OPEN.
-/
import LeanLab.HelfgottMajor.ThetaCert6528Defs

namespace LeanLab.HelfgottMajor.ThetaCert6528Defs

theorem win20 : run (fac 1000) (10 ^ 12) 9902220000000000 12868810148667 377228790286685521
    18000 370000 12821307743021 359425350197353506 = true := by decide +kernel

theorem win21 : run (fac 1000) (10 ^ 12) 9902220000000000 12914158034812 395237925143750416
    18000 388000 12868810148667 377228790286685521 = true := by decide +kernel

theorem win22 : run (fac 1000) (10 ^ 12) 9902220000000000 12957538391706 413257916802577028
    18000 406000 12914158034812 395237925143750416 = true := by decide +kernel

theorem win23 : run (fac 1000) (10 ^ 12) 9902220000000000 12999114875559 431349776120658011
    18000 424000 12957538391706 413257916802577028 = true := by decide +kernel

theorem win24 : run (fac 1000) (10 ^ 12) 9902220000000000 13039031536253 449133541285758773
    18000 442000 12999114875559 431349776120658011 = true := by decide +kernel

end LeanLab.HelfgottMajor.ThetaCert6528Defs
