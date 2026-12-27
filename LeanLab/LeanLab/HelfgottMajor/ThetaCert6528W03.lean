/-
L28, claude/prove-L28: kernel windows 15 to 19 of the `θ x < x` certificate on
(10^4, 10^6]. Each window is 18000 steps checked by `decide +kernel`, no native_decide. Windows of
30000 steps or more hit a sharp slowdown in the kernel. AI-written Lean code, Claude.
Binary Goldbach is OPEN.
-/
import LeanLab.HelfgottMajor.ThetaCert6528Defs

namespace LeanLab.HelfgottMajor.ThetaCert6528Defs

theorem win15 : run (fac 1000) (10 ^ 12) 9902220000000000 12604897861268 287248228130064107
    18000 280000 12542593861057 269468968405752106 = true := by decide +kernel

theorem win16 : run (fac 1000) (10 ^ 12) 9902220000000000 12663546692921 305277611879355795
    18000 298000 12604897861268 287248228130064107 = true := by decide +kernel

theorem win17 : run (fac 1000) (10 ^ 12) 9902220000000000 12718945566682 323629070864787976
    18000 316000 12663546692921 305277611879355795 = true := by decide +kernel

theorem win18 : run (fac 1000) (10 ^ 12) 9902220000000000 12771435834848 341638446703766896
    18000 334000 12718945566682 323629070864787976 = true := by decide +kernel

theorem win19 : run (fac 1000) (10 ^ 12) 9902220000000000 12821307743021 359425350197353506
    18000 352000 12771435834848 341638446703766896 = true := by decide +kernel

end LeanLab.HelfgottMajor.ThetaCert6528Defs
