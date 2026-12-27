/-
L28, claude/prove-L28: kernel windows 0 to 4 of the `θ x < x` certificate on
(10^4, 10^6]. Each window is 18000 steps checked by `decide +kernel`, no native_decide. Windows of
30000 steps or more hit a sharp slowdown in the kernel. AI-written Lean code, Claude.
Binary Goldbach is OPEN.
-/
import LeanLab.HelfgottMajor.ThetaCert6528Defs

namespace LeanLab.HelfgottMajor.ThetaCert6528Defs

theorem win00 : run (fac 1000) (10 ^ 12) 9902220000000000 10239992569858 17902342357986028
    18000 10000 9210341000000 0 = true := by decide +kernel

theorem win01 : run (fac 1000) (10 ^ 12) 9902220000000000 10736436452916 35826252597116681
    18000 28000 10239992569858 17902342357986028 = true := by decide +kernel

theorem win02 : run (fac 1000) (10 ^ 12) 9902220000000000 11066681205987 53849280434953182
    18000 46000 10736436452916 35826252597116681 = true := by decide +kernel

theorem win03 : run (fac 1000) (10 ^ 12) 9902220000000000 11314519093911 71807863658573919
    18000 64000 11066681205987 53849280434953182 = true := by decide +kernel

theorem win04 : run (fac 1000) (10 ^ 12) 9902220000000000 11512971139307 89789710376212293
    18000 82000 11314519093911 71807863658573919 = true := by decide +kernel

end LeanLab.HelfgottMajor.ThetaCert6528Defs
