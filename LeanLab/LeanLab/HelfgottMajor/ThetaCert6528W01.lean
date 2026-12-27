/-
L28, claude/prove-L28: kernel windows 5 to 9 of the `θ x < x` certificate on
(10^4, 10^6]. Each window is 18000 steps checked by `decide +kernel`, no native_decide. Windows of
30000 steps or more hit a sharp slowdown in the kernel. AI-written Lean code, Claude.
Binary Goldbach is OPEN.
-/
import LeanLab.HelfgottMajor.ThetaCert6528Defs

namespace LeanLab.HelfgottMajor.ThetaCert6528Defs

theorem win05 : run (fac 1000) (10 ^ 12) 9902220000000000 11678486349539 107685587706711354
    18000 100000 11512971139307 89789710376212293 = true := by decide +kernel

theorem win06 : run (fac 1000) (10 ^ 12) 9902220000000000 11820457180606 125664642059179565
    18000 118000 11678486349539 107685587706711354 = true := by decide +kernel

theorem win07 : run (fac 1000) (10 ^ 12) 9902220000000000 11944755336068 143763572153007442
    18000 136000 11820457180606 125664642059179565 = true := by decide +kernel

theorem win08 : run (fac 1000) (10 ^ 12) 9902220000000000 12055297559293 161488886912771328
    18000 154000 11944755336068 143763572153007442 = true := by decide +kernel

theorem win09 : run (fac 1000) (10 ^ 12) 9902220000000000 12154827439070 179708478280160900
    18000 172000 12055297559293 161488886912771328 = true := by decide +kernel

end LeanLab.HelfgottMajor.ThetaCert6528Defs
