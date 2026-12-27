/-
L28, claude/prove-L28: kernel windows 45 to 49 of the `θ x < x` certificate on
(10^4, 10^6]. Each window is 18000 steps checked by `decide +kernel`, no native_decide. Windows of
30000 steps or more hit a sharp slowdown in the kernel. AI-written Lean code, Claude.
Binary Goldbach is OPEN.
-/
import LeanLab.HelfgottMajor.ThetaCert6528Defs

namespace LeanLab.HelfgottMajor.ThetaCert6528Defs

theorem win45 : run (fac 1000) (10 ^ 12) 9902220000000000 13638823826858 827175909481041544
    18000 820000 13617110044531 809119055730804254 = true := by decide +kernel

theorem win46 : run (fac 1000) (10 ^ 12) 9902220000000000 13660076124061 845015700316999556
    18000 838000 13638823826858 827175909481041544 = true := by decide +kernel

theorem win47 : run (fac 1000) (10 ^ 12) 9902220000000000 13680886144616 863128973276881029
    18000 856000 13660076124061 845015700316999556 = true := by decide +kernel

theorem win48 : run (fac 1000) (10 ^ 12) 9902220000000000 13701271922092 881338069728860453
    18000 874000 13680886144616 863128973276881029 = true := by decide +kernel

theorem win49 : run (fac 1000) (10 ^ 12) 9902220000000000 13721250409102 899478356269407614
    18000 892000 13701271922092 881338069728860453 = true := by decide +kernel

end LeanLab.HelfgottMajor.ThetaCert6528Defs
