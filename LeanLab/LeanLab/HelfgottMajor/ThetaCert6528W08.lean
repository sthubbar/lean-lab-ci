/-
L28, claude/prove-L28: kernel windows 40 to 44 of the `θ x < x` certificate on
(10^4, 10^6]. Each window is 18000 steps checked by `decide +kernel`, no native_decide. Windows of
30000 steps or more hit a sharp slowdown in the kernel. AI-written Lean code, Claude.
Binary Goldbach is OPEN.
-/
import LeanLab.HelfgottMajor.ThetaCert6528Defs

namespace LeanLab.HelfgottMajor.ThetaCert6528Defs

theorem win40 : run (fac 1000) (10 ^ 12) 9902220000000000 13525208587598 736836209741724861
    18000 730000 13500850118281 719255857102678521 = true := by decide +kernel

theorem win41 : run (fac 1000) (10 ^ 12) 9902220000000000 13548987804082 755057313076799539
    18000 748000 13525208587598 736836209741724861 = true := by decide +kernel

theorem win42 : run (fac 1000) (10 ^ 12) 9902220000000000 13572214678661 773052256307254347
    18000 766000 13548987804082 755057313076799539 = true := by decide +kernel

theorem win43 : run (fac 1000) (10 ^ 12) 9902220000000000 13594914289479 791240667412133010
    18000 784000 13572214678661 773052256307254347 = true := by decide +kernel

theorem win44 : run (fac 1000) (10 ^ 12) 9902220000000000 13617110044531 809119055730804254
    18000 802000 13594914289479 791240667412133010 = true := by decide +kernel

end LeanLab.HelfgottMajor.ThetaCert6528Defs
