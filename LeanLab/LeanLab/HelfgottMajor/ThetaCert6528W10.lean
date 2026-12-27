/-
L28, claude/prove-L28: kernel windows 50 to 54 of the `θ x < x` certificate on
(10^4, 10^6]. Each window is 18000 steps checked by `decide +kernel`, no native_decide. Windows of
30000 steps or more hit a sharp slowdown in the kernel. AI-written Lean code, Claude.
Binary Goldbach is OPEN.
-/
import LeanLab.HelfgottMajor.ThetaCert6528Defs

namespace LeanLab.HelfgottMajor.ThetaCert6528Defs

theorem win50 : run (fac 1000) (10 ^ 12) 9902220000000000 13740837562047 917301461850275348
    18000 910000 13721250409102 899478356269407614 = true := by decide +kernel

theorem win51 : run (fac 1000) (10 ^ 12) 9902220000000000 13760048417556 935218314461450426
    18000 928000 13740837562047 917301461850275348 = true := by decide +kernel

theorem win52 : run (fac 1000) (10 ^ 12) 9902220000000000 13778897161994 953008641455019586
    18000 946000 13760048417556 935218314461450426 = true := by decide +kernel

theorem win53 : run (fac 1000) (10 ^ 12) 9902220000000000 13797397194256 970795280581882344
    18000 964000 13778897161994 953008641455019586 = true := by decide +kernel

theorem win54 : run (fac 1000) (10 ^ 12) 9902220000000000 13815561183250 988591912007407755
    18000 982000 13797397194256 970795280581882344 = true := by decide +kernel

end LeanLab.HelfgottMajor.ThetaCert6528Defs
