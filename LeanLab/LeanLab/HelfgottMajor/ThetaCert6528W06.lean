/-
L28, claude/prove-L28: kernel windows 30 to 34 of the `θ x < x` certificate on
(10^4, 10^6]. Each window is 18000 steps checked by `decide +kernel`, no native_decide. Windows of
30000 steps or more hit a sharp slowdown in the kernel. AI-written Lean code, Claude.
Binary Goldbach is OPEN.
-/
import LeanLab.HelfgottMajor.ThetaCert6528Defs

namespace LeanLab.HelfgottMajor.ThetaCert6528Defs

theorem win30 : run (fac 1000) (10 ^ 12) 9902220000000000 13249926726341 557074632329114499
    18000 550000 13217723548035 539261889726311947 = true := by decide +kernel

theorem win31 : run (fac 1000) (10 ^ 12) 9902220000000000 13281125133174 575328082307423235
    18000 568000 13249926726341 557074632329114499 = true := by decide +kernel

theorem win32 : run (fac 1000) (10 ^ 12) 9902220000000000 13311379575968 593437686449544465
    18000 586000 13281125133174 575328082307423235 = true := by decide +kernel

theorem win33 : run (fac 1000) (10 ^ 12) 9902220000000000 13340745503738 611467927999867822
    18000 604000 13311379575968 593437686449544465 = true := by decide +kernel

theorem win34 : run (fac 1000) (10 ^ 12) 9902220000000000 13369273618971 629029782548135915
    18000 622000 13340745503738 611467927999867822 = true := by decide +kernel

end LeanLab.HelfgottMajor.ThetaCert6528Defs
