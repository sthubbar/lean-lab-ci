/-
L28, claude/prove-L28: kernel windows 35 to 39 of the `θ x < x` certificate on
(10^4, 10^6]. Each window is 18000 steps checked by `decide +kernel`, no native_decide. Windows of
30000 steps or more hit a sharp slowdown in the kernel. AI-written Lean code, Claude.
Binary Goldbach is OPEN.
-/
import LeanLab.HelfgottMajor.ThetaCert6528Defs

namespace LeanLab.HelfgottMajor.ThetaCert6528Defs

theorem win35 : run (fac 1000) (10 ^ 12) 9902220000000000 13397010404344 646936449651243107
    18000 640000 13369273618971 629029782548135915 = true := by decide +kernel

theorem win36 : run (fac 1000) (10 ^ 12) 9902220000000000 13423998578327 665027215154000957
    18000 658000 13397010404344 646936449651243107 = true := by decide +kernel

theorem win37 : run (fac 1000) (10 ^ 12) 9902220000000000 13450277490961 683073355883704165
    18000 676000 13423998578327 665027215154000957 = true := by decide +kernel

theorem win38 : run (fac 1000) (10 ^ 12) 9902220000000000 13475883469226 701329526146574766
    18000 694000 13450277490961 683073355883704165 = true := by decide +kernel

theorem win39 : run (fac 1000) (10 ^ 12) 9902220000000000 13500850118281 719255857102678521
    18000 712000 13475883469226 701329526146574766 = true := by decide +kernel

end LeanLab.HelfgottMajor.ThetaCert6528Defs
