/-
L28, claude/prove-L28: kernel windows 25 to 29 of the `θ x < x` certificate on
(10^4, 10^6]. Each window is 18000 steps checked by `decide +kernel`, no native_decide. Windows of
30000 steps or more hit a sharp slowdown in the kernel. AI-written Lean code, Claude.
Binary Goldbach is OPEN.
-/
import LeanLab.HelfgottMajor.ThetaCert6528Defs

namespace LeanLab.HelfgottMajor.ThetaCert6528Defs

theorem win25 : run (fac 1000) (10 ^ 12) 9902220000000000 13077415829187 467297843906747814
    18000 460000 13039031536253 449133541285758773 = true := by decide +kernel

theorem win26 : run (fac 1000) (10 ^ 12) 9902220000000000 13114381070398 485462203858355568
    18000 478000 13077415829187 467297843906747814 = true := by decide +kernel

theorem win27 : run (fac 1000) (10 ^ 12) 9902220000000000 13150028453567 503269645911483179
    18000 496000 13114381070398 485462203858355568 = true := by decide +kernel

theorem win28 : run (fac 1000) (10 ^ 12) 9902220000000000 13184448719387 521453527729721312
    18000 514000 13150028453567 503269645911483179 = true := by decide +kernel

theorem win29 : run (fac 1000) (10 ^ 12) 9902220000000000 13217723548035 539261889726311947
    18000 532000 13184448719387 521453527729721312 = true := by decide +kernel

end LeanLab.HelfgottMajor.ThetaCert6528Defs
