import Mathlib

/-!
The existing error definition of P0014 display 4.43, with the recorded factor six repair.
Moved from Decomp123 with identical statement and body to keep the analytic imports acyclic.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp123
open Real

/-- The error expression of P0014 display 4.43, with the recorded factor 6 repair. -/
noncomputable def gaussianError (q δ x T : ℝ) : ℝ :=
  log (q * T / (2 * π)) *
      (4.329 * exp (-0.1598 * T) + 0.802 * |δ| * exp (-0.1065 * (T / (π * |δ|)) ^ 2)) +
    (2.337 * sqrt T * log (q * T) + 21.817 * sqrt T + 2.85 * log q + 74.38) / sqrt x +
    (3 * log q + 14 * |δ| + 17) / x + (log q + 6) * (1 + 6 * |δ|) / (x * sqrt x)

end LeanLab.HelfgottMajor.Decomp123
