/-- PERFORMANCE EVIDENCE ONLY (not part of the task deliverable). Measures whether Lean's `decide`
can handle a 14-digit primality and a million-element `.all` traversal. -/
import Mathlib.Data.Nat.Prime
import Mathlib.Data.List.Basic

theorem range_million : (List.range 1_000_000).all (fun _ : ℕ => true) = true := by decide

theorem p14 : (29999999999987 : ℕ).Prime := by decide
