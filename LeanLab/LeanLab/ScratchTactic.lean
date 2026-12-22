/-- Scratch file to observe Lean error output for a failing tactic. Standalone, no Mathlib. -/

theorem scratch_exact_q : True := by
  have h : False := by
    exact?
  sorry

/-- Observe whether `try` swallows `exact?` failure silently. -/
theorem scratch_try_exact_q : True := by
  have h : False := by
    try exact?
  <;> sorry
  exact trivial
