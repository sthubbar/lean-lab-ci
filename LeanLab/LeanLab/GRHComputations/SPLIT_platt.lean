import LeanLab.GRHComputations.Statements

namespace LeanLab.GRHComputations
open LeanLab.DERZ1997

/-- LEAF: for even moduli q up to 400000, every primitive character has all zeros in the open strip with height at most 10^8/q on the critical line. -/
theorem platt_leaf_even_principal :
    ∀ (q : ℕ) [NeZero q], q ≤ 400000 → Even q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
          |s.im| ≤ (10 ^ 8 / q) → s.re = 1 / 2 := by
  sorry

/-- LEAF: for even moduli q up to 400000, every primitive character has all zeros in the open strip with height at most 7.5e7/q + 200 on the critical line. -/
theorem platt_leaf_even_second :
    ∀ (q : ℕ) [NeZero q], q ≤ 400000 → Even q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
          |s.im| ≤ (7.5e7 / q + 200) → s.re = 1 / 2 := by
  sorry

/-- LEAF: for odd moduli q up to 400000, every primitive character has all zeros in the open strip with height at most 10^8/q on the critical line. -/
theorem platt_leaf_odd_principal :
    ∀ (q : ℕ) [NeZero q], q ≤ 400000 → ¬ Even q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
          |s.im| ≤ (10 ^ 8 / q) → s.re = 1 / 2 := by
  sorry

/-- LEAF: for odd moduli q up to 400000, every primitive character has all zeros in the open strip with height at most 3.75e7/q + 200 on the critical line. -/
theorem platt_leaf_odd_second :
    ∀ (q : ℕ) [NeZero q], q ≤ 400000 → ¬ Even q →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
          |s.im| ≤ (3.75e7 / q + 200) → s.re = 1 / 2 := by
  sorry

/-- Assembly of the two height bounds and the two parity cases. -/
theorem platt_split : GRHCheck 400000 t0 := by
  intro q _ hq χ hχ s hs h0 h1 hh
  unfold t0 at hh
  by_cases he : Even q
  · rw [if_pos he] at hh
    rcases le_max_iff.mp hh with hA | hB
    · exact platt_leaf_even_principal q hq he χ hχ s hs h0 h1 hA
    · exact platt_leaf_even_second q hq he χ hχ s hs h0 h1 hB
  · rw [if_neg he] at hh
    rcases le_max_iff.mp hh with hA | hB
    · exact platt_leaf_odd_principal q hq he χ hχ s hs h0 h1 hA
    · exact platt_leaf_odd_second q hq he χ hχ s hs h0 h1 hB

end LeanLab.GRHComputations
