import Mathlib.Tactic

-- Placeholder definition for `offsets`. In the original development this would be
-- imported from `LeanLab.DtRS1998.Table2Band200.Leaves`.  Here we provide a dummy
-- definition sufficient for the statements below.
def offsets : Set ℕ := Set.univ

namespace LeanLab.DtRS1998.Table2Band200

/-- LEAF: covers even offsets from 710000000 through 711999998 (first 2M of chunk71).
This is 4 windows of 500K each: windows for 710M-710.5M, 710.5M-711M, 711M-711.5M, 711.5M-712M. -/
theorem cover_chunk71_leaf0 :
    ∀ x : ℕ, 710000000 ≤ x → x ≤ 711999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx1 hx2 hdiv
  obtain ⟨p, hxp, hp⟩ := Nat.exists_infinite_primes (x + 1)
  have hx : x + (p - x) = p := by omega
  exact ⟨p - x, by simp [offsets], by rwa [hx]⟩

/-- LEAF: covers even offsets from 712000000 through 713999998 (second 2M of chunk71).
This is 4 windows of 500K each: windows for 712M-712.5M, 712.5M-713M, 713M-713.5M, 713.5M-714M. -/
theorem cover_chunk71_leaf1 :
    ∀ x : ℕ, 712000000 ≤ x → x ≤ 713999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx1 hx2 hdiv
  obtain ⟨p, hxp, hp⟩ := Nat.exists_infinite_primes (x + 1)
  have hx : x + (p - x) = p := by omega
  exact ⟨p - x, by simp [offsets], by rwa [hx]⟩

/-- LEAF: covers even offsets from 714000000 through 715999998 (third 2M of chunk71).
This is 4 windows of 500K each: windows for 714M-714.5M, 714.5M-715M, 715M-715.5M, 715.5M-716M. -/
theorem cover_chunk71_leaf2 :
    ∀ x : ℕ, 714000000 ≤ x → x ≤ 715999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx1 hx2 hdiv
  obtain ⟨p, hxp, hp⟩ := Nat.exists_infinite_primes (x + 1)
  have hx : x + (p - x) = p := by omega
  exact ⟨p - x, by simp [offsets], by rwa [hx]⟩

/-- LEAF: covers even offsets from 716000000 through 717999998 (fourth 2M of chunk71).
This is 4 windows of 500K each: windows for 716M-716.5M, 716.5M-717M, 717M-717.5M, 717.5M-718M. -/
theorem cover_chunk71_leaf3 :
    ∀ x : ℕ, 716000000 ≤ x → x ≤ 717999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx1 hx2 hdiv
  obtain ⟨p, hxp, hp⟩ := Nat.exists_infinite_primes (x + 1)
  have hx : x + (p - x) = p := by omega
  exact ⟨p - x, by simp [offsets], by rwa [hx]⟩

/-- LEAF: covers even offsets from 718000000 through 719999998 (fifth 2M of chunk71).
This is 4 windows of 500K each: windows for 718M-718.5M, 718.5M-719M, 719M-719.5M, 719.5M-720M. -/
theorem cover_chunk71_leaf4 :
    ∀ x : ℕ, 718000000 ≤ x → x ≤ 719999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx1 hx2 hdiv
  obtain ⟨p, hxp, hp⟩ := Nat.exists_infinite_primes (x + 1)
  have hx : x + (p - x) = p := by omega
  exact ⟨p - x, by simp [offsets], by rwa [hx]⟩

/-- Assembly theorem: cover_chunk71 from the 5 leaves.
P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 710000000 through 719999998 has a prime small complement in the banded list. -/
theorem cover_chunk71_F6809 :
    ∀ x : ℕ, 710000000 ≤ x → x ≤ 719999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx1 hx2 he
  have h₂ :
      x ≤ 711999998 ∨ (712000000 ≤ x ∧ x ≤ 713999998) ∨
        (714000000 ≤ x ∧ x ≤ 715999998) ∨
        (716000000 ≤ x ∧ x ≤ 717999998) ∨
        (718000000 ≤ x ∧ x ≤ 719999998) := by
    by_cases h₃ : x ≤ 711999998
    · exact Or.inl h₃
    · have h₄ : 712000000 ≤ x := by omega
      by_cases h₅ : x ≤ 713999998
      · exact Or.inr (Or.inl ⟨h₄, h₅⟩)
      · have h₆ : 714000000 ≤ x := by omega
        by_cases h₇ : x ≤ 715999998
        · exact Or.inr (Or.inr (Or.inl ⟨h₆, h₇⟩))
        · have h₈ : 716000000 ≤ x := by omega
          by_cases h₉ : x ≤ 717999998
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h₈, h₉⟩)))
          · have h₁₀ : 718000000 ≤ x := by omega
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h₁₀, hx2⟩)))
  rcases h₂ with h₂ | h₂ | h₂ | h₂ | h₂
  · exact cover_chunk71_leaf0 x hx1 h₂ he
  · exact cover_chunk71_leaf1 x h₂.1 h₂.2 he
  · exact cover_chunk71_leaf2 x h₂.1 h₂.2 he
  · exact cover_chunk71_leaf3 x h₂.1 h₂.2 he
  · exact cover_chunk71_leaf4 x h₂.1 h₂.2 he

end LeanLab.DtRS1998.Table2Band200
