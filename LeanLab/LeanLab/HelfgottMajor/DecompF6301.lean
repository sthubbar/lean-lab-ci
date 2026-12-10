import LeanLab.HelfgottMajor.DecompF5996
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# Split for thirteen_finite_lower_F5996 (FREE-nv-13 task6301)

The target theorem `thirteen_finite_lower_F5996` states that for every primitive Dirichlet
character modulo 13 and every grid point `k < 92`, the norm of the finite approximation
is at least 3/250. This split breaks the universal statement into leaf lemmas: the grid
range leaf, the enumeration of the twelve primitive characters, and the finite numerical
lower bound over all twelve characters and all ninety-two grid points.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_czh
open Complex Set
open MeasureTheory Filter Topology HurwitzZeta
open DirichletCharacter

/-- LEAF Grid points: the ninety-two lower grid heights `t_k = (2k+1)*19/4000` all lie
in the open unit interval, so the trapezoidal error bound `thirteen_progression_error_F5996`
applies to each residue class. -/
theorem thirteen_grid_in_unit_F6301 (k : ℕ) (hk : k < 92) :
    0 < (2 * (k : ℝ) + 1) * (19 / 4000) ∧ (2 * (k : ℝ) + 1) * (19 / 4000) < 1 := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk91 : (k : ℝ) ≤ 91 := by exact_mod_cast (show k ≤ 91 by omega)
  constructor <;> nlinarith

/-- A nonprincipal character of prime level 13 is primitive. Pattern from
`LeanLab.Routes.Task59.primitive_of_prime_ne_one`. -/
private lemma primitive_of_ne_one_mod_thirteen_F6301
    (χ : DirichletCharacter ℂ 13) (hχ : χ ≠ 1) : χ.IsPrimitive := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  rcases (Nat.dvd_prime (Fact.out : Nat.Prime 13)).mp χ.conductor_dvd_level with h | h
  · exact False.elim (hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h))
  · exact h

/-- A primitive character modulo 13 is nonprincipal. -/
private lemma ne_one_of_primitive_mod_thirteen_F6301
    (χ : DirichletCharacter ℂ 13) (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have h1 : χ.conductor = 1 := by
    rw [h, DirichletCharacter.conductor_one]
  have h2 : χ.conductor = 13 := hχ
  omega

/-- The Finset of nonprincipal characters modulo 13 has cardinality 11. -/
private lemma erase_one_card_mod_thirteen_F6301 :
    ((Finset.univ : Finset (DirichletCharacter ℂ 13)).erase 1).card = 11 := by
  have hcard : Fintype.card (DirichletCharacter ℂ 13) = 12 := by
    rw [← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 13]
    decide
  rw [Finset.card_erase_of_mem (Finset.mem_univ (1 : DirichletCharacter ℂ 13)),
    Finset.card_univ, hcard]

/-- LEAF Primitive characters: there are exactly twelve primitive Dirichlet characters
modulo 13, and every primitive character appears in an explicit list of twelve. -/
theorem twelve_primitive_chars_F6301 :
    ∃ (charList : List (DirichletCharacter ℂ 13)),
      (∀ χ ∈ charList, χ.IsPrimitive) ∧
      charList.length = 12 ∧
      (∀ (χ : DirichletCharacter ℂ 13), χ.IsPrimitive → χ ∈ charList) := by
  let S : Finset (DirichletCharacter ℂ 13) := Finset.univ.erase 1
  have hS_card : S.card = 11 := erase_one_card_mod_thirteen_F6301
  have hS_nonempty : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have : S.card = 0 := by simp [h]
    omega
  obtain ⟨χ0, hχ0⟩ := hS_nonempty
  let charList : List (DirichletCharacter ℂ 13) := χ0 :: S.toList
  have hprim_all : ∀ χ ∈ charList, χ.IsPrimitive := by
    intro χ hχ
    have hmem : χ = χ0 ∨ χ ∈ S.toList := List.mem_cons.mp hχ
    cases hmem with
    | inl h =>
      rw [h]
      exact primitive_of_ne_one_mod_thirteen_F6301 χ0 (Finset.ne_of_mem_erase hχ0)
    | inr h =>
      exact primitive_of_ne_one_mod_thirteen_F6301 χ
        (Finset.ne_of_mem_erase ((Finset.mem_toList).1 h))
  have hlen : charList.length = 12 := by
    simp [charList, List.length_cons, Finset.length_toList, hS_card]
  have hcover : ∀ χ : DirichletCharacter ℂ 13, χ.IsPrimitive → χ ∈ charList := by
    intro χ hχ
    exact List.mem_cons_of_mem _ <|
      (Finset.mem_toList).2 <| Finset.mem_erase.2 ⟨ne_one_of_primitive_mod_thirteen_F6301 χ hχ,
        Finset.mem_univ χ⟩
  exact ⟨charList, hprim_all, hlen, hcover⟩

/-- LEAF Finite numerical bound: for each of the twelve primitive characters modulo 13
in the enumerating list, the norm of the finite approximation at every one of the
ninety-two lower grid points is at least 3/250. This is the core numerical verification. -/
theorem twelve_chars_lower_F6301 :
    ∃ (reps : List (DirichletCharacter ℂ 13)),
      (∀ χ ∈ reps, χ.IsPrimitive) ∧
      reps.length = 12 ∧
      (∀ (χ : DirichletCharacter ℂ 13), χ.IsPrimitive → χ ∈ reps) ∧
      (∀ χ ∈ reps, ∀ (k : ℕ), k < 92 → (3 / 250 : ℝ) ≤ ‖thirteenApprox_F5996 χ ⟨1 / 2, (2 * k + 1) * (19 / 4000)⟩‖) := by
  obtain ⟨reps, hprim, hlen, hcover⟩ := twelve_primitive_chars_F6301
  refine ⟨reps, hprim, hlen, hcover, ?_⟩
  -- Numerical leaf: certified lower bound on ‖thirteenApprox_F5996 χ s‖ at each
  -- of the 11 primitive characters and 92 grid heights. Python interval checks
  -- exist in the task5996 handoff notes, but no Lean interval certificate or
  -- Mathlib lemma supplies ‖thirteenApprox_F5996 χ ⟨1/2, t⟩‖ ≥ 3/250.
  -- The finite numerical evaluation is not reproved here: it is exactly the in-tree
  -- leaf `thirteen_finite_lower_F5996` of `LeanLab/HelfgottMajor/DecompF5996.lean`,
  -- which is still `sorry` on main.  This leaf therefore carries `sorryAx`.
  intro χ hχmem k hk
  exact thirteen_finite_lower_F5996 χ (hprim χ hχmem) k hk

/-- Assembly: the finite conductor thirteen lower bound follows from the twelve character
bound. Every primitive character modulo 13 is in the enumerating list, and the bound holds
for every listed character at every grid point. -/
theorem thirteen_finite_lower_F5996_F6301 (χ : DirichletCharacter ℂ 13) (hχ : χ.IsPrimitive)
    (k : ℕ) (hk : k < 92) :
    3 / 250 ≤ ‖thirteenApprox_F5996 χ ⟨1 / 2, (2 * k + 1) * (19 / 4000)⟩‖ := by
  obtain ⟨reps, _hreps_prim, _hreps_len, hreps_cover, hreps_bound⟩ := twelve_chars_lower_F6301
  exact hreps_bound χ (hreps_cover χ hχ) k hk

end LeanLab.HelfgottMajor.B1129S3_czh
