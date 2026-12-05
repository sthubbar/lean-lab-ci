/-
Split of `leaf_zero_tail74` from `LeanLab.BhowmikGrimmelt2026.SPLIT_lemma74` into leaves.

The target bounds the norm of the difference between the sum over all zeros of the
Dirichlet L-function and the sum over the zeros in the window `-B < re rho` and
`|im rho| <= T`, by `C * S ^ (-B)`.

The split follows the shape of the difference.  One leaf gives summability of the
full zero sum, so the difference is a genuine tsum difference.  One leaf rewrites the
difference as the tsum over the complementary zeros.  One leaf splits that
complementary tsum into the high zeros (`|im rho| > T`) and the left zeros
(`re rho <= -B`, `|im rho| <= T`).  Two leaves bound the two complementary tsums by
constants times `S ^ (-B)`.  The assembly `leaf_zero_tail74_F6237` has no sorry: it
chains the identity, the split, the triangle inequality and the two bounds.

AI wrote the Lean code. Binary Goldbach is OPEN. The leaves are open.
-/
import LeanLab.BhowmikGrimmelt2026.SPLIT_lemma74

namespace LeanLab.BhowmikGrimmelt2026

open Real Filter Topology MeasureTheory ArithmeticFunction

attribute [local instance] Classical.propDecidable

open scoped ComplexConjugate

/-- LEAF. Summability of the full zero sum of the L-function against the Mellin
kernel. Step: under the kernel hypotheses (smooth, compact support in `Ioi S`,
`S >= 1`, derivative bounds `M k`) and a primitive character, the tsum over all
zeros of `mult chi rho * mellinR Psi rho` is summable. This is the hypothesis the
complement identity needs; it is strictly weaker than the target because it asserts
no norm bound at all. -/
theorem leaf_zero_sum_summable_F6237 (M : ℕ → ℝ) (B T : ℝ) (hB : 0 < B) (hT : 0 < T)
    (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive)
    (S : ℝ) (Ψ : ℝ → ℝ) (hS : 1 ≤ S)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hcs : HasCompactSupport Ψ)
    (hsupp : tsupport Ψ ⊆ Set.Ioi S) (hb : ∀ k x, |iteratedDeriv k Ψ x| ≤ M k) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0} =>
      (mult χ ρ : ℂ) * mellinR Ψ ρ) := by
  sorry

/-- LEAF. The truncated-window difference is the complementary zero tsum. Step:
given summability of the full zero sum, subtracting the window tsum
(`-B < re rho`, `|im rho| <= T`) leaves exactly the tsum over the zeros outside the
window. This is a pure tsum bookkeeping identity, strictly weaker than the target. -/
theorem leaf_tail_eq_complement_F6237 (B T : ℝ) (r : ℕ) [NeZero r]
    (χ : DirichletCharacter ℂ r) (Ψ : ℝ → ℝ)
    (hs : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0} =>
      (mult χ ρ : ℂ) * mellinR Ψ ρ)) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0}, (mult χ ρ : ℂ) * mellinR Ψ ρ) -
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T},
        (mult χ ρ : ℂ) * mellinR Ψ ρ) =
      ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ¬ (-B < ρ.re ∧ |ρ.im| ≤ T)},
        (mult χ ρ : ℂ) * mellinR Ψ ρ :=
  zero_tail_eq_complement469 B T r χ Ψ hs

/-- LEAF. The complementary zero tsum splits into the high zeros and the left zeros.
Step: a zero outside the window has either `|im rho| > T` or (`re rho <= -B` and
`|im rho| <= T`), a disjoint partition, so the complementary tsum is the sum of the
two subtype tsums. Pure tsum bookkeeping from the summability leaf; strictly weaker
than the target. -/
theorem leaf_complement_split_F6237 (B T : ℝ) (r : ℕ) [NeZero r]
    (χ : DirichletCharacter ℂ r) (Ψ : ℝ → ℝ)
    (hs : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0} =>
      (mult χ ρ : ℂ) * mellinR Ψ ρ)) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ¬ (-B < ρ.re ∧ |ρ.im| ≤ T)},
      (mult χ ρ : ℂ) * mellinR Ψ ρ) =
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ |ρ.im| > T},
        (mult χ ρ : ℂ) * mellinR Ψ ρ) +
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re ≤ -B ∧ |ρ.im| ≤ T},
        (mult χ ρ : ℂ) * mellinR Ψ ρ) := by
  classical
  /- Work on the zero subtype with the pointwise indicators of the window complement,
  the high zeros and the left zeros; the complement is their disjoint union. -/
  let Z := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0}
  let f : Z → ℂ := fun z => (mult χ (z : ℂ) : ℂ) * mellinR Ψ (z : ℂ)
  let S : Set Z := {z | -B < (z : ℂ).re ∧ |(z : ℂ).im| ≤ T}
  let H : Set Z := {z | T < |(z : ℂ).im|}
  let L : Set Z := {z | (z : ℂ).re ≤ -B ∧ |(z : ℂ).im| ≤ T}
  have hf : Summable f := hs
  have hind : ∀ z : Z, Sᶜ.indicator f z = H.indicator f z + L.indicator f z := by
    intro z
    simp only [Set.indicator_apply, Set.mem_compl_iff, Set.mem_ofPred_eq, S, H, L]
    by_cases h1 : -B < (z : ℂ).re
    · by_cases h2 : |(z : ℂ).im| ≤ T
      · have hH : ¬ T < |(z : ℂ).im| := not_lt.mpr h2
        simp [h1, h2, hH]
      · have hH : T < |(z : ℂ).im| := lt_of_not_ge h2
        simp [h1, h2, hH]
    · have h1' : (z : ℂ).re ≤ -B := le_of_not_gt h1
      by_cases h2 : |(z : ℂ).im| ≤ T
      · have hH : ¬ T < |(z : ℂ).im| := not_lt.mpr h2
        simp [h1, h2, hH, h1']
      · have hH : T < |(z : ℂ).im| := lt_of_not_ge h2
        simp [h1, h2, hH]
  have key : (∑' z : Z, Sᶜ.indicator f z) =
      (∑' z : Z, H.indicator f z) + (∑' z : Z, L.indicator f z) := by
    have hfun : (fun z : Z => H.indicator f z + L.indicator f z)
        = fun z : Z => Sᶜ.indicator f z := funext fun z => (hind z).symm
    rw [← hfun]
    exact (hf.indicator H).tsum_add (hf.indicator L)
  have eA : (∑' z : Z, Sᶜ.indicator f z) =
      ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ¬ (-B < ρ.re ∧ |ρ.im| ≤ T)},
        (mult χ ρ : ℂ) * mellinR Ψ ρ := by
    rw [← tsum_subtype Sᶜ f]
    exact (Equiv.subtypeSubtypeEquivSubtypeInter
      (p := fun ρ : ℂ => DirichletCharacter.LFunction χ ρ = 0)
      (q := fun ρ : ℂ => ¬ (-B < ρ.re ∧ |ρ.im| ≤ T))).tsum_eq
      (fun ρ => (mult χ (ρ : ℂ) : ℂ) * mellinR Ψ (ρ : ℂ))
  have eB : (∑' z : Z, H.indicator f z) =
      ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ |ρ.im| > T},
        (mult χ ρ : ℂ) * mellinR Ψ ρ := by
    rw [← tsum_subtype H f]
    exact (Equiv.subtypeSubtypeEquivSubtypeInter
      (p := fun ρ : ℂ => DirichletCharacter.LFunction χ ρ = 0)
      (q := fun ρ : ℂ => T < |ρ.im|)).tsum_eq
      (fun ρ => (mult χ (ρ : ℂ) : ℂ) * mellinR Ψ (ρ : ℂ))
  have eC : (∑' z : Z, L.indicator f z) =
      ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re ≤ -B ∧ |ρ.im| ≤ T},
        (mult χ ρ : ℂ) * mellinR Ψ ρ := by
    rw [← tsum_subtype L f]
    exact (Equiv.subtypeSubtypeEquivSubtypeInter
      (p := fun ρ : ℂ => DirichletCharacter.LFunction χ ρ = 0)
      (q := fun ρ : ℂ => ρ.re ≤ -B ∧ |ρ.im| ≤ T)).tsum_eq
      (fun ρ => (mult χ (ρ : ℂ) : ℂ) * mellinR Ψ (ρ : ℂ))
  rw [eA, eB, eC] at key
  exact key

/-- LEAF. The high-zero tail bound. Step: the tsum of `mult chi rho * mellinR Psi rho`
over the zeros with `|im rho| > T` has norm at most a constant (depending only on
`M`, `B`, `T`) times `S ^ (-B)`, uniformly in the primitive character and in the
admissible kernel. This is one of the two estimates the target needs; it involves no
window tsum and no subtraction, so it is strictly weaker than the target. -/
theorem leaf_high_zero_tail_F6237 (M : ℕ → ℝ) (B T : ℝ) (hB : 0 < B) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
        ∀ (S : ℝ) (Ψ : ℝ → ℝ), 1 ≤ S → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ →
        HasCompactSupport Ψ → tsupport Ψ ⊆ Set.Ioi S →
        (∀ k x, |iteratedDeriv k Ψ x| ≤ M k) →
        ‖∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ |ρ.im| > T},
          (mult χ ρ : ℂ) * mellinR Ψ ρ‖ ≤ C * S ^ (-B) := by
  sorry

/-- LEAF. The left-zero tail bound. Step: the tsum of `mult chi rho * mellinR Psi rho`
over the zeros with `re rho <= -B` and `|im rho| <= T` has norm at most a constant
(depending only on `M`, `B`, `T`) times `S ^ (-B)`, uniformly in the primitive
character and in the admissible kernel. The Mellin decay at negative real part is
what makes this small in `S`. Strictly weaker than the target. -/
theorem leaf_left_zero_tail_F6237 (M : ℕ → ℝ) (B T : ℝ) (hB : 0 < B) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
        ∀ (S : ℝ) (Ψ : ℝ → ℝ), 1 ≤ S → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ →
        HasCompactSupport Ψ → tsupport Ψ ⊆ Set.Ioi S →
        (∀ k x, |iteratedDeriv k Ψ x| ≤ M k) →
        ‖∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re ≤ -B ∧ |ρ.im| ≤ T},
          (mult χ ρ : ℂ) * mellinR Ψ ρ‖ ≤ C * S ^ (-B) := by
  sorry

/-- The assembly: the exact statement of `leaf_zero_tail74`, proved from the leaves
above through the complement identity, the high/left split, the triangle inequality
and the two tail bounds, with no sorry. -/
theorem leaf_zero_tail74_F6237 (M : ℕ → ℝ) (B T : ℝ) (hB : 0 < B) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
        ∀ (S : ℝ) (Ψ : ℝ → ℝ), 1 ≤ S → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ → HasCompactSupport Ψ → tsupport Ψ ⊆ Set.Ioi S →
        (∀ k x, |iteratedDeriv k Ψ x| ≤ M k) →
        ‖(∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0}, (mult χ ρ : ℂ) * mellinR Ψ ρ) -
            (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ -B < ρ.re ∧ |ρ.im| ≤ T}, (mult χ ρ : ℂ) * mellinR Ψ ρ)‖ ≤ C * S ^ (-B) := by
  obtain ⟨Ch, hCh, hhigh⟩ := leaf_high_zero_tail_F6237 M B T hB hT
  obtain ⟨Cl, hCl, hleft⟩ := leaf_left_zero_tail_F6237 M B T hB hT
  refine ⟨Ch + Cl, add_nonneg hCh hCl, ?_⟩
  intro r hr χ hχ S Ψ hS hsm hcs hsupp hb
  haveI : NeZero r := hr
  have hs := leaf_zero_sum_summable_F6237 M B T hB hT r χ hχ S Ψ hS hsm hcs hsupp hb
  rw [leaf_tail_eq_complement_F6237 B T r χ Ψ hs, leaf_complement_split_F6237 B T r χ Ψ hs]
  calc ‖(∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ |ρ.im| > T},
          (mult χ ρ : ℂ) * mellinR Ψ ρ) +
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re ≤ -B ∧ |ρ.im| ≤ T},
          (mult χ ρ : ℂ) * mellinR Ψ ρ)‖
      ≤ ‖∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ |ρ.im| > T},
          (mult χ ρ : ℂ) * mellinR Ψ ρ‖ +
        ‖∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re ≤ -B ∧ |ρ.im| ≤ T},
          (mult χ ρ : ℂ) * mellinR Ψ ρ‖ := norm_add_le _ _
    _ ≤ Ch * S ^ (-B) + Cl * S ^ (-B) :=
        add_le_add (hhigh r χ hχ S Ψ hS hsm hcs hsupp hb) (hleft r χ hχ S Ψ hS hsm hcs hsupp hb)
    _ = (Ch + Cl) * S ^ (-B) := by ring

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.leaf_zero_tail74_F6237
