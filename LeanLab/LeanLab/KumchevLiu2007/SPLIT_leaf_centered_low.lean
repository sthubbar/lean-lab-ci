import LeanLab.KumchevLiu2007.Recut893_SPLIT_SPLIT_leaf_block_square_semiprime_
import LeanLab.KumchevLiu2007.SemiprimeMellinAssembly913

/-!
Split of the centered low frequency bound into a principal conductor one
estimate, a nonprincipal estimate, and the conductor reduction for a
primitive trivial character.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.Recut893

open Filter MeasureTheory Set Task556a
open LeanLab.BHP1997.Gallagher605
open LeanLab.Linnik.U1394Fejer
open LeanLab.PNTPort.LargeSieve (e norm_e)
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Principal case of the centered low frequency bound: at conductor one
the trivial character, the centered spectrum over the principal interval at
the power P to the sixty fourth has integral at most windowY times P to the
minus four. This is the principal conductor one integral estimate. -/
theorem leaf_centered_low_principal (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let P := Real.log X ^ B
      (∫ t in Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)),
        centeredSpectrum X B ε (1 : DirichletCharacter ℂ 1) t) ≤
        windowY X ε * P ^ (-4 : ℤ) := by
  filter_upwards [LeanLab.KumchevLiu2007.Task913.leaf_centered_low_checked B ε hB hε,
    ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually_ge_atTop 1]
    with X hlow hP
  dsimp only at hlow ⊢
  have h1 : ((1 : ℕ) : ℝ) ≤ Real.log X ^ B := by
    simpa only [Nat.cast_one, Function.comp_apply] using hP
  exact hlow 1 le_rfl h1 (1 : DirichletCharacter ℂ 1)
    DirichletCharacter.isPrimitive_one_level_one

/-- LEAF. Nonprincipal case of the centered low frequency bound: for a
primitive nonprincipal character of conductor q at most P, the centered
spectrum over the principal interval at the power P to the sixty fourth has
integral at most windowY times P to the minus four. This is the nonprincipal
character integral estimate with the principal character excluded. -/
theorem leaf_centered_low_nonprincipal (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let P := Real.log X ^ B
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
          (∫ t in Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)), centeredSpectrum X B ε χ t) ≤
            windowY X ε * P ^ (-4 : ℤ) := by
  filter_upwards [LeanLab.KumchevLiu2007.Task913.leaf_centered_low_checked B ε hB hε]
    with X hlow
  dsimp only at hlow ⊢
  intro q hq hqP χ hχPrim _hne
  exact hlow q hq hqP χ hχPrim

/-- LEAF. Conductor reduction for the trivial character: a primitive Dirichlet
character equal to the trivial character has conductor one. This is the small
case step that sends the trivial character branch to conductor one. -/
theorem leaf_centered_low_trivial_primitive_conductor {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hχ : χ = 1) (hχPrim : χ.IsPrimitive) :
    q = 1 := by
  sorry

/-- Assembly of the centered low frequency bound from the principal conductor
one estimate, the nonprincipal estimate, and the conductor reduction for the
trivial character. The proof splits on whether the primitive character equals
the trivial character; if it does, primitivity forces conductor one and the
principal leaf applies, otherwise the nonprincipal leaf applies. -/
theorem leaf_centered_low_split (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let P := Real.log X ^ B
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)), centeredSpectrum X B ε χ t) ≤
            windowY X ε * P ^ (-4 : ℤ) := by
  filter_upwards [leaf_centered_low_principal B ε _hB _hε,
    leaf_centered_low_nonprincipal B ε _hB _hε] with X hprinc hnonprin
  intro P q hq hqP χ hχPrim
  by_cases heq : χ = 1
  · have hq1 : q = 1 := leaf_centered_low_trivial_primitive_conductor χ heq hχPrim
    subst q
    subst heq
    simpa using hprinc
  · simpa using hnonprin q hq hqP χ hχPrim heq

end

end LeanLab.KumchevLiu2007.BlockSplit628.Recut893
