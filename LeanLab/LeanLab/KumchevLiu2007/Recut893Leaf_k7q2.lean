/- Checked proof of the `leaf_centered_low` statement of the Recut893 target file,
carried here under the new name `leaf_centered_low_k7q2`.
The target module is intentionally unchanged from main: the analytic inputs used
here transitively import `StrongPNT.Fourier`, whose root-level `e` collides with
the `e` the target file opens from `PNTPort.LargeSieve` inside its sealed
statements, so the proof cannot elaborate inside the target file without
rewriting those sealed statements. Declarations in this file are new and carry
the `_k7q2` tag. The proof term is the one that elaborated on branch
`omos/KumchevLiu2007-Recut893_SPLIT_SPLIT_leaf_block_square_semiprime_-b`
at commit 3e1aa07c665822cb4c6d9af949ab9203ce783fce. -/
import LeanLab.KumchevLiu2007.Recut893_SPLIT_SPLIT_leaf_block_square_semiprime_
import LeanLab.KumchevLiu2007.Recut893Aux3_k7q2

namespace LeanLab.KumchevLiu2007.BlockSplit628.Recut893

open Filter MeasureTheory Set Task556a
open LeanLab.BHP1997.Gallagher605
open LeanLab.Linnik.U1394Fejer
open LeanLab.PNTPort.LargeSieve (e norm_e)
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- The exact `leaf_centered_low` statement of the target file
(`RFC/Recut893_SPLIT_SPLIT` unit), under a new name. The target leaf is
mediated by the low-band principal and nonprincipal prefix estimates from
`Recut893Aux3_k7q2`. -/
theorem leaf_centered_low_k7q2 (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let P := Real.log X ^ B
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)), centeredSpectrum X B ε χ t) ≤
            windowY X ε * P ^ (-4 : ℤ) := by
  filter_upwards [lowPrincipal_k7q2 B ε _hB _hε, lowNonprincipal_k7q2 B ε _hB _hε]
    with X hprinc hnonprin
  intro P q hq hqP χ hχPrim
  by_cases heq : χ = 1
  · have hq1 : q = 1 := by
      haveI : NeZero q := ⟨by omega⟩
      rw [DirichletCharacter.isPrimitive_def, heq, DirichletCharacter.conductor_one]
        at hχPrim
      exact hχPrim.symm
    subst q
    subst heq
    have hone (n : ℕ) : (1 : DirichletCharacter ℂ 1) n = 1 :=
      MulChar.one_apply ((ZMod.isUnit_iff_coprime n 1).mpr (Nat.coprime_one_right n))
    have h := hprinc (1 : DirichletCharacter ℂ 1)
    simpa only [centeredSpectrum, logPolynomial, centeredCoefficient, ite_true, hone, mul_one,
      windowY, P] using h
  · have h := hnonprin q hq hqP χ heq
    simpa only [centeredSpectrum, logPolynomial, centeredCoefficient, if_neg heq,
      sub_zero, windowY, P] using h

end

end LeanLab.KumchevLiu2007.BlockSplit628.Recut893
