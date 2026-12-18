import LeanLab.KumchevLiu2007.VonMangoldtWindow870
import LeanLab.KumchevLiu2007.SPLIT_block_square_prime_vonMangoldt_energy

/-!
Liu and Zhan 1997, Lemma 5.1, pages 388 and 389. Extract one primitive
character from the cited sum over all characters. AI wrote the Lean code.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory
open scoped Classical

/-- CONDITIONAL ON the full character sum from Liu and Zhan 1997,
Lemma 5.1, specialized to the exponents used in this application. -/
theorem block_square_vonMangoldt_primitive_energy_of_liu_zhan_sum
    (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18)
    (hLZ : ∃ K y0 : ℝ, 0 < K ∧
      ∀ y : ℝ, y0 ≤ y → ∀ u : ℝ, y ^ (71 / 120 : ℝ) < u → u ≤ y →
        ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Real.log y ^ (B + 1) →
          (∑ χ : DirichletCharacter ℂ q, dyadicSquareEnergy y u
            (fun m => (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) -
              (if χ = 1 then 1 else 0)) * χ m)) ≤ K * u ^ 2 / Real.log y ^ (4 * B)) :
    type_of% (leaf_block_square_vonMangoldt_primitive_energy B ε hB hε hε') := by
  apply block_square_vonMangoldt_primitive_energy_of_liu_zhan B ε hB hε hε'
  obtain ⟨K, y0, hK, hb⟩ := hLZ
  refine ⟨K, max y0 1, hK, ?_⟩
  intro y hy u hu hul q hq hqy χ hprim
  have hy1 : 1 ≤ y := (le_max_right _ _).trans hy
  let : NeZero q := ⟨by omega⟩
  let c := fun (ψ : DirichletCharacter ℂ q) (m : ℕ) =>
    (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) - (if ψ = 1 then 1 else 0)) * ψ m
  have coeff : squareCharacterCoefficient χ
      (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) = c χ := by
    funext m
    by_cases heq : χ = 1
    · have hq1 : q = 1 := by
        rw [DirichletCharacter.isPrimitive_def, heq, DirichletCharacter.conductor_one] at hprim
        exact hprim.symm
      subst q
      have hunit : IsUnit (m : ZMod 1) :=
        (ZMod.isUnit_iff_coprime m 1).2 (Nat.coprime_one_right m)
      simp [squareCharacterCoefficient, c, heq, MulChar.one_apply hunit]
    · simp [squareCharacterCoefficient, c, heq]
  rw [coeff]
  exact (Finset.single_le_sum (f := fun ψ => dyadicSquareEnergy y u (c ψ))
    (fun _ _ => intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _))
    (Finset.mem_univ χ)).trans (hb y ((le_max_left _ _).trans hy) u hu hul q hqy)

end LeanLab.KumchevLiu2007.BlockSplit628
