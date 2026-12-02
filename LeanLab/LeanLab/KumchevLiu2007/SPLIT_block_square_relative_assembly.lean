import LeanLab.KumchevLiu2007.BlockSquareCoefficient628
import LeanLab.KumchevLiu2007.SPLIT_block_square_relative_width
import LeanLab.KumchevLiu2007.SPLIT_leaf_block_square_prime_primitive_energy
import LeanLab.KumchevLiu2007.SPLIT_leaf_block_square_semiprime_primitive_energy

/-!
Kumchev and Liu 2007, P0088. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Task556a
attribute [local instance] Classical.propDecidable

/-- P0088 page 5 hypothesis A2.2 and page 15. The primitive prime and
semiprime estimates give the corrected relative window estimate for every
character in the original block range. Average fixed lengths for the prime
term and count squares for the shortest windows. CONDITIONAL ON the two supplied primitive estimates. -/
theorem block_square_relative_energy_of_parts
    (hPrime : type_of% @leaf_block_square_prime_primitive_energy)
    (hSemiprime : type_of% @leaf_block_square_semiprime_primitive_energy) :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, ∀ δ : ℝ, 0 < δ →
        δ ≤ (q : ℝ) * (H / Real.log X ^ B) / windowY X ε →
          relativeSquareEnergy (windowY X ε) δ
            (squareCharacterCoefficient χ (roughWeight (Task506b.z0 X B ε))
              (fun m => (f2Weight (Task506b.z0 X B ε) (m : ℝ) : ℂ))) ≤
            C * ((q : ℝ) * (H / Real.log X ^ B)) ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  intro B hB ε hε hε'
  obtain ⟨C1, X1, hC1, hprime⟩ := hPrime B ε hB hε hε'
  obtain ⟨C2, X2, hC2, hsemiprime⟩ :=
    hSemiprime B ε hB hε hε'
  obtain ⟨X3, hwidth⟩ := Filter.eventually_atTop.mp (blockSquareWidth_eventually B ε hB hε)
  obtain ⟨X4, hweights⟩ := Filter.eventually_atTop.mp
    ((blockSquareParts_eventually B ε hB hε).and (roughWeight_eventually_coprime B ε hε))
  obtain ⟨X5, hcoeff⟩ := eventual_square_defect_bound B ε hB hε hε'
  have hC : 0 < max 36 (2 * (8 * C1 + C2)) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨max 36 (2 * (8 * C1 + C2)), max X1 (max X2 (max X3 (max X4 X5))), hC, ?_⟩
  intro X H hX hlo hhi q hq hqP χ δ hδ hδmax
  simp only [max_le_iff] at hX
  obtain ⟨hX1, hX2, hX3, hX4, hX5⟩ := hX
  obtain ⟨hX, hlog, hrange⟩ := hwidth X hX3
  obtain ⟨hparts, hcoprime⟩ := hweights X hX4
  obtain ⟨hWlo, hWhi⟩ := hrange H hlo hhi q hq hqP
  let Y := windowY X ε
  let P := Real.log X ^ B
  let W := (q : ℝ) * (H / P)
  let z := Task506b.z0 X B ε
  let rough := roughWeight z
  let model : ℕ → ℂ := fun m => (f2Weight z (m : ℝ) : ℂ)
  have hY : 1 ≤ Y := Real.one_le_rpow (by linarith) (by linarith)
  have hP : 0 < P := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) B
  change relativeSquareEnergy Y δ (squareCharacterCoefficient χ rough model) ≤
    max 36 (2 * (8 * C1 + C2)) * W ^ 2 * P ^ (-4 : ℤ)
  by_cases hshort : δ * Y ≤ Y ^ (3 / 5 : ℝ)
  · calc
      _ ≤ 36 * W ^ 2 * P ^ (-4 : ℤ) :=
        relativeSquareEnergy_short_le hY hδ.le hshort hWlo hP hlog (hcoeff X hX5 χ)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (zpow_nonneg hP.le _)
  have hδlo : Y ^ (3 / 5 : ℝ) ≤ δ * Y := (lt_of_not_ge hshort).le
  let w1 := blockSquarePrimeWeight X B ε
  let w2 := blockSquareSemiprimeWeight X B ε
  let f1 : ℕ → ℂ := fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ)
  let f2 : ℕ → ℂ := fun m => ((f2Weight z (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ)
  have hsplit : relativeSquareEnergy Y δ (squareCharacterCoefficient χ rough model) =
      relativeSquareEnergy Y δ (fun m =>
        squareCharacterCoefficient χ w1 f1 m + squareCharacterCoefficient χ w2 f2 m) := by
    apply relativeSquareEnergy_congr
    intro m hm
    have hw : rough m = w1 m + w2 m := hparts m hm
    unfold squareCharacterCoefficient
    rw [hw]
    by_cases hχ : χ = 1
    · simp only [ite_eq_left hχ, f1, f2, model, Complex.ofReal_sub]
      ring
    · simp only [ite_eq_right hχ, sub_zero, add_mul]
  have hsupp (m : ℕ) (hm : m ∈ squareWindow Y) (hne : w1 m ≠ 0 ∨ w2 m ≠ 0) :
      m.Coprime q := by
    apply hcoprime q (by omega) hqP m
    change roughWeight (Task506b.z0 X B ε) m ≠ 0
    rw [hparts m hm]
    change w1 m + w2 m ≠ 0
    have h1 : w1 m = 0 ∨ w1 m = 1 := by
      unfold w1 blockSquarePrimeWeight
      split_ifs <;> simp
    have h2 : w2 m = 0 ∨ w2 m = 1 := by
      unfold w2 blockSquareSemiprimeWeight
      split_ifs <;> simp
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · simp [h1, h2] at hne
    · simp [h1, h2]
    · simp [h1, h2]
    · norm_num [h1, h2]
  have : NeZero q := ⟨by omega⟩
  have hprimitive (w f : ℕ → ℂ) (hw : ∀ m ∈ squareWindow Y, w m ≠ 0 → m.Coprime q) :
      relativeSquareEnergy Y δ (squareCharacterCoefficient χ w f) =
        relativeSquareEnergy Y δ (squareCharacterCoefficient χ.primitiveCharacter w f) :=
    relativeSquareEnergy_congr fun m hm => squareCharacterCoefficient_primitive χ w f m (hw m hm)
  have hd : 1 ≤ χ.conductor := Nat.one_le_iff_ne_zero.mpr χ.conductor_ne_zero
  have hdP : (χ.conductor : ℝ) ≤ P :=
    (by exact_mod_cast Nat.le_of_dvd (show 0 < q by omega) χ.conductor_dvd_level :
      (χ.conductor : ℝ) ≤ q).trans hqP
  have hY0 : 0 < Y := by linarith
  have hδW : δ * Y ≤ W := (le_div_iff₀ hY0).mp hδmax
  have h1 : relativeSquareEnergy Y δ (squareCharacterCoefficient χ.primitiveCharacter w1 f1) ≤
      8 * (C1 * W ^ 2 * P ^ (-4 : ℤ)) := by
    apply relativeSquareEnergy_le_additive hY0 hδ
    intro u hu
    exact hprime X hX1 W hWlo hWhi χ.conductor hd hdP χ.primitiveCharacter
      χ.primitiveCharacter_isPrimitive u (hδlo.trans hu.1)
      (hu.2.trans (mul_le_mul_of_nonneg_left hδW (by norm_num)))
  have h2 := hsemiprime X hX2 W hWlo hWhi χ.conductor hd hdP χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive δ hδ hδlo hδmax
  calc
    _ = _ := hsplit
    _ ≤ 2 * relativeSquareEnergy Y δ (squareCharacterCoefficient χ w1 f1) +
          2 * relativeSquareEnergy Y δ (squareCharacterCoefficient χ w2 f2) :=
      relativeSquareEnergy_add_le (by linarith) _ _
    _ ≤ 2 * (8 * (C1 * W ^ 2 * P ^ (-4 : ℤ))) + 2 * (C2 * W ^ 2 * P ^ (-4 : ℤ)) := by
      rw [hprimitive w1 f1 (fun m hm h => hsupp m hm (Or.inl h)),
        hprimitive w2 f2 (fun m hm h => hsupp m hm (Or.inr h))]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
        (mul_le_mul_of_nonneg_left h2 (by norm_num))
    _ = (2 * (8 * C1 + C2)) * W ^ 2 * P ^ (-4 : ℤ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (zpow_nonneg hP.le _)

end LeanLab.KumchevLiu2007.BlockSplit628
