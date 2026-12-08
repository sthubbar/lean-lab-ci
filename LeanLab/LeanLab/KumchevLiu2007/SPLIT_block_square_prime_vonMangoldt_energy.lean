import LeanLab.KumchevLiu2007.SPLIT_block_square_vonMangoldt_dyadic

/-!
Kumchev and Liu 2007, P0088 page 5 hypothesis A2.2 and page 15, the prime part
of the rough weight. The fixed window prime energy splits into the von Mangoldt
form of Liu and Zhan 1997 Lemma 5.1, pages 388 and 389, and the removal of the
von Mangoldt weight. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Task556a

/-- LEAF: Liu and Zhan 1997 Lemma 5.1, pages 388 and 389, one primitive character. Class HARD.
CITED, quoted by P0088 page 15 for A2.2 with primes. Lemma 5.1: for q at most
L ^ C and (sqrt y) ^ (1/6 + eps) < Q / sqrt y at most sqrt y, the sum over chi
mod q of the integral over (y, 2y] of the squared sum over t < m^2 at most
t + Q of Lambda(m, chi) chi(m) is O(Q^2 L^(-A)), Lambda(m, chi0) = Lambda(m) - 1.
Take one term, two dyadic ranges, A = 4B - 2. The cap m below sqrt Y is the
trivial bound u^3 log^2 X / Y. Proof omitted there, after Saffari and Vaughan. -/
theorem leaf_block_square_vonMangoldt_primitive_energy (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ
            (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) ≤
          C * u ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) * Real.log X ^ 2 :=
  -- Split: two dyadic ranges of Liu and Zhan Lemma 5.1 and the window cap.
  block_square_vonMangoldt_energy_of_dyadic B ε hB hε hε'

/-- LEAF: removal of the von Mangoldt weight, P0088 page 15 with f1 = 1 / log u of page 15. Class MEDIUM.
On the square window m lies between sqrt Y / 2 and sqrt Y, so the prime
cutoff z0 of page 8 display 34 is below every m for large X. Write the prime
coefficient as the von Mangoldt coefficient over log m minus the prime power
terms. Freezing log m at the left end of each window costs at most u / sqrt Y
plus one terms of size about u / (Y log X); the prime powers with exponent at
least two number at most u / Y ^ (3/4) plus a multiple of log X per window.
Both remainders have energy below W^2 times the minus fourth power of
log X ^ B, since W is at least Y ^ (5/8) and at most Y times that power. -/
theorem leaf_block_square_prime_weight_removal (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε)
            (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * (additiveSquareEnergy (windowY X ε) u
            (squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) /
              Real.log X ^ 2 + W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) :=
  -- Split: coefficient identity, z0 support, freezing log m and prime powers.
  block_square_prime_weight_removal_of_parts B ε hB hε hε'

/-- P0088 page 5 hypothesis A2.2 and page 15, the fixed window primitive
prime energy of leaf_block_square_prime_primitive_energy, assembled from
leaf_block_square_vonMangoldt_primitive_energy and
leaf_block_square_prime_weight_removal, using u at most 3 W. -/
theorem block_square_prime_primitive_energy_of_parts (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε)
            (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤ C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C1, X1, hC1, h1⟩ := leaf_block_square_vonMangoldt_primitive_energy B ε hB hε hε'
  obtain ⟨C2, X2, hC2, h2⟩ := leaf_block_square_prime_weight_removal B ε hB hε hε'
  refine ⟨C2 * (9 * C1 + 1), max (max X1 X2) 2, by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hx1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hx2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hL2 : 0 < Real.log X ^ 2 := by positivity
  set P := (Real.log X ^ B) ^ (-4 : ℤ) with hPdef
  have hP : 0 ≤ P := zpow_nonneg (Real.rpow_nonneg hL.le _) _
  have hY0 : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith) _
  have hu0 : 0 ≤ u := (Real.rpow_nonneg hY0 _).trans hu1
  have huW : u ^ 2 ≤ 9 * W ^ 2 := by nlinarith
  have hA := h1 X hx1 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hR := h2 X hx2 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hdiv : additiveSquareEnergy (windowY X ε) u
      (squareCharacterCoefficient χ
        (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) /
        Real.log X ^ 2 ≤ C1 * u ^ 2 * P := by
    rw [div_le_iff₀ hL2]
    exact hA
  calc _ ≤ C2 * (C1 * u ^ 2 * P + W ^ 2 * P) := hR.trans
        (mul_le_mul_of_nonneg_left (by linarith) hC2.le)
    _ ≤ C2 * (C1 * (9 * W ^ 2) * P + W ^ 2 * P) := by
        gcongr
    _ = C2 * (9 * C1 + 1) * W ^ 2 * P := by ring

end LeanLab.KumchevLiu2007.BlockSplit628
