import LeanLab.KumchevLiu2007.VonMangoldtWide870

/-!
Kumchev and Liu 2007, P0088 page 5 hypothesis A2.2 and page 15.
Only the short side of the dyadic estimate requires a cited input.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.Recut880

open Task556a
open scoped Classical

/-- LEAF: HARD. Jianya Liu and Tao Zhan, On a theorem of Hua, Archiv der
Mathematik 69, 1997, pages 375 to 390, Lemma 5.1 on pages 388 and 389.
DOI 10.1007/s000130050136. Take the two scales X and y equal in the
source and epsilon equal to one sixtieth in the lower power bound.
Restrict to primitive characters and to widths below y divided by the
log power 4 B plus one. Mikawa and Peneva 2007, page 551, Lemma 2 proof,
uses the centered principal term in this short square estimate. -/
theorem leaf_liu_zhan_short_primitive_dyadic_mean (B : ℝ) (hB : 0 < B) :
    ∃ K y0 : ℝ, 0 < K ∧ ∀ y : ℝ, y0 ≤ y → 2 ≤ y →
      ∀ u : ℝ, y ^ (71 / 120 : ℝ) < u → u ≤ y →
        u < y / Real.log y ^ (4 * B + 1) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log y ^ (B + 1) →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        dyadicSquareEnergy y u
          (fun m => (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) -
            (if χ = 1 then 1 else 0)) * χ m) ≤ K * u ^ 2 / Real.log y ^ (4 * B) := by
  sorry

/-- LEAF: EASY. P0088 page 15 and Liu and Zhan 1997 page 388 before display 6.
On wide windows the long-interval Siegel Walfisz bound for centered prefixes
supplies the dyadic square energy estimate. See Perelli and Pintz 1993,
page 46 display 11, DOI 10.1112/jlms/s2-47.1.41. -/
theorem leaf_wide_dyadic_mean (B : ℝ) (hB : 0 < B) :
    ∃ K y0 : ℝ, 0 < K ∧ ∀ y : ℝ, y0 ≤ y →
      ∀ u : ℝ, y / Real.log y ^ (4 * B + 1) ≤ u → u ≤ y →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log y ^ (B + 1) →
      ∀ χ : DirichletCharacter ℂ q,
        dyadicSquareEnergy y u
          (squareCharacterCoefficient χ
            (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) ≤
          K * u ^ 2 / Real.log y ^ (4 * B) := by
  exact dyadic_vonMangoldt_energy_wide (B + 1) (4 * B) (4 * B + 1)
    (by positivity) (by positivity) (by positivity)

/-- LEAF: EASY. Liu and Zhan 1997 page 389 below Lemma 5.1.
The source and lab coefficients agree for primitive characters. The
primitive principal character has modulus one. -/
theorem leaf_primitive_coefficient {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    squareCharacterCoefficient χ
      (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) =
    fun m => (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) -
      (if χ = 1 then 1 else 0)) * χ m := by
  letI : NeZero q := ⟨by omega⟩
  funext m
  by_cases hp : χ = 1
  · have hq1 : q = 1 := by
      rw [DirichletCharacter.isPrimitive_def, hp, DirichletCharacter.conductor_one] at hχ
      exact hχ.symm
    subst q
    have hm : IsUnit (m : ZMod 1) :=
      (ZMod.isUnit_iff_coprime m 1).2 (Nat.coprime_one_right m)
    simp [squareCharacterCoefficient, hp, MulChar.one_apply hm]
  · simp [squareCharacterCoefficient, hp]

/-- P0088 page 5 hypothesis A2.2 and page 15. Split the dyadic width at the
wide-window threshold before applying the existing cutoff transfer.
CONDITIONAL ON Liu and Zhan 1997 Lemma 5.1 in the short range. -/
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
          C * u ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) * Real.log X ^ 2 := by
  apply block_square_vonMangoldt_primitive_energy_of_liu_zhan B ε hB hε hε'
  obtain ⟨KS, yS, hKS, hshort⟩ := leaf_liu_zhan_short_primitive_dyadic_mean B hB
  obtain ⟨KW, yW, hKW, hwide⟩ := leaf_wide_dyadic_mean B hB
  refine ⟨max KS KW, max (max yS yW) 2, hKS.trans_le (le_max_left _ _), ?_⟩
  intro y hy u hu huY q hq hqY χ hχ
  have hy2 : 2 ≤ y := (le_max_right _ _).trans hy
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  have hpow : 0 ≤ Real.log y ^ (4 * B) := Real.rpow_nonneg hlog.le _
  by_cases hw : y / Real.log y ^ (4 * B + 1) ≤ u
  · have hyW := (le_max_right yS yW).trans ((le_max_left (max yS yW) 2).trans hy)
    refine (hwide y hyW u hw huY q hq hqY χ).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      hpow
  · have hyS := (le_max_left yS yW).trans ((le_max_left (max yS yW) 2).trans hy)
    rw [leaf_primitive_coefficient hq χ hχ]
    refine (hshort y hyS hy2 u hu huY (lt_of_not_ge hw) q hq hqY χ hχ).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      hpow

end LeanLab.KumchevLiu2007.BlockSplit628.Recut880
