/-
Kumchev and Liu, published hypothesis A2.2 for the semiprime weight.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_leaf_block_square_semiprime_primitive_energy
import LeanLab.KumchevLiu2007.Eq33RouteC

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter Task556a

/-- The cutoff from P0088 display 34 eventually exceeds the entire
logarithmic range of character moduli. -/
theorem semiprime_cutoff_above_moduli (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, Real.log X ^ B < Task506b.z0 X B ε := by
  filter_upwards [Eq33RouteC.log_rpow_le_eventually (3 * B) (7 / 48) (1 / 2)
      (by norm_num) (by norm_num), eventually_gt_atTop (1 : ℝ)] with X hsmall hX
  have hX0 : 0 < X := zero_lt_one.trans hX
  have hL : 0 < Real.log X := Real.log_pos hX
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL _
  unfold Task506b.z0 Task506b.Y
  rw [← Real.rpow_mul hX0.le, zpow_neg, zpow_ofNat, ← div_eq_mul_inv,
    lt_div_iff₀ (pow_pos hP 2)]
  calc
    _ = Real.log X ^ (3 * B) := by
      rw [pow_two, ← Real.rpow_add hL, ← Real.rpow_add hL]
      congr 1
      ring
    _ ≤ 1 / 2 * X ^ (7 / 48 : ℝ) := hsmall
    _ < X ^ (7 / 48 : ℝ) := by
      linarith [Real.rpow_pos_of_pos hX0 (7 / 48 : ℝ)]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX.le (by linarith)

/-- Journal page 339 hypothesis A2.2 and page 352. On the semiprime
coefficient the inducing primitive character has the same values as the
original character when the modulus lies below the prime-factor cutoff. -/
theorem semiprime_coefficient_eq_primitive {q : ℕ} (hq : 1 ≤ q) (X B ε : ℝ)
    (hcut : (q : ℝ) < Task506b.z0 X B ε) (χ : DirichletCharacter ℂ q)
    (model : ℕ → ℂ) (m : ℕ) :
    squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε) model m =
      squareCharacterCoefficient χ.primitiveCharacter (blockSquareSemiprimeWeight X B ε)
        model m := by
  classical
  have hq0 : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hprincipal : χ.primitiveCharacter = 1 ↔ χ = 1 := by
    constructor
    · intro h
      have hchange := χ.changeLevel_primitiveCharacter
      rw [h, map_one] at hchange
      exact hchange.symm
    · rintro rfl
      exact DirichletCharacter.primitiveCharacter_one
  have hvalue : blockSquareSemiprimeWeight X B ε m * χ m =
      blockSquareSemiprimeWeight X B ε m * χ.primitiveCharacter m := by
    unfold blockSquareSemiprimeWeight
    split_ifs with hm
    · obtain ⟨_, _, _, p, hp, r, hr, hpr, rfl⟩ := Finset.mem_filter.mp hm
      obtain ⟨hpp, hpz, _⟩ := (Finset.mem_filter.mp hp).2
      have hpq : q < p := by exact_mod_cast hcut.trans_le hpz
      have hpc : p.Coprime q := hpp.coprime_iff_not_dvd.mpr
        (fun hd => not_le_of_gt hpq (Nat.le_of_dvd hq hd))
      have hrc : r.Coprime q := hr.coprime_iff_not_dvd.mpr
        (fun hd => not_le_of_gt (hpq.trans_le hpr) (Nat.le_of_dvd hq hd))
      have hval := χ.primitiveCharacter_apply_of_isCoprime (hpc.mul_left hrc).isCoprime
      simpa only [one_mul, Int.cast_natCast] using hval.symm
    · simp
  by_cases hχ : χ = 1
  · simp only [squareCharacterCoefficient, ite_eq_left hχ, ite_eq_left (hprincipal.mpr hχ), hvalue]
  · have hp : χ.primitiveCharacter ≠ 1 := fun h => hχ (hprincipal.mp h)
    simp only [squareCharacterCoefficient, ite_eq_right hχ, ite_eq_right hp, hvalue]

/-- Journal pages 339 and 352. The primitive semiprime energy estimate
implies the same estimate for every character at the same cutoff.
CONDITIONAL ON the full primitive estimate. -/
theorem semiprime_energy_all_characters_of_primitive (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18)
    (hPrimitive : type_of% (leaf_block_square_semiprime_primitive_energy B ε hB hε hε')) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q,
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
            (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
                1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤ C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C, X0, hC, hWin⟩ := hPrimitive
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp (semiprime_cutoff_above_moduli B ε hε)
  refine ⟨C, max X0 X1, hC, ?_⟩
  intro X hX W hW hlo q hq hqP χ δ hδ hδlo hδhi
  have hq0 : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hc : 1 ≤ χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hcq : (χ.conductor : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd hq χ.conductor_dvd_level
  have hcut := hqP.trans_lt (hX1 X ((le_max_right _ _).trans hX))
  refine le_of_eq_of_le (relativeSquareEnergy_congr ?_)
    (hWin X ((le_max_left _ _).trans hX) W hW hlo χ.conductor hc (hcq.trans hqP)
      χ.primitiveCharacter χ.primitiveCharacter_isPrimitive δ hδ hδlo hδhi)
  exact fun m _ => semiprime_coefficient_eq_primitive hq X B ε hcut χ _ m

end LeanLab.KumchevLiu2007.BlockSplit628
