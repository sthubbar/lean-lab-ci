/-
Kumchev and Liu 2007, P0088, arXiv 0801.0130. Job P13.
The split of Task768e.leaf_termB_low_theta, page 6 display 20 on the low
theta2 slice. The target follows from two named open leaves, the primitive
prime and the primitive semiprime window mean squares of hypothesis A2.2 for
epsilon above seven eighteenths. For epsilon at most seven eighteenths the
existing leaves of BlockSplit628 are used. Everything else in this file is
proved here: the coefficient bound, the relative window energy for every
character, the mean square of the square discrepancy on the major arcs and
the bound for the second term of display 28.

No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_block_low_theta_arcs_leaves
import LeanLab.KumchevLiu2007.SPLIT_block_square_relative_assembly

namespace LeanLab.KumchevLiu2007.P13

open Real Complex MeasureTheory Filter Asymptotics LeanLab.KumchevLiu2007 Task556a Task556d
  BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-! ### The two open leaves, epsilon above seven eighteenths -/

/-- LEAF. Class HARD. P0088 page 5 hypothesis A2.2 and page 15. CITED.
The statement of BlockSplit628.leaf_block_square_prime_primitive_energy for
epsilon above seven eighteenths and at most five sixths. The corrected prime
defect has the fixed window mean square bound for one primitive character.
Liu and Zhan Lemma 5.1 on pages 388 and 389 is the cited estimate before
removal of the von Mangoldt weight. OPEN. -/
theorem leaf_prime_primitive_energy_upper (B ε : ℝ)
    (hB : 0 < B) (hεlo : 7 / 18 < ε) (hεhi : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε)
            (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- LEAF. Class HARD. P0088 page 5 hypothesis A2.2 and page 15. CITED.
The statement of BlockSplit628.leaf_block_square_semiprime_primitive_energy
for epsilon above seven eighteenths and at most five sixths. The semiprime
defect has the relative window mean square bound for one primitive
character, with the integral term of the page 15 model. OPEN. -/
theorem leaf_semiprime_primitive_energy_upper (B ε : ℝ)
    (hB : 0 < B) (hεlo : 7 / 18 < ε) (hεhi : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
            (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
                1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-! ### The two primitive estimates on the whole range of epsilon -/

/-- P0088 page 5 hypothesis A2.2. The primitive prime estimate for every
epsilon at most five sixths. CONDITIONAL ON the existing leaf below seven
eighteenths and on leaf_prime_primitive_energy_upper above it. -/
theorem prime_primitive_energy_wide (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε)
            (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  rcases le_or_gt ε (7 / 18) with h | h
  · exact leaf_block_square_prime_primitive_energy B ε hB hε h
  · exact leaf_prime_primitive_energy_upper B ε hB h hε'

/-- P0088 page 5 hypothesis A2.2. The primitive semiprime estimate for every
epsilon at most five sixths. CONDITIONAL ON the existing leaf below seven
eighteenths and on leaf_semiprime_primitive_energy_upper above it. -/
theorem semiprime_primitive_energy_wide (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
            (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
                1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  rcases le_or_gt ε (7 / 18) with h | h
  · exact leaf_block_square_semiprime_primitive_energy B ε hB hε h
  · exact leaf_semiprime_primitive_energy_upper B ε hB h hε'

/-! ### The coefficient bound with no upper limit on epsilon -/

/-- P0088 page 7, the display before 27. The cutoff z0 lies between e and the
square root of each member of the square window, for all large X and every
positive epsilon. The proof of BlockSquareCoefficient628 does not use its
upper limit on epsilon. -/
theorem f2_ranges_wide (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      ∀ m2 ∈ squareWindow (windowY X ε),
        Real.exp 1 ≤ windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
          windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤ Real.sqrt (m2 : ℝ) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (B * 2) (by norm_num : (0:ℝ) < 7 / 48)).bound
    (by norm_num : (0:ℝ) < 1 / 3)
  have h2 := (tendsto_rpow_atTop hB).eventually_ge_atTop 2
  have h3 := Real.tendsto_log_atTop.eventually (h2)
  obtain ⟨X1, hX1⟩ := eventually_atTop.1 (h1.and h3)
  refine ⟨max X1 3, fun X hX m2 hm2 => ?_⟩
  obtain ⟨hA, hP2⟩ := hX1 X (le_trans (le_max_left _ _) hX)
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  set Y := windowY X ε with hYdef
  set P := Real.log X ^ B with hPdef
  have hP : 0 < P := Real.rpow_pos_of_pos hlog _
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hP2' : (2 : ℝ) ≤ P := hP2
  have hz : Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) = Y ^ (1 / 4 : ℝ) / P ^ 2 := by
    rw [zpow_neg]; simp [div_eq_mul_inv]
  have hPsq : P ^ 2 = Real.log X ^ (B * 2) := by
    rw [hPdef, ← Real.rpow_natCast, ← Real.rpow_mul hlog.le]
    norm_num
  have hY4 : X ^ (7 / 48 : ℝ) ≤ Y ^ (1 / 4 : ℝ) := by
    rw [hYdef, windowY, ← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at hA
  have hY4nn : 0 ≤ Y ^ (1 / 4 : ℝ) := Real.rpow_nonneg hY.le _
  rw [hz]
  constructor
  · rw [le_div_iff₀ (by positivity), hPsq]
    have he : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
    have hl0 : 0 ≤ Real.log X ^ (B * 2) := Real.rpow_nonneg hlog.le _
    nlinarith
  · have hm : Real.sqrt Y / 2 ≤ (m2 : ℝ) := (Finset.mem_filter.1 hm2).2.1
    have hsq : Real.sqrt Y = (Y ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hY.le]; norm_num
    have hlhs : 0 ≤ Y ^ (1 / 4 : ℝ) / P ^ 2 := by positivity
    rw [Real.le_sqrt hlhs (by positivity : (0:ℝ) ≤ m2)]
    have hP4 : (4 : ℝ) ≤ P ^ 2 := by nlinarith
    rw [div_pow]
    have hden : 0 < (P ^ 2) ^ 2 := by positivity
    rw [div_le_iff₀ hden]
    have h16 : 16 ≤ (P ^ 2) ^ 2 := by nlinarith
    rw [hsq] at hm
    have hm0 : 0 ≤ (m2 : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h16 hm0]

/-- P0088 page 15. The corrected square defect coefficients have norm at
most three on the square window for all large X and every positive epsilon. -/
theorem square_defect_bound_wide (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ X0 : ℝ, ∀ X ≥ X0, ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      ∀ m ∈ squareWindow (windowY X ε),
        ‖roughWeight (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) m * χ m -
          (if χ = 1 then ((f2Weight (windowY X ε ^ (1 / 4 : ℝ) *
            (Real.log X ^ B) ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) else 0)‖ ≤ 3 := by
  obtain ⟨X0, hX0⟩ := f2_ranges_wide B ε hB hε
  refine ⟨X0, ?_⟩
  intro X hX q χ m hm
  obtain ⟨h1, h2⟩ := hX0 X hX m hm
  let z := windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)
  have hrough : ‖roughWeight z m * χ m‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (roughWeight_norm_le_one z m) (norm_nonneg _)).trans
      (by simpa using DirichletCharacter.norm_le_one χ m)
  have hf2 : ‖(if χ = 1 then (f2Weight z m : ℂ) else 0)‖ ≤ 2 := by
    split_ifs
    · simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_f2Weight_le_two z m h1 h2
    · simp
  exact (norm_sub_le _ _).trans (by linarith)

/-! ### The relative window energy of one character -/

/-- P0088 page 5 hypothesis A2.2 and page 15. The corrected square defect of
one character has bounded relative window mean square at every width W
between Y to the five eighths and Y times P to the minus fourth, for every
epsilon at most five sixths. Counting handles the windows up to Y to the
three fifths. CONDITIONAL ON the two primitive estimates. -/
theorem square_relative_energy_wide (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, ∀ δ : ℝ, 0 < δ → δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (squareCharacterCoefficient χ (roughWeight (Task506b.z0 X B ε))
            (fun m => (f2Weight (Task506b.z0 X B ε) (m : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C1, X1, hC1, hprime⟩ := prime_primitive_energy_wide B ε hB hε hε'
  obtain ⟨C2, X2, hC2, hsemiprime⟩ := semiprime_primitive_energy_wide B ε hB hε hε'
  obtain ⟨X3, hwidth⟩ := Filter.eventually_atTop.mp (blockSquareWidth_eventually B ε hB hε)
  obtain ⟨X4, hweights⟩ := Filter.eventually_atTop.mp
    ((blockSquareParts_eventually B ε hB hε).and (roughWeight_eventually_coprime B ε hε))
  obtain ⟨X5, hcoeff⟩ := square_defect_bound_wide B ε hB hε
  have hC : 0 < max 36 (2 * (8 * C1 + C2)) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨max 36 (2 * (8 * C1 + C2)), max X1 (max X2 (max X3 (max X4 X5))), hC, ?_⟩
  intro X hX W hWlo hWhi q hq hqP χ δ hδ hδmax
  simp only [max_le_iff] at hX
  obtain ⟨hX1, hX2, hX3, hX4, hX5⟩ := hX
  obtain ⟨hX, hlog, -⟩ := hwidth X hX3
  obtain ⟨hparts, hcoprime⟩ := hweights X hX4
  let Y := windowY X ε
  let P := Real.log X ^ B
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

/-! ### Displays 18 to 20 on the low slice -/

/-- P0088 pages 5 and 6, hypothesis A2.2 and displays 18 to 20, on the low
theta2 slice for every epsilon at most five sixths. Gallagher smoothing and
character orthogonality turn the relative window energy into the mean square
of the square discrepancy on the major arcs. CONDITIONAL ON the two primitive
estimates. -/
theorem square_major_mean_square_low_theta (B ε η : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H (Real.log X ^ B),
        ‖roughSum (windowY X ε) (Real.log X ^ B) α -
          S2star (windowY X ε) H (Real.log X ^ B) α‖ ^ 2) ≤
        C * (Real.log X ^ B) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨D, X1, hD, hrel⟩ := square_relative_energy_wide B ε hB hε hε'
  obtain ⟨X0, hcoeff⟩ := square_defect_bound_wide B ε hB hε
  refine ⟨2 * (π ^ 2 * (81 + 1728 * D)), by positivity, ?_⟩
  filter_upwards [Task800.low_theta_major_widths B ε η hB.le hε hη,
    Task800.low_theta_square_widths B ε η hB hε hη,
    roughWeight_eventually_coprime B ε hε, eventually_ge_atTop X0, eventually_ge_atTop X1]
    with X hwidth hRbounds hcop hX0 hX1
  intro H hlo hhi
  let Y := windowY X ε
  let P := Real.log X ^ B
  let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  have hX : 3 ≤ X := hwidth.1
  have hXpos : 0 < X := by linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hY1 : 1 ≤ Y := Real.one_le_rpow (by linarith) (by positivity)
  have hP : 1 ≤ P := Real.one_le_rpow
    ((Real.le_log_iff_exp_le hXpos).2 (Real.exp_one_lt_three.le.trans hX)) hB.le
  have hH := (hwidth.2 H hlo hhi).2.2.2.1
  refine Task800.square_major_energy_of_character_energy hP hH (by positivity)
    (fun q hq hqP => hcop q (by omega) hqP) fun q hq hqP χ => ?_
  let R := (q : ℝ) * (H / P)
  let c := squareCharacterCoefficient χ (roughWeight z) (fun m => (f2Weight z (m : ℝ) : ℂ))
  obtain ⟨hRlo, hRhi⟩ := hRbounds.2.2 H hlo hhi q hq hqP
  have hR : Real.sqrt Y ≤ R := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 / 2 : ℝ) ≤ 5 / 8)).trans hRlo
  have hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ 3 := hcoeff X hX0 χ
  exact Task800.square_fourier_energy_of_relative c hY hP hR hRhi hD.le hc
    fun δ hδ hδR => hrel X hX1 R hRlo hRhi q hq hqP χ δ hδ hδR

/-- P0088 page 6 display 20, the second term of display 28, on the low
theta2 slice. This is the statement of Task768e.leaf_termB_low_theta.
Cauchy and Parseval reduce it to the mean square of the square discrepancy.
CONDITIONAL ON the two primitive estimates, with no sorry of its own. -/
theorem termB_low_theta_of_leaves :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ, ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B hB ε hε hε56 η hη
  obtain ⟨D, hD, hE⟩ := square_major_mean_square_low_theta B ε η hB hε hε56 hη
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp hE
  refine ⟨Real.sqrt (2 * D), max a 3, Real.sqrt_pos.2 (by positivity), ?_⟩
  intro X H hX hlo _hmid hhi n
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hXa : a ≤ X := (le_max_left _ _).trans hX
  have hX1 : 1 ≤ X := by linarith
  have hY1 : 1 ≤ windowY X ε := Real.one_le_rpow hX1 (by positivity)
  have hYX : windowY X ε ≤ X := by
    change X ^ (7 / 12 + ε / 2 : ℝ) ≤ X
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : 7 / 12 + ε / 2 ≤ 1)
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  exact Task800.major_termB_of_square_mean_square hYX hY1 hP hD.le n (ha X hXa H hlo hhi)

#print axioms f2_ranges_wide
#print axioms square_defect_bound_wide
#print axioms square_relative_energy_wide
#print axioms square_major_mean_square_low_theta
#print axioms termB_low_theta_of_leaves

end LeanLab.KumchevLiu2007.P13
