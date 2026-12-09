import LeanLab.KumchevLiu2007.SPLIT_block_square_window_cap_tail

/-!
Kumchev and Liu 2007, P0088 page 15, with Liu and Zhan 1997 Lemma 5.1 on pages
388 and 389. The fixed window von Mangoldt energy over t from Y/4 to Y splits
into the two dyadic ranges of Lemma 5.1, with the untruncated window sum of
that lemma, and the cap m below sqrt Y of the square window near t = Y.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Task556a MeasureTheory

/-- LEAF: Liu and Zhan 1997 Lemma 5.1, pages 388 and 389, at y = Y/4 and y = Y/2. Class HARD.
CITED. One primitive chi mod q at most L ^ C is one term of the sum over chi.
The window sum runs over every m with t < m^2 at most t + u, as in the lemma;
m below sqrt (4 Y) holds all of them. Q = u is above y ^ (7/12 + 1/60), below y.
Lambda(m, chi) chi(m) is the coefficient below for primitive chi. Saving
A = 4B - 2 in log X. Proof omitted there, after Saffari and Vaughan Lemma 6. -/
theorem leaf_liu_zhan_dyadic_energy (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
      ∀ y : ℝ, (y = windowY X ε / 4 ∨ y = windowY X ε / 2) →
        (∫ t in y..2 * y, ‖∑ m ∈ (Finset.range (⌊Real.sqrt (4 * windowY X ε)⌋₊ + 1)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
            squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m‖ ^ 2) ≤
          C * u ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) * Real.log X ^ 2 := by
  sorry

/-- LEAF: the cap m below sqrt Y of the square window, P0088 page 2 display 5. Class MEDIUM.
On t from Y/2 to Y the square window sum and the full window sum differ only
for t within u of Y, by at most u / sqrt Y plus one terms of size at most
log X plus one, so the difference has energy about u^3 log^2 X / Y, at most
u^2 log^2 X times log X ^ B to the minus 4 since u is at most 3 Y times that power. -/
theorem leaf_square_window_cap_energy (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        (∫ t in windowY X ε / 2..windowY X ε, ‖∑ m ∈ (squareWindow (windowY X ε)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
            squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m‖ ^ 2) ≤
          2 * (∫ t in windowY X ε / 2..windowY X ε,
            ‖∑ m ∈ (Finset.range (⌊Real.sqrt (4 * windowY X ε)⌋₊ + 1)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
                squareCharacterCoefficient χ
                  (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m‖ ^ 2) +
            C * u ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) * Real.log X ^ 2 :=
  -- Split: full window minus the tail with m at least sqrt Y.
  square_window_cap_energy_of_tail B ε hB hε hε'

/-- P0088 page 2 display 5: for t from Y/4 and t + u below Y the square window
filter and the full window filter select the same m. -/
theorem squareWindow_filter_eq_full {Y t u : ℝ} (hY : 0 ≤ Y) (ht : Y / 4 ≤ t)
    (htu : t + u < Y) :
    (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) =
      (Finset.range (⌊Real.sqrt (4 * Y)⌋₊ + 1)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) := by
  ext m
  simp only [squareWindow, Finset.mem_filter, Finset.mem_range]
  have hm0 := Nat.cast_nonneg (α := ℝ) m
  have hs := Real.sqrt_nonneg Y
  have hss := Real.sq_sqrt hY
  constructor
  · rintro ⟨⟨_, _, hlt⟩, h1, h2⟩
    refine ⟨Nat.lt_succ_of_le (Nat.le_floor ?_), h1, h2⟩
    have : Real.sqrt Y ≤ Real.sqrt (4 * Y) := Real.sqrt_le_sqrt (by linarith)
    linarith
  · rintro ⟨_, h1, h2⟩
    have hlt : (m : ℝ) < Real.sqrt Y := by
      by_contra h
      push_neg at h
      nlinarith [mul_le_mul h h hs hm0]
    refine ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hlt.le), ?_, hlt⟩, h1, h2⟩
    by_contra h
    push_neg at h
    nlinarith [mul_lt_mul'' h h hm0 hm0]

/-- Liu and Zhan Lemma 5.1 on two dyadic ranges, the window cap and P0088
page 2 display 5 give the fixed window von Mangoldt energy, exact twin of
leaf_block_square_vonMangoldt_primitive_energy. CONDITIONAL ON
leaf_liu_zhan_dyadic_energy and leaf_square_window_cap_energy. -/
theorem block_square_vonMangoldt_energy_of_dyadic (B ε : ℝ)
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
  obtain ⟨C1, X1, hC1, h1⟩ := leaf_liu_zhan_dyadic_energy B ε hB hε hε'
  obtain ⟨C2, X2, hC2, h2⟩ := leaf_square_window_cap_energy B ε hB hε hε'
  obtain ⟨X3, h3⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually
      (Filter.eventually_ge_atTop (2 : ℝ)))
  refine ⟨3 * C1 + C2, max (max X1 X2) (max X3 1), by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hx1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hx2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hx3 : X3 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hx4 : 1 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  set Y := windowY X ε with hYdef
  have hY0 : 0 ≤ Y := Real.rpow_nonneg (by linarith) _
  have hYp : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hL2 : (2 : ℝ) ≤ Real.log X ^ B := h3 X hx3
  set P := (Real.log X ^ B) ^ (-4 : ℤ) with hPdef
  have hP16 : P ≤ 1 / 16 := by
    rw [hPdef, zpow_neg, zpow_ofNat, one_div]
    apply inv_anti₀ (by norm_num)
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (Real.log X ^ B) ^ 4 := pow_le_pow_left₀ (by norm_num) hL2 4
  have hP0 : 0 ≤ P := zpow_nonneg (by linarith) _
  have hu0 : 0 ≤ u := (Real.rpow_nonneg hY0 _).trans hu1
  have hW0 : 0 ≤ W := by linarith
  have huY : u ≤ 3 * Y / 16 := by
    have : W ≤ Y / 16 := hW2.trans (by nlinarith)
    linarith
  set F : ℝ → ℝ := fun t => ‖∑ m ∈ (squareWindow Y).filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
      squareCharacterCoefficient χ
        (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m‖ ^ 2 with hF
  have hFi := additiveSquareEnergy_integrable Y u
    (squareCharacterCoefficient χ (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))
      (fun _ => 1))
  have hFi1 : IntervalIntegrable F volume (Y / 4) (Y / 2) :=
    hFi.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (by
      rw [Set.uIcc_of_le (by linarith)]; constructor <;> linarith))
  have hFi2 : IntervalIntegrable F volume (Y / 2) Y :=
    hFi.mono_set (Set.uIcc_subset_uIcc (by
      rw [Set.uIcc_of_le (by linarith)]; constructor <;> linarith) Set.right_mem_uIcc)
  have hsplit : additiveSquareEnergy Y u
      (squareCharacterCoefficient χ (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))
        (fun _ => 1)) = (∫ t in Y / 4..Y / 2, F t) + ∫ t in Y / 2..Y, F t :=
    (intervalIntegral.integral_add_adjacent_intervals hFi1 hFi2).symm
  have hlow : (∫ t in Y / 4..Y / 2, F t) =
      ∫ t in Y / 4..2 * (Y / 4), ‖∑ m ∈ (Finset.range (⌊Real.sqrt (4 * Y)⌋₊ + 1)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
          squareCharacterCoefficient χ
            (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m‖ ^ 2 := by
    rw [show 2 * (Y / 4) = Y / 2 by ring]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp only [hF]
    rw [squareWindow_filter_eq_full hY0 ht.1 (by linarith [ht.2, hYp, huY])]
  have e1 := h1 X hx1 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2 (Y / 4) (Or.inl rfl)
  have e2 := h1 X hx1 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2 (Y / 2) (Or.inr rfl)
  rw [show 2 * (Y / 2) = Y by ring] at e2
  have e3 := h2 X hx2 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hK : 0 ≤ u ^ 2 * P * Real.log X ^ 2 := by positivity
  rw [hsplit, hlow]
  calc _ ≤ C1 * u ^ 2 * P * Real.log X ^ 2 +
        (2 * (C1 * u ^ 2 * P * Real.log X ^ 2) + C2 * u ^ 2 * P * Real.log X ^ 2) :=
        add_le_add e1 (e3.trans (by linarith))
    _ = (3 * C1 + C2) * u ^ 2 * P * Real.log X ^ 2 := by ring

end LeanLab.KumchevLiu2007.BlockSplit628
