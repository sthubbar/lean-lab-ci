/-
P0088 page 15, the non principal leaf `S7Cases.leaf_semiprime_discrete_nonprincipal` split by
the window length. The coefficient has norm at most 1, so for u at most W (log X ^ B) ^ (-2)
the trivial count of squares in a window already gives the bound, since sqrt Y is below
W (log X ^ B) ^ (-2) for large X. The long windows, from W (log X ^ B) ^ (-2) to 3 W, are the
range of Liu and Zhan 1997 Lemma 5.1 and remain CITED. burst-20261210 S7.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_semiprime_discrete_cases

namespace LeanLab.KumchevLiu2007.BlockSplit628.S7Long

open LeanLab.KumchevLiu2007.BlockSplit628
open Task556a

/-- LEAF: P0088 page 15, CITED there to the methods of Huxley and to Mikawa and Peneva 2007
Lemma 2, the non principal case for long windows only: u from W (log X ^ B) ^ (-2) to 3 W.
Class HARD. -/
theorem leaf_semiprime_nonprincipal_long (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-2 : ℤ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (fun m => blockSquareSemiprimeWeight X B ε m * χ m) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- For large X, (log X ^ B) ^ 2 is at most windowY X ε ^ (1/8). -/
theorem log_sq_le_windowY_eighth (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ X0 : ℝ, 1 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      (Real.log X ^ B) ^ 2 ≤ windowY X ε ^ (1 / 8 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 * B) (by norm_num : (0 : ℝ) < 7 / 96)).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp h
  refine ⟨max X1 1, le_max_right _ _, fun X hX => ?_⟩
  have hX0 : 1 ≤ X := (le_max_right _ _).trans hX
  have hb := hX1 X ((le_max_left _ _).trans hX)
  have hL : 0 ≤ Real.log X := Real.log_nonneg hX0
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hb
  have h1 : (Real.log X ^ B) ^ 2 = Real.log X ^ (2 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
    ring_nf
  have h2 : X ^ (7 / 96 : ℝ) ≤ windowY X ε ^ (1 / 8 : ℝ) := by
    unfold windowY
    rw [← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hX0 (by nlinarith)
  rw [h1]
  exact hb.trans h2

/-- P0088 page 15, the exact statement of `S7Cases.leaf_semiprime_discrete_nonprincipal`, from
`leaf_semiprime_nonprincipal_long` for long windows and from the trivial bound
`S7Semiprime.additiveSquareEnergy_le_of_norm_le` with eta = 1 for short ones.
CONDITIONAL ON `leaf_semiprime_nonprincipal_long`. -/
theorem semiprime_discrete_nonprincipal_of_long (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (fun m => blockSquareSemiprimeWeight X B ε m * χ m) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C1, X1, hC1, h1⟩ := leaf_semiprime_nonprincipal_long B ε hB hε hε'
  obtain ⟨X2, hX21, h2⟩ := log_sq_le_windowY_eighth B ε hB hε
  refine ⟨C1 + 27 / 4, max (max X1 X2) 3, by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ hχ1 u hu1 hu2
  have hx1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hx2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  set Y := windowY X ε with hYdef
  set L := Real.log X ^ B with hLdef
  have hlog1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hL1 : 1 ≤ L := Real.one_le_rpow hlog1 hB.le
  have hL0 : 0 < L := by linarith
  have hY1 : 1 ≤ Y := Real.one_le_rpow (by linarith) (by positivity)
  have hY0 : 0 < Y := by linarith
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
  have hu0 : 0 ≤ u := (Real.rpow_nonneg hY0.le _).trans hu1
  have hP0 : 0 ≤ W ^ 2 * L ^ (-4 : ℤ) := mul_nonneg (sq_nonneg _) (zpow_nonneg hL0.le _)
  have hL2 : L ^ (-2 : ℤ) = 1 / L ^ 2 := by rw [zpow_neg, one_div]; norm_cast
  have hL4 : L ^ (-4 : ℤ) = 1 / L ^ 4 := by rw [zpow_neg, one_div]; norm_cast
  by_cases hlong : W * L ^ (-2 : ℤ) ≤ u
  · have := h1 X hx1 W hW1 hW2 q hq1 hq2 χ hχ hχ1 u hlong hu2
    nlinarith
  · push Not at hlong
    have hc : ∀ m ∈ squareWindow Y, ‖blockSquareSemiprimeWeight X B ε m * χ m‖ ≤ 1 := by
      intro m _
      rw [norm_mul]
      have hw : ‖blockSquareSemiprimeWeight X B ε m‖ ≤ 1 := by
        unfold blockSquareSemiprimeWeight
        split_ifs <;> simp
      have hχm : ‖χ m‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      calc _ ≤ 1 * 1 := mul_le_mul hw hχm (norm_nonneg _) zero_le_one
        _ = 1 := by ring
    have hE := S7Semiprime.additiveSquareEnergy_le_of_norm_le hY0 hu0 zero_le_one _ hc
    -- sqrt Y is at most W L^(-2)
    have hsqrt : Real.sqrt Y * L ^ 2 ≤ W := by
      have h8 := h2 X hx2
      have hs : Real.sqrt Y * Y ^ (1 / 8 : ℝ) = Y ^ (5 / 8 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
        norm_num
      calc Real.sqrt Y * L ^ 2 ≤ Real.sqrt Y * Y ^ (1 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_left h8 hsY.le
        _ = Y ^ (5 / 8 : ℝ) := hs
        _ ≤ W := hW1
    have hWL : 0 < L ^ 2 := by positivity
    have huW : u * L ^ 2 ≤ W := by
      rw [hL2] at hlong
      have := (lt_div_iff₀ hWL).mp (by rwa [mul_one_div] at hlong)
      linarith
    have hfac : 2 * u / Real.sqrt Y + 1 ≤ 3 * W / (Real.sqrt Y * L ^ 2) := by
      rw [div_add_one hsY.ne', div_le_div_iff₀ hsY (by positivity)]
      nlinarith
    have hfac0 : 0 ≤ 2 * u / Real.sqrt Y + 1 := by positivity
    have hsq : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY0.le
    have hbound : (Y - Y / 4) * (1 * (2 * u / Real.sqrt Y + 1)) ^ 2 ≤
        27 / 4 * W ^ 2 * L ^ (-4 : ℤ) := by
      rw [one_mul]
      calc (Y - Y / 4) * (2 * u / Real.sqrt Y + 1) ^ 2
          ≤ (Y - Y / 4) * (3 * W / (Real.sqrt Y * L ^ 2)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hfac0 hfac 2) (by linarith)
        _ = 27 / 4 * W ^ 2 * L ^ (-4 : ℤ) := by
            rw [hL4, div_pow, mul_pow, mul_pow, hsq]
            field_simp
            ring
    nlinarith
  
/-- The twin check against the S7 non principal leaf. -/
example : type_of% @semiprime_discrete_nonprincipal_of_long =
    type_of% @S7Cases.leaf_semiprime_discrete_nonprincipal := rfl

end LeanLab.KumchevLiu2007.BlockSplit628.S7Long

#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S7Long.log_sq_le_windowY_eighth
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S7Long.semiprime_discrete_nonprincipal_of_long
