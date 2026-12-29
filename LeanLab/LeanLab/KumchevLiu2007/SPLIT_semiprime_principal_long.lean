/-
P0088 page 15, the principal leaf `S7Cases.leaf_semiprime_discrete_principal` split by the
window length. The discrete density is at most 2 (log X ^ B) ^ 2 on the square window, since
it has at most 2 Y ^ (1/4) terms each at most 1 / z0, so the coefficient has norm at most
3 (log X ^ B) ^ 2 and short windows, u at most W (log X ^ B) ^ (-4), follow from the trivial
count. The long windows remain CITED. burst-20261210 S7.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_semiprime_nonprincipal_long

namespace LeanLab.KumchevLiu2007.BlockSplit628.S7PrincipalLong

open LeanLab.KumchevLiu2007.BlockSplit628
open Task556a

/-- LEAF: P0088 page 15, CITED there to the methods of Huxley and to Mikawa and Peneva 2007
Lemma 2, the principal case for long windows only: u from W (log X ^ B) ^ (-4) to 3 W.
Class HARD. -/
theorem leaf_semiprime_principal_long (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-4 : ℤ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (fun m => blockSquareSemiprimeWeight X B ε m -
            ((∑ p ∈ (Finset.range (m + 1)).filter
                (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
                1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ)) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C, X1, hC, hmain⟩ :=
    S7Semiprime.leaf_semiprime_fixed_energy_discrete B ε hB hε hε'
  have hgrowth : ∀ᶠ X : ℝ in Filter.atTop,
      (Real.log X ^ B) ^ 4 ≤ windowY X ε ^ (1 / 40 : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (4 * B)
      (by norm_num : (0 : ℝ) < 7 / 480)).bound
      (by norm_num : (0 : ℝ) < 1)
    obtain ⟨Xlog, hXlog⟩ := Filter.eventually_atTop.mp h
    have hXmax : ∀ᶠ X : ℝ in Filter.atTop, max Xlog 1 ≤ X :=
      Filter.eventually_atTop.2 ⟨max Xlog 1, fun X hX => hX⟩
    filter_upwards [hXmax] with X hXmax
    have hX1 : (1 : ℝ) ≤ X := (le_max_right _ _).trans hXmax
    have hb := hXlog X ((le_max_left _ _).trans hXmax)
    have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX1
    have hX0 : 0 ≤ X := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0 _), one_mul] at hb
    have hpow : (Real.log X ^ B) ^ 4 = Real.log X ^ (4 * B) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
      ring_nf
    rw [hpow]
    refine hb.trans ?_
    unfold windowY
    rw [← Real.rpow_mul hX0]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
  obtain ⟨Xlog, hXlog⟩ := Filter.eventually_atTop.mp hgrowth
  refine ⟨C, max (max (max X1 Xlog) 3) 1, hC, ?_⟩
  intro X hX W hW1 hW2 u hu1 hu2
  have hle : max (max (max X1 Xlog) 3) 1 ≤ X := hX
  have houter : max (max X1 Xlog) 3 ≤ X := (le_max_left _ _).trans hle
  have hmid : max X1 Xlog ≤ X := (le_max_left _ _).trans houter
  have hX1 : X1 ≤ X := (le_max_left _ _).trans hmid
  have hXlog' : Xlog ≤ X := (le_max_right _ _).trans hmid
  have hX3 : (3 : ℝ) ≤ X := (le_max_right _ _).trans houter
  have hXpos : 0 < X := by linarith
  have hlog1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    linarith [Real.exp_one_lt_d9]
  have hL1 : 1 ≤ Real.log X ^ B := Real.one_le_rpow hlog1 hB.le
  have hL0 : 0 < Real.log X ^ B := by linarith
  have hY0 : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
  have hL4le : (Real.log X ^ B) ^ 4 ≤ windowY X ε ^ (1 / 40 : ℝ) :=
    hXlog X hXlog'
  have hYsplit : windowY X ε ^ (5 / 8 : ℝ) =
      windowY X ε ^ (3 / 5 : ℝ) * windowY X ε ^ (1 / 40 : ℝ) := by
    rw [← Real.rpow_add hY0]
    norm_num
  have hY35_div : windowY X ε ^ (3 / 5 : ℝ) ≤
      windowY X ε ^ (5 / 8 : ℝ) / windowY X ε ^ (1 / 40 : ℝ) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hY0 _)]
    exact hYsplit.ge
  have hW0 : 0 ≤ W := (Real.rpow_nonneg hY0.le _).trans hW1
  have hfrac : windowY X ε ^ (5 / 8 : ℝ) / windowY X ε ^ (1 / 40 : ℝ) ≤
      W / (Real.log X ^ B) ^ 4 := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hY0 _) (pow_pos hL0 4)]
    exact mul_le_mul hW1 hL4le (pow_nonneg hL0.le 4) hW0
  have hLz : (Real.log X ^ B) ^ (-4 : ℤ) = 1 / (Real.log X ^ B) ^ 4 := by
    rw [zpow_neg, one_div]
    norm_cast
  have hu3 : windowY X ε ^ (3 / 5 : ℝ) ≤ u := by
    calc
      windowY X ε ^ (3 / 5 : ℝ) ≤ windowY X ε ^ (5 / 8 : ℝ) / windowY X ε ^ (1 / 40 : ℝ) := hY35_div
      _ ≤ W / (Real.log X ^ B) ^ 4 := hfrac
      _ = W * (Real.log X ^ B) ^ (-4 : ℤ) := by rw [hLz]; ring
      _ ≤ u := hu1
  have h := hmain X hX1 W hW1 hW2 1 (by norm_num)
    (by simpa using hL1)
    (1 : DirichletCharacter ℂ 1)
    DirichletCharacter.isPrimitive_one_level_one
    u hu3 hu2
  convert h using 2
  funext m
  simp only [squareCharacterCoefficient]
  have hm : (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton _)
  simp [hm]

/-- P0088 page 15. On the square window, once sqrt m is at least 3, the discrete density is
at most the number of integers up to sqrt m, plus one, over z. -/
theorem density_le (z : ℝ) (hz : 0 < z) (m : ℕ) (hm : 9 ≤ m) :
    (∑ p ∈ (Finset.range (m + 1)).filter
        (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ p * p ≤ m),
        1 / ((p : ℝ) * Real.log ((m : ℝ) / p))) ≤ (Real.sqrt m + 1) / z := by
  set S := (Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ p * p ≤ m)
  have hterm : ∀ p ∈ S, 1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) ≤ 1 / z := by
    intro p hp
    obtain ⟨hpp, hzp, hsq⟩ := (Finset.mem_filter.mp hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hsqR : (p : ℝ) * p ≤ m := by exact_mod_cast hsq
    have hratio : (3 : ℝ) ≤ (m : ℝ) / p := by
      rw [le_div_iff₀ hp0]
      have h9 : (9 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    have hlog : 1 ≤ Real.log ((m : ℝ) / p) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    apply one_div_le_one_div_of_le hz
    nlinarith
  have hcard : (S.card : ℝ) ≤ Real.sqrt m + 1 := by
    have hsub : S ⊆ Finset.range (Nat.sqrt m + 1) := by
      intro p hp
      have h := (Finset.mem_filter.mp hp).2.2.2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr h))
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_range] at h1
    have h2 : (Nat.sqrt m : ℝ) ≤ Real.sqrt m := Real.nat_sqrt_le_real_sqrt
    have h3 : (S.card : ℝ) ≤ (Nat.sqrt m + 1 : ℕ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  calc _ ≤ S.card • (1 / z) := Finset.sum_le_card_nsmul _ _ _ hterm
    _ = S.card * (1 / z) := nsmul_eq_mul _ _
    _ ≤ (Real.sqrt m + 1) * (1 / z) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (Real.sqrt m + 1) / z := by ring


/-- P0088 page 15, the exact statement of `S7Cases.leaf_semiprime_discrete_principal`, from
`leaf_semiprime_principal_long` for long windows and, for short ones, from `density_le` and the
trivial bound `S7Semiprime.additiveSquareEnergy_le_of_norm_le` with eta = 3 (log X ^ B) ^ 2.
CONDITIONAL ON `leaf_semiprime_principal_long`. -/
theorem semiprime_discrete_principal_of_long (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (fun m => blockSquareSemiprimeWeight X B ε m -
            ((∑ p ∈ (Finset.range (m + 1)).filter
                (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
                1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ)) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C1, X1, hC1, h1⟩ := leaf_semiprime_principal_long B ε hB hε hε'
  obtain ⟨X2, hX21, h2⟩ := S7Long.log_sq_le_windowY_eighth (2 * B) ε (by positivity) hε
  refine ⟨C1 + 243 / 4, max (max X1 X2) 104976, by positivity, ?_⟩
  intro X hX W hW1 hW2 u hu1 hu2
  have hx1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hx2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXb : 104976 ≤ X := (le_max_right _ _).trans hX
  set Y := windowY X ε with hYdef
  set L := Real.log X ^ B with hLdef
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have hlog1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlog0 : 0 ≤ Real.log X := by linarith
  have hL1 : 1 ≤ L := Real.one_le_rpow hlog1 hB.le
  have hL0 : 0 < L := by linarith
  have hsX : 324 ≤ Real.sqrt X := by
    rw [Real.le_sqrt (by norm_num) hX0]
    linarith
  have hYX : Real.sqrt X ≤ Y := by
    rw [hYdef, Real.sqrt_eq_rpow]
    unfold windowY
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hY0 : 0 < Y := by linarith
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
  have hu0 : 0 ≤ u := (Real.rpow_nonneg hY0.le _).trans hu1
  have hL4eq : (Real.log X ^ (2 * B)) ^ 2 = L ^ 4 := by
    rw [hLdef, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hlog0,
      ← Real.rpow_mul hlog0]
    norm_num
    ring_nf
  have h8 : L ^ 4 ≤ Y ^ (1 / 8 : ℝ) := by rw [← hL4eq]; exact h2 X hx2
  have hsqrt : Real.sqrt Y * L ^ 4 ≤ W := by
    have hs : Real.sqrt Y * Y ^ (1 / 8 : ℝ) = Y ^ (5 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
      norm_num
    calc Real.sqrt Y * L ^ 4 ≤ Real.sqrt Y * Y ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left h8 hsY.le
      _ = Y ^ (5 / 8 : ℝ) := hs
      _ ≤ W := hW1
  have hL4 : L ^ (-4 : ℤ) = 1 / L ^ 4 := by rw [zpow_neg, one_div]; norm_cast
  have hP0 : 0 ≤ W ^ 2 * L ^ (-4 : ℤ) := mul_nonneg (sq_nonneg _) (zpow_nonneg hL0.le _)
  by_cases hlong : W * L ^ (-4 : ℤ) ≤ u
  · have := h1 X hx1 W hW1 hW2 u hlong hu2
    nlinarith
  · push Not at hlong
    -- the quarter power of Y and the cutoff
    set Q := Y ^ (1 / 4 : ℝ) with hQdef
    have hQ0 : 0 < Q := Real.rpow_pos_of_pos hY0 _
    have hz : Task506b.z0 X B ε = Q * L ^ (-2 : ℤ) := rfl
    have hL2 : L ^ (-2 : ℤ) = 1 / L ^ 2 := by rw [zpow_neg, one_div]; norm_cast
    have hz0 : 0 < Task506b.z0 X B ε := by rw [hz]; positivity
    have hQsq : Real.sqrt (Real.sqrt Y) = Q := by
      rw [hQdef, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hY0.le]
      norm_num
    have hQ1 : 1 ≤ Q := Real.one_le_rpow (by linarith) (by norm_num)
    have hc : ∀ m ∈ squareWindow Y, ‖blockSquareSemiprimeWeight X B ε m -
        ((∑ p ∈ (Finset.range (m + 1)).filter
            (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
            1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ)‖ ≤ 3 * L ^ 2 := by
      intro m hm
      have hmw := (Finset.mem_filter.mp hm).2
      have hsqY : 18 ≤ Real.sqrt Y := by
        have h18 : 18 ≤ Real.sqrt (Real.sqrt X) := by
          rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]
          linarith
        linarith [Real.sqrt_le_sqrt hYX]
      have hm9 : 9 ≤ m := by
        have : (9 : ℝ) ≤ m := by linarith [hmw.1]
        exact_mod_cast this
      have hD := density_le (Task506b.z0 X B ε) hz0 m hm9
      have hD0 : 0 ≤ ∑ p ∈ (Finset.range (m + 1)).filter
            (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
            1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) := by
        apply Finset.sum_nonneg
        intro p hp
        have hpp := (Finset.mem_filter.mp hp).2
        have hsq := hpp.2.2
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.1.pos
        have hratio : (1 : ℝ) ≤ (m : ℝ) / p := by
          rw [le_div_iff₀ hp0]
          have : ((p * p : ℕ) : ℝ) ≤ m := by exact_mod_cast hsq
          push_cast at this
          nlinarith
        have := Real.log_nonneg hratio
        positivity
      have hsm : Real.sqrt m ≤ Q := by
        rw [← hQsq]
        exact Real.sqrt_le_sqrt hmw.2.le
      have hDle : (Real.sqrt m + 1) / Task506b.z0 X B ε ≤ 2 * L ^ 2 := by
        rw [div_le_iff₀ hz0, hz, hL2]
        have hL2pos : 0 < L ^ 2 := by positivity
        have he : 2 * L ^ 2 * (Q * (1 / L ^ 2)) = 2 * Q := by
          field_simp
        rw [he]
        linarith
      have hw : ‖blockSquareSemiprimeWeight X B ε m‖ ≤ 1 := by
        unfold blockSquareSemiprimeWeight
        split_ifs <;> simp
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hD0]
      have hL21 : 1 ≤ L ^ 2 := by nlinarith
      linarith
    have hE := S7Semiprime.additiveSquareEnergy_le_of_norm_le hY0 hu0 (by positivity) _ hc
    have huW : u * L ^ 4 ≤ W := by
      rw [hL4, mul_one_div, lt_div_iff₀ (by positivity)] at hlong
      linarith
    have hfac : 2 * u / Real.sqrt Y + 1 ≤ 3 * W / (Real.sqrt Y * L ^ 4) := by
      rw [div_add_one hsY.ne', div_le_div_iff₀ hsY (by positivity)]
      have hk := mul_le_mul_of_nonneg_left
        (add_le_add (show 2 * (u * L ^ 4) ≤ 2 * W by linarith) hsqrt) hsY.le
      have he : (2 * u + Real.sqrt Y) * (Real.sqrt Y * L ^ 4) =
          Real.sqrt Y * (2 * (u * L ^ 4) + Real.sqrt Y * L ^ 4) := by ring
      rw [he]
      linarith
    have hfac0 : 0 ≤ 2 * u / Real.sqrt Y + 1 := by positivity
    have hsq : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY0.le
    have hbound : (Y - Y / 4) * (3 * L ^ 2 * (2 * u / Real.sqrt Y + 1)) ^ 2 ≤
        243 / 4 * W ^ 2 * L ^ (-4 : ℤ) := by
      calc (Y - Y / 4) * (3 * L ^ 2 * (2 * u / Real.sqrt Y + 1)) ^ 2
          ≤ (Y - Y / 4) * (3 * L ^ 2 * (3 * W / (Real.sqrt Y * L ^ 4))) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left hfac (by positivity)) 2) (by linarith)
        _ = 243 / 4 * W ^ 2 * L ^ (-4 : ℤ) := by
            rw [hL4]
            set s := Real.sqrt Y with hs
            have hY' : Y = s ^ 2 := hsq.symm
            rw [hY']
            field_simp
            ring
    have hfin := hE.trans hbound
    have hk : 0 ≤ C1 * (W ^ 2 * L ^ (-4 : ℤ)) := mul_nonneg hC1.le hP0
    calc _ ≤ 243 / 4 * W ^ 2 * L ^ (-4 : ℤ) := hfin
      _ ≤ (C1 + 243 / 4) * W ^ 2 * L ^ (-4 : ℤ) := by
          have he : (C1 + 243 / 4) * W ^ 2 * L ^ (-4 : ℤ) =
              C1 * (W ^ 2 * L ^ (-4 : ℤ)) + 243 / 4 * W ^ 2 * L ^ (-4 : ℤ) := by ring
          rw [he]
          linarith

/-- The twin check against the S7 principal leaf. -/
example : type_of% @semiprime_discrete_principal_of_long =
    type_of% @S7Cases.leaf_semiprime_discrete_principal := rfl

end LeanLab.KumchevLiu2007.BlockSplit628.S7PrincipalLong

#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S7PrincipalLong.density_le
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S7PrincipalLong.semiprime_discrete_principal_of_long
