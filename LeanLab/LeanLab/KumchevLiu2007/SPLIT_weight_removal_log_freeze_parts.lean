/-
P0088 page 15, the freezing of log m `leaf_weight_removal_log_freeze` of S5-KG1, split into the
coefficient size, the pointwise freezing error, the count of m in a window, and the final power
saving. burst-20261210 S6. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_prime_weight_removal_parts

namespace LeanLab.KumchevLiu2007.BlockSplit628.S6LogFreeze

open LeanLab.KumchevLiu2007.BlockSplit628
open LeanLab.KumchevLiu2007.BlockSplit628.S5WeightRemoval
open Real MeasureTheory Task556a
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 15, the von Mangoldt coefficient with its principal correction has size at
most one plus log m, since Lambda m is at most log m and chi has norm at most one. Class EASY. -/
theorem leaf_lf_coeff_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) :
    ‖squareCharacterCoefficient χ
        (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m‖ ≤
      1 + Real.log (m : ℝ) := by
  unfold squareCharacterCoefficient
  have h1 : ‖χ (m : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
  have h2 : (ArithmeticFunction.vonMangoldt m : ℝ) ≤ Real.log (m : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log
  have h3 : 0 ≤ (ArithmeticFunction.vonMangoldt m : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
  have h4 : ‖(if χ = 1 then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
  calc ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ (m : ZMod q) -
        (if χ = 1 then (1 : ℂ) else 0)‖
      ≤ ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ (m : ZMod q)‖ +
        ‖(if χ = 1 then (1 : ℂ) else 0)‖ := norm_sub_le _ _
    _ ≤ (ArithmeticFunction.vonMangoldt m : ℝ) * 1 + 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h3]
        gcongr
    _ ≤ 1 + Real.log (m : ℝ) := by linarith

/-- LEAF: P0088 page 15, freezing log m. For m with t < m^2 at most t + u, log m lies between
log t over 2 and log t over 2 plus u over 2 t, so one over log m differs from two over log t by at
most 2 u over t times log t squared. Class EASY. -/
theorem leaf_lf_freeze_error (t u : ℝ) (m : ℕ) (ht : 1 < t) (hu : 0 ≤ u)
    (hm1 : t < (m : ℝ) ^ 2) (hm2 : (m : ℝ) ^ 2 ≤ t + u) :
    |1 / Real.log (m : ℝ) - 2 / Real.log t| ≤ 2 * u / (t * Real.log t ^ 2) := by
  have ht0 : 0 < t := by linarith
  have hm0 : 0 < (m : ℝ) := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hm1; linarith
    · exact_mod_cast h
  have hT : 0 < Real.log t := Real.log_pos ht
  have hlog2 : Real.log ((m : ℝ) ^ 2) = 2 * Real.log (m : ℝ) := by
    rw [Real.log_pow]; norm_num
  have hlm : Real.log t < 2 * Real.log (m : ℝ) := by
    rw [← hlog2]; exact Real.log_lt_log ht0 hm1
  have hL : 0 < Real.log (m : ℝ) := by linarith
  have hdiff : 2 * Real.log (m : ℝ) - Real.log t ≤ u / t := by
    rw [← hlog2, ← Real.log_div (by positivity) ht0.ne']
    calc Real.log ((m : ℝ) ^ 2 / t) ≤ (m : ℝ) ^ 2 / t - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
      _ ≤ u / t := by
          rw [div_sub_one ht0.ne']
          exact div_le_div_of_nonneg_right (by linarith) ht0.le
  have hexp : 2 / Real.log t - 1 / Real.log (m : ℝ) =
      (2 * Real.log (m : ℝ) - Real.log t) / (Real.log (m : ℝ) * Real.log t) := by
    field_simp
  rw [abs_sub_comm, hexp, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
  have hdiv : (2 * Real.log (m : ℝ) - Real.log t) / (Real.log (m : ℝ) * Real.log t) ≤
      (u / t) / (Real.log (m : ℝ) * Real.log t) :=
    div_le_div_of_nonneg_right hdiff (by positivity)
  refine hdiv.trans ?_
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg ht0.le (mul_nonneg (mul_nonneg hu hT.le) (sub_nonneg.2 hlm.le))]

/-- LEAF: P0088 page 15, the number of m in the square window with t < m^2 at most t + u is at
most u over the square root of Y plus one, for t between Y / 4 and Y, since the interval of m has
length at most u over twice the square root of t. Class MEDIUM. -/
theorem leaf_lf_window_card (Y t u : ℝ) (hY : 0 < Y) (ht1 : Y / 4 ≤ t) (ht2 : t ≤ Y)
    (hu : 0 ≤ u) :
    (((squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u)).card : ℝ) ≤
      u / Real.sqrt Y + 1 := by
  have ht0 : 0 < t := by linarith
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
  have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg _
  have hsYt : Real.sqrt Y ≤ 2 * Real.sqrt t := by
    have : Real.sqrt (Y / 4) = Real.sqrt Y / 2 := by
      rw [Real.sqrt_div hY.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h := Real.sqrt_le_sqrt ht1
    linarith
  have hsub : (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) ⊆
      Finset.Ioc ⌊Real.sqrt t⌋₊ ⌊Real.sqrt (t + u)⌋₊ := by
    intro m hm
    obtain ⟨_, hm1, hm2⟩ := Finset.mem_filter.mp hm
    rw [Finset.mem_Ioc]
    constructor
    · rw [Nat.floor_lt hst]
      have : Real.sqrt t < Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_lt_sqrt ht0.le hm1
      rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at this
    · apply Nat.le_floor
      have : Real.sqrt ((m : ℝ) ^ 2) ≤ Real.sqrt (t + u) := Real.sqrt_le_sqrt hm2
      rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at this
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
  rw [Nat.card_Ioc]
  have hfl : ⌊Real.sqrt t⌋₊ ≤ ⌊Real.sqrt (t + u)⌋₊ :=
    Nat.floor_le_floor (Real.sqrt_le_sqrt (by linarith))
  rw [Nat.cast_sub hfl]
  have h1 : (⌊Real.sqrt (t + u)⌋₊ : ℝ) ≤ Real.sqrt (t + u) := Nat.floor_le (Real.sqrt_nonneg _)
  have h2 : Real.sqrt t < (⌊Real.sqrt t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h3 : Real.sqrt (t + u) - Real.sqrt t ≤ u / Real.sqrt Y := by
    have hpos : 0 < Real.sqrt (t + u) + Real.sqrt t := by
      have := Real.sqrt_pos.mpr ht0; linarith [Real.sqrt_nonneg (t + u)]
    have e : Real.sqrt (t + u) - Real.sqrt t = u / (Real.sqrt (t + u) + Real.sqrt t) := by
      rw [eq_div_iff hpos.ne']
      have a1 := Real.sq_sqrt (show 0 ≤ t + u by linarith)
      have a2 := Real.sq_sqrt ht0.le
      nlinarith
    rw [e]
    apply div_le_div_of_nonneg_left hu hsY
    have : Real.sqrt t ≤ Real.sqrt (t + u) := Real.sqrt_le_sqrt (by linarith)
    linarith
  linarith

/-- LEAF: P0088 page 15, the power saving for the freezing error. With W between Y^(5/8) and Y
times log X ^ B to the minus 4 and u at most 3 W, the squared error Y times
((u / sqrt Y + 1) (1 + log Y) 2 u / ((Y / 4) log (Y / 4) ^ 2)) ^ 2 is at most W^2 times log X ^ B
to the minus 4 for large X, and the factor (2 / log t) ^ 2 is at most a constant over log X ^ 2 for
t at least Y / 4. Class MEDIUM. -/
theorem leaf_lf_numerics (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        (windowY X ε * ((u / Real.sqrt (windowY X ε) + 1) * (1 + Real.log (windowY X ε)) *
            (2 * u / ((windowY X ε / 4) * Real.log (windowY X ε / 4) ^ 2))) ^ 2 ≤
          W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) ∧
        (∀ t : ℝ, windowY X ε / 4 ≤ t → (2 / Real.log t) ^ 2 ≤ C / Real.log X ^ 2) := by
  refine ⟨48, Real.exp 2000, by norm_num, ?_⟩
  intro X hX W hW1 hW2 u hu1 hu2
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hX0 : (2000 : ℝ) ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hX
    rwa [Real.log_exp] at this
  have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
  have hlogY : Real.log (windowY X ε) = (7 / 12 + ε / 2) * Real.log X := by
    rw [windowY, Real.log_rpow hXpos]
  have hℓ : 1166 ≤ Real.log (windowY X ε) := by rw [hlogY]; nlinarith
  have hℓ' : 7 / 12 * Real.log X ≤ Real.log (windowY X ε) := by rw [hlogY]; nlinarith
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
  have hY4 : 4 < windowY X ε := by
    by_contra h
    push Not at h
    have := Real.log_le_log hYpos h
    linarith
  have hlam : Real.log (windowY X ε / 4) = Real.log (windowY X ε) - Real.log 4 :=
    Real.log_div hYpos.ne' (by norm_num)
  have hlam2 : Real.log (windowY X ε) / 2 ≤ Real.log (windowY X ε / 4) := by
    rw [hlam]; linarith
  constructor
  · set Y := windowY X ε with hYdef
    set ℓ := Real.log Y with hℓdef
    set lam := Real.log (Y / 4) with hlamdef
    set a := Real.log X ^ B with hadef
    have hlogX1 : 1 ≤ Real.log X := by linarith
    have ha1 : 1 ≤ a := Real.one_le_rpow hlogX1 hB.le
    have ha0 : 0 < a := by linarith
    have hb : a ^ (-4 : ℤ) = (a ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [hb]
    set b := (a ^ 4)⁻¹ with hbdef
    have hb0 : 0 < b := by positivity
    have hb1 : b ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ha1)
    have hYa : a ^ 4 * b = 1 := by rw [hbdef]; field_simp
    have hWpos : 0 < W := lt_of_lt_of_le (Real.rpow_pos_of_pos hYpos _) hW1
    have hW2' : W ≤ Y * b := by rw [hbdef]; simpa using hW2
    have hsq : Real.sqrt Y ≤ u := by
      refine le_trans ?_ hu1
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    set s := Real.sqrt Y with hsdef
    have hs0 : 0 < s := Real.sqrt_pos.mpr hYpos
    have hs2 : s ^ 2 = Y := Real.sq_sqrt hYpos.le
    have hu0 : 0 ≤ u := le_trans hs0.le hsq
    have hlam0 : 0 < lam := by linarith
    have hℓ0 : 0 < ℓ := by linarith
    -- the key numerical inequality
    have hkey : 20736 * (1 + ℓ) ^ 2 ≤ lam ^ 4 := by
      have h1 : (ℓ / 2) ^ 4 ≤ lam ^ 4 := pow_le_pow_left₀ (by linarith) hlam2 4
      have h2 : ℓ ^ 2 ≥ 1166 ^ 2 := by nlinarith
      have h3 : (1 + ℓ) ^ 2 ≤ 4 * ℓ ^ 2 := by nlinarith
      have h4 : (ℓ / 2) ^ 4 = ℓ ^ 2 * ℓ ^ 2 / 16 := by ring
      nlinarith
    set P := (u / s + 1) * (1 + ℓ) * (2 * u / ((Y / 4) * lam ^ 2)) with hP
    set P1 := (2 * u / s) * (1 + ℓ) * (8 * u / (Y * lam ^ 2)) with hP1
    have hP0 : 0 ≤ P := by positivity
    have hPP1 : P ≤ P1 := by
      have e : 2 * u / ((Y / 4) * lam ^ 2) = 8 * u / (Y * lam ^ 2) := by field_simp; ring
      rw [hP, hP1, e]
      have : u / s + 1 ≤ 2 * u / s := by
        have : 1 ≤ u / s := by rw [le_div_iff₀ hs0]; linarith
        have e2 : 2 * u / s = u / s + u / s := by ring
        linarith
      gcongr
    have hP1sq : Y * P1 ^ 2 = 256 * u ^ 4 * (1 + ℓ) ^ 2 / (Y ^ 2 * lam ^ 4) := by
      rw [hP1, mul_pow, mul_pow, div_pow, div_pow, mul_pow, hs2]
      field_simp
      ring
    have hu2' : u ^ 2 ≤ 9 * W ^ 2 := by
      have := pow_le_pow_left₀ hu0 hu2 2
      linarith [show (3 * W) ^ 2 = 9 * W ^ 2 by ring]
    have hW2sq : W ^ 2 ≤ Y ^ 2 * b := by
      have : W ^ 2 ≤ (Y * b) ^ 2 := pow_le_pow_left₀ hWpos.le hW2' 2
      have e : (Y * b) ^ 2 = Y ^ 2 * b * b := by ring
      have h3 : Y ^ 2 * b * b ≤ Y ^ 2 * b * 1 :=
        mul_le_mul_of_nonneg_left hb1 (by positivity)
      linarith
    have hu4 : u ^ 4 ≤ 81 * W ^ 2 * (Y ^ 2 * b) := by
      have : u ^ 4 = (u ^ 2) ^ 2 := by ring
      rw [this]
      have h1 : (u ^ 2) ^ 2 ≤ (9 * W ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hu2' 2
      have h2 : (9 * W ^ 2) ^ 2 = 81 * W ^ 2 * W ^ 2 := by ring
      have h3 : 81 * W ^ 2 * W ^ 2 ≤ 81 * W ^ 2 * (Y ^ 2 * b) :=
        mul_le_mul_of_nonneg_left hW2sq (by positivity)
      linarith
    clear_value P P1 b a lam ℓ s Y
    calc Y * P ^ 2 ≤ Y * P1 ^ 2 := by gcongr
      _ = 256 * u ^ 4 * (1 + ℓ) ^ 2 / (Y ^ 2 * lam ^ 4) := hP1sq
      _ ≤ W ^ 2 * b := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : 256 * u ^ 4 * (1 + ℓ) ^ 2 ≤ 256 * (81 * W ^ 2 * (Y ^ 2 * b)) * (1 + ℓ) ^ 2 := by
          gcongr
        have h2 : 256 * (81 * W ^ 2 * (Y ^ 2 * b)) * (1 + ℓ) ^ 2 =
            W ^ 2 * (Y ^ 2 * b) * (20736 * (1 + ℓ) ^ 2) := by ring
        have h3 : W ^ 2 * (Y ^ 2 * b) * (20736 * (1 + ℓ) ^ 2) ≤
            W ^ 2 * (Y ^ 2 * b) * lam ^ 4 := mul_le_mul_of_nonneg_left hkey (by positivity)
        have h4 : W ^ 2 * (Y ^ 2 * b) * lam ^ 4 = W ^ 2 * b * (Y ^ 2 * lam ^ 4) := by ring
        linarith
  · intro t ht
    have hlt : Real.log (windowY X ε / 4) ≤ Real.log t :=
      Real.log_le_log (by linarith) ht
    have hT : 7 / 24 * Real.log X ≤ Real.log t := by linarith
    have hT0 : 0 < Real.log t := by linarith
    have hL0 : 0 < Real.log X := by linarith
    have hsq : (7 / 24 * Real.log X) ^ 2 ≤ Real.log t ^ 2 :=
      pow_le_pow_left₀ (by linarith) hT 2
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- Pointwise splitting of the frozen sum at two over log t, using the freeze error leaf and the
window count leaf. -/
theorem lf_pointwise (Y t u : ℝ) (c : ℕ → ℂ) (hc : ∀ m : ℕ, ‖c m‖ ≤ 1 + Real.log (m : ℝ))
    (hY : 4 < Y) (ht1 : Y / 4 ≤ t) (ht2 : t ≤ Y) (hu : 0 ≤ u) :
    ‖∑ m ∈ (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
        c m * ((1 / Real.log (m : ℝ) : ℝ) : ℂ)‖ ^ 2 ≤
      2 * (2 / Real.log t) ^ 2 * ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2 +
      2 * ((u / Real.sqrt Y + 1) * (1 + Real.log Y) *
        (2 * u / ((Y / 4) * Real.log (Y / 4) ^ 2))) ^ 2 := by
  set S := (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) with hS
  have hY1 : 1 < Y / 4 := by linarith
  have ht : 1 < t := by linarith
  have hlogt : 0 < Real.log t := Real.log_pos ht
  have hlogY4 : 0 < Real.log (Y / 4) := Real.log_pos hY1
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlt : Real.log (Y / 4) ≤ Real.log t := Real.log_le_log (by linarith) ht1
  set E0 := 2 * u / ((Y / 4) * Real.log (Y / 4) ^ 2) with hE0
  have hE0nn : 0 ≤ E0 := by positivity
  have hsplit : ∑ m ∈ S, c m * ((1 / Real.log (m : ℝ) : ℝ) : ℂ) =
      ((2 / Real.log t : ℝ) : ℂ) * ∑ m ∈ S, c m +
        ∑ m ∈ S, c m * ((1 / Real.log (m : ℝ) - 2 / Real.log t : ℝ) : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    push_cast; ring
  have hterm : ∀ m ∈ S, ‖c m * ((1 / Real.log (m : ℝ) - 2 / Real.log t : ℝ) : ℂ)‖ ≤
      (1 + Real.log Y) * E0 := by
    intro m hm
    rw [hS, Finset.mem_filter] at hm
    obtain ⟨hmW, hm1, hm2⟩ := hm
    have hmY : (m : ℝ) < Real.sqrt Y := (Finset.mem_filter.mp hmW).2.2
    have hm1' : 1 ≤ m := by
      by_contra h
      have : m = 0 := by omega
      subst this
      simp at hm1; linarith
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1'
    have hsqY : Real.sqrt Y ≤ Y := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hlm : Real.log (m : ℝ) ≤ Real.log Y := Real.log_le_log hmpos (by linarith)
    have hfe := leaf_lf_freeze_error t u m ht hu hm1 hm2
    have hfe2 : 2 * u / (t * Real.log t ^ 2) ≤ E0 := by
      rw [hE0]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul ht1 (pow_le_pow_left₀ hlogY4.le hlt 2) (by positivity) (by linarith)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ((hc m).trans (by linarith)) (hfe.trans hfe2) (abs_nonneg _) (by linarith)
  have hcard := leaf_lf_window_card Y t u (by linarith) ht1 ht2 hu
  have herr : ‖∑ m ∈ S, c m * ((1 / Real.log (m : ℝ) - 2 / Real.log t : ℝ) : ℂ)‖ ≤
      (u / Real.sqrt Y + 1) * (1 + Real.log Y) * E0 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  set R := (u / Real.sqrt Y + 1) * (1 + Real.log Y) * E0 with hR
  set A := ‖∑ m ∈ S, c m‖ with hA
  set e := ‖∑ m ∈ S, c m * ((1 / Real.log (m : ℝ) - 2 / Real.log t : ℝ) : ℂ)‖ with he
  have hmain : ‖∑ m ∈ S, c m * ((1 / Real.log (m : ℝ) : ℝ) : ℂ)‖ ≤ (2 / Real.log t) * A + e := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h0 : 0 ≤ ‖∑ m ∈ S, c m * ((1 / Real.log (m : ℝ) : ℝ) : ℂ)‖ := norm_nonneg _
  have he0 : 0 ≤ e := norm_nonneg _
  have hA0 : 0 ≤ A := norm_nonneg _
  have hB0 : 0 ≤ (2 / Real.log t) * A := by positivity
  have h1 : ‖∑ m ∈ S, c m * ((1 / Real.log (m : ℝ) : ℝ) : ℂ)‖ ^ 2 ≤
      ((2 / Real.log t) * A + e) ^ 2 := pow_le_pow_left₀ h0 hmain 2
  have h2 : e ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ he0 herr 2
  nlinarith [sq_nonneg ((2 / Real.log t) * A - e)]

/-- The energy of the frozen coefficient, integrating `lf_pointwise`. -/
theorem lf_energy (Y u : ℝ) (c : ℕ → ℂ) (hc : ∀ m : ℕ, ‖c m‖ ≤ 1 + Real.log (m : ℝ))
    (hY : 4 < Y) (hu : 0 ≤ u) (K : ℝ) (hK : ∀ t : ℝ, Y / 4 ≤ t → (2 / Real.log t) ^ 2 ≤ K) :
    additiveSquareEnergy Y u (fun m => c m * ((1 / Real.log (m : ℝ) : ℝ) : ℂ)) ≤
      2 * K * additiveSquareEnergy Y u c +
        (3 * Y / 4) * (2 * ((u / Real.sqrt Y + 1) * (1 + Real.log Y) *
          (2 * u / ((Y / 4) * Real.log (Y / 4) ^ 2))) ^ 2) := by
  unfold additiveSquareEnergy
  have hI := (wr_integrable Y u c).const_mul (2 * K)
  have hI2 := hI.add (intervalIntegrable_const (c := 2 * ((u / Real.sqrt Y + 1) * (1 + Real.log Y) *
          (2 * u / ((Y / 4) * Real.log (Y / 4) ^ 2))) ^ 2) (μ := MeasureTheory.volume)
          (a := Y / 4) (b := Y))
  have heq : (2 * K * ∫ t in Y / 4..Y, ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) +
      (3 * Y / 4) * (2 * ((u / Real.sqrt Y + 1) * (1 + Real.log Y) *
          (2 * u / ((Y / 4) * Real.log (Y / 4) ^ 2))) ^ 2) =
      ∫ t in Y / 4..Y, (2 * K * ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2 +
        2 * ((u / Real.sqrt Y + 1) * (1 + Real.log Y) *
          (2 * u / ((Y / 4) * Real.log (Y / 4) ^ 2))) ^ 2) := by
    rw [intervalIntegral.integral_add hI (intervalIntegrable_const),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    congr 2
    ring
  have hK0 : 0 ≤ K := le_trans (sq_nonneg _) (hK Y (by linarith))
  rw [heq]
  refine intervalIntegral.integral_mono_on (by linarith) (wr_integrable Y u _) hI2
    (fun t ht => ?_)
  have hp := lf_pointwise Y t u c hc hY ht.1 ht.2 hu
  have hk := hK t ht.1
  have hn : 0 ≤ ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2 := sq_nonneg _
  have := mul_le_mul_of_nonneg_right hk hn
  nlinarith

/-- P0088 page 15, the exact statement of `leaf_weight_removal_log_freeze`, from the four leaves
above by splitting the frozen sum at two over log t and the energy triangle inequality. All four
leaves are proved in this file. -/
theorem log_freeze_of_parts (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (fun m => squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m *
            ((1 / Real.log (m : ℝ) : ℝ) : ℂ)) ≤
          C * (additiveSquareEnergy (windowY X ε) u
            (squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) /
              Real.log X ^ 2 + W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) := by
  obtain ⟨C, X0, hC, hnum⟩ := leaf_lf_numerics B ε hB hε hε'
  refine ⟨2 * C + 2, max X0 (Real.exp 2000), by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hX0 : X0 ≤ X := le_trans (le_max_left _ _) hX
  have hX1 : Real.exp 2000 ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hn1, hn2⟩ := hnum X hX0 W hW1 hW2 u hu1 hu2
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX1
  have hL : (2000 : ℝ) ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hX1
    rwa [Real.log_exp] at this
  have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
  have hlogY : Real.log (windowY X ε) = (7 / 12 + ε / 2) * Real.log X := by
    rw [windowY, Real.log_rpow hXpos]
  have hℓ : 1166 ≤ Real.log (windowY X ε) := by rw [hlogY]; nlinarith
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
  have hY4 : 4 < windowY X ε := by
    by_contra h
    push Not at h
    have := Real.log_le_log hYpos h
    linarith
  have hu0 : 0 ≤ u := le_trans (Real.rpow_pos_of_pos hYpos _).le hu1
  have hcb : ∀ m : ℕ, ‖squareCharacterCoefficient χ
      (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m‖ ≤
      1 + Real.log (m : ℝ) := fun m => leaf_lf_coeff_bound χ m
  have h1 := lf_energy (windowY X ε) u (squareCharacterCoefficient χ
      (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) hcb hY4 hu0
      (C / Real.log X ^ 2) hn2
  have hE0 := wr_energy_nonneg hYpos.le u (squareCharacterCoefficient χ
      (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1))
  set E := additiveSquareEnergy (windowY X ε) u (squareCharacterCoefficient χ
      (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) with hE
  set Y := windowY X ε with hY
  set R := (u / Real.sqrt Y + 1) * (1 + Real.log Y) *
          (2 * u / ((Y / 4) * Real.log (Y / 4) ^ 2)) with hR
  have hLpos : 0 < Real.log X ^ 2 := by positivity
  have hnn : 0 ≤ W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
    have : 0 < Real.log X ^ B := Real.rpow_pos_of_pos (by linarith) _
    positivity
  have hEnn : 0 ≤ E / Real.log X ^ 2 := div_nonneg hE0 hLpos.le
  have e1 : 2 * (C / Real.log X ^ 2) * E = 2 * C * (E / Real.log X ^ 2) := by ring
  have e2 : (3 * Y / 4) * (2 * R ^ 2) = 3 / 2 * (Y * R ^ 2) := by ring
  change additiveSquareEnergy Y u (fun m => squareCharacterCoefficient χ
      (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m *
      ((1 / Real.log (m : ℝ) : ℝ) : ℂ)) ≤ _
  nlinarith [mul_nonneg hC.le hEnn]

/-- The twin check against the S5 LEAF. -/
example : type_of% @log_freeze_of_parts = type_of% @leaf_weight_removal_log_freeze := rfl

end LeanLab.KumchevLiu2007.BlockSplit628.S6LogFreeze
