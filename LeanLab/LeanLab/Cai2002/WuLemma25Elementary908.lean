/-
Wu 1993, Lemma 2.5, pages 113 to 115.
AI wrote the Lean code. Binary Goldbach is open.
-/
import Mathlib

open Filter Finset Real

namespace LeanLab.Cai2002

/-- The elementary bound for the twisted window in Wu 1993 Lemma 2.5.
The interval contains at most its length plus one integers. -/
theorem wu25_twisted_window_triangle908 {f : ℕ} (χ : DirichletCharacter ℂ f)
    {X z w : ℝ} (hX : 1 ≤ X) (hz : X / 2 < z) (hzX : z ≤ X)
    (hw : 0 ≤ w) (hwX : w ≤ X) :
    ‖∑ n ∈ (range (⌊z + w⌋₊ + 1)).filter (fun (n : ℕ) =>
        z < (n : ℝ) ∧ (n : ℝ) ≤ z + w),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
        (w + 1) * log (2 * X) := by
  let S := (range (⌊z + w⌋₊ + 1)).filter (fun (n : ℕ) =>
    z < (n : ℝ) ∧ (n : ℝ) ≤ z + w)
  change ‖∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤ _
  have hz0 : 0 ≤ z := by linarith
  have hzw0 : 0 ≤ z + w := by positivity
  have hfloor : ⌊z⌋₊ ≤ ⌊z + w⌋₊ := Nat.floor_mono (by linarith)
  have hsub : S ⊆ Ioc ⌊z⌋₊ ⌊z + w⌋₊ := by
    intro n hn
    obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor hhi⟩
    exact_mod_cast (Nat.floor_le hz0).trans_lt hlo
  have hcard : (S.card : ℝ) ≤ w + 1 := by
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Ioc] at hle
    have hle' : (S.card : ℝ) ≤ ((⌊z + w⌋₊ - ⌊z⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast hle
    rw [Nat.cast_sub hfloor] at hle'
    linarith [Nat.floor_le hzw0, Nat.lt_floor_add_one z]
  have hlog : 0 ≤ log (2 * X) := Real.log_nonneg (by linarith)
  calc
    ‖∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
        ≤ ∑ n ∈ S, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, log (2 * X) := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hn
      have hn0 : 0 < (n : ℝ) := by linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      calc
        ArithmeticFunction.vonMangoldt n * ‖χ (n : ZMod f)‖
            ≤ ArithmeticFunction.vonMangoldt n * 1 :=
              mul_le_mul_of_nonneg_left (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
        _ = ArithmeticFunction.vonMangoldt n := mul_one _
        _ ≤ log n := ArithmeticFunction.vonMangoldt_le_log
        _ ≤ log (2 * X) := Real.log_le_log hn0 (by linarith)
    _ = (S.card : ℝ) * log (2 * X) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (w + 1) * log (2 * X) := mul_le_mul_of_nonneg_right hcard hlog

/-- The height choice of Wu 1993 display 2.4 gives the power gap used in display 2.5. -/
theorem wu25_truncation_height908 {X y ε : ℝ} (hX : 0 < X)
    (hy : X ^ (3 / 5 + ε) ≤ y) :
    X ^ (3 * ε / 2) ≤ X * (X ^ (1 + 2 * ε / 5) / y) ^ (-(5 / 2) : ℝ) := by
  have hlow : 0 < X ^ (3 / 5 + ε) := Real.rpow_pos_of_pos hX _
  have hheight : X ^ (1 + 2 * ε / 5) / y ≤ X ^ (2 / 5 - 3 * ε / 5) := by
    calc
      _ ≤ X ^ (1 + 2 * ε / 5) / X ^ (3 / 5 + ε) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hX.le _) hlow hy
      _ = _ := by
        rw [← Real.rpow_sub hX]
        congr 1
        ring
  have hpos : 0 < X ^ (1 + 2 * ε / 5) / y :=
    div_pos (Real.rpow_pos_of_pos hX _) (hlow.trans_le hy)
  have hpow := Real.rpow_le_rpow_of_nonpos hpos hheight (by norm_num : (-(5 / 2) : ℝ) ≤ 0)
  calc
    X ^ (3 * ε / 2) = X * (X ^ (2 / 5 - 3 * ε / 5)) ^ (-(5 / 2) : ℝ) := by
      calc
        X ^ (3 * ε / 2) = X ^ (1 + (2 / 5 - 3 * ε / 5) * -(5 / 2)) := by
          congr 1
          ring
        _ = _ := by rw [Real.rpow_add hX, Real.rpow_one, Real.rpow_mul hX.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow hX.le

/-- The two error terms in Wu 1993 Lemma 2.5 save any logarithmic power.
Use half the available exponent margin in the power term. -/
theorem wu25_quantitative_error_absorb908 {δ c D : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hD : 0 < D) :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, X ^ (3 / 5 + δ) ≤ y →
      y * exp (-c * log X ^ (1 / 4 : ℝ) / log (log X) ^ (3 / 4 : ℝ)) +
        X ^ (3 / 5 + δ / 2) ≤ 2 * y / log X ^ D := by
  have hsmall₁ := (isLittleO_log_rpow_rpow_atTop (3 / 4)
    (by norm_num : (0 : ℝ) < 1 / 8)).bound one_pos
  have hsmall₂ := (isLittleO_log_rpow_atTop
    (by norm_num : (0 : ℝ) < 1 / 8)).bound (div_pos hc hD)
  have hsmall₃ := (isLittleO_log_rpow_rpow_atTop D
    (by positivity : 0 < δ / 2)).bound one_pos
  filter_upwards [Real.tendsto_log_atTop.eventually hsmall₁,
    Real.tendsto_log_atTop.eventually hsmall₂, hsmall₃,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    eventually_ge_atTop (2 : ℝ)] with X h₁ h₂ h₃ ht hX y hy
  let t := log X
  have ht0 : 0 < t := by dsimp [t]; linarith
  have hlogt : 0 < log t := Real.log_pos (by dsimp [t]; linarith)
  have hX0 : 0 < X := by linarith
  have hlogD : 0 < log X ^ D := Real.rpow_pos_of_pos ht0 _
  have hpower : log X ^ D ≤ X ^ (δ / 2) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hlogD.le,
      abs_of_nonneg (Real.rpow_nonneg hX0.le _)] using h₃
  have hleft : log t ^ (3 / 4 : ℝ) ≤ t ^ (1 / 8 : ℝ) := by
    change ‖log t ^ (3 / 4 : ℝ)‖ ≤ 1 * ‖t ^ (1 / 8 : ℝ)‖ at h₁
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlogt.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), one_mul] at h₁
    exact h₁
  have hright : log t ≤ c / D * t ^ (1 / 8 : ℝ) := by
    simpa [t, Real.norm_eq_abs, abs_of_nonneg hlogt.le,
      abs_of_nonneg (Real.rpow_nonneg ht0.le _)] using h₂
  have hfrac : t ^ (1 / 8 : ℝ) ≤ t ^ (1 / 4 : ℝ) / log t ^ (3 / 4 : ℝ) := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogt _)).2
    calc
      _ ≤ t ^ (1 / 8 : ℝ) * t ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left hleft (Real.rpow_nonneg ht0.le _)
      _ = t ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add ht0]; norm_num
  have hlogmul : D * log t ≤ c * t ^ (1 / 8 : ℝ) := by
    calc
      _ ≤ D * (c / D * t ^ (1 / 8 : ℝ)) := mul_le_mul_of_nonneg_left hright hD.le
      _ = _ := by field_simp
  have he : exp (-c * t ^ (1 / 4 : ℝ) / log t ^ (3 / 4 : ℝ)) ≤ 1 / t ^ D := by
    simp only [one_div]
    rw [← Real.rpow_neg ht0.le, Real.rpow_def_of_pos ht0 (-D), Real.exp_le_exp]
    have hm := hlogmul.trans (mul_le_mul_of_nonneg_left hfrac hc.le)
    calc
      _ = -(c * (t ^ (1 / 4 : ℝ) / log t ^ (3 / 4 : ℝ))) := by ring
      _ ≤ -(D * log t) := neg_le_neg hm
      _ = _ := by ring
  have hy0 : 0 ≤ y := (Real.rpow_nonneg hX0.le _).trans hy
  have hexp : y * exp (-c * log X ^ (1 / 4 : ℝ) / log (log X) ^ (3 / 4 : ℝ)) ≤
      y / log X ^ D := by
    simpa [t, div_eq_mul_inv] using mul_le_mul_of_nonneg_left he hy0
  have hmajor : X ^ (3 / 5 + δ / 2) ≤ y / log X ^ D := by
    apply (le_div_iff₀ hlogD).2
    calc
      _ ≤ X ^ (3 / 5 + δ / 2) * X ^ (δ / 2) :=
        mul_le_mul_of_nonneg_left hpower (Real.rpow_nonneg hX0.le _)
      _ = X ^ (3 / 5 + δ) := by rw [← Real.rpow_add hX0]; congr 1; ring
      _ ≤ y := hy
  calc
    _ ≤ y / log X ^ D + y / log X ^ D := add_le_add hexp hmajor
    _ = 2 * y / log X ^ D := by ring

/-- The triangle bound exceeds the target budget on the full window
when the conductor is at most the stated logarithmic power. -/
theorem wu25_triangle_budget_strict908 {X y A C r : ℝ} (f : ℕ)
    (hX : 1 < X) (hlog1 : 1 ≤ log X) (hlogC : C < log X)
    (hy : 0 < y) (hA : 0 ≤ A) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hf : (f : ℝ) ≤ log X ^ r) :
    C * (f : ℝ) ^ 2 * y / log X ^ (A + 4 * r + 4) <
      (y + 1) * log (2 * X) := by
  have hXpos := zero_lt_one.trans hX
  have hLpos : 0 < log X := zero_lt_one.trans_le hlog1
  have hbudget : (f : ℝ) ^ 2 ≤ log X ^ (A + 4 * r + 4) := by
    calc
      _ ≤ (log X ^ r) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hf 2
      _ = log X ^ (2 * r) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
        congr 1
        push_cast
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
  have hlog2X : log X ≤ log (2 * X) := Real.log_le_log hXpos (by linarith)
  have hden := Real.rpow_pos_of_pos hLpos (A + 4 * r + 4)
  calc
    _ = C * y * ((f : ℝ) ^ 2 / log X ^ (A + 4 * r + 4)) := by ring
    _ ≤ C * y * 1 :=
      mul_le_mul_of_nonneg_left ((div_le_one hden).2 hbudget) (by positivity)
    _ = C * y := mul_one _
    _ < log X * y := mul_lt_mul_of_pos_right hlogC hy
    _ ≤ log (2 * X) * (y + 1) := mul_le_mul hlog2X (by linarith) hy.le
      (hLpos.le.trans hlog2X)
    _ = _ := mul_comm _ _

end LeanLab.Cai2002
