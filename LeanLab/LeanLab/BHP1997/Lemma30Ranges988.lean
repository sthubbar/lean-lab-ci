/- P0069 pages 22 and 43 to 49. Lemma 30 estimates used in Lemma 34.
AI wrote the Lean code. Goldbach is open. -/
import LeanLab.BHP1997.Lemma30Bounds988
import LeanLab.BHP1997.SieveConditionsC165

namespace LeanLab.BHP1997.Lemma30

open Filter DecompC165b

/-- Pages 2, 3, 45 and 49. The paper's parameters eventually give room for
the smoothing scale and for the fourth moment up to twice the window
length. The lower modulus cutoff keeps its exact exponent. -/
theorem lemma34_eventual_window_ranges {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ᶠ x : ℝ in atTop,
      let Y := x ^ (11 / 20 + ε)
      let θ : ℝ := 2 * (1 / 16 - 1 / 10 ^ 5)
      Real.exp 1 ≤ x ∧ 16 ≤ Y ∧ 4 * Y + 1 ≤ x ∧
        2 * Real.pi ≤ Y ^ (1 / 8 : ℝ) ∧ Y ^ (-(1 / 4 : ℝ)) ≤ 1 / 4 ∧
        Y ^ (θ / 2) / 4 ≤ (sieveQ ε x : ℝ) ∧
        (sieveQ ε x : ℝ) ≤ Y ^ (θ / 2) := by
  let α : ℝ := 11 / 20 + ε
  let θ : ℝ := 2 * (1 / 16 - 1 / 10 ^ 5)
  have hα : 0 < α := by dsimp [α]; linarith
  have hα' : α ≤ 3 / 4 := by dsimp [α]; norm_num at hε8 ⊢; linarith
  have hθ : 0 < θ / 2 := by norm_num [θ]
  have hYinf : Tendsto (fun x : ℝ => x ^ α) atTop atTop := tendsto_rpow_atTop hα
  have h4inf := (tendsto_rpow_atTop hθ).comp hYinf
  have h8inf := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hYinf
  have hδinf := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hYinf
  have hxinf := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [eventually_ge_atTop (Real.exp 1), hYinf.eventually_ge_atTop 16,
    h4inf.eventually_ge_atTop 4, h8inf.eventually_ge_atTop (2 * Real.pi),
    hδinf.eventually_ge_atTop 4, hxinf.eventually_ge_atTop 5]
    with x hx hY hQscale hπ hδ h5
  let Y := x ^ α
  change Real.exp 1 ≤ x ∧ 16 ≤ Y ∧ 4 * Y + 1 ≤ x ∧
    2 * Real.pi ≤ Y ^ (1 / 8 : ℝ) ∧ Y ^ (-(1 / 4 : ℝ)) ≤ 1 / 4 ∧
    Y ^ (θ / 2) / 4 ≤ (sieveQ ε x : ℝ) ∧ (sieveQ ε x : ℝ) ≤ Y ^ (θ / 2)
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hx1 : 1 ≤ x := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hY0 : 0 < Y := by linarith
  have hδ' : Y ^ (-(1 / 4 : ℝ)) ≤ 1 / 4 := by
    change 4 ≤ Y ^ (1 / 4 : ℝ) at hδ
    rw [Real.rpow_neg hY0.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hδ
  have hYx : 4 * Y + 1 ≤ x := by
    have hY3 : Y ≤ x ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hα'
    have hp : 5 * Y ≤ x := calc
      5 * Y ≤ x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) := by
        exact mul_le_mul h5 hY3 hY0.le (by positivity)
      _ = x := by rw [← Real.rpow_add hx0]; norm_num
    linarith
  have hQ : sieveQ ε x = ⌊Y ^ (θ / 2) / 2⌋₊ := by
    unfold sieveQ
    change ⌊(Y ^ θ) ^ (1 / 2 : ℝ) / 2⌋₊ = _
    rw [← Real.rpow_mul hY0.le]
    congr 2
    ring
  change 4 ≤ Y ^ (θ / 2) at hQscale
  have hlow := Nat.lt_floor_add_one (Y ^ (θ / 2) / 2)
  have hupp := Nat.floor_le (show 0 ≤ Y ^ (θ / 2) / 2 by positivity)
  refine ⟨hx, hY, hYx, hπ, hδ', ?_, ?_⟩ <;> rw [hQ] <;> linarith

/-- Pages 3, 45 and 49. The length of the grouped Möbius polynomial
and the modulus cutoff give the power saving at the base height. -/
theorem lemma34_prefix_base_scale {ε x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hx : 1 ≤ x) (q M : ℕ) (hq : 1 ≤ q) (hqQ : q ≤ sieveQ ε x)
    (hQlow : (x ^ (11 / 20 + ε)) ^ ((1 / 16 : ℝ) - 1 / 10 ^ 5) / 4 ≤ (sieveQ ε x : ℝ))
    (hM : (M : ℝ) ≤ (x ^ (11 / 20 + ε)) ^
        (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) * x ^ (ε / 2)) :
    let Y := x ^ (11 / 20 + ε)
    let U := Y / (q * sieveQ ε x)
    (M : ℝ) ≤ Y ^ (3 / 4 : ℝ) ∧
      (q : ℝ) * U * ((q : ℝ) * U + M ^ 2) ≤ (5 * Y ^ (1 - ε / 2)) ^ 2 := by
  let Y := x ^ (11 / 20 + ε)
  let θ : ℝ := 2 * (1 / 16 - 1 / 10 ^ 5)
  let U : ℝ := Y / (q * sieveQ ε x)
  have hY : 1 ≤ Y := Real.one_le_rpow hx (by linarith)
  have hY0 := zero_lt_one.trans_le hY
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q from hq)
  have hQ0 : 0 < (sieveQ ε x : ℝ) := by exact_mod_cast (show 0 < sieveQ ε x from hq.trans hqQ)
  have hqU : (q : ℝ) * U = Y / (sieveQ ε x : ℝ) := by dsimp [U]; field_simp
  have hM2 : (M : ℝ) ^ 2 ≤ Y ^ (1 + θ / 2 - 2 * ε) := by
    exact (pow_le_pow_left₀ (Nat.cast_nonneg M) hM 2).trans
      (lemma34_grouped_length_sq hx rfl hε.le (by positivity) (by positivity) le_rfl le_rfl)
  have hM2' : (M : ℝ) ^ 2 ≤ (Y ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hY0.le]
    exact hM2.trans (Real.rpow_le_rpow_of_exponent_le hY (by norm_num [θ]; linarith))
  have hMe : (M : ℝ) ≤ Y ^ (3 / 4 : ℝ) :=
    (pow_le_pow_iff_left₀ (Nat.cast_nonneg M) (Real.rpow_nonneg hY0.le _) (by norm_num : 2 ≠ 0)).mp hM2'
  have hθ : ε ≤ θ := by norm_num [θ] at hε8 ⊢; linarith
  have hQ : Y ^ (θ / 2) / 4 ≤ (sieveQ ε x : ℝ) := by
    convert hQlow using 3 <;> norm_num [θ, Y]
  have hMain := case0_base_scale hY hθ hQ
    (hM2.trans (Real.rpow_le_rpow_of_exponent_le hY (by linarith)))
  exact ⟨hMe, by change (q : ℝ) * U * ((q : ℝ) * U + M ^ 2) ≤ _; rw [hqU]; exact hMain⟩

end LeanLab.BHP1997.Lemma30
