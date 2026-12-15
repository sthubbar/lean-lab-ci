/-
P0045 pages 2 and 3, the full-interval remark and its scale normalization.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.LPZ2007.Dyadic839

namespace LeanLab.LPZ2007

open Finset Real Filter

open Classical in
/-- The stated window asymptotic is incompatible with the literal
full-interval constant at the upper scale. -/
theorem lpz_literal_incompatible_with_window839 (hJ : MainJ) : ¬ MainLiteral := by
  intro hLit
  let η : ℝ := 1 / 20
  have hη : 0 < η := by norm_num [η]
  obtain ⟨B, hB, hJ⟩ := hJ 1 le_rfl
  obtain ⟨D, hD, hLit⟩ := hLit 1 le_rfl
  obtain ⟨Y₀, hJ⟩ := hJ η hη
  obtain ⟨X₀, hLit⟩ := hLit η hη
  have hgo := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)
  let u := 1 / (24 * (B + D))
  have hu : 0 < u := by dsimp [u]; positivity
  have hsmall := (isLittleO_log_rpow_rpow_atTop 10
    (by norm_num : (0 : ℝ) < 3 / 20)).bound hu
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp
    ((hgo.eventually_ge_atTop (max Y₀ 24)).and (hsmall.and (eventually_ge_atTop 2)))
  let X := max X₀ Z
  obtain ⟨hYgen, hlogBound, hX2⟩ := hZ X (le_max_right _ _)
  let Y := X ^ (3 / 4 : ℝ)
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hY24 : 24 ≤ Y := (le_max_right Y₀ 24).trans hYgen
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hYX : Y ≤ X := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hX1 (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have hLgX : 0 < Lg X := Lg_pos (by linarith)
  have hLgY : Lg Y = (3 / 4 : ℝ) * Lg X := by
    unfold Lg Real.logb Y
    rw [log_rpow hX0]
    ring
  have hsmall' : (B + D) * X ^ (3 / 5 : ℝ) * log X ^ (10 : ℕ) ≤ Y / 24 := by
    have hLog : 0 ≤ log X := log_nonneg hX1
    have hpow : log X ^ (10 : ℝ) ≤ u * X ^ (3 / 20 : ℝ) := by
      simpa only [norm_eq_abs, abs_of_nonneg (rpow_nonneg hLog _),
        abs_of_nonneg (rpow_nonneg hX0.le _)] using hlogBound
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
    calc
      _ ≤ (B + D) * X ^ (3 / 5 : ℝ) * (u * X ^ (3 / 20 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((B + D) * u) * (X ^ (3 / 5 : ℝ) * X ^ (3 / 20 : ℝ)) := by ring
      _ = Y / 24 := by
        rw [← rpow_add hX0, show (3 / 5 : ℝ) + 3 / 20 = 3 / 4 by norm_num]
        dsimp [u, Y]
        field_simp [show B + D ≠ 0 by positivity]
  let m₀ := ⌈Y / 3⌉₊
  let m₁ := ⌊Y / 2⌋₊
  let S := (Icc m₀ m₁).image fun m => 2 * m
  have hlo (n : ℕ) (hn : n ∈ S) : Even n ∧ 1 ≤ n ∧ InJ Y n := by
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    have hm := mem_Icc.mp hm
    have hlo : Y / 3 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm.1)
    have hhi : (m : ℝ) ≤ Y / 2 := (by exact_mod_cast hm.2 : (m : ℝ) ≤ (m₁ : ℝ)).trans
      (Nat.floor_le (by linarith))
    have h2m : (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by push_cast; linarith
    refine ⟨⟨m, by omega⟩, by exact_mod_cast h2m, ?_⟩
    unfold InJ
    push_cast
    exact ⟨by linarith, by linarith⟩
  have hS : Y / 12 ≤ (S.card : ℝ) := by
    have hm₀ : (m₀ : ℝ) < Y / 3 + 1 := Nat.ceil_lt_add_one (by linarith)
    have hm₁ : Y / 2 < (m₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsub : m₀ ≤ m₁ + 1 := by
      exact_mod_cast (show (m₀ : ℝ) ≤ (m₁ : ℝ) + 1 by linarith)
    unfold S
    rw [card_image_of_injective _ (show Function.Injective (fun m : ℕ => 2 * m) by intro a b hab; change 2 * a = 2 * b at hab; omega),
      Nat.card_Icc, Nat.cast_sub hsub, Nat.cast_add, Nat.cast_one]
    linarith
  let G := (Icc 1 ⌊X⌋₊).filter (fun n : ℕ => Even n ∧
    η * n * Lg X ^ 1 < |Rpp 1 X n - Ckn 1 n * n * Lg X ^ 1|)
  have hcover : S ⊆ ExcJ 1 Y η ∪ G := by
    intro n hn
    obtain ⟨hev, hn1, hnJ⟩ := hlo n hn
    by_contra! hmiss
    have hmissJ : n ∉ ExcJ 1 Y η := fun h => hmiss (mem_union_left _ h)
    have hmissG : n ∉ G := fun h => hmiss (mem_union_right _ h)
    have hnY : n ≤ ⌊Y⌋₊ := Nat.le_floor hnJ.2
    have hnX : n ≤ ⌊X⌋₊ := Nat.le_floor (hnJ.2.trans hYX)
    have hR1 := lpz_Rpp_eq_at_target839 1 n hn1 hnJ.2
    have hR2 := lpz_Rpp_eq_at_target839 1 n hn1 (hnJ.2.trans hYX)
    simp only [ExcJ, mem_filter, mem_Icc, hn1, hnY, hev, hnJ, true_and, pow_one, not_lt, hR1] at hmissJ
    simp only [G, mem_filter, mem_Icc, hn1, hnX, hev, true_and, pow_one, not_lt, hR2] at hmissG
    have hLn : 0 < (n : ℝ) * Lg X := mul_pos (by exact_mod_cast hn1) hLgX
    have hCoeff : 1 ≤ Ckn 1 n := one_le_Ckn Lemma61Port.lemma61_proved 0 n
    have hgap : (1 / 4 : ℝ) * ((n : ℝ) * Lg X) ≤
        Ckn 1 n * n * Lg X - Ckn 1 n * n * Lg Y := by
      rw [hLgY]
      calc
        _ = 1 * ((1 / 4 : ℝ) * ((n : ℝ) * Lg X)) := by ring
        _ ≤ Ckn 1 n * ((1 / 4 : ℝ) * ((n : ℝ) * Lg X)) :=
          mul_le_mul_of_nonneg_right hCoeff (by positivity)
        _ = _ := by ring
    have htri := abs_sub_le (Ckn 1 n * n * Lg X) (Rpp 1 n n) (Ckn 1 n * n * Lg Y)
    rw [abs_sub_comm (Rpp 1 n n)] at hmissG
    have hsum := (le_abs_self _).trans (htri.trans (add_le_add hmissG hmissJ))
    rw [hLgY] at hsum hgap
    dsimp [η] at hsum
    nlinarith only [hsum, hgap, hLn]
  have hG : (G.card : ℝ) ≤ D * X ^ (3 / 5 : ℝ) * log X ^ 10 := hLit X (le_max_left _ _)
  have hE : ((ExcJ 1 Y η).card : ℝ) ≤ B * X ^ (3 / 5 : ℝ) * log X ^ 10 := by
    refine (hJ Y ((le_max_left Y₀ 24).trans hYgen)).trans ?_
    have hlog := log_le_log hY0 hYX
    have hlog0 := log_nonneg hY1
    gcongr
  have hub : (S.card : ℝ) ≤ (B + D) * X ^ (3 / 5 : ℝ) * log X ^ 10 := by
    have hs' := (card_le_card hcover).trans (card_union_le _ _)
    calc
      _ ≤ ((ExcJ 1 Y η).card : ℝ) + G.card := by exact_mod_cast hs'
      _ ≤ _ := by linarith only [hG, hE, show (B + D) * X ^ (3 / 5 : ℝ) * log X ^ 10 =
          B * X ^ (3 / 5 : ℝ) * log X ^ 10 + D * X ^ (3 / 5 : ℝ) * log X ^ 10 by ring]
  linarith only [hS, hub, hsmall', hY0]

end LeanLab.LPZ2007
