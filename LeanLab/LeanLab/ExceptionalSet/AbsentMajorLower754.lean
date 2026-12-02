import LeanLab.ExceptionalSet.SPLIT_leaf_absent_major_formula

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open LeanLab.ExceptionalSet.U1539 (R1)
open LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected
  (NoExceptionalReal singularSeries exp_neg_le_inv)

/-- Brüdern and Perelli 1998 page 362 Lemma 7 case i and Montgomery and Vaughan
1975 page 367. With no exceptional real zero, the major arc coefficient has a
uniform positive lower bound weighted by the totient ratio throughout the upper
half of the even frequency range. AI wrote the Lean code. Goldbach is open. -/
theorem major_arc_lower_no_exceptional :
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, 0 < a →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
          NoExceptionalReal a (X ^ (6 * δ)) →
          ∀ m : ℕ, Even m → X / 2 < (m : ℝ) → (m : ℝ) ≤ X →
            c * ((m : ℝ) / (m.totient : ℝ)) * X ≤
              (R1 (X ^ (6 * δ)) X (m : ℤ)).re := by
  obtain ⟨s, hs, hseries⟩ := Prep1121SingSeries.singularSeriesEvenLowerBP_split
  refine ⟨s / 4, by positivity, ?_⟩
  intro a ha
  obtain ⟨b, K, hb, hK, δ₁, hδ₁, hformula⟩ := AbsentSelected732.absent_major_formula a ha
  refine ⟨min δ₁ (b * s / (24 * K)), lt_min hδ₁ (by positivity), ?_⟩
  intro δ hδ hδ₀
  obtain ⟨X₁, hformula⟩ := hformula δ hδ (hδ₀.trans_le (min_le_left _ _))
  refine ⟨max X₁ 2, ?_⟩
  intro X hX hfree m hEven hhalf hle
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hm : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hratio : b * Real.log X / Real.log (X ^ (6 * δ)) = b / (6 * δ) := by
    have hlog : Real.log X ≠ 0 := (Real.log_pos (by linarith)).ne'
    rw [Real.log_rpow hXpos]
    field_simp
  have hsaving : K * Real.exp (-(b / (6 * δ))) ≤ s / 4 := by
    have hsmall := hδ₀.trans_le (min_le_right δ₁ (b * s / (24 * K)))
    have hsmall' := (lt_div_iff₀ (by positivity : 0 < 24 * K)).1 hsmall
    calc
      _ ≤ K * (1 / (b / (6 * δ))) :=
        mul_le_mul_of_nonneg_left (exp_neg_le_inv (by positivity)) hK.le
      _ = (K * (6 * δ)) / b := by field_simp
      _ ≤ s / 4 := by
        rw [div_le_iff₀ hb]
        nlinarith only [hsmall']
  have herror := hformula X ((le_max_left _ _).trans hX) hfree m hm hle
  rw [hratio] at herror
  let t : ℝ := (m : ℝ) / (m.totient : ℝ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hmain : s * t * (X / 2) ≤ (m : ℝ) * singularSeries m := by
    calc
      _ ≤ s * t * m := mul_le_mul_of_nonneg_left hhalf.le (mul_nonneg hs.le ht)
      _ = (m : ℝ) * (s * t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hseries m hm hEven) (Nat.cast_nonneg _)
  have hrem : K * t * X * Real.exp (-(b / (6 * δ))) ≤ s / 4 * t * X := by
    calc
      _ = (K * Real.exp (-(b / (6 * δ)))) * t * X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsaving ht) hXpos.le
  have hre := Complex.abs_re_le_norm
    (R1 (X ^ (6 * δ)) X (m : ℤ) - (((m : ℝ) * singularSeries m : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re] at hre
  have hlo := (abs_le.mp (hre.trans herror)).1
  change -(K * t * X * Real.exp (-(b / (6 * δ)))) ≤
    (R1 (X ^ (6 * δ)) X (m : ℤ)).re - (m : ℝ) * singularSeries m at hlo
  change s / 4 * t * X ≤ _
  linarith only [hmain, hrem, hlo]

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
