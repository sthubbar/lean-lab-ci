import LeanLab.LanguascoPintzZaccagnini2007.PintzAbsoluteSeries758
import LeanLab.LanguascoPintzZaccagnini2007.PintzCoefficientTail758
import LeanLab.LanguascoPintzZaccagnini2007.PintzZeroMode758
import LeanLab.PNTPort.BV.Helpers

/-!
Pintz, https://arxiv.org/abs/1804.05561v1, page 35 display 10.19.
The arithmetic estimate for the small modulus range of the zero mode tails.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset MeasureTheory
open LeanLab.Perelli1996
open scoped Classical

/-- The cofactor weighted coefficient sum in Pintz display 10.19 is bounded by
any positive power of X times the classical singular series. -/
theorem pintz_weighted_coefficient_sum758 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ∀ (r₁ r₂ : ℕ) (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂),
        0 < r₁ → 0 < r₂ → χ₁.IsPrimitive → χ₂.IsPrimitive →
        ∀ n : ℕ, 0 < n → n ≤ X → Even n →
        ∀ s : Finset ℕ, (∀ t ∈ s, 1 ≤ t ∧ t ≤ X) →
          (∑ t ∈ s, (t : ℝ) * ‖pintzCterm1129 χ₁ χ₂ (Nat.lcm r₁ r₂ * t) (n : ℤ)‖) ≤
            C * Sing n * (X : ℝ) ^ ε := by
  obtain ⟨K, hK, hKsum⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (2 / ε))
  have hk₁ : 1 ≤ k := by exact_mod_cast (le_max_left 1 (2 / ε)).trans hk.le
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkinv : ((k : ℝ)⁻¹) ≤ ε / 2 := by
    have hle : (2 : ℝ) / ε ≤ (k : ℝ) := (le_max_right _ _).trans hk.le
    have h := (div_le_iff₀ hε).mp hle
    rw [← one_div, div_le_iff₀ hkpos]
    nlinarith
  obtain ⟨D, hD, hDcount⟩ := LeanLab.HeathBrown1985.card_divisors_le_rpow k hk₁
  let A : ℝ := 1 + 4 / ε
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨8 * K * D * A ^ 2, by positivity, ?_⟩
  intro X hX r₁ r₂ χ₁ χ₂ hr₁ hr₂ h₁ h₂ n hn hnX hev s hs
  let L := Nat.lcm r₁ r₂
  have hL : 0 < L := Nat.lcm_pos hr₁ hr₂
  have : NeZero L := ⟨hL.ne'⟩
  let kRed (t : ℕ) := t / Nat.gcd t n
  let pair (t : ℕ) := (Nat.gcd t n, kRed t)
  let F (p : ℕ × ℕ) : ℝ := 1 / (p.2.totient : ℝ)
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX₀ : (0 : ℝ) < X := zero_lt_one.trans_le hX₁
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog₀ := Real.log_nonneg hX₁
  have hinj : Set.InjOn pair s := by
    intro t ht u hu htu
    have ht' := Nat.div_mul_cancel (Nat.gcd_dvd_left t n)
    have hu' := Nat.div_mul_cancel (Nat.gcd_dvd_left u n)
    change kRed t * Nat.gcd t n = t at ht'
    change kRed u * Nat.gcd u n = u at hu'
    exact ht'.symm.trans ((congrArg (fun p : ℕ × ℕ => p.2 * p.1) htu).trans hu')
  have hmap : s.image pair ⊆ n.divisors ×ˢ Icc 1 X := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
    have ht₀ : 0 < t := (hs t ht).1
    apply mem_product.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hn.ne'⟩, mem_Icc.mpr ⟨?_, ?_⟩⟩
    · exact Nat.div_pos (Nat.gcd_le_left _ ht₀) (Nat.gcd_pos_of_pos_left _ ht₀)
    · exact (Nat.div_le_self _ _).trans (hs t ht).2
  have hsum : (∑ t ∈ s, F (pair t)) ≤ (n.divisors.card : ℝ) * (K * (1 + Real.log X)) := by
    calc
      _ = ∑ p ∈ s.image pair, F p := (sum_image hinj).symm
      _ ≤ ∑ p ∈ n.divisors ×ˢ Icc 1 X, F p :=
        sum_le_sum_of_subset_of_nonneg hmap (fun p _ _ => by dsimp [F]; positivity)
      _ = (n.divisors.card : ℝ) * ∑ u ∈ Icc 1 X, (1 : ℝ) / u.totient := by
        rw [sum_product]
        simp [F, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hKsum X) (Nat.cast_nonneg _)
  let base := ‖pintzCterm1129 χ₁ χ₂ L (n : ℤ)‖
  have hbase0 : 0 ≤ base := norm_nonneg _
  have hbase : base ≤ 4 * Sing n := by
    calc
      _ ≤ ∑' q : ℕ, ‖pintzCterm1129 χ₁ χ₂ q (n : ℤ)‖ :=
        (pintz_cTerm_absolutely_summable758 hr₁ hr₂ χ₁ χ₂ hn).le_tsum L (fun _ _ => norm_nonneg _)
      _ ≤ 4 * ‖pintzSing1129 χ₁ χ₂ n‖ := pintz_absolute_series758 hr₁ hr₂ χ₁ χ₂ n hev hn
      _ ≤ _ := mul_le_mul_of_nonneg_left (pintz_sing_bound758 r₁ r₂ χ₁ χ₂ hr₁ hr₂ h₁ h₂ n hev hn) (by norm_num)
  have hterm (t : ℕ) (ht : t ∈ s) :
      ‖pintzCterm1129 χ₁ χ₂ (L * t) (n : ℤ)‖ ≤ base * ‖Series320.coefficient n t‖ := by
    have ht₀ : 0 < t := (hs t ht).1
    by_cases hc : L.Coprime t
    · have : NeZero t := ⟨ht₀.ne'⟩
      have : NeZero (L * t) := ⟨(Nat.mul_pos hL ht₀).ne'⟩
      rw [pintzCterm_coprime_factor758 hc χ₁ χ₂
          (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _), pintz_pole_term_eq_perelli758, norm_mul]
    · rw [pintzCterm_zero_of_shared_lcm_prime758 hr₁ hr₂ χ₁ χ₂ ht₀ hc, norm_zero]
      exact mul_nonneg hbase0 (norm_nonneg _)
  have htermWeighted (t : ℕ) (ht : t ∈ s) :
      (t : ℝ) * ‖pintzCterm1129 χ₁ χ₂ (L * t) (n : ℤ)‖ ≤
        (base * (2 * (1 + Real.log X))) * F (pair t) := by
    have ht₀ : 0 < t := (hs t ht).1
    have htr : (0 : ℝ) < t := by exact_mod_cast ht₀
    have hratio : (t : ℝ) / t.totient ≤ 2 * (1 + Real.log X) := by
      have hle : (t : ℝ) ≤ (X : ℝ) := by exact_mod_cast (hs t ht).2
      have hlog := Real.log_le_log htr hle
      linarith [TotientRatio320.ratio_le_log t ht₀]
    have hcoeff := Ramanujan400.norm_weighted_ramanujanSum_le t n ht₀
    change ‖Series320.coefficient n t‖ ≤ 1 / ((t.totient : ℝ) * (kRed t).totient) at hcoeff
    have hf : 0 ≤ F (pair t) := by dsimp [F]; positivity
    calc
      _ ≤ (t : ℝ) * (base * ‖Series320.coefficient n t‖) :=
        mul_le_mul_of_nonneg_left (hterm t ht) htr.le
      _ ≤ (t : ℝ) * (base * (1 / ((t.totient : ℝ) * (kRed t).totient))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcoeff hbase0) htr.le
      _ = base * ((t : ℝ) / t.totient) * F (pair t) := by dsimp [F, pair]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hbase0) hf
  have htau : (n.divisors.card : ℝ) ≤ D * (X : ℝ) ^ (ε / 2) := by
    calc
      _ ≤ D * (n : ℝ) ^ ((k : ℝ)⁻¹) := hDcount n hn
      _ ≤ D * (X : ℝ) ^ ((k : ℝ)⁻¹) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX₁ hkinv) hD.le
  have hlog : 1 + Real.log X ≤ A * (X : ℝ) ^ (ε / 4) := by
    have hl := Real.log_le_rpow_div hX₀.le (show 0 < ε / 4 by positivity)
    have hp : 1 ≤ (X : ℝ) ^ (ε / 4) := Real.one_le_rpow hX₁ (by positivity)
    have hid : (X : ℝ) ^ (ε / 4) / (ε / 4) = (4 / ε) * (X : ℝ) ^ (ε / 4) := by field_simp
    rw [hid] at hl
    dsimp [A]
    nlinarith
  have hsmall : (1 + Real.log X) ^ 2 * (n.divisors.card : ℝ) ≤
      D * A ^ 2 * (X : ℝ) ^ ε := by
    calc
      _ ≤ (A * (X : ℝ) ^ (ε / 4)) ^ 2 * (D * (X : ℝ) ^ (ε / 2)) := by
        gcongr
      _ = _ := by
        have hp : (X : ℝ) ^ (ε / 4) * (X : ℝ) ^ (ε / 4) * (X : ℝ) ^ (ε / 2) = (X : ℝ) ^ ε := by
          rw [← Real.rpow_add hX₀, ← Real.rpow_add hX₀, show ε / 4 + ε / 4 + ε / 2 = ε by ring]
        calc
          _ = D * A ^ 2 * ((X : ℝ) ^ (ε / 4) * (X : ℝ) ^ (ε / 4) * (X : ℝ) ^ (ε / 2)) := by ring
          _ = _ := by rw [hp]
  calc
    _ ≤ ∑ t ∈ s, (base * (2 * (1 + Real.log X))) * F (pair t) := sum_le_sum htermWeighted
    _ = base * (2 * (1 + Real.log X)) * ∑ t ∈ s, F (pair t) := by rw [mul_sum]
    _ ≤ base * (2 * (1 + Real.log X)) * ((n.divisors.card : ℝ) * (K * (1 + Real.log X))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 * K * base) * ((1 + Real.log X) ^ 2 * (n.divisors.card : ℝ)) := by ring
    _ ≤ (2 * K * (4 * Sing n)) * (D * A ^ 2 * (X : ℝ) ^ ε) := by
      have hSing := Sing_nonneg131 n
      gcongr
    _ = _ := by ring

/-- Pintz page 35 display 10.19. Sum the two mode tails over cofactors in the
small modulus range. The lcm gap and the exponent loss give a power saving.
The two height conditions place the starts of both tails beyond the two zeros. -/
theorem pintz_small_modulus_integrated_tail758 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (P : ℝ), 1 ≤ X → 0 < P →
      ∀ (r₁ r₂ : ℕ) (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂),
        0 < r₁ → 0 < r₂ → χ₁.IsPrimitive → χ₂.IsPrimitive →
        ∀ n : ℕ, 0 < n → n ≤ X → Even n →
        ∀ (s : Finset ℕ) (a b : ℕ) (ρ σ : ℂ),
          (∀ t ∈ s, 1 ≤ t ∧ t ≤ X) → 1 ≤ a → a ≤ b → ρ.re ≤ 1 → σ.re ≤ 1 →
          let L := Nat.lcm r₁ r₂
          let Q := (X : ℝ) / P
          let δ (t : ℕ) := 1 / ((L : ℝ) * t * Q)
          let mode (z : ℂ) (η : ℝ) :=
            ∑ j ∈ Icc a b, (j : ℂ) ^ (z - 1) * phase131 ((j : ℝ) * η)
          (L : ℝ) ≤ P * (X : ℝ) ^ (-ε) →
          (∀ t ∈ s, δ t ≤ 1 / 2 ∧ |ρ.im| ≤ (a : ℝ) * δ t ∧ |σ.im| ≤ (a : ℝ) * δ t) →
          (∑ t ∈ s, ‖pintzCterm1129 χ₁ χ₂ (L * t) (n : ℤ)‖ *
            ((∫ η in -(1 / 2 : ℝ)..-δ t, ‖mode ρ η * mode σ η‖) +
              (∫ η in δ t..(1 / 2 : ℝ), ‖mode ρ η * mode σ η‖))) ≤
            C * Sing n * (X : ℝ) ^ (1 - ε / 2) := by
  obtain ⟨K, hK, hsum⟩ := pintz_weighted_coefficient_sum758 (ε / 2) (by positivity)
  refine ⟨32 * K, by positivity, ?_⟩
  intro X P hX hP r₁ r₂ χ₁ χ₂ hr₁ hr₂ h₁ h₂ n hn hnX hev s a b ρ σ hs ha hab hρ hσ
  dsimp only
  let L := Nat.lcm r₁ r₂
  let Q := (X : ℝ) / P
  let δ (t : ℕ) := 1 / ((L : ℝ) * t * Q)
  let mode (z : ℂ) (η : ℝ) := ∑ j ∈ Icc a b, (j : ℂ) ^ (z - 1) * phase131 ((j : ℝ) * η)
  intro hgap htail
  have hX₀ : (0 : ℝ) < X := by exact_mod_cast hX
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast Nat.lcm_pos hr₁ hr₂
  have hQ : 0 < Q := div_pos hX₀ hP
  have hscale : (L : ℝ) * Q ≤ (X : ℝ) ^ (1 - ε) := by
    calc
      _ ≤ (P * (X : ℝ) ^ (-ε)) * Q := mul_le_mul_of_nonneg_right hgap hQ.le
      _ = (X : ℝ) * (X : ℝ) ^ (-ε) := by dsimp [Q]; field_simp
      _ = (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-ε) :=
        congrArg (fun u : ℝ => u * (X : ℝ) ^ (-ε)) (Real.rpow_one (X : ℝ)).symm
      _ = _ := by rw [← Real.rpow_add hX₀, sub_eq_add_neg]
  let coeff (t : ℕ) := ‖pintzCterm1129 χ₁ χ₂ (L * t) (n : ℤ)‖
  have hpoint (t : ℕ) (ht : t ∈ s) :
      (∫ η in -(1 / 2 : ℝ)..-δ t, ‖mode ρ η * mode σ η‖) +
        (∫ η in δ t..(1 / 2 : ℝ), ‖mode ρ η * mode σ η‖) ≤
        32 * (L : ℝ) * Q * (t : ℝ) := by
    have ht₀ : (0 : ℝ) < t := by exact_mod_cast (hs t ht).1
    have hδ : 0 < δ t := by dsimp [δ]; positivity
    obtain ⟨hδmax, hgρ, hgσ⟩ := htail t ht
    have hpos := pintz_mixed_mode_tail758 ha hab ρ σ hρ hσ hδ hδmax hgρ hgσ
    have hneg := pintz_mixed_mode_negative_tail758 ha hab ρ σ hρ hσ hδ hδmax hgρ hgσ
    calc
      _ ≤ 16 / δ t + 16 / δ t := add_le_add hneg hpos
      _ = _ := by dsimp [δ]; simp only [one_div, div_inv_eq_mul]; ring
  change (∑ t ∈ s, coeff t * ((∫ η in -(1 / 2 : ℝ)..-δ t, ‖mode ρ η * mode σ η‖) +
    (∫ η in δ t..(1 / 2 : ℝ), ‖mode ρ η * mode σ η‖))) ≤ _
  have hbudget : 0 ≤ K * Sing n * (X : ℝ) ^ (ε / 2) := by positivity [Sing_nonneg131 n]
  calc
    _ ≤ ∑ t ∈ s, coeff t * (32 * (L : ℝ) * Q * (t : ℝ)) :=
      sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hpoint t ht) (norm_nonneg _)
    _ = (32 * (L : ℝ) * Q) * ∑ t ∈ s, (t : ℝ) * coeff t := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ (32 * (L : ℝ) * Q) * (K * Sing n * (X : ℝ) ^ (ε / 2)) :=
      mul_le_mul_of_nonneg_left (hsum X hX r₁ r₂ χ₁ χ₂ hr₁ hr₂ h₁ h₂ n hn hnX hev s hs) (by positivity)
    _ ≤ (32 * (X : ℝ) ^ (1 - ε)) * (K * Sing n * (X : ℝ) ^ (ε / 2)) := by
      apply mul_le_mul_of_nonneg_right _ hbudget
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hscale (by norm_num)
    _ = _ := by
      calc
        _ = 32 * K * Sing n * ((X : ℝ) ^ (1 - ε) * (X : ℝ) ^ (ε / 2)) := by ring
        _ = _ := by rw [← Real.rpow_add hX₀, show 1 - ε + ε / 2 = 1 - ε / 2 by ring]

end LeanLab.LPZ2007
