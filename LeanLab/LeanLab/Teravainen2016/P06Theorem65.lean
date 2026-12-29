/-
Teräväinen, arXiv:1611.08585v2, Theorem 6.5, pages 22 to 29.
The two sieve bounds use a common local factor and the gap in display 6.1.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06Hypotheses
import LeanLab.Teravainen2016.DecompF10414
import LeanLab.Teravainen2016.SieveSupportIdentity
import LeanLab.Teravainen2016.P06Theorem65Leaves_t358
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

/-- Indices of the sifted sum in displays 6.2 and 6.3. -/
noncomputable def sieve65Sifted (K b : ℤ) (X : ℕ) (z : ℝ) : Finset ℕ :=
  (win X).filter (fun n : ℕ =>
    0 < K * n + b ∧ (K * n + b).toNat.Prime ∧
      ∀ p : ℕ, p.Prime → p % 4 = 3 → 3 < p → (p : ℝ) < z → ¬ (p : ℤ) ∣ K * n + b - 1)

/-- The shared coefficient four times A times C sub four minus one on page 25. -/
noncomputable def sieve65Coefficient : ℝ :=
  let A := Real.sqrt (∏' p : ℕ, if p.Prime ∧ p % 4 = 3 then 1 - 1 / (p : ℝ) ^ 2 else 1) /
    (2 * Real.sqrt 2)
  let C := ∏' p : ℕ, if p.Prime ∧ p % 4 = 3 then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  4 * A * C

/-- The common local factor on the left of display 6.12, using the totient product. -/
noncomputable def sieve65Local (K : ℤ) : ℝ :=
  (K : ℝ) / (K.natAbs.totient : ℝ) *
    ∏ p ∈ K.natAbs.primeFactors.filter (fun p => p % 4 = 3),
      (1 - 1 / ((p : ℝ) - 1))⁻¹

/-- The lower-sieve integral in displays 6.1 and 6.5. -/
noncomputable def sieve65I₁ (ρ₂ σ : ℝ) : ℝ :=
  1 / (2 * Real.sqrt ρ₂) * ∫ t in (1 : ℝ)..(ρ₂ * σ), 1 / Real.sqrt (t * (t - 1))

/-- The upper-sieve integral in displays 6.1 and 6.11. -/
noncomputable def sieve65I₂ (ρ₁ σ : ℝ) : ℝ :=
  1 / (2 * ρ₁) * ∫ t in (2 : ℝ)..σ, Real.log (t - 1) / (t * Real.sqrt (1 - t / σ))

/-- Buchstab partition in displays 6.2 and 6.3 on pages 23 to 24.
The small-cutoff mass splits into the switching loss and the good mass. -/
theorem sieve65_buchstab_identity {K b : ℤ} {X : ℕ} {σ : ℝ}
    (hAmen : Amenable K b) (hb : 0 ≤ b) (hbK : b < K) (hX2 : 2 ≤ X) (hσlo : 3 < σ)
    (ω : ℕ → ℝ) :
    let small := sieve65Sifted K b X ((X : ℝ) ^ (1 / σ))
    let large := sieve65Sifted K b X (Real.sqrt (3 * (K : ℝ) * X))
    (∑ n ∈ small \ large, ω n) + (∑ n ∈ (win X).filter (fun n : ℕ => Good (K * n + b)), ω n) =
      ∑ n ∈ small, ω n := by
  have hXreal : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hKreal : (1 : ℝ) ≤ K := by exact_mod_cast hAmen.1
  have hσpos : 0 < σ := by linarith
  have hz : (X : ℝ) ^ (1 / σ) ≤ Real.sqrt (3 * (K : ℝ) * X) := by
    calc
      (X : ℝ) ^ (1 / σ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hXreal
          ((div_le_div_iff₀ hσpos (by norm_num)).2 (by linarith))
      _ = Real.sqrt (X : ℝ) := (Real.sqrt_eq_rpow _).symm
      _ ≤ Real.sqrt (3 * (K : ℝ) * X) := Real.sqrt_le_sqrt (by
        calc
          (X : ℝ) = 1 * X := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg X))
  let small := sieve65Sifted K b X ((X : ℝ) ^ (1 / σ))
  let large := sieve65Sifted K b X (Real.sqrt (3 * (K : ℝ) * X))
  have hSub : large ⊆ small := by
    intro n hn
    obtain ⟨hn, hnpos, hnprime, hnSift⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hn, hnpos, hnprime,
      fun p hp hp4 hp3 hpz => hnSift p hp hp4 hp3 (hpz.trans_le hz)⟩
  have hSplit := Finset.sum_sdiff hSub (f := ω)
  have hGood := good_weighted_sieve_identity hAmen hb hbK hX2 ω
  change (∑ n ∈ (win X).filter (fun n : ℕ => Good (K * n + b)), ω n) =
    (∑ n ∈ large, ω n) at hGood
  change (∑ n ∈ small \ large, ω n) +
    (∑ n ∈ (win X).filter (fun n : ℕ => Good (K * n + b)), ω n) =
      ∑ n ∈ small, ω n
  rw [hGood]
  exact hSplit

/-- The two products defining the common coefficient on page 25 are positive.
Each factor is positive and the deficits have a summable inverse-square majorant. -/
theorem leaf_P06_theorem65_coefficient : 0 < sieve65Coefficient := by
  have hProduct (r : ℝ) (hr : r ≤ 1) :
      0 < ∏' p : ℕ, if p.Prime ∧ p % 4 = 3 then 1 - 1 / ((p : ℝ) - r) ^ 2 else 1 := by
    let u (p : ℕ) : ℝ := if p.Prime ∧ p % 4 = 3 then 1 / ((p : ℝ) - r) ^ 2 else 0
    have hPrimeLower {p : ℕ} (hp : p.Prime ∧ p % 4 = 3) : (3 : ℝ) ≤ p := by
      have hp2 := hp.1.two_le
      exact_mod_cast (show 3 ≤ p by omega)
    have hDenom {p : ℕ} (hp : p.Prime ∧ p % 4 = 3) : 1 < (p : ℝ) - r := by
      linarith [hPrimeLower hp]
    have hu0 (p : ℕ) : 0 ≤ u p := by
      dsimp only [u]
      split_ifs <;> positivity
    have hu1 (p : ℕ) : u p < 1 := by
      dsimp only [u]
      split_ifs with hp
      · rw [div_lt_iff₀ (pow_pos (zero_lt_one.trans (hDenom hp)) _), one_mul]
        nlinarith only [hDenom hp, sq_nonneg ((p : ℝ) - r - 1)]
      · norm_num
    have hBound (p : ℕ) : u p ≤ 4 * (1 / (p : ℝ) ^ 2) := by
      dsimp only [u]
      split_ifs with hp
      · have hp0 : (0 : ℝ) < p := by linarith [hPrimeLower hp]
        have hHalf : (p : ℝ) ≤ 2 * ((p : ℝ) - r) := by linarith [hPrimeLower hp]
        have hsq := pow_le_pow_left₀ hp0.le hHalf 2
        rw [mul_one_div, div_le_div_iff₀ (pow_pos (zero_lt_one.trans (hDenom hp)) _)
          (pow_pos hp0 _)]
        nlinarith only [hsq]
      · positivity
    have hSumBase : Summable (fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    have hSum : Summable u := Summable.of_nonneg_of_le hu0 hBound (hSumBase.mul_left 4)
    have hLog : Summable (fun p => Real.log (1 - u p)) := by
      simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hSum.neg
    have hEq : (fun p : ℕ => if p.Prime ∧ p % 4 = 3 then 1 - 1 / ((p : ℝ) - r) ^ 2 else 1) =
        (fun p : ℕ => 1 - u p) := by
      funext p
      by_cases hp : p.Prime ∧ p % 4 = 3 <;> simp [u, hp]
    rw [hEq, ← Real.rexp_tsum_eq_tprod (fun p => sub_pos.mpr (hu1 p)) hLog]
    exact Real.exp_pos _
  have hA := hProduct 0 zero_le_one
  have hC := hProduct 1 le_rfl
  simp only [sub_zero] at hA
  unfold sieve65Coefficient
  positivity

/-- The local factor of display 6.12 bounds one hundredth of the singular product,
as used on page 29. The factors agree except at the prime three. -/
theorem leaf_P06_theorem65_local {K b : ℤ} (hAmen : Amenable K b) :
    singularS K b ≤ 100 * sieve65Local K := by
  let S := K.natAbs.primeFactors
  let base (p : ℕ) : ℝ := (1 - 1 / (p : ℝ))⁻¹
  let extra (p : ℕ) : ℝ := (1 - 1 / ((p : ℝ) - 1))⁻¹
  have hK : 0 < K := zero_lt_one.trans_le hAmen.1
  have hKcast : (K.natAbs : ℤ) = K := Int.natAbs_of_nonneg hK.le
  have hp1 {p : ℕ} (hp : p ∈ S) : (1 : ℝ) < p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hBase {p : ℕ} (hp : p ∈ S) : 0 < 1 - (p : ℝ)⁻¹ := by
    rw [← one_div, sub_pos, div_lt_one (zero_lt_one.trans (hp1 hp))]
    exact hp1 hp
  have hRatio : (K : ℝ) / (K.natAbs.totient : ℝ) = ∏ p ∈ S, base p := by
    have hKR : (K.natAbs : ℝ) = K := by
      simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hKcast
    have hEuler : (K.natAbs.totient : ℝ) = K.natAbs *
        ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
      simpa only [S, Rat.cast_natCast, Rat.cast_mul, Rat.cast_one, Rat.cast_prod, Rat.cast_sub,
        Rat.cast_inv] using congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors K.natAbs)
    have hPositive : 0 < ∏ p ∈ S, (1 - (p : ℝ)⁻¹) :=
      prod_pos fun p hp => hBase hp
    have hKR0 : (K.natAbs : ℝ) ≠ 0 := by
      rw [hKR]
      exact_mod_cast hK.ne'
    simp only [base, one_div]
    rw [← hKR, hEuler, Finset.prod_inv_distrib]
    field_simp
  have hLocal : sieve65Local K = ∏ p ∈ S, base p * (if p % 4 = 3 then extra p else 1) := by
    change (K : ℝ) / (K.natAbs.totient : ℝ) *
      (∏ p ∈ S.filter (fun p => p % 4 = 3), extra p) = _
    rw [hRatio, Finset.prod_filter, Finset.prod_mul_distrib]
  have hSL : singularS K b = ∏ p ∈ S, SingularLower1122d.gLoc p := by
    unfold singularS
    apply prod_congr rfl
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd : (p : ℤ) ∣ K := by
      rw [← hKcast]
      exact_mod_cast Nat.dvd_of_mem_primeFactors hp
    apply SingularLower1122d.singularLocal_eq hpp hpd
    · intro hb
      have hu := hAmen.2.2.1.isUnit_of_dvd' hb hpd
      rw [Int.isUnit_iff] at hu
      have hp2 := hpp.two_le
      omega
    · exact fun h4 h3 => hAmen.2.2.2.1 p hpp h4 h3 hpd
  have hLe : singularS K b ≤ sieve65Local K := by
    rw [hSL, hLocal]
    apply Finset.prod_le_prod₀
    · intro p hp
      unfold SingularLower1122d.gLoc
      split_ifs with h4 h3
      · norm_num
      · apply inv_nonneg.mpr
        have hp2 : (2 : ℝ) < p := by exact_mod_cast (show 2 < p by omega)
        rw [sub_nonneg, div_le_one (by positivity)]
        exact hp2.le
      · simpa [one_div] using inv_nonneg.mpr (hBase hp).le
    · intro p hp
      unfold SingularLower1122d.gLoc
      by_cases h4 : p % 4 = 3
      · by_cases h3 : p = 3
        · subst p
          norm_num [base, extra]
        · simp only [h4, h3, ite_true, ite_false, base, extra]
          have hp0 : (0 : ℝ) < p := zero_lt_one.trans (hp1 hp)
          have hpm1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hp1 hp))
          rw [← mul_inv]
          have he : (1 - 2 / (p : ℝ)) =
              (1 - 1 / (p : ℝ)) * (1 - 1 / ((p : ℝ) - 1)) := by
            field_simp
            ring
          rw [he]
      · simp [h4, base]
  have hNonneg : 0 ≤ sieve65Local K :=
    (leaf_display71_dyad_singularS_nonnegative K b).trans hLe
  linarith only [hLe, hNonneg]

/-- LEAF. CONDITIONAL. Published lower estimate in display 6.5, pages 24 to 25.
The coefficient tolerance is uniform for a modulus bounded by a fixed power of the logarithm. -/
theorem leaf_P06_theorem65_lower (ρ₂ σ : ℝ) (hρlo : 1 / 3 < ρ₂) (hρhi : ρ₂ < 1 / 2)
    (hσlo : 3 < σ) (hσhi : σ < 4) (A : ℕ) (Cst η : ℝ) (hη : 0 < η) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ K b : ℤ,
      Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ A →
      ∀ ω : ℕ → ℝ, (∀ n, 0 ≤ ω n) →
      HypSem K b X (fun n => (ω n : ℂ)) ρ₂ σ
        (Cst * (∑ n ∈ win X, ω n) / Real.log X ^ 100) →
      (sieve65Coefficient * sieve65I₁ ρ₂ σ - η) * sieve65Local K * (∑ n ∈ win X, ω n) ≤
        Real.log X ^ ((3 : ℝ) / 2) *
          (∑ n ∈ sieve65Sifted K b X ((X : ℝ) ^ (1 / σ)), ω n) := by
  have hρpos : 0 < ρ₂ := by linarith
  have hσpos : 0 < σ := by linarith
  have hsgt1 : 1 < ρ₂ * σ := by nlinarith
  have hIraw : 0 < ∫ t in (1 : ℝ)..(ρ₂ * σ), 1 / Real.sqrt (t * (t - 1)) :=
    sieve65_I1_raw_pos_t358 hsgt1
  let Iraw := ∫ t in (1 : ℝ)..(ρ₂ * σ), 1 / Real.sqrt (t * (t - 1))
  let γ := Real.eulerMascheroniConstant
  let c1 := Real.sqrt (Real.exp γ / (Real.pi * (ρ₂ * σ))) * Iraw
  let c2 := 2 * sieve65A_t358 * sieve65C4m1_t358
  let cScale := Real.sqrt (Real.pi * Real.exp (-γ) * σ)
  have hc1pos : 0 < c1 := by
    dsimp only [c1]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hexp : 0 < Real.exp γ := Real.exp_pos γ
    exact mul_pos (Real.sqrt_pos.mpr (div_pos hexp (mul_pos hpi (by linarith)))) hIraw
  have hc2pos : 0 < c2 := by
    dsimp only [c2]
    exact mul_pos (mul_pos (by norm_num) sieve65_A_pos_t358) sieve65_C4m1_pos_t358
  have hcScalePos : 0 < cScale := by
    dsimp only [cScale]
    exact Real.sqrt_pos.mpr (mul_pos (mul_pos Real.pi_pos (Real.exp_pos (-γ))) hσpos)
  have hMainEq : c2 * c1 * cScale = sieve65Coefficient * sieve65I₁ ρ₂ σ := by
    have hsqrt : Real.sqrt (Real.exp γ / (Real.pi * (ρ₂ * σ))) *
        Real.sqrt (Real.pi * Real.exp (-γ) * σ) = 1 / Real.sqrt ρ₂ := by
      rw [← Real.sqrt_mul (by positivity)]
      have harg : Real.exp γ / (Real.pi * (ρ₂ * σ)) * (Real.pi * Real.exp (-γ) * σ) = 1 / ρ₂ := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hexp : Real.exp γ * Real.exp (-γ) = 1 := by rw [← Real.exp_add]; simp
        calc
          Real.exp γ / (Real.pi * (ρ₂ * σ)) * (Real.pi * Real.exp (-γ) * σ)
              = (Real.exp γ * Real.exp (-γ)) * (Real.pi * σ) / (Real.pi * σ * ρ₂) := by ring
          _ = 1 * (Real.pi * σ) / (Real.pi * σ * ρ₂) := by rw [hexp]
          _ = 1 / ρ₂ := by field_simp [hpi, hρpos.ne', hσpos.ne']
      rw [harg, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hcoef : sieve65Coefficient = 2 * c2 := by
      change 4 * sieve65A_t358 * sieve65C4m1_t358 = 2 * (2 * sieve65A_t358 * sieve65C4m1_t358)
      ring
    unfold sieve65I₁
    rw [hcoef]
    dsimp only [c1, cScale, Iraw]
    calc
      c2 * (Real.sqrt (Real.exp γ / (Real.pi * (ρ₂ * σ))) * Iraw) *
          Real.sqrt (Real.pi * Real.exp (-γ) * σ)
          = c2 * (Real.sqrt (Real.exp γ / (Real.pi * (ρ₂ * σ))) *
              Real.sqrt (Real.pi * Real.exp (-γ) * σ)) * Iraw := by ring
      _ = c2 * (1 / Real.sqrt ρ₂) * Iraw := by rw [hsqrt]
      _ = 2 * c2 * (1 / (2 * Real.sqrt ρ₂) * Iraw) := by ring
  let ε₁ := min (c1 / 2) (η / (6 * (c2 * cScale + 1)))
  let ε₂ := min (c2 / 2) (η / (6 * (c1 * cScale + 1)))
  let ε₃ := min (1 / 2 : ℝ) (η / (6 * (c2 * c1 * cScale + 1)))
  have hε₁ : 0 < ε₁ := lt_min (by positivity) (by positivity)
  have hε₂ : 0 < ε₂ := lt_min (by positivity) (by positivity)
  have hε₃ : 0 < ε₃ := lt_min (by norm_num) (by positivity)
  have hε₁_le : ε₁ ≤ c1 / 2 := min_le_left _ _
  have hε₂_le : ε₂ ≤ c2 / 2 := min_le_left _ _
  have hε₃_le : ε₃ ≤ 1 / 2 := min_le_left _ _
  have hMargin : sieve65Coefficient * sieve65I₁ ρ₂ σ - η / 2 ≤
      (1 - ε₃) * (c2 - ε₂) * (c1 - ε₁) * cScale := by
    have h1 : ε₁ * (c2 * cScale) ≤ η / 6 := by
      have h := min_le_right (c1 / 2) (η / (6 * (c2 * cScale + 1)))
      have hden : 0 < 6 * (c2 * cScale + 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_right h (mul_nonneg hc2pos.le hcScalePos.le)
      have hle : η / (6 * (c2 * cScale + 1)) * (c2 * cScale) ≤ η / 6 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num)]
        nlinarith
      exact hmul.trans hle
    have h2 : ε₂ * (c1 * cScale) ≤ η / 6 := by
      have h := min_le_right (c2 / 2) (η / (6 * (c1 * cScale + 1)))
      have hden : 0 < 6 * (c1 * cScale + 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_right h (mul_nonneg hc1pos.le hcScalePos.le)
      have hle : η / (6 * (c1 * cScale + 1)) * (c1 * cScale) ≤ η / 6 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num)]
        nlinarith
      exact hmul.trans hle
    have h3 : ε₃ * (c2 * c1 * cScale) ≤ η / 6 := by
      have h := min_le_right (1 / 2 : ℝ) (η / (6 * (c2 * c1 * cScale + 1)))
      have hden : 0 < 6 * (c2 * c1 * cScale + 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_right h (by positivity)
      have hle : η / (6 * (c2 * c1 * cScale + 1)) * (c2 * c1 * cScale) ≤ η / 6 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num)]
        nlinarith
      exact hmul.trans hle
    have hprod : (c2 - ε₂) * (c1 - ε₁) * cScale ≥ c2 * c1 * cScale - ε₁ * (c2 * cScale) -
        ε₂ * (c1 * cScale) := by
      have hnn : 0 ≤ ε₁ * ε₂ * cScale := by positivity
      nlinarith
    have hprod2 : (1 - ε₃) * ((c2 - ε₂) * (c1 - ε₁) * cScale) ≥
        (c2 - ε₂) * (c1 - ε₁) * cScale - ε₃ * (c2 * c1 * cScale) := by
      have hle : (c2 - ε₂) * (c1 - ε₁) * cScale ≤ c2 * c1 * cScale := by
        have hc1' : 0 ≤ c1 - ε₁ := by linarith
        have hc2' : 0 ≤ c2 - ε₂ := by linarith
        have hmul := mul_le_mul (show c2 - ε₂ ≤ c2 by linarith) (show c1 - ε₁ ≤ c1 by linarith)
          hc1' hc2pos.le
        exact mul_le_mul_of_nonneg_right hmul hcScalePos.le
      nlinarith
    rw [← hMainEq]
    linarith
  obtain ⟨X₁, hSieve⟩ := leaf_P06_theorem65_lower_sieve_t358 ρ₂ σ hρlo hρhi hσlo hσhi A ε₁ hε₁
  obtain ⟨Z₀, hZ₀2, hVSem⟩ := leaf_P06_theorem65_lower_vsem_t358 ε₂ hε₂
  obtain ⟨X₂, hX₂2, hLogW⟩ := leaf_P06_theorem65_lower_log_weight_t358 A ε₃ hε₃
  obtain ⟨X₃, hX₃3, hKltZ⟩ := eventually_log_pow_lt_rpow_t358 A (div_pos zero_lt_one hσpos)
  obtain ⟨X₄, hX₄3, hLog98⟩ := eventually_const_le_log_pow_t358 (2 * |Cst| / η)
  let XZ : ℕ := max 3 (Nat.ceil (Z₀ ^ σ))
  refine ⟨max (max X₁ X₂) (max (max X₃ X₄) XZ), ?_⟩
  intro X hX K b hAmen hb hbK hKlog ω hω hHyp
  have hX₁ : X₁ ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX₂ : X₂ ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX₃ : X₃ ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hX))
  have hX₄ : X₄ ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hX))
  have hXZ : XZ ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hX3 : 3 ≤ X := (le_max_left 3 _).trans hXZ
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXgt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlogPos : 0 < Real.log (X : ℝ) := Real.log_pos hXgt1
  have hlogGe1 : 1 ≤ Real.log (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    have hexp : Real.exp 1 ≤ (X : ℝ) := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp
  let z := (X : ℝ) ^ (1 / σ)
  have hZ₀_le_z : Z₀ ≤ z := by
    have hZ₀pos : 0 < Z₀ := by linarith
    have hceil : Z₀ ^ σ ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 3 _).trans hXZ)
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hZ₀pos.le σ) hceil (by positivity : (0 : ℝ) ≤ 1 / σ)
    rw [← Real.rpow_mul hZ₀pos.le, mul_one_div_cancel hσpos.ne', Real.rpow_one] at hr
    exact hr
  have hKz : (K : ℝ) < z := hKlog.trans_lt (hKltZ X hX₃)
  have hS := hSieve X hX₁ K b hAmen hb hbK hKlog ω hω
  have hV := hVSem z hZ₀_le_z
  have hLW := hLogW X hX₂ K hAmen.1 hKlog ω hω
  have hFac := sieve65VSem_factor_t358 hAmen.1 hKz
  have hLoc1 : 1 ≤ sieve65Local K := sieve65Local_ge_one_t358 hAmen.1
  have hLocPos : 0 < sieve65Local K := by linarith
  let mass := ∑ n ∈ win X, ω n
  have hMass0 : 0 ≤ mass := sum_nonneg fun n _ => hω n
  have hlog32 : Real.log (X : ℝ) ^ ((3 : ℝ) / 2) = Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ)) := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hlogPos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hlogz : Real.log z = Real.log (X : ℝ) / σ := by
    dsimp only [z]
    rw [Real.log_rpow hXpos, one_div, div_eq_inv_mul]
  have hsqrtz : Real.sqrt (Real.pi * Real.exp (-γ) / Real.log z) =
      cScale / Real.sqrt (Real.log (X : ℝ)) := by
    rw [hlogz, div_div_eq_mul_div, Real.sqrt_div (by positivity)]
  have hErrBound : Real.log (X : ℝ) ^ ((3 : ℝ) / 2) *
      (∑ d ∈ (range (⌊(X : ℝ) ^ ρ₂⌋₊ + 1)).filter (fun d : ℕ =>
          SemilinearSupport false ((X : ℝ) ^ ρ₂) ((X : ℝ) ^ (1 / σ)) d ∧ IsCoprime (d : ℤ) K),
        ‖discSem K b X (fun n => (ω n : ℂ)) d‖) ≤
      (η / 2) * sieve65Local K * mass := by
    have hHyp' : (∑ d ∈ (range (⌊(X : ℝ) ^ ρ₂⌋₊ + 1)).filter (fun d : ℕ =>
        SemilinearSupport false ((X : ℝ) ^ ρ₂) ((X : ℝ) ^ (1 / σ)) d ∧ IsCoprime (d : ℤ) K),
      ‖discSem K b X (fun n => (ω n : ℂ)) d‖) ≤ |Cst| * mass / Real.log X ^ 100 := by
      refine hHyp.trans ?_
      apply div_le_div_of_nonneg_right _ (pow_nonneg hlogPos.le 100)
      exact mul_le_mul_of_nonneg_right (le_abs_self Cst) hMass0
    have hL98 := hLog98 X hX₄
    have hsqrtLe : Real.sqrt (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) := by
      rw [Real.sqrt_le_iff]
      exact ⟨hlogPos.le, by nlinarith⟩
    have hPow100 : Real.log (X : ℝ) ^ ((3 : ℝ) / 2) * (|Cst| * mass / Real.log X ^ 100) ≤
        (η / 2) * mass := by
      rw [hlog32]
      have hdiv : Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ)) *
          (|Cst| * mass / Real.log X ^ 100) ≤
          Real.log (X : ℝ) * Real.log (X : ℝ) * (|Cst| * mass / Real.log X ^ 100) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hsqrtLe hlogPos.le
      refine hdiv.trans ?_
      have hsimp : Real.log (X : ℝ) * Real.log (X : ℝ) * (|Cst| * mass / Real.log X ^ 100) =
          (|Cst| / Real.log X ^ (98 : ℕ)) * mass := by
        have hne : Real.log (X : ℝ) ≠ 0 := hlogPos.ne'
        field_simp [hne]
        ring
      rw [hsimp]
      apply mul_le_mul_of_nonneg_right _ hMass0
      rw [div_le_iff₀ (pow_pos hlogPos 98)]
      have hη' : 2 * |Cst| ≤ η * Real.log (X : ℝ) ^ (98 : ℕ) := (div_le_iff₀ hη).mp hL98
      linarith
    have hmul := mul_le_mul_of_nonneg_left hHyp' (Real.rpow_nonneg hlogPos.le _)
    refine (hmul.trans hPow100).trans ?_
    have hη2 : 0 ≤ (η / 2) * mass := by positivity
    nlinarith
  have hMainLower : ((1 - ε₃) * (c2 - ε₂) * (c1 - ε₁) * cScale) * sieve65Local K * mass ≤
      Real.log (X : ℝ) ^ ((3 : ℝ) / 2) *
        (((K : ℝ) / (K.natAbs.totient : ℝ)) *
          (∑ n ∈ win X, ω n / Real.log ((K : ℝ) * n)) *
          sieve65VSem_t358 K z * (c1 - ε₁)) := by
    have hc1' : 0 ≤ c1 - ε₁ := by linarith
    have hc2' : 0 ≤ c2 - ε₂ := by linarith
    have hε3' : 0 ≤ 1 - ε₃ := by linarith
    have hRearr : ((K : ℝ) / (K.natAbs.totient : ℝ)) *
        (∑ n ∈ win X, ω n / Real.log ((K : ℝ) * n)) *
        sieve65VSem_t358 K z * (c1 - ε₁) =
        sieve65Local K * sieve65VSemFull_t358 z *
          (∑ n ∈ win X, ω n / Real.log ((K : ℝ) * n)) * (c1 - ε₁) := by
      have hFac' : ((K : ℝ) / (K.natAbs.totient : ℝ)) * sieve65VSem_t358 K z =
          sieve65Local K * sieve65VSemFull_t358 z := hFac
      calc
        ((K : ℝ) / (K.natAbs.totient : ℝ)) *
            (∑ n ∈ win X, ω n / Real.log ((K : ℝ) * n)) *
            sieve65VSem_t358 K z * (c1 - ε₁)
            = (((K : ℝ) / (K.natAbs.totient : ℝ)) * sieve65VSem_t358 K z) *
                (∑ n ∈ win X, ω n / Real.log ((K : ℝ) * n)) * (c1 - ε₁) := by ring
        _ = sieve65Local K * sieve65VSemFull_t358 z *
              (∑ n ∈ win X, ω n / Real.log ((K : ℝ) * n)) * (c1 - ε₁) := by rw [hFac']
    rw [hRearr]
    have hstep1 : sieve65Local K * ((c2 - ε₂) * (cScale / Real.sqrt (Real.log (X : ℝ)))) *
        ((1 - ε₃) / Real.log (X : ℝ) * mass) * (c1 - ε₁) ≤
        sieve65Local K * sieve65VSemFull_t358 z *
          (∑ n ∈ win X, ω n / Real.log ((K : ℝ) * n)) * (c1 - ε₁) := by
      rw [← hsqrtz]
      apply mul_le_mul_of_nonneg_right _ hc1'
      apply mul_le_mul _ hLW (mul_nonneg (div_nonneg hε3' hlogPos.le) hMass0) (by
        have hVpos : 0 ≤ sieve65VSemFull_t358 z :=
          le_trans (mul_nonneg hc2' (Real.sqrt_nonneg _)) hV
        exact mul_nonneg hLocPos.le hVpos)
      exact mul_le_mul_of_nonneg_left hV hLocPos.le
    have hmul := mul_le_mul_of_nonneg_left hstep1 (Real.rpow_nonneg hlogPos.le _)
    refine le_trans ?_ hmul
    rw [hlog32]
    have hne1 : Real.log (X : ℝ) ≠ 0 := hlogPos.ne'
    have hne2 : Real.sqrt (Real.log (X : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlogPos).ne'
    apply le_of_eq
    field_simp [hne1, hne2]
    ring
  have hS' := mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg hlogPos.le _)
  rw [mul_sub] at hS'
  change Real.log (X : ℝ) ^ ((3 : ℝ) / 2) *
      (((K : ℝ) / (K.natAbs.totient : ℝ)) *
        (∑ n ∈ win X, ω n / Real.log ((K : ℝ) * n)) *
        sieve65VSem_t358 K z * (c1 - ε₁)) -
    Real.log (X : ℝ) ^ ((3 : ℝ) / 2) *
      (∑ d ∈ (range (⌊(X : ℝ) ^ ρ₂⌋₊ + 1)).filter (fun d : ℕ =>
          SemilinearSupport false ((X : ℝ) ^ ρ₂) ((X : ℝ) ^ (1 / σ)) d ∧ IsCoprime (d : ℤ) K),
        ‖discSem K b X (fun n => (ω n : ℂ)) d‖) ≤
    Real.log (X : ℝ) ^ ((3 : ℝ) / 2) *
      (∑ n ∈ sieve65Sifted K b X ((X : ℝ) ^ (1 / σ)), ω n) at hS'
  have hMarginMul : (sieve65Coefficient * sieve65I₁ ρ₂ σ - η / 2) * sieve65Local K * mass ≤
      ((1 - ε₃) * (c2 - ε₂) * (c1 - ε₁) * cScale) * sieve65Local K * mass :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMargin hLocPos.le) hMass0
  have hSub : (sieve65Coefficient * sieve65I₁ ρ₂ σ - η) * sieve65Local K * mass =
      (sieve65Coefficient * sieve65I₁ ρ₂ σ - η / 2) * sieve65Local K * mass -
        (η / 2) * sieve65Local K * mass := by ring
  rw [hSub]
  linarith

/-- LEAF. CONDITIONAL. Published upper estimate after switching in displays 6.11 and 6.12, pages 25 to 29.
Positive mass relative to the bound on the weight absorbs the power-saving error. The loss is
the difference between the two nested sifted sets of display 6.3. -/
theorem leaf_P06_theorem65_upper (ρ₁ σ : ℝ) (hρlo : 1 / 3 < ρ₁) (hρhi : ρ₁ < 1 / 2)
    (hσlo : 3 < σ) (hσhi : σ < 4) (A : ℕ) (Cst ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ K b : ℤ,
      Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ A →
      ∀ (M : ℝ) (ω : ℕ → ℝ), (∀ n, 0 ≤ ω n) → (∀ n, ω n ≤ M) →
      ε * M * X ≤ (∑ n ∈ win X, ω n) →
      (∀ g : ℕ → ℂ, ConvType X σ g → HypLin K b X (fun n => (ω n : ℂ)) ρ₁ g
        (Cst * (∑ n ∈ win X, ω n) / Real.log X ^ 100)) →
      Real.log X ^ ((3 : ℝ) / 2) *
        (∑ n ∈ sieve65Sifted K b X ((X : ℝ) ^ (1 / σ)) \
            sieve65Sifted K b X (Real.sqrt (3 * (K : ℝ) * X)), ω n) ≤
        (sieve65Coefficient * sieve65I₂ ρ₁ σ + η) * sieve65Local K * (∑ n ∈ win X, ω n) := by
  have hρpos : 0 < ρ₁ := by linarith
  have hσ2 : 2 ≤ σ := by linarith
  let Iraw := ∫ t in (2 : ℝ)..σ, Real.log (t - 1) / (t * Real.sqrt (1 - t / σ))
  have hIraw0 : 0 ≤ Iraw := sieve65_I2_raw_nonneg_t358 hσ2
  have hApos : 0 < sieve65A_t358 := sieve65_A_pos_t358
  have hC41pos : 0 < sieve65C41_t358 := sieve65_C41_pos_t358
  have hC4m1pos : 0 < sieve65C4m1_t358 := sieve65_C4m1_pos_t358
  let η₁ := min (1 : ℝ) (η / (2 * (1 + sieve65C4m1_t358 * sieve65A_t358 * (1 / 2) * Iraw + 1)))
  let η₂ := η / (2 * ((4 / ρ₁ + 1) * sieve65C41_t358 * sieve65C4m1_t358 * (1 / 2) * Iraw + 1))
  have hη₁ : 0 < η₁ := lt_min zero_lt_one (by positivity)
  have hη₂ : 0 < η₂ := by dsimp only [η₂]; positivity
  have hη₁_le1 : η₁ ≤ 1 := min_le_left _ _
  have hCoeffBound :
      (4 / ρ₁ + η₁) * sieve65C41_t358 * sieve65C4m1_t358 *
        (sieve65A_t358 / sieve65C41_t358 + η₂) * ((1 / 2 : ℝ) * Iraw) + η₁ ≤
      sieve65Coefficient * sieve65I₂ ρ₁ σ + η := by
    have hExpand :
        (4 / ρ₁ + η₁) * sieve65C41_t358 * sieve65C4m1_t358 *
          (sieve65A_t358 / sieve65C41_t358 + η₂) * ((1 / 2 : ℝ) * Iraw) + η₁ =
        sieve65Coefficient * sieve65I₂ ρ₁ σ +
          η₁ * (1 + sieve65C4m1_t358 * sieve65A_t358 * (1 / 2) * Iraw) +
          η₂ * ((4 / ρ₁ + η₁) * sieve65C41_t358 * sieve65C4m1_t358 * (1 / 2) * Iraw) := by
      have hC41ne : sieve65C41_t358 ≠ 0 := hC41pos.ne'
      change (4 / ρ₁ + η₁) * sieve65C41_t358 * sieve65C4m1_t358 *
          (sieve65A_t358 / sieve65C41_t358 + η₂) * ((1 / 2 : ℝ) * Iraw) + η₁ =
        (4 * sieve65A_t358 * sieve65C4m1_t358) * (1 / (2 * ρ₁) * Iraw) +
          η₁ * (1 + sieve65C4m1_t358 * sieve65A_t358 * (1 / 2) * Iraw) +
          η₂ * ((4 / ρ₁ + η₁) * sieve65C41_t358 * sieve65C4m1_t358 * (1 / 2) * Iraw)
      field_simp [hC41ne, hρpos.ne']
      ring
    rw [hExpand]
    have h1 : η₁ * (1 + sieve65C4m1_t358 * sieve65A_t358 * (1 / 2) * Iraw) ≤ η / 2 := by
      have h := min_le_right (1 : ℝ)
        (η / (2 * (1 + sieve65C4m1_t358 * sieve65A_t358 * (1 / 2) * Iraw + 1)))
      have hden : 0 < 2 * (1 + sieve65C4m1_t358 * sieve65A_t358 * (1 / 2) * Iraw + 1) := by
        positivity
      have hmul := mul_le_mul_of_nonneg_right h (by positivity :
        0 ≤ 1 + sieve65C4m1_t358 * sieve65A_t358 * (1 / 2) * Iraw)
      refine hmul.trans ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num)]
      nlinarith
    have h2 : η₂ * ((4 / ρ₁ + η₁) * sieve65C41_t358 * sieve65C4m1_t358 * (1 / 2) * Iraw) ≤
        η / 2 := by
      have hle : (4 / ρ₁ + η₁) * sieve65C41_t358 * sieve65C4m1_t358 * (1 / 2) * Iraw ≤
          (4 / ρ₁ + 1) * sieve65C41_t358 * sieve65C4m1_t358 * (1 / 2) * Iraw := by
        have hnn : 0 ≤ sieve65C41_t358 * sieve65C4m1_t358 * (1 / 2) * Iraw := by positivity
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hle hη₂.le
      refine hmul.trans ?_
      dsimp only [η₂]
      have hden : 0 < 2 * ((4 / ρ₁ + 1) * sieve65C41_t358 * sieve65C4m1_t358 * (1 / 2) * Iraw + 1) := by
        positivity
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num)]
      nlinarith
    linarith
  obtain ⟨X₁, hSwitch⟩ := leaf_P06_theorem65_upper_switch_t358 σ hσlo hσhi A
  obtain ⟨X₂, hSieve⟩ := leaf_P06_theorem65_upper_sieve_t358 ρ₁ σ hρlo hρhi hσlo hσhi A Cst ε η₁ hε hη₁
  obtain ⟨X₃, hLsum⟩ := leaf_P06_theorem65_upper_lsum_t358 σ hσlo hσhi A η₂ hη₂
  refine ⟨max 2 (max X₁ (max X₂ X₃)), ?_⟩
  intro X hX K b hAmen hb hbK hKlog M ω hω hωM hMass hLin
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hX₁ : X₁ ≤ X := (le_max_left _ _).trans ((le_max_right 2 _).trans hX)
  have hX₂ : X₂ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right 2 _).trans hX))
  have hX₃ : X₃ ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right 2 _).trans hX))
  have hXgt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlogPos : 0 < Real.log (X : ℝ) := Real.log_pos hXgt1
  have hlog32 : Real.log (X : ℝ) ^ ((3 : ℝ) / 2) = Real.log (X : ℝ) * Real.sqrt (Real.log (X : ℝ)) := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hlogPos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hSw := hSwitch X hX₁ K b hAmen hb hbK hKlog ω hω
  have hSv := hSieve X hX₂ K b hAmen hb hbK hKlog M ω hω hωM hMass hLin
  have hLs := hLsum X hX₃ K b hAmen hb hbK hKlog
  have hLocEq : sieve65UpperLocal_t358 K b = sieve65Local K :=
    leaf_P06_theorem65_upper_local_t358 hAmen
  have hLocPos : 0 < sieve65Local K := by
    have := sieve65Local_ge_one_t358 hAmen.1
    linarith
  let mass := ∑ n ∈ win X, ω n
  have hMass0 : 0 ≤ mass := sum_nonneg fun n _ => hω n
  have hStep1 : (∑ n ∈ sieve65Sifted K b X ((X : ℝ) ^ (1 / σ)) \
      sieve65Sifted K b X (Real.sqrt (3 * (K : ℝ) * X)), ω n) ≤
      ((4 / ρ₁ + η₁) * sieve65C41_t358 * sieve65C4m1_t358 / Real.log X) *
        (((sieve65A_t358 / sieve65C41_t358 + η₂) / Real.sqrt (Real.log X)) *
          ((1 / 2 : ℝ) * Iraw) * sieve65Local K) * mass +
      η₁ * sieve65Local K * mass / Real.log X ^ ((3 : ℝ) / 2) := by
    refine (hSw.trans hSv).trans ?_
    rw [mul_assoc ((4 / ρ₁ + η₁) * sieve65C41_t358 * sieve65C4m1_t358 / Real.log X)]
    gcongr
    rw [← hLocEq]
    exact hLs
  have hMul := mul_le_mul_of_nonneg_left hStep1 (Real.rpow_nonneg hlogPos.le _)
  refine hMul.trans ?_
  have hSimplify : Real.log (X : ℝ) ^ ((3 : ℝ) / 2) *
      (((4 / ρ₁ + η₁) * sieve65C41_t358 * sieve65C4m1_t358 / Real.log X) *
        (((sieve65A_t358 / sieve65C41_t358 + η₂) / Real.sqrt (Real.log X)) *
          ((1 / 2 : ℝ) * Iraw) * sieve65Local K) * mass +
      η₁ * sieve65Local K * mass / Real.log X ^ ((3 : ℝ) / 2)) =
      ((4 / ρ₁ + η₁) * sieve65C41_t358 * sieve65C4m1_t358 *
        (sieve65A_t358 / sieve65C41_t358 + η₂) * ((1 / 2 : ℝ) * Iraw) + η₁) *
        sieve65Local K * mass := by
    have hne1 : Real.log (X : ℝ) ≠ 0 := hlogPos.ne'
    have hne2 : Real.sqrt (Real.log (X : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlogPos).ne'
    rw [hlog32]
    field_simp [hne1, hne2]
    ring
  rw [hSimplify]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeffBound hLocPos.le) hMass0

/-- CONDITIONAL on the coefficient, local factor comparison and the two sieve estimates.
Subtract the switching loss and apply the strict gap in display 6.1. -/
theorem theorem65_of_sieve_bounds
    (hCoefficient : type_of% @leaf_P06_theorem65_coefficient)
    (hLocal : type_of% @leaf_P06_theorem65_local)
    (hLower : type_of% @leaf_P06_theorem65_lower)
    (hUpper : type_of% @leaf_P06_theorem65_upper) : Theorem65 := by
  let η : ℝ := sieve65Coefficient / (4 * (10 : ℝ) ^ 10)
  let δ : ℝ := sieve65Coefficient / (200 * (10 : ℝ) ^ 10)
  have hη : 0 < η := by dsimp [η]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro ρ₁ ρ₂ σ hρ₂lo hρ₂ρ₁ hρ₁hi hσlo hσhi hGap A Cst ε hε
  obtain ⟨XL, hLower⟩ := hLower ρ₂ σ hρ₂lo (hρ₂ρ₁.trans hρ₁hi) hσlo hσhi A Cst η hη
  obtain ⟨XU, hUpper⟩ := hUpper ρ₁ σ (hρ₂lo.trans hρ₂ρ₁) hρ₁hi hσlo hσhi A Cst ε η hε hη
  refine ⟨max 2 (max XL XU), ?_⟩
  intro X hX K b hAmen hb hbK hKlog M ω hω hωM hSem hLin
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hXL : XL ≤ X := (le_max_left _ _).trans ((le_max_right 2 _).trans hX)
  have hXU : XU ≤ X := (le_max_right _ _).trans ((le_max_right 2 _).trans hX)
  have hM : 0 ≤ M := (hω 0).trans (hωM 0)
  have hSing : 0 ≤ singularS K b := leaf_display71_dyad_singularS_nonnegative K b
  have hLocal' := hLocal hAmen
  have hLocal0 : 0 ≤ sieve65Local K := by linarith only [hSing, hLocal']
  let mass := ∑ n ∈ win X, ω n
  have hMass0 : 0 ≤ mass := sum_nonneg fun n _ => hω n
  let logWeight := Real.log X ^ ((3 : ℝ) / 2)
  have hLogWeight : 0 ≤ logWeight := Real.rpow_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))) _
  change δ * singularS K b * (mass - ε * M * X) ≤
    logWeight * (∑ n ∈ (win X).filter (fun n : ℕ => Good (K * n + b)), ω n)
  by_cases hMass : ε * M * X ≤ mass
  · have hL := hLower X hXL K b hAmen hb hbK hKlog ω hω hSem
    have hU := hUpper X hXU K b hAmen hb hbK hKlog M ω hω hωM hMass hLin
    have hGap' : sieve65I₂ ρ₁ σ + 1 / (10 : ℝ) ^ 10 ≤ sieve65I₁ ρ₂ σ := le_of_lt hGap
    have hGapMul := mul_le_mul_of_nonneg_left hGap' hCoefficient.le
    have hMargin : 100 * δ ≤
        (sieve65Coefficient * sieve65I₁ ρ₂ σ - η) -
          (sieve65Coefficient * sieve65I₂ ρ₁ σ + η) := by
      have hConst : 100 * δ + 2 * η = sieve65Coefficient * (1 / (10 : ℝ) ^ 10) := by
        dsimp only [δ, η]
        ring
      linarith only [hGapMul, hConst]
    let small := sieve65Sifted K b X ((X : ℝ) ^ (1 / σ))
    let large := sieve65Sifted K b X (Real.sqrt (3 * (K : ℝ) * X))
    have hSplit := sieve65_buchstab_identity hAmen hb hbK hX2 hσlo ω
    change (∑ n ∈ small \ large, ω n) +
      (∑ n ∈ (win X).filter (fun n : ℕ => Good (K * n + b)), ω n) =
        ∑ n ∈ small, ω n at hSplit
    calc
      _ ≤ δ * singularS K b * mass :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (mul_nonneg hδ.le hSing)
      _ ≤ (100 * δ) * sieve65Local K * mass := by
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLocal' hδ.le) hMass0
        linarith only [h]
      _ ≤ ((sieve65Coefficient * sieve65I₁ ρ₂ σ - η) -
          (sieve65Coefficient * sieve65I₂ ρ₁ σ + η)) * sieve65Local K * mass :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMargin hLocal0) hMass0
      _ ≤ logWeight * (∑ n ∈ small, ω n) - logWeight * (∑ n ∈ small \ large, ω n) := by
        rw [sub_mul, sub_mul]
        exact sub_le_sub hL hU
      _ = _ := by
        rw [← mul_sub]
        congr 1
        linarith only [hSplit]
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hδ.le hSing)
      (sub_nonpos.mpr (le_of_not_ge hMass))).trans
        (mul_nonneg hLogWeight (sum_nonneg fun n _ => hω n))

end P06
end LeanLab.Teravainen2016
