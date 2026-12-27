/-
Teräväinen, arXiv:1611.08585v2, Theorem 6.5, pages 22 to 29.
The two sieve bounds use a common local factor and the gap in display 6.1.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06Hypotheses
import LeanLab.Teravainen2016.DecompF10414
import LeanLab.Teravainen2016.SieveSupportIdentity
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
  sorry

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
  sorry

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
