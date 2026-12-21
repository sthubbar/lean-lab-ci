import LeanLab.ExceptionalSet.SPLIT_short_sums_exceptional1129

namespace LeanLab.ExceptionalSet.UpJ200.DeuringHeilbronnSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula
theorem ks1129_ph_simple_exceptional_zero1129 : ∃ b : ℝ, 0 < b ∧ ∀ T : ℝ, 2 ≤ T →
    ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      (r : ℝ) ≤ T → χ ≠ 1 → 1 - b / Real.log T ≤ β → β < 1 →
      χ.LFunction (β : ℂ) = 0 → mult χ (β : ℂ) = 1 := by
  obtain ⟨b, hb, hpage⟩ := page_one_zero_nonprincipal
  refine ⟨b, hb, ?_⟩
  intro T hT r hr0 χ β hr hχ hβ hβ1 hzero
  have := hr0
  have hlT : 0 < Real.log T := Real.log_pos (by linarith)
  have h1 := hpage T hT r χ hχ hr {(β : ℂ)} (by
    intro ρ hρ
    rw [mem_singleton] at hρ
    subst hρ
    refine ⟨hzero, ?_, ?_⟩
    · simpa using hβ
    · simp only [Complex.ofReal_im, abs_zero]
      linarith)
  rw [sum_singleton] at h1
  have hne : (β : ℂ) ≠ 1 := by
    intro h
    have : β = 1 := by exact_mod_cast h
    linarith
  exact le_antisymm h1 (asm_one_le_mult χ hzero hne)


end LeanLab.ExceptionalSet.UpJ200.DeuringHeilbronnSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
theorem ks1129_zf_to_lambda1129 {c K LB LX σ : ℝ} (hc : 0 < c) (hK : 0 < K) (hLB0 : 0 < LB)
    (hLX : 0 < LX) (hLB : LB ≤ K * LX) (h : σ ≤ 1 - c / LB) : c / K ≤ (1 - σ) * LX := by
  have h3 : c / (K * LX) ≤ c / LB := div_le_div_of_nonneg_left hc.le hLB0 hLB
  have h4 : c / (K * LX) * LX = c / K := by field_simp
  have h5 : c / (K * LX) * LX ≤ (1 - σ) * LX :=
    mul_le_mul_of_nonneg_right (by linarith) hLX.le
  linarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
theorem ks1129_lemma_ii_of_principal1129
    (hprin : (∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m), 2 ≤ m → ∀ ρ : ℂ, ρ ≠ 1 →
      (1 : DirichletCharacter ℂ m).LFunction ρ = 0 →
        ρ.re ≤ 1 - c / Real.log (m * (1 + |ρ.im|)))) :
    let LemmaII_1129 : Prop := (∃ c₀ c₈ : ℝ, 0 < c₀ ∧ 0 < c₈ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          c₈ ≤ (1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|)));
    LemmaII_1129 := by
  intro LemmaII_1129
  obtain ⟨c, c', hc, hc', hzf⟩ := zero_free_region_real
  obtain ⟨K, hK, hBt⟩ := page_log_Bt_le
  obtain ⟨cp, hcp, hprin⟩ := hprin
  refine ⟨c / K, min (c / K) cp, by positivity, lt_min (by positivity) hcp, ?_⟩
  intro m hm0 χ₁ χ β₁ hβ hβ1 hχ₁ hquad hz hχ ρ₀ _ hne hf
  have := hm0
  have hm2 : 2 ≤ m := by
    by_contra h
    have h1 : m = 1 := by
      have := NeZero.ne m
      omega
    subst h1
    rw [Nat.cast_one, Real.log_one, div_zero, sub_zero] at hβ
    linarith
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hlm0 : 0 < Real.log m := Real.log_pos (by linarith)
  have hδ : 0 < 1 - β₁ := by linarith
  -- `X = m (1 + |γ₀|)`
  have hX : (m : ℝ) ≤ m * (1 + |ρ₀.im|) :=
    le_mul_of_one_le_right (by linarith) (by linarith [abs_nonneg ρ₀.im])
  have hX2 : (2 : ℝ) ≤ m * (1 + |ρ₀.im|) := hm2'.trans hX
  have hLX : 0 < Real.log (m * (1 + |ρ₀.im|)) := Real.log_pos (by linarith)
  have hγX : |ρ₀.im| ≤ m * (1 + |ρ₀.im|) := by
    have h1 : 1 * (1 + |ρ₀.im|) ≤ (m : ℝ) * (1 + |ρ₀.im|) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith [abs_nonneg ρ₀.im])
    linarith
  have hLB : Real.log (Bt m ρ₀.im) ≤ K * Real.log (m * (1 + |ρ₀.im|)) :=
    hBt (q := m) hX2 hX hγX
  have hLB0 : 0 < Real.log (Bt m ρ₀.im) := Real.log_pos (one_lt_Bt _)
  -- `β₁` lies in the exceptional box
  have hB0 : Real.log (Bt m 0) ≤ K * Real.log m :=
    hBt (q := m) (T := m) (t := 0) hm2' le_rfl (by rw [abs_zero]; linarith)
  have hB00 : 0 < Real.log (Bt m 0) := Real.log_pos (one_lt_Bt 0)
  have hbox : 1 - c / Real.log (Bt m 0) ≤ ((β₁ : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    have h2 : c / (K * Real.log m) ≤ c / Real.log (Bt m 0) :=
      div_le_div_of_nonneg_left hc.le hB00 hB0
    have h3 : c / K / Real.log m = c / (K * Real.log m) := by field_simp
    linarith
  have hboxim : |((β₁ : ℝ) : ℂ).im| ≤ c' / Real.log (Bt m 0) := by
    rw [Complex.ofReal_im, abs_zero]
    exact div_nonneg hc'.le hB00.le
  have hre' : (ρ₀ + ((1 - β₁ : ℝ) : ℂ)).re = ρ₀.re + (1 - β₁) := by
    rw [Complex.add_re, Complex.ofReal_re]
  have him' : (ρ₀ + ((1 - β₁ : ℝ) : ℂ)).im = ρ₀.im := by
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
  rcases mul_eq_zero.1 hf with h1 | h2
  · rcases (hzf m χ hχ).1 ρ₀ h1 with h | ⟨hre, him, -, -⟩
    · exact (min_le_left _ _).trans (ks1129_zf_to_lambda1129 hc hK hLB0 hLX hLB h)
    · exact absurd ((hzf m χ hχ).2 χ₁ hχ₁ ρ₀ β₁ h1 hz hre him hbox hboxim).2 hne
  · by_cases hp : χ * χ₁ = 1
    · rw [hp] at h2
      have hne1 : ρ₀ + ((1 - β₁ : ℝ) : ℂ) ≠ 1 := by
        intro h
        apply hne
        have h' := eq_sub_of_add_eq h
        rw [h']
        push_cast
        ring
      have h := hprin m hm0 hm2 _ hne1 h2
      rw [hre', him'] at h
      have h3 : 0 < cp / Real.log (m * (1 + |ρ₀.im|)) := by positivity
      have h4 : cp / Real.log (m * (1 + |ρ₀.im|)) * Real.log (m * (1 + |ρ₀.im|)) = cp :=
        div_mul_cancel₀ _ hLX.ne'
      have h5 : cp / Real.log (m * (1 + |ρ₀.im|)) * Real.log (m * (1 + |ρ₀.im|)) ≤
          (1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|)) :=
        mul_le_mul_of_nonneg_right (by linarith) hLX.le
      exact (min_le_right _ _).trans (by linarith)
    · rcases (hzf m (χ * χ₁) hp).1 _ h2 with h | ⟨hre, him, -, -⟩
      · rw [hre', him'] at h
        have h' : ρ₀.re ≤ 1 - c / Real.log (Bt m ρ₀.im) := by linarith
        exact (min_le_left _ _).trans (ks1129_zf_to_lambda1129 hc hK hLB0 hLX hLB h')
      · have h3 := ((hzf m (χ * χ₁) hp).2 χ₁ hχ₁ _ β₁ h2 hz hre him hbox hboxim).1
        have h4 : χ * χ₁ * χ₁ = χ₁ * χ₁ := by rw [h3]
        rw [mul_assoc, hquad, mul_one] at h4
        exact absurd h4 hχ


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.Task672
open Real
theorem ks1129_realZeroGapHalf672 : ∃ c : ℝ, 0 < c ∧ ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r),
      χ ≠ 1 → χ ^ 2 = 1 → ∀ β : ℝ, β ≤ 1 → χ.LFunction β = 0 →
        c * (r : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 - β := by
  obtain ⟨c, hc, hgap⟩ := LeanLab.PNTPort.DirichletZF.siegel_zero (1 / 2) (by norm_num)
  refine ⟨c * (8 : ℝ) ^ (-(1 / 2 : ℝ)), by positivity, ?_⟩
  intro r hr χ hχ hreal β hβ hz
  letI : NeZero r := hr
  have hrpos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  haveI : NeZero (8 * r) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne r)⟩
  let hd : r ∣ 8 * r := Nat.dvd_mul_left r 8
  have hzlift : (DirichletCharacter.changeLevel hd χ).LFunction β = 0 := by
    rw [DirichletCharacter.LFunction_changeLevel hd χ (Or.inl hχ), hz, zero_mul]
  have hb := hgap (8 * r) (by omega) (DirichletCharacter.changeLevel hd χ)
    (LeanLab.PNTPort.DirichletZF.lift_ne_one hd hχ)
    (LeanLab.PNTPort.DirichletZF.lift_sq hd hreal) β hβ hzlift
  have hfactor : ((8 * r : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) =
      (8 : ℝ) ^ (-(1 / 2 : ℝ)) * (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
    push_cast
    exact Real.mul_rpow (by norm_num) (Nat.cast_nonneg r)
  rw [hfactor] at hb
  nlinarith


end LeanLab.ExceptionalSet.Task672

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
theorem ks1129_page_real_zero_lower1129 : ∃ c₅ : ℝ, 0 < c₅ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ : DirichletCharacter ℂ m) (β : ℝ),
      χ ≠ 1 → β < 1 → χ.LFunction (β : ℂ) = 0 → c₅ / (m : ℝ) ≤ 1 - β := by
  obtain ⟨c, hc, hcx⟩ := zero_free_complex
  obtain ⟨K, hK, hBt⟩ := page_log_Bt_le
  obtain ⟨cr, hcr, hreal⟩ := LeanLab.ExceptionalSet.Task672.ks1129_realZeroGapHalf672
  refine ⟨min cr (c / K), lt_min hcr (by positivity), ?_⟩
  intro m hm0 χ β hχ hβ1 hz
  have := hm0
  have hm2 : 2 ≤ m := by
    by_contra h
    have h1 : m = 1 := by
      have := NeZero.ne m
      omega
    subst h1
    exact hχ (level_one χ)
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hm0' : (0 : ℝ) < m := by linarith
  by_cases h2 : χ ^ 2 = 1
  · have h1 := hreal m hm0 χ hχ h2 β hβ1.le hz
    have h3 : (m : ℝ) ^ (-(1 : ℝ)) ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_neg_one] at h3
    have h4 : min cr (c / K) / (m : ℝ) ≤ cr * (m : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (inv_nonneg.2 hm0'.le)
    have h5 : cr * (m : ℝ)⁻¹ ≤ cr * (m : ℝ) ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left h3 hcr.le
    linarith
  · have h1 := hcx m χ h2 (β : ℂ) hz
    rw [Complex.ofReal_re, Complex.ofReal_im] at h1
    have hlm0 : 0 < Real.log m := Real.log_pos (by linarith)
    have hB : Real.log (Bt m 0) ≤ K * Real.log m :=
      hBt (q := m) (T := m) (t := 0) hm2' le_rfl (by rw [abs_zero]; linarith)
    have hB0 : 0 < Real.log (Bt m 0) := Real.log_pos (one_lt_Bt 0)
    have hlm : Real.log m ≤ m := (Real.log_le_sub_one_of_pos hm0').trans (by linarith)
    have hB' : Real.log (Bt m 0) ≤ K * m := hB.trans (mul_le_mul_of_nonneg_left hlm hK.le)
    have h3 : c / (K * m) ≤ c / Real.log (Bt m 0) :=
      div_le_div_of_nonneg_left hc.le hB0 hB'
    have h4 : min cr (c / K) / (m : ℝ) ≤ c / K / m :=
      div_le_div_of_nonneg_right (min_le_right _ _) hm0'.le
    have h5 : c / K / m = c / (K * m) := by field_simp
    linarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
theorem ks1129_euler_factor_zero_re1129 {p : ℕ} (hp : 2 ≤ p) {s : ℂ}
    (h : (1 : ℂ) - (p : ℂ) ^ (-s) = 0) : s.re = 0 := by
  have h1 : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.1 h).symm
  have h2 : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s).re :=
    Complex.norm_natCast_cpow_of_pos (by omega) _
  rw [h1, norm_one, Complex.neg_re] at h2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := Real.one_lt_rpow hp1 (by linarith : 0 < -s.re)
    linarith
  · have := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith : -s.re < 0)
    linarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129
open Real DirichletCharacter
open LeanLab.Linnik.ExplicitFormula
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
theorem ks1129_euler_factor_zero_re1129 {p : ℕ} (hp : 2 ≤ p) {s : ℂ}
    (h : (1 : ℂ) - (p : ℂ) ^ (-s) = 0) : s.re = 0 := by
  have h1 : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.1 h).symm
  have h2 : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s).re :=
    Complex.norm_natCast_cpow_of_pos (by omega) _
  rw [h1, norm_one, Complex.neg_re] at h2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := Real.one_lt_rpow hp1 (by linarith : 0 < -s.re)
    linarith
  · have := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith : -s.re < 0)
    linarith


end LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129

namespace LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129
open Real DirichletCharacter
open LeanLab.Linnik.ExplicitFormula
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
theorem ks1129_principal_zero_free1129 : ∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m), 2 ≤ m → ∀ ρ : ℂ, ρ ≠ 1 →
      (1 : DirichletCharacter ℂ m).LFunction ρ = 0 →
        ρ.re ≤ 1 - c / Real.log (m * (1 + |ρ.im|)) := by
  obtain ⟨b, hb, hbox⟩ := page_zeta_box
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min b (Real.log 2), lt_min hb hl2, ?_⟩
  intro m hm0 hm2 ρ hρ1 hz
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have habs : 0 ≤ |ρ.im| := abs_nonneg _
  set X : ℝ := m * (1 + |ρ.im|) with hX
  have hX2 : 2 ≤ X := by nlinarith
  have hlX : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
  have hlX0 : 0 < Real.log X := lt_of_lt_of_le hl2 hlX
  have h := LFunctionTrivChar_eq_mul_riemannZeta (N := m) hρ1
  rw [LFunctionTrivChar] at h
  rw [h] at hz
  rcases mul_eq_zero.1 hz with hprod | hzeta
  · -- a zero of an Euler factor: real part `0`
    obtain ⟨p, hp, hp0⟩ := Finset.prod_eq_zero_iff.1 hprod
    have hre : ρ.re = 0 :=
      ks1129_euler_factor_zero_re1129 (Nat.prime_of_mem_primeFactors hp).two_le hp0
    have : min b (Real.log 2) / Real.log X ≤ 1 :=
      (div_le_one hlX0).2 ((min_le_right _ _).trans hlX)
    rw [hre]; linarith
  · -- a zero of `ζ`: outside the box of height `T = max 2 |Im ρ|`
    set T : ℝ := max 2 |ρ.im| with hT
    have hT2 : 2 ≤ T := le_max_left _ _
    have hTX : T ≤ X := max_le hX2 (by nlinarith)
    have hlT0 : 0 < Real.log T := Real.log_pos (by linarith)
    have hlTX : Real.log T ≤ Real.log X := Real.log_le_log (by linarith) hTX
    have hlt : ρ.re < 1 - b / Real.log T := by
      by_contra hcon
      exact hbox hT2 ρ (not_lt.1 hcon) (le_max_right _ _) hzeta
    have h1 : min b (Real.log 2) / Real.log X ≤ b / Real.log X :=
      div_le_div_of_nonneg_right (min_le_left _ _) hlX0.le
    have h2 : b / Real.log X ≤ b / Real.log T :=
      div_le_div_of_nonneg_left hb.le hlT0 hlTX
    linarith


end LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
theorem ks1129_log_compare1129 {E m U U' : ℝ} (hE : 0 ≤ E) (hm : (1 + 2 * E) ^ 2 ≤ m)
    (hU : 1 ≤ U) (hU' : 1 ≤ U') (h : |U' - U| ≤ E * (1 / 2 * Real.log (m * U))) : Real.log (m * U') ≤ 2 * Real.log (m * U) ∧ Real.log (m * U) ≤ 2 * Real.log (m * U') := by
  have hm1 : (1 : ℝ) ≤ m := by nlinarith
  have hX : (1 : ℝ) ≤ m * U := by nlinarith
  have hX' : (1 : ℝ) ≤ m * U' := by nlinarith
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor
  · have hs0 : 0 ≤ Real.sqrt (m * U) := Real.sqrt_nonneg _
    have hss : Real.sqrt (m * U) ^ 2 = m * U := Real.sq_sqrt (by linarith)
    have hs : 1 + 2 * E ≤ Real.sqrt (m * U) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    have hlog : Real.log (m * U) ≤ 2 * (Real.sqrt (m * U) - 1) := by
      have h3 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : (0:ℝ) < m * U))
      rw [Real.log_sqrt (by linarith)] at h3
      linarith
    have hU'le : U' ≤ U + E * (Real.sqrt (m * U) - 1) := by nlinarith
    have key : m * U' ≤ (m * U) ^ 2 := by
      have a1 : m * U' ≤ m * U + m * (E * (Real.sqrt (m * U) - 1)) := by nlinarith
      have a2 : m * (E * (Real.sqrt (m * U) - 1)) ≤ (m * U) * (E * Real.sqrt (m * U)) := by
        have b1 : E * (Real.sqrt (m * U) - 1) ≤ E * Real.sqrt (m * U) := by nlinarith
        have b2 : 0 ≤ E * Real.sqrt (m * U) := by positivity
        have b3 : m ≤ m * U := by nlinarith
        have b4 : 0 ≤ E * (Real.sqrt (m * U) - 1) := by nlinarith
        nlinarith
      have a3 : 1 + E * Real.sqrt (m * U) ≤ m * U := by nlinarith
      nlinarith
    have := Real.log_le_log (by linarith : (0:ℝ) < m * U') key
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  · have key : m * U ≤ (m * U') ^ 2 := by
      by_contra hcon
      rw [not_le] at hcon
      have hUgt : m * U' ^ 2 < U := by
        have : m * (m * U' ^ 2) < m * U := by nlinarith
        exact lt_of_mul_lt_mul_left this (by linarith)
      have hmU : m < U := by nlinarith
      set u := Real.sqrt U with hu
      have hu0 : 0 ≤ u := Real.sqrt_nonneg _
      have huu : u ^ 2 = U := Real.sq_sqrt (by linarith)
      have hupos : 0 < u := Real.sqrt_pos.2 (by linarith)
      have hlogu : Real.log U ≤ 2 * (u - 1) := by
        have h3 := Real.log_le_sub_one_of_pos hupos
        rw [hu, Real.log_sqrt (by linarith)] at h3
        rw [hu]
        linarith
      have hL : Real.log (m * U) ≤ 2 * Real.log U := by
        have := Real.log_le_log (by linarith : (0:ℝ) < m * U)
          (by nlinarith : m * U ≤ U ^ 2)
        rwa [Real.log_pow, Nat.cast_ofNat] at this
      have hU'u : U' < u := by
        by_contra h'
        rw [not_lt] at h'
        nlinarith
      have hUle : U ≤ U' + E * (2 * (u - 1)) := by nlinarith
      have hu1 : 1 + 2 * E < u := by
        by_contra h'
        rw [not_lt] at h'
        nlinarith
      nlinarith
    have := Real.log_le_log (by linarith : (0:ℝ) < m * U) key
    rwa [Real.log_pow, Nat.cast_ofNat] at this


end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
theorem ks1129_display63_of_pieces1129
    (hi : (∀ (α : ℝ) (hα : 1 < α) (m : ℕ) [NeZero m]
    (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) (hβ1 : β₁ < 1) (hχ₁ : χ₁ ≠ 1)
    (hquad : χ₁ * χ₁ = 1) (hz : χ₁.LFunction (β₁ : ℂ) = 0) (hχ : χ ≠ 1)
    (ρ₀ : ℂ) (hre : 1 / 2 ≤ ρ₀.re) (hne : ρ₀ ≠ (β₁ : ℂ))
    (hf : χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0), ∃ ρ' : ℂ, ρ' ≠ (β₁ : ℂ) ∧
      χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 ∧
      ρ₀.re ≤ ρ'.re ∧
      |ρ'.im - ρ₀.im| ≤
        Real.exp (5 * α) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) ∧
      ∀ s : ℂ, ρ'.re + 1 / (α * Real.log (m * (1 + |ρ₀.im|))) ≤ s.re → s.re ≤ 2 →
        |s.im - ρ'.im| ≤ Real.exp (4 * α) → s ≠ (β₁ : ℂ) →
        χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) ≠ 0))
    (h36 : (let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
∃ α c₀ a b c K : ℝ,
    1 < α ∧ 0 < c₀ ∧ 12 ≤ a ∧ a ≤ b ∧ 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          ∀ ρ' : ℂ, ρ' ≠ (β₁ : ℂ) →
            χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 →
            ρ₀.re ≤ ρ'.re →
            |ρ'.im - ρ₀.im| ≤
              Real.exp (5 * α) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) →
            (∀ s : ℂ, ρ'.re + 1 / (α * Real.log (m * (1 + |ρ₀.im|))) ≤ s.re → s.re ≤ 2 →
              |s.im - ρ'.im| ≤ Real.exp (4 * α) → s ≠ (β₁ : ℂ) →
              χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) ≠ 0) →
            ρ'.re ≤ 1 ∧
            Real.exp (-(c * ((1 - ρ'.re) * Real.log (m * (1 + |ρ'.im|))))) <
              primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ'.im|)))) :
    let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
    let Display63_1129 : Prop := (∃ c₀ a b c K : ℝ,
    0 < c₀ ∧ 12 ≤ a ∧ a ≤ b ∧ 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          ∃ ρ' : ℂ,
            χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 ∧
            ρ₀.re ≤ ρ'.re ∧ ρ'.re ≤ 1 ∧
            Real.log (m * (1 + |ρ'.im|)) ≤ 2 * Real.log (m * (1 + |ρ₀.im|)) ∧
            Real.log (m * (1 + |ρ₀.im|)) ≤ 2 * Real.log (m * (1 + |ρ'.im|)) ∧
            Real.exp (-(c * ((1 - ρ'.re) * Real.log (m * (1 + |ρ'.im|))))) <
              primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ'.im|)));
    Display63_1129 := by
  intro primePowSum1129 Display63_1129
  obtain ⟨α, c₀, a, b, c, K, hα, hc₀, ha, hab, hc, h⟩ := h36
  refine ⟨c₀, a, b, c, max K ((1 + 2 * Real.exp (5 * α)) ^ 2), hc₀, ha, hab, hc, ?_⟩
  intro m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hquad hz hχ ρ₀ hre hne hf
  obtain ⟨ρ', hne', hf', hβ', hγ, hfree⟩ :=
    hi α hα m χ₁ χ β₁ hβ1 hχ₁ hquad hz hχ ρ₀ hre hne hf
  obtain ⟨hle1, hS⟩ := h m hm0 χ₁ χ β₁ ((le_max_left _ _).trans hK) hβ hβ1 hχ₁ hquad hz hχ
    ρ₀ hre hne hf ρ' hne' hf' hβ' hγ hfree
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hL : 0 ≤ Real.log (m * (1 + |ρ₀.im|)) :=
    Real.log_nonneg (by nlinarith [abs_nonneg ρ₀.im])
  have hE : 0 ≤ Real.exp (5 * α) := (Real.exp_pos _).le
  have hcmp : |(1 + |ρ'.im|) - (1 + |ρ₀.im|)| ≤
      Real.exp (5 * α) * (1 / 2 * Real.log (m * (1 + |ρ₀.im|))) := by
    have e1 : |(1 + |ρ'.im|) - (1 + |ρ₀.im|)| ≤ |ρ'.im - ρ₀.im| := by
      have := abs_abs_sub_abs_le_abs_sub ρ'.im ρ₀.im
      simpa using this
    have e2 : (1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|)) ≤
        1 / 2 * Real.log (m * (1 + |ρ₀.im|)) :=
      mul_le_mul_of_nonneg_right (by linarith) hL
    exact e1.trans (hγ.trans (mul_le_mul_of_nonneg_left e2 hE))
  obtain ⟨h1, h2⟩ := ks1129_log_compare1129 hE ((le_max_right _ _).trans hK)
    (by linarith [abs_nonneg ρ₀.im]) (by linarith [abs_nonneg ρ'.im]) hcmp
  exact ⟨ρ', hf', hβ', hle1, h1, h2, hS⟩


end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
theorem ks1129_primePowSum_mono1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) {δ a b X X' : ℝ}
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : 0 < X) (hX' : 0 < X')
    (h1 : Real.log X' ≤ 2 * Real.log X) (h2 : Real.log X ≤ 2 * Real.log X') :
    let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
    primePowSum1129 χ₁ δ a b X' ≤ primePowSum1129 χ₁ δ (a / 2) (2 * b) X := by
  intro primePowSum1129
  unfold primePowSum1129
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    refine ⟨⟨le_trans (Nat.ceil_mono ?_) hn.1.1, le_trans hn.1.2 (Nat.floor_mono ?_)⟩, hn.2⟩
    · rw [Real.rpow_def_of_pos hX, Real.rpow_def_of_pos hX']
      apply Real.exp_le_exp.2
      nlinarith
    · rw [Real.rpow_def_of_pos hX, Real.rpow_def_of_pos hX']
      apply Real.exp_le_exp.2
      nlinarith
  · intro n hn _
    rw [Finset.mem_filter] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.2.one_lt.le
    have hn0 : (0 : ℝ) < n := by linarith
    have hpow : (n : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hpow0 : 0 ≤ (n : ℝ) ^ (-δ) := Real.rpow_nonneg hn0.le _
    have hre : |(χ₁ ((n : ℕ) : ZMod m)).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ₁ _)
    have hlow : -1 ≤ (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ) := by
      have := (abs_le.1 hre).1
      nlinarith
    exact div_nonneg (by linarith) hn0.le


end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
theorem ks1129_display64_of_display63_1129 :
    let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
    ∀ {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m)
    {δ₁ a b c β₀ β' γ₀ γ' : ℝ} (hδ : 0 ≤ δ₁) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hβ : β₀ ≤ β') (hβ1 : β' ≤ 1)
    (h1 : Real.log (m * (1 + |γ'|)) ≤ 2 * Real.log (m * (1 + |γ₀|)))
    (h2 : Real.log (m * (1 + |γ₀|)) ≤ 2 * Real.log (m * (1 + |γ'|)))
    (h63 : Real.exp (-(c * ((1 - β') * Real.log (m * (1 + |γ'|))))) <
      primePowSum1129 χ₁ δ₁ a b (m * (1 + |γ'|))), Real.exp (-(2 * c * ((1 - β₀) * Real.log (m * (1 + |γ₀|))))) <
      primePowSum1129 χ₁ δ₁ (a / 2) (2 * b) (m * (1 + |γ₀|)) := by
  intro primePowSum1129 m _inst1 χ₁ δ₁ a b c β₀ β' γ₀ γ' hδ ha hb hc hβ hβ1 h1 h2 h63
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hX : (1 : ℝ) ≤ m * (1 + |γ₀|) := by nlinarith [abs_nonneg γ₀]
  have hX' : (1 : ℝ) ≤ m * (1 + |γ'|) := by nlinarith [abs_nonneg γ']
  have hL : 0 ≤ Real.log (m * (1 + |γ₀|)) := Real.log_nonneg hX
  have hL' : 0 ≤ Real.log (m * (1 + |γ'|)) := Real.log_nonneg hX'
  have hmono := ks1129_primePowSum_mono1129 χ₁ hδ ha hb (by linarith : (0:ℝ) < m * (1 + |γ₀|))
    (by linarith : (0:ℝ) < m * (1 + |γ'|)) h1 h2
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le h63 hmono)
  apply Real.exp_le_exp.2
  have e1 : (1 - β') * Real.log (m * (1 + |γ'|)) ≤ (1 - β₀) * Real.log (m * (1 + |γ'|)) :=
    mul_le_mul_of_nonneg_right (by linarith) hL'
  have e2 : (1 - β₀) * Real.log (m * (1 + |γ'|)) ≤
      (1 - β₀) * (2 * Real.log (m * (1 + |γ₀|))) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  nlinarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
theorem ks1129_knapowski_display64_of_pieces1129 :
    let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
    let Display63_1129 : Prop := (∃ c₀ a b c K : ℝ,
    0 < c₀ ∧ 12 ≤ a ∧ a ≤ b ∧ 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          ∃ ρ' : ℂ,
            χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 ∧
            ρ₀.re ≤ ρ'.re ∧ ρ'.re ≤ 1 ∧
            Real.log (m * (1 + |ρ'.im|)) ≤ 2 * Real.log (m * (1 + |ρ₀.im|)) ∧
            Real.log (m * (1 + |ρ₀.im|)) ≤ 2 * Real.log (m * (1 + |ρ'.im|)) ∧
            Real.exp (-(c * ((1 - ρ'.re) * Real.log (m * (1 + |ρ'.im|))))) <
              primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ'.im|)));
    ∀ (h63 : Display63_1129), ∃ c₀ a b c K : ℝ,
    0 < c₀ ∧ 6 ≤ a ∧ a ≤ b ∧ 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          Real.exp (-(c * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))))) <
            primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ₀.im|)) := by
  intro primePowSum1129 Display63_1129 h63
  obtain ⟨c₀, a, b, c, K, hc₀, ha, hab, hc, h⟩ := h63
  refine ⟨c₀, a / 2, 2 * b, 2 * c, K, hc₀, by linarith, by linarith, by linarith, ?_⟩
  intro m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hquad hz hχ ρ₀ hre hne hf
  obtain ⟨ρ', -, hβ', hβ'1, h1, h2, hS⟩ := h m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hquad hz hχ ρ₀ hre hne hf
  exact ks1129_display64_of_display63_1129 χ₁ (by linarith) (by linarith) (by linarith) hc
    hβ' hβ'1 h1 h2 hS


end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
theorem ks1129_knapowski_display64_of_lemma_i_and_sections1129
    (hi : (∀ (α : ℝ) (hα : 1 < α) (m : ℕ) [NeZero m]
    (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) (hβ1 : β₁ < 1) (hχ₁ : χ₁ ≠ 1)
    (hquad : χ₁ * χ₁ = 1) (hz : χ₁.LFunction (β₁ : ℂ) = 0) (hχ : χ ≠ 1)
    (ρ₀ : ℂ) (hre : 1 / 2 ≤ ρ₀.re) (hne : ρ₀ ≠ (β₁ : ℂ))
    (hf : χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0), ∃ ρ' : ℂ, ρ' ≠ (β₁ : ℂ) ∧
      χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 ∧
      ρ₀.re ≤ ρ'.re ∧
      |ρ'.im - ρ₀.im| ≤
        Real.exp (5 * α) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) ∧
      ∀ s : ℂ, ρ'.re + 1 / (α * Real.log (m * (1 + |ρ₀.im|))) ≤ s.re → s.re ≤ 2 →
        |s.im - ρ'.im| ≤ Real.exp (4 * α) → s ≠ (β₁ : ℂ) →
        χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) ≠ 0))
    (h36 : (let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
∃ α c₀ a b c K : ℝ,
    1 < α ∧ 0 < c₀ ∧ 12 ≤ a ∧ a ≤ b ∧ 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          ∀ ρ' : ℂ, ρ' ≠ (β₁ : ℂ) →
            χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 →
            ρ₀.re ≤ ρ'.re →
            |ρ'.im - ρ₀.im| ≤
              Real.exp (5 * α) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) →
            (∀ s : ℂ, ρ'.re + 1 / (α * Real.log (m * (1 + |ρ₀.im|))) ≤ s.re → s.re ≤ 2 →
              |s.im - ρ'.im| ≤ Real.exp (4 * α) → s ≠ (β₁ : ℂ) →
              χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) ≠ 0) →
            ρ'.re ≤ 1 ∧
            Real.exp (-(c * ((1 - ρ'.re) * Real.log (m * (1 + |ρ'.im|))))) <
              primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ'.im|)))) :
    let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
    ∃ c₀ a b c K : ℝ,
    0 < c₀ ∧ 6 ≤ a ∧ a ≤ b ∧ 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          Real.exp (-(c * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))))) <
            primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ₀.im|)) := by
  intro primePowSum1129
  exact (
ks1129_knapowski_display64_of_pieces1129 (ks1129_display63_of_pieces1129 hi h36)


  )

end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiLemmaI1129
open Real DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
theorem ks1129_f_re_lt_one1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m)
    (β₁ : ℝ) (hβ1 : β₁ < 1) (hχ : χ ≠ 1) (s : ℂ)
    (hf : χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) = 0) : s.re < 1 := by
  by_contra h
  push_neg at h
  have h1 : χ.LFunction s ≠ 0 := LFunction_ne_zero_of_one_le_re χ (.inl hχ) h
  have hre : 1 ≤ (s + ((1 - β₁ : ℝ) : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]; linarith
  have hne1 : s + ((1 - β₁ : ℝ) : ℂ) ≠ 1 := by
    intro he
    have := congrArg Complex.re he
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at this
    linarith
  have h2 := LFunction_ne_zero_of_one_le_re (χ * χ₁) (.inr hne1) hre
  exact mul_ne_zero h1 h2 hf


end LeanLab.ExceptionalSet.UpJ200.KnapowskiLemmaI1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
theorem ks1129_f_re_lt_one1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m)
    (β₁ : ℝ) (hβ1 : β₁ < 1) (hχ : χ ≠ 1) (s : ℂ)
    (hf : χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) = 0) : s.re < 1 := by
  by_contra h
  push_neg at h
  have h1 : χ.LFunction s ≠ 0 := LFunction_ne_zero_of_one_le_re χ (.inl hχ) h
  have hre : 1 ≤ (s + ((1 - β₁ : ℝ) : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]; linarith
  have hne1 : s + ((1 - β₁ : ℝ) : ℂ) ≠ 1 := by
    intro he
    have := congrArg Complex.re he
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at this
    linarith
  have h2 := LFunction_ne_zero_of_one_le_re (χ * χ₁) (.inr hne1) hre
  exact mul_ne_zero h1 h2 hf


end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiLemmaI1129
open Real DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
theorem ks1129_knapowski_lemma_i1129 : ∀ (α : ℝ) (hα : 1 < α) (m : ℕ) [NeZero m]
    (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) (hβ1 : β₁ < 1) (hχ₁ : χ₁ ≠ 1)
    (hquad : χ₁ * χ₁ = 1) (hz : χ₁.LFunction (β₁ : ℂ) = 0) (hχ : χ ≠ 1)
    (ρ₀ : ℂ) (hre : 1 / 2 ≤ ρ₀.re) (hne : ρ₀ ≠ (β₁ : ℂ))
    (hf : χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0), ∃ ρ' : ℂ, ρ' ≠ (β₁ : ℂ) ∧
      χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 ∧
      ρ₀.re ≤ ρ'.re ∧
      |ρ'.im - ρ₀.im| ≤
        Real.exp (5 * α) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) ∧
      ∀ s : ℂ, ρ'.re + 1 / (α * Real.log (m * (1 + |ρ₀.im|))) ≤ s.re → s.re ≤ 2 →
        |s.im - ρ'.im| ≤ Real.exp (4 * α) → s ≠ (β₁ : ℂ) →
        χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) ≠ 0 := by
  intro α hα m _ χ₁ χ β₁ hβ1 hχ₁ _hquad _hz hχ ρ₀ _hre hne hf
  set L := Real.log (m * (1 + |ρ₀.im|)) with hLdef
  set f : ℂ → ℂ := fun s =>
    χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) with hfdef
  have hm2 : (2 : ℝ) ≤ m := by
    have hm1 : m ≠ 1 := by
      rintro rfl
      exact hχ₁ (DirichletCharacter.level_one χ₁)
    have : 2 ≤ m := by
      have := NeZero.ne m
      omega
    exact_mod_cast this
  have hLpos : 0 < L := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ 1 + |ρ₀.im| := by linarith [abs_nonneg ρ₀.im]
    nlinarith
  have hαpos : 0 < α := by linarith
  set δ := 1 / (α * L) with hδdef
  have hδpos : 0 < δ := by positivity
  set E := Real.exp (4 * α) with hEdef
  have hEpos : 0 < E := Real.exp_pos _
  have hβ0 : ρ₀.re < 1 := ks1129_f_re_lt_one1129 χ₁ χ β₁ hβ1 hχ ρ₀ hf
  set X := (1 - ρ₀.re) * α * L with hXdef
  have hXnn : 0 ≤ X := by
    have : 0 < 1 - ρ₀.re := by linarith
    positivity
  have hαE : α ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
  have h5 : Real.exp (5 * α) = Real.exp α * E := by
    rw [hEdef, ← Real.exp_add]; ring_nf
  by_contra H
  push_neg at H
  have step : ∀ n : ℕ, (n : ℝ) < X + 1 → ∃ ρ : ℂ, ρ ≠ (β₁ : ℂ) ∧
      χ.LFunction ρ * (χ * χ₁).LFunction (ρ + ((1 - β₁ : ℝ) : ℂ)) = 0 ∧
      ρ₀.re + n * δ ≤ ρ.re ∧ |ρ.im - ρ₀.im| ≤ n * E := by
    intro n
    induction n with
    | zero => intro _; exact ⟨ρ₀, hne, hf, by simp, by simp⟩
    | succ n ih =>
      intro hn
      push_cast at hn
      obtain ⟨ρ, hρne, hρf, hρre, hρim⟩ := ih (by linarith)
      have hnX : (n : ℝ) < X := by linarith
      have hshift : |ρ.im - ρ₀.im| ≤
          Real.exp (5 * α) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) := by
        refine hρim.trans ?_
        rw [h5, ← hLdef]
        have : (n : ℝ) * E ≤ X * E := by nlinarith
        refine this.trans ?_
        rw [hXdef]
        have h1 : 0 ≤ (1 - ρ₀.re) * L := by
          have : 0 < 1 - ρ₀.re := by linarith
          positivity
        have : (1 - ρ₀.re) * α * L * E = α * E * ((1 - ρ₀.re) * L) := by ring
        rw [this]
        have : Real.exp α * E * ((1 - ρ₀.re) * L) =
            (Real.exp α * E) * ((1 - ρ₀.re) * L) := by ring
        rw [this]
        apply mul_le_mul_of_nonneg_right _ h1
        exact mul_le_mul_of_nonneg_right hαE hEpos.le
      have hn0 : (0 : ℝ) ≤ n * δ := by positivity
      obtain ⟨s, hs1, _hs2, hs3, hs4, hs5⟩ :=
        H ρ hρne hρf (by linarith) hshift
      refine ⟨s, hs4, hs5, ?_, ?_⟩
      · have h' : ρ.re + δ ≤ s.re := hs1
        have : ρ₀.re + ((n : ℝ) + 1) * δ = ρ₀.re + n * δ + δ := by ring
        push_cast
        linarith
      · have h' : |s.im - ρ.im| ≤ E := hs3
        have := abs_sub_le s.im ρ.im ρ₀.im
        have : ((n : ℝ) + 1) * E = n * E + E := by ring
        push_cast
        linarith
  obtain ⟨ρ, _, hρf, hρre, _⟩ := step ⌈X⌉₊ (Nat.ceil_lt_add_one hXnn)
  have hc : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have hXδ : X * δ = 1 - ρ₀.re := by
    rw [hXdef, hδdef]; field_simp
  have : 1 ≤ ρ.re := by
    have : X * δ ≤ (⌈X⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right hc hδpos.le
    linarith
  have := ks1129_f_re_lt_one1129 χ₁ χ β₁ hβ1 hχ ρ hρf
  linarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiLemmaI1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
theorem ks1129_alpha_choice1129 {c₈ c₁₂ c₂₄ c₂₅ : ℝ} (h8 : 0 < c₈) (h12 : 0 < c₁₂)
    (h24 : 0 ≤ c₂₄) (h25 : 0 < c₂₅) : ∃ α : ℝ, 1 < α ∧ ∀ x : ℝ, c₈ ≤ x → ∀ r : ℕ, c₁₂ * x ≤ r →
      c₂₄ * x / α ^ r < Real.exp (-(c₂₅ * x)) / 2 := by
  set D := |Real.log (2 * c₂₄ + 1)| / c₈ with hD
  set L := (c₂₅ + 1 + D) / c₁₂ with hL
  have hD0 : 0 ≤ D := div_nonneg (abs_nonneg _) h8.le
  have hL0 : 0 < L := div_pos (by linarith) h12
  refine ⟨Real.exp L, by simpa using Real.exp_lt_exp.2 hL0, ?_⟩
  intro x hx r hr
  have hx0 : 0 < x := lt_of_lt_of_le h8 hx
  have hαr : Real.exp L ^ r = Real.exp (r * L) := (Real.exp_nat_mul L r).symm
  have hpos : 0 < Real.exp L ^ r := by positivity
  rw [div_lt_iff₀ hpos, hαr]
  have hrL : (c₂₅ + 1 + D) * x ≤ r * L := by
    have : (c₂₅ + 1 + D) * x = (c₁₂ * x) * L := by
      rw [hL]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right hr hL0.le
  have hDx : Real.log (2 * c₂₄ + 1) ≤ D * x := by
    have h1 : D * c₈ = |Real.log (2 * c₂₄ + 1)| := by rw [hD]; field_simp
    have h2 : D * c₈ ≤ D * x := mul_le_mul_of_nonneg_left hx hD0
    linarith [le_abs_self (Real.log (2 * c₂₄ + 1))]
  have hE1 : 2 * c₂₄ + 1 ≤ Real.exp (D * x) := by
    have := Real.exp_le_exp.2 hDx
    rwa [Real.exp_log (by linarith)] at this
  have hE2 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have hE3 : Real.exp ((c₂₅ + 1 + D) * x) ≤ Real.exp (r * L) := Real.exp_le_exp.2 hrL
  have hsplit : Real.exp ((c₂₅ + 1 + D) * x) =
      Real.exp (c₂₅ * x) * (Real.exp x * Real.exp (D * x)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hcancel : Real.exp (-(c₂₅ * x)) * Real.exp (c₂₅ * x) = 1 := by
    rw [← Real.exp_add]; simp
  have hprod : 2 * c₂₄ * x < Real.exp x * Real.exp (D * x) := by
    have hex : 0 ≤ Real.exp x := (Real.exp_pos _).le
    nlinarith
  have hfin : Real.exp (-(c₂₅ * x)) / 2 * Real.exp ((c₂₅ + 1 + D) * x) =
      Real.exp x * Real.exp (D * x) / 2 := by
    rw [hsplit]
    have : Real.exp (-(c₂₅ * x)) / 2 * (Real.exp (c₂₅ * x) * (Real.exp x * Real.exp (D * x))) =
        (Real.exp (-(c₂₅ * x)) * Real.exp (c₂₅ * x)) * (Real.exp x * Real.exp (D * x)) / 2 := by
      ring
    rw [this, hcancel, one_mul]
  have hmono : Real.exp (-(c₂₅ * x)) / 2 * Real.exp ((c₂₅ + 1 + D) * x) ≤
      Real.exp (-(c₂₅ * x)) / 2 * Real.exp (r * L) :=
    mul_le_mul_of_nonneg_left hE3 (by positivity)
  linarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
theorem ks1129_display51_split1129 (S Q : Set ℂ) (g : ℂ → ℂ)
    (hs : Summable fun z => S.indicator (fun z => ‖g z‖) z) : ‖∑' z, (S ∩ Q).indicator g z‖ - ∑' z, (S \ Q).indicator (fun z => ‖g z‖) z ≤
      ‖∑' z, S.indicator g z‖ := by
  have hb : ∀ (T : Set ℂ), T ⊆ S → ∀ z, ‖T.indicator g z‖ ≤ S.indicator (fun z => ‖g z‖) z := by
    intro T hT z
    rw [norm_indicator_eq_indicator_norm]
    by_cases h : z ∈ T
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hT h)]
    · rw [Set.indicator_of_notMem h]
      exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) z
  have h1 : Summable ((S ∩ Q).indicator g) :=
    Summable.of_norm_bounded hs (hb _ Set.inter_subset_left)
  have h2 : Summable ((S \ Q).indicator g) :=
    Summable.of_norm_bounded hs (hb _ Set.sdiff_subset)
  have h2n : Summable fun z => ‖(S \ Q).indicator g z‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hb _ Set.sdiff_subset) hs
  have hsplit : ∀ z, S.indicator g z = (S ∩ Q).indicator g z + (S \ Q).indicator g z := by
    intro z
    by_cases hS : z ∈ S <;> by_cases hQ : z ∈ Q <;> simp [Set.indicator, hS, hQ]
  rw [tsum_congr hsplit, h1.tsum_add h2]
  have hn : ‖∑' z, (S \ Q).indicator g z‖ ≤ ∑' z, (S \ Q).indicator (fun z => ‖g z‖) z := by
    refine (norm_tsum_le_tsum_norm h2n).trans (le_of_eq ?_)
    exact tsum_congr (fun z => norm_indicator_eq_indicator_norm g z)
  have h3 := norm_add_le (∑' z, (S ∩ Q).indicator g z + ∑' z, (S \ Q).indicator g z)
    (-∑' z, (S \ Q).indicator g z)
  rw [add_neg_cancel_right, norm_neg] at h3
  linarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
theorem ks1129_turan_weighted1129 (hT : (∀ {N : ℕ} (hN : 0 < N) (z : Fin N → ℂ)
    (hz : Antitone fun i => ‖z i‖) (g M : ℝ) (hg : 0 < g) (hNM : (N : ℝ) ≤ M), ∃ κ : ℕ, g ≤ κ ∧ (κ : ℝ) ≤ g + M ∧
      (M / (23 * (g + M))) ^ M * ‖z ⟨0, hN⟩‖ ^ κ ≤ ‖∑ i, z i ^ κ‖))
    (F : Finset ℂ) (w : ℂ → ℕ) (a : ℂ → ℂ) {z₀ : ℂ} (hz₀ : z₀ ∈ F) (hw : 1 ≤ w z₀)
    (ha : 1 ≤ ‖a z₀‖) (g M : ℝ) (hg : 0 < g)
    (hN : ((∑ z ∈ F, w z : ℕ) : ℝ) ≤ M) : ∃ κ : ℕ, g ≤ κ ∧ (κ : ℝ) ≤ g + M ∧
      (M / (23 * (g + M))) ^ M ≤ ‖∑ z ∈ F, (w z : ℂ) * a z ^ κ‖ := by
  set s : Multiset ℂ := F.val.bind (fun z => Multiset.replicate (w z) (a z)) with hs
  set l : List ℂ := s.toList with hl
  have hsum : ∀ κ : ℕ, ∑ z ∈ F, (w z : ℂ) * a z ^ κ = (l.map (· ^ κ)).sum := by
    intro κ
    have e1 : (l.map (· ^ κ)).sum = (s.map (· ^ κ)).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, hl, Multiset.coe_toList]
    rw [e1, hs, Multiset.map_bind, Multiset.sum_bind, Finset.sum_eq_multiset_sum]
    congr 1
    apply Multiset.map_congr rfl
    intro z _
    simp [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
  have hlen : l.length = ∑ z ∈ F, w z := by
    rw [hl, Multiset.length_toList, hs, Multiset.card_bind, Finset.sum_eq_multiset_sum]
    congr 1
    apply Multiset.map_congr rfl
    intro z _
    simp
  have hmem : a z₀ ∈ l := by
    rw [hl, Multiset.mem_toList, hs, Multiset.mem_bind]
    exact ⟨z₀, hz₀, Multiset.mem_replicate.2 ⟨by omega, rfl⟩⟩
  have hNpos : 0 < l.length := List.length_pos_of_mem hmem
  obtain ⟨j, hj⟩ := List.mem_iff_get.1 hmem
  let z' : Fin l.length → ℂ := fun i => l.get i
  let f : Fin l.length → ℝᵒᵈ := fun i => OrderDual.toDual ‖z' i‖
  let σ := Tuple.sort f
  have hmono := Tuple.monotone_sort f
  have hanti : Antitone fun i => ‖z' (σ i)‖ := fun i i' hii' =>
    OrderDual.toDual_le_toDual.1 (hmono hii')
  have hNM : (l.length : ℝ) ≤ M := by rw [hlen]; exact hN
  obtain ⟨κ, h1, h2, h3⟩ := hT hNpos (fun i => z' (σ i)) hanti g M hg hNM
  refine ⟨κ, h1, h2, ?_⟩
  have hperm : ∑ i, z' (σ i) ^ κ = ∑ z ∈ F, (w z : ℂ) * a z ^ κ := by
    rw [Equiv.sum_comp σ (fun i => z' i ^ κ), hsum]
    exact Fin.sum_univ_fun_getElem l (· ^ κ)
  have hmax : 1 ≤ ‖z' (σ ⟨0, hNpos⟩)‖ := by
    have h0 : (⟨0, hNpos⟩ : Fin l.length) ≤ σ.symm j := Fin.mk_le_of_le_val (Nat.zero_le _)
    have := hanti h0
    simp only [Equiv.apply_symm_apply] at this
    have hz : z' j = a z₀ := hj
    rw [hz] at this
    linarith
  have hM : 0 < M := lt_of_lt_of_le (by exact_mod_cast hNpos) hNM
  have hbase : 0 ≤ (M / (23 * (g + M))) ^ M :=
    Real.rpow_nonneg (div_nonneg hM.le (by positivity)) _
  calc (M / (23 * (g + M))) ^ M
      ≤ (M / (23 * (g + M))) ^ M * ‖z' (σ ⟨0, hNpos⟩)‖ ^ κ :=
        le_mul_of_one_le_right hbase (one_le_pow₀ hmax)
    _ ≤ ‖∑ i, z' (σ i) ^ κ‖ := h3
    _ = ‖∑ z ∈ F, (w z : ℂ) * a z ^ κ‖ := by rw [hperm]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
theorem ks1129_display61_1129 (hT : (∀ {N : ℕ} (hN : 0 < N) (z : Fin N → ℂ)
    (hz : Antitone fun i => ‖z i‖) (g M : ℝ) (hg : 0 < g) (hNM : (N : ℝ) ≤ M), ∃ κ : ℕ, g ≤ κ ∧ (κ : ℝ) ≤ g + M ∧
      (M / (23 * (g + M))) ^ M * ‖z ⟨0, hN⟩‖ ^ κ ≤ ‖∑ i, z i ^ κ‖))
    (hiii : (let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
let lamKnap1129 (m : ℕ) (ρ : ℂ) : ℝ := ((1 - ρ.re) * Real.log (m * (1 + |ρ.im|)));
let nearQKnap1129 (ρ : ℂ) : Set ℂ := ({z | |z.im - ρ.im| ≤ 1 - ρ.re ∧ 1 - 2 * (1 - ρ.re) ≤ z.re ∧ z.re ≤ 1});
let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
∃ c₉ c₀ K : ℝ, 0 < c₉ ∧ 0 < c₀ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
      ∀ ρ : ℂ, ρ ≠ (β₁ : ℂ) → fKnap1129 χ₁ χ (1 - β₁) ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 →
        (zerosKnap1129 χ₁ χ β₁ ∩ nearQKnap1129 ρ).Finite ∧
        1 ≤ analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) ρ ∧
        ∑ᶠ z ∈ zerosKnap1129 χ₁ χ β₁ ∩ nearQKnap1129 ρ,
            (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℝ) ≤
          c₉ * lamKnap1129 m ρ)) :
    let lamKnap1129 (m : ℕ) (ρ : ℂ) : ℝ := ((1 - ρ.re) * Real.log (m * (1 + |ρ.im|)));
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    let zeroSumKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ α : ℝ)
    (ρ : ℂ) (S : Set ℂ) (r : ℕ) : ℂ := (∑' z : ℂ, S.indicator
    (fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℂ) * aKnap1129 α ρ z ^ r) z);
    let nearQKnap1129 (ρ : ℂ) : Set ℂ := ({z | |z.im - ρ.im| ≤ 1 - ρ.re ∧ 1 - 2 * (1 - ρ.re) ≤ z.re ∧ z.re ≤ 1});
    let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
    ∃ c₉ c₀ K : ℝ, 0 < c₉ ∧ 0 < c₀ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
      ∀ ρ : ℂ, ρ ≠ (β₁ : ℂ) → fKnap1129 χ₁ χ (1 - β₁) ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 →
      0 < lamKnap1129 m ρ → ∀ α c₁₂ : ℝ, 0 < c₁₂ →
        ∃ r : ℕ, c₁₂ * lamKnap1129 m ρ ≤ r ∧ (r : ℝ) ≤ (c₁₂ + c₉) * lamKnap1129 m ρ ∧
          (c₉ / (23 * (c₁₂ + c₉))) ^ (c₉ * lamKnap1129 m ρ) ≤
            ‖zeroSumKnap1129 χ₁ χ β₁ α ρ (zerosKnap1129 χ₁ χ β₁ ∩ nearQKnap1129 ρ) r‖ := by
  intro lamKnap1129 fKnap1129 kerKnap1129 aKnap1129 zeroSumKnap1129 nearQKnap1129 zerosKnap1129
  obtain ⟨c₉, c₀, K, h9, h0, h⟩ := hiii
  refine ⟨c₉, c₀, K, h9, h0, ?_⟩
  intro m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hquad hz hχ ρ hne hf hre hre1 hlam α c₁₂ h12
  obtain ⟨hfin, hord, hcount⟩ := h m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hquad hz hχ ρ hne hf hre hre1
  set S := zerosKnap1129 χ₁ χ β₁ ∩ nearQKnap1129 ρ with hS
  set F := hfin.toFinset with hF
  set w : ℂ → ℕ := fun z => analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z with hw
  have hρS : ρ ∈ S := by
    refine ⟨⟨hne, by linarith, hf⟩, ?_, by linarith, by linarith⟩
    simp only [sub_self, abs_zero]
    linarith
  have hρF : ρ ∈ F := by rw [hF, Set.Finite.mem_toFinset]; exact hρS
  have haρ : aKnap1129 α ρ ρ = 1 := by simp [aKnap1129]
  have hsumF : ∀ r : ℕ, zeroSumKnap1129 χ₁ χ β₁ α ρ S r =
      ∑ z ∈ F, (w z : ℂ) * aKnap1129 α ρ z ^ r := by
    intro r
    unfold zeroSumKnap1129
    rw [tsum_eq_sum (s := F)]
    · apply Finset.sum_congr rfl
      intro z hz
      rw [hF, Set.Finite.mem_toFinset] at hz
      rw [Set.indicator_of_mem hz]
    · intro z hz
      rw [hF, Set.Finite.mem_toFinset] at hz
      exact Set.indicator_of_notMem hz _
  have hN : ((∑ z ∈ F, w z : ℕ) : ℝ) ≤ c₉ * lamKnap1129 m ρ := by
    rw [Nat.cast_sum]
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hcount
    exact hcount
  obtain ⟨κ, h1, h2, h3⟩ := ks1129_turan_weighted1129 hT F w (aKnap1129 α ρ) hρF hord
    (by rw [haρ, norm_one]) (c₁₂ * lamKnap1129 m ρ) (c₉ * lamKnap1129 m ρ)
    (by positivity) hN
  refine ⟨κ, h1, by linarith, ?_⟩
  have e : c₉ * lamKnap1129 m ρ / (23 * (c₁₂ * lamKnap1129 m ρ + c₉ * lamKnap1129 m ρ)) =
      c₉ / (23 * (c₁₂ + c₉)) := by
    field_simp
  rw [e] at h3
  rw [hsumF]
  exact h3


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
theorem ks1129_range_mono1129 {c c' L β : ℝ} (hc : c' ≤ c) (hL : 0 < L) (h : 1 - c' / L < β) : 1 - c / L < β := by
  have : c' / L ≤ c / L := div_le_div_of_nonneg_right hc hL.le
  linarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
theorem ks1129_knapowski_sections3to6_of_split1129
    (hprin : (∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m), 2 ≤ m → ∀ ρ : ℂ, ρ ≠ 1 →
      (1 : DirichletCharacter ℂ m).LFunction ρ = 0 →
        ρ.re ≤ 1 - c / Real.log (m * (1 + |ρ.im|))))
    (hT : (∀ {N : ℕ} (hN : 0 < N) (z : Fin N → ℂ)
    (hz : Antitone fun i => ‖z i‖) (g M : ℝ) (hg : 0 < g) (hNM : (N : ℝ) ≤ M), ∃ κ : ℕ, g ≤ κ ∧ (κ : ℝ) ≤ g + M ∧
      (M / (23 * (g + M))) ^ M * ‖z ⟨0, hN⟩‖ ^ κ ≤ ‖∑ i, z i ^ κ‖))
    (h36 : (let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
let lamKnap1129 (m : ℕ) (ρ : ℂ) : ℝ := ((1 - ρ.re) * Real.log (m * (1 + |ρ.im|)));
let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
let JrKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ α : ℝ) (ρ : ℂ)
    (r : ℕ) : ℂ := (-(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (2 + t * Complex.I) ^ r *
      logDeriv (fKnap1129 χ₁ χ δ₁) (ρ + (2 + t * Complex.I)));
∀ c₁₂ c₁₃ α : ℝ, 0 < c₁₂ → c₁₂ ≤ c₁₃ → 1 < α →
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      β₁ < 1 → χ₁ * χ₁ = 1 → χ ≠ 1 →
      ∀ ρ : ℂ, 1 / 2 ≤ ρ.re → ρ.re < 1 →
      ∀ r : ℕ, 2 ≤ r → c₁₂ * lamKnap1129 m ρ ≤ r → (r : ℝ) ≤ c₁₃ * lamKnap1129 m ρ →
        ‖JrKnap1129 χ₁ χ (1 - β₁) α ρ r‖ ≤
          3 * c₁₃ * Real.exp ((3 * α * c₁₃ + 1) * lamKnap1129 m ρ) *
            primePowSum1129 χ₁ (1 - β₁) (α * c₁₂) (3 * α * c₁₃) (m * (1 + |ρ.im|))))
    (h42 : (let lamKnap1129 (m : ℕ) (ρ : ℂ) : ℝ := ((1 - ρ.re) * Real.log (m * (1 + |ρ.im|)));
let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
let zeroSumKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ α : ℝ)
    (ρ : ℂ) (S : Set ℂ) (r : ℕ) : ℂ := (∑' z : ℂ, S.indicator
    (fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℂ) * aKnap1129 α ρ z ^ r) z);
let JrKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ α : ℝ) (ρ : ℂ)
    (r : ℕ) : ℂ := (-(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (2 + t * Complex.I) ^ r *
      logDeriv (fKnap1129 χ₁ χ δ₁) (ρ + (2 + t * Complex.I)));
let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
∀ c₁₂ α : ℝ, 12 ≤ c₁₂ → 1 < α →
    ∃ c₀ K : ℝ, 0 < c₀ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
      ∀ ρ : ℂ, ρ ≠ (β₁ : ℂ) → fKnap1129 χ₁ χ (1 - β₁) ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 →
      ∀ r : ℕ, 12 ≤ r → c₁₂ * lamKnap1129 m ρ ≤ r →
        Summable (fun z : ℂ => (zerosKnap1129 χ₁ χ β₁).indicator
          (fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℝ) *
            ‖aKnap1129 α ρ z‖ ^ r) z) ∧
        ‖zeroSumKnap1129 χ₁ χ β₁ α ρ (zerosKnap1129 χ₁ χ β₁) r‖ - 1 / α ^ r ≤
          ‖JrKnap1129 χ₁ χ (1 - β₁) α ρ r‖))
    (hfar : (let lamKnap1129 (m : ℕ) (ρ : ℂ) : ℝ := ((1 - ρ.re) * Real.log (m * (1 + |ρ.im|)));
let nearQKnap1129 (ρ : ℂ) : Set ℂ := ({z | |z.im - ρ.im| ≤ 1 - ρ.re ∧ 1 - 2 * (1 - ρ.re) ≤ z.re ∧ z.re ≤ 1});
let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
let absZeroSumKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ α : ℝ)
    (ρ : ℂ) (S : Set ℂ) (r : ℕ) : ℝ := (∑' z : ℂ, S.indicator
    (fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℝ) * ‖aKnap1129 α ρ z‖ ^ r) z);
∀ c₁₂ c₁₃ : ℝ, 12 ≤ c₁₂ → c₁₂ ≤ c₁₃ →
    ∃ c₂₃ : ℝ, 0 < c₂₃ ∧ ∀ α : ℝ, 1 < α → ∃ c₀ K : ℝ, 0 < c₀ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          ∀ ρ' : ℂ, ρ' ≠ (β₁ : ℂ) →
            χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 →
            ρ₀.re ≤ ρ'.re → ρ'.re < 1 →
            |ρ'.im - ρ₀.im| ≤
              Real.exp (5 * α) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) →
            (∀ s : ℂ, ρ'.re + 1 / (α * Real.log (m * (1 + |ρ₀.im|))) ≤ s.re → s.re ≤ 2 →
              |s.im - ρ'.im| ≤ Real.exp (4 * α) → s ≠ (β₁ : ℂ) →
              χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) ≠ 0) →
            ∀ r : ℕ, 12 ≤ r → c₁₂ * lamKnap1129 m ρ' ≤ r → (r : ℝ) ≤ c₁₃ * lamKnap1129 m ρ' →
              absZeroSumKnap1129 χ₁ χ β₁ α ρ'
                  (zerosKnap1129 χ₁ χ β₁ \ nearQKnap1129 ρ') r ≤
                c₂₃ * lamKnap1129 m ρ' / α ^ r))
    (hiii : (let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
let lamKnap1129 (m : ℕ) (ρ : ℂ) : ℝ := ((1 - ρ.re) * Real.log (m * (1 + |ρ.im|)));
let nearQKnap1129 (ρ : ℂ) : Set ℂ := ({z | |z.im - ρ.im| ≤ 1 - ρ.re ∧ 1 - 2 * (1 - ρ.re) ≤ z.re ∧ z.re ≤ 1});
let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
∃ c₉ c₀ K : ℝ, 0 < c₉ ∧ 0 < c₀ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
      ∀ ρ : ℂ, ρ ≠ (β₁ : ℂ) → fKnap1129 χ₁ χ (1 - β₁) ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 →
        (zerosKnap1129 χ₁ χ β₁ ∩ nearQKnap1129 ρ).Finite ∧
        1 ≤ analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) ρ ∧
        ∑ᶠ z ∈ zerosKnap1129 χ₁ χ β₁ ∩ nearQKnap1129 ρ,
            (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℝ) ≤
          c₉ * lamKnap1129 m ρ)) :
    let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
    let lamKnap1129 (m : ℕ) (ρ : ℂ) : ℝ := ((1 - ρ.re) * Real.log (m * (1 + |ρ.im|)));
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    let zeroSumKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ α : ℝ)
    (ρ : ℂ) (S : Set ℂ) (r : ℕ) : ℂ := (∑' z : ℂ, S.indicator
    (fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℂ) * aKnap1129 α ρ z ^ r) z);
    let nearQKnap1129 (ρ : ℂ) : Set ℂ := ({z | |z.im - ρ.im| ≤ 1 - ρ.re ∧ 1 - 2 * (1 - ρ.re) ≤ z.re ∧ z.re ≤ 1});
    let JrKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ α : ℝ) (ρ : ℂ)
    (r : ℕ) : ℂ := (-(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (2 + t * Complex.I) ^ r *
      logDeriv (fKnap1129 χ₁ χ δ₁) (ρ + (2 + t * Complex.I)));
    let absZeroSumKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ α : ℝ)
    (ρ : ℂ) (S : Set ℂ) (r : ℕ) : ℝ := (∑' z : ℂ, S.indicator
    (fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℝ) * ‖aKnap1129 α ρ z‖ ^ r) z);
    let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
    ∃ α c₀ a b c K : ℝ,
    1 < α ∧ 0 < c₀ ∧ 12 ≤ a ∧ a ≤ b ∧ 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          ∀ ρ' : ℂ, ρ' ≠ (β₁ : ℂ) →
            χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 →
            ρ₀.re ≤ ρ'.re →
            |ρ'.im - ρ₀.im| ≤
              Real.exp (5 * α) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) →
            (∀ s : ℂ, ρ'.re + 1 / (α * Real.log (m * (1 + |ρ₀.im|))) ≤ s.re → s.re ≤ 2 →
              |s.im - ρ'.im| ≤ Real.exp (4 * α) → s ≠ (β₁ : ℂ) →
              χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) ≠ 0) →
            ρ'.re ≤ 1 ∧
            Real.exp (-(c * ((1 - ρ'.re) * Real.log (m * (1 + |ρ'.im|))))) <
              primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ'.im|)) := by
  intro primePowSum1129 lamKnap1129 fKnap1129 kerKnap1129 aKnap1129 zeroSumKnap1129 nearQKnap1129 JrKnap1129 absZeroSumKnap1129 zerosKnap1129
  obtain ⟨c₀₂, c₈, hc₀₂, hc₈, hII⟩ := ks1129_lemma_ii_of_principal1129 hprin
  obtain ⟨c₉, c₀₃, K₃, hc₉, hc₀₃, h61⟩ := ks1129_display61_1129 hT hiii
  set c₈' := min c₈ (1 / 2) with hc₈'
  have hc₈'0 : 0 < c₈' := lt_min hc₈ (by norm_num)
  have hc₈'1 : c₈' ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hc₈'8 : c₈' ≤ c₈ := min_le_left _ _
  set c₁₂ := 12 / c₈' with hc₁₂
  have h12 : 12 ≤ c₁₂ := by rw [hc₁₂, le_div_iff₀ hc₈'0]; nlinarith
  set c₁₃ := c₁₂ + c₉ with hc₁₃
  have h1213 : c₁₂ ≤ c₁₃ := by linarith
  obtain ⟨c₂₃, hc₂₃, hfar'⟩ := hfar c₁₂ c₁₃ h12 h1213
  set c₂₄ := c₂₃ + 1 / c₈ with hc₂₄
  have h24 : 0 ≤ c₂₄ := by positivity
  set base := c₉ / (23 * c₁₃) with hbase
  have hbase0 : 0 < base := by positivity
  have hbase1 : base < 1 := by
    rw [hbase, div_lt_one (by positivity)]; linarith
  set c₂₅ := -(c₉ * Real.log base) with hc₂₅
  have h25 : 0 < c₂₅ := by
    have := Real.log_neg hbase0 hbase1
    rw [hc₂₅]; nlinarith
  obtain ⟨α, hα, hαc⟩ := ks1129_alpha_choice1129 hc₈ (by linarith : (0:ℝ) < c₁₂) h24 h25
  obtain ⟨c₀₄, K₄, hc₀₄, h42'⟩ := h42 c₁₂ α h12 hα
  obtain ⟨c₀₅, K₅, hc₀₅, hfar''⟩ := hfar' α hα
  have h6 : 0 < 6 * c₁₃ := by linarith
  have hlog6 : 0 ≤ Real.log (6 * c₁₃) := Real.log_nonneg (by linarith)
  refine ⟨α, min (min c₀₂ c₀₃) (min c₀₄ c₀₅), α * c₁₂, 3 * α * c₁₃,
    c₂₅ + (3 * α * c₁₃ + 1) + Real.log (6 * c₁₃) / c₈,
    max (max K₃ K₄) (max K₅ 3), hα, ?_, by nlinarith, by nlinarith, by positivity, ?_⟩
  · exact lt_min (lt_min hc₀₂ hc₀₃) (lt_min hc₀₄ hc₀₅)
  intro m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hquad hz hχ ρ₀ hre hne hf ρ' hne' hf' hβ' hγ hfree
  have hm3 : (3 : ℝ) ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK
  have hlogm : 0 < Real.log m := Real.log_pos (by linarith)
  have hmin1 := min_le_left (min c₀₂ c₀₃) (min c₀₄ c₀₅)
  have hmin2 := min_le_right (min c₀₂ c₀₃) (min c₀₄ c₀₅)
  have hβ2 : 1 - c₀₂ / Real.log m < β₁ :=
    ks1129_range_mono1129 (hmin1.trans (min_le_left _ _)) hlogm hβ
  have hβ3 : 1 - c₀₃ / Real.log m < β₁ :=
    ks1129_range_mono1129 (hmin1.trans (min_le_right _ _)) hlogm hβ
  have hβ4 : 1 - c₀₄ / Real.log m < β₁ :=
    ks1129_range_mono1129 (hmin2.trans (min_le_left _ _)) hlogm hβ
  have hβ5 : 1 - c₀₅ / Real.log m < β₁ :=
    ks1129_range_mono1129 (hmin2.trans (min_le_right _ _)) hlogm hβ
  have hK3 : K₃ ≤ (m : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have hK4 : K₄ ≤ (m : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hK5 : K₅ ≤ (m : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hre' : 1 / 2 ≤ ρ'.re := hre.trans hβ'
  -- lemma (ii) at ρ'
  have hlam := hII m hm0 χ₁ χ β₁ hβ2 hβ1 hχ₁ hquad hz hχ ρ' hre' hne' hf'
  set lam := lamKnap1129 m ρ' with hlamdef
  have hlam' : c₈ ≤ lam := hlam
  have hX : (1 : ℝ) ≤ m * (1 + |ρ'.im|) := by nlinarith [abs_nonneg ρ'.im]
  have hLX : 0 ≤ Real.log (m * (1 + |ρ'.im|)) := Real.log_nonneg hX
  have hre1 : ρ'.re < 1 := by
    by_contra hcon
    rw [not_lt] at hcon
    have : (1 - ρ'.re) * Real.log (m * (1 + |ρ'.im|)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hLX
    have : lam ≤ 0 := this
    linarith
  have hlam0 : 0 < lam := lt_of_lt_of_le hc₈ hlam'
  refine ⟨hre1.le, ?_⟩
  -- (6.1)
  obtain ⟨r, hr1, hr2, hS⟩ := h61 m hm0 χ₁ χ β₁ hK3 hβ3 hβ1 hχ₁ hquad hz hχ ρ' hne' hf'
    hre' hre1 hlam0 α c₁₂ (by linarith)
  have hr12 : (12 : ℝ) ≤ r := by
    have : 12 ≤ c₁₂ * lam := by
      have e : c₁₂ * c₈' = 12 := by rw [hc₁₂]; field_simp
      have : c₁₂ * c₈' ≤ c₁₂ * lam :=
        mul_le_mul_of_nonneg_left (hc₈'8.trans hlam') (by linarith)
      linarith
    linarith
  have hr12n : 12 ≤ r := by exact_mod_cast hr12
  have hbexp : base ^ (c₉ * lam) = Real.exp (-(c₂₅ * lam)) := by
    rw [Real.rpow_def_of_pos hbase0, hc₂₅]; ring_nf
  have hS' : Real.exp (-(c₂₅ * lam)) ≤
      ‖zeroSumKnap1129 χ₁ χ β₁ α ρ' (zerosKnap1129 χ₁ χ β₁ ∩ nearQKnap1129 ρ') r‖ := by
    rw [← hbexp]; exact hS
  -- (4.2) and the far zeros give (5.1)
  obtain ⟨hsum, h42i⟩ := h42' m hm0 χ₁ χ β₁ hK4 hβ4 hβ1 hχ₁ hquad hz hχ ρ' hne' hf' hre' hre1
    r hr12n hr1
  have hfari := hfar'' m hm0 χ₁ χ β₁ hK5 hβ5 hβ1 hχ₁ hquad hz hχ ρ₀ hre hne hf ρ' hne' hf'
    hβ' hre1 hγ hfree r hr12n hr1 hr2
  set g : ℂ → ℂ := fun z =>
    (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℂ) * aKnap1129 α ρ' z ^ r with hgdef
  have hg : (fun z => ‖g z‖) = fun z =>
      (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℝ) * ‖aKnap1129 α ρ' z‖ ^ r := by
    funext z; simp [g, norm_pow]
  have hsplit := ks1129_display51_split1129 (zerosKnap1129 χ₁ χ β₁) (nearQKnap1129 ρ') g
    (by rw [hg]; exact hsum)
  rw [hg] at hsplit
  have hJ1 : ‖zeroSumKnap1129 χ₁ χ β₁ α ρ' (zerosKnap1129 χ₁ χ β₁ ∩ nearQKnap1129 ρ') r‖ -
      absZeroSumKnap1129 χ₁ χ β₁ α ρ' (zerosKnap1129 χ₁ χ β₁ \ nearQKnap1129 ρ') r ≤
      ‖zeroSumKnap1129 χ₁ χ β₁ α ρ' (zerosKnap1129 χ₁ χ β₁) r‖ := hsplit
  have hP : 0 < α ^ r := by positivity
  have hone : 1 / α ^ r ≤ (lam / c₈) / α ^ r :=
    div_le_div_of_nonneg_right (by rw [le_div_iff₀ hc₈]; linarith) hP.le
  have hc24e : c₂₄ * lam / α ^ r = c₂₃ * lam / α ^ r + (lam / c₈) / α ^ r := by
    rw [hc₂₄]; field_simp
  have hαi := hαc lam hlam' r hr1
  have hJlow : Real.exp (-(c₂₅ * lam)) / 2 < ‖JrKnap1129 χ₁ χ (1 - β₁) α ρ' r‖ := by
    have h42i' : ‖zeroSumKnap1129 χ₁ χ β₁ α ρ' (zerosKnap1129 χ₁ χ β₁) r‖ - 1 / α ^ r ≤ ‖JrKnap1129 χ₁ χ (1 - β₁) α ρ' r‖ := h42i
    have hfari' : absZeroSumKnap1129 χ₁ χ β₁ α ρ' (zerosKnap1129 χ₁ χ β₁ \ nearQKnap1129 ρ') r ≤ c₂₃ * lam / α ^ r := hfari
    linarith
  -- (3.6)
  have hJup := h36 c₁₂ c₁₃ α (by linarith) h1213 hα m hm0 χ₁ χ β₁ hβ1 hquad hχ ρ' hre' hre1
    r (by omega) hr1 hr2
  -- (6.2) and (3.6) give (6.3)
  set Sp := primePowSum1129 χ₁ (1 - β₁) (α * c₁₂) (3 * α * c₁₃) (m * (1 + |ρ'.im|))
  set E1 := Real.exp (-(c₂₅ * lam))
  set E2 := Real.exp ((3 * α * c₁₃ + 1) * lam)
  set E3 := Real.exp (Real.log (6 * c₁₃) / c₈ * lam)
  have hE1 : 0 < E1 := Real.exp_pos _
  have hE2 : 0 < E2 := Real.exp_pos _
  have hE3 : 6 * c₁₃ ≤ E3 := by
    have h1 : Real.log (6 * c₁₃) ≤ Real.log (6 * c₁₃) / c₈ * lam := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₈]
      exact mul_le_mul_of_nonneg_left hlam' hlog6
    have := Real.exp_le_exp.2 h1
    rwa [Real.exp_log h6] at this
  have hkey : Real.exp (-((c₂₅ + (3 * α * c₁₃ + 1) + Real.log (6 * c₁₃) / c₈) * lam)) *
      (E2 * E3) = E1 := by
    simp only [E1, E2, E3]
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hSp : 0 < Sp := by
    by_contra hcon
    rw [not_lt] at hcon
    have : 3 * c₁₃ * E2 * Sp ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hE2.le) hcon
    linarith
  have hlt : E1 < E3 * E2 * Sp := by
    have h0 : 0 ≤ E2 * Sp := mul_nonneg hE2.le hSp.le
    have h1 : 6 * c₁₃ * (E2 * Sp) ≤ E3 * (E2 * Sp) := mul_le_mul_of_nonneg_right hE3 h0
    have h2 : 2 * (3 * c₁₃ * E2 * Sp) = 6 * c₁₃ * (E2 * Sp) := by ring
    have h3 : E3 * (E2 * Sp) = E3 * E2 * Sp := by ring
    linarith
  have hfinal : Real.exp (-((c₂₅ + (3 * α * c₁₃ + 1) + Real.log (6 * c₁₃) / c₈) * lam)) *
      (E2 * E3) < Sp * (E2 * E3) := by
    rw [hkey]; linarith
  have hE23 : 0 < E2 * E3 := by positivity
  have := lt_of_mul_lt_mul_right hfinal hE23.le
  exact this


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Complex Set DirichletCharacter
open Real MeasureTheory LeanLab.ExceptionalSet.TriangleKernel264
open Real DirichletCharacter
theorem ks1129_leaf_knapowski_coefficient_norm_824 {m n : ℕ} (χ₁ χ : DirichletCharacter ℂ m) (hχ : χ₁ * χ₁ = 1)
    {d : ℝ} (hd : 0 ≤ d) (hn : 1 ≤ n) : ‖χ (n : ZMod m) * (1 + χ₁ (n : ZMod m) * (((n : ℝ) ^ (-d) : ℝ) : ℂ))‖ ≤
      1 + (χ₁ (n : ZMod m)).re * (n : ℝ) ^ (-d) := by
  have hp : 0 ≤ (n : ℝ) ^ (-d) := Real.rpow_nonneg (by positivity) _
  have hle : (n : ℝ) ^ (-d) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
  have hreal : ‖1 + χ₁ (n : ZMod m) * (((n : ℝ) ^ (-d) : ℝ) : ℂ)‖ =
      1 + (χ₁ (n : ZMod m)).re * (n : ℝ) ^ (-d) := by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr (show χ₁ ^ 2 = 1 by rwa [pow_two]) (n : ZMod m)
      with h | h | h
    · simp [h]
    · rw [h]
      norm_cast
      simp [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 + (n : ℝ) ^ (-d))]
    · rw [h]
      norm_cast
      simp [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 + -(n : ℝ) ^ (-d))]
  rw [norm_mul, ← hreal]
  exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Complex Set DirichletCharacter
open Real MeasureTheory LeanLab.ExceptionalSet.TriangleKernel264
theorem ks1129_leaf_knapowski_display35_824 {B u : ℝ} (hB : 0 < B) {r : ℕ} (hr : 2 ≤ r) : ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
      Complex.exp (((u * t : ℝ) : ℂ) * Complex.I) * (Real.sinc (B * t) : ℂ) ^ r‖ ≤
      2 / (B * Real.pi) := by
  let g := fun t : ℝ => Real.sinc (Real.pi * t) ^ 2
  have hg : Integrable g := sinc_sq_integrable.re
  have hscale (t : ℝ) : Real.pi * (B / Real.pi * t) = B * t := by field_simp
  have hscaled : Integrable (fun t : ℝ => Real.sinc (B * t) ^ 2) := by
    simpa only [g, hscale] using hg.comp_mul_left' (div_pos hB Real.pi_pos).ne'
  have hmass := Measure.integral_comp_mul_left g (B / Real.pi)
  simp only [g, hscale, integral_sinc_sq, smul_eq_mul, mul_one,
    inv_div, abs_of_pos (div_pos Real.pi_pos hB)] at hmass
  have hbound : ‖∫ t : ℝ, Complex.exp (((u * t : ℝ) : ℂ) * Complex.I) *
      (Real.sinc (B * t) : ℂ) ^ r‖ ≤ ∫ t : ℝ, Real.sinc (B * t) ^ 2 := by
    apply norm_integral_le_of_norm_le hscaled
    filter_upwards with t
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, ← sq_abs]
    exact pow_le_pow_of_le_one (abs_nonneg _) (Real.abs_sinc_le_one _) hr
  rw [hmass] at hbound
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc
    _ ≤ (2 * Real.pi)⁻¹ * (Real.pi / B) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ ≤ _ := by
      field_simp
      linarith [Real.pi_lt_four]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real MeasureTheory DirichletCharacter Finset LeanLab.ExceptionalSet.TriangleKernel264
open scoped LSeries.notation
theorem ks1129_leaf_knapowski_log_series_824 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m)
    {d : ℝ} (hd : 0 ≤ d) {s : ℂ} (hs : 1 < s.re) :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let charFactor824 {m : ℕ} (χ₁ χ : DirichletCharacter ℂ m) (d : ℝ) (n : ℕ) : ℂ := (χ (n : ZMod m) * (1 + χ₁ (n : ZMod m) * (((n : ℝ) ^ (-d) : ℝ) : ℂ)));
    HasSum (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * charFactor824 χ₁ χ d n /
      (n : ℂ) ^ s) (-logDeriv (fKnap1129 χ₁ χ d) s) := by
  intro fKnap1129 charFactor824
  have hd' : 1 < (s + (d : ℂ)).re := by simp; linarith
  have hne {z : ℂ} (hz : 1 < z.re) : z ≠ 1 := by intro h; simp [h] at hz
  have ht (ψ : DirichletCharacter ℂ m) {z : ℂ} (hz : 1 < z.re) :
      HasSum (LSeries.term (↗ψ * ↗ArithmeticFunction.vonMangoldt) z)
        (-logDeriv ψ.LFunction z) := by
    rw [logDeriv_apply, ← neg_div, LeanLab.PNTPort.DirichletZF.neg_logDeriv_eq_LSeries ψ hz]
    exact (DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ hz).hasSum
  have hL := χ.differentiableAt_LFunction s (.inl (hne hs))
  have hL' := (χ * χ₁).differentiableAt_LFunction _ (.inl (hne hd'))
  have hshift := (differentiableAt_id (𝕜 := ℂ) (x := s)).add_const (d : ℂ)
  have hsum := (ht χ hs).add (ht (χ * χ₁) hd')
  have hlog : logDeriv (fKnap1129 χ₁ χ d) s =
      logDeriv χ.LFunction s + logDeriv (χ * χ₁).LFunction (s + (d : ℂ)) := by
    unfold fKnap1129
    rw [logDeriv_fun_mul (f := χ.LFunction) (g := fun z => (χ * χ₁).LFunction (z + (d : ℂ))) s (χ.LFunction_ne_zero_of_one_le_re (.inr (hne hs)) hs.le)
      ((χ * χ₁).LFunction_ne_zero_of_one_le_re (.inr (hne hd')) hd'.le) hL (hL'.comp s hshift)]
    congr 1
    rw [logDeriv_fun_comp (f := (χ * χ₁).LFunction) (g := fun z => z + (d : ℂ)) (x := s) hL' hshift]
    simp
  rw [hlog, neg_add]
  apply hsum.congr_fun
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    simp only [Pi.mul_apply, MulChar.mul_apply, charFactor824]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hpow : (((n : ℝ) ^ (-d) : ℝ) : ℂ) = ((n : ℂ) ^ (d : ℂ))⁻¹ := by
      rw [Real.rpow_neg (Nat.cast_nonneg _) _, Complex.ofReal_inv,
        Complex.ofReal_cpow (Nat.cast_nonneg _)]
      norm_cast
    rw [hpow, Complex.cpow_add _ _ hn']
    ring


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Complex Set DirichletCharacter
open Real MeasureTheory LeanLab.ExceptionalSet.TriangleKernel264
open Real DirichletCharacter
open Real
open Real
open Complex
theorem ks1129_leaf_knapowski_kernel_envelope_824 (B : ℝ) (hB : 0 < B) (w : ℂ) : ‖Complex.exp ((2 * B : ℝ) * w) *
      ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w))‖ ≤
        Real.exp (2 * B * w.re + |B * w.re|) / (B * ‖w‖) := by
  have hsub := norm_sub_le (Complex.exp (B * w)) (Complex.exp (-(B * w)))
  simp only [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hsub
  have he : ‖Complex.exp (↑B * w) - Complex.exp (-(↑B * w))‖ ≤
      2 * Real.exp |B * w.re| := by
    linarith [Real.exp_le_exp.mpr (le_abs_self (B * w.re)),
      Real.exp_le_exp.mpr (neg_le_abs (B * w.re))]
  rw [norm_mul, Complex.norm_exp, norm_div, norm_mul, norm_mul]
  simp only [Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Real.exp_add]
  calc
    _ ≤ Real.exp (2 * B * w.re) *
      (2 * Real.exp |B * w.re| / (2 * B * ‖w‖)) := by gcongr
    _ = _ := by ring_nf


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real MeasureTheory DirichletCharacter Finset LeanLab.ExceptionalSet.TriangleKernel264
open scoped LSeries.notation
theorem ks1129_leaf_knapowski_right_integrable_824 {B : ℝ} (hB : 0 < B) {r : ℕ} (hr : 2 ≤ r) :
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    Integrable (fun t : ℝ => kerKnap1129 (2 * B) B (2 + t * Complex.I) ^ r) := by
  intro kerKnap1129
  let w := fun t : ℝ => (2 : ℂ) + t * Complex.I
  have hw (t : ℝ) : w t ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [w] at this
  have hwc : Continuous w := by dsimp [w]; fun_prop
  have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have hkcont : Continuous (fun t : ℝ => kerKnap1129 (2 * B) B (w t) ^ r) := by
    unfold kerKnap1129
    fun_prop (disch := intro t; exact mul_ne_zero (mul_ne_zero (by norm_num) hBc) (hw t))
  apply ((integrable_inv_one_add_sq).const_mul ((Real.exp (6 * B) / B) ^ r)).mono'
    hkcont.aestronglyMeasurable
  filter_upwards with t
  have hre : (w t).re = 2 := by simp [w]
  have ht : ‖w t‖ ^ 2 = 4 + t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [w]
    ring
  have hpos := norm_pos_iff.mpr (hw t)
  have h1 : 1 ≤ ‖w t‖ := by nlinarith [sq_nonneg t, norm_nonneg (w t)]
  have H := ks1129_leaf_knapowski_kernel_envelope_824 B hB (w t)
  change ‖kerKnap1129 (2 * B) B (w t)‖ ≤ _ at H
  rw [hre, abs_of_nonneg (by positivity : 0 ≤ B * 2), show 2*B*2+B*2=6*B by ring,
    ← div_div] at H
  rw [norm_pow]
  calc
    _ ≤ (Real.exp (6 * B) / B / ‖w t‖) ^ r := pow_le_pow_left₀ (norm_nonneg _) H r
    _ = (Real.exp (6 * B) / B) ^ r / ‖w t‖ ^ r := div_pow ..
    _ ≤ (Real.exp (6 * B) / B) ^ r / (1 + t ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact (by linarith [ht] : 1 + t ^ 2 ≤ ‖w t‖ ^ 2).trans (pow_le_pow_right₀ h1 hr)
    _ = _ := div_eq_mul_inv ..


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real MeasureTheory DirichletCharacter Finset LeanLab.ExceptionalSet.TriangleKernel264
open scoped LSeries.notation
theorem ks1129_leaf_knapowski_integrate_series_824 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m)
    {d α : ℝ} {ρ : ℂ} {r : ℕ} (hd : 0 < d) (hα : 0 < α) (hρ : 1 / 2 ≤ ρ.re)
    (hρ' : ρ.re < 1) (hr : 2 ≤ r) :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let JrKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ α : ℝ) (ρ : ℂ)
    (r : ℕ) : ℂ := (-(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (2 + t * Complex.I) ^ r *
      logDeriv (fKnap1129 χ₁ χ δ₁) (ρ + (2 + t * Complex.I)));
    let lineWeight824 (B : ℝ) (r n : ℕ) : ℂ := ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    kerKnap1129 (2 * B) B (2 + t * Complex.I) ^ r / (n : ℂ) ^ (2 + t * Complex.I));
    let charFactor824 {m : ℕ} (χ₁ χ : DirichletCharacter ℂ m) (d : ℝ) (n : ℕ) : ℂ := (χ (n : ZMod m) * (1 + χ₁ (n : ZMod m) * (((n : ℝ) ^ (-d) : ℝ) : ℂ)));
    JrKnap1129 χ₁ χ d α ρ r = ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
      charFactor824 χ₁ χ d n / (n : ℂ) ^ ρ * lineWeight824 (α / (1 - ρ.re)) r n := by
  intro fKnap1129 kerKnap1129 JrKnap1129 lineWeight824 charFactor824
  let B := α / (1 - ρ.re)
  have hB : 0 < B := div_pos hα (sub_pos.mpr hρ')
  let w := fun t : ℝ => (2 : ℂ) + t * Complex.I
  let K := fun t : ℝ => kerKnap1129 (2 * B) B (w t) ^ r
  let a := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * charFactor824 χ₁ χ d n
  let F := fun (n : ℕ) (t : ℝ) => K t * (a n / (n : ℂ) ^ (ρ + w t))
  have hre (t : ℝ) : (ρ + w t).re = (ρ + 2).re := by simp [w]
  have hσ (t : ℝ) : 1 < (ρ + w t).re := by rw [hre]; simp; linarith
  have hs (t : ℝ) : HasSum (fun n => F n t)
      (K t * (-logDeriv (fKnap1129 χ₁ χ d) (ρ + w t))) :=
    (ks1129_leaf_knapowski_log_series_824 χ₁ χ hd.le (hσ t)).mul_left _
  have hK : Integrable K := ks1129_leaf_knapowski_right_integrable_824 hB hr
  have hsum : Summable (fun n => ‖a n / (n : ℂ) ^ (ρ + 2)‖) :=
    (ks1129_leaf_knapowski_log_series_824 χ₁ χ hd.le (s := ρ + 2) (by simp; linarith)).summable.norm
  have hnorm (n : ℕ) (t : ℝ) : ‖F n t‖ = ‖a n / (n : ℂ) ^ (ρ + 2)‖ * ‖K t‖ := by
    by_cases hn : n = 0
    · simp [F, a, hn]
    · simp only [F, norm_mul, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), hre]
      ring
  have hFi (n : ℕ) : Integrable (F n) := by
    by_cases hn : n = 0
    · simp [F, a, hn]
    · apply ((hK.norm).const_mul ‖a n / (n : ℂ) ^ (ρ + 2)‖).mono'
      · apply hK.aestronglyMeasurable.mul
        apply Continuous.aestronglyMeasurable
        exact continuous_const.div ((continuous_const_cpow' (by exact_mod_cast hn)).comp
          (by dsimp [w]; fun_prop)) (fun t => Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hn)))
      · exact Filter.Eventually.of_forall fun t => (hnorm n t).le
  have hFn : Summable fun n => ∫ t, ‖F n t‖ := by
    simp_rw [hnorm, integral_const_mul]
    exact hsum.mul_right _
  have hint := integral_tsum_of_summable_integral_norm hFi hFn
  let c : ℂ := ((2 * Real.pi)⁻¹ : ℝ)
  have hterm (n : ℕ) : c * (∫ t, F n t) = a n / (n : ℂ) ^ ρ * lineWeight824 B r n := by
    by_cases hn : n = 0
    · simp [hn, a, F]
    · have H (t : ℝ) : F n t = (a n / (n : ℂ)^ρ) * (K t / (n : ℂ)^(w t)) := by
        dsimp [F]
        rw [Complex.cpow_add _ _ (by exact_mod_cast hn)]
        ring
      simp_rw [H, integral_const_mul]
      change c * (_ * _) = _ * (c * _)
      ring
  have hab : 2 * α / (1 - ρ.re) = 2 * B := by dsimp [B]; ring
  unfold JrKnap1129
  rw [hab]
  change -c * (∫ t, K t * logDeriv _ (ρ + w t)) = _
  calc
    _ = c * ∫ t, (∑' n, F n t) := by
      simp_rw [fun t => (hs t).tsum_eq, mul_neg, integral_neg]
      ring
    _ = c * ∑' n, ∫ t, F n t := by rw [hint]
    _ = _ := by
      rw [← tsum_mul_left]
      exact tsum_congr hterm


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.Linnik1951.Task519
open MeasureTheory Filter Topology
theorem ks1129_rect_identity_b1122x (f : ℂ → ℂ) (a b : ℝ) (hab : a ≤ b)
    (hd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → DifferentiableAt ℂ f s) (T : ℝ) : Complex.I * ((∫ y : ℝ in -T..T, f ((b : ℂ) + (y : ℂ) * Complex.I)) -
      ∫ y : ℝ in -T..T, f ((a : ℂ) + (y : ℂ) * Complex.I)) =
    (∫ x : ℝ in a..b, f ((x : ℂ) + (T : ℂ) * Complex.I)) -
      ∫ x : ℝ in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) := by
  have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (⟨a, -T⟩ : ℂ) (⟨b, T⟩ : ℂ) ?_
  · dsimp only at H
    simp only [smul_eq_mul] at H
    linear_combination H
  · intro s hs
    rw [Complex.mem_reProdIm] at hs
    obtain ⟨h1, -⟩ := hs
    dsimp only at h1
    rw [Set.uIcc_of_le hab] at h1
    exact (hd s h1.1 h1.2).differentiableWithinAt


end LeanLab.Linnik1951.Task519

namespace LeanLab.Linnik1951.Task519
open MeasureTheory Filter Topology
theorem ks1129_strip_shift_b1122x (f : ℂ → ℂ) (a b : ℝ) (hab : a ≤ b)
    (hd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → DifferentiableAt ℂ f s)
    (ha : Integrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * Complex.I)))
    (hb : Integrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * Complex.I)))
    (g : ℝ → ℝ) (hg : Tendsto g atTop (𝓝 0))
    (hfg : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ g |s.im|) : ∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * Complex.I) =
      ∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * Complex.I) := by
  have hre : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by intro x y; simp
  have him : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by intro x y; simp
  set Hh : ℝ → ℂ := fun y => ∫ x : ℝ in a..b, f ((x : ℂ) + (y : ℂ) * Complex.I) with hHh
  have hH : ∀ y : ℝ, ‖Hh y‖ ≤ g |y| * |b - a| := by
    intro y
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    have := hfg ((x : ℂ) + (y : ℂ) * Complex.I) (by rw [hre]; exact hx.1.le)
      (by rw [hre]; exact hx.2)
    rwa [him] at this
  have hlim0 : Tendsto (fun T : ℝ => Hh T - Hh (-T)) atTop (𝓝 0) := by
    have hg2 : Tendsto (fun T : ℝ => 2 * |b - a| * g T) atTop (𝓝 0) := by
      simpa using hg.const_mul (2 * |b - a|)
    apply squeeze_zero_norm' _ hg2
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have h1 := hH T
    have h2 := hH (-T)
    rw [abs_neg, abs_of_nonneg hT] at h2
    rw [abs_of_nonneg hT] at h1
    calc ‖Hh T - Hh (-T)‖ ≤ ‖Hh T‖ + ‖Hh (-T)‖ := norm_sub_le _ _
      _ ≤ g T * |b - a| + g T * |b - a| := add_le_add h1 h2
      _ = 2 * |b - a| * g T := by ring
  have hva : Tendsto (fun T : ℝ => ∫ y : ℝ in -T..T, f ((a : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, f ((a : ℂ) + (y : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hvb : Tendsto (fun T : ℝ => ∫ y : ℝ in -T..T, f ((b : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, f ((b : ℂ) + (y : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have hlim1 := (hvb.sub hva).const_mul Complex.I
  have heq : (fun T : ℝ => Complex.I * ((∫ y : ℝ in -T..T, f ((b : ℂ) + (y : ℂ) * Complex.I)) -
      ∫ y : ℝ in -T..T, f ((a : ℂ) + (y : ℂ) * Complex.I))) =
      fun T : ℝ => Hh T - Hh (-T) := by
    funext T
    exact ks1129_rect_identity_b1122x f a b hab hd T
  rw [heq] at hlim1
  have h0 := tendsto_nhds_unique hlim1 hlim0
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have := (mul_eq_zero.mp h0).resolve_left hI
  exact (sub_eq_zero.mp this).symm


end LeanLab.Linnik1951.Task519

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real MeasureTheory DirichletCharacter Finset LeanLab.ExceptionalSet.TriangleKernel264
open scoped LSeries.notation
theorem ks1129_leaf_knapowski_weight_line_shift_824 {B : ℝ} {r n : ℕ}
    (hB : 0 < B) (hr : 2 ≤ r) (hn : 0 < n) :
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let lineWeight824 (B : ℝ) (r n : ℕ) : ℂ := ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    kerKnap1129 (2 * B) B (2 + t * Complex.I) ^ r / (n : ℂ) ^ (2 + t * Complex.I));
    let fourierWeight824 (B u : ℝ) (r : ℕ) : ℂ := ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    Complex.exp (((u * t : ℝ) : ℂ) * Complex.I) * (Real.sinc (B * t) : ℂ) ^ r);
    lineWeight824 B r n = fourierWeight824 B (2 * B * r - Real.log n) r := by
  intro kerKnap1129 lineWeight824 fourierWeight824
  let F := fun z : ℂ => Complex.exp ((2 * B * r - Real.log n : ℝ) * z) *
    (dslope (fun x : ℂ => Complex.sinh ((B : ℂ) * x)) 0 z / B) ^ r
  have hdiff : Differentiable ℂ F := by
    have hs : Differentiable ℂ (dslope (fun x : ℂ => Complex.sinh ((B : ℂ) * x)) 0) := by
      apply differentiableOn_univ.mp
      exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr (by fun_prop)
    dsimp only [F]
    fun_prop
  let u : ℝ := 2 * B * r - Real.log n
  have hformula {z : ℂ} (hz : z ≠ 0) :
      F z = Complex.exp ((u : ℂ) * z) * (Complex.sinh (B*z) / (B*z)) ^ r := by
    dsimp only [F,u]
    rw [dslope_of_ne _ hz, slope_def_field]
    simp [mul_comm, div_div]
  have hright (t : ℝ) : F (2 + t * Complex.I) =
      kerKnap1129 (2 * B) B (2 + t * Complex.I) ^ r / (n : ℂ) ^ (2 + t * Complex.I) := by
    set z : ℂ := 2 + t * Complex.I
    have hz : z ≠ 0 := by intro h; have := congrArg Complex.re h; simp [z] at this
    unfold kerKnap1129; rw [hformula hz,  mul_pow,  ← Complex.exp_nat_mul,  Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne')]
    have he : Complex.exp ((u : ℂ) * z) = Complex.exp (r * ((2 * B : ℝ) * z)) /
        Complex.exp (Complex.log (n : ℂ) * z) := by
      rw [← Complex.exp_sub]
      congr 1
      dsimp [u]
      push_cast
      ring
    rw [he, Complex.sinh]
    ring
  have hleft (t : ℝ) (ht : t ≠ 0) : F (t * Complex.I) =
      Complex.exp (((u*t : ℝ) : ℂ) * Complex.I) * (Real.sinc (B*t) : ℂ)^r := by
    have hBt : B*t ≠ 0 := mul_ne_zero hB.ne' ht
    rw [hformula (mul_ne_zero (by exact_mod_cast ht) Complex.I_ne_zero),
      ← mul_assoc (B : ℂ), Complex.sinh_mul_I, Real.sinc_of_ne_zero hBt]
    push_cast
    rw [← Complex.ofReal_mul B t, ← Complex.ofReal_sin, ← Complex.ofReal_div,
      mul_div_mul_right _ _ Complex.I_ne_zero]
    push_cast
    ring
  have hM (z : ℂ) (hz₀ : 0 ≤ z.re) (hz₂ : z.re ≤ 2) (ht : 1 ≤ |z.im|) :
      ‖F z‖ ≤ Real.exp (2 * |u|) * (Real.exp (2 * B) / B)^r / |z.im|^2 := by
    have hzpos : 0 < |z.im| := zero_lt_one.trans_le ht
    have hz : z ≠ 0 := by intro h; norm_num [h] at ht
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hu : u*z.re ≤ 2*|u| := by
      calc
        u*z.re ≤ |u| * z.re := mul_le_mul_of_nonneg_right (le_abs_self _) hz₀
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hz₂ (abs_nonneg u)]
    have hm := norm_sub_le (Complex.exp (B*z)) (Complex.exp (-(B*z)))
    simp only [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hm
    have hs : ‖Complex.sinh (B*z)‖ ≤ Real.exp (2*B) := by
      rw [Complex.sinh, norm_div, Complex.norm_ofNat]
      have h₁ : B*z.re ≤ 2*B := by nlinarith [mul_le_mul_of_nonneg_left hz₂ hB.le]
      have h₂ : -(B*z.re) ≤ 2*B := by nlinarith [mul_nonneg hB.le hz₀]
      linarith [Real.exp_le_exp.mpr h₁, Real.exp_le_exp.mpr h₂]
    rw [hformula hz, norm_mul, norm_pow, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hB, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hb : ‖Complex.sinh (B*z)‖ / (B*‖z‖) ≤ Real.exp (2*B) / B / |z.im| := by
      rw [div_div]
      exact div_le_div₀ (Real.exp_pos _).le hs (mul_pos hB hzpos)
        (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hB.le)
    calc
      _ ≤ Real.exp (2*|u|) * (Real.exp (2*B)/B/|z.im|)^r := by gcongr
      _ = Real.exp (2*|u|) * (Real.exp (2*B)/B)^r / |z.im|^r := by rw [div_pow]; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ ht hr)
  obtain ⟨C, hC⟩ := (isCompact_Icc.reProdIm (s := Set.Icc (0:ℝ) 2)
    (t := Set.Icc (-1:ℝ) 1) isCompact_Icc).exists_bound_of_continuousOn hdiff.continuous.continuousOn
  let M := Real.exp (2 * |u|) * (Real.exp (2 * B) / B)^r
  let D := 2 * (|C| + M)
  have hM₀ : 0 ≤ M := by dsimp [M]; positivity
  have hbound (z : ℂ) (h₀ : 0 ≤ z.re) (h₂ : z.re ≤ 2) :
      ‖F z‖ ≤ D * (1 + z.im^2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    by_cases ht : |z.im| ≤ 1
    · have hzm := hC z (Complex.mem_reProdIm.mpr ⟨⟨h₀,h₂⟩,abs_le.mp ht⟩)
      have hsq : z.im ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg z.im) ht 2
      dsimp [D]
      nlinarith [mul_le_mul_of_nonneg_left hsq (norm_nonneg (F z)), le_abs_self C]
    · have he := hM z h₀ h₂ (le_of_not_ge ht)
      rw [sq_abs, le_div_iff₀ (by nlinarith [sq_abs z.im, lt_of_not_ge ht] : 0 < z.im ^ 2)] at he
      change ‖F z‖ * z.im^2 ≤ M at he
      have hsq : 1 ≤ z.im^2 := by simpa using pow_le_pow_left₀ zero_le_one (le_of_not_ge ht) 2
      dsimp [D]
      nlinarith [mul_le_mul_of_nonneg_left hsq (norm_nonneg (F z)), abs_nonneg C]
  have hi (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 2) : Integrable (fun t : ℝ => F (x + t*Complex.I)) := by
    apply (integrable_inv_one_add_sq.const_mul D).mono'
    · apply Continuous.aestronglyMeasurable
      exact hdiff.continuous.comp (by fun_prop)
    · filter_upwards with t
      simpa using hbound ((x:ℂ) + t*Complex.I) (by simpa using hx) (by simpa using hx')
  have hlim : Filter.Tendsto (fun t : ℝ => D * (1 + t^2)⁻¹) Filter.atTop (nhds 0) := by
    have H : Filter.Tendsto (fun t : ℝ => 1 + t^2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun x : ℝ => show x^2 ≤ 1+x^2 by linarith) (Filter.tendsto_pow_atTop (by norm_num))
    simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp H).const_mul D
  have h := LeanLab.Linnik1951.Task519.ks1129_strip_shift_b1122x F 0 2 (by norm_num)
    (fun z _ _ => hdiff z) (hi 0 le_rfl (by norm_num)) (hi 2 (by norm_num) le_rfl)
    _ hlim (by intro z h₁ h₂; simpa using hbound z h₁ h₂)
  simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_ofNat, hright] at h
  unfold lineWeight824 fourierWeight824
  congr 1
  rw [← h]
  apply integral_congr_ae
  have hne : ∀ᵐ t : ℝ, t ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hne] with t ht
  exact hleft t ht


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Complex Set DirichletCharacter
open Real MeasureTheory LeanLab.ExceptionalSet.TriangleKernel264
open Real DirichletCharacter
open Real
open Real
open Complex
open Real MeasureTheory FourierTransform LeanLab.ExceptionalSet.TriangleKernel264
theorem ks1129_leaf_knapowski_sinc_square_support_824 {B u : ℝ} (hB : 0 < B) (hu : 2 * B < |u|) : (∫ t : ℝ, Complex.exp (((u * t : ℝ) : ℂ) * Complex.I) *
      (Real.sinc (B * t) : ℂ) ^ 2) = 0 := by
  let c := B / Real.pi
  let y := -u / (2 * Real.pi)
  have hc : 0 < c := div_pos hB Real.pi_pos
  have hy : 1 ≤ |y / c| := by
    have hratio : y / c = -u / (2 * B) := by dsimp [y,c]; field_simp
    rw [hratio, abs_div, abs_neg, abs_of_pos (mul_pos (by norm_num) hB), le_div_iff₀ (by positivity), one_mul]
    exact hu.le
  have h := fourier_scaled_sinc_sq hc y
  rw [max_eq_left (by linarith : 1 - |y / c| ≤ 0), mul_zero, Complex.ofReal_zero,
    Real.fourier_real_eq_integral_exp_smul] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards with t
  have h1 : -2 * Real.pi * t * y = u * t := by dsimp [y]; field_simp
  have h2 : Real.pi * (c * t) = B * t := by dsimp [c]; field_simp
  simp only [h1, h2, smul_eq_mul, Complex.ofReal_pow]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Complex Set DirichletCharacter
open Real MeasureTheory LeanLab.ExceptionalSet.TriangleKernel264
open Real DirichletCharacter
open Real
open Real
open Complex
open Real MeasureTheory FourierTransform LeanLab.ExceptionalSet.TriangleKernel264
open Real MeasureTheory Set LeanLab.ExceptionalSet.TriangleKernel264
theorem ks1129_leaf_knapowski_sinc_support_step_824 {B u : ℝ} {r : ℕ} (hB : 0 < B) (hr : 2 ≤ r)
    (hprev : ∀ v ∈ Ioc (-1:ℝ) 1, (∫ t : ℝ, Complex.exp ((((u + B * v) * t : ℝ) : ℂ) *
      Complex.I) * (Real.sinc (B * t) : ℂ) ^ r) = 0) : (∫ t : ℝ, Complex.exp (((u * t : ℝ) : ℂ) * Complex.I) *
      (Real.sinc (B * t) : ℂ) ^ (r+1)) = 0 := by
  let K := fun (v t : ℝ) => Complex.exp ((((u + B * v) * t : ℝ) : ℂ) * Complex.I) *
    (Real.sinc (B * t) : ℂ) ^ r
  let μ := volume.restrict (Ioc (-1:ℝ) 1)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])
  have hg : Integrable (fun t : ℝ => Real.sinc (Real.pi * t) ^ 2) := sinc_sq_integrable.re
  have hs (t : ℝ) : Real.pi * (B / Real.pi * t) = B * t := by field_simp
  have hscaled : Integrable (fun t : ℝ => Real.sinc (B * t) ^ 2) := by
    simpa only [hs] using hg.comp_mul_left' (div_pos hB Real.pi_pos).ne'
  have hprod : Integrable (Function.uncurry K) (μ.prod volume) := by
    apply (hscaled.comp_snd μ).mono'
    · apply Continuous.aestronglyMeasurable
      dsimp [Function.uncurry, K]
      fun_prop
    · filter_upwards with p
      change ‖Complex.exp _ * _ ^ r‖ ≤ _
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      rw [← sq_abs]
      exact pow_le_pow_of_le_one (abs_nonneg _) (Real.abs_sinc_le_one _) hr
  have hzero : (∫ t : ℝ, ∫ v, K v t ∂μ) = 0 := by
    rw [← integral_integral_swap hprod]
    exact setIntegral_eq_zero_of_forall_eq_zero hprev
  have hbox (w : ℝ) : (∫ v in Ioc (-1:ℝ) 1, Complex.exp (((w*v : ℝ) : ℂ) * Complex.I)) =
      2 * (Real.sinc w : ℂ) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    by_cases hw : w = 0
    · simp [hw]; norm_num
    have h := intervalIntegral.integral_comp_mul_left (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      hw (a := -1) (b := 1)
    simp only [mul_neg, mul_one, integral_exp_mul_I_eq_sinc, Complex.real_smul] at h
    rw [h]
    push_cast
    field_simp [show (w : ℂ) ≠ 0 by exact_mod_cast hw]
  have hinner (t : ℝ) : (∫ v, K v t ∂μ) = 2 * (Complex.exp (((u*t:ℝ):ℂ) * Complex.I) *
      (Real.sinc (B*t):ℂ) ^ (r+1)) := by
    have hsplit (v : ℝ) : K v t = (Complex.exp (((u*t:ℝ):ℂ) * Complex.I) *
        (Real.sinc (B*t):ℂ)^r) * Complex.exp ((((B*t)*v:ℝ):ℂ) * Complex.I) := by
      dsimp [K]
      rw [mul_right_comm _ (_ ^ r), ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [hsplit]
    rw [integral_const_mul, show (∫ v, Complex.exp (↑(B*t*v) * Complex.I) ∂μ) = _ from hbox (B*t)]
    ring
  simp_rw [hinner] at hzero
  rw [integral_const_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real MeasureTheory DirichletCharacter Finset LeanLab.ExceptionalSet.TriangleKernel264
open scoped LSeries.notation
theorem ks1129_leaf_knapowski_weight_support_824 {B u : ℝ} {r : ℕ} (hB : 0 < B)
    (hr : 2 ≤ r) (hu : B * r < |u|) :
    let fourierWeight824 (B u : ℝ) (r : ℕ) : ℂ := ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    Complex.exp (((u * t : ℝ) : ℂ) * Complex.I) * (Real.sinc (B * t) : ℂ) ^ r);
    fourierWeight824 B u r = 0 := by
  intro fourierWeight824
  have hraw (k : ℕ) (hk : 2 ≤ k) : ∀ v : ℝ, B * k < |v| →
      (∫ t : ℝ, Complex.exp (((v * t : ℝ) : ℂ) * Complex.I) *
        (Real.sinc (B * t) : ℂ) ^ k) = 0 := by
    induction k, hk using Nat.le_induction with
    | base =>
      intro v hv
      apply ks1129_leaf_knapowski_sinc_square_support_824 hB
      push_cast at hv
      linarith
    | succ k hk ih =>
      intro v hv
      apply ks1129_leaf_knapowski_sinc_support_step_824 hB hk
      intro y hy
      apply ih
      have hy' : |y| ≤ 1 := abs_le.mpr ⟨hy.1.le, hy.2⟩
      have hBy : |B * y| ≤ B := by
        rw [abs_mul, abs_of_pos hB]
        exact mul_le_of_le_one_right hB.le hy'
      have htri := abs_sub (v + B * y) (B * y)
      rw [add_sub_cancel_right] at htri
      push_cast at hv
      linarith
  unfold fourierWeight824
  rw [hraw r hr u hu, mul_zero]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Complex Set DirichletCharacter
open Real MeasureTheory LeanLab.ExceptionalSet.TriangleKernel264
open Real DirichletCharacter
open Real
open Real
theorem ks1129_leaf_knapowski_window_indices_824 {X α d c₁ c₂ : ℝ} {n r : ℕ}
    (hX : 0 < X) (hα : 0 < α) (hd : 0 < d) (hn : 0 < n)
    (hr₁ : c₁ * (d * Real.log X) ≤ r) (hr₂ : (r : ℝ) ≤ c₂ * (d * Real.log X))
    (hu : |2 * (α / d) * r - Real.log n| ≤ (α / d) * r) : n ∈ Finset.Icc ⌈X ^ (α * c₁)⌉₊ ⌊X ^ (3 * α * c₂)⌋₊ := by
  have hlo : α * c₁ * Real.log X ≤ α / d * r := by
    calc
      _ = α / d * (c₁ * (d * Real.log X)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hr₁ (div_pos hα hd).le
  have hhi : α / d * r ≤ α * c₂ * Real.log X := by
    calc
      _ ≤ α / d * (c₂ * (d * Real.log X)) := mul_le_mul_of_nonneg_left hr₂ (div_pos hα hd).le
      _ = _ := by field_simp
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu
  rw [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (Real.rpow_nonneg hX.le _)]
  constructor <;>
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp <;>
    rw [Real.log_rpow hX] <;> linarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Complex Set DirichletCharacter
open Real MeasureTheory LeanLab.ExceptionalSet.TriangleKernel264
open Real DirichletCharacter
open Real
theorem ks1129_leaf_knapowski_window_weight_824 {X n α c δ : ℝ} (hX : 1 ≤ X) (hn : 1 ≤ n) (hα : 0 < α)
    (hc : 0 ≤ c) (hδ : 0 < δ) (hwindow : n ≤ X ^ (3 * α * c)) : δ / α * Real.log n / n ^ (1 - δ) ≤
      3 * c * Real.exp ((3 * α * c + 1) * (δ * Real.log X)) / n := by
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  let L := δ * Real.log X
  have hL : 0 ≤ L := mul_nonneg hδ.le (Real.log_nonneg hX)
  have hlog := Real.log_le_log hn0 hwindow
  rw [Real.log_rpow hX0] at hlog
  have hpow : n ^ δ ≤ Real.exp ((3 * α * c) * L) := by
    rw [Real.rpow_def_of_pos hn0]
    exact Real.exp_le_exp.mpr (by dsimp [L]; nlinarith [mul_le_mul_of_nonneg_right hlog hδ.le])
  have hcoef : δ / α * Real.log n ≤ 3 * c * L := by
    have := mul_le_mul_of_nonneg_left hlog (div_pos hδ hα).le
    calc
      _ ≤ δ / α * (3 * α * c * Real.log X) := this
      _ = _ := by dsimp [L]; field_simp
  rw [Real.rpow_sub hn0, Real.rpow_one, div_div_eq_mul_div, div_le_div_iff_of_pos_right hn0]
  calc
    _ ≤ (3 * c * L) * Real.exp ((3 * α * c) * L) :=
      mul_le_mul hcoef hpow (Real.rpow_nonneg hn0.le _) (by positivity)
    _ ≤ (3 * c * Real.exp L) * Real.exp ((3 * α * c) * L) := by
      gcongr
      linarith [Real.add_one_le_exp L]
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [L]
      ring


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
theorem ks1129_leaf_knapowski_display36_1129 :
    let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
    let lamKnap1129 (m : ℕ) (ρ : ℂ) : ℝ := ((1 - ρ.re) * Real.log (m * (1 + |ρ.im|)));
    let fourierWeight824 (B u : ℝ) (r : ℕ) : ℂ := ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    Complex.exp (((u * t : ℝ) : ℂ) * Complex.I) * (Real.sinc (B * t) : ℂ) ^ r);
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let JrKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ α : ℝ) (ρ : ℂ)
    (r : ℕ) : ℂ := (-(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (2 + t * Complex.I) ^ r *
      logDeriv (fKnap1129 χ₁ χ δ₁) (ρ + (2 + t * Complex.I)));
    let lineWeight824 (B : ℝ) (r n : ℕ) : ℂ := ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    kerKnap1129 (2 * B) B (2 + t * Complex.I) ^ r / (n : ℂ) ^ (2 + t * Complex.I));
    let charFactor824 {m : ℕ} (χ₁ χ : DirichletCharacter ℂ m) (d : ℝ) (n : ℕ) : ℂ := (χ (n : ZMod m) * (1 + χ₁ (n : ZMod m) * (((n : ℝ) ^ (-d) : ℝ) : ℂ)));
    ∀ c₁₂ c₁₃ α : ℝ, 0 < c₁₂ → c₁₂ ≤ c₁₃ → 1 < α →
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      β₁ < 1 → χ₁ * χ₁ = 1 → χ ≠ 1 →
      ∀ ρ : ℂ, 1 / 2 ≤ ρ.re → ρ.re < 1 →
      ∀ r : ℕ, 2 ≤ r → c₁₂ * lamKnap1129 m ρ ≤ r → (r : ℝ) ≤ c₁₃ * lamKnap1129 m ρ →
        ‖JrKnap1129 χ₁ χ (1 - β₁) α ρ r‖ ≤
          3 * c₁₃ * Real.exp ((3 * α * c₁₃ + 1) * lamKnap1129 m ρ) *
            primePowSum1129 χ₁ (1 - β₁) (α * c₁₂) (3 * α * c₁₃) (m * (1 + |ρ.im|)) := by
  intro primePowSum1129 lamKnap1129 fourierWeight824 fKnap1129 kerKnap1129 JrKnap1129 lineWeight824 charFactor824
  intro c₁₂ c₁₃ α h12 h13 hα m hm χ₁ χ β₁ hβ hχ₁ _ ρ hρ hρ' r hr hr₁ hr₂
  let X : ℝ := m * (1 + |ρ.im|)
  let gap := 1 - ρ.re
  let B := α / gap
  have hmpos : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hX : 1 ≤ X := by
    dsimp [X]
    nlinarith [mul_nonneg (zero_le_one.trans hmpos) (abs_nonneg ρ.im)]
  have hδ : 0 < gap := sub_pos.mpr hρ'
  have hB : 0 < B := div_pos (by linarith) hδ
  let W := (Finset.Icc ⌈X ^ (α * c₁₂)⌉₊ ⌊X ^ (3 * α * c₁₃)⌋₊).filter IsPrimePow
  let b := charFactor824 χ₁ χ (1 - β₁)
  let lambdaValue := lamKnap1129 m ρ
  let C := 3 * c₁₃ * Real.exp ((3 * α * c₁₃ + 1) * lambdaValue)
  let a := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * b n / (n : ℂ) ^ ρ
  have hsum : JrKnap1129 χ₁ χ (1 - β₁) α ρ r = ∑ n ∈ W, a n * lineWeight824 B r n := by
    have hser := ks1129_leaf_knapowski_integrate_series_824 (d := 1 - β₁) (α := α) (ρ := ρ) (r := r) χ₁ χ (sub_pos.mpr hβ) (by linarith) hρ hρ' hr
    refine hser.trans ?_
    apply tsum_eq_sum
    intro n hn
    by_cases hp : IsPrimePow n
    · have hn0 := hp.one_lt.trans' Nat.zero_lt_one
      rw [ks1129_leaf_knapowski_weight_line_shift_824 hB hr hn0]
      apply mul_eq_zero_of_right
      apply ks1129_leaf_knapowski_weight_support_824 hB hr
      by_contra! hu
      exact hn (Finset.mem_filter.mpr
        ⟨ks1129_leaf_knapowski_window_indices_824 (zero_lt_one.trans_le hX) (by linarith) hδ hn0
          hr₁ hr₂ hu, hp⟩)
    · simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]
  rw [hsum]
  change _ ≤ C * ∑ n ∈ W, (1 + (χ₁ (n : ZMod m)).re * (n : ℝ) ^ (-(1 - β₁))) / n
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro n hn
  obtain ⟨hnW, hp⟩ := Finset.mem_filter.mp hn
  have hn1 := hp.one_lt.le
  have hn0 := Nat.zero_lt_one.trans_le hn1
  let v := 1 + (χ₁ (n : ZMod m)).re * (n : ℝ) ^ (-(1 - β₁))
  have hb : ‖b n‖ ≤ v := ks1129_leaf_knapowski_coefficient_norm_824 χ₁ χ hχ₁ (by linarith) hn1
  have hv : 0 ≤ v := (norm_nonneg _).trans hb
  have hnX := (Nat.le_floor_iff (Real.rpow_nonneg (zero_le_one.trans hX) _)).mp
    (Finset.mem_Icc.mp hnW).2
  have hw := ks1129_leaf_knapowski_window_weight_824 hX (by exact_mod_cast hn1 : (1:ℝ) ≤ n)
    (show 0 < α by linarith) (show 0 ≤ c₁₃ by linarith) hδ hnX
  have hR : ‖lineWeight824 B r n‖ ≤ gap / α := by
    have h_lineWeight824 : ∀ (B : ℝ) (r n : ℕ), lineWeight824 B r n = (fun (B : ℝ) (r n : ℕ) => ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
        kerKnap1129 (2 * B) B (2 + t * Complex.I) ^ r / (n : ℂ) ^ (2 + t * Complex.I))) B r n := by
      intros
      rfl
    rw [h_lineWeight824]
    rw [ks1129_leaf_knapowski_weight_line_shift_824 hB hr hn0]
    have h := ks1129_leaf_knapowski_display35_824 (u := 2 * B * r - Real.log n) hB hr
    change ‖fourierWeight824 B _ r‖ ≤ _ at h
    refine h.trans ?_
    calc
      2 / (B * Real.pi) ≤ 1 / B := by
        rw [div_le_div_iff₀ (by positivity) hB]
        nlinarith [mul_le_mul_of_nonneg_left Real.pi_gt_three.le hB.le]
      _ = _ := by dsimp [B]; field_simp
  have hΛ : ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ Real.log n := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      using (ArithmeticFunction.vonMangoldt_le_log (n := n))
  dsimp only [a]
  rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hn0]
  calc
    _ ≤ (Real.log n * v / (n : ℝ) ^ ρ.re) * (gap / α) := by gcongr
    _ = (gap / α * Real.log n / (n : ℝ) ^ (1 - gap)) * v := by dsimp [gap]; ring_nf
    _ ≤ (C / n) * v := mul_le_mul_of_nonneg_right hw hv
    _ = _ := by dsimp [v]; ring


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_principal_pole_824 {q : ℕ} [NeZero q] : meromorphicOrderAt (1 : DirichletCharacter ℂ q).LFunction 1 = -1 := by
  apply (meromorphicOrderAt_eq_int_iff (n := -1) (LeanLab.Linnik.ExplicitFormula.meromorphicAt_LFunction (1 : DirichletCharacter ℂ q) 1)).2
  refine ⟨DirichletCharacter.LFunctionTrivChar₁ q, (DirichletCharacter.differentiable_LFunctionTrivChar₁ q).analyticAt 1,
    DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : z ≠ 1 := hz
  simp [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hn, Algebra.smul_def,
    sub_ne_zero.mpr hn, ← mul_assoc]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_exceptional_order_824 :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    ∃ b : ℝ, 0 < b ∧
    ∀ (q : ℕ) [NeZero q] (χ₁ χ : DirichletCharacter ℂ q) (β : ℝ), 2 ≤ q →
      1-b/Real.log q < β → β < 1 → χ₁ ≠ 1 → χ₁*χ₁ = 1 → χ₁.LFunction (β : ℂ) = 0 →
      χ ≠ 1 → meromorphicOrderAt (fKnap1129 χ₁ χ (1-β)) (β : ℂ) = 0 := by
  intro fKnap1129
  obtain ⟨b,hb,hsimple⟩ := LeanLab.ExceptionalSet.UpJ200.DeuringHeilbronnSplit1129.ks1129_ph_simple_exceptional_zero1129
  obtain ⟨c,c',hc,hc',hreg⟩ := LeanLab.PNTPort.DirichletZF.zero_free_region_real
  obtain ⟨K,hK,hBt⟩ := LeanLab.Linnik.ExplicitFormula.page_log_Bt_le
  refine ⟨min b (c/K), lt_min hb (by positivity), ?_⟩
  intro q _ χ₁ χ β hq hβ h1 hχ₁ hquad hz hχ
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 < Real.log q := Real.log_pos (by linarith)
  let d : ℂ := ((1-β : ℝ) : ℂ)
  have ht : (β:ℂ)+d=1 := by dsimp [d]; push_cast; ring
  have hne : (β:ℂ) ≠ 1 := by exact_mod_cast h1.ne
  have hm := LeanLab.Linnik.ExplicitFormula.meromorphicAt_LFunction χ (β:ℂ)
  have hm' := LeanLab.Linnik.ExplicitFormula.meromorphicAt_LFunction (χ*χ₁) ((β:ℂ)+d)
  change meromorphicOrderAt (χ.LFunction * ((χ*χ₁).LFunction ∘ (·+d))) (β:ℂ) = 0
  rw [meromorphicOrderAt_mul hm (meromorphicAt_comp_add_const_iff_meromorphicAt.mpr hm'),
    meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, ht]
  by_cases he : χ = χ₁
  · subst χ
    have hbound := div_le_div_of_nonneg_right (min_le_left b (c/K)) hlog.le
    have hm := hsimple q hq' q inferInstance χ₁ β le_rfl hχ₁ (by linarith) h1 hz
    rw [hquad, LeanLab.Linnik.ExplicitFormula.order_LFunction_of_ne_one χ₁ hne, hm,
      ks1129_leaf_knapowski_principal_pole_824]
    norm_num
  · have hp : χ*χ₁ ≠ 1 := by
      intro h
      apply he
      calc χ = χ*(χ₁*χ₁) := by rw [hquad,mul_one]
           _ = χ₁ := by rw [← mul_assoc,h,one_mul]
    have hBt' := hBt (q := q) (T := q) (t := 0) hq' le_rfl (by simp)
    have hBtpos : 0 < Real.log (LeanLab.PNTPort.DirichletZF.Bt q 0) :=
      Real.log_pos (LeanLab.PNTPort.DirichletZF.one_lt_Bt 0)
    have hbq := div_le_div_of_nonneg_right (min_le_right b (c/K)) hlog.le
    have hdiv := div_le_div_of_nonneg_left hc.le hBtpos hBt'
    have heq : c/K/Real.log q = c/(K*Real.log q) := by ring
    have hre : 1-c/Real.log (LeanLab.PNTPort.DirichletZF.Bt q 0) ≤ (β:ℂ).re := by
      rw [Complex.ofReal_re]; linarith
    have him : |(β:ℂ).im| ≤ c'/Real.log (LeanLab.PNTPort.DirichletZF.Bt q 0) := by
      simp only [Complex.ofReal_im,abs_zero]; positivity
    have hn : χ.LFunction (β:ℂ) ≠ 0 := fun hz' => he ((hreg q χ hχ).2 χ₁ hχ₁ _ _ hz' hz hre him hre him).1
    have hn' := (χ*χ₁).LFunction_ne_zero_of_one_le_re (.inl hp) (by simp : 1 ≤ (1:ℂ).re)
    have a := (DirichletCharacter.differentiable_LFunction hχ).analyticAt (β:ℂ)
    have a' := (DirichletCharacter.differentiable_LFunction hp).analyticAt 1
    rw [a.meromorphicOrderAt_eq,a.analyticOrderAt_eq_zero.mpr hn,
      a'.meromorphicOrderAt_eq,a'.analyticOrderAt_eq_zero.mpr hn']
    simp


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_left_absorption_824 {α δ X C : ℝ} (hα : 1 < α) (hd : 0 < δ)
    (hd1 : δ ≤ 1) (hX : 1 ≤ X) (hC : 0 ≤ C) (hCX : C ≤ X) {r : ℕ}
    (hr : 12 * (δ * Real.log X) ≤ r) : C * Real.log X * Real.exp (-(α/δ*r)) / (α/δ)^r ≤ 1 / α^r := by
  have hxp : 0 < X := by linarith
  have hlog := Real.log_nonneg hX
  have ha : 0 < α := by linarith
  have hB : 0 < α/δ := div_pos ha hd
  have hBr : 2 * Real.log X ≤ α/δ*r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hα.le) (Nat.cast_nonneg r : (0:ℝ) ≤ r), mul_nonneg hd.le hlog]
  have hex : Real.exp (-(α/δ*r)) ≤ (X^2)⁻¹ := by
    calc
      _ ≤ Real.exp (-(2*Real.log X)) := Real.exp_le_exp.mpr (neg_le_neg hBr)
      _ = _ := by rw [Real.exp_neg, show 2*Real.log X = Real.log (X^2) by simp [Real.log_pow], Real.exp_log (by positivity)]
  have hp : C * Real.log X * Real.exp (-(α/δ*r)) ≤ 1 := by
    have hu : C * Real.log X ≤ X^2 := by
      simpa [pow_two] using mul_le_mul hCX (Real.log_le_self hxp.le) hlog hxp.le
    simpa [(by positivity : X^2 ≠ 0)] using mul_le_mul hu hex (Real.exp_pos _).le (sq_nonneg X)
  have hal : α ≤ α/δ := by rw [le_div_iff₀ hd]; exact mul_le_of_le_one_right ha.le hd1
  exact div_le_div₀ zero_le_one hp (pow_pos ha _) (pow_le_pow_left₀ ha.le hal r)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
theorem ks1129_leaf_knapowski_left_box_824 {α δ u v : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hu : 0 ≤ u) (hv : 0 < v) {w : ℂ} (hx : w.re ≤ -u * δ) (hd : v * δ ≤ ‖w‖) :
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    ‖kerKnap1129 (2 * (α / δ)) (α / δ) w‖ ≤ Real.exp (-α * u) / (α * v) := by
  intro kerKnap1129
  let B := α / δ
  have hB : 0 < B := div_pos hα hδ
  have hw : w.re ≤ 0 := hx.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hδ.le)
  have h1 := ks1129_leaf_knapowski_kernel_envelope_824 B hB w
  change ‖kerKnap1129 (2 * B) B w‖ ≤ _ at h1
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hB.le hw)] at h1
  have hBd : B * δ = α := div_mul_cancel₀ _ hδ.ne'
  have he : 2 * B * w.re - B * w.re ≤ -α * u := by
    nlinarith [mul_le_mul_of_nonneg_left hx hB.le, congrArg (fun a : ℝ => a * u) hBd]
  have hden : α * v ≤ B * ‖w‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hd hB.le, congrArg (fun a : ℝ => a * v) hBd]
  exact h1.trans (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr he) (mul_pos hα hv) hden)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_left_majorant_824 {B : ℝ} (hB : 0 < B) {w : ℂ} (hw : w.re ≤ -1)
    {r : ℕ} (hr : 3 ≤ r) :
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    ‖kerKnap1129 (2*B) B w‖^r * (1 + |w.im|) ≤
      4 * Real.exp (-(B*r)) / (B^r * (1+w.im^2)) := by
  intro kerKnap1129
  have h1 : 1 ≤ ‖w‖ := (by linarith : 1 ≤ -w.re).trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  have hwpos : 0 < ‖w‖ := by linarith
  have hK := ks1129_leaf_knapowski_left_box_824 hB (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)≤1)
    hwpos (w := w) (by simpa using hw) (by simp)
  simp only [div_one, mul_one] at hK
  have hP := pow_le_pow_left₀ (norm_nonneg _) hK r
  rw [div_pow, mul_pow, ← Real.exp_nat_mul, show (r:ℝ)* -B = -(B*r) by ring] at hP
  have hIm := Complex.abs_im_le_norm w
  have hsq : 1+w.im^2 ≤ 2 * ‖w‖^2 := by
    have hs := pow_le_pow_left₀ (abs_nonneg w.im) hIm 2
    rw [sq_abs] at hs
    nlinarith [sq_nonneg (‖w‖-1)]
  have hfac : (1+|w.im|)*(1+w.im^2) ≤ 4 * ‖w‖^r := by
    calc
      _ ≤ (2*‖w‖)*(2*‖w‖^2) := mul_le_mul (by linarith) hsq (by positivity) (by positivity)
      _ = 4 * ‖w‖ ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hr) (by norm_num)
  refine (mul_le_mul_of_nonneg_right hP (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hfac (mul_nonneg (Real.exp_pos (-(B*r))).le (pow_nonneg hB.le r))]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_line_height_log_824 {q : ℕ} [NeZero q] (γ t : ℝ)
    (hx : 1 ≤ Real.log (q*(1+|γ|))) : Real.log (q*(|γ+t|+2)) ≤ 2 * Real.log (q*(1+|γ|)) * (1+|t|) := by
  let X : ℝ := q*(1+|γ|)
  have hqp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hX : 0 < X := by dsimp [X]; positivity
  have hprod : q*(|γ+t|+2) ≤ X*(2+|t|) := by
    dsimp [X]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [abs_add_le γ t, mul_nonneg (abs_nonneg γ) (abs_nonneg t), abs_nonneg γ]) hqp.le
  have hh := Real.log_le_log (by positivity) hprod
  rw [Real.log_mul hX.ne' (by positivity)] at hh
  change 1 ≤ Real.log X at hx
  change _ ≤ 2 * Real.log X * (1+|t|)
  nlinarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2+|t|),
    mul_nonneg (sub_nonneg.mpr hx) (abs_nonneg t), abs_nonneg t]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_left_euler_factor_824 {q p : ℕ} (χ : DirichletCharacter ℂ q)
    (hp : p.Prime) {s : ℂ} (hs : s.re ≤ -1/4) : let e := fun z : ℂ => 1 - χ (p : ZMod q) * (p : ℂ)^(-z)
    e s ≠ 0 ∧ ‖logDeriv e s‖ ≤
      ((2 : ℝ)^(1/4 : ℝ) / ((2 : ℝ)^(1/4 : ℝ)-1)) * Real.log p := by
  intro e
  let a := χ (p : ZMod q)
  let u := a * (p : ℂ)^(-s)
  let L := (2 : ℝ)^(1/4 : ℝ)
  have hL : 1 < L := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  by_cases hu : IsUnit (p : ZMod q)
  · have ha : ‖a‖ = 1 := χ.unit_norm_eq_one hu.unit
    have hn : L ≤ ‖u‖ := by
      dsimp only [u]
      rw [norm_mul, ha, one_mul, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
      exact (Real.rpow_le_rpow (by norm_num) hp2 (by norm_num : (0:ℝ) ≤ 1/4)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have hden : ‖u‖ - 1 ≤ ‖1-u‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le u (1 : ℂ)
    have hpos : 0 < ‖1-u‖ := by linarith
    refine ⟨norm_pos_iff.mp hpos, ?_⟩
    have hd : HasDerivAt e (u * Complex.log p) s := by
      have h := ((((hasDerivAt_id s).neg).const_cpow (c := (p : ℂ))
        (Or.inl (by exact_mod_cast hp.ne_zero))).const_mul a).const_sub 1
      convert h using 1
      · rfl
      · dsimp [u]; ring
    rw [logDeriv_apply, hd.deriv, norm_div, norm_mul, ← Complex.natCast_log,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
    change ‖u‖ * Real.log p / ‖1-u‖ ≤ L/(L-1) * Real.log p
    rw [div_le_iff₀ hpos, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have hb : ‖u‖ * (L-1) ≤ L * ‖1-u‖ := by nlinarith [mul_le_mul_of_nonneg_left hden (by linarith : 0 ≤ L)]
    nlinarith only [mul_le_mul_of_nonneg_right hb hlog]
  · have h0 := χ.map_nonunit hu
    have he : e = fun _ => (1:ℂ) := by funext z; simp [e,h0]
    rw [he]
    simp only [ne_eq, one_ne_zero, not_false_eq_true, logDeriv_const, Pi.zero_apply, norm_zero, true_and]
    exact mul_nonneg (div_nonneg (by linarith : 0 ≤ L) (by linarith : 0 ≤ L-1)) hlog


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_left_euler_product_824 {q k : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ k) {s : ℂ} (hs : s.re ≤ -1/4) : let E := fun z : ℂ => ∏ p ∈ q.primeFactors, (1 - χ (p : ZMod k) * (p : ℂ)^(-z))
    E s ≠ 0 ∧ ‖logDeriv E s‖ ≤
      ((2 : ℝ)^(1/4 : ℝ) / ((2 : ℝ)^(1/4 : ℝ)-1)) * Real.log q := by
  intro E
  let L := (2 : ℝ)^(1/4 : ℝ)
  have hL : 1 < L := Real.one_lt_rpow (by norm_num) (by norm_num)
  let e := fun p : ℕ => fun z : ℂ => 1 - χ (p : ZMod k) * (p : ℂ)^(-z)
  have hn (p : ℕ) (hp : p ∈ q.primeFactors) := ks1129_leaf_knapowski_left_euler_factor_824 χ
    (Nat.prime_of_mem_primeFactors hp) hs
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun p hp => (hn p hp).1), ?_⟩
  change ‖logDeriv (fun z => ∏ p ∈ q.primeFactors, e p z) s‖ ≤ _
  rw [logDeriv_fun_prod (fun p hp => (hn p hp).1) (fun p hp => by
    dsimp [e]; have hps := Complex.natCast_mem_slitPlane.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    fun_prop)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun p hp => (hn p hp).2)).trans ?_)
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ L/(L-1) by apply div_nonneg <;> linarith)
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  apply Real.log_le_log (Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd (NeZero.pos q) q.prod_primeFactors_dvd


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_left_gamma_824 : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (z : ℂ),
      (z.re ∈ Set.Icc (-1/2 : ℝ) (-1/4) ∨ z.re ∈ Set.Icc (5/4 : ℝ) (3/2)) →
        ‖logDeriv (DirichletCharacter.gammaFactor χ) z‖ ≤ A * Real.log (|z.im|+2) := by
  let K := Complex.reProdIm (Set.Icc (-1/2 : ℝ) (-1/4) ∪ Set.Icc (1/2 : ℝ) 3) (Set.Icc (-2 : ℝ) 2)
  have hK : IsCompact K := (isCompact_Icc.union isCompact_Icc).reProdIm isCompact_Icc
  have hn (w : ℂ) (hw : w ∈ K) : Complex.Gammaℝ w ≠ 0 := by
    intro h
    obtain ⟨n, he⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
    have hneg := congrArg Complex.re he
    simp at hneg
    rcases hw.1 with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · cases n with
      | zero => norm_num at hneg; linarith
      | succ n => push_cast at hneg; linarith [Nat.cast_nonneg n (α := ℝ)]
    · linarith [Nat.cast_nonneg n (α := ℝ)]
  have ha (w : ℂ) (hw : w ∈ K) : AnalyticAt ℂ Complex.Gammaℝ w := by
    convert (Complex.differentiable_Gammaℝ_inv.analyticAt w).inv (inv_ne_zero (hn w hw)) using 1
    ext x
    simp
  have hcont : ContinuousOn (fun w : ℂ => ‖logDeriv Complex.Gammaℝ w‖) K := by
    intro w hw
    exact (((ha w hw).deriv.continuousAt.div (ha w hw).continuousAt (hn w hw)).norm).continuousWithinAt
  obtain ⟨M,hM⟩ := hK.bddAbove_image hcont
  obtain ⟨B,hB,hhi⟩ := LeanLab.Linnik.ExplicitFormula.logDeriv_gf_strip
  let C := max 0 M
  have hC : 0 ≤ C := le_max_left _ _
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨B + C / Real.log 2, by positivity, ?_⟩
  intro q χ z hz
  have ht : Real.log 2 ≤ Real.log (|z.im|+2) := Real.log_le_log (by norm_num) (by linarith [abs_nonneg z.im])
  by_cases ht2 : 2 ≤ |z.im|
  · have hh := hhi q χ z.re z.im (by rcases hz with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩) ht2
    rw [Complex.re_add_im] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith [div_nonneg hC hl.le]) (hl.le.trans ht))
  · obtain ⟨a,ha1,hgf⟩ : ∃ a : ℕ, a ≤ 1 ∧ DirichletCharacter.gammaFactor χ = fun w => Complex.Gammaℝ (w+a) := by
      rcases χ.even_or_odd with he | ho
      · exact ⟨0, by norm_num, funext fun _ => by rw [he.gammaFactor_def]; simp⟩
      · exact ⟨1, le_rfl, funext fun _ => by rw [ho.gammaFactor_def]; simp⟩
    have hw : z+a ∈ K := by
      refine ⟨?_, ?_⟩
      · change (z+(a:ℂ)).re ∈ Set.Icc (-1/2 : ℝ) (-1/4) ∪ Set.Icc (1/2 : ℝ) 3
        simp only [Complex.add_re, Complex.natCast_re, Set.mem_union, Set.mem_Icc]
        interval_cases a <;> norm_num <;> rcases hz with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> first | left; constructor <;> linarith | right; constructor <;> linarith
      · change (z+(a:ℂ)).im ∈ Set.Icc (-2 : ℝ) 2
        simp only [Complex.add_im, Complex.natCast_im, add_zero]
        exact ⟨by linarith [(abs_le.mp (le_of_not_ge ht2)).1], by linarith [(abs_le.mp (le_of_not_ge ht2)).2]⟩
    have he : logDeriv (DirichletCharacter.gammaFactor χ) z = logDeriv Complex.Gammaℝ (z+a) := by
      rw [hgf]
      change logDeriv (Complex.Gammaℝ ∘ fun w : ℂ => w+a) z = _
      rw [logDeriv_comp (g := fun w : ℂ => w+a) (ha _ hw).differentiableAt
        (differentiableAt_id.add_const _)]
      simp
    rw [he]
    have hu : ‖logDeriv Complex.Gammaℝ (z+a)‖ ≤ M := hM (Set.mem_image_of_mem _ hw)
    have hscale : C ≤ C / Real.log 2 * Real.log (|z.im|+2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl]
      exact mul_le_mul_of_nonneg_left ht hC
    nlinarith [hu.trans (le_max_right 0 M), mul_nonneg hB (hl.le.trans ht)]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_primitive_left_824 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ z : ℂ,
      -1/2 ≤ z.re → z.re ≤ -1/4 → z.im ≠ 0 → χ.LFunction z ≠ 0 ∧
      ‖logDeriv χ.LFunction z‖ ≤ C * Real.log (q*(|z.im|+2)) := by
  obtain ⟨A,hA,hgamma⟩ := ks1129_leaf_knapowski_left_gamma_824
  obtain ⟨D,hD,hseries⟩ := LeanLab.Linnik.Decomp1532b2.norm_logDeriv_right_halfplane
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1+2*A+(4+D)/Real.log 2, by positivity, ?_⟩
  intro q _ χ hp z hlo hhi him
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hr : 1 < (1-z).re := by simp; linarith
  have hn : 1-z ≠ 1 := by intro he; rw [he,Complex.one_re] at hr; exact lt_irrefl _ hr
  have hf := LeanLab.Linnik.ExplicitFormula.logDeriv_fe_strip hp (by linarith : z.re ≤ 1/2)
    him ((χ⁻¹).LFunction_ne_zero_of_one_le_re (.inr hn) hr.le)
  refine ⟨hf.1, ?_⟩
  have hg := hgamma q χ z (Or.inl ⟨hlo,hhi⟩)
  have hg' := hgamma q χ⁻¹ (1-z) (Or.inr (by simp only [Complex.sub_re, Complex.one_re]; exact ⟨by linarith, by linarith⟩))
  simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at hg'
  have hh := hseries q χ⁻¹ (-z.im) (-z.re) ⟨by linarith, by linarith⟩
  have he : 1 + ((-z.re : ℝ) : ℂ) + Complex.I*((-z.im : ℝ) : ℂ) = 1-z := by
    apply Complex.ext <;> simp [sub_eq_add_neg]
  rw [he] at hh
  have hrec : 1 / (-z.re) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have ht : 2 ≤ |z.im|+2 := by linarith [abs_nonneg z.im]
  let H := Real.log (q*(|z.im|+2))
  have hq : Real.log q ≤ H := Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith) (by linarith))
  have htH : Real.log (|z.im|+2) ≤ H := Real.log_le_log (by linarith) (le_mul_of_one_le_left (by linarith) hq1)
  have hH := (Real.log_le_log (by norm_num) ht).trans htH
  have hab : 4+D ≤ (4+D)/Real.log 2 * H := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]; exact mul_le_mul_of_nonneg_left hH (by linarith)
  rw [logDeriv_apply, hf.2]
  have tri (a b c d : ℂ) : ‖a-b-c-d‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖ := by
    linarith [norm_sub_le (a-b-c) d, norm_sub_le (a-b) c, norm_sub_le a b]
  refine (tri _ _ _ _).trans ?_
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hq1)]
  change _ ≤ (1+2*A+(4+D)/Real.log 2)*H
  nlinarith [mul_le_mul_of_nonneg_left htH hA]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_character_left_824 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      -1/2 ≤ z.re → z.re ≤ -1/4 → z.im ≠ 0 → χ.LFunction z ≠ 0 ∧
      ‖logDeriv χ.LFunction z‖ ≤ C * Real.log (q*(|z.im|+2)) := by
  obtain ⟨C,hC,hp⟩ := ks1129_leaf_knapowski_primitive_left_824
  let L := (2:ℝ)^(1/4 : ℝ)
  have hL : 1 < L := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hD : 0 ≤ L/(L-1) := div_nonneg (by linarith) (by linarith)
  refine ⟨C+L/(L-1), by linarith, ?_⟩
  intro q _ χ z hlo hhi him
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  let E := fun s : ℂ => ∏ p ∈ q.primeFactors, (1-ψ (p : ZMod χ.conductor)*(p:ℂ)^(-s))
  have hprim := hp χ.conductor ψ χ.primitiveCharacter_isPrimitive z hlo hhi him
  have hE := ks1129_leaf_knapowski_left_euler_product_824 (q := q) ψ hhi
  have hz : z ≠ 1 := by intro h; simp [h] at him
  have he : χ.LFunction =ᶠ[nhds z] ψ.LFunction * E := by
    filter_upwards [eventually_ne_nhds hz] with w hw
    simpa only [ψ,E,Pi.mul_apply,DirichletCharacter.changeLevel_primitiveCharacter] using
      DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level ψ (s := w) (.inr hw)
  have hEa : AnalyticAt ℂ E z := by
    apply Finset.analyticAt_fun_prod
    intro p hp
    have hps := Complex.natCast_mem_slitPlane.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    fun_prop
  refine ⟨he.eq_of_nhds.trans_ne (mul_ne_zero hprim.1 hE.1), ?_⟩
  rw [(logDeriv_congr_nhds he).eq_of_nhds, logDeriv_mul z hprim.1 hE.1 (ψ.differentiableAt_LFunction _ (.inl hz)) hEa.differentiableAt]
  refine (norm_add_le _ _).trans ?_
  have hqp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hcp : (0:ℝ) < χ.conductor := by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  have ht : 1 ≤ |z.im|+2 := by linarith [abs_nonneg z.im]
  have hcq : (χ.conductor:ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  rw [add_mul]
  exact add_le_add (hprim.2.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (mul_le_mul_of_nonneg_right hcq (by linarith))) hC)) (hE.2.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log hqp (le_mul_of_one_le_right hqp.le ht)) hD))


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_product_left_824 :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) [NeZero q] (χ₁ χ : DirichletCharacter ℂ q) (β : ℝ) (z : ℂ),
      3/4 ≤ β → β < 1 → z.re = -1/2 → z.im ≠ 0 →
      ‖logDeriv (fKnap1129 χ₁ χ (1-β)) z‖ ≤ C * Real.log (q*(|z.im|+2)) := by
  intro fKnap1129
  obtain ⟨A,hA,hh⟩ := ks1129_leaf_knapowski_character_left_824
  refine ⟨2*A, by positivity, ?_⟩
  intro q _ χ₁ χ β z hlo hhi hx him
  let d : ℂ := ((1-β : ℝ) : ℂ)
  have h1 := hh q χ z (by linarith) (by linarith) him
  have hre : (z+d).re = z.re+(1-β) := by simp [d]
  have him' : (z+d).im = z.im := by simp [d]
  have h2 := hh q (χ*χ₁) (z+d) (by linarith) (by linarith) (by rwa [him'])
  rw [him'] at h2
  have hz : z ≠ 1 := by intro e; simp [e] at him
  have hz' : z+d ≠ 1 := by intro e; rw [e,Complex.one_re] at hre; linarith
  have hd := (χ*χ₁).differentiableAt_LFunction _ (.inl hz')
  have ht : DifferentiableAt ℂ (fun z : ℂ => z+d) z := differentiableAt_id.add_const _
  change ‖logDeriv (χ.LFunction * ((χ*χ₁).LFunction ∘ fun s : ℂ => s+d)) z‖ ≤ _
  rw [logDeriv_mul (f := χ.LFunction) (g := (χ*χ₁).LFunction ∘ fun s : ℂ => s+d) z h1.1 h2.1 (χ.differentiableAt_LFunction _ (.inl hz)) (hd.comp z ht),
    logDeriv_comp (f := (χ*χ₁).LFunction) (g := fun s : ℂ => s+d) hd ht]
  have hder : deriv (fun s : ℂ => s+d) z = 1 := ((hasDerivAt_id' z).add_const d).deriv
  rw [hder, mul_one]
  exact (norm_add_le _ _).trans (by linarith [h1.2,h2.2])


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_vertical_param_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    let weightedLog824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) (z : ℂ) : ℂ := (aKnap1129 α ρ z ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) z);
    weightedLog824 χ₁ χ β α ρ r ((ρ.re+x : ℝ)+(ρ.im+t : ℝ)*Complex.I) =
      let w : ℂ := (x:ℂ)+t*Complex.I
      kerKnap1129 (2*α/(1-ρ.re)) (α/(1-ρ.re)) w ^ r *
        logDeriv (fKnap1129 χ₁ χ (1-β)) (ρ+w) := by
  intro fKnap1129 kerKnap1129 aKnap1129 weightedLog824
  let w : ℂ := (x:ℂ)+t*Complex.I
  have he : (((ρ.re+x : ℝ):ℂ)+(ρ.im+t : ℝ)*Complex.I) = ρ+w := by
    apply Complex.ext <;> simp [w]
  have hn : ρ+w ≠ ρ := by
    intro e
    have h := congrArg Complex.re e
    simp [w] at h
    exact hx h
  unfold weightedLog824; unfold aKnap1129; rw [he, if_neg hn, add_sub_cancel_left]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
theorem ks1129_leaf_knapowski_coefficient_entire_824 {α : ℝ} (hα : 0 < α) {ρ : ℂ} (hρ : ρ.re < 1) :
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    Differentiable ℂ (aKnap1129 α ρ) := by
  intro kerKnap1129 aKnap1129
  let B : ℝ := α / (1 - ρ.re)
  have hB : 0 < B := div_pos hα (sub_pos.mpr hρ)
  let g := fun w : ℂ => Complex.sinh ((B : ℂ) * w)
  have hg : Differentiable ℂ (dslope g 0) := by
    apply differentiableOn_univ.mp
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr (by dsimp [g]; fun_prop)
  have hEq : aKnap1129 α ρ = fun z : ℂ => Complex.exp ((2 * B : ℝ) * (z-ρ)) *
      (dslope g 0 (z-ρ) / B) := by
    funext z
    by_cases hz : z = ρ
    · subst z
      have hd : HasDerivAt g (B : ℂ) 0 := by
        simpa [g, Function.comp_def] using (Complex.hasDerivAt_sinh ((B : ℂ) * 0)).comp 0
          ((hasDerivAt_id (0 : ℂ)).const_mul (B : ℂ))
      simp [aKnap1129, dslope_same, hd.deriv, hB.ne']
    · unfold aKnap1129; rw [ if_neg hz,  dslope_of_ne _ (sub_ne_zero.mpr hz),  slope_def_field]
      simp only [g, mul_zero, Complex.sinh_zero, sub_zero, smul_eq_mul, kerKnap1129, Complex.sinh]
      have hA : 2 * α / (1 - ρ.re) = 2 * B := by dsimp [B]; ring
      rw [hA]
      change Complex.exp _ * _ = Complex.exp _ * _
      congr 1
      change (Complex.exp ((B : ℂ) * (z - ρ)) - Complex.exp (-((B : ℂ) * (z - ρ)))) /
          (2 * (B : ℂ) * (z - ρ)) = _
      field_simp [show (B : ℂ) ≠ 0 by exact_mod_cast hB.ne', sub_ne_zero.mpr hz]
      <;> ring
  rw [hEq]
  fun_prop


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_weighted_mero_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β : ℝ) {α : ℝ} (hα : 0 < α) {ρ : ℂ} (hρ : ρ.re < 1) (r : ℕ) :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    let weightedLog824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) (z : ℂ) : ℂ := (aKnap1129 α ρ z ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) z);
    Meromorphic (fKnap1129 χ₁ χ (1-β)) ∧ Meromorphic (weightedLog824 χ₁ χ β α ρ r) := by
  intro fKnap1129 kerKnap1129 aKnap1129 weightedLog824
  let f := fKnap1129 χ₁ χ (1-β)
  have hf : Meromorphic f := fun z =>
    (LeanLab.Linnik.ExplicitFormula.meromorphicAt_LFunction χ z).mul
      (meromorphicAt_comp_add_const_iff_meromorphicAt.mpr
        (LeanLab.Linnik.ExplicitFormula.meromorphicAt_LFunction (χ*χ₁) (z+((1-β:ℝ):ℂ))))
  refine ⟨hf,fun z => ((ks1129_leaf_knapowski_coefficient_entire_824 hα hρ).analyticAt z).pow r |>.meromorphicAt.mul
    ((hf z).deriv.div (hf z))⟩


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
theorem ks1129_leaf_knapowski_left_small_824 :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let leftIntegral824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) : ℂ := ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    let w : ℂ := ((-1/2-ρ.re : ℝ) : ℂ) + t*Complex.I
    kerKnap1129 (2*α/(1-ρ.re)) (α/(1-ρ.re)) w ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) (ρ+w));
    let lamKnap1129 (m : ℕ) (ρ : ℂ) : ℝ := ((1 - ρ.re) * Real.log (m * (1 + |ρ.im|)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    let weightedLog824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) (z : ℂ) : ℂ := (aKnap1129 α ρ z ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) z);
    ∃ K : ℝ,
    ∀ (q : ℕ) [NeZero q] (χ₁ χ : DirichletCharacter ℂ q) (β α : ℝ) (ρ : ℂ) (r : ℕ),
      K ≤ (q:ℝ) → 3/4 ≤ β → β < 1 → 1 < α → 1/2 ≤ ρ.re → ρ.re < 1 →
      12 ≤ r → 12 * lamKnap1129 q ρ ≤ r →
      Integrable (fun t : ℝ => weightedLog824 χ₁ χ β α ρ r ((-1/2:ℝ)+t*Complex.I)) ∧
        ‖leftIntegral824 χ₁ χ β α ρ r‖ ≤ 1/α^r := by
  intro fKnap1129 kerKnap1129 leftIntegral824 lamKnap1129 aKnap1129 weightedLog824
  obtain ⟨C,hC,hh⟩ := ks1129_leaf_knapowski_product_left_824
  refine ⟨max (Real.exp 1) (4*C), ?_⟩
  intro q _ χ₁ χ β α ρ r hK hβ hβ' hα hlo hhi hr hr'
  let δ := 1-ρ.re
  let B := α/δ
  let X : ℝ := q*(1+|ρ.im|)
  have ha : 0 < α := by linarith
  have hd : 0 < δ := sub_pos.mpr hhi
  have hB : 0 < B := div_pos ha hd
  have hqx : (q:ℝ) ≤ X := le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg ρ.im])
  have he : Real.exp 1 ≤ X := ((le_max_left _ _).trans hK).trans hqx
  have hx : 1 ≤ Real.log X := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le he)).mpr he
  let D := 8*C*Real.log X*Real.exp (-(B*r))/B^r
  let w := fun t : ℝ => ((-1/2-ρ.re : ℝ) : ℂ) + t*Complex.I
  let F := fun t : ℝ => kerKnap1129 (2*B) B (w t)^r * logDeriv (fKnap1129 χ₁ χ (1-β)) (ρ+w t)
  have hbound : ∀ᵐ t : ℝ, ‖F t‖ ≤ D*(1+t^2)⁻¹ := by
    have hne : ∀ᵐ t : ℝ, t ≠ -ρ.im := ae_iff.mpr (by simp)
    filter_upwards [hne] with t ht
    have hwr : (w t).re = -1/2-ρ.re := by simp [w]
    have hwi : (w t).im = t := by simp [w]
    have hir : (ρ+w t).re = -1/2 := by rw [Complex.add_re,hwr]; ring
    have hii : (ρ+w t).im = ρ.im+t := by rw [Complex.add_im,hwi]
    have hlog := hh q χ₁ χ β _ hβ hβ' hir (by rw [hii]; intro he; apply ht; linarith)
    rw [hii] at hlog
    have H := hlog.trans (mul_le_mul_of_nonneg_left (ks1129_leaf_knapowski_line_height_log_824 ρ.im t hx) hC)
    have hn := ks1129_leaf_knapowski_left_majorant_824 hB (w := w t) (by linarith) (by omega : 3 ≤ r)
    rw [hwi] at hn
    dsimp only [F]; rw [norm_mul,norm_pow]
    calc
      _ ≤ ‖kerKnap1129 (2*B) B (w t)‖^r * (C*(2*Real.log X*(1+|t|))) :=
        mul_le_mul_of_nonneg_left H (by positivity)
      _ = (2*C*Real.log X) * (‖kerKnap1129 (2*B) B (w t)‖^r * (1+|t|)) := by ring
      _ ≤ (2*C*Real.log X) * (4 * Real.exp (-(B*r)) / (B^r * (1+t^2))) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
      _ = _ := by dsimp [D]; field_simp [hB.ne', show 1+t^2 ≠ 0 by positivity] <;> ring
  have hA : 2*α/(1-ρ.re) = 2*B := by dsimp [B,δ]; ring
  let u := fun t : ℝ => weightedLog824 χ₁ χ β α ρ r ((-1/2:ℝ)+t*Complex.I)
  have hu : Measurable u := (ks1129_leaf_knapowski_weighted_mero_824 χ₁ χ β ha hhi r).2.measurable.comp (by fun_prop)
  constructor
  · apply ((measurePreserving_add_left volume ρ.im).integrable_comp hu.aestronglyMeasurable).mp
    refine (integrable_inv_one_add_sq.const_mul D).mono' ((hu.comp (by fun_prop)).aestronglyMeasurable) ?_
    filter_upwards [hbound] with t ht
    have e := ks1129_leaf_knapowski_vertical_param_824 χ₁ χ β α ρ r (x := -1/2-ρ.re) (by linarith) t
    rw [show ρ.re+(-1/2-ρ.re)=-1/2 by ring,hA] at e
    change ‖u (ρ.im+t)‖ ≤ _
    exact (congrArg norm e).le.trans ht
  have hi := norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul D) hbound
  rw [integral_const_mul, integral_univ_inv_one_add_sq] at hi
  unfold leftIntegral824
  rw [hA]
  change ‖(((2*Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ, F t‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
  have hpi := Real.pi_pos
  rw [show (2*Real.pi)⁻¹*(D*Real.pi) = 4*C*Real.log X*Real.exp (-(B*r))/B^r by dsimp [D]; field_simp; ring]
  apply ks1129_leaf_knapowski_left_absorption_824 hα hd (by dsimp [δ]; linarith)
    (Real.one_le_exp (by norm_num : (0:ℝ)≤1) |>.trans he) (by positivity) (((le_max_right _ _).trans hK).trans hqx) hr'


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
theorem ks1129_leaf_knapowski_box_location_824 :
    let farBoxIndex824 (ρ z : ℂ) : Bool × ℕ × ℕ := ((decide (ρ.im ≤ z.im), ⌊(ρ.re-z.re) / (1-ρ.re)⌋₊,
    ⌊|z.im-ρ.im| / (1-ρ.re)⌋₊));
    let boxHeight824 (ρ : ℂ) (side : Bool) (j : ℕ) : ℝ := (ρ.im + (if side then 1 else -1) * ((j : ℝ) + 1 / 2) * (1-ρ.re));
    ∀ {ρ z : ℂ} (hρ : ρ.re < 1)
    {s : Bool} {i j : ℕ} (h : farBoxIndex824 ρ z = (s,i,j)), (1 - ((i : ℝ) + 2) * (1 - ρ.re) ≤ z.re) ∧
    |z.im - boxHeight824 ρ s j| ≤ (1 - ρ.re) / 2 ∧
    (j : ℝ) * (1 - ρ.re) ≤ |z.im - ρ.im| ∧
    |z.im - ρ.im| < (j + 1 : ℝ) * (1 - ρ.re) ∧
    (0 < i → (i : ℝ) * (1 - ρ.re) ≤ ρ.re - z.re) := by
  intro farBoxIndex824 boxHeight824 ρ z hρ s i j h
  have hδ := sub_pos.mpr hρ
  simp only [farBoxIndex824, Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  let u := (ρ.re - z.re) / (1 - ρ.re)
  let v := |z.im - ρ.im| / (1 - ρ.re)
  have hx := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one u)
  have hy := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one v)
  have hl := (le_div_iff₀ hδ).mp (Nat.floor_le (show 0 ≤ v by dsimp [v]; positivity))
  refine ⟨by linarith, ?_, hl, hy, ?_⟩
  · unfold boxHeight824
    change (⌊v⌋₊ : ℝ) * (1-ρ.re) ≤ _ at hl
    change |z.im - (ρ.im + (if decide (ρ.im ≤ z.im) then 1 else -1) * ((⌊v⌋₊ : ℝ) + 1/2) * (1-ρ.re))| ≤ _
    generalize (⌊v⌋₊ : ℝ) = J at hl hy ⊢
    by_cases hz : ρ.im ≤ z.im
    · simp only [hz, decide_true, ite_true, one_mul]
      rw [abs_of_nonneg (sub_nonneg.mpr hz)] at hl hy
      rw [abs_le]; constructor <;> nlinarith
    · simp [hz]
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hz))] at hl hy
      rw [abs_le]; constructor <;> nlinarith
  · intro hi
    have hu : 0 ≤ u := (Nat.floor_pos.mp hi).trans' zero_le_one
    exact (le_div_iff₀ hδ).mp (Nat.floor_le hu)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
theorem ks1129_leaf_knapowski_box_log_824 {q : ℕ} (hq : 2 ≤ q) (ρ : ℂ) (hlo : 1 / 2 ≤ ρ.re)
    (hhi : ρ.re < 1) (s : Bool) (j : ℕ) :
    let boxHeight824 (ρ : ℂ) (side : Bool) (j : ℕ) : ℝ := (ρ.im + (if side then 1 else -1) * ((j : ℝ) + 1 / 2) * (1-ρ.re));
    Real.log (q * (1 + |boxHeight824 ρ s j|)) ≤
      ((j : ℝ) + 2) * Real.log (q * (1 + |ρ.im|)) := by
  intro boxHeight824
  let X : ℝ := q * (1 + |ρ.im|)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hX : 2 ≤ X := by dsimp [X]; nlinarith [mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) (abs_nonneg ρ.im)]
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hb : |boxHeight824 ρ s j| ≤ |ρ.im| + ((j : ℝ) + 1 / 2) * (1 - ρ.re) := by
    unfold boxHeight824
    refine (abs_add_le _ _).trans_eq ?_
    simp only [abs_mul, abs_of_nonneg (show 0 ≤ (j : ℝ) + 1 / 2 by linarith),
      abs_of_nonneg (sub_pos.mpr hhi).le]
    cases s <;> norm_num
  have he : q * (1 + |boxHeight824 ρ s j|) ≤ X * ((j : ℝ) + 2) := by
    dsimp [X]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    nlinarith [mul_nonneg hj (abs_nonneg ρ.im), mul_nonneg hj (show 0 ≤ ρ.re by linarith),
      abs_nonneg ρ.im]
  have hp : (j : ℝ) + 2 ≤ (2 : ℝ) ^ (j+1) := by
    exact_mod_cast Nat.succ_le_of_lt (show j+1 < 2^(j+1) from Nat.lt_two_pow_self)
  have hl := Real.log_le_log (show 0 < (j : ℝ)+2 by positivity) hp
  rw [Real.log_pow] at hl
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ)) hX
  have h := Real.log_le_log (show 0 < (q : ℝ) * (1 + |boxHeight824 ρ s j|) by positivity) he
  rw [Real.log_mul (by linarith : X ≠ 0) (by positivity)] at h
  change _ ≤ ((j : ℝ) + 2) * Real.log X
  push_cast at hl
  nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ (j : ℝ)+1 by positivity)]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
theorem ks1129_leaf_knapowski_induced_euler_count_824 {q k : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ k) (t : ℝ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, -1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im - t| ≤ 1 / 2) : let E := fun s : ℂ => ∏ p ∈ q.primeFactors, (1 - ψ (p : ZMod k) * (p : ℂ) ^ (-s))
    ∑ z ∈ S, (analyticOrderNatAt E z : ℝ) ≤ 4 * Real.log q / Real.log (4 / 3) := by
  intro E
  let c := (2 : ℂ) + (t : ℂ) * Complex.I
  have hcre : c.re = 2 := by simp [c]
  have hcim : c.im = t := by simp [c]
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  have hprod : ∏ p ∈ q.primeFactors, (p : ℝ) ≤ q := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hq0 q.prod_primeFactors_dvd
  have hinner {z : ℂ} (hz : z ∈ S) : z ∈ Metric.closedBall c 3 := by
    obtain ⟨ha, hb, hd⟩ := hS z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hn := Complex.norm_le_abs_re_add_abs_im (z - c)
    simp only [Complex.sub_re, Complex.sub_im, hcre, hcim, abs_of_nonpos (show z.re - 2 ≤ 0 by linarith)] at hn
    linarith
  have hnorm (p : ℕ) (hp : p ∈ q.primeFactors) (z : ℂ) :
      ‖ψ (p : ZMod k) * (p : ℂ) ^ (-z)‖ ≤ (p : ℝ) ^ (-z.re) := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.prime_of_mem_primeFactors hp).pos,
      Complex.neg_re]
    exact mul_le_of_le_one_left (by positivity) (DirichletCharacter.norm_le_one ψ _)
  have hupper (z : ℂ) (hz : z ∈ Metric.sphere c 4) : ‖E z‖ ≤ (q : ℝ) ^ 3 := by
    have hdist : ‖z - c‖ = 4 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hre := Complex.abs_re_le_norm (z - c)
    rw [Complex.sub_re, hcre, hdist, abs_le] at hre
    change ‖∏ p ∈ q.primeFactors, _‖ ≤ _
    rw [norm_prod]
    calc
      _ ≤ ∏ p ∈ q.primeFactors, (p : ℝ) ^ 3 := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have hpw : (p : ℝ) ^ (-z.re) ≤ (p : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        rw [Real.rpow_two] at hpw
        have ht := norm_sub_le (1 : ℂ) (ψ (p : ZMod k) * (p : ℂ) ^ (-z))
        rw [norm_one] at ht
        nlinarith [hnorm p hp z, mul_nonneg (show 0 ≤ (p : ℝ) ^ 2 by positivity)
          (show 0 ≤ (p : ℝ) - 2 by linarith)]
      _ = (∏ p ∈ q.primeFactors, (p : ℝ)) ^ 3 := Finset.prod_pow _ _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hprod 3
  have hlower : (q : ℝ)⁻¹ ≤ ‖E c‖ := by
    change _ ≤ ‖∏ p ∈ q.primeFactors, _‖
    rw [norm_prod]
    have hP : 0 < ∏ p ∈ q.primeFactors, (p : ℝ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    calc
      _ ≤ (∏ p ∈ q.primeFactors, (p : ℝ))⁻¹ := inv_anti₀ hP hprod
      _ = ∏ p ∈ q.primeFactors, (p : ℝ)⁻¹ := by simp
      _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun p hp => by positivity) fun p hp => ?_
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have hpow := hnorm p hp c
        rw [hcre, Real.rpow_neg (by positivity), Real.rpow_two] at hpow
        have ht := norm_sub_norm_le (1 : ℂ) (ψ (p : ZMod k) * (p : ℂ) ^ (-c))
        rw [norm_one] at ht
        have hrec : (p : ℝ)⁻¹ + ((p : ℝ)^2)⁻¹ ≤ 1 := by
          field_simp
          nlinarith [sq_nonneg ((p : ℝ) - 1)]
        linarith
  have hpos : 0 < ‖E c‖ := lt_of_lt_of_le (by positivity) hlower
  have hE : AnalyticOnNhd ℂ E (Metric.closedBall c 4) := by
    intro z _
    apply Finset.analyticAt_fun_prod
    intro p hp
    have hps := Complex.natCast_mem_slitPlane.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    fun_prop
  have hJ := (LeanLab.PNTPort.DirichletZF.U1482.jensen_count (r := 3) (R := 4)
    (by norm_num) (by norm_num) (by nlinarith [sq_nonneg ((q : ℝ) - 1)] : 1 ≤ (q : ℝ)^3)
    hE (norm_pos_iff.mp hpos) hupper).2 S (fun _ hz => hinner hz)
  refine hJ.trans (div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by norm_num)))
  rw [show 4 * Real.log (q : ℝ) = Real.log ((q : ℝ) ^ 4) by simp [Real.log_pow]]
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ hpos]
  calc
    (q : ℝ) ^ 3 = (q : ℝ) ^ 4 * (q : ℝ)⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlower (by positivity)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
