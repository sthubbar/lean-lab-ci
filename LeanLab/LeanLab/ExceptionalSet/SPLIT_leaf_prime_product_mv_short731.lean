import LeanLab.ExceptionalSet.PrimeProductGallagher731

/-!
Prime product case of Brüdern and Perelli 1998, page 363.
Source https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.DeuringHeilbronnSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula
private theorem simple_exceptional_zero1129 : ∃ b : ℝ, 0 < b ∧ ∀ T : ℝ, 2 ≤ T →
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

namespace LeanLab.ExceptionalSet.UpJ200.DeuringHeilbronnSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula
private theorem deuring_heilbronn_of_knapowski1129
    (hK : (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ T : ℝ, 2 ≤ T → ∀ (m : ℕ) (_ : NeZero m) (χ ψ : DirichletCharacter ℂ m) (β : ℝ),
      (m : ℝ) ≤ T → χ ≠ 1 → 1 - c₁ / Real.log T < β → β < 1 →
      χ.LFunction (β : ℂ) = 0 →
        ∀ ρ : ℂ, ρ ≠ 1 → ψ.LFunction ρ = 0 → |ρ.im| ≤ T →
          ¬ (ψ = χ ∧ ρ = (β : ℂ)) →
          ρ.re ≤ 1 - c₂ / Real.log T *
            Real.log (Real.exp 1 * c₁ / ((1 - β) * Real.log T)))) : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ T : ℝ, 2 ≤ T → ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      (r : ℝ) ≤ T → χ.IsPrimitive → χ ≠ 1 → 1 - c₁ / Real.log T < β → β < 1 →
      χ.LFunction (β : ℂ) = 0 →
        mult χ (β : ℂ) = 1 ∧
        ∀ (q : ℕ) (_ : NeZero q) (ψ : DirichletCharacter ℂ q), (q : ℝ) ≤ T →
          ψ.IsPrimitive → ∀ ρ : ℂ, ψ.LFunction ρ = 0 → |ρ.im| ≤ T →
            ¬ (q = r ∧ HEq ψ χ ∧ ρ = (β : ℂ)) →
            ρ.re ≤ 1 - c₂ / Real.log T *
              Real.log (Real.exp 1 * c₁ / ((1 - β) * Real.log T)) := by
  obtain ⟨k₁, k₂, hk₁, hk₂, hK⟩ := hK
  obtain ⟨b, hb, hsimple⟩ := simple_exceptional_zero1129
  have hc₁ : 0 < min (k₁ / 2) b := lt_min (by positivity) hb
  refine ⟨min (k₁ / 2) b, k₂ / 2, hc₁, by positivity, ?_⟩
  intro T hT r hr0 χ β hr hprim hχ hβ hβ1 hzero
  have hlT : 0 < Real.log T := Real.log_pos (by linarith)
  have hβb : 1 - b / Real.log T ≤ β := by
    have : min (k₁ / 2) b / Real.log T ≤ b / Real.log T :=
      div_le_div_of_nonneg_right (min_le_right _ _) hlT.le
    linarith
  refine ⟨hsimple T hT r hr0 χ β hr hχ hβb hβ1 hzero, ?_⟩
  intro q hq0 ψ hq hψprim ρ hρ0 hρT hexc
  have := hr0
  have := hq0
  have : NeZero (r * q) := ⟨mul_ne_zero (NeZero.ne r) (NeZero.ne q)⟩
  -- the excluded pair is the same after inducing to modulus `r q`
  have hexc' : ¬ (changeLevel (dvd_mul_left q r) ψ = changeLevel (dvd_mul_right r q) χ ∧
      ρ = (β : ℂ)) := by
    rintro ⟨h, hρβ⟩
    have hc : q = r := by
      have h2 := congrArg conductor h
      rw [conductor_changeLevel, conductor_changeLevel] at h2
      have h3 : conductor ψ = q := hψprim
      have h4 : conductor χ = r := hprim
      omega
    subst hc
    exact hexc ⟨rfl, heq_of_eq (changeLevel_injective _ h), hρβ⟩
  -- `ρ = 1` is not a zero
  have hρ1 : ρ ≠ 1 := by
    rintro rfl
    by_cases hψ : ψ = 1
    · subst hψ
      have hq1 : q = 1 := by
        have h := hψprim
        rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at h
        exact h.symm
      subst hq1
      rw [DirichletCharacter.LFunction_modOne_eq] at hρ0
      exact riemannZeta_one_ne_zero hρ0
    · exact ψ.LFunction_ne_zero_of_one_le_re (Or.inl hψ) (by simp) hρ0
  have hχ' : changeLevel (dvd_mul_right r q) χ ≠ 1 :=
    fun h => hχ ((changeLevel_eq_one_iff _).mp h)
  have hz1 : (changeLevel (dvd_mul_right r q) χ).LFunction (β : ℂ) = 0 := by
    rw [LFunction_changeLevel _ χ (Or.inl hχ), hzero, zero_mul]
  have hz2 : (changeLevel (dvd_mul_left q r) ψ).LFunction ρ = 0 := by
    rw [LFunction_changeLevel _ ψ (Or.inr hρ1), hρ0, zero_mul]
  have hT2 : (2 : ℝ) ≤ T ^ 2 := by nlinarith
  have hTT : T ≤ T ^ 2 := by nlinarith
  have hr0' : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hq0' : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hm : ((r * q : ℕ) : ℝ) ≤ T ^ 2 := by
    push_cast
    nlinarith [mul_le_mul hr hq hq0' (by linarith : (0 : ℝ) ≤ T)]
  have hlog2 : Real.log (T ^ 2) = 2 * Real.log T := by
    rw [Real.log_pow]
    norm_num
  have hδ : 0 < 1 - β := by linarith
  have hβk : 1 - k₁ / Real.log (T ^ 2) < β := by
    rw [hlog2]
    have h1 : min (k₁ / 2) b / Real.log T ≤ (k₁ / 2) / Real.log T :=
      div_le_div_of_nonneg_right (min_le_left _ _) hlT.le
    have h2 : k₁ / (2 * Real.log T) = (k₁ / 2) / Real.log T := by
      field_simp
    rw [h2]
    linarith
  have key := hK (T ^ 2) hT2 (r * q) inferInstance (changeLevel (dvd_mul_right r q) χ)
    (changeLevel (dvd_mul_left q r) ψ) β hm hχ' hβk hβ1 hz1 ρ hρ1 hz2 (hρT.trans hTT) hexc'
  rw [hlog2] at key
  have harg : Real.exp 1 * k₁ / ((1 - β) * (2 * Real.log T)) =
      Real.exp 1 * (k₁ / 2) / ((1 - β) * Real.log T) := by
    field_simp
  have hk2 : k₂ / (2 * Real.log T) = k₂ / 2 / Real.log T := by
    field_simp
  rw [harg, hk2] at key
  have hden : 0 < (1 - β) * Real.log T := mul_pos hδ hlT
  have hmono : Real.log (Real.exp 1 * min (k₁ / 2) b / ((1 - β) * Real.log T)) ≤
      Real.log (Real.exp 1 * (k₁ / 2) / ((1 - β) * Real.log T)) := by
    apply Real.log_le_log
    · have := Real.exp_pos 1
      positivity
    · apply div_le_div_of_nonneg_right _ hden.le
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos 1).le
  have hcoef : 0 ≤ k₂ / 2 / Real.log T := by positivity
  have := mul_le_mul_of_nonneg_left hmono hcoef
  linarith


end LeanLab.ExceptionalSet.UpJ200.DeuringHeilbronnSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
private theorem display21_of_sections1129 :
    let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
    let Display21_1129 : Prop := (∃ c₀ c₆ c₇ K : ℝ, 0 < c₀ ∧ 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          c₆ * Real.exp (-(c₇ * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))))) <
            (1 - β₁) * Real.log (m * (1 + |ρ₀.im|)));
    let Sections2to6_1129 : Prop := (∃ c₀ c₈ a b c K : ℝ,
    0 < c₀ ∧ 0 < c₈ ∧ 6 ≤ a ∧ a ≤ b ∧ 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          c₈ ≤ (1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|)) ∧
          Real.exp (-(c * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))))) <
            primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ₀.im|)));
    ∀ (hA : Sections2to6_1129)
    (hB : (let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
∀ c₈ a b c : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c * lam)) < primePowSum1129 χ₁ (1 - β₁) a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X)), Display21_1129 := by
  intro primePowSum1129 Display21_1129 Sections2to6_1129 hA hB
  obtain ⟨c₀, c₈, a, b, c, K₁, hc₀, hc₈, ha, hab, hc, hA⟩ := hA
  obtain ⟨c₆, c₇, K₂, hc₆, hc₇, hB⟩ := hB c₈ a b c hc₈ ha hab hc
  refine ⟨c₀, c₆, c₇, max K₁ K₂, hc₀, hc₆, hc₇, ?_⟩
  intro m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hq hz hχ ρ₀ hre hne hf
  obtain ⟨hl, hs⟩ := hA m hm0 χ₁ χ β₁ ((le_max_left _ _).trans hK) hβ hβ1 hχ₁ hq hz hχ
    ρ₀ hre hne hf
  have hX : (m : ℝ) ≤ m * (1 + |ρ₀.im|) :=
    le_mul_of_one_le_right (Nat.cast_nonneg m) (by linarith [abs_nonneg ρ₀.im])
  exact hB m hm0 χ₁ β₁ ((le_max_right _ _).trans hK) hβ1 hχ₁ hq hz _ _ hX hl hs


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
private theorem exceptional_character_real1129 : ∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ : DirichletCharacter ℂ m) (β : ℝ),
      χ ≠ 1 → 1 - c / Real.log m < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
        χ * χ = 1 := by
  obtain ⟨c, hc, hcx⟩ := zero_free_complex
  obtain ⟨K, hK, hBt⟩ := page_log_Bt_le
  refine ⟨c / K, by positivity, ?_⟩
  intro m hm0 χ β hχ hβ hβ1 hz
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
  by_contra hne
  have hne2 : χ ^ 2 ≠ 1 := by rwa [pow_two]
  have h1 := hcx m χ hne2 (β : ℂ) hz
  rw [Complex.ofReal_re, Complex.ofReal_im] at h1
  have hB : Real.log (Bt m 0) ≤ K * Real.log m :=
    hBt (q := m) (T := m) (t := 0) hm2' le_rfl (by rw [abs_zero]; linarith)
  have hB0 : 0 < Real.log (Bt m 0) := Real.log_pos (one_lt_Bt 0)
  have h2 : c / (K * Real.log m) ≤ c / Real.log (Bt m 0) :=
    div_le_div_of_nonneg_left hc.le hB0 hB
  have h3 : c / K / Real.log m = c / (K * Real.log m) := by field_simp
  linarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
private theorem principal_real_nonvanishing1129 : ∀ (m : ℕ) (_ : NeZero m) (β : ℝ), 0 < β → β < 1 →
      (1 : DirichletCharacter ℂ m).LFunction (β : ℂ) ≠ 0 := by
  intro m hm0 β hβ0 hβ1
  have := hm0
  have hne : (β : ℂ) ≠ 1 := by
    intro h
    have : β = 1 := by exact_mod_cast h
    linarith
  have h := LFunctionTrivChar_eq_mul_riemannZeta (N := m) hne
  rw [LFunctionTrivChar] at h
  rw [h]
  apply mul_ne_zero
  · rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    intro h0
    have h1 : (p : ℂ) ^ (-(β : ℂ)) = 1 := by
      have := sub_eq_zero.1 h0
      exact this.symm
    have h2 : ‖(p : ℂ) ^ (-(β : ℂ))‖ = (p : ℝ) ^ (-β) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      simp
    rw [h1, norm_one] at h2
    have h3 : (p : ℝ) ^ (-β) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    linarith
  · intro h0
    have := (riemannZeta_real_neg hβ0 hβ1).2
    rw [h0] at this
    simp at this


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
private theorem exceptional_real_unique1129 :
    let ExceptionalRealUnique1129 : Prop := (∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ ψ : DirichletCharacter ℂ m) (β : ℝ),
      χ ≠ 1 → 1 - c / Real.log m < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
        χ * χ = 1 ∧ (ψ ≠ χ → ψ.LFunction (β : ℂ) ≠ 0));
    ExceptionalRealUnique1129 := by
  intro ExceptionalRealUnique1129
  have hQ := exceptional_character_real1129
  have hZ := principal_real_nonvanishing1129
  obtain ⟨cL, hcL, hL⟩ := LeanLab.PNTPort.DirichletZF.landau
  obtain ⟨cQ, hcQ, hQ⟩ := hQ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min cQ (min cL (Real.log 2)), lt_min hcQ (lt_min hcL hl2), ?_⟩
  intro m hm0 χ ψ β hχ hβ hβ1 hz
  have := hm0
  have hm2 : 2 ≤ m := by
    by_contra h
    have h1 : m = 1 := by
      have := NeZero.ne m
      omega
    subst h1
    rw [Nat.cast_one, Real.log_one, div_zero, sub_zero] at hβ
    linarith
  have hlm : Real.log 2 ≤ Real.log m :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hm2)
  have hlm0 : 0 < Real.log m := by linarith
  have h1 : min cQ (min cL (Real.log 2)) / Real.log m ≤ cQ / Real.log m :=
    div_le_div_of_nonneg_right (min_le_left _ _) hlm0.le
  have h2 : min cQ (min cL (Real.log 2)) / Real.log m ≤ cL / Real.log m :=
    div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hlm0.le
  have h3 : min cQ (min cL (Real.log 2)) / Real.log m ≤ 1 := by
    have : min cQ (min cL (Real.log 2)) / Real.log m ≤ Real.log 2 / Real.log m :=
      div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hlm0.le
    exact this.trans ((div_le_one hlm0).2 hlm)
  refine ⟨hQ m hm0 χ β hχ (by linarith) hβ1 hz, ?_⟩
  intro hψχ hψz
  by_cases hψ : ψ = 1
  · subst hψ
    exact hZ m hm0 β (by linarith) hβ1 hψz
  · have h := hL m hm2 m m le_rfl le_rfl χ ψ hχ hψ β β hβ1.le hβ1.le hz hψz
      (by linarith) (by linarith)
    have : NeZero (m * m) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne m)⟩
    exact hψχ (changeLevel_injective _ h).symm


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
private theorem core_repulsion1129 {c₆ c₇ c₁ c δ lT Lk σ : ℝ}
    (hc₇ : 0 < c₇) (hc₁ : 0 < c₁) (hδ : 0 < δ) (hlT : 0 < lT)
    (h3 : 3 * (Real.exp 1 * c₁) ≤ c₆) (hLk : Lk ≤ 3 * lT) (hδl : δ * lT < c₁)
    (h : c₆ * Real.exp (-(c₇ * ((1 - σ) * Lk))) < δ * Lk)
    (hc : c ≤ 1 / (3 * c₇)) : σ ≤ 1 - c / lT * Real.log (Real.exp 1 * c₁ / (δ * lT)) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hc₆ : 0 < c₆ := by nlinarith
  have hLk0 : 0 < Lk := by
    have : 0 < δ * Lk := lt_trans (by positivity) h
    by_contra hneg
    rw [not_lt] at hneg
    nlinarith
  have hden : 0 < δ * lT := mul_pos hδ hlT
  set A := Real.exp 1 * c₁ / (δ * lT) with hAdef
  have hA0 : 0 < A := by positivity
  have hAe : Real.exp 1 < A := by
    rw [hAdef, lt_div_iff₀ hden]
    nlinarith
  have hW : 1 < Real.log A := by
    rw [Real.lt_log_iff_exp_lt hA0]
    exact hAe
  have hAmul : A * (δ * lT) = Real.exp 1 * c₁ := div_mul_cancel₀ _ hden.ne'
  -- `A δ Lk ≤ c₆`
  have h1 : A * (δ * Lk) ≤ c₆ := by
    have : A * (δ * Lk) ≤ A * (δ * (3 * lT)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLk hδ.le) hA0.le
    nlinarith
  set x := c₇ * ((1 - σ) * Lk) with hx
  have h2 : c₆ < δ * Lk * Real.exp x := by
    have hmul := mul_lt_mul_of_pos_right h (Real.exp_pos x)
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  have h3' : A < Real.exp x := by
    have hpos : 0 < δ * Lk := mul_pos hδ hLk0
    have : A * (δ * Lk) < Real.exp x * (δ * Lk) := by nlinarith
    exact lt_of_mul_lt_mul_right this hpos.le
  have h4 : Real.log A < x := (Real.log_lt_iff_lt_exp hA0).2 h3'
  -- `1 - σ > 0`
  have hσ : 0 < 1 - σ := by
    by_contra hneg
    rw [not_lt] at hneg
    have : x ≤ 0 := by
      rw [hx]
      have : (1 - σ) * Lk ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hLk0.le
      nlinarith
    linarith
  have h5 : Real.log A < c₇ * ((1 - σ) * (3 * lT)) := by
    have : c₇ * ((1 - σ) * Lk) ≤ c₇ * ((1 - σ) * (3 * lT)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLk hσ.le) hc₇.le
    linarith
  have h6 : c / lT * Real.log A ≤ 1 / (3 * c₇) / lT * Real.log A := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    exact div_le_div_of_nonneg_right hc hlT.le
  have h7 : 1 / (3 * c₇) / lT * Real.log A < 1 - σ := by
    have hpos : 0 < 3 * c₇ * lT := by positivity
    have : 1 / (3 * c₇) / lT * Real.log A = Real.log A / (3 * c₇ * lT) := by
      field_simp
    rw [this, div_lt_iff₀ hpos]
    nlinarith
  linarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
private theorem one_add_le_sq1129 {T : ℝ} (hT : 2 ≤ T) : 1 + T ≤ T * T := by
  nlinarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
private theorem knapowski_single_modulus_of_display21_1129 :
    let Display21_1129 : Prop := (∃ c₀ c₆ c₇ K : ℝ, 0 < c₀ ∧ 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          c₆ * Real.exp (-(c₇ * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))))) <
            (1 - β₁) * Real.log (m * (1 + |ρ₀.im|)));
    let ExceptionalRealUnique1129 : Prop := (∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ ψ : DirichletCharacter ℂ m) (β : ℝ),
      χ ≠ 1 → 1 - c / Real.log m < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
        χ * χ = 1 ∧ (ψ ≠ χ → ψ.LFunction (β : ℂ) ≠ 0));
    ∀ (h21 : Display21_1129)
    (hP : (∃ c₅ : ℝ, 0 < c₅ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ : DirichletCharacter ℂ m) (β : ℝ),
      χ ≠ 1 → β < 1 → χ.LFunction (β : ℂ) = 0 → c₅ / (m : ℝ) ≤ 1 - β))
    (hS : ExceptionalRealUnique1129), ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ T : ℝ, 2 ≤ T → ∀ (m : ℕ) (_ : NeZero m) (χ ψ : DirichletCharacter ℂ m) (β : ℝ),
      (m : ℝ) ≤ T → χ ≠ 1 → 1 - c₁ / Real.log T < β → β < 1 →
      χ.LFunction (β : ℂ) = 0 →
        ∀ ρ : ℂ, ρ ≠ 1 → ψ.LFunction ρ = 0 → |ρ.im| ≤ T →
          ¬ (ψ = χ ∧ ρ = (β : ℂ)) →
          ρ.re ≤ 1 - c₂ / Real.log T *
            Real.log (Real.exp 1 * c₁ / ((1 - β) * Real.log T)) := by
  intro Display21_1129 ExceptionalRealUnique1129 h21 hP hS
  obtain ⟨c₀, c₆, c₇, K, hc₀, hc₆, hc₇, h21⟩ := h21
  obtain ⟨c₅, hc₅, hP⟩ := hP
  obtain ⟨cS, hcS, hS⟩ := hS
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K' := max K 1 with hK'
  have hK'1 : 1 ≤ K' := le_max_right _ _
  have hK'0 : 0 < K' := by linarith
  -- the constant `c₁`
  obtain ⟨c₁, hc₁, h1a, h1b, h1c, h1d, h1e, h1f, h1g⟩ : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ c₀ ∧
      c₁ ≤ cS ∧ c₁ ≤ c₆ / (3 * Real.exp 1) ∧ c₁ ≤ 1 / (6 * c₇) ∧
      c₁ ≤ c₅ * Real.log 2 / Real.exp 1 ∧ c₁ ≤ c₅ * Real.log 2 / K' ∧
      c₁ ≤ Real.log 2 / 4 := by
    refine ⟨min c₀ (min cS (min (c₆ / (3 * Real.exp 1)) (min (1 / (6 * c₇))
      (min (c₅ * Real.log 2 / Real.exp 1) (min (c₅ * Real.log 2 / K')
      (Real.log 2 / 4)))))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [lt_min_iff]
      refine ⟨hc₀, hcS, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))))
  have h3 : 3 * (Real.exp 1 * c₁) ≤ c₆ := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * Real.exp 1)).1 h1c
    linarith
  have h1e' : Real.exp 1 * c₁ ≤ c₅ * Real.log 2 := by
    have := (le_div_iff₀ he).1 h1e
    linarith
  have h1f' : c₁ * K' ≤ c₅ * Real.log 2 := (le_div_iff₀ hK'0).1 h1f
  refine ⟨c₁, min (1 / (6 * c₇)) (1 / 4), hc₁, by positivity, ?_⟩
  intro T hT m hm0 χ ψ β hmT hχ hβ hβ1 hzero ρ hρ1 hρz hρT hexc
  have := hm0
  set c₂ := min (1 / (6 * c₇)) (1 / 4) with hc₂def
  have hc₂0 : 0 < c₂ := by positivity
  have hc₂a : c₂ ≤ 1 / (6 * c₇) := min_le_left _ _
  have hc₂b : c₂ ≤ 1 / 4 := min_le_right _ _
  have hlT : 0 < Real.log T := Real.log_pos (by linarith)
  have hl2T : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  set δ := 1 - β with hδdef
  have hδ : 0 < δ := by linarith
  have hδl : δ * Real.log T < c₁ := by
    have : δ < c₁ / Real.log T := by linarith
    exact (lt_div_iff₀ hlT).1 this
  have hden : 0 < δ * Real.log T := mul_pos hδ hlT
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hm0' : (0 : ℝ) < m := by linarith
  -- (1.4)'
  have hPm : c₅ ≤ δ * m := by
    have := hP m hm0 χ β hχ hβ1 hzero
    exact (div_le_iff₀ hm0').1 this
  -- the modulus is large
  have hKm : K' < (m : ℝ) := by
    have h1 : δ * Real.log T * K' < c₅ * Real.log T :=
      (mul_lt_mul_of_pos_right hδl hK'0).trans_le
        (h1f'.trans (mul_le_mul_of_nonneg_left hl2T hc₅.le))
    have h2 : δ * K' < c₅ := by
      have : δ * K' * Real.log T < c₅ * Real.log T := by linarith
      exact lt_of_mul_lt_mul_right this hlT.le
    have h3 : δ * K' < δ * m := lt_of_lt_of_le h2 hPm
    exact lt_of_mul_lt_mul_left h3 hδ.le
  have hKm' : K ≤ (m : ℝ) := (le_max_left _ _).trans hKm.le
  have hlm : 0 < Real.log m := Real.log_pos (by linarith)
  have hlmT : Real.log m ≤ Real.log T := Real.log_le_log hm0' hmT
  set W := Real.log (Real.exp 1 * c₁ / (δ * Real.log T)) with hWdef
  have hA0 : 0 < Real.exp 1 * c₁ / (δ * Real.log T) := by positivity
  have hW1 : 1 < W := by
    rw [hWdef, Real.lt_log_iff_exp_lt hA0, lt_div_iff₀ hden]
    exact mul_lt_mul_of_pos_left hδl he
  -- the right side of display 27 is at least `3/4`
  have hWT : W ≤ Real.log T := by
    rw [hWdef]
    apply Real.log_le_log hA0
    rw [div_le_iff₀ hden]
    have h1 : c₅ * Real.log 2 ≤ c₅ * Real.log T := mul_le_mul_of_nonneg_left hl2T hc₅.le
    have h2 : c₅ ≤ δ * T := hPm.trans (mul_le_mul_of_nonneg_left hmT hδ.le)
    have h3 : c₅ * Real.log T ≤ δ * T * Real.log T :=
      mul_le_mul_of_nonneg_right h2 hlT.le
    have h4 : T * (δ * Real.log T) = δ * T * Real.log T := by ring
    linarith
  have htriv : c₂ / Real.log T * W ≤ 1 / 4 := by
    have h1 : c₂ / Real.log T * W ≤ c₂ / Real.log T * Real.log T :=
      mul_le_mul_of_nonneg_left hWT (by positivity)
    rw [div_mul_cancel₀ _ hlT.ne'] at h1
    linarith
  by_cases hlow : ρ.re ≤ 3 / 4
  · linarith
  rw [not_le] at hlow
  -- hypotheses of display (2.1)
  have hβ0 : 1 - c₀ / Real.log m < β := by
    have h1 : c₁ / Real.log T ≤ c₀ / Real.log T :=
      div_le_div_of_nonneg_right h1a hlT.le
    have h2 : c₀ / Real.log T ≤ c₀ / Real.log m :=
      div_le_div_of_nonneg_left hc₀.le hlm hlmT
    linarith
  have hβS : 1 - cS / Real.log m < β := by
    have h1 : c₁ / Real.log T ≤ cS / Real.log T :=
      div_le_div_of_nonneg_right h1b hlT.le
    have h2 : cS / Real.log T ≤ cS / Real.log m :=
      div_le_div_of_nonneg_left hcS.le hlm hlmT
    linarith
  obtain ⟨hquad, huniq⟩ := hS m hm0 χ ψ β hχ hβS hβ1 hzero
  -- `log (m (1 + |γ|)) ≤ 3 log T`
  have hLk : Real.log (m * (1 + |ρ.im|)) ≤ 3 * Real.log T := by
    have hpos : (0 : ℝ) < m * (1 + |ρ.im|) :=
      mul_pos hm0' (by linarith [abs_nonneg ρ.im])
    have hle : (m : ℝ) * (1 + |ρ.im|) ≤ T ^ 3 := by
      have h1 : (m : ℝ) * (1 + |ρ.im|) ≤ T * (1 + T) :=
        mul_le_mul hmT (by linarith) (by linarith [abs_nonneg ρ.im]) (by linarith)
      have h2 : 1 + T ≤ T * T := one_add_le_sq1129 hT
      have h3 : T * (1 + T) ≤ T * (T * T) := mul_le_mul_of_nonneg_left h2 (by linarith)
      have h4 : T ^ 3 = T * (T * T) := by ring
      linarith
    have := Real.log_le_log hpos hle
    rw [Real.log_pow] at this
    simpa using this
  have hδ4 : δ < 1 / 4 := by
    have h1 : δ * Real.log T < 1 / 4 * Real.log T := by linarith
    exact lt_of_mul_lt_mul_right h1 hlT.le
  by_cases hψ : ψ = 1
  · -- principal character: the zero `ρ - δ` of `f(s, χ)`, display (2.2)
    subst hψ
    have hne : ρ - ((δ : ℝ) : ℂ) ≠ (β : ℂ) := by
      intro h
      apply hρ1
      have : ρ = (β : ℂ) + ((δ : ℝ) : ℂ) := by rw [← h]; ring
      rw [this, hδdef]
      push_cast
      ring
    have hf : χ.LFunction (ρ - ((δ : ℝ) : ℂ)) *
        (χ * χ).LFunction (ρ - ((δ : ℝ) : ℂ) + ((1 - β : ℝ) : ℂ)) = 0 := by
      rw [hquad, sub_add_cancel, hρz, mul_zero]
    have hre : (ρ - ((δ : ℝ) : ℂ)).re = ρ.re - δ := by simp
    have him : (ρ - ((δ : ℝ) : ℂ)).im = ρ.im := by simp
    have key := h21 m hm0 χ χ β hKm' hβ0 hβ1 hχ hquad hzero hχ (ρ - ((δ : ℝ) : ℂ))
      (by rw [hre]; linarith) hne hf
    rw [hre, him] at key
    have hcore := core_repulsion1129 (c := 1 / (3 * c₇)) hc₇ hc₁ hδ hlT h3 hLk hδl key
      le_rfl
    rw [← hWdef] at hcore
    -- pay for `δ`
    have hδW : δ ≤ 1 / (6 * c₇) / Real.log T * W := by
      have h1 : δ ≤ c₁ / Real.log T := by
        rw [le_div_iff₀ hlT]; exact hδl.le
      have h2 : c₁ / Real.log T ≤ 1 / (6 * c₇) / Real.log T :=
        div_le_div_of_nonneg_right h1d hlT.le
      have h3 : 1 / (6 * c₇) / Real.log T ≤ 1 / (6 * c₇) / Real.log T * W :=
        le_mul_of_one_le_right (by positivity) hW1.le
      linarith
    have hsplit : 1 / (3 * c₇) / Real.log T * W =
        1 / (6 * c₇) / Real.log T * W + 1 / (6 * c₇) / Real.log T * W := by
      field_simp
      ring
    have hc₂W : c₂ / Real.log T * W ≤ 1 / (6 * c₇) / Real.log T * W :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc₂a hlT.le) (by linarith)
    linarith
  · -- nonprincipal character: display (2.1) at `ρ` itself
    have hne : ρ ≠ (β : ℂ) := by
      intro h
      have hψχ : ψ ≠ χ := fun h' => hexc ⟨h', h⟩
      exact huniq hψχ (h ▸ hρz)
    have hf : ψ.LFunction ρ * (ψ * χ).LFunction (ρ + ((1 - β : ℝ) : ℂ)) = 0 := by
      rw [hρz, zero_mul]
    have key := h21 m hm0 χ ψ β hKm' hβ0 hβ1 hχ hquad hzero hψ ρ (by linarith) hne hf
    have hc : c₂ ≤ 1 / (3 * c₇) := by
      have : 1 / (6 * c₇) ≤ 1 / (3 * c₇) := by
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      linarith
    have hcore := core_repulsion1129 hc₇ hc₁ hδ hlT h3 hLk hδl key hc
    rw [← hWdef] at hcore
    exact hcore


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
private theorem zf_to_lambda1129 {c K LB LX σ : ℝ} (hc : 0 < c) (hK : 0 < K) (hLB0 : 0 < LB)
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
private theorem lemma_ii_of_principal1129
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
    · exact (min_le_left _ _).trans (zf_to_lambda1129 hc hK hLB0 hLX hLB h)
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
        exact (min_le_left _ _).trans (zf_to_lambda1129 hc hK hLB0 hLX hLB h')
      · have h3 := ((hzf m (χ * χ₁) hp).2 χ₁ hχ₁ _ β₁ h2 hz hre him hbox hboxim).1
        have h4 : χ * χ₁ * χ₁ = χ₁ * χ₁ := by rw [h3]
        rw [mul_assoc, hquad, mul_one] at h4
        exact absurd h4 hχ


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.Task672
open Real
private theorem realZeroGapHalf672 : ∃ c : ℝ, 0 < c ∧ ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r),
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
private theorem page_real_zero_lower1129 : ∃ c₅ : ℝ, 0 < c₅ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ : DirichletCharacter ℂ m) (β : ℝ),
      χ ≠ 1 → β < 1 → χ.LFunction (β : ℂ) = 0 → c₅ / (m : ℝ) ≤ 1 - β := by
  obtain ⟨c, hc, hcx⟩ := zero_free_complex
  obtain ⟨K, hK, hBt⟩ := page_log_Bt_le
  obtain ⟨cr, hcr, hreal⟩ := LeanLab.ExceptionalSet.Task672.realZeroGapHalf672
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
private theorem sections2to6_of_pieces1129 :
    let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
    let Sections2to6_1129 : Prop := (∃ c₀ c₈ a b c K : ℝ,
    0 < c₀ ∧ 0 < c₈ ∧ 6 ≤ a ∧ a ≤ b ∧ 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          c₈ ≤ (1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|)) ∧
          Real.exp (-(c * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))))) <
            primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ₀.im|)));
    let LemmaII_1129 : Prop := (∃ c₀ c₈ : ℝ, 0 < c₀ ∧ 0 < c₈ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          c₈ ≤ (1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|)));
    ∀ (hii : LemmaII_1129)
    (h64 : (let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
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
            primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ₀.im|)))), Sections2to6_1129 := by
  intro primePowSum1129 Sections2to6_1129 LemmaII_1129 hii h64
  obtain ⟨d₀, c₈, hd₀, hc₈, hii⟩ := hii
  obtain ⟨e₀, a, b, c, K, he₀, ha, hab, hc, h64⟩ := h64
  refine ⟨min d₀ e₀, c₈, a, b, c, K, lt_min hd₀ he₀, hc₈, ha, hab, hc, ?_⟩
  intro m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hq hz hχ ρ₀ hre hne hf
  have hlm : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have h1 : min d₀ e₀ / Real.log m ≤ d₀ / Real.log m :=
    div_le_div_of_nonneg_right (min_le_left _ _) hlm
  have h2 : min d₀ e₀ / Real.log m ≤ e₀ / Real.log m :=
    div_le_div_of_nonneg_right (min_le_right _ _) hlm
  exact ⟨hii m hm0 χ₁ χ β₁ (by linarith) hβ1 hχ₁ hq hz hχ ρ₀ hre hne hf,
    h64 m hm0 χ₁ χ β₁ hK (by linarith) hβ1 hχ₁ hq hz hχ ρ₀ hre hne hf⟩


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
private theorem knapowski_single_modulus_of_pieces1129
    (hprin : (∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m), 2 ≤ m → ∀ ρ : ℂ, ρ ≠ 1 →
      (1 : DirichletCharacter ℂ m).LFunction ρ = 0 →
        ρ.re ≤ 1 - c / Real.log (m * (1 + |ρ.im|))))
    (h64 : (let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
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
            primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ₀.im|))))
    (hB : (let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
∀ c₈ a b c : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c * lam)) < primePowSum1129 χ₁ (1 - β₁) a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X)) : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ T : ℝ, 2 ≤ T → ∀ (m : ℕ) (_ : NeZero m) (χ ψ : DirichletCharacter ℂ m) (β : ℝ),
      (m : ℝ) ≤ T → χ ≠ 1 → 1 - c₁ / Real.log T < β → β < 1 →
      χ.LFunction (β : ℂ) = 0 →
        ∀ ρ : ℂ, ρ ≠ 1 → ψ.LFunction ρ = 0 → |ρ.im| ≤ T →
          ¬ (ψ = χ ∧ ρ = (β : ℂ)) →
          ρ.re ≤ 1 - c₂ / Real.log T *
            Real.log (Real.exp 1 * c₁ / ((1 - β) * Real.log T)) := by
  exact (
knapowski_single_modulus_of_display21_1129
    (display21_of_sections1129
      (sections2to6_of_pieces1129 (lemma_ii_of_principal1129 hprin) h64) hB)
    page_real_zero_lower1129 exceptional_real_unique1129


  )

end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
private theorem euler_factor_zero_re1129 {p : ℕ} (hp : 2 ≤ p) {s : ℂ}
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
private theorem euler_factor_zero_re1129 {p : ℕ} (hp : 2 ≤ p) {s : ℂ}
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
private theorem principal_zero_free1129 : ∃ c : ℝ, 0 < c ∧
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
      euler_factor_zero_re1129 (Nat.prime_of_mem_primeFactors hp).two_le hp0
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

namespace LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129
open Real DirichletCharacter
open LeanLab.Linnik.ExplicitFormula
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
private theorem knapowski_single_modulus_of_two1129
    (h64 : (let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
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
            primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ₀.im|))))
    (hB : (let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
∀ c₈ a b c : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c * lam)) < primePowSum1129 χ₁ (1 - β₁) a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X)) : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ T : ℝ, 2 ≤ T → ∀ (m : ℕ) (_ : NeZero m) (χ ψ : DirichletCharacter ℂ m) (β : ℝ),
      (m : ℝ) ≤ T → χ ≠ 1 → 1 - c₁ / Real.log T < β → β < 1 →
      χ.LFunction (β : ℂ) = 0 →
        ∀ ρ : ℂ, ρ ≠ 1 → ψ.LFunction ρ = 0 → |ρ.im| ≤ T →
          ¬ (ψ = χ ∧ ρ = (β : ℂ)) →
          ρ.re ≤ 1 - c₂ / Real.log T *
            Real.log (Real.exp 1 * c₁ / ((1 - β) * Real.log T)) := by
  exact (
knapowski_single_modulus_of_pieces1129 principal_zero_free1129 h64 hB


  )

end LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
private theorem log_compare1129 {E m U U' : ℝ} (hE : 0 ≤ E) (hm : (1 + 2 * E) ^ 2 ≤ m)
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
private theorem display63_of_pieces1129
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
  obtain ⟨h1, h2⟩ := log_compare1129 hE ((le_max_right _ _).trans hK)
    (by linarith [abs_nonneg ρ₀.im]) (by linarith [abs_nonneg ρ'.im]) hcmp
  exact ⟨ρ', hf', hβ', hle1, h1, h2, hS⟩


end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
private theorem primePowSum_mono1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) {δ a b X X' : ℝ}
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
private theorem display64_of_display63_1129 :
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
  have hmono := primePowSum_mono1129 χ₁ hδ ha hb (by linarith : (0:ℝ) < m * (1 + |γ₀|))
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
private theorem knapowski_display64_of_pieces1129 :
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
  exact display64_of_display63_1129 χ₁ (by linarith) (by linarith) (by linarith) hc
    hβ' hβ'1 h1 h2 hS


end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
private theorem knapowski_display64_of_lemma_i_and_sections1129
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
knapowski_display64_of_pieces1129 (display63_of_pieces1129 hi h36)


  )

end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiLemmaI1129
open Real DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
private theorem f_re_lt_one1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m)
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
private theorem f_re_lt_one1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m)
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
private theorem knapowski_lemma_i1129 : ∀ (α : ℝ) (hα : 1 < α) (m : ℕ) [NeZero m]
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
  have hβ0 : ρ₀.re < 1 := f_re_lt_one1129 χ₁ χ β₁ hβ1 hχ ρ₀ hf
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
  have := f_re_lt_one1129 χ₁ χ β₁ hβ1 hχ ρ hρf
  linarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiLemmaI1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
private theorem alpha_choice1129 {c₈ c₁₂ c₂₄ c₂₅ : ℝ} (h8 : 0 < c₈) (h12 : 0 < c₁₂)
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
private theorem display51_split1129 (S Q : Set ℂ) (g : ℂ → ℂ)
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
private theorem turan_weighted1129 (hT : (∀ {N : ℕ} (hN : 0 < N) (z : Fin N → ℂ)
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
private theorem display61_1129 (hT : (∀ {N : ℕ} (hN : 0 < N) (z : Fin N → ℂ)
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
  obtain ⟨κ, h1, h2, h3⟩ := turan_weighted1129 hT F w (aKnap1129 α ρ) hρF hord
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
private theorem range_mono1129 {c c' L β : ℝ} (hc : c' ≤ c) (hL : 0 < L) (h : 1 - c' / L < β) : 1 - c / L < β := by
  have : c' / L ≤ c / L := div_le_div_of_nonneg_right hc hL.le
  linarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
private theorem knapowski_sections3to6_of_split1129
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
  obtain ⟨c₀₂, c₈, hc₀₂, hc₈, hII⟩ := lemma_ii_of_principal1129 hprin
  obtain ⟨c₉, c₀₃, K₃, hc₉, hc₀₃, h61⟩ := display61_1129 hT hiii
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
  obtain ⟨α, hα, hαc⟩ := alpha_choice1129 hc₈ (by linarith : (0:ℝ) < c₁₂) h24 h25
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
    range_mono1129 (hmin1.trans (min_le_left _ _)) hlogm hβ
  have hβ3 : 1 - c₀₃ / Real.log m < β₁ :=
    range_mono1129 (hmin1.trans (min_le_right _ _)) hlogm hβ
  have hβ4 : 1 - c₀₄ / Real.log m < β₁ :=
    range_mono1129 (hmin2.trans (min_le_left _ _)) hlogm hβ
  have hβ5 : 1 - c₀₅ / Real.log m < β₁ :=
    range_mono1129 (hmin2.trans (min_le_right _ _)) hlogm hβ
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
  have hsplit := display51_split1129 (zerosKnap1129 χ₁ χ β₁) (nearQKnap1129 ρ') g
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
private theorem leaf_knapowski_coefficient_norm_824 {m n : ℕ} (χ₁ χ : DirichletCharacter ℂ m) (hχ : χ₁ * χ₁ = 1)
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
private theorem leaf_knapowski_display35_824 {B u : ℝ} (hB : 0 < B) {r : ℕ} (hr : 2 ≤ r) : ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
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
private theorem leaf_knapowski_log_series_824 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m)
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
private theorem leaf_knapowski_kernel_envelope_824 (B : ℝ) (hB : 0 < B) (w : ℂ) : ‖Complex.exp ((2 * B : ℝ) * w) *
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
private theorem leaf_knapowski_right_integrable_824 {B : ℝ} (hB : 0 < B) {r : ℕ} (hr : 2 ≤ r) :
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
  have H := leaf_knapowski_kernel_envelope_824 B hB (w t)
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
private theorem leaf_knapowski_integrate_series_824 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m)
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
    (leaf_knapowski_log_series_824 χ₁ χ hd.le (hσ t)).mul_left _
  have hK : Integrable K := leaf_knapowski_right_integrable_824 hB hr
  have hsum : Summable (fun n => ‖a n / (n : ℂ) ^ (ρ + 2)‖) :=
    (leaf_knapowski_log_series_824 χ₁ χ hd.le (s := ρ + 2) (by simp; linarith)).summable.norm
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
private theorem rect_identity_b1122x (f : ℂ → ℂ) (a b : ℝ) (hab : a ≤ b)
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
private theorem strip_shift_b1122x (f : ℂ → ℂ) (a b : ℝ) (hab : a ≤ b)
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
    exact rect_identity_b1122x f a b hab hd T
  rw [heq] at hlim1
  have h0 := tendsto_nhds_unique hlim1 hlim0
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have := (mul_eq_zero.mp h0).resolve_left hI
  exact (sub_eq_zero.mp this).symm


end LeanLab.Linnik1951.Task519

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real MeasureTheory DirichletCharacter Finset LeanLab.ExceptionalSet.TriangleKernel264
open scoped LSeries.notation
private theorem leaf_knapowski_weight_line_shift_824 {B : ℝ} {r n : ℕ}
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
  have h := LeanLab.Linnik1951.Task519.strip_shift_b1122x F 0 2 (by norm_num)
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
private theorem leaf_knapowski_sinc_square_support_824 {B u : ℝ} (hB : 0 < B) (hu : 2 * B < |u|) : (∫ t : ℝ, Complex.exp (((u * t : ℝ) : ℂ) * Complex.I) *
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
private theorem leaf_knapowski_sinc_support_step_824 {B u : ℝ} {r : ℕ} (hB : 0 < B) (hr : 2 ≤ r)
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
private theorem leaf_knapowski_weight_support_824 {B u : ℝ} {r : ℕ} (hB : 0 < B)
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
      apply leaf_knapowski_sinc_square_support_824 hB
      push_cast at hv
      linarith
    | succ k hk ih =>
      intro v hv
      apply leaf_knapowski_sinc_support_step_824 hB hk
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
private theorem leaf_knapowski_window_indices_824 {X α d c₁ c₂ : ℝ} {n r : ℕ}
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
private theorem leaf_knapowski_window_weight_824 {X n α c δ : ℝ} (hX : 1 ≤ X) (hn : 1 ≤ n) (hα : 0 < α)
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
private theorem leaf_knapowski_display36_1129 :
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
    have hser := leaf_knapowski_integrate_series_824 (d := 1 - β₁) (α := α) (ρ := ρ) (r := r) χ₁ χ (sub_pos.mpr hβ) (by linarith) hρ hρ' hr
    refine hser.trans ?_
    apply tsum_eq_sum
    intro n hn
    by_cases hp : IsPrimePow n
    · have hn0 := hp.one_lt.trans' Nat.zero_lt_one
      rw [leaf_knapowski_weight_line_shift_824 hB hr hn0]
      apply mul_eq_zero_of_right
      apply leaf_knapowski_weight_support_824 hB hr
      by_contra! hu
      exact hn (Finset.mem_filter.mpr
        ⟨leaf_knapowski_window_indices_824 (zero_lt_one.trans_le hX) (by linarith) hδ hn0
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
  have hb : ‖b n‖ ≤ v := leaf_knapowski_coefficient_norm_824 χ₁ χ hχ₁ (by linarith) hn1
  have hv : 0 ≤ v := (norm_nonneg _).trans hb
  have hnX := (Nat.le_floor_iff (Real.rpow_nonneg (zero_le_one.trans hX) _)).mp
    (Finset.mem_Icc.mp hnW).2
  have hw := leaf_knapowski_window_weight_824 hX (by exact_mod_cast hn1 : (1:ℝ) ≤ n)
    (show 0 < α by linarith) (show 0 ≤ c₁₃ by linarith) hδ hnX
  have hR : ‖lineWeight824 B r n‖ ≤ gap / α := by
    have h_lineWeight824 : ∀ (B : ℝ) (r n : ℕ), lineWeight824 B r n = (fun (B : ℝ) (r n : ℕ) => ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
        kerKnap1129 (2 * B) B (2 + t * Complex.I) ^ r / (n : ℂ) ^ (2 + t * Complex.I))) B r n := by
      intros
      rfl
    rw [h_lineWeight824]
    rw [leaf_knapowski_weight_line_shift_824 hB hr hn0]
    have h := leaf_knapowski_display35_824 (u := 2 * B * r - Real.log n) hB hr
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
private theorem leaf_knapowski_principal_pole_824 {q : ℕ} [NeZero q] : meromorphicOrderAt (1 : DirichletCharacter ℂ q).LFunction 1 = -1 := by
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
private theorem leaf_knapowski_exceptional_order_824 :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    ∃ b : ℝ, 0 < b ∧
    ∀ (q : ℕ) [NeZero q] (χ₁ χ : DirichletCharacter ℂ q) (β : ℝ), 2 ≤ q →
      1-b/Real.log q < β → β < 1 → χ₁ ≠ 1 → χ₁*χ₁ = 1 → χ₁.LFunction (β : ℂ) = 0 →
      χ ≠ 1 → meromorphicOrderAt (fKnap1129 χ₁ χ (1-β)) (β : ℂ) = 0 := by
  intro fKnap1129
  obtain ⟨b,hb,hsimple⟩ := LeanLab.ExceptionalSet.UpJ200.DeuringHeilbronnSplit1129.simple_exceptional_zero1129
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
      leaf_knapowski_principal_pole_824]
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
private theorem leaf_knapowski_left_absorption_824 {α δ X C : ℝ} (hα : 1 < α) (hd : 0 < δ)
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
private theorem leaf_knapowski_left_box_824 {α δ u v : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hu : 0 ≤ u) (hv : 0 < v) {w : ℂ} (hx : w.re ≤ -u * δ) (hd : v * δ ≤ ‖w‖) :
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    ‖kerKnap1129 (2 * (α / δ)) (α / δ) w‖ ≤ Real.exp (-α * u) / (α * v) := by
  intro kerKnap1129
  let B := α / δ
  have hB : 0 < B := div_pos hα hδ
  have hw : w.re ≤ 0 := hx.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hδ.le)
  have h1 := leaf_knapowski_kernel_envelope_824 B hB w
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
private theorem leaf_knapowski_left_majorant_824 {B : ℝ} (hB : 0 < B) {w : ℂ} (hw : w.re ≤ -1)
    {r : ℕ} (hr : 3 ≤ r) :
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    ‖kerKnap1129 (2*B) B w‖^r * (1 + |w.im|) ≤
      4 * Real.exp (-(B*r)) / (B^r * (1+w.im^2)) := by
  intro kerKnap1129
  have h1 : 1 ≤ ‖w‖ := (by linarith : 1 ≤ -w.re).trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  have hwpos : 0 < ‖w‖ := by linarith
  have hK := leaf_knapowski_left_box_824 hB (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)≤1)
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
private theorem leaf_knapowski_line_height_log_824 {q : ℕ} [NeZero q] (γ t : ℝ)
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
private theorem leaf_knapowski_left_euler_factor_824 {q p : ℕ} (χ : DirichletCharacter ℂ q)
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
private theorem leaf_knapowski_left_euler_product_824 {q k : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ k) {s : ℂ} (hs : s.re ≤ -1/4) : let E := fun z : ℂ => ∏ p ∈ q.primeFactors, (1 - χ (p : ZMod k) * (p : ℂ)^(-z))
    E s ≠ 0 ∧ ‖logDeriv E s‖ ≤
      ((2 : ℝ)^(1/4 : ℝ) / ((2 : ℝ)^(1/4 : ℝ)-1)) * Real.log q := by
  intro E
  let L := (2 : ℝ)^(1/4 : ℝ)
  have hL : 1 < L := Real.one_lt_rpow (by norm_num) (by norm_num)
  let e := fun p : ℕ => fun z : ℂ => 1 - χ (p : ZMod k) * (p : ℂ)^(-z)
  have hn (p : ℕ) (hp : p ∈ q.primeFactors) := leaf_knapowski_left_euler_factor_824 χ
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
private theorem leaf_knapowski_left_gamma_824 : ∃ A : ℝ, 0 ≤ A ∧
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
private theorem leaf_knapowski_primitive_left_824 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ z : ℂ,
      -1/2 ≤ z.re → z.re ≤ -1/4 → z.im ≠ 0 → χ.LFunction z ≠ 0 ∧
      ‖logDeriv χ.LFunction z‖ ≤ C * Real.log (q*(|z.im|+2)) := by
  obtain ⟨A,hA,hgamma⟩ := leaf_knapowski_left_gamma_824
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
private theorem leaf_knapowski_character_left_824 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      -1/2 ≤ z.re → z.re ≤ -1/4 → z.im ≠ 0 → χ.LFunction z ≠ 0 ∧
      ‖logDeriv χ.LFunction z‖ ≤ C * Real.log (q*(|z.im|+2)) := by
  obtain ⟨C,hC,hp⟩ := leaf_knapowski_primitive_left_824
  let L := (2:ℝ)^(1/4 : ℝ)
  have hL : 1 < L := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hD : 0 ≤ L/(L-1) := div_nonneg (by linarith) (by linarith)
  refine ⟨C+L/(L-1), by linarith, ?_⟩
  intro q _ χ z hlo hhi him
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  let E := fun s : ℂ => ∏ p ∈ q.primeFactors, (1-ψ (p : ZMod χ.conductor)*(p:ℂ)^(-s))
  have hprim := hp χ.conductor ψ χ.primitiveCharacter_isPrimitive z hlo hhi him
  have hE := leaf_knapowski_left_euler_product_824 (q := q) ψ hhi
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
private theorem leaf_knapowski_product_left_824 :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) [NeZero q] (χ₁ χ : DirichletCharacter ℂ q) (β : ℝ) (z : ℂ),
      3/4 ≤ β → β < 1 → z.re = -1/2 → z.im ≠ 0 →
      ‖logDeriv (fKnap1129 χ₁ χ (1-β)) z‖ ≤ C * Real.log (q*(|z.im|+2)) := by
  intro fKnap1129
  obtain ⟨A,hA,hh⟩ := leaf_knapowski_character_left_824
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
private theorem leaf_knapowski_vertical_param_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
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
private theorem leaf_knapowski_coefficient_entire_824 {α : ℝ} (hα : 0 < α) {ρ : ℂ} (hρ : ρ.re < 1) :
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
private theorem leaf_knapowski_weighted_mero_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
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
  refine ⟨hf,fun z => ((leaf_knapowski_coefficient_entire_824 hα hρ).analyticAt z).pow r |>.meromorphicAt.mul
    ((hf z).deriv.div (hf z))⟩


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
private theorem leaf_knapowski_left_small_824 :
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
  obtain ⟨C,hC,hh⟩ := leaf_knapowski_product_left_824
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
    have H := hlog.trans (mul_le_mul_of_nonneg_left (leaf_knapowski_line_height_log_824 ρ.im t hx) hC)
    have hn := leaf_knapowski_left_majorant_824 hB (w := w t) (by linarith) (by omega : 3 ≤ r)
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
  have hu : Measurable u := (leaf_knapowski_weighted_mero_824 χ₁ χ β ha hhi r).2.measurable.comp (by fun_prop)
  constructor
  · apply ((measurePreserving_add_left volume ρ.im).integrable_comp hu.aestronglyMeasurable).mp
    refine (integrable_inv_one_add_sq.const_mul D).mono' ((hu.comp (by fun_prop)).aestronglyMeasurable) ?_
    filter_upwards [hbound] with t ht
    have e := leaf_knapowski_vertical_param_824 χ₁ χ β α ρ r (x := -1/2-ρ.re) (by linarith) t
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
  apply leaf_knapowski_left_absorption_824 hα hd (by dsimp [δ]; linarith)
    (Real.one_le_exp (by norm_num : (0:ℝ)≤1) |>.trans he) (by positivity) (((le_max_right _ _).trans hK).trans hqx) hr'


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
private theorem leaf_knapowski_box_location_824 :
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
private theorem leaf_knapowski_box_log_824 {q : ℕ} (hq : 2 ≤ q) (ρ : ℂ) (hlo : 1 / 2 ≤ ρ.re)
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
private theorem leaf_knapowski_induced_euler_count_824 {q k : ℕ} [NeZero q]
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

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
private theorem leaf_knapowski_broad_window_824 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (S : Finset ℂ),
      (∀ z ∈ S, z ≠ 1 ∧ -1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im - t| ≤ 1 / 2) →
      ∑ z ∈ S, (analyticOrderNatAt χ.LFunction z : ℝ) ≤ C * Real.log (q * (|t| + 2)) := by
  classical
  obtain ⟨A, hA, hwindow⟩ := LeanLab.Linnik.ExplicitFormula.zero_mult_unit_window
  have hlog : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  refine ⟨A + 4 / Real.log (4 / 3), by positivity, ?_⟩
  intro q hq χ t S hS
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hcpos : (0 : ℝ) < χ.conductor := by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  let ψ := χ.primitiveCharacter
  let E := fun s : ℂ => ∏ p ∈ q.primeFactors, (1 - ψ (p : ZMod χ.conductor) * (p : ℂ) ^ (-s))
  have hE := leaf_knapowski_induced_euler_count_824 (q := q) ψ t S (fun z hz => (hS z hz).2)
  let T := max 0 (|t| - 1 / 2)
  have ht : 0 ≤ T := le_max_left _ _
  have hT : T ≤ |t| := max_le (abs_nonneg _) (by linarith)
  let W := S.filter (fun z => ψ.LFunction z = 0)
  have hp := hwindow χ.conductor ψ χ.primitiveCharacter_isPrimitive T ht W (by
    intro z hz
    obtain ⟨hz, h0⟩ := Finset.mem_filter.mp hz
    obtain ⟨hne, hlow, _, him⟩ := hS z hz
    have habs := abs_le.mp ((abs_abs_sub_abs_le_abs_sub z.im t).trans him)
    exact ⟨⟨h0, hlow, hne⟩, max_le (abs_nonneg _) (by linarith), by
      linarith [le_max_right 0 (|t| - 1 / 2)]⟩)
  have hP : ∑ z ∈ S, (analyticOrderNatAt ψ.LFunction z : ℝ) ≤ A * Real.log (q * (|t| + 2)) := by
    have hsum : ∑ z ∈ S, (analyticOrderNatAt ψ.LFunction z : ℝ) =
        ∑ z ∈ W, (analyticOrderNatAt ψ.LFunction z : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro z hz hn
      have hne : ψ.LFunction z ≠ 0 := fun h => hn (Finset.mem_filter.mpr ⟨hz,h⟩)
      simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hne)]
    rw [hsum]
    refine hp.trans (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) hA)
    · positivity
    · exact mul_le_mul (by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)
        (by linarith) (by linarith) (Nat.cast_nonneg _)
  have horder (z : ℂ) (hz : z ∈ S) : analyticOrderNatAt χ.LFunction z ≤
      analyticOrderNatAt ψ.LFunction z + analyticOrderNatAt E z := by
    have hne := (hS z hz).1
    have hL := LeanLab.Linnik.ExplicitFormula.analyticAt_LFunction ψ (s := z) (.inl hne)
    have hEa : AnalyticAt ℂ E z := by
      apply Finset.analyticAt_fun_prod
      intro p hp
      have hs := Complex.natCast_mem_slitPlane.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
      fun_prop
    have he : χ.LFunction =ᶠ[nhds z] ψ.LFunction * E := by
      filter_upwards [eventually_ne_nhds hne] with w hw
      simpa only [ψ, E, Pi.mul_apply, DirichletCharacter.changeLevel_primitiveCharacter] using
        DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level ψ (s := w) (.inr hw)
    simp only [analyticOrderNatAt, analyticOrderAt_congr he, analyticOrderAt_mul hL hEa]
    by_cases h1 : analyticOrderAt ψ.LFunction z = ⊤
    · simp [h1]
    by_cases h2 : analyticOrderAt E z = ⊤
    · simp [h2]
    exact (ENat.toNat_add h1 h2).le
  have he' : 4 * Real.log q / Real.log (4 / 3) ≤
      4 / Real.log (4 / 3) * Real.log (q * (|t| + 2)) := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hlog.le
    gcongr
    nlinarith [mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) (abs_nonneg t)]
  rw [add_mul]
  calc
    _ ≤ ∑ z ∈ S, ((analyticOrderNatAt ψ.LFunction z : ℝ) + (analyticOrderNatAt E z : ℝ)) :=
      Finset.sum_le_sum fun z hz => by exact_mod_cast horder z hz
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add hP (hE.trans he')


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
private theorem leaf_knapowski_principal_order_824 {q : ℕ} [NeZero q] {s : ℂ}
    (hpos : 0 < s.re) (hne : s ≠ 1) : analyticOrderNatAt (1 : DirichletCharacter ℂ q).LFunction s = analyticOrderNatAt riemannZeta s ∧
      ((1 : DirichletCharacter ℂ q).LFunction s = 0 ↔ riemannZeta s = 0) := by
  let E := fun z : ℂ => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))
  have hE : AnalyticAt ℂ E s := by
    apply Finset.analyticAt_fun_prod
    intro p hp
    have hs := Complex.natCast_mem_slitPlane.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    fun_prop
  have hunit : E s ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp hz =>
    hpos.ne' (LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129.euler_factor_zero_re1129
      (Nat.prime_of_mem_primeFactors hp).two_le hz))
  have he : (1 : DirichletCharacter ℂ q).LFunction =ᶠ[nhds s] E * riemannZeta := by
    filter_upwards [eventually_ne_nhds hne] with z hz
    exact DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hz
  have hζ : AnalyticAt ℂ riemannZeta s :=
    (differentiableOn_riemannZeta.analyticAt (isOpen_compl_singleton.mem_nhds hne))
  constructor
  · simp only [analyticOrderNatAt, analyticOrderAt_congr he, analyticOrderAt_mul hE hζ,
      hE.analyticOrderAt_eq_zero.mpr hunit, zero_add]
  · rw [he.eq_of_nhds, Pi.mul_apply, mul_eq_zero, or_iff_right hunit]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
private theorem leaf_knapowski_zeta_disc_824 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t r : ℝ, 0 < r → r ≤ 1 / 8 → ∀ S : Finset ℂ,
      (∀ z ∈ S, riemannZeta z = 0 ∧ ‖z - (1 + Complex.I * t)‖ ≤ r) →
      ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) ≤
        C * (1 + r * Real.log (1 + |t|)) := by
  classical
  obtain ⟨A, hA, hhi⟩ := LeanLab.Linnik.Decomp1532b2.local_zero_order_sum_zeta
  let K := Metric.closedBall (0 : ℂ) 4
  have hfin := (isCompact_closedBall (0 : ℂ) 4).inter_riemannZetaZeros_finite
  let V := ∑ z ∈ hfin.toFinset, (analyticOrderNatAt riemannZeta z : ℝ)
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨A + V, by linarith, ?_⟩
  intro t r hr hsmall S hS
  have hn : 0 ≤ r * Real.log (1 + |t|) :=
    mul_nonneg hr.le (Real.log_nonneg (by linarith [abs_nonneg t]))
  by_cases ht : 2 ≤ |t|
  · refine (hhi t r ht hr hsmall S hS).trans ?_
    have hl : Real.log |t| ≤ Real.log (1 + |t|) := Real.log_le_log (by linarith) (by linarith)
    exact mul_le_mul (by linarith) (by nlinarith [mul_le_mul_of_nonneg_left hl hr.le])
      (by nlinarith [mul_nonneg hr.le (Real.log_nonneg (show 1 ≤ |t| by linarith))]) (by linarith)
  · have hsub : S ⊆ hfin.toFinset := by
      intro z hz
      refine (Set.Finite.mem_toFinset hfin).mpr ⟨?_, (hS z hz).1⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hnorm : ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ ≤ 1 + |t| := by
        simpa [norm_mul] using norm_add_le (1 : ℂ) (Complex.I * (t : ℂ))
      linarith [norm_le_norm_sub_add z (1 + Complex.I * (t : ℂ)), (hS z hz).2]
    have hsV : ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) ≤ V :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    exact hsV.trans (by nlinarith [mul_nonneg (add_nonneg hA hV) hn])


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
private theorem leaf_knapowski_factor_square_824 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), 2 ≤ q → ∀ t ω : ℝ, 0 < ω →
    ∀ S : Finset ℂ, (∀ z ∈ S, ψ.LFunction z = 0 ∧ z ≠ 1 ∧ max (-1 / 2) (1 - 2 * ω) ≤ z.re ∧ |z.im - t| ≤ min ω (1 / 2)) →
      ∑ z ∈ S, (analyticOrderNatAt ψ.LFunction z : ℝ) ≤
        C * (1 + ω * Real.log (q * (1 + |t|))) := by
  obtain ⟨A, hA, hnon⟩ := LeanLab.Linnik.Decomp1532b2.local_zero_order_sum_nonprincipal
  obtain ⟨V, hV, hzeta⟩ := leaf_knapowski_zeta_disc_824
  obtain ⟨K, hK, hBt⟩ := LeanLab.Linnik.ExplicitFormula.page_log_Bt_le
  obtain ⟨D, hD, hwindow⟩ := leaf_knapowski_broad_window_824
  refine ⟨A * (1 + 3 * K) + 3 * V + 48 * D, by positivity, ?_⟩
  intro q hq ψ h2 t ω hω S hS
  have hlo (z : ℂ) (hz : z ∈ S) := (max_le_iff.mp (hS z hz).2.2.1)
  have him (z : ℂ) (hz : z ∈ S) := (le_min_iff.mp (hS z hz).2.2.2)
  let X : ℝ := q * (1 + |t|)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast h2
  have hqX : (q : ℝ) ≤ X := by dsimp [X]; nlinarith [mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) (abs_nonneg t)]
  have htX : 1 + |t| ≤ X := le_mul_of_one_le_left (by linarith [abs_nonneg t]) (by linarith)
  have hX : 2 ≤ X := hq2.trans hqX
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hprod : 0 ≤ ω * Real.log X := mul_nonneg hω.le hlog
  have hC1 : 0 ≤ A * (1 + 3 * K) := by positivity
  have absorb {B : ℝ} (hb : B ≤ A * (1 + 3 * K) + 3 * V + 48 * D) :
      B * (1 + ω * Real.log X) ≤ _ := mul_le_mul_of_nonneg_right hb (by linarith)
  have hright (z : ℂ) (hz : z ∈ S) : z.re < 1 := by
    by_contra! h
    exact ψ.LFunction_ne_zero_of_one_le_re (.inr (hS z hz).2.1) h (hS z hz).1
  by_cases hn : 3 * ω ≤ 1 / 8
  · have hdisc (z : ℂ) (hz : z ∈ S) : ‖z - (1 + Complex.I * t)‖ ≤ 3 * ω := by
      have h := Complex.norm_le_abs_re_add_abs_im (z - (1 + Complex.I * t))
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.I_mul_re, Complex.ofReal_im,
        neg_zero, add_zero, Complex.sub_im, Complex.add_im, Complex.one_im, Complex.I_mul_im,
        Complex.ofReal_re, zero_add, abs_of_nonpos (show z.re - 1 ≤ 0 by linarith [hright z hz])] at h
      linarith [(hlo z hz).2, (him z hz).1]
    by_cases hp : ψ = 1
    · subst ψ
      have hp' (z : ℂ) (hz : z ∈ S) :=
        leaf_knapowski_principal_order_824 (q := q) (s := z)
          (by linarith [(hlo z hz).2]) (hS z hz).2.1
      have hsum := hzeta t (3 * ω) (by positivity) hn S (fun z hz =>
        ⟨(hp' z hz).2.mp (hS z hz).1, hdisc z hz⟩)
      have heq : ∑ z ∈ S, (analyticOrderNatAt (1 : DirichletCharacter ℂ q).LFunction z : ℝ) =
          ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) :=
        Finset.sum_congr rfl fun z hz => by rw [(hp' z hz).1]
      rw [heq]
      refine hsum.trans (le_trans ?_ (absorb (B := 3 * V) (by linarith)))
      have hl := Real.log_le_log (show 0 < 1 + |t| by positivity) htX
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hω.le) hV]
    · have hsum := hnon q ψ hp t (3 * ω) (by positivity) hn S (fun z hz =>
        ⟨(hS z hz).1, hdisc z hz⟩)
      have hk := hBt (q := q) (t := t) hX hqX (by linarith)
      refine hsum.trans (le_trans ?_ (absorb (B := A * (1 + 3 * K)) (by linarith)))
      calc
        _ ≤ A * ((1 + 3 * K) * (1 + ω * Real.log X)) := by
          apply mul_le_mul_of_nonneg_left _ hA
          nlinarith [mul_le_mul_of_nonneg_left hk hω.le]
        _ = _ := by ring
  · have hw := hwindow q ψ t S (fun z hz =>
      ⟨(hS z hz).2.1, (hlo z hz).1, (hright z hz).le,
        (him z hz).2⟩)
    refine hw.trans (le_trans ?_ (absorb (B := 48 * D) (by linarith)))
    have hXX : q * (|t| + 2) ≤ X ^ 2 := by
      have he : q * (|t| + 2) = X + q := by dsimp [X]; ring
      rw [he]; nlinarith [mul_nonneg (show 0 ≤ X by linarith) (show 0 ≤ X - 2 by linarith)]
    have hl := Real.log_le_log (by positivity) hXX
    rw [Real.log_pow] at hl
    norm_num at hl
    nlinarith [mul_le_mul_of_nonneg_left hl hD,
      mul_nonneg (show 0 ≤ 48 * ω - 2 by linarith) (mul_nonneg hD hlog)]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
private theorem leaf_knapowski_product_square_824 :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) [NeZero q] (χ₁ χ : DirichletCharacter ℂ q) (β t ω : ℝ),
      2 ≤ q → χ ≠ 1 → β < 1 → 0 < ω → ∀ S : Finset ℂ,
      (∀ z ∈ S, z ≠ (β : ℂ) ∧ max (-1 / 2) (1 - 2 * ω) ≤ z.re ∧ |z.im - t| ≤ min ω (1 / 2)) →
        ∑ z ∈ S, (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β)) z : ℝ) ≤
          C * (1 + ω * Real.log (q * (1 + |t|))) := by
  intro fKnap1129
  classical
  obtain ⟨C, hC, hcount⟩ := leaf_knapowski_factor_square_824
  refine ⟨2 * C, by positivity, ?_⟩
  intro q _ χ₁ χ β t ω hq hχ hβ hω S hS
  let d : ℂ := ((1 - β : ℝ) : ℂ)
  let ψ := χ * χ₁
  let b := C * (1 + ω * Real.log (q * (1 + |t|)))
  have hraw (ξ : DirichletCharacter ℂ q) (T : Finset ℂ)
      (hT : ∀ z ∈ T, (z ≠ 1 ∨ ξ ≠ 1) ∧ max (-1 / 2) (1 - 2 * ω) ≤ z.re ∧ |z.im - t| ≤ min ω (1 / 2)) :
      ∑ z ∈ T, (analyticOrderNatAt ξ.LFunction z : ℝ) ≤ b := by
    let W := T.filter (fun z => ξ.LFunction z = 0)
    have hz := hcount q ξ hq t ω hω W (by
      intro z hz
      obtain ⟨hz, h0⟩ := Finset.mem_filter.mp hz
      refine ⟨h0, ?_, (hT z hz).2⟩
      intro he
      exact ξ.LFunction_ne_zero_of_one_le_re (hT z hz).1.symm (by simp [he]) h0)
    refine le_trans (le_of_eq ?_) hz
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z hz hn
    have hn' : ξ.LFunction z ≠ 0 := fun h => hn (Finset.mem_filter.mpr ⟨hz,h⟩)
    simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hn')]
  have h1 := hraw χ S (fun z hz => ⟨Or.inr hχ, (hS z hz).2⟩)
  let T := S.image (fun z : ℂ => z + d)
  have hne (z : ℂ) (hz : z ∈ S) : z + d ≠ 1 := by
    intro he
    apply (hS z hz).1
    dsimp [d] at he
    push_cast at he
    linear_combination he
  have h2 := hraw ψ T (by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨Or.inl (hne z hz), ?_, ?_⟩
    · exact (hS z hz).2.1.trans (by dsimp [d]; linarith)
    · simpa [d] using (hS z hz).2.2)
  dsimp only [T] at h2
  rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)] at h2
  have hord (z : ℂ) (hz : z ∈ S) : analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β)) z ≤
      analyticOrderNatAt χ.LFunction z + analyticOrderNatAt ψ.LFunction (z + d) := by
    have ha := (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
    have hb := LeanLab.Linnik.ExplicitFormula.analyticAt_LFunction ψ (s := z+d) (.inl (hne z hz))
    have hc : AnalyticAt ℂ (fun z : ℂ => z + d) z := analyticAt_id.add analyticAt_const
    have hd : deriv (fun z : ℂ => z + d) z ≠ 0 := by simp
    have ho := analyticOrderAt_comp_of_deriv_ne_zero (f := ψ.LFunction) hc hd
    change (analyticOrderAt (χ.LFunction * (ψ.LFunction ∘ fun w : ℂ => w + d)) z).toNat ≤ _
    rw [analyticOrderAt_mul ha (hb.comp_of_eq hc rfl), ho]
    by_cases h : analyticOrderAt χ.LFunction z = ⊤
    · simp [h]
    by_cases h' : analyticOrderAt ψ.LFunction (z+d) = ⊤
    · simp [h']
    exact (ENat.toNat_add h h').le
  calc
    _ ≤ ∑ z ∈ S, ((analyticOrderNatAt χ.LFunction z : ℝ) + (analyticOrderNatAt ψ.LFunction (z+d) : ℝ)) :=
      Finset.sum_le_sum fun z hz => by exact_mod_cast hord z hz
    _ ≤ b + b := by rw [Finset.sum_add_distrib]; exact add_le_add h1 h2
    _ = _ := by dsimp [b]; ring


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
private theorem leaf_knapowski_box_mass_824 :
    let lamKnap1129 (m : ℕ) (ρ : ℂ) : ℝ := ((1 - ρ.re) * Real.log (m * (1 + |ρ.im|)));
    let boxHeight824 (ρ : ℂ) (side : Bool) (j : ℕ) : ℝ := (ρ.im + (if side then 1 else -1) * ((j : ℝ) + 1 / 2) * (1-ρ.re));
    let farBoxIndex824 (ρ z : ℂ) : Bool × ℕ × ℕ := ((decide (ρ.im ≤ z.im), ⌊(ρ.re-z.re) / (1-ρ.re)⌋₊,
    ⌊|z.im-ρ.im| / (1-ρ.re)⌋₊));
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : ℕ) [NeZero q] (χ₁ χ : DirichletCharacter ℂ q) (β : ℝ) (ρ : ℂ),
      2 ≤ q → χ ≠ 1 → β < 1 → 1 / 2 ≤ ρ.re → ρ.re < 1 → ∀ s i j (S : Finset ℂ),
      (∀ z ∈ S, z ∈ zerosKnap1129 χ₁ χ β ∧ farBoxIndex824 ρ z = (s,i,j)) →
      ∑ z ∈ S, (analyticOrderNatAt (fKnap1129 χ₁ χ (1-β)) z : ℝ) ≤
        C * ((i : ℝ)+2) * ((j : ℝ)+2) * (1 + lamKnap1129 q ρ) := by
  intro lamKnap1129 boxHeight824 farBoxIndex824 fKnap1129 zerosKnap1129
  obtain ⟨C, hC, hcount⟩ := leaf_knapowski_product_square_824
  refine ⟨C,hC,?_⟩
  intro q _ χ₁ χ β ρ hq hχ hβ hlo hhi s i j S hS
  let δ := 1 - ρ.re
  let ω := ((i : ℝ)+2)*δ/2
  have hδ : 0 < δ := sub_pos.mpr hhi
  have hω : 0 < ω := by dsimp [ω]; positivity
  have h := hcount q χ₁ χ β (boxHeight824 ρ s j) ω hq hχ hβ hω S (by
    intro z hz
    obtain ⟨⟨hβz,hxz,_⟩, hidx⟩ := hS z hz
    obtain ⟨hx, hy, _, _, _⟩ := leaf_knapowski_box_location_824 hhi hidx
    refine ⟨hβz, max_le hxz.le ?_, le_min ?_ ?_⟩
    · dsimp [ω,δ]; linarith
    · dsimp [ω,δ]; nlinarith [mul_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i) hδ.le]
    · linarith)
  have hl := leaf_knapowski_box_log_824 hq ρ hlo hhi s j
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ Real.log (q * (1 + |ρ.im|)) := Real.log_nonneg
    (by nlinarith [mul_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q) (abs_nonneg ρ.im)])
  have hpos : 0 ≤ (i+2 : ℝ)*(j+2 : ℝ) * (δ * Real.log (q * (1 + |ρ.im|))) := by positivity
  refine h.trans ?_
  rw [show C * ((i:ℝ)+2) * ((j:ℝ)+2) * (1 + lamKnap1129 q ρ) =
      C * (((i:ℝ)+2) * ((j:ℝ)+2) * (1 + δ * Real.log (q * (1 + |ρ.im|)))) by unfold lamKnap1129; dsimp [δ]; ring]
  apply mul_le_mul_of_nonneg_left _ hC
  have hb := mul_le_mul_of_nonneg_left hl hω.le
  dsimp [ω] at hb ⊢
  nlinarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) (Nat.cast_nonneg j : (0 : ℝ) ≤ j),
    Nat.cast_nonneg i (α := ℝ), Nat.cast_nonneg j (α := ℝ)]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
private theorem leaf_knapowski_left_power_824 {α δ i J : ℝ} (hα : 1 < α) (hδ : 0 < δ)
    (hi : 0 ≤ i) (hJ : 1 ≤ J) {w : ℂ} (hx : w.re ≤ -i * δ) (hd : J * δ ≤ ‖w‖)
    {r : ℕ} (hr : 3 ≤ r) :
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    ‖kerKnap1129 (2 * (α / δ)) (α / δ) w‖ ^ r ≤
      Real.exp (-i) / (α ^ r * J ^ 3) := by
  intro kerKnap1129
  have hj : 0 < J := by linarith
  have ha : 0 < α := by linarith
  have h := pow_le_pow_left₀ (norm_nonneg _) (leaf_knapowski_left_box_824 ha hδ hi hj hx hd) r
  rw [div_pow, mul_pow, ← Real.exp_nat_mul] at h
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have he : (r : ℝ) * (-α * i) ≤ -i := by
    have hh : 1 ≤ (r : ℝ) * α := one_le_mul_of_one_le_of_one_le hr' hα.le
    nlinarith [mul_nonneg hi (sub_nonneg.mpr hh)]
  refine h.trans (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr he) (by positivity) ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ hr) (by positivity)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
private theorem leaf_knapowski_right_box_824 {B x y : ℝ} (hB : 0 < B) (hy : 0 < y)
    {w : ℂ} (hx : 0 ≤ w.re) (hx' : w.re ≤ x) (hd : y ≤ |w.im|) :
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    ‖kerKnap1129 (2 * B) B w‖ ≤ Real.exp (3 * B * x) / (B * y) := by
  intro kerKnap1129
  have h1 := leaf_knapowski_kernel_envelope_824 B hB w
  change ‖kerKnap1129 (2 * B) B w‖ ≤ _ at h1
  rw [abs_of_nonneg (mul_nonneg hB.le hx)] at h1
  refine h1.trans (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_) (mul_pos hB hy) ?_)
  · nlinarith [mul_le_mul_of_nonneg_left hx' hB.le]
  · exact mul_le_mul_of_nonneg_left (hd.trans (Complex.abs_im_le_norm w)) hB.le


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
private theorem leaf_knapowski_right_power_824 {α δ J c : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hJ : 1 ≤ J) (hc : 0 ≤ c) {w : ℂ} (hx : 0 ≤ w.re) (hx' : w.re ≤ δ)
    (hy : J * δ ≤ |w.im|) {r : ℕ} (hr : 12 ≤ r)
    (hreg : 3 * (α / δ) * w.re * r ≤ c ∨ Real.exp (4 * α) ≤ J) :
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    ‖kerKnap1129 (2 * (α / δ)) (α / δ) w‖ ^ r ≤
      Real.exp c / (α ^ r * J ^ 3) := by
  intro kerKnap1129
  have hB : 0 < α / δ := div_pos hα hδ
  have hj : 0 < J := by linarith
  have he := leaf_knapowski_right_box_824 hB (mul_pos hj hδ) hx le_rfl hy
  have hh : α / δ * (J * δ) = α * J := by field_simp
  rw [hh] at he
  have h := pow_le_pow_left₀ (norm_nonneg _) he r
  rw [div_pow, mul_pow, ← Real.exp_nat_mul] at h
  rcases hreg with hb | hb
  · apply h.trans
    refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ (by omega : 3 ≤ r)) (by positivity)
  · have hr' : (12 : ℝ) ≤ r := by exact_mod_cast hr
    have hmul : α / δ * w.re ≤ α := by
      simpa [div_mul_cancel₀ _ hδ.ne'] using mul_le_mul_of_nonneg_left hx' hB.le
    have hh' : (r : ℝ) * (3 * (α / δ) * w.re) ≤ ((r - 3 : ℕ) : ℝ) * (4 * α) := by
      rw [Nat.cast_sub (by omega : 3 ≤ r)]
      norm_num
      nlinarith [mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ r by positivity),
        mul_nonneg hα.le (sub_nonneg.mpr hr')]
    have hpow : Real.exp ((r : ℝ) * (3 * (α / δ) * w.re)) ≤ J ^ (r - 3) := by
      refine (Real.exp_le_exp.mpr hh').trans ?_
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hb _
    have hjr : J ^ r = J ^ (r - 3) * J ^ 3 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    apply h.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity), hjr]
    have hc' : 1 ≤ Real.exp c := Real.one_le_exp hc
    calc
      _ ≤ J ^ (r - 3) * (α ^ r * J ^ 3) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = 1 * (α ^ r * (J ^ (r - 3) * J ^ 3)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc' (by positivity)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
private theorem leaf_knapowski_far_coefficient_824 :
    let nearQKnap1129 (ρ : ℂ) : Set ℂ := ({z | |z.im - ρ.im| ≤ 1 - ρ.re ∧ 1 - 2 * (1 - ρ.re) ≤ z.re ∧ z.re ≤ 1});
    let farBoxIndex824 (ρ z : ℂ) : Bool × ℕ × ℕ := ((decide (ρ.im ≤ z.im), ⌊(ρ.re-z.re) / (1-ρ.re)⌋₊,
    ⌊|z.im-ρ.im| / (1-ρ.re)⌋₊));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    ∀ {α c : ℝ} (hα : 1 < α) (hc : 0 ≤ c)
    {ρ z : ℂ} (hlo : 1/2 ≤ ρ.re) (hhi : ρ.re < 1) (hz1 : z.re ≤ 1)
    (hz : z ∉ nearQKnap1129 ρ) {r : ℕ} (hr : 12 ≤ r)
    (hreg : ρ.re ≤ z.re → |z.im-ρ.im| ≤ Real.exp (4*α) →
      3 * (α/(1-ρ.re)) * (z.re-ρ.re) * r ≤ c), let p := farBoxIndex824 ρ z
    ‖aKnap1129 α ρ z‖^r ≤ (Real.exp c / α^r) * Real.exp (-(p.2.1 : ℝ)) /
      max 1 (p.2.2 : ℝ)^3 := by
  intro nearQKnap1129 farBoxIndex824 kerKnap1129 aKnap1129 α c hα hc ρ z hlo hhi hz1 hz r hr hreg
  intro p
  generalize heidx : p = pp
  obtain ⟨s,i,j⟩ := pp
  let δ := 1 - ρ.re
  let w := z-ρ
  let J : ℝ := max 1 (j : ℝ)
  have hδ : 0 < δ := sub_pos.mpr hhi
  have hJ : 1 ≤ J := le_max_left _ _
  have hb := leaf_knapowski_box_location_824 hhi heidx
  have hy : (j : ℝ)*δ ≤ |w.im| := hb.2.2.1
  have hy' : |w.im| < ((j : ℝ)+1)*δ := hb.2.2.2.1
  have hsep : δ ≤ |w.im| ∨ δ ≤ -w.re := by
    by_contra! h
    apply hz
    change |w.im| ≤ δ ∧ 1 - 2*δ ≤ z.re ∧ z.re ≤ 1
    exact ⟨h.1.le, by dsimp [w,δ] at h ⊢; linarith, hz1⟩
  have hn : δ ≤ ‖w‖ := hsep.elim (fun h => h.trans (Complex.abs_im_le_norm _))
    (fun h => h.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _)))
  have hn' : J*δ ≤ ‖w‖ := by
    rw [show J = max 1 (j:ℝ) from rfl, max_mul_of_nonneg _ _ hδ.le, one_mul]
    exact max_le hn (hy.trans (Complex.abs_im_le_norm _))
  have hne : z ≠ ρ := by
    intro h; apply hz
    subst z
    change |ρ.im-ρ.im| ≤ 1-ρ.re ∧ 1-2*(1-ρ.re) ≤ ρ.re ∧ ρ.re ≤ 1
    exact ⟨by rw [sub_self, abs_zero]; linarith, by linarith, hhi.le⟩
  have hA : 2 * α / (1-ρ.re) = 2 * (α/δ) := by dsimp [δ]; ring
  unfold aKnap1129; rw [ if_neg hne,  hA]
  change ‖kerKnap1129 (2*(α/δ)) (α/δ) w‖ ^ r ≤ _ * Real.exp (-(i:ℝ)) / J^3
  by_cases hx : w.re ≤ 0
  · have hleft : w.re ≤ -(i:ℝ)*δ := by
      by_cases hi : i = 0
      · simpa [hi] using hx
      · have h := hb.2.2.2.2 (Nat.pos_of_ne_zero hi)
        dsimp [w,δ]; linarith
    have h := leaf_knapowski_left_power_824 hα hδ (Nat.cast_nonneg i) hJ hleft hn' (by omega : 3≤r)
    refine h.trans ?_
    have he : 1 ≤ Real.exp c := Real.one_le_exp hc
    have hp : 0 ≤ Real.exp (-(i:ℝ)) / (α^r * J^3) := by positivity
    calc
      _ ≤ Real.exp c * (Real.exp (-(i:ℝ)) / (α^r * J^3)) := le_mul_of_one_le_left hp he
      _ = _ := by ring
  · have hpos : 0 < w.re := lt_of_not_ge hx
    have hi : i = 0 := by
      by_contra hi
      have h := hb.2.2.2.2 (Nat.pos_of_ne_zero hi)
      have hnn := mul_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i) hδ.le
      dsimp [w,δ] at hpos hnn; linarith
    have hym : δ ≤ |w.im| := hsep.resolve_right (by linarith)
    have hyJ : J*δ ≤ |w.im| := by
      rw [show J = max 1 (j : ℝ) from rfl, max_mul_of_nonneg _ _ hδ.le, one_mul]
      exact max_le hym hy
    have hright : w.re ≤ δ := by dsimp [w,δ]; linarith
    have hrgn : 3 * (α / δ) * w.re * r ≤ c ∨ Real.exp (4*α) ≤ J := by
      by_cases ht : |w.im| ≤ Real.exp (4*α)
      · exact Or.inl (hreg (by dsimp [w] at hpos; linarith) ht)
      · apply Or.inr
        have he : 1 ≤ Real.exp (4*α) := Real.one_le_exp (by linarith)
        refine le_trans ?_ (le_max_right 1 (j:ℝ))
        have hhalf : δ ≤ 1/2 := by dsimp [δ]; linarith
        nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) (sub_nonneg.mpr hhalf)]
    have h := leaf_knapowski_right_power_824 (by linarith : 0 < α) hδ hJ hc hpos.le hright hyJ hr hrgn
    simpa only [hi, Nat.cast_zero, neg_zero, Real.exp_zero, mul_one, div_div] using h


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
private theorem leaf_knapowski_near_finite_824 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m)
    {β : ℝ} (hχ : χ ≠ 1) (hβ : β < 1) (ρ : ℂ) :
    let nearQKnap1129 (ρ : ℂ) : Set ℂ := ({z | |z.im - ρ.im| ≤ 1 - ρ.re ∧ 1 - 2 * (1 - ρ.re) ≤ z.re ∧ z.re ≤ 1});
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
    (zerosKnap1129 χ₁ χ β ∩ nearQKnap1129 ρ).Finite := by
  intro nearQKnap1129 fKnap1129 zerosKnap1129
  classical
  let d : ℂ := ((1 - β : ℝ) : ℂ)
  let ψ := χ * χ₁
  let H := fun z : ℂ => if ψ = 1 then DirichletCharacter.LFunctionTrivChar₁ m (z + d)
    else ψ.LFunction (z + d)
  have hD : Differentiable ℂ H := by
    by_cases h : ψ = 1
    · simp only [H, if_pos h]
      exact (DirichletCharacter.differentiable_LFunctionTrivChar₁ m).comp (differentiable_id.add_const d)
    · simp only [H, if_neg h]
      exact (DirichletCharacter.differentiable_LFunction h).comp (differentiable_id.add_const d)
  have hright : 1 < ((2 : ℂ) + d).re := by dsimp [d]; linarith
  have hne : (2 : ℂ) + d ≠ 1 := by intro h; simpa [h] using hright
  have hH : H 2 ≠ 0 := by
    by_cases h : ψ = 1
    · simp only [H, h, ite_true, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hne]
      exact mul_ne_zero (sub_ne_zero.mpr hne)
        (DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (.inr hne) hright.le)
    · simpa [H, h] using DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (.inr hne) hright.le
  let g := fun z : ℂ => χ.LFunction z * H z
  have hg : AnalyticOnNhd ℂ g Set.univ := fun z _ =>
    ((DirichletCharacter.differentiable_LFunction hχ).mul hD).analyticAt z
  have h2 : g 2 ≠ 0 := mul_ne_zero
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by norm_num)) hH
  let K := Complex.reProdIm (Set.Icc (1 - 2 * (1 - ρ.re)) 1)
    (Set.Icc (ρ.im - (1 - ρ.re)) (ρ.im + (1 - ρ.re)))
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hf := hK.finite_sdiff_of_mem_codiscreteWithin
    (Filter.codiscreteWithin_mono (Set.subset_univ _) (hg.preimage_zero_mem_codiscrete h2))
  apply hf.subset
  intro z hz
  obtain ⟨⟨hzβ, _, hz0⟩, him, hlo, hup⟩ := hz
  refine ⟨⟨⟨hlo, hup⟩, ?_⟩, ?_⟩
  · obtain ⟨a,b⟩ := abs_le.mp him
    exact ⟨by linarith, by linarith⟩
  · have hzd : z + d ≠ 1 := by
      intro he
      apply hzβ
      dsimp [d] at he
      push_cast at he
      linear_combination he
    change ¬ g z ∈ ({0} : Set ℂ)ᶜ
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not]
    obtain ha | hb := mul_eq_zero.mp hz0
    · exact mul_eq_zero_of_left ha _
    · apply mul_eq_zero_of_right
      by_cases h : ψ = 1
      · change ψ.LFunction (z + d) = 0 at hb
        rw [h] at hb
        simp [H, h, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hzd, hb]
      · change ψ.LFunction (z + d) = 0 at hb
        simpa only [H, if_neg h] using hb


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
private theorem leaf_knapowski_box_series_824 : Summable (fun p : Bool × ℕ × ℕ => ((p.2.1 : ℝ) + 2) * Real.exp (-(p.2.1 : ℝ)) *
      (((p.2.2 : ℝ) + 2) / max 1 (p.2.2 : ℝ) ^ 3)) := by
  let a := fun i : ℕ => ((i : ℝ) + 2) * Real.exp (-(i : ℝ))
  let b := fun j : ℕ => ((j : ℝ) + 2) / max 1 (j : ℝ) ^ 3
  have he : ‖Real.exp (-1)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; norm_num
  have ha : Summable a := by
    have hh := (summable_pow_mul_geometric_of_norm_lt_one 1 he).add
      ((summable_geometric_of_norm_lt_one he).mul_left 2)
    refine hh.congr (fun i => ?_)
    dsimp [a]
    rw [← Real.exp_nat_mul]
    simp only [pow_one, mul_neg, mul_one]
    ring
  have hb : Summable b := by
    apply (summable_nat_add_iff 1).mp
    have hs := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    refine (hs.mul_left (3 : ℝ)).of_nonneg_of_le (fun j => by dsimp [b]; positivity) ?_
    intro j
    dsimp [b]
    push_cast
    rw [max_eq_right (by linarith [Nat.cast_nonneg j (α := ℝ)] : 1 ≤ (j : ℝ)+1)]
    have hj : 0 < (j : ℝ)+1 := by positivity
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j) (sq_nonneg ((j:ℝ)+1))]
  have htwo : Summable (fun ij : ℕ × ℕ => a ij.1 * b ij.2) := by
    apply (summable_prod_of_nonneg (fun ij => by dsimp [a,b]; positivity)).mpr
    refine ⟨fun i => hb.mul_left (a i), ?_⟩
    simp only [tsum_mul_left]
    exact ha.mul_right _
  apply (summable_prod_of_nonneg (fun p => by positivity)).mpr
  exact ⟨fun _ => htwo, (hasSum_fintype _).summable⟩


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
private theorem leaf_knapowski_sum_boxes_824 {Z : Set ℂ} (idx : ℂ → Bool × ℕ × ℕ)
    (m k : ℂ → ℝ) (hm : ∀ z, 0 ≤ m z) (hk : ∀ z, 0 ≤ k z)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcount : ∀ s i j (T : Finset ℂ), (∀ z ∈ T, z ∈ Z ∧ idx z = (s,i,j)) →
      ∑ z ∈ T, m z ≤ A * ((i:ℝ)+2) * ((j:ℝ)+2))
    (hpoint : ∀ z ∈ Z, k z ≤ B * Real.exp (-( (idx z).2.1 : ℝ)) / max 1 ((idx z).2.2 : ℝ)^3) : Summable (Z.indicator (fun z => m z * k z)) ∧
    ∑' z, Z.indicator (fun z => m z * k z) z ≤ A * B *
      ∑' p : Bool × ℕ × ℕ, ((p.2.1 : ℝ)+2) * Real.exp (-(p.2.1 : ℝ)) *
        (((p.2.2 : ℝ)+2) / max 1 (p.2.2 : ℝ)^3) := by
  classical
  let g := fun p : Bool × ℕ × ℕ => ((p.2.1 : ℝ)+2) * Real.exp (-(p.2.1 : ℝ)) *
    (((p.2.2 : ℝ)+2) / max 1 (p.2.2 : ℝ)^3)
  have hg : ∀ p, 0 ≤ g p := fun p => by dsimp [g]; positivity
  have hnn : 0 ≤ Z.indicator (fun z => m z * k z) := fun z =>
    Set.indicator_nonneg (fun x _ => mul_nonneg (hm x) (hk x)) _
  have hfinite (U : Finset ℂ) : ∑ z ∈ U, Z.indicator (fun z => m z * k z) z ≤ A*B * ∑' p, g p := by
    let S := U.filter (fun z => z ∈ Z)
    have hsum : ∑ z ∈ U, Z.indicator (fun z => m z * k z) z = ∑ z ∈ S, m z * k z := by
      simp [S, Finset.sum_filter, Set.indicator_apply]
    rw [hsum, ← Finset.sum_fiberwise_of_maps_to (fun z _ => Finset.mem_image_of_mem idx (by assumption : z ∈ S)) (fun z => m z * k z)]
    have hf (p : Bool × ℕ × ℕ) :
        ∑ z ∈ S with idx z = p, m z * k z ≤ A*B * g p := by
      obtain ⟨s,i,j⟩ := p
      let T := S.filter (fun z => idx z = (s,i,j))
      have hT (z : ℂ) (hz : z ∈ T) : z ∈ Z ∧ idx z = (s,i,j) := by
        obtain ⟨hs, hi⟩ := Finset.mem_filter.mp hz
        exact ⟨(Finset.mem_filter.mp hs).2, hi⟩
      let v := B * Real.exp (-(i:ℝ)) / max 1 (j:ℝ)^3
      have hv : 0 ≤ v := by dsimp [v]; positivity
      calc
        _ ≤ ∑ z ∈ T, m z * v := Finset.sum_le_sum (fun z hz =>
          mul_le_mul_of_nonneg_left (by simpa only [(hT z hz).2] using hpoint z (hT z hz).1) (hm z))
        _ = (∑ z ∈ T, m z) * v := (Finset.sum_mul _ _ _).symm
        _ ≤ A * ((i:ℝ)+2) * ((j:ℝ)+2) * v :=
          mul_le_mul_of_nonneg_right (hcount s i j T hT) hv
        _ = _ := by dsimp [g,v]; ring
    calc
      _ ≤ ∑ p ∈ S.image idx, A*B*g p := Finset.sum_le_sum fun p _ => hf p
      _ = A*B * ∑ p ∈ S.image idx, g p := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (leaf_knapowski_box_series_824.sum_le_tsum _ (fun p _ => hg p)) (mul_nonneg hA hB)
  exact ⟨summable_of_sum_le hnn hfinite, Real.tsum_le_of_sum_le hnn hfinite⟩


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
private theorem leaf_knapowski_zero_re_824 :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
    ∀ {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    {β : ℝ} (hβ : β < 1) (hχ : χ ≠ 1) {z : ℂ} (hz : z ∈ zerosKnap1129 χ₁ χ β), z.re < 1 := by
  intro fKnap1129 zerosKnap1129 q _inst1 χ₁ χ β hβ hχ z hz
  by_contra! h
  have hright : 1 < (z + ((1-β : ℝ) : ℂ)).re := by simp; linarith
  apply mul_ne_zero (χ.LFunction_ne_zero_of_one_le_re (.inl hχ) h) _ hz.2.2
  exact (χ*χ₁).LFunction_ne_zero_of_one_le_re (.inr (by intro he; rw [he, Complex.one_re] at hright; exact lt_irrefl _ hright)) hright.le


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
private theorem leaf_knapowski_residue_summable_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (hq : 2 ≤ q) (hχ : χ ≠ 1) {β α : ℝ} (hβ : β < 1) (hα : 1 < α)
    {ρ : ℂ} (hlo : 1/2 ≤ ρ.re) (hhi : ρ.re < 1) {r : ℕ} (hr : 12 ≤ r) :
    let lamKnap1129 (m : ℕ) (ρ : ℂ) : ℝ := ((1 - ρ.re) * Real.log (m * (1 + |ρ.im|)));
    let nearQKnap1129 (ρ : ℂ) : Set ℂ := ({z | |z.im - ρ.im| ≤ 1 - ρ.re ∧ 1 - 2 * (1 - ρ.re) ≤ z.re ∧ z.re ≤ 1});
    let farBoxIndex824 (ρ z : ℂ) : Bool × ℕ × ℕ := ((decide (ρ.im ≤ z.im), ⌊(ρ.re-z.re) / (1-ρ.re)⌋₊,
    ⌊|z.im-ρ.im| / (1-ρ.re)⌋₊));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
    Summable ((zerosKnap1129 χ₁ χ β).indicator (fun z =>
      (analyticOrderNatAt (fKnap1129 χ₁ χ (1-β)) z : ℝ) * ‖aKnap1129 α ρ z‖^r)) := by
  intro lamKnap1129 nearQKnap1129 farBoxIndex824 kerKnap1129 aKnap1129 fKnap1129 zerosKnap1129
  classical
  obtain ⟨C,hC,hmass⟩ := leaf_knapowski_box_mass_824
  let M := fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1-β)) z : ℝ)
  let K := fun z => ‖aKnap1129 α ρ z‖^r
  let Z := zerosKnap1129 χ₁ χ β
  let Q := nearQKnap1129 ρ
  let v := lamKnap1129 q ρ
  have ha : 0 < α := by linarith
  have hδ := sub_pos.mpr hhi
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0 ≤ Real.log (q * (1 + |ρ.im|)) := Real.log_nonneg
    (by nlinarith [mul_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q) (abs_nonneg ρ.im)])
  have hv : 0 ≤ v := mul_nonneg hδ.le hlog
  have hc : 0 ≤ 3*α*r := by positivity
  have hfar := (leaf_knapowski_sum_boxes_824 (Z := Z \ Q) (farBoxIndex824 ρ) M K
    (fun _ => Nat.cast_nonneg _) (fun _ => by dsimp [K]; positivity)
    (show 0 ≤ C*(1+v) by positivity) (show 0 ≤ Real.exp (3*α*r)/α^r by positivity) (by
      intro s i j T hT
      have H := hmass q χ₁ χ β ρ hq hχ hβ hlo hhi s i j T (fun z hz =>
        ⟨(hT z hz).1.1,(hT z hz).2⟩)
      dsimp only [v,M]; nlinarith only [H]) (by
      intro z hz
      have hzr := leaf_knapowski_zero_re_824 χ₁ χ hβ hχ hz.1
      apply leaf_knapowski_far_coefficient_824 hα hc hlo hhi hzr.le hz.2 hr
      intro _ _
      have hm := mul_le_mul_of_nonneg_left (show z.re-ρ.re ≤ 1-ρ.re by linarith)
        (div_pos ha hδ).le
      rw [div_mul_cancel₀ _ hδ.ne'] at hm
      nlinarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg r : (0:ℝ) ≤ r)])).1
  have hfin := leaf_knapowski_near_finite_824 χ₁ χ hχ hβ ρ
  have hnear : Summable ((Z ∩ Q).indicator (fun z => M z * K z)) :=
    summable_of_hasFiniteSupport (hfin.subset Set.support_indicator_subset)
  refine (hfar.add hnear).congr (fun z => ?_)
  change (Z \ Q).indicator _ z + (Z ∩ Q).indicator _ z = Z.indicator _ z
  by_cases hz : z ∈ Z <;> by_cases hqz : z ∈ Q <;> simp [Set.indicator_apply,hz,hqz,M,K]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
private theorem leaf_knapowski_rectangle_824 {f a : ℂ → ℂ} {u v : ℂ} (n : ℂ → ℤ)
    (hx : u.re ≤ v.re) (hy : u.im ≤ v.im) (hf : MeromorphicOn f (Complex.Rectangle u v))
    (ha : Differentiable ℂ a) (hn : ∀ z ∈ Complex.Rectangle u v, meromorphicOrderAt f z = n z)
    (hb : ∀ z ∈ RectangleBorder u v, n z = 0) : RectangleIntegral' (a * logDeriv f) u v =
      ∑' z : ℂ, (Complex.Rectangle u v).indicator (fun z => (n z : ℂ)*a z) z := by
  classical
  let R := Complex.Rectangle u v
  let g := a * logDeriv f
  have hg : MeromorphicOn g R := fun z hz =>
    (ha.analyticAt z).meromorphicAt.mul ((hf z hz).deriv.div (hf z hz))
  have horder (z : ℂ) (hz : z ∈ R) : meromorphicOrderAt g z =
      meromorphicOrderAt a z + meromorphicOrderAt (logDeriv f) z :=
    meromorphicOrderAt_mul (ha.analyticAt z).meromorphicAt ((hf z hz).deriv.div (hf z hz))
  have hnon (z : ℂ) (hz : z ∈ R) (h : n z = 0) : 0 ≤ meromorphicOrderAt g z := by
    rw [horder z hz]
    exact add_nonneg (ha.analyticAt z).meromorphicOrderAt_nonneg
      (meromorphicOrderAt_logDeriv_nonneg (hf z hz) (by simpa [h] using hn z hz))
  have hsimple : HasSimplePolesOn g R := by
    intro z hz
    by_cases h : n z = 0
    · exact (by exact_mod_cast (by norm_num : (-1:ℤ) ≤ 0) : ((-1:ℤ):WithTop ℤ) ≤ 0).trans (hnon z hz h)
    · rw [horder z hz, meromorphicOrderAt_logDeriv_eq_neg_one (hf z hz)
        (by simpa [hn z hz] using h) (by simp [hn z hz])]
      simpa [add_comm] using add_le_add_right (ha.analyticAt z).meromorphicOrderAt_nonneg (-1)
  have hborder : Disjoint (RectangleBorder u v) {z | meromorphicOrderAt g z < 0} := by
    apply Set.disjoint_left.mpr
    intro z hz hp
    exact (hnon z (rectangleBorder_subset_rectangle u v hz) (hb z hz)).not_gt hp
  have hcompact : IsCompact R := isCompact_uIcc.reProdIm isCompact_uIcc
  have hfin : (R ∩ {z | meromorphicOrderAt g z < 0}).Finite := by
    apply ((MeromorphicOn.divisor g R).finiteSupport hcompact).subset
    intro z hz
    rw [Function.mem_support,MeromorphicOn.divisor_apply hg hz.1]
    have hh : meromorphicOrderAt g z < 0 := hz.2
    obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt (hh.trans_le le_top))
    rw [← hk]
    have hh : (k : WithTop ℤ) < 0 := hk ▸ hz.2
    simpa using (show k ≠ 0 by exact_mod_cast hh.ne)
  change RectangleIntegral' g u v = _
  rw [RectangleIntegral'_eq_sumResiduesIn hx hy hg hborder hfin hsimple,
    sumResiduesIn,_root_.tsum_subtype]
  apply tsum_congr
  intro z
  by_cases hz : z ∈ R
  · have hres : residue g z = (n z : ℂ)*a z := by
      apply residue_eq_of_tendsto
      have h := (LeanLab.PNTPort.ExplicitPsi1.tendsto_mul_logDeriv_mero (hf z hz) (hn z hz)).mul
        (((ha z).continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := {z}ᶜ)))
      apply h.congr
      intro t
      change (t-z)*(deriv f t/f t)*a t = (t-z)*(a t*(deriv f t/f t))
      ring
    rw [Set.indicator_of_mem hz]
    by_cases hp : meromorphicOrderAt g z < 0
    · exact (Set.indicator_of_mem (Set.mem_inter hz hp) _).trans hres
    · rw [Set.indicator_of_notMem (fun h => hp h.2)]
      exact (residue_eq_zero_of_not_pole_of_meromorphicAt (hg z hz) (le_of_not_gt hp)).symm.trans hres
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (fun h => hz h.1)]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
private theorem leaf_knapowski_left_nonzero_824 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hlo : -1/2 ≤ z.re) (hhi : z.re ≤ -1/4) : χ.LFunction z ≠ 0 := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have hprim : ψ.LFunction z ≠ 0 := by
    intro hz
    have e := LeanLab.Linnik.ExplicitFormula.zero_left_strip χ.primitiveCharacter_isPrimitive hz hlo (by linarith)
    simp [e] at hhi
    norm_num at hhi
  have hz1 : z ≠ 1 := by intro h; norm_num [h] at hhi
  have he := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level ψ (s := z) (.inr hz1)
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at he
  exact he.trans_ne (mul_ne_zero hprim (leaf_knapowski_left_euler_product_824 (q := q) ψ hhi).1)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Complex Set DirichletCharacter
private theorem leaf_knapowski_zero_order_824 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) {β₁ : ℝ}
    (hχ : χ ≠ 1) (hβ : β₁ < 1) {ρ : ℂ} (hne : ρ ≠ (β₁ : ℂ))
    (hz : χ.LFunction ρ * (χ * χ₁).LFunction (ρ + ((1 - β₁ : ℝ) : ℂ)) = 0) : 1 ≤ analyticOrderNatAt
      (fun s => χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ))) ρ := by
  let f := fun s : ℂ => χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ))
  let U := ({(β₁ : ℂ)} : Set ℂ)ᶜ
  have hdiff : DifferentiableOn ℂ f U := by
    intro s hs
    have hshift : s + ((1 - β₁ : ℝ) : ℂ) ≠ 1 := by
      push_cast
      intro h
      apply hs
      change s = _
      linear_combination h
    exact ((χ.differentiableAt_LFunction s (.inr hχ)).mul
      (((χ * χ₁).differentiableAt_LFunction _ (.inl hshift)).comp s
        (differentiableAt_id.add_const _))).differentiableWithinAt
  have ha := hdiff.analyticOnNhd isOpen_compl_singleton
  have ht : (2 : ℂ) ∈ U := by
    intro h
    have := congrArg Complex.re (show (2 : ℂ) = β₁ from h)
    norm_num at this
    linarith
  have hft : f 2 ≠ 0 := by
    apply mul_ne_zero
    · exact χ.LFunction_ne_zero_of_one_le_re (.inl hχ) (by norm_num)
    · have H : 1 < ((2 : ℂ) + ((1 - β₁ : ℝ) : ℂ)).re := by simp; linarith
      exact (χ * χ₁).LFunction_ne_zero_of_one_le_re (.inr (by intro he; rw [he, Complex.one_re] at H; exact lt_irrefl _ H)) H.le
  have ho := ha.analyticOrderAt_ne_top_of_isPreconnected
    (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected ht hne
    (by rw [(ha 2 ht).analyticOrderAt_eq_zero.mpr hft]; exact ENat.zero_ne_top)
  have hz' := (ha ρ hne).analyticOrderAt_ne_zero.mpr hz
  change 0 < (analyticOrderAt f ρ).toNat
  exact Nat.pos_of_ne_zero (by simpa [ENat.toNat_eq_zero, ho] using hz')


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
private theorem leaf_knapowski_strip_order_824 :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
    ∀ {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    {β : ℝ} (hχ : χ ≠ 1) (hβ : 3/4 ≤ β) (hβ' : β < 1)
    (he : meromorphicOrderAt (fKnap1129 χ₁ χ (1-β)) (β:ℂ) = 0)
    (z : ℂ) (hz : -1/2 ≤ z.re), meromorphicOrderAt (fKnap1129 χ₁ χ (1-β)) z =
      (((zerosKnap1129 χ₁ χ β).indicator (fun w => (analyticOrderNatAt (fKnap1129 χ₁ χ (1-β)) w : ℤ)) z : ℤ) : WithTop ℤ) := by
  intro fKnap1129 zerosKnap1129 q _inst1 χ₁ χ β hχ hβ hβ' he z hz
  classical
  let f := fKnap1129 χ₁ χ (1-β)
  by_cases e : z = (β : ℂ)
  · subst z; simpa [zerosKnap1129] using he
  let d : ℂ := ((1-β:ℝ):ℂ)
  have hd : z+d ≠ 1 := by intro h; apply e; dsimp [d] at h; push_cast at h; linear_combination h
  have a : AnalyticAt ℂ f z := ((DirichletCharacter.differentiable_LFunction hχ).analyticAt z).mul
    ((LeanLab.Linnik.ExplicitFormula.analyticAt_LFunction (χ*χ₁) (.inl hd)).comp_of_eq (analyticAt_id.add analyticAt_const) rfl)
  by_cases h0 : f z = 0
  · have hh : -1/2 < z.re := by
      apply lt_of_le_of_ne hz
      intro hx
      have hz1 := leaf_knapowski_left_nonzero_824 χ hz (by linarith)
      have hre : (z+d).re = z.re+(1-β) := by simp [d]
      exact (mul_ne_zero hz1 (leaf_knapowski_left_nonzero_824 (χ*χ₁) (by linarith) (by linarith))) h0
    have hm : z ∈ zerosKnap1129 χ₁ χ β := ⟨e,hh,h0⟩
    have hn := leaf_knapowski_zero_order_824 χ₁ χ hχ hβ' e h0
    change 1 ≤ (analyticOrderAt f z).toNat at hn
    have ht : analyticOrderAt f z ≠ ⊤ := by intro h; simp [h] at hn
    rw [Set.indicator_of_mem hm]
    change meromorphicOrderAt f z = _
    rw [a.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt ht]
    simp [f]
  · have hm : z ∉ zerosKnap1129 χ₁ χ β := fun h => h0 h.2.2
    rw [Set.indicator_of_notMem hm]
    change meromorphicOrderAt f z = _
    simp [a.meromorphicOrderAt_eq,a.analyticOrderAt_eq_zero.mpr h0]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
private theorem leaf_knapowski_finite_shift_824 :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    let weightedLog824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) (z : ℂ) : ℂ := (aKnap1129 α ρ z ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) z);
    let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
    ∀ {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    {β α : ℝ} (hχ : χ ≠ 1) (hb : 3/4 ≤ β) (hb' : β < 1) (hα : 0 < α)
    {ρ : ℂ} (hρ : 1/2 ≤ ρ.re) (hρ' : ρ.re < 1) (r : ℕ)
    (he : meromorphicOrderAt (fKnap1129 χ₁ χ (1-β)) (β:ℂ) = 0) {l u : ℝ} (hlu : l ≤ u)
    (hsides : ∀ σ : ℝ, -1/2 ≤ σ → σ ≤ 3 → ∀ t ∈ ({l,u} : Set ℝ),
        fKnap1129 χ₁ χ (1-β) (σ+t*Complex.I) ≠ 0), let V := Complex.Rectangle ⟨-1/2,l⟩ ⟨ρ.re+2,u⟩
    let Z := zerosKnap1129 χ₁ χ β
    let W := Z.indicator (fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1-β)) z : ℂ)*aKnap1129 α ρ z ^ r)
    RectangleIntegral' (weightedLog824 χ₁ χ β α ρ r) ⟨-1/2,l⟩ ⟨ρ.re+2,u⟩ = ∑' z : ℂ,V.indicator W z := by
  intro fKnap1129 kerKnap1129 aKnap1129 weightedLog824 zerosKnap1129 q _inst1 χ₁ χ β α hχ hb hb' hα ρ hρ hρ' r he l u hlu hsides
  classical
  intro V Z W
  let f := fKnap1129 χ₁ χ (1-β)
  let n := Z.indicator (fun z => (analyticOrderNatAt f z : ℤ))
  have hx : -1/2 ≤ ρ.re+2 := by linarith
  have hV {z : ℂ} (hz : z ∈ V) : -1/2 ≤ z.re ∧ z.re ≤ ρ.re+2 := by
    have h := hz.1
    change z.re ∈ Set.uIcc (-1/2) (ρ.re+2) at h
    rwa [Set.uIcc_of_le hx] at h
  have hbord (z : ℂ) (hz : z ∈ RectangleBorder ⟨-1/2,l⟩ ⟨ρ.re+2,u⟩) : n z = 0 := by
    apply Set.indicator_of_notMem
    intro hzero
    have hZ : z ∈ zerosKnap1129 χ₁ χ β := hzero
    have hz' := hV (rectangleBorder_subset_rectangle _ _ hz)
    have hs (e : z.im ∈ ({l,u} : Set ℝ)) : False := by
      have hh := hsides z.re hz'.1 (by linarith [hz'.2]) z.im e
      exact hh (by rw [Complex.re_add_im]; exact hZ.2.2)
    rcases hz with ((h|h)|h)|h
    · exact hs (by left; exact h.2)
    · have h' : z.re = -1/2 := h.1
      linarith [hZ.2.1]
    · exact hs (by right; exact h.2)
    · have h' : z.re = ρ.re+2 := h.1
      linarith [leaf_knapowski_zero_re_824 χ₁ χ hb' hχ hZ]
  have hh := leaf_knapowski_rectangle_824 (f := f) (a := fun z => aKnap1129 α ρ z ^ r)
    (u := ⟨-1/2,l⟩) (v := ⟨ρ.re+2,u⟩) n hx hlu
    (fun z _ => (leaf_knapowski_weighted_mero_824 χ₁ χ β hα hρ' r).1 z)
    ((leaf_knapowski_coefficient_entire_824 hα hρ').pow r)
    (fun z hz => leaf_knapowski_strip_order_824 χ₁ χ hχ hb hb' he z (hV hz).1) hbord
  refine hh.trans (tsum_congr (fun z => ?_))
  change V.indicator (fun z => (n z : ℂ)*aKnap1129 α ρ z ^ r) z = V.indicator W z
  by_cases hv : z ∈ V
  · simp only [Set.indicator_of_mem hv]
    by_cases hz : z ∈ Z <;> simp [n,W,hz,f,Set.indicator_apply]
  · exact (Set.indicator_of_notMem hv _).trans (Set.indicator_of_notMem hv _).symm


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
private theorem leaf_knapowski_horizontal_kernel_824 {α : ℝ} (hα : 0 < α) {ρ : ℂ}
    (hρ : 1/2 ≤ ρ.re) (hρ' : ρ.re < 1) :
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    ∃ D : ℝ, 0 < D ∧ ∀ z : ℂ, -1/2 ≤ z.re → z.re ≤ 3 →
      2*(1+|ρ.im|) ≤ |z.im| → ‖aKnap1129 α ρ z‖ ≤ D/(1+|z.im|) := by
  intro kerKnap1129 aKnap1129
  let B := α/(1-ρ.re)
  have hB : 0 < B := div_pos hα (sub_pos.mpr hρ')
  refine ⟨4*Real.exp (9*B)/B,by positivity,?_⟩
  intro z hlo hhi ht
  let w := z-ρ
  have hw : |w.re| ≤ 3 := by dsimp [w]; rw [abs_le]; constructor <;> linarith
  have hn : 1+|z.im| ≤ 4*‖w‖ := by
    have h := Complex.abs_im_le_norm w
    change |z.im-ρ.im| ≤ ‖w‖ at h
    linarith [(abs_le.mp (abs_abs_sub_abs_le z.im ρ.im)).2,abs_nonneg ρ.im]
  have hnorm : 0 < ‖w‖ := by linarith [abs_nonneg z.im]
  have he : z ≠ ρ := sub_ne_zero.mp (norm_pos_iff.mp hnorm)
  unfold aKnap1129; rw [if_neg he]
  have hA : 2*α/(1-ρ.re)=2*B := by dsimp [B]; ring
  rw [hA]
  refine (leaf_knapowski_kernel_envelope_824 B hB w).trans ?_
  have h1 : 2*B*w.re + |B*w.re| ≤ 9*B := by
    rw [abs_mul,abs_of_pos hB]
    nlinarith [mul_le_mul_of_nonneg_left hw hB.le,
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hw) hB.le]
  have H := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr h1) (mul_nonneg hB.le hnorm.le)
  refine H.trans ?_
  rw [div_le_div_iff₀ (mul_pos hB hnorm) (by positivity),
    show 4*Real.exp (9*B)/B*(B*‖w‖) = Real.exp (9*B)*(4*‖w‖) by field_simp <;> ring]
  exact mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
private theorem leaf_knapowski_horizontal_decay_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β : ℝ) {α : ℝ} (hα : 0 < α) {ρ : ℂ} (hρ : 1/2 ≤ ρ.re) (hρ' : ρ.re < 1)
    {r : ℕ} (hr : 3 ≤ r) {C : ℝ} (hC : 0 < C) :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    let weightedLog824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) (z : ℂ) : ℂ := (aKnap1129 α ρ z ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) z);
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t τ : ℝ, 3+2*|ρ.im| ≤ |t| → |τ-t| ≤ 1/2 →
      (∀ σ : ℝ, -1/2 ≤ σ → σ ≤ 3 →
        ‖logDeriv (fKnap1129 χ₁ χ (1-β)) (σ+τ*Complex.I)‖ ≤ C*(1+|t|)^2) →
      ‖HIntegral (weightedLog824 χ₁ χ β α ρ r) (-1/2) (ρ.re+2) τ‖ ≤ A/(1+|t|) := by
  intro fKnap1129 kerKnap1129 aKnap1129 weightedLog824
  obtain ⟨D,hD,hk⟩ := leaf_knapowski_horizontal_kernel_824 hα hρ hρ'
  let R := ρ.re+2
  have hlr : -1/2 ≤ R := by dsimp [R]; linarith
  refine ⟨(2*D)^r*C*|R-(-1/2)|,by positivity,?_⟩
  intro t τ ht hτ hlog
  let X := 1+|t|
  have hX : 1 ≤ X := by dsimp [X]; linarith [abs_nonneg t]
  have hXp : 0 < X := by linarith
  have hh := (abs_le.mp (abs_abs_sub_abs_le τ t)).1
  have hb : 2*(1+|ρ.im|) ≤ |τ| := by linarith
  have hXτ : X ≤ 2*(1+|τ|) := by dsimp [X]; linarith [abs_nonneg τ]
  have hp : X^3 ≤ X^r := pow_le_pow_right₀ hX hr
  have bound (σ : ℝ) (hσ : σ ∈ Set.uIoc (-1/2) R) :
      ‖weightedLog824 χ₁ χ β α ρ r (σ+τ*Complex.I)‖ ≤ (2*D)^r*C/X := by
    rw [Set.uIoc_of_le hlr] at hσ
    have hhi : σ ≤ 3 := by dsimp [R] at hσ; linarith [hσ.2]
    have h := hk (σ+τ*Complex.I) (by simpa using hσ.1.le) (by simpa using hhi) (by simpa using hb)
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add] at h
    have hker : ‖aKnap1129 α ρ (σ+τ*Complex.I)‖ ≤ (2*D)/X := h.trans (by
      rw [div_le_div_iff₀ (by positivity) hXp]
      nlinarith [mul_le_mul_of_nonneg_left hXτ hD.le])
    unfold weightedLog824; rw [norm_mul, norm_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hker r) (hlog σ hσ.1.le hhi)
      (norm_nonneg _) (by positivity)).trans ?_
    change (2*D / X)^r*(C*X^2) ≤ _
    rw [div_pow]
    calc
      _ ≤ ((2*D)^r/X^3)*(C*X^2) := by gcongr
      _ = _ := by field_simp <;> ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const bound
  exact h.trans_eq (by dsimp [X]; ring)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.BHP1997.FiniteOrderPortS64
open Complex HurwitzZeta
private theorem mellin_strip_bounded {f : ℝ → ℂ} {a b : ℝ}
    (ha : MellinConvergent f a) (hb : MellinConvergent f b) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖mellin f s‖ ≤ M := by
  let g : ℝ → ℝ := fun t => ‖(t : ℂ) ^ ((a : ℂ) - 1) • f t‖ + ‖(t : ℂ) ^ ((b : ℂ) - 1) • f t‖
  have hg : MeasureTheory.IntegrableOn g (Set.Ioi 0) := ha.norm.add hb.norm
  refine ⟨∫ t in Set.Ioi (0 : ℝ), g t, MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    (fun t _ => by positivity), ?_⟩
  intro s hsa hsb
  refine MeasureTheory.norm_integral_le_of_norm_le hg ?_
  refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi ?_
  intro t (ht : 0 < t)
  simp only [g, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, ofReal_re]
  have hf := norm_nonneg (f t)
  have hpa := Real.rpow_nonneg ht.le (a - 1)
  have hpb := Real.rpow_nonneg ht.le (b - 1)
  rcases le_or_gt t 1 with h1 | h1
  · have : t ^ (s.re - 1) ≤ t ^ (a - 1) :=
      Real.rpow_le_rpow_of_exponent_ge ht h1 (by linarith)
    nlinarith
  · have : t ^ (s.re - 1) ≤ t ^ (b - 1) :=
      Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
    nlinarith


end LeanLab.BHP1997.FiniteOrderPortS64

namespace LeanLab.BHP1997.FiniteOrderPortS64
open Complex HurwitzZeta
private theorem WeakFEPair_Λ₀_strip_bounded (P : WeakFEPair ℂ) (a b : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖P.Λ₀ s‖ ≤ M := by
  exact (
mellin_strip_bounded (P.isStrongFEPair_toStrongFEPair.hasMellin (a : ℂ)).1
    (P.isStrongFEPair_toStrongFEPair.hasMellin (b : ℂ)).1


  )

end LeanLab.BHP1997.FiniteOrderPortS64

namespace LeanLab.BHP1997.FiniteOrderPortS64
open Complex HurwitzZeta
private theorem completedLFunction₀_strip_bounded {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ)
    (a b : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖ZMod.completedLFunction₀ Φ s‖ ≤ M := by
  have hE (j : ZMod N) := WeakFEPair_Λ₀_strip_bounded
    (hurwitzEvenFEPair (ZMod.toAddCircle j)) (a / 2) (b / 2)
  have hO (j : ZMod N) := WeakFEPair_Λ₀_strip_bounded
    (hurwitzOddFEPair (ZMod.toAddCircle j)) ((a + 1) / 2) ((b + 1) / 2)
  choose ME hME0 hME using hE
  choose MO hMO0 hMO using hO
  set P : ℝ := (N : ℝ) ^ |a| with hPdef
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hP0 : 0 ≤ P := Real.rpow_nonneg (by linarith) _
  refine ⟨P * ∑ j, ‖Φ j‖ * ME j + P * ∑ j, ‖Φ j‖ * MO j,
    add_nonneg (mul_nonneg hP0 (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hME0 j)))
      (mul_nonneg hP0 (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hMO0 j))), ?_⟩
  intro s hsa hsb
  have hNs : ‖(N : ℂ) ^ (-s)‖ ≤ P := by
    rw [norm_natCast_cpow_of_pos (NeZero.pos N), neg_re]
    apply Real.rpow_le_rpow_of_exponent_le hN
    linarith [neg_abs_le a]
  rw [ZMod.completedLFunction₀]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    refine mul_le_mul hNs ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      (norm_nonneg _) hP0
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [completedHurwitzZetaEven₀, norm_div]
    have := hME j (s / 2) (by simp; linarith) (by simp; linarith)
    simp only [Complex.norm_ofNat]
    linarith [norm_nonneg ((hurwitzEvenFEPair (ZMod.toAddCircle j)).Λ₀ (s / 2))]
  · rw [norm_mul]
    refine mul_le_mul hNs ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      (norm_nonneg _) hP0
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [completedHurwitzZetaOdd, norm_div]
    have hΛ : (hurwitzOddFEPair (ZMod.toAddCircle j)).Λ ((s + 1) / 2) =
        (hurwitzOddFEPair (ZMod.toAddCircle j)).Λ₀ ((s + 1) / 2) := by
      simp [WeakFEPair.Λ]
    have := hMO j ((s + 1) / 2) (by simp; linarith) (by simp; linarith)
    rw [hΛ]
    simp only [Complex.norm_ofNat]
    linarith [norm_nonneg ((hurwitzOddFEPair (ZMod.toAddCircle j)).Λ₀ ((s + 1) / 2))]


end LeanLab.BHP1997.FiniteOrderPortS64

namespace LeanLab.BHP1997.Decomp560a
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology
private theorem norm_Gamma_le_real {s : ℂ} (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change ‖(Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1)‖ = _
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp


end LeanLab.BHP1997.Decomp560a

namespace LeanLab.BHP1997.Decomp560a
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology
private theorem Gamma_bounded_on_positive_strip {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖Complex.Gamma z‖ ≤ C := by
  have hc : ContinuousOn Real.Gamma (Icc a b) := by
    apply ContinuousOn.mono Real.differentiableOn_Gamma_Ioi.continuousOn
    intro x hx
    exact ha.trans_le hx.1
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc
  refine ⟨Real.Gamma x, Real.Gamma_pos_of_pos (ha.trans_le hx.1), ?_⟩
  intro z hza hzb
  exact (norm_Gamma_le_real (ha.trans_le hza)).trans (hmax ⟨hza, hzb⟩)


end LeanLab.BHP1997.Decomp560a

namespace LeanLab.BHP1997.Decomp560a
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology
private theorem Gamma_norm_le_nat_shift {z : ℂ} (ht : 1 ≤ |z.im|) (n : ℕ) : ‖Complex.Gamma z‖ ≤ ‖Complex.Gamma (z + n)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 1 ≤ ‖z + n‖ := by
      have hh := Complex.abs_im_le_norm (z + n)
      simp only [add_im, natCast_im, add_zero] at hh
      exact ht.trans hh
    have hne : z + n ≠ 0 := by
      intro he
      rw [he, norm_zero] at hn
      norm_num at hn
    calc
      _ ≤ ‖Complex.Gamma (z + n)‖ := ih
      _ ≤ ‖z + n‖ * ‖Complex.Gamma (z + n)‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hn
      _ = ‖Complex.Gamma (z + (n + 1 : ℕ))‖ := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Complex.Gamma_add_one _ hne, norm_mul]


end LeanLab.BHP1997.Decomp560a

namespace LeanLab.BHP1997.Decomp560a
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology
private theorem norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one]
  have h1 : ‖Complex.exp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simpa using le_abs_self z.im
  have h2 : ‖Complex.exp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simpa using neg_le_abs z.im
  have hh := (norm_sub_le (Complex.exp (-z * I)) (Complex.exp (z * I))).trans
    (add_le_add h1 h2)
  norm_num
  simp only [neg_mul] at hh
  linarith


end LeanLab.BHP1997.Decomp560a

namespace LeanLab.BHP1997.Decomp560a
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology
private theorem reciprocal_Gamma_reflection {z : ℂ} (ht : 1 ≤ |z.im|) : (Complex.Gamma z)⁻¹ = Complex.Gamma (1 - z) * Complex.sin (Real.pi * z) / Real.pi := by
  have him : z.im ≠ 0 := by intro he; norm_num [he] at ht
  have hΓ : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero (by
    intro n he
    apply him
    have hh := congrArg Complex.im he
    simpa using hh)
  have hsin : Complex.sin (Real.pi * z) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k he
    have hh := congrArg Complex.im he
    simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, intCast_im, intCast_re,
      mul_zero] at hh
    exact him ((mul_eq_zero.mp hh).resolve_left Real.pi_ne_zero)
  have hp : Complex.Gamma z * (Complex.Gamma (1 - z) * Complex.sin (Real.pi * z)) = Real.pi := by
    rw [← mul_assoc, Complex.Gamma_mul_Gamma_one_sub, div_mul_cancel₀ _ hsin]
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)).mpr
  calc
    _ = (Complex.Gamma z)⁻¹ *
        (Complex.Gamma z * (Complex.Gamma (1 - z) * Complex.sin (Real.pi * z))) := by rw [hp]
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hΓ, one_mul]


end LeanLab.BHP1997.Decomp560a

namespace LeanLab.BHP1997.Decomp560a
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology
private theorem reciprocal_Gamma_high_strip {a b : ℝ} (hab : a ≤ b) : ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → 1 ≤ |z.im| →
      ‖(Complex.Gamma z)⁻¹‖ ≤ A * Real.exp (Real.pi * |z.im|) := by
  obtain ⟨n, hn⟩ := exists_nat_gt b
  obtain ⟨C, hC, hupper⟩ := Gamma_bounded_on_positive_strip
    (a := 1 - b + n) (b := 1 - a + n) (by linarith) (by linarith)
  refine ⟨C / Real.pi, by positivity, ?_⟩
  intro z hza hzb ht
  have href : ‖Complex.Gamma (1 - z)‖ ≤ C := by
    refine (Gamma_norm_le_nat_shift (z := 1 - z) (by simpa using ht) n).trans ?_
    apply hupper <;> simp <;> linarith
  have hsin : ‖Complex.sin (Real.pi * z)‖ ≤ Real.exp (Real.pi * |z.im|) := by
    simpa [abs_mul, Real.pi_pos.le] using norm_sin_le_exp_abs_im (Real.pi * z)
  rw [reciprocal_Gamma_reflection ht, norm_div, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc
    _ ≤ (C * Real.exp (Real.pi * |z.im|)) / Real.pi := by
      gcongr
    _ = _ := by ring


end LeanLab.BHP1997.Decomp560a

namespace LeanLab.BHP1997.FiniteOrderPortS64
open Complex HurwitzZeta
private theorem reciprocal_Gamma_strip_any {a b : ℝ} (hab : a ≤ b) : ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖(Complex.Gamma z)⁻¹‖ ≤ C * Real.exp (B * |z.im|) := by
  obtain ⟨A, hA, hlarge⟩ := Decomp560a.reciprocal_Gamma_high_strip hab
  let S : Set ℂ := Set.Icc a b ×ℂ Set.Icc (-1 : ℝ) 1
  have hS : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hc : ContinuousOn (fun z : ℂ => (Complex.Gamma z)⁻¹) S :=
    Complex.differentiable_one_div_Gamma.continuous.continuousOn
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hc
  let C : ℝ := A + max M 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, Real.pi, hC, Real.pi_pos, ?_⟩
  intro z hza hzb
  have hAC : A ≤ C := by dsimp [C]; linarith [le_max_right M 0]
  by_cases ht : 1 ≤ |z.im|
  · exact (hlarge z hza hzb ht).trans
      (mul_le_mul_of_nonneg_right hAC (Real.exp_pos _).le)
  · have hz : z ∈ S := by
      change z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc (-1 : ℝ) 1
      exact ⟨⟨hza, hzb⟩, (abs_le.mp (le_of_lt (lt_of_not_ge ht)))⟩
    have he : 1 ≤ Real.exp (Real.pi * |z.im|) := Real.one_le_exp (by positivity)
    calc
      _ ≤ M := hM z hz
      _ ≤ C := by dsimp [C]; linarith [le_max_left M 0]
      _ ≤ C * Real.exp (Real.pi * |z.im|) := le_mul_of_one_le_right hC.le he


end LeanLab.BHP1997.FiniteOrderPortS64

namespace LeanLab.BHP1997.FiniteOrderPortS64
open Complex HurwitzZeta
private theorem inv_Gammaℝ_strip_growth (a b : ℝ) : ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖(Gammaℝ s)⁻¹‖ ≤ C * Real.exp (B * |s.im|) := by
  obtain ⟨C, B, hC, hB, hG⟩ :=
    reciprocal_Gamma_strip_any (a := a / 2) (b := max a b / 2)
      (by have := le_max_left a b; linarith)
  refine ⟨Real.pi ^ |b| * C, B / 2, by positivity, by positivity, ?_⟩
  intro s hsa hsb
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  rw [Gammaℝ_def, mul_inv, norm_mul, norm_inv,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have h1 : (Real.pi ^ (-s / 2).re)⁻¹ ≤ Real.pi ^ |b| := by
    rw [← Real.rpow_neg Real.pi_pos.le]
    apply Real.rpow_le_rpow_of_exponent_le hpi
    have : (-s / 2).re = -(s.re / 2) := by simp; ring
    rw [this, neg_neg]
    have := le_abs_self b
    rcases le_or_gt 0 s.re with h | h
    · linarith
    · linarith [abs_nonneg b]
  have h2 := hG (s / 2) (by simp; linarith)
    (by simp; have := le_max_right a b; linarith)
  have him : |(s / 2).im| = |s.im| / 2 := by
    simp [abs_div]
  rw [him] at h2
  calc _ ≤ Real.pi ^ |b| * (C * Real.exp (B * (|s.im| / 2))) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by ring_nf


end LeanLab.BHP1997.FiniteOrderPortS64

namespace LeanLab.BHP1997.FiniteOrderPortS64
open Complex HurwitzZeta
private theorem LFunction_bound_high {δ : ℝ} (_hδ : 0 < δ) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : ∃ E G B : ℝ, 0 ≤ E ∧ 0 < G ∧ 0 < B ∧ ∀ s : ℂ, -δ ≤ s.re → s.re ≤ 1 + δ →
      1 ≤ |s.im| → ‖χ.LFunction s‖ ≤ E * (G * Real.exp (B * |s.im|)) := by
  obtain ⟨M, hM0, hM⟩ := completedLFunction₀_strip_bounded (χ : ZMod q → ℂ) (-δ) (1 + δ)
  obtain ⟨G, B, hG, hB, hgam⟩ := inv_Gammaℝ_strip_growth (-δ) (2 + δ)
  set P : ℝ := (q : ℝ) ^ δ with hPdef
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hP0 : 0 ≤ P := Real.rpow_nonneg (by linarith) _
  refine ⟨M + P * ‖(χ : ZMod q → ℂ) 0‖ + P * ‖∑ j, (χ : ZMod q → ℂ) j‖, G, B,
    by positivity, hG, hB, ?_⟩
  intro s hsl hsu ht
  have hsim : 1 ≤ ‖s‖ := ht.trans (abs_im_le_norm s)
  have h1s : 1 ≤ ‖1 - s‖ := by
    have := abs_im_le_norm (1 - s)
    simp only [sub_im, one_im, zero_sub, abs_neg] at this
    linarith
  have hs0 : s ≠ 0 := by
    intro h; rw [h, norm_zero] at hsim; linarith
  have hs1 : (1 : ℂ) - s ≠ 0 := by
    intro h; rw [h, norm_zero] at h1s; linarith
  have hNs : ‖(q : ℂ) ^ (-s)‖ ≤ P := by
    rw [norm_natCast_cpow_of_pos (NeZero.pos q), neg_re]
    exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)
  have hcomp : ‖χ.completedLFunction s‖ ≤
      M + P * ‖(χ : ZMod q → ℂ) 0‖ + P * ‖∑ j, (χ : ZMod q → ℂ) j‖ := by
    rw [DirichletCharacter.completedLFunction, ZMod.completedLFunction_eq]
    have e1 : ‖(q : ℂ) ^ (-s) * (χ : ZMod q → ℂ) 0 / s‖ ≤ P * ‖(χ : ZMod q → ℂ) 0‖ := by
      rw [norm_div, norm_mul]
      calc _ ≤ ‖(q : ℂ) ^ (-s)‖ * ‖(χ : ZMod q → ℂ) 0‖ :=
            div_le_self (by positivity) hsim
        _ ≤ _ := mul_le_mul_of_nonneg_right hNs (norm_nonneg _)
    have e2 : ‖(q : ℂ) ^ (-s) * (∑ j, (χ : ZMod q → ℂ) j) / (1 - s)‖ ≤
        P * ‖∑ j, (χ : ZMod q → ℂ) j‖ := by
      rw [norm_div, norm_mul]
      calc _ ≤ ‖(q : ℂ) ^ (-s)‖ * ‖∑ j, (χ : ZMod q → ℂ) j‖ :=
            div_le_self (by positivity) h1s
        _ ≤ _ := mul_le_mul_of_nonneg_right hNs (norm_nonneg _)
    calc _ ≤ ‖ZMod.completedLFunction₀ (χ : ZMod q → ℂ) s‖
          + ‖(q : ℂ) ^ (-s) * (χ : ZMod q → ℂ) 0 / s‖
          + ‖(q : ℂ) ^ (-s) * (∑ j, (χ : ZMod q → ℂ) j) / (1 - s)‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add (hM s hsl hsu) e1) e2
  have hgf : ‖(χ.gammaFactor s)⁻¹‖ ≤ G * Real.exp (B * |s.im|) := by
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def]
      exact hgam s (by linarith) (by linarith)
    · rw [ho.gammaFactor_def]
      have := hgam (s + 1) (by simp; linarith) (by simp; linarith)
      simpa using this
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0),
    div_eq_mul_inv, norm_mul]
  exact mul_le_mul hcomp hgf (norm_nonneg _) (by positivity)


end LeanLab.BHP1997.FiniteOrderPortS64

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
private theorem leaf_knapowski_disc_growth_824 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    let regularChar824 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ := (if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else χ.LFunction);
    Differentiable ℂ (regularChar824 χ) ∧ ∃ a C : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < C ∧
      ∀ t : ℝ, 10 ≤ |t| →
        let c := (3:ℂ)/2 + Complex.I*t
        a ≤ ‖regularChar824 χ c‖ ∧
          ∀ z : ℂ, ‖z-c‖ ≤ 5 → ‖regularChar824 χ z‖ ≤ Real.exp (C*(1+|t|)) := by
  intro regularChar824
  classical
  constructor
  · by_cases h : χ = 1
    · simpa [regularChar824,h] using DirichletCharacter.differentiable_LFunctionTrivChar₁ q
    · simpa [regularChar824,h] using DirichletCharacter.differentiable_LFunction h
  obtain ⟨E,G,B,hE,hG,hB,hh⟩ := LeanLab.BHP1997.FiniteOrderPortS64.LFunction_bound_high (δ := 6) (by norm_num) χ
  let A := max 1 (E*G)
  have hA : 1 ≤ A := le_max_left _ _
  open LeanLab.PNTPort.DirichletZF in
  refine ⟨min 1 (1/Z), Real.log A+6*B+12, lt_min one_pos (by have := Z_pos; positivity),
    min_le_left _ _, by have := Real.log_nonneg hA; linarith, ?_⟩
  intro t ht c
  have hr : c.re = 3/2 := by simp [c]
  have hi : c.im = t := by simp [c]
  have hl := LeanLab.PNTPort.DirichletZF.norm_LFunction_ge χ t
  change _ ≤ ‖χ.LFunction c‖ at hl
  have hc : c ≠ 1 := by intro h; norm_num [h] at hr
  constructor
  · apply (min_le_right _ _).trans
    by_cases h : χ = 1
    · subst χ
      unfold regularChar824; rw [ if_pos rfl,  DirichletCharacter.LFunctionTrivChar₁,  Function.update_of_ne hc, norm_mul]
      exact hl.trans (le_mul_of_one_le_left (norm_nonneg _) (by
        have := Complex.abs_im_le_norm (c-1); simp [hi] at this; linarith))
    · simpa [regularChar824,h] using hl
  · intro z hz
    have hre := Complex.abs_re_le_norm (z-c)
    have him := Complex.abs_im_le_norm (z-c)
    rw [Complex.sub_re,hr] at hre
    rw [Complex.sub_im,hi] at him
    have h1 := abs_le.mp (hre.trans hz)
    have hu : |z.im| ≤ |t|+5 := by linarith [abs_abs_sub_abs_le z.im t, abs_le.mp (abs_abs_sub_abs_le z.im t)]
    have hd : 1 ≤ |z.im| := by linarith [(abs_le.mp (abs_abs_sub_abs_le z.im t)).1]
    have hz1 : z ≠ 1 := by intro h; norm_num [h] at hd
    have hL := hh z (by linarith) (by linarith) hd
    have hp : ‖z-1‖ ≤ 12+|t| := by
      have h := Complex.norm_le_abs_re_add_abs_im (z-1)
      simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero] at h
      have hw : |z.re-1| ≤ 7 := abs_le.mpr ⟨by linarith,by linarith⟩
      linarith [abs_nonneg t]
    have hw : ‖regularChar824 χ z‖ ≤ (12+|t|)*‖χ.LFunction z‖ := by
      by_cases h : χ=1
      · subst χ
        simp only [regularChar824,if_true,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz1,norm_mul]
        exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      · simpa [regularChar824,h] using le_mul_of_one_le_left (norm_nonneg (χ.LFunction z)) (by linarith [abs_nonneg t] : 1 ≤ 12+|t|)
    refine hw.trans ?_
    calc
      _ ≤ (12+|t|) * (A * Real.exp (B*|z.im|)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hL.trans (by rw [← mul_assoc]; gcongr; exact le_max_right _ _)
      _ ≤ Real.exp (12+|t|) * (Real.exp (Real.log A)*Real.exp (B*|z.im|)) := by
        rw [Real.exp_log (by linarith : 0<A)]
        gcongr
        linarith [Real.add_one_le_exp (12+|t|)]
      _ ≤ _ := by
        rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
        have ha := Real.log_nonneg hA
        nlinarith [abs_nonneg t,mul_nonneg ha (abs_nonneg t),mul_le_mul_of_nonneg_left hu hB.le,
          mul_nonneg hB.le (abs_nonneg t)]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
private theorem leaf_knapowski_disc_log_824 {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c s : ℂ}
    {a M η : ℝ} (ha : 0 < a) (hc : a ≤ ‖f c‖) (haM : a < M)
    (hsup : ∀ z : ℂ, ‖z-c‖ ≤ 5 → ‖f z‖ ≤ M) (hs : ‖s-c‖ ≤ 3) (hη : 0 < η)
    (hd : ∀ z : ℂ, ‖z-c‖ ≤ 4 → f z = 0 → η ≤ |s.im-z.im|) : f s ≠ 0 ∧ ‖logDeriv f s‖ ≤
      (LeanLab.HardyLittlewood1923.U1503.KW + 3/(LeanLab.HardyLittlewood1923.U1503.lZ*η)) * Real.log (M/a) := by
  have hn : f s ≠ 0 := by intro hz; have := hd s (by linarith) hz; simp at this; linarith
  refine ⟨hn, ?_⟩
  let g := fun z : ℂ => f (3*z)
  have hg : Differentiable ℂ g := hf.comp (differentiable_id.const_mul 3)
  have he (z : ℂ) : 3*(z/3)=z := by ring
  have hnorm (z : ℂ) : ‖3*z-c‖ = 3*‖z-c/3‖ := by
    rw [show 3*z-c=3*(z-c/3) by ring,norm_mul,Complex.norm_ofNat]
  have h := LeanLab.HardyLittlewood1923.U1503.bc_wide (f := g) hg (c := c/3) ha (by simpa [g,he] using hc)
    (M := M) (fun z hz => hsup _ (by rw [hnorm]; linarith)) haM (s := s/3) (by
      have H := hnorm (s/3); rw [he] at H; linarith) (by simpa [g,he] using hn) (η := η/3) (by positivity) (by
      intro z hz hdist
      have hb := hd (3*z) (by rw [hnorm]; linarith) hz
      have h1 := Complex.abs_im_le_norm (s-3*z)
      have h2 : ‖s-3*z‖ = 3*‖s/3-z‖ := by rw [show s-3*z=3*(s/3-z) by ring,norm_mul,Complex.norm_ofNat]
      rw [Complex.sub_im,h2] at h1
      linarith)
  have hder : deriv g (s/3) = deriv f s * 3 := by
    have hh := ((hf s).hasDerivAt.comp_of_eq (s/3) ((hasDerivAt_id' (s/3)).const_mul 3) (he s).symm)
    simpa [g,Function.comp_def] using hh.deriv
  rw [hder,show g (s/3)=f s by simp [g,he],show deriv f s*3/f s=3*logDeriv f s by simp [logDeriv_apply]; ring,
    norm_mul,Complex.norm_ofNat] at h
  have heq : 1/(LeanLab.HardyLittlewood1923.U1503.lZ*(η/3))=3/(LeanLab.HardyLittlewood1923.U1503.lZ*η) := by ring
  rw [heq] at h
  linarith [norm_nonneg (logDeriv f s)]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
private theorem leaf_knapowski_disc_ordinates_824 {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {c : ℂ} {a M : ℝ} (ha : 0 < a) (hc : a ≤ ‖f c‖) (hM : 1 ≤ M)
    (hupper : ∀ z : ℂ, ‖z-c‖ ≤ 5 → ‖f z‖ ≤ M) : ∃ S : Finset ℝ, (S.card : ℝ) ≤ Real.log (M/a) / Real.log (5/4) ∧
      ∀ z : ℂ, ‖z-c‖ ≤ 4 → f z = 0 → z.im ∈ S := by
  classical
  have hc' : f c ≠ 0 := by intro h; simp [h] at hc; linarith
  obtain ⟨hfin,hcount⟩ := LeanLab.PNTPort.DirichletZF.U1482.jensen_count
    (c := c) (r := 4) (R := 5) (by norm_num) (by norm_num) hM
    (fun z _ => hf.analyticAt z) hc' (fun z hz => hupper z (by simpa [Metric.mem_sphere,dist_eq_norm] using hz.le))
  let Z := hfin.toFinset
  have hZ (z : ℂ) : z ∈ Z ↔ z ∈ Metric.closedBall c 4 ∧ f z = 0 := hfin.mem_toFinset
  have hne (z : ℂ) : analyticOrderAt f z ≠ ⊤ :=
    (show AnalyticOnNhd ℂ f Set.univ from fun x _ => hf.analyticAt x).analyticOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (x := c) (by trivial) (Set.mem_univ z) (by simp [(hf.analyticAt c).analyticOrderAt_eq_zero.mpr hc'])
  have hord (z : ℂ) (hz : z ∈ Z) : 1 ≤ analyticOrderNatAt f z := by
    have h0 : analyticOrderAt f z ≠ 0 := fun e => ((hf.analyticAt z).analyticOrderAt_eq_zero.mp e) ((hZ z).mp hz).2
    contrapose! h0
    rw [← Nat.cast_analyticOrderNatAt (hne z), show analyticOrderNatAt f z = 0 by omega, Nat.cast_zero]
  refine ⟨Z.image Complex.im, ?_, fun z hd h => Finset.mem_image.mpr ⟨z,
    (hZ z).mpr ⟨by simpa [Metric.mem_closedBall,dist_eq_norm] using hd,h⟩,rfl⟩⟩
  calc
    _ ≤ (Z.card : ℝ) := by exact_mod_cast Finset.card_image_le
    _ = ∑ z ∈ Z, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun z hz => (by exact_mod_cast hord z hz : (1:ℝ) ≤ analyticOrderNatAt f z))
    _ ≤ _ := hcount Z (fun z hz => ((hZ z).mp hz).1)
    _ ≤ _ := div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos (by linarith) (norm_pos_iff.mpr hc'))
        (div_le_div_of_nonneg_left (by linarith) ha hc)) (Real.log_nonneg (by norm_num))


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
private theorem leaf_knapowski_regular_log_824 :
    let regularChar824 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ := (if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else χ.LFunction);
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 ≤ |s.im|) (hne : regularChar824 χ s ≠ 0), χ.LFunction s ≠ 0 ∧ ‖logDeriv χ.LFunction s‖ ≤ ‖logDeriv (regularChar824 χ) s‖+1 := by
  intro regularChar824 q _inst1 χ s hs hne
  by_cases h : χ=1
  · subst χ
    have hn : s ≠ 1 := by intro e; norm_num [e] at hs
    have he : regularChar824 (1 : DirichletCharacter ℂ q) =ᶠ[𝓝 s]
        (fun z : ℂ => z-1)*(1 : DirichletCharacter ℂ q).LFunction := by
      filter_upwards [eventually_ne_nhds hn] with z hz
      simp [regularChar824,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz,DirichletCharacter.LFunctionTrivChar]
    have hf : (1 : DirichletCharacter ℂ q).LFunction s ≠ 0 := by
      intro e; apply hne; rw [he.eq_of_nhds,Pi.mul_apply,e,mul_zero]
    refine ⟨hf, ?_⟩
    have hd : HasDerivAt (fun z : ℂ => z-1) 1 s := (hasDerivAt_id' s).sub_const 1
    have hsum := (logDeriv_congr_nhds he).eq_of_nhds
    rw [logDeriv_mul (f := fun z : ℂ => z-1) (g := (1 : DirichletCharacter ℂ q).LFunction) s (sub_ne_zero.mpr hn) hf hd.differentiableAt
      ((1 : DirichletCharacter ℂ q).differentiableAt_LFunction _ (.inl hn))] at hsum
    have hnorm : ‖logDeriv (fun z : ℂ => z-1) s‖ ≤ 1 := by
      rw [logDeriv_apply,hd.deriv,norm_div,norm_one,div_le_one (norm_pos_iff.mpr (sub_ne_zero.mpr hn))]
      exact hs.trans (by simpa using Complex.abs_im_le_norm (s-1))
    rw [show logDeriv (1 : DirichletCharacter ℂ q).LFunction s =
      logDeriv (regularChar824 (1 : DirichletCharacter ℂ q)) s-logDeriv (fun z : ℂ => z-1) s by rw [hsum]; ring]
    exact (norm_sub_le _ _).trans (by linarith)
  · simpa [regularChar824,h] using And.intro (by simpa [regularChar824,h] using hne : χ.LFunction s ≠ 0)
      (by linarith : ‖logDeriv χ.LFunction s‖ ≤ ‖logDeriv χ.LFunction s‖+1)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
private theorem leaf_knapowski_character_disc_824 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    let regularChar824 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ := (if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else χ.LFunction);
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 10 ≤ |t| →
      ∃ S : Finset ℝ, (S.card:ℝ) ≤ C*(1+|t|) ∧ ∀ σ τ η : ℝ,
        -1/2 ≤ σ → σ ≤ 13/4 → |τ-t| ≤ 1/2 → 0 < η → (∀ h ∈ S, η ≤ |τ-h|) →
          χ.LFunction (σ+τ*Complex.I) ≠ 0 ∧
          ‖logDeriv χ.LFunction (σ+τ*Complex.I)‖ ≤ C*(1+1/η)*(1+|t|) := by
  intro regularChar824
  open LeanLab.HardyLittlewood1923.U1503 in
  obtain ⟨hf,a,A,ha,ha1,hA,hh⟩ := leaf_knapowski_disc_growth_824 χ
  let D := A+|Real.log a|
  have hD : 0 < D := by dsimp [D]; linarith [abs_nonneg (Real.log a)]
  let K := LeanLab.HardyLittlewood1923.U1503.KW
  let L := LeanLab.HardyLittlewood1923.U1503.lZ
  have hK : 0 < K := LeanLab.HardyLittlewood1923.U1503.KW_pos
  have hL : 0 < L := LeanLab.HardyLittlewood1923.U1503.lZ_pos
  have hl : 0 < Real.log (5/4) := Real.log_pos (by norm_num)
  let C := D/Real.log (5/4)+(K+3/L)*D+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro t ht
  let X := 1+|t|
  let M := Real.exp (A*X)
  let c := (3:ℂ)/2+Complex.I*t
  have hX : 1 ≤ X := by dsimp [X]; linarith [abs_nonneg t]
  have hM : 1 < M := by simpa [M] using (Real.exp_lt_exp.mpr (mul_pos hA (by linarith : 0<X)))
  obtain ⟨hc,hsup⟩ := hh t ht
  obtain ⟨S,hn,hS⟩ := leaf_knapowski_disc_ordinates_824 hf ha hc hM.le hsup
  have hlog : Real.log (M/a) ≤ D*X := by
    rw [Real.log_div (Real.exp_pos _).ne' ha.ne',Real.log_exp]
    dsimp [D]
    nlinarith [neg_le_abs (Real.log a),mul_le_mul_of_nonneg_left hX (abs_nonneg (Real.log a))]
  have hCX : D / Real.log (5/4) ≤ C := by
    have hP : 0 ≤ (K+3/L)*D := by positivity
    dsimp only [C]; linarith
  refine ⟨S,hn.trans ((div_le_div_of_nonneg_right hlog hl.le).trans ?_),?_⟩
  · change D*X/Real.log (5/4) ≤ C*X
    rw [show D*X/Real.log (5/4)=(D/Real.log (5/4))*X by ring]
    gcongr
  intro σ τ η hlo hhi hτ hη hsep
  let s : ℂ := σ+τ*Complex.I
  have hsr : (s-c).re=σ-3/2 := by simp [s,c]
  have hsi : (s-c).im=τ-t := by simp [s,c]
  have hd : ‖s-c‖ ≤ 3 := by
    have hh := Complex.norm_le_abs_re_add_abs_im (s-c)
    rw [hsr,hsi] at hh
    have : |σ-3/2| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith
  have hι : s.im=τ := by simp [s]
  obtain ⟨hs,hdlog⟩ := leaf_knapowski_disc_log_824 hf ha hc (ha1.trans_lt hM) hsup hd hη (by
    intro z hz hzero
    rw [hι]
    exact hsep z.im (hS z hz hzero))
  have hτ1 : 1 ≤ |s.im| := by rw [hι]; linarith [(abs_le.mp (abs_abs_sub_abs_le τ t)).1]
  obtain ⟨hne,hreg⟩ := leaf_knapowski_regular_log_824 χ hτ1 hs
  refine ⟨hne,hreg.trans ?_⟩
  change ‖logDeriv (regularChar824 χ) s‖+1 ≤ C*(1+1/η)*X
  have hbound : K+3/(L*η) ≤ (K+3/L)*(1+1/η) := by
    rw [show 3/(L*η)=(3/L)*(1/η) by ring]
    nlinarith [div_nonneg (by norm_num : (0:ℝ)≤3) hL.le,mul_nonneg hK.le (one_div_nonneg.mpr hη.le)]
  have hB := (mul_le_mul_of_nonneg_left hlog (show 0 ≤ K+3/(L*η) by positivity)).trans
    (mul_le_mul_of_nonneg_right hbound (mul_nonneg hD.le (by linarith)))
  have hle : (K+3/L)*D+1 ≤ C := by dsimp [C]; linarith [div_nonneg hD.le hl.le]
  have ht' : 1 ≤ (1+1/η)*X := one_le_mul_of_one_le_of_one_le (by linarith [one_div_pos.mpr hη]) hX
  have hC' := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ (1+1/η)*X)
  change ‖logDeriv (regularChar824 χ) s‖ ≤ (K+3/(L*η))*Real.log (M/a) at hdlog
  nlinarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
private theorem leaf_knapowski_joint_height_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    {β : ℝ} (hβ : 3/4 ≤ β) (hβ' : β < 1) :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 10 ≤ |t| → ∃ τ : ℝ, |τ-t| ≤ 1/2 ∧
      ∀ σ : ℝ, -1/2 ≤ σ → σ ≤ 3 →
        fKnap1129 χ₁ χ (1-β) (σ+τ*Complex.I) ≠ 0 ∧
        ‖logDeriv (fKnap1129 χ₁ χ (1-β)) (σ+τ*Complex.I)‖ ≤ C*(1+|t|)^2 := by
  intro fKnap1129
  classical
  obtain ⟨A,hA,ha⟩ := leaf_knapowski_character_disc_824 χ
  obtain ⟨B,hB,hb⟩ := leaf_knapowski_character_disc_824 (χ*χ₁)
  refine ⟨(A+B)*(3+2*(A+B)),by positivity,?_⟩
  intro t ht
  obtain ⟨S,hS,hs⟩ := ha t ht
  obtain ⟨U,hU,hu⟩ := hb t ht
  let G := S ∪ U
  obtain ⟨τ,hτ,hfar⟩ := LeanLab.PNTPort.ZetaZeros.exists_far G (t-1/2)
  let η : ℝ := 1/(2*((G.card:ℝ)+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have ht' : |τ-t| ≤ 1/2 := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  refine ⟨τ,ht',?_⟩
  intro σ hlo hhi
  let s : ℂ := σ+τ*Complex.I
  let d : ℂ := ((1-β:ℝ):ℂ)
  have he : (((σ+(1-β):ℝ):ℂ)+τ*Complex.I) = s+d := by dsimp [s,d]; push_cast; ring
  have h1 := hs σ τ η hlo (by linarith) ht' hη (fun b hh => hfar b (Finset.mem_union_left _ hh))
  have h2 := hu (σ+(1-β)) τ η (by linarith) (by linarith) ht' hη (fun b hh => hfar b (Finset.mem_union_right _ hh))
  rw [he] at h2
  have him : s.im ≠ 0 := by
    simp only [s,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add]
    intro h; simp [h] at ht'; linarith
  have hn : s ≠ 1 := by intro e; simp [e] at him
  have hn' : s+d ≠ 1 := by intro e; have h := congrArg Complex.im e; simp [d] at h; exact him h
  have hd := (χ*χ₁).differentiableAt_LFunction _ (.inl hn')
  have hd' : DifferentiableAt ℂ (fun z : ℂ => z+d) s := differentiableAt_id.add_const _
  refine ⟨mul_ne_zero h1.1 h2.1,?_⟩
  change ‖logDeriv (χ.LFunction * ((χ*χ₁).LFunction ∘ fun z : ℂ => z+d)) s‖ ≤ _
  rw [logDeriv_mul (f := χ.LFunction) (g := (χ*χ₁).LFunction ∘ fun z : ℂ => z+d) s h1.1 h2.1
    (χ.differentiableAt_LFunction _ (.inl hn)) (hd.comp s hd'),
    logDeriv_comp (f := (χ*χ₁).LFunction) (g := fun z : ℂ => z+d) hd hd',
    (show deriv (fun z : ℂ => z+d) s = 1 from ((hasDerivAt_id' s).add_const d).deriv),mul_one]
  have hcard : (G.card:ℝ) ≤ (S.card:ℝ)+(U.card:ℝ) := by exact_mod_cast Finset.card_union_le S U
  have hI : 1/η = 2*((G.card:ℝ)+1) := by simp [η]
  have hB' : 1+1/η ≤ (3+2*(A+B))*(1+|t|) := by rw [hI]; nlinarith [abs_nonneg t]
  refine (norm_add_le _ _).trans ((add_le_add h1.2 h2.2).trans ?_)
  calc
    _ = (A+B)*(1+1/η)*(1+|t|) := by ring
    _ ≤ (A+B)*((3+2*(A+B))*(1+|t|))*(1+|t|) := by gcongr
    _ = _ := by ring


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
private theorem leaf_knapowski_horizontal_sequence_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    {β α : ℝ} (hb : 3/4 ≤ β) (hb' : β < 1) (hα : 0 < α) {ρ : ℂ}
    (hρ : 1/2 ≤ ρ.re) (hρ' : ρ.re < 1) {r : ℕ} (hr : 3 ≤ r) :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    let weightedLog824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) (z : ℂ) : ℂ := (aKnap1129 α ρ z ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) z);
    let g := weightedLog824 χ₁ χ β α ρ r
    ∃ l u : ℕ → ℝ, Tendsto l atTop atBot ∧ Tendsto u atTop atTop ∧ (∀ n, l n ≤ u n) ∧
      (∀ (n : ℕ) (σ : ℝ), -1/2 ≤ σ → σ ≤ 3 → ∀ t ∈ ({l n,u n} : Set ℝ), fKnap1129 χ₁ χ (1-β) (σ+t*Complex.I) ≠ 0) ∧
      Tendsto (fun n => HIntegral g (-1/2) (ρ.re+2) (l n)) atTop (𝓝 0) ∧
      Tendsto (fun n => HIntegral g (-1/2) (ρ.re+2) (u n)) atTop (𝓝 0) := by
  intro fKnap1129 kerKnap1129 aKnap1129 weightedLog824
  intro g
  obtain ⟨C,hC,hH⟩ := leaf_knapowski_joint_height_824 χ₁ χ hb hb'
  obtain ⟨A,hA,hdecay⟩ := leaf_knapowski_horizontal_decay_824 χ₁ χ β hα hρ hρ' hr hC
  let T := fun n : ℕ => (n:ℝ)+12+2*|ρ.im|
  have hT (n : ℕ) : 10 ≤ T n := by dsimp [T]; linarith [Nat.cast_nonneg (α := ℝ) n, abs_nonneg ρ.im]
  have hp (n : ℕ) : 10 ≤ |T n| := (hT n).trans (le_abs_self _)
  have hm (n : ℕ) : 10 ≤ |-T n| := by simpa using hp n
  choose u hu hU using fun n => hH (T n) (hp n)
  choose l hl hL using fun n => hH (-T n) (hm n)
  have hlow (n : ℕ) : l n ≤ -(n:ℝ) := by
    have h := (abs_le.mp (hl n)).2
    dsimp [T] at h
    linarith [abs_nonneg ρ.im]
  have hupp (n : ℕ) : (n:ℝ) ≤ u n := by
    have h := (abs_le.mp (hu n)).1
    dsimp [T] at h
    linarith [abs_nonneg ρ.im]
  refine ⟨l,u,tendsto_atBot_mono hlow (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop),
    tendsto_atTop_mono hupp tendsto_natCast_atTop_atTop, fun n => (hlow n).trans
      ((neg_le_self (Nat.cast_nonneg n)).trans (hupp n)), ?_, ?_, ?_⟩
  · intro n σ hσ hσ' t ht
    rcases ht with rfl|rfl
    · exact (hL n σ hσ hσ').1
    · exact (hU n σ hσ hσ').1
  all_goals
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ (show Tendsto (fun n : ℕ => A*(1/((n:ℝ)+1))) atTop (𝓝 0) by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul A)
    intro n
    have hT' : |T n|=T n := abs_of_nonneg (by linarith [hT n])
    have hneed : 3+2*|ρ.im| ≤ |T n| := by rw [hT']; dsimp [T]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hcmp : A/(1+|T n|) ≤ A*(1/((n:ℝ)+1)) := by
      rw [mul_one_div,hT']
      exact div_le_div_of_nonneg_left hA (by positivity) (by dsimp [T]; linarith [abs_nonneg ρ.im])
  · exact (hdecay (-T n) (l n) (by simpa using hneed) (hl n)
      (fun σ hσ hσ' => (hL n σ hσ hσ').2)).trans (by simpa using hcmp)
  · exact (hdecay (T n) (u n) hneed (hu n) (fun σ hσ hσ' => (hU n σ hσ hσ').2)).trans hcmp


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
private theorem leaf_knapowski_rectangle_limit_824 {g W : ℂ → ℂ} {L R : ℝ} (hLR : L ≤ R)
    (hW : Summable (fun z => ‖W z‖)) (hstrip : ∀ z, W z ≠ 0 → L ≤ z.re ∧ z.re ≤ R)
    {l u : ℕ → ℝ} (hl : Tendsto l atTop atBot) (hu : Tendsto u atTop atTop)
    (hlu : ∀ n, l n ≤ u n)
    (hleft : Integrable (fun t : ℝ => g (L+t*Complex.I)))
    (hright : Integrable (fun t : ℝ => g (R+t*Complex.I)))
    (hbottom : Tendsto (fun n => HIntegral g L R (l n)) atTop (𝓝 0))
    (htop : Tendsto (fun n => HIntegral g L R (u n)) atTop (𝓝 0))
    (hrect : ∀ n, RectangleIntegral' g ⟨L,l n⟩ ⟨R,u n⟩ =
      ∑' z : ℂ, (Complex.Rectangle ⟨L,l n⟩ ⟨R,u n⟩).indicator W z) : (((2*Real.pi)⁻¹ : ℝ):ℂ)*((∫ t : ℝ, g (R+t*Complex.I))-(∫ t : ℝ, g (L+t*Complex.I))) =
      ∑' z : ℂ, W z := by
  classical
  let V := fun n => Complex.Rectangle ⟨L,l n⟩ ⟨R,u n⟩
  have hsum : Tendsto (fun n => ∑' z : ℂ, (V n).indicator W z) atTop (𝓝 (∑' z : ℂ,W z)) := by
    apply tendsto_tsum_of_dominated_convergence hW
    · intro z
      by_cases h0 : W z = 0
      · simpa [Set.indicator_apply,h0] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0))
      · apply Filter.Tendsto.congr' _ tendsto_const_nhds
        filter_upwards [hl.eventually_le_atBot z.im,hu.eventually_ge_atTop z.im] with n hn hm
        have hz : z ∈ V n := by
          change z.re ∈ Set.uIcc L R ∧ z.im ∈ Set.uIcc (l n) (u n)
          rw [Set.uIcc_of_le hLR,Set.uIcc_of_le (hlu n)]
          exact ⟨hstrip z h0,hn,hm⟩
        exact (Set.indicator_of_mem hz W).symm
    · exact Filter.Eventually.of_forall (fun n z => by by_cases hz : z ∈ V n <;> simp [Set.indicator_apply,hz])
  have ir := intervalIntegral_tendsto_integral hright hl hu
  have il := intervalIntegral_tendsto_integral hleft hl hu
  have hlim := (((hbottom.sub htop).add (ir.const_mul Complex.I)).sub (il.const_mul Complex.I)).const_mul
    (1/(2*Real.pi*Complex.I))
  have hlim' : Tendsto (fun n => RectangleIntegral' g ⟨L,l n⟩ ⟨R,u n⟩) atTop
      (𝓝 ((1/(2*Real.pi*Complex.I))*(0-0+Complex.I*(∫ t : ℝ,g (R+t*Complex.I))-Complex.I*(∫ t : ℝ,g (L+t*Complex.I))))) := by
    simpa only [RectangleIntegral',RectangleIntegral,VIntegral,smul_eq_mul] using hlim
  have h := tendsto_nhds_unique hlim' (hsum.congr (fun n => (hrect n).symm))
  rw [← h]
  push_cast
  field_simp [Real.pi_ne_zero,Complex.I_ne_zero]
  <;> ring


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
private theorem leaf_knapowski_vertical_integrals_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) {ρ : ℂ} (hρ : 1/2 ≤ ρ.re) (r : ℕ) :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let leftIntegral824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) : ℂ := ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    let w : ℂ := ((-1/2-ρ.re : ℝ) : ℂ) + t*Complex.I
    kerKnap1129 (2*α/(1-ρ.re)) (α/(1-ρ.re)) w ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) (ρ+w));
    let JrKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ α : ℝ) (ρ : ℂ)
    (r : ℕ) : ℂ := (-(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (2 + t * Complex.I) ^ r *
      logDeriv (fKnap1129 χ₁ χ δ₁) (ρ + (2 + t * Complex.I)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    let weightedLog824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) (z : ℂ) : ℂ := (aKnap1129 α ρ z ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) z);
    let g := weightedLog824 χ₁ χ β α ρ r
    let c : ℂ := ((2*Real.pi)⁻¹ : ℝ)
    JrKnap1129 χ₁ χ (1-β) α ρ r = -c*∫ t : ℝ, g ((ρ.re+2:ℝ)+t*Complex.I) ∧
      leftIntegral824 χ₁ χ β α ρ r = c*∫ t : ℝ, g ((-1/2:ℝ)+t*Complex.I) := by
  intro fKnap1129 kerKnap1129 leftIntegral824 JrKnap1129 aKnap1129 weightedLog824
  intro g c
  have he (x : ℝ) (hx : x ≠ 0) :
      (∫ t : ℝ, g ((ρ.re+x:ℝ)+t*Complex.I)) =
      ∫ t : ℝ, let w : ℂ := (x:ℂ)+t*Complex.I
               kerKnap1129 (2*α/(1-ρ.re)) (α/(1-ρ.re)) w ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) (ρ+w) := by
    rw [← MeasureTheory.integral_add_left_eq_self (fun t : ℝ => g ((ρ.re+x:ℝ)+t*Complex.I)) ρ.im]
    exact integral_congr_ae (Filter.Eventually.of_forall (leaf_knapowski_vertical_param_824 χ₁ χ β α ρ r hx))
  constructor
  · rw [he 2 (by norm_num)]
    rfl
  · have hh := he (-1/2-ρ.re) (by linarith)
    rw [show ρ.re+(-1/2-ρ.re)=-1/2 by ring] at hh
    rw [hh]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
private theorem leaf_knapowski_vertical_right_824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    {β α : ℝ} (hβ : β < 1) (hα : 0 < α) {ρ : ℂ} (hρ : 1/2 ≤ ρ.re) (hρ' : ρ.re < 1)
    {r : ℕ} (hr : 2 ≤ r) :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    let weightedLog824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) (z : ℂ) : ℂ := (aKnap1129 α ρ z ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) z);
    let charFactor824 {m : ℕ} (χ₁ χ : DirichletCharacter ℂ m) (d : ℝ) (n : ℕ) : ℂ := (χ (n : ZMod m) * (1 + χ₁ (n : ZMod m) * (((n : ℝ) ^ (-d) : ℝ) : ℂ)));
    Integrable (fun t : ℝ => weightedLog824 χ₁ χ β α ρ r ((ρ.re+2 : ℝ)+t*Complex.I)) := by
  intro fKnap1129 kerKnap1129 aKnap1129 weightedLog824 charFactor824
  let u := fun t : ℝ => weightedLog824 χ₁ χ β α ρ r ((ρ.re+2 : ℝ)+t*Complex.I)
  have hum : Measurable u := (leaf_knapowski_weighted_mero_824 χ₁ χ β hα hρ' r).2.measurable.comp (by fun_prop)
  apply ((measurePreserving_add_left volume ρ.im).integrable_comp hum.aestronglyMeasurable).mp
  let B := α/(1-ρ.re)
  have hB : 0 < B := div_pos hα (sub_pos.mpr hρ')
  let w := fun t : ℝ => (2:ℂ)+t*Complex.I
  let a := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)*charFactor824 χ₁ χ (1-β) n
  let H := fun n : ℕ => ‖a n/(n:ℂ)^(ρ+2)‖
  have hd : 0 ≤ 1-β := by linarith
  have hs : 1 < (ρ+2).re := by simp; linarith
  have hsum : Summable H := (leaf_knapowski_log_series_824 χ₁ χ hd hs).summable.norm
  have hker := leaf_knapowski_right_integrable_824 hB hr
  refine (hker.norm.const_mul (∑' n, H n)).mono' ((hum.comp (by fun_prop)).aestronglyMeasurable) ?_
  apply Filter.Eventually.of_forall
  intro t
  change ‖u (ρ.im+t)‖ ≤ _
  rw [show u (ρ.im+t) = _ from leaf_knapowski_vertical_param_824 χ₁ χ β α ρ r (x := 2) (by norm_num) t,
    show 2*α/(1-ρ.re)=2*B by dsimp [B]; ring,norm_mul]
  have hre : (ρ+w t).re=(ρ+2).re := by simp [w]
  have hnorm (n : ℕ) : ‖a n/(n:ℂ)^(ρ+w t)‖=H n := by
    by_cases hn : n = 0
    · simp [hn,a,H]
    · simp only [H,norm_div,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),hre]
  have h := leaf_knapowski_log_series_824 χ₁ χ hd (s := ρ+w t) (by rwa [hre])
  have hb := norm_tsum_le_tsum_norm h.summable.norm
  rw [h.tsum_eq,norm_neg] at hb
  change ‖logDeriv _ _‖ ≤ ∑' n, ‖a n/(n:ℂ)^(ρ+w t)‖ at hb
  simp_rw [hnorm] at hb
  rw [mul_comm (∑' n,H n)]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
open Real
private theorem leaf_knapowski_shift_identity_824 :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let leftIntegral824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) : ℂ := ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    let w : ℂ := ((-1/2-ρ.re : ℝ) : ℂ) + t*Complex.I
    kerKnap1129 (2*α/(1-ρ.re)) (α/(1-ρ.re)) w ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) (ρ+w));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    let zeroSumKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ α : ℝ)
    (ρ : ℂ) (S : Set ℂ) (r : ℕ) : ℂ := (∑' z : ℂ, S.indicator
    (fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℂ) * aKnap1129 α ρ z ^ r) z);
    let JrKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ α : ℝ) (ρ : ℂ)
    (r : ℕ) : ℂ := (-(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (2 + t * Complex.I) ^ r *
      logDeriv (fKnap1129 χ₁ χ δ₁) (ρ + (2 + t * Complex.I)));
    let weightedLog824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) (z : ℂ) : ℂ := (aKnap1129 α ρ z ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) z);
    let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
    ∀ {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (hq : 2 ≤ q) (hχ : χ ≠ 1) {β α : ℝ} (hb : 3/4 ≤ β) (hb' : β < 1) (hα : 1 < α)
    {ρ : ℂ} (hρ : 1/2 ≤ ρ.re) (hρ' : ρ.re < 1) {r : ℕ} (hr : 12 ≤ r)
    (he : meromorphicOrderAt (fKnap1129 χ₁ χ (1-β)) (β:ℂ) = 0)
    (hleft : Integrable (fun t : ℝ => weightedLog824 χ₁ χ β α ρ r ((-1/2:ℝ)+t*Complex.I))), JrKnap1129 χ₁ χ (1-β) α ρ r = -zeroSumKnap1129 χ₁ χ β α ρ (zerosKnap1129 χ₁ χ β) r -
      leftIntegral824 χ₁ χ β α ρ r := by
  intro fKnap1129 kerKnap1129 leftIntegral824 aKnap1129 zeroSumKnap1129 JrKnap1129 weightedLog824 zerosKnap1129 q _inst1 χ₁ χ hq hχ β α hb hb' hα ρ hρ hρ' r hr he hleft
  classical
  let Z := zerosKnap1129 χ₁ χ β
  let f := fKnap1129 χ₁ χ (1-β)
  let W := Z.indicator (fun z => (analyticOrderNatAt f z : ℂ)*aKnap1129 α ρ z ^ r)
  let g := weightedLog824 χ₁ χ β α ρ r
  have ha : 0 < α := by linarith
  have hsum := leaf_knapowski_residue_summable_824 χ₁ χ hq hχ hb' hα hρ hρ' hr
  have hs : Summable (fun z => ‖W z‖) := hsum.congr (fun z => by
    by_cases h : z ∈ Z
    · change Z.indicator _ z = ‖Z.indicator _ z‖
      simp only [Set.indicator_of_mem h,norm_mul,norm_pow,Complex.norm_natCast]
      rfl
    · change Z.indicator _ z = ‖Z.indicator _ z‖
      simp [h])
  have hstrip (z : ℂ) (hz : W z ≠ 0) : -1/2 ≤ z.re ∧ z.re ≤ ρ.re+2 := by
    have h : z ∈ Z := by contrapose! hz; simp [W,hz]
    exact ⟨h.2.1.le, by linarith [leaf_knapowski_zero_re_824 χ₁ χ hb' hχ h]⟩
  obtain ⟨l,u,hl,hu,hlu,hside,hbot,htop⟩ := leaf_knapowski_horizontal_sequence_824 χ₁ χ hb hb' ha hρ hρ' (by omega : 3 ≤ r)
  have hr' := leaf_knapowski_vertical_right_824 χ₁ χ hb' ha hρ hρ' (by omega : 2 ≤ r)
  have hi := leaf_knapowski_rectangle_limit_824 (g := g) (W := W) (by linarith : -1/2 ≤ ρ.re+2)
    hs hstrip hl hu hlu hleft hr' hbot htop (fun n =>
      leaf_knapowski_finite_shift_824 χ₁ χ hχ hb hb' ha hρ hρ' r he (hlu n) (hside n))
  obtain ⟨hj,hl'⟩ := leaf_knapowski_vertical_integrals_824 χ₁ χ β α hρ r
  have hj' : JrKnap1129 χ₁ χ (1 - β) α ρ r = -(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ, g ((ρ.re + 2 : ℝ) + t * Complex.I) := hj
  have hl'' : leftIntegral824 χ₁ χ β α ρ r = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ, g ((-1/2 : ℝ) + t * Complex.I) := hl'
  rw [hj', hl'']
  have hZ : zeroSumKnap1129 χ₁ χ β α ρ (zerosKnap1129 χ₁ χ β) r = ∑' z : ℂ, W z := rfl
  rw [hZ]
  change _ = -(∑' z : ℂ,W z)-_
  rw [← hi]
  dsimp only [g]
  ring


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
private theorem leaf_knapowski_display41_42_1129 :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let leftIntegral824 {q : ℕ} [NeZero q] (χ₁ χ : DirichletCharacter ℂ q)
    (β α : ℝ) (ρ : ℂ) (r : ℕ) : ℂ := ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    let w : ℂ := ((-1/2-ρ.re : ℝ) : ℂ) + t*Complex.I
    kerKnap1129 (2*α/(1-ρ.re)) (α/(1-ρ.re)) w ^ r * logDeriv (fKnap1129 χ₁ χ (1-β)) (ρ+w));
    let lamKnap1129 (m : ℕ) (ρ : ℂ) : ℝ := ((1 - ρ.re) * Real.log (m * (1 + |ρ.im|)));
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
          ‖JrKnap1129 χ₁ χ (1 - β₁) α ρ r‖ := by
  intro fKnap1129 kerKnap1129 leftIntegral824 lamKnap1129 aKnap1129 zeroSumKnap1129 JrKnap1129 zerosKnap1129
  intro c α hc hα
  obtain ⟨b,hb,hregular⟩ := leaf_knapowski_exceptional_order_824
  obtain ⟨K,hsmall⟩ := leaf_knapowski_left_small_824
  refine ⟨min b 1,max K (Real.exp 4),lt_min hb one_pos,?_⟩
  intro q hq χ₁ χ β hK hβ hβ' hχ₁ hquad hz hχ ρ _ _ hρ hρ' r hr hrc
  have he := (le_max_right K (Real.exp 4)).trans hK
  have hqpos : (0:ℝ) < q := (Real.exp_pos _).trans_le he
  have hlog : 4 ≤ Real.log q := (Real.le_log_iff_exp_le hqpos).mpr he
  have hq2 : 2 ≤ q := by
    have H := Real.add_one_le_exp 4
    exact_mod_cast (by linarith : (2:ℝ) ≤ q)
  have hden : 0 < Real.log q := by linarith
  have h1 := div_le_div_of_nonneg_right (min_le_left b 1) hden.le
  have h2 := div_le_div_of_nonneg_right (min_le_right b 1) hden.le
  have hrec : 1/Real.log q ≤ 1/4 := by apply one_div_le_one_div_of_le <;> linarith
  have hb' : 3/4 ≤ β := by linarith
  have hX : (1:ℝ) ≤ q*(1+|ρ.im|) := by
    apply one_le_mul_of_one_le_of_one_le
    · exact_mod_cast (by omega : 1 ≤ q)
    · linarith [abs_nonneg ρ.im]
  have hl : 0 ≤ lamKnap1129 q ρ := mul_nonneg (sub_nonneg.mpr hρ'.le) (Real.log_nonneg hX)
  obtain ⟨hint,hnorm⟩ := hsmall q χ₁ χ β α ρ r ((le_max_left _ _).trans hK) hb' hβ' hα hρ hρ' hr
    ((mul_le_mul_of_nonneg_right hc hl).trans hrc)
  have H := leaf_knapowski_shift_identity_824 χ₁ χ hq2 hχ hb' hβ' hα hρ hρ' hr
    (hregular q χ₁ χ β hq2 (by linarith) hβ' hχ₁ hquad hz hχ) hint
  refine ⟨leaf_knapowski_residue_summable_824 χ₁ χ hq2 hχ hβ' hα hρ hρ' hr,?_⟩
  let S := zeroSumKnap1129 χ₁ χ β α ρ (zerosKnap1129 χ₁ χ β) r
  let J := JrKnap1129 χ₁ χ (1-β) α ρ r
  let Ileft := leftIntegral824 χ₁ χ β α ρ r
  change J = -S-Ileft at H
  change ‖S‖-1/α^r ≤ ‖J‖
  have hh : -S = J+Ileft := by rw [H]; ring
  have hh' := norm_add_le J Ileft
  rw [← hh,norm_neg] at hh'
  have hnorm' : ‖Ileft‖ ≤ 1 / α ^ r := hnorm
  linarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Set Filter MeasureTheory DirichletCharacter Finset Metric Complex
open scoped Topology
private theorem leaf_knapowski_height_exponent_824 {α c x δ L H r : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hL : 0 < L) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hx : x ≤ 1 / (α * L)) (hH : H ≤ 2 * L) (hup : r ≤ c * (δ * H)) : 3 * (α / δ) * x * r ≤ 7 * c := by
  have hx' := (le_div_iff₀ (mul_pos hα hL)).mp hx
  have h1 : 3 * (α / δ) * x * r ≤ 3 * r / (δ * L) := by
    rw [le_div_iff₀ (mul_pos hδ hL)]
    field_simp [hδ.ne']
    nlinarith [mul_le_mul_of_nonneg_right hx' hr]
  apply h1.trans
  rw [div_le_iff₀ (mul_pos hδ hL)]
  nlinarith [mul_le_mul_of_nonneg_left hH (mul_nonneg hc hδ.le),
    mul_nonneg (mul_nonneg hc hδ.le) hL.le]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
private theorem leaf_knapowski_display51_far_1129 :
    let lamKnap1129 (m : ℕ) (ρ : ℂ) : ℝ := ((1 - ρ.re) * Real.log (m * (1 + |ρ.im|)));
    let nearQKnap1129 (ρ : ℂ) : Set ℂ := ({z | |z.im - ρ.im| ≤ 1 - ρ.re ∧ 1 - 2 * (1 - ρ.re) ≤ z.re ∧ z.re ≤ 1});
    let farBoxIndex824 (ρ z : ℂ) : Bool × ℕ × ℕ := ((decide (ρ.im ≤ z.im), ⌊(ρ.re-z.re) / (1-ρ.re)⌋₊,
    ⌊|z.im-ρ.im| / (1-ρ.re)⌋₊));
    let kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ := (Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w)));
    let aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ := (if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ));
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
    let absZeroSumKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ α : ℝ)
    (ρ : ℂ) (S : Set ℂ) (r : ℕ) : ℝ := (∑' z : ℂ, S.indicator
    (fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℝ) * ‖aKnap1129 α ρ z‖ ^ r) z);
    let zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ := ({z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0});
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
                c₂₃ * lamKnap1129 m ρ' / α ^ r := by
  intro lamKnap1129 nearQKnap1129 farBoxIndex824 kerKnap1129 aKnap1129 fKnap1129 absZeroSumKnap1129 zerosKnap1129
  classical
  intro c₁₂ c₁₃ hc₁₂ hc₁₃
  obtain ⟨C, hC, hmass⟩ := leaf_knapowski_box_mass_824
  obtain ⟨c₀, c₈, hc₀, hc₈, hgap⟩ := lemma_ii_of_principal1129
    LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129.principal_zero_free1129
  let G := ∑' p : Bool × ℕ × ℕ, ((p.2.1 : ℝ)+2) * Real.exp (-(p.2.1 : ℝ)) *
    (((p.2.2 : ℝ)+2) / max 1 (p.2.2 : ℝ)^3)
  have hG : 0 ≤ G := tsum_nonneg fun _ => by positivity
  refine ⟨(C+1) * (1+1/c₈) * Real.exp (7*c₁₃) * (G+1), by positivity, ?_⟩
  intro α hα
  let E := Real.exp (5*α)
  refine ⟨c₀, max 2 ((1+2*E)^2), hc₀, ?_⟩
  intro m hm χ₁ χ β hK hβ hβ1 hχ₁ hquad hzero hχ ρ₀ hlo hne0 hz0 ρ hne hz hle hhi hheight hfree r hr _ hrupper
  have hm2 : (2 : ℝ) ≤ m := (le_max_left _ _).trans hK
  have hρ := hlo.trans hle
  let U := 1 + |ρ₀.im|
  let V := 1 + |ρ.im|
  let δ := 1 - ρ.re
  let X : ℝ := m * U
  let Y : ℝ := m * V
  let v := lamKnap1129 m ρ
  have hU : 1 ≤ U := by dsimp [U]; linarith [abs_nonneg ρ₀.im]
  have hV : 1 ≤ V := by dsimp [V]; linarith [abs_nonneg ρ.im]
  have hX : 1 < X := by dsimp [X]; nlinarith [mul_nonneg (show (0 : ℝ) ≤ m by positivity) (sub_nonneg.mpr hU)]
  have hx := Real.log_pos hX
  have hδ : 0 < δ := sub_pos.mpr hhi
  have hv : c₈ ≤ v := hgap m hm χ₁ χ β hβ hβ1 hχ₁ hquad hzero hχ ρ hρ hne hz
  have hvpos := hc₈.trans_le hv
  have hcmp : Real.log Y ≤ 2 * Real.log X := by
    apply (log_compare1129 (E := E) (Real.exp_pos _).le ((le_max_right _ _).trans hK) hU hV ?_).1
    have habs : |V-U| ≤ |ρ.im-ρ₀.im| := by simpa [V,U] using abs_abs_sub_abs_le_abs_sub ρ.im ρ₀.im
    apply habs.trans (hheight.trans ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hx.le) (Real.exp_pos _).le
  let Z := zerosKnap1129 χ₁ χ β \ nearQKnap1129 ρ
  let M := fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1-β)) z : ℝ)
  let K := fun z => ‖aKnap1129 α ρ z‖ ^ r
  let P := Real.exp (7*c₁₃)
  let A := C * (1+v)
  let B := P / α^r
  have ha : 0 < α := by linarith
  have hP : 0 < P := Real.exp_pos _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsum := leaf_knapowski_sum_boxes_824 (Z := Z) (farBoxIndex824 ρ) M K
    (fun _ => Nat.cast_nonneg _) (fun _ => by dsimp [K]; positivity) hA hB (by
      intro s i j T hT
      have H := hmass m χ₁ χ β ρ (by exact_mod_cast hm2) hχ hβ1 hρ hhi s i j T
        (fun z h => ⟨(hT z h).1.1,(hT z h).2⟩)
      dsimp only [A,v,M]
      nlinarith only [H]) (by
      intro z hzZ
      have hz' := leaf_knapowski_zero_re_824 χ₁ χ hβ1 hχ hzZ.1
      apply leaf_knapowski_far_coefficient_824 hα (by linarith : 0 ≤ 7*c₁₃) hρ hhi hz'.le hzZ.2 hr
      intro hright hheight'
      have hh : z.re < ρ.re + 1 / (α * Real.log X) := by
        by_contra! hh
        exact hfree z hh (by linarith) hheight' hzZ.1.1 hzZ.1.2.2
      exact leaf_knapowski_height_exponent_824 ha hδ hx (by linarith : 0 ≤ c₁₃) (Nat.cast_nonneg r)
        (by linarith) hcmp hrupper)
  refine hsum.2.trans ?_
  change C*(1+v)*(P/α^r)*G ≤ (C+1)*(1+1/c₈)*P*(G+1)*v/α^r
  rw [le_div_iff₀ (pow_pos ha _)]
  have hcancel : C*(1+v)*(P/α^r)*G*α^r = C*(1+v)*P*G := by field_simp
  rw [hcancel]
  have h1 : 1 ≤ (1/c₈)*v := by rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc₈]; linarith
  have hbound : 1+v ≤ (1+1/c₈)*v := by nlinarith
  calc
    _ ≤ (C+1)*((1+1/c₈)*v)*P*(G+1) := by gcongr <;> linarith
    _ = _ := by ring


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
private theorem leaf_knapowski_lemma_iii_near_1129 :
    let fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ := (χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ)));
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
          c₉ * lamKnap1129 m ρ := by
  intro fKnap1129 lamKnap1129 nearQKnap1129 zerosKnap1129
  classical
  obtain ⟨C, hC, hcount⟩ := leaf_knapowski_product_square_824
  obtain ⟨c₀, c₈, hc₀, hc₈, hgap⟩ := lemma_ii_of_principal1129
    LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129.principal_zero_free1129
  refine ⟨(C + 1) * (1 + 1 / c₈), c₀, 2, by positivity, hc₀, ?_⟩
  intro m hm χ₁ χ β hm2 hβ hβ1 hχ₁ hquad hzero hχ ρ hne hz hlo hup
  have hfin := leaf_knapowski_near_finite_824 χ₁ χ hχ hβ1 ρ
  refine ⟨hfin, leaf_knapowski_zero_order_824 χ₁ χ hχ hβ1 hne hz, ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hbound := hcount m χ₁ χ β ρ.im (1 - ρ.re) (by exact_mod_cast hm2) hχ hβ1
    (sub_pos.mpr hup) hfin.toFinset (by
      intro z h
      obtain ⟨⟨hb, hre, _⟩, hi, hr, _⟩ := (Set.Finite.mem_toFinset hfin).mp h
      exact ⟨hb, max_le hre.le hr, le_min hi (by linarith)⟩)
  let v := lamKnap1129 m ρ
  have hv : c₈ ≤ v := hgap m hm χ₁ χ β hβ hβ1 hχ₁ hquad hzero hχ ρ hlo hne hz
  change _ ≤ (C + 1) * (1 + 1 / c₈) * v
  refine hbound.trans ?_
  change C * (1 + v) ≤ _
  have hone : 1 ≤ (1 / c₈) * v := by rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc₈]; linarith
  have hvpos : 0 < v := hc₈.trans_le hv
  nlinarith [mul_nonneg hC (sub_nonneg.mpr hone)]


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
private theorem arith_allow_mono {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hab : a ≤ b) : a * Real.log (23 * (c + a) / a) ≤ b * Real.log (23 * (c + b) / b) := by
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt (fun y : ℝ => y * Real.log (23 * (c + y) / y))
      (Real.log (23 * (c + x) / x) - c / (c + x)) x := by
    intro x hx
    have hx' : x ≠ 0 := hx.ne'
    have hnum : HasDerivAt (fun y : ℝ => 23 * (c + y)) 23 x := by
      have h2 : HasDerivAt (fun y : ℝ => c + y) 1 x := by
        simpa using (hasDerivAt_id x).const_add c
      simpa using h2.const_mul (23 : ℝ)
    have hq : HasDerivAt (fun y : ℝ => 23 * (c + y) / y) (23 / x - 23 * (c + x) / x ^ 2) x := by
      have h3 := hnum.div (hasDerivAt_id x) hx'
      simp only [id] at h3
      have hfun : ((fun y : ℝ => 23 * (c + y)) / id) = fun y => 23 * (c + y) / y := by
        funext y; rfl
      rw [hfun] at h3
      convert h3 using 1
      field_simp
    have h4 := hq.log (by positivity : 23 * (c + x) / x ≠ 0)
    have hval : (23 / x - 23 * (c + x) / x ^ 2) / (23 * (c + x) / x)
        = 1 / (c + x) - 1 / x := by
      have h1 : (0:ℝ) < 23 * (c + x) / x := by positivity
      field_simp
    rw [hval] at h4
    have h5 := (hasDerivAt_id x).mul h4
    have hfun : id * (fun y : ℝ => Real.log (23 * (c + y) / y))
        = fun y => y * Real.log (23 * (c + y) / y) := by
      funext y; rfl
    rw [hfun] at h5
    have hval2 : 1 * Real.log (23 * (c + x) / x) + id x * (1 / (c + x) - 1 / x)
        = Real.log (23 * (c + x) / x) - c / (c + x) := by
      simp only [id]
      field_simp
      ring
    rw [hval2] at h5
    exact h5
  have hcont : ContinuousOn (fun y : ℝ => y * Real.log (23 * (c + y) / y)) (Set.Ioi 0) := by
    apply ContinuousOn.mul continuousOn_id
    refine ContinuousOn.log ?_ (fun x hx => ?_)
    · exact (continuousOn_const.mul (continuousOn_const.add continuousOn_id)).div continuousOn_id
        (fun x hx => hx.ne')
    · have hx0 : (0:ℝ) < x := hx
      positivity
  have hmono : MonotoneOn (fun y : ℝ => y * Real.log (23 * (c + y) / y)) (Set.Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0) hcont
      (f' := fun x => Real.log (23 * (c + x) / x) - c / (c + x)) ?_ ?_
    · intro x hx
      exact (hderiv x (by simpa using hx)).hasDerivWithinAt
    · intro x hx
      have hx0 : 0 < x := by simpa using hx
      have hlog : (1:ℝ) ≤ Real.log (23 * (c + x) / x) := by
        rw [Real.le_log_iff_exp_le (by positivity)]
        have h2 : (3:ℝ) ≤ 23 * (c + x) / x := by
          rw [le_div_iff₀ hx0]
          nlinarith [mul_nonneg hc hx0.le]
        linarith [Real.exp_one_lt_three]
      have hc1 : c / (c + x) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith
  exact hmono (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr (lt_of_lt_of_le ha hab)) hab


end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
private theorem log_arith_core {s N : ℕ} (hs : 0 < s) (hN : 0 < N) : ((s : ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s : ℝ))
      + (N : ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N : ℝ))
      + (3 * (N : ℝ) - 1) * Real.log 2
      ≤ (N : ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N : ℝ)) := by
  have hs1 : (1:ℝ) ≤ (s:ℝ) := by exact_mod_cast hs
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hsR : (0:ℝ) < (s:ℝ) := by linarith
  have hNR : (0:ℝ) < (N:ℝ) := by linarith
  have hWs : ((s + N : ℕ) : ℝ) = (s:ℝ) + (N:ℝ) := by push_cast; ring
  have hWs1 : ((s + N - 1 : ℕ) : ℝ) = (s:ℝ) + (N:ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s + N)]; push_cast; ring
  by_cases h19 : 19 ≤ s + N
  · have hlog1 : Real.log (((s + N : ℕ) : ℝ) / (s:ℝ)) ≤ (N:ℝ) / (s:ℝ) := by
      have h := Real.log_le_sub_one_of_pos (x := ((s + N : ℕ) : ℝ) / (s:ℝ)) (by positivity)
      rw [hWs] at h ⊢
      have he : ((s:ℝ) + N) / (s:ℝ) - 1 = (N:ℝ) / (s:ℝ) := by
        field_simp
        ring
      linarith
    have hstep1 : ((s:ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s:ℝ))
        ≤ (N:ℝ) - (N:ℝ) / (s:ℝ) := by
      have h0 : (0:ℝ) ≤ (s:ℝ) - 1 := by linarith
      calc ((s:ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s:ℝ))
          ≤ ((s:ℝ) - 1) * ((N:ℝ) / (s:ℝ)) := mul_le_mul_of_nonneg_left hlog1 h0
        _ = (N:ℝ) - (N:ℝ) / (s:ℝ) := by field_simp
    have h8e : Real.log (((s + N : ℕ) : ℝ) / (N:ℝ)) + 1 + 3 * Real.log 2
        = Real.log (8 * Real.exp 1 * (((s + N : ℕ) : ℝ) / (N:ℝ))) := by
      have hW : (0:ℝ) < ((s + N : ℕ) : ℝ) / (N:ℝ) := by positivity
      rw [show (8 * Real.exp 1 * (((s + N : ℕ) : ℝ) / (N:ℝ)))
            = 8 * (Real.exp 1 * (((s + N : ℕ) : ℝ) / (N:ℝ))) by ring]
      rw [Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (Real.exp_pos 1).ne' hW.ne', Real.log_exp 1]
      have h3 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      linarith
    have hmul : (N:ℝ) * (Real.log (((s + N : ℕ) : ℝ) / (N:ℝ)) + 1 + 3 * Real.log 2)
        ≤ (N:ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N:ℝ)) := by
      rw [h8e]
      apply mul_le_mul_of_nonneg_left _ hNR.le
      apply Real.log_le_log (by positivity)
      rw [hWs, hWs1]
      have hW19 : (19:ℝ) ≤ (s:ℝ) + (N:ℝ) := by exact_mod_cast h19
      have hmain : (8:ℝ) * Real.exp 1 * ((s:ℝ) + N) ≤ 23 * ((s:ℝ) + N - 1) := by
        nlinarith [Real.exp_one_lt_d9, hW19]
      have h2 : (8:ℝ) * Real.exp 1 * ((s:ℝ) + N) / (N:ℝ)
          ≤ 23 * ((s:ℝ) + N - 1) / (N:ℝ) := by
        gcongr
      simpa only [mul_div_assoc] using h2
    have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    calc ((s:ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s:ℝ))
          + (N:ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N:ℝ)) + (3 * (N:ℝ) - 1) * Real.log 2
        ≤ ((N:ℝ) - (N:ℝ) / (s:ℝ)) + (N:ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N:ℝ))
            + (3 * (N:ℝ) - 1) * Real.log 2 := by linarith
      _ ≤ (N:ℝ) * (Real.log (((s + N : ℕ) : ℝ) / (N:ℝ)) + 1 + 3 * Real.log 2)
            - (N:ℝ) / (s:ℝ) := by nlinarith [hlog2]
      _ ≤ (N:ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N:ℝ)) - (N:ℝ) / (s:ℝ) := by
          linarith [hmul]
      _ ≤ (N:ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N:ℝ)) := by
          have h0 : (0:ℝ) ≤ (N:ℝ) / (s:ℝ) := by positivity
          linarith
  · have h18 : s + N ≤ 18 := by omega
    have hs17 : s ≤ 17 := by omega
    have hN17 : N ≤ 17 := by omega
    have hpos1 : (0:ℝ) < (s:ℝ) + (N:ℝ) - 1 := by linarith
    have e1 : ((s : ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s : ℝ))
        = Real.log ((((s + N : ℕ) : ℝ) / (s : ℝ)) ^ (s - 1)) := by
      rw [Real.log_pow, Nat.cast_sub hs]; ring
    have e2 : (N : ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N : ℝ))
        = Real.log ((((s + N : ℕ) : ℝ) / (N : ℝ)) ^ N) := by
      rw [Real.log_pow]
    have e3 : (3 * (N : ℝ) - 1) * Real.log 2 = Real.log (2 ^ (3 * N - 1)) := by
      rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ 3 * N)]
      push_cast
      ring
    have e4 : Real.log ((23 * ((s + N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ N)
        = (N : ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N : ℝ)) := by
      rw [Real.log_pow]
    have hAB : (((s + N : ℕ) : ℝ) / (s : ℝ)) ^ (s - 1)
          * ((((s + N : ℕ) : ℝ) / (N : ℝ)) ^ N) * 2 ^ (3 * N - 1)
        ≤ (23 * ((s + N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ N := by
      rw [hWs, hWs1]
      interval_cases s <;> interval_cases N <;> norm_num
    have hL : ((s : ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s : ℝ))
        + (N : ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N : ℝ))
        + (3 * (N : ℝ) - 1) * Real.log 2
        = Real.log ((((s + N : ℕ) : ℝ) / (s : ℝ)) ^ (s - 1)
            * ((((s + N : ℕ) : ℝ) / (N : ℝ)) ^ N) * 2 ^ (3 * N - 1)) := by
      rw [e1, e2, e3, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      try ring
    rw [hL]
    exact (Real.log_le_log (by positivity) hAB).trans (le_of_eq e4)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
private theorem arith_main {N : ℕ} (hN : 0 < N) {g M : ℝ} (hg : 0 < g) (hNM : (N : ℝ) ≤ M) : (M / (23 * (g + M))) ^ M ≤
      ((Nat.ceil g : ℝ) / ((Nat.ceil g : ℝ) + (N : ℝ))) ^ (Nat.ceil g - 1)
        * (((N : ℝ) / ((Nat.ceil g : ℝ) + (N : ℝ))) ^ N / 2 ^ (3 * N - 1)) := by
  set s : ℕ := Nat.ceil g with hsdef
  have hs : 0 < s := Nat.ceil_pos.mpr hg
  have hsR : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs
  have hNR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hM1 : (0:ℝ) < M := lt_of_lt_of_le hNR hNM
  have hgs : (s:ℝ) - 1 ≤ g := by
    have h := Nat.ceil_lt_add_one (a := g) hg.le
    have h3 : (s:ℝ) < g + 1 := by
      rw [hsdef]
      exact_mod_cast h
    linarith
  have hmono1 : (N:ℝ) * Real.log (23 * (g + N) / (N:ℝ)) ≤ M * Real.log (23 * (g + M) / M) := by
    have h := arith_allow_mono (c := g) (a := (N:ℝ)) (b := M) hg.le hNR hNM
    simpa only using h
  have hmono2 : (N:ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N:ℝ))
      ≤ (N:ℝ) * Real.log (23 * (g + N) / (N:ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hNR.le
    have hc : ((s + N - 1 : ℕ) : ℝ) = (s:ℝ) + N - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ s + N)]; push_cast; ring
    rw [hc]
    have hpos1 : (0:ℝ) < (s:ℝ) + (N:ℝ) - 1 := by
      have h2 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
      have h3 : (1:ℝ) ≤ (s:ℝ) := by exact_mod_cast hs
      linarith
    apply Real.log_le_log (by positivity)
    gcongr
    linarith
  have hcore := log_arith_core hs hN
  have hkey : ((s:ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s:ℝ))
      + (N:ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N:ℝ))
      + (3 * (N:ℝ) - 1) * Real.log 2 ≤ M * Real.log (23 * (g + M) / M) := by
    linarith
  have hLpos : (0:ℝ) < M / (23 * (g + M)) := by positivity
  have hRpos : (0:ℝ) < ((s:ℝ) / ((s:ℝ) + (N:ℝ))) ^ (s - 1)
      * (((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N / 2 ^ (3 * N - 1)) := by positivity
  have hlogL : Real.log (M / (23 * (g + M))) = - Real.log (23 * (g + M) / M) := by
    rw [Real.log_div hM1.ne' (by positivity), Real.log_div (by positivity) hM1.ne']
    ring
  have hlogR : Real.log (((s:ℝ) / ((s:ℝ) + (N:ℝ))) ^ (s - 1)
        * (((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N / 2 ^ (3 * N - 1)))
      = - (((s:ℝ) - 1) * Real.log (((s:ℝ) + (N:ℝ)) / (s:ℝ))
          + (N:ℝ) * Real.log (((s:ℝ) + (N:ℝ)) / (N:ℝ))
          + (3 * (N:ℝ) - 1) * Real.log 2) := by
    have hP : (0:ℝ) < (s:ℝ) / ((s:ℝ) + (N:ℝ)) := by positivity
    have hQ : (0:ℝ) < (N:ℝ) / ((s:ℝ) + (N:ℝ)) := by positivity
    have hZ : (0:ℝ) < 2 ^ (3 * N - 1) := by positivity
    have hSN : (0:ℝ) < (s:ℝ) + (N:ℝ) := by positivity
    have hQN : (0:ℝ) < ((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N / 2 ^ (3 * N - 1) := by positivity
    rw [Real.log_mul (pow_ne_zero _ hP.ne') hQN.ne']
    rw [Real.log_div (pow_ne_zero _ hQ.ne') hZ.ne']
    rw [Real.log_pow, Real.log_pow, Real.log_pow]
    rw [Real.log_div hsR.ne' hSN.ne', Real.log_div hNR.ne' hSN.ne',
      Real.log_div hSN.ne' hsR.ne', Real.log_div hSN.ne' hNR.ne']
    rw [Nat.cast_sub hs]
    have hN31 : ((3 * N - 1 : ℕ) : ℝ) = 3 * (N:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 3 * N)]
      push_cast
      ring
    rw [hN31]
    ring
  have hsN : ((s + N : ℕ) : ℝ) = (s:ℝ) + (N:ℝ) := by push_cast; ring
  rw [hsN] at hkey
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hLpos M) hRpos, Real.log_rpow hLpos]
  rw [hlogL, hlogR]
  linarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
private theorem circleNewtonCoeff_norm_le_short (z : ℕ → ℂ) (M k : ℕ) {r D : ℝ}
    (hr : 0 < r) (hD : 0 < D)
    (hgap : ∀ u : ℂ, ‖u‖ = r →
      D ≤ ‖(LeanLab.Linnik.Decomp1532b2.rootPrefix z (k + 1)).eval u‖) : ‖LeanLab.Linnik.Decomp1532b2.circleNewtonCoefficient z M r k‖ ≤ (1 / r) ^ M / D := by
  have hb : ∀ u ∈ sphere (0 : ℂ) r,
      ‖(u ^ (M + 1) * (LeanLab.Linnik.Decomp1532b2.rootPrefix z (k + 1)).eval u)⁻¹‖ ≤
        1 / (r ^ (M + 1) * D) := by
    intro u hu
    have hun : ‖u‖ = r := by simpa using hu
    rw [norm_inv, norm_mul, norm_pow, hun]
    rw [one_div]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (hgap u hun) (by positivity))
  have hc := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hb
  have he : ‖LeanLab.Linnik.Decomp1532b2.circleNewtonCoefficient z M r k‖ ≤
      r * (1 / (r ^ (M + 1) * D)) := by
    simpa only [LeanLab.Linnik.Decomp1532b2.circleNewtonCoefficient, neg_mul, norm_neg,
      smul_eq_mul] using hc
  refine he.trans (le_of_eq ?_)
  rw [pow_succ, div_pow, one_pow]
  field_simp


end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
private theorem exists_radius_gap_short {n : ℕ} (a : Fin n → ℝ) {ρ δ : ℝ} (hδ : 0 < δ) : ∃ r ∈ Set.Icc ρ (ρ + δ), (δ / 2) ^ n / 2 ^ (n - 1) ≤ ∏ i, |r - a i| := by
  classical
  let p : ℝ[X] := ∏ i, (X - C (a i))
  let l : ℝ[X] := C (δ / 2) * X + C (ρ + δ / 2)
  let q : ℝ[X] := p.comp l
  have hp : p.Monic := monic_prod_X_sub_C a univ
  have hpn : p.natDegree = n := by
    dsimp [p]
    rw [natDegree_prod _ _ (fun i _ => (monic_X_sub_C (a i)).ne_zero)]
    simp
  have hcδ : (δ / 2) ≠ 0 := by positivity
  have hln : l.natDegree = 1 := natDegree_linear hcδ
  have hqn : q.natDegree = n := by simp only [q, natDegree_comp, hpn, hln, mul_one]
  have hqc : q.coeff n = (δ / 2) ^ n := by
    calc q.coeff n = q.leadingCoeff := by rw [leadingCoeff, hqn]
      _ = (δ / 2) ^ n := by
        dsimp [q]
        rw [leadingCoeff_comp (by rw [hln]; omega), hp.leadingCoeff, one_mul, hpn]
        rw [show l.leadingCoeff = (δ / 2 : ℝ) from leadingCoeff_linear hcδ]
  obtain ⟨x, hx, hval⟩ := LeanLab.Linnik.Decomp1532b2.exists_large_polynomial_value q n
    (degree_le_of_natDegree_le (by omega)) (by rw [hqc]; positivity)
  refine ⟨δ / 2 * x + (ρ + δ / 2), ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩, ?_⟩
  have he : |q.eval x| = ∏ i, |δ / 2 * x + (ρ + δ / 2) - a i| := by
    simp only [q, p, l, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_prod,
      eval_sub, abs_prod]
  rw [hqc, he] at hval
  exact hval


end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
private theorem prefix_circle_norm_ge_short (z : ℕ → ℂ) (n k : ℕ) {r D : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hz : ∀ j < n, ‖z j‖ ≤ 1)
    (hgap : D ≤ ∏ j ∈ range n, |r - ‖z j‖|) (hk : k ≤ n)
    (u : ℂ) (hu : ‖u‖ = r) : D ≤ ‖(LeanLab.Linnik.Decomp1532b2.rootPrefix z k).eval u‖ := by
  simp only [LeanLab.Linnik.Decomp1532b2.rootPrefix, eval_prod, eval_sub, eval_X, eval_C,
    norm_prod]
  calc D ≤ ∏ j ∈ range k, |r - ‖z j‖| := by
        apply hgap.trans
        exact prod_le_prod_of_subset_of_le_one₀ (range_mono hk) (fun j _ => abs_nonneg _)
          (fun j hj _ => abs_le.mpr
            ⟨by linarith [hz j (mem_range.mp hj), hr.1],
             by linarith [norm_nonneg (z j), hr.2]⟩)
    _ ≤ _ := prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => by
        rw [← hu]; exact abs_norm_sub_norm_le u (z j))


end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
private theorem turan_shift_core {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) (hunit : ∃ i, ‖z i‖ = 1)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hρδ : ρ + δ ≤ 1) (M : ℕ) : ∃ j : Fin n, ρ ^ M * δ ^ n / 2 ^ (3 * n - 1) ≤ ‖∑ i, z i ^ (M + 1 + j.val)‖ := by
  classical
  obtain ⟨r, hr, hgap⟩ := exists_radius_gap_short (fun i => ‖z i‖) (ρ := ρ) (δ := δ) hδ
  have hr0 : 0 < r := lt_of_lt_of_le hρ hr.1
  have hr1 : r ≤ 1 := le_trans hr.2 hρδ
  have hDpos : 0 < (δ / 2) ^ n / 2 ^ (n - 1) := by
    have h1 : (0 : ℝ) < (δ / 2) ^ n := by positivity
    have h2 : (0 : ℝ) < 2 ^ (n - 1) := by positivity
    exact div_pos h1 h2
  let w : ℕ → ℂ := fun j => if hj : j < n then z ⟨j, hj⟩ else 0
  have hw (j : ℕ) (hj : j < n) : w j = z ⟨j, hj⟩ := dite_eq_left hj
  have hwz : ∀ j < n, ‖w j‖ ≤ 1 := fun j hj => by rw [hw j hj]; exact hz _
  have hgap' : (δ / 2) ^ n / 2 ^ (n - 1) ≤ ∏ j ∈ range n, |r - ‖w j‖| := by
    rw [prod_range]
    simpa only [w, Fin.isLt, dite_true] using hgap
  have hwcircle : ∀ j < n, ‖w j‖ ≠ r := by
    intro j hj he
    have he0 : (∏ i ∈ range n, |r - ‖w i‖|) = 0 :=
      prod_eq_zero (mem_range.mpr hj) (by rw [he]; simp)
    rw [he0] at hgap'
    exact (not_le_of_gt hDpos) hgap'
  let c : ℕ → ℂ := LeanLab.Linnik.Decomp1532b2.circleNewtonCoefficient w M r
  let P : ℂ[X] := ∑ k ∈ range n, C (c k) * LeanLab.Linnik.Decomp1532b2.rootPrefix w k
  have hPn : P.natDegree < n := LeanLab.Linnik.Decomp1532b2.newton_sum_natDegree_lt w c hn
  have hcp : ∀ k < n, ‖c k‖ ≤ (1 / ρ) ^ M / ((δ / 2) ^ n / 2 ^ (n - 1)) := by
    intro k hk
    have hgapk : ∀ u : ℂ, ‖u‖ = r →
        (δ / 2) ^ n / 2 ^ (n - 1) ≤
          ‖(LeanLab.Linnik.Decomp1532b2.rootPrefix w (k + 1)).eval u‖ :=
      fun u hu => prefix_circle_norm_ge_short w n (k + 1) ⟨hr0.le, hr1⟩ hwz hgap' (by omega) u hu
    refine (circleNewtonCoeff_norm_le_short w M k hr0 hDpos hgapk).trans ?_
    gcongr
    exact hr.1
  let J : Finset (Fin n) := univ.filter (fun i => r < ‖z i‖)
  have hJne : J.Nonempty :=
    LeanLab.Linnik.Decomp1532b2.radius_outer_nonempty z hunit hr1 hDpos hgap
  have hident : ∀ i : Fin n, z i ^ (M + 1) * (∑ j : Fin n, P.coeff j.val * z i ^ j.val) =
      if i ∈ J then 1 else 0 := by
    intro i
    have hp : (∑ j : Fin n, P.coeff j.val * z i ^ j.val) = P.eval (z i) := by
      rw [← sum_range (fun j : ℕ => P.coeff j * z i ^ j)]
      exact (eval_eq_sum_range' hPn (z i)).symm
    rw [hp]
    have hi := LeanLab.Linnik.Decomp1532b2.circle_newton_interpolates w M n hr0 hwcircle i.val i.isLt
    rw [hw i.val i.isLt] at hi
    simpa only [J, mem_filter, mem_univ, true_and, P, eval_finsetSum, eval_mul, eval_C, c]
      using hi
  have hB : 0 < 2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n) := by
    have h1 : (0 : ℝ) < ρ ^ M := by positivity
    have h2 : (0 : ℝ) < δ ^ n := by positivity
    positivity
  have hcoeff : (∑ j : Fin n, ‖P.coeff j.val‖) ≤ 2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n) := by
    have hb := LeanLab.Linnik.Decomp1532b2.newton_sum_coeff_norm w c n (by positivity :
      (0 : ℝ) ≤ (1 / ρ) ^ M / ((δ / 2) ^ n / 2 ^ (n - 1))) hwz hcp
    have h2 : (∑ j : Fin n, ‖P.coeff j.val‖) ≤
        (1 / ρ) ^ M / ((δ / 2) ^ n / 2 ^ (n - 1)) * 2 ^ n := by
      rw [← sum_range (fun j : ℕ => ‖P.coeff j‖)]
      exact hb
    refine h2.trans (le_of_eq ?_)
    have h3 : (2 : ℝ) ^ (3 * n - 1) = 2 ^ (2 * n - 1) * 2 ^ n := by
      rw [← pow_add]
      congr 1
      omega
    have hd : (δ / 2) ^ n = δ ^ n / 2 ^ n := by rw [div_pow]
    have hρ : (1 / ρ) ^ M = 1 / ρ ^ M := by rw [div_pow, one_pow]
    rw [hd, hρ, h3]
    field_simp
    rw [← pow_add]
    congr 1
    omega
  have hJeq : ‖∑ i : Fin n, (1 : ℂ) * z i ^ (M + 1) * ∑ j : Fin n, P.coeff j.val * z i ^ j.val‖
      = (J.card : ℝ) := by
    have h1 : (∑ i : Fin n, (1 : ℂ) * z i ^ (M + 1) * ∑ j : Fin n, P.coeff j.val * z i ^ j.val)
        = (J.card : ℂ) := by
      simp_rw [one_mul, hident]
      simp only [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
      simp [univ_inter]
    rw [h1, Complex.norm_natCast]
  have hcard : (1 : ℝ) ≤ (J.card : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr hJne.card_pos
  obtain ⟨j, hj⟩ := LeanLab.Linnik.Decomp1532b.power_sum_lower_bound_of_interpolant hn z
    (fun _ => 1) (fun j => P.coeff j.val) M hB hcoeff (le_of_eq hJeq.symm)
  have hj' : (J.card : ℝ) / (2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n)) ≤
      ‖∑ i, z i ^ (M + 1 + j.val)‖ := by
    simpa using hj
  have hBpos : 0 < 2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n) := hB
  have h2 : (1 : ℝ) / (2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n)) ≤
      (J.card : ℝ) / (2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n)) := by
    gcongr
  have h3 : (1 : ℝ) / (2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n)) = ρ ^ M * δ ^ n / 2 ^ (3 * n - 1) := by
    field_simp
  refine ⟨j, ?_⟩
  rw [← h3]
  exact h2.trans hj'


end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex
private theorem leaf_turan_second_main1129 {N : ℕ} (hN : 0 < N) (z : Fin N → ℂ)
    (hz : Antitone fun i => ‖z i‖) (g M : ℝ) (hg : 0 < g) (hNM : (N : ℝ) ≤ M) : ∃ κ : ℕ, g ≤ κ ∧ (κ : ℝ) ≤ g + M ∧
      (M / (23 * (g + M))) ^ M * ‖z ⟨0, hN⟩‖ ^ κ ≤ ‖∑ i, z i ^ κ‖ := by
  classical
  have hNe : NeZero N := ⟨hN.ne'⟩
  haveI := hNe
  by_cases hR : ‖z ⟨0, hN⟩‖ = 0
  · have hzero : ∀ i : Fin N, z i = 0 := by
      intro i
      have h1 : ‖z i‖ ≤ ‖z ⟨0, hN⟩‖ := hz (Fin.zero_le i)
      rw [hR] at h1
      exact norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _))
    have hκ : 0 < Nat.ceil g := Nat.ceil_pos.mpr hg
    refine ⟨Nat.ceil g, Nat.le_ceil g, ?_, ?_⟩
    · have h2 : ((Nat.ceil g : ℕ) : ℝ) < g + 1 := Nat.ceil_lt_add_one hg.le
      have h3 : (1:ℝ) ≤ M := le_trans (by exact_mod_cast hN) hNM
      linarith
    · have hsum : (∑ i, z i ^ Nat.ceil g) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [hzero i]
        exact zero_pow hκ.ne'
      rw [hsum, norm_zero, hR, zero_pow hκ.ne', mul_zero]
  · have hRpos : 0 < ‖z ⟨0, hN⟩‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hR)
    have hNR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
    set s : ℕ := Nat.ceil g with hsdef
    have hs : 0 < s := Nat.ceil_pos.mpr hg
    have hsR : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs
    set w : Fin N → ℂ := fun i => z i / ((‖z ⟨0, hN⟩‖ : ℝ) : ℂ) with hwdef
    have hwz : ∀ i, ‖w i‖ ≤ 1 := by
      intro i
      have h1 : ‖z i‖ ≤ ‖z ⟨0, hN⟩‖ := hz (Fin.zero_le i)
      rw [hwdef]
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
      rw [div_le_one hRpos]
      exact h1
    have hw1 : ∃ i, ‖w i‖ = 1 := by
      refine ⟨⟨0, hN⟩, ?_⟩
      rw [hwdef]
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
      exact div_self hRpos.ne'
    have hρ : 0 < (s:ℝ) / ((s:ℝ) + (N:ℝ)) := by positivity
    have hδ : 0 < (N:ℝ) / ((s:ℝ) + (N:ℝ)) := by positivity
    have hρδ : (s:ℝ) / ((s:ℝ) + (N:ℝ)) + (N:ℝ) / ((s:ℝ) + (N:ℝ)) ≤ 1 := by
      rw [← add_div, div_le_one (by positivity)]
    obtain ⟨j, hj⟩ := turan_shift_core hN w hwz hw1 hρ hδ hρδ (s - 1)
    have hexp : s - 1 + 1 + j.val = s + j.val := by omega
    rw [hexp] at hj
    refine ⟨s + j.val, ?_, ?_, ?_⟩
    · have h1 := Nat.le_ceil g
      have h2 : ((s:ℕ):ℝ) ≤ ((s + j.val : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_right s j.val
      linarith
    · have h2g : (s:ℝ) - 1 ≤ g := by
        have h := Nat.ceil_lt_add_one (a := g) hg.le
        have h3 : (s:ℝ) < g + 1 := by rw [hsdef]; exact_mod_cast h
        linarith
      have h3j : ((j.val : ℕ) : ℝ) ≤ (N:ℝ) - 1 := by
        have h4 : j.val < N := j.isLt
        have h5 : (j.val : ℝ) + 1 ≤ (N:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h4
        linarith
      have h4 : ((s + j.val : ℕ) : ℝ) = (s:ℝ) + (j.val : ℝ) := by push_cast; try ring
      rw [h4]
      linarith
    · have hsum : (∑ i, w i ^ (s + j.val))
          = (∑ i, z i ^ (s + j.val)) / ((‖z ⟨0, hN⟩‖ : ℝ) : ℂ) ^ (s + j.val) := by
        rw [hwdef]
        simp only [div_pow]
        rw [Finset.sum_div]
      have hnorm : ‖∑ i, w i ^ (s + j.val)‖
          = ‖∑ i, z i ^ (s + j.val)‖ / ‖z ⟨0, hN⟩‖ ^ (s + j.val) := by
        rw [hsum, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
      rw [hnorm] at hj
      have hRk : 0 < ‖z ⟨0, hN⟩‖ ^ (s + j.val) := pow_pos hRpos _
      have harith := arith_main hN hg hNM
      have harith' : (M / (23 * (g + M))) ^ M
          ≤ ((s:ℝ) / ((s:ℝ) + (N:ℝ))) ^ (s - 1)
              * (((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N) / 2 ^ (3 * N - 1) := by
        refine harith.trans (le_of_eq ?_)
        ring
      have h2 : ((s:ℝ) / ((s:ℝ) + (N:ℝ))) ^ (s - 1)
          * (((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N) / 2 ^ (3 * N - 1) * ‖z ⟨0, hN⟩‖ ^ (s + j.val)
          ≤ ‖∑ i, z i ^ (s + j.val)‖ := by
        have h5 := (le_div_iff₀ hRk).mp hj
        linarith
      calc (M / (23 * (g + M))) ^ M * ‖z ⟨0, hN⟩‖ ^ (s + j.val)
          ≤ ((s:ℝ) / ((s:ℝ) + (N:ℝ))) ^ (s - 1)
              * (((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N) / 2 ^ (3 * N - 1) * ‖z ⟨0, hN⟩‖ ^ (s + j.val) := by
            apply mul_le_mul_of_nonneg_right harith' (by positivity)
        _ ≤ ‖∑ i, z i ^ (s + j.val)‖ := h2



end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
private theorem knapowski_sections3to6_824 :
    let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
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
              primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ'.im|)) := by
  intro primePowSum1129
  exact knapowski_sections3to6_of_split1129
    LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129.principal_zero_free1129
    leaf_turan_second_main1129 leaf_knapowski_display36_1129 leaf_knapowski_display41_42_1129
    leaf_knapowski_display51_far_1129 leaf_knapowski_lemma_iii_near_1129


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
private theorem primePow_fiber_sum_le1129 (p : ℕ) (hp : 2 ≤ p) (L : ℝ) (hL : 0 < L)
    (T : Finset ℕ) (hT : ∀ n ∈ T, L ≤ (n : ℝ) ∧ ∃ j : ℕ, n = p ^ j) : ∑ n ∈ T, 1 / (n : ℝ) ≤ 2 / L := by
  classical
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hex : ∃ j : ℕ, L ≤ (p : ℝ) ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt L hp1
    exact ⟨j, hj.le⟩
  set j0 := Nat.find hex with hj0
  have hj0L : L ≤ (p : ℝ) ^ j0 := Nat.find_spec hex
  have hsub : T ⊆ (Finset.range (T.sup id + 1)).image (fun i => p ^ (j0 + i)) := by
    intro n hn
    obtain ⟨hLn, j, rfl⟩ := hT n hn
    have hj : j0 ≤ j := Nat.find_min' hex (by exact_mod_cast hLn)
    have h1 : j < p ^ j := Nat.lt_pow_self hp
    have h2 : p ^ j ≤ T.sup id := Finset.le_sup (f := id) hn
    rw [Finset.mem_image]
    refine ⟨j - j0, Finset.mem_range.mpr (by omega), ?_⟩
    congr 1; omega
  have hinj : ∀ x ∈ Finset.range (T.sup id + 1), ∀ y ∈ Finset.range (T.sup id + 1),
      p ^ (j0 + x) = p ^ (j0 + y) → x = y := by
    intro x _ y _ h
    have := Nat.pow_right_injective hp h
    omega
  calc ∑ n ∈ T, 1 / (n : ℝ)
      ≤ ∑ n ∈ (Finset.range (T.sup id + 1)).image (fun i => p ^ (j0 + i)), 1 / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ i ∈ Finset.range (T.sup id + 1), 1 / ((p ^ (j0 + i) : ℕ) : ℝ) :=
        Finset.sum_image hinj
    _ ≤ ∑ i ∈ Finset.range (T.sup id + 1), 1 / L * (1 / 2 : ℝ) ^ i := by
        apply Finset.sum_le_sum
        intro i _
        have h2i : (2 : ℝ) ^ i ≤ (p : ℝ) ^ i := pow_le_pow_left₀ (by norm_num) hp2 i
        have h2pos : (0 : ℝ) < 2 ^ i := by positivity
        have e : ((p ^ (j0 + i) : ℕ) : ℝ) = (p : ℝ) ^ j0 * (p : ℝ) ^ i := by
          push_cast; rw [pow_add]
        have h3 : L * 2 ^ i ≤ (p : ℝ) ^ j0 * (p : ℝ) ^ i :=
          mul_le_mul hj0L h2i h2pos.le (by positivity)
        rw [e, one_div_pow, one_div_mul_one_div]
        exact one_div_le_one_div_of_le (by positivity) h3
    _ = 1 / L * ∑ i ∈ Finset.range (T.sup id + 1), (1 / 2 : ℝ) ^ i := by
        rw [Finset.mul_sum]
    _ ≤ 1 / L * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = 2 / L := by ring


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
private theorem sum_inv_sq_le1129 (N : ℕ) (hN : 1 ≤ N) : ∑ p ∈ Finset.Icc 2 N, 1 / (p : ℝ) ^ 2 ≤ 1 - 1 / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h : 1 / (((n + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ hn0.ne' (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129

namespace LeanLab.Ricci1937
open Real Finset
private theorem ricci_div_le_factorization_factorial (n p : ℕ) (hp : p.Prime) : n / p ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (b := Nat.log p n + 2) (by omega)]
  have hmem : 1 ∈ Ico 1 (Nat.log p n + 2) := by simp
  simpa using single_le_sum (fun i _ => Nat.zero_le (n / p ^ i)) hmem


end LeanLab.Ricci1937

namespace LeanLab.Ricci1937
open Real Finset
private theorem ricci_log_factorial (n : ℕ) : Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization] at hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hprime).mp
      (Nat.dvd_of_mem_primeFactors hp), hprime⟩
  · intro p _
    simp


end LeanLab.Ricci1937

namespace LeanLab.Ricci1937
open Real Finset
private theorem ricci_sum_log_div_primes_le (n : ℕ) (hn : 1 ≤ n) : ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ Real.log n + Real.log 4 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hterm : ∀ p ∈ Nat.primesLE n,
      ((n : ℝ) / p - 1) * Real.log p ≤
        (n.factorial.factorization p : ℝ) * Real.log p := by
    intro p hp
    have hprime := Nat.mem_primesLE.mp hp |>.2
    have hppos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hfloor : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have h := Nat.lt_div_mul_add (a := n) hprime.pos
      have hR : (n : ℝ) < ((n / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
      rw [sub_le_iff_le_add, div_le_iff₀ hppos]
      nlinarith
    have hfac : ((n / p : ℕ) : ℝ) ≤ (n.factorial.factorization p : ℝ) := by
      exact_mod_cast ricci_div_le_factorization_factorial n p hprime
    exact mul_le_mul_of_nonneg_right (hfloor.trans hfac)
      (Real.log_nonneg (by exact_mod_cast hprime.one_le))
  have hlower := sum_le_sum hterm
  rw [← ricci_log_factorial] at hlower
  have hleft : (∑ p ∈ Nat.primesLE n, ((n : ℝ) / p - 1) * Real.log p) =
      n * (∑ p ∈ Nat.primesLE n, Real.log p / p) - ∑ p ∈ Nat.primesLE n, Real.log p := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    ring
  rw [hleft] at hlower
  have hupper : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < n.factorial)
      (show (n.factorial : ℝ) ≤ (n : ℝ) ^ n by exact_mod_cast Nat.factorial_le_pow n)
    simpa only [Real.log_pow] using h
  have htheta := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at htheta
  nlinarith


end LeanLab.Ricci1937

namespace LeanLab.Ricci1937
open Real Finset
private theorem ricci_largePrime_reciprocal_sum_le (n : ℕ) (hn : 2 ≤ n)
    (S : Finset ℕ) (hS : S ⊆ Nat.primesLE n) {α : ℝ} (hα : 0 < α)
    (hlog : ∀ p ∈ S, α * Real.log n ≤ Real.log p) : ∑ p ∈ S, (1 : ℝ) / p ≤ (Real.log n + Real.log 4) / (α * Real.log n) := by
  have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  apply (le_div_iff₀ (mul_pos hα hln)).mpr
  calc
    (∑ p ∈ S, (1 : ℝ) / p) * (α * Real.log n) =
        ∑ p ∈ S, α * Real.log n / p := by rw [sum_mul]; congr 1; ext p; ring
    _ ≤ ∑ p ∈ S, Real.log p / p := by
      apply sum_le_sum
      intro p hp
      exact div_le_div_of_nonneg_right (hlog p hp) (Nat.cast_nonneg p)
    _ ≤ ∑ p ∈ Nat.primesLE n, Real.log p / p := by
      apply sum_le_sum_of_subset_of_nonneg hS
      intro p hp _
      have hprime := Nat.mem_primesLE.mp hp |>.2
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_le)) (Nat.cast_nonneg _)
    _ ≤ Real.log n + Real.log 4 := ricci_sum_log_div_primes_le n (by omega)


end LeanLab.Ricci1937

namespace LeanLab.Ricci1937
open Real Finset
private theorem ricci_prime_block_reciprocals (n : ℕ) (hn : 4 ≤ n)
    (S : Finset ℕ) (hS : S ⊆ Nat.primesLE n) {α : ℝ} (hα : 0 < α)
    (hsize : ∀ p ∈ S, (n : ℝ) ^ α ≤ p) : ∑ p ∈ S, (1 : ℝ) / p ≤ 2 / α := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog : ∀ p ∈ S, α * Real.log n ≤ Real.log p := by
    intro p hp
    have h := Real.log_le_log (Real.rpow_pos_of_pos hnpos α) (hsize p hp)
    rw [Real.log_rpow hnpos] at h
    exact h
  have h := ricci_largePrime_reciprocal_sum_le n (by omega) S hS hα hlog
  apply h.trans
  rw [div_le_div_iff₀ (mul_pos hα hln) hα]
  have hln4 : Real.log 4 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  nlinarith


end LeanLab.Ricci1937

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
private theorem knapowski_c35_1129 : ∀ a b : ℝ, 6 ≤ a → a ≤ b →
    ∃ C K : ℝ, 0 < C ∧ ∀ X : ℝ, K ≤ X →
      ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow, 1 / (n : ℝ) ≤ C := by
  classical
  intro a b ha hab
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  refine ⟨2 * b / a + 2, 4, by positivity, ?_⟩
  intro X hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hX1 : (1 : ℝ) ≤ X := by linarith
  set N := ⌊X ^ b⌋₊ with hNdef
  set S := (Finset.Icc ⌈X ^ a⌉₊ N).filter IsPrimePow with hS
  have hXb0 : 0 ≤ X ^ b := Real.rpow_nonneg hX0.le _
  have hN4 : 4 ≤ N := by
    apply Nat.le_floor
    have : X ^ (1 : ℝ) ≤ X ^ b := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    rw [Real.rpow_one] at this
    push_cast; linarith
  have hNX : (N : ℝ) ≤ X ^ b := Nat.floor_le hXb0
  -- the primes
  have hprimes : ∑ p ∈ S.filter Nat.Prime, (1 : ℝ) / p ≤ 2 / (a / b) := by
    apply LeanLab.Ricci1937.ricci_prime_block_reciprocals N hN4 _ _ (div_pos ha0 hb0)
    · intro p hp
      rw [Finset.mem_filter, hS, Finset.mem_filter, Finset.mem_Icc] at hp
      have h1 : X ^ a ≤ (p : ℝ) := Nat.ceil_le.mp hp.1.1.1
      have h2 : (N : ℝ) ^ (a / b) ≤ (X ^ b) ^ (a / b) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hNX (by positivity)
      rw [← Real.rpow_mul hX0.le, mul_div_cancel₀ a hb0.ne'] at h2
      linarith
    · intro p hp
      rw [Finset.mem_filter, hS, Finset.mem_filter, Finset.mem_Icc] at hp
      exact Nat.mem_primesLE.mpr ⟨hp.1.1.2, hp.2⟩
  -- the higher prime powers
  set T := S.filter (fun n => ¬ Nat.Prime n) with hT
  have hmaps : ∀ n ∈ T, n.minFac ∈ Finset.Icc 2 N := by
    intro n hn
    rw [hT, Finset.mem_filter, hS, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨⟨_, hnN⟩, hpp⟩, _⟩ := hn
    have h1 : n ≠ 1 := hpp.ne_one
    rw [Finset.mem_Icc]
    exact ⟨(Nat.minFac_prime h1).two_le, (Nat.minFac_le hpp.pos).trans hnN⟩
  have hfib : ∀ p ∈ Finset.Icc 2 N,
      ∑ n ∈ T.filter (fun n => n.minFac = p), 1 / (n : ℝ) ≤ 2 / (p : ℝ) ^ 2 := by
    intro p hp
    rw [Finset.mem_Icc] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    apply primePow_fiber_sum_le1129 p hp.1 ((p : ℝ) ^ 2) (by positivity)
    intro n hn
    rw [Finset.mem_filter, hT, Finset.mem_filter, hS, Finset.mem_filter] at hn
    obtain ⟨⟨⟨_, hpp⟩, hnp⟩, hmf⟩ := hn
    obtain ⟨q, k, hq, hk, rfl⟩ := hpp
    have hq' : Nat.Prime q := Nat.prime_iff.mpr hq
    rw [hq'.pow_minFac hk.ne'] at hmf
    subst hmf
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · have : k = 1 := by omega
        subst this
        exact absurd (by simpa using hq') hnp
      · exact h
    refine ⟨?_, k, rfl⟩
    have : q ^ 2 ≤ q ^ k := Nat.pow_le_pow_right hq'.pos hk2
    exact_mod_cast this
  have hhigher : ∑ n ∈ T, 1 / (n : ℝ) ≤ 2 := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    calc ∑ n ∈ T, 1 / (n : ℝ)
        = ∑ p ∈ Finset.Icc 2 N, ∑ n ∈ T.filter (fun n => n.minFac = p), 1 / (n : ℝ) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ p ∈ Finset.Icc 2 N, 2 / (p : ℝ) ^ 2 := Finset.sum_le_sum hfib
      _ = 2 * ∑ p ∈ Finset.Icc 2 N, 1 / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; congr 1; ext p; ring
      _ ≤ 2 * (1 - 1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_le1129 N (by omega)) (by norm_num)
      _ ≤ 2 := by
          have : 0 < 1 / (N : ℝ) := by positivity
          linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not S Nat.Prime (fun n => 1 / (n : ℝ))
  have e : 2 / (a / b) = 2 * b / a := by field_simp
  rw [← hsplit]
  linarith


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
private theorem two_mul_card_primeFactors_le1129 (m : ℕ) (hm : m ≠ 0) : 2 * m.primeFactors.card ≤ m := by
  have h1 : 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2 : ∏ p ∈ m.primeFactors, p ≤ m :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)
  have h3 : ∀ c : ℕ, 2 * c ≤ 2 ^ c := by
    intro c
    cases c with
    | zero => simp
    | succ k =>
      have := Nat.lt_two_pow_self (n := k)
      rw [pow_succ]; omega
  exact (h3 _).trans (h1.trans h2)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open scoped Classical in
private theorem knapowski_ramified1129 : ∀ a : ℝ, 6 ≤ a → ∃ K : ℝ,
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (b X : ℝ),
      K ≤ (m : ℝ) → (m : ℝ) ≤ X →
      ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
          (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 0),
        1 / (n : ℝ) ≤ X ^ (-5 : ℝ) := by
  intro a ha
  refine ⟨1, ?_⟩
  intro m hm0 χ₁ b X hK hX
  have hm : m ≠ 0 := NeZero.ne m
  have hX1 : (1 : ℝ) ≤ X := hK.trans hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hL : 0 < X ^ a := Real.rpow_pos_of_pos hX0 _
  set S := (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 0) with hS
  have hmaps : ∀ n ∈ S, n.minFac ∈ m.primeFactors := by
    intro n hn
    rw [hS, Finset.mem_filter] at hn
    obtain ⟨_, hpp, hχ⟩ := hn
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    have hp' : Nat.Prime p := Nat.prime_iff.mpr hp
    rw [hp'.pow_minFac hk.ne']
    have hnu : ¬ IsUnit (((p ^ k : ℕ) : ℕ) : ZMod m) := by
      intro hu
      exact (hu.map χ₁).ne_zero hχ
    rw [ZMod.isUnit_iff_coprime] at hnu
    have hnc : ¬ Nat.Coprime p m := fun h => hnu (Nat.Coprime.pow_left k h)
    rw [hp'.coprime_iff_not_dvd, not_not] at hnc
    exact Nat.mem_primeFactors.mpr ⟨hp', hnc, hm⟩
  have hfib : ∀ p ∈ m.primeFactors,
      ∑ n ∈ S.filter (fun n => n.minFac = p), 1 / (n : ℝ) ≤ 2 / X ^ a := by
    intro p hp
    have hp' : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    apply primePow_fiber_sum_le1129 p hp'.two_le (X ^ a) hL
    intro n hn
    rw [Finset.mem_filter, hS, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨⟨hlo, _⟩, hpp, _⟩, hmf⟩ := hn
    refine ⟨Nat.ceil_le.mp hlo, ?_⟩
    obtain ⟨q, k, hq, hk, rfl⟩ := hpp
    have hq' : Nat.Prime q := Nat.prime_iff.mpr hq
    rw [hq'.pow_minFac hk.ne'] at hmf
    exact ⟨k, by rw [hmf]⟩
  have hcard : (2 : ℝ) * (m.primeFactors.card : ℝ) ≤ X := by
    have : ((2 * m.primeFactors.card : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast two_mul_card_primeFactors_le1129 m hm
    push_cast at this
    linarith
  calc ∑ n ∈ S, 1 / (n : ℝ)
      = ∑ p ∈ m.primeFactors, ∑ n ∈ S.filter (fun n => n.minFac = p), 1 / (n : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ _p ∈ m.primeFactors, 2 / X ^ a := Finset.sum_le_sum hfib
    _ = (2 * (m.primeFactors.card : ℝ)) / X ^ a := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ X / X ^ a := div_le_div_of_nonneg_right hcard hL.le
    _ = X ^ (1 - a) := by
        rw [Real.rpow_sub hX0, Real.rpow_one]
    _ ≤ X ^ (-5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
private theorem display71_dichotomy1129 {δ b X E : ℝ} (hδ : 0 ≤ δ) (hX : 1 ≤ X) : E < b * δ * Real.log X ∨
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ X ^ b → 1 - (n : ℝ) ^ (-δ) ≤ E := by
  by_cases h : E < b * δ * Real.log X
  · exact Or.inl h
  · right
    intro n hn hnX
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hX0 : (0 : ℝ) < X := by linarith
    have h1 : Real.log n ≤ b * Real.log X := by
      have := Real.log_le_log hn0 hnX
      rwa [Real.log_rpow hX0] at this
    have h2 : (n : ℝ) ^ (-δ) = Real.exp (Real.log n * (-δ)) :=
      Real.rpow_def_of_pos hn0 _
    have h3 : Real.log n * (-δ) + 1 ≤ Real.exp (Real.log n * (-δ)) :=
      Real.add_one_le_exp _
    have h4 : Real.log n * δ ≤ b * Real.log X * δ :=
      mul_le_mul_of_nonneg_right h1 hδ
    rw [h2]
    nlinarith [not_lt.mp h]



end LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
private theorem exp_shift1129 {c c₈ lam D : ℝ} (hc₈ : 0 < c₈) (hlam : c₈ ≤ lam) (hD : 1 ≤ D) : Real.exp (-((c + Real.log D / c₈) * lam)) * D ≤ Real.exp (-(c * lam)) := by
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD
  have h1 : Real.log D ≤ Real.log D / c₈ * lam := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₈]; nlinarith
  have h2 : Real.exp (-((c + Real.log D / c₈) * lam)) =
      Real.exp (-(c * lam)) * Real.exp (-(Real.log D / c₈ * lam)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (-(Real.log D / c₈ * lam)) ≤ D⁻¹ := by
    have h : Real.exp (-(Real.log D / c₈ * lam)) ≤ Real.exp (-Real.log D) :=
      Real.exp_le_exp.mpr (by linarith)
    have h' : Real.exp (-Real.log D) = D⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (by linarith)]
    linarith
  have hD0 : 0 < D := by linarith
  rw [h2]
  calc Real.exp (-(c * lam)) * Real.exp (-(Real.log D / c₈ * lam)) * D
      ≤ Real.exp (-(c * lam)) * D⁻¹ * D := by gcongr
    _ = Real.exp (-(c * lam)) := by field_simp


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open scoped Classical
private theorem display72_of_pieces1129
    (hM : (∀ a b : ℝ, 6 ≤ a → a ≤ b →
    ∃ C K : ℝ, 0 < C ∧ ∀ X : ℝ, K ≤ X →
      ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow, 1 / (n : ℝ) ≤ C))
    (hZ : (∀ a : ℝ, 6 ≤ a → ∃ K : ℝ,
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (b X : ℝ),
      K ≤ (m : ℝ) → (m : ℝ) ≤ X →
      ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
          (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 0),
        1 / (n : ℝ) ≤ X ^ (-5 : ℝ))) :
    let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
    let posPrimePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 1),
    1 / (n : ℝ));
    let Display72_1129 : Prop := (∀ c₈ a b c : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c →
    ∃ c₆ c₇ c₃₆ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧ 0 < c₃₆ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c * lam)) < primePowSum1129 χ₁ (1 - β₁) a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X ∨
            Real.exp (-(c₃₆ * lam)) < posPrimePowSum1129 χ₁ a b X);
    Display72_1129 := by
  intro primePowSum1129 posPrimePowSum1129 Display72_1129
  classical
  intro c₈ a b c hc₈ ha hab hc
  obtain ⟨C, K₁, hC, hM⟩ := hM a b ha hab
  obtain ⟨K₂, hZ⟩ := hZ a ha
  obtain ⟨c₅, hc₅, hpage⟩ := page_real_zero_lower1129
  have hb : 0 < b := by linarith
  have hD1 : (1 : ℝ) ≤ 4 * C + 4 := by linarith
  have hL1 : 0 ≤ Real.log (4 * C + 4) / c₈ := div_nonneg (Real.log_nonneg hD1) hc₈.le
  have hL2 : 0 ≤ Real.log 4 / c₈ := div_nonneg (Real.log_nonneg (by norm_num)) hc₈.le
  refine ⟨min (c₅ / 4) (1 / b), c + Real.log (4 * C + 4) / c₈, c + Real.log 4 / c₈,
    max (max K₁ K₂) 3, lt_min (by positivity) (by positivity), by linarith, by linarith, ?_⟩
  intro m hm0 χ₁ β₁ hK hβ1 hχ₁ hq hz X lam hX hlam hs
  have hK₁ : K₁ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans (hK.trans hX)
  have hK₂ : K₂ ≤ (m : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hm3 : (3 : ℝ) ≤ m := (le_max_right _ _).trans hK
  have hX3 : (3 : ℝ) ≤ X := hm3.trans hX
  have hX0 : 0 < X := by linarith
  have hlam0 : 0 < lam := lt_of_lt_of_le hc₈ hlam
  have hδ : 0 < 1 - β₁ := by linarith
  have hlogX : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]; linarith [Real.exp_one_lt_d9]
  set E : ℝ := Real.exp (-((c + Real.log (4 * C + 4) / c₈) * lam)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hEc : E ≤ Real.exp (-(c * lam)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hEC : E * C ≤ Real.exp (-(c * lam)) / 4 := by
    have := exp_shift1129 (c := c) hc₈ hlam hD1
    rw [← hE] at this
    nlinarith
  have h36 : Real.exp (-((c + Real.log 4 / c₈) * lam)) ≤ Real.exp (-(c * lam)) / 4 := by
    have := exp_shift1129 (c := c) (D := 4) hc₈ hlam (by norm_num)
    linarith
  rcases display71_dichotomy1129 (δ := 1 - β₁) (b := b) (X := X) (E := E) hδ.le
    (by linarith) with h71 | h71
  · left
    have h1 : 1 / b * E < (1 - β₁) * Real.log X := by
      rw [one_div, inv_mul_lt_iff₀ hb]; linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) hE0.le) h1
  · -- the pointwise bound and the three sums
    have hpt : ∀ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
        (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-(1 - β₁))) / (n : ℝ) ≤
          2 * (if χ₁ ((n : ℕ) : ZMod m) = 1 then 1 / (n : ℝ) else 0) + E * (1 / (n : ℝ)) +
            (if χ₁ ((n : ℕ) : ZMod m) = 0 then 1 / (n : ℝ) else 0) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hn1 : 1 ≤ n := hn.2.pos
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hnX : (n : ℝ) ≤ X ^ b :=
        (Nat.le_floor_iff (Real.rpow_nonneg hX0.le _)).mp hn.1.2
      have hy0 : 0 < (n : ℝ) ^ (-(1 - β₁)) := Real.rpow_pos_of_pos hn0 _
      have hy1 : (n : ℝ) ^ (-(1 - β₁)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by linarith)
      have hyE : 1 - (n : ℝ) ^ (-(1 - β₁)) ≤ E := h71 n hn1 hnX
      have hin : 0 < 1 / (n : ℝ) := by positivity
      by_cases hu : IsUnit ((n : ℕ) : ZMod m)
      · have h2 : χ₁ ((n : ℕ) : ZMod m) * χ₁ ((n : ℕ) : ZMod m) = 1 := by
          rw [← MulChar.mul_apply, hq, MulChar.one_apply hu]
        rcases mul_self_eq_one_iff.mp h2 with h | h
        · rw [h]; simp only [Complex.one_re, ite_true, one_ne_zero, ite_false]
          have e : (1 + 1 * (n : ℝ) ^ (-(1 - β₁))) / (n : ℝ) =
              (1 + (n : ℝ) ^ (-(1 - β₁))) * (1 / (n : ℝ)) := by ring
          have := mul_le_mul_of_nonneg_right (show 1 + (n : ℝ) ^ (-(1 - β₁)) ≤ 2 by linarith)
            hin.le
          rw [e]; linarith [mul_pos hE0 hin]
        · rw [h]
          have e1 : ¬ ((-1 : ℂ) = 1) := by norm_num
          have e0 : ¬ ((-1 : ℂ) = 0) := by norm_num
          simp only [Complex.neg_re, Complex.one_re, e1, e0, ite_false]
          have e : (1 + -1 * (n : ℝ) ^ (-(1 - β₁))) / (n : ℝ) =
              (1 - (n : ℝ) ^ (-(1 - β₁))) * (1 / (n : ℝ)) := by ring
          have := mul_le_mul_of_nonneg_right hyE hin.le
          rw [e]; linarith
      · rw [MulChar.map_nonunit χ₁ hu]
        simp only [Complex.zero_re, zero_ne_one, ite_true, ite_false, zero_mul, add_zero]
        linarith [mul_pos hE0 hin]
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_filter, Finset.filter_filter] at hsum
    have hpos : ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
        (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 1), 1 / (n : ℝ) =
        posPrimePowSum1129 χ₁ a b X := by
      unfold posPrimePowSum1129; congr!
    have hzero := hZ m hm0 χ₁ b X hK₂ hX
    have hzero' : ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
        (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 0), 1 / (n : ℝ) ≤ X ^ (-5 : ℝ) := by
      convert hzero using 2
    have hMX := hM X hK₁
    have hmain : Real.exp (-(c * lam)) <
        2 * posPrimePowSum1129 χ₁ a b X + E * C + X ^ (-5 : ℝ) := by
      have h1 : primePowSum1129 χ₁ (1 - β₁) a b X ≤ _ := hsum
      rw [hpos] at h1
      nlinarith [mul_le_mul_of_nonneg_left hMX hE0.le]
    by_cases hz4 : X ^ (-5 : ℝ) ≤ Real.exp (-(c * lam)) / 4
    · right; linarith
    · left
      have hm0' : (0 : ℝ) < m := by linarith
      have h1 : c₅ / X ≤ 1 - β₁ :=
        (div_le_div_of_nonneg_left hc₅.le hm0' hX).trans (hpage m hm0 χ₁ β₁ hχ₁ hβ1 hz)
      have h2 : X ^ (-5 : ℝ) ≤ 1 / X := by
        have := Real.rpow_le_rpow_of_exponent_le (x := X) (by linarith)
          (show (-5 : ℝ) ≤ -1 by norm_num)
        rwa [Real.rpow_neg_one, ← one_div] at this
      have h3 : c₅ / 4 * Real.exp (-(c * lam)) < c₅ / X := by
        rw [div_eq_mul_one_div c₅ X]; nlinarith
      have h4 : (1 - β₁) ≤ (1 - β₁) * Real.log X := le_mul_of_one_le_right hδ.le hlogX
      calc min (c₅ / 4) (1 / b) * E ≤ c₅ / 4 * E :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hE0.le
        _ ≤ c₅ / 4 * Real.exp (-(c * lam)) := mul_le_mul_of_nonneg_left hEc (by positivity)
        _ < c₅ / X := h3
        _ ≤ (1 - β₁) * Real.log X := h1.trans h4


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
private theorem knapowski_sections7to8_of_pieces1129
    (hM : (∀ a b : ℝ, 6 ≤ a → a ≤ b →
    ∃ C K : ℝ, 0 < C ∧ ∀ X : ℝ, K ≤ X →
      ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow, 1 / (n : ℝ) ≤ C))
    (hZ : (∀ a : ℝ, 6 ≤ a → ∃ K : ℝ,
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (b X : ℝ),
      K ≤ (m : ℝ) → (m : ℝ) ≤ X →
      ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
          (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 0),
        1 / (n : ℝ) ≤ X ^ (-5 : ℝ)))
    (h21 : (let posPrimePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 1),
    1 / (n : ℝ));
∀ c₈ a b c₃₆ : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c₃₆ →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c₃₆ * lam)) < posPrimePowSum1129 χ₁ a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X)) :
    let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
    let posPrimePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 1),
    1 / (n : ℝ));
    let Display72_1129 : Prop := (∀ c₈ a b c : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c →
    ∃ c₆ c₇ c₃₆ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧ 0 < c₃₆ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c * lam)) < primePowSum1129 χ₁ (1 - β₁) a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X ∨
            Real.exp (-(c₃₆ * lam)) < posPrimePowSum1129 χ₁ a b X);
    ∀ c₈ a b c : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c * lam)) < primePowSum1129 χ₁ (1 - β₁) a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X := by
  intro primePowSum1129 posPrimePowSum1129 Display72_1129
  have h72 : Display72_1129 := display72_of_pieces1129 hM hZ
  intro c₈ a b c hc₈ ha hab hc
  obtain ⟨d₆, d₇, c₃₆, K₁, hd₆, hd₇, hc₃₆, hA⟩ := h72 c₈ a b c hc₈ ha hab hc
  obtain ⟨e₆, e₇, K₂, he₆, he₇, hB⟩ := h21 c₈ a b c₃₆ hc₈ ha hab hc₃₆
  refine ⟨min d₆ e₆, max d₇ e₇, max K₁ K₂, lt_min hd₆ he₆,
    lt_of_lt_of_le hd₇ (le_max_left _ _), ?_⟩
  intro m hm0 χ₁ β₁ hK hβ1 hχ₁ hq hz X lam hX hlam hs
  have hlam0 : 0 ≤ lam := le_trans hc₈.le hlam
  have key : ∀ g₆ g₇ : ℝ, 0 < g₆ → min d₆ e₆ ≤ g₆ → g₇ ≤ max d₇ e₇ →
      min d₆ e₆ * Real.exp (-(max d₇ e₇ * lam)) ≤ g₆ * Real.exp (-(g₇ * lam)) := by
    intro g₆ g₇ hg₆ h1 h2
    have h3 : Real.exp (-(max d₇ e₇ * lam)) ≤ Real.exp (-(g₇ * lam)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc min d₆ e₆ * Real.exp (-(max d₇ e₇ * lam))
        ≤ g₆ * Real.exp (-(max d₇ e₇ * lam)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ g₆ * Real.exp (-(g₇ * lam)) := mul_le_mul_of_nonneg_left h3 hg₆.le
  rcases hA m hm0 χ₁ β₁ ((le_max_left _ _).trans hK) hβ1 hχ₁ hq hz X lam hX hlam hs
    with h | h
  · exact lt_of_le_of_lt (key d₆ d₇ hd₆ (min_le_left _ _) (le_max_left _ _)) h
  · exact lt_of_le_of_lt (key e₆ e₇ he₆ (min_le_right _ _) (le_max_right _ _))
      (hB m hm0 χ₁ β₁ ((le_max_right _ _).trans hK) hβ1 hχ₁ hq hz X lam hX hlam h)


end LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem knapowski_sections7to8_of_one1129
    (h21 : (let posPrimePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 1),
    1 / (n : ℝ));
∀ c₈ a b c₃₆ : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c₃₆ →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c₃₆ * lam)) < posPrimePowSum1129 χ₁ a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X)) :
    let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
    ∀ c₈ a b c : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c * lam)) < primePowSum1129 χ₁ (1 - β₁) a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X := by
  intro primePowSum1129
  exact (
knapowski_sections7to8_of_pieces1129 knapowski_c35_1129 knapowski_ramified1129 h21


  )

end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem display81_of_leaves1129
    (hM : (let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m)
    (β₁ Y : ℝ), χ₁ * χ₁ = 1 → β₁ < 1 → 0 < Y →
      (((∑' n : ℕ, knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) : ℝ)) : ℂ) =
        1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (2 + (t : ℂ) * Complex.I)))
    (hS : (let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
∀ (m : ℕ) (_ : NeZero m)
    (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ),
    χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 → χ₁.LFunction (β₁ : ℂ) = 0 → 0 < Y →
      1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (2 + (t : ℂ) * Complex.I) =
        (Y : ℂ) ^ ((β₁ : ℂ) - 1) * Complex.Gamma (1 - (β₁ : ℂ)) * χ₁.LFunction 1
          - (Y : ℂ) * riemannZeta ((β₁ : ℂ) - 1) * χ₁.LFunction ((β₁ : ℂ) - 1)
          + 1 / (2 * (π : ℂ)) *
              ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (-1 / 2 + (t : ℂ) * Complex.I)))
    (hB : (let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
∃ C K : ℝ, 0 < C ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 →
      ∀ X : ℝ, (m : ℝ) ≤ X →
        ‖-((X ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * riemannZeta ((β₁ : ℂ) - 1) *
              χ₁.LFunction ((β₁ : ℂ) - 1)
            + 1 / (2 * (π : ℂ)) * ∫ t : ℝ,
                knapMellin1129 χ₁ β₁ (X ^ (-3 / 2 : ℝ)) (-1 / 2 + (t : ℂ) * Complex.I)‖ ≤
          C * X ^ (-1 / 2 : ℝ))) :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    let Display81_1129 : Prop := (∃ C K : ℝ, 0 < C ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → ∀ X : ℝ, (m : ℝ) ≤ X →
        |∑' n : ℕ, knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) -
          (X ^ (-3 / 2 : ℝ)) ^ (β₁ - 1) * Real.Gamma (1 - β₁) * (χ₁.LFunction 1).re| ≤
          C * X ^ (-1 / 2 : ℝ));
    Display81_1129 := by
  intro knapMellin1129 knapA1129 Display81_1129
  obtain ⟨C, K, hC, hB⟩ := hB
  refine ⟨C, max K 1, hC, ?_⟩
  intro m hm0 χ₁ β₁ hK hχ hq hβ hβ1 hz X hX
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one ((le_max_right K 1).trans (hK.trans hX))
  have hY0 : 0 < X ^ (-3 / 2 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have h3 := hM m hm0 χ₁ β₁ (X ^ (-3 / 2 : ℝ)) hq hβ1 hY0
  have h4 := hS m hm0 χ₁ β₁ (X ^ (-3 / 2 : ℝ)) hχ hq hβ hβ1 hz hY0
  have h5 := hB m hm0 χ₁ β₁ ((le_max_left _ _).trans hK) hχ hq hβ hβ1 X hX
  set Sg : ℝ := ∑' n : ℕ, knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) *
    Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) with hSg
  set r : ℝ := (X ^ (-3 / 2 : ℝ)) ^ (β₁ - 1) * Real.Gamma (1 - β₁) with hr
  have hR : ((r : ℝ) : ℂ) * χ₁.LFunction 1 =
      ((X ^ (-3 / 2 : ℝ) : ℝ) : ℂ) ^ ((β₁ : ℂ) - 1) * Complex.Gamma (1 - (β₁ : ℂ)) *
        χ₁.LFunction 1 := by
    rw [hr, Complex.ofReal_mul, Complex.ofReal_cpow hY0.le, ← Complex.Gamma_ofReal]
    push_cast; ring
  have hdiff : ((Sg : ℝ) : ℂ) - ((r : ℝ) : ℂ) * χ₁.LFunction 1 =
      -((X ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * riemannZeta ((β₁ : ℂ) - 1) *
          χ₁.LFunction ((β₁ : ℂ) - 1)
        + 1 / (2 * (π : ℂ)) * ∫ t : ℝ,
            knapMellin1129 χ₁ β₁ (X ^ (-3 / 2 : ℝ)) (-1 / 2 + (t : ℂ) * Complex.I) := by
    rw [h3, h4, hR]; ring
  have hre : (((Sg : ℝ) : ℂ) - ((r : ℝ) : ℂ) * χ₁.LFunction 1).re =
      Sg - r * (χ₁.LFunction 1).re := by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  have hgoal : Sg - (X ^ (-3 / 2 : ℝ)) ^ (β₁ - 1) * Real.Gamma (1 - β₁) *
      (χ₁.LFunction 1).re = Sg - r * (χ₁.LFunction 1).re := by rw [hr]
  rw [hgoal, ← hre]
  calc _ ≤ ‖((Sg : ℝ) : ℂ) - ((r : ℝ) : ℂ) * χ₁.LFunction 1‖ := Complex.abs_re_le_norm _
    _ = _ := by rw [hdiff]
    _ ≤ _ := h5


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem geom_sum_trichotomy_nonneg1129 {r : ℝ} (hr : r = 0 ∨ r = 1 ∨ r = -1) (n : ℕ) : 0 ≤ ∑ i ∈ Finset.range n, r ^ i := by
  rcases hr with h | h | h
  · exact Finset.sum_nonneg fun i _ => by rw [h]; positivity
  · exact Finset.sum_nonneg fun i _ => by rw [h]; positivity
  · rw [h, geom_sum_eq (by norm_num)]
    rcases neg_one_pow_eq_or ℝ n with h' | h' <;> rw [h'] <;> norm_num


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem knapChar_trichotomy1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (hq : χ₁ * χ₁ = 1)
    (x : ZMod m) : χ₁ x = 0 ∨ χ₁ x = 1 ∨ χ₁ x = -1 := by
  by_cases hu : IsUnit x
  · have h2 : χ₁ x * χ₁ x = 1 := by
      rw [← MulChar.mul_apply, hq, MulChar.one_apply hu]
    rcases mul_self_eq_one_iff.mp h2 with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact Or.inl (MulChar.map_nonunit χ₁ hu)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem knapA_nonneg1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (hq : χ₁ * χ₁ = 1)
    (n : ℕ) :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    0 ≤ knapA1129 χ₁ n := by
  intro knapA1129
  have htri := knapChar_trichotomy1129 χ₁ hq
  have hre : ∀ x y : ZMod m, (χ₁ x * χ₁ y).re = (χ₁ x).re * (χ₁ y).re := by
    intro x y
    rcases htri x with h | h | h <;> rcases htri y with h' | h' | h' <;> simp [h, h']
  let f : ArithmeticFunction ℝ :=
    ⟨fun d => if d = 0 then 0 else (χ₁ ((d : ℕ) : ZMod m)).re, by simp⟩
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [f], ?_⟩
    intro a b _
    by_cases ha : a = 0
    · simp [f, ha]
    by_cases hb : b = 0
    · simp [f, hb]
    simp only [f, ArithmeticFunction.coe_mk, mul_eq_zero, ha, hb, or_self, ite_false,
      Nat.cast_mul, map_mul, hre]
  have hfz : (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)).IsMultiplicative :=
    hf.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hA : knapA1129 χ₁ n = (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    unfold knapA1129
    refine Finset.sum_congr rfl fun d hd => ?_
    have : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    simp [f, this]
  rw [hA]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ hfz hn.ne']
  unfold Finsupp.prod
  refine Finset.prod_nonneg fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  show 0 ≤ (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (p ^ n.factorization p)
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hpp]
  have hterm : ∀ i : ℕ, f (p ^ i) = (χ₁ ((p : ℕ) : ZMod m)).re ^ i := by
    intro i
    have hpi : p ^ i ≠ 0 := pow_ne_zero _ hpp.ne_zero
    simp only [f, ArithmeticFunction.coe_mk, hpi, ite_false, Nat.cast_pow, map_pow]
    have hpow : ∀ r : ℝ, ((r : ℂ) ^ i).re = r ^ i := fun r => by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rcases htri ((p : ℕ) : ZMod m) with h | h | h
    · rw [show χ₁ ((p : ℕ) : ZMod m) = ((0 : ℝ) : ℂ) by simp [h], hpow, Complex.ofReal_re]
    · rw [show χ₁ ((p : ℕ) : ZMod m) = ((1 : ℝ) : ℂ) by simp [h], hpow, Complex.ofReal_re]
    · rw [show χ₁ ((p : ℕ) : ZMod m) = ((-1 : ℝ) : ℂ) by simp [h], hpow, Complex.ofReal_re]
  simp only [hterm]
  apply geom_sum_trichotomy_nonneg1129
  rcases htri ((p : ℕ) : ZMod m) with h | h | h <;> simp [h]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem knapA_one1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    knapA1129 χ₁ 1 = 1 := by
  intro knapA1129
  simp [knapA1129]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem knapA_zero1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    knapA1129 χ₁ 0 = 0 := by
  intro knapA1129
  simp [knapA1129]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
open MeasureTheory
open scoped Real
private theorem decay_quintic_tendsto : Tendsto (fun T : ℝ => (1 + |T|) ^ 5 * Real.exp (-((π / 2) * |T|))) atTop (𝓝 0) := by
  have he := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 5 (π / 2) (by positivity)
  have he₂ : Tendsto (fun T : ℝ =>
      (2 : ℝ) ^ 5 * (T ^ (5 : ℝ) * Real.exp (-((π / 2) * T)))) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_mul] using he.const_mul ((2 : ℝ) ^ 5)
  apply squeeze_zero_norm' _ he₂
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg hT0]
  calc
    _ ≤ (2 * T) ^ 5 * Real.exp (-((π / 2) * T)) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _)
        (Real.exp_pos _).le
    _ = _ := by rw [mul_pow, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
private theorem knap_mellin_analytic_off_candidates {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (β Y : ℝ) (hβ : β < 1) (hY : 0 < Y)
    (p : ℂ) (hp : -1 / 2 ≤ p.re) (hp1 : p ≠ 1) (hpβ : p ≠ (β : ℂ))
    (hpβ1 : p ≠ (β : ℂ) - 1) :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    AnalyticAt ℂ (knapMellin1129 χ β Y) p := by
  intro knapMellin1129
  have hsub : Differentiable ℂ (fun z : ℂ => (β : ℂ) - z) := by fun_prop
  have hpow : Differentiable ℂ (fun z : ℂ => (Y : ℂ) ^ ((β : ℂ) - z)) :=
    hsub.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))
  have hshift : AnalyticAt ℂ (fun z : ℂ => z - (β : ℂ)) p := by fun_prop
  let U : Set ℂ := ({z : ℂ | -2 < z.re} ∩ {0}ᶜ) ∩ {-1}ᶜ
  have hopen : IsOpen U := ((isOpen_lt continuous_const Complex.continuous_re).inter
    isOpen_compl_singleton).inter isOpen_compl_singleton
  have hgp : p - (β : ℂ) ∈ U := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change (-2 : ℝ) < (p - (β : ℂ)).re
      simp only [sub_re, ofReal_re]
      linarith
    · exact sub_ne_zero.mpr hpβ
    · intro he
      apply hpβ1
      change p - (β : ℂ) = -1 at he
      linear_combination he
  have hgOn : DifferentiableOn ℂ Complex.Gamma U := by
    intro z hz
    apply (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
    intro n hn
    have hr : -2 < z.re := hz.1.1
    have hnr := congrArg Complex.re hn
    simp only [neg_re, natCast_re] at hnr
    have hn₂ : (n : ℝ) < 2 := by linarith
    have hN : n < 2 := by exact_mod_cast hn₂
    interval_cases n
    · exact hz.1.2 (by simpa using hn)
    · exact hz.2 (by simpa using hn)
  have hG := (hgOn.analyticOnNhd hopen (p - β) hgp).comp
    (f := fun z : ℂ => z - (β : ℂ)) hshift
  exact (((hpow.analyticAt p).mul hG).mul (analyticAt_zeta hp1)).mul
    ((DirichletCharacter.differentiable_LFunction hχ).analyticAt p)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
private theorem knap_mellin_meromorphic {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (hχ : χ ≠ 1) (β Y : ℝ) (hY : 0 < Y) (p : ℂ) :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    MeromorphicAt (knapMellin1129 χ β Y) p := by
  intro knapMellin1129
  have hsub : Differentiable ℂ (fun z : ℂ => (β : ℂ) - z) := by fun_prop
  have hpow : Differentiable ℂ (fun z : ℂ => (Y : ℂ) ^ ((β : ℂ) - z)) :=
    hsub.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))
  have hshift : AnalyticAt ℂ (fun z : ℂ => z - (β : ℂ)) p := by fun_prop
  have hG : MeromorphicAt (fun z : ℂ => Complex.Gamma (z - β)) p :=
    (Meromorphic.Gamma (p - β)).comp_analyticAt (g := fun z : ℂ => z - (β : ℂ)) hshift
  exact (((hpow.analyticAt p).meromorphicAt.mul hG).mul (meromorphicAt_zeta p)).mul
    (((DirichletCharacter.differentiable_LFunction hχ).analyticAt p).meromorphicAt)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
private theorem cpow_continuous (Y β : ℝ) (hY : 0 < Y) : Continuous (fun z : ℂ => (Y : ℂ) ^ ((β : ℂ) - z)) := by
  exact (
Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))


  )

end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
private theorem tendsto_sub_punctured (p : ℂ) : Tendsto (fun z : ℂ => z - p) (𝓝[≠] p) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simpa [sub_ne_zero] using hz


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
private theorem knapowski_mellin_residue_beta {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (β Y : ℝ) (hβ : β < 1) (hY : 0 < Y) :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    Tendsto (fun z : ℂ => (z - (β : ℂ)) * knapMellin1129 χ β Y z) (𝓝[≠] (β : ℂ))
      (𝓝 (riemannZeta (β : ℂ) * χ.LFunction (β : ℂ))) := by
  intro knapMellin1129
  have hp : (β : ℂ) ≠ 1 := by exact_mod_cast hβ.ne
  have hG := tendsto_self_mul_Gamma_nhds_zero.comp (tendsto_sub_punctured β)
  have hZ : Tendsto riemannZeta (𝓝[≠] (β : ℂ)) (𝓝 (riemannZeta (β : ℂ))) :=
    (differentiableAt_riemannZeta hp).continuousAt.continuousWithinAt.tendsto
  have hL : Tendsto χ.LFunction (𝓝[≠] (β : ℂ)) (𝓝 (χ.LFunction (β : ℂ))) :=
    (χ.differentiableAt_LFunction (β : ℂ) (.inl hp)).continuousAt.continuousWithinAt.tendsto
  have hK := (cpow_continuous Y β hY).continuousAt (x := (β : ℂ))
  have h := ((hK.continuousWithinAt.tendsto.mul hG).mul hZ).mul hL
  change Tendsto _ (𝓝[≠] (β : ℂ))
    (𝓝 ((Y : ℂ) ^ ((β : ℂ) - (β : ℂ)) * 1 * riemannZeta (β : ℂ) * χ.LFunction (β : ℂ))) at h
  simp only [sub_self, cpow_zero, mul_one, one_mul] at h
  refine h.congr' <| Eventually.of_forall fun z => ?_
  simp only [Function.comp_apply, knapMellin1129]
  ring


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
private theorem gamma_rec_residue : Tendsto (fun w : ℂ => (w + 1) * Gamma w) (𝓝[≠] (-1)) (𝓝 (-1)) := by
  have htranslate : Tendsto (fun w : ℂ => w + 1) (𝓝[≠] (-1)) (𝓝[≠] 0) := by
    simpa only [sub_neg_eq_add] using tendsto_sub_punctured (-1)
  have hshift := tendsto_self_mul_Gamma_nhds_zero.comp htranslate
  have hden : Tendsto (fun w : ℂ => w) (𝓝[≠] (-1)) (𝓝 (-1)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun w : ℂ => (w + 1) * Gamma (w + 1) / w)
      (𝓝[≠] (-1)) (𝓝 ((1 : ℂ) / -1)) := hshift.div hden (by norm_num)
  rw [show (1 : ℂ) / -1 = -1 by norm_num] at hlim
  have he : ∀ᶠ w : ℂ in 𝓝[≠] (-1), w ≠ 0 :=
    nhdsWithin_le_nhds (compl_singleton_mem_nhds (by norm_num))
  apply hlim.congr'
  filter_upwards [he] with w hw
  rw [Gamma_add_one w hw]
  field_simp


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
private theorem knapowski_mellin_residue_beta_sub_one {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (β Y : ℝ) (hβ : β < 1) (hY : 0 < Y) :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    Tendsto (fun z : ℂ => (z - ((β : ℂ) - 1)) * knapMellin1129 χ β Y z)
      (𝓝[≠] ((β : ℂ) - 1))
      (𝓝 (-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1))) := by
  intro knapMellin1129
  let p : ℂ := (β : ℂ) - 1
  have hp : p ≠ 1 := by
    intro he
    have hr := congrArg Complex.re he
    simp [p] at hr
    linarith
  have htranslate : Tendsto (fun z : ℂ => z - (β : ℂ)) (𝓝[≠] p) (𝓝[≠] (-1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun z : ℂ => z - (β : ℂ)) (𝓝[≠] p) (𝓝 (p - (β : ℂ))) :=
        (tendsto_id.sub_const _).mono_left nhdsWithin_le_nhds
      rw [show p - (β : ℂ) = -1 by dsimp [p]; ring] at h
      exact h
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [mem_compl_iff, mem_singleton_iff] at hz ⊢
      intro he
      apply hz
      dsimp [p]
      linear_combination he
  have hG := gamma_rec_residue.comp htranslate
  have hZ : Tendsto riemannZeta (𝓝[≠] p) (𝓝 (riemannZeta p)) :=
    (differentiableAt_riemannZeta hp).continuousAt.continuousWithinAt.tendsto
  have hL : Tendsto χ.LFunction (𝓝[≠] p) (𝓝 (χ.LFunction p)) :=
    (χ.differentiableAt_LFunction p (.inl hp)).continuousAt.continuousWithinAt.tendsto
  have hK := (cpow_continuous Y β hY).continuousAt (x := p)
  have h := ((hK.continuousWithinAt.tendsto.mul hG).mul hZ).mul hL
  have hpow : (Y : ℂ) ^ ((β : ℂ) - p) = (Y : ℂ) := by
    rw [show (β : ℂ) - p = 1 by dsimp [p]; ring, cpow_one]
  rw [hpow, mul_neg_one] at h
  refine h.congr' ?_
  exact Eventually.of_forall fun z => by simp only [Function.comp_apply, knapMellin1129]; ring



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
private theorem knapowski_mellin_residue_one {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (β Y : ℝ) (hχ : χ ≠ 1) (hβ : β < 1) (hY : 0 < Y) :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    Tendsto (fun z : ℂ => (z - 1) * knapMellin1129 χ β Y z) (𝓝[≠] 1)
      (𝓝 ((Y : ℂ) ^ ((β : ℂ) - 1) * Gamma (1 - (β : ℂ)) * χ.LFunction 1)) := by
  intro knapMellin1129
  have hG : ContinuousAt (fun z : ℂ => Gamma (z - β)) 1 := by
    apply (Complex.continuousAt_Gamma _ ?_).comp (by fun_prop)
    intro n h
    have hr := congrArg Complex.re h
    simp only [sub_re, one_re, ofReal_re, neg_re, natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hL := (χ.differentiableAt_LFunction 1 (.inr hχ)).continuousAt
  have hK := (cpow_continuous Y β hY).continuousAt (x := 1)
  have h := ((hK.continuousWithinAt.tendsto.mul hG.continuousWithinAt.tendsto).mul
    riemannZeta_residue_one).mul hL.continuousWithinAt.tendsto
  refine (show Tendsto (fun z : ℂ => (Y : ℂ) ^ ((β : ℂ) - z) *
      Gamma (z - β) * ((z - 1) * riemannZeta z) * χ.LFunction z)
    (𝓝[≠] 1) _ from by simpa only [mul_one] using h).congr' ?_
  exact Eventually.of_forall fun z => by unfold knapMellin1129; ring



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
private theorem order_ge_neg_one_of_residue {f : ℂ → ℂ} {p c : ℂ}
    (hm : MeromorphicAt f p) (hL : Tendsto (fun z => (z - p) * f z) (𝓝[≠] p) (𝓝 c)) : (-1 : ℤ) ≤ meromorphicOrderAt f p := by
  have hz : MeromorphicAt (fun z : ℂ => z - p) p := (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hord := (tendsto_nhds_iff_meromorphicOrderAt_nonneg (hz.mul hm)).mp ⟨c, hL⟩
  rw [meromorphicOrderAt_mul hz hm, meromorphicOrderAt_id_sub_const] at hord
  by_cases he : meromorphicOrderAt f p = ⊤
  · simp [he]
  · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp he
    rw [← hk] at hord ⊢
    have hi : (0 : ℤ) ≤ 1 + k := by exact_mod_cast hord
    exact_mod_cast (show (-1 : ℤ) ≤ k by omega)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
private theorem knapowski_mellin_finite_contour {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (β Y T : ℝ) (hχ : χ ≠ 1) (hβ₀ : 3 / 4 ≤ β) (hβ₁ : β < 1) (hY : 0 < Y) (hT : 0 < T) :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    RectangleIntegral' (knapMellin1129 χ β Y) ⟨-1 / 2, -T⟩ ⟨2, T⟩ =
      (Y : ℂ) ^ ((β : ℂ) - 1) * Gamma (1 - (β : ℂ)) * χ.LFunction 1 +
        (riemannZeta (β : ℂ) * χ.LFunction (β : ℂ)) +
        (-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1)) := by
  intro knapMellin1129
  classical
  let z : ℂ := ⟨-1 / 2, -T⟩
  let w : ℂ := ⟨2, T⟩
  let F := knapMellin1129 χ β Y
  let R := Rectangle z w
  let P : Finset ℂ := {1, (β : ℂ), (β : ℂ) - 1}
  have hzwRe : z.re ≤ w.re := by norm_num [z, w]
  have hzwIm : z.im ≤ w.im := by dsimp [z, w]; linarith
  have hmem (p : ℂ) : p ∈ P ↔ p = 1 ∨ p = (β : ℂ) ∨ p = ((β : ℂ) - 1) := by
    simp [P]
  have hp_coordinates (p : ℂ) (hp : p ∈ P) : -1 / 2 < p.re ∧ p.re < 2 ∧ p.im = 0 := by
    rcases (hmem p).mp hp with rfl | rfl | rfl
    · norm_num
    · exact ⟨by simp; linarith, by simp; linarith, by simp⟩
    · exact ⟨by simp; linarith, by simp; linarith, by simp⟩
  have hPsub : (P : Set ℂ) ⊆ R := by
    intro p hp
    obtain ⟨hreL, hreR, him⟩ := hp_coordinates p hp
    change p ∈ Rectangle z w
    rw [Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le hzwRe, Set.uIcc_of_le hzwIm]
    simp only [z, w, Set.mem_Icc]
    exact ⟨⟨hreL.le, hreR.le⟩, by rw [him]; constructor <;> linarith⟩
  have hFa (p : ℂ) (hp : p ∈ R) (hnot : p ∉ P) : AnalyticAt ℂ F p := by
    have hre : -1 / 2 ≤ p.re := by
      change p ∈ Rectangle z w at hp
      rw [Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le hzwRe] at hp
      exact hp.1.1
    have hh := fun h : p = 1 ∨ p = (β : ℂ) ∨ p = ((β : ℂ) - 1) => hnot ((hmem p).mpr h)
    exact knap_mellin_analytic_off_candidates χ hχ β Y hβ₁ hY p hre (fun e => hh (.inl e))
      (fun e => hh (.inr (.inl e))) (fun e => hh (.inr (.inr e)))
  have hFmerom : MeromorphicOn F R := fun p _ => knap_mellin_meromorphic χ hχ β Y hY p
  have hFpos (p : ℂ) (hp : p ∈ R) (hn : p ∉ P) : 0 ≤ meromorphicOrderAt F p := by
    have ha := hFa p hp hn
    exact (tendsto_nhds_iff_meromorphicOrderAt_nonneg ha.meromorphicAt).mp
      ⟨F p, ha.continuousAt.continuousWithinAt.tendsto⟩
  have hres₁ := knapowski_mellin_residue_one χ β Y hχ hβ₁ hY
  have hresβ := knapowski_mellin_residue_beta χ β Y hβ₁ hY
  have hresβ₁ := knapowski_mellin_residue_beta_sub_one χ β Y hβ₁ hY
  have hsimple : HasSimplePolesOn F R := by
    intro p hp
    by_cases hPp : p ∈ P
    · rcases (hmem p).mp hPp with rfl | rfl | rfl
      · exact order_ge_neg_one_of_residue (hFmerom _ hp) hres₁
      · exact order_ge_neg_one_of_residue (hFmerom _ hp) hresβ
      · exact order_ge_neg_one_of_residue (hFmerom _ hp) hresβ₁
    · have h01 : ((-1 : ℤ) : WithTop ℤ) ≤ 0 := by exact_mod_cast (by norm_num : (-1 : ℤ) ≤ 0)
      exact h01.trans (hFpos _ hp hPp)
  have hpoles (p : ℂ) (hp : p ∈ R) (hneg : meromorphicOrderAt F p < 0) : p ∈ P := by
    by_contra hnot
    exact (not_lt_of_ge (hFpos p hp hnot)) hneg
  have hborder : Disjoint (RectangleBorder z w) {p | meromorphicOrderAt F p < 0} := by
    rw [Set.disjoint_left]
    intro p hp hneg
    obtain ⟨hreL, hreR, him⟩ :=
      hp_coordinates p (hpoles p (rectangleBorder_subset_rectangle _ _ hp) hneg)
    rcases hp with ((hp | hp) | hp) | hp
    · have hn : p.im = -T := hp.2
      linarith
    · have hn : p.re = -1 / 2 := hp.1
      linarith
    · have hn : p.im = T := hp.2
      linarith
    · have hn : p.re = 2 := hp.1
      linarith
  have hfinite : (R ∩ {p | meromorphicOrderAt F p < 0}).Finite :=
    (P : Set ℂ).toFinite.subset (fun p hp => hpoles p hp.1 hp.2)
  have hS : R ∩ {p | meromorphicOrderAt F p < 0} =
      (P : Set ℂ) ∩ {p | meromorphicOrderAt F p < 0} := by
    ext p
    exact ⟨fun h => ⟨hpoles p h.1 h.2, h.2⟩, fun h => ⟨hPsub h.1, h.2⟩⟩
  change RectangleIntegral' F z w = _
  rw [RectangleIntegral'_eq_sumResiduesIn hzwRe hzwIm hFmerom hborder hfinite hsimple]
  rw [sumResiduesIn_inter_eq_of_set_eq hS (fun p hp hneg =>
    residue_eq_zero_of_not_pole_of_meromorphicAt (hFmerom p (hPsub hp)) (not_lt.mp hneg))]
  rw [sumResiduesIn, Finset.tsum_subtype' P (fun p => residue F p)]
  have hnβ : (β : ℂ) ≠ 1 := by exact_mod_cast hβ₁.ne
  have hn1 : (1 : ℂ) ≠ (β : ℂ) - 1 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hn2 : (β : ℂ) ≠ (β : ℂ) - 1 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have houter : (1 : ℂ) ∉ ({(β : ℂ), (β : ℂ) - 1} : Finset ℂ) := by
    simp [hnβ.symm, hn1]
  have hinner : (β : ℂ) ∉ ({(β : ℂ) - 1} : Finset ℂ) := by simpa only [Finset.mem_singleton] using hn2
  change ∑ p ∈ ({1, (β : ℂ), (β : ℂ) - 1} : Finset ℂ), residue F p = _
  rw [Finset.sum_insert houter, Finset.sum_insert hinner, Finset.sum_singleton]
  dsimp only [F]
  rw [residue_eq_of_tendsto hres₁, residue_eq_of_tendsto hresβ, residue_eq_of_tendsto hresβ₁]
  ring



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
open MeasureTheory
open scoped Real
private theorem vertical_integrable_of_quintic_bound (f : ℝ → ℂ) (hf : Continuous f) (C : ℝ)
    (hC : 0 < C) (hbound : ∀ t : ℝ, 1 ≤ |t| →
      ‖f t‖ ≤ C * ((1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|))))
    (hg : Integrable (fun t : ℝ => (1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|)))) : Integrable f := by
  obtain ⟨v, _, hv⟩ := isCompact_Icc.exists_isMaxOn (f := fun t : ℝ => ‖f t‖)
    (show (Set.Icc (-1 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) hf.norm.continuousOn
  let D := max C (‖f v‖ / Real.exp (-(π / 2)))
  have hD : 0 ≤ D := hC.le.trans (le_max_left _ _)
  apply (hg.const_mul D).mono' hf.aestronglyMeasurable
  filter_upwards with t
  change ‖f t‖ ≤ D * ((1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|)))
  by_cases ht : 1 ≤ |t|
  · exact (hbound t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have htab : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (le_of_lt (lt_of_not_ge ht))
    have hTm : Real.exp (-(π / 2)) ≤ Real.exp (-((π / 2) * |t|)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge ht))
        (show (0 : ℝ) ≤ π / 2 by positivity)
      linarith
    have htOne : 1 ≤ (1 + |t|) ^ 5 := one_le_pow₀ (by linarith [abs_nonneg t])
    have hLo := (div_le_iff₀ (Real.exp_pos (-(π / 2)))).1
      (le_max_right C (‖f v‖ / Real.exp (-(π / 2))))
    exact (hv htab).trans (hLo.trans
      (mul_le_mul_of_nonneg_left (hTm.trans (le_mul_of_one_le_left (Real.exp_pos _).le htOne)) hD))


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
open MeasureTheory
open scoped Real
private theorem knapowski_contour_of_growth :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    ∀ {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (β Y : ℝ) (hχ : χ ≠ 1) (hβ₀ : 3 / 4 ≤ β) (hβ : β < 1)
    (hY : 0 < Y) (hzero : χ.LFunction (β : ℂ) = 0)
    (hgInt : Integrable (fun t : ℝ => (1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|))))
    (hGrowth : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖knapMellin1129 χ β Y s‖ ≤ C * ((1 + |s.im|) ^ 5 * Real.exp (-((π / 2) * |s.im|)))), 1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ β Y (2 + (t : ℂ) * I) =
      (Y : ℂ) ^ ((β : ℂ) - 1) * Gamma (1 - (β : ℂ)) * χ.LFunction 1
        - (Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1)
        + 1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ β Y (-1 / 2 + (t : ℂ) * I) := by
  intro knapMellin1129 m _inst1 χ β Y hχ hβ₀ hβ hY hzero hgInt hGrowth
  obtain ⟨C, hC, hG⟩ := hGrowth
  let F := knapMellin1129 χ β Y
  let V := fun (σ t : ℝ) => F ((σ : ℂ) + (t : ℂ) * I)
  let H := fun T : ℝ => ∫ x : ℝ in -(1 / 2)..2, F ((x : ℂ) + (T : ℂ) * I)
  have hv (σ : ℝ) (hσ : σ = -1 / 2 ∨ σ = 2) : Integrable (V σ) := by
    have hlo : -1 / 2 ≤ σ := hσ.elim (by intro he; rw [he]) (by intro he; rw [he]; norm_num)
    have hhi : σ ≤ 2 := hσ.elim (by intro he; rw [he]; norm_num) (by intro he; rw [he])
    have hContinuity : Continuous (V σ) := by
      apply continuous_iff_continuousAt.2
      intro t
      let s : ℂ := (σ : ℂ) + (t : ℂ) * I
      have hs : s.re = σ := by simp [s]
      have hunique (x : ℝ) (hx₀ : -1 / 2 < x) (hx₁ : x < 2) : s ≠ (x : ℂ) := by
        intro he
        have hr : σ = x := by simpa only [hs, Complex.ofReal_re] using congrArg Complex.re he
        rcases hσ with h | h <;> linarith
      have hlast : s ≠ (β : ℂ) - 1 := by
        simpa only [Complex.ofReal_sub, Complex.ofReal_one] using hunique (β - 1) (by linarith) (by linarith)
      have hl : ContinuousAt (fun y : ℝ => (σ : ℂ) + (y : ℂ) * I) t := by fun_prop
      exact (knap_mellin_analytic_off_candidates χ hχ β Y hβ hY s (hs ▸ hlo)
        (by simpa using hunique 1 (by norm_num) (by norm_num))
        (hunique β (by linarith) (by linarith)) hlast).continuousAt.comp (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * I) hl
    apply vertical_integrable_of_quintic_bound (V σ) hContinuity C hC _ hgInt
    intro t ht
    have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
    have him : ((σ : ℂ) + (t : ℂ) * I).im = t := by simp
    simpa only [him] using hG ((σ : ℂ) + (t : ℂ) * I)
      (hre.symm ▸ hlo) (hre.symm ▸ hhi) (him.symm ▸ ht)
  have hH (T : ℝ) (hT : 1 ≤ |T|) :
      ‖H T‖ ≤ (5 / 2) * C * ((1 + |T|) ^ 5 * Real.exp (-((π / 2) * |T|))) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -(1 / 2 : ℝ)) (b := 2)
      (C := C * ((1 + |T|) ^ 5 * Real.exp (-((π / 2) * |T|))))
      (f := fun x : ℝ => F ((x : ℂ) + (T : ℂ) * I)) (by
        intro x hx
        rw [Set.uIoc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 2)] at hx
        simpa using hG ((x : ℂ) + (T : ℂ) * I) (by simp; simpa only [neg_div] using hx.1.le)
          (by simp; exact hx.2) (by simpa using hT))
    dsimp [H]
    convert h using 1
    norm_num
    ring
  have hM := decay_quintic_tendsto.const_mul ((5 / 2 : ℝ) * C)
  have hHT : Tendsto H atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hM)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    exact hH T (hT.trans (le_abs_self _))
  have hHB : Tendsto (fun T : ℝ => H (-T)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hM)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    simpa only [abs_neg] using hH (-T) (by rw [abs_neg]; exact hT.trans (le_abs_self _))
  have hV (σ : ℝ) (hσ : σ = -1 / 2 ∨ σ = 2) :
      Tendsto (fun T : ℝ => ∫ t in -T..T, V σ t) atTop (𝓝 (∫ t : ℝ, V σ t)) :=
    intervalIntegral_tendsto_integral (hv σ hσ) tendsto_neg_atTop_atBot tendsto_id
  have hR :
      Tendsto (fun T : ℝ => RectangleIntegral' F ⟨-1 / 2, -T⟩ ⟨2, T⟩) atTop
        (𝓝 (1 / (2 * (π : ℂ) * I) *
          (I * (∫ t : ℝ, V 2 t) - I * (∫ t : ℝ, V (-1 / 2) t)))) := by
    have hd := (((hHB.sub hHT).add ((hV 2 (.inr rfl)).const_mul I)).sub
      ((hV (-1 / 2) (.inl rfl)).const_mul I)).const_mul (1 / (2 * (π : ℂ) * I))
    simpa only [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral, smul_eq_mul,
      zero_sub, neg_zero, zero_add, H, V, neg_div] using hd
  let R := (Y : ℂ) ^ ((β : ℂ) - 1) * Gamma (1 - (β : ℂ)) * χ.LFunction 1
        + (-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1))
  have hRconst : (fun T : ℝ => RectangleIntegral' F ⟨-1 / 2, -T⟩ ⟨2, T⟩) =ᶠ[atTop] (fun _ => R) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simpa only [hzero, mul_zero, add_zero, R, F] using
      knapowski_mellin_finite_contour χ β Y T hχ hβ₀ hβ hY hT
  have heq := tendsto_nhds_unique hR (tendsto_const_nhds.congr' hRconst.symm)
  have hi : I ≠ 0 := I_ne_zero
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let L := ∫ t : ℝ, knapMellin1129 χ β Y (-1 / 2 + (t : ℂ) * I)
  let U := ∫ t : ℝ, knapMellin1129 χ β Y (2 + (t : ℂ) * I)
  have heq' : 1 / (2 * (π : ℂ) * I) * (I * U - I * L) = R := by
    dsimp only [R, V, F] at heq
    simpa only [U, L, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_ofNat] using heq
  change 1 / (2 * (π : ℂ)) * U = _ + 1 / (2 * (π : ℂ)) * L
  calc
    _ = (1 / (2 * (π : ℂ) * I)) * (I * U - I * L) + 1 / (2 * (π : ℂ)) * L := by
      field_simp
      ring
    _ = _ := by rw [heq']; dsimp [R]; ring


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open Complex HurwitzZeta Set MeasureTheory Filter Topology Asymptotics Convex
open MeasureTheory
variable {q : ℕ} [NeZero q]
private theorem EM2_shift_int_analyticOnNhd {α c : ℝ} (hc : 0 < c) : AnalyticOnNhd ℂ (fun s : ℂ => ∫ u in Ioi c,
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))
      {s : ℂ | -1 < s.re} := by
  set B : ℝ → ℂ := fun u => (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ)
    with hBdef
  set g : ℝ → ℂ := (Ioi c).indicator B with hgdef
  have hBr : Continuous fun x : ℝ => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 :=
    ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 2 - y + 1 / 6) (by fun_prop) (by norm_num)
  have hBc : Continuous B :=
    Complex.continuous_ofReal.comp (hBr.comp (continuous_id.sub continuous_const))
  have hBb : ∀ x, ‖B x‖ ≤ 1 := by
    intro x
    have h0 := Int.fract_nonneg (x - α)
    have h1 := Int.fract_lt_one (x - α)
    simp only [hBdef, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_le]; constructor <;> nlinarith
  have hgb : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    simp only [hgdef, indicator]
    split_ifs
    · exact hBb x
    · simp
  have key : ∀ s : ℂ, (∫ u in Ioi c,
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)) =
      mellin g (-s - 1) := by
    intro s
    calc (∫ u in Ioi c,
          (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))
        = ∫ t in Ioi 0 ∩ Ioi c, (t : ℂ) ^ (-s - 1 - 1) • B t := by
          rw [Ioi_inter_Ioi, sup_eq_right.mpr hc.le]
          refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
          simp only [smul_eq_mul, hBdef]
          rw [show -s - 1 - 1 = -s - 2 by ring]
          ring
      _ = ∫ t in Ioi 0, (Ioi c).indicator (fun t => (t : ℂ) ^ (-s - 1 - 1) • B t) t :=
          (setIntegral_indicator measurableSet_Ioi).symm
      _ = mellin g (-s - 1) := by
          unfold mellin
          congr 1
          ext t
          simp only [hgdef, indicator]
          split_ifs <;> simp
  have hfun : (fun s : ℂ => ∫ u in Ioi c,
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)) =
      fun s => mellin g (-s - 1) := funext key
  rw [hfun]
  have hfc : LocallyIntegrableOn g (Ioi 0) :=
    ((hBc.locallyIntegrable).indicator measurableSet_Ioi).locallyIntegrableOn _
  have hf_top : g =O[atTop] (· ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact hgb x
  have hd : DifferentiableOn ℂ (fun s => mellin g (-s - 1)) {s : ℂ | -1 < s.re} := by
    intro z hz
    have hz' : -1 < z.re := hz
    have hf_bot : g =O[𝓝[>] 0] (· ^ (-((-z - 1).re - 1))) := by
      refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT hc] with t ht
      have hn : t ∉ Ioi c := by rw [Set.mem_Ioi, not_lt]; exact ht.2.le
      simp only [hgdef]
      exact (Set.indicator_of_notMem hn _).symm
    have hm : DifferentiableAt ℂ (mellin g) (-z - 1) :=
      mellin_differentiableAt_of_isBigO_rpow hfc hf_top
        (by simp only [sub_re, neg_re, one_re]; linarith) hf_bot (by linarith)
    exact (hm.comp z ((differentiableAt_id.neg).sub_const 1)).differentiableWithinAt
  exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open Complex HurwitzZeta Set MeasureTheory Filter Topology Asymptotics Convex
open MeasureTheory
variable {q : ℕ} [NeZero q]
private theorem em2_unit {x : ℝ} (hx : 0 < x) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hsm : -s - 1 ≠ 0)
    (hs2 : -s - 2 ≠ 0) : (x : ℂ) ^ (-s) = ((x : ℂ) ^ (1 - s) / (s - 1) + (x : ℂ) ^ (-s) / 2 + s * (x : ℂ) ^ (-s - 1) / 12) -
      (((x + 1 : ℝ) : ℂ) ^ (1 - s) / (s - 1) + ((x + 1 : ℝ) : ℂ) ^ (-s) / 2 +
        s * ((x + 1 : ℝ) : ℂ) ^ (-s - 1) / 12) -
      s * (s + 1) / 2 * ∫ u in x..x + 1,
        (((u : ℂ) - x) ^ 2 - ((u : ℂ) - x) + 1 / 6) * (u : ℂ) ^ (-s - 2) := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1s : (1 - s) ≠ 0 := by intro h; apply hs1'; linear_combination -h
  have hns : -s ≠ 0 := neg_ne_zero.mpr hs0
  set H : ℝ → ℂ := fun y => ((y : ℂ) ^ (1 - s) / (s - 1) + (y : ℂ) ^ (-s) / 2 +
      s * (y : ℂ) ^ (-s - 1) / 12) + ((y : ℂ) - ((x : ℂ) + 1)) * (y : ℂ) ^ (-s) +
      s * (((y : ℂ) - x) ^ 2 - ((y : ℂ) - x)) / 2 * (y : ℂ) ^ (-s - 1) with hH
  have hle : x ≤ x + 1 := by linarith
  have hderiv : ∀ u ∈ uIcc x (x + 1), HasDerivAt H
      (-s * (s + 1) / 2 * ((((u : ℂ) - x) ^ 2 - ((u : ℂ) - x) + 1 / 6) * (u : ℂ) ^ (-s - 2))) u := by
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    have hu0 : (u : ℝ) ≠ 0 := by have := hu.1; intro h; linarith
    have hu0' : (u : ℂ) ≠ 0 := by exact_mod_cast hu0
    have p1 := hasDerivAt_ofReal_cpow_const hu0 h1s
    have p2 := hasDerivAt_ofReal_cpow_const hu0 hns
    have p3 := hasDerivAt_ofReal_cpow_const hu0 hsm
    have lin : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 u := by
      simpa using (hasDerivAt_id u).ofReal_comp
    have := ((((p1.div_const (s - 1)).add (p2.div_const 2)).add
      ((p3.const_mul s).div_const 12)).add ((lin.sub_const ((x : ℂ) + 1)).mul p2)).add
      (((((lin.sub_const (x : ℂ)).pow 2).sub (lin.sub_const (x : ℂ))).const_mul s).div_const 2
        |>.mul p3)
    convert this using 1
    have e1 : (u : ℂ) ^ (1 - s - 1) = (u : ℂ) ^ (-s - 2) * (u : ℂ) ^ 2 := by
      rw [show (1 - s - 1) = -s - 2 + 2 by ring, cpow_add _ _ hu0', cpow_two]
    have e2 : (u : ℂ) ^ (-s) = (u : ℂ) ^ (-s - 2) * (u : ℂ) ^ 2 := by
      rw [← cpow_two, ← cpow_add _ _ hu0']
      congr 1
      ring
    have e3 : (u : ℂ) ^ (-s - 1) = (u : ℂ) ^ (-s - 2) * (u : ℂ) := by
      rw [show (-s - 1) = -s - 2 + 1 by ring, cpow_add _ _ hu0', cpow_one]
    have e4 : (u : ℂ) ^ (-s - 1 - 1) = (u : ℂ) ^ (-s - 2) := by
      rw [show (-s - 1 - 1) = -s - 2 by ring]
    simp only [Pi.sub_apply, Pi.pow_apply, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
      Nat.cast_ofNat, mul_one]
    rw [e1, e4, e3, e2]
    field_simp
    ring
  have hint : IntervalIntegrable (fun u : ℝ =>
      -s * (s + 1) / 2 * ((((u : ℂ) - x) ^ 2 - ((u : ℂ) - x) + 1 / 6) * (u : ℂ) ^ (-s - 2)))
      volume x (x + 1) := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    have hu0 : (u : ℝ) ≠ 0 := by have := hu.1; intro h; linarith
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.mul (by fun_prop)
    exact (hasDerivAt_ofReal_cpow_const hu0 hs2).continuousAt
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hF
  simp only [hH] at hF
  push_cast at hF ⊢
  linear_combination -hF


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open Complex HurwitzZeta Set MeasureTheory Filter Topology Asymptotics Convex
open MeasureTheory
variable {q : ℕ} [NeZero q]
private theorem hurwitzZeta_EM2_eq_of_one_lt_re {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {s : ℂ}
    (hs : 1 < s.re) (N : ℕ) : hurwitzZeta (α : UnitAddCircle) s =
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) +
        ((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1) + ((N : ℂ) + (α : ℂ)) ^ (-s) / 2 +
        s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12) -
      s * (s + 1) / 2 * ∫ u in Ioi ((N : ℝ) + α),
        (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hsm : -s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs2 : -s - 2 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  set c : ℝ := (N : ℝ) + α with hcdef
  have hc : 0 < c := by positivity
  set y : ℕ → ℝ := fun k => ((k + N : ℕ) : ℝ) + α with hydef
  have hypos : ∀ k, 0 < y k := fun k => by simp only [hydef]; positivity
  have hy0 : y 0 = c := by simp [hydef, hcdef]
  have hysucc : ∀ k, y (k + 1) = y k + 1 := by
    intro k; simp only [hydef]; push_cast; ring
  set Qf : ℝ → ℂ := fun x => (x : ℂ) ^ (1 - s) / (s - 1) + (x : ℂ) ^ (-s) / 2 +
    s * (x : ℂ) ^ (-s - 1) / 12 with hQdef
  set Bf : ℝ → ℂ := fun u => (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
    (u : ℂ) ^ (-s - 2) with hBfdef
  have hBr : Continuous fun x : ℝ => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 :=
    ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 2 - y + 1 / 6) (by fun_prop) (by norm_num)
  have hBc : Continuous fun u : ℝ =>
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hBr.comp (continuous_id.sub continuous_const))
  have hBfi : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable Bf volume a b := by
    intro a b ha hb
    apply ContinuousOn.intervalIntegrable
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le (lt_inf_iff.mpr ⟨ha, hb⟩) hu.1
    apply ContinuousAt.continuousWithinAt
    exact hBc.continuousAt.mul (hasDerivAt_ofReal_cpow_const hu0.ne' hs2).continuousAt
  have hcongr : ∀ k, (∫ u in y k..y k + 1,
      (((u : ℂ) - (y k : ℂ)) ^ 2 - ((u : ℂ) - (y k : ℂ)) + 1 / 6) * (u : ℂ) ^ (-s - 2)) =
      ∫ u in y k..y k + 1, Bf u := by
    intro k
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hfr : Int.fract (u - α) = if u < y k + 1 then u - y k else 0 := by
      have e : u - α = (u - y k) + ((k + N : ℕ) : ℝ) := by simp only [hydef]; ring
      split_ifs with h
      · rw [e, Int.fract_add_natCast, Int.fract_eq_self]
        constructor <;> linarith [hu.1]
      · have hu1 : u = y k + 1 := le_antisymm hu.2 (not_lt.mp h)
        have e2 : u - α = ((k + N + 1 : ℕ) : ℝ) := by
          rw [hu1]; simp only [hydef]; push_cast; ring
        rw [e2, Int.fract_natCast]
    simp only [hBfdef]
    rw [hfr]
    split_ifs with h
    · push_cast; ring
    · have hu1 : u = y k + 1 := le_antisymm hu.2 (not_lt.mp h)
      rw [hu1]; push_cast; ring
  have stepB : ∀ k : ℕ, ∑ m ∈ Finset.range k, ((y m : ℝ) : ℂ) ^ (-s) =
      Qf c - Qf (y k) - s * (s + 1) / 2 * ∫ u in c..y k, Bf u := by
    intro k
    induction k with
    | zero => simp [hy0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hysucc]
      have hu := em2_unit (hypos k) hs0 hs1 hsm hs2
      rw [hcongr k] at hu
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hBfi c (y k) hc (hypos k)) (hBfi (y k) (y k + 1) (hypos k) (by linarith [hypos k]))]
      simp only [hQdef] at hu ⊢
      linear_combination hu
  -- the limit `k → ∞`
  have hy : Tendsto y atTop atTop := by
    have h0 : Tendsto (fun k : ℕ => (k : ℝ) + ((N : ℝ) + α)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine h0.congr' (Eventually.of_forall fun k => ?_)
    simp only [hydef]; push_cast; ring
  have hcpow0 : ∀ r : ℂ, r.re < 0 → Tendsto (fun k => ((y k : ℝ) : ℂ) ^ r) atTop (𝓝 0) := by
    intro r hr
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 := (tendsto_rpow_neg_atTop (y := -r.re) (by linarith)).comp hy
    refine h2.congr' (Eventually.of_forall fun k => ?_)
    simp only [Function.comp_apply, neg_neg]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hypos k)]
  have hQ0 : Tendsto (fun k => Qf (y k)) atTop (𝓝 0) := by
    have h1 := (hcpow0 (1 - s) (by simp; linarith)).div_const (s - 1)
    have h2 := (hcpow0 (-s) (by simp; linarith)).div_const 2
    have h3 := ((hcpow0 (-s - 1) (by simp; linarith)).const_mul s).div_const 12
    have := (h1.add h2).add h3
    simp only [zero_div, mul_zero, add_zero] at this
    exact this
  have hBint : IntegrableOn Bf (Ioi c) := by
    have hm : Measurable (fun x : ℝ => (Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6) := by
      have hf : Measurable (fun x : ℝ => Int.fract (x - α)) :=
        measurable_fract.comp (measurable_id.sub_const α)
      exact ((hf.pow_const 2).sub hf).add_const _
    refine (integrableOn_Ioi_rpow_of_lt (show -s.re - 2 < -1 by linarith) hc).mono' ?_ ?_
    · exact ((Complex.measurable_ofReal.comp hm).mul
        (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Set.mem_Ioi] at hx
      have h0 := Int.fract_nonneg (x - α)
      have h1 := Int.fract_lt_one (x - α)
      have hB1 : |(Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith
      simp only [hBfdef]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      simp only [sub_re, neg_re, re_ofNat]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) hB1
  have hIoi := intervalIntegral_tendsto_integral_Ioi c hBint hy
  have hlim2 : Tendsto (fun k => ∑ m ∈ Finset.range k, ((y m : ℝ) : ℂ) ^ (-s)) atTop
      (𝓝 (Qf c - 0 - s * (s + 1) / 2 * ∫ u in Ioi c, Bf u)) := by
    refine ((tendsto_const_nhds.sub hQ0).sub (hIoi.const_mul _)).congr'
      (Eventually.of_forall fun k => ?_)
    exact (stepB k).symm
  have hz := hasSum_hurwitzZeta_of_one_lt_re (a := α) ⟨hα0.le, hα1⟩ hs
  have hz' : HasSum (fun n : ℕ => ((n : ℂ) + (α : ℂ)) ^ (-s)) (hurwitzZeta (α : UnitAddCircle) s) := by
    convert hz using 1
    funext n
    rw [cpow_neg, one_div]
  have hz'' := (hasSum_nat_add_iff' N).mpr hz'
  have hz3 : HasSum (fun m => ((y m : ℝ) : ℂ) ^ (-s))
      (hurwitzZeta (α : UnitAddCircle) s - ∑ i ∈ Finset.range N, ((i : ℂ) + (α : ℂ)) ^ (-s)) := by
    convert hz'' using 1
    funext m
    simp only [hydef]
    push_cast
    ring_nf
  have hval := tendsto_nhds_unique hz3.tendsto_sum_nat hlim2
  simp only [hQdef, hcdef] at hval
  push_cast at hval ⊢
  linear_combination hval


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open MeasureTheory HurwitzZeta
open scoped Real
open LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
private theorem hurwitz_EM2_nonreal {α : ℝ} (ha : 0 < α) (ha₁ : α ≤ 1)
    {s : ℂ} (hs : -1 < s.re) (hn : s.im ≠ 0) : hurwitzZeta (α : UnitAddCircle) s =
      (α : ℂ) ^ (-s) + ((1 + α : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
        ((1 + α : ℝ) : ℂ) ^ (-s) / 2 + s * ((1 + α : ℝ) : ℂ) ^ (-s - 1) / 12 -
      s * (s + 1) / 2 * ∫ u in Ioi (1 + α),
        (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2) := by
  let c : ℝ := if 0 < s.im then 1 else -1
  have hc₀ : c * c = 1 := by by_cases h : 0 < s.im <;> simp [c, h]
  let z₀ : ℂ := (2 : ℂ) + (c : ℂ) * I
  let U : Set ℂ := {z : ℂ | -1 < z.re} ∩ {z : ℂ | 0 < c * z.im}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im))
  have hUcv : Convex ℝ U := by
    apply (convex_halfSpace_re_gt (-1 : ℝ)).inter
    exact (convex_Ioi (0 : ℝ)).linear_preimage (c • Complex.imCLM.toLinearMap)
  have hsU : s ∈ U := by
    refine ⟨hs, ?_⟩
    change 0 < c * s.im
    by_cases hp : 0 < s.im
    · simp [c, hp]
    · have hm := lt_of_le_of_ne (le_of_not_gt hp) hn
      simpa [c, hp] using neg_pos.mpr hm
  have hz₀ : z₀ ∈ U := by
    refine ⟨by change (-1 : ℝ) < z₀.re; norm_num [z₀], ?_⟩
    change 0 < c * z₀.im
    simp [z₀, hc₀]
  have hnU (z : ℂ) (hz : z ∈ U) : z ≠ 1 := by
    intro he
    have hh : 0 < c * z.im := hz.2
    rw [he, one_im, mul_zero] at hh
    exact (lt_irrefl 0) hh
  let f := fun z : ℂ => hurwitzZeta (α : UnitAddCircle) z
  let g := fun z : ℂ =>
    (α : ℂ) ^ (-z) + ((1 + α : ℝ) : ℂ) ^ (1 - z) / (z - 1) +
      ((1 + α : ℝ) : ℂ) ^ (-z) / 2 + z * ((1 + α : ℝ) : ℂ) ^ (-z - 1) / 12 -
    z * (z + 1) / 2 * ∫ u in Ioi (1 + α),
      (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-z - 2)
  have hF : AnalyticOnNhd ℂ f U := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    intro z hz
    exact (differentiableAt_hurwitzZeta _ (hnU z hz)).differentiableWithinAt
  have hG : AnalyticOnNhd ℂ g U := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    intro z hz
    have hzR : -1 < z.re := hz.1
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (hnU z hz)
    have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hα1 : ((1 + α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hI := (EM2_shift_int_analyticOnNhd (α := α) (c := 1 + α) (by positivity) z hzR).differentiableAt
    apply DifferentiableAt.differentiableWithinAt
    dsimp [g]
    fun_prop (disch := first | exact Or.inl hα0 | exact Or.inl hα1 | assumption)
  have hev : f =ᶠ[𝓝 z₀] g := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < z₀.re by norm_num [z₀])
    filter_upwards [hmem] with z hz
    simpa only [f, g, Finset.sum_range_one, Nat.cast_zero, Nat.cast_one, zero_add,
      Complex.ofReal_add, Complex.ofReal_one] using hurwitzZeta_EM2_eq_of_one_lt_re ha ha₁ hz 1
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hF hG hUcv.isPreconnected hz₀ hev hsU



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open Complex HurwitzZeta Set MeasureTheory Filter Topology Asymptotics Convex
open MeasureTheory
variable {q : ℕ} [NeZero q]
private theorem norm_EM2_shift_int_le {α c : ℝ} (hc : 0 < c) {s : ℂ} (hs : -1 < s.re) : ‖∫ u in Ioi c, (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
      (u : ℂ) ^ (-s - 2)‖ ≤ c ^ (-s.re - 1) / (6 * (s.re + 1)) := by
  have hB : ∀ x : ℝ, |(Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6| ≤ 1 / 6 := by
    intro x
    have h0 := Int.fract_nonneg (x - α)
    have h1 := Int.fract_lt_one (x - α)
    rw [abs_le]; constructor <;> nlinarith
  have domBound {x : ℝ} (hu : x ∈ Ioi c) :
      |(Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6| * ‖(x : ℂ) ^ (-s - 2)‖
        ≤ 1 / 6 * x ^ (-s.re - 2) := by
    rw [Set.mem_Ioi] at hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp only [sub_re, neg_re, re_ofNat]
    exact mul_le_mul_of_nonneg_right (hB x) (Real.rpow_nonneg (by linarith) _)
  have domIntegral : Integrable (fun x : ℝ => 1 / 6 * x ^ (-s.re - 2))
      (volume.restrict (Set.Ioi c)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hc).const_mul _
  have hm : Measurable (fun x : ℝ => (Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6) := by
    have hf : Measurable (fun x : ℝ => Int.fract (x - α)) :=
      measurable_fract.comp (measurable_id.sub_const α)
    exact ((hf.pow_const 2).sub hf).add_const _
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  have hI := integral_Ioi_rpow_of_lt (a := -s.re - 2) (by linarith) hc
  have hval : ∫ x in Ioi c, 1 / 6 * x ^ (-s.re - 2) = c ^ (-s.re - 1) / (6 * (s.re + 1)) := by
    rw [integral_const_mul, hI]
    have e : -s.re - 2 + 1 = -s.re - 1 := by ring
    rw [e]
    have hp : s.re + 1 ≠ 0 := by linarith
    have hp' : -s.re - 1 ≠ 0 := by intro h; apply hp; linarith
    field_simp
    ring
  rw [← hval]
  refine integral_mono_ae ?_ domIntegral ?_
  · refine domIntegral.mono' ?_ ?_
    · exact ((Complex.measurable_ofReal.comp hm).mul
        (Complex.measurable_ofReal.pow_const _)).norm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact domBound hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact domBound hx



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open MeasureTheory HurwitzZeta
open scoped Real
open LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
private theorem hurwitz_strip_bound {α : ℝ} (ha : 0 < α) (ha₁ : α ≤ 1) {s : ℂ}
    (hsl : -1 / 2 ≤ s.re) (hsu : s.re ≤ 2) (him : 1 ≤ |s.im|) : ‖hurwitzZeta (α : UnitAddCircle) s‖ ≤ (α ^ (-2 : ℝ) + 10) * (1 + |s.im|) ^ 2 := by
  have hn : s.im ≠ 0 := by intro h; rw [h, abs_zero] at him; norm_num at him
  rw [hurwitz_EM2_nonreal ha ha₁ (by linarith) hn]
  let c := 1 + α
  let u := 1 + |s.im|
  have hC : 1 ≤ c := by dsimp [c]; linarith
  have hC2 : c ≤ 2 := by dsimp [c]; linarith
  have hu : 1 ≤ u := by dsimp [u]; linarith [abs_nonneg s.im]
  have hU2 : u ≤ u ^ 2 := by nlinarith
  have hU3 : 1 ≤ u ^ 2 := hu.trans hU2
  have hS : ‖s‖ ≤ 2 * u := by
    refine (norm_le_abs_re_add_abs_im s).trans ?_
    have h := abs_le.2 (show -2 ≤ s.re ∧ s.re ≤ 2 from ⟨by linarith, hsu⟩)
    dsimp [u]
    linarith [abs_nonneg s.im]
  have hS1 : ‖s + 1‖ ≤ 3 * u := by
    calc
      _ ≤ ‖s‖ + 1 := by simpa using norm_add_le s 1
      _ ≤ _ := by linarith
  have hA : ‖(α : ℂ) ^ (-s)‖ ≤ α ^ (-2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha, neg_re]
    exact Real.rpow_le_rpow_of_exponent_ge ha ha₁ (by linarith)
  have hpow (v : ℂ) (hv : v.re ≤ 2) : ‖(c : ℂ) ^ v‖ ≤ 4 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hC)]
    calc
      _ ≤ c ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC hv
      _ = c ^ 2 := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ 4 := by nlinarith [mul_nonneg (show 0 ≤ 2 - c by linarith) (show 0 ≤ c + 2 by linarith)]
  have hden : 1 ≤ ‖s - 1‖ := him.trans (by simpa using abs_im_le_norm (s - 1))
  have hB : ‖(c : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 4 := by
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) hden).trans (hpow _ (by simp; linarith))
  have hC₁ : ‖(c : ℂ) ^ (-s) / 2‖ ≤ 2 := by
    rw [norm_div, Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num)).2
    norm_num
    exact hpow (-s) (by simp; linarith)
  have hD : ‖s * (c : ℂ) ^ (-s - 1) / 12‖ ≤ u := by
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num)).2
    have hnorm := mul_le_mul hS (hpow (-s - 1) (by simp; linarith))
      (norm_nonneg _) (mul_nonneg (by norm_num) (by linarith))
    linarith
  let r := ∫ v in Ioi c,
    (((Int.fract (v - α)) ^ 2 - Int.fract (v - α) + 1 / 6 : ℝ) : ℂ) * (v : ℂ) ^ (-s - 2)
  have hr : ‖r‖ ≤ 1 / 3 := by
    refine (norm_EM2_shift_int_le (α := α) (zero_lt_one.trans_le hC) (by linarith : -1 < s.re)).trans ?_
    have hq : c ^ (-s.re - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hC (by linarith)
    apply (div_le_iff₀ (by linarith : 0 < 6 * (s.re + 1))).mpr
    linarith
  have hE : ‖s * (s + 1) / 2 * r‖ ≤ u ^ 2 := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat]
    have h0 : 0 ≤ u := by linarith
    calc
      _ ≤ ((2 * u) * (3 * u) / 2) * (1 / 3) := by
        gcongr
      _ = _ := by ring
  change ‖(α : ℂ) ^ (-s) + (c : ℂ) ^ (1 - s) / (s - 1) +
    (c : ℂ) ^ (-s) / 2 + s * (c : ℂ) ^ (-s - 1) / 12 -
      s * (s + 1) / 2 * r‖ ≤ (α ^ (-2 : ℝ) + 10) * u ^ 2
  calc
    _ ≤ α ^ (-2 : ℝ) + 4 + 2 + u + u ^ 2 := by
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hA hB)) hC₁))
          hD)) hE)
    _ ≤ α ^ (-2 : ℝ) * u ^ 2 + 10 * u ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hU3 (Real.rpow_nonneg ha.le (-2 : ℝ))]
    _ = _ := by ring



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open Complex HurwitzZeta Set MeasureTheory Filter Topology Asymptotics Convex
variable {q : ℕ} [NeZero q]
private theorem LFunction_eq_sum_Icc_hurwitzZeta (χ : DirichletCharacter ℂ q) (s : ℂ) : DirichletCharacter.LFunction χ s = (q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q,
      χ a * hurwitzZeta (((a : ℝ) / q : ℝ) : UnitAddCircle) s := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [DirichletCharacter.LFunction, ZMod.LFunction]
  congr 1
  symm
  refine Finset.sum_bij' (fun a _ => (a : ZMod q))
    (fun j _ => if j.val = 0 then q else j.val) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro j _
    have hlt := ZMod.val_lt j
    split_ifs with h
    · simp [Finset.mem_Icc]; omega
    · simp [Finset.mem_Icc]; omega
  · intro a ha
    rw [Finset.mem_Icc] at ha
    by_cases haq : a = q
    · subst haq
      simp
    · have hlt : a < q := lt_of_le_of_ne ha.2 haq
      have hv : (a : ZMod q).val = a := ZMod.val_cast_of_lt hlt
      rw [hv]
      split_ifs with h0 <;> omega
  · intro j _
    split_ifs with h
    · rw [ZMod.natCast_self]
      exact ((ZMod.val_eq_zero j).mp h).symm
    · exact ZMod.natCast_zmod_val j
  · intro a _
    rw [ZMod.toAddCircle_natCast]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129.LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open MeasureTheory HurwitzZeta
open scoped Real
open LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
private theorem LFunction_strip_bound {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖χ.LFunction s‖ ≤ C * (1 + |s.im|) ^ 2 := by
  let H := fun a : ℕ => ((a : ℝ) / (m : ℝ)) ^ (-2 : ℝ) + 10
  let W := ∑ a ∈ Finset.Icc 1 m, H a
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => by dsimp [H]; positivity
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  refine ⟨(m : ℝ) * W + 1, by positivity, fun s hs₀ hs₁ ht => ?_⟩
  rw [LFunction_eq_sum_Icc_hurwitzZeta, norm_mul]
  have hpow : ‖(m : ℂ) ^ (-s)‖ ≤ (m : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne m)), neg_re]
    calc
      _ ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
      _ = _ := Real.rpow_one _
  have hSum : ‖∑ a ∈ Finset.Icc 1 m, χ a *
      hurwitzZeta (((a : ℝ) / m : ℝ) : UnitAddCircle) s‖ ≤ W * (1 + |s.im|) ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    rw [show W = ∑ a ∈ Finset.Icc 1 m, H a from rfl, Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha => ?_
    have hα1 : (a : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp ha).2
    have hα0 : 0 < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      (hurwitz_strip_bound (div_pos hα0 hmpos) ((div_le_one hmpos).mpr hα1) hs₀ hs₁ ht)
  calc
    _ ≤ (m : ℝ) * (W * (1 + |s.im|) ^ 2) :=
      mul_le_mul hpow hSum (norm_nonneg _) hmpos.le
    _ = ((m : ℝ) * W) * (1 + |s.im|) ^ 2 := by ring
    _ ≤ _ := by gcongr; linarith



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.Linnik1951
private theorem gamma_absolute_decay442 (s : ℂ) (hlo : 1 / 2 ≤ s.re) (hhi : s.re ≤ 3 / 2) : ‖Complex.Gamma s‖ ≤ Real.sqrt (2 * Real.pi) * ‖s + 1‖ *
      Real.exp (-(Real.pi * |s.im| / 2)) := by
  by_cases hs : 0 ≤ s.im
  · simpa only [abs_of_nonneg hs] using
      LeanLab.PNTPort.ZetaZeros.norm_Gamma_le_PL hlo hhi
  · have hh := LeanLab.PNTPort.ZetaZeros.norm_Gamma_le_PL
      (s := star s) (by simpa using hlo) (by simpa using hhi)
    have hn : ‖star s + 1‖ = ‖s + 1‖ := by
      simpa using norm_star (s + 1)
    have hgamma : ‖Complex.Gamma (star s)‖ = ‖Complex.Gamma s‖ := by
      simp only [Complex.star_def, Complex.Gamma_conj, Complex.norm_conj]
    have him : (star s).im = -s.im := by simp
    rw [hgamma, hn, him] at hh
    simpa only [abs_of_neg (lt_of_not_ge hs)] using hh


end LeanLab.Linnik1951

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open LeanLab.PNTPort.ExplicitPsi1 (meromorphicAt_zeta analyticAt_zeta)
open scoped Real ComplexConjugate
private theorem gamma_strip_high_bound (z : ℂ) (hlo : -3 / 2 ≤ z.re) (hhi : z.re ≤ 3 / 2)
    (hIm : 1 ≤ |z.im|) : ‖Gamma z‖ ≤ (3 * Real.sqrt (2 * π)) * (1 + |z.im|) *
      Real.exp (-((π / 2) * |z.im|)) := by
  have hbase {w : ℂ} (hleft : 1 / 2 ≤ w.re) (hright : w.re ≤ 3 / 2) :
      ‖Gamma w‖ ≤ (3 * Real.sqrt (2 * π)) * (1 + |w.im|) *
        Real.exp (-((π / 2) * |w.im|)) := by
    have h1 := LeanLab.Linnik1951.gamma_absolute_decay442 w hleft hright
    have h2 : ‖w + 1‖ ≤ 3 * (1 + |w.im|) := by
      refine (norm_le_abs_re_add_abs_im (w + 1)).trans ?_
      simp only [add_re, one_re, add_im, one_im, add_zero,
        abs_of_nonneg (by linarith : 0 ≤ w.re + 1)]
      linarith [abs_nonneg w.im]
    calc
      _ ≤ _ := h1
      _ ≤ (Real.sqrt (2 * π) * (3 * (1 + |w.im|))) * Real.exp (-(π * |w.im| / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)) (Real.exp_pos _).le
      _ = _ := by rw [show -(π * |w.im| / 2) = -((π / 2) * |w.im|) by ring]; ring
  have hstep {w : ℂ} (hw : w.im = z.im) : ‖Gamma w‖ ≤ ‖Gamma (w + 1)‖ := by
    have hn : 1 ≤ ‖w‖ := hIm.trans (by rw [← hw]; exact abs_im_le_norm w)
    have hne : w ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hn)
    rw [Gamma_add_one w hne, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hn
  by_cases h : 1 / 2 ≤ z.re
  · exact hbase h hhi
  · by_cases h' : -1 / 2 ≤ z.re
    · exact (hstep rfl).trans (by
        have H := hbase (w := z + 1) (by simp; linarith) (by simp; linarith)
        simpa using H)
    · have H := hbase (w := z + 1 + 1) (by simp; linarith) (by simp; linarith)
      exact (hstep rfl).trans ((hstep (w := z + 1) (by simp)).trans (by simpa using H))


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
open MeasureTheory HurwitzZeta
open scoped Real
open LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
private theorem knapowski_mellin_quintic_bound {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (β Y : ℝ) (hβ₀ : 3 / 4 ≤ β) (hβ : β < 1) (hY : 0 < Y) :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖knapMellin1129 χ β Y s‖ ≤ C * ((1 + |s.im|) ^ 5 * Real.exp (-((π / 2) * |s.im|))) := by
  intro knapMellin1129
  obtain ⟨CL, hCL, hL⟩ := LFunction_strip_bound χ
  obtain ⟨CZ, hCZ, hZ⟩ := LFunction_strip_bound (1 : DirichletCharacter ℂ 1)
  let CY := Y ^ (-2 : ℝ) + Y ^ (2 : ℝ)
  let G := 3 * Real.sqrt (2 * π)
  have hCY : 0 < CY := by dsimp [CY]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  refine ⟨CY * G * CZ * CL, by positivity, fun s hs₀ hs₁ ht => ?_⟩
  have hYpow : ‖(Y : ℂ) ^ ((β : ℂ) - s)‖ ≤ CY := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY, Complex.sub_re, Complex.ofReal_re]
    by_cases h : Y ≤ 1
    · exact (Real.rpow_le_rpow_of_exponent_ge hY h (by linarith : -2 ≤ β - s.re)).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by linarith : β - s.re ≤ 2)).trans
        (le_add_of_nonneg_left (by positivity))
  have hΓ : ‖Gamma (s - (β : ℂ))‖ ≤ G * (1 + |s.im|) * Real.exp (-((π / 2) * |s.im|)) := by
    have hg := gamma_strip_high_bound (s - (β : ℂ)) (by simp; linarith) (by simp; linarith)
      (by simpa using ht)
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using hg
  have hZ' : ‖riemannZeta s‖ ≤ CZ * (1 + |s.im|) ^ 2 := by simpa using hZ s hs₀ hs₁ ht
  unfold knapMellin1129; rw [ norm_mul,  norm_mul,  norm_mul]
  calc
    _ ≤ CY * (G * (1 + |s.im|) * Real.exp (-((π / 2) * |s.im|))) *
        (CZ * (1 + |s.im|) ^ 2) * (CL * (1 + |s.im|) ^ 2) := by
      gcongr
      exact hL s hs₀ hs₁ ht
    _ = _ := by ring




end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
private theorem abs_pow_exp_integrable_b1122x (δ : ℝ) (hδ : 0 < δ) (k : ℕ) : Integrable (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) := by
  have hk : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-(δ * t))) (Set.Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow
        (s := (k : ℝ)) (p := 1) (b := δ) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by norm_num) hδ
  have hp : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) (Set.Ioi 0) := by
    refine hk.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [abs_of_pos (show (0 : ℝ) < t from ht)]
  have hc : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hp
  have hn : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) (Set.Iic 0) := by
    have hn := (show IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|)))
      (Set.Ici (-0)) from by simpa using hc).comp_neg_Iic
    simpa only [abs_neg] using hn
  simpa only [Set.Iic_union_Ioi, integrableOn_univ] using hn.union hp


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.Linnik1951.Task519
open MeasureTheory Filter Topology
private theorem abs_pow_exp_integrable_b1122x (δ : ℝ) (hδ : 0 < δ) (k : ℕ) : Integrable (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) := by
  have hk : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-(δ * t))) (Set.Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow
        (s := (k : ℝ)) (p := 1) (b := δ) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by norm_num) hδ
  have hp : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) (Set.Ioi 0) := by
    refine hk.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [abs_of_pos (show (0 : ℝ) < t from ht)]
  have hc : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hp
  have hn : IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|))) (Set.Iic 0) := by
    have hn := (show IntegrableOn (fun t : ℝ => |t| ^ k * Real.exp (-(δ * |t|)))
      (Set.Ici (-0)) from by simpa using hc).comp_neg_Iic
    simpa only [abs_neg] using hn
  simpa only [Set.Iic_union_Ioi, integrableOn_univ] using hn.union hp


end LeanLab.Linnik1951.Task519

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
private theorem quintic_exp_integrable_b1122x (δ : ℝ) (hδ : 0 < δ) : Integrable (fun t : ℝ => (1 + |t|) ^ 5 * Real.exp (-(δ * |t|))) := by
  have h0 := abs_pow_exp_integrable_b1122x δ hδ 0
  have h5 := abs_pow_exp_integrable_b1122x δ hδ 5
  refine Integrable.mono' ((h0.add h5).const_mul 32) ?_ (ae_of_all _ fun t => ?_)
  · exact (by fun_prop : Continuous fun t : ℝ =>
      (1 + |t|) ^ 5 * Real.exp (-(δ * |t|))).aestronglyMeasurable
  · have hx : 0 ≤ |t| := abs_nonneg t
    have hpoly : (1 + |t|) ^ 5 ≤ 32 * (|t| ^ 0 + |t| ^ 5) := by
      rcases le_total |t| 1 with h | h
      · have h32 : (1 + |t|) ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
        have h5 : 0 ≤ |t| ^ 5 := by positivity
        rw [pow_zero]
        linarith
      · have h32 : (1 + |t|) ^ 5 ≤ (2 * |t|) ^ 5 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 5
        rw [mul_pow] at h32
        rw [pow_zero]
        linarith
    have he : 0 < Real.exp (-(δ * |t|)) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.Linnik1951.Task519
open MeasureTheory Filter Topology
private theorem quintic_exp_integrable_b1122x (δ : ℝ) (hδ : 0 < δ) : Integrable (fun t : ℝ => (1 + |t|) ^ 5 * Real.exp (-(δ * |t|))) := by
  have h0 := abs_pow_exp_integrable_b1122x δ hδ 0
  have h5 := abs_pow_exp_integrable_b1122x δ hδ 5
  refine Integrable.mono' ((h0.add h5).const_mul 32) ?_ (ae_of_all _ fun t => ?_)
  · exact (by fun_prop : Continuous fun t : ℝ =>
      (1 + |t|) ^ 5 * Real.exp (-(δ * |t|))).aestronglyMeasurable
  · have hx : 0 ≤ |t| := abs_nonneg t
    have hpoly : (1 + |t|) ^ 5 ≤ 32 * (|t| ^ 0 + |t| ^ 5) := by
      rcases le_total |t| 1 with h | h
      · have h32 : (1 + |t|) ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
        have h5 : 0 ≤ |t| ^ 5 := by positivity
        rw [pow_zero]
        linarith
      · have h32 : (1 + |t|) ^ 5 ≤ (2 * |t|) ^ 5 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 5
        rw [mul_pow] at h32
        rw [pow_zero]
        linarith
    have he : 0 < Real.exp (-(δ * |t|)) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith


end LeanLab.Linnik1951.Task519

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate
private theorem contourShiftAux1129 :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    ∀ (m : ℕ) (_ : NeZero m)
    (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ),
    χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 → χ₁.LFunction (β₁ : ℂ) = 0 → 0 < Y →
      1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (2 + (t : ℂ) * Complex.I) =
        (Y : ℂ) ^ ((β₁ : ℂ) - 1) * Complex.Gamma (1 - (β₁ : ℂ)) * χ₁.LFunction 1
          - (Y : ℂ) * riemannZeta ((β₁ : ℂ) - 1) * χ₁.LFunction ((β₁ : ℂ) - 1)
          + 1 / (2 * (π : ℂ)) *
              ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (-1 / 2 + (t : ℂ) * Complex.I) := by
  intro knapMellin1129
  intro m _ χ β Y hχ _ hβ₀ hβ hzero hY
  have hI : Integrable (fun t : ℝ => (1 + |t|) ^ 5 * Real.exp (-((π / 2) * |t|))) :=
    quintic_exp_integrable_b1122x (π / 2) (by positivity)
  exact knapowski_contour_of_growth χ β Y hχ hβ₀ hβ hY hzero hI
    (knapowski_mellin_quintic_bound χ β Y hβ₀ hβ hY)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem leaf_d72_contour_shift_1129 :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    ∀ (m : ℕ) (_ : NeZero m)
    (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ),
    χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 → χ₁.LFunction (β₁ : ℂ) = 0 → 0 < Y →
      1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (2 + (t : ℂ) * Complex.I) =
        (Y : ℂ) ^ ((β₁ : ℂ) - 1) * Complex.Gamma (1 - (β₁ : ℂ)) * χ₁.LFunction 1
          - (Y : ℂ) * riemannZeta ((β₁ : ℂ) - 1) * χ₁.LFunction ((β₁ : ℂ) - 1)
          + 1 / (2 * (π : ℂ)) *
              ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (-1 / 2 + (t : ℂ) * Complex.I) := by
  intro knapMellin1129
  exact (
contourShiftAux1129


  )

end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open scoped ComplexOrder
open scoped Classical
private theorem leaf_d72_count_1129 :
    let posPrimePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 1),
    1 / (n : ℝ));
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    ∀ a b : ℝ, 6 ≤ a → a ≤ b → ∃ K : ℝ,
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m), χ₁ * χ₁ = 1 →
      ∀ X : ℝ, K ≤ X →
        (∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, knapA1129 χ₁ n / n) * posPrimePowSum1129 χ₁ a b X ≤
          2 * ((b + 2) / a) *
            ∑ n ∈ Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ (b + 2)⌋₊, knapA1129 χ₁ n / n := by
  intro posPrimePowSum1129 knapA1129
  classical
  intro a b ha hab
  refine ⟨2, ?_⟩
  intro m _ χ hχ X hX
  have hχ2 : χ ^ 2 = 1 := by rwa [pow_two]
  have coefficient_le_mul_prime_pow {n p k : ℕ} (hn : n ≠ 0) (hp : p.Prime)
      (hχq : χ (p ^ k : ℕ) = 1) : knapA1129 χ n ≤ knapA1129 χ (n * p ^ k) := by
    have hr (u : ℕ) : (χ.zetaMul u).re = knapA1129 χ u := by
      rw [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp [toArithmeticFunction, (Nat.pos_of_mem_divisors hd).ne']
    have hmul {u v : ℕ} (hcop : u.Coprime v) :
        knapA1129 χ (u * v) = knapA1129 χ u * knapA1129 χ v := by
      rw [← hr, ← hr, ← hr, χ.isMultiplicative_zetaMul.map_mul_of_coprime hcop, Complex.mul_re,
        ← (Complex.nonneg_iff.mp (χ.zetaMul_nonneg hχ2 u)).2, zero_mul, sub_zero]
    have hval := MulChar.isQuadratic_iff_sq_eq_one.mpr hχ2 (p : ZMod m)
    let r := (χ (p : ZMod m)).re
    have hcast : (r : ℂ) = χ (p : ZMod m) := by
      rcases hval with h | h | h <;> simp [r, h]
    have hpow (i : ℕ) : (χ (p ^ i : ℕ)).re = r ^ i := by
      rw [Nat.cast_pow, map_pow, ← hcast, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hlocal (j : ℕ) :
        knapA1129 χ (p ^ j) = ∑ i ∈ Finset.range (j + 1), r ^ i := by
      unfold knapA1129; rw [ Nat.sum_divisors_prime_pow hp]
      exact Finset.sum_congr rfl (fun i _ => hpow i)
    have hk : r ^ k = 1 := by
      rw [← hpow, hχq, Complex.one_re]
    have hhead (u : ℕ) : 0 ≤ ∑ i ∈ Finset.range u, r ^ i := by
      rcases hval with h | h | h
      · simp only [r, h, Complex.zero_re]; positivity
      · simp only [r, h, Complex.one_re, one_pow]; positivity
      · simp only [r, h, Complex.neg_re, Complex.one_re, neg_one_geom_sum]
        split <;> norm_num
    let j := n.factorization p
    let u := n / p ^ j
    have hfac : p ^ j * u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hcop (i : ℕ) : (p ^ i).Coprime u := (Nat.coprime_ordCompl hp hn).pow_left _
    have hlocal_le : knapA1129 χ (p ^ j) ≤ knapA1129 χ (p ^ (j + k)) := by
      rw [hlocal, hlocal, show j + k + 1 = k + (j + 1) by omega,
        Finset.sum_range_add (fun i : ℕ => r ^ i) k (j + 1)]
      simp only [pow_add, hk, one_mul]
      exact le_add_of_nonneg_left (hhead k)
    calc
      _ = knapA1129 χ (p ^ j) * knapA1129 χ u := by rw [← hmul (hcop j), hfac]
      _ ≤ knapA1129 χ (p ^ (j + k)) * knapA1129 χ u :=
        mul_le_mul_of_nonneg_right hlocal_le (by
          rw [← hr]
          exact (Complex.nonneg_iff.mp (χ.zetaMul_nonneg hχ2 u)).1)
      _ = _ := by rw [← hmul (hcop (j + k)), pow_add, mul_right_comm, hfac]
  have hX1 : 1 < X := by linarith
  have hX0 : 0 < X := by linarith
  have ha0 : 0 < a := by linarith
  -- Group prime powers by their prime base and retain the least eligible power.
  let powers := (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
    (fun q : ℕ => IsPrimePow q ∧ χ (q : ZMod m) = 1)
  let primes := powers.image Nat.minFac
  let powersOf (p : ℕ) := powers.filter (fun q => q.minFac = p)
  have hnonempty (p : ℕ) (hp : p ∈ primes) : (powersOf p).Nonempty := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
  let first (p : ℕ) := if hp : p ∈ primes then (powersOf p).min' (hnonempty p hp) else 1
  have hfirst (p : ℕ) (hp : p ∈ primes) : first p ∈ powersOf p := by
    simp only [first, dite_eq_left hp]
    exact Finset.min'_mem _ _
  have hprime (p : ℕ) (hp : p ∈ primes) : p.Prime := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.minFac_prime ((Finset.mem_filter.mp hq).2.1.ne_one)
  have hpower (p q : ℕ) (hq : q ∈ powersOf p) : p ^ q.factorization p = q := by
    obtain ⟨hq, hmin⟩ := Finset.mem_filter.mp hq
    rw [← hmin]
    exact (Finset.mem_filter.mp hq).2.1.minFac_pow_factorization_eq
  have hbounds {q : ℕ} (hq : q ∈ powers) : X ^ a ≤ (q : ℝ) ∧ (q : ℝ) ≤ X ^ b :=
    ⟨Nat.ceil_le.mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1,
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2⟩
  have hfirstbounds (p : ℕ) (hp : p ∈ primes) : X ^ a ≤ (first p : ℝ) ∧ (first p : ℝ) ≤ X ^ b :=
    hbounds (Finset.mem_filter.mp (hfirst p hp)).1
  have hgeometric (p : ℕ) (hp : p ∈ primes) :
      (∑ q ∈ powersOf p, 1 / (q : ℝ)) ≤ 2 * (1 / (first p : ℝ)) := by
    let e := (first p).factorization p
    have hpp := hprime p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hinv : (1 / (p : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have hpos : 0 < 1 / (p : ℝ) := by positivity
    have hlt : 1 / (p : ℝ) < 1 := by linarith
    have hfirstPow : p ^ e = first p := hpower p _ (hfirst p hp)
    have hweight (q : ℕ) (hq : q ∈ powersOf p) :
        (1 / (p : ℝ)) ^ q.factorization p = 1 / (q : ℝ) := by
      rw [div_pow, one_pow, ← Nat.cast_pow, hpower p q hq]
    calc
      _ ≤ ∑ k ∈ Finset.Ico e (⌊X ^ b⌋₊ + 1), (1 / (p : ℝ)) ^ k := by
        apply Finset.sum_le_sum_of_injOn (fun q => q.factorization p)
        · intro q hq r hr hEq
          exact (hpower p q hq).symm.trans
            ((congrArg (fun i : ℕ => p ^ i) hEq).trans (hpower p r hr))
        · intro k hk
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
          have hf : first p ≤ q := by
            simp only [first, dite_eq_left hp]
            exact Finset.min'_le _ _ hq
          have hlow : e ≤ q.factorization p := by
            apply (Nat.pow_le_pow_iff_right hpp.one_lt).mp
            rwa [hfirstPow, hpower p q hq]
          have hhigh : q.factorization p ≤ ⌊X ^ b⌋₊ := by
            have hbq := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
            have hle : 2 ^ q.factorization p ≤ p ^ q.factorization p :=
              Nat.pow_le_pow_left hpp.two_le _
            rw [hpower p q hq] at hle
            exact Nat.lt_two_pow_self.le.trans (hle.trans hbq)
          exact Finset.mem_Ico.mpr ⟨hlow, Nat.lt_succ_of_le hhigh⟩
        · intro q hq
          exact (hweight q hq).symm.le
        · intro k _ _
          positivity
      _ ≤ (1 / (p : ℝ)) ^ e / (1 - 1 / (p : ℝ)) :=
        geom_sum_Ico_le_of_lt_one hpos.le hlt
      _ ≤ _ := by
        rw [hweight (first p) (hfirst p hp), div_le_iff₀ (sub_pos.mpr hlt)]
        have hden : 0 ≤ 1 - 2 * (1 / (p : ℝ)) := by linarith
        nlinarith [mul_nonneg (show 0 ≤ 1 / (first p : ℝ) by positivity) hden]
  have hprimeSum : posPrimePowSum1129 χ a b X ≤ 2 * ∑ p ∈ primes, 1 / (first p : ℝ) := by
    unfold posPrimePowSum1129
    change (∑ q ∈ powers, 1 / (q : ℝ)) ≤ _
    rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.minFac)
      (t := primes) (fun q hq => Finset.mem_image_of_mem _ hq) (fun q => 1 / (q : ℝ)),
      Finset.mul_sum]
    exact Finset.sum_le_sum hgeometric
  let shorts := Finset.Icc 1 ⌊X ^ 2⌋₊
  let targets := Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ (b + 2)⌋₊
  let pairs := shorts ×ˢ primes
  let prodValue (ip : ℕ × ℕ) := ip.1 * first ip.2
  have hmaps : (pairs : Set (ℕ × ℕ)).MapsTo prodValue targets := by
    intro ip hip
    obtain ⟨hi, hp⟩ := Finset.mem_product.mp hip
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hfa, hfb⟩ := hfirstbounds _ hp
    have hi1r : (1 : ℝ) ≤ ip.1 := by exact_mod_cast hi1
    have hi2r : (ip.1 : ℝ) ≤ X ^ (2 : ℕ) := (Nat.le_floor_iff (by positivity)).mp hi2
    refine Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_, (Nat.le_floor_iff (by positivity)).mpr ?_⟩
    · dsimp [prodValue]
      push_cast
      exact hfa.trans (le_mul_of_one_le_left (by positivity) hi1r)
    · dsimp [prodValue]
      rw [Nat.cast_mul, Real.rpow_add hX0, Real.rpow_two, mul_comm]
      exact mul_le_mul hfb hi2r (by positivity) (by positivity)
  -- For a fixed product the base determines the short factor.
  have hcard (v : ℕ) (hv : v ∈ targets) :
      (((pairs.filter (fun ip => prodValue ip = v)).card : ℕ) : ℝ) ≤ (b + 2) / a := by
    let pairsAt := pairs.filter (fun ip => prodValue ip = v)
    let bases := pairsAt.image Prod.snd
    have hcardEq : bases.card = pairsAt.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy he
      have hxv := (Finset.mem_filter.mp hx).2
      have hyv := (Finset.mem_filter.mp hy).2
      have hpx := (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
      have hpos : 0 < first x.2 := by
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hfirst _ hpx)).1).2.1.pos
      apply Prod.ext
      · have heq := hxv.trans hyv.symm
        dsimp [prodValue] at heq
        rw [← he] at heq
        exact Nat.eq_of_mul_eq_mul_right hpos heq
      · exact he
    have hbase (p : ℕ) (hp : p ∈ bases) : p ∈ primes ∧ first p ∣ v := by
      obtain ⟨ip, hi, rfl⟩ := Finset.mem_image.mp hp
      refine ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hi).1).2, ?_⟩
      exact ⟨ip.1, by rw [mul_comm]; exact (Finset.mem_filter.mp hi).2.symm⟩
    have hv0 : 0 < v := by
      have hv' := Nat.ceil_le.mp (Finset.mem_Icc.mp hv).1
      exact_mod_cast (show (0 : ℝ) < v from (Real.rpow_pos_of_pos hX0 _).trans_le hv')
    have hsub : bases ⊆ v.primeFactors := by
      intro p hp
      obtain ⟨hp', hd⟩ := hbase p hp
      have hpp := hprime p hp'
      refine Nat.mem_primeFactors.mpr ⟨hpp, ?_, hv0.ne'⟩
      have he : (first p).factorization p ≠ 0 := by
        intro hzero
        have hq := hpower p (first p) (hfirst p hp')
        rw [hzero, pow_zero] at hq
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hfirst p hp')).1).2.1.ne_one hq.symm
      have hq := hpower p (first p) (hfirst p hp')
      exact (dvd_pow_self p he).trans (by rwa [hq])
    have hfdiv : (∏ p ∈ bases, first p) ∣ v := by
      calc
        (∏ p ∈ bases, first p) ∣ ∏ p ∈ bases, p ^ v.factorization p := by
          apply Finset.prod_dvd_prod_of_dvd
          intro p hp
          obtain ⟨hp', hd⟩ := hbase p hp
          have hpp := hprime p hp'
          have hq := hpower p (first p) (hfirst p hp')
          rw [← hq]
          exact Nat.pow_dvd_pow p ((hpp.pow_dvd_iff_le_factorization hv0.ne').mp (by rwa [hq]))
        _ ∣ ∏ p ∈ v.primeFactors, p ^ v.factorization p :=
          Finset.prod_dvd_prod_of_subset _ _ _ hsub
        _ = v := (Nat.prod_primeFactors_pow_factorization hv0.ne').symm
    -- The product of the selected prime powers divides the fixed product.
    have hsize : X ^ (a * (bases.card : ℝ)) ≤ X ^ (b + 2) := by
      calc
        _ = ∏ p ∈ bases, X ^ a := by rw [Finset.prod_const, Real.rpow_mul hX0.le, Real.rpow_natCast]
        _ ≤ ∏ p ∈ bases, (first p : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            (fun p hp => (hfirstbounds p (hbase p hp).1).1)
        _ = ((∏ p ∈ bases, first p : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (v : ℝ) := by exact_mod_cast Nat.le_of_dvd hv0 hfdiv
        _ ≤ _ := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hv).2
    rw [← hcardEq, le_div_iff₀ ha0, mul_comm]
    exact (Real.rpow_le_rpow_left_iff hX1).mp hsize
  have hA (u : ℕ) : 0 ≤ knapA1129 χ u := knapA_nonneg1129 χ hχ u
  have hpair (ip : ℕ × ℕ) (hip : ip ∈ pairs) :
      knapA1129 χ ip.1 / (ip.1 : ℝ) * (1 / (first ip.2 : ℝ)) ≤
        knapA1129 χ (prodValue ip) / (prodValue ip : ℝ) := by
    obtain ⟨hi, hp⟩ := Finset.mem_product.mp hip
    have hu : ip.1 ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
    have hq := hpower ip.2 (first ip.2) (hfirst ip.2 hp)
    have hχq := (Finset.mem_filter.mp (Finset.mem_filter.mp (hfirst ip.2 hp)).1).2.2
    have hmono : knapA1129 χ ip.1 ≤ knapA1129 χ (prodValue ip) := by
      dsimp [prodValue]
      rw [← hq]
      exact coefficient_le_mul_prime_pow hu (hprime _ hp) (by rwa [hq])
    rw [div_mul_div_comm, mul_one, show (ip.1 : ℝ) * (first ip.2 : ℝ) =
      (prodValue ip : ℝ) by simp [prodValue]]
    exact div_le_div_of_nonneg_right hmono (by positivity)
  have hfibers :
      (∑ ip ∈ pairs, knapA1129 χ (prodValue ip) / (prodValue ip : ℝ)) ≤
        ((b + 2) / a) * ∑ v ∈ targets, knapA1129 χ v / (v : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun ip =>
      knapA1129 χ (prodValue ip) / (prodValue ip : ℝ)), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    have hsum : (∑ ip ∈ pairs.filter (fun ip => prodValue ip = v),
      knapA1129 χ (prodValue ip) / (prodValue ip : ℝ)) =
      ((pairs.filter (fun ip => prodValue ip = v)).card : ℝ) * (knapA1129 χ v / (v : ℝ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl (fun ip hip => by rw [(Finset.mem_filter.mp hip).2])
    rw [hsum]
    exact mul_le_mul_of_nonneg_right (hcard v hv) (div_nonneg (hA v) (by positivity))
  let S := ∑ u ∈ shorts, knapA1129 χ u / (u : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun u _ => div_nonneg (hA u) (by positivity))
  change S * posPrimePowSum1129 χ a b X ≤ 2 * ((b + 2) / a) *
    ∑ v ∈ targets, knapA1129 χ v / (v : ℝ)
  calc
    _ ≤ S * (2 * ∑ p ∈ primes, 1 / (first p : ℝ)) := mul_le_mul_of_nonneg_left hprimeSum hS
    _ = 2 * ∑ ip ∈ pairs, knapA1129 χ ip.1 / (ip.1 : ℝ) * (1 / (first ip.2 : ℝ)) := by
      rw [mul_left_comm, Finset.sum_product]
      congr 1
      dsimp only [S]
      rw [Finset.sum_mul_sum]
    _ ≤ 2 * ∑ ip ∈ pairs, knapA1129 χ (prodValue ip) / (prodValue ip : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpair) (by norm_num)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hfibers (by norm_num)

end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem continuous_Gamma_vertical1129 {σ : ℝ} (hσ : 1 / 2 ≤ σ) : Continuous fun t : ℝ => Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hd : DifferentiableAt ℂ Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) :=
    Complex.differentiableAt_Gamma _ (by
      intro m hh
      have := congr_arg Complex.re hh
      simp at this
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity])
  have hinner : DifferentiableAt ℝ (fun t : ℝ => (σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) t := by
    have h1' : DifferentiableAt ℝ (fun t : ℝ => ((t : ℝ) : ℂ)) t :=
      Complex.ofRealCLM.differentiableAt
    have h2' : DifferentiableAt ℝ (fun t : ℝ => ((t : ℝ) : ℂ) * Complex.I) t :=
      h1'.mul_const Complex.I
    exact h2'.const_add (σ : ℂ)
  exact ((hd.restrictScalars ℝ).comp t hinner).continuousAt


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem continuous_cpow_vertical1129 {Y β₁ : ℝ} (hY : 0 < Y) : Continuous fun t : ℝ =>
      (Y : ℂ) ^ (-((((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)) := by
  have hYc : (Y : ℂ) ≠ 0 := by simpa using hY.ne'
  have hfun : ∀ t : ℝ,
      (Y : ℂ) ^ (-((((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (Complex.log (Y : ℂ) *
          (-((((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I))) := by
    intro t
    rw [Complex.cpow_def_of_ne_zero hYc]
  simp only [hfun]
  refine Complex.continuous_exp.comp ?_
  have h1 : Continuous fun t : ℝ => ((t : ℝ) : ℂ) * Complex.I :=
    Complex.continuous_ofReal.mul_const Complex.I
  have h2 : Continuous fun t : ℝ =>
      (((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I := h1.const_add _
  exact continuous_const.mul h2.neg



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem norm_Gamma_vertical_le1129 {σ : ℝ} (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 3 / 2) (t : ℝ) : ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      Real.sqrt (2 * π) * (‖(σ : ℂ) + (t : ℂ) * Complex.I‖ + 1) *
        Real.exp (-(π * |t| / 2)) := by
  have hbase : ∀ u : ℝ, ‖Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      Real.sqrt (2 * π) * (‖(σ : ℂ) + (u : ℂ) * Complex.I‖ + 1) *
        Real.exp (-(π * u / 2)) := by
    intro u
    have hPL := LeanLab.PNTPort.ZetaZeros.norm_Gamma_le_PL
      (s := (σ : ℂ) + (u : ℂ) * Complex.I) (by simpa using h1) (by simpa using h2)
    have him : (((σ : ℂ) + (u : ℂ) * Complex.I)).im = u := by simp
    rw [him] at hPL
    have hle : ‖(σ : ℂ) + (u : ℂ) * Complex.I + 1‖ ≤ ‖(σ : ℂ) + (u : ℂ) * Complex.I‖ + 1 := by
      simpa using norm_add_le ((σ : ℂ) + (u : ℂ) * Complex.I) 1
    have h0 : 0 ≤ Real.exp (-(π * u / 2)) := (Real.exp_pos _).le
    calc ‖Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I)‖
        ≤ Real.sqrt (2 * π) * ‖(σ : ℂ) + (u : ℂ) * Complex.I + 1‖ *
            Real.exp (-(π * u / 2)) := hPL
      _ ≤ Real.sqrt (2 * π) * (‖(σ : ℂ) + (u : ℂ) * Complex.I‖ + 1) *
            Real.exp (-(π * u / 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ h0
          exact mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
  rcases le_or_gt (0 : ℝ) t with ht | ht
  · rw [abs_of_nonneg ht]
    exact hbase t
  · have hstar : star ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) = (σ : ℂ) + (t : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have e1 : Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) =
        star (Complex.Gamma ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) := by
      calc Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)
          = Complex.Gamma (star ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) := by rw [hstar]
        _ = star (Complex.Gamma ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) :=
            Complex.Gamma_conj _
    have hnorm : ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ =
        ‖(σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I‖ := by
      rw [← hstar, norm_star]
    rw [e1, norm_star, abs_of_neg ht, hnorm]
    exact hbase (-t)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem Gamma_vertical_shift_bound1129 (k : ℕ) {τ : ℝ} (h1 : 1 / 2 ≤ τ) (h2 : τ ≤ 3 / 2) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖Complex.Gamma (((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)‖ ≤
        C * (3 + |t|) ^ (k + 1) * Real.exp (-(π * |t| / 2)) := by
  induction k with
  | zero =>
      refine ⟨Real.sqrt (2 * π), Real.sqrt_pos.mpr (by positivity), fun t => ?_⟩
      have hb : ‖(τ : ℂ) + ((t : ℝ) : ℂ) * Complex.I‖ ≤ 2 + |t| := by
        refine (norm_add_le _ _).trans ?_
        have hre : ‖(τ : ℂ)‖ = τ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have h2' : ‖((t : ℝ) : ℂ) * Complex.I‖ = |t| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        rw [hre, h2']
        linarith
      have h0 : ‖(τ : ℂ) + ((t : ℝ) : ℂ) * Complex.I‖ + 1 ≤ 3 + |t| := by linarith
      have he : 0 ≤ Real.exp (-(π * |t| / 2)) := (Real.exp_pos _).le
      have hstep := norm_Gamma_vertical_le1129 h1 h2 t
      simp only [Nat.cast_zero, add_zero] at *
      refine hstep.trans ?_
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h0 (Real.sqrt_nonneg _))
        he).trans_eq ?_
      ring
  | succ k ih =>
      obtain ⟨C, hC, hCb⟩ := ih
      refine ⟨C * ((k : ℝ) + 2), by positivity, fun t => ?_⟩
      have harg : (((τ + ((k + 1) : ℕ) : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I) =
          (((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I) + 1 := by push_cast; ring
      have hne : (((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I) ≠ 0 := by
        intro hh
        have := congr_arg Complex.re hh
        simp at this
        nlinarith
      rw [harg, Complex.Gamma_add_one _ hne, norm_mul]
      have hnb : ‖((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I‖ ≤
          ((k : ℝ) + 2) * (3 + |t|) := by
        refine (norm_add_le _ _).trans ?_
        have hre : ‖(((τ + k : ℝ)) : ℂ)‖ = τ + k := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_of_pos (by linarith)
        have h2' : ‖((t : ℝ) : ℂ) * Complex.I‖ = |t| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        rw [hre, h2']
        nlinarith [abs_nonneg t, h2, (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
      have hsecond : 0 ≤ C * (3 + |t|) ^ (k + 1) * Real.exp (-(π * |t| / 2)) := by
        have := hC.le
        positivity
      calc ‖((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I‖ *
              ‖Complex.Gamma (((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)‖
          ≤ ‖((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I‖ *
              (C * (3 + |t|) ^ (k + 1) * Real.exp (-(π * |t| / 2))) :=
            mul_le_mul_of_nonneg_left (hCb t) (norm_nonneg _)
        _ ≤ (((k : ℝ) + 2) * (3 + |t|)) *
              (C * (3 + |t|) ^ (k + 1) * Real.exp (-(π * |t| / 2))) :=
            mul_le_mul_of_nonneg_right hnb hsecond
        _ ≤ (C * ((k : ℝ) + 2)) * (3 + |t|) ^ (k + 1 + 1) *
              Real.exp (-(π * |t| / 2)) := by
            have e1 : (3 + |t|) ^ (k + 1 + 1) = (3 + |t|) ^ (k + 1) * (3 + |t|) := by
              rw [pow_succ]
            rw [e1]
            exact le_of_eq (by ring)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem integrable_exp_neg_abs1129 {a : ℝ} (ha : 0 < a) : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(a * |t|))) := by
  have h1 : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(a * |t|))) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (a := -a) (by linarith) (0 : ℝ)).congr_fun ?_
      measurableSet_Ioi
    intro t ht
    show Real.exp ((-a) * t) = Real.exp (-(a * |t|))
    rw [abs_of_nonneg (le_of_lt ht)]
    congr 1
    ring
  have h2 : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(a * |t|))) (Set.Iic 0) := by
    refine (integrableOn_exp_mul_Iic ha (0 : ℝ)).congr_fun ?_ measurableSet_Iic
    intro t ht
    show Real.exp (a * t) = Real.exp (-(a * |t|))
    rw [abs_of_nonpos ht]
    congr 1
    ring
  rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem integrable_Gamma_vertical1129 {σ : ℝ} (hσ : 1 / 2 ≤ σ) : MeasureTheory.Integrable (fun t : ℝ => Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I)) := by
  set k : ℕ := ⌊σ - 1 / 2⌋₊ with hk
  set τ : ℝ := σ - k with hτ
  have hk1 : (k : ℝ) ≤ σ - 1 / 2 := Nat.floor_le (by linarith)
  have hk2 : σ - 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : 1 / 2 ≤ τ := by rw [hτ]; linarith
  have h2 : τ ≤ 3 / 2 := by rw [hτ]; linarith
  have hστ : (σ : ℂ) = ((τ + k : ℝ) : ℂ) := by rw [hτ]; push_cast; ring
  obtain ⟨C, hC, hb⟩ := Gamma_vertical_shift_bound1129 k h1 h2
  have hmaj : ∀ t : ℝ, ‖Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I)‖ ≤
      (C * ((k : ℝ) + 4) ^ (k + 1)) * Real.exp (-(|t| / 8)) := by
    intro t
    rw [hστ]
    have hy : (0 : ℝ) ≤ |t| := abs_nonneg t
    have h4 : (0 : ℝ) < (k : ℝ) + 4 := by positivity
    have hz : (3 + |t|) ≤ ((k : ℝ) + 4) * (1 + |t| / ((k : ℝ) + 4)) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ (ne_of_gt h4)]
      linarith
    have hstep : (1 + |t| / ((k : ℝ) + 4)) ^ (k + 1) ≤ Real.exp |t| := by
      have h1' : 1 + |t| / ((k : ℝ) + 4) ≤ Real.exp (|t| / ((k : ℝ) + 4)) := by
        linarith [Real.add_one_le_exp (|t| / ((k : ℝ) + 4))]
      have h2' : (1 + |t| / ((k : ℝ) + 4)) ^ (k + 1) ≤
          Real.exp (|t| / ((k : ℝ) + 4)) ^ (k + 1) :=
        pow_le_pow_left₀ (by positivity) h1' (k + 1)
      rw [← Real.exp_nat_mul] at h2'
      refine h2'.trans (Real.exp_le_exp.mpr ?_)
      have hlt : ((k : ℝ) + 1) * (|t| / ((k : ℝ) + 4)) ≤ |t| := by
        calc ((k : ℝ) + 1) * (|t| / ((k : ℝ) + 4))
            ≤ ((k : ℝ) + 4) * (|t| / ((k : ℝ) + 4)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              linarith
          _ = |t| := by field_simp
      push_cast
      exact hlt
    have hpow : (3 + |t|) ^ (k + 1) ≤ ((k : ℝ) + 4) ^ (k + 1) * Real.exp |t| := by
      calc (3 + |t|) ^ (k + 1)
          ≤ (((k : ℝ) + 4) * (1 + |t| / ((k : ℝ) + 4))) ^ (k + 1) :=
            pow_le_pow_left₀ (by positivity) hz (k + 1)
        _ = ((k : ℝ) + 4) ^ (k + 1) * (1 + |t| / ((k : ℝ) + 4)) ^ (k + 1) := by rw [mul_pow]
        _ ≤ ((k : ℝ) + 4) ^ (k + 1) * Real.exp |t| :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
    have hexp2 : Real.exp |t| * Real.exp (-(π * |t| / 2)) ≤ Real.exp (-(|t| / 8)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hp := Real.pi_gt_three
      nlinarith
    calc ‖Complex.Gamma (((τ + k : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)‖
        ≤ C * (3 + |t|) ^ (k + 1) * Real.exp (-(π * |t| / 2)) := hb t
      _ ≤ C * (((k : ℝ) + 4) ^ (k + 1) * Real.exp |t|) *
            Real.exp (-(π * |t| / 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hpow hC.le
      _ = (C * ((k : ℝ) + 4) ^ (k + 1)) *
            (Real.exp |t| * Real.exp (-(π * |t| / 2))) := by ring
      _ ≤ (C * ((k : ℝ) + 4) ^ (k + 1)) * Real.exp (-(|t| / 8)) :=
          mul_le_mul_of_nonneg_left hexp2 (by positivity)
  have hcont : Continuous fun t : ℝ =>
      Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hd : DifferentiableAt ℂ Complex.Gamma ((σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) :=
      Complex.differentiableAt_Gamma _ (by
        intro m hh
        have := congr_arg Complex.re hh
        simp at this
        nlinarith)
    have hinner : DifferentiableAt ℝ (fun t : ℝ => (σ : ℂ) + ((t : ℝ) : ℂ) * Complex.I) t := by
      have h1' : DifferentiableAt ℝ (fun t : ℝ => ((t : ℝ) : ℂ)) t :=
        Complex.ofRealCLM.differentiableAt
      have h2' : DifferentiableAt ℝ (fun t : ℝ => ((t : ℝ) : ℂ) * Complex.I) t :=
        h1'.mul_const Complex.I
      exact h2'.const_add (σ : ℂ)
    exact ((hd.restrictScalars ℝ).comp t hinner).continuousAt
  have hbaseint : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(|t| / 8))) := by
    refine (integrable_exp_neg_abs1129 (by norm_num : (0 : ℝ) < 1 / 8)).congr
      (Filter.Eventually.of_forall fun t => ?_)
    show Real.exp (-(1 / 8 * |t|)) = Real.exp (-(|t| / 8))
    congr 1
    ring
  refine MeasureTheory.Integrable.mono'
    (hbaseint.const_mul (C * ((k : ℝ) + 4) ^ (k + 1))) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => hmaj t)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem knapA_cast1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (hq : χ₁ * χ₁ = 1) (n : ℕ) :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    ((knapA1129 χ₁ n : ℝ) : ℂ) = ∑ d ∈ n.divisors, χ₁ ((d : ℕ) : ZMod m) := by
  intro knapA1129
  unfold knapA1129
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  rcases knapChar_trichotomy1129 χ₁ hq ((d : ℕ) : ZMod m) with h | h | h <;> simp [h]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem knapA_convolution1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m)
    (hq : χ₁ * χ₁ = 1) :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    LSeries.convolution (fun n : ℕ => χ₁ ((n : ℕ) : ZMod m)) (fun _ : ℕ => (1 : ℂ)) =
      fun n => ((knapA1129 χ₁ n : ℝ) : ℂ) := by
  intro knapA1129
  have hone : toArithmeticFunction (fun _ : ℕ => (1 : ℂ)) =
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
    ext m'
    by_cases hm : m' = 0 <;> simp [toArithmeticFunction, ArithmeticFunction.zeta_apply, hm]
  funext n
  unfold LSeries.convolution
  rw [hone, ArithmeticFunction.coe_mul_zeta_apply, knapA_cast1129 χ₁ hq n]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  show (if d = 0 then (0 : ℂ) else χ₁ ((d : ℕ) : ZMod m)) = χ₁ ((d : ℕ) : ZMod m)
  rw [if_neg hd0]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem knapA_LSeries1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m)
    (hq : χ₁ * χ₁ = 1) {s : ℂ} (hs : 1 < s.re) :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    LSeries (fun n => ((knapA1129 χ₁ n : ℝ) : ℂ)) s = riemannZeta s * χ₁.LFunction s := by
  intro knapA1129
  set g : ℕ → ℂ := fun n => χ₁ ((n : ℕ) : ZMod m) with hg
  have hgb : ∀ n : ℕ, n ≠ 0 → ‖g n‖ ≤ 1 := by
    intro n _
    rcases knapChar_trichotomy1129 χ₁ hq ((n : ℕ) : ZMod m) with h | h | h <;> simp [hg, h]
  have hgs : LSeriesSummable g s := LSeriesSummable_of_bounded_of_one_lt_re hgb hs
  have h1s : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by simp) hs
  have hcoef : LSeries.convolution g (fun _ : ℕ => (1 : ℂ)) =
      fun n => ((knapA1129 χ₁ n : ℝ) : ℂ) := by
    rw [hg]
    exact knapA_convolution1129 χ₁ hq
  have hzeta : LSeries (fun _ : ℕ => (1 : ℂ)) s = riemannZeta s := by
    rw [LSeries_congr (f := fun _ : ℕ => (1 : ℂ))
      (g := fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) (fun {n} hn => ?_) s,
      ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
    show (1 : ℂ) = ((ArithmeticFunction.zeta n : ℕ) : ℂ)
    rw [ArithmeticFunction.zeta_apply]
    simp [hn]
  have hL : LSeries g s = χ₁.LFunction s :=
    (DirichletCharacter.LFunction_eq_LSeries χ₁ hs).symm
  have hconv := LSeries_convolution' hgs h1s
  rw [hcoef] at hconv
  rw [hconv, hL, hzeta, mul_comm]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem knapA_summable1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m)
    (hq : χ₁ * χ₁ = 1) {s : ℂ} (hs : 1 < s.re) :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    LSeriesSummable (fun n => ((knapA1129 χ₁ n : ℝ) : ℂ)) s := by
  intro knapA1129
  have hgb : ∀ n : ℕ, n ≠ 0 → ‖χ₁ ((n : ℕ) : ZMod m)‖ ≤ 1 := by
    intro n _
    rcases knapChar_trichotomy1129 χ₁ hq ((n : ℕ) : ZMod m) with h | h | h <;> simp [h]
  have hgs : LSeriesSummable (fun n => χ₁ ((n : ℕ) : ZMod m)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re hgb hs
  have h1s : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by simp) hs
  have h := LSeriesSummable.convolution hgs h1s
  rwa [knapA_convolution1129 χ₁ hq] at h


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem mellinConvergent_exp1129 {σ : ℝ} (hσ : 0 < σ) : MellinConvergent (fun y : ℝ => (Real.exp (-y) : ℂ)) (σ : ℂ) := by
  have h := Complex.GammaIntegral_convergent (s := (σ : ℂ)) (by simpa using hσ)
  refine h.congr_fun ?_ measurableSet_Ioi
  intro t _
  simp only [smul_eq_mul]
  exact mul_comm _ _


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem mellin_exp_eq_Gamma1129 {w : ℂ} (hw : 0 < w.re) : mellin (fun y : ℝ => (Real.exp (-y) : ℂ)) w = Complex.Gamma w := by
  rw [← Complex.GammaIntegral_eq_mellin, ← Complex.Gamma_eq_integral hw]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem verticalIntegrable_exp1129 {σ : ℝ} (hσ : 1 / 2 ≤ σ) : Complex.VerticalIntegrable (mellin (fun y : ℝ => (Real.exp (-y) : ℂ))) σ := by
  have hfun : (fun y : ℝ => mellin (fun y : ℝ => (Real.exp (-y) : ℂ)) (↑σ + ↑y * Complex.I))
      = fun y : ℝ => Complex.Gamma (↑σ + ↑y * Complex.I) := by
    funext y
    refine mellin_exp_eq_Gamma1129 ?_
    simp
    linarith
  unfold Complex.VerticalIntegrable
  rw [hfun]
  exact integrable_Gamma_vertical1129 hσ


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem exp_eq_integral1129 {σ x : ℝ} (hσ : 1 / 2 ≤ σ) (hx : 0 < x) : (Real.exp (-x) : ℂ) = 1 / (2 * (π : ℂ)) *
      ∫ y : ℝ, ((x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I))) *
        Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I) := by
  have hσ0 : 0 < σ := by linarith
  have h := mellinInv_mellin_eq σ (fun y : ℝ => (Real.exp (-y) : ℂ)) hx
    (mellinConvergent_exp1129 hσ0) (verticalIntegrable_exp1129 hσ) (by fun_prop)
  have hfun : (fun y : ℝ => ((x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I))) *
        Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I)) =
      fun y : ℝ => ((x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I))) *
        mellin (fun y : ℝ => (Real.exp (-y) : ℂ)) ((σ : ℂ) + (y : ℂ) * Complex.I) := by
    funext y
    rw [mellin_exp_eq_Gamma1129 (by
      have : (((σ : ℂ) + (y : ℂ) * Complex.I)).re = σ := by simp
      linarith)]
  rw [← h, mellinInv]
  simp only [Algebra.smul_def, Algebra.algebraMap_self_apply]
  rw [hfun]
  congr 1 <;> simp [mul_comm]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem mellin_term1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) {β₁ Y : ℝ}
    (hβ1 : β₁ < 1) (hY : 0 < Y) {n : ℕ} (hn : n ≠ 0) :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    ((knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) : ℝ) : ℂ) =
      1 / (2 * (π : ℂ)) * ∫ t : ℝ,
        ((Y : ℂ) ^ (-(((2 - β₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I))) *
          Complex.Gamma (((2 - β₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          (((knapA1129 χ₁ n : ℝ) : ℂ) * (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)))) := by
  intro knapA1129
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnC : (((n : ℕ)) : ℂ) ≠ 0 := by
    have h : ((n : ℝ)) ≠ 0 := ne_of_gt hnpos
    exact_mod_cast h
  have hσ : 1 / 2 ≤ 2 - β₁ := by linarith
  have hYn : (0 : ℝ) < Y * (n : ℝ) := mul_pos hY hnpos
  have hm := exp_eq_integral1129 (σ := 2 - β₁) (x := Y * (n : ℝ)) hσ hYn
  set W : ℝ → ℂ := fun t => (((2 - β₁ : ℝ)) : ℂ) + (t : ℂ) * Complex.I with hW
  set c : ℂ := ((knapA1129 χ₁ n : ℝ) : ℂ) * (((n : ℝ) ^ (-β₁) : ℝ) : ℂ) with hc
  have hmain : ∀ t : ℝ, c * (((((Y * (n : ℝ)) : ℝ)) : ℂ) ^ (-(W t)) * Complex.Gamma (W t)) =
      ((Y : ℂ) ^ (-(W t))) * Complex.Gamma (W t) *
        (((knapA1129 χ₁ n : ℝ) : ℂ) * (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)))) := by
    intro t
    have hsplit : (((((Y * (n : ℝ)) : ℝ)) : ℂ) ^ (-(W t))) =
        ((Y : ℂ) ^ (-(W t))) * ((((n : ℝ)) : ℂ) ^ (-(W t))) := by
      have h := Complex.mul_cpow_ofReal_nonneg (a := Y) (b := (n : ℝ)) hY.le hnpos.le (-(W t))
      simpa using h
    have hcp : ((((n : ℝ) ^ (-β₁) : ℝ)) : ℂ) = (((n : ℝ)) : ℂ) ^ (-(β₁ : ℂ)) := by
      rw [Complex.ofReal_cpow hnpos.le]
      norm_num
    have hcomb : (((n : ℝ)) : ℂ) ^ (-(β₁ : ℂ)) * ((((n : ℝ)) : ℂ) ^ (-(W t))) =
        (((n : ℕ) : ℂ)) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) := by
      rw [← Complex.cpow_add _ _ (by simpa using hnC)]
      congr 1
      simp only [hW]
      push_cast
      ring
    rw [hc, hcp, hsplit, ← hcomb]
    ring
  have hcast : ((knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) : ℝ) : ℂ)
      = c * (Real.exp (-(Y * n)) : ℂ) := by
    rw [hc]
    push_cast
    ring
  rw [hcast, hm]
  rw [show c * (1 / (2 * (π : ℂ)) * ∫ t : ℝ,
        (((((Y * (n : ℝ)) : ℝ)) : ℂ) ^ (-(W t)) * Complex.Gamma (W t)))
      = 1 / (2 * (π : ℂ)) * (c * ∫ t : ℝ,
        (((((Y * (n : ℝ)) : ℝ)) : ℂ) ^ (-(W t)) * Complex.Gamma (W t))) by ring]
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => hmain t)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
set_option maxHeartbeats 1600000 in
private theorem leaf_d72_mellin_1129 :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m)
    (β₁ Y : ℝ), χ₁ * χ₁ = 1 → β₁ < 1 → 0 < Y →
      (((∑' n : ℕ, knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) : ℝ)) : ℂ) =
        1 / (2 * (π : ℂ)) * ∫ t : ℝ, knapMellin1129 χ₁ β₁ Y (2 + (t : ℂ) * Complex.I) := by
  intro knapMellin1129 knapA1129
  intro m hm0 χ₁ β₁ Y hq hβ1 hY
  haveI : NeZero m := hm0
  set W : ℝ → ℂ := fun t => (((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I with hW
  set g : ℕ → ℝ → ℂ := fun n t =>
      ((Y : ℂ) ^ (-(W t))) * Complex.Gamma (W t) *
        ((((knapA1129 χ₁ n : ℝ)) : ℂ) *
          (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I)))) with hg
  -- (1) the identity term by term
  have hterm : ∀ n : ℕ, n ≠ 0 →
      (((knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) : ℝ)) : ℂ) =
        1 / (2 * (π : ℂ)) * ∫ t : ℝ, g n t := by
    intro n hn
    have h := mellin_term1129 (χ₁ := χ₁) (β₁ := β₁) (Y := Y) hβ1 hY (n := n) hn
    simpa [hg, hW, knapA1129] using h
  have hzero : ∀ t : ℝ, g 0 t = 0 := by
    intro t; simp [hg, knapA_zero1129, knapA1129]
  have hterm0 : (((knapA1129 χ₁ 0 * (((0 : ℕ) : ℝ)) ^ (-β₁) * Real.exp (-(Y * ((0 : ℕ) : ℝ))) : ℝ)) : ℂ) =
      1 / (2 * (π : ℂ)) * ∫ t : ℝ, g 0 t := by
    simp [hzero, knapA_zero1129, knapA1129]
  -- (2) `a_n ≥ 0` and `a_n ≤ n`
  have ha_le : ∀ n : ℕ, knapA1129 χ₁ n ≤ n := by
    intro n
    unfold knapA1129
    calc ∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re ≤ ∑ d ∈ n.divisors, (1 : ℝ) :=
          Finset.sum_le_sum fun d _ => by
            rcases knapChar_trichotomy1129 χ₁ hq ((d : ℕ) : ZMod m) with h | h | h <;> simp [h]
      _ = n.divisors.card := by simp
      _ ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  -- (3) the real series is summable
  obtain ⟨K, hK⟩ : ∃ K : ℕ, -β₁ ≤ (K : ℝ) := exists_nat_ge (-β₁)
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (K + 1) * Real.exp (-(Y * n))) := by
    simpa using Real.summable_pow_mul_exp_neg_nat_mul (K + 1) hY
  have hreal_summ : Summable (fun n : ℕ =>
      knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n))) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hbase
    · exact mul_nonneg (mul_nonneg (knapA_nonneg1129 χ₁ hq n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (Real.exp_pos _).le
    · rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0; simp [knapA_zero1129, knapA1129]
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hp : (n : ℝ) ^ (-β₁) ≤ (n : ℝ) ^ K := by
          rw [← Real.rpow_natCast (n : ℝ) K]
          exact Real.rpow_le_rpow_of_exponent_le hn1 hK
        have ha0 : 0 ≤ knapA1129 χ₁ n := knapA_nonneg1129 χ₁ hq n
        have hK0 : 0 ≤ (n : ℝ) ^ K := pow_nonneg (Nat.cast_nonneg n) K
        have step1 : knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) ≤ (n : ℝ) * (n : ℝ) ^ K := by
          have h1 : knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) ≤ knapA1129 χ₁ n * (n : ℝ) ^ K :=
            mul_le_mul_of_nonneg_left hp ha0
          have h2 : knapA1129 χ₁ n * (n : ℝ) ^ K ≤ (n : ℝ) * (n : ℝ) ^ K :=
            mul_le_mul_of_nonneg_right (ha_le n) hK0
          linarith
        calc knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n))
            ≤ ((n : ℝ) * (n : ℝ) ^ K) * Real.exp (-(Y * n)) :=
              mul_le_mul_of_nonneg_right step1 (Real.exp_pos _).le
          _ = (n : ℝ) ^ (K + 1) * Real.exp (-(Y * n)) := by
              rw [pow_succ]; ring
  -- (4) `∑ a_n n^(-2)` is summable, from the L-series at `s = 2`
  have hLs := knapA_summable1129 (m := m) (χ₁ := χ₁) hq (s := (2 : ℂ)) (by norm_num)
  have hterm_norm : ∀ n : ℕ,
      ‖LSeries.term (fun n => ((knapA1129 χ₁ n : ℝ) : ℂ)) (2 : ℂ) n‖ =
        knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; simp [LSeries.term, knapA_zero1129]
    · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [LSeries.norm_term_eq, if_neg hn.ne', Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (knapA_nonneg1129 χ₁ hq n)]
      have h2 : ((2 : ℂ)).re = 2 := by simp
      rw [h2, Real.rpow_neg (le_of_lt hnpos), div_eq_mul_inv]
  have hb_summable : Summable (fun n : ℕ => knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) :=
    hLs.norm.congr hterm_norm
  -- (5) continuity and integrability of the integrand
  have hWcont : Continuous W := by
    have h1 : Continuous fun t : ℝ => ((t : ℝ) : ℂ) * Complex.I :=
      Complex.continuous_ofReal.mul_const Complex.I
    have h2 : Continuous fun t : ℝ =>
        (((2 - β₁ : ℝ)) : ℂ) + ((t : ℝ) : ℂ) * Complex.I := h1.const_add _
    simpa [hW] using h2
  have hGcont : Continuous fun t : ℝ => Complex.Gamma (W t) := by
    have h := continuous_Gamma_vertical1129 (σ := 2 - β₁) (by linarith)
    simpa [hW] using h
  have hYcont : Continuous fun t : ℝ => (Y : ℂ) ^ (-(W t)) := by
    have h := continuous_cpow_vertical1129 (Y := Y) (β₁ := β₁) hY
    simpa [hW] using h
  have hcontg : ∀ n : ℕ, Continuous fun t : ℝ => g n t := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      have hzz : (fun t : ℝ => g 0 t) = fun _ => 0 := by
        funext t; simp [hg, knapA_zero1129, knapA1129]
      rw [hzz]; exact continuous_const
    · have hnc : ((n : ℕ) : ℂ) ≠ 0 := by
        simp only [ne_eq, Nat.cast_eq_zero]; exact hn.ne'
      have hN : Continuous fun t : ℝ =>
          (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I))) := by
        have hfun : ∀ t : ℝ,
            (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I))) =
              Complex.exp (Complex.log ((n : ℕ) : ℂ) *
                (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I))) := by
          intro t
          rw [Complex.cpow_def_of_ne_zero hnc]
        simp only [hfun]
        refine Complex.continuous_exp.comp ?_
        have h1 : Continuous fun t : ℝ => ((t : ℝ) : ℂ) * Complex.I :=
          Complex.continuous_ofReal.mul_const Complex.I
        have h2 : Continuous fun t : ℝ => ((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I) :=
          h1.const_add _
        exact continuous_const.mul h2.neg
      have hshape : (fun t : ℝ => g n t) = fun t =>
          ((Y : ℂ) ^ (-(W t))) * Complex.Gamma (W t) *
            ((((knapA1129 χ₁ n : ℝ)) : ℂ) *
              (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I)))) := by
        funext t; simp [hg]
      rw [hshape]
      exact (hYcont.mul hGcont).mul (continuous_const.mul hN)
  have hGint : MeasureTheory.Integrable (fun t : ℝ => Complex.Gamma (W t)) := by
    have h := integrable_Gamma_vertical1129 (σ := 2 - β₁) (by linarith)
    simpa [hW] using h
  have hGnorm_int : MeasureTheory.Integrable (fun t : ℝ => ‖Complex.Gamma (W t)‖) :=
    hGint.norm
  have hYnorm : ∀ t : ℝ, ‖(Y : ℂ) ^ (-(W t))‖ = Y ^ (β₁ - 2) := by
    intro t
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]
    congr 1
    simp [hW]
  have hNnorm : ∀ n : ℕ, n ≠ 0 → ∀ t : ℝ,
      ‖(((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I)))‖ =
        (n : ℝ) ^ (-2 : ℝ) := by
    intro n hn t
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hcast : (((n : ℕ) : ℂ)) = (((n : ℝ)) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
    congr 1
    simp
  have hbound : ∀ (n : ℕ) (t : ℝ), ‖g n t‖ ≤
      (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) * ‖Complex.Gamma (W t)‖ := by
    intro n t
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; simp [hg, knapA_zero1129, knapA1129]
    · have han : 0 ≤ knapA1129 χ₁ n := knapA_nonneg1129 χ₁ hq n
      have hgv : g n t = ((Y : ℂ) ^ (-(W t))) * Complex.Gamma (W t) *
          ((((knapA1129 χ₁ n : ℝ)) : ℂ) *
            (((n : ℕ) : ℂ) ^ (-((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I)))) := by
        simp [hg]
      rw [hgv]
      simp only [norm_mul, hYnorm t, hNnorm n hn.ne' t, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg han]
      refine le_of_eq ?_
      ring
  have hIntg : ∀ n : ℕ, MeasureTheory.Integrable (fun t : ℝ => g n t) := by
    intro n
    have hb : MeasureTheory.Integrable (fun t : ℝ =>
        (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) * ‖Complex.Gamma (W t)‖) :=
      hGnorm_int.const_mul _
    refine MeasureTheory.Integrable.mono' hb ((hcontg n).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    exact hbound n t
  have hint_le : ∀ n : ℕ, ∫ t : ℝ, ‖g n t‖ ≤
      (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) *
        ∫ t : ℝ, ‖Complex.Gamma (W t)‖ := by
    intro n
    calc ∫ t : ℝ, ‖g n t‖ ≤
          ∫ t : ℝ, (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) *
            ‖Complex.Gamma (W t)‖ :=
          MeasureTheory.integral_mono_ae (hIntg n).norm (hGnorm_int.const_mul _)
            (Filter.Eventually.of_forall fun t => hbound n t)
      _ = (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) *
            ∫ t : ℝ, ‖Complex.Gamma (W t)‖ := MeasureTheory.integral_const_mul _ _
  have hSumm : Summable (fun n : ℕ => ∫ t : ℝ, ‖g n t‖) := by
    have hprod : Summable (fun n : ℕ =>
        Y ^ (β₁ - 2) * (knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ))) :=
      hb_summable.mul_left (Y ^ (β₁ - 2))
    have hbJ : Summable (fun n : ℕ =>
        (Y ^ (β₁ - 2) * knapA1129 χ₁ n * (n : ℝ) ^ (-2 : ℝ)) *
          ∫ t : ℝ, ‖Complex.Gamma (W t)‖) := by
      refine (hprod.mul_right (∫ t : ℝ, ‖Complex.Gamma (W t)‖)).congr fun n => ?_
      ring
    exact Summable.of_nonneg_of_le (fun n => MeasureTheory.integral_nonneg fun t => norm_nonneg _)
      hint_le hbJ
  -- (6) the pointwise identity
  have hpoint : ∀ t : ℝ, ∑' n : ℕ, g n t =
      knapMellin1129 χ₁ β₁ Y (2 + (t : ℂ) * Complex.I) := by
    intro t
    have hs : (1 : ℝ) < (2 + ((t : ℝ) : ℂ) * Complex.I).re := by simp
    have hL := knapA_LSeries1129 (m := m) (χ₁ := χ₁) hq
      (s := (2 + ((t : ℝ) : ℂ) * Complex.I)) hs
    have hsplit : ∀ n : ℕ, g n t = ((Y : ℂ) ^ (-(W t))) * Complex.Gamma (W t) *
        ((((knapA1129 χ₁ n : ℝ)) : ℂ) /
          (((n : ℕ) : ℂ) ^ ((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I))) := by
      intro n
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0; simp [hg, knapA_zero1129, knapA1129]
      · simp only [hg, Complex.cpow_neg, div_eq_mul_inv]
    have hf0 : ((fun n : ℕ => ((knapA1129 χ₁ n : ℝ) : ℂ)) 0) = 0 := by
      simp [knapA_zero1129, knapA1129]
    have hsum_eq : ∑' n : ℕ, (((knapA1129 χ₁ n : ℝ)) : ℂ) /
          (((n : ℕ) : ℂ) ^ ((2 : ℂ) + ((t : ℝ) : ℂ) * Complex.I)) =
        riemannZeta (2 + ((t : ℝ) : ℂ) * Complex.I) *
          χ₁.LFunction (2 + ((t : ℝ) : ℂ) * Complex.I) := by
      rw [← hL, LSeries_def₀ hf0]
    rw [funext hsplit, tsum_mul_left, hsum_eq]
    have hA : (Y : ℂ) ^ (-(W t)) =
        (Y : ℂ) ^ ((β₁ : ℂ) - (2 + ((t : ℝ) : ℂ) * Complex.I)) := by
      congr 1
      simp only [hW]
      push_cast
      ring
    have hB : Complex.Gamma (W t) =
        Complex.Gamma ((2 + ((t : ℝ) : ℂ) * Complex.I) - (β₁ : ℂ)) := by
      congr 1
      simp only [hW]
      push_cast
      ring
    rw [hA, hB]
    unfold knapMellin1129
    ring
  -- (7) assembly
  have hchain : (((∑' n : ℕ, knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) : ℝ)) : ℂ) =
      1 / (2 * (π : ℂ)) * ∑' n : ℕ, ∫ t : ℝ, g n t := by
    rw [Complex.ofReal_tsum]
    rw [tsum_congr fun n => ?_]
    · rw [tsum_mul_left]
    · rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0; exact hterm0
      · exact hterm n hn.ne'
  rw [hchain, MeasureTheory.integral_tsum_of_summable_integral_norm hIntg hSumm]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpoint)]



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
private theorem norm_gamma_shifted_negative (β t : ℝ) (hlo : 3 / 4 ≤ β) (hhi : β < 1) : ‖Gamma ((-1 / 2 : ℂ) + (t : ℂ) * I - (β : ℂ))‖ ≤
      8 * Real.sqrt (2 * π) * (1 + |t|) * Real.exp (-(π * |t| / 2)) := by
  let z : ℂ := (-1 / 2 : ℂ) + (t : ℂ) * I - (β : ℂ)
  have hre : z.re = -1 / 2 - β := by norm_num [z]
  have him : z.im = t := by norm_num [z]
  have h1re : 0 < -(z.re) := by rw [hre]; linarith
  have h2re : 0 < -((z + 1).re) := by simp only [add_re, hre, one_re]; linarith
  have h1 : (5 / 4 : ℝ) ≤ ‖z‖ :=
    le_trans (by rw [abs_of_neg (neg_pos.mp h1re), hre]; linarith) (abs_re_le_norm z)
  have h2 : (1 / 4 : ℝ) ≤ ‖z + 1‖ :=
    le_trans (by rw [abs_of_neg (neg_pos.mp h2re), add_re, hre, one_re]; linarith) (abs_re_le_norm (z + 1))
  have h1n : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have h2n : z + 1 ≠ 0 := norm_pos_iff.1 (by linarith)
  let w := z + 1 + 1
  have hwre : w.re = 3 / 2 - β := by simp only [w, add_re, hre, one_re]; ring
  have hwim : w.im = t := by simp [w, him]
  have hb : ‖Gamma w‖ ≤ Real.sqrt (2 * π) * ‖w + 1‖ * Real.exp (-(π * |t| / 2)) := by
    have h := LeanLab.Linnik1951.gamma_absolute_decay442 w
      (by rw [hwre]; linarith) (by rw [hwre]; linarith)
    simpa only [hwim] using h
  have hwb : ‖w + 1‖ ≤ 2 * (1 + |t|) := by
    refine (Complex.norm_le_abs_re_add_abs_im (w + 1)).trans ?_
    simp only [add_re, hwre, one_re, add_im, hwim, one_im, add_zero,
      abs_of_pos (by linarith : 0 < 3 / 2 - β + 1)]
    linarith [abs_nonneg t]
  have hΓeq : ‖Gamma w‖ = ‖z + 1‖ * ‖z‖ * ‖Gamma z‖ := by
    dsimp [w]
    rw [Gamma_add_one (z + 1) h2n, Gamma_add_one z h1n, norm_mul, norm_mul]
    ring
  have hmul : (1 / 4 : ℝ) ≤ ‖z + 1‖ * ‖z‖ := by
    have ht := mul_le_mul h2 h1 (by norm_num : (0 : ℝ) ≤ 5 / 4) (norm_nonneg (z + 1))
    linarith
  have hΓ : (1 / 4 : ℝ) * ‖Gamma z‖ ≤ Real.sqrt (2 * π) * (2 * (1 + |t|)) *
      Real.exp (-(π * |t| / 2)) :=
    (mul_le_mul_of_nonneg_right hmul (norm_nonneg _)).trans
      (hΓeq ▸ hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hwb (Real.sqrt_nonneg _)) (Real.exp_pos _).le))
  change ‖Gamma z‖ ≤ _
  linarith



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
private theorem changeLevel_euler_bound {q m : ℕ} [NeZero q] [NeZero m]
    (hqm : q ∣ m) (ψ : DirichletCharacter ℂ q) (s : ℂ) (hs : -1 / 2 ≤ s.re) : ‖∏ p ∈ m.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s))‖ ≤ 2 * (m / q : ℕ) := by
  classical
  let P := m.primeFactors.filter (fun p => ¬ p ∣ q)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ ¬ p ∣ q :=
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have hdiv : ∏ p ∈ P, p ∣ m / q := by
    refine (Finset.prod_dvd_prod_of_subset _ _ id (show P ⊆ (m / q).primeFactors from ?_)).trans
      (Nat.prod_primeFactors_dvd _)
    intro p hp
    have hpm := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hm : q * (m / q) = m := Nat.mul_div_cancel' hqm
    rw [← hm] at hpm
    exact Nat.mem_primeFactors.mpr ⟨(hP p hp).1, ((hP p hp).1.dvd_mul.mp hpm).resolve_left
      (hP p hp).2, by
      intro hz
      rw [hz, mul_zero] at hm
      exact NeZero.ne m hm.symm⟩
  have hnorm (p : ℕ) (hp : p ∈ P) :
      ‖1 - ψ p * (p : ℂ) ^ (-s)‖ ≤ 1 + Real.sqrt p := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).1.one_le
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖ψ p * (p : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_one, norm_mul, norm_natCast_cpow_of_pos (hP p hp).1.pos, neg_re, Real.sqrt_eq_rpow]
        exact add_le_add_right ((mul_le_of_le_one_left (by positivity) (ψ.norm_le_one _)).trans
          (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith))) 1
  have heuler : (∏ p ∈ m.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s))) =
      ∏ p ∈ P, (1 - ψ p * (p : ℂ) ^ (-s)) := by
    rw [show P = m.primeFactors.filter (fun p => ¬ p ∣ q) from rfl, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p hp
    by_cases h : p ∣ q
    · have hn : ¬ IsUnit (p : ZMod q) := by
        rw [ZMod.isUnit_iff_coprime, (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd]
        exact not_not_intro h
      simp [h, MulChar.map_nonunit _ hn]
    · simp [h]
  have hfac (p : ℕ) (hp : p ∈ P) : 1 + Real.sqrt (p : ℝ) ≤ (if p = 2 then (2 : ℝ) else 1) * (p : ℝ) := by
    by_cases he : p = 2
    · subst p
      have : Real.sqrt 2 ≤ 3 := Real.sqrt_le_iff.2 (by norm_num)
      norm_num
      linarith
    · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from by
        have := (hP p hp).1.two_le
        omega)
      have hr : Real.sqrt (p : ℝ) ≤ (p : ℝ) - 1 :=
        Real.sqrt_le_iff.2 ⟨by linarith, by
          nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) - 3 by linarith) (Nat.cast_nonneg p : 0 ≤ (p : ℝ))]⟩
      simp [he]
      linarith
  rw [heuler, norm_prod]
  calc
    _ ≤ ∏ p ∈ P, (if p = 2 then (2 : ℝ) else 1) * (p : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      exact fun p hp => (hnorm p hp).trans (hfac p hp)
    _ = (∏ p ∈ P, (if p = 2 then (2 : ℝ) else 1)) * (∏ p ∈ P, (p : ℝ)) :=
      Finset.prod_mul_distrib
    _ ≤ 2 * (m / q : ℕ) := by
      have hconst : (∏ p ∈ P, (if p = 2 then (2 : ℝ) else 1)) ≤ 2 := by
        rw [← Finset.prod_filter]
        by_cases hmem : 2 ∈ P
        · have he : P.filter (fun p => p = 2) = {2} := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · exact And.right
            · rintro rfl
              exact ⟨hmem, rfl⟩
          simp [he]
        · have he : P.filter (fun p => p = 2) = ∅ := Finset.filter_eq_empty_iff.mpr (by
            intro p hp h
            exact hmem (h ▸ hp))
          rw [he]
          norm_num
      have hp : (∏ p ∈ P, p) ≤ m / q := by
        apply Nat.le_of_dvd _ hdiv
        exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) hqm)
          (Nat.pos_of_ne_zero (NeZero.ne q))
      gcongr
      rw [← Nat.cast_prod]
      exact_mod_cast hp



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
private theorem norm_gammaReal_left_ratio (s : ℂ) (hs : s.re = -1 / 2) (a : ℕ)
    (ha : a = 0 ∨ a = 1) : ‖Gammaℝ (1 - s + a) / Gammaℝ (s + a)‖ ≤ 1 + |s.im| := by
  let z := s + (a : ℂ)
  have hzre : z.re = -1 / 2 + (a : ℝ) := by simp [z, hs]
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, zero_re] at hzre
    rcases ha with rfl | rfl <;> norm_num at hzre
  have hΓ0 : Gammaℝ z ≠ 0 := by
    intro hzero
    obtain ⟨n, hz⟩ := Gammaℝ_eq_zero_iff.mp hzero
    have hre := congrArg Complex.re hz
    simp [hzre] at hre
    rcases ha with rfl | rfl <;> push_cast at hre <;>
      linarith [Nat.cast_nonneg (α := ℝ) n, show (1 : ℝ) ≤ (n : ℝ) by
        rcases n.eq_zero_or_pos with rfl | hn
        · norm_num at hre
        · exact_mod_cast hn]
  have hrel : 1 - s + (a : ℂ) = conj z + 2 := by
    apply Complex.ext
    · simp [z, hs]
      ring
    · simp [z]
  rw [hrel, Gammaℝ_add_two ((map_ne_zero _).2 hz0), norm_div, norm_div, norm_div, norm_mul,
    Gammaℝ_conj, norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]
  have hnorm : ‖z‖ ≤ 1 + |s.im| := by
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rcases ha with rfl | rfl <;> norm_num [z, hs]
  change ‖Gammaℝ z‖ * ‖conj z‖ / 2 / π / ‖Gammaℝ z‖ ≤ _
  rw [norm_conj, show ‖Gammaℝ z‖ * ‖z‖ / 2 / π / ‖Gammaℝ z‖ = ‖z‖ / (2 * π) by
    field_simp [norm_ne_zero_iff.mpr hΓ0, Real.pi_ne_zero]]
  exact (div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])).trans hnorm


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
private theorem norm_primitive_rootNumber {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) : ‖χ.rootNumber‖ = 1 := by
  classical
  have hτ : ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt q := by
    rw [← LeanLab.PNTPort.LargeSieve.normSq_gaussSum_of_isPrimitive hp, Real.sqrt_sq (norm_nonneg _)]
  have hq : ‖((q : ℂ)) ^ ((1 / 2 : ℂ))‖ = Real.sqrt q := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q)), Real.sqrt_eq_rpow]
    norm_num
  have hI : ‖(Complex.I) ^ (if χ.Even then 0 else 1)‖ = 1 := by
    split_ifs <;> simp
  rw [DirichletCharacter.rootNumber, norm_div, norm_div, hτ, hq, hI, div_one]
  exact div_self (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))).ne'


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
private theorem quadratic_LFunction_fe {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hχ : χ * χ = 1)
    (s : ℂ) (hds : 0 < (1 - s).re) (hs : s ≠ 0 ∨ q ≠ 1)
    (a : ℕ) (hpar : (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1)) : χ.LFunction s =
      (q : ℂ) ^ (1 - s - 1 / 2) * χ.rootNumber * χ.LFunction (1 - s) *
        (Gammaℝ (1 - s + a) / Gammaℝ (s + a)) := by
  have hInv : χ⁻¹ = χ := (eq_inv_of_mul_eq_one_left hχ).symm
  have hF (w : ℂ) : χ.gammaFactor w = Gammaℝ (w + a) := by
    rcases hpar with ⟨he, rfl⟩ | ⟨ho, rfl⟩
    · simp [he.gammaFactor_def]
    · simp [ho.gammaFactor_def]
  have ha0 : 0 < (1 - s + (a : ℂ)).re := by
    rw [add_re, natCast_re]
    exact add_pos_of_pos_of_nonneg hds (Nat.cast_nonneg _)
  have hdual : χ.completedLFunction (1 - s) = χ.LFunction (1 - s) * Gammaℝ (1 - s + a) := by
    have hd0 : 1 - s ≠ 0 := by intro hz; rw [hz, zero_re] at hds; exact (lt_irrefl 0) hds
    have h := χ.LFunction_eq_completed_div_gammaFactor (1 - s) (.inl hd0)
    rw [hF, eq_div_iff (Gammaℝ_ne_zero_of_re_pos ha0)] at h
    exact h.symm
  have hfe := hp.completedLFunction_one_sub (1 - s)
  rw [sub_sub_cancel, hInv, hdual] at hfe
  rw [χ.LFunction_eq_completed_div_gammaFactor s hs, hF, hfe]
  simp only [div_eq_mul_inv]
  ring


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
private theorem primitive_quadratic_LFunction_left_bound {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hχ : χ * χ = 1)
    (s : ℂ) (hs : s.re = -1 / 2) : ‖χ.LFunction s‖ ≤ (q : ℝ) * Z * (1 + |s.im|) := by
  have hds : (1 - s).re = 3 / 2 := by simp [hs]; norm_num
  have hs0 : s ≠ 0 := by intro he; rw [he, zero_re] at hs; norm_num at hs
  have hq : ‖(q : ℂ) ^ (1 - s - 1 / 2)‖ = (q : ℝ) := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q))]
    simp [hs]
    norm_num
  have hdLine : 1 - s = (3 : ℂ) / 2 + I * (-(s.im) : ℝ) := by
    apply Complex.ext <;> norm_num [hs]
  have hd : ‖χ.LFunction (1 - s)‖ ≤ Z := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by rw [hds]; norm_num), hdLine]
    exact norm_LSeries_le_Z (fun n => χ.norm_le_one _) (-s.im)
  obtain ⟨a, hp'⟩ : ∃ a : ℕ, (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1) := by
    rcases χ.even_or_odd with he | ho
    · exact ⟨0, .inl ⟨he, rfl⟩⟩
    · exact ⟨1, .inr ⟨ho, rfl⟩⟩
  rw [quadratic_LFunction_fe hp hχ s (by rw [hds]; norm_num) (.inl hs0) a hp',
    norm_mul, norm_mul, norm_mul, hq, norm_primitive_rootNumber hp, mul_one]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
    (norm_gammaReal_left_ratio s hs a (hp'.imp And.right And.right))
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) Z_pos.le)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
private theorem quadratic_primitiveCharacter_sq {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ * χ = 1) : χ.primitiveCharacter * χ.primitiveCharacter = 1 := by
  apply DirichletCharacter.changeLevel_injective χ.conductor_dvd_level
  rw [map_mul, map_one, DirichletCharacter.changeLevel_primitiveCharacter, hχ]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
private theorem quadratic_LFunction_left_bound {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ * χ = 1)
    (s : ℂ) (hs : s.re = -1 / 2) : ‖χ.LFunction s‖ ≤ 2 * (m : ℝ) * Z * (1 + |s.im|) := by
  have hs1 : s ≠ 1 := by intro he; rw [he, one_re] at hs; norm_num at hs
  let q := χ.conductor
  have : NeZero q := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have hq := χ.conductor_dvd_level
  have he : (q : ℝ) * (m / q : ℕ) = m := by
    exact_mod_cast Nat.mul_div_cancel' hq
  have hψ := primitive_quadratic_LFunction_left_bound χ.primitiveCharacter_isPrimitive
    (quadratic_primitiveCharacter_sq χ hχ) s hs
  have hf := changeLevel_euler_bound hq ψ s (le_of_eq hs.symm)
  rw [← DirichletCharacter.changeLevel_primitiveCharacter χ,
    DirichletCharacter.LFunction_changeLevel _ _ (.inr hs1), norm_mul]
  calc
    _ ≤ ((q : ℝ) * Z * (1 + |s.im|)) * (2 * ↑(m / q)) :=
      mul_le_mul hψ hf (norm_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) Z_pos.le) (by positivity))
    _ = _ := by
      rw [show (q : ℝ) * Z * (1 + |s.im|) * (2 * ↑(m / q)) =
        2 * ((q : ℝ) * ↑(m / q)) * Z * (1 + |s.im|) by ring, he]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
private theorem gammaReal_ratio_bounded_on_real (a : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, -(1 / 4 : ℝ) ≤ u → u ≤ 0 →
      ‖Gammaℝ (1 - (u : ℂ) + a) / Gammaℝ ((u : ℂ) + a)‖ ≤ B := by
  let K := Set.Icc (-(1 / 4 : ℝ)) 0
  let f := fun u : ℝ => Gammaℝ (1 - (u : ℂ) + a) / Gammaℝ ((u : ℂ) + a)
  have hc : ContinuousOn (fun u => ‖f u‖) K := by
    intro u hu
    have hz : 0 < (1 - (u : ℂ) + (a : ℂ)).re := by
      have hu' : u ≤ 0 := hu.2
      simp
      linarith [Nat.cast_nonneg (α := ℝ) a]
    have hInv : Continuous (fun w : ℂ => (Gammaℝ w)⁻¹) :=
      differentiable_Gammaℝ_inv.continuous
    have hdu : ContinuousAt (fun u : ℝ => (Gammaℝ (1 - (u : ℂ) + a))⁻¹) u :=
      (hInv.comp (by fun_prop)).continuousAt
    have hn : ContinuousAt (fun u : ℝ => Gammaℝ (1 - (u : ℂ) + a)) u := by
      have h := hdu.inv₀ (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))
      change ContinuousAt (fun y : ℝ => ((Gammaℝ (1 - (y : ℂ) + a))⁻¹)⁻¹) u at h
      simpa only [inv_inv] using h
    have hd : Continuous (fun u : ℝ => (Gammaℝ ((u : ℂ) + a))⁻¹) :=
      hInv.comp (by fun_prop)
    exact (hn.mul hd.continuousAt).norm.continuousWithinAt
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show K.Nonempty from ⟨0, by norm_num [K]⟩) hc
  exact ⟨‖f u₀‖ + 1, by positivity, fun u hlo hhi =>
    le_trans (hmax (show u ∈ K from ⟨hlo, hhi⟩)) (le_add_of_nonneg_right zero_le_one)⟩


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
private theorem norm_LFunction_real_ge_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (u : ℝ) (hu : 1 ≤ u) : ‖χ.LFunction (u : ℂ)‖ ≤ u * (Real.log q + 1) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) < q := one_pos.trans_le hq1
  have hu0 : 0 < u := one_pos.trans_le hu
  have hA (t : ℝ) (ht : 0 ≤ t) : ‖A χ t‖ ≤ t := by
    unfold A
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ‖χ (n : ZMod q)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℝ) :=
        Finset.sum_le_sum fun n _ => χ.norm_le_one _
      _ ≤ t := by simpa using Nat.floor_le ht
  let f : ℝ → ℂ := fun t => A χ t * (t : ℂ) ^ (-((u : ℂ) + 1))
  have hfn (t : ℝ) (ht : 1 < t) : ‖f t‖ ≤ ‖A χ t‖ * t ^ (-2 : ℝ) := by
    rw [show f t = A χ t * (t : ℂ) ^ (-((u : ℂ) + 1)) from rfl,
      norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]
    simp only [neg_re, add_re, ofReal_re, one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith))
      (norm_nonneg _)
  have hfmeas : Measurable f := (measurable_A χ).mul (by fun_prop)
  have hshort (t : ℝ) (ht : t ∈ Ioc 1 (q : ℝ)) : ‖f t‖ ≤ t⁻¹ := by
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    have htiden : t * t ^ (-2 : ℝ) = t⁻¹ := by
      calc
        _ = t ^ (1 : ℝ) * t ^ (-2 : ℝ) := by rw [Real.rpow_one]
        _ = t⁻¹ := by rw [← Real.rpow_add ht0]; norm_num [Real.rpow_neg_one]
    exact (hfn t ht.1).trans ((mul_le_mul_of_nonneg_right (hA t ht0.le) (by positivity)).trans_eq htiden)
  have htail (t : ℝ) (ht : t ∈ Ioi (q : ℝ)) : ‖f t‖ ≤ (q : ℝ) * t ^ (-2 : ℝ) :=
    (hfn t (hq1.trans_lt ht)).trans (mul_le_mul_of_nonneg_right (norm_A_le hχ _) (by
      have ht0 : 0 ≤ t := hq0.le.trans ht.le
      positivity))
  have hshortI : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc 1 (q : ℝ)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hq1).mp
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le hq1] at ht
    exact (continuousAt_inv₀ (ne_of_gt (zero_lt_one.trans_le ht.1))).continuousWithinAt
  have htailI : IntegrableOn (fun t : ℝ => (q : ℝ) * t ^ (-2 : ℝ)) (Ioi (q : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hq0).const_mul _
  have hmS : ∀ᵐ t ∂volume.restrict (Ioc 1 (q : ℝ)), ‖f t‖ ≤ t⁻¹ :=
    (ae_restrict_mem measurableSet_Ioc).mono hshort
  have hmT : ∀ᵐ t ∂volume.restrict (Ioi (q : ℝ)), ‖f t‖ ≤ (q : ℝ) * t ^ (-2 : ℝ) :=
    (ae_restrict_mem measurableSet_Ioi).mono htail
  have hs1 : IntegrableOn f (Ioc 1 (q : ℝ)) := hshortI.mono' hfmeas.aestronglyMeasurable hmS
  have ht1 : IntegrableOn f (Ioi (q : ℝ)) := htailI.mono' hfmeas.aestronglyMeasurable hmT
  have hfirst : ‖∫ t in Ioc 1 (q : ℝ), f t‖ ≤ Real.log q := by
    have h := norm_integral_le_of_norm_le hshortI hmS
    have he : (∫ t in Ioc 1 (q : ℝ), t⁻¹) = Real.log q := by
      rw [← intervalIntegral.integral_of_le hq1, integral_inv_of_pos zero_lt_one hq0, div_one]
    rwa [he] at h
  have hsecond : ‖∫ t in Ioi (q : ℝ), f t‖ ≤ 1 := by
    have h := norm_integral_le_of_norm_le htailI hmT
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hq0] at h
    norm_num [Real.rpow_neg_one, hq0.ne'] at h
    exact h
  rw [LFunction_eq_integral hχ (by simpa using hu0), norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0.le]
  change u * ‖∫ t in Ioi (1 : ℝ), f t‖ ≤ _
  rw [← Ioc_union_Ioi_eq_Ioi hq1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hs1 ht1]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hfirst hsecond)) hu0.le



end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
private theorem quadratic_LFunction_real_left_bound : ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m),
      χ ≠ 1 → χ * χ = 1 → ∀ u : ℝ, -(1 / 4 : ℝ) ≤ u → u ≤ 0 →
      ‖χ.LFunction (u : ℂ)‖ ≤ C * m := by
  obtain ⟨B₀, hB₀, h₀⟩ := gammaReal_ratio_bounded_on_real 0
  obtain ⟨B₁, hB₁, h₁⟩ := gammaReal_ratio_bounded_on_real 1
  let B := max B₀ B₁
  have hB : 0 < B := hB₀.trans_le (le_max_left _ _)
  refine ⟨2 * (25 / 4 * B), by positivity, ?_⟩
  intro m _ χ hχ hχ2 u hu₀ hu₁
  let q := χ.conductor
  have : NeZero q := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have hq := χ.conductor_dvd_level
  have hψ : ψ ≠ 1 := by
    intro hh
    apply hχ
    rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, show χ.primitiveCharacter = 1 from hh, map_one]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) < q := one_pos.trans_le hq1
  have hqne : q ≠ 1 := hψ ∘ DirichletCharacter.level_one' ψ
  have he : (q : ℝ) * (m / q : ℕ) = m := by exact_mod_cast Nat.mul_div_cancel' hq
  have h2 := quadratic_primitiveCharacter_sq χ hχ2
  have him : (1 - (u : ℂ)).re = 1 - u := by simp
  have hlog : Real.log q + 1 ≤ 5 * (q : ℝ) ^ (1 / 4 : ℝ) := by
    have hlog' := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq0 (1 / 4 : ℝ))
    rw [Real.log_rpow hq0] at hlog'
    have hpow : 1 ≤ (q : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
    linarith
  have hdual : ‖ψ.LFunction (1 - (u : ℂ))‖ ≤ (25 / 4) * (q : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show 1 - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; ring]
    refine (norm_LFunction_real_ge_one hψ (1 - u) (by linarith)).trans ?_
    have hlog0 : 0 ≤ Real.log q + 1 := by linarith [Real.log_nonneg hq1]
    calc
      _ ≤ (5 / 4) * (5 * (q : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul (by linarith) hlog hlog0 (by norm_num)
      _ = _ := by ring
  have hpow : ‖(q : ℂ) ^ (1 - (u : ℂ) - 1 / 2)‖ ≤ (q : ℝ) ^ (3 / 4 : ℝ) := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q))]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by simp; linarith)
  obtain ⟨a, hp'⟩ : ∃ a : ℕ, (ψ.Even ∧ a = 0) ∨ (ψ.Odd ∧ a = 1) := by
    rcases ψ.even_or_odd with he | ho
    · exact ⟨0, .inl ⟨he, rfl⟩⟩
    · exact ⟨1, .inr ⟨ho, rfl⟩⟩
  have hG : ‖Gammaℝ (1 - (u : ℂ) + a) / Gammaℝ ((u : ℂ) + a)‖ ≤ B := by
    rcases hp' with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (h₀ u hu₀ hu₁).trans (le_max_left _ _)
    · exact (h₁ u hu₀ hu₁).trans (le_max_right _ _)
  have hP : ‖ψ.LFunction (u : ℂ)‖ ≤ (25 / 4 * B) * q := by
    rw [quadratic_LFunction_fe χ.primitiveCharacter_isPrimitive h2 (u : ℂ)
      (by rw [him]; linarith) (.inr hqne) a hp', norm_mul, norm_mul, norm_mul,
      norm_primitive_rootNumber χ.primitiveCharacter_isPrimitive, mul_one]
    calc
      _ ≤ (q : ℝ) ^ (3 / 4 : ℝ) * ((25 / 4) * (q : ℝ) ^ (1 / 4 : ℝ)) * B := by
        gcongr
      _ = (25 / 4 * B) * q := by
        calc
          _ = (25 / 4 * B) * ((q : ℝ) ^ (3 / 4 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ)) := by ring
          _ = _ := by rw [← Real.rpow_add hq0]; norm_num
  have hE := changeLevel_euler_bound hq ψ (u : ℂ) (by simpa using (show -1 / 2 ≤ u by linarith))
  have hu1 : (u : ℂ) ≠ 1 := by exact_mod_cast (show u ≠ 1 by linarith)
  rw [← DirichletCharacter.changeLevel_primitiveCharacter χ,
    DirichletCharacter.LFunction_changeLevel _ _ (.inr hu1), norm_mul]
  calc
    _ ≤ (25 / 4 * B) * (q : ℝ) * (2 * ↑(m / q)) :=
      mul_le_mul hP hE (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [show (25 / 4 * B) * (q : ℝ) * (2 * ↑(m / q)) =
        2 * (25 / 4 * B) * ((q : ℝ) * ↑(m / q)) by ring, he]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
private theorem zeta_left_bound (s : ℂ) (hs : s.re = -1 / 2) : ‖riemannZeta s‖ ≤ Z * (1 + |s.im|) := by
  have hp : (1 : DirichletCharacter ℂ 1).IsPrimitive :=
    DirichletCharacter.isPrimitive_one_level_one
  have h := primitive_quadratic_LFunction_left_bound hp (one_mul _) s hs
  simpa using h


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
private theorem zeta_real_bounded : ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, -(1 / 4 : ℝ) ≤ u → u ≤ 0 →
      ‖riemannZeta (u : ℂ)‖ ≤ B := by
  let K := Set.Icc (-(1 / 4 : ℝ)) 0
  have hc : ContinuousOn (fun u : ℝ => ‖riemannZeta (u : ℂ)‖) K := by
    intro u hu
    have hneq : (u : ℂ) ≠ 1 := by
      exact_mod_cast (show u ≠ 1 from ne_of_lt ((show u ≤ 0 from hu.2).trans_lt zero_lt_one))
    exact (((differentiableAt_riemannZeta hneq).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).norm).continuousWithinAt
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show K.Nonempty from ⟨0, by norm_num [K]⟩) hc
  exact ⟨‖riemannZeta (u₀ : ℂ)‖ + 1, by positivity, fun u hlo hhi =>
    le_trans (hmax (show u ∈ K from ⟨hlo, hhi⟩)) (le_add_of_nonneg_right zero_le_one)⟩


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.Linnik1951
open MeasureTheory Set Complex
private theorem exp_decay_cubic_integrable473 (δ : ℝ) (hδ : 0 < δ) : Integrable (fun t : ℝ => Real.exp (-(δ * |t|)) * (1 + |t|) ^ 3) := by
  have hk (k : ℕ) : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-(δ * t))) (Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow
        (s := (k : ℝ)) (p := 1) (b := δ) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num) hδ
  have hp : IntegrableOn (fun t : ℝ => Real.exp (-(δ * |t|)) * (1 + |t|) ^ 3) (Ioi 0) := by
    apply (((hk 3).add ((hk 2).const_mul 3)).add ((hk 1).const_mul 3)).add (hk 0) |>.congr_fun ?_ measurableSet_Ioi
    intro t ht
    dsimp only [Pi.add_apply]
    rw [abs_of_pos (show 0 < t from ht)]
    ring
  have hc : IntegrableOn (fun t : ℝ => Real.exp (-(δ * |t|)) * (1 + |t|) ^ 3) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hp
  have hn : IntegrableOn (fun t : ℝ => Real.exp (-(δ * |t|)) * (1 + |t|) ^ 3) (Iic 0) := by
    have hn := (show IntegrableOn (fun t : ℝ => Real.exp (-(δ * |t|)) * (1 + |t|) ^ 3)
      (Ici (-0)) from by simpa using hc).comp_neg_Iic
    simpa only [abs_neg] using hn
  simpa only [Iic_union_Ioi, integrableOn_univ] using hn.union hp


end LeanLab.Linnik1951

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Complex DirichletCharacter MeasureTheory Set Filter
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LSeries_le_Z A norm_A_le measurable_A LFunction_eq_integral)
open scoped Real ComplexConjugate
private theorem shiftedBoundAux1129 :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    ∃ C K : ℝ, 0 < C ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 →
      ∀ X : ℝ, (m : ℝ) ≤ X →
        ‖-((X ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * riemannZeta ((β₁ : ℂ) - 1) *
              χ₁.LFunction ((β₁ : ℂ) - 1)
            + 1 / (2 * (π : ℂ)) * ∫ t : ℝ,
                knapMellin1129 χ₁ β₁ (X ^ (-3 / 2 : ℝ)) (-1 / 2 + (t : ℂ) * Complex.I)‖ ≤
          C * X ^ (-1 / 2 : ℝ) := by
  intro knapMellin1129
  have hgI := LeanLab.Linnik1951.exp_decay_cubic_integrable473 (Real.pi / 2) (by positivity)
  obtain ⟨CL, hCL, hL⟩ := quadratic_LFunction_real_left_bound
  obtain ⟨CZ, hCZ, hZ⟩ := zeta_real_bounded
  let g := fun t : ℝ => Real.exp (-((Real.pi / 2) * |t|)) * (1 + |t|) ^ 3
  let G := 8 * Real.sqrt (2 * Real.pi)
  let A := 2 * G * Z ^ 2
  let J := ∫ t : ℝ, g t
  have hGpos : 0 < G := by dsimp [G]; positivity
  have hApos : 0 < A := by dsimp [A]; positivity [Z_pos]
  have hJ0 : 0 ≤ J := integral_nonneg (fun t => by dsimp [g]; positivity)
  refine ⟨CZ * CL + A * J, 1, by positivity, ?_⟩
  intro m _ χ β hm hχ hχ2 hβ0 hβ1 X hX
  have hX1 : 1 ≤ X := hm.trans hX
  have hX0 : 0 < X := zero_lt_one.trans_le hX1
  let Y := X ^ (-3 / 2 : ℝ)
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hY1 : Y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)
  let s := fun t : ℝ => (-1 / 2 : ℂ) + (t : ℂ) * I
  have hs (t : ℝ) : (s t).re = -1 / 2 := by norm_num [s]
  have hsIm (t : ℝ) : (s t).im = t := by norm_num [s]
  have hy (t : ℝ) : ‖(Y : ℂ) ^ ((β : ℂ) - s t)‖ ≤ X ^ (-15 / 8 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY0, sub_re, ofReal_re, hs]
    calc
      _ ≤ Y ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hY0 hY1 (by linarith)
      _ = _ := by dsimp [Y]; rw [← Real.rpow_mul hX0.le]; norm_num
  have hgn (t : ℝ) : ‖Gamma (s t - (β : ℂ))‖ ≤
      G * (1 + |t|) * Real.exp (-(Real.pi * |t| / 2)) :=
    norm_gamma_shifted_negative β t hβ0 hβ1
  have hintegrand (t : ℝ) : ‖knapMellin1129 χ β Y (s t)‖ ≤
      (A * (m : ℝ) * X ^ (-15 / 8 : ℝ)) * g t := by
    have hζ := zeta_left_bound (s t) (hs t)
    have hχL := quadratic_LFunction_left_bound χ hχ2 (s t) (hs t)
    rw [hsIm] at hζ hχL
    unfold knapMellin1129; rw [ norm_mul,  norm_mul,  norm_mul]
    calc
      _ ≤ X ^ (-15 / 8 : ℝ) * (G * (1 + |t|) * Real.exp (-(Real.pi * |t| / 2))) *
          (Z * (1 + |t|)) * (2 * (m : ℝ) * Z * (1 + |t|)) := by
        have hZpos := Z_pos
        gcongr <;> first | exact hy t | exact hgn t
      _ = _ := by
        dsimp [A, g]
        rw [show -(Real.pi * |t| / 2) = -((Real.pi / 2) * |t|) by ring]
        ring
  have hInt : ‖∫ t : ℝ, knapMellin1129 χ β Y (s t)‖ ≤
      A * (m : ℝ) * X ^ (-15 / 8 : ℝ) * J := by
    have hi : Integrable (fun t : ℝ => (A * (m : ℝ) * X ^ (-15 / 8 : ℝ)) * g t) :=
      hgI.const_mul _
    have h := norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall hintegrand)
    rwa [integral_const_mul] at h
  have hscale : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
    linarith [Real.pi_gt_three]
  have hPow : (m : ℝ) * X ^ (-15 / 8 : ℝ) ≤ X ^ (-1 / 2 : ℝ) := by
    calc
      _ ≤ X * X ^ (-15 / 8 : ℝ) := mul_le_mul_of_nonneg_right hX (by positivity)
      _ = X ^ (-7 / 8 : ℝ) := by
        calc
          _ = X ^ (1 : ℝ) * X ^ (-15 / 8 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hX0]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hInt' : ‖1 / (2 * (Real.pi : ℂ)) * ∫ t : ℝ, knapMellin1129 χ β Y (s t)‖ ≤
      (A * J) * X ^ (-1 / 2 : ℝ) := by
    rw [norm_mul]
    calc
      _ ≤ ‖∫ t : ℝ, knapMellin1129 χ β Y (s t)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hscale
      _ ≤ A * (m : ℝ) * X ^ (-15 / 8 : ℝ) * J := hInt
      _ = (A * J) * ((m : ℝ) * X ^ (-15 / 8 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)
  have hβx : (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) := by push_cast; rfl
  have hR : ‖-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1)‖ ≤
      (CZ * CL) * X ^ (-1 / 2 : ℝ) := by
    rw [hβx, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY0]
    have hZr := hZ (β - 1) (by linarith) (by linarith)
    have hLr := hL m χ hχ hχ2 (β - 1) (by linarith) (by linarith)
    have hYm : Y * (m : ℝ) ≤ X ^ (-1 / 2 : ℝ) := by
      refine (mul_le_mul_of_nonneg_left hX hY0.le).trans_eq ?_
      dsimp [Y]
      calc
        _ = X ^ (-3 / 2 : ℝ) * X ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hX0]; norm_num
    calc
      _ ≤ Y * CZ * (CL * (m : ℝ)) := by gcongr
      _ = (CZ * CL) * (Y * (m : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hYm (by positivity)
  change ‖-(Y : ℂ) * riemannZeta ((β : ℂ) - 1) * χ.LFunction ((β : ℂ) - 1) +
      1 / (2 * (Real.pi : ℂ)) * ∫ t : ℝ, knapMellin1129 χ β Y (s t)‖ ≤ _
  exact (norm_add_le _ _).trans ((add_le_add hR hInt').trans_eq (by ring))


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem leaf_d72_shifted_bound_1129 :
    let knapMellin1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m) (β₁ Y : ℝ)
    (s : ℂ) : ℂ := ((Y : ℂ) ^ ((β₁ : ℂ) - s) * Complex.Gamma (s - β₁) * riemannZeta s * χ₁.LFunction s);
    ∃ C K : ℝ, 0 < C ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → χ₁ ≠ 1 → χ₁ * χ₁ = 1 → 3 / 4 ≤ β₁ → β₁ < 1 →
      ∀ X : ℝ, (m : ℝ) ≤ X →
        ‖-((X ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * riemannZeta ((β₁ : ℂ) - 1) *
              χ₁.LFunction ((β₁ : ℂ) - 1)
            + 1 / (2 * (π : ℂ)) * ∫ t : ℝ,
                knapMellin1129 χ₁ β₁ (X ^ (-3 / 2 : ℝ)) (-1 / 2 + (t : ℂ) * Complex.I)‖ ≤
          C * X ^ (-1 / 2 : ℝ) := by
  intro knapMellin1129
  exact (
shiftedBoundAux1129


  )

end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem leaf_d72_tail82_1129 :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    ∃ c₃₉ K : ℝ, 0 < c₃₉ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      χ₁ * χ₁ = 1 → 0 ≤ β₁ → ∀ X : ℝ, K ≤ X →
        Summable (fun n : ℕ =>
          knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n))) ∧
        ∑' n : ℕ, (if X ^ 2 < (n : ℝ) then
            knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) else 0) ≤
          c₃₉ / X := by
  intro knapA1129
  refine ⟨(Nat.factorial 14 : ℝ) * (π ^ 2 / 6), 1, by positivity, ?_⟩
  intro m hm0 χ₁ β₁ hq hβ0 X hX
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < X ^ (-3 / 2 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have hY14 : (X ^ (-3 / 2 : ℝ)) ^ 14 * X ^ 21 = 1 := by
    rw [← Real.rpow_natCast (X ^ (-3 / 2 : ℝ)) 14, ← Real.rpow_mul hX0.le,
      ← Real.rpow_natCast X 21, ← Real.rpow_add hX0]
    norm_num
  set Y : ℝ := X ^ (-3 / 2 : ℝ) with hY
  have ha_le : ∀ n : ℕ, knapA1129 χ₁ n ≤ n := by
    intro n
    unfold knapA1129
    calc ∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re ≤ ∑ d ∈ n.divisors, (1 : ℝ) :=
          Finset.sum_le_sum fun d _ => by
            rcases knapChar_trichotomy1129 χ₁ hq ((d : ℕ) : ZMod m) with h | h | h <;>
              simp [h]
      _ = n.divisors.card := by simp
      _ ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  have hterm : ∀ n : ℕ, 0 ≤ knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) ∧
      knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) ≤
        (n : ℝ) ^ 1 * Real.exp (-Y * n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [knapA_zero1129, knapA1129]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp1 : (n : ℝ) ^ (-β₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hp0 : 0 ≤ (n : ℝ) ^ (-β₁) := (Real.rpow_pos_of_pos (by linarith) _).le
    have ha0 := knapA_nonneg1129 χ₁ hq n
    have he0 := Real.exp_pos (-(Y * n))
    refine ⟨by positivity, ?_⟩
    have : knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) ≤ n :=
      (mul_le_of_le_one_right ha0 hp1).trans (ha_le n)
    rw [pow_one, show -Y * n = -(Y * n) by ring]
    exact mul_le_mul_of_nonneg_right this he0.le
  have hsumm : Summable (fun n : ℕ => (n : ℝ) ^ 1 * Real.exp (-Y * n)) :=
    Real.summable_pow_mul_exp_neg_nat_mul 1 hY0
  have hfs := Summable.of_nonneg_of_le (fun n => (hterm n).1) (fun n => (hterm n).2) hsumm
  refine ⟨hfs, ?_⟩
  have hbound : ∀ n : ℕ, (if X ^ 2 < (n : ℝ) then
      knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) else 0) ≤
        (Nat.factorial 14 : ℝ) / X * (1 / (n : ℝ) ^ 2) := by
    intro n
    split_ifs with hn
    · have hn0 : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
      have h1 := (hterm n).2
      rw [pow_one, show -Y * n = -(Y * n) by ring] at h1
      refine h1.trans ?_
      have hE : 0 < Real.exp (Y * n) := Real.exp_pos _
      have hexp := Real.pow_div_factorial_le_exp (Y * n) (by positivity) 14
      have hn11 : X ^ 22 ≤ (n : ℝ) ^ 11 := by
        have := pow_le_pow_left₀ (by positivity) hn.le 11
        calc X ^ 22 = (X ^ 2) ^ 11 := by ring
          _ ≤ _ := this
      have key : X * (n : ℝ) ^ 3 ≤ (Nat.factorial 14 : ℝ) * Real.exp (Y * n) := by
        have h1 : (Y * n) ^ 14 ≤ (Nat.factorial 14 : ℝ) * Real.exp (Y * n) := by
          rw [div_le_iff₀ (by positivity)] at hexp; linarith
        have h3 : X ≤ Y ^ 14 * (n : ℝ) ^ 11 := by
          calc X = Y ^ 14 * X ^ 21 * X := by rw [hY14]; ring
            _ = Y ^ 14 * X ^ 22 := by ring
            _ ≤ Y ^ 14 * (n : ℝ) ^ 11 := mul_le_mul_of_nonneg_left hn11 (by positivity)
        have h2 : X * (n : ℝ) ^ 3 ≤ (Y * n) ^ 14 := by
          have e : (Y * n) ^ 14 = Y ^ 14 * (n : ℝ) ^ 11 * (n : ℝ) ^ 3 := by ring
          rw [e]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
        linarith
      rw [Real.exp_neg]
      have e1 : (Nat.factorial 14 : ℝ) / X * (1 / (n : ℝ) ^ 2) =
          (Nat.factorial 14 : ℝ) / (X * (n : ℝ) ^ 2) := by field_simp
      have e2 : (n : ℝ) * (Real.exp (Y * n))⁻¹ * (X * (n : ℝ) ^ 2) =
          X * (n : ℝ) ^ 3 / Real.exp (Y * n) := by field_simp
      rw [e1, le_div_iff₀ (by positivity), e2, div_le_iff₀ hE]
      exact key
    · positivity
  have hzs : HasSum (fun n : ℕ => (Nat.factorial 14 : ℝ) / X * (1 / (n : ℝ) ^ 2))
      ((Nat.factorial 14 : ℝ) / X * (π ^ 2 / 6)) := hasSum_zeta_two.mul_left _
  have hgs : Summable (fun n : ℕ => if X ^ 2 < (n : ℝ) then
      knapA1129 χ₁ n * (n : ℝ) ^ (-β₁) * Real.exp (-(Y * n)) else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs; exacts [(hterm n).1, le_rfl])
      hbound hzs.summable
  calc _ ≤ ∑' n : ℕ, (Nat.factorial 14 : ℝ) / X * (1 / (n : ℝ) ^ 2) :=
        Summable.tsum_le_tsum hbound hgs hzs.summable
    _ = (Nat.factorial 14 : ℝ) / X * (π ^ 2 / 6) := hzs.tsum_eq
    _ = _ := by ring


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
private theorem leaf_display21_absorb_task814 {S ℓ D c₅ δ X E : ℝ}
    (hS : 1 ≤ S) (hc₅ : 0 < c₅) (hδ : 0 ≤ δ) (hX : 0 < X) (hlog : 0 < Real.log X)
    (hpage : c₅ / X ≤ δ) (h73 : S / Real.log X * E < ℓ + 1 / X)
    (hL : ℓ ≤ D * δ * S) : E < (D + 1 / c₅) * (δ * Real.log X) := by
  have hS0 : 0 < S := by linarith
  have hδX : 1 / X ≤ δ / c₅ := by
    rw [div_le_div_iff₀ hX hc₅]
    simpa [mul_comm] using (div_le_iff₀ hX).1 hpage
  have hδS : δ ≤ δ * S := le_mul_of_one_le_right hδ hS
  have hErr : 1 / X ≤ (1 / c₅) * (δ * S) := calc
    _ ≤ δ / c₅ := hδX
    _ = (1 / c₅) * δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hδS (by positivity)
  have hmain : S / Real.log X * E < (D + 1 / c₅) * (δ * S) := calc
    _ < ℓ + 1 / X := h73
    _ ≤ D * δ * S + (1 / c₅) * (δ * S) := add_le_add hL hErr
    _ = _ := by ring
  rw [show S / Real.log X * E = S * E / Real.log X by ring, div_lt_iff₀ hlog] at hmain
  apply lt_of_mul_lt_mul_left _ hS0.le
  calc
    S * E < (D + 1 / c₅) * (δ * S) * Real.log X := hmain
    _ = _ := by ring


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open scoped ComplexOrder Topology in
private theorem leaf_display73_L_nonneg_task814 {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (hq : χ * χ = 1) :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    0 ≤ (χ.LFunction 1).re := by
  intro knapA1129
  have habscissa : LSeries.abscissaOfAbsConv (fun n => (knapA1129 χ n : ℂ)) ≤ 1 := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1)
    intro y hy
    exact knapA_summable1129 χ hq (by simpa using hy)
  have hright (x : ℝ) (hx : 1 < x) : 0 ≤ (χ.LFunction (x : ℂ)).re := by
    have hpos : 0 < LSeries (fun n => (knapA1129 χ n : ℂ)) (x : ℂ) := by
      apply LSeries.positive
      · intro n
        exact Complex.zero_le_real.mpr (knapA_nonneg1129 χ hq n)
      · simp [knapA_one1129, knapA1129]
      · exact habscissa.trans_lt (by exact_mod_cast hx)
    rw [knapA_LSeries1129 χ hq (show 1 < (x : ℂ).re by simpa using hx)] at hpos
    have hRe := (Complex.lt_def.mp hpos).1
    rw [Complex.zero_re, Complex.mul_re, riemannZeta_im_eq_zero_of_one_lt hx,
      zero_mul, sub_zero] at hRe
    exact (pos_of_mul_pos_right hRe (riemannZeta_re_pos_of_one_lt hx).le).le
  have hcont : ContinuousAt (fun x : ℝ => (χ.LFunction (x : ℂ)).re) 1 := by
    have hL : ContinuousAt χ.LFunction ((1 : ℝ) : ℂ) := by
      simpa using (χ.differentiableAt_LFunction 1 (.inr hχ)).continuousAt
    have hReal : ContinuousAt Complex.ofReal (1 : ℝ) := Complex.continuous_ofReal.continuousAt
    exact Complex.continuous_re.continuousAt.comp (hL.comp hReal)
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have hev : ∀ᶠ x : ℝ in 𝓝[Set.Ioi 1] 1, 0 ≤ (χ.LFunction (x : ℂ)).re := by
    filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ioi 1)] with x hx
    exact hright x hx
  simpa using ge_of_tendsto hlim hev


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
private theorem leaf_display73_of_window_task814 {S P T ℓ B Q b X c₈ c₃₆ lam : ℝ}
    (hS : 0 < S) (hℓ : 0 ≤ ℓ) (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (hX : 0 < X) (hlog : 1 ≤ Real.log X) (hc₈ : 0 < c₈) (hlam : c₈ ≤ lam)
    (hcount : S * P ≤ Q * T)
    (hwindow : T ≤ ℓ * ((b + 2) * Real.log X) + B / X)
    (hP : Real.exp (-(c₃₆ * lam)) < P) : S / Real.log X * Real.exp (-((c₃₆ + Real.log (max 1 (Q * max (b + 2) B)) / c₈) * lam)) <
      ℓ + 1 / X := by
  let L := Real.log X
  let A := max (b + 2) B
  let D := max 1 (Q * A)
  have hL : 0 < L := by dsimp [L]; linarith
  have hA : 0 ≤ A := hB.trans (le_max_right _ _)
  have hD : 1 ≤ D := le_max_left _ _
  have hsum : 0 ≤ L * (ℓ + 1 / X) := by positivity
  have hℓ' : ℓ * ((b + 2) * L) ≤ A * (L * ℓ) := by
    calc
      _ = (b + 2) * (L * ℓ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hB' : B / X ≤ A * (L * (1 / X)) := by
    calc
      B / X = B * (1 / X) := by ring
      _ ≤ A * (1 / X) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hlog) hA
  have hT : T ≤ A * (L * (ℓ + 1 / X)) := by
    calc
      _ ≤ ℓ * ((b + 2) * L) + B / X := hwindow
      _ ≤ A * (L * ℓ) + A * (L * (1 / X)) := add_le_add hℓ' hB'
      _ = _ := by ring
  have hmain : S * Real.exp (-(c₃₆ * lam)) < D * (L * (ℓ + 1 / X)) := calc
    _ < S * P := mul_lt_mul_of_pos_left hP hS
    _ ≤ Q * T := hcount
    _ ≤ Q * (A * (L * (ℓ + 1 / X))) := mul_le_mul_of_nonneg_left hT hQ
    _ = (Q * A) * (L * (ℓ + 1 / X)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hsum
  let E := Real.exp (-((c₃₆ + Real.log D / c₈) * lam))
  have hshift : E * D ≤ Real.exp (-(c₃₆ * lam)) := exp_shift1129 hc₈ hlam hD
  have hprod : D * (S * E) < D * (L * (ℓ + 1 / X)) := calc
    _ = S * (E * D) := by ring
    _ ≤ S * Real.exp (-(c₃₆ * lam)) := mul_le_mul_of_nonneg_left hshift hS.le
    _ < _ := hmain
  change S / L * E < ℓ + 1 / X
  calc
    _ = (S * E) / L := by ring
    _ < _ := (div_lt_iff₀ hL).2
      (by simpa [mul_comm L] using lt_of_mul_lt_mul_left hprod (by linarith))


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
private theorem gamma_lower1129 {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 4) : 3 / (4 * δ) ≤ Real.Gamma δ := by
  have hrefl := Real.Gamma_mul_Gamma_one_sub δ
  have hπ := Real.pi_pos
  have hsin0 : 0 < Real.sin (π * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_gt_three])
  have hsin1 : Real.sin (π * δ) ≤ π * δ := Real.sin_le (by positivity)
  have hG1 : 0 < Real.Gamma (1 - δ) := Real.Gamma_pos_of_pos (by linarith)
  -- `Γ(2 - δ) ≤ 1` by convexity between `Γ(1) = Γ(2) = 1`
  have hconv := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) h0.le (show 0 ≤ 1 - δ by linarith)
    (show δ + (1 - δ) = 1 by ring)
  simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at hconv
  have h2 : δ * 1 + (1 - δ) * 2 = (1 - δ) + 1 := by ring
  rw [h2, Real.Gamma_add_one (by linarith)] at hconv
  have hG1' : Real.Gamma (1 - δ) ≤ 4 / 3 := by nlinarith
  have hprod : 1 / δ ≤ Real.Gamma δ * Real.Gamma (1 - δ) := by
    rw [hrefl, div_le_div_iff₀ h0 hsin0]; nlinarith
  have hGδ : 0 < Real.Gamma δ := Real.Gamma_pos_of_pos h0
  rw [div_le_iff₀ (by positivity)]
  have : 1 ≤ Real.Gamma δ * Real.Gamma (1 - δ) * δ := by
    rw [div_le_iff₀ h0] at hprod; linarith
  nlinarith


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
private theorem leaf_display82_head_task814 (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    {β X : ℝ} (hX : 1 ≤ X) (hβ : β ≤ 1) (hsmall : (1 - β) * Real.log X ≤ 1) : ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
      a n * (n : ℝ) ^ (-β) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) ≤
        (∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, a n / n) * Real.exp 2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  obtain ⟨hn, hnX⟩ := Finset.mem_Icc.mp hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
  have han := ha n
  have hnX' : (n : ℝ) ≤ X ^ 2 := (Nat.le_floor_iff (by positivity)).mp hnX
  have hnlog : Real.log (n : ℝ) ≤ 2 * Real.log X := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hn0 hnX'
  have hnδ : (n : ℝ) ^ (1 - β) ≤ Real.exp 2 := by
    rw [Real.rpow_def_of_pos hn0, Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_right hnlog (sub_nonneg.mpr hβ)
    nlinarith only [h, hsmall]
  have hnβ : (n : ℝ) ^ (-β) = (n : ℝ)⁻¹ * (n : ℝ) ^ (1 - β) := by
    rw [show -β = -1 + (1 - β) by ring, Real.rpow_add hn0, Real.rpow_neg_one]
  have hdamp : Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  calc
    _ ≤ a n * (n : ℝ) ^ (-β) := mul_le_of_le_one_right (mul_nonneg han (by positivity)) hdamp
    _ = a n / n * (n : ℝ) ^ (1 - β) := by rw [hnβ, div_eq_mul_inv, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hnδ (div_nonneg han hn0.le)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
private theorem leaf_display81_residue_upper_task814 (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (ha0 : a 0 = 0) {X β ℓ C c₃₉ : ℝ}
    (hX : 1 ≤ X) (hβ : 3 / 4 ≤ β) (hβ1 : β < 1) (hsmall : (1 - β) * Real.log X ≤ 1)
    (hℓ : 0 ≤ ℓ) (hc₃₉ : 0 ≤ c₃₉)
    (hsum : Summable (fun n : ℕ => a n * (n : ℝ) ^ (-β) *
      Real.exp (-(X ^ (-3 / 2 : ℝ) * n))))
    (htail : ∑' n : ℕ, (if X ^ 2 < (n : ℝ) then
      a n * (n : ℝ) ^ (-β) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) else 0) ≤ c₃₉ / X)
    (hresidue : |∑' n : ℕ, a n * (n : ℝ) ^ (-β) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n)) -
      (X ^ (-3 / 2 : ℝ)) ^ (β - 1) * Real.Gamma (1 - β) * ℓ| ≤ C * X ^ (-1 / 2 : ℝ)) : ℓ ≤ 4 / 3 * (1 - β) *
      (Real.exp 2 * (∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, a n / n) + (c₃₉ + C) * X ^ (-1 / 2 : ℝ)) := by
  have hX0 : 0 < X := by positivity
  have hδ : 0 < 1 - β := sub_pos.mpr hβ1
  let f : ℕ → ℝ := fun n => a n * (n : ℝ) ^ (-β) * Real.exp (-(X ^ (-3 / 2 : ℝ) * n))
  let H := Finset.Icc 1 ⌊X ^ 2⌋₊
  let S := ∑ n ∈ H, a n / n
  have hcut : ∑' n : ↥((↑H : Set ℕ)ᶜ), f n = ∑' n : ℕ, (if X ^ 2 < (n : ℝ) then f n else 0) := by
    rw [_root_.tsum_subtype]
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · subst n
      simp [Set.indicator_apply, f, ha0]
    · have hn1 : 1 ≤ n := by omega
      have htest : n ∈ (↑H : Set ℕ)ᶜ ↔ X ^ 2 < (n : ℝ) := by
        change n ∉ Finset.Icc 1 ⌊X ^ 2⌋₊ ↔ _
        simp only [Finset.mem_Icc, hn1, true_and, not_le, Nat.floor_lt (sq_nonneg X)]
      simp only [Set.indicator_apply, htest]
  have hsplit := (show Summable f from hsum).sum_add_tsum_compl (s := H)
  rw [hcut] at hsplit
  change (∑' n : ℕ, if X ^ 2 < (n : ℝ) then f n else 0) ≤ c₃₉ / X at htail
  have hhead : ∑ n ∈ H, f n ≤ S * Real.exp 2 :=
    leaf_display82_head_task814 a ha hX hβ1.le hsmall
  have hInv : 1 / X ≤ X ^ (-1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hX (show (-1 : ℝ) ≤ -1 / 2 by norm_num)
    simpa only [Real.rpow_neg_one, one_div] using h
  have htail' : c₃₉ / X ≤ c₃₉ * X ^ (-1 / 2 : ℝ) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hInv hc₃₉
  have hM : (X ^ (-3 / 2 : ℝ)) ^ (β - 1) * Real.Gamma (1 - β) * ℓ ≤
      Real.exp 2 * S + (c₃₉ + C) * X ^ (-1 / 2 : ℝ) := by
    have hlow := (abs_le.mp hresidue).1
    change -(C * X ^ (-1 / 2 : ℝ)) ≤ (∑' n, f n) - _ at hlow
    linarith only [hlow, hsplit, htail, htail', hhead,
      show (c₃₉ + C) * X ^ (-1 / 2 : ℝ) = c₃₉ * X ^ (-1 / 2 : ℝ) + C * X ^ (-1 / 2 : ℝ) by ring,
      mul_comm S (Real.exp 2)]
  have hY : 1 ≤ (X ^ (-3 / 2 : ℝ)) ^ (β - 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hX (by norm_num)) (by linarith)
  have hGamma : 3 / (4 * (1 - β)) ≤ Real.Gamma (1 - β) :=
    gamma_lower1129 hδ (by linarith)
  have hG : 3 / (4 * (1 - β)) * ℓ ≤
      Real.exp 2 * S + (c₃₉ + C) * X ^ (-1 / 2 : ℝ) := by
    apply le_trans _ hM
    apply mul_le_mul_of_nonneg_right _ hℓ
    calc
      3 / (4 * (1 - β)) ≤ Real.Gamma (1 - β) := hGamma
      _ ≤ _ := le_mul_of_one_le_left (Real.Gamma_pos_of_pos hδ).le hY
  change ℓ ≤ 4 / 3 * (1 - β) * (Real.exp 2 * S + (c₃₉ + C) * X ^ (-1 / 2 : ℝ))
  calc
    ℓ = (4 / 3 * (1 - β)) * (3 / (4 * (1 - β)) * ℓ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open scoped Classical
private theorem display72_to_21_of_window_task814
    (hWindow : (let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
∃ B : ℝ, 0 < B ∧
      ∀ {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) {a b X : ℝ},
        χ ≠ 1 → χ * χ = 1 → 6 ≤ a → a ≤ b → 3 ≤ X → (m : ℝ) ≤ X →
        ∑ n ∈ Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ (b + 2)⌋₊, knapA1129 χ n / n ≤
          max (χ.LFunction 1).re 0 * ((b + 2) * Real.log X) + B / X)) :
    let posPrimePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 1),
    1 / (n : ℝ));
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    ∀ c₈ a b c₃₆ : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c₃₆ →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c₃₆ * lam)) < posPrimePowSum1129 χ₁ a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X := by
  intro posPrimePowSum1129 knapA1129
  intro c₈ a b c₃₆ hc₈ ha hab hc₃₆
  obtain ⟨B, hB, hWindow⟩ := hWindow
  obtain ⟨K₁, hCount⟩ := leaf_d72_count_1129 a b ha hab
  obtain ⟨C, K₂, hC, hMellin⟩ := display81_of_leaves1129 leaf_d72_mellin_1129
    leaf_d72_contour_shift_1129 leaf_d72_shifted_bound_1129
  obtain ⟨c₃₉, K₃, hc₃₉, hTail⟩ := leaf_d72_tail82_1129
  obtain ⟨c₅, hc₅, hPage⟩ := page_real_zero_lower1129
  let Q := 2 * ((b + 2) / a)
  let c₃₈ := c₃₆ + Real.log (max 1 (Q * max (b + 2) B)) / c₈
  let D := 4 / 3 * (Real.exp 2 + c₃₉ + C)
  let K : ℝ := max 3 (max K₁ (max K₂ K₃))
  have hQ : 0 ≤ Q := by
    have ha₀ : 0 < a := by linarith
    have hb₀ : 0 < b + 2 := by linarith
    dsimp [Q]
    positivity
  have hc₃₈ : 0 < c₃₈ := add_pos_of_pos_of_nonneg hc₃₆
    (div_nonneg (Real.log_nonneg (le_max_left _ _)) hc₈.le)
  have hD : 0 < D := by dsimp [D]; positivity
  have hD₅ : 0 < D + 1 / c₅ := by positivity
  refine ⟨min (1 / 4) (1 / (D + 1 / c₅)), c₃₈, K,
    lt_min (by norm_num) (by positivity), hc₃₈, ?_⟩
  intro m hm0 χ β hKm hβ1 hχ hq hzero X lam hmX hlam hP
  let _ : NeZero m := hm0
  have hKX := hKm.trans hmX
  have hm3 : (3 : ℝ) ≤ m := (le_max_left _ _).trans hKm
  have hX3 := hm3.trans hmX
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by positivity
  have hlog : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    linarith only [Real.exp_one_lt_d9, hX3]
  let E := Real.exp (-(c₃₈ * lam))
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E < 1 := by
    dsimp only [E]
    rw [Real.exp_lt_one_iff]
    exact neg_neg_of_pos (mul_pos hc₃₈ (hc₈.trans_le hlam))
  have hsmallE : min (1 / 4 : ℝ) (1 / (D + 1 / c₅)) * E < 1 / 4 := calc
    _ ≤ (1 / 4 : ℝ) * E := mul_le_mul_of_nonneg_right (min_le_left _ _) hE0.le
    _ < (1 / 4 : ℝ) * 1 := mul_lt_mul_of_pos_left hE1 (by norm_num)
    _ = _ := by ring
  change min (1 / 4 : ℝ) (1 / (D + 1 / c₅)) * E < (1 - β) * Real.log X
  by_cases hβ : β < 3 / 4
  · have hg : 1 / 4 < 1 - β := by linarith
    exact hsmallE.trans (hg.trans_le (le_mul_of_one_le_right (sub_nonneg.mpr hβ1.le) hlog))
  by_cases hs : (1 - β) * Real.log X ≤ 1
  · have hK₁ : K₁ ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hKX
    have hK₂ : K₂ ≤ (m : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hKm
    have hK₃ : K₃ ≤ X :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hKX
    let S := ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, knapA1129 χ n / n
    let ℓ := (χ.LFunction 1).re
    have hS : 1 ≤ S := by
      have h1 : 1 ∈ Finset.Icc 1 ⌊X ^ 2⌋₊ := by
        refine Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor ?_⟩
        exact_mod_cast one_le_pow₀ (n := 2) hX1
      have hSum := Finset.single_le_sum (f := fun n : ℕ => knapA1129 χ n / n)
        (fun n _ => div_nonneg (knapA_nonneg1129 χ hq n) (Nat.cast_nonneg n)) h1
      simpa [S, knapA_one1129, knapA1129] using hSum
    have hℓ : 0 ≤ ℓ := leaf_display73_L_nonneg_task814 χ hχ hq
    have hwindow := hWindow χ hχ hq ha hab hX3 hmX
    rw [max_eq_left hℓ] at hwindow
    have h73 : S / Real.log X * E < ℓ + 1 / X :=
      leaf_display73_of_window_task814 (by linarith) hℓ hB.le hQ hX0 hlog hc₈ hlam
        (hCount m hm0 χ hq X hK₁) hwindow hP
    obtain ⟨hsum, htail⟩ := hTail m hm0 χ β hq (by linarith) X hK₃
    have hresidue := hMellin m hm0 χ β hK₂ hχ hq (le_of_not_gt hβ) hβ1 hzero X hmX
    have hL₁ := leaf_display81_residue_upper_task814 (knapA1129 χ) (knapA_nonneg1129 χ hq)
      (knapA_zero1129 χ) hX1 (le_of_not_gt hβ) hβ1 hs hℓ hc₃₉.le hsum htail hresidue
    have herror : X ^ (-1 / 2 : ℝ) ≤ S :=
      (Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)).trans hS
    have hL : ℓ ≤ D * (1 - β) * S := calc
      _ ≤ 4 / 3 * (1 - β) * (Real.exp 2 * S + (c₃₉ + C) * X ^ (-1 / 2 : ℝ)) := hL₁
      _ ≤ 4 / 3 * (1 - β) * (Real.exp 2 * S + (c₃₉ + C) * S) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left herror (add_nonneg hc₃₉.le hC.le)))
          (by positivity)
      _ = _ := by dsimp only [D]; ring
    have hPageX : c₅ / X ≤ 1 - β :=
      (div_le_div_of_nonneg_left hc₅.le (by linarith) hmX).trans (hPage m hm0 χ β hχ hβ1 hzero)
    have hmain := leaf_display21_absorb_task814 hS hc₅ (sub_nonneg.mpr hβ1.le) hX0
      (by linarith) hPageX h73 hL
    calc
      _ ≤ (1 / (D + 1 / c₅)) * E := mul_le_mul_of_nonneg_right (min_le_right _ _) hE0.le
      _ < (1 / (D + 1 / c₅)) * ((D + 1 / c₅) * ((1 - β) * Real.log X)) :=
        mul_lt_mul_of_pos_left hmain (by positivity)
      _ = _ := by field_simp
  · linarith only [hsmallE, lt_of_not_ge hs]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
private theorem leaf_display73_cutoffs_task814 {a b X : ℝ} (ha : 6 ≤ a) (hab : a ≤ b) (hX : 3 ≤ X) : let u := ⌈X ^ a⌉₊ - 1
    ⌈X ^ a⌉₊ = u + 1 ∧ X ^ (5 : ℕ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ X ^ (b + 2) := by
  let u := ⌈X ^ a⌉₊ - 1
  change ⌈X ^ a⌉₊ = u + 1 ∧ X ^ (5 : ℕ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ X ^ (b + 2)
  have hX1 : 1 ≤ X := by linarith
  have hceil : ⌈X ^ a⌉₊ = u + 1 := by
    have hpos : 0 < ⌈X ^ a⌉₊ := Nat.lt_ceil.mpr (by norm_num; positivity)
    dsimp [u]
    omega
  have hu_lt : (u : ℝ) < X ^ a := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ X ^ a by positivity)
    rw [hceil] at h
    push_cast at h
    linarith
  have h5 : 1 ≤ X ^ (5 : ℕ) := one_le_pow₀ hX1
  have h56 : X ^ (5 : ℕ) + 1 ≤ X ^ (6 : ℕ) := calc
    X ^ (5 : ℕ) + 1 ≤ 2 * X ^ (5 : ℕ) := by linarith
    _ ≤ X * X ^ (5 : ℕ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring
  have h6a : X ^ (6 : ℕ) ≤ X ^ a := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by simpa using ha)
  have hu5 : X ^ (5 : ℕ) ≤ (u : ℝ) := by
    have h := Nat.le_ceil (X ^ a)
    rw [hceil] at h
    push_cast at h
    linarith
  exact ⟨hceil, hu5, hu_lt.le.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))⟩


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
private theorem leaf_character_prefix_bound_task814 {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (k : ℕ) : |∑ n ∈ Finset.range k, (χ (n : ZMod m)).re| ≤ (m : ℝ) := by
  let f (n : ℕ) := (χ (n : ZMod m)).re
  have hperiod (q n : ℕ) : f (m * q + n) = f n := by
    simp [f, Nat.cast_add, Nat.cast_mul]
  have hresidue : (∑ n ∈ Finset.range m, f n) = ∑ z : ZMod m, (χ z).re := by
    apply Finset.sum_bij (fun (n : ℕ) _ => (n : ZMod m))
    · simp
    · intro a ha b hb hab
      simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] using congrArg ZMod.val hab
    · intro z _
      exact ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
    · intro n _
      rfl
  have hfirst : (∑ n ∈ Finset.range m, f n) = 0 := by
    rw [hresidue, ← Complex.re_sum, MulChar.sum_eq_zero_of_ne_one hχ, Complex.zero_re]
  have hblocks (q : ℕ) : (∑ n ∈ Finset.range (m * q), f n) = 0 := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]; simpa only [hperiod] using hfirst
  have hsplit : k = m * (k / m) + k % m := by simpa [add_comm] using (Nat.mod_add_div k m).symm
  change |∑ n ∈ Finset.range k, f n| ≤ (m : ℝ)
  conv_lhs => rw [hsplit, Finset.sum_range_add, hblocks, zero_add]
  simp only [hperiod]
  calc
    _ ≤ ∑ n ∈ Finset.range (k % m), |f n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.range (k % m), (1 : ℝ) :=
      Finset.sum_le_sum fun n _ => (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ _)
    _ = (k % m : ℕ) := by simp
    _ ≤ (m : ℝ) := by exact_mod_cast (Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne m))).le


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
private theorem leaf_weighted_prefix_interval_task814 (c w : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ k, |∑ i ∈ Finset.range k, c i| ≤ B) (hw : ∀ i, 0 ≤ w i)
    (hmono : Antitone w) (u v : ℕ) : |∑ i ∈ Finset.Ioc u v, w i * c i| ≤ 2 * B * w (u + 1) := by
  by_cases huv : u < v
  · let F (k : ℕ) := ∑ i ∈ Finset.range k, c i
    have htel : ∑ i ∈ Finset.Ioc u (v - 1), (w i - w (i + 1)) = w (u + 1) - w v := by
      rw [← Finset.Ico_add_one_add_one_eq_Ioc, Nat.sub_add_cancel (by omega : 1 ≤ v)]
      calc
        _ = -(∑ i ∈ Finset.Ico (u + 1) v, (w (i + 1) - w i)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => (neg_sub _ _).symm
        _ = _ := by rw [Finset.sum_Ico_sub _ (by omega), neg_sub]
    have hs : |∑ i ∈ Finset.Ioc u (v - 1), (w (i + 1) - w i) * F (i + 1)| ≤
        B * (w (u + 1) - w v) := calc
      _ ≤ ∑ i ∈ Finset.Ioc u (v - 1), |(w (i + 1) - w i) * F (i + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Ioc u (v - 1), B * (w i - w (i + 1)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := hmono (Nat.le_succ i)
        rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hi), neg_sub, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hc (i + 1)) (sub_nonneg.mpr hi)
      _ = _ := by rw [← Finset.mul_sum, htel]
    have hb (i k : ℕ) : |w i * F k| ≤ B * w i := by
      rw [abs_mul, abs_of_nonneg (hw i), mul_comm B]
      exact mul_le_mul_of_nonneg_left (hc k) (hw i)
    have hparts := Finset.sum_Ioc_by_parts w c huv
    simp only [smul_eq_mul] at hparts
    rw [hparts]
    change |w v * F (v + 1) - w (u + 1) * F (u + 1) -
      ∑ i ∈ Finset.Ioc u (v - 1), (w (i + 1) - w i) * F (i + 1)| ≤ _
    obtain ⟨h₀, h₁⟩ := abs_le.mp (hb v (v + 1))
    obtain ⟨h₂, h₃⟩ := abs_le.mp (hb (u + 1) (u + 1))
    obtain ⟨h₄, h₅⟩ := abs_le.mp hs
    exact abs_le.mpr ⟨by linarith only [h₀, h₃, h₅], by linarith only [h₁, h₂, h₄]⟩
  · have he : Finset.Ioc u v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨h₀, h₁⟩ := Finset.mem_Ioc.mp hn
      exact huv (h₀.trans_le h₁)
    rw [he, Finset.sum_empty, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hB) (hw _)


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open Filter in
open scoped Topology in
private theorem leaf_character_L_one_approx_task814 {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (u : ℕ) : |(χ.LFunction 1).re - ∑ n ∈ Finset.Icc 1 u, (χ (n : ZMod m)).re / (n : ℝ)| ≤
      2 * (m : ℝ) / (u + 1) := by
  let c (n : ℕ) : ℝ := (χ (n : ZMod m)).re
  let F (s : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 u, (n : ℝ) ^ (-s) * c n
  have hright (s : ℝ) (hs : 1 < s) :
      |(χ.LFunction (s : ℂ)).re - F s| ≤ 2 * (m : ℝ) / (u + 1) := by
    let w (n : ℕ) : ℝ := if n = 0 then 1 else (n : ℝ) ^ (-s)
    have hw (n : ℕ) : 0 ≤ w n := by
      dsimp only [w]
      split <;> positivity
    have hmono : Antitone w := by
      intro i j hij
      by_cases hi : i = 0
      · subst i
        by_cases hj : j = 0
        · simp [w, hj]
        · have hj1 : 1 ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
          simpa [w, hj] using Real.rpow_le_one_of_one_le_of_nonpos hj1 (by linarith : -s ≤ 0)
      · have hj : j ≠ 0 := by omega
        have hi0 : 0 < (i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi
        simp only [w, hi, hj, ite_false]
        exact Real.rpow_le_rpow_of_nonpos hi0 (by exact_mod_cast hij) (by linarith)
    have hvariant : 2 * (m : ℝ) * w (u + 1) ≤ 2 * (m : ℝ) / (u + 1) := by
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hu1 : 1 ≤ ((u + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos u
      simp only [w, Nat.add_one_ne_zero, ite_false, Nat.cast_add, Nat.cast_one]
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)
    have hfinite (v : ℕ) (huv : u ≤ v) :
        |(∑ n ∈ Finset.Icc 1 v, w n * c n) - (∑ n ∈ Finset.Icc 1 u, w n * c n)| ≤
          2 * (m : ℝ) / (u + 1) := by
      have hIcc (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := Finset.Icc_add_one_left_eq_Ioc 0 N
      have he := Finset.sum_Ioc_consecutive (fun i => w i * c i) (Nat.zero_le u) huv
      rw [hIcc, hIcc, ← he, add_sub_cancel_left]
      exact (leaf_weighted_prefix_interval_task814 c w (Nat.cast_nonneg m)
        (leaf_character_prefix_bound_task814 χ hχ) hw hmono u v).trans hvariant
    have hsC : 1 < (s : ℂ).re := by simpa using hs
    have hterm (n : ℕ) (hn : 0 < n) :
        (LSeries.term (fun k : ℕ => χ (k : ZMod m)) (s : ℂ) n).re = w n * c n := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [LSeries.term_def, ite_eq_right hn.ne', div_eq_mul_inv, ← Complex.cpow_neg,
        ← Complex.ofReal_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn0,
        Complex.re_mul_ofReal]
      simp only [w, hn.ne', ite_false, c]
      ring
    have hterm₀ : LSeries.term (fun k : ℕ => χ (k : ZMod m)) (s : ℂ) 0 = 0 := by simp
    have hsum : LSeriesSummable (fun n : ℕ => χ (n : ZMod m)) (s : ℂ) :=
      ZMod.LSeriesSummable_of_one_lt_re χ hsC
    have hconverges : Tendsto (fun v : ℕ => ∑ n ∈ Finset.Icc 1 v, w n * c n)
        atTop (𝓝 (χ.LFunction (s : ℂ)).re) := by
      have hT := (tendsto_add_atTop_iff_nat 1).mpr hsum.hasSum.tendsto_sum_nat
      have hRe := Complex.continuous_re.continuousAt.tendsto.comp hT
      rw [χ.LFunction_eq_LSeries hsC]
      refine hRe.congr fun v => ?_
      change (∑ n ∈ Finset.range (v + 1), LSeries.term (fun k : ℕ => χ (k : ZMod m)) (s : ℂ) n).re = _
      rw [Complex.re_sum, Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le v),
        Finset.sum_insert (by simp), hterm₀, Complex.zero_re, zero_add]
      exact Finset.sum_congr rfl fun n hn => hterm n (Finset.mem_Icc.mp hn).1
    have hFu : F s = ∑ n ∈ Finset.Icc 1 u, w n * c n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have h := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
      simp [w, h]
    apply le_of_tendsto ((hconverges.sub_const (F s)).abs)
    filter_upwards [eventually_ge_atTop u] with v hv
    rw [hFu]
    exact hfinite v hv
  have hF : Continuous F := by
    refine continuous_finsetSum _ fun n hn => ?_
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    exact ((Real.continuous_const_rpow (ne_of_gt hn0)).comp continuous_neg).mul continuous_const
  have hcont : ContinuousAt (fun s : ℝ => (χ.LFunction (s : ℂ)).re) 1 := by
    have hL : ContinuousAt χ.LFunction ((1 : ℝ) : ℂ) := by
      simpa using (χ.differentiableAt_LFunction 1 (.inr hχ)).continuousAt
    have hReal : ContinuousAt Complex.ofReal (1 : ℝ) := Complex.continuous_ofReal.continuousAt
    exact Complex.continuous_re.continuousAt.comp (hL.comp hReal)
  have hlim := ((hcont.sub hF.continuousAt).abs.tendsto).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have hev : ∀ᶠ s : ℝ in 𝓝[Set.Ioi 1] 1, |(χ.LFunction (s : ℂ)).re - F s| ≤ 2 * (m : ℝ) / (u + 1) := by
    filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ioi 1)] with s hs
    exact hright s hs
  have h := le_of_tendsto hlim hev
  simpa [F, c, Real.rpow_neg_one, div_eq_mul_inv, mul_comm] using h


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
private theorem leaf_divisor_floor_tail_task814 (c : ℕ → ℝ) (U N : ℕ) : ∑ d ∈ Finset.Ioc U N, c d * ((N / d : ℕ) : ℝ) =
      ∑ k ∈ Finset.Ioc 0 (N / (U + 1)), ∑ d ∈ Finset.Ioc U (N / k), c d := by
  let V := N / (U + 1)
  calc
    _ = ∑ d ∈ Finset.Ioc U N, ∑ k ∈ Finset.Ioc 0 V, if k * d ≤ N then c d else 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdU : U + 1 ≤ d := (Finset.mem_Ioc.mp hd).1
      have hd0 : 0 < d := by omega
      have hsub : N / d ≤ V := Nat.div_le_div_left hdU (Nat.succ_pos U)
      have hset : (Finset.Ioc 0 V).filter (fun k => k * d ≤ N) = Finset.Ioc 0 (N / d) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Ioc, ← Nat.le_div_iff_mul_le hd0]
        omega
      rw [← Finset.sum_filter, hset]
      simp [nsmul_eq_mul, mul_comm]
    _ = ∑ k ∈ Finset.Ioc 0 V, ∑ d ∈ Finset.Ioc U N, if k * d ≤ N then c d else 0 := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 := (Finset.mem_Ioc.mp hk).1
      have hsub : N / k ≤ N := Nat.div_le_self _ _
      have hset : (Finset.Ioc U N).filter (fun d => k * d ≤ N) = Finset.Ioc U (N / k) := by
        ext d
        rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc, mul_comm k d, ← Nat.le_div_iff_mul_le hk0]
        omega
      rw [← Finset.sum_filter, hset]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
private theorem leaf_divisor_floor_prefix_task814 (c : ℕ → ℝ) {U N : ℕ} (hUN : U ≤ N)
    {m ℓ : ℝ} (hm : 0 ≤ m) (hc : ∀ n, |c n| ≤ 1)
    (hPrefix : ∀ k, |∑ i ∈ Finset.range k, c i| ≤ m)
    (hApprox : |ℓ - ∑ n ∈ Finset.Ioc 0 U, c n / (n : ℝ)| ≤ 2 * m / (U + 1)) : |∑ d ∈ Finset.Ioc 0 N, c d * ((N / d : ℕ) : ℝ) - ℓ * (N : ℝ)| ≤
      U + 4 * m * (N : ℝ) / (U + 1) := by
  let F : ℝ := ∑ n ∈ Finset.Ioc 0 U, c n / (n : ℝ)
  let f (d : ℕ) := c d * ((N / d : ℕ) : ℝ)
  have hfloor (d : ℕ) : |((N / d : ℕ) : ℝ) - (N : ℝ) / d| ≤ 1 := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    have hf := Nat.floor_le (show 0 ≤ (N : ℝ) / d by positivity)
    have ht := Nat.lt_floor_add_one ((N : ℝ) / d)
    rw [abs_of_nonpos (sub_nonpos.mpr hf)]
    linarith
  have hF : (∑ d ∈ Finset.Ioc 0 U, c d * ((N : ℝ) / d)) = F * (N : ℝ) := by
    rw [show F = ∑ n ∈ Finset.Ioc 0 U, c n / (n : ℝ) by rfl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hhead : |(∑ d ∈ Finset.Ioc 0 U, f d) - F * (N : ℝ)| ≤ (U : ℝ) := by
    rw [← hF, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ d ∈ Finset.Ioc 0 U, |f d - c d * ((N : ℝ) / d)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Ioc 0 U, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [show f d - c d * ((N : ℝ) / d) = c d * (((N / d : ℕ) : ℝ) - (N : ℝ) / d) by
          dsimp [f]; ring, abs_mul]
        simpa using mul_le_mul (hc d) (hfloor d) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      _ = _ := by simp
  have hmain : |(F - ℓ) * (N : ℝ)| ≤ 2 * m * (N : ℝ) / (U + 1) := by
    rw [abs_mul, show |(N : ℝ)| = (N : ℝ) from abs_of_nonneg (Nat.cast_nonneg N), abs_sub_comm F ℓ]
    calc
      _ ≤ (2 * m / (U + 1)) * (N : ℝ) := mul_le_mul_of_nonneg_right hApprox (by positivity)
      _ = _ := by ring
  have htail : |∑ d ∈ Finset.Ioc U N, f d| ≤ 2 * m * (N : ℝ) / (U + 1) := by
    change |∑ d ∈ Finset.Ioc U N, c d * ((N / d : ℕ) : ℝ)| ≤ _
    rw [leaf_divisor_floor_tail_task814]
    calc
      _ ≤ ∑ k ∈ Finset.Ioc 0 (N / (U + 1)), |∑ d ∈ Finset.Ioc U (N / k), c d| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Ioc 0 (N / (U + 1)), (2 * m) := by
        refine Finset.sum_le_sum fun k _ => ?_
        simpa using leaf_weighted_prefix_interval_task814 c (fun _ => 1) hm hPrefix
          (fun _ => by norm_num) antitone_const U (N / k)
      _ = ((N / (U + 1) : ℕ) : ℝ) * (2 * m) := by simp [nsmul_eq_mul]
      _ ≤ ((N : ℝ) / (U + 1)) * (2 * m) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [Nat.cast_add, Nat.cast_one] using (Nat.cast_div_le (m := N) (n := U + 1) (α := ℝ))
      _ = _ := by ring
  change |(∑ d ∈ Finset.Ioc 0 N, f d) - ℓ * (N : ℝ)| ≤ _
  rw [← Finset.sum_Ioc_consecutive f (Nat.zero_le U) hUN,
    show (∑ d ∈ Finset.Ioc 0 U, f d) + (∑ d ∈ Finset.Ioc U N, f d) - ℓ * (N : ℝ) =
      ((∑ d ∈ Finset.Ioc 0 U, f d) - F * (N : ℝ)) + ((F - ℓ) * (N : ℝ)) +
        (∑ d ∈ Finset.Ioc U N, f d) by ring]
  calc
    _ ≤ |(∑ d ∈ Finset.Ioc 0 U, f d) - F * (N : ℝ)| + |(F - ℓ) * (N : ℝ)| +
          |∑ d ∈ Finset.Ioc U N, f d| := by
      exact (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ (U : ℝ) + (2 * m * (N : ℝ) / (U + 1)) + (2 * m * (N : ℝ) / (U + 1)) :=
      add_le_add (add_le_add hhead hmain) htail
    _ = _ := by ring


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
private theorem leaf_knapowski_divisor_prefix_task814 {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) (N : ℕ) :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    |∑ n ∈ Finset.Ioc 0 N, knapA1129 χ n - (χ.LFunction 1).re * N| ≤
      5 * (m : ℝ) * Real.sqrt N := by
  intro knapA1129
  let c (n : ℕ) := (χ (n : ZMod m)).re
  let U := N.sqrt
  let f : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else c n, by simp⟩
  have hf (n : ℕ) : (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n = knapA1129 χ n := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    exact Finset.sum_congr rfl fun d hd => by
      simp [f, c, (Nat.pos_of_mem_divisors hd).ne']
  have hconv : ∑ n ∈ Finset.Ioc 0 N, knapA1129 χ n =
      ∑ d ∈ Finset.Ioc 0 N, c d * ((N / d : ℕ) : ℝ) := by
    simp_rw [← hf]
    rw [ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
    exact Finset.sum_congr rfl fun d hd => by simp [f, (Finset.mem_Ioc.mp hd).1.ne']
  have happrox := leaf_character_L_one_approx_task814 χ hχ U
  have hIcc : Finset.Icc 1 U = Finset.Ioc 0 U := Finset.Icc_add_one_left_eq_Ioc 0 U
  rw [hIcc] at happrox
  have hcoeff (n : ℕ) : |c n| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ _)
  have hfloor := leaf_divisor_floor_prefix_task814 c (Nat.sqrt_le_self N) (Nat.cast_nonneg m)
    hcoeff (leaf_character_prefix_bound_task814 χ hχ) happrox
  have hU₂ : (U : ℝ) ^ 2 ≤ N := by
    exact_mod_cast (show U ^ 2 ≤ N by simpa [U, pow_two] using Nat.sqrt_le N)
  have hU₂' : (N : ℝ) ≤ ((U : ℝ) + 1) ^ 2 := by
    exact_mod_cast (show N ≤ (U + 1) ^ 2 by simpa [U, pow_two] using (Nat.lt_succ_sqrt N).le)
  have hlow : (U : ℝ) ≤ Real.sqrt N :=
    (Real.le_sqrt (Nat.cast_nonneg U) (Nat.cast_nonneg N)).2 hU₂
  have hhigh : Real.sqrt (N : ℝ) ≤ (U : ℝ) + 1 := (Real.sqrt_le_left (by positivity)).2 hU₂'
  have hquot : (N : ℝ) / (U + 1) ≤ Real.sqrt N := by
    rw [div_le_iff₀ (by positivity : 0 < (U : ℝ) + 1)]
    calc
      (N : ℝ) = Real.sqrt N * Real.sqrt N := by rw [← pow_two, Real.sq_sqrt (Nat.cast_nonneg N)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hhigh (Real.sqrt_nonneg _)
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [hconv]
  calc
    _ ≤ (U : ℝ) + 4 * (m : ℝ) * (N : ℝ) / (U + 1) := hfloor
    _ = (U : ℝ) + (4 * (m : ℝ)) * ((N : ℝ) / (U + 1)) := by ring
    _ ≤ Real.sqrt N + 4 * (m : ℝ) * Real.sqrt N :=
      add_le_add hlow (mul_le_mul_of_nonneg_left hquot (by positivity))
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hm1 (Real.sqrt_nonneg (N : ℝ))]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
private theorem leaf_reciprocal_sqrt_step_task814 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : (x⁻¹ - y⁻¹) * Real.sqrt x ≤ 2 * ((Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹) := by
  let r := Real.sqrt x
  let s := Real.sqrt y
  have hr : 0 < r := Real.sqrt_pos_of_pos hx
  have hrs : r ≤ s := Real.sqrt_le_sqrt hxy
  have hs : 0 < s := hr.trans_le hrs
  have hr2 : r ^ 2 = x := Real.sq_sqrt hx.le
  have hs2 : s ^ 2 = y := Real.sq_sqrt (hx.le.trans hxy)
  change (x⁻¹ - y⁻¹) * r ≤ 2 * (r⁻¹ - s⁻¹)
  rw [← hr2, ← hs2]
  have hdiff : 0 ≤ r⁻¹ - s⁻¹ := sub_nonneg.mpr (inv_anti₀ hr hrs)
  have hscale : r * s⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hs]
    exact hrs
  calc
    _ = (r⁻¹ - s⁻¹) * (1 + r * s⁻¹) := by field_simp; ring
    _ ≤ (r⁻¹ - s⁻¹) * 2 := mul_le_mul_of_nonneg_left (by linarith) hdiff
    _ = _ := by ring


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
private theorem leaf_reciprocal_sqrt_window_task814 (c : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ n : ℕ, |∑ i ∈ Finset.range (n + 1), c i| ≤ C * Real.sqrt n)
    {u v : ℕ} (hu : 0 < u) : |∑ n ∈ Finset.Ioc u v, c n / (n : ℝ)| ≤ 4 * C / Real.sqrt u := by
  by_cases huv : u < v
  · let F (n : ℕ) := ∑ i ∈ Finset.range (n + 1), c i
    let w (n : ℕ) : ℝ := (n : ℝ)⁻¹
    let z (n : ℕ) : ℝ := (Real.sqrt n)⁻¹
    have hw (n : ℕ) : 0 ≤ w n := inv_nonneg.mpr (Nat.cast_nonneg n)
    have hz (n : ℕ) : 0 ≤ z n := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hmono {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) : z j ≤ z i :=
      inv_anti₀ (Real.sqrt_pos_of_pos (by exact_mod_cast hi))
        (Real.sqrt_le_sqrt (by exact_mod_cast hij))
    have hwz (n : ℕ) (hn : 0 < n) : w n * Real.sqrt n = z n := by
      let r := Real.sqrt (n : ℝ)
      have hr : 0 < r := Real.sqrt_pos_of_pos (by exact_mod_cast hn)
      change (n : ℝ)⁻¹ * r = r⁻¹
      rw [show (n : ℝ) = r ^ 2 from (Real.sq_sqrt (Nat.cast_nonneg n)).symm]
      field_simp
    have hcut (p q : ℕ) (hqp : q ≤ p) (huq : u ≤ q) : |w p * F q| ≤ C * z u := by
      rw [abs_mul, abs_of_nonneg (hw p)]
      calc
        _ ≤ w p * (C * Real.sqrt q) := mul_le_mul_of_nonneg_left (hc q) (hw p)
        _ ≤ w p * (C * Real.sqrt p) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (by exact_mod_cast hqp)) hC) (hw p)
        _ = C * z p := by rw [← hwz p (hu.trans_le (huq.trans hqp))]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hmono hu (huq.trans hqp)) hC
    have htel : ∑ i ∈ Finset.Ioc u (v - 1), (z i - z (i + 1)) = z (u + 1) - z v := by
      rw [← Finset.Ico_add_one_add_one_eq_Ioc, Nat.sub_add_cancel (by omega : 1 ≤ v)]
      calc
        _ = -(∑ i ∈ Finset.Ico (u + 1) v, (z (i + 1) - z i)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ => (neg_sub _ _).symm
        _ = _ := by rw [Finset.sum_Ico_sub _ (by omega), neg_sub]
    have hs : |∑ i ∈ Finset.Ioc u (v - 1), (w (i + 1) - w i) * F i| ≤ 2 * C * z u := calc
      _ ≤ ∑ i ∈ Finset.Ioc u (v - 1), |(w (i + 1) - w i) * F i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Ioc u (v - 1), 2 * C * (z i - z (i + 1)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi0 : 0 < (i : ℝ) := by exact_mod_cast hu.trans (Finset.mem_Ioc.mp hi).1
        have hi' : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ i
        have hw' : w (i + 1) ≤ w i := inv_anti₀ hi0 hi'
        rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hw'), neg_sub]
        calc
          _ ≤ (w i - w (i + 1)) * (C * Real.sqrt i) :=
            mul_le_mul_of_nonneg_left (hc i) (sub_nonneg.mpr hw')
          _ = C * ((w i - w (i + 1)) * Real.sqrt i) := by ring
          _ ≤ C * (2 * (z i - z (i + 1))) :=
            mul_le_mul_of_nonneg_left (leaf_reciprocal_sqrt_step_task814 hi0 hi') hC
          _ = _ := by ring
      _ = 2 * C * (z (u + 1) - z v) := by rw [← Finset.mul_sum, htel]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((sub_le_self _ (hz v)).trans (hmono hu (Nat.le_succ u))) (by positivity)
    have hparts := Finset.sum_Ioc_by_parts w c huv
    simp only [smul_eq_mul] at hparts
    have hsum : (∑ n ∈ Finset.Ioc u v, c n / (n : ℝ)) = ∑ n ∈ Finset.Ioc u v, w n * c n :=
      Finset.sum_congr rfl fun n _ => by dsimp [w]; rw [div_eq_mul_inv, mul_comm]
    rw [hsum, hparts, div_eq_mul_inv]
    change |w v * F v - w (u + 1) * F u -
      ∑ i ∈ Finset.Ioc u (v - 1), (w (i + 1) - w i) * F i| ≤ 4 * C * z u
    obtain ⟨h₀, h₁⟩ := abs_le.mp (hcut v v le_rfl huv.le)
    obtain ⟨h₂, h₃⟩ := abs_le.mp (hcut (u + 1) u (Nat.le_succ u) le_rfl)
    obtain ⟨h₄, h₅⟩ := abs_le.mp hs
    exact abs_le.mpr ⟨by linarith only [h₀, h₃, h₅], by linarith only [h₁, h₂, h₄]⟩
  · have he : Finset.Ioc u v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨h₀, h₁⟩ := Finset.mem_Ioc.mp hn
      exact huv (h₀.trans_le h₁)
    rw [he, Finset.sum_empty, abs_zero]
    positivity


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
private theorem leaf_reciprocal_window_log_task814 {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) : ∑ n ∈ Finset.Ioc u v, (n : ℝ)⁻¹ ≤ Real.log v - Real.log u := by
  have hu0 : 0 < (u : ℝ) := by exact_mod_cast hu
  have hv0 : 0 < (v : ℝ) := by exact_mod_cast hu.trans_le huv
  have hUV : (u : ℝ) ≤ v := by exact_mod_cast huv
  calc
    _ = ∑ n ∈ Finset.Ico u v, ((n + 1 : ℕ) : ℝ)⁻¹ := by
      rw [Finset.sum_Ico_add' (fun (i : ℕ) => (i : ℝ)⁻¹) u v (c := 1),
        Finset.Ico_add_one_add_one_eq_Ioc]
    _ ≤ ∫ x in (u : ℝ)..(v : ℝ), x⁻¹ := (inv_antitoneOn_Icc_right hu0).sum_le_integral_Ico huv
    _ = _ := by
      rw [integral_inv, Real.log_div hv0.ne' hu0.ne']
      rw [Set.uIcc_of_le hUV]
      simp [not_le.mpr hu0]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
private theorem leaf_display73_window_direct_task814 :
    let knapA1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) (n : ℕ) : ℝ := (∑ d ∈ n.divisors, (χ₁ ((d : ℕ) : ZMod m)).re);
    ∃ B : ℝ, 0 < B ∧
      ∀ {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) {a b X : ℝ},
        χ ≠ 1 → χ * χ = 1 → 6 ≤ a → a ≤ b → 3 ≤ X → (m : ℝ) ≤ X →
        ∑ n ∈ Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ (b + 2)⌋₊, knapA1129 χ n / n ≤
          max (χ.LFunction 1).re 0 * ((b + 2) * Real.log X) + B / X := by
  intro knapA1129
  refine ⟨20, by norm_num, ?_⟩
  intro m hm χ a b X hχ _ ha hab hX hmX
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by positivity
  let u := ⌈X ^ a⌉₊ - 1
  let v := ⌊X ^ (b + 2)⌋₊
  obtain ⟨hceil, hu5, huvR⟩ := leaf_display73_cutoffs_task814 ha hab hX
  have huv : u ≤ v := Nat.le_floor huvR
  have hu1 : (1 : ℝ) ≤ u := (one_le_pow₀ hX1).trans hu5
  have hu : 0 < u := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hu1)
  have hv0 : 0 < (v : ℝ) := by exact_mod_cast hu.trans_le huv
  let ℓ := (χ.LFunction 1).re
  let c (n : ℕ) : ℝ := if n = 0 then 0 else knapA1129 χ n - ℓ
  have hprefix (N : ℕ) : |∑ i ∈ Finset.range (N + 1), c i| ≤ (5 * (m : ℝ)) * Real.sqrt N := by
    have he : ∑ i ∈ Finset.range (N + 1), c i = (∑ i ∈ Finset.Ioc 0 N, knapA1129 χ i) - ℓ * N := by
      rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N),
        Finset.sum_insert (by simp), show c 0 = 0 by simp [c], zero_add, Finset.Icc_add_one_left_eq_Ioc]
      calc
        _ = ∑ i ∈ Finset.Ioc 0 N, (knapA1129 χ i - ℓ) :=
          Finset.sum_congr rfl fun i hi => by simp [c, (Finset.mem_Ioc.mp hi).1.ne']
        _ = _ := by simp [Finset.sum_sub_distrib, nsmul_eq_mul, mul_comm]
    rw [he]
    exact leaf_knapowski_divisor_prefix_task814 χ hχ N
  have hSqrt : X ^ 2 ≤ Real.sqrt u := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg u)]
    calc
      (X ^ 2) ^ 2 = X ^ (4 : ℕ) := by ring
      _ ≤ X ^ (5 : ℕ) := pow_le_pow_right₀ hX1 (by norm_num)
      _ ≤ _ := hu5
  have herr : |∑ n ∈ Finset.Ioc u v, c n / (n : ℝ)| ≤ 20 / X := calc
    _ ≤ 4 * (5 * (m : ℝ)) / Real.sqrt u := leaf_reciprocal_sqrt_window_task814 c (by positivity) hprefix hu
    _ = (20 * (m : ℝ)) / Real.sqrt u := by ring
    _ ≤ (20 * X) / (X ^ 2) := by gcongr
    _ = _ := by field_simp
  have hlogv : Real.log (v : ℝ) ≤ (b + 2) * Real.log X := by
    rw [← Real.log_rpow hX0]
    exact Real.log_le_log hv0 (Nat.floor_le (by positivity))
  have hH : (∑ n ∈ Finset.Ioc u v, (n : ℝ)⁻¹) ≤ (b + 2) * Real.log X := by
    have hlogu := Real.log_nonneg hu1
    linarith only [leaf_reciprocal_window_log_task814 hu huv, hlogv, hlogu]
  have hmain : ℓ * (∑ n ∈ Finset.Ioc u v, (n : ℝ)⁻¹) ≤ max ℓ 0 * ((b + 2) * Real.log X) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun _ _ => by positivity)).trans
      (mul_le_mul_of_nonneg_left hH (le_max_right _ _))
  change ∑ n ∈ Finset.Icc ⌈X ^ a⌉₊ v, knapA1129 χ n / n ≤ max ℓ 0 * ((b + 2) * Real.log X) + 20 / X
  rw [hceil, Finset.Icc_add_one_left_eq_Ioc]
  have he : ∑ n ∈ Finset.Ioc u v, knapA1129 χ n / n =
      (∑ n ∈ Finset.Ioc u v, c n / (n : ℝ)) + ℓ * (∑ n ∈ Finset.Ioc u v, (n : ℝ)⁻¹) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := (hu.trans (Finset.mem_Ioc.mp hn).1).ne'
    simp [c, hn0, div_eq_mul_inv]
    ring
  linarith only [he, hmain, (abs_le.mp herr).2]


end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814
open Filter DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129
open scoped Classical
private theorem leaf_knapowski_display72_to_21_proved_task814 :
    let posPrimePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 1),
    1 / (n : ℝ));
    ∀ c₈ a b c₃₆ : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c₃₆ →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c₃₆ * lam)) < posPrimePowSum1129 χ₁ a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X := by
  intro posPrimePowSum1129
  exact (
display72_to_21_of_window_task814 leaf_display73_window_direct_task814


  )

end LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814

namespace LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129
open Real Finset
open Decomp559b (SelectedRealZero)
open LeanLab.PNTPort.Gallagher (win)
open LeanLab.ExceptionalSet.UpJ200.PrimeProduct731 (selectedShortCoefficient731)
open LeanLab.ExceptionalSet.UpJ200.AbsentSelected732 (leaf_absent_log_weight leaf_absent_window_partition)
open LeanLab.Linnik.ExplicitFormula
private theorem repulsion_main_term1129 {CD c₁ K Λ δ LT LP : ℝ} (hCD : 0 ≤ CD) (hc₁ : 0 < c₁)
    (hK : 1 ≤ K) (hΛ : 1 ≤ Λ)
    (hexpΛ : Real.exp (-Λ) = δ * LT / (Real.exp 1 * c₁))
    (hδT : δ * LT ≤ 20 * (δ * LP)) : CD * Real.exp (-(K * Λ)) ≤ 20 * CD / c₁ * (δ * LP) * Real.exp (-K) := by
  have hE0 : 0 < Real.exp (-K) := Real.exp_pos _
  have h1 : Real.exp (-(K * Λ)) ≤ Real.exp (-Λ) * Real.exp 1 * Real.exp (-K) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hΛ)]
  have h2 : Real.exp (-Λ) * Real.exp 1 = δ * LT / c₁ := by
    rw [hexpΛ]
    have := (Real.exp_pos 1).ne'
    field_simp
  have h3 : δ * LT / c₁ ≤ 20 * (δ * LP) / c₁ := div_le_div_of_nonneg_right hδT hc₁.le
  calc CD * Real.exp (-(K * Λ))
      ≤ CD * (Real.exp (-Λ) * Real.exp 1 * Real.exp (-K)) := mul_le_mul_of_nonneg_left h1 hCD
    _ = CD * (δ * LT / c₁ * Real.exp (-K)) := by rw [h2]
    _ ≤ CD * (20 * (δ * LP) / c₁ * Real.exp (-K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hE0.le) hCD
    _ = 20 * CD / c₁ * (δ * LP) * Real.exp (-K) := by ring


end LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129

namespace LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129
open Real Finset
open Decomp559b (SelectedRealZero)
open LeanLab.PNTPort.Gallagher (win)
open LeanLab.ExceptionalSet.UpJ200.PrimeProduct731 (selectedShortCoefficient731)
open LeanLab.ExceptionalSet.UpJ200.AbsentSelected732 (leaf_absent_log_weight leaf_absent_window_partition)
open LeanLab.Linnik.ExplicitFormula
private theorem siegel_remainder1129 {P Q cS δ κ : ℝ} (hP : 2 ≤ P) (hPQ : P ≤ Q) (hQP : Q ≤ 2 * P)
    (hcS : 0 < cS) (hs : cS * P ^ (-(1 / 2 : ℝ)) ≤ δ)
    (hKQ : 2 * Real.exp (2 * κ) / (Real.log 2) ^ 2 ≤ Q) : 2 * Q⁻¹ ≤ 2 / cS * (δ * Real.log P) * Real.exp (-κ) := by
  have hP0 : 0 < P := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2P : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) hP
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = Real.exp (-κ) := ⟨_, rfl⟩
  rw [← hEdef]
  have hE0 : 0 < E := by rw [hEdef]; exact Real.exp_pos _
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = P ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  rw [← hsdef] at hs
  have hs0 : 0 < s := by rw [hsdef]; exact Real.rpow_pos_of_pos hP0 _
  have hss : s * s = P⁻¹ := by
    rw [hsdef, ← Real.rpow_add hP0]
    norm_num
    exact Real.rpow_neg_one P
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hs
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = Real.log 2 * E := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [htdef]; positivity
  have hEE : Real.exp (2 * κ) * (E * E) = 1 := by
    rw [hEdef, ← Real.exp_add, ← Real.exp_add]
    have : 2 * κ + (-κ + -κ) = 0 := by ring
    rw [this, Real.exp_zero]
  have hKt : 2 * Real.exp (2 * κ) / (Real.log 2) ^ 2 * (t * t) = 2 := by
    rw [htdef]
    have hl := hlog2.ne'
    have e : 2 * Real.exp (2 * κ) / (Real.log 2) ^ 2 * (Real.log 2 * E * (Real.log 2 * E)) =
        2 * (Real.exp (2 * κ) * (E * E)) := by
      field_simp
    rw [e, hEE, mul_one]
  have h2 : (2 : ℝ) ≤ Q * (t * t) := by
    rw [← hKt]
    exact mul_le_mul_of_nonneg_right hKQ (by positivity)
  have hPinv : P⁻¹ ≤ t * t := by
    rw [inv_le_iff_one_le_mul₀ hP0]
    nlinarith [mul_le_mul_of_nonneg_right hQP (by positivity : (0:ℝ) ≤ t * t)]
  have hst : s ≤ t := by
    by_contra! hlt
    nlinarith [mul_lt_mul'' hlt hlt ht0.le ht0.le]
  have hsS : s ≤ δ / cS := (le_div_iff₀ hcS).2 (by linarith)
  have hQinv : Q⁻¹ ≤ P⁻¹ := inv_anti₀ hP0 hPQ
  have h1 : s * s ≤ δ / cS * t := mul_le_mul hsS hst hs0.le (by positivity)
  have h3 : δ / cS * t ≤ δ / cS * (Real.log P * E) := by
    rw [htdef]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_right hlog2P hE0.le
  calc 2 * Q⁻¹ ≤ 2 * (δ / cS * (Real.log P * E)) := by linarith
    _ = 2 / cS * (δ * Real.log P) * E := by ring


end LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129

namespace LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129
open Real Finset
open Decomp559b (SelectedRealZero)
open LeanLab.PNTPort.Gallagher (win)
open LeanLab.ExceptionalSet.UpJ200.PrimeProduct731 (selectedShortCoefficient731)
open LeanLab.ExceptionalSet.UpJ200.AbsentSelected732 (leaf_absent_log_weight leaf_absent_window_partition)
open LeanLab.Linnik.ExplicitFormula
private theorem exceptional_zero_mass_of1129
    (hDH : (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ T : ℝ, 2 ≤ T → ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      (r : ℝ) ≤ T → χ.IsPrimitive → χ ≠ 1 → 1 - c₁ / Real.log T < β → β < 1 →
      χ.LFunction (β : ℂ) = 0 →
        mult χ (β : ℂ) = 1 ∧
        ∀ (q : ℕ) (_ : NeZero q) (ψ : DirichletCharacter ℂ q), (q : ℝ) ≤ T →
          ψ.IsPrimitive → ∀ ρ : ℂ, ψ.LFunction ρ = 0 → |ρ.im| ≤ T →
            ¬ (q = r ∧ HEq ψ χ ∧ ρ = (β : ℂ)) →
            ρ.re ≤ 1 - c₂ / Real.log T *
              Real.log (Real.exp 1 * c₁ / ((1 - β) * Real.log T))))
    (hdens : (∃ c C θ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ η : ℝ, 0 < η →
      ∀ S : (k : ℕ) → DirichletCharacter ℂ (k + 1) → Finset ℂ,
        (∀ k χ ρ, ρ ∈ S k χ → χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ ((N : ℝ) ^ θ) ^ 10 ∧ ρ.re ≤ 1 - η) →
        ∑ k ∈ range ⌊(N : ℝ) ^ θ⌋₊,
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
            ∑ ρ ∈ S k χ, (mult χ ρ : ℝ) * ((N : ℝ) / ((N : ℝ) ^ θ) ^ 8) ^ (ρ.re - 1)
          ≤ C * Real.exp (-c * η * Real.log N)))
    (hsieg : (∀ (ε : ℝ) (hε : 0 < ε), ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 1 ≤ T →
      ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
        (r : ℝ) ≤ T → χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → β < 1 →
        χ.LFunction (β : ℂ) = 0 → c * T ^ (-ε) ≤ 1 - β)) : ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
    ∃ c C θ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ₀ ∧
      ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ P : ℝ, 2 ≤ P → P ≤ (N : ℝ) ^ θ → (N : ℝ) ^ θ ≤ 2 * P →
        ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
          (r : ℝ) ≤ P → χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
          1 - b / Real.log P ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
          let Q := (N : ℝ) ^ θ
          ∑ k ∈ range ⌊P⌋₊,
            ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
              (asmZ k ψ r β N Q + Q⁻¹ ^ 3) ≤
            C * ((1 - β) * Real.log P) * Real.exp (-c / θ) := by
  classical
  obtain ⟨c₁, c₂, hc₁, hc₂, hDH⟩ := hDH
  obtain ⟨cD, CD, θD, hcD, hCD, hθD, hdens⟩ := hdens
  obtain ⟨cS, hcS, hsieg⟩ := hsieg (1 / 2) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min (c₁ / 40) (Real.log 2 / 2), lt_min (by positivity) (by positivity),
    fun b hb hbb₀' => ?_⟩
  have hbb₀ : b ≤ c₁ / 40 := hbb₀'.trans (min_le_left _ _)
  have hblog : b ≤ Real.log 2 / 2 := hbb₀'.trans (min_le_right _ _)
  obtain ⟨c', hc'def⟩ : ∃ c' : ℝ, c' = cD * c₂ / 10 := ⟨_, rfl⟩
  have hc' : 0 < c' := by rw [hc'def]; positivity
  refine ⟨c', 20 * CD / c₁ + 2 / cS, min (min θD (1 / 11)) c', hc',
    by positivity, lt_min (lt_min hθD (by norm_num)) hc', ?_⟩
  intro θ hθ hθ₀
  have hθD' : θ ≤ θD := hθ₀.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hθ11 : θ ≤ 1 / 11 := hθ₀.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hθc : θ ≤ c' := hθ₀.le.trans (min_le_right _ _)
  obtain ⟨N₁, hN₁⟩ := hdens θ hθ hθD'
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 2 * Real.exp (2 * (c' / θ)) / (Real.log 2) ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hKdef]; positivity
  refine ⟨max N₁ (max 2 ⌈K ^ (1 / θ)⌉₊), ?_⟩
  intro N hN P hP hPQ hQP r hrz χ β hrP hp hχ2 hne hβcut hβ1 hzero Q
  have hN₁' : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2n : 2 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2n
  have hN0 : (0 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hP0 : 0 < P := by linarith
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hlog2P : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) hP
  have hQ : 2 ≤ Q := hP.trans hPQ
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hKQ : K ≤ Q := by
    have hn : ⌈K ^ (1 / θ)⌉₊ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    have h1 : K ^ (1 / θ) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hK0.le _) h1 hθ.le
    rwa [← Real.rpow_mul hK0.le, one_div_mul_cancel hθ.ne', Real.rpow_one] at h2
  -- the height and its logarithm
  have hT : (2 : ℝ) ≤ Q ^ 10 := hQ.trans (le_self_pow₀ hQ1 (by norm_num))
  have hlogQ : Real.log Q = θ * Real.log N := Real.log_rpow hN0 θ
  have hlogT : Real.log (Q ^ 10) = 10 * Real.log Q := by
    rw [Real.log_pow]; norm_num
  have hlogQ0 : 0 < Real.log Q := Real.log_pos (by linarith)
  have hlogT0 : 0 < Real.log (Q ^ 10) := by rw [hlogT]; positivity
  have hlogQP : Real.log Q ≤ 2 * Real.log P := by
    have h := Real.log_le_log hQ0 hQP
    rw [Real.log_mul (by norm_num) hP0.ne'] at h
    linarith
  have hδ0 : 0 < 1 - β := by linarith
  have hδP : (1 - β) * Real.log P ≤ b := by
    have h : 1 - β ≤ b / Real.log P := by linarith
    exact (le_div_iff₀ hlogP).1 h
  have hβ0 : 0 < β := by
    nlinarith [mul_le_mul_of_nonneg_left hlog2P hδ0.le]
  have hδT : (1 - β) * Real.log (Q ^ 10) ≤ 20 * ((1 - β) * Real.log P) := by
    rw [hlogT]
    nlinarith [mul_le_mul_of_nonneg_left hlogQP hδ0.le]
  have hδT' : (1 - β) * Real.log (Q ^ 10) ≤ c₁ / 2 := by linarith
  have hδTpos : 0 < (1 - β) * Real.log (Q ^ 10) := by positivity
  have hrT : (r : ℝ) ≤ Q ^ 10 :=
    (hrP.trans hPQ).trans (le_self_pow₀ hQ1 (by norm_num))
  have hstrict : 1 - c₁ / Real.log (Q ^ 10) < β := by
    have h : 1 - β < c₁ / Real.log (Q ^ 10) := (lt_div_iff₀ hlogT0).2 (by linarith)
    linarith
  obtain ⟨hsimple, hrep⟩ := hDH (Q ^ 10) hT r hrz χ β hrT hp hne hstrict hβ1 hzero
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ,
      Λ = Real.log (Real.exp 1 * c₁ / ((1 - β) * Real.log (Q ^ 10))) := ⟨_, rfl⟩
  have hargpos : 0 < Real.exp 1 * c₁ / ((1 - β) * Real.log (Q ^ 10)) := by positivity
  have hΛ : 1 ≤ Λ := by
    rw [hΛdef, Real.le_log_iff_exp_le hargpos, le_div_iff₀ hδTpos]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = c₂ / Real.log (Q ^ 10) * Λ := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  -- the base
  let Y := (N : ℝ) / Q ^ 8
  have hY0 : 0 < Y := by dsimp [Y]; positivity
  have hQ11 : Q ^ 11 ≤ (N : ℝ) := by
    dsimp [Q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    calc (N : ℝ) ^ (θ * (11 : ℕ)) ≤ (N : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          norm_num
          linarith
      _ = (N : ℝ) := Real.rpow_one _
  have hY : Q ^ 3 ≤ Y := by
    apply (le_div_iff₀ (by positivity : 0 < Q ^ 8)).2
    simpa only [← pow_add] using hQ11
  have hYi : Y⁻¹ ≤ Q⁻¹ ^ 3 := by
    rw [inv_pow]; exact inv_anti₀ (by positivity) hY
  let S : (k : ℕ) → DirichletCharacter ℂ (k + 1) → Finset ℂ := fun k ψ =>
    if k < ⌊P⌋₊ ∧ ψ.IsPrimitive then
      ((zerosTo ψ (Q ^ 10)).filter (fun ρ => 0 < ρ.re)).filter
        (fun ρ => ¬ (k + 1 = r ∧ HEq ψ χ ∧ ρ = (β : ℂ)))
    else ∅
  have hS : ∀ k ψ ρ, ρ ∈ S k ψ → ψ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ Q ^ 10 ∧ ρ.re ≤ 1 - η := by
    intro k ψ ρ hρ
    simp only [S] at hρ
    split_ifs at hρ with hcnd
    · obtain ⟨hρ', hnot⟩ := mem_filter.mp hρ
      obtain ⟨hρz, hρpos⟩ := mem_filter.mp hρ'
      obtain ⟨⟨hzero', _, hne'⟩, hheight⟩ := asm_mem_zerosTo hρz
      have hq : ((k + 1 : ℕ) : ℝ) ≤ P :=
        (Nat.cast_le.mpr (Nat.succ_le_of_lt hcnd.1)).trans (Nat.floor_le (by linarith))
      have hqT : ((k + 1 : ℕ) : ℝ) ≤ Q ^ 10 :=
        (hq.trans hPQ).trans (le_self_pow₀ hQ1 (by norm_num))
      refine ⟨hzero', hρpos, ?_, hheight, ?_⟩
      · by_contra! hge
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inr hne') hge hzero'
      · rw [hηdef, hΛdef]
        exact hrep (k + 1) inferInstance ψ hqT hcnd.2 ρ hzero' hheight hnot
    · simp at hρ
  have hmass' := hN₁ N hN₁' η hη S hS
  have hfloor : ⌊P⌋₊ ≤ ⌊Q⌋₊ := Nat.floor_le_floor hPQ
  have hsub : range ⌊P⌋₊ ⊆ range ⌊Q⌋₊ := range_mono hfloor
  have hnonneg : ∀ k (ψ : DirichletCharacter ℂ (k + 1)),
      0 ≤ ∑ ρ ∈ S k ψ, (mult ψ ρ : ℝ) * Y ^ (ρ.re - 1) := by
    intro k ψ
    exact sum_nonneg fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hY0.le _)
  have hmassP : ∑ k ∈ range ⌊P⌋₊,
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
        ∑ ρ ∈ S k ψ, (mult ψ ρ : ℝ) * Y ^ (ρ.re - 1) ≤
          CD * Real.exp (-cD * η * Real.log N) :=
    (sum_le_sum_of_subset_of_nonneg hsub
      fun k _ _ => sum_nonneg (fun ψ _ => hnonneg k ψ)).trans hmass'
  have hstep : ∀ k ∈ range ⌊P⌋₊, ∀ ψ : DirichletCharacter ℂ (k + 1), ψ.IsPrimitive →
      asmZ k ψ r β N Q + Q⁻¹ ^ 3 ≤
        (∑ ρ ∈ S k ψ, (mult ψ ρ : ℝ) * Y ^ (ρ.re - 1)) + 2 * Q⁻¹ ^ 3 := by
    intro k hk ψ hψ
    have hS' : S k ψ = ((zerosTo ψ (Q ^ 10)).filter (fun ρ => 0 < ρ.re)).filter
        (fun ρ => ¬ (k + 1 = r ∧ HEq ψ χ ∧ ρ = (β : ℂ))) := by
      simp [S, mem_range.mp hk, hψ]
    rw [hS']
    have hγ : k + 1 = r ∧ ψ.LFunction (β : ℂ) = 0 → 0 < β ∧ β < 1 := fun _ => ⟨hβ0, hβ1⟩
    let w : ℂ → ℝ := fun ρ => (mult ψ ρ : ℝ) -
      (if k + 1 = r ∧ ψ.LFunction (β : ℂ) = 0 ∧ ρ = (β : ℂ) then 1 else 0)
    have hw0 : ∀ ρ, 0 ≤ w ρ := asm_weight_nonneg k ψ r β hγ
    have hwle : ∀ ρ, w ρ ≤ mult ψ ρ := by
      intro ρ
      dsimp [w]
      split_ifs <;> linarith
    have h := asm_zsum_split hψ (Q ^ 10) Y hY0 w hw0 hwle
    have hle : ∑ ρ ∈ (zerosTo ψ (Q ^ 10)).filter (fun ρ => 0 < ρ.re), w ρ * Y ^ (ρ.re - 1) ≤
        ∑ ρ ∈ ((zerosTo ψ (Q ^ 10)).filter (fun ρ => 0 < ρ.re)).filter
          (fun ρ => ¬ (k + 1 = r ∧ HEq ψ χ ∧ ρ = (β : ℂ))), (mult ψ ρ : ℝ) * Y ^ (ρ.re - 1) := by
      rw [Finset.sum_filter (fun ρ => ¬ (k + 1 = r ∧ HEq ψ χ ∧ ρ = (β : ℂ)))]
      apply sum_le_sum
      intro ρ _
      have hy : 0 ≤ Y ^ (ρ.re - 1) := Real.rpow_nonneg hY0.le _
      by_cases hcond : k + 1 = r ∧ HEq ψ χ ∧ ρ = (β : ℂ)
      · split_ifs
        obtain ⟨hkr, hh, hρ⟩ := hcond
        subst hkr
        obtain rfl : ψ = χ := eq_of_heq hh
        have hw : w ρ = 0 := by
          rw [hρ]
          simp [w, hzero, hsimple]
        rw [hw, zero_mul]
      · split_ifs
        exact mul_le_mul_of_nonneg_right (hwle ρ) hy
    simp only [asmZ]
    change (∑ ρ ∈ zerosTo ψ (Q ^ 10), w ρ * Y ^ (ρ.re - 1)) + _ ≤ _
    linarith
  have hcount : ∑ k ∈ range ⌊P⌋₊,
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
        (2 * Q⁻¹ ^ 3) ≤ 2 * Q⁻¹ := by
    have hfloor' := (Nat.floor_le (by linarith : 0 ≤ P)).trans hPQ
    calc _ = ∑ k ∈ range ⌊P⌋₊,
          (((univ : Finset (DirichletCharacter ℂ (k + 1))).filter
            (fun ψ => ψ.IsPrimitive)).card : ℝ) * (2 * Q⁻¹ ^ 3) := by
          apply sum_congr rfl
          intro k _
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ range ⌊P⌋₊, Q * (2 * Q⁻¹ ^ 3) := by
          apply sum_le_sum
          intro k hk
          have hcard := (asm_card_prim_le k).trans (Nat.succ_le_of_lt (mem_range.mp hk))
          exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans hfloor') (by positivity)
      _ = (⌊P⌋₊ : ℝ) * (Q * (2 * Q⁻¹ ^ 3)) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ Q * (Q * (2 * Q⁻¹ ^ 3)) := mul_le_mul_of_nonneg_right hfloor' (by positivity)
      _ = 2 * Q⁻¹ := by field_simp
  -- the main term: the repulsion turns the density saving into the factor `1 - β`
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = Real.exp (-c' / θ) := ⟨_, rfl⟩
  have hEdef' : E = Real.exp (-(c' / θ)) := by rw [hEdef, neg_div]
  have hKge : 1 ≤ c' / θ := (le_div_iff₀ hθ).2 (by linarith)
  have hexpo : -cD * η * Real.log N = -(c' / θ * Λ) := by
    rw [hηdef, hlogT, hlogQ, hc'def]
    field_simp
  have hexpΛ : Real.exp (-Λ) = (1 - β) * Real.log (Q ^ 10) / (Real.exp 1 * c₁) := by
    rw [Real.exp_neg, hΛdef, Real.exp_log hargpos, inv_div]
  have hmain : CD * Real.exp (-cD * η * Real.log N) ≤
      20 * CD / c₁ * ((1 - β) * Real.log P) * E := by
    rw [hexpo, hEdef']
    exact repulsion_main_term1129 hCD.le hc₁ hKge hΛ hexpΛ hδT
  -- the remainder: Siegel's estimate
  have hs := hsieg P (by linarith) r hrz χ β hrP hp hχ2 hne hβ1 hzero
  have hrem : 2 * Q⁻¹ ≤ 2 / cS * ((1 - β) * Real.log P) * E := by
    rw [hEdef']
    exact siegel_remainder1129 hP hPQ hQP hcS hs (hKdef ▸ hKQ)
  refine (sum_le_sum fun k hk => sum_le_sum fun ψ hψ =>
    hstep k hk ψ (mem_filter.mp hψ).2).trans ?_
  simp only [sum_add_distrib]
  have e : (20 * CD / c₁ + 2 / cS) * ((1 - β) * Real.log P) * E =
      20 * CD / c₁ * ((1 - β) * Real.log P) * E + 2 / cS * ((1 - β) * Real.log P) * E := by
    ring
  rw [← hEdef, e]
  linarith


end LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129

namespace LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129
open Real Finset
open Decomp559b (SelectedRealZero)
open LeanLab.PNTPort.Gallagher (win)
open LeanLab.ExceptionalSet.UpJ200.PrimeProduct731 (selectedShortCoefficient731)
open LeanLab.ExceptionalSet.UpJ200.AbsentSelected732 (leaf_absent_log_weight leaf_absent_window_partition)
open LeanLab.Linnik.ExplicitFormula
private theorem exceptional_prime_window1129 : ∃ C θ₀ : ℝ, 0 ≤ C ∧ 0 < θ₀ ∧
    ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 2 ≤ X ^ θ →
      let N := ⌈X⌉₊
      let P := X ^ θ
      let Q := (N : ℝ) ^ θ
      ∀ k < ⌊P⌋₊, ∀ χ : DirichletCharacter ℂ (k + 1), χ.IsPrimitive →
        ∀ (r : ℕ) (γ : ℝ), 0 < γ → γ < 1 →
          ∀ l u : ℕ, l ≤ u → u ≤ N →
            ‖∑ n ∈ Ioc l u, corrCoef χ r γ n * (Real.log n : ℂ)‖ ≤
              C * (asmZ k χ r γ N Q + Q⁻¹ ^ 3) * ((u : ℝ) - l + X / P) := by
  classical
  obtain ⟨C, θ₁, hC, hθ₁, hwindow⟩ := window_corr_bound
  refine ⟨8 * C, min θ₁ (1 / 2), by positivity, lt_min hθ₁ (by norm_num), ?_⟩
  intro θ hθ hθ₀
  have hθhalf : θ ≤ 1 / 2 := hθ₀.le.trans (min_le_right _ _)
  obtain ⟨N₀, hN₀⟩ := hwindow θ hθ (hθ₀.le.trans (min_le_left _ _))
  refine ⟨max 16 N₀, ?_⟩
  intro X hX hP N P Q k hk χ hχ r γ hγ0 hγ1 l u hlu hu
  have hγ : k + 1 = r ∧ χ.LFunction (γ : ℂ) = 0 → 0 < γ ∧ γ < 1 := fun _ => ⟨hγ0, hγ1⟩
  have hX16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hXP : 0 < P := by linarith
  have hXN : X ≤ (N : ℝ) := Nat.le_ceil _
  have hN : N₀ ≤ N := by exact_mod_cast (le_max_right (16 : ℝ) (N₀ : ℝ)).trans (hX.trans hXN)
  have hN0' : (0 : ℝ) < N := hX0.trans_le hXN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN2X : (N : ℝ) ≤ 2 * X := by linarith [Nat.ceil_lt_add_one hX0.le]
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hPQ : P ≤ Q := Real.rpow_le_rpow hX0.le hXN hθ.le
  have hQ : 0 < Q := hXP.trans_le hPQ
  have hkQ : k < ⌊Q⌋₊ := hk.trans_le (Nat.floor_le_floor hPQ)
  have hQsqrt : Q ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hθhalf
  have hN16 : (16 : ℝ) ≤ N := hX16.trans hXN
  have hsqrt : 4 ≤ Real.sqrt N := by
    have h := Real.sqrt_le_sqrt hN16
    rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hsq := Real.mul_self_sqrt hN0'.le
  let H : ℕ := ⌊(N : ℝ) / (2 * Q)⌋₊
  have hNH : (2 : ℝ) ≤ (N : ℝ) / (2 * Q) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * Q)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt) (Real.sqrt_nonneg N)]
  have hH2 : 2 ≤ H := Nat.le_floor hNH
  have hH0 : 0 < H := by omega
  have hHr : (N : ℝ) / Q ≤ 4 * (H : ℝ) := by
    have hfloor := Nat.lt_floor_add_one ((N : ℝ) / (2 * Q))
    have htwo : (N : ℝ) / Q = 2 * ((N : ℝ) / (2 * Q)) := by ring
    have hH2r : (2 : ℝ) ≤ H := by exact_mod_cast hH2
    change (N : ℝ) / (2 * Q) < (H : ℝ) + 1 at hfloor
    linarith
  have hHle : (H : ℝ) ≤ X / P := by
    refine (Nat.floor_le (by positivity)).trans ?_
    calc (N : ℝ) / (2 * Q) ≤ (2 * X) / (2 * Q) :=
          div_le_div_of_nonneg_right hN2X (by positivity)
      _ = X / Q := by ring
      _ ≤ X / P := div_le_div_of_nonneg_left hX0.le hXP hPQ
  let W := asmZ k χ r γ N Q + Q⁻¹ ^ 3
  have hW : 0 ≤ W := by
    have hY : (0 : ℝ) < (N : ℝ) / Q ^ 8 := by positivity
    have := asmZ_nonneg k χ r γ hγ hY
    exact add_nonneg this (by positivity)
  let f : ℕ → ℂ := fun n => corrCoef χ r γ n * (Real.log n : ℂ)
  have hshort : ∀ l u : ℕ, l ≤ u → u ≤ N → u - l ≤ H →
      ‖∑ n ∈ Ioc l u, f n‖ ≤ (8 * C * W) * H := by
    intro l u hlu hu hlen
    let M := C * ((N : ℝ) / Q) / Real.log N * W
    have hM : ∀ v ∈ Icc l u, ‖∑ n ∈ Ioc l v, corrCoef χ r γ n‖ ≤ M := by
      intro v hv
      obtain ⟨hlv, hvu⟩ := mem_Icc.mp hv
      have hvN : v ≤ 2 * N + 2 := by omega
      have hlen' : v - l ≤ H := by omega
      have hvLen : (v : ℝ) - l ≤ (N : ℝ) / (2 * Q) := by
        have hvNat : ((v - l : ℕ) : ℝ) ≤ H := by exact_mod_cast hlen'
        rw [Nat.cast_sub hlv] at hvNat
        exact hvNat.trans (Nat.floor_le (by positivity))
      simpa only [M, W, asmZ] using
        hN₀ N hN k hkQ χ hχ r γ hγ v l hlv hvN hvLen
    have hM0 : 0 ≤ M := by
      dsimp [M]
      positivity
    have hlog : Real.log u ≤ Real.log N := by
      cases u with
      | zero => simpa using hlogN.le
      | succ u => exact Real.log_le_log (by positivity) (by exact_mod_cast hu)
    calc ‖∑ n ∈ Ioc l u, f n‖ ≤ 2 * M * Real.log u := leaf_absent_log_weight _ hlu hM
      _ ≤ 2 * M * Real.log N := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (2 * C * W) * ((N : ℝ) / Q) := by dsimp [M]; field_simp
      _ ≤ (2 * C * W) * (4 * (H : ℝ)) := mul_le_mul_of_nonneg_left hHr (by positivity)
      _ = (8 * C * W) * H := by ring
  calc ‖∑ n ∈ Ioc l u, f n‖ ≤ (8 * C * W) * ((u : ℝ) - l + H) :=
        leaf_absent_window_partition f hH0 (by positivity) hshort hlu hu
    _ ≤ (8 * C * W) * ((u : ℝ) - l + X / P) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (8 * C) * W * ((u : ℝ) - l + X / P) := by ring


end LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129

namespace LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129
open Real Finset
open Decomp559b (SelectedRealZero)
open LeanLab.PNTPort.Gallagher (win)
open LeanLab.ExceptionalSet.UpJ200.PrimeProduct731 (selectedShortCoefficient731)
open LeanLab.ExceptionalSet.UpJ200.AbsentSelected732 (leaf_absent_log_weight leaf_absent_window_partition)
open LeanLab.Linnik.ExplicitFormula
private theorem prime_product_mv_short_sums_of_zero_mass1129
    (hmass : (∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
    ∃ c C θ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ₀ ∧
      ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ P : ℝ, 2 ≤ P → P ≤ (N : ℝ) ^ θ → (N : ℝ) ^ θ ≤ 2 * P →
        ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
          (r : ℝ) ≤ P → χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
          1 - b / Real.log P ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
          let Q := (N : ℝ) ^ θ
          ∑ k ∈ range ⌊P⌋₊,
            ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
              (asmZ k ψ r β N Q + Q⁻¹ ^ 3) ≤
            C * ((1 - β) * Real.log P) * Real.exp (-c / θ))) : (∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
      ∃ B cW δ₀ : ℝ, 0 < B ∧ 0 < cW ∧ 0 < δ₀ ∧
        ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 16 ≤ X →
          let P := X ^ (6 * δ)
          let L : ℕ := ⌊X / (2 * P)⌋₊
          ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ P →
            SelectedRealZero b P r →
            ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
              χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 0 < β →
              1 - b / Real.log P ≤ β → β < 1 → χ.LFunction β = 0 →
              ∃ M : (q : ℕ) → DirichletCharacter ℂ q → ℝ,
                (∀ q ∈ Icc 1 ⌊P⌋₊, ∀ ψ : DirichletCharacter ℂ q, ψ.IsPrimitive →
                  0 ≤ M q ψ ∧ ∀ m ∈ range (⌊X⌋₊ + 1 + L),
                    ‖win (selectedShortCoefficient731 P X β χ q ψ) (⌊X⌋₊ + 1) L m‖ ≤
                      M q ψ * ((L : ℝ) + X / P)) ∧
                (∑ q ∈ Icc 1 ⌊P⌋₊, ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive},
                  M q ψ.1) ≤ B * (((1 - β) * Real.log P) * Real.exp (-(cW / (6 * δ))))) := by
  classical
  obtain ⟨C₁, θ₁, hC₁, hθ₁, hwindow⟩ := exceptional_prime_window1129
  obtain ⟨b₀, hb₀, hmass⟩ := hmass
  refine ⟨b₀, hb₀, fun b hb hbb₀ => ?_⟩
  obtain ⟨c, C₃, θ₃, hc, hC₃, hθ₃, hmass⟩ := hmass b hb hbb₀
  refine ⟨(C₁ + 1) * C₃, c, min (min θ₁ θ₃) 1 / 6, by positivity, hc,
    by have := lt_min (lt_min hθ₁ hθ₃) one_pos; positivity, ?_⟩
  intro δ hδ hδ₀
  have hθ : 0 < 6 * δ := by positivity
  have hθ' : 6 * δ < min (min θ₁ θ₃) 1 := by linarith
  have hθ1 : 6 * δ < 1 := hθ'.trans_le (min_le_right _ _)
  obtain ⟨X₁, hX₁⟩ := hwindow (6 * δ) hθ
    (hθ'.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨N₂, hN₂⟩ := hmass (6 * δ) hθ
    (hθ'.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨max (max X₁ (N₂ : ℝ)) (Real.exp (Real.log 2 / (6 * δ))), ?_⟩
  intro X hX hX16 P L r hr hrne hrP hsel hrz χ β hp hχ hne hβ0 hβcut hβ1 hzero
  have hX0 : 0 < X := by linarith
  let N := ⌈X⌉₊
  let Q := (N : ℝ) ^ (6 * δ)
  have hP : (2 : ℝ) ≤ P := by
    rw [show (2 : ℝ) = Real.exp (Real.log 2) from (Real.exp_log (by norm_num)).symm,
      show P = X ^ (6 * δ) by rfl,
      Real.rpow_def_of_pos hX0, Real.exp_le_exp]
    have hXexp : Real.exp (Real.log 2 / (6 * δ)) ≤ X := (le_max_right _ _).trans hX
    have hlog := (Real.le_log_iff_exp_le hX0).2 hXexp
    exact (div_le_iff₀ hθ).1 hlog
  have hP0 : 0 < P := by linarith
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hXN : X ≤ N := Nat.le_ceil X
  have hN2X : (N : ℝ) ≤ 2 * X := by linarith [Nat.ceil_lt_add_one hX0.le]
  have hPQ : P ≤ Q := Real.rpow_le_rpow hX0.le hXN hθ.le
  have hQ0 : 0 < Q := hP0.trans_le hPQ
  have hQP : Q ≤ 2 * P := by
    calc Q ≤ (2 * X) ^ (6 * δ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hN2X hθ.le
      _ = (2 : ℝ) ^ (6 * δ) * P := Real.mul_rpow (by norm_num) hX0.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * P :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1.le) hP0.le
      _ = 2 * P := by rw [Real.rpow_one]
  have hX₁' : X₁ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hN₂' : N₂ ≤ N := by
    exact_mod_cast ((le_max_right X₁ (N₂ : ℝ)).trans (le_max_left _ _)).trans (hX.trans hXN)
  have hw := hX₁ X hX₁' hP
  have hm := hN₂ N hN₂' P hP hPQ hQP r hrz χ β hrP hp hχ hne hβcut hβ1 hzero
  -- the selected character is the only one with a real zero in the strip
  have huniq : ∀ k : ℕ, k < ⌊P⌋₊ → ∀ ψ : DirichletCharacter ℂ (k + 1), ψ.IsPrimitive →
      ((k + 1 = r ∧ HEq ψ χ) ↔ (k + 1 = r ∧ ψ.LFunction (β : ℂ) = 0)) := by
    intro k hk ψ hψ
    rcases hsel with ⟨h1, _⟩ | ⟨hz', χ', β', hp', -, -, -, -, -, -, huq⟩
    · exact absurd h1 hrne
    · have hχeq := huq r hrz χ hr hrP hp β hβcut hβ1 hzero
      have hkP : ((k + 1 : ℕ) : ℝ) ≤ P :=
        (Nat.cast_le.mpr (Nat.succ_le_of_lt hk)).trans (Nat.floor_le hP0.le)
      constructor
      · rintro ⟨hkr, hh⟩
        refine ⟨hkr, ?_⟩
        subst hkr
        have : ψ = χ := eq_of_heq hh
        rw [this]
        exact hzero
      · rintro ⟨hkr, hz⟩
        refine ⟨hkr, ?_⟩
        have h2 := huq (k + 1) inferInstance ψ (by omega) hkP hψ β hβcut hβ1 hz
        exact h2.2.1.trans hχeq.2.1.symm
  let M : (q : ℕ) → DirichletCharacter ℂ q → ℝ
    | 0 => fun _ => 0
    | k + 1 => fun ψ => C₁ * (asmZ k ψ r β N Q + Q⁻¹ ^ 3)
  refine ⟨M, ?_, ?_⟩
  · intro q hq ψ hψ
    obtain ⟨hq1, hqP⟩ := mem_Icc.mp hq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    have hkP : k < ⌊P⌋₊ := Nat.lt_of_succ_le hqP
    have hW : 0 ≤ asmZ k ψ r β N Q + Q⁻¹ ^ 3 := by
      have hY : (0 : ℝ) < (N : ℝ) / Q ^ 8 := by
        have : (0 : ℝ) < N := hX0.trans_le hXN
        positivity
      have := asmZ_nonneg k ψ r β (fun _ => ⟨hβ0, hβ1⟩) hY
      exact add_nonneg this (by positivity)
    refine ⟨mul_nonneg hC₁ hW, ?_⟩
    intro m _
    let f : ℕ → ℂ := fun n => corrCoef ψ r β n * (Real.log n : ℂ)
    let l := max ⌊P⌋₊ (m - L)
    let u := min ⌊X⌋₊ m
    have hfloor1 : 1 ≤ ⌊P⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hψ1 : ψ = 1 ↔ k + 1 = 1 := by
      have hcond : ψ.conductor = k + 1 := hψ
      rw [DirichletCharacter.eq_one_iff_conductor_eq_one, hcond]
    have hwin : win (selectedShortCoefficient731 P X β χ (k + 1) ψ) (⌊X⌋₊ + 1) L m =
        ∑ n ∈ Ioc l u, f n := by
      unfold win
      have hsub : Ioc l u ⊆ (range (⌊X⌋₊ + 1)).filter (fun n => n ≤ m ∧ m < n + L) := by
        intro n hn
        simp only [mem_Ioc, l, u, max_lt_iff, le_min_iff] at hn
        simp only [mem_filter, mem_range]
        omega
      rw [← sum_subset hsub]
      · apply sum_congr rfl
        intro n hn
        have hn' := hn
        simp only [mem_Ioc, l, u, max_lt_iff, le_min_iff] at hn'
        have hnS : n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊ := mem_Ioc.mpr ⟨hn'.1.1, hn'.2.1⟩
        have hn1 : 1 < n := by omega
        have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
        have hmul : (1 / (Real.log n : ℂ)) * (Real.log n : ℂ) = 1 :=
          one_div_mul_cancel (Complex.ofReal_ne_zero.mpr hln.ne')
        have h3 : ((((n : ℝ) ^ (β - 1) / Real.log n : ℝ)) : ℂ) * (Real.log n : ℂ) =
            ((((n : ℝ) ^ (β - 1) : ℝ)) : ℂ) := by
          rw [← Complex.ofReal_mul]
          congr 1
          field_simp
        simp only [selectedShortCoefficient731, hnS, ↓reduceIte, f, corrCoef, hψ1, huniq k hkP ψ hψ,
          hn1, add_mul, sub_mul, ite_mul, zero_mul, hmul, h3]
        split_ifs <;> ring
      · intro n hn hnot
        simp only [mem_filter, mem_range] at hn
        have hnS : n ∉ Ioc ⌊P⌋₊ ⌊X⌋₊ := by
          intro h
          apply hnot
          simp only [mem_Ioc, l, u, max_lt_iff, le_min_iff] at h ⊢
          omega
        simp only [selectedShortCoefficient731, hnS, ↓reduceIte]
    rw [hwin]
    have hLX : (0 : ℝ) ≤ (L : ℝ) + X / P := by positivity
    by_cases hlu : l ≤ u
    · have hu : u ≤ N := (min_le_left _ _).trans (Nat.floor_le_ceil X)
      have hb := hw k hkP ψ hψ r β hβ0 hβ1 l u hlu hu
      have hlen : (u : ℝ) - l ≤ L := by
        have h1 : u ≤ l + L := by
          have : u ≤ m := min_le_right _ _
          have : m - L ≤ l := le_max_right _ _
          omega
        have : (u : ℝ) ≤ (l : ℝ) + L := by exact_mod_cast h1
        linarith
      calc ‖∑ n ∈ Ioc l u, f n‖
          ≤ C₁ * (asmZ k ψ r β N Q + Q⁻¹ ^ 3) * ((u : ℝ) - l + X / P) := hb
        _ ≤ C₁ * (asmZ k ψ r β N Q + Q⁻¹ ^ 3) * ((L : ℝ) + X / P) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC₁ hW)
    · rw [Finset.Ioc_eq_empty_of_le (le_of_not_ge hlu), sum_empty, norm_zero]
      exact mul_nonneg (mul_nonneg hC₁ hW) hLX
  · let g : ℕ → ℝ := fun q => ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, M q ψ.1
    have hreindex : (∑ q ∈ Icc 1 ⌊P⌋₊, g q) = ∑ k ∈ range ⌊P⌋₊, g (k + 1) := by
      have hf : Icc 1 ⌊P⌋₊ = Ico (0 + 1) (⌊P⌋₊ + 1) := by
        ext n
        simp only [mem_Icc, mem_Ico, zero_add]
        omega
      rw [hf, ← sum_Ico_add', Nat.Ico_zero_eq_range]
    change (∑ q ∈ Icc 1 ⌊P⌋₊, g q) ≤ _
    rw [hreindex]
    have heq : ∑ k ∈ range ⌊P⌋₊, g (k + 1) = C₁ * ∑ k ∈ range ⌊P⌋₊,
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
          (asmZ k ψ r β N Q + Q⁻¹ ^ 3) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [g, finsum_eq_sum_of_fintype, M, mul_sum]
      exact (Finset.sum_subtype _ (by simp)
        (fun ψ : DirichletCharacter ℂ (k + 1) => C₁ * (asmZ k ψ r β N Q + Q⁻¹ ^ 3))).symm
    rw [heq]
    have hfac : 0 ≤ ((1 - β) * Real.log P) * Real.exp (-(c / (6 * δ))) :=
      mul_nonneg (mul_nonneg (by linarith) hlogP.le) (Real.exp_pos _).le
    have hm' : (∑ k ∈ range ⌊P⌋₊,
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
          (asmZ k ψ r β N Q + Q⁻¹ ^ 3)) ≤
        C₃ * (((1 - β) * Real.log P) * Real.exp (-(c / (6 * δ)))) := by
      rw [← neg_div, ← mul_assoc]
      exact hm
    calc _ ≤ C₁ * (C₃ * (((1 - β) * Real.log P) * Real.exp (-(c / (6 * δ))))) :=
          mul_le_mul_of_nonneg_left hm' hC₁
      _ ≤ (C₁ + 1) * C₃ * (((1 - β) * Real.log P) * Real.exp (-(c / (6 * δ)))) := by
        have h0 := mul_nonneg hC₃.le hfac
        nlinarith


end LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129

namespace LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129
open Real Finset
open Decomp559b (SelectedRealZero)
open LeanLab.PNTPort.Gallagher (win)
open LeanLab.ExceptionalSet.UpJ200.PrimeProduct731 (selectedShortCoefficient731)
open LeanLab.ExceptionalSet.UpJ200.AbsentSelected732 (leaf_absent_log_weight leaf_absent_window_partition)
open LeanLab.Linnik.ExplicitFormula
private theorem leaf_zero_sum_width_gallagher30_1129 : ∃ c C θ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ η : ℝ, 0 < η →
      ∀ S : (k : ℕ) → DirichletCharacter ℂ (k + 1) → Finset ℂ,
        (∀ k χ ρ, ρ ∈ S k χ → χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ ((N : ℝ) ^ θ) ^ 10 ∧ ρ.re ≤ 1 - η) →
        ∑ k ∈ range ⌊(N : ℝ) ^ θ⌋₊,
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive),
            ∑ ρ ∈ S k χ, (mult χ ρ : ℝ) * ((N : ℝ) / ((N : ℝ) ^ θ) ^ 8) ^ (ρ.re - 1)
          ≤ C * Real.exp (-c * η * Real.log N) := by
  classical
  obtain ⟨K, D, hK, hD, hdens⟩ := ShortSumsSplit825.leaf_family_density825
  refine ⟨1 / 4, 3 * D, min (1 / 16) (1 / (40 * K)), by norm_num, by positivity,
    lt_min (by norm_num) (by positivity), ?_⟩
  intro θ hθ hθ₀
  obtain ⟨hθ₁, hθ₂⟩ := le_min_iff.mp hθ₀
  have hKθ : 40 * K * θ ≤ 1 := by
    simpa only [mul_comm θ] using (le_div_iff₀ (by positivity : 0 < 40 * K)).mp hθ₂
  refine ⟨max 2 ⌈(Real.exp 8) ^ (1 / θ)⌉₊, ?_⟩
  intro N hN η hη S hS
  obtain ⟨hN₂, hNθ⟩ := max_le_iff.mp hN
  have hn : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hn0 : (0 : ℝ) < N := by linarith
  let P := (N : ℝ) ^ θ
  let T := P ^ 10
  let x := (N : ℝ) / P ^ 8
  have hP : Real.exp 8 ≤ P := by
    have hbase := (Nat.le_ceil ((Real.exp 8) ^ (1 / θ))).trans (Nat.cast_le.mpr hNθ)
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (Real.exp_pos _).le _) hbase hθ.le
    rwa [← Real.rpow_mul (Real.exp_pos _).le, one_div_mul_cancel hθ.ne', Real.rpow_one] at h
  have hP1 : 1 ≤ P := by linarith [Real.add_one_le_exp (8 : ℝ)]
  have hPT : P ≤ T := le_self_pow₀ hP1 (by norm_num)
  have hT : Real.exp 8 ≤ T := hP.trans hPT
  have hT0 : 0 < T := (Real.exp_pos _).trans_le hT
  obtain ⟨hx, hYx, hsave⟩ := ShortSumsSplit825.leaf_density_scale825 hn hθ₁ hKθ
  by_cases hη₁ : η ≤ 1
  · let J := (range ⌊T⌋₊).sigma fun k => ((univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive)).sigma (fun χ => S k χ)
    let β (z : Σ k : ℕ, Σ _ : DirichletCharacter ℂ (k + 1), ℂ) := z.2.2.re
    let m (z : Σ k : ℕ, Σ _ : DirichletCharacter ℂ (k + 1), ℂ) := mult z.2.1 z.2.2
    have hplain := hdens T hT S (fun k χ ρ hρ => by
      obtain ⟨hz, h₀, h₁, ht, _⟩ := hS k χ ρ hρ
      exact ⟨hz, h₀, h₁, ht⟩)
    have hb (z) (hz : z ∈ J) : 0 ≤ β z ∧ β z ≤ 1 - η := by
      have h := hS _ _ _ (mem_sigma.mp (mem_sigma.mp hz).2).2
      exact ⟨h.2.1.le, h.2.2.2.2⟩
    have hcnt (σ : ℝ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
        (∑ z ∈ J.filter (fun z => σ ≤ β z), (m z : ℝ)) ≤ D * (T ^ K) ^ (1 - σ) := by
      simpa only [J, β, m, filter_sigma, sum_sigma, ← Real.rpow_mul hT0.le] using hplain σ hσ
    have h := ShortSumsSplit825.leaf_weighted_layer825 J β m hx (Real.rpow_pos_of_pos hT0 _) hYx
      hD.le hη.le hη₁ hb hcnt
    have hfull : (∑ k ∈ range ⌊T⌋₊, ∑ χ ∈ ((univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun χ => χ.IsPrimitive)), ∑ ρ ∈ S k χ,
        (mult χ ρ : ℝ) * x ^ (ρ.re - 1)) ≤ 3 * D * x ^ (-η / 2) := by
      simpa only [J, β, m, sum_sigma] using h
    apply le_trans _ (hfull.trans (mul_le_mul_of_nonneg_left (hsave η hη.le) (by positivity)))
    apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.floor_le_floor hPT))
    intro k _ _
    exact sum_nonneg fun χ _ => sum_nonneg fun ρ _ =>
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith : 0 ≤ x) _)
  · have he (k χ) : S k χ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ρ hρ
      obtain ⟨_, h₀, _, _, hgap⟩ := hS k χ ρ hρ
      linarith
    simp only [he, sum_empty, sum_const_zero]
    positivity


end LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129

namespace LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129
open Real Finset
open Decomp559b (SelectedRealZero)
open LeanLab.PNTPort.Gallagher (win)
open LeanLab.ExceptionalSet.UpJ200.PrimeProduct731 (selectedShortCoefficient731)
open LeanLab.ExceptionalSet.UpJ200.AbsentSelected732 (leaf_absent_log_weight leaf_absent_window_partition)
open LeanLab.Linnik.ExplicitFormula
private theorem leaf_siegel_gallagher28_1129 (ε : ℝ) (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 1 ≤ T →
      ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
        (r : ℝ) ≤ T → χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → β < 1 →
        χ.LFunction (β : ℂ) = 0 → c * T ^ (-ε) ≤ 1 - β := by
  obtain ⟨c, hc, h⟩ := LeanLab.Linnik.Decomp1532b.siegel ε hε
  refine ⟨c, hc, ?_⟩
  intro T _ r hr χ β hrT hp hχ _ _ hz
  let : NeZero r := hr
  exact ShortSumsSplit825.leaf_siegel_transfer825 hε hc.le h χ β hrT hp hχ hz


end LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
private theorem leaf_knapowski_display64_1129 :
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
  exact LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129.knapowski_display64_of_lemma_i_and_sections1129 LeanLab.ExceptionalSet.UpJ200.KnapowskiLemmaI1129.knapowski_lemma_i1129 LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129.knapowski_sections3to6_824

end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open scoped Classical
private theorem leaf_knapowski_display72_to_21_1129 :
    let posPrimePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 1),
    1 / (n : ℝ));
    ∀ c₈ a b c₃₆ : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c₃₆ →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c₃₆ * lam)) < posPrimePowSum1129 χ₁ a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X := by
  intro posPrimePowSum1129
  exact LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814.display72_to_21_of_window_task814 LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiSections78_1129_814.leaf_display73_window_direct_task814

end LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula LeanLab.PNTPort.DirichletZF
private theorem leaf_knapowski_sections7to8_1129 :
    let primePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (δ a b X : ℝ) : ℝ := (∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow,
    (1 + (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ)) / (n : ℝ));
    ∀ c₈ a b c : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c * lam)) < primePowSum1129 χ₁ (1 - β₁) a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X := by
  intro primePowSum1129
  exact LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129.knapowski_sections7to8_of_one1129 LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129.leaf_knapowski_display72_to_21_1129

end LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.DeuringHeilbronnSplit1129
open Real Finset DirichletCharacter
open LeanLab.Linnik.ExplicitFormula
private theorem leaf_knapowski_single_modulus1129 : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ T : ℝ, 2 ≤ T → ∀ (m : ℕ) (_ : NeZero m) (χ ψ : DirichletCharacter ℂ m) (β : ℝ),
      (m : ℝ) ≤ T → χ ≠ 1 → 1 - c₁ / Real.log T < β → β < 1 →
      χ.LFunction (β : ℂ) = 0 →
        ∀ ρ : ℂ, ρ ≠ 1 → ψ.LFunction ρ = 0 → |ρ.im| ≤ T →
          ¬ (ψ = χ ∧ ρ = (β : ℂ)) →
          ρ.re ≤ 1 - c₂ / Real.log T *
            Real.log (Real.exp 1 * c₁ / ((1 - β) * Real.log T)) := by
  exact LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129.knapowski_single_modulus_of_two1129 LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129.leaf_knapowski_display64_1129 LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129.leaf_knapowski_sections7to8_1129

end LeanLab.ExceptionalSet.UpJ200.DeuringHeilbronnSplit1129

namespace LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129
open Real Finset
open Decomp559b (SelectedRealZero)
open LeanLab.PNTPort.Gallagher (win)
open LeanLab.ExceptionalSet.UpJ200.PrimeProduct731 (selectedShortCoefficient731)
open LeanLab.ExceptionalSet.UpJ200.AbsentSelected732 (leaf_absent_log_weight leaf_absent_window_partition)
open LeanLab.Linnik.ExplicitFormula
private theorem leaf_deuring_heilbronn_gallagher27_1129 : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ T : ℝ, 2 ≤ T → ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      (r : ℝ) ≤ T → χ.IsPrimitive → χ ≠ 1 → 1 - c₁ / Real.log T < β → β < 1 →
      χ.LFunction (β : ℂ) = 0 →
        mult χ (β : ℂ) = 1 ∧
        ∀ (q : ℕ) (_ : NeZero q) (ψ : DirichletCharacter ℂ q), (q : ℝ) ≤ T →
          ψ.IsPrimitive → ∀ ρ : ℂ, ψ.LFunction ρ = 0 → |ρ.im| ≤ T →
            ¬ (q = r ∧ HEq ψ χ ∧ ρ = (β : ℂ)) →
            ρ.re ≤ 1 - c₂ / Real.log T *
              Real.log (Real.exp 1 * c₁ / ((1 - β) * Real.log T)) := by
  exact LeanLab.ExceptionalSet.UpJ200.DeuringHeilbronnSplit1129.deuring_heilbronn_of_knapowski1129 LeanLab.ExceptionalSet.UpJ200.DeuringHeilbronnSplit1129.leaf_knapowski_single_modulus1129

end LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129

namespace LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129
open Real Finset
open Decomp559b (SelectedRealZero)
open LeanLab.PNTPort.Gallagher (win)
open LeanLab.ExceptionalSet.UpJ200.PrimeProduct731 (selectedShortCoefficient731)
open LeanLab.ExceptionalSet.UpJ200.AbsentSelected732 (leaf_absent_log_weight leaf_absent_window_partition)
open LeanLab.Linnik.ExplicitFormula
private theorem exceptional_zero_mass1129 : ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
    ∃ c C θ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ₀ ∧
      ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ P : ℝ, 2 ≤ P → P ≤ (N : ℝ) ^ θ → (N : ℝ) ^ θ ≤ 2 * P →
        ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
          (r : ℝ) ≤ P → χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
          1 - b / Real.log P ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
          let Q := (N : ℝ) ^ θ
          ∑ k ∈ range ⌊P⌋₊,
            ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
              (asmZ k ψ r β N Q + Q⁻¹ ^ 3) ≤
            C * ((1 - β) * Real.log P) * Real.exp (-c / θ) := by
  exact (
exceptional_zero_mass_of1129 leaf_deuring_heilbronn_gallagher27_1129
    leaf_zero_sum_width_gallagher30_1129 leaf_siegel_gallagher28_1129


  )

end LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129

namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

open Real Finset
open Decomp559b (SelectedRealZero)
open LeanLab.PNTPort.Gallagher (win)
open Lemma3MVSplit (mvWtilde)

/-- LEAF. Class MEDIUM. Montgomery and Vaughan 1975, pages 357 and 358,
Lemma 4.3 display 4.2 in the exceptional case. Use its restriction on
page 366 to the polynomial support and just one short interval length.
Sum the bounds over primitive characters. The exceptional factor is
one minus beta times log P. The cap on the real zero region is the
constant of Lemma 4.1. -/
theorem leaf_prime_product_mv_short_sums731 :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
      ∃ B cW δ₀ : ℝ, 0 < B ∧ 0 < cW ∧ 0 < δ₀ ∧
        ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 16 ≤ X →
          let P := X ^ (6 * δ)
          let L : ℕ := ⌊X / (2 * P)⌋₊
          ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ P →
            SelectedRealZero b P r →
            ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
              χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 0 < β →
              1 - b / Real.log P ≤ β → β < 1 → χ.LFunction β = 0 →
              ∃ M : (q : ℕ) → DirichletCharacter ℂ q → ℝ,
                (∀ q ∈ Icc 1 ⌊P⌋₊, ∀ ψ : DirichletCharacter ℂ q, ψ.IsPrimitive →
                  0 ≤ M q ψ ∧ ∀ m ∈ range (⌊X⌋₊ + 1 + L),
                    ‖win (selectedShortCoefficient731 P X β χ q ψ) (⌊X⌋₊ + 1) L m‖ ≤
                      M q ψ * ((L : ℝ) + X / P)) ∧
                (∑ q ∈ Icc 1 ⌊P⌋₊, ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive},
                  M q ψ.1) ≤ B * (((1 - β) * Real.log P) * Real.exp (-(cW / (6 * δ)))) := by
  exact LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129.prime_product_mv_short_sums_of_zero_mass1129
    LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129.exceptional_zero_mass1129

/-- P0015 page 366 display 7.1 tilde. Apply the discrete short-sum
estimate to each character and sum the resulting bounds.
CONDITIONAL ON the exceptional form of P0015 Lemma 4.3. -/
theorem prime_product_mv_density_of_short731
    (hShort : type_of% @leaf_prime_product_mv_short_sums731) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
      ∃ B cW δ₀ : ℝ, 0 < B ∧ 0 < cW ∧ 0 < δ₀ ∧
        ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 1 < X →
          ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ (6 * δ) →
            SelectedRealZero b (X ^ (6 * δ)) r →
            ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
              χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 0 < β →
              1 - b / Real.log (X ^ (6 * δ)) ≤ β → β < 1 → χ.LFunction β = 0 →
              |mvWtilde β (X ^ (6 * δ)) X χ| ≤
                B * Real.sqrt X * (((1 - β) * Real.log (X ^ (6 * δ))) *
                  Real.exp (-(cW / (6 * δ)))) := by
  obtain ⟨b₀, hb₀, h⟩ := hShort
  refine ⟨b₀, hb₀, fun b hb hb₀' => ?_⟩
  obtain ⟨B, cW, δ₀, hB, hcW, hδ₀, h⟩ := h b hb hb₀'
  refine ⟨10 * Real.pi * B, cW, min δ₀ (1 / 100), by positivity, hcW,
    lt_min hδ₀ (by norm_num), fun δ hδ hδ' => ?_⟩
  obtain ⟨hδ₁, hδ₂⟩ := lt_min_iff.mp hδ'
  obtain ⟨X₀, h⟩ := h δ hδ hδ₁
  refine ⟨max X₀ 16, ?_⟩
  intro X hX _ r hr hrne hrP hsel hrz χ β hp hχ hne hβ0 hβcut hβ1 hzero
  letI : NeZero r := hrz
  obtain ⟨hXX₀, hX16⟩ := max_le_iff.mp hX
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 ≤ X := by linarith
  set P := X ^ (6 * δ)
  have hP : 1 ≤ P := Real.one_le_rpow hX1 (by positivity)
  have hPX : P ^ 2 ≤ X := by
    change (X ^ (6 * δ)) ^ (2 : ℕ) ≤ X
    rw [← Real.rpow_mul_natCast hX0]
    calc
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num; linarith)
      _ = _ := Real.rpow_one X
  obtain ⟨M, hM, hsum⟩ := h X hXX₀ hX16 r hr hrne hrP hsel hrz χ β hp hχ hne hβ0 hβcut hβ1 hzero
  let A := fun (q : ℕ) (ψ : DirichletCharacter ℂ q) =>
    Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)),
      ‖∑ n ∈ range (⌊X⌋₊ + 1), selectedShortCoefficient731 P X β χ q ψ n *
        LeanLab.ExceptionalSet.U1539.eC (η * n)‖ ^ 2)
  have hW := selected_remainder_sum731 χ hp (X := X) (β := β) (zero_le_one.trans hP) hr hrP
  change (∑ q ∈ Icc 1 ⌊P⌋₊, ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, A q ψ.1) =
    mvWtilde β P X χ at hW
  have hW₀ : 0 ≤ mvWtilde β P X χ := by
    rw [← hW]
    exact sum_nonneg fun q _ => finsum_nonneg fun ψ => Real.sqrt_nonneg _
  rw [abs_of_nonneg hW₀, ← hW]
  let K := 10 * Real.pi * Real.sqrt X
  have hrows (q : ℕ) (hq : q ∈ Icc 1 ⌊P⌋₊) :
      (∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, A q ψ.1) ≤
        K * ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, M q ψ.1 := by
    have hq1 := (mem_Icc.mp hq).1
    letI : NeZero q := ⟨by omega⟩
    rw [mul_finsum]
    refine finsum_le_finsum (Set.toFinite _) (Set.toFinite _) fun ψ => ?_
    obtain ⟨hM₀, hMwin⟩ := hM q hq ψ.1 ψ.2
    exact gallagher_short_window731 hX16 hP hPX q hq1 _ _ hM₀ hMwin
  calc
    _ ≤ ∑ q ∈ Icc 1 ⌊P⌋₊, K * ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, M q ψ.1 :=
      sum_le_sum hrows
    _ = K * ∑ q ∈ Icc 1 ⌊P⌋₊, ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, M q ψ.1 :=
      (mul_sum _ _ _).symm
    _ ≤ K * (B * (((1 - β) * Real.log P) * Real.exp (-(cW / (6 * δ))))) :=
      mul_le_mul_of_nonneg_left hsum (by dsimp [K]; positivity)
    _ = _ := by dsimp [K]; ring

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct731
