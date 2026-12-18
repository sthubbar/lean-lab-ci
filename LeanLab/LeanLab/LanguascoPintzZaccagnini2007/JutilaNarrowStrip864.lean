import LeanLab.LanguascoPintzZaccagnini2007.JutilaSrc481
import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_linnik8_1129
import LeanLab.PNTPort.DirichletZF.SiegelLift

namespace LeanLab.LPZ2007

open LeanLab.PNTPort.DirichletZF

noncomputable section

/-- Jutila 1977 page 54 after display 3.7. The product of two lifted primitive characters
with the second inverted is principal precisely when both primitive characters agree. -/
theorem jutila_primitive_mixed_principal864 {r q M : ℕ} [NeZero M]
    (dr : r ∣ M) (dq : q ∣ M) (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) :
    DirichletCharacter.changeLevel dr χ * (DirichletCharacter.changeLevel dq ψ)⁻¹ = 1 ↔
      (⟨r, χ⟩ : Σ n : ℕ, DirichletCharacter ℂ n) = ⟨q, ψ⟩ := by
  rw [mul_inv_eq_one]
  constructor
  · intro h
    have hcond := congrArg DirichletCharacter.conductor h
    rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel,
      (DirichletCharacter.isPrimitive_def χ).mp hχ,
      (DirichletCharacter.isPrimitive_def ψ).mp hψ] at hcond
    subst q
    exact congrArg (Sigma.mk r) (DirichletCharacter.changeLevel_injective dr h)
  · intro h
    obtain ⟨hrq, hχψ⟩ := Sigma.mk.inj_iff.mp h
    subst q
    rw [eq_of_heq hχψ]

/-- A narrower strip in Jutila 1977 page 46 display 1.8. Lift a pair of zeros to the product
of their conductors. The joint classical zero-free region leaves room for at most one pair.
AI wrote the Lean code. Goldbach is open. -/
theorem jutila_nonprincipal_narrow_unique864 :
    ∃ A : ℝ, 0 < A ∧ ∀ α T Q : ℝ, α ≤ 1 → 1 ≤ T →
      (1 - α) * Real.log (Q ^ 2 * T) ≤ A →
      {z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ | z ∈ jutilaRect481 α T Q ∧ z.1 ≠ 1}.Subsingleton := by
  obtain ⟨c, c', hc, _, hregion⟩ := zero_free_region_all
  let κ := 1 + Real.log (8 * Z) / Real.log 4
  have hlog4 := Real.log_pos (show (1 : ℝ) < 4 by norm_num)
  have hZ : 0 ≤ Z := zero_le_one.trans one_le_Z
  have h8Z : 1 ≤ (8 : ℝ) * Z := by linarith [one_le_Z]
  have hlog8Z : 0 ≤ Real.log (8 * Z) := Real.log_nonneg h8Z
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨c / (2 * κ), by positivity, ?_⟩
  rintro α T Q hα hT hA ⟨r, χ, ρ⟩ ⟨hz, hr1⟩ ⟨q, ψ, ω⟩ ⟨hw, hq1⟩
  rcases hz with ⟨hr, hrQ, hχprim, hρχ, hαρ, _, hρT⟩
  rcases hw with ⟨hq, hqQ, hψprim, hωψ, hαω, _, hωT⟩
  change 1 ≤ r at hr
  change 1 ≤ q at hq
  change r ≠ 1 at hr1
  have hr0 : r ≠ 0 := by omega
  have hq0 : q ≠ 0 := by omega
  have : NeZero r := ⟨hr0⟩
  have : NeZero q := ⟨hq0⟩
  have hχ : χ ≠ 1 := by
    intro h
    rw [DirichletCharacter.isPrimitive_def, h, DirichletCharacter.conductor_one] at hχprim
    exact hr1 hχprim.symm
  have hψ : ψ ≠ 1 := by
    intro h
    rw [DirichletCharacter.isPrimitive_def, h, DirichletCharacter.conductor_one] at hψprim
    exact hq1 hψprim.symm
  let M := r * q
  have : NeZero M := ⟨Nat.mul_ne_zero hr0 hq0⟩
  let dr : r ∣ M := Nat.dvd_mul_right r q
  let dq : q ∣ M := Nat.dvd_mul_left q r
  have hρlift : DirichletCharacter.LFunction (DirichletCharacter.changeLevel dr χ) ρ = 0 := by
    rw [L_lift dr hχ, show DirichletCharacter.LFunction χ ρ = 0 by simpa [Lfun481, hr0] using hρχ,
      zero_mul]
  have hωlift : DirichletCharacter.LFunction (DirichletCharacter.changeLevel dq ψ) ω = 0 := by
    rw [L_lift dq hψ, show DirichletCharacter.LFunction ψ ω = 0 by simpa [Lfun481, hq0] using hωψ,
      zero_mul]
  have hQ : (2 : ℝ) ≤ Q := by
    exact (by exact_mod_cast (show 2 ≤ r by omega) : (2 : ℝ) ≤ r).trans hrQ
  let D := Q ^ 2 * T
  have hQsq : 4 ≤ Q ^ 2 := by nlinarith [sq_nonneg (Q - 2)]
  have hD4 : 4 ≤ D := by
    exact hQsq.trans (by simpa [D] using mul_le_mul_of_nonneg_left hT (sq_nonneg Q))
  have hD : 0 < D := by linarith
  have hM : (M : ℝ) ≤ Q ^ 2 := by
    simpa only [M, Nat.cast_mul, pow_two] using
      mul_le_mul hrQ hqQ (Nat.cast_nonneg q) (by linarith : (0 : ℝ) ≤ Q)
  have hlogD : Real.log 4 ≤ Real.log D := Real.log_le_log (by norm_num) hD4
  have hBt (t : ℝ) (ht : |t| ≤ T) : Real.log (Bt M t) ≤ κ * Real.log D := by
    have hprod : Bt M t ≤ (8 * Z) * D := by
      have hheight : |t| + 3 ≤ 4 * T := by linarith
      calc
        Bt M t ≤ 2 * Q ^ 2 * (4 * T) * Z := by
          unfold Bt
          gcongr
        _ = (8 * Z) * D := by dsimp [D]; ring
    have hBtpos : 0 < Bt M t := by
      unfold Bt
      have hZ := one_le_Z
      have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
      positivity
    have hlogprod := Real.log_le_log hBtpos hprod
    rw [Real.log_mul (ne_of_gt (zero_lt_one.trans_le h8Z)) hD.ne'] at hlogprod
    have hconstant : Real.log (8 * Z) ≤ Real.log (8 * Z) / Real.log 4 * Real.log D := by
      calc
        Real.log (8 * Z) = Real.log (8 * Z) / Real.log 4 * Real.log 4 :=
          (div_mul_cancel₀ _ hlog4.ne').symm
        _ ≤ Real.log (8 * Z) / Real.log 4 * Real.log D :=
          mul_le_mul_of_nonneg_left hlogD (by positivity)
    calc
      Real.log (Bt M t) ≤ Real.log (8 * Z) + Real.log D := hlogprod
      _ ≤ Real.log (8 * Z) / Real.log 4 * Real.log D + Real.log D := add_le_add hconstant le_rfl
      _ = κ * Real.log D := by dsimp [κ]; ring
  have hright (s : ℂ) (hsα : α ≤ s.re) (hsT : |s.im| ≤ T) :
      1 - c / Real.log (Bt M s.im) < s.re := by
    have hlog := one_le_log_Bt (N := M) s.im
    have hlogpos : 0 < Real.log (Bt M s.im) := by linarith
    have hsmall : (1 - s.re) * Real.log (Bt M s.im) < c := by
      calc
        (1 - s.re) * Real.log (Bt M s.im) ≤ (1 - α) * Real.log (Bt M s.im) :=
          mul_le_mul_of_nonneg_right (by linarith) hlogpos.le
        _ ≤ (1 - α) * (κ * Real.log D) :=
          mul_le_mul_of_nonneg_left (hBt s.im hsT) (sub_nonneg.mpr hα)
        _ = κ * ((1 - α) * Real.log D) := by ring
        _ ≤ κ * (c / (2 * κ)) := mul_le_mul_of_nonneg_left hA hκ.le
        _ = c / 2 := by field_simp
        _ < c := by linarith
    have := (lt_div_iff₀ hlogpos).mpr hsmall
    linarith
  obtain ⟨hχreg, hunique⟩ := hregion M (DirichletCharacter.changeLevel dr χ) (lift_ne_one dr hχ)
  obtain ⟨hψreg, _⟩ := hregion M (DirichletCharacter.changeLevel dq ψ) (lift_ne_one dq hψ)
  have hρexc := (hχreg ρ hρlift).resolve_left (not_le.mpr (hright ρ hαρ hρT))
  have hωexc := (hψreg ω hωlift).resolve_left (not_le.mpr (hright ω hαω hωT))
  obtain ⟨hχψ, hρω⟩ := hunique _ (lift_ne_one dq hψ) ρ ω hρlift hωlift
    hρexc.1 hρexc.2 hωexc.1 hωexc.2
  have hchars := (jutila_primitive_mixed_principal864 dr dq χ ψ hχprim hψprim).mp
    (mul_inv_eq_one.mpr hχψ)
  obtain ⟨hrq, hchars'⟩ := Sigma.mk.inj_iff.mp hchars
  subst q
  rw [eq_of_heq hchars', hρω]


/-- The weighted count in the narrower strip of display 1.8 is bounded by an absolute
constant. Linnik's Lemma 8 on page 51 controls the multiplicity of its possible single zero. -/
theorem jutila_nonprincipal_narrow_multiplicity864 :
    ∃ A C : ℝ, 0 < A ∧ 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 ≤ α → α ≤ 1 → 1 ≤ T →
      (1 - α) * Real.log (Q ^ 2 * T) ≤ A →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q ∧ z.1 ≠ 1) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤ C := by
  classical
  obtain ⟨A, hA, hunique⟩ := jutila_nonprincipal_narrow_unique864
  obtain ⟨C, hC, hlinnik⟩ := leaf_jutila_linnik_lemma8_1129_proved
  refine ⟨A, C * (A + 1), hA, by positivity, ?_⟩
  intro α T Q hα hα1 hT hwidth F hF
  rcases F.eq_empty_or_nonempty with hEmpty | ⟨z, hzF⟩
  · rw [hEmpty, Finset.sum_empty]
    positivity
  obtain ⟨⟨hr, hqQ, hprim, hzero, hαz, hz1, hzT⟩, hnon⟩ := hF z hzF
  have hr2 : 2 ≤ z.1 := by omega
  have hr0 : z.1 ≠ 0 := by omega
  have : NeZero z.1 := ⟨hr0⟩
  have hnontrivial : z.2.1 ≠ 1 := by
    intro h
    rw [DirichletCharacter.isPrimitive_def, h, DirichletCharacter.conductor_one] at hprim
    exact hnon hprim.symm
  have hαlt : α < 1 := by
    refine lt_of_le_of_ne hα1 ?_
    intro hEq
    rw [hEq] at hαz
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inl hnontrivial) hαz
      (by simpa [Lfun481, hr0] using hzero)
  have hQ : (2 : ℝ) ≤ Q := (by exact_mod_cast hr2 : (2 : ℝ) ≤ z.1).trans hqQ
  have hconductor : (z.1 : ℝ) * (|z.2.2.im| + 1) ≤ Q ^ 2 * T := by
    calc
      _ ≤ Q * (2 * T) := mul_le_mul hqQ (by linarith) (by positivity) (by linarith)
      _ = (2 * Q) * T := by ring
      _ ≤ Q ^ 2 * T := mul_le_mul_of_nonneg_right
        (by nlinarith [sq_nonneg (Q - 2)]) (zero_le_one.trans hT)
  have hrpos : (0 : ℝ) < z.1 := by exact_mod_cast (Nat.pos_of_ne_zero hr0)
  have hlog := Real.log_le_log (mul_pos hrpos (by positivity)) hconductor
  have hlocal := hlinnik ⟨z.1, z.2.1⟩ α z.2.2.im (by linarith) hαlt F (by
    intro w hw
    have heq := hunique α T Q hα1 hT hwidth (hF w hw) (hF z hzF)
    subst w
    refine ⟨rfl, hr2, hprim, hzero, hαz, hz1, ?_⟩
    rw [sub_self, abs_zero]
    exact div_nonneg (sub_nonneg.mpr hα1) (by norm_num))
  refine hlocal.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC)
  exact (mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hα1)).trans hwidth

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_primitive_mixed_principal864
#print axioms LeanLab.LPZ2007.jutila_nonprincipal_narrow_unique864
#print axioms LeanLab.LPZ2007.jutila_nonprincipal_narrow_multiplicity864
