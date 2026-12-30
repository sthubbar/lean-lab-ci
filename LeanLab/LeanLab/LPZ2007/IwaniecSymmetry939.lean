import LeanLab.LPZ2007.Statements
import LeanLab.LPZ2007.IwaniecFaithful
import LeanLab.LPZ2007.RealZeroProof
import LeanLab.PNTPort.DirichletZF.Page

/-!
Dirichlet L function inputs for Iwaniec 1974, page 97.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Complex Set Filter
open scoped ComplexConjugate LSeries.notation

/-- Conjugating a Dirichlet L function conjugates both the character and the
argument. This gives the symmetry used before the uniqueness argument in
Iwaniec 1974, page 97, Theorem 2. -/
theorem dirichlet_LFunction_star_conj_t939 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : s ≠ 1 ∨ χ ≠ 1) :
    DirichletCharacter.LFunction (star χ) (conj s) =
      conj (DirichletCharacter.LFunction χ s) := by
  let U : Set ℂ := if χ = 1 then {1}ᶜ else Set.univ
  have hU (z : ℂ) : z ∈ U ↔ z ≠ 1 ∨ χ ≠ 1 := by
    by_cases h : χ = 1 <;> simp [U, h]
  have ho : IsOpen U := by
    by_cases h : χ = 1
    · simp only [U, h, ↓reduceIte]
      exact isOpen_compl_singleton
    · simp only [U, h, ↓reduceIte]
      exact isOpen_univ
  have hpc : IsPreconnected U := by
    by_cases h : χ = 1
    · simp only [U, h, ↓reduceIte]
      exact (isConnected_compl_singleton_of_one_lt_rank (rank_real_complex ▸ Nat.one_lt_ofNat) _)
        |>.isPreconnected
    · simp only [U, h, ↓reduceIte]
      exact isPreconnected_univ
  have h₁ : AnalyticOnNhd ℂ (fun z ↦ conj (DirichletCharacter.LFunction χ (conj z))) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) ho
    have hz' : conj z ≠ 1 ∨ χ ≠ 1 := by
      rcases (hU z).mp hz with hz | hz
      · exact Or.inl (fun he => hz (by simpa using congrArg conj he))
      · exact Or.inr hz
    exact (differentiableAt_conj_conj_iff.mpr
      (DirichletCharacter.differentiableAt_LFunction χ (conj z) hz')).differentiableWithinAt
  have h₂ : AnalyticOnNhd ℂ (DirichletCharacter.LFunction (star χ)) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) ho
    have hz' : z ≠ 1 ∨ star χ ≠ 1 :=
      ((hU z).mp hz).imp_right (fun hc h => hc (by simpa using congrArg star h))
    exact (DirichletCharacter.differentiableAt_LFunction (star χ) z hz').differentiableWithinAt
  have hright (z : ℂ) (hz : 1 < z.re) :
      conj (DirichletCharacter.LFunction χ (conj z)) = DirichletCharacter.LFunction (star χ) z := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by rwa [conj_re]),
      DirichletCharacter.LFunction_eq_LSeries (star χ) hz, LSeries, LSeries, conj_tsum]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀,
      ← conj_cpow _ _ (by rw [natCast_arg]; positivity), conj_natCast]
    rw [MulChar.star_apply]
    rfl
  have heq : EqOn (fun z ↦ conj (DirichletCharacter.LFunction χ (conj z)))
      (DirichletCharacter.LFunction (star χ)) U := by
    refine h₁.eqOn_of_preconnected_of_eventuallyEq h₂ hpc ((hU 2).mpr (Or.inl (by norm_num))) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact hright z hz
  have hs' : conj s ∈ U := (hU _).mpr
    (hs.imp_left (fun hh he => hh (by simpa using congrArg conj he)))
  have h := heq hs'
  simpa only [conj_conj] using h.symm

/-- A zero of the canonical Dirichlet L function maps to a zero of the
conjugate character. This is the conjugation step for Iwaniec 1974,
page 97, Theorem 2. -/
theorem lfun_star_conj_zero_t939 {q : ℕ} (χ : DirichletCharacter ℂ q) (ρ : ℂ)
    (hz : Lfun χ ρ = 0) : Lfun (star χ) (conj ρ) = 0 := by
  by_cases hq : q = 0
  · simp [Lfun, hq]
  · let : NeZero q := ⟨hq⟩
    by_cases h : ρ = 1 ∧ χ = 1
    · obtain ⟨rfl, rfl⟩ := h
      simpa only [star_one, map_one] using hz
    · have hz' : DirichletCharacter.LFunction χ ρ = 0 := by simpa [Lfun, hq] using hz
      simp only [Lfun, dite_eq_right hq, dirichlet_LFunction_star_conj_t939 χ ρ (not_and_or.mp h),
        hz', map_zero]

end LeanLab.LPZ2007.SplitDensity837

namespace LeanLab.LPZ2007.IwaniecFaithful

/-- The conductor of a real character divides the level and is controlled
by eight times its odd radical. P0045, journal page 775, in the proof of
Corollary 4.2, and Iwaniec 1974, page 97. -/
theorem real_dirichlet_conductor_le_eight_oddRad_t939 {q : ℕ}
    (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) (hχ : ∀ a, (χ a).im = 0) :
    χ.conductor ≤ 8 * oddRad q := by
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hc : 1 ≤ χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hsq : χ.primitiveCharacter ^ 2 = 1 := by
    apply DirichletCharacter.changeLevel_injective (R := ℂ) χ.conductor_dvd_level
    rw [map_pow, map_one, DirichletCharacter.changeLevel_primitiveCharacter]
    exact RealZeroProof.sq_of_real χ hχ
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hreal : ∀ a, (χ.primitiveCharacter a).im = 0 := by
    intro a
    simpa only [ZMod.natCast_zmod_val] using
      LeanLab.PNTPort.DirichletZF.im_eq_zero_of_sq hsq a.val
  have hrad : oddRad χ.conductor ≤ oddRad q := by
    unfold oddRad
    refine Finset.prod_le_prod_of_subset_of_one_le ?_ (fun p hp _ => ?_)
    · intro p hp
      obtain ⟨hp, h2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpp, hpc, _⟩ := Nat.mem_primeFactors.mp hp
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpc.trans χ.conductor_dvd_level, Nat.ne_of_gt hq⟩, h2⟩
    · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
  have h := realPrimitiveModulus χ.conductor hc χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive hreal
  rcases h with h | h | h <;> omega

/-- At modulus three and height zero, the explicit numerator used in the
formal Page bound yields a narrower interval than Iwaniec's displayed
interval. Iwaniec 1974, page 97, before Theorem 2. -/
theorem page_width_lt_iwaniec_at_three_t939 (C : ℝ) (hC : 0 ≤ C) :
    (1 / (31 * (LeanLab.PNTPort.DirichletZF.K0 + C + 1))) /
        Real.log (LeanLab.PNTPort.DirichletZF.Bt 3 0) <
      1 / thetaInv 3 0 := by
  have hK : (15552 : ℝ) ≤ LeanLab.PNTPort.DirichletZF.K0 := by
    unfold LeanLab.PNTPort.DirichletZF.K0
    have hp : 0 ≤ (1 : ℝ) /
        (((5 / 6 : ℝ) ^ 2 / (4 / 5) - 4 / 5) * Real.log ((5 / 6) / (4 / 5))) := by
      have hlog : 0 < Real.log ((5 / 6 : ℝ) / (4 / 5)) := Real.log_pos (by norm_num)
      have hdiff : 0 < (5 / 6 : ℝ) ^ 2 / (4 / 5) - 4 / 5 := by norm_num
      positivity
    norm_num1
    linarith only [hp]
  let l := Real.log 9
  have hl0 : (1 : ℝ) ≤ l := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ (2 : ℕ))
      (by norm_num : (2 : ℝ) ^ (2 : ℕ) ≤ 9)
    rw [Real.log_pow] at h
    norm_num at h
    dsimp [l]
    linarith only [h, Real.log_two_gt_d9]
  have hl3 : l ≤ 3 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 9)
      (by norm_num : (9 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ))
    rw [Real.log_pow] at h
    norm_num at h
    dsimp [l]
    linarith only [h, Real.log_two_lt_d9]
  have hl₂ : 0 ≤ Real.log (2 * l) := Real.log_nonneg (by linarith)
  have hl₂3 : Real.log (2 * l) ≤ 3 := by
    have h := Real.log_le_log (by linarith : 0 < (2 : ℝ) * l)
      (by linarith : (2 : ℝ) * l ≤ (2 : ℝ) ^ (3 : ℕ))
    rw [Real.log_pow] at h
    norm_num at h
    linarith only [h, Real.log_two_lt_d9]
  have hpow : (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) ≤ 9 := by
    have hprod : l * Real.log (2 * l) ≤ 9 := by
      nlinarith only [mul_le_mul hl3 hl₂3 hl₂ (by norm_num : (0 : ℝ) ≤ 3)]
    calc
      _ ≤ (9 : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (mul_nonneg (by linarith) hl₂) hprod (by norm_num)
      _ ≤ (9 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  have hrad : rad 3 = 3 := by simp [rad, Nat.prime_three.primeFactors]
  have ht : thetaInv 3 0 = 40000 * (Real.log 3 + (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)) := by
    norm_num [thetaInv, hrad, l]
  have ht₀ : 0 < thetaInv 3 0 := by
    rw [ht]
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hp : 0 ≤ (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) :=
      Real.rpow_nonneg (mul_nonneg (by linarith) hl₂) _
    linarith
  have htu : thetaInv 3 0 ≤ 440000 := by
    rw [ht]
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith only [hpow, hlog]
  have hB : 1 ≤ Real.log (LeanLab.PNTPort.DirichletZF.Bt 3 0) :=
    LeanLab.PNTPort.DirichletZF.one_le_log_Bt (N := 3) 0
  have hd : 0 < 31 * (LeanLab.PNTPort.DirichletZF.K0 + C + 1) := by linarith
  rw [div_div]
  apply one_div_lt_one_div_of_lt ht₀
  exact htu.trans_lt (show (440000 : ℝ) <
    31 * (LeanLab.PNTPort.DirichletZF.K0 + C + 1) *
      Real.log (LeanLab.PNTPort.DirichletZF.Bt 3 0) by
    calc
      _ < 31 * (LeanLab.PNTPort.DirichletZF.K0 + C + 1) := by linarith
      _ ≤ _ := le_mul_of_one_le_right hd.le hB)

end LeanLab.LPZ2007.IwaniecFaithful
