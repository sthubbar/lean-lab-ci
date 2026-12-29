import LeanLab.LPZ2007.IwaniecSimplicity939

/-!
Uniqueness of a real character with a real zero in Iwaniec 1974, page 97.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.IwaniecFaithful

open Complex Set Metric MeasureTheory Finset
open scoped LSeries.notation
open LeanLab.PNTPort.DirichletZF

set_option maxHeartbeats 1000000

/-- The conductors of real characters divide the common level eight times
the odd radical. P0045 journal page 775 and
Iwaniec 1974 page 97. -/
theorem real_dirichlet_conductor_dvd_eight_oddRad_t939 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : ∀ a, (χ a).im = 0) :
    χ.conductor ∣ 8 * oddRad q := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hs : χ.primitiveCharacter ^ 2 = 1 := by
    apply DirichletCharacter.changeLevel_injective (R := ℂ) χ.conductor_dvd_level
    rw [map_pow, map_one, DirichletCharacter.changeLevel_primitiveCharacter]
    exact RealZeroProof.sq_of_real χ hχ
  have hr (a : ZMod χ.conductor) : (χ.primitiveCharacter a).im = 0 := by
    simpa only [ZMod.natCast_zmod_val] using im_eq_zero_of_sq hs a.val
  have hrad : oddRad χ.conductor ∣ oddRad q := by
    unfold oddRad
    refine Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) ?_
    intro p hp
    obtain ⟨hp, h2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp, hpc, _⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpc.trans χ.conductor_dvd_level, NeZero.ne q⟩, h2⟩
  have ht := realPrimitiveModulus χ.conductor (Nat.pos_of_ne_zero χ.conductor_ne_zero)
    χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hr
  rcases ht with hc | hc | hc
  · exact hc.symm ▸ hrad.trans (Nat.dvd_mul_left _ _)
  · exact hc.symm ▸ mul_dvd_mul (by decide : 4 ∣ 8) hrad
  · exact hc.symm ▸ mul_dvd_mul_left 8 hrad

/-- A positive real zero of a nonprincipal character is a zero of its
associated primitive character. This transfers Iwaniec's real zero problem to a
level controlled by the radical. Iwaniec 1974, page 97. -/
theorem realzero_primitiveCharacter_t939 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) [NeZero χ.conductor] (hχ : χ ≠ 1) {β : ℝ} (hβ : 0 < β)
    (hz : χ.LFunction (β : ℂ) = 0) :
    χ.primitiveCharacter.LFunction (β : ℂ) = 0 := by
  let ψ := χ.primitiveCharacter
  have hl : DirichletCharacter.changeLevel χ.conductor_dvd_level ψ = χ :=
    χ.changeLevel_primitiveCharacter
  have hψ : ψ ≠ 1 := by
    intro he
    rw [he, map_one] at hl
    exact hχ hl.symm
  have he := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level ψ
    (s := (β : ℂ)) (Or.inl hψ)
  have hlz : (DirichletCharacter.changeLevel χ.conductor_dvd_level ψ).LFunction (β : ℂ) = 0 :=
    (congrArg (fun ξ : DirichletCharacter ℂ q => ξ.LFunction (β : ℂ)) hl).trans hz
  rw [he] at hlz
  refine (mul_eq_zero.mp hlz).resolve_right ?_
  refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
  intro hh
  have hprime := Nat.prime_of_mem_primeFactors hp
  have h := congrArg norm (sub_eq_zero.mp hh).symm
  rw [norm_mul, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hprime.pos), norm_one,
    Complex.neg_re, Complex.ofReal_re] at h
  have hsmall : (p : ℝ) ^ (-β) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hprime.one_lt) (by linarith)
  exact hsmall.not_ge (h ▸ mul_le_of_le_one_left (by positivity) (ψ.norm_le_one p))

/-- The four Dirichlet series from the two real characters have
nonnegative real sum, from the product of two nonnegative coefficient
factors. This is the real-character uniqueness argument for Iwaniec
1974, page 97, Theorem 2. -/
theorem zeta_add_real_pair_twists_nonneg_t939 {q : ℕ}
    (χ ψ : DirichletCharacter ℂ q) (hχ : ∀ a, (χ a).im = 0)
    (hψ : ∀ a, (ψ a).im = 0) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (LSeries ↗ArithmeticFunction.vonMangoldt σ).re +
      (LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) σ).re +
      (LSeries (↗ψ * ↗ArithmeticFunction.vonMangoldt) σ).re +
      (LSeries (↗(χ * ψ) * ↗ArithmeticFunction.vonMangoldt) σ).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have s₁ := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have s₂ := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  have s₃ := DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ hs
  have s₄ := DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ * ψ) hs
  have r₁ := Complex.reCLM.summable s₁
  have r₂ := Complex.reCLM.summable s₂
  have r₃ := Complex.reCLM.summable s₃
  have r₄ := Complex.reCLM.summable s₄
  simp only [Complex.reCLM_apply] at r₁ r₂ r₃ r₄
  simp only [LSeries]
  rw [Complex.re_tsum s₁, Complex.re_tsum s₂, Complex.re_tsum s₃, Complex.re_tsum s₄,
    ← r₁.tsum_add r₂, ← (r₁.add r₂).tsum_add r₃, ← ((r₁.add r₂).add r₃).tsum_add r₄]
  refine tsum_nonneg fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hc : χ (n : ZMod q) = (((χ (n : ZMod q)).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [hχ])
  have hp : ψ (n : ZMod q) = (((ψ (n : ZMod q)).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [hψ])
  let x : ℝ := (χ (n : ZMod q)).re
  let y : ℝ := (ψ (n : ZMod q)).re
  let a : ℝ := ArithmeticFunction.vonMangoldt n
  let b : ℝ := (n : ℝ) ^ σ
  have hb : 0 < b := Real.rpow_pos_of_pos hn0 _
  have hcx : χ (n : ZMod q) = (x : ℂ) := hc
  have hpy : ψ (n : ZMod q) = (y : ℂ) := hp
  have hb' : (n : ℂ) ^ (σ : ℂ) = (b : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
  have ha : 0 ≤ a := ArithmeticFunction.vonMangoldt_nonneg
  have hx : -1 ≤ x :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans (χ.norm_le_one (n : ZMod q)))).1
  have hy : -1 ≤ y :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans (ψ.norm_le_one (n : ZMod q)))).1
  simp only [LSeries.term_of_ne_zero hn, Pi.mul_apply, MulChar.mul_apply, hb', hcx, hpy]
  change 0 ≤ ((a : ℂ) / (b : ℂ)).re + ((x : ℂ) * (a : ℂ) / (b : ℂ)).re +
    ((y : ℂ) * (a : ℂ) / (b : ℂ)).re + ((x : ℂ) * (y : ℂ) * (a : ℂ) / (b : ℂ)).re
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  convert mul_nonneg (mul_nonneg (div_nonneg ha hb.le) (show 0 ≤ 1 + x by linarith))
    (show 0 ≤ 1 + y by linarith) using 1
  ring

/-- Three real-character log derivative allowances fit inside one sixth of
Iwaniec's denominator at the common level eight times the odd radical.
Iwaniec 1974, page 97, Theorem 2. -/
theorem real_pair_log_comparison_t939 {q : ℕ} (hq : 3 ≤ q) :
    3000 * Real.log (Bt (8 * oddRad q) 0) + 3 ≤ thetaInv q 0 / 6 := by
  let l := Real.log ((q : ℝ) * 3)
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hl : 2 ≤ l := by
    have h9 : (9 : ℝ) ≤ (q : ℝ) * 3 := by linarith
    have h := Real.log_le_log (by norm_num) h9
    have hp : (2 : ℝ) < Real.log 9 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hE := Real.exp_one_lt_d9
      have hE0 := Real.exp_pos 1
      have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [hE, hE0, he]
    dsimp [l]
    linarith
  have hl₂ : 4 / 3 ≤ Real.log (2 * l) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ (2 : ℕ))
      (by norm_num1; linarith : (2 : ℝ) ^ (2 : ℕ) ≤ 2 * l)
    rw [Real.log_pow] at h
    norm_num1 at h
    linarith only [h, Real.log_two_gt_d9]
  have hpow : 2 ≤ (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) := by
    have hprod : (8 / 3 : ℝ) ≤ l * Real.log (2 * l) := by
      have h := mul_le_mul hl hl₂ (by norm_num : 0 ≤ (4 / 3 : ℝ)) (by linarith : 0 ≤ l)
      nlinarith only [h]
    have hp := Real.rpow_le_rpow
      (show 0 ≤ (2 : ℝ) ^ (4 : ℕ) by norm_num)
      (show (2 : ℝ) ^ (4 : ℕ) ≤ (8 / 3 : ℝ) ^ (3 : ℕ) by norm_num)
      (show 0 ≤ (1 / 4 : ℝ) by norm_num)
    rw [← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_natCast (8 / 3 : ℝ) 3,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8 / 3)] at hp
    norm_num at hp
    exact hp.trans (Real.rpow_le_rpow (by norm_num) hprod (by norm_num))
  have hrad2 : 2 ≤ rad q := by
    rw [rad, ← Nat.radical_eq_prod_primeFactors, Nat.two_le_radical_iff]
    omega
  have hrad' : (2 : ℝ) ≤ rad q := by exact_mod_cast hrad2
  have hradlog : 1 / 2 ≤ Real.log (rad q : ℝ) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hrad'
    linarith only [h, Real.log_two_gt_d9]
  have hrad : oddRad q ≤ rad q := by
    unfold oddRad rad
    exact Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
      (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
  have hodd : 1 ≤ oddRad q :=
    Finset.one_le_prod fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
  let : NeZero (8 * oddRad q) := ⟨by omega⟩
  have hB : Bt (8 * oddRad q) 0 ≤ 144 * (rad q : ℝ) := by
    unfold Bt
    simp only [abs_zero, zero_add, Nat.cast_mul, Nat.cast_ofNat]
    have h : (oddRad q : ℝ) ≤ rad q := by exact_mod_cast hrad
    have hh := mul_le_mul h dirichlet_Z_le_three_t939 Z_pos.le (by positivity : (0 : ℝ) ≤ rad q)
    nlinarith only [hh]
  have hlogB := Real.log_le_log
    (lt_trans zero_lt_one (one_lt_Bt 0 : 1 < Bt (8 * oddRad q) 0)) hB
  rw [Real.log_mul (by norm_num) (by positivity : (rad q : ℝ) ≠ 0)] at hlogB
  have hlog144 : Real.log 144 ≤ 5 := by
    have he : Real.exp 5 = Real.exp 1 ^ (5 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    rw [he]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 271 / 100)
      (show (271 / 100 : ℝ) ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 5
    exact (show (144 : ℝ) ≤ (271 / 100 : ℝ) ^ (5 : ℕ) by norm_num).trans h
  have hθ : thetaInv q 0 = 40000 * (Real.log (rad q) + (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)) := by
    norm_num [thetaInv, l]
  rw [hθ]
  linarith only [hlogB, hlog144, hradlog, hpow]

/-- Each real zero contributes its reciprocal distance to the log
derivative bound at one. Iwaniec 1974, page 97, Theorem 2. -/
theorem real_zero_term_le_logDeriv_t939 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {β d : ℝ} (hβ₀ : 3 / 4 ≤ β) (hβ₁ : β < 1)
    (hroot : χ.LFunction (β : ℂ) = 0) (hd : d ∈ Set.Ioo 0 1) :
    1 / (1 + d - β) ≤ 1000 * Real.log (Bt q 0) +
      (deriv χ.LFunction (1 + d) / χ.LFunction (1 + d)).re := by
  let r : ℂ := (β : ℂ) - 3 / 2
  let f := fShift χ 0
  let w (ρ : ℂ) := (analyticOrderNatAt f ρ : ℂ) / ((d : ℂ) - 1 / 2 - ρ)
  have hrz : f r = 0 := by
    have he : r + (3 / 2 : ℂ) = β := by dsimp [r]; ring
    simpa only [f, fShift, Complex.ofReal_zero, mul_zero, add_zero, he] using hroot
  have hrmem : r ∈ Tset hχ 0 := by
    refine mem_Tset.mpr ⟨?_, hrz⟩
    have hr' : r = ((β - 3 / 2 : ℝ) : ℂ) := by dsimp [r]; push_cast; norm_num
    rw [hr', Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hw0 (ρ : ℂ) (hρ : ρ ∈ Tset hχ 0) : 0 ≤ (w ρ).re := by
    have hρ' := re_lt_of_mem_Tset hρ
    refine re_natCast_div_nonneg _ ?_
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.one_re]
    linarith only [hρ', hd.1]
  have hsingle : (w r).re ≤ (∑ ρ ∈ Tset hχ 0, w ρ).re := by
    rw [Complex.re_sum]
    exact Finset.single_le_sum (fun ρ hρ => hw0 ρ hρ) hrmem
  have hpos : 0 < 1 + d - β := by linarith [hd.1]
  have hwr : (w r).re = (analyticOrderNatAt f r : ℝ) / (1 + d - β) := by
    have hh : (d : ℂ) - 1 / 2 - r = ((1 + d - β : ℝ) : ℂ) := by dsimp [r]; push_cast; ring
    dsimp only [w]
    rw [hh, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  have hm : (1 : ℝ) ≤ analyticOrderNatAt f r := by exact_mod_cast one_le_order hχ 0 hrz
  have hroot' : 1 / (1 + d - β) ≤ (∑ ρ ∈ Tset hχ 0, w ρ).re :=
    (div_le_div_of_nonneg_right hm hpos.le).trans (hwr ▸ hsingle)
  have hb := dirichlet_shift_logderiv_with_sum_t939 χ hχ 0 hd
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at hb
  change -(deriv χ.LFunction (1 + d) / χ.LFunction (1 + d)).re ≤
    1000 * Real.log (Bt q 0) - (∑ ρ ∈ Tset hχ 0, w ρ).re at hb
  linarith only [hb, hroot']

/-- Two real nonprincipal characters cannot both have a real zero in a
strip whose width satisfies the explicit real-pair comparison.
Iwaniec 1974, page 97, Theorem 2. -/
theorem real_characters_unique_of_log_comparison_t939 {q : ℕ} [NeZero q]
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (hrealχ : ∀ a, (χ a).im = 0) (hrealψ : ∀ a, (ψ a).im = 0)
    {β γ T : ℝ} (hT : 3000 * Real.log (Bt q 0) + 3 ≤ T / 6)
    (hβ : 1 - 1 / T < β) (hγ : 1 - 1 / T < γ)
    (hzβ : χ.LFunction (β : ℂ) = 0) (hzγ : ψ.LFunction (γ : ℂ) = 0) :
    ψ = χ := by
  by_contra hne
  have hsq := RealZeroProof.sq_of_real χ hrealχ
  have hprod : χ * ψ ≠ 1 := by
    intro h
    apply hne
    calc
      ψ = 1 * ψ := (one_mul _).symm
      _ = (χ * χ) * ψ := by rw [← pow_two, hsq]
      _ = χ * (χ * ψ) := mul_assoc _ _ _
      _ = χ := by rw [h, mul_one]
  have hlog := one_le_log_Bt (N := q) 0
  have hT4 : 4 ≤ T := by linarith only [hT, hlog]
  have hT0 : 0 < T := by linarith
  let η := 1 / T
  let d := 2 * η
  have hη0 : 0 < η := one_div_pos.mpr hT0
  have hη : η ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hT4
  have hd : d ∈ Set.Ioo 0 1 := by constructor <;> dsimp [d] <;> linarith
  have hβ₀ : 3 / 4 ≤ β := by linarith only [hβ, hη]
  have hγ₀ : 3 / 4 ≤ γ := by linarith only [hγ, hη]
  have hβ₁ : β < 1 := by
    by_contra! hh
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
      (by simpa only [Complex.ofReal_re] using hh) hzβ
  have hγ₁ : γ < 1 := by
    by_contra! hh
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ)
      (by simpa only [Complex.ofReal_re] using hh) hzγ
  have h₁ := real_zero_term_le_logDeriv_t939 χ hχ hβ₀ hβ₁ hzβ hd
  have h₂ := real_zero_term_le_logDeriv_t939 ψ hψ hγ₀ hγ₁ hzγ hd
  have h₃ := dirichlet_shift_logderiv_with_sum_t939 (χ * ψ) hprod 0 hd
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at h₃
  have hS : 0 ≤ (∑ ρ ∈ Tset hprod 0, (analyticOrderNatAt (fShift (χ * ψ) 0) ρ : ℂ) /
        ((d : ℂ) - 1 / 2 - ρ)).re := by
    rw [Complex.re_sum]
    refine sum_nonneg fun ρ hρ => re_natCast_div_nonneg _ ?_
    have hρ' := re_lt_of_mem_Tset hρ
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.one_re]
    linarith only [hρ', hd.1]
  have hζ := neg_riemannZeta_logDeriv_re_le_t939 hd.1 hd.2.le
  have hpos := zeta_add_real_pair_twists_nonneg_t939 χ ψ hrealχ hrealψ
    (show 1 < 1 + d by linarith [hd.1])
  have hs : 1 < ((1 + d : ℝ) : ℂ).re := by simp [hd.1]
  rw [← neg_logDeriv_eq_LSeries χ hs, ← neg_logDeriv_eq_LSeries ψ hs,
    ← neg_logDeriv_eq_LSeries (χ * ψ) hs,
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs] at hpos
  have hcast : ((1 + d : ℝ) : ℂ) = 1 + (d : ℂ) := by push_cast; simp
  rw [hcast, neg_div_re_eq, neg_div_re_eq, neg_div_re_eq, neg_div_re_eq] at hpos
  have hsmall₁ : 1 / (3 * η) < 1 / (1 + d - β) := by
    refine one_div_lt_one_div_of_lt (by linarith [hd.1]) ?_
    dsimp [d, η]
    linarith only [hβ]
  have hsmall₂ : 1 / (3 * η) < 1 / (1 + d - γ) := by
    refine one_div_lt_one_div_of_lt (by linarith [hd.1]) ?_
    dsimp [d, η]
    linarith only [hγ]
  have he : (2 : ℝ) / (3 * η) - 1 / d = T / 6 := by
    dsimp [d, η]
    field_simp
    ring
  have he' : 2 * (1 / (3 * η)) - 1 / d = T / 6 := by simpa only [mul_one_div] using he
  linarith only [h₁, h₂, h₃, hS, hζ, hpos, hsmall₁, hsmall₂, he', hT]

/-- At most one real nonprincipal character at a fixed level has a real
zero in the Iwaniec region. Lift the primitive characters to their common
level eight times the odd radical and apply the four-character inequality.
Iwaniec 1974, page 97, Theorem 2. -/
theorem real_characters_unique_t939 {q : ℕ} (hq : 3 ≤ q)
    (χ χ' : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hrealχ : ∀ a, (χ a).im = 0)
    (hzeroχ : ∃ ρ : ℂ, ρ.im = 0 ∧ 1 - 1 / thetaInv q ρ.im < ρ.re ∧ Lfun χ ρ = 0)
    (hχ' : χ' ≠ 1) (hrealχ' : ∀ a, (χ' a).im = 0)
    (hzeroχ' : ∃ ρ' : ℂ, ρ'.im = 0 ∧ 1 - 1 / thetaInv q ρ'.im < ρ'.re ∧ Lfun χ' ρ' = 0) :
    χ' = χ := by
  have hq0 : q ≠ 0 := by omega
  let : NeZero q := ⟨hq0⟩
  let M := 8 * oddRad q
  have hodd : 1 ≤ oddRad q :=
    Finset.one_le_prod fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
  let : NeZero M := ⟨by dsimp [M]; omega⟩
  let lift (ξ : DirichletCharacter ℂ q) (hr : ∀ a, (ξ a).im = 0) :
      DirichletCharacter ℂ M :=
    DirichletCharacter.changeLevel (real_dirichlet_conductor_dvd_eight_oddRad_t939 ξ hr)
      ξ.primitiveCharacter
  have hpne (ξ : DirichletCharacter ℂ q) (hne : ξ ≠ 1) : ξ.primitiveCharacter ≠ 1 := by
    intro h
    have hh := ξ.changeLevel_primitiveCharacter
    rw [h, map_one] at hh
    exact hne hh.symm
  have hlne (ξ : DirichletCharacter ℂ q) (hne : ξ ≠ 1) (hr : ∀ a, (ξ a).im = 0) :
      lift ξ hr ≠ 1 := by
    exact fun h => hpne ξ hne (DirichletCharacter.changeLevel_eq_one_iff _ |>.mp h)
  have hlreal (ξ : DirichletCharacter ℂ q) (hr : ∀ a, (ξ a).im = 0) :
      ∀ a, (lift ξ hr a).im = 0 := by
    have hsq : ξ.primitiveCharacter ^ 2 = 1 := by
      apply DirichletCharacter.changeLevel_injective (R := ℂ) ξ.conductor_dvd_level
      rw [map_pow, map_one, DirichletCharacter.changeLevel_primitiveCharacter]
      exact RealZeroProof.sq_of_real ξ hr
    have hs : (lift ξ hr) ^ 2 = 1 := by
      dsimp [lift]
      rw [← map_pow, hsq, map_one]
    intro a
    simpa only [ZMod.natCast_zmod_val] using im_eq_zero_of_sq hs a.val
  have hwidth : 3000 * Real.log (Bt M 0) + 3 ≤ thetaInv q 0 / 6 :=
    real_pair_log_comparison_t939 hq
  have hlog := one_le_log_Bt (N := M) 0
  have hθ : 4 ≤ thetaInv q 0 := by linarith only [hwidth, hlog]
  have hη := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hθ
  have hlzero (ξ : DirichletCharacter ℂ q) (hne : ξ ≠ 1)
      (hr : ∀ a, (ξ a).im = 0) (ρ : ℂ) (hi : ρ.im = 0)
      (hnear : 1 - 1 / thetaInv q 0 < ρ.re) (hz : Lfun ξ ρ = 0) :
      (lift ξ hr).LFunction (ρ.re : ℂ) = 0 := by
    let : NeZero ξ.conductor := ⟨ξ.conductor_ne_zero⟩
    have hρ : ρ = (ρ.re : ℂ) := by apply Complex.ext <;> simp [hi]
    have hβ : 0 < ρ.re := by linarith only [hη, hnear]
    have hz' : ξ.LFunction (ρ.re : ℂ) = 0 := by
      have hh : Lfun ξ = ξ.LFunction := by funext s; simp [Lfun, hq0]
      rwa [hh, hρ] at hz
    have hp := realzero_primitiveCharacter_t939 ξ hne hβ hz'
    change (DirichletCharacter.changeLevel _ ξ.primitiveCharacter).LFunction (ρ.re : ℂ) = 0
    rw [DirichletCharacter.LFunction_changeLevel _ _ (Or.inl (hpne ξ hne)), hp, zero_mul]
  obtain ⟨ρ, hi, hnear, hz⟩ := hzeroχ
  obtain ⟨ρ', hi', hnear', hz'⟩ := hzeroχ'
  rw [hi] at hnear
  rw [hi'] at hnear'
  have hlift : lift χ' hrealχ' = lift χ hrealχ :=
    real_characters_unique_of_log_comparison_t939 (lift χ hrealχ) (lift χ' hrealχ')
      (hlne χ hχ hrealχ) (hlne χ' hχ' hrealχ') (hlreal χ hrealχ) (hlreal χ' hrealχ')
      hwidth hnear hnear' (hlzero χ hχ hrealχ ρ hi hnear hz)
      (hlzero χ' hχ' hrealχ' ρ' hi' hnear' hz')
  let : NeZero (q.lcm M) := ⟨Nat.lcm_ne_zero hq0 (NeZero.ne M)⟩
  have hlevel (ξ : DirichletCharacter ℂ q) (hr : ∀ a, (ξ a).im = 0) :
      DirichletCharacter.changeLevel (Nat.dvd_lcm_left q M) ξ =
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right q M) (lift ξ hr) := by
    let Qlift := DirichletCharacter.changeLevel (R := ℂ) (Nat.dvd_lcm_left q M)
    calc
      _ = Qlift (DirichletCharacter.changeLevel ξ.conductor_dvd_level ξ.primitiveCharacter) :=
        congrArg Qlift ξ.changeLevel_primitiveCharacter.symm
      _ = _ := by
        dsimp [Qlift, lift]
        rw [← DirichletCharacter.changeLevel_trans ξ.primitiveCharacter ξ.conductor_dvd_level
          (Nat.dvd_lcm_left q M), ← DirichletCharacter.changeLevel_trans ξ.primitiveCharacter
          (real_dirichlet_conductor_dvd_eight_oddRad_t939 ξ hr) (Nat.dvd_lcm_right q M)]
  apply DirichletCharacter.changeLevel_injective (R := ℂ) (Nat.dvd_lcm_left q M)
  rw [hlevel χ' hrealχ', hlevel χ hrealχ, hlift]

end LeanLab.LPZ2007.IwaniecFaithful
