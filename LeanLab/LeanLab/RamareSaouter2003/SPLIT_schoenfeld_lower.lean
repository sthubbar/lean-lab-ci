import LeanLab.RamareSaouter2003.Decomp290a
import LeanLab.BS2022GRH.SchoenfeldRW599bS76
import LeanLab.Ported.Prove2Me.LL_Decomp368b_primorial_c3

/-!
Split of `schoenfeld_lower`.

The lower bound for `psi Z - theta Z` is obtained by writing `psi Z - theta Z`
as the sum of the theta terms at the prime-power roots of `Z`, keeping the
first five terms for exponents two to six, and then controlling the resulting
sum of theta terms. No new definition, structure, instance or notation is
introduced. The sealed statement in `Decomp290a` is neither used nor assumed.
-/

namespace LeanLab.RamareSaouter2003.Decomp290a

set_option maxHeartbeats 2000000
set_option Elab.async false

open Real Chebyshev Smooth Thm4Parts Thm4Literal Thm4Assembly L3Zeta L3Zeros Decomp290c
open LeanLab.BS2022GRH.SchoenfeldRW599bS76

/-- LEAF. Step one, the prime-power decomposition: the theta terms at the
square, cube, fourth, fifth and sixth roots of `Z` are all contained in
`psi Z - theta Z`. This only isolates the prime power contributions and
does not contain the numerical coefficient. -/
theorem psi_sub_theta_terms_le (Z : ℝ) (hZ : 1 ≤ Z) :
    θ (√Z) + θ (Z ^ ((1 : ℝ) / 3)) + θ (Z ^ ((1 : ℝ) / 4)) +
        θ (Z ^ ((1 : ℝ) / 5)) + θ (Z ^ ((1 : ℝ) / 6)) ≤ ψ Z - θ Z := by
  have hZ0 : 0 ≤ Z := by linarith
  rcases lt_or_ge Z 2 with hlt | hge
  · have hsqrt_lt : √Z < 2 := by
      nlinarith [Real.sq_sqrt hZ0, Real.sqrt_nonneg Z]
    have h3 : Z ^ ((1 : ℝ) / 3) < 2 := by
      calc Z ^ ((1 : ℝ) / 3) ≤ Z := Real.rpow_le_self_of_one_le hZ (by norm_num)
        _ < 2 := hlt
    have h4 : Z ^ ((1 : ℝ) / 4) < 2 := by
      calc Z ^ ((1 : ℝ) / 4) ≤ Z := Real.rpow_le_self_of_one_le hZ (by norm_num)
        _ < 2 := hlt
    have h5 : Z ^ ((1 : ℝ) / 5) < 2 := by
      calc Z ^ ((1 : ℝ) / 5) ≤ Z := Real.rpow_le_self_of_one_le hZ (by norm_num)
        _ < 2 := hlt
    have h6 : Z ^ ((1 : ℝ) / 6) < 2 := by
      calc Z ^ ((1 : ℝ) / 6) ≤ Z := Real.rpow_le_self_of_one_le hZ (by norm_num)
        _ < 2 := hlt
    rw [Chebyshev.psi_eq_zero_of_lt_two hlt, Chebyshev.theta_eq_zero_of_lt_two hlt,
      Chebyshev.theta_eq_zero_of_lt_two hsqrt_lt,
      Chebyshev.theta_eq_zero_of_lt_two h3,
      Chebyshev.theta_eq_zero_of_lt_two h4,
      Chebyshev.theta_eq_zero_of_lt_two h5,
      Chebyshev.theta_eq_zero_of_lt_two h6]
    simp
  · have hpsi := Chebyshev.psi_eq_theta_add_sum_theta hge
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_nonneg : 0 ≤ Real.log Z / Real.log 2 := by
      have h1 : 0 ≤ Real.log Z := Real.log_nonneg (by linarith)
      positivity
    have hzero : ∀ n : ℕ, 2 ≤ n → ⌊Real.log Z / Real.log 2⌋₊ < n →
        θ (Z ^ ((1 : ℝ) / n)) = 0 := by
      intro n hn2 hNlt
      have hratio_lt : Real.log Z / Real.log 2 < (n : ℝ) := (Nat.floor_lt hlog_nonneg).mp hNlt
      have hlogZ_lt : Real.log Z < (n : ℝ) * Real.log 2 := by
        rwa [div_lt_iff₀ hlog2pos] at hratio_lt
      have hn0 : n ≠ 0 := by omega
      have hZpow_lt : Z < (2 : ℝ) ^ n := by
        calc Z = Real.exp (Real.log Z) := (Real.exp_log (by linarith)).symm
          _ < Real.exp ((n : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr hlogZ_lt
          _ = (2 : ℝ) ^ n := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have hroot_lt : Z ^ ((1 : ℝ) / n) < (2 : ℝ) := by
        have h1 : Z ^ ((1 : ℝ) / n) < ((2 : ℝ) ^ n) ^ ((1 : ℝ) / n) :=
          Real.rpow_lt_rpow hZ0 hZpow_lt (by positivity)
        have h2 : ((2 : ℝ) ^ n) ^ ((1 : ℝ) / n) = 2 := by
          rw [one_div, Real.pow_rpow_inv_natCast (by norm_num) hn0]
        rwa [h2] at h1
      exact Chebyshev.theta_eq_zero_of_lt_two hroot_lt
    have hleft : θ (√Z) + θ (Z ^ ((1 : ℝ) / 3)) + θ (Z ^ ((1 : ℝ) / 4)) +
        θ (Z ^ ((1 : ℝ) / 5)) + θ (Z ^ ((1 : ℝ) / 6)) =
        ∑ n ∈ (Finset.Icc 2 6 : Finset ℕ), θ (Z ^ ((1 : ℝ) / n)) := by
      have esum : (∑ n ∈ (Finset.Icc 2 6 : Finset ℕ), θ (Z ^ ((1 : ℝ) / n))) =
          θ (Z ^ ((1 : ℝ) / (2 : ℕ))) + θ (Z ^ ((1 : ℝ) / (3 : ℕ))) +
          θ (Z ^ ((1 : ℝ) / (4 : ℕ))) + θ (Z ^ ((1 : ℝ) / (5 : ℕ))) +
          θ (Z ^ ((1 : ℝ) / (6 : ℕ))) := by
        norm_num [Finset.sum_Icc_succ_top]
      rw [esum]
      have e2 : Z ^ ((1 : ℝ) / (2 : ℕ)) = √Z := by
        rw [Real.sqrt_eq_rpow]
        norm_num
      have e3 : Z ^ ((1 : ℝ) / (3 : ℕ)) = Z ^ ((1 : ℝ) / 3) := by norm_num
      have e4 : Z ^ ((1 : ℝ) / (4 : ℕ)) = Z ^ ((1 : ℝ) / 4) := by norm_num
      have e5 : Z ^ ((1 : ℝ) / (5 : ℕ)) = Z ^ ((1 : ℝ) / 5) := by norm_num
      have e6 : Z ^ ((1 : ℝ) / (6 : ℕ)) = Z ^ ((1 : ℝ) / 6) := by norm_num
      rw [e2, e3, e4, e5, e6]
    have hfilter : ∑ n ∈ (Finset.Icc 2 6 : Finset ℕ), θ (Z ^ ((1 : ℝ) / n)) =
        ∑ n ∈ ((Finset.Icc 2 6 : Finset ℕ).filter
          (fun n => n ≤ ⌊Real.log Z / Real.log 2⌋₊)), θ (Z ^ ((1 : ℝ) / n)) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hxnot
      have hx64 : 2 ≤ x ∧ x ≤ 6 := Finset.mem_Icc.mp hx
      have hnotle : ¬ x ≤ ⌊Real.log Z / Real.log 2⌋₊ := by
        intro hle
        exact hxnot (Finset.mem_filter.mpr ⟨hx, hle⟩)
      exact hzero x hx64.1 (Nat.lt_of_not_le hnotle)
    have hsub : ((Finset.Icc 2 6 : Finset ℕ).filter
          (fun n => n ≤ ⌊Real.log Z / Real.log 2⌋₊)) ⊆
        (Finset.Icc 2 ⌊Real.log Z / Real.log 2⌋₊ : Finset ℕ) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      exact Finset.mem_Icc.mpr ⟨hx.1.1, hx.2⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i hi hinot => Chebyshev.theta_nonneg (Z ^ ((1 : ℝ) / i)))
    rw [hpsi, hleft, hfilter]
    linarith




private theorem theta_ge_P_k7q2 (a ti tj : ℕ)
    (h : 2 ^ ti * 27182818286 ^ tj ≤ P a * 10000000000 ^ tj) :
    ((ti : ℝ) * (6931471803 / 10000000000 : ℝ) + (tj : ℝ)) ≤ θ (a : ℝ) := by
  have hP : 0 < P a := P_pos a
  have hT := log_lb (M := (P a : ℝ)) (by exact_mod_cast hP) 1 ti tj (by norm_num)
    (by rw [pow_one]; exact cast_ineq ti tj (P a) h)
  norm_num at hT
  have h2 : Real.log (P a : ℝ) ≤ θ (a : ℝ) := log_P_le_theta a
  linarith

private theorem two_mul_sqrt_le_k7q2 {x C : ℝ} (hC : 0 < C) (h : 4 * x ≤ C ^ 2) :
    2 * Real.sqrt x ≤ C := by
  have h1 : Real.sqrt x ≤ C / 2 := by
    rw [Real.sqrt_le_left (by positivity : (0:ℝ) ≤ C / 2)]
    nlinarith
  linarith

private theorem theta_ge_082_k7q2 {u : ℝ} (hu127 : 127 ≤ u) (hu1421 : u ≤ 1420.9) :
    ((82:ℝ)/100) * u ≤ θ u := by
  have hu0 : 0 < u := by linarith
  have hRS := rs62_thm19_small_S76 u hu0 hu1421
  have hC : 0 < ((18:ℝ)/100) * u := by positivity
  have h4 : 4 * u ≤ (((18:ℝ)/100) * u) ^ 2 := by nlinarith [hu127]
  have hsq := two_mul_sqrt_le_k7q2 hC h4
  linarith

private theorem rpow_two_thirds_ge_mul_k7q2 {t d R : ℝ}
    (ht : 0 ≤ t) (htR : t ≤ R) (hd : 0 ≤ d) (h : d ^ 3 * R ≤ 1) :
    d * t ≤ t ^ ((2:ℝ)/3) := by
  have h1 : d ^ 3 * t ≤ 1 := by nlinarith [pow_nonneg hd 3, htR]
  have hcube : (d * t) ^ 3 ≤ t ^ 2 := by
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith [h1, ht, hd, pow_nonneg hd 2, mul_nonneg (pow_nonneg hd 2) ht]
  have h2 : ((d * t) ^ 3) ^ ((1:ℝ)/3) ≤ (t ^ 2) ^ ((1:ℝ)/3) :=
    Real.rpow_le_rpow (by positivity) hcube (by norm_num)
  have hL : ((d * t) ^ 3) ^ ((1:ℝ)/3) = d * t := by
    have h3 := Real.pow_rpow_inv_natCast (by positivity : (0:ℝ) ≤ d * t) (by norm_num : (3:ℕ) ≠ 0)
    simpa using h3
  have hR : (t ^ 2) ^ ((1:ℝ)/3) = t ^ ((2:ℝ)/3) := by
    rw [← Real.rpow_natCast_mul ht 2 ((1:ℝ)/3)]
    congr 1; norm_num
  rwa [hL, hR] at h2

private theorem rpow_sqrt_ge_mul_k7q2 {t d R : ℝ}
    (ht : 0 ≤ t) (htR : t ≤ R) (hd : 0 ≤ d) (h : d ^ 2 * R ≤ 1) :
    d * t ≤ t ^ ((1:ℝ)/2) := by
  have h1 : d ^ 2 * t ≤ 1 := by nlinarith [sq_nonneg d, htR]
  have hsq : (d * t) ^ 2 ≤ t := by
    nlinarith [h1, ht, hd, mul_nonneg hd ht]
  have h2 : ((d * t) ^ 2) ^ ((1:ℝ)/2) ≤ t ^ ((1:ℝ)/2) :=
    Real.rpow_le_rpow (by positivity) hsq (by norm_num)
  have hL : ((d * t) ^ 2) ^ ((1:ℝ)/2) = d * t := by
    have h3 := Real.pow_rpow_inv_natCast (by positivity : (0:ℝ) ≤ d * t) (by norm_num : (2:ℕ) ≠ 0)
    simpa using h3
  rwa [hL] at h2

private theorem rpow_two_thirds_le_k7q2 {t B : ℝ}
    (ht : 0 ≤ t) (hB : 0 ≤ B) (h : t ^ 2 ≤ B ^ 3) :
    t ^ ((2:ℝ)/3) ≤ B := by
  have h2 : (t ^ 2) ^ ((1:ℝ)/3) ≤ (B ^ 3) ^ ((1:ℝ)/3) :=
    Real.rpow_le_rpow (by positivity) h (by norm_num)
  have hL : (t ^ 2) ^ ((1:ℝ)/3) = t ^ ((2:ℝ)/3) := by
    rw [← Real.rpow_natCast_mul ht 2 ((1:ℝ)/3)]
    congr 1; norm_num
  have hRt : (B ^ 3) ^ ((1:ℝ)/3) = B := by
    have h3 := Real.pow_rpow_inv_natCast hB (by norm_num : (3:ℕ) ≠ 0)
    simpa using h3
  rwa [hL, hRt] at h2

private theorem theta_rpow23_lin_k7q2 {t d R : ℝ}
    (ht : 0 ≤ t) (htR : t ≤ R) (hd : 0 ≤ d)
    (hpow : (d * 100 / 82) ^ 3 * R ≤ 1)
    (h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3))
    (hupper : t ^ ((2:ℝ)/3) ≤ 1420.9) :
    d * t ≤ θ (t ^ ((2:ℝ)/3)) := by
  set q : ℝ := d * 100 / 82 with hqdef
  have hq : 0 ≤ q := by positivity
  have hu : q * t ≤ t ^ ((2:ℝ)/3) := rpow_two_thirds_ge_mul_k7q2 ht htR hq hpow
  have hcoef : d * t = ((82:ℝ)/100) * (q * t) := by
    rw [hqdef]; field_simp
  rw [hcoef]
  have hle1 : ((82:ℝ)/100) * (q * t) ≤ ((82:ℝ)/100) * (t ^ ((2:ℝ)/3)) :=
    mul_le_mul_of_nonneg_left hu (by norm_num)
  have hle2 : ((82:ℝ)/100) * (t ^ ((2:ℝ)/3)) ≤ θ (t ^ ((2:ℝ)/3)) :=
    theta_ge_082_k7q2 h127 hupper
  linarith

private theorem theta_sqrt_lin_k7q2 {t d R : ℝ}
    (ht : 0 ≤ t) (htR : t ≤ R) (hd : 0 ≤ d)
    (hpow : (d * 100 / 82) ^ 2 * R ≤ 1)
    (h127 : (127:ℝ) ≤ t ^ ((1:ℝ)/2))
    (hupper : t ^ ((1:ℝ)/2) ≤ 1420.9) :
    d * t ≤ θ (t ^ ((1:ℝ)/2)) := by
  set q : ℝ := d * 100 / 82 with hqdef
  have hq : 0 ≤ q := by positivity
  have hu : q * t ≤ t ^ ((1:ℝ)/2) := rpow_sqrt_ge_mul_k7q2 ht htR hq hpow
  have hcoef : d * t = ((82:ℝ)/100) * (q * t) := by
    rw [hqdef]; field_simp
  rw [hcoef]
  have hle1 : ((82:ℝ)/100) * (q * t) ≤ ((82:ℝ)/100) * (t ^ ((1:ℝ)/2)) :=
    mul_le_mul_of_nonneg_left hu (by norm_num)
  have hle2 : ((82:ℝ)/100) * (t ^ ((1:ℝ)/2)) ≤ θ (t ^ ((1:ℝ)/2)) :=
    theta_ge_082_k7q2 h127 hupper
  linarith


private theorem le_rpow_two_thirds_k7q2 {T : ℕ} {R t : ℝ}
    (hR : 0 ≤ R) (hRt : R ≤ t) (h : (T:ℝ)^3 ≤ R^2) :
    (T:ℝ) ≤ t ^ ((2:ℝ)/3) := by
  have ht : 0 ≤ t := le_trans hR hRt
  have hstep1 : (T:ℝ) ^ (3:ℝ) ≤ t ^ (2:ℝ) := by
    have h1 : (T:ℝ)^3 ≤ t^2 := by nlinarith [h, ht]
    simpa [Real.rpow_natCast] using h1
  have h2 : ((T:ℝ) ^ (3:ℝ)) ^ ((3:ℝ)⁻¹) ≤ (t ^ (2:ℝ)) ^ ((3:ℝ)⁻¹) :=
    Real.rpow_le_rpow (by positivity) hstep1 (by norm_num)
  have hL : ((T:ℝ) ^ (3:ℝ)) ^ ((3:ℝ)⁻¹) = (T:ℝ) := by
    rw [← Real.rpow_mul (by positivity : (0:ℝ) ≤ (T:ℝ)), mul_inv_cancel₀ (by norm_num), Real.rpow_one]
  have hR2 : (t ^ (2:ℝ)) ^ ((3:ℝ)⁻¹) = t ^ ((2:ℝ)/3) := by
    rw [← Real.rpow_mul ht]; congr 1
  rwa [hL, hR2] at h2

private theorem le_rpow_two_fifths_k7q2 {T : ℕ} {R t : ℝ}
    (hR : 0 ≤ R) (hRt : R ≤ t) (h : (T:ℝ)^5 ≤ R^2) :
    (T:ℝ) ≤ t ^ ((2:ℝ)/5) := by
  have ht : 0 ≤ t := le_trans hR hRt
  have hstep1 : (T:ℝ) ^ (5:ℝ) ≤ t ^ (2:ℝ) := by
    have h1 : (T:ℝ)^5 ≤ t^2 := by nlinarith [h, ht]
    simpa [Real.rpow_natCast] using h1
  have h2 : ((T:ℝ) ^ (5:ℝ)) ^ ((5:ℝ)⁻¹) ≤ (t ^ (2:ℝ)) ^ ((5:ℝ)⁻¹) :=
    Real.rpow_le_rpow (by positivity) hstep1 (by norm_num)
  have hL : ((T:ℝ) ^ (5:ℝ)) ^ ((5:ℝ)⁻¹) = (T:ℝ) := by
    rw [← Real.rpow_mul (by positivity : (0:ℝ) ≤ (T:ℝ)), mul_inv_cancel₀ (by norm_num), Real.rpow_one]
  have hR2 : (t ^ (2:ℝ)) ^ ((5:ℝ)⁻¹) = t ^ ((2:ℝ)/5) := by
    rw [← Real.rpow_mul ht]; congr 1
  rwa [hL, hR2] at h2

private theorem le_rpow_third_k7q2 {T : ℕ} {R t : ℝ}
    (hR : 0 ≤ R) (hRt : R ≤ t) (h : (T:ℝ)^3 ≤ R) :
    (T:ℝ) ≤ t ^ ((1:ℝ)/3) := by
  have ht : 0 ≤ t := le_trans hR hRt
  have hstep1 : (T:ℝ) ^ (3:ℝ) ≤ t := by
    have h1 : (T:ℝ)^3 ≤ t := by linarith
    simpa [Real.rpow_natCast] using h1
  have h2 : ((T:ℝ) ^ (3:ℝ)) ^ ((3:ℝ)⁻¹) ≤ t ^ ((3:ℝ)⁻¹) :=
    Real.rpow_le_rpow (by positivity) hstep1 (by norm_num)
  have hL : ((T:ℝ) ^ (3:ℝ)) ^ ((3:ℝ)⁻¹) = (T:ℝ) := by
    rw [← Real.rpow_mul (by positivity : (0:ℝ) ≤ (T:ℝ)), mul_inv_cancel₀ (by norm_num), Real.rpow_one]
  have hR2 : t ^ ((3:ℝ)⁻¹) = t ^ ((1:ℝ)/3) := by norm_num
  rwa [hL, hR2] at h2

private theorem le_sqrt_k7q2 {T : ℕ} {R t : ℝ}
    (hR : 0 ≤ R) (hRt : R ≤ t) (h : (T:ℝ)^2 ≤ R) :
    (T:ℝ) ≤ t ^ ((1:ℝ)/2) := by
  have ht : 0 ≤ t := le_trans hR hRt
  have h1 : (T:ℝ)^2 ≤ t := by linarith
  have h2 : (T:ℝ) ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by positivity) ht]; exact h1
  rwa [Real.sqrt_eq_rpow] at h2

private theorem theta_rpow23_ge_k7q2 {t R : ℝ} {T : ℕ} {C : ℝ}
    (hR : 0 ≤ R) (hRt : R ≤ t) (hpow : (T:ℝ)^3 ≤ R^2)
    (hθ : C ≤ θ (T:ℝ)) : C ≤ θ (t ^ ((2:ℝ)/3)) :=
  le_trans hθ (theta_mono (le_rpow_two_thirds_k7q2 hR hRt hpow))

private theorem theta_rpow25_ge_k7q2 {t R : ℝ} {T : ℕ} {C : ℝ}
    (hR : 0 ≤ R) (hRt : R ≤ t) (hpow : (T:ℝ)^5 ≤ R^2)
    (hθ : C ≤ θ (T:ℝ)) : C ≤ θ (t ^ ((2:ℝ)/5)) :=
  le_trans hθ (theta_mono (le_rpow_two_fifths_k7q2 hR hRt hpow))

private theorem theta_rpow3_ge_k7q2 {t R : ℝ} {T : ℕ} {C : ℝ}
    (hR : 0 ≤ R) (hRt : R ≤ t) (hpow : (T:ℝ)^3 ≤ R)
    (hθ : C ≤ θ (T:ℝ)) : C ≤ θ (t ^ ((1:ℝ)/3)) :=
  le_trans hθ (theta_mono (le_rpow_third_k7q2 hR hRt hpow))

private theorem theta_sqrt_ge_k7q2 {t R : ℝ} {T : ℕ} {C : ℝ}
    (hR : 0 ≤ R) (hRt : R ≤ t) (hpow : (T:ℝ)^2 ≤ R)
    (hθ : C ≤ θ (T:ℝ)) : C ≤ θ (t ^ ((1:ℝ)/2)) :=
  le_trans hθ (theta_mono (le_sqrt_k7q2 hR hRt hpow))


private theorem root_step_0_k7q2 : ((6931471803:ℝ)/10000000000) ≤ θ (2:ℝ) := by
  convert theta_ge_P_k7q2 2 1 0 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_1_k7q2 : ((16931471803:ℝ)/10000000000) ≤ θ (3:ℝ) := by
  convert theta_ge_P_k7q2 3 1 1 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_2_k7q2 : ((16931471803:ℝ)/10000000000) ≤ θ (4:ℝ) := by
  convert theta_ge_P_k7q2 4 1 1 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_3_k7q2 : ((16931471803:ℝ)/5000000000) ≤ θ (5:ℝ) := by
  convert theta_ge_P_k7q2 5 2 2 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_4_k7q2 : ((16931471803:ℝ)/5000000000) ≤ θ (6:ℝ) := by
  convert theta_ge_P_k7q2 6 2 2 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_5_k7q2 : ((25794415409:ℝ)/5000000000) ≤ θ (7:ℝ) := by
  convert theta_ge_P_k7q2 7 6 1 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_6_k7q2 : ((25794415409:ℝ)/5000000000) ≤ θ (8:ℝ) := by
  convert theta_ge_P_k7q2 8 6 1 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_7_k7q2 : ((25794415409:ℝ)/5000000000) ≤ θ (9:ℝ) := by
  convert theta_ge_P_k7q2 9 6 1 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_8_k7q2 : ((25794415409:ℝ)/5000000000) ≤ θ (10:ℝ) := by
  convert theta_ge_P_k7q2 10 6 1 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_9_k7q2 : ((76931471803:ℝ)/10000000000) ≤ θ (11:ℝ) := by
  convert theta_ge_P_k7q2 11 1 7 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_10_k7q2 : ((76931471803:ℝ)/10000000000) ≤ θ (12:ℝ) := by
  convert theta_ge_P_k7q2 12 1 7 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_11_k7q2 : ((102383246227:ℝ)/10000000000) ≤ θ (13:ℝ) := by
  convert theta_ge_P_k7q2 13 9 4 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_12_k7q2 : ((102383246227:ℝ)/10000000000) ≤ θ (15:ℝ) := by
  convert theta_ge_P_k7q2 15 9 4 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_13_k7q2 : ((102383246227:ℝ)/10000000000) ≤ θ (16:ℝ) := by
  convert theta_ge_P_k7q2 16 9 4 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_14_k7q2 : ((8181471803:ℝ)/625000000) ≤ θ (17:ℝ) := by
  convert theta_ge_P_k7q2 17 16 2 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_15_k7q2 : ((160794415409:ℝ)/10000000000) ≤ θ (20:ℝ) := by
  convert theta_ge_P_k7q2 20 3 14 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_16_k7q2 : ((191697964257:ℝ)/10000000000) ≤ θ (24:ℝ) := by
  convert theta_ge_P_k7q2 24 19 6 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_17_k7q2 : ((225560907863:ℝ)/10000000000) ≤ θ (29:ℝ) := by
  convert theta_ge_P_k7q2 29 21 8 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_18_k7q2 : ((130109133439:ℝ)/5000000000) ≤ θ (34:ℝ) := by
  convert theta_ge_P_k7q2 34 26 8 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_19_k7q2 : ((296246189833:ℝ)/10000000000) ≤ θ (40:ℝ) := by
  convert theta_ge_P_k7q2 40 11 22 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_20_k7q2 : ((371012682287:ℝ)/10000000000) ≤ θ (45:ℝ) := by
  convert theta_ge_P_k7q2 45 29 17 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_21_k7q2 : ((448956836377:ℝ)/10000000000) ≤ θ (57:ℝ) := by
  convert theta_ge_P_k7q2 57 59 4 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_22_k7q2 : ((143294415409:ℝ)/2500000000) ≤ θ (69:ℝ) := by
  convert theta_ge_P_k7q2 69 12 49 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_23_k7q2 : ((14931471803:ℝ)/200000000) ≤ θ (88:ℝ) := by
  convert theta_ge_P_k7q2 88 50 40 (by decide +kernel) using 1 <;> norm_num
private theorem root_step_24_k7q2 : ((535327400317:ℝ)/5000000000) ≤ θ (115:ℝ) := by
  convert theta_ge_P_k7q2 115 78 53 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_0_k7q2 : ((76931471803:ℝ)/10000000000) ≤ θ (11:ℝ) := by
  convert theta_ge_P_k7q2 11 1 7 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_1_k7q2 : ((76931471803:ℝ)/10000000000) ≤ θ (12:ℝ) := by
  convert theta_ge_P_k7q2 12 1 7 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_2_k7q2 : ((102383246227:ℝ)/10000000000) ≤ θ (13:ℝ) := by
  convert theta_ge_P_k7q2 13 9 4 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_3_k7q2 : ((102383246227:ℝ)/10000000000) ≤ θ (14:ℝ) := by
  convert theta_ge_P_k7q2 14 9 4 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_4_k7q2 : ((102383246227:ℝ)/10000000000) ≤ θ (15:ℝ) := by
  convert theta_ge_P_k7q2 15 9 4 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_5_k7q2 : ((102383246227:ℝ)/10000000000) ≤ θ (16:ℝ) := by
  convert theta_ge_P_k7q2 16 9 4 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_6_k7q2 : ((8181471803:ℝ)/625000000) ≤ θ (17:ℝ) := by
  convert theta_ge_P_k7q2 17 16 2 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_7_k7q2 : ((8181471803:ℝ)/625000000) ≤ θ (18:ℝ) := by
  convert theta_ge_P_k7q2 18 16 2 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_8_k7q2 : ((160794415409:ℝ)/10000000000) ≤ θ (19:ℝ) := by
  convert theta_ge_P_k7q2 19 3 14 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_9_k7q2 : ((160794415409:ℝ)/10000000000) ≤ θ (20:ℝ) := by
  convert theta_ge_P_k7q2 20 3 14 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_10_k7q2 : ((160794415409:ℝ)/10000000000) ≤ θ (21:ℝ) := by
  convert theta_ge_P_k7q2 21 3 14 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_11_k7q2 : ((160794415409:ℝ)/10000000000) ≤ θ (22:ℝ) := by
  convert theta_ge_P_k7q2 22 3 14 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_12_k7q2 : ((191697964257:ℝ)/10000000000) ≤ θ (23:ℝ) := by
  convert theta_ge_P_k7q2 23 19 6 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_13_k7q2 : ((191697964257:ℝ)/10000000000) ≤ θ (24:ℝ) := by
  convert theta_ge_P_k7q2 24 19 6 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_14_k7q2 : ((191697964257:ℝ)/10000000000) ≤ θ (25:ℝ) := by
  convert theta_ge_P_k7q2 25 19 6 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_15_k7q2 : ((191697964257:ℝ)/10000000000) ≤ θ (26:ℝ) := by
  convert theta_ge_P_k7q2 26 19 6 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_16_k7q2 : ((191697964257:ℝ)/10000000000) ≤ θ (27:ℝ) := by
  convert theta_ge_P_k7q2 27 19 6 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_17_k7q2 : ((191697964257:ℝ)/10000000000) ≤ θ (28:ℝ) := by
  convert theta_ge_P_k7q2 28 19 6 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_18_k7q2 : ((225560907863:ℝ)/10000000000) ≤ θ (29:ℝ) := by
  convert theta_ge_P_k7q2 29 21 8 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_19_k7q2 : ((225560907863:ℝ)/10000000000) ≤ θ (30:ℝ) := by
  convert theta_ge_P_k7q2 30 21 8 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_20_k7q2 : ((130109133439:ℝ)/5000000000) ≤ θ (31:ℝ) := by
  convert theta_ge_P_k7q2 31 26 8 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_21_k7q2 : ((130109133439:ℝ)/5000000000) ≤ θ (32:ℝ) := by
  convert theta_ge_P_k7q2 32 26 8 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_22_k7q2 : ((130109133439:ℝ)/5000000000) ≤ θ (33:ℝ) := by
  convert theta_ge_P_k7q2 33 26 8 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_23_k7q2 : ((130109133439:ℝ)/5000000000) ≤ θ (34:ℝ) := by
  convert theta_ge_P_k7q2 34 26 8 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_24_k7q2 : ((130109133439:ℝ)/5000000000) ≤ θ (36:ℝ) := by
  convert theta_ge_P_k7q2 36 26 8 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_25_k7q2 : ((296246189833:ℝ)/10000000000) ≤ θ (38:ℝ) := by
  convert theta_ge_P_k7q2 38 11 22 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_26_k7q2 : ((296246189833:ℝ)/10000000000) ≤ θ (40:ℝ) := by
  convert theta_ge_P_k7q2 40 11 22 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_27_k7q2 : ((166697964257:ℝ)/5000000000) ≤ θ (42:ℝ) := by
  convert theta_ge_P_k7q2 42 38 7 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_28_k7q2 : ((371012682287:ℝ)/10000000000) ≤ θ (44:ℝ) := by
  convert theta_ge_P_k7q2 44 29 17 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_29_k7q2 : ((371012682287:ℝ)/10000000000) ≤ θ (46:ℝ) := by
  convert theta_ge_P_k7q2 46 29 17 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_30_k7q2 : ((102383246227:ℝ)/2500000000) ≤ θ (48:ℝ) := by
  convert theta_ge_P_k7q2 48 36 16 (by decide +kernel) using 1 <;> norm_num
private theorem mainA_step_31_k7q2 : ((102383246227:ℝ)/2500000000) ≤ θ (50:ℝ) := by
  convert theta_ge_P_k7q2 50 36 16 (by decide +kernel) using 1 <;> norm_num

private theorem rangeA_k7q2 (t : ℝ) (ht : 11 ≤ t) (ht' : t ≤ 50) :
    0.998697 * t ≤ θ t + θ (t ^ ((2:ℝ)/3)) + θ (t ^ ((1:ℝ)/2)) +
        θ (t ^ ((2:ℝ)/5)) + θ (t ^ ((1:ℝ)/3)) := by
  have hcover : ((11:ℝ) ≤ t ∧ t ≤ ((11181:ℝ)/1000)) ∨ (((11181:ℝ)/1000) ≤ t ∧ t ≤ (12:ℝ)) ∨ ((12:ℝ) ≤ t ∧ t ≤ (13:ℝ)) ∨ ((13:ℝ) ≤ t ∧ t ≤ (14:ℝ)) ∨ ((14:ℝ) ≤ t ∧ t ≤ ((14697:ℝ)/1000)) ∨ (((14697:ℝ)/1000) ≤ t ∧ t ≤ (15:ℝ)) ∨ ((15:ℝ) ≤ t ∧ t ≤ ((15589:ℝ)/1000)) ∨ (((15589:ℝ)/1000) ≤ t ∧ t ≤ (16:ℝ)) ∨ ((16:ℝ) ≤ t ∧ t ≤ (17:ℝ)) ∨ ((17:ℝ) ≤ t ∧ t ≤ (18:ℝ)) ∨ ((18:ℝ) ≤ t ∧ t ≤ ((18521:ℝ)/1000)) ∨ (((18521:ℝ)/1000) ≤ t ∧ t ≤ (19:ℝ)) ∨ ((19:ℝ) ≤ t ∧ t ≤ (20:ℝ)) ∨ ((20:ℝ) ≤ t ∧ t ≤ (21:ℝ)) ∨ ((21:ℝ) ≤ t ∧ t ≤ (22:ℝ)) ∨ ((22:ℝ) ≤ t ∧ t ≤ ((5657:ℝ)/250)) ∨ (((5657:ℝ)/250) ≤ t ∧ t ≤ (23:ℝ)) ∨ ((23:ℝ) ≤ t ∧ t ≤ (24:ℝ)) ∨ ((24:ℝ) ≤ t ∧ t ≤ (25:ℝ)) ∨ ((25:ℝ) ≤ t ∧ t ≤ (26:ℝ)) ∨ ((26:ℝ) ≤ t ∧ t ≤ (27:ℝ)) ∨ ((27:ℝ) ≤ t ∧ t ≤ (28:ℝ)) ∨ ((28:ℝ) ≤ t ∧ t ≤ (29:ℝ)) ∨ ((29:ℝ) ≤ t ∧ t ≤ (30:ℝ)) ∨ ((30:ℝ) ≤ t ∧ t ≤ (31:ℝ)) ∨ ((31:ℝ) ≤ t ∧ t ≤ ((31623:ℝ)/1000)) ∨ (((31623:ℝ)/1000) ≤ t ∧ t ≤ (32:ℝ)) ∨ ((32:ℝ) ≤ t ∧ t ≤ (33:ℝ)) ∨ ((33:ℝ) ≤ t ∧ t ≤ (34:ℝ)) ∨ ((34:ℝ) ≤ t ∧ t ≤ (36:ℝ)) ∨ ((36:ℝ) ≤ t ∧ t ≤ ((36483:ℝ)/1000)) ∨ (((36483:ℝ)/1000) ≤ t ∧ t ≤ (38:ℝ)) ∨ ((38:ℝ) ≤ t ∧ t ≤ (40:ℝ)) ∨ ((40:ℝ) ≤ t ∧ t ≤ ((4157:ℝ)/100)) ∨ (((4157:ℝ)/100) ≤ t ∧ t ≤ (42:ℝ)) ∨ ((42:ℝ) ≤ t ∧ t ≤ (44:ℝ)) ∨ ((44:ℝ) ≤ t ∧ t ≤ (46:ℝ)) ∨ ((46:ℝ) ≤ t ∧ t ≤ ((46873:ℝ)/1000)) ∨ (((46873:ℝ)/1000) ≤ t ∧ t ≤ (48:ℝ)) ∨ ((48:ℝ) ≤ t ∧ t ≤ (49:ℝ)) ∨ ((49:ℝ) ≤ t ∧ t ≤ (50:ℝ)) := by
    by_cases hc0 : t ≤ ((11181:ℝ)/1000)
    · left; exact ⟨ht, hc0⟩
    · right
      have hge0 : ((11181:ℝ)/1000) ≤ t := le_of_not_ge hc0
      by_cases hc1 : t ≤ (12:ℝ)
      · left; exact ⟨hge0, hc1⟩
      · right
        have hge1 : (12:ℝ) ≤ t := le_of_not_ge hc1
        by_cases hc2 : t ≤ (13:ℝ)
        · left; exact ⟨hge1, hc2⟩
        · right
          have hge2 : (13:ℝ) ≤ t := le_of_not_ge hc2
          by_cases hc3 : t ≤ (14:ℝ)
          · left; exact ⟨hge2, hc3⟩
          · right
            have hge3 : (14:ℝ) ≤ t := le_of_not_ge hc3
            by_cases hc4 : t ≤ ((14697:ℝ)/1000)
            · left; exact ⟨hge3, hc4⟩
            · right
              have hge4 : ((14697:ℝ)/1000) ≤ t := le_of_not_ge hc4
              by_cases hc5 : t ≤ (15:ℝ)
              · left; exact ⟨hge4, hc5⟩
              · right
                have hge5 : (15:ℝ) ≤ t := le_of_not_ge hc5
                by_cases hc6 : t ≤ ((15589:ℝ)/1000)
                · left; exact ⟨hge5, hc6⟩
                · right
                  have hge6 : ((15589:ℝ)/1000) ≤ t := le_of_not_ge hc6
                  by_cases hc7 : t ≤ (16:ℝ)
                  · left; exact ⟨hge6, hc7⟩
                  · right
                    have hge7 : (16:ℝ) ≤ t := le_of_not_ge hc7
                    by_cases hc8 : t ≤ (17:ℝ)
                    · left; exact ⟨hge7, hc8⟩
                    · right
                      have hge8 : (17:ℝ) ≤ t := le_of_not_ge hc8
                      by_cases hc9 : t ≤ (18:ℝ)
                      · left; exact ⟨hge8, hc9⟩
                      · right
                        have hge9 : (18:ℝ) ≤ t := le_of_not_ge hc9
                        by_cases hc10 : t ≤ ((18521:ℝ)/1000)
                        · left; exact ⟨hge9, hc10⟩
                        · right
                          have hge10 : ((18521:ℝ)/1000) ≤ t := le_of_not_ge hc10
                          by_cases hc11 : t ≤ (19:ℝ)
                          · left; exact ⟨hge10, hc11⟩
                          · right
                            have hge11 : (19:ℝ) ≤ t := le_of_not_ge hc11
                            by_cases hc12 : t ≤ (20:ℝ)
                            · left; exact ⟨hge11, hc12⟩
                            · right
                              have hge12 : (20:ℝ) ≤ t := le_of_not_ge hc12
                              by_cases hc13 : t ≤ (21:ℝ)
                              · left; exact ⟨hge12, hc13⟩
                              · right
                                have hge13 : (21:ℝ) ≤ t := le_of_not_ge hc13
                                by_cases hc14 : t ≤ (22:ℝ)
                                · left; exact ⟨hge13, hc14⟩
                                · right
                                  have hge14 : (22:ℝ) ≤ t := le_of_not_ge hc14
                                  by_cases hc15 : t ≤ ((5657:ℝ)/250)
                                  · left; exact ⟨hge14, hc15⟩
                                  · right
                                    have hge15 : ((5657:ℝ)/250) ≤ t := le_of_not_ge hc15
                                    by_cases hc16 : t ≤ (23:ℝ)
                                    · left; exact ⟨hge15, hc16⟩
                                    · right
                                      have hge16 : (23:ℝ) ≤ t := le_of_not_ge hc16
                                      by_cases hc17 : t ≤ (24:ℝ)
                                      · left; exact ⟨hge16, hc17⟩
                                      · right
                                        have hge17 : (24:ℝ) ≤ t := le_of_not_ge hc17
                                        by_cases hc18 : t ≤ (25:ℝ)
                                        · left; exact ⟨hge17, hc18⟩
                                        · right
                                          have hge18 : (25:ℝ) ≤ t := le_of_not_ge hc18
                                          by_cases hc19 : t ≤ (26:ℝ)
                                          · left; exact ⟨hge18, hc19⟩
                                          · right
                                            have hge19 : (26:ℝ) ≤ t := le_of_not_ge hc19
                                            by_cases hc20 : t ≤ (27:ℝ)
                                            · left; exact ⟨hge19, hc20⟩
                                            · right
                                              have hge20 : (27:ℝ) ≤ t := le_of_not_ge hc20
                                              by_cases hc21 : t ≤ (28:ℝ)
                                              · left; exact ⟨hge20, hc21⟩
                                              · right
                                                have hge21 : (28:ℝ) ≤ t := le_of_not_ge hc21
                                                by_cases hc22 : t ≤ (29:ℝ)
                                                · left; exact ⟨hge21, hc22⟩
                                                · right
                                                  have hge22 : (29:ℝ) ≤ t := le_of_not_ge hc22
                                                  by_cases hc23 : t ≤ (30:ℝ)
                                                  · left; exact ⟨hge22, hc23⟩
                                                  · right
                                                    have hge23 : (30:ℝ) ≤ t := le_of_not_ge hc23
                                                    by_cases hc24 : t ≤ (31:ℝ)
                                                    · left; exact ⟨hge23, hc24⟩
                                                    · right
                                                      have hge24 : (31:ℝ) ≤ t := le_of_not_ge hc24
                                                      by_cases hc25 : t ≤ ((31623:ℝ)/1000)
                                                      · left; exact ⟨hge24, hc25⟩
                                                      · right
                                                        have hge25 : ((31623:ℝ)/1000) ≤ t := le_of_not_ge hc25
                                                        by_cases hc26 : t ≤ (32:ℝ)
                                                        · left; exact ⟨hge25, hc26⟩
                                                        · right
                                                          have hge26 : (32:ℝ) ≤ t := le_of_not_ge hc26
                                                          by_cases hc27 : t ≤ (33:ℝ)
                                                          · left; exact ⟨hge26, hc27⟩
                                                          · right
                                                            have hge27 : (33:ℝ) ≤ t := le_of_not_ge hc27
                                                            by_cases hc28 : t ≤ (34:ℝ)
                                                            · left; exact ⟨hge27, hc28⟩
                                                            · right
                                                              have hge28 : (34:ℝ) ≤ t := le_of_not_ge hc28
                                                              by_cases hc29 : t ≤ (36:ℝ)
                                                              · left; exact ⟨hge28, hc29⟩
                                                              · right
                                                                have hge29 : (36:ℝ) ≤ t := le_of_not_ge hc29
                                                                by_cases hc30 : t ≤ ((36483:ℝ)/1000)
                                                                · left; exact ⟨hge29, hc30⟩
                                                                · right
                                                                  have hge30 : ((36483:ℝ)/1000) ≤ t := le_of_not_ge hc30
                                                                  by_cases hc31 : t ≤ (38:ℝ)
                                                                  · left; exact ⟨hge30, hc31⟩
                                                                  · right
                                                                    have hge31 : (38:ℝ) ≤ t := le_of_not_ge hc31
                                                                    by_cases hc32 : t ≤ (40:ℝ)
                                                                    · left; exact ⟨hge31, hc32⟩
                                                                    · right
                                                                      have hge32 : (40:ℝ) ≤ t := le_of_not_ge hc32
                                                                      by_cases hc33 : t ≤ ((4157:ℝ)/100)
                                                                      · left; exact ⟨hge32, hc33⟩
                                                                      · right
                                                                        have hge33 : ((4157:ℝ)/100) ≤ t := le_of_not_ge hc33
                                                                        by_cases hc34 : t ≤ (42:ℝ)
                                                                        · left; exact ⟨hge33, hc34⟩
                                                                        · right
                                                                          have hge34 : (42:ℝ) ≤ t := le_of_not_ge hc34
                                                                          by_cases hc35 : t ≤ (44:ℝ)
                                                                          · left; exact ⟨hge34, hc35⟩
                                                                          · right
                                                                            have hge35 : (44:ℝ) ≤ t := le_of_not_ge hc35
                                                                            by_cases hc36 : t ≤ (46:ℝ)
                                                                            · left; exact ⟨hge35, hc36⟩
                                                                            · right
                                                                              have hge36 : (46:ℝ) ≤ t := le_of_not_ge hc36
                                                                              by_cases hc37 : t ≤ ((46873:ℝ)/1000)
                                                                              · left; exact ⟨hge36, hc37⟩
                                                                              · right
                                                                                have hge37 : ((46873:ℝ)/1000) ≤ t := le_of_not_ge hc37
                                                                                by_cases hc38 : t ≤ (48:ℝ)
                                                                                · left; exact ⟨hge37, hc38⟩
                                                                                · right
                                                                                  have hge38 : (48:ℝ) ≤ t := le_of_not_ge hc38
                                                                                  by_cases hc39 : t ≤ (49:ℝ)
                                                                                  · left; exact ⟨hge38, hc39⟩
                                                                                  · right
                                                                                    have hge39 : (49:ℝ) ≤ t := le_of_not_ge hc39
                                                                                    exact ⟨hge39, ht'⟩
  rcases hcover with ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩
  · have hm : ((76931471803:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_0_k7q2 (theta_mono (by linarith)); have h23 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 4) (R := (11:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h2 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 3) (R := (11:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h25 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 2) (R := (11:ℝ)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; have h3 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 2) (R := (11:ℝ)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; linarith
  · have hm : ((76931471803:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_0_k7q2 (theta_mono (by linarith)); have h23 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 5) (R := ((11181:ℝ)/1000)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; have h2 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 3) (R := ((11181:ℝ)/1000)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h25 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 2) (R := ((11181:ℝ)/1000)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; have h3 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 2) (R := ((11181:ℝ)/1000)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; linarith
  · have hm : ((76931471803:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_1_k7q2 (theta_mono (by linarith)); have h23 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 5) (R := (12:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; have h2 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 3) (R := (12:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h25 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 2) (R := (12:ℝ)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; have h3 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 2) (R := (12:ℝ)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; linarith
  · have hm : ((102383246227:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_2_k7q2 (theta_mono (by linarith)); have h23 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 5) (R := (13:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; have h2 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 3) (R := (13:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h25 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 2) (R := (13:ℝ)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; have h3 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 2) (R := (13:ℝ)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; linarith
  · have hm : ((102383246227:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_3_k7q2 (theta_mono (by linarith)); have h23 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 5) (R := (14:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; have h2 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 3) (R := (14:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h25 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 2) (R := (14:ℝ)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; have h3 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 2) (R := (14:ℝ)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; linarith
  · have hm : ((102383246227:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_3_k7q2 (theta_mono (by linarith)); have h23 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 6) (R := ((14697:ℝ)/1000)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; have h2 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 3) (R := ((14697:ℝ)/1000)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h25 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 2) (R := ((14697:ℝ)/1000)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; have h3 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 2) (R := ((14697:ℝ)/1000)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; linarith
  · have hm : ((102383246227:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_4_k7q2 (theta_mono (by linarith)); have h23 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 6) (R := (15:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; have h2 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 3) (R := (15:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h25 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 2) (R := (15:ℝ)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; have h3 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 2) (R := (15:ℝ)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; linarith
  · have hm : ((102383246227:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_4_k7q2 (theta_mono (by linarith)); have h23 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 6) (R := ((15589:ℝ)/1000)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; have h2 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 3) (R := ((15589:ℝ)/1000)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 3) (R := ((15589:ℝ)/1000)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h3 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 2) (R := ((15589:ℝ)/1000)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; linarith
  · have hm : ((102383246227:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_5_k7q2 (theta_mono (by linarith)); have h23 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 6) (R := (16:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; have h2 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 4) (R := (16:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 3) (R := (16:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h3 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 2) (R := (16:ℝ)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; linarith
  · have hm : ((8181471803:ℝ)/625000000) ≤ θ t := le_trans mainA_step_6_k7q2 (theta_mono (by linarith)); have h23 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 6) (R := (17:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; have h2 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 4) (R := (17:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 3) (R := (17:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h3 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 2) (R := (17:ℝ)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; linarith
  · have hm : ((8181471803:ℝ)/625000000) ≤ θ t := le_trans mainA_step_7_k7q2 (theta_mono (by linarith)); have h23 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 6) (R := (18:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; have h2 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 4) (R := (18:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 3) (R := (18:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h3 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 2) (R := (18:ℝ)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; linarith
  · have hm : ((8181471803:ℝ)/625000000) ≤ θ t := le_trans mainA_step_7_k7q2 (theta_mono (by linarith)); have h23 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 7) (R := ((18521:ℝ)/1000)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_5_k7q2; have h2 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 4) (R := ((18521:ℝ)/1000)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 3) (R := ((18521:ℝ)/1000)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h3 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 2) (R := ((18521:ℝ)/1000)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; linarith
  · have hm : ((160794415409:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_8_k7q2 (theta_mono (by linarith)); have h23 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 7) (R := (19:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_5_k7q2; have h2 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 4) (R := (19:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 3) (R := (19:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h3 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 2) (R := (19:ℝ)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; linarith
  · have hm : ((160794415409:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_9_k7q2 (theta_mono (by linarith)); have h23 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 7) (R := (20:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_5_k7q2; have h2 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 4) (R := (20:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 3) (R := (20:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h3 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 2) (R := (20:ℝ)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; linarith
  · have hm : ((160794415409:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_10_k7q2 (theta_mono (by linarith)); have h23 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 7) (R := (21:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_5_k7q2; have h2 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 4) (R := (21:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 3) (R := (21:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h3 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 2) (R := (21:ℝ)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; linarith
  · have hm : ((160794415409:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_11_k7q2 (theta_mono (by linarith)); have h23 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 7) (R := (22:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_5_k7q2; have h2 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 4) (R := (22:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 3) (R := (22:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h3 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 2) (R := (22:ℝ)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; linarith
  · have hm : ((160794415409:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_11_k7q2 (theta_mono (by linarith)); have h23 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 8) (R := ((5657:ℝ)/250)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_6_k7q2; have h2 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 4) (R := ((5657:ℝ)/250)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 3) (R := ((5657:ℝ)/250)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h3 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 2) (R := ((5657:ℝ)/250)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; linarith
  · have hm : ((191697964257:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_12_k7q2 (theta_mono (by linarith)); have h23 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 8) (R := (23:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_6_k7q2; have h2 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 4) (R := (23:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 3) (R := (23:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h3 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 2) (R := (23:ℝ)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; linarith
  · have hm : ((191697964257:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_13_k7q2 (theta_mono (by linarith)); have h23 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 8) (R := (24:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_6_k7q2; have h2 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 4) (R := (24:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 3) (R := (24:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h3 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 2) (R := (24:ℝ)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; linarith
  · have hm : ((191697964257:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_14_k7q2 (theta_mono (by linarith)); have h23 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 8) (R := (25:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_6_k7q2; have h2 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 5) (R := (25:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 3) (R := (25:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h3 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 2) (R := (25:ℝ)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; linarith
  · have hm : ((191697964257:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_15_k7q2 (theta_mono (by linarith)); have h23 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 8) (R := (26:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_6_k7q2; have h2 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 5) (R := (26:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 3) (R := (26:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h3 : ((6931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 2) (R := (26:ℝ)) (C := ((6931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_0_k7q2; linarith
  · have hm : ((191697964257:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_16_k7q2 (theta_mono (by linarith)); have h23 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 9) (R := (27:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_7_k7q2; have h2 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 5) (R := (27:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 3) (R := (27:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 3) (R := (27:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; linarith
  · have hm : ((191697964257:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_17_k7q2 (theta_mono (by linarith)); have h23 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 9) (R := (28:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_7_k7q2; have h2 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 5) (R := (28:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 3) (R := (28:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 3) (R := (28:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; linarith
  · have hm : ((225560907863:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_18_k7q2 (theta_mono (by linarith)); have h23 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 9) (R := (29:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_7_k7q2; have h2 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 5) (R := (29:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 3) (R := (29:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 3) (R := (29:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; linarith
  · have hm : ((225560907863:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_19_k7q2 (theta_mono (by linarith)); have h23 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 9) (R := (30:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_7_k7q2; have h2 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 5) (R := (30:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 3) (R := (30:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 3) (R := (30:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; linarith
  · have hm : ((130109133439:ℝ)/5000000000) ≤ θ t := le_trans mainA_step_20_k7q2 (theta_mono (by linarith)); have h23 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 9) (R := (31:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_7_k7q2; have h2 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 5) (R := (31:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 3) (R := (31:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 3) (R := (31:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; linarith
  · have hm : ((130109133439:ℝ)/5000000000) ≤ θ t := le_trans mainA_step_20_k7q2 (theta_mono (by linarith)); have h23 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 10) (R := ((31623:ℝ)/1000)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_8_k7q2; have h2 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 5) (R := ((31623:ℝ)/1000)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 3) (R := ((31623:ℝ)/1000)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 3) (R := ((31623:ℝ)/1000)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; linarith
  · have hm : ((130109133439:ℝ)/5000000000) ≤ θ t := le_trans mainA_step_21_k7q2 (theta_mono (by linarith)); have h23 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 10) (R := (32:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_8_k7q2; have h2 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 5) (R := (32:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 4) (R := (32:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 3) (R := (32:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; linarith
  · have hm : ((130109133439:ℝ)/5000000000) ≤ θ t := le_trans mainA_step_22_k7q2 (theta_mono (by linarith)); have h23 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 10) (R := (33:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_8_k7q2; have h2 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 5) (R := (33:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 4) (R := (33:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 3) (R := (33:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; linarith
  · have hm : ((130109133439:ℝ)/5000000000) ≤ θ t := le_trans mainA_step_23_k7q2 (theta_mono (by linarith)); have h23 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 10) (R := (34:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_8_k7q2; have h2 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 5) (R := (34:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 4) (R := (34:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 3) (R := (34:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; linarith
  · have hm : ((130109133439:ℝ)/5000000000) ≤ θ t := le_trans mainA_step_24_k7q2 (theta_mono (by linarith)); have h23 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 10) (R := (36:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_8_k7q2; have h2 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 6) (R := (36:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 4) (R := (36:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 3) (R := (36:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; linarith
  · have hm : ((130109133439:ℝ)/5000000000) ≤ θ t := le_trans mainA_step_24_k7q2 (theta_mono (by linarith)); have h23 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 11) (R := ((36483:ℝ)/1000)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_9_k7q2; have h2 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 6) (R := ((36483:ℝ)/1000)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 4) (R := ((36483:ℝ)/1000)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 3) (R := ((36483:ℝ)/1000)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; linarith
  · have hm : ((296246189833:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_25_k7q2 (theta_mono (by linarith)); have h23 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 11) (R := (38:ℝ)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_9_k7q2; have h2 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 6) (R := (38:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 4) (R := (38:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 3) (R := (38:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; linarith
  · have hm : ((296246189833:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_26_k7q2 (theta_mono (by linarith)); have h23 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 11) (R := (40:ℝ)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_9_k7q2; have h2 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 6) (R := (40:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 4) (R := (40:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 3) (R := (40:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; linarith
  · have hm : ((296246189833:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_26_k7q2 (theta_mono (by linarith)); have h23 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 12) (R := ((4157:ℝ)/100)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_10_k7q2; have h2 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 6) (R := ((4157:ℝ)/100)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 4) (R := ((4157:ℝ)/100)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 3) (R := ((4157:ℝ)/100)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; linarith
  · have hm : ((166697964257:ℝ)/5000000000) ≤ θ t := le_trans mainA_step_27_k7q2 (theta_mono (by linarith)); have h23 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 12) (R := (42:ℝ)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_10_k7q2; have h2 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 6) (R := (42:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 4) (R := (42:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 3) (R := (42:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; linarith
  · have hm : ((371012682287:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_28_k7q2 (theta_mono (by linarith)); have h23 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 12) (R := (44:ℝ)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_10_k7q2; have h2 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 6) (R := (44:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 4) (R := (44:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 3) (R := (44:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; linarith
  · have hm : ((371012682287:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_29_k7q2 (theta_mono (by linarith)); have h23 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 12) (R := (46:ℝ)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_10_k7q2; have h2 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 6) (R := (46:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 4) (R := (46:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 3) (R := (46:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; linarith
  · have hm : ((371012682287:ℝ)/10000000000) ≤ θ t := le_trans mainA_step_29_k7q2 (theta_mono (by linarith)); have h23 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 13) (R := ((46873:ℝ)/1000)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_11_k7q2; have h2 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 6) (R := ((46873:ℝ)/1000)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 4) (R := ((46873:ℝ)/1000)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 3) (R := ((46873:ℝ)/1000)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; linarith
  · have hm : ((102383246227:ℝ)/2500000000) ≤ θ t := le_trans mainA_step_30_k7q2 (theta_mono (by linarith)); have h23 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 13) (R := (48:ℝ)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_11_k7q2; have h2 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 6) (R := (48:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 4) (R := (48:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 3) (R := (48:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; linarith
  · have hm : ((102383246227:ℝ)/2500000000) ≤ θ t := le_trans mainA_step_30_k7q2 (theta_mono (by linarith)); have h23 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 13) (R := (49:ℝ)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_11_k7q2; have h2 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 7) (R := (49:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_5_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 4) (R := (49:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 3) (R := (49:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; linarith
private theorem rangeB_k7q2 (t : ℝ) (ht : 50 ≤ t) (ht' : t ≤ (14209/10 : ℝ))
    (hRS : t - 2 * Real.sqrt t < θ t) :
    0.998697 * t ≤ θ t + θ (t ^ ((2:ℝ)/3)) + θ (t ^ ((1:ℝ)/2)) +
        θ (t ^ ((2:ℝ)/5)) + θ (t ^ ((1:ℝ)/3)) := by
  have hcover : ((50:ℝ) ≤ t ∧ t ≤ ((27951:ℝ)/500)) ∨ (((27951:ℝ)/500) ≤ t ∧ t ≤ ((11619:ℝ)/200)) ∨ (((11619:ℝ)/200) ≤ t ∧ t ≤ (64:ℝ)) ∨ ((64:ℝ) ≤ t ∧ t ≤ ((70093:ℝ)/1000)) ∨ (((70093:ℝ)/1000) ≤ t ∧ t ≤ (81:ℝ)) ∨ ((81:ℝ) ≤ t ∧ t ≤ ((44091:ℝ)/500)) ∨ (((44091:ℝ)/500) ≤ t ∧ t ≤ ((89443:ℝ)/1000)) ∨ (((89443:ℝ)/1000) ≤ t ∧ t ≤ (100:ℝ)) ∨ ((100:ℝ) ≤ t ∧ t ≤ ((14697:ℝ)/125)) ∨ (((14697:ℝ)/125) ≤ t ∧ t ≤ (121:ℝ)) ∨ ((121:ℝ) ≤ t ∧ t ≤ (125:ℝ)) ∨ ((125:ℝ) ≤ t ∧ t ≤ ((64821:ℝ)/500)) ∨ (((64821:ℝ)/500) ≤ t ∧ t ≤ (144:ℝ)) ∨ ((144:ℝ) ≤ t ∧ t ≤ ((15617:ℝ)/100)) ∨ (((15617:ℝ)/100) ≤ t ∧ t ≤ (169:ℝ)) ∨ ((169:ℝ) ≤ t ∧ t ≤ ((9051:ℝ)/50)) ∨ (((9051:ℝ)/50) ≤ t ∧ t ≤ ((198253:ℝ)/1000)) ∨ (((198253:ℝ)/1000) ≤ t ∧ t ≤ (216:ℝ)) ∨ ((216:ℝ) ≤ t ∧ t ≤ (225:ℝ)) ∨ ((225:ℝ) ≤ t ∧ t ≤ (243:ℝ)) ∨ ((243:ℝ) ≤ t ∧ t ≤ ((252983:ℝ)/1000)) ∨ (((252983:ℝ)/1000) ≤ t ∧ t ≤ (256:ℝ)) ∨ ((256:ℝ) ≤ t ∧ t ≤ (289:ℝ)) ∨ ((289:ℝ) ≤ t ∧ t ≤ ((30187:ℝ)/100)) ∨ (((30187:ℝ)/100) ≤ t ∧ t ≤ ((79057:ℝ)/250)) ∨ (((79057:ℝ)/250) ≤ t ∧ t ≤ (343:ℝ)) ∨ ((343:ℝ) ≤ t ∧ t ≤ (400:ℝ)) ∨ ((400:ℝ) ≤ t ∧ t ≤ ((50164:ℝ)/125)) ∨ (((50164:ℝ)/125) ≤ t ∧ t ≤ ((430341:ℝ)/1000)) ∨ (((430341:ℝ)/1000) ≤ t ∧ t ≤ ((498831:ℝ)/1000)) ∨ (((498831:ℝ)/1000) ≤ t ∧ t ≤ (512:ℝ)) ∨ ((512:ℝ) ≤ t ∧ t ≤ ((286579:ℝ)/500)) ∨ (((286579:ℝ)/500) ≤ t ∧ t ≤ (576:ℝ)) ∨ ((576:ℝ) ≤ t ∧ t ≤ ((609339:ℝ)/1000)) ∨ (((609339:ℝ)/1000) ≤ t ∧ t ≤ (729:ℝ)) ∨ ((729:ℝ) ≤ t ∧ t ≤ ((412757:ℝ)/500)) ∨ (((412757:ℝ)/500) ≤ t ∧ t ≤ (841:ℝ)) ∨ ((841:ℝ) ≤ t ∧ t ≤ ((435711:ℝ)/500)) ∨ (((435711:ℝ)/500) ≤ t ∧ t ≤ (1000:ℝ)) ∨ ((1000:ℝ) ≤ t ∧ t ≤ (1024:ℝ)) ∨ ((1024:ℝ) ≤ t ∧ t ≤ (1156:ℝ)) ∨ ((1156:ℝ) ≤ t ∧ t ≤ ((595789:ℝ)/500)) ∨ (((595789:ℝ)/500) ≤ t ∧ t ≤ ((616619:ℝ)/500)) ∨ (((616619:ℝ)/500) ≤ t ∧ t ≤ (1331:ℝ)) ∨ ((1331:ℝ) ≤ t ∧ t ≤ ((14209:ℝ)/10)) := by
    by_cases hc0 : t ≤ ((27951:ℝ)/500)
    · left; exact ⟨ht, hc0⟩
    · right
      have hge0 : ((27951:ℝ)/500) ≤ t := le_of_not_ge hc0
      by_cases hc1 : t ≤ ((11619:ℝ)/200)
      · left; exact ⟨hge0, hc1⟩
      · right
        have hge1 : ((11619:ℝ)/200) ≤ t := le_of_not_ge hc1
        by_cases hc2 : t ≤ (64:ℝ)
        · left; exact ⟨hge1, hc2⟩
        · right
          have hge2 : (64:ℝ) ≤ t := le_of_not_ge hc2
          by_cases hc3 : t ≤ ((70093:ℝ)/1000)
          · left; exact ⟨hge2, hc3⟩
          · right
            have hge3 : ((70093:ℝ)/1000) ≤ t := le_of_not_ge hc3
            by_cases hc4 : t ≤ (81:ℝ)
            · left; exact ⟨hge3, hc4⟩
            · right
              have hge4 : (81:ℝ) ≤ t := le_of_not_ge hc4
              by_cases hc5 : t ≤ ((44091:ℝ)/500)
              · left; exact ⟨hge4, hc5⟩
              · right
                have hge5 : ((44091:ℝ)/500) ≤ t := le_of_not_ge hc5
                by_cases hc6 : t ≤ ((89443:ℝ)/1000)
                · left; exact ⟨hge5, hc6⟩
                · right
                  have hge6 : ((89443:ℝ)/1000) ≤ t := le_of_not_ge hc6
                  by_cases hc7 : t ≤ (100:ℝ)
                  · left; exact ⟨hge6, hc7⟩
                  · right
                    have hge7 : (100:ℝ) ≤ t := le_of_not_ge hc7
                    by_cases hc8 : t ≤ ((14697:ℝ)/125)
                    · left; exact ⟨hge7, hc8⟩
                    · right
                      have hge8 : ((14697:ℝ)/125) ≤ t := le_of_not_ge hc8
                      by_cases hc9 : t ≤ (121:ℝ)
                      · left; exact ⟨hge8, hc9⟩
                      · right
                        have hge9 : (121:ℝ) ≤ t := le_of_not_ge hc9
                        by_cases hc10 : t ≤ (125:ℝ)
                        · left; exact ⟨hge9, hc10⟩
                        · right
                          have hge10 : (125:ℝ) ≤ t := le_of_not_ge hc10
                          by_cases hc11 : t ≤ ((64821:ℝ)/500)
                          · left; exact ⟨hge10, hc11⟩
                          · right
                            have hge11 : ((64821:ℝ)/500) ≤ t := le_of_not_ge hc11
                            by_cases hc12 : t ≤ (144:ℝ)
                            · left; exact ⟨hge11, hc12⟩
                            · right
                              have hge12 : (144:ℝ) ≤ t := le_of_not_ge hc12
                              by_cases hc13 : t ≤ ((15617:ℝ)/100)
                              · left; exact ⟨hge12, hc13⟩
                              · right
                                have hge13 : ((15617:ℝ)/100) ≤ t := le_of_not_ge hc13
                                by_cases hc14 : t ≤ (169:ℝ)
                                · left; exact ⟨hge13, hc14⟩
                                · right
                                  have hge14 : (169:ℝ) ≤ t := le_of_not_ge hc14
                                  by_cases hc15 : t ≤ ((9051:ℝ)/50)
                                  · left; exact ⟨hge14, hc15⟩
                                  · right
                                    have hge15 : ((9051:ℝ)/50) ≤ t := le_of_not_ge hc15
                                    by_cases hc16 : t ≤ ((198253:ℝ)/1000)
                                    · left; exact ⟨hge15, hc16⟩
                                    · right
                                      have hge16 : ((198253:ℝ)/1000) ≤ t := le_of_not_ge hc16
                                      by_cases hc17 : t ≤ (216:ℝ)
                                      · left; exact ⟨hge16, hc17⟩
                                      · right
                                        have hge17 : (216:ℝ) ≤ t := le_of_not_ge hc17
                                        by_cases hc18 : t ≤ (225:ℝ)
                                        · left; exact ⟨hge17, hc18⟩
                                        · right
                                          have hge18 : (225:ℝ) ≤ t := le_of_not_ge hc18
                                          by_cases hc19 : t ≤ (243:ℝ)
                                          · left; exact ⟨hge18, hc19⟩
                                          · right
                                            have hge19 : (243:ℝ) ≤ t := le_of_not_ge hc19
                                            by_cases hc20 : t ≤ ((252983:ℝ)/1000)
                                            · left; exact ⟨hge19, hc20⟩
                                            · right
                                              have hge20 : ((252983:ℝ)/1000) ≤ t := le_of_not_ge hc20
                                              by_cases hc21 : t ≤ (256:ℝ)
                                              · left; exact ⟨hge20, hc21⟩
                                              · right
                                                have hge21 : (256:ℝ) ≤ t := le_of_not_ge hc21
                                                by_cases hc22 : t ≤ (289:ℝ)
                                                · left; exact ⟨hge21, hc22⟩
                                                · right
                                                  have hge22 : (289:ℝ) ≤ t := le_of_not_ge hc22
                                                  by_cases hc23 : t ≤ ((30187:ℝ)/100)
                                                  · left; exact ⟨hge22, hc23⟩
                                                  · right
                                                    have hge23 : ((30187:ℝ)/100) ≤ t := le_of_not_ge hc23
                                                    by_cases hc24 : t ≤ ((79057:ℝ)/250)
                                                    · left; exact ⟨hge23, hc24⟩
                                                    · right
                                                      have hge24 : ((79057:ℝ)/250) ≤ t := le_of_not_ge hc24
                                                      by_cases hc25 : t ≤ (343:ℝ)
                                                      · left; exact ⟨hge24, hc25⟩
                                                      · right
                                                        have hge25 : (343:ℝ) ≤ t := le_of_not_ge hc25
                                                        by_cases hc26 : t ≤ (400:ℝ)
                                                        · left; exact ⟨hge25, hc26⟩
                                                        · right
                                                          have hge26 : (400:ℝ) ≤ t := le_of_not_ge hc26
                                                          by_cases hc27 : t ≤ ((50164:ℝ)/125)
                                                          · left; exact ⟨hge26, hc27⟩
                                                          · right
                                                            have hge27 : ((50164:ℝ)/125) ≤ t := le_of_not_ge hc27
                                                            by_cases hc28 : t ≤ ((430341:ℝ)/1000)
                                                            · left; exact ⟨hge27, hc28⟩
                                                            · right
                                                              have hge28 : ((430341:ℝ)/1000) ≤ t := le_of_not_ge hc28
                                                              by_cases hc29 : t ≤ ((498831:ℝ)/1000)
                                                              · left; exact ⟨hge28, hc29⟩
                                                              · right
                                                                have hge29 : ((498831:ℝ)/1000) ≤ t := le_of_not_ge hc29
                                                                by_cases hc30 : t ≤ (512:ℝ)
                                                                · left; exact ⟨hge29, hc30⟩
                                                                · right
                                                                  have hge30 : (512:ℝ) ≤ t := le_of_not_ge hc30
                                                                  by_cases hc31 : t ≤ ((286579:ℝ)/500)
                                                                  · left; exact ⟨hge30, hc31⟩
                                                                  · right
                                                                    have hge31 : ((286579:ℝ)/500) ≤ t := le_of_not_ge hc31
                                                                    by_cases hc32 : t ≤ (576:ℝ)
                                                                    · left; exact ⟨hge31, hc32⟩
                                                                    · right
                                                                      have hge32 : (576:ℝ) ≤ t := le_of_not_ge hc32
                                                                      by_cases hc33 : t ≤ ((609339:ℝ)/1000)
                                                                      · left; exact ⟨hge32, hc33⟩
                                                                      · right
                                                                        have hge33 : ((609339:ℝ)/1000) ≤ t := le_of_not_ge hc33
                                                                        by_cases hc34 : t ≤ (729:ℝ)
                                                                        · left; exact ⟨hge33, hc34⟩
                                                                        · right
                                                                          have hge34 : (729:ℝ) ≤ t := le_of_not_ge hc34
                                                                          by_cases hc35 : t ≤ ((412757:ℝ)/500)
                                                                          · left; exact ⟨hge34, hc35⟩
                                                                          · right
                                                                            have hge35 : ((412757:ℝ)/500) ≤ t := le_of_not_ge hc35
                                                                            by_cases hc36 : t ≤ (841:ℝ)
                                                                            · left; exact ⟨hge35, hc36⟩
                                                                            · right
                                                                              have hge36 : (841:ℝ) ≤ t := le_of_not_ge hc36
                                                                              by_cases hc37 : t ≤ ((435711:ℝ)/500)
                                                                              · left; exact ⟨hge36, hc37⟩
                                                                              · right
                                                                                have hge37 : ((435711:ℝ)/500) ≤ t := le_of_not_ge hc37
                                                                                by_cases hc38 : t ≤ (1000:ℝ)
                                                                                · left; exact ⟨hge37, hc38⟩
                                                                                · right
                                                                                  have hge38 : (1000:ℝ) ≤ t := le_of_not_ge hc38
                                                                                  by_cases hc39 : t ≤ (1024:ℝ)
                                                                                  · left; exact ⟨hge38, hc39⟩
                                                                                  · right
                                                                                    have hge39 : (1024:ℝ) ≤ t := le_of_not_ge hc39
                                                                                    by_cases hc40 : t ≤ (1156:ℝ)
                                                                                    · left; exact ⟨hge39, hc40⟩
                                                                                    · right
                                                                                      have hge40 : (1156:ℝ) ≤ t := le_of_not_ge hc40
                                                                                      by_cases hc41 : t ≤ ((595789:ℝ)/500)
                                                                                      · left; exact ⟨hge40, hc41⟩
                                                                                      · right
                                                                                        have hge41 : ((595789:ℝ)/500) ≤ t := le_of_not_ge hc41
                                                                                        by_cases hc42 : t ≤ ((616619:ℝ)/500)
                                                                                        · left; exact ⟨hge41, hc42⟩
                                                                                        · right
                                                                                          have hge42 : ((616619:ℝ)/500) ≤ t := le_of_not_ge hc42
                                                                                          by_cases hc43 : t ≤ (1331:ℝ)
                                                                                          · left; exact ⟨hge42, hc43⟩
                                                                                          · right
                                                                                            have hge43 : (1331:ℝ) ≤ t := le_of_not_ge hc43
                                                                                            exact ⟨hge43, ht'⟩
  rcases hcover with ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩
  · have hmain := hRS; have hCpos : (0:ℝ) < ((7477:ℝ)/500) := (by norm_num); have hCR : 4 * ((27951:ℝ)/500) ≤ (((7477:ℝ)/500))^2 := (by norm_num); have hC4 : 4 * t ≤ (((7477:ℝ)/500))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 13) (R := (50:ℝ)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_11_k7q2; have h2 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 7) (R := (50:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_5_k7q2; have h25 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 4) (R := (50:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 3) (R := (50:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((3049:ℝ)/200) := (by norm_num); have hCR : 4 * ((11619:ℝ)/200) ≤ (((3049:ℝ)/200))^2 := (by norm_num); have hC4 : 4 * t ≤ (((3049:ℝ)/200))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 13) (R := ((27951:ℝ)/500)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_11_k7q2; have h2 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 7) (R := ((27951:ℝ)/500)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_5_k7q2; have h25 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 5) (R := ((27951:ℝ)/500)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 3) (R := ((27951:ℝ)/500)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < (16:ℝ) := (by norm_num); have hCR : 4 * (64:ℝ) ≤ ((16:ℝ))^2 := (by norm_num); have hC4 : 4 * t ≤ ((16:ℝ))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 15) (R := ((11619:ℝ)/200)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_12_k7q2; have h2 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 7) (R := ((11619:ℝ)/200)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_5_k7q2; have h25 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 5) (R := ((11619:ℝ)/200)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 3) (R := ((11619:ℝ)/200)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_1_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((3349:ℝ)/200) := (by norm_num); have hCR : 4 * ((70093:ℝ)/1000) ≤ (((3349:ℝ)/200))^2 := (by norm_num); have hC4 : 4 * t ≤ (((3349:ℝ)/200))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 16) (R := (64:ℝ)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_13_k7q2; have h2 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 8) (R := (64:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_6_k7q2; have h25 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 5) (R := (64:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 4) (R := (64:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < (18:ℝ) := (by norm_num); have hCR : 4 * (81:ℝ) ≤ ((18:ℝ))^2 := (by norm_num); have hC4 : 4 * t ≤ ((18:ℝ))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((8181471803:ℝ)/625000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 17) (R := ((70093:ℝ)/1000)) (C := ((8181471803:ℝ)/625000000)) (by norm_num) (by linarith) (by norm_num) root_step_14_k7q2; have h2 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 8) (R := ((70093:ℝ)/1000)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_6_k7q2; have h25 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 5) (R := ((70093:ℝ)/1000)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 4) (R := ((70093:ℝ)/1000)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((9391:ℝ)/500) := (by norm_num); have hCR : 4 * ((44091:ℝ)/500) ≤ (((9391:ℝ)/500))^2 := (by norm_num); have hC4 : 4 * t ≤ (((9391:ℝ)/500))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((8181471803:ℝ)/625000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 17) (R := (81:ℝ)) (C := ((8181471803:ℝ)/625000000)) (by norm_num) (by linarith) (by norm_num) root_step_14_k7q2; have h2 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 9) (R := (81:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_7_k7q2; have h25 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 5) (R := (81:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 4) (R := (81:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((3783:ℝ)/200) := (by norm_num); have hCR : 4 * ((89443:ℝ)/1000) ≤ (((3783:ℝ)/200))^2 := (by norm_num); have hC4 : 4 * t ≤ (((3783:ℝ)/200))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((8181471803:ℝ)/625000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 17) (R := ((44091:ℝ)/500)) (C := ((8181471803:ℝ)/625000000)) (by norm_num) (by linarith) (by norm_num) root_step_14_k7q2; have h2 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 9) (R := ((44091:ℝ)/500)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_7_k7q2; have h25 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 6) (R := ((44091:ℝ)/500)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 4) (R := ((44091:ℝ)/500)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < (20:ℝ) := (by norm_num); have hCR : 4 * (100:ℝ) ≤ ((20:ℝ))^2 := (by norm_num); have hC4 : 4 * t ≤ ((20:ℝ))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((160794415409:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 20) (R := ((89443:ℝ)/1000)) (C := ((160794415409:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_15_k7q2; have h2 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 9) (R := ((89443:ℝ)/1000)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_7_k7q2; have h25 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 6) (R := ((89443:ℝ)/1000)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 4) (R := ((89443:ℝ)/1000)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((21687:ℝ)/1000) := (by norm_num); have hCR : 4 * ((14697:ℝ)/125) ≤ (((21687:ℝ)/1000))^2 := (by norm_num); have hC4 : 4 * t ≤ (((21687:ℝ)/1000))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((160794415409:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 20) (R := (100:ℝ)) (C := ((160794415409:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_15_k7q2; have h2 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 10) (R := (100:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_8_k7q2; have h25 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 6) (R := (100:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 4) (R := (100:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < (22:ℝ) := (by norm_num); have hCR : 4 * (121:ℝ) ≤ ((22:ℝ))^2 := (by norm_num); have hC4 : 4 * t ≤ ((22:ℝ))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((191697964257:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 24) (R := ((14697:ℝ)/125)) (C := ((191697964257:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_16_k7q2; have h2 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 10) (R := ((14697:ℝ)/125)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_8_k7q2; have h25 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 6) (R := ((14697:ℝ)/125)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 4) (R := ((14697:ℝ)/125)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((22361:ℝ)/1000) := (by norm_num); have hCR : 4 * (125:ℝ) ≤ (((22361:ℝ)/1000))^2 := (by norm_num); have hC4 : 4 * t ≤ (((22361:ℝ)/1000))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((191697964257:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 24) (R := (121:ℝ)) (C := ((191697964257:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_16_k7q2; have h2 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 11) (R := (121:ℝ)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_9_k7q2; have h25 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 6) (R := (121:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; have h3 : ((16931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 4) (R := (121:ℝ)) (C := ((16931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_2_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((22773:ℝ)/1000) := (by norm_num); have hCR : 4 * ((64821:ℝ)/500) ≤ (((22773:ℝ)/1000))^2 := (by norm_num); have hC4 : 4 * t ≤ (((22773:ℝ)/1000))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((191697964257:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 24) (R := (125:ℝ)) (C := ((191697964257:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_16_k7q2; have h2 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 11) (R := (125:ℝ)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_9_k7q2; have h25 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 6) (R := (125:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; have h3 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 5) (R := (125:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < (24:ℝ) := (by norm_num); have hCR : 4 * (144:ℝ) ≤ ((24:ℝ))^2 := (by norm_num); have hC4 : 4 * t ≤ ((24:ℝ))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((191697964257:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 24) (R := ((64821:ℝ)/500)) (C := ((191697964257:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_16_k7q2; have h2 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 11) (R := ((64821:ℝ)/500)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_9_k7q2; have h25 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 7) (R := ((64821:ℝ)/500)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_5_k7q2; have h3 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 5) (R := ((64821:ℝ)/500)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((12497:ℝ)/500) := (by norm_num); have hCR : 4 * ((15617:ℝ)/100) ≤ (((12497:ℝ)/500))^2 := (by norm_num); have hC4 : 4 * t ≤ (((12497:ℝ)/500))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((191697964257:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 24) (R := (144:ℝ)) (C := ((191697964257:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_16_k7q2; have h2 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 12) (R := (144:ℝ)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_10_k7q2; have h25 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 7) (R := (144:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_5_k7q2; have h3 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 5) (R := (144:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < (26:ℝ) := (by norm_num); have hCR : 4 * (169:ℝ) ≤ ((26:ℝ))^2 := (by norm_num); have hC4 : 4 * t ≤ ((26:ℝ))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((225560907863:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 29) (R := ((15617:ℝ)/100)) (C := ((225560907863:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_17_k7q2; have h2 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 12) (R := ((15617:ℝ)/100)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_10_k7q2; have h25 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 7) (R := ((15617:ℝ)/100)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_5_k7q2; have h3 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 5) (R := ((15617:ℝ)/100)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((26909:ℝ)/1000) := (by norm_num); have hCR : 4 * ((9051:ℝ)/50) ≤ (((26909:ℝ)/1000))^2 := (by norm_num); have hC4 : 4 * t ≤ (((26909:ℝ)/1000))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((225560907863:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 29) (R := (169:ℝ)) (C := ((225560907863:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_17_k7q2; have h2 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 13) (R := (169:ℝ)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_11_k7q2; have h25 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 7) (R := (169:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_5_k7q2; have h3 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 5) (R := (169:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((28161:ℝ)/1000) := (by norm_num); have hCR : 4 * ((198253:ℝ)/1000) ≤ (((28161:ℝ)/1000))^2 := (by norm_num); have hC4 : 4 * t ≤ (((28161:ℝ)/1000))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((225560907863:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 29) (R := ((9051:ℝ)/50)) (C := ((225560907863:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_17_k7q2; have h2 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 13) (R := ((9051:ℝ)/50)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_11_k7q2; have h25 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 8) (R := ((9051:ℝ)/50)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_6_k7q2; have h3 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 5) (R := ((9051:ℝ)/50)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((14697:ℝ)/500) := (by norm_num); have hCR : 4 * (216:ℝ) ≤ (((14697:ℝ)/500))^2 := (by norm_num); have hC4 : 4 * t ≤ (((14697:ℝ)/500))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((130109133439:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 34) (R := ((198253:ℝ)/1000)) (C := ((130109133439:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_18_k7q2; have h2 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 13) (R := ((198253:ℝ)/1000)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_11_k7q2; have h25 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 8) (R := ((198253:ℝ)/1000)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_6_k7q2; have h3 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 5) (R := ((198253:ℝ)/1000)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_3_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < (30:ℝ) := (by norm_num); have hCR : 4 * (225:ℝ) ≤ ((30:ℝ))^2 := (by norm_num); have hC4 : 4 * t ≤ ((30:ℝ))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((130109133439:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 34) (R := (216:ℝ)) (C := ((130109133439:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_18_k7q2; have h2 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 13) (R := (216:ℝ)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_11_k7q2; have h25 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 8) (R := (216:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_6_k7q2; have h3 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 6) (R := (216:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((31177:ℝ)/1000) := (by norm_num); have hCR : 4 * (243:ℝ) ≤ (((31177:ℝ)/1000))^2 := (by norm_num); have hC4 : 4 * t ≤ (((31177:ℝ)/1000))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((130109133439:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 34) (R := (225:ℝ)) (C := ((130109133439:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_18_k7q2; have h2 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 15) (R := (225:ℝ)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_12_k7q2; have h25 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 8) (R := (225:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_6_k7q2; have h3 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 6) (R := (225:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((31811:ℝ)/1000) := (by norm_num); have hCR : 4 * ((252983:ℝ)/1000) ≤ (((31811:ℝ)/1000))^2 := (by norm_num); have hC4 : 4 * t ≤ (((31811:ℝ)/1000))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((130109133439:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 34) (R := (243:ℝ)) (C := ((130109133439:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_18_k7q2; have h2 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 15) (R := (243:ℝ)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_12_k7q2; have h25 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 9) (R := (243:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_7_k7q2; have h3 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 6) (R := (243:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < (32:ℝ) := (by norm_num); have hCR : 4 * (256:ℝ) ≤ ((32:ℝ))^2 := (by norm_num); have hC4 : 4 * t ≤ ((32:ℝ))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((296246189833:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 40) (R := ((252983:ℝ)/1000)) (C := ((296246189833:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_19_k7q2; have h2 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 15) (R := ((252983:ℝ)/1000)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_12_k7q2; have h25 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 9) (R := ((252983:ℝ)/1000)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_7_k7q2; have h3 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 6) (R := ((252983:ℝ)/1000)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < (34:ℝ) := (by norm_num); have hCR : 4 * (289:ℝ) ≤ ((34:ℝ))^2 := (by norm_num); have hC4 : 4 * t ≤ ((34:ℝ))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((296246189833:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 40) (R := (256:ℝ)) (C := ((296246189833:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_19_k7q2; have h2 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 16) (R := (256:ℝ)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_13_k7q2; have h25 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 9) (R := (256:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_7_k7q2; have h3 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 6) (R := (256:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((34749:ℝ)/1000) := (by norm_num); have hCR : 4 * ((30187:ℝ)/100) ≤ (((34749:ℝ)/1000))^2 := (by norm_num); have hC4 : 4 * t ≤ (((34749:ℝ)/1000))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((296246189833:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 40) (R := (289:ℝ)) (C := ((296246189833:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_19_k7q2; have h2 : ((8181471803:ℝ)/625000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 17) (R := (289:ℝ)) (C := ((8181471803:ℝ)/625000000)) (by norm_num) (by linarith) (by norm_num) root_step_14_k7q2; have h25 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 9) (R := (289:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_7_k7q2; have h3 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 6) (R := (289:ℝ)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((17783:ℝ)/500) := (by norm_num); have hCR : 4 * ((79057:ℝ)/250) ≤ (((17783:ℝ)/500))^2 := (by norm_num); have hC4 : 4 * t ≤ (((17783:ℝ)/500))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((371012682287:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 45) (R := ((30187:ℝ)/100)) (C := ((371012682287:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_20_k7q2; have h2 : ((8181471803:ℝ)/625000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 17) (R := ((30187:ℝ)/100)) (C := ((8181471803:ℝ)/625000000)) (by norm_num) (by linarith) (by norm_num) root_step_14_k7q2; have h25 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 9) (R := ((30187:ℝ)/100)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_7_k7q2; have h3 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 6) (R := ((30187:ℝ)/100)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((37041:ℝ)/1000) := (by norm_num); have hCR : 4 * (343:ℝ) ≤ (((37041:ℝ)/1000))^2 := (by norm_num); have hC4 : 4 * t ≤ (((37041:ℝ)/1000))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((371012682287:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 45) (R := ((79057:ℝ)/250)) (C := ((371012682287:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_20_k7q2; have h2 : ((8181471803:ℝ)/625000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 17) (R := ((79057:ℝ)/250)) (C := ((8181471803:ℝ)/625000000)) (by norm_num) (by linarith) (by norm_num) root_step_14_k7q2; have h25 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 10) (R := ((79057:ℝ)/250)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_8_k7q2; have h3 : ((16931471803:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 6) (R := ((79057:ℝ)/250)) (C := ((16931471803:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_4_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < (40:ℝ) := (by norm_num); have hCR : 4 * (400:ℝ) ≤ ((40:ℝ))^2 := (by norm_num); have hC4 : 4 * t ≤ ((40:ℝ))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((371012682287:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 45) (R := (343:ℝ)) (C := ((371012682287:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_20_k7q2; have h2 : ((8181471803:ℝ)/625000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 17) (R := (343:ℝ)) (C := ((8181471803:ℝ)/625000000)) (by norm_num) (by linarith) (by norm_num) root_step_14_k7q2; have h25 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 10) (R := (343:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_8_k7q2; have h3 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 7) (R := (343:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_5_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((20033:ℝ)/500) := (by norm_num); have hCR : 4 * ((50164:ℝ)/125) ≤ (((20033:ℝ)/500))^2 := (by norm_num); have hC4 : 4 * t ≤ (((20033:ℝ)/500))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((371012682287:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 45) (R := (400:ℝ)) (C := ((371012682287:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_20_k7q2; have h2 : ((160794415409:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 20) (R := (400:ℝ)) (C := ((160794415409:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_15_k7q2; have h25 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 10) (R := (400:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_8_k7q2; have h3 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 7) (R := (400:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_5_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((4149:ℝ)/100) := (by norm_num); have hCR : 4 * ((430341:ℝ)/1000) ≤ (((4149:ℝ)/100))^2 := (by norm_num); have hC4 : 4 * t ≤ (((4149:ℝ)/100))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((371012682287:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 45) (R := ((50164:ℝ)/125)) (C := ((371012682287:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_20_k7q2; have h2 : ((160794415409:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 20) (R := ((50164:ℝ)/125)) (C := ((160794415409:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_15_k7q2; have h25 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 11) (R := ((50164:ℝ)/125)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_9_k7q2; have h3 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 7) (R := ((50164:ℝ)/125)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_5_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((4467:ℝ)/100) := (by norm_num); have hCR : 4 * ((498831:ℝ)/1000) ≤ (((4467:ℝ)/100))^2 := (by norm_num); have hC4 : 4 * t ≤ (((4467:ℝ)/100))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((448956836377:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 57) (R := ((430341:ℝ)/1000)) (C := ((448956836377:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_21_k7q2; have h2 : ((160794415409:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 20) (R := ((430341:ℝ)/1000)) (C := ((160794415409:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_15_k7q2; have h25 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 11) (R := ((430341:ℝ)/1000)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_9_k7q2; have h3 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 7) (R := ((430341:ℝ)/1000)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_5_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((9051:ℝ)/200) := (by norm_num); have hCR : 4 * (512:ℝ) ≤ (((9051:ℝ)/200))^2 := (by norm_num); have hC4 : 4 * t ≤ (((9051:ℝ)/200))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((448956836377:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 57) (R := ((498831:ℝ)/1000)) (C := ((448956836377:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_21_k7q2; have h2 : ((160794415409:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 20) (R := ((498831:ℝ)/1000)) (C := ((160794415409:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_15_k7q2; have h25 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 12) (R := ((498831:ℝ)/1000)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_10_k7q2; have h3 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 7) (R := ((498831:ℝ)/1000)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_5_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((23941:ℝ)/500) := (by norm_num); have hCR : 4 * ((286579:ℝ)/500) ≤ (((23941:ℝ)/500))^2 := (by norm_num); have hC4 : 4 * t ≤ (((23941:ℝ)/500))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((448956836377:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 57) (R := (512:ℝ)) (C := ((448956836377:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_21_k7q2; have h2 : ((160794415409:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 20) (R := (512:ℝ)) (C := ((160794415409:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_15_k7q2; have h25 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 12) (R := (512:ℝ)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_10_k7q2; have h3 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 8) (R := (512:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_6_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < (48:ℝ) := (by norm_num); have hCR : 4 * (576:ℝ) ≤ ((48:ℝ))^2 := (by norm_num); have hC4 : 4 * t ≤ ((48:ℝ))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((143294415409:ℝ)/2500000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 69) (R := ((286579:ℝ)/500)) (C := ((143294415409:ℝ)/2500000000)) (by norm_num) (by linarith) (by norm_num) root_step_22_k7q2; have h2 : ((160794415409:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 20) (R := ((286579:ℝ)/500)) (C := ((160794415409:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_15_k7q2; have h25 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 12) (R := ((286579:ℝ)/500)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_10_k7q2; have h3 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 8) (R := ((286579:ℝ)/500)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_6_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((4937:ℝ)/100) := (by norm_num); have hCR : 4 * ((609339:ℝ)/1000) ≤ (((4937:ℝ)/100))^2 := (by norm_num); have hC4 : 4 * t ≤ (((4937:ℝ)/100))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((143294415409:ℝ)/2500000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 69) (R := (576:ℝ)) (C := ((143294415409:ℝ)/2500000000)) (by norm_num) (by linarith) (by norm_num) root_step_22_k7q2; have h2 : ((191697964257:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 24) (R := (576:ℝ)) (C := ((191697964257:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_16_k7q2; have h25 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 12) (R := (576:ℝ)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_10_k7q2; have h3 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 8) (R := (576:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_6_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < (54:ℝ) := (by norm_num); have hCR : 4 * (729:ℝ) ≤ ((54:ℝ))^2 := (by norm_num); have hC4 : 4 * t ≤ ((54:ℝ))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((143294415409:ℝ)/2500000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 69) (R := ((609339:ℝ)/1000)) (C := ((143294415409:ℝ)/2500000000)) (by norm_num) (by linarith) (by norm_num) root_step_22_k7q2; have h2 : ((191697964257:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 24) (R := ((609339:ℝ)/1000)) (C := ((191697964257:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_16_k7q2; have h25 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 13) (R := ((609339:ℝ)/1000)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_11_k7q2; have h3 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 8) (R := ((609339:ℝ)/1000)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_6_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((7183:ℝ)/125) := (by norm_num); have hCR : 4 * ((412757:ℝ)/500) ≤ (((7183:ℝ)/125))^2 := (by norm_num); have hC4 : 4 * t ≤ (((7183:ℝ)/125))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((143294415409:ℝ)/2500000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 69) (R := (729:ℝ)) (C := ((143294415409:ℝ)/2500000000)) (by norm_num) (by linarith) (by norm_num) root_step_22_k7q2; have h2 : ((191697964257:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 24) (R := (729:ℝ)) (C := ((191697964257:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_16_k7q2; have h25 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 13) (R := (729:ℝ)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_11_k7q2; have h3 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 9) (R := (729:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_7_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < (58:ℝ) := (by norm_num); have hCR : 4 * (841:ℝ) ≤ ((58:ℝ))^2 := (by norm_num); have hC4 : 4 * t ≤ ((58:ℝ))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((14931471803:ℝ)/200000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 88) (R := ((412757:ℝ)/500)) (C := ((14931471803:ℝ)/200000000)) (by norm_num) (by linarith) (by norm_num) root_step_23_k7q2; have h2 : ((191697964257:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 24) (R := ((412757:ℝ)/500)) (C := ((191697964257:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_16_k7q2; have h25 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 13) (R := ((412757:ℝ)/500)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_11_k7q2; have h3 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 9) (R := ((412757:ℝ)/500)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_7_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((1476:ℝ)/25) := (by norm_num); have hCR : 4 * ((435711:ℝ)/500) ≤ (((1476:ℝ)/25))^2 := (by norm_num); have hC4 : 4 * t ≤ (((1476:ℝ)/25))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((14931471803:ℝ)/200000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 88) (R := (841:ℝ)) (C := ((14931471803:ℝ)/200000000)) (by norm_num) (by linarith) (by norm_num) root_step_23_k7q2; have h2 : ((225560907863:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 29) (R := (841:ℝ)) (C := ((225560907863:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_17_k7q2; have h25 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 13) (R := (841:ℝ)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_11_k7q2; have h3 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 9) (R := (841:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_7_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((31623:ℝ)/500) := (by norm_num); have hCR : 4 * (1000:ℝ) ≤ (((31623:ℝ)/500))^2 := (by norm_num); have hC4 : 4 * t ≤ (((31623:ℝ)/500))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((14931471803:ℝ)/200000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 88) (R := ((435711:ℝ)/500)) (C := ((14931471803:ℝ)/200000000)) (by norm_num) (by linarith) (by norm_num) root_step_23_k7q2; have h2 : ((225560907863:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 29) (R := ((435711:ℝ)/500)) (C := ((225560907863:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_17_k7q2; have h25 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 15) (R := ((435711:ℝ)/500)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_12_k7q2; have h3 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 9) (R := ((435711:ℝ)/500)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_7_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < (64:ℝ) := (by norm_num); have hCR : 4 * (1024:ℝ) ≤ ((64:ℝ))^2 := (by norm_num); have hC4 : 4 * t ≤ ((64:ℝ))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((14931471803:ℝ)/200000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 88) (R := (1000:ℝ)) (C := ((14931471803:ℝ)/200000000)) (by norm_num) (by linarith) (by norm_num) root_step_23_k7q2; have h2 : ((225560907863:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 29) (R := (1000:ℝ)) (C := ((225560907863:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_17_k7q2; have h25 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 15) (R := (1000:ℝ)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_12_k7q2; have h3 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 10) (R := (1000:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_8_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < (68:ℝ) := (by norm_num); have hCR : 4 * (1156:ℝ) ≤ ((68:ℝ))^2 := (by norm_num); have hC4 : 4 * t ≤ ((68:ℝ))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((14931471803:ℝ)/200000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 88) (R := (1024:ℝ)) (C := ((14931471803:ℝ)/200000000)) (by norm_num) (by linarith) (by norm_num) root_step_23_k7q2; have h2 : ((225560907863:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 29) (R := (1024:ℝ)) (C := ((225560907863:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_17_k7q2; have h25 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 16) (R := (1024:ℝ)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_13_k7q2; have h3 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 10) (R := (1024:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_8_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((69039:ℝ)/1000) := (by norm_num); have hCR : 4 * ((595789:ℝ)/500) ≤ (((69039:ℝ)/1000))^2 := (by norm_num); have hC4 : 4 * t ≤ (((69039:ℝ)/1000))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((14931471803:ℝ)/200000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 88) (R := (1156:ℝ)) (C := ((14931471803:ℝ)/200000000)) (by norm_num) (by linarith) (by norm_num) root_step_23_k7q2; have h2 : ((130109133439:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 34) (R := (1156:ℝ)) (C := ((130109133439:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_18_k7q2; have h25 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 16) (R := (1156:ℝ)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_13_k7q2; have h3 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 10) (R := (1156:ℝ)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_8_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((14047:ℝ)/200) := (by norm_num); have hCR : 4 * ((616619:ℝ)/500) ≤ (((14047:ℝ)/200))^2 := (by norm_num); have hC4 : 4 * t ≤ (((14047:ℝ)/200))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((14931471803:ℝ)/200000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 88) (R := ((595789:ℝ)/500)) (C := ((14931471803:ℝ)/200000000)) (by norm_num) (by linarith) (by norm_num) root_step_23_k7q2; have h2 : ((130109133439:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 34) (R := ((595789:ℝ)/500)) (C := ((130109133439:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_18_k7q2; have h25 : ((8181471803:ℝ)/625000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 17) (R := ((595789:ℝ)/500)) (C := ((8181471803:ℝ)/625000000)) (by norm_num) (by linarith) (by norm_num) root_step_14_k7q2; have h3 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 10) (R := ((595789:ℝ)/500)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_8_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((36483:ℝ)/500) := (by norm_num); have hCR : 4 * (1331:ℝ) ≤ (((36483:ℝ)/500))^2 := (by norm_num); have hC4 : 4 * t ≤ (((36483:ℝ)/500))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((535327400317:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 115) (R := ((616619:ℝ)/500)) (C := ((535327400317:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_24_k7q2; have h2 : ((130109133439:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 34) (R := ((616619:ℝ)/500)) (C := ((130109133439:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_18_k7q2; have h25 : ((8181471803:ℝ)/625000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 17) (R := ((616619:ℝ)/500)) (C := ((8181471803:ℝ)/625000000)) (by norm_num) (by linarith) (by norm_num) root_step_14_k7q2; have h3 : ((25794415409:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 10) (R := ((616619:ℝ)/500)) (C := ((25794415409:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_8_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((7539:ℝ)/100) := (by norm_num); have hCR : 4 * ((14209:ℝ)/10) ≤ (((7539:ℝ)/100))^2 := (by norm_num); have hC4 : 4 * t ≤ (((7539:ℝ)/100))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have h23 : ((535327400317:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 115) (R := (1331:ℝ)) (C := ((535327400317:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_24_k7q2; have h2 : ((130109133439:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 34) (R := (1331:ℝ)) (C := ((130109133439:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_18_k7q2; have h25 : ((8181471803:ℝ)/625000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 17) (R := (1331:ℝ)) (C := ((8181471803:ℝ)/625000000)) (by norm_num) (by linarith) (by norm_num) root_step_14_k7q2; have h3 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 11) (R := (1331:ℝ)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_9_k7q2; linarith
private theorem rangeC_k7q2 (t : ℝ) (ht : (14209/10 : ℝ) ≤ t) (ht' : t ≤ 53560)
    (hRS : t - 2 * Real.sqrt t < θ t) :
    0.998697 * t ≤ θ t + θ (t ^ ((2:ℝ)/3)) + θ (t ^ ((1:ℝ)/2)) +
        θ (t ^ ((2:ℝ)/5)) + θ (t ^ ((1:ℝ)/3)) := by
  have hcover : (((14209:ℝ)/10) ≤ t ∧ t ≤ ((715609:ℝ)/500)) ∨ (((715609:ℝ)/500) ≤ t ∧ t ≤ (1600:ℝ)) ∨ ((1600:ℝ) ≤ t ∧ t ≤ (1728:ℝ)) ∨ ((1728:ℝ) ≤ t ∧ t ≤ ((357771:ℝ)/200)) ∨ (((357771:ℝ)/200) ≤ t ∧ t ≤ (2000:ℝ)) ∨ ((2000:ℝ) ≤ t ∧ t ≤ (2025:ℝ)) ∨ ((2025:ℝ) ≤ t ∧ t ≤ (2197:ℝ)) ∨ ((2197:ℝ) ≤ t ∧ t ≤ ((2821813:ℝ)/1000)) ∨ (((2821813:ℝ)/1000) ≤ t ∧ t ≤ (3249:ℝ)) ∨ ((3249:ℝ) ≤ t ∧ t ≤ (3375:ℝ)) ∨ ((3375:ℝ) ≤ t ∧ t ≤ (4000:ℝ)) ∨ ((4000:ℝ) ≤ t ∧ t ≤ (4096:ℝ)) ∨ ((4096:ℝ) ≤ t ∧ t ≤ ((1132231:ℝ)/250)) ∨ (((1132231:ℝ)/250) ≤ t ∧ t ≤ (4761:ℝ)) ∨ ((4761:ℝ) ≤ t ∧ t ≤ (4913:ℝ)) ∨ ((4913:ℝ) ≤ t ∧ t ≤ ((6740581:ℝ)/1000)) ∨ (((6740581:ℝ)/1000) ≤ t ∧ t ≤ (7744:ℝ)) ∨ ((7744:ℝ) ≤ t ∧ t ≤ (8000:ℝ)) ∨ ((8000:ℝ) ≤ t ∧ t ≤ ((10119289:ℝ)/1000)) ∨ (((10119289:ℝ)/1000) ≤ t ∧ t ≤ (13225:ℝ)) ∨ ((13225:ℝ) ≤ t ∧ t ≤ ((13584113:ℝ)/1000)) ∨ (((13584113:ℝ)/1000) ≤ t ∧ t ≤ (13824:ℝ)) ∨ ((13824:ℝ) ≤ t ∧ t ≤ (16000:ℝ)) ∨ ((16000:ℝ) ≤ t ∧ t ≤ (16129:ℝ)) ∨ ((16129:ℝ) ≤ t ∧ t ≤ (24389:ℝ)) ∨ ((24389:ℝ) ≤ t ∧ t ≤ ((24529413:ℝ)/1000)) ∨ (((24529413:ℝ)/1000) ≤ t ∧ t ≤ (32000:ℝ)) ∨ ((32000:ℝ) ≤ t ∧ t ≤ (39304:ℝ)) ∨ ((39304:ℝ) ≤ t ∧ t ≤ ((39547837:ℝ)/1000)) ∨ (((39547837:ℝ)/1000) ≤ t ∧ t ≤ (53560:ℝ)) := by
    by_cases hc0 : t ≤ ((715609:ℝ)/500)
    · left; exact ⟨ht, hc0⟩
    · right
      have hge0 : ((715609:ℝ)/500) ≤ t := le_of_not_ge hc0
      by_cases hc1 : t ≤ (1600:ℝ)
      · left; exact ⟨hge0, hc1⟩
      · right
        have hge1 : (1600:ℝ) ≤ t := le_of_not_ge hc1
        by_cases hc2 : t ≤ (1728:ℝ)
        · left; exact ⟨hge1, hc2⟩
        · right
          have hge2 : (1728:ℝ) ≤ t := le_of_not_ge hc2
          by_cases hc3 : t ≤ ((357771:ℝ)/200)
          · left; exact ⟨hge2, hc3⟩
          · right
            have hge3 : ((357771:ℝ)/200) ≤ t := le_of_not_ge hc3
            by_cases hc4 : t ≤ (2000:ℝ)
            · left; exact ⟨hge3, hc4⟩
            · right
              have hge4 : (2000:ℝ) ≤ t := le_of_not_ge hc4
              by_cases hc5 : t ≤ (2025:ℝ)
              · left; exact ⟨hge4, hc5⟩
              · right
                have hge5 : (2025:ℝ) ≤ t := le_of_not_ge hc5
                by_cases hc6 : t ≤ (2197:ℝ)
                · left; exact ⟨hge5, hc6⟩
                · right
                  have hge6 : (2197:ℝ) ≤ t := le_of_not_ge hc6
                  by_cases hc7 : t ≤ ((2821813:ℝ)/1000)
                  · left; exact ⟨hge6, hc7⟩
                  · right
                    have hge7 : ((2821813:ℝ)/1000) ≤ t := le_of_not_ge hc7
                    by_cases hc8 : t ≤ (3249:ℝ)
                    · left; exact ⟨hge7, hc8⟩
                    · right
                      have hge8 : (3249:ℝ) ≤ t := le_of_not_ge hc8
                      by_cases hc9 : t ≤ (3375:ℝ)
                      · left; exact ⟨hge8, hc9⟩
                      · right
                        have hge9 : (3375:ℝ) ≤ t := le_of_not_ge hc9
                        by_cases hc10 : t ≤ (4000:ℝ)
                        · left; exact ⟨hge9, hc10⟩
                        · right
                          have hge10 : (4000:ℝ) ≤ t := le_of_not_ge hc10
                          by_cases hc11 : t ≤ (4096:ℝ)
                          · left; exact ⟨hge10, hc11⟩
                          · right
                            have hge11 : (4096:ℝ) ≤ t := le_of_not_ge hc11
                            by_cases hc12 : t ≤ ((1132231:ℝ)/250)
                            · left; exact ⟨hge11, hc12⟩
                            · right
                              have hge12 : ((1132231:ℝ)/250) ≤ t := le_of_not_ge hc12
                              by_cases hc13 : t ≤ (4761:ℝ)
                              · left; exact ⟨hge12, hc13⟩
                              · right
                                have hge13 : (4761:ℝ) ≤ t := le_of_not_ge hc13
                                by_cases hc14 : t ≤ (4913:ℝ)
                                · left; exact ⟨hge13, hc14⟩
                                · right
                                  have hge14 : (4913:ℝ) ≤ t := le_of_not_ge hc14
                                  by_cases hc15 : t ≤ ((6740581:ℝ)/1000)
                                  · left; exact ⟨hge14, hc15⟩
                                  · right
                                    have hge15 : ((6740581:ℝ)/1000) ≤ t := le_of_not_ge hc15
                                    by_cases hc16 : t ≤ (7744:ℝ)
                                    · left; exact ⟨hge15, hc16⟩
                                    · right
                                      have hge16 : (7744:ℝ) ≤ t := le_of_not_ge hc16
                                      by_cases hc17 : t ≤ (8000:ℝ)
                                      · left; exact ⟨hge16, hc17⟩
                                      · right
                                        have hge17 : (8000:ℝ) ≤ t := le_of_not_ge hc17
                                        by_cases hc18 : t ≤ ((10119289:ℝ)/1000)
                                        · left; exact ⟨hge17, hc18⟩
                                        · right
                                          have hge18 : ((10119289:ℝ)/1000) ≤ t := le_of_not_ge hc18
                                          by_cases hc19 : t ≤ (13225:ℝ)
                                          · left; exact ⟨hge18, hc19⟩
                                          · right
                                            have hge19 : (13225:ℝ) ≤ t := le_of_not_ge hc19
                                            by_cases hc20 : t ≤ ((13584113:ℝ)/1000)
                                            · left; exact ⟨hge19, hc20⟩
                                            · right
                                              have hge20 : ((13584113:ℝ)/1000) ≤ t := le_of_not_ge hc20
                                              by_cases hc21 : t ≤ (13824:ℝ)
                                              · left; exact ⟨hge20, hc21⟩
                                              · right
                                                have hge21 : (13824:ℝ) ≤ t := le_of_not_ge hc21
                                                by_cases hc22 : t ≤ (16000:ℝ)
                                                · left; exact ⟨hge21, hc22⟩
                                                · right
                                                  have hge22 : (16000:ℝ) ≤ t := le_of_not_ge hc22
                                                  by_cases hc23 : t ≤ (16129:ℝ)
                                                  · left; exact ⟨hge22, hc23⟩
                                                  · right
                                                    have hge23 : (16129:ℝ) ≤ t := le_of_not_ge hc23
                                                    by_cases hc24 : t ≤ (24389:ℝ)
                                                    · left; exact ⟨hge23, hc24⟩
                                                    · right
                                                      have hge24 : (24389:ℝ) ≤ t := le_of_not_ge hc24
                                                      by_cases hc25 : t ≤ ((24529413:ℝ)/1000)
                                                      · left; exact ⟨hge24, hc25⟩
                                                      · right
                                                        have hge25 : ((24529413:ℝ)/1000) ≤ t := le_of_not_ge hc25
                                                        by_cases hc26 : t ≤ (32000:ℝ)
                                                        · left; exact ⟨hge25, hc26⟩
                                                        · right
                                                          have hge26 : (32000:ℝ) ≤ t := le_of_not_ge hc26
                                                          by_cases hc27 : t ≤ (39304:ℝ)
                                                          · left; exact ⟨hge26, hc27⟩
                                                          · right
                                                            have hge27 : (39304:ℝ) ≤ t := le_of_not_ge hc27
                                                            by_cases hc28 : t ≤ ((39547837:ℝ)/1000)
                                                            · left; exact ⟨hge27, hc28⟩
                                                            · right
                                                              have hge28 : ((39547837:ℝ)/1000) ≤ t := le_of_not_ge hc28
                                                              exact ⟨hge28, ht'⟩
  rcases hcover with ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩ | ⟨hge,hle⟩
  · have hmain := hRS; have hCpos : (0:ℝ) < ((75663:ℝ)/1000) := (by norm_num); have hCR : 4 * ((715609:ℝ)/500) ≤ (((75663:ℝ)/1000))^2 := (by norm_num); have hC4 : 4 * t ≤ (((75663:ℝ)/1000))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : (((715609:ℝ)/500):ℝ) ≤ 53560); have h23 : ((535327400317:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 115) (R := ((14209:ℝ)/10)) (C := ((535327400317:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_24_k7q2; have h2 : ((130109133439:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 34) (R := ((14209:ℝ)/10)) (C := ((130109133439:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_18_k7q2; have h25 : ((8181471803:ℝ)/625000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 17) (R := ((14209:ℝ)/10)) (C := ((8181471803:ℝ)/625000000)) (by norm_num) (by linarith) (by norm_num) root_step_14_k7q2; have h3 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 11) (R := ((14209:ℝ)/10)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_9_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < (80:ℝ) := (by norm_num); have hCR : 4 * (1600:ℝ) ≤ ((80:ℝ))^2 := (by norm_num); have hC4 : 4 * t ≤ ((80:ℝ))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : ((1600:ℝ):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := ((715609:ℝ)/500)) (t := ((715609:ℝ)/500)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((65083:ℝ)/1000000) * 100 / 82) ^ 3 * (1600:ℝ) ≤ 1 := (by norm_num); have h23 : ((65083:ℝ)/1000000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h2 : ((130109133439:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 34) (R := ((715609:ℝ)/500)) (C := ((130109133439:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_18_k7q2; have h25 : ((8181471803:ℝ)/625000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 17) (R := ((715609:ℝ)/500)) (C := ((8181471803:ℝ)/625000000)) (by norm_num) (by linarith) (by norm_num) root_step_14_k7q2; have h3 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 11) (R := ((715609:ℝ)/500)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_9_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((83139:ℝ)/1000) := (by norm_num); have hCR : 4 * (1728:ℝ) ≤ (((83139:ℝ)/1000))^2 := (by norm_num); have hC4 : 4 * t ≤ (((83139:ℝ)/1000))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : ((1728:ℝ):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := (1600:ℝ)) (t := (1600:ℝ)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((65083:ℝ)/1000000) * 100 / 82) ^ 3 * (1728:ℝ) ≤ 1 := (by norm_num); have h23 : ((65083:ℝ)/1000000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h2 : ((296246189833:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 40) (R := (1600:ℝ)) (C := ((296246189833:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_19_k7q2; have h25 : ((8181471803:ℝ)/625000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 17) (R := (1600:ℝ)) (C := ((8181471803:ℝ)/625000000)) (by norm_num) (by linarith) (by norm_num) root_step_14_k7q2; have h3 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 11) (R := (1600:ℝ)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_9_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((8459:ℝ)/100) := (by norm_num); have hCR : 4 * ((357771:ℝ)/200) ≤ (((8459:ℝ)/100))^2 := (by norm_num); have hC4 : 4 * t ≤ (((8459:ℝ)/100))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : (((357771:ℝ)/200):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := (1728:ℝ)) (t := (1728:ℝ)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((65083:ℝ)/1000000) * 100 / 82) ^ 3 * ((357771:ℝ)/200) ≤ 1 := (by norm_num); have h23 : ((65083:ℝ)/1000000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h2 : ((296246189833:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 40) (R := (1728:ℝ)) (C := ((296246189833:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_19_k7q2; have h25 : ((8181471803:ℝ)/625000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 17) (R := (1728:ℝ)) (C := ((8181471803:ℝ)/625000000)) (by norm_num) (by linarith) (by norm_num) root_step_14_k7q2; have h3 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 12) (R := (1728:ℝ)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_10_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((89443:ℝ)/1000) := (by norm_num); have hCR : 4 * (2000:ℝ) ≤ (((89443:ℝ)/1000))^2 := (by norm_num); have hC4 : 4 * t ≤ (((89443:ℝ)/1000))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : ((2000:ℝ):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := ((357771:ℝ)/200)) (t := ((357771:ℝ)/200)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((65083:ℝ)/1000000) * 100 / 82) ^ 3 * (2000:ℝ) ≤ 1 := (by norm_num); have h23 : ((65083:ℝ)/1000000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h2 : ((296246189833:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 40) (R := ((357771:ℝ)/200)) (C := ((296246189833:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_19_k7q2; have h25 : ((160794415409:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 20) (R := ((357771:ℝ)/200)) (C := ((160794415409:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_15_k7q2; have h3 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 12) (R := ((357771:ℝ)/200)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_10_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < (90:ℝ) := (by norm_num); have hCR : 4 * (2025:ℝ) ≤ ((90:ℝ))^2 := (by norm_num); have hC4 : 4 * t ≤ ((90:ℝ))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : ((2025:ℝ):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := (2000:ℝ)) (t := (2000:ℝ)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((6457:ℝ)/125000) * 100 / 82) ^ 3 * (2025:ℝ) ≤ 1 := (by norm_num); have h23 : ((6457:ℝ)/125000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h2 : ((296246189833:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 40) (R := (2000:ℝ)) (C := ((296246189833:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_19_k7q2; have h25 : ((160794415409:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 20) (R := (2000:ℝ)) (C := ((160794415409:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_15_k7q2; have h3 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 12) (R := (2000:ℝ)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_10_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((18749:ℝ)/200) := (by norm_num); have hCR : 4 * (2197:ℝ) ≤ (((18749:ℝ)/200))^2 := (by norm_num); have hC4 : 4 * t ≤ (((18749:ℝ)/200))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : ((2197:ℝ):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := (2025:ℝ)) (t := (2025:ℝ)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((6457:ℝ)/125000) * 100 / 82) ^ 3 * (2197:ℝ) ≤ 1 := (by norm_num); have h23 : ((6457:ℝ)/125000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h2 : ((371012682287:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 45) (R := (2025:ℝ)) (C := ((371012682287:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_20_k7q2; have h25 : ((160794415409:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 20) (R := (2025:ℝ)) (C := ((160794415409:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_15_k7q2; have h3 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 12) (R := (2025:ℝ)) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_10_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((53121:ℝ)/500) := (by norm_num); have hCR : 4 * ((2821813:ℝ)/1000) ≤ (((53121:ℝ)/500))^2 := (by norm_num); have hC4 : 4 * t ≤ (((53121:ℝ)/500))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : (((2821813:ℝ)/1000):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := (2197:ℝ)) (t := (2197:ℝ)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((6457:ℝ)/125000) * 100 / 82) ^ 3 * ((2821813:ℝ)/1000) ≤ 1 := (by norm_num); have h23 : ((6457:ℝ)/125000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h2 : ((371012682287:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 45) (R := (2197:ℝ)) (C := ((371012682287:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_20_k7q2; have h25 : ((160794415409:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 20) (R := (2197:ℝ)) (C := ((160794415409:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_15_k7q2; have h3 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 13) (R := (2197:ℝ)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_11_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < (114:ℝ) := (by norm_num); have hCR : 4 * (3249:ℝ) ≤ ((114:ℝ))^2 := (by norm_num); have hC4 : 4 * t ≤ ((114:ℝ))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : ((3249:ℝ):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := ((2821813:ℝ)/1000)) (t := ((2821813:ℝ)/1000)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((6457:ℝ)/125000) * 100 / 82) ^ 3 * (3249:ℝ) ≤ 1 := (by norm_num); have h23 : ((6457:ℝ)/125000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h2 : ((371012682287:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 45) (R := ((2821813:ℝ)/1000)) (C := ((371012682287:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_20_k7q2; have h25 : ((191697964257:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 24) (R := ((2821813:ℝ)/1000)) (C := ((191697964257:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_16_k7q2; have h3 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 13) (R := ((2821813:ℝ)/1000)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_11_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((11619:ℝ)/100) := (by norm_num); have hCR : 4 * (3375:ℝ) ≤ (((11619:ℝ)/100))^2 := (by norm_num); have hC4 : 4 * t ≤ (((11619:ℝ)/100))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : ((3375:ℝ):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := (3249:ℝ)) (t := (3249:ℝ)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((6457:ℝ)/125000) * 100 / 82) ^ 3 * (3375:ℝ) ≤ 1 := (by norm_num); have h23 : ((6457:ℝ)/125000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h2 : ((448956836377:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 57) (R := (3249:ℝ)) (C := ((448956836377:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_21_k7q2; have h25 : ((191697964257:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 24) (R := (3249:ℝ)) (C := ((191697964257:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_16_k7q2; have h3 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 13) (R := (3249:ℝ)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_11_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((31623:ℝ)/250) := (by norm_num); have hCR : 4 * (4000:ℝ) ≤ (((31623:ℝ)/250))^2 := (by norm_num); have hC4 : 4 * t ≤ (((31623:ℝ)/250))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : ((4000:ℝ):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := (3375:ℝ)) (t := (3375:ℝ)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((6457:ℝ)/125000) * 100 / 82) ^ 3 * (4000:ℝ) ≤ 1 := (by norm_num); have h23 : ((6457:ℝ)/125000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h2 : ((448956836377:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 57) (R := (3375:ℝ)) (C := ((448956836377:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_21_k7q2; have h25 : ((191697964257:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 24) (R := (3375:ℝ)) (C := ((191697964257:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_16_k7q2; have h3 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 15) (R := (3375:ℝ)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_12_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < (128:ℝ) := (by norm_num); have hCR : 4 * (4096:ℝ) ≤ ((128:ℝ))^2 := (by norm_num); have hC4 : 4 * t ≤ ((128:ℝ))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : ((4096:ℝ):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := (4000:ℝ)) (t := (4000:ℝ)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((41:ℝ)/1000) * 100 / 82) ^ 3 * (4096:ℝ) ≤ 1 := (by norm_num); have h23 : ((41:ℝ)/1000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h2 : ((448956836377:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 57) (R := (4000:ℝ)) (C := ((448956836377:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_21_k7q2; have h25 : ((191697964257:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 24) (R := (4000:ℝ)) (C := ((191697964257:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_16_k7q2; have h3 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 15) (R := (4000:ℝ)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_12_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((26919:ℝ)/200) := (by norm_num); have hCR : 4 * ((1132231:ℝ)/250) ≤ (((26919:ℝ)/200))^2 := (by norm_num); have hC4 : 4 * t ≤ (((26919:ℝ)/200))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : (((1132231:ℝ)/250):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := (4096:ℝ)) (t := (4096:ℝ)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((41:ℝ)/1000) * 100 / 82) ^ 3 * ((1132231:ℝ)/250) ≤ 1 := (by norm_num); have h23 : ((41:ℝ)/1000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h2 : ((448956836377:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 57) (R := (4096:ℝ)) (C := ((448956836377:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_21_k7q2; have h25 : ((191697964257:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 24) (R := (4096:ℝ)) (C := ((191697964257:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_16_k7q2; have h3 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 16) (R := (4096:ℝ)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_13_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < (138:ℝ) := (by norm_num); have hCR : 4 * (4761:ℝ) ≤ ((138:ℝ))^2 := (by norm_num); have hC4 : 4 * t ≤ ((138:ℝ))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : ((4761:ℝ):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := ((1132231:ℝ)/250)) (t := ((1132231:ℝ)/250)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((41:ℝ)/1000) * 100 / 82) ^ 3 * (4761:ℝ) ≤ 1 := (by norm_num); have h23 : ((41:ℝ)/1000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h2 : ((448956836377:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 57) (R := ((1132231:ℝ)/250)) (C := ((448956836377:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_21_k7q2; have h25 : ((225560907863:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 29) (R := ((1132231:ℝ)/250)) (C := ((225560907863:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_17_k7q2; have h3 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 16) (R := ((1132231:ℝ)/250)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_13_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((70093:ℝ)/500) := (by norm_num); have hCR : 4 * (4913:ℝ) ≤ (((70093:ℝ)/500))^2 := (by norm_num); have hC4 : 4 * t ≤ (((70093:ℝ)/500))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : ((4913:ℝ):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := (4761:ℝ)) (t := (4761:ℝ)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((41:ℝ)/1000) * 100 / 82) ^ 3 * (4913:ℝ) ≤ 1 := (by norm_num); have h23 : ((41:ℝ)/1000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h2 : ((143294415409:ℝ)/2500000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 69) (R := (4761:ℝ)) (C := ((143294415409:ℝ)/2500000000)) (by norm_num) (by linarith) (by norm_num) root_step_22_k7q2; have h25 : ((225560907863:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 29) (R := (4761:ℝ)) (C := ((225560907863:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_17_k7q2; have h3 : ((102383246227:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 16) (R := (4761:ℝ)) (C := ((102383246227:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_13_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((164203:ℝ)/1000) := (by norm_num); have hCR : 4 * ((6740581:ℝ)/1000) ≤ (((164203:ℝ)/1000))^2 := (by norm_num); have hC4 : 4 * t ≤ (((164203:ℝ)/1000))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : (((6740581:ℝ)/1000):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := (4913:ℝ)) (t := (4913:ℝ)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((41:ℝ)/1000) * 100 / 82) ^ 3 * ((6740581:ℝ)/1000) ≤ 1 := (by norm_num); have h23 : ((41:ℝ)/1000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h2 : ((143294415409:ℝ)/2500000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 69) (R := (4913:ℝ)) (C := ((143294415409:ℝ)/2500000000)) (by norm_num) (by linarith) (by norm_num) root_step_22_k7q2; have h25 : ((225560907863:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 29) (R := (4913:ℝ)) (C := ((225560907863:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_17_k7q2; have h3 : ((8181471803:ℝ)/625000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 17) (R := (4913:ℝ)) (C := ((8181471803:ℝ)/625000000)) (by norm_num) (by linarith) (by norm_num) root_step_14_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < (176:ℝ) := (by norm_num); have hCR : 4 * (7744:ℝ) ≤ ((176:ℝ))^2 := (by norm_num); have hC4 : 4 * t ≤ ((176:ℝ))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : ((7744:ℝ):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := ((6740581:ℝ)/1000)) (t := ((6740581:ℝ)/1000)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((41:ℝ)/1000) * 100 / 82) ^ 3 * (7744:ℝ) ≤ 1 := (by norm_num); have h23 : ((41:ℝ)/1000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h2 : ((143294415409:ℝ)/2500000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 69) (R := ((6740581:ℝ)/1000)) (C := ((143294415409:ℝ)/2500000000)) (by norm_num) (by linarith) (by norm_num) root_step_22_k7q2; have h25 : ((130109133439:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 34) (R := ((6740581:ℝ)/1000)) (C := ((130109133439:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_18_k7q2; have h3 : ((8181471803:ℝ)/625000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 17) (R := ((6740581:ℝ)/1000)) (C := ((8181471803:ℝ)/625000000)) (by norm_num) (by linarith) (by norm_num) root_step_14_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((89443:ℝ)/500) := (by norm_num); have hCR : 4 * (8000:ℝ) ≤ (((89443:ℝ)/500))^2 := (by norm_num); have hC4 : 4 * t ≤ (((89443:ℝ)/500))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : ((8000:ℝ):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := (7744:ℝ)) (t := (7744:ℝ)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((41:ℝ)/1000) * 100 / 82) ^ 3 * (8000:ℝ) ≤ 1 := (by norm_num); have h23 : ((41:ℝ)/1000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h2 : ((14931471803:ℝ)/200000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 88) (R := (7744:ℝ)) (C := ((14931471803:ℝ)/200000000)) (by norm_num) (by linarith) (by norm_num) root_step_23_k7q2; have h25 : ((130109133439:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 34) (R := (7744:ℝ)) (C := ((130109133439:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_18_k7q2; have h3 : ((8181471803:ℝ)/625000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 17) (R := (7744:ℝ)) (C := ((8181471803:ℝ)/625000000)) (by norm_num) (by linarith) (by norm_num) root_step_14_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((20119:ℝ)/100) := (by norm_num); have hCR : 4 * ((10119289:ℝ)/1000) ≤ (((20119:ℝ)/100))^2 := (by norm_num); have hC4 : 4 * t ≤ (((20119:ℝ)/100))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : (((10119289:ℝ)/1000):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := (8000:ℝ)) (t := (8000:ℝ)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((32541:ℝ)/1000000) * 100 / 82) ^ 3 * ((10119289:ℝ)/1000) ≤ 1 := (by norm_num); have h23 : ((32541:ℝ)/1000000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h2 : ((14931471803:ℝ)/200000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 88) (R := (8000:ℝ)) (C := ((14931471803:ℝ)/200000000)) (by norm_num) (by linarith) (by norm_num) root_step_23_k7q2; have h25 : ((130109133439:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 34) (R := (8000:ℝ)) (C := ((130109133439:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_18_k7q2; have h3 : ((160794415409:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 20) (R := (8000:ℝ)) (C := ((160794415409:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_15_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < (230:ℝ) := (by norm_num); have hCR : 4 * (13225:ℝ) ≤ ((230:ℝ))^2 := (by norm_num); have hC4 : 4 * t ≤ ((230:ℝ))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : ((13225:ℝ):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := ((10119289:ℝ)/1000)) (t := ((10119289:ℝ)/1000)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((32541:ℝ)/1000000) * 100 / 82) ^ 3 * (13225:ℝ) ≤ 1 := (by norm_num); have h23 : ((32541:ℝ)/1000000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h2 : ((14931471803:ℝ)/200000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 88) (R := ((10119289:ℝ)/1000)) (C := ((14931471803:ℝ)/200000000)) (by norm_num) (by linarith) (by norm_num) root_step_23_k7q2; have h25 : ((296246189833:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 40) (R := ((10119289:ℝ)/1000)) (C := ((296246189833:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_19_k7q2; have h3 : ((160794415409:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 20) (R := ((10119289:ℝ)/1000)) (C := ((160794415409:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_15_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((116551:ℝ)/500) := (by norm_num); have hCR : 4 * ((13584113:ℝ)/1000) ≤ (((116551:ℝ)/500))^2 := (by norm_num); have hC4 : 4 * t ≤ (((116551:ℝ)/500))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : (((13584113:ℝ)/1000):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := (13225:ℝ)) (t := (13225:ℝ)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((32541:ℝ)/1000000) * 100 / 82) ^ 3 * ((13584113:ℝ)/1000) ≤ 1 := (by norm_num); have h23 : ((32541:ℝ)/1000000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h2 : ((535327400317:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 115) (R := (13225:ℝ)) (C := ((535327400317:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_24_k7q2; have h25 : ((296246189833:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 40) (R := (13225:ℝ)) (C := ((296246189833:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_19_k7q2; have h3 : ((160794415409:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 20) (R := (13225:ℝ)) (C := ((160794415409:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_15_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((29394:ℝ)/125) := (by norm_num); have hCR : 4 * (13824:ℝ) ≤ (((29394:ℝ)/125))^2 := (by norm_num); have hC4 : 4 * t ≤ (((29394:ℝ)/125))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : ((13824:ℝ):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := ((13584113:ℝ)/1000)) (t := ((13584113:ℝ)/1000)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((32541:ℝ)/1000000) * 100 / 82) ^ 3 * (13824:ℝ) ≤ 1 := (by norm_num); have h23 : ((32541:ℝ)/1000000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h2 : ((535327400317:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 115) (R := ((13584113:ℝ)/1000)) (C := ((535327400317:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_24_k7q2; have h25 : ((371012682287:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 45) (R := ((13584113:ℝ)/1000)) (C := ((371012682287:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_20_k7q2; have h3 : ((160794415409:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 20) (R := ((13584113:ℝ)/1000)) (C := ((160794415409:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_15_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((252983:ℝ)/1000) := (by norm_num); have hCR : 4 * (16000:ℝ) ≤ (((252983:ℝ)/1000))^2 := (by norm_num); have hC4 : 4 * t ≤ (((252983:ℝ)/1000))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : ((16000:ℝ):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := (13824:ℝ)) (t := (13824:ℝ)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((32541:ℝ)/1000000) * 100 / 82) ^ 3 * (16000:ℝ) ≤ 1 := (by norm_num); have h23 : ((32541:ℝ)/1000000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h2 : ((535327400317:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 115) (R := (13824:ℝ)) (C := ((535327400317:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_24_k7q2; have h25 : ((371012682287:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 45) (R := (13824:ℝ)) (C := ((371012682287:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_20_k7q2; have h3 : ((191697964257:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 24) (R := (13824:ℝ)) (C := ((191697964257:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_16_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < (254:ℝ) := (by norm_num); have hCR : 4 * (16129:ℝ) ≤ ((254:ℝ))^2 := (by norm_num); have hC4 : 4 * t ≤ ((254:ℝ))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : ((16129:ℝ):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := (16000:ℝ)) (t := (16000:ℝ)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((6457:ℝ)/250000) * 100 / 82) ^ 3 * (16129:ℝ) ≤ 1 := (by norm_num); have h23 : ((6457:ℝ)/250000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h2 : ((535327400317:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 115) (R := (16000:ℝ)) (C := ((535327400317:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_24_k7q2; have h25 : ((371012682287:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 45) (R := (16000:ℝ)) (C := ((371012682287:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_20_k7q2; have h3 : ((191697964257:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 24) (R := (16000:ℝ)) (C := ((191697964257:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_16_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((15617:ℝ)/50) := (by norm_num); have hCR : 4 * (24389:ℝ) ≤ (((15617:ℝ)/50))^2 := (by norm_num); have hC4 : 4 * t ≤ (((15617:ℝ)/50))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : ((24389:ℝ):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := (16129:ℝ)) (t := (16129:ℝ)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((6457:ℝ)/250000) * 100 / 82) ^ 3 * (24389:ℝ) ≤ 1 := (by norm_num); have h23 : ((6457:ℝ)/250000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h127 : (127:ℝ) ≤ t ^ ((1:ℝ)/2) := (by rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) ht0]; norm_num; linarith); have hsqB2 : t ≤ ((1420.9:ℝ))^2 := (by linarith [htB]); have hupper : t ^ ((1:ℝ)/2) ≤ 1420.9 := (by rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; linarith); have hpow : (((4583:ℝ)/1000000) * 100 / 82) ^ 2 * (24389:ℝ) ≤ 1 := (by norm_num); have h2 : ((4583:ℝ)/1000000) * t ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h25 : ((371012682287:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 45) (R := (16129:ℝ)) (C := ((371012682287:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_20_k7q2; have h3 : ((191697964257:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 24) (R := (16129:ℝ)) (C := ((191697964257:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_16_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((156619:ℝ)/500) := (by norm_num); have hCR : 4 * ((24529413:ℝ)/1000) ≤ (((156619:ℝ)/500))^2 := (by norm_num); have hC4 : 4 * t ≤ (((156619:ℝ)/500))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : (((24529413:ℝ)/1000):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := (24389:ℝ)) (t := (24389:ℝ)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((6457:ℝ)/250000) * 100 / 82) ^ 3 * ((24529413:ℝ)/1000) ≤ 1 := (by norm_num); have h23 : ((6457:ℝ)/250000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h127 : (127:ℝ) ≤ t ^ ((1:ℝ)/2) := (by rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) ht0]; norm_num; linarith); have hsqB2 : t ≤ ((1420.9:ℝ))^2 := (by linarith [htB]); have hupper : t ^ ((1:ℝ)/2) ≤ 1420.9 := (by rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; linarith); have hpow : (((4583:ℝ)/1000000) * 100 / 82) ^ 2 * ((24529413:ℝ)/1000) ≤ 1 := (by norm_num); have h2 : ((4583:ℝ)/1000000) * t ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h25 : ((371012682287:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 45) (R := (24389:ℝ)) (C := ((371012682287:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_20_k7q2; have h3 : ((225560907863:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 29) (R := (24389:ℝ)) (C := ((225560907863:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_17_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((357771:ℝ)/1000) := (by norm_num); have hCR : 4 * (32000:ℝ) ≤ (((357771:ℝ)/1000))^2 := (by norm_num); have hC4 : 4 * t ≤ (((357771:ℝ)/1000))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : ((32000:ℝ):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := ((24529413:ℝ)/1000)) (t := ((24529413:ℝ)/1000)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((6457:ℝ)/250000) * 100 / 82) ^ 3 * (32000:ℝ) ≤ 1 := (by norm_num); have h23 : ((6457:ℝ)/250000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h127 : (127:ℝ) ≤ t ^ ((1:ℝ)/2) := (by rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) ht0]; norm_num; linarith); have hsqB2 : t ≤ ((1420.9:ℝ))^2 := (by linarith [htB]); have hupper : t ^ ((1:ℝ)/2) ≤ 1420.9 := (by rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; linarith); have hpow : (((4583:ℝ)/1000000) * 100 / 82) ^ 2 * (32000:ℝ) ≤ 1 := (by norm_num); have h2 : ((4583:ℝ)/1000000) * t ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h25 : ((448956836377:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 57) (R := ((24529413:ℝ)/1000)) (C := ((448956836377:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_21_k7q2; have h3 : ((225560907863:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 29) (R := ((24529413:ℝ)/1000)) (C := ((225560907863:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_17_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((79301:ℝ)/200) := (by norm_num); have hCR : 4 * (39304:ℝ) ≤ (((79301:ℝ)/200))^2 := (by norm_num); have hC4 : 4 * t ≤ (((79301:ℝ)/200))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : ((39304:ℝ):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := (32000:ℝ)) (t := (32000:ℝ)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((21753:ℝ)/1000000) * 100 / 82) ^ 3 * (39304:ℝ) ≤ 1 := (by norm_num); have h23 : ((21753:ℝ)/1000000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h127 : (127:ℝ) ≤ t ^ ((1:ℝ)/2) := (by rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) ht0]; norm_num; linarith); have hsqB2 : t ≤ ((1420.9:ℝ))^2 := (by linarith [htB]); have hupper : t ^ ((1:ℝ)/2) ≤ 1420.9 := (by rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; linarith); have hpow : (((3543:ℝ)/1000000) * 100 / 82) ^ 2 * (39304:ℝ) ≤ 1 := (by norm_num); have h2 : ((3543:ℝ)/1000000) * t ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h25 : ((448956836377:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 57) (R := (32000:ℝ)) (C := ((448956836377:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_21_k7q2; have h3 : ((225560907863:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 29) (R := (32000:ℝ)) (C := ((225560907863:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_17_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((397733:ℝ)/1000) := (by norm_num); have hCR : 4 * ((39547837:ℝ)/1000) ≤ (((397733:ℝ)/1000))^2 := (by norm_num); have hC4 : 4 * t ≤ (((397733:ℝ)/1000))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : (((39547837:ℝ)/1000):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := (39304:ℝ)) (t := (39304:ℝ)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((21753:ℝ)/1000000) * 100 / 82) ^ 3 * ((39547837:ℝ)/1000) ≤ 1 := (by norm_num); have h23 : ((21753:ℝ)/1000000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h127 : (127:ℝ) ≤ t ^ ((1:ℝ)/2) := (by rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) ht0]; norm_num; linarith); have hsqB2 : t ≤ ((1420.9:ℝ))^2 := (by linarith [htB]); have hupper : t ^ ((1:ℝ)/2) ≤ 1420.9 := (by rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; linarith); have hpow : (((3543:ℝ)/1000000) * 100 / 82) ^ 2 * ((39547837:ℝ)/1000) ≤ 1 := (by norm_num); have h2 : ((3543:ℝ)/1000000) * t ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h25 : ((448956836377:ℝ)/10000000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 57) (R := (39304:ℝ)) (C := ((448956836377:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_21_k7q2; have h3 : ((130109133439:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 34) (R := (39304:ℝ)) (C := ((130109133439:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_18_k7q2; linarith
  · have hmain := hRS; have hCpos : (0:ℝ) < ((462861:ℝ)/1000) := (by norm_num); have hCR : 4 * (53560:ℝ) ≤ (((462861:ℝ)/1000))^2 := (by norm_num); have hC4 : 4 * t ≤ (((462861:ℝ)/1000))^2 := (by linarith [hle, hCR]); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; have ht0 : (0:ℝ) ≤ t := (by linarith); have htB : t ≤ 53560 := le_trans hle (by norm_num : ((53560:ℝ):ℝ) ≤ 53560); have h127 : (127:ℝ) ≤ t ^ ((2:ℝ)/3) := le_trans (le_rpow_two_thirds_k7q2 (T := 127) (R := ((39547837:ℝ)/1000)) (t := ((39547837:ℝ)/1000)) (by norm_num) le_rfl (by norm_num)) (Real.rpow_le_rpow (by norm_num) hge (by norm_num)); have hsqB : t^2 ≤ (53560:ℝ)^2 := pow_le_pow_left₀ ht0 htB 2; have hBcubic : (53560:ℝ)^2 ≤ (1420.9:ℝ)^3 := (by norm_num); have hupper : t ^ ((2:ℝ)/3) ≤ 1420.9 := rpow_two_thirds_le_k7q2 ht0 (by norm_num) (by linarith [hsqB, hBcubic]); have hpow : (((21753:ℝ)/1000000) * 100 / 82) ^ 3 * (53560:ℝ) ≤ 1 := (by norm_num); have h23 : ((21753:ℝ)/1000000) * t ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h127 : (127:ℝ) ≤ t ^ ((1:ℝ)/2) := (by rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) ht0]; norm_num; linarith); have hsqB2 : t ≤ ((1420.9:ℝ))^2 := (by linarith [htB]); have hupper : t ^ ((1:ℝ)/2) ≤ 1420.9 := (by rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; linarith); have hpow : (((3543:ℝ)/1000000) * 100 / 82) ^ 2 * (53560:ℝ) ≤ 1 := (by norm_num); have h2 : ((3543:ℝ)/1000000) * t ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_lin_k7q2 ht0 hle (by norm_num) hpow h127 hupper; have h25 : ((143294415409:ℝ)/2500000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 69) (R := ((39547837:ℝ)/1000)) (C := ((143294415409:ℝ)/2500000000)) (by norm_num) (by linarith) (by norm_num) root_step_22_k7q2; have h3 : ((130109133439:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 34) (R := ((39547837:ℝ)/1000)) (C := ((130109133439:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_18_k7q2; linarith
private theorem rangeG_k7q2 (t : ℝ) (ht : 53560 ≤ t) (ht' : t ≤ 53693)
    (hRS : t - 2 * Real.sqrt t < θ t) :
    0.998697 * t ≤ θ t + θ (t ^ ((2:ℝ)/3)) + θ (t ^ ((1:ℝ)/2)) +
        θ (t ^ ((2:ℝ)/5)) + θ (t ^ ((1:ℝ)/3)) := by
  · have hmain := hRS; have h1310 : (1310:ℝ) - 2 * Real.sqrt 1310 < θ (1310:ℝ) := rs62_thm19_small_S76 1310 (by norm_num) (by norm_num); have hsq1310 : 2 * Real.sqrt (1310:ℝ) ≤ 80 := two_mul_sqrt_le_k7q2 (by norm_num) (by norm_num); have hth1310 : (1230:ℝ) ≤ θ (1310:ℝ) := (by linarith); have ht0 : (0:ℝ) ≤ t := (by linarith); have hsq_ge1310 : (1310:ℝ)^3 ≤ t^2 := (by have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 53560) ht 2; norm_num at hp ⊢; nlinarith); have hge1310 : (1310:ℝ) ≤ t ^ ((2:ℝ)/3) := le_rpow_two_thirds_k7q2 (T := 1310) (R := t) (t := t) ht0 le_rfl hsq_ge1310; have h23 : (1230:ℝ) ≤ θ (t ^ ((2:ℝ)/3)) := le_trans hth1310 (theta_mono hge1310); have h2 : ((535327400317:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 115) (R := (53560:ℝ)) (C := ((535327400317:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_24_k7q2; have h25 : ((143294415409:ℝ)/2500000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 69) (R := (53560:ℝ)) (C := ((143294415409:ℝ)/2500000000)) (by norm_num) (by linarith) (by norm_num) root_step_22_k7q2; have h3 : ((130109133439:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 34) (R := (53560:ℝ)) (C := ((130109133439:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_18_k7q2; have hCpos : (0:ℝ) < 500 := (by norm_num); have hC4 : 4 * t ≤ (500:ℝ)^2 := (by nlinarith [ht']); have hsq := two_mul_sqrt_le_k7q2 hCpos hC4; linarith
private theorem rangeT_k7q2 (t : ℝ) (ht : (14209/10 : ℝ) ≤ t) (ht' : t ≤ 1423) :
    0.998697 * t ≤ θ t + θ (t ^ ((2:ℝ)/3)) + θ (t ^ ((1:ℝ)/2)) +
        θ (t ^ ((2:ℝ)/5)) + θ (t ^ ((1:ℝ)/3)) := by
  · have ht0 : (0:ℝ) ≤ t := (by linarith); have hRS := rs62_thm19_small_S76 ((14209:ℝ)/10) (by norm_num) (by norm_num); have hsq76 : 2 * Real.sqrt (((14209:ℝ)/10)) ≤ 76 := two_mul_sqrt_le_k7q2 (by norm_num) (by norm_num); have hmain : (1344:ℝ) ≤ θ t := (by have hmono : θ ((14209:ℝ)/10) ≤ θ t := theta_mono ht; linarith); have h23 : ((535327400317:ℝ)/5000000000) ≤ θ (t ^ ((2:ℝ)/3)) := theta_rpow23_ge_k7q2 (T := 115) (R := (14209:ℝ)/10) (C := ((535327400317:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_24_k7q2; have h2 : ((130109133439:ℝ)/5000000000) ≤ θ (t ^ ((1:ℝ)/2)) := theta_sqrt_ge_k7q2 (T := 34) (R := (14209:ℝ)/10) (C := ((130109133439:ℝ)/5000000000)) (by norm_num) (by linarith) (by norm_num) root_step_18_k7q2; have h25 : ((8181471803:ℝ)/625000000) ≤ θ (t ^ ((2:ℝ)/5)) := theta_rpow25_ge_k7q2 (T := 17) (R := (14209:ℝ)/10) (C := ((8181471803:ℝ)/625000000)) (by norm_num) (by linarith) (by norm_num) root_step_14_k7q2; have h3 : ((76931471803:ℝ)/10000000000) ≤ θ (t ^ ((1:ℝ)/3)) := theta_rpow3_ge_k7q2 (T := 11) (R := (14209:ℝ)/10) (C := ((76931471803:ℝ)/10000000000)) (by norm_num) (by linarith) (by norm_num) root_step_9_k7q2; linarith

private theorem large_range_leaf2_k7q2 (t : ℝ) (ht : 53693 ≤ t)
    (hRS_t : t - 2 * Real.sqrt t < θ t)
    (hRS_23 : t ^ ((2:ℝ)/3) - 2 * Real.sqrt (t ^ ((2:ℝ)/3)) < θ (t ^ ((2:ℝ)/3))) :
    0.998697 * t ≤ θ t + θ (t ^ ((2:ℝ)/3)) + θ (t ^ ((1:ℝ)/2)) +
        θ (t ^ ((2:ℝ)/5)) + θ (t ^ ((1:ℝ)/3)) := by
  have ht0 : 0 < t := by linarith
  have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hpow4inv : (4:ℝ) ≤ t ^ ((6:ℝ)⁻¹) := by
    rw [Real.le_rpow_inv_iff_of_pos (by norm_num : (0:ℝ) ≤ 4) ht0.le (by norm_num : (0:ℝ) < 6)]
    norm_num
    linarith
  have hpow4 : (4:ℝ) ≤ t ^ ((1:ℝ)/6) := by simpa using hpow4inv
  have hmul := mul_le_mul_of_nonneg_right hpow4 hst
  have hstep : t ^ ((1:ℝ)/6) * Real.sqrt t = t ^ ((2:ℝ)/3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0]
    congr 1
    norm_num
  rw [hstep] at hmul
  have h13_le : t ^ ((1:ℝ)/3) ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsqrt23 : Real.sqrt (t ^ ((2:ℝ)/3)) = t ^ ((1:ℝ)/3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
    congr 1
    norm_num
  rw [hsqrt23] at hRS_23
  have hsum : (t - 2 * Real.sqrt t) + (t ^ ((2:ℝ)/3) - 2 * t ^ ((1:ℝ)/3)) ≤
      θ t + θ (t ^ ((2:ℝ)/3)) := by linarith
  have hkey : t ≤ (t - 2 * Real.sqrt t) + (t ^ ((2:ℝ)/3) - 2 * t ^ ((1:ℝ)/3)) := by
    linarith
  have hle : 0.998697 * t ≤ t := by nlinarith [mul_pos (by norm_num : (0:ℝ) < 0.001303) ht0]
  have hnn1 : 0 ≤ θ (t ^ ((1:ℝ)/2)) := theta_nonneg _
  have hnn2 : 0 ≤ θ (t ^ ((2:ℝ)/5)) := theta_nonneg _
  have hnn3 : 0 ≤ θ (t ^ ((1:ℝ)/3)) := theta_nonneg _
  linarith

private lemma lsumLo_mono_k7q2 (q a b : Nat) :
    ∀ k l, k ≤ l → DusartCert.lsumLo q a b k ≤ DusartCert.lsumLo q a b l := by
  intro k l hkl
  have hstep : ∀ m, DusartCert.lsumLo q a b m ≤ DusartCert.lsumLo q a b (m + 1) := by
    intro m
    rw [show DusartCert.lsumLo q a b (m + 1) =
        DusartCert.lsumLo q a b m + DusartCert.ltermLo q a b m from rfl]
    omega
  exact monotone_nat_of_le_succ hstep hkl
private lemma LLo2_lit_k7q2 : ((12786308645202655427 : Nat) : ℝ) ≤
    (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Real.log 2 := by
  have h := LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.LLo_le (n := 2) (by norm_num)
  have heq : LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LLo 2 = 12786308645202655427 := by decide +kernel
  simpa [heq] using h
private lemma cheap_log_le_k7q2 (a : Nat) (ha : 1 ≤ a) :
    let k := Nat.log2 a
    let p := 2 ^ k
    ((k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8 : Nat) : ℝ) ≤
      (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Real.log (a : ℝ) := by
  intro k p
  have ha0 : 0 < a := by omega
  have hp_le : p ≤ a := by
    have := Nat.log2_self_le (by omega : a ≠ 0)
    simpa [p, k] using this
  have hp_pos : 0 < p := pow_pos (by norm_num) k
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha0
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hred : (DusartCert.logRedLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q a p : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Real.log ((a : ℝ) / p) :=
    (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.logRed_bounds LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q a p hp_pos hp_le).1
  have hmono : DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8 ≤
      DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 16 :=
    lsumLo_mono_k7q2 _ _ _ 8 16 (by norm_num)
  have hmonoR : (DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8 : ℝ) ≤
      (DusartCert.logRedLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q a p : ℝ) := by
    unfold DusartCert.logRedLo DusartCert.nterms
    exact_mod_cast hmono
  have h2 := LLo2_lit_k7q2
  have hsplit : Real.log (a : ℝ) = Real.log ((a : ℝ) / p) + (k : ℝ) * Real.log 2 := by
    rw [Real.log_div haR.ne' hpR.ne']
    have hlp : Real.log (p : ℝ) = (k : ℝ) * Real.log 2 := by
      simp only [p, Nat.cast_pow, Nat.cast_ofNat]
      rw [Real.log_pow]
    rw [hlp]
    ring
  rw [hsplit]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hmul := mul_le_mul_of_nonneg_left h2 hk0
  have hsum := add_le_add hmul (hmonoR.trans hred)
  push_cast
  nlinarith [hsum]
private lemma oblock_ge_lg_k7q2 (a w lg : Nat) (ha : 1 ≤ a)
    (hlg : (lg : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Real.log (a : ℝ)) :
    ((LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.ocount a w : Nat) : ℝ) * (lg : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.oblock a w := by
  unfold LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.oblock LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.ocount
  rw [← Finset.sum_filter]
  have hc : ∀ i ∈ (Finset.range w).filter (fun i => (a + 2 * i).Prime),
      Real.log (a : ℝ) ≤ Real.log ((a + 2 * i : ℕ) : ℝ) := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    apply Real.log_le_log (by exact_mod_cast ha)
    exact_mod_cast (show a ≤ a + 2 * i by omega)
  have hsum : ((Finset.range w).filter (fun i => (a + 2 * i).Prime)).sum
        (fun i => (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Real.log ((a + 2 * i : ℕ) : ℝ))
      = (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * ∑ i ∈ (Finset.range w).filter (fun i => (a + 2 * i).Prime),
          Real.log ((a + 2 * i : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
  have hle : ((Finset.range w).filter (fun i => (a + 2 * i).Prime)).sum
        (fun _ => (lg : ℝ))
      ≤ ((Finset.range w).filter (fun i => (a + 2 * i).Prime)).sum
        (fun i => (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Real.log ((a + 2 * i : ℕ) : ℝ)) := by
    apply Finset.sum_le_sum
    intro i hi
    exact le_trans hlg (mul_le_mul_of_nonneg_left (hc i hi) (Nat.cast_nonneg LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q))
  rw [hsum, Finset.sum_const, nsmul_eq_mul] at hle
  simpa [mul_comm] using hle
private lemma th_two_k7q2 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 2 = Real.log 2 := by
  have e1 := LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th_succ 1
  have e0 := LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th_succ 0
  have hz : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 0 = 0 := by unfold LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th; simp
  rw [e0, hz] at e1
  rw [show (2 : ℕ) = 1 + 1 from rfl, e1]
  simp [Nat.prime_two]
  norm_num
private lemma th_even_succ_k7q2 {m : ℕ} (hm : m % 2 = 1) (h3 : 3 ≤ m) :
    LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (m + 1) = LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th m := by
  have heven : (m + 1) % 2 = 0 := by omega
  have hne : m + 1 ≠ 2 := by omega
  have hnp : ¬ Nat.Prime (m + 1) := by
    intro hp
    have hdvd : 2 ∣ m + 1 := Nat.dvd_of_mod_eq_zero heven
    have h := hp.eq_one_or_self_of_dvd 2 hdvd
    omega
  rw [LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th_succ m]
  simp [hnp]
private lemma f_mono_k7q2 {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    x - (200000 / 100000 : ℝ) * Real.sqrt x ≤
      y - (200000 / 100000 : ℝ) * Real.sqrt y := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hsqx := Real.sq_sqrt hx0
  have hsqy := Real.sq_sqrt hy0
  have hsx0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsy0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hxpos : (0 : ℝ) < x := by linarith
  have hsxpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hden : (0 : ℝ) < Real.sqrt y + Real.sqrt x := by linarith [hsy0, hsx0, hsxpos]
  have hdiff : Real.sqrt y - Real.sqrt x =
      (y - x) / (Real.sqrt y + Real.sqrt x) := by
    field_simp
    nlinarith [hsqx, hsqy]
  have hc_le : (200000 / 100000 : ℝ) ≤ Real.sqrt y + Real.sqrt x := by
    have h3 : (1.7 : ℝ) ^ 2 ≤ 3 := by norm_num
    have hsqrt3 : (1.7 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1.7)]
      exact Real.sqrt_le_sqrt h3
    have hx3 : Real.sqrt 3 ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    nlinarith
  have hprod : (200000 / 100000 : ℝ) * (Real.sqrt y - Real.sqrt x) ≤ y - x := by
    rw [hdiff, mul_div_assoc']
    rw [div_le_iff₀ hden]
    nlinarith [sub_nonneg.mpr hxy]
  linarith
private lemma chk_sound_k7q2 (lo b2 : ℕ) (hb2 : 1 ≤ b2)
    (h : (if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true
          else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : ℕ) <
            200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)) = true) :
    ((b2 : ℕ) : ℝ) - (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) <
      (200000 / 100000 : ℝ) * Real.sqrt (b2 : ℝ) := by
  have hQpos : (0 : ℝ) < (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) := by norm_num [LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q]
  by_cases hle : LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo
  · rw [if_pos (decide_eq_true hle)] at h
    have hcast : ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 : ℕ) : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hle
    have hQb : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * (b2 : ℝ) ≤ (lo : ℝ) := by simpa [Nat.cast_mul] using hcast
    have hsub : (b2 : ℝ) - (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ≤ 0 := by
      rw [sub_nonpos]
      exact (le_div_iff₀ hQpos).mpr (by linarith)
    have hb2pos : (0 : ℝ) < (b2 : ℝ) := by exact_mod_cast (by omega : 0 < b2)
    have hrhs : 0 < (200000 / 100000 : ℝ) * Real.sqrt (b2 : ℝ) :=
      mul_pos (by norm_num) (Real.sqrt_pos.mpr hb2pos)
    linarith
  · have hlt : lo < LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 := Nat.lt_of_not_ge hle
    have hdec : decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : ℕ) <
        200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2) = true := by
      rw [if_neg (by simp [hle])] at h; exact h
    have hnat : ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : ℕ) <
        200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2 := of_decide_eq_true hdec
    have hd : ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo : ℕ) : ℝ) = (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * (b2 : ℝ) - (lo : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hlt)]
      push_cast; ring
    have hR : (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * (b2 : ℝ) - (lo : ℝ)) ^ 2) * (10000000000 : ℝ) <
        (40000000000 : ℝ) * (b2 : ℝ) * (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 := by
      have hc : ((((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : ℕ) : ℝ)) <
          (((200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2 : ℕ) : ℝ)) := by exact_mod_cast hnat
      push_cast at hc
      rw [hd] at hc
      norm_num at hc ⊢
      exact hc
    set x : ℝ := (b2 : ℝ) - (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) with hxdef
    have hxQ : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * x = (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * (b2 : ℝ) - (lo : ℝ) := by
      rw [hxdef]
      field_simp
    have hmul : ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * x) ^ 2 * (10000000000 : ℝ) <
        (40000000000 : ℝ) * (b2 : ℝ) * (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 := by
      rwa [hxQ]
    have hQ2pos : (0 : ℝ) < (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 := pow_pos hQpos 2
    have hx2 : x ^ 2 < (200000 / 100000 : ℝ) ^ 2 * (b2 : ℝ) := by
      have hconst : (200000 / 100000 : ℝ) ^ 2 * (10000000000 : ℝ) = (40000000000 : ℝ) := by
        norm_num
      have hlt2 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * x ^ 2 * (10000000000 : ℝ) <
          (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * ((200000 / 100000 : ℝ) ^ 2 * (b2 : ℝ) * (10000000000 : ℝ)) := by
        have hleft : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * x ^ 2 * (10000000000 : ℝ) =
            ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * x) ^ 2 * (10000000000 : ℝ) := by ring
        rw [hleft]
        calc ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * x) ^ 2 * (10000000000 : ℝ)
            < (40000000000 : ℝ) * (b2 : ℝ) * (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 := hmul
          _ = ((200000 / 100000 : ℝ) ^ 2 * (10000000000 : ℝ)) * (b2 : ℝ) * (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 := by
              rw [hconst]
          _ = (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * ((200000 / 100000 : ℝ) ^ 2 * (b2 : ℝ) * (10000000000 : ℝ)) := by ring
      have hposscale : (0 : ℝ) < (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * (10000000000 : ℝ) := by positivity
      have hscaled : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * (10000000000 : ℝ) * x ^ 2 <
          (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * (10000000000 : ℝ) * ((200000 / 100000 : ℝ) ^ 2 * (b2 : ℝ)) := by
        have hl : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * (10000000000 : ℝ) * x ^ 2 =
            (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * x ^ 2 * (10000000000 : ℝ) := by ring
        rw [hl]
        calc (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * x ^ 2 * (10000000000 : ℝ)
            < (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * ((200000 / 100000 : ℝ) ^ 2 * (b2 : ℝ) * (10000000000 : ℝ)) := hlt2
          _ = (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * (10000000000 : ℝ) * ((200000 / 100000 : ℝ) ^ 2 * (b2 : ℝ)) := by ring
      exact (mul_lt_mul_iff_of_pos_left hposscale).mp hscaled
    have hb2pos : (0 : ℝ) < (b2 : ℝ) := by exact_mod_cast (by omega : 0 < b2)
    have hleft_pos : 0 < x := by
      rw [hxdef]
      have : (lo : ℝ) < (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * (b2 : ℝ) := by
        exact_mod_cast (by simpa [Nat.cast_mul] using hlt)
      have : (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) < (b2 : ℝ) := by
        rw [div_lt_iff₀ hQpos]; linarith
      linarith
    have hrhs_nonneg : 0 ≤ (200000 / 100000 : ℝ) * Real.sqrt (b2 : ℝ) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hr : ((200000 / 100000 : ℝ) * Real.sqrt (b2 : ℝ)) ^ 2 =
        (200000 / 100000 : ℝ) ^ 2 * (b2 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hb2pos.le]
    have hsq2 : x ^ 2 < ((200000 / 100000 : ℝ) * Real.sqrt (b2 : ℝ)) ^ 2 := by
      rw [hr]; exact hx2
    have hfinal : x < (200000 / 100000 : ℝ) * Real.sqrt (b2 : ℝ) :=
      lt_of_pow_lt_pow_left₀ 2 hrhs_nonneg hsq2
    simpa [hxdef] using hfinal
set_option maxHeartbeats 0 in
private theorem walk_sound_k7q2
    (cheapLog : Nat → Nat)
    (hcheapLog : cheapLog = fun a =>
      let k := Nat.log2 a
      let p := 2 ^ k
      k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8)
    (Wfun : Nat → Nat)
    (hWfun : Wfun = fun a =>
      if a ≤ 20000 then max 1 (Nat.sqrt a / 22)
      else if a ≤ 100000 then max 1 (Nat.sqrt a / 13)
      else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11)
      else max 1 (Nat.sqrt a / 10))
    (chkfun : Nat → Nat → Bool)
    (hchkfun : chkfun = fun lo b2 =>
      if decide (b2 < 1425) then true
      else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true
      else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) <
        200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2))
    (stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat))
    (hstepEq : stepFn = fun st =>
      match st with
      | none => none
      | some (lo, L, off, x) =>
        let a := L + 2 * off
        if decide (100000008 < a) then some (lo, a, 0, 0)
        else
          let W := Wfun a
          let (L1, off1, x1) :=
            if decide (off + W ≤ 65536) then (L, off, x)
            else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536)
          let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W)
          let b2 := a + 2 * W - 2
          if chkfun lo b2 then
            some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W)
          else none
)
    (N : Nat) :
    let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x =>
      3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧
      (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧
      L + 2 * off ≤ 100002510 ∧
      (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧
      ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) →
        t - 2 * Real.sqrt t < Chebyshev.theta t
    ∀ lo L off x, Inv lo L off x →
      match Nat.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat))
        (some (lo, L, off, x)) (fun _ s => stepFn s) N with
      | none => True
      | some t => Inv t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  intro Inv
  have hpres : ∀ lo L off x, Inv lo L off x →
      (match stepFn (some (lo, L, off, x)) with
       | none => True
       | some t => Inv t.1 t.2.1 t.2.2.1 t.2.2.2) := by
    intro lo L off x hInv
    have hInv_save := hInv
    obtain ⟨hL3, hLodd, hoffle, hx_or, hab, hloθ, hcov⟩ := hInv
    set a := L + 2 * off with ha
    by_cases hstop : 100000008 < a
    · have hstopL : 100000008 < L + 2 * off := by rw [← ha]; exact hstop
      have hstopLb : decide (100000008 < L + 2 * off) = true := decide_eq_true hstopL
      rw [hstepEq]
      dsimp only
      rw [if_pos hstopLb]
      have ha3 : 3 ≤ a := by omega
      have haodd : a % 2 = 1 := by omega
      change Inv lo a 0 0
      refine ⟨ha3, haodd, by norm_num, Or.inr ⟨rfl, rfl, hstop⟩, ?_, ?_, ?_⟩
      · simpa [ha] using hab
      · simpa [ha] using hloθ
      · simpa [ha] using hcov
    · have hstopL : ¬ (100000008 < L + 2 * off) := by rw [← ha]; exact hstop
      have hstopLb : decide (100000008 < L + 2 * off) = false := decide_eq_false hstopL
      have hstopab : decide (100000008 < a) = false := decide_eq_false hstop
      have hab_le : a ≤ 100000008 := by omega
      have ha3 : 3 ≤ a := by omega
      have haodd : a % 2 = 1 := by omega
      have hxeq : x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off := by
        rcases hx_or with h | h
        · exact h
        · exfalso
          have hLlt : 100000008 < L := h.2.2
          have hlt : 100000008 < L + 2 * off := by omega
          have hlt' : 100000008 < a := by simpa [ha] using hlt
          exact hstop hlt' 
      have hsqrt_le : Nat.sqrt a ≤ 10000 := by
        have hlt : Nat.sqrt a < 10001 := by
          rw [Nat.sqrt_lt]
          have : a < 10001 * 10001 := by norm_num; omega
          exact this
        omega
      have hW1 : 1 ≤ Wfun a := by
        rw [hWfun]
        dsimp only
        split_ifs <;> omega
      have hWle : Wfun a ≤ 1250 := by
        rw [hWfun]
        dsimp only
        split_ifs
        · omega
        · omega
        · omega
        · omega
      set W := Wfun a with hW
      have hW1' : 1 ≤ W := hW1
      have hWle' : W ≤ 1250 := hWle
      let bu := decide (off + W ≤ 65536)
      have hgo : ∀ (L1 off1 x1 : Nat),
          (decide (off + W ≤ 65536) = true → L1 = L ∧ off1 = off ∧ x1 = x) →
          (decide (off + W ≤ 65536) = false → L1 = a ∧ off1 = 0 ∧ x1 = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536) →
          L1 % 2 = 1 → 3 ≤ L1 → off1 + W ≤ 65536 →
          x1 = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L1 65536 >>> off1 →
          L1 + 2 * (off1 + W) = a + 2 * W →
          L1 + 2 * (off1 + W) ≤ 100002510 →
          (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W) : Nat) = LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.ocount a W →
          (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) →
          ((b2 : Nat) → b2 = a + 2 * W - 2 → ¬ b2 < 1425 →
            chkfun lo b2 = true →
            (b2 : ℝ) - (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) < (200000 / 100000 : ℝ) * Real.sqrt (b2 : ℝ)) →
          (match (if chkfun lo (a + 2 * W - 2) then
              some (lo + LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W) * cheapLog a, L1, off1 + W, x1 >>> W)
            else none) with
           | none => True
           | some t => Inv t.1 t.2.1 t.2.2.1 t.2.2.2) := by
        intro L1 off1 x1 hno hrst hL1odd hL13 hoffw hx1 hanext hanextle hc hlo' hchk
        have hx1eq : x1 = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L1 65536 >>> off1 := hx1
        have hc_eq : LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W) = LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.ocount a W := by
          rw [hx1eq]
          have hwin := LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.window_count (L := L1) (W := 65536) (off := off1) (w := W)
            hL1odd hL13 (by norm_num; omega) hoffw
          rw [hwin]
          congr 1
          omega
        have hI' : (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) := by simpa [ha] using hlo'
        have hclog : (cheapLog a : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Real.log (a : ℝ) := by
          rw [hcheapLog]
          simpa using cheap_log_le_k7q2 a (by omega)
        have hob := oblock_ge_lg_k7q2 a W (cheapLog a) (by omega) hclog
        have hblk := LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th_block (a := a) (by omega) (by omega) W
        have haodd' : a % 2 = 1 := by omega
        have hth_eq : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a + 2 * W - 1) = LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) + LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.oblock a W :=
          LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th_block (by omega : 3 ≤ a) haodd' W
        have hlo_next : ((lo + LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W) * cheapLog a : Nat) : ℝ) ≤
            (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L1 + 2 * (off1 + W) - 1) := by
          rw [hanext, hth_eq, hc_eq]
          push_cast
          have hcastQ : ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℕ) : ℝ) = (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) := rfl
          nlinarith [hI', hob]
        have hb2le : a + 2 * W - 2 ≤ 100002508 := by omega
        by_cases hchkval : chkfun lo (a + 2 * W - 2) = true
        · simp only [hchkval, if_true]
          by_cases hsmall : a + 2 * W - 2 < 1425
          · have hcov_new : ∀ t : ℝ, 1425 ≤ t → t ≤ ((L1 + 2 * (off1 + W) - 2 : Nat) : ℝ) →
                t - 2 * Real.sqrt t < Chebyshev.theta t := by
              intro t ht4 htb
              have ht_le_b2 : t ≤ ((a + 2 * W - 2 : Nat) : ℝ) := by
                have : L1 + 2 * (off1 + W) - 2 = a + 2 * W - 2 := by omega
                rw [this] at htb
                exact htb
              have hb2lt : ((a + 2 * W - 2 : Nat) : ℝ) < 1425 := by exact_mod_cast hsmall
              linarith
            refine ⟨hL13, hL1odd, hoffw, Or.inl ?_, ?_, hlo_next, hcov_new⟩
            · rw [hx1, ← Nat.shiftRight_add]
            · omega
          · have hchkineq := hchk (a + 2 * W - 2) rfl hsmall hchkval
            have hcov_new : ∀ t : ℝ, 1425 ≤ t → t ≤ ((L1 + 2 * (off1 + W) - 2 : Nat) : ℝ) →
                  t - 2 * Real.sqrt t < Chebyshev.theta t := by
              intro t ht4 htb
              have ht_le_b2 : t ≤ ((a + 2 * W - 2 : Nat) : ℝ) := by
                have : L1 + 2 * (off1 + W) - 2 = a + 2 * W - 2 := by omega
                rw [this] at htb
                exact htb
              by_cases hprev : t ≤ ((a - 2 : Nat) : ℝ)
              · exact hcov t ht4 (by simpa [ha] using hprev)
              · have ht_gt : ((a - 2 : Nat) : ℝ) < t := lt_of_not_ge hprev
                have hta2 : ((a - 2 : Nat) : ℝ) ≤ t := le_of_lt ht_gt
                have htheta_ge : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) ≤ Chebyshev.theta t := by
                  have hthm : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 2) = LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) := by
                    by_cases ha5 : 5 ≤ a
                    · have hm : (a - 2) % 2 = 1 := by omega
                      have h3m : 3 ≤ a - 2 := by omega
                      have hh := th_even_succ_k7q2 hm h3m
                      have he : a - 2 + 1 = a - 1 := by omega
                      rw [he] at hh
                      exact hh.symm
                    · have ha3eq : a = 3 := by omega
                      have hW3 : Wfun 3 = 1 := by
                        rw [hWfun]
                        dsimp only
                        decide +kernel
                      have hWeq1 : W = 1 := by rw [hW, ha3eq]; exact hW3
                      have hb2eq : a + 2 * W - 2 = 3 := by omega
                      have : t ≤ (3 : ℝ) := by simpa [hb2eq] using ht_le_b2
                      linarith
                  calc LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) = LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 2) := hthm.symm
                    _ = Chebyshev.theta ((a - 2 : Nat) : ℝ) := rfl
                    _ ≤ Chebyshev.theta t := Chebyshev.theta_mono hta2
                have hchkineq' : ((a + 2 * W - 2 : Nat) : ℝ) -
                    (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) < 2 * Real.sqrt ((a + 2 * W - 2 : Nat) : ℝ) := by
                  have hce : (200000 / 100000 : ℝ) = 2 := by norm_num
                  rwa [hce] at hchkineq
                have hlo_div : (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ≤ LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) := by
                  have hQpos : (0 : ℝ) < (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) := by norm_num [LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q]
                  rw [div_le_iff₀ hQpos]
                  calc (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) := hI'
                    _ = LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) * (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) := by ring
                have hfb2 : ((a + 2 * W - 2 : Nat) : ℝ) - 2 * Real.sqrt ((a + 2 * W - 2 : Nat) : ℝ)
                    < LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) := by linarith [hchkineq']
                have hx3 : (3 : ℝ) ≤ t := by linarith
                have hfm := f_mono_k7q2 hx3 ht_le_b2
                have hce : (200000 / 100000 : ℝ) = 2 := by norm_num
                rw [hce] at hfm
                calc t - 2 * Real.sqrt t
                    ≤ ((a + 2 * W - 2 : Nat) : ℝ) -
                        2 * Real.sqrt ((a + 2 * W - 2 : Nat) : ℝ) := hfm
                  _ < LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) := hfb2
                  _ ≤ Chebyshev.theta t := htheta_ge
            refine ⟨hL13, hL1odd, hoffw, Or.inl ?_, ?_, hlo_next, hcov_new⟩
            · rw [hx1, ← Nat.shiftRight_add]
            · -- a_next ≤ bound
              omega
        · have hchkfalse : chkfun lo (a + 2 * W - 2) = false := by
            cases h : chkfun lo (a + 2 * W - 2) with
            | false => rfl
            | true => exact absurd h hchkval
          simp only [hchkfalse, Bool.false_eq_true, if_false]
      have hred : stepFn (some (lo, L, off, x)) =
          (let W0 := W
           let (L1, off1, x1) :=
             if decide (off + W0 ≤ 65536) then (L, off, x)
             else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536)
           let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W0 (x1 % 2 ^ W0)
           let b2 := a + 2 * W0 - 2
           if chkfun lo b2 then
             some (lo + c * cheapLog a, L1, off1 + W0, x1 >>> W0)
           else none) := by
        rw [hstepEq]
        dsimp only
        rw [← hW]
        simp only [← ha, hstopab, Bool.false_eq_true, if_false]
      rw [hred]
      have hchkineq : ∀ b2 : Nat, b2 = a + 2 * W - 2 → ¬ b2 < 1425 → chkfun lo b2 = true →
          (b2 : ℝ) - (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) < (200000 / 100000 : ℝ) * Real.sqrt (b2 : ℝ) := by
        intro b2 hb hns hc
        subst hb
        rw [hchkfun] at hc
        have hnot : decide (a + 2 * W - 2 < 1425) = false := decide_eq_false hns
        have hinner : (if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * (a + 2 * W - 2) ≤ lo) then true
            else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * (a + 2 * W - 2) - lo) ^ 2 * 10 ^ 10 : Nat) <
              200000 ^ 2 * (a + 2 * W - 2) * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)) = true := by
          simpa [hnot] using hc
        exact chk_sound_k7q2 lo (a + 2 * W - 2) (by omega) hinner
      by_cases hcond : off + W ≤ 65536
      · have hcondb : decide (off + W ≤ 65536) = true := decide_eq_true hcond
        simp only [hcondb, if_true]
        have happ := hgo L off x (fun _ => ⟨rfl, rfl, rfl⟩)
          (fun hf => by rw [hcondb] at hf; simp at hf)
          hLodd (by omega) hcond hxeq (by omega) (by omega)
          (by
            have hwin := LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.window_count (L := L) (W := 65536) (off := off) (w := W)
              hLodd hL3 (by norm_num; omega) hcond
            have haL : L + 2 * off = a := by omega
            rw [← hxeq, haL] at hwin
            exact hwin)
          (by simpa [ha] using hloθ)
          hchkineq
        exact happ
      · have hresetb : decide (off + W ≤ 65536) = false := decide_eq_false hcond
        simp only [hresetb, Bool.false_eq_true, if_false]
        have happ := hgo a 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536)
          (fun ht => by rw [hresetb] at ht; simp at ht)
          (fun _ => ⟨rfl, rfl, rfl⟩)
          (by omega) (by omega) (by show 0 + W ≤ 65536; omega)
          (by show LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536 = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536 >>> 0; simp)
          (by omega) (by omega)
          (by
            have hwin := LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.window_count (L := a) (W := 65536) (off := 0) (w := W)
              haodd ha3 (by norm_num; omega) (by show 0 + W ≤ 65536; omega)
            simpa using hwin)
          (by simpa [ha] using hloθ)
          hchkineq
        exact happ
  intro lo L off x hInit
  induction N generalizing lo L off x with
  | zero =>
    simpa using hInit
  | succ n ih =>
    have hstep : Nat.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat))
        (some (lo, L, off, x)) (fun _ s => stepFn s) (n + 1) =
        stepFn (Nat.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat))
          (some (lo, L, off, x)) (fun _ s => stepFn s) n) := rfl
    rw [hstep]
    cases hrec : Nat.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat))
        (some (lo, L, off, x)) (fun _ s => stepFn s) n with
    | none => simp [hstepEq]
    | some t =>
      rcases t with ⟨lo1, L1, off1, x1⟩
      have hinv1 : Inv lo1 L1 off1 x1 := by
        have := ih lo L off x hInit
        simpa [hrec] using this
      exact hpres lo1 L1 off1 x1 hinv1
private theorem walk_block_step_k7q2
    (cheapLog : Nat → Nat)
    (hcheapLog : cheapLog = fun a =>
      let k := Nat.log2 a
      let p := 2 ^ k
      k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8)
    (Wfun : Nat → Nat)
    (hWfun : Wfun = fun a =>
      if a ≤ 20000 then max 1 (Nat.sqrt a / 22)
      else if a ≤ 100000 then max 1 (Nat.sqrt a / 13)
      else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11)
      else max 1 (Nat.sqrt a / 10))
    (chkfun : Nat → Nat → Bool)
    (hchkfun : chkfun = fun lo b2 =>
      if decide (b2 < 1425) then true
      else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true
      else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) <
        200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2))
    (stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat))
    (hstepEq : stepFn = fun st =>
      match st with
      | none => none
      | some (lo, L, off, x) =>
        let a := L + 2 * off
        if decide (100000008 < a) then some (lo, a, 0, 0)
        else
          let W := Wfun a
          let (L1, off1, x1) :=
            if decide (off + W ≤ 65536) then (L, off, x)
            else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536)
          let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W)
          let b2 := a + 2 * W - 2
          if chkfun lo b2 then
            some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W)
          else none)
    (N : Nat) :
    let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x =>
      3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧
      (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧
      L + 2 * off ≤ 100002510 ∧
      (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧
      ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) →
        t - 2 * Real.sqrt t < Chebyshev.theta t
    ∀ lo0 L0 off0 x0 loF aF,
      Inv lo0 L0 off0 x0 →
      (match Nat.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat))
        (some (lo0, L0, off0, x0)) (fun _ s => stepFn s) N with
       | some t => decide (t.1 = loF ∧ t.2.1 + 2 * t.2.2.1 = aF)
       | none => false) = true →
      Inv loF aF 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors aF 65536) := by
  intro Inv lo0 L0 off0 x0 loF aF hInit hcert
  have hwalk := walk_sound_k7q2 cheapLog hcheapLog Wfun hWfun chkfun hchkfun
    stepFn hstepEq N lo0 L0 off0 x0 hInit
  cases hrec : Nat.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat))
      (some (lo0, L0, off0, x0)) (fun _ s => stepFn s) N with
  | none => simp [hrec] at hcert
  | some t =>
    rcases t with ⟨lo1, L1, off1, x1⟩
    simp only [hrec] at hwalk hcert
    have hc : lo1 = loF ∧ L1 + 2 * off1 = aF := of_decide_eq_true hcert
    obtain ⟨hlo, ha⟩ := hc
    obtain ⟨hL3, hLodd, hoffle, hx_or, hab, hloθ, hcov⟩ := hwalk
    have ha3 : 3 ≤ aF := by omega
    have haodd : aF % 2 = 1 := by omega
    have hle : aF + 2 * 0 ≤ 100002510 := by omega
    have hloθ' : (loF : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (aF + 2 * 0 - 1) := by
      have hidx : aF + 2 * 0 - 1 = L1 + 2 * off1 - 1 := by omega
      rw [hidx, ← hlo]
      exact hloθ
    have hcov' : ∀ t : ℝ, 1425 ≤ t → t ≤ ((aF + 2 * 0 - 2 : Nat) : ℝ) →
        t - 2 * Real.sqrt t < Chebyshev.theta t := by
      intro t ht4 htb
      apply hcov t ht4
      have hidx : aF + 2 * 0 - 2 = L1 + 2 * off1 - 2 := by omega
      rw [hidx] at htb
      exact htb
    refine ⟨ha3, haodd, by norm_num, Or.inl ?_, hle, hloθ', hcov'⟩
    rw [Nat.shiftRight_zero]
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem hInit_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 12786308645202655427 3 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 3 65536) := by
  intro Inv
  refine ⟨by norm_num, by norm_num, by norm_num, Or.inl (by rw [Nat.shiftRight_zero]), by norm_num, ?_, ?_⟩
  · have hle := LLo2_lit_k7q2; have hth2 := th_two_k7q2; rw [show 3 + 2 * 0 - 1 = 2 by norm_num, hth2]; exact hle
  · intro t ht4 htb; norm_num at htb; linarith
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block0_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 24955175037388842208753 1425 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1425 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 711 12786308645202655427 3 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 3 65536) 24955175037388842208753 1425 hInit_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block1_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 94065991180876917083875 5191 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 5191 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 24955175037388842208753 1425 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1425 65536) 94065991180876917083875 5191 block0_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block2_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 225527499382646600941017 12397 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 12397 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 94065991180876917083875 5191 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 5191 65536) 225527499382646600941017 12397 block1_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block3_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 482261616766702436516568 26331 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 26331 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 225527499382646600941017 12397 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 12397 65536) 482261616766702436516568 26331 block2_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block4_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1027116771550767771692088 55961 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 55961 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 482261616766702436516568 26331 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 26331 65536) 1027116771550767771692088 55961 block3_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block5_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1786004261773297809032043 97091 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 97091 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1027116771550767771692088 55961 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 55961 65536) 1786004261773297809032043 97091 block4_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block6_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 2948319438180420144535794 160219 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 160219 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1786004261773297809032043 97091 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 97091 65536) 2948319438180420144535794 160219 block5_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block7_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 4418005865330286518507174 240139 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 240139 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 2948319438180420144535794 160219 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 160219 65536) 4418005865330286518507174 240139 block6_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block8_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 6195489367645006516404081 336393 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 336393 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 4418005865330286518507174 240139 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 240139 65536) 6195489367645006516404081 336393 block7_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block9_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 8267734792063654997793696 449009 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 449009 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 6195489367645006516404081 336393 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 336393 65536) 8267734792063654997793696 449009 block8_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block10_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 10646636578938586212403127 578031 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 578031 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 8267734792063654997793696 449009 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 449009 65536) 10646636578938586212403127 578031 block9_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block11_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 13328992296839680901355481 723477 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 723477 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 10646636578938586212403127 578031 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 578031 65536) 13328992296839680901355481 723477 block10_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block12_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 16315778326070925462804897 885333 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 885333 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 13328992296839680901355481 723477 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 723477 65536) 16315778326070925462804897 885333 block11_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block13_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 19711011299067224407062649 1070117 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1070117 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 16315778326070925462804897 885333 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 885333 65536) 19711011299067224407062649 1070117 block12_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block14_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 23701344264586421121050007 1285949 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1285949 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 19711011299067224407062649 1070117 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1070117 65536) 23701344264586421121050007 1285949 block13_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block15_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 28053639949701934533639550 1521691 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1521691 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 23701344264586421121050007 1285949 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1285949 65536) 28053639949701934533639550 1521691 block14_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block16_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 32748133106393960462645170 1777351 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1777351 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 28053639949701934533639550 1521691 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1521691 65536) 32748133106393960462645170 1777351 block15_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block17_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 37844317559439438247687316 2052937 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2052937 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 32748133106393960462645170 1777351 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1777351 65536) 37844317559439438247687316 2052937 block16_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block18_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 43284222727575825111655907 2348453 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2348453 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 37844317559439438247687316 2052937 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2052937 65536) 43284222727575825111655907 2348453 block17_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block19_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 49107495362503148885307085 2663903 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2663903 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 43284222727575825111655907 2348453 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2348453 65536) 49107495362503148885307085 2663903 block18_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block20_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 55291981456807273109920258 2999289 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2999289 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 49107495362503148885307085 2663903 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2663903 65536) 55291981456807273109920258 2999289 block19_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block21_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 61852499220970532463471118 3354617 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 3354617 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 55291981456807273109920258 2999289 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2999289 65536) 61852499220970532463471118 3354617 block20_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block22_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 68772071109424734842800096 3729889 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 3729889 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 61852499220970532463471118 3354617 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 3354617 65536) 68772071109424734842800096 3729889 block21_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block23_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 76052679087546359301133295 4125109 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 4125109 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 68772071109424734842800096 3729889 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 3729889 65536) 76052679087546359301133295 4125109 block22_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block24_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 83703992294220311092995974 4540279 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 4540279 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 76052679087546359301133295 4125109 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 4125109 65536) 83703992294220311092995974 4540279 block23_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block25_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 91745950788165797914051480 4975401 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 4975401 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 83703992294220311092995974 4540279 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 4540279 65536) 91745950788165797914051480 4975401 block24_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block26_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 100142492177395396650685815 5430479 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 5430479 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 91745950788165797914051480 4975401 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 4975401 65536) 100142492177395396650685815 5430479 block25_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block27_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 108880732559074767797291862 5905513 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 5905513 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 100142492177395396650685815 5430479 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 5430479 65536) 108880732559074767797291862 5905513 block26_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block28_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 118007349965575465510362428 6400509 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 6400509 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 108880732559074767797291862 5905513 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 5905513 65536) 118007349965575465510362428 6400509 block27_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block29_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 127517722672740900953994200 6915467 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 6915467 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 118007349965575465510362428 6400509 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 6400509 65536) 127517722672740900953994200 6915467 block28_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block30_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 137394921578314090807834429 7450385 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 7450385 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 127517722672740900953994200 6915467 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 6915467 65536) 137394921578314090807834429 7450385 block29_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block31_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 147617225154895141939166663 8005267 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 8005267 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 137394921578314090807834429 7450385 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 7450385 65536) 147617225154895141939166663 8005267 block30_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block32_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 158222382807278826436113913 8580113 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 8580113 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 147617225154895141939166663 8005267 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 8005267 65536) 158222382807278826436113913 8580113 block31_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block33_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 169179477335240340965983819 9174923 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 9174923 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 158222382807278826436113913 8580113 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 8580113 65536) 169179477335240340965983819 9174923 block32_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block34_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 180523105329437502940252816 9789699 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 9789699 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 169179477335240340965983819 9174923 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 9174923 65536) 180523105329437502940252816 9789699 block33_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block35_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 192215624102252175667350874 10424445 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10424445 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 180523105329437502940252816 9789699 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 9789699 65536) 192215624102252175667350874 10424445 block34_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block36_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 204313130761133866515247232 11079157 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 11079157 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 192215624102252175667350874 10424445 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10424445 65536) 204313130761133866515247232 11079157 block35_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block37_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 216760353438398560700310628 11753841 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 11753841 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 204313130761133866515247232 11079157 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 11079157 65536) 216760353438398560700310628 11753841 block36_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block38_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 229589444792008122624989943 12448493 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 12448493 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 216760353438398560700310628 11753841 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 11753841 65536) 229589444792008122624989943 12448493 block37_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block39_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 242735009652280059765831040 13163119 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 13163119 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 229589444792008122624989943 12448493 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 12448493 65536) 242735009652280059765831040 13163119 block38_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block40_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 256301961118929704444671915 13897713 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 13897713 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 242735009652280059765831040 13163119 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 13163119 65536) 256301961118929704444671915 13897713 block39_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block41_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 270202769176109518473748784 14652283 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 14652283 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 256301961118929704444671915 13897713 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 13897713 65536) 270202769176109518473748784 14652283 block40_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block42_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 284467354870195209658847023 15426827 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 15426827 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 270202769176109518473748784 14652283 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 14652283 65536) 284467354870195209658847023 15426827 block41_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block43_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 299139127656167408528832541 16221343 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 16221343 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 284467354870195209658847023 15426827 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 15426827 65536) 299139127656167408528832541 16221343 block42_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block44_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 314187333950641522561845362 17035835 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 17035835 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 299139127656167408528832541 16221343 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 16221343 65536) 314187333950641522561845362 17035835 block43_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block45_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 329579209861460472016615241 17870303 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 17870303 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 314187333950641522561845362 17035835 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 17035835 65536) 329579209861460472016615241 17870303 block44_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block46_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 345326857660906736520220815 18724747 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 18724747 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 329579209861460472016615241 17870303 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 17870303 65536) 345326857660906736520220815 18724747 block45_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block47_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 361439347694308789350492715 19599169 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 19599169 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 345326857660906736520220815 18724747 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 18724747 65536) 361439347694308789350492715 19599169 block46_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block48_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 377936667943147508890445628 20493565 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 20493565 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 361439347694308789350492715 19599169 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 19599169 65536) 377936667943147508890445628 20493565 block47_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block49_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 394805692856927377270579850 21407939 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 21407939 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 377936667943147508890445628 20493565 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 20493565 65536) 394805692856927377270579850 21407939 block48_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block50_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 412036217442925322686710411 22342293 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 22342293 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 394805692856927377270579850 21407939 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 21407939 65536) 412036217442925322686710411 22342293 block49_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block51_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 429647430251440292758344178 23296625 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 23296625 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 412036217442925322686710411 22342293 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 22342293 65536) 429647430251440292758344178 23296625 block50_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block52_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 447620933580290707239612317 24270937 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 24270937 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 429647430251440292758344178 23296625 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 23296625 65536) 447620933580290707239612317 24270937 block51_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block53_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 465934706334019971850074815 25265227 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 25265227 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 447620933580290707239612317 24270937 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 24270937 65536) 465934706334019971850074815 25265227 block52_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block54_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 484645413513919503918152514 26279497 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 26279497 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 465934706334019971850074815 25265227 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 25265227 65536) 484645413513919503918152514 26279497 block53_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block55_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 503737064067889250651928463 27313747 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 27313747 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 484645413513919503918152514 26279497 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 26279497 65536) 503737064067889250651928463 27313747 block54_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block56_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 523198693709345627159570745 28367979 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 28367979 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 503737064067889250651928463 27313747 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 27313747 65536) 523198693709345627159570745 28367979 block55_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block57_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 542989076901906602483145127 29442191 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 29442191 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 523198693709345627159570745 28367979 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 28367979 65536) 542989076901906602483145127 29442191 block56_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block58_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 563219501809585117501043193 30536385 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 30536385 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 542989076901906602483145127 29442191 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 29442191 65536) 563219501809585117501043193 30536385 block57_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block59_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 583748902841278661049695613 31650561 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 31650561 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 563219501809585117501043193 30536385 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 30536385 65536) 583748902841278661049695613 31650561 block58_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block60_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 604684151141936800846768718 32784719 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 32784719 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 583748902841278661049695613 31650561 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 31650561 65536) 604684151141936800846768718 32784719 block59_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block61_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 625993037071928545571023561 33938859 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 33938859 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 604684151141936800846768718 32784719 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 32784719 65536) 625993037071928545571023561 33938859 block60_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block62_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 647559959556110073306550516 35112981 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 35112981 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 625993037071928545571023561 33938859 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 33938859 65536) 647559959556110073306550516 35112981 block61_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block63_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 669601842181492679658002379 36307085 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 36307085 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 647559959556110073306550516 35112981 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 35112981 65536) 669601842181492679658002379 36307085 block62_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block64_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 691990475391797414712595027 37521173 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 37521173 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 669601842181492679658002379 36307085 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 36307085 65536) 691990475391797414712595027 37521173 block63_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block65_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 714772671131384753056141682 38755245 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 38755245 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 691990475391797414712595027 37521173 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 37521173 65536) 714772671131384753056141682 38755245 block64_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block66_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 737947389110279556147829955 40009303 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 40009303 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 714772671131384753056141682 38755245 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 38755245 65536) 737947389110279556147829955 40009303 block65_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block67_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 761443550106171530865537626 41283343 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 41283343 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 737947389110279556147829955 40009303 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 40009303 65536) 761443550106171530865537626 41283343 block66_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block68_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 785298420650180556757333957 42577365 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 42577365 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 761443550106171530865537626 41283343 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 41283343 65536) 785298420650180556757333957 42577365 block67_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block69_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 809488745873489259688897725 43891373 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 43891373 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 785298420650180556757333957 42577365 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 42577365 65536) 809488745873489259688897725 43891373 block68_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block70_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 834118558791079548600763025 45225367 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 45225367 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 809488745873489259688897725 43891373 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 43891373 65536) 834118558791079548600763025 45225367 block69_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block71_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 859124437148934125263911881 46579347 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 46579347 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 834118558791079548600763025 45225367 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 45225367 65536) 859124437148934125263911881 46579347 block70_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block72_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 884457076145353866204562224 47953309 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 47953309 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 859124437148934125263911881 46579347 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 46579347 65536) 884457076145353866204562224 47953309 block71_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block73_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 910129557780793910854948917 49347257 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 49347257 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 884457076145353866204562224 47953309 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 47953309 65536) 910129557780793910854948917 49347257 block72_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block74_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 936267433651023236332106164 50761193 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 50761193 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 910129557780793910854948917 49347257 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 49347257 65536) 936267433651023236332106164 50761193 block73_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block75_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 962714638175395202558240920 52195113 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 52195113 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 936267433651023236332106164 50761193 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 50761193 65536) 962714638175395202558240920 52195113 block74_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block76_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 989494665220723618338166641 53649017 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 53649017 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 962714638175395202558240920 52195113 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 52195113 65536) 989494665220723618338166641 53649017 block75_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block77_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1016661115735534599398689490 55122911 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 55122911 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 989494665220723618338166641 53649017 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 53649017 65536) 1016661115735534599398689490 55122911 block76_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block78_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1044228287677258973700514735 56616791 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 56616791 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1016661115735534599398689490 55122911 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 55122911 65536) 1044228287677258973700514735 56616791 block77_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block79_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1072160095040441640621522888 58130655 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 58130655 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1044228287677258973700514735 56616791 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 56616791 65536) 1072160095040441640621522888 58130655 block78_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block80_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1100446771170727235591042550 59664509 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 59664509 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1072160095040441640621522888 58130655 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 58130655 65536) 1100446771170727235591042550 59664509 block79_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block81_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1129123389007335681611532589 61218349 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 61218349 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1100446771170727235591042550 59664509 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 59664509 65536) 1129123389007335681611532589 61218349 block80_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block82_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1158126228552429149905863038 62792173 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 62792173 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1129123389007335681611532589 61218349 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 61218349 65536) 1158126228552429149905863038 62792173 block81_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block83_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1187562268608373633392779473 64385989 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 64385989 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1158126228552429149905863038 62792173 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 62792173 65536) 1187562268608373633392779473 64385989 block82_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block84_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1217283420066327919936599468 65999789 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 65999789 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1187562268608373633392779473 64385989 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 64385989 65536) 1217283420066327919936599468 65999789 block83_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block85_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1247478563905060548840342240 67633577 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 67633577 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1217283420066327919936599468 65999789 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 65999789 65536) 1247478563905060548840342240 67633577 block84_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block86_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1277942736694877126152038962 69287357 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 69287357 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1247478563905060548840342240 67633577 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 67633577 65536) 1277942736694877126152038962 69287357 block85_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block87_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1308845688803845622074857805 70961117 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 70961117 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1277942736694877126152038962 69287357 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 69287357 65536) 1308845688803845622074857805 70961117 block86_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block88_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1340117612236518521731978893 72654871 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 72654871 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1308845688803845622074857805 70961117 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 70961117 65536) 1340117612236518521731978893 72654871 block87_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block89_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1371704040116635630418515584 74368611 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 74368611 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1340117612236518521731978893 72654871 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 72654871 65536) 1371704040116635630418515584 74368611 block88_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block90_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1403732047347275129185922625 76102339 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 76102339 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1371704040116635630418515584 74368611 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 74368611 65536) 1403732047347275129185922625 76102339 block89_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block91_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1436017913990954827928731703 77856059 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 77856059 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1403732047347275129185922625 76102339 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 76102339 65536) 1436017913990954827928731703 77856059 block90_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block92_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1468714323872982146666261314 79629761 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 79629761 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1436017913990954827928731703 77856059 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 77856059 65536) 1468714323872982146666261314 79629761 block91_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block93_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1501857368291214229687723819 81423459 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 81423459 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1468714323872982146666261314 79629761 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 79629761 65536) 1501857368291214229687723819 81423459 block92_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block94_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1535291191000838460417081526 83237139 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 83237139 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1501857368291214229687723819 81423459 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 81423459 65536) 1535291191000838460417081526 83237139 block93_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block95_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1569067813635985575588735187 85070813 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 85070813 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1535291191000838460417081526 83237139 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 83237139 65536) 1569067813635985575588735187 85070813 block94_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block96_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1603280224603791671414408226 86924473 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 86924473 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1569067813635985575588735187 85070813 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 85070813 65536) 1603280224603791671414408226 86924473 block95_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block97_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1637823640195464321665023224 88798123 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 88798123 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1603280224603791671414408226 86924473 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 86924473 65536) 1637823640195464321665023224 88798123 block96_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block98_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1672738158054395455470784971 90691763 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 90691763 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1637823640195464321665023224 88798123 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 88798123 65536) 1672738158054395455470784971 90691763 block97_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block99_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1708029518701903960382376663 92605391 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 92605391 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1672738158054395455470784971 90691763 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 90691763 65536) 1708029518701903960382376663 92605391 block98_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block100_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1743699803137549958655804494 94539011 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 94539011 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1708029518701903960382376663 92605391 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 92605391 65536) 1743699803137549958655804494 94539011 block99_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block101_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1779760501888439767209210460 96492617 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 96492617 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1743699803137549958655804494 94539011 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 94539011 65536) 1779760501888439767209210460 96492617 block100_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block102_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1816195052314979001953039879 98466217 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 98466217 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1779760501888439767209210460 96492617 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 96492617 65536) 1816195052314979001953039879 98466217 block101_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block103_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1844472722308584466241653488 100001485 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 100001485 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1816195052314979001953039879 98466217 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 98466217 65536) 1844472722308584466241653488 100001485 block102_k7q2 (by decide +kernel)
private theorem lower_all_k7q2 (x : ℝ) (hx : 1423 ≤ x) (hx8 : x ≤ 10 ^ 8) :
    x - 2 * Real.sqrt x < Chebyshev.theta x := by
  let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t
  have hfirst : Inv 24955175037388842208753 1425 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1425 65536) := block0_k7q2
  have hlast : Inv 1844472722308584466241653488 100001485 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 100001485 65536) := block103_k7q2
  have hQpos : (0 : ℝ) < (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) := by
    norm_num [LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q]
  by_cases hx1425 : x ≤ 1425
  · obtain ⟨_, _, _, _, _, hlo0, _⟩ := hfirst
    have hth1424 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 1424 =
        LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 1423 := by
      have hh := th_even_succ_k7q2 (m := 1423) (by norm_num) (by norm_num)
      norm_num at hh ⊢
      exact hh
    have htheta_mono : Chebyshev.theta ((1423 : ℕ) : ℝ) ≤ Chebyshev.theta x :=
      Chebyshev.theta_mono (by exact_mod_cast hx)
    have h1 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) *
        LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 1424 ≤
        (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Chebyshev.theta x := by
      rw [hth1424]
      exact mul_le_mul_of_nonneg_left (by simpa [LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th] using htheta_mono) hQpos.le
    have h2 : (24955175037388842208753 : ℝ) ≤
        (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 1424 := by
      simpa using hlo0
    have hlow : (24955175037388842208753 : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ≤
        Chebyshev.theta x := by
      rw [div_le_iff₀ hQpos]
      linarith
    have hfx0 := f_mono_k7q2 (x := x) (y := 1425) (by linarith : 3 ≤ x) hx1425
    have hfx : x - 2 * Real.sqrt x ≤ (1425 : ℝ) - 2 * Real.sqrt 1425 := by
      have h2' : (200000 / 100000 : ℝ) = 2 := by norm_num
      rw [h2'] at hfx0
      exact hfx0
    have hs : (36.1 : ℝ) < Real.sqrt 1425 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1425), Real.sqrt_nonneg 1425]
    have hf1425 : (1425 : ℝ) - 2 * Real.sqrt 1425 < (13528 : ℝ) / 10 := by
      linarith
    have hratio : (13528 : ℝ) / 10 <
        (24955175037388842208753 : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) := by
      rw [lt_div_iff₀ hQpos]
      have hnum : (13528 : ℝ) / 10 * (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) <
          (24955175037388842208753 : ℝ) := by
        norm_num [LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q]
      exact hnum
    linarith
  · have hx1425' : (1425 : ℝ) ≤ x := le_of_not_ge hx1425
    obtain ⟨_, _, _, _, _, _, hcov⟩ := hlast
    have hxle : x ≤ ((100001485 - 2 : Nat) : ℝ) := by
      norm_num at hx8 ⊢
      linarith
    exact hcov x hx1425' hxle
private theorem rs1962_theta_sqrt_lower_range_low_k7q2 (x : ℝ) (hx : 1423 ≤ x)
    (hu : x ≤ 10 ^ 4) :
    x - 2 * sqrt x < θ x := by
  exact lower_all_k7q2 x (by norm_num at hx ⊢; linarith) (by norm_num at hu ⊢; linarith)
private theorem rs1962_theta_sqrt_lower_range_mid_low_k7q2 (x : ℝ) (hx : 10 ^ 4 ≤ x)
    (hu : x ≤ 10 ^ 6) :
    x - 2 * sqrt x < θ x := by
  exact lower_all_k7q2 x (by norm_num at hx ⊢; linarith) (by norm_num at hu ⊢; linarith)
private theorem rs1962_theta_sqrt_lower_range_mid_high_k7q2 (x : ℝ) (hx : 10 ^ 6 ≤ x)
    (hu : x ≤ 10 ^ 7) :
    x - 2 * sqrt x < θ x := by
  exact lower_all_k7q2 x (by norm_num at hx ⊢; linarith) (by norm_num at hu ⊢; linarith)
private theorem rs1962_theta_sqrt_lower_range_high_k7q2 (x : ℝ) (hx : 10 ^ 7 ≤ x)
    (hu : x ≤ 10 ^ 8) :
    x - 2 * sqrt x < θ x := by
  exact lower_all_k7q2 x (by norm_num at hx ⊢; linarith) (by norm_num at hu ⊢; linarith)
private theorem rs1962_theta_sqrt_lower_split_k7q2 (x : ℝ) (hx : 1423 ≤ x) (hu : x ≤ 10 ^ 8) :
    x - 2 * sqrt x < θ x := by
  by_cases h1 : x ≤ 10 ^ 4
  · exact rs1962_theta_sqrt_lower_range_low_k7q2 x hx h1
  by_cases h2 : x ≤ 10 ^ 6
  · exact rs1962_theta_sqrt_lower_range_mid_low_k7q2 x (le_of_not_ge h1) h2
  by_cases h3 : x ≤ 10 ^ 7
  · exact rs1962_theta_sqrt_lower_range_mid_high_k7q2 x (le_of_not_ge h2) h3
  · exact rs1962_theta_sqrt_lower_range_high_k7q2 x (le_of_not_ge h3) hu

/-- LEAF. Step two, the bounded range theta-sum estimate: for `121 <= Z`
and `Z <= 10^16` the theta terms at the roots of `Z` already dominate
`0.998697 * sqrt Z`. This is a theta-sum estimate on a bounded range and
does not mention `psi Z - theta Z`. -/
theorem theta_terms_ge_target_bounded (Z : ℝ) (hZ : 121 ≤ Z) (hZb : Z ≤ 10 ^ 16) :
    0.998697 * √Z ≤ θ (√Z) + θ (Z ^ ((1 : ℝ) / 3)) + θ (Z ^ ((1 : ℝ) / 4)) +
        θ (Z ^ ((1 : ℝ) / 5)) + θ (Z ^ ((1 : ℝ) / 6)) := by
  have hZ0 : 0 ≤ Z := by linarith
  have hsq : (Real.sqrt Z) ^ 2 = Z := Real.sq_sqrt hZ0
  have ht11 : (11:ℝ) ≤ Real.sqrt Z := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    norm_num
    exact hZ
  have ht1e8 : Real.sqrt Z ≤ 10 ^ 8 := by
    have h := Real.sqrt_le_sqrt hZb
    have hs : Real.sqrt ((10:ℝ) ^ 16) = (10:ℝ) ^ 8 := by
      rw [show (10:ℝ) ^ 16 = ((10:ℝ) ^ 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have e13 : Z ^ ((1 : ℝ) / 3) = (Real.sqrt Z) ^ ((2 : ℝ) / 3) := by
    conv_lhs => rw [← hsq]
    rw [← Real.rpow_natCast_mul (Real.sqrt_nonneg Z) 2 ((1 : ℝ) / 3)]
    congr 1; norm_num
  have e14 : Z ^ ((1 : ℝ) / 4) = (Real.sqrt Z) ^ ((1 : ℝ) / 2) := by
    conv_lhs => rw [← hsq]
    rw [← Real.rpow_natCast_mul (Real.sqrt_nonneg Z) 2 ((1 : ℝ) / 4)]
    congr 1; norm_num
  have e15 : Z ^ ((1 : ℝ) / 5) = (Real.sqrt Z) ^ ((2 : ℝ) / 5) := by
    conv_lhs => rw [← hsq]
    rw [← Real.rpow_natCast_mul (Real.sqrt_nonneg Z) 2 ((1 : ℝ) / 5)]
    congr 1; norm_num
  have e16 : Z ^ ((1 : ℝ) / 6) = (Real.sqrt Z) ^ ((1 : ℝ) / 3) := by
    conv_lhs => rw [← hsq]
    rw [← Real.rpow_natCast_mul (Real.sqrt_nonneg Z) 2 ((1 : ℝ) / 6)]
    congr 1; norm_num
  rw [e13, e14, e15, e16]
  by_cases hA : Real.sqrt Z ≤ 50
  · exact rangeA_k7q2 (Real.sqrt Z) ht11 hA
  · have h50 : (50:ℝ) ≤ Real.sqrt Z := le_of_not_ge hA
    by_cases hB : Real.sqrt Z ≤ (14209/10 : ℝ)
    · have hBd : Real.sqrt Z ≤ 1420.9 := by linarith [hB]
      have hRS := rs62_thm19_small_S76 (Real.sqrt Z) (by linarith) hBd
      exact rangeB_k7q2 (Real.sqrt Z) h50 hB hRS
    · have hBge : ((14209/10 : ℝ)) ≤ Real.sqrt Z := le_of_not_ge hB
      by_cases hT : Real.sqrt Z ≤ 1423
      · exact rangeT_k7q2 (Real.sqrt Z) hBge hT
      · have h1423 : (1423:ℝ) ≤ Real.sqrt Z := le_of_not_ge hT
        by_cases hC : Real.sqrt Z ≤ 53560
        · have hRS := rs1962_theta_sqrt_lower_split_k7q2 (Real.sqrt Z) h1423 (le_trans hC (by norm_num))
          exact rangeC_k7q2 (Real.sqrt Z) (by linarith) hC hRS
        · have hCge : (53560:ℝ) ≤ Real.sqrt Z := le_of_not_ge hC
          by_cases hG : Real.sqrt Z ≤ 53693
          · have hRS := rs1962_theta_sqrt_lower_split_k7q2 (Real.sqrt Z) (by linarith) (le_trans hG (by norm_num))
            exact rangeG_k7q2 (Real.sqrt Z) hCge hG hRS
          · have hL : (53693:ℝ) ≤ Real.sqrt Z := le_of_not_ge hG
            have hRSt := rs1962_theta_sqrt_lower_split_k7q2 (Real.sqrt Z) (by linarith) ht1e8
            have hpow_ge : (1423:ℝ) ≤ (Real.sqrt Z) ^ ((2 : ℝ) / 3) := by
              refine le_rpow_two_thirds_k7q2 (T := 1423) (R := Real.sqrt Z) (t := Real.sqrt Z)
                (by linarith) (le_refl _) ?_
              have h2 : (53693:ℝ) ^ 2 ≤ (Real.sqrt Z) ^ 2 :=
                pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 53693) hL 2
              have hn : (1423:ℝ) ^ 3 ≤ (53693:ℝ) ^ 2 := by norm_num
              exact le_trans hn h2
            have hpow_le : (Real.sqrt Z) ^ ((2 : ℝ) / 3) ≤ 10 ^ 8 := by
              have h1 : (Real.sqrt Z) ^ ((2 : ℝ) / 3) ≤ (Real.sqrt Z) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
              rw [Real.rpow_one] at h1
              exact le_trans h1 ht1e8
            have hRS23 : (Real.sqrt Z) ^ ((2 : ℝ) / 3) -
                2 * Real.sqrt ((Real.sqrt Z) ^ ((2 : ℝ) / 3)) < θ ((Real.sqrt Z) ^ ((2 : ℝ) / 3)) :=
              rs1962_theta_sqrt_lower_split_k7q2 ((Real.sqrt Z) ^ ((2 : ℝ) / 3)) hpow_ge hpow_le
            exact large_range_leaf2_k7q2 (Real.sqrt Z) hL hRSt hRS23


/-- LEAF. Step three, the large argument theta lower bound: for every real
`x >= 10^8`, `theta x` is at least `0.998697 * x`. This removes the prime
power terms for the large range. -/
theorem theta_ge_target_large (x : ℝ) (hx : 10 ^ 8 ≤ x) :
    0.998697 * x ≤ θ x := by
  sorry

/-- The sealed lower bound assembled from the three leaves. -/
theorem schoenfeld_lower_split (Z : ℝ) (hZ : 121 ≤ Z) :
    0.998697 * √Z ≤ ψ Z - θ Z := by
  by_cases hbig : (10 : ℝ) ^ 16 ≤ Z
  · have hsqrt : (10 : ℝ) ^ 8 ≤ √Z := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      norm_num at hbig ⊢
      exact hbig
    have hL := theta_ge_target_large (√Z) hsqrt
    have hD := psi_sub_theta_terms_le Z (by linarith)
    have h1 := theta_nonneg (Z ^ ((1 : ℝ) / 3))
    have h2 := theta_nonneg (Z ^ ((1 : ℝ) / 4))
    have h3 := theta_nonneg (Z ^ ((1 : ℝ) / 5))
    have h4 := theta_nonneg (Z ^ ((1 : ℝ) / 6))
    linarith
  · have hZb : Z ≤ (10 : ℝ) ^ 16 := le_of_not_ge hbig
    have hT := theta_terms_ge_target_bounded Z hZ hZb
    have hD := psi_sub_theta_terms_le Z (by linarith)
    linarith

end LeanLab.RamareSaouter2003.Decomp290a
