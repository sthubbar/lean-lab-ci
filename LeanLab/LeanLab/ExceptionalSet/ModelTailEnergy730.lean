import LeanLab.ExceptionalSet.Decomp522a
import LeanLab.ExceptionalSet.OddModelEnergy730
import LeanLab.ExceptionalSet.PintzAlthofer2026Sup
import LeanLab.ExceptionalSet.TotientPower730

/-!
Pintz and Althöfer 2026 page 8 display 4.14. The high frequency tail of the cut arc model.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwHighTail

open Finset Real MeasureTheory AddCircle
open LeanLab.ExceptionalSet.PintzAlthofer2026Model
open LeanLab.ExceptionalSet.PintzAlthofer2026Beta (mInt vTrunc)
open LeanLab.ExceptionalSet.PintzAlthofer2026Sup (int_norm_prof_le card_reduced)
open LeanLab.Routes.R5060 (bS bS_apply)

private theorem arc_fourier_decay {X B n : ℝ} (hX : 0 < X) (hB : 0 ≤ B) (hn : 0 < n) :
    ‖∫ β in Set.Ioc (-B) B, mInt X n β‖ ≤ (2 + 4 * π ^ 2) * X ^ 2 / n := by
  let c : ℂ := ((2 * π : ℝ) : ℂ) * Complex.I
  let z : ℝ → ℂ := fun β => ((1 / X : ℝ) : ℂ) - c * β
  let d : ℂ := ((-2 * π * n : ℝ) : ℂ) * Complex.I
  let E : ℝ → ℂ := fun β => Complex.exp (d * β)
  let G : ℝ → ℂ := fun β => E β / d
  let P' : ℝ → ℂ := fun β => 2 * c / (z β) ^ 3
  have hpi : 0 < π := Real.pi_pos
  have hzne : ∀ β, z β ≠ 0 := by
    intro β
    convert den_ne hX β using 1
    dsimp [z, c]
    push_cast
    ring_nf
  have hd : ‖d‖ = 2 * π * n := by
    dsimp [d]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [show -2 * π * n = -(2 * π * n) by ring, abs_neg, abs_of_pos (by positivity)]
  have hdne : d ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hd]
    positivity
  have hc : ‖c‖ = 2 * π := by
    simp [c, Complex.norm_real, Real.norm_eq_abs]
  have heval : ∀ β, E β = Complex.exp (((-2 * π * n * β : ℝ) : ℂ) * Complex.I) := by
    intro β
    dsimp [E, d]
    congr 1
    push_cast
    ring
  have hE : ∀ β, ‖E β‖ = 1 := by
    intro β
    rw [heval, Complex.norm_exp_ofReal_mul_I]
  have hf : ∀ β, prof X β = 1 / (z β) ^ 2 := by
    intro β
    unfold prof
    dsimp [z, c]
    push_cast
    ring
  have hzderiv : ∀ β, HasDerivAt z (-c) β := by
    intro β
    convert (hasDerivAt_const β ((1 / X : ℝ) : ℂ)).sub
      (((hasDerivAt_id β).ofReal_comp).const_mul c) using 1
    · funext t; simp [z]
    · simp
  have hpderiv : ∀ β, HasDerivAt (prof X) (P' β) β := by
    intro β
    have H := ((hzderiv β).pow 2).inv (pow_ne_zero 2 (hzne β))
    rw [show prof X = (fun t => ((z t) ^ 2)⁻¹) by funext t; rw [hf t, one_div]]
    convert H using 1
    dsimp [P']
    field_simp [hzne β]
  have hederiv : ∀ β, HasDerivAt E (E β * d) β := by
    intro β
    simpa [E, mul_comm] using (((hasDerivAt_id β).ofReal_comp).const_mul d).cexp
  have hgderiv : ∀ β, HasDerivAt G (E β) β := by
    intro β
    simpa [G, hdne] using (hederiv β).div_const d
  have hEcont : Continuous E := by dsimp [E]; fun_prop
  have hGcont : Continuous G := hEcont.div_const d
  have hzcont : Continuous z := by dsimp [z]; fun_prop
  have hpcont : Continuous P' := continuous_const.div (hzcont.pow 3) (fun β => pow_ne_zero 3 (hzne β))
  have hpart := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -B) (b := B) (continuous_prof hX).continuousOn hGcont.continuousOn
    (fun β _ => hpderiv β) (fun β _ => hgderiv β)
    (hpcont.intervalIntegrable _ _) (hEcont.intervalIntegrable _ _)
  have hmatch : (fun β => prof X β * E β) = mInt X n := by
    funext β
    rw [mInt, ← heval, mul_comm]
    rfl
  rw [hmatch, intervalIntegral.integral_of_le (by linarith)] at hpart
  rw [hpart]
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hdne
  have hboundG : ∀ β, ‖G β‖ = 1 / ‖d‖ := by
    intro β
    rw [show G β = E β / d by rfl, norm_div, hE]
  have hzlower : ∀ β, 1 / X ≤ ‖z β‖ := by
    intro β
    have h := Complex.re_le_norm (z β)
    have hzre : (z β).re = 1 / X := by simp [z, c, Complex.mul_re]
    rwa [hzre] at h
  have hP' : ∀ β, ‖P' β‖ ≤ 4 * π * X * ‖prof X β‖ := by
    intro β
    have hzpos : 0 < ‖z β‖ := norm_pos_iff.mpr (hzne β)
    have hz : 1 ≤ X * ‖z β‖ := by
      have h := mul_le_mul_of_nonneg_left (hzlower β) hX.le
      rwa [mul_one_div_cancel hX.ne'] at h
    rw [show P' β = 2 * c / z β ^ 3 by rfl, hf β]
    have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
    simp only [norm_mul, htwo, norm_div, norm_pow, norm_one, hc]
    rw [div_le_iff₀ (by positivity)]
    calc
      _ = 4 * π := by ring
      _ ≤ (4 * π) * (X * ‖z β‖) := le_mul_of_one_le_right (by positivity) hz
      _ = _ := by field_simp
  have hR : ‖∫ β in (-B)..B, P' β * G β‖ ≤ (4 * π * X / ‖d‖) * (π * X) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hg1 : IntegrableOn (fun β => ‖P' β * G β‖) (Set.Ioc (-B) B) :=
      (hpcont.mul hGcont).norm.integrableOn_Ioc
    have hg2 : IntegrableOn (fun β => (4 * π * X / ‖d‖) * ‖prof X β‖) (Set.Ioc (-B) B) :=
      ((continuous_prof hX).norm.const_mul (4 * π * X / ‖d‖)).integrableOn_Ioc
    calc
      _ ≤ ∫ β in Set.Ioc (-B) B, (4 * π * X / ‖d‖) * ‖prof X β‖ := by
        apply setIntegral_mono_on hg1 hg2 measurableSet_Ioc
        intro β _
        rw [norm_mul, hboundG]
        exact (mul_le_mul_of_nonneg_right (hP' β) (by positivity)).trans_eq (by ring)
      _ = (4 * π * X / ‖d‖) * ∫ β in Set.Ioc (-B) B, ‖prof X β‖ := by rw [integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (int_norm_prof_le hX hB) (by positivity)
  have hpoint : ∀ β, ‖prof X β * G β‖ ≤ X ^ 2 / ‖d‖ := by
    intro β
    rw [norm_mul, hboundG]
    simp only [div_eq_mul_inv, one_mul]
    exact mul_le_mul_of_nonneg_right (norm_prof_le hX β) (inv_nonneg.mpr hdpos.le)
  have hdn : n ≤ ‖d‖ := by rw [hd]; nlinarith [Real.pi_gt_three]
  calc
    _ ≤ (‖prof X B * G B‖ + ‖prof X (-B) * G (-B)‖) +
        ‖∫ β in (-B)..B, P' β * G β‖ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (X ^ 2 / ‖d‖ + X ^ 2 / ‖d‖) + (4 * π * X / ‖d‖) * (π * X) :=
      add_le_add (add_le_add (hpoint B) (hpoint (-B))) hR
    _ = (2 + 4 * π ^ 2) * X ^ 2 / ‖d‖ := by ring
    _ ≤ (2 + 4 * π ^ 2) * X ^ 2 / n := div_le_div_of_nonneg_left (by positivity) hn hdn

private theorem model_weight_le (n q : ℕ) (hq : 1 ≤ q) :
    ‖(bS n q : ℂ)‖ ≤ 1 / (q.totient : ℝ) := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hram : ‖(LeanLab.HeathBrown1985.ramanujan q n : ℂ)‖ ≤ (q.totient : ℝ) := by
    rw [← ramanujan_neg hq, ← card_reduced]
    refine (norm_sum_le _ _).trans ?_
    simp [fourier_apply]
  have hμ : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
  have hμ2 : (ArithmeticFunction.moebius q : ℝ) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hμ 2
  have hram' : |LeanLab.HeathBrown1985.ramanujan q n| ≤ (q.totient : ℝ) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hram
  rw [Complex.norm_real, Real.norm_eq_abs, bS_apply hq, abs_div, abs_mul,
    abs_of_nonneg (sq_nonneg (q.totient : ℝ)),
    abs_of_nonneg (sq_nonneg (ArithmeticFunction.moebius q : ℝ))]
  calc
    _ ≤ (1 * (q.totient : ℝ)) / (q.totient : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul hμ2 hram' (abs_nonneg _) zero_le_one) (by positivity)
    _ = _ := by field_simp

private theorem sum_inverse_totient_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ Q : ℕ, 1 ≤ Q →
    (∑ q ∈ Icc 1 Q, (1 : ℝ) / q.totient) ≤ D * Real.sqrt Q := by
  obtain ⟨D, hD, htot⟩ := totient_lower_power (1 / 4) (by norm_num)
  refine ⟨5 * D, by positivity, fun Q hQ => ?_⟩
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQp : 1 ≤ (Q : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hQ1 (by norm_num)
  have hlog := Real.log_le_rpow_div (show (0 : ℝ) ≤ Q by positivity) (show (0 : ℝ) < 1 / 4 by norm_num)
  have hharm := harmonic_le_one_add_log Q
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hharm
  have hharm' : (∑ q ∈ Icc 1 Q, (1 : ℝ) / q) ≤ 5 * (Q : ℝ) ^ (1 / 4 : ℝ) := by
    simp_rw [one_div]
    linarith
  have hterm : ∀ q ∈ Icc 1 Q, (1 : ℝ) / q.totient ≤ (D * (Q : ℝ) ^ (1 / 4 : ℝ)) * (1 / (q : ℝ)) := by
    intro q hq
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
    have hcast : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
    have hp := Real.rpow_le_rpow hq0.le hcast (by norm_num : 0 ≤ (1 / 4 : ℝ))
    rw [mul_one_div, div_le_div_iff₀ hφ hq0, one_mul]
    calc
      (q : ℝ) ≤ D * (q.totient : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) := htot q hq1
      _ = (D * (q : ℝ) ^ (1 / 4 : ℝ)) * (q.totient : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hD) hφ.le
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (D * (Q : ℝ) ^ (1 / 4 : ℝ)) * (1 / (q : ℝ)) := sum_le_sum hterm
    _ = (D * (Q : ℝ) ^ (1 / 4 : ℝ)) * ∑ q ∈ Icc 1 Q, 1 / (q : ℝ) := (mul_sum ..).symm
    _ ≤ (D * (Q : ℝ) ^ (1 / 4 : ℝ)) * (5 * (Q : ℝ) ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hharm' (by positivity)
    _ = 5 * D * Real.sqrt Q := by
      rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num,
        Real.rpow_add (show (0 : ℝ) < Q by linarith)]
      ring

private theorem sum_positive_inverse_square_tail (S : Finset ℤ) {N : ℕ} (hN : 0 < N)
    (hS : ∀ n ∈ S, (N : ℤ) < n) :
    (∑ n ∈ S, ((n : ℝ) ^ 2)⁻¹) ≤ ((N : ℝ))⁻¹ := by
  have hnat : ∀ n ∈ S, (n.toNat : ℤ) = n := fun n hn => Int.toNat_of_nonneg (by have := hS n hn; omega)
  have himg : S.image Int.toNat ⊆ Ioc N (max N (S.sup Int.toNat)) := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    have hlt := hS n hn
    rw [← hnat n hn] at hlt
    exact mem_Ioc.mpr ⟨by exact_mod_cast hlt, (Finset.le_sup (f := Int.toNat) hn).trans (le_max_right _ _)⟩
  have hsum : (∑ n ∈ S, ((n : ℝ) ^ 2)⁻¹) = ∑ k ∈ S.image Int.toNat, ((k : ℝ) ^ 2)⁻¹ := by
    rw [Finset.sum_image (fun a ha b hb hab => by rw [← hnat a ha, ← hnat b hb, hab])]
    refine sum_congr rfl fun n hn => ?_
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => ((z : ℝ) ^ 2)⁻¹) (hnat n hn).symm
  rw [hsum]
  calc
    _ ≤ ∑ k ∈ Ioc N (max N (S.sup Int.toNat)), ((k : ℝ) ^ 2)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
    _ ≤ (N : ℝ)⁻¹ - ((max N (S.sup Int.toNat) : ℕ) : ℝ)⁻¹ :=
      sum_Ioc_inv_sq_le_sub hN.ne' (le_max_left _ _)
    _ ≤ (N : ℝ)⁻¹ := sub_le_self _ (by positivity)

/-- Pintz and Althöfer 2026 page 8 display 4.14. Integration by parts on the cut arcs
and the elementary totient bound give the model tail energy above X squared. -/
theorem model_tail_energy :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then
        ‖fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2 else 0)
        ≤ C * (X : ℝ) ^ (5 / 2 : ℝ) := by
  obtain ⟨D, hD, htot⟩ := sum_inverse_totient_bound
  let K := (2 + 4 * π ^ 2) * D
  refine ⟨K ^ 2, sq_nonneg _, 4, fun X hX => ?_⟩
  let Q := X.sqrt
  have hQ2 : 2 ≤ Q := Nat.le_sqrt'.mpr (by simpa using hX)
  have hQ2R : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
  have hQsq : (Q : ℝ) ^ 2 ≤ X := by exact_mod_cast Nat.sqrt_le' X
  have hQnonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hcut : (2 : ℝ) * Q ≤ X := by nlinarith [mul_le_mul_of_nonneg_right hQ2R hQnonneg]
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  let M := K * (X : ℝ) ^ 2 * Real.sqrt Q
  have hcoeff : ∀ n : ℕ, 0 < n →
      ‖fourierCoeff (Vfun X Q Q) n‖ ≤ M / (n : ℝ) := by
    intro n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [fourierCoeff_Vfun hX0 hQnonneg hcut, vTrunc]
    let J := (2 + 4 * π ^ 2) * (X : ℝ) ^ 2 / (n : ℝ)
    calc
      _ ≤ ∑ q ∈ Icc 1 Q, (1 / (q.totient : ℝ)) * J := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
        have hq1 := (Finset.mem_Icc.1 hq).1
        rw [norm_mul]
        exact mul_le_mul (model_weight_le n q hq1)
          (arc_fourier_decay hX0 (by positivity) hnR) (norm_nonneg _) (by positivity)
      _ = J * ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) := by simp_rw [mul_comm _ J]; rw [mul_sum]
      _ ≤ J * (D * Real.sqrt Q) := mul_le_mul_of_nonneg_left (htot Q (by omega)) (by positivity)
      _ = M / (n : ℝ) := by dsimp [J, M, K]; ring
  have hfinite : ∀ S : Finset ℤ,
      (∑ n ∈ S, if ((X ^ 2 : ℕ) : ℤ) < n then
        ‖fourierCoeff (Vfun X Q Q) n‖ ^ 2 else 0) ≤ M ^ 2 / (X : ℝ) ^ 2 := by
    intro S
    rw [← Finset.sum_filter]
    let T := S.filter (fun n : ℤ => ((X ^ 2 : ℕ) : ℤ) < n)
    have hT : ∀ n ∈ T, ((X ^ 2 : ℕ) : ℤ) < n := fun n hn => (mem_filter.mp hn).2
    calc
      _ ≤ ∑ n ∈ T, M ^ 2 * ((n : ℝ) ^ 2)⁻¹ := by
        refine sum_le_sum fun n hn => ?_
        have hzn := hT n hn
        have hn0 : 0 < n := by omega
        have hnn : 0 < n.toNat := by omega
        have hie : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn0.le
        have hre : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast hie
        have hh := hcoeff n.toNat hnn
        rw [hie, hre] at hh
        calc
          _ ≤ (M / (n : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
          _ = _ := by rw [div_pow, div_eq_mul_inv]
      _ = M ^ 2 * ∑ n ∈ T, ((n : ℝ) ^ 2)⁻¹ := (mul_sum ..).symm
      _ ≤ M ^ 2 * (((X ^ 2 : ℕ) : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_positive_inverse_square_tail T (by positivity) hT) (sq_nonneg _)
      _ = _ := by push_cast; rw [div_eq_mul_inv]
  have hsum := Real.tsum_le_of_sum_le (fun n => by split_ifs <;> positivity) hfinite
  refine hsum.trans ?_
  have hQsqrt : (Q : ℝ) ≤ Real.sqrt X := (Real.le_sqrt hQnonneg hX0.le).2 hQsq
  calc
    _ = K ^ 2 * (X : ℝ) ^ 2 * (Q : ℝ) := by
      dsimp [M]
      simp only [mul_pow, Real.sq_sqrt hQnonneg]
      field_simp
    _ ≤ K ^ 2 * (X : ℝ) ^ 2 * Real.sqrt X := mul_le_mul_of_nonneg_left hQsqrt (by positivity)
    _ = K ^ 2 * (X : ℝ) ^ (5 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num,
        Real.rpow_add hX0, Real.rpow_two]
      ring


/-! P0029 pages 12 and 13, and Pintz and Althöfer page 8. -/

open LeanLab.Routes.R5060 (bS)
open LeanLab.ExceptionalSet.BG2026.Decomp522a
open LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwShort (odd_truncated_weight)
open LeanLab.ExceptionalSet.PintzAlthofer2026Beta (vTrunc_approx)
open LeanLab.ExceptionalSet.PintzAlthofer2026Coef (abs_bS_le)
open LeanLab.ExceptionalSet.PintzAlthofer2026Sum415 (sum415)
open LeanLab.ExceptionalSet.PintzAlthofer2026Sup (geom_le)

private noncomputable def cutModelMain (X n : ℕ) : ℂ :=
  (((n : ℝ) * Real.exp (-(n : ℝ) / X) * ∑ q ∈ Icc 1 X.sqrt, bS n q : ℝ) : ℂ)

private theorem square_exp_weight (t : ℝ) (ht : 0 ≤ t) :
    t ^ 2 * Real.exp (-t) ≤ 2 := by
  have h := Real.pow_div_factorial_le_exp t ht 2
  have hh : t ^ 2 ≤ 2 * Real.exp t := by
    norm_num at h
    linarith
  have hmul := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-t)).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

set_option maxHeartbeats 800000 in
private theorem middle_coefficient_bounds (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 4 ≤ X → ∀ n : ℕ, 1 ≤ n → n ≤ X ^ 2 →
      let V := fourierCoeff (Vfun X X.sqrt X.sqrt) n
      let M := cutModelMain X n
      let T := (n : ℝ) / X
      let A : ℂ := (((if Even n then Sing n else 0) * (n : ℝ) * Real.exp (-T) : ℝ) : ℂ)
      ‖V - M‖ ≤ C * (X : ℝ) ^ (1 / 2 + ε / 2) ∧
      ‖V - M‖ ≤ C * (X : ℝ) ^ (2 + ε / 2) / (n : ℝ) ∧
      ‖M - A‖ ≤ C * (X : ℝ) ^ (3 / 4 + ε / 2) * (T * Real.exp (-T)) := by
  let δ := ε / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨D, hD, hdiv⟩ := divisor_square_power δ hδ
  obtain ⟨A₀, hA₀, h415⟩ := sum415
  obtain ⟨F₀, hF₀, htot⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  let L := 1 + 1 / Real.log 2
  let G := (1 + 2 / δ) ^ 2
  let K₁ := A₀ * Real.exp 1 * L * D * G
  let K₂ := F₀ * (1 + 1 / δ)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁, L, G]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
  let C := 2 * K₁ + (4 + 4 * π ^ 2) * K₂ + 24 * D
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpK : 0 ≤ (4 + 4 * π ^ 2) * K₂ := by positivity
  have hC₁ : 2 * K₁ ≤ C := by dsimp [C]; linarith only [hpK, hD]
  have hC₂ : (4 + 4 * π ^ 2) * K₂ ≤ C := by dsimp [C]; linarith only [hK₁, hD]
  have hC₃ : 24 * D ≤ C := by dsimp [C]; linarith only [hK₁, hpK]
  refine ⟨C, hC, fun X hX n hn hnX => ?_⟩
  let Q := X.sqrt
  obtain ⟨hQ2, hQX, hQband, hfour⟩ := sqrt_cutoff_bounds X hX
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have h2Q : (2 : ℝ) * Q ≤ X := by exact_mod_cast hQband
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogQ := Real.log_natCast_nonneg Q
  have hlogX := Real.log_nonneg hX1
  have hlogQX : Real.log Q ≤ Real.log X := Real.log_le_log hQ0 (by exact_mod_cast hQX)
  have hdivisor : (n.divisors.card : ℝ) ^ 2 ≤ D * (X : ℝ) ^ (2 * δ) := by
    have h := hdiv n (X ^ 2) hn hnX
    have he : ((↑(X ^ 2) : ℝ)) ^ δ = (X : ℝ) ^ (2 * δ) := by
      push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
      norm_cast
    rwa [he] at h
  have hlog_factor : (1 + Real.log Q / Real.log 2) * (1 + Real.log Q) ≤
      L * (1 + Real.log X) ^ 2 := by
    have h := div_le_div_of_nonneg_right hlogQX hlog2.le
    have h' : 1 + Real.log Q / Real.log 2 ≤ L * (1 + Real.log X) := by
      calc
        _ ≤ 1 + Real.log X / Real.log 2 := add_le_add le_rfl h
        _ ≤ _ := by dsimp [L]; simp only [div_eq_mul_inv, one_mul];
                       nlinarith only [inv_nonneg.mpr hlog2.le, hlogX]
    calc
      _ ≤ (L * (1 + Real.log X)) * (1 + Real.log X) :=
        mul_le_mul h' (add_le_add le_rfl hlogQX) (by positivity) (by dsimp [L]; positivity)
      _ = _ := by ring
  have hweighted : ∑ q ∈ Icc 1 Q, (q : ℝ) * |bS n q| ≤ K₁ * (X : ℝ) ^ (ε / 2) := by
    have he : 2 * δ + δ ≤ ε / 2 := by dsimp [δ]; linarith
    calc
      _ ≤ ∑ q ∈ Icc 1 Q, (q : ℝ) * |LeanLab.HeathBrown1985.ramanujan q n| / (q.totient : ℝ) ^ 2 := by
        refine sum_le_sum fun q hq => ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (abs_bS_le n q (mem_Icc.mp hq).1) (Nat.cast_nonneg _)
      _ ≤ A₀ * (Real.exp 1 * (1 + Real.log Q / Real.log 2)) * (n.divisors.card : ℝ) ^ 2 * (1 + Real.log Q) :=
        h415 n Q hn
      _ = (A₀ * Real.exp 1 * (n.divisors.card : ℝ) ^ 2) *
          ((1 + Real.log Q / Real.log 2) * (1 + Real.log Q)) := by ring
      _ ≤ (A₀ * Real.exp 1 * (D * (X : ℝ) ^ (2 * δ))) * (L * (G * (X : ℝ) ^ δ)) := by
        have hL : 0 ≤ L := by dsimp [L]; positivity
        have hlog := hlog_factor.trans (mul_le_mul_of_nonneg_left (log_square_power δ hδ hX1) hL)
        gcongr
      _ = K₁ * (X : ℝ) ^ (2 * δ + δ) := by rw [Real.rpow_add hX0]; dsimp [K₁]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 he) hK₁
  have hsmall_weight : ∑ q ∈ Icc 1 Q, (1 : ℝ) / q.totient ≤ K₂ * (X : ℝ) ^ (ε / 2) := by
    have hlog := hlogQX.trans (Real.log_le_rpow_div hX0.le hδ)
    have ha := Real.one_le_rpow hX1 hδ.le
    calc
      _ ≤ F₀ * (1 + Real.log Q) := htot Q
      _ ≤ F₀ * ((X : ℝ) ^ δ + (X : ℝ) ^ δ / δ) := mul_le_mul_of_nonneg_left (add_le_add ha hlog) hF₀.le
      _ = K₂ * (X : ℝ) ^ δ := by dsimp [K₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp [δ]; linarith)) hK₂
  let u := (n : ℝ) * Real.exp (-(n : ℝ) / X)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hun : u ≤ 2 * (X : ℝ) ^ 2 / n := by
    rw [le_div_iff₀ hn0]
    have h := mul_le_mul_of_nonneg_left (square_exp_weight ((n : ℝ) / X) (by positivity)) (sq_nonneg (X : ℝ))
    calc
      _ = (X : ℝ) ^ 2 * (((n : ℝ) / X) ^ 2 * Real.exp (-(n : ℝ) / X)) := by
        dsimp [u]; field_simp
      _ ≤ _ := by simpa [mul_comm, neg_div] using h
  let w : ℕ → ℂ := fun q => (bS n q : ℂ)
  have hcutMain : cutModelMain X n = (u : ℂ) * ∑ q ∈ Icc 1 Q, w q := by
    simp [cutModelMain, u, Q, w]
  have hcoeff : fourierCoeff (Vfun X Q Q) n = vTrunc X Q Q w n :=
    fourierCoeff_Vfun hX0 hQ0.le h2Q Q n
  have hden : (X : ℝ) / (2 * π ^ 2 * Q) ≤ 2 * Real.sqrt X := by
    have hp : (1 : ℝ) ≤ 2 * π ^ 2 := by nlinarith only [Real.pi_gt_three]
    have hqd : (Q : ℝ) ≤ 2 * π ^ 2 * Q := by simpa using mul_le_mul_of_nonneg_right hp hQ0.le
    refine (div_le_div_of_nonneg_left hX0.le hQ0 hqd).trans ?_
    have hr : Real.sqrt X ≤ 2 * (Q : ℝ) := (Real.sqrt_le_left (by positivity : 0 ≤ (2 : ℝ) * Q)).2 (by nlinarith only [hfour])
    rw [div_le_iff₀ hQ0]
    calc
      (X : ℝ) = Real.sqrt X * Real.sqrt X := by rw [← pow_two, Real.sq_sqrt hX0.le]
      _ ≤ Real.sqrt X * (2 * Q) := mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg X)
      _ = _ := by ring
  dsimp only
  change ‖fourierCoeff (Vfun X Q Q) n - cutModelMain X n‖ ≤ C * _ ∧
    ‖fourierCoeff (Vfun X Q Q) n - cutModelMain X n‖ ≤ C * _ / (n : ℝ) ∧
    ‖cutModelMain X n - _‖ ≤ C * _ * _
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoeff, hcutMain]
    have he := vTrunc_approx hX0 hQ0 hn0 Q w
    have heq : (∑ q ∈ Icc 1 Q, ‖w q‖ * (q * (X : ℝ) / (2 * π ^ 2 * Q))) =
        ((X : ℝ) / (2 * π ^ 2 * Q)) * ∑ q ∈ Icc 1 Q, (q : ℝ) * |bS n q| := by
      rw [mul_sum]
      refine sum_congr rfl fun q _ => ?_
      simp only [w, Complex.norm_real, Real.norm_eq_abs]
      ring
    rw [heq] at he
    calc
      _ ≤ _ := he
      _ ≤ (2 * Real.sqrt X) * (K₁ * (X : ℝ) ^ (ε / 2)) := mul_le_mul hden hweighted (by positivity) (by positivity)
      _ = (2 * K₁) * (X : ℝ) ^ (1 / 2 + ε / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_add hX0]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₁ (by positivity)
  · rw [hcoeff, hcutMain]
    let R := (X : ℝ) ^ 2 / (n : ℝ)
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hv : ‖vTrunc X Q Q w n‖ ≤ ((2 + 4 * π ^ 2) * R) * ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) := by
      unfold vTrunc
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
      rw [norm_mul, mul_comm]
      have ha := arc_fourier_decay hX0 (show 0 ≤ (Q : ℝ) / (q * (X : ℝ)) by positivity) hn0
      exact mul_le_mul (ha.trans_eq (by dsimp [R]; ring)) (model_weight_le n q (mem_Icc.mp hq).1)
        (norm_nonneg _) (by positivity)
    have hw : ‖∑ q ∈ Icc 1 Q, w q‖ ≤ ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) :=
      (norm_sum_le _ _).trans (sum_le_sum fun q hq => model_weight_le n q (mem_Icc.mp hq).1)
    have hM : ‖(u : ℂ) * ∑ q ∈ Icc 1 Q, w q‖ ≤ (2 * R) * ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]
      exact mul_le_mul (hun.trans_eq (by dsimp [R]; ring)) hw (norm_nonneg _) (by positivity)
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add hv hM
      _ = ((4 + 4 * π ^ 2) * R) * ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) := by ring
      _ ≤ ((4 + 4 * π ^ 2) * R) * (K₂ * (X : ℝ) ^ (ε / 2)) := mul_le_mul_of_nonneg_left hsmall_weight (by positivity)
      _ = ((4 + 4 * π ^ 2) * K₂) * (X : ℝ) ^ (2 + ε / 2) / (n : ℝ) := by
        rw [Real.rpow_add hX0, Real.rpow_two]; dsimp [R]; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC₂ (by positivity)) hn0.le
  · have hmain : ‖(∑ q ∈ Icc 1 Q, bS n q) - (if Even n then Sing n else 0)‖ ≤
        12 * (n.divisors.card : ℝ) ^ 2 / Real.sqrt Q := by
      by_cases he : Even n
      · rw [ite_eq_left he]; exact singular_partial_error n Q hn he (by omega)
      · rw [ite_eq_right he, sub_zero, Real.norm_eq_abs]; exact odd_truncated_weight n Q hn he hQ2
    have hcast : cutModelMain X n - (((if Even n then Sing n else 0) * (n : ℝ) *
        Real.exp (-((n : ℝ) / X)) : ℝ) : ℂ) =
        ((u * ((∑ q ∈ Icc 1 Q, bS n q) - (if Even n then Sing n else 0)) : ℝ) : ℂ) := by
      unfold cutModelMain
      dsimp [u, Q]
      push_cast
      simp only [neg_div]
      ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hu, ← Real.norm_eq_abs]
    let v := (n : ℝ) / X * Real.exp (-((n : ℝ) / X))
    have hv : 0 ≤ v := by dsimp [v]; positivity
    have hs := (sqrt_cutoff_quotients X hX).2
    calc
      _ ≤ u * (12 * (n.divisors.card : ℝ) ^ 2 / Real.sqrt Q) := mul_le_mul_of_nonneg_left hmain hu
      _ = (12 * v) * (((X : ℝ) / Real.sqrt Q) * (n.divisors.card : ℝ) ^ 2) := by dsimp [u, v]; simp only [neg_div]; field_simp
      _ ≤ (12 * v) * ((2 * (X : ℝ) ^ (3 / 4 : ℝ)) * (D * (X : ℝ) ^ (2 * δ))) := by gcongr
      _ = (24 * D) * (X : ℝ) ^ (3 / 4 + 2 * δ) * v := by rw [Real.rpow_add hX0]; ring
      _ ≤ _ := by
        have hp := Real.rpow_le_rpow_of_exponent_le hX1 (show 3 / 4 + 2 * δ ≤ 3 / 4 + ε / 2 by dsimp [δ]; linarith)
        exact mul_le_mul_of_nonneg_right (mul_le_mul hC₃ hp (by positivity) hC) hv

private theorem damping_sum_le (X : ℕ) (hX : 1 ≤ X) (S : Finset ℤ)
    (hS : ∀ n ∈ S, 0 ≤ n ∧ n ≤ ((X ^ 2 : ℕ) : ℤ)) :
    (∑ n ∈ S, Real.exp (-(n.toNat : ℝ) / X)) ≤ 2 * (X : ℝ) := by
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx : (0 : ℝ) < X := by linarith
  let r := Real.exp (-1 / (X : ℝ))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hx)
  have hinj : ∀ a ∈ S, ∀ b ∈ S, a.toNat = b.toNat → a = b := by
    intro a ha b hb hab
    have h₁ := Int.toNat_of_nonneg (hS a ha).1
    have h₂ := Int.toNat_of_nonneg (hS b hb).1
    omega
  have hsubset : S.image Int.toNat ⊆ range (X ^ 2 + 1) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    have h := hS m hm
    have h' := Int.toNat_of_nonneg h.1
    rw [mem_range]
    omega
  have hsum : (∑ n ∈ S, Real.exp (-(n.toNat : ℝ) / X)) = ∑ k ∈ S.image Int.toNat, r ^ k := by
    rw [sum_image hinj]
    refine sum_congr rfl fun n _ => ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hrbound : r ≤ 1 / (1 + 1 / (X : ℝ)) := by
    have he := Real.add_one_le_exp (1 / (X : ℝ))
    have hmul := mul_le_mul_of_nonneg_left he hr0
    have hprod : r * Real.exp (1 / (X : ℝ)) = 1 := by
      dsimp [r]
      rw [← Real.exp_add]
      simp [neg_div]
    rw [le_div_iff₀ (by positivity)]
    rw [hprod, add_comm (1 / (X : ℝ)) 1] at hmul
    exact hmul
  have hgap : 1 / (2 * (X : ℝ)) ≤ 1 - r := by
    have rbound : 1 / (1 + 1 / (X : ℝ)) = (X : ℝ) / ((X : ℝ) + 1) := by field_simp
    rw [rbound] at hrbound
    have hi : 1 / (2 * (X : ℝ)) ≤ 1 / ((X : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hj : 1 - (X : ℝ) / ((X : ℝ) + 1) = 1 / ((X : ℝ) + 1) := by field_simp; ring
    rw [← hj] at hi
    linarith
  rw [hsum]
  calc
    _ ≤ ∑ k ∈ range (X ^ 2 + 1), r ^ k := sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => pow_nonneg hr0 _)
    _ ≤ 1 / (1 - r) := geom_le hr0 hr1 _
    _ ≤ 2 * (X : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      have h := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 2 * (X : ℝ) by positivity)
      rwa [mul_one_div_cancel (by positivity : (2 * (X : ℝ)) ≠ 0)] at h

set_option maxHeartbeats 1200000 in
/-- P0029 pages 12 and 13 and Pintz and Althöfer page 8 display 4.14.
The exact middle model energy input follows by cutting at X to the three halves. -/
theorem model_middle_energy (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if (X : ℤ) < n ∧ n ≤ ((X ^ 2 : ℕ) : ℤ) then
        ‖(((if Even n.toNat then Sing n.toNat else 0) * (n.toNat : ℝ) *
            Real.exp (-(n.toNat : ℝ) / X) : ℝ) : ℂ) -
          fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2
        else 0)
        ≤ C * (X : ℝ) ^ (5 / 2 + ε) := by
  obtain ⟨C, hC, hcoeff⟩ := middle_coefficient_bounds ε hε
  refine ⟨16 * C ^ 2, by positivity, 4, fun X hX => ?_⟩
  have hx1n : 1 ≤ X := by omega
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast hx1n
  have hx : (0 : ℝ) < X := by linarith
  let A := C * (X : ℝ) ^ (1 / 2 + ε / 2)
  let B := C * (X : ℝ) ^ (2 + ε / 2)
  let D := C * (X : ℝ) ^ (3 / 4 + ε / 2)
  let R := (X : ℝ) ^ (3 / 2 : ℝ)
  let M := Nat.ceil R
  have hR : 1 ≤ R := Real.one_le_rpow hx1 (by norm_num)
  have hM1 : 1 ≤ M := Nat.one_le_ceil_iff.mpr (by linarith)
  have hRM : R ≤ (M : ℝ) := Nat.le_ceil _
  have hMupper : (M : ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hRpos : 0 < R := by linarith
  let W : ℤ → ℝ := fun n => if n ≤ (M : ℤ) then A ^ 2 else B ^ 2 * ((n : ℝ) ^ 2)⁻¹
  apply Real.tsum_le_of_sum_le (fun n => by split_ifs <;> positivity)
  intro S
  rw [← sum_filter]
  let T := S.filter (fun n : ℤ => (X : ℤ) < n ∧ n ≤ ((X ^ 2 : ℕ) : ℤ))
  have hT : ∀ n ∈ T, (X : ℤ) < n ∧ n ≤ ((X ^ 2 : ℕ) : ℤ) := fun n hn => (mem_filter.mp hn).2
  let F : ℤ → ℝ := fun n => ‖(((if Even n.toNat then Sing n.toNat else 0) * (n.toNat : ℝ) *
      Real.exp (-(n.toNat : ℝ) / X) : ℝ) : ℂ) - fourierCoeff (Vfun X X.sqrt X.sqrt) n‖ ^ 2
  change ∑ n ∈ T, F n ≤ _
  have hpoint : ∀ n ∈ T, F n ≤ 2 * W n + 4 * D ^ 2 * Real.exp (-(n.toNat : ℝ) / X) := by
    intro n hn
    have h := hT n hn
    have hnz : 0 ≤ n := by omega
    have hn1 : 1 ≤ n.toNat := by omega
    have hnX : n.toNat ≤ X ^ 2 := by omega
    have hnat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hnz
    have hnr : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast hnat
    obtain ⟨h₁, h₂, h₃⟩ := hcoeff X hX n.toNat hn1 hnX
    rw [hnat] at h₁ h₂
    let V := fourierCoeff (Vfun X X.sqrt X.sqrt) n
    let K := cutModelMain X n.toNat
    let t := (n.toNat : ℝ) / X
    let H : ℂ := (((if Even n.toNat then Sing n.toNat else 0) * (n.toNat : ℝ) *
      Real.exp (-(n.toNat : ℝ) / X) : ℝ) : ℂ)
    have hKV : ‖K - V‖ ^ 2 ≤ W n := by
      rw [norm_sub_rev]
      dsimp [W]
      split_ifs
      · exact pow_le_pow_left₀ (norm_nonneg _) h₁ 2
      · rw [hnr] at h₂
        have hh := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
        rwa [div_pow, div_eq_mul_inv] at hh
    have hHK : ‖H - K‖ ^ 2 ≤ 2 * D ^ 2 * Real.exp (-(n.toNat : ℝ) / X) := by
      have h3' : ‖H - K‖ ≤ D * (t * Real.exp (-t)) := by
        rw [norm_sub_rev]
        simpa only [H, K, t, D, neg_div] using h₃
      have ht : 0 ≤ t := by dsimp [t]; positivity
      calc
        _ ≤ (D * (t * Real.exp (-t))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3' 2
        _ = D ^ 2 * ((t ^ 2 * Real.exp (-t)) * Real.exp (-t)) := by ring
        _ ≤ D ^ 2 * (2 * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (square_exp_weight t ht) (Real.exp_pos _).le)
            (sq_nonneg _)
        _ = _ := by dsimp [t]; rw [neg_div]; ring
    have htriangle : ‖H - V‖ ^ 2 ≤ 2 * ‖H - K‖ ^ 2 + 2 * ‖K - V‖ ^ 2 := by
      have htri := norm_sub_le_norm_sub_add_norm_sub H K V
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖H - K‖ - ‖K - V‖)]
    change ‖H - V‖ ^ 2 ≤ _
    linarith only [htriangle, hHK, hKV]
  have hpow₁ : R * A ^ 2 = C ^ 2 * (X : ℝ) ^ (5 / 2 + ε) := by
    dsimp [R, A]
    rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
    rw [← mul_assoc, mul_comm ((X : ℝ) ^ (3 / 2 : ℝ)) (C ^ 2), mul_assoc, ← Real.rpow_add hx]
    congr 2
    push_cast
    ring
  have hpow₂ : B ^ 2 * R⁻¹ = C ^ 2 * (X : ℝ) ^ (5 / 2 + ε) := by
    dsimp [R, B]
    rw [mul_pow, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_neg hx.le, mul_assoc, ← Real.rpow_add hx]
    congr 2
    push_cast
    ring
  have hpow₃ : (X : ℝ) * D ^ 2 = C ^ 2 * (X : ℝ) ^ (5 / 2 + ε) := by
    dsimp [D]
    rw [mul_pow, ← Real.rpow_mul_natCast hx.le, ← mul_assoc, mul_comm (X : ℝ) (C ^ 2), mul_assoc]
    have he : (X : ℝ) * (X : ℝ) ^ ((3 / 4 + ε / 2) * ((2 : ℕ) : ℝ)) =
        (X : ℝ) ^ (5 / 2 + ε) := by
      rw [mul_comm, ← Real.rpow_add_one' hx.le (by positivity : (3 / 4 + ε / 2) * ((2 : ℕ) : ℝ) + 1 ≠ 0)]
      congr 1
      push_cast
      ring
    rw [he]
  have hWsum : (∑ n ∈ T, W n) ≤ 4 * (C ^ 2 * (X : ℝ) ^ (5 / 2 + ε)) := by
    let T₁ := T.filter (fun n : ℤ => n ≤ (M : ℤ))
    let T₂ := T.filter (fun n : ℤ => ¬ n ≤ (M : ℤ))
    have he₁ : (∑ n ∈ T₁, W n) = T₁.card * A ^ 2 := by
      have hp : ∀ n ∈ T₁, W n = A ^ 2 := fun n hn => ite_eq_left (mem_filter.mp hn).2
      rw [sum_congr rfl hp]
      simp
    have he₂ : (∑ n ∈ T₂, W n) = B ^ 2 * ∑ n ∈ T₂, ((n : ℝ) ^ 2)⁻¹ := by
      have hp : ∀ n ∈ T₂, W n = B ^ 2 * ((n : ℝ) ^ 2)⁻¹ := fun n hn => ite_eq_right (mem_filter.mp hn).2
      rw [sum_congr rfl hp, mul_sum]
    have hc : (T₁.card : ℝ) ≤ 3 * R := by
      have hsub : T₁ ⊆ Icc (0 : ℤ) M := by
        intro n hn
        obtain ⟨hnT, hnm⟩ := mem_filter.mp hn
        have ht := (hT n hnT).1
        exact mem_Icc.mpr ⟨by omega, hnm⟩
      have hh := card_le_card hsub
      rw [Int.card_Icc] at hh
      have hh' : T₁.card ≤ M + 1 := by omega
      have hcast : (T₁.card : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hh'
      linarith only [hcast, hMupper, hR]
    have ht₂ : (∑ n ∈ T₂, ((n : ℝ) ^ 2)⁻¹) ≤ R⁻¹ :=
      (sum_positive_inverse_square_tail T₂ (by omega) (fun n hn => lt_of_not_ge (mem_filter.mp hn).2)).trans
        (by simpa only [one_div] using one_div_le_one_div_of_le hRpos hRM)
    calc
      _ = (∑ n ∈ T₁, W n) + ∑ n ∈ T₂, W n := (sum_filter_add_sum_filter_not T _ W).symm
      _ ≤ (3 * R) * A ^ 2 + B ^ 2 * R⁻¹ := by
        rw [he₁, he₂]
        exact add_le_add (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
          (mul_le_mul_of_nonneg_left ht₂ (sq_nonneg _))
      _ = _ := by rw [mul_assoc, hpow₁, hpow₂]; ring
  have hEsum := damping_sum_le X hx1n T (fun n hn => ⟨by have := (hT n hn).1; omega, (hT n hn).2⟩)
  calc
    _ ≤ (∑ n ∈ T, (2 * W n + 4 * D ^ 2 * Real.exp (-(n.toNat : ℝ) / X))) := sum_le_sum hpoint
    _ = 2 * (∑ n ∈ T, W n) + (4 * D ^ 2) * (∑ n ∈ T, Real.exp (-(n.toNat : ℝ) / X)) := by
      rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 2 * (4 * (C ^ 2 * (X : ℝ) ^ (5 / 2 + ε))) + 4 * D ^ 2 * (2 * (X : ℝ)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hWsum (by norm_num))
        (mul_le_mul_of_nonneg_left hEsum (by positivity))
    _ = _ := by
      rw [show 4 * D ^ 2 * (2 * (X : ℝ)) = 8 * ((X : ℝ) * D ^ 2) by ring, hpow₃]
      ring

end LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwHighTail

#print axioms LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwHighTail.model_tail_energy
#print axioms LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwHighTail.model_middle_energy
