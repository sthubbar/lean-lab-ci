import LeanLab.ExceptionalSet.PrimeEnergy739
import LeanLab.ExceptionalSet.PintzAlthofer2026Sup
import LeanLab.ExceptionalSet.DQLemma9Decisions

/-!
Fourier decay of the cut arc model of Pintz and Althöfer, pages 7 and 8.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwHighTail

open Finset Real MeasureTheory Filter AddCircle
open LeanLab.Routes.R5060
open LeanLab.ExceptionalSet.PintzAlthofer2026Model
open LeanLab.ExceptionalSet.PintzAlthofer2026Beta (mInt vTrunc)
open LeanLab.ExceptionalSet.PintzAlthofer2026Sup (int_norm_prof_le card_reduced)
open LeanLab.ExceptionalSet.PintzAlthofer2026Coef (abs_bS_le)

/-- One integration by parts gives inverse frequency decay uniformly in the arc width. -/
theorem truncated_profile_frequency_bound {X B n : ℝ} (hX : 0 < X) (hB : 0 ≤ B) (hn : 0 < n) :
    ‖∫ x in Set.Ioc (-B) B, mInt X n x‖ ≤ (2+4*π^2)*X^2/n := by
  let l : ℂ := ((-2 * π : ℝ) : ℂ) * Complex.I
  let k : ℂ := (n : ℂ) * l
  let z := fun x : ℝ => ((1 / X : ℝ) : ℂ) + l * (x : ℂ)
  let w := fun x : ℝ => (z x)⁻¹
  let v := fun x : ℝ => (w x)^2
  let d := fun x : ℝ => -2*l*(w x)^3
  let u := fun x : ℝ => Complex.exp (k * (x : ℂ))
  have hzn (x : ℝ) : 1 / X ≤ ‖z x‖ := by
    calc 1 / X = (z x).re := by simp [z, l, Complex.mul_re, Complex.mul_im]
         _ ≤ _ := Complex.re_le_norm _
  have hz (x : ℝ) : z x ≠ 0 := norm_ne_zero_iff.mp
    (ne_of_gt ((one_div_pos.mpr hX).trans_le (hzn x)))
  have hw (x : ℝ) : ‖w x‖ ≤ X := by
    rw [show ‖w x‖ = ‖z x‖⁻¹ from norm_inv _]
    exact (inv_le_comm₀ (norm_pos_iff.mpr (hz x)) hX).mpr (by simpa [one_div] using hzn x)
  have hv (x : ℝ) : ‖v x‖ ≤ X^2 := by
    dsimp [v]; rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hw x) 2
  have hnl : ‖l‖ = 2 * π := by simp [l, abs_of_nonneg Real.pi_nonneg]
  have hnk : ‖k‖ = 2 * π * n := by
    rw [show ‖k‖ = ‖(n : ℂ)‖ * ‖l‖ from norm_mul _ _, hnl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hn]; ring
  have hu (x : ℝ) : ‖u x‖ = 1 := by
    rw [show u x = Complex.exp (((-2 * π * n * x : ℝ) : ℂ)*Complex.I) by
      dsimp [u,k,l]; congr 1; push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hprof (x : ℝ) : v x = prof X x := by
    dsimp [v,w,z,prof,l]
    push_cast
    rw [inv_pow, one_div]
    ring
  have hphase (x : ℝ) : mInt X n x = u x * v x := by
    rw [hprof]
    dsimp [mInt,u,k,l,prof]
    congr 2
    push_cast
    ring
  have hbound (x : ℝ) : ‖d x‖ ≤ (4*π*X)*‖prof X x‖ := by
    rw [← hprof]
    simp only [d,v,norm_mul,norm_neg,hnl,norm_pow]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right (hw x) (show 0 ≤ 4*π*‖w x‖^2 by positivity)]
  have hz' (x : ℝ) : HasDerivAt z l x := by
    have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    simpa [z] using (h.const_mul l).const_add (((1/X : ℝ) : ℂ))
  have hv' (x : ℝ) : HasDerivAt v (d x) x := by
    have h := ((hz' x).inv (hz x)).pow 2
    convert h using 1
    dsimp [d,w]
    field_simp [hz x]
  have hu' (x : ℝ) : HasDerivAt u (k*u x) x := by
    have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    simpa [u, mul_comm k] using (h.const_mul k).cexp
  have hc : Continuous u := continuous_iff_continuousAt.mpr (fun x => (hu' x).continuousAt)
  have hc' : Continuous d := by
    have hzcont : Continuous z := continuous_iff_continuousAt.mpr (fun x => (hz' x).continuousAt)
    exact (continuous_const.mul ((hzcont.inv₀ hz).pow 3))
  have hcv : Continuous v := continuous_iff_continuousAt.mpr (fun x => (hv' x).continuousAt)
  have hb : -B ≤ B := by linarith
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -B) (b := B)
    (fun x _ => hv' x) (fun x _ => hu' x) (hc'.intervalIntegrable _ _)
    ((continuous_const.mul hc).intervalIntegrable _ _)
  have hident : k * (∫ x in Set.Ioc (-B) B, mInt X n x) =
      v B * u B - v (-B) * u (-B) - ∫ x in (-B)..B, d x * u x := by
    rw [← hi, ← intervalIntegral.integral_of_le hb, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    change k * mInt X n x = v x * (k * u x)
    rw [hphase]
    ring
  have hr : ‖∫ x in (-B)..B, d x * u x‖ ≤ (4*π*X)*(π*X) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hb).trans ?_
    calc _ ≤ ∫ x in (-B)..B, (4*π*X)*‖prof X x‖ := by
              apply intervalIntegral.integral_mono_on hb ((hc'.mul hc).norm.intervalIntegrable _ _)
              · exact (continuous_const.mul (hcv.norm.congr (fun x => congrArg norm (hprof x)))).intervalIntegrable _ _
              · intro x _
                change ‖d x * u x‖ ≤ _
                rw [norm_mul, hu, mul_one]
                exact hbound x
         _ ≤ _ := by
              rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hb]
              exact mul_le_mul_of_nonneg_left (int_norm_prof_le hX hB) (by positivity)
  have htot : (2*π*n) * ‖∫ x in Set.Ioc (-B) B, mInt X n x‖ ≤ (2+4*π^2)*X^2 := by
    rw [← hnk, ← norm_mul, hident]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_sub_le _ _) hr).trans
    rw [norm_mul, norm_mul, hu, hu, mul_one, mul_one]
    linarith [hv B, hv (-B)]
  rw [le_div_iff₀ hn]
  have hcst : 1 ≤ 2*π := by linarith [Real.pi_gt_three]
  calc _ ≤ (2*π*n) * ‖∫ x in Set.Ioc (-B) B, mInt X n x‖ := by
              have h := mul_le_mul_of_nonneg_right hcst
                (mul_nonneg hn.le (norm_nonneg (∫ x in Set.Ioc (-B) B, mInt X n x)))
              linarith
       _ ≤ _ := htot

/-- The positive model coefficients decay inversely with the integer frequency. -/
theorem model_positive_coeff_decay :
    ∃ K : ℝ, 0 < K ∧ ∀ X n : ℕ, 4 ≤ X → 1 ≤ n →
      ‖fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) (n : ℤ)‖ ≤
        K * (1 + Real.log X) * (X : ℝ)^2 / n := by
  obtain ⟨C, hC, hsum⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  let J := 2 + 4*π^2
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨C*J, mul_pos hC hJ, ?_⟩
  intro X n hX hn
  let P := Nat.sqrt X
  obtain ⟨hP, hPX, h2P, _⟩ := sqrt_cutoff_bounds X hX
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hp : (0 : ℝ) < P := by dsimp [P]; exact_mod_cast (show 0 < Nat.sqrt X by omega)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hweight (q : ℕ) (hq : 1 ≤ q) : |bS n q| ≤ 1 / q.totient := by
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    have hr : |LeanLab.HeathBrown1985.ramanujan q n| ≤ (q.totient : ℝ) := by
      calc _ = ‖((LeanLab.HeathBrown1985.ramanujan q n : ℝ) : ℂ)‖ := by simp
           _ = ‖∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
                 fourier (-(n : ℤ)) (((a : ℝ)/q : ℝ) : AddCircle (1 : ℝ))‖ := by
                   rw [ramanujan_neg hq n]
           _ ≤ _ := (norm_sum_le _ _).trans (by
             simp only [fourier_apply, Circle.norm_coe, sum_const, nsmul_eq_mul, mul_one,
               card_reduced, le_refl])
    refine (abs_bS_le n q hq).trans ((div_le_div_of_nonneg_right hr (sq_nonneg _)).trans_eq ?_)
    field_simp
  have hlog : Real.log P ≤ Real.log X := Real.log_le_log hp (by exact_mod_cast hPX)
  have hsum' : ∑ q ∈ Icc 1 P, (1:ℝ)/q.totient ≤ C*(1+Real.log X) :=
    (hsum P).trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
  rw [fourierCoeff_Vfun hx hp.le (by exact_mod_cast h2P)]
  unfold vTrunc
  have hB : 0 ≤ J * (X : ℝ)^2 / n := by positivity
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Icc 1 P, (1/(q.totient : ℝ))*(J*(X : ℝ)^2/n) := by
      apply sum_le_sum
      intro q hq
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      apply mul_le_mul (hweight q (mem_Icc.mp hq).1) _ (norm_nonneg _) (by positivity)
      exact truncated_profile_frequency_bound hx (by positivity) hnr
    _ = (∑ q ∈ Icc 1 P, (1:ℝ)/q.totient) * (J*(X : ℝ)^2/n) := (sum_mul _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right hsum' hB).trans_eq (by ring)

/-- The cut arc model has a square summable tail above X squared of the required size. -/
theorem arc_model_tail_energy : type_of% @leaf_ofw_tail_model := by
  classical
  obtain ⟨K, hK, hcoef⟩ := model_positive_coeff_decay
  refine ⟨50*K^2, by positivity, 4, ?_⟩
  intro X hX
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  let D := K * (1 + Real.log X) * (X : ℝ)^2
  let V := Vfun X (Nat.sqrt X) (Nat.sqrt X)
  let f := fun n : ℤ => if ((X^2 : ℕ) : ℤ) < n then ‖fourierCoeff V n‖^2 else 0
  let g := fun n : ℤ => if ((X^2 : ℕ) : ℤ) < |n| then 1/(n : ℝ)^2 else 0
  obtain ⟨hg, hsum⟩ := LeanLab.ExceptionalSet.DQLemma9.leaf_inv_sq_tail_l9 (X^2)
  have hgs : Summable g := hg
  have hnon (n : ℤ) : 0 ≤ f n := by dsimp [f]; split_ifs <;> positivity
  have hle (n : ℤ) : f n ≤ D^2 * g n := by
    dsimp only [f,g]
    by_cases hn : ((X^2 : ℕ) : ℤ) < n
    · have hn0 : 0 ≤ n := by omega
      lift n to ℕ using hn0
      have hn1 : 1 ≤ n := by omega
      rw [ite_eq_left hn, abs_of_nonneg (Int.natCast_nonneg _), ite_eq_left hn, Int.cast_natCast]
      have h := pow_le_pow_left₀ (norm_nonneg _) (hcoef X n hX hn1) 2
      simpa only [D, V, div_pow, one_div, ← div_eq_mul_inv] using h
    · rw [ite_eq_right hn]
      split_ifs <;> positivity
  have hsumf := (hgs.mul_left (D^2)).of_nonneg_of_le hnon hle
  change ∑' n : ℤ, f n ≤ _
  calc
    _ ≤ ∑' n : ℤ, D^2*g n := hsumf.tsum_le_tsum hle (hgs.mul_left _)
    _ = D^2 * ∑' n : ℤ, g n := tsum_mul_left
    _ ≤ D^2*(2/((X:ℝ)^2+1/2)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simpa [g] using hsum
    _ ≤ D^2*(2/(X:ℝ)^2) := by gcongr; linarith
    _ = 2*K^2*(1+Real.log X)^2*(X:ℝ)^2 := by dsimp [D]; field_simp
    _ ≤ 2*K^2*(25*(X:ℝ)^(1/2:ℝ))*(X:ℝ)^2 := by
      have hlog := log_square_power (1/2) (by norm_num) hx1
      norm_num at hlog
      gcongr
    _ = _ := by
      have he : (X:ℝ)^(1/2:ℝ) * (X:ℝ)^2 = (X:ℝ)^(5/2:ℝ) := by
        rw [← Real.rpow_natCast (X:ℝ) 2, ← Real.rpow_add hx]
        norm_num
      rw [← he]
      ring

end LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwHighTail
