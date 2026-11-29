import LeanLab.ExceptionalSet.RamanujanCutoff740
import LeanLab.ExceptionalSet.ArcRemainder740
import LeanLab.ExceptionalSet.OscillatoryArc740

/-!
The finite major arc model above the short frequency window.
Pintz and Althöfer page 9 section 4.4 and Bhowmik and Grimmelt page 13 display 3.8.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026
open Finset Real AddCircle
open LeanLab.Routes.R5060
open LeanLab.ExceptionalSet.PintzAlthofer2026Coef
open LeanLab.ExceptionalSet.PintzAlthofer2026Tail
open LeanLab.ExceptionalSet.PintzAlthofer2026Model
open LeanLab.ExceptionalSet.PintzAlthofer2026Beta
open Decomp522a

open MeasureTheory
open LeanLab.ExceptionalSet.BG2026.Supply385

/-- The square root cutoff arc model reconstructs its full singular main term on the
damped middle range. The two exterior integrals gain one inverse frequency. -/
theorem middle_model_energy (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if (X : ℤ) < n ∧ n ≤ ((X ^ 2 : ℕ) : ℤ) then
        ‖(((if Even n.toNat then Sing n.toNat else 0) * (n.toNat : ℝ) *
            Real.exp (-(n.toNat : ℝ) / X) : ℝ) : ℂ) -
          fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2 else 0)
        ≤ C * (X : ℝ) ^ (5 / 2 + ε) := by
  classical
  obtain ⟨C, hC, har⟩ := ramanujan_cutoff_estimates
  obtain ⟨D, hD, hd⟩ := divisor_square_power (ε/4) (by positivity)
  let J := (2+4*π)/π
  have hJ : 0 < J := by dsimp [J]; positivity
  let K : ℝ := 2*(J*C+24)*D
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K^2, sq_nonneg _, 4, fun X hX => ?_⟩
  let P := Nat.sqrt X
  obtain ⟨hp, hpX, h2p, _⟩ := sqrt_cutoff_bounds X hX
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by dsimp [P]; omega)
  have hp0 : (0 : ℝ) < P := by linarith
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hsqrt : 0 < sqrt P := sqrt_pos.mpr hp0
  let main (n : ℕ) := (if Even n then Sing n else 0) * (n:ℝ) * exp (-(n:ℝ)/X)
  let coeff (n : ℤ) := fourierCoeff (Vfun X P P) n
  have hpoint (n : ℕ) (hn : 1 ≤ n) (hnX : n ≤ X^2) :
      ‖((main n : ℝ):ℂ) - coeff n‖ ≤ K * (X:ℝ)^(7/4+ε/2) / n := by
    let T := (n.divisors.card:ℝ)^2
    let A := (n:ℝ)*exp (-(n:ℝ)/X)
    let w (q : ℕ) := ((bS n q:ℝ):ℂ)
    let sing := if Even n then Sing n else 0
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hA0 : 0 ≤ A := by dsimp [A]; positivity
    obtain ⟨htail,hsum⟩ := har n P hn hp
    have hcut (B : ℝ) (hB : 0 < B) :
        ‖(∫ t in Set.Ioc (-B) B, mInt X n t) - (A:ℂ)‖ ≤ J/((n:ℝ)*B^2) := by
      have hint := integrable_mInt hX0 (n:ℝ)
      have hf : (∫ t, mInt X n t) = (A:ℂ) := by simpa [mInt, A] using beta_integral_pos hX0 hn0
      rw [← hf, norm_sub_rev, ← integral_add_compl (measurableSet_Ioc (a := -B) (b := B)) hint,
        add_sub_cancel_left, Set.compl_Ioc]
      have hdis : Disjoint (Set.Iic (-B)) (Set.Ioi B) :=
        Set.disjoint_left.mpr fun t ht hs => by change t ≤ -B at ht; change B < t at hs; linarith
      rw [setIntegral_union hdis measurableSet_Ioi hint.integrableOn hint.integrableOn]
      have h₁ := oscillatory_ray_bound hX0 hB hn0.ne' (s := 1) (Or.inl rfl)
      have h₂ := oscillatory_ray_bound hX0 hB hn0.ne' (s := -1) (Or.inr rfl)
      simp only [one_mul, abs_of_pos hn0] at h₁
      simp only [neg_one_mul, abs_of_pos hn0] at h₂
      rw [integral_comp_neg_Ioi B (fun t => mInt X n t)] at h₂
      exact (norm_add_le _ _).trans ((add_le_add h₂ h₁).trans_eq (by dsimp [J]; ring))
    have hbeta : ‖coeff n - (A:ℂ)*∑ q ∈ Icc 1 P, w q‖ ≤
        J*C*T*((X:ℝ)^2/(n*sqrt P)) := by
      dsimp only [coeff]
      rw [fourierCoeff_Vfun hX0 hp0.le (by exact_mod_cast h2p)]
      unfold vTrunc
      rw [mul_sum, ← sum_sub_distrib]
      let factor := J*(X:ℝ)^2/((n:ℝ)*P)
      have hf0 : 0 ≤ factor := by dsimp [factor]; positivity
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ q ∈ Icc 1 P, factor*((q:ℝ)*|bS n q|) := by
              apply sum_le_sum
              intro q hq
              have hq0 : (0:ℝ) < q := by exact_mod_cast (mem_Icc.mp hq).1
              have hqP : (q:ℝ) ≤ P := by exact_mod_cast (mem_Icc.mp hq).2
              let B := (P:ℝ)/(q*X)
              have hb0 : 0 < B := by dsimp [B]; positivity
              change ‖w q*(∫ t in Set.Ioc (-B) B, mInt X n t) - (A:ℂ)*w q‖ ≤ _
              rw [mul_comm (A:ℂ), ← mul_sub, norm_mul]
              have hw : ‖w q‖ = |bS n q| := by simp [w, Complex.norm_real, Real.norm_eq_abs]
              rw [hw]
              have he : J/((n:ℝ)*B^2) = factor*(q:ℝ)*(q/P) := by dsimp [factor,B]; field_simp
              have hq1 : (q:ℝ)/P ≤ 1 := (div_le_one hp0).mpr hqP
              have hh := (hcut B hb0).trans (he.le.trans (mul_le_of_le_one_right (mul_nonneg hf0 hq0.le) hq1))
              exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq (by ring)
        _ = factor * ∑ q ∈ Icc 1 P, (q:ℝ)*|bS n q| := (mul_sum ..).symm
        _ ≤ factor*(C*T*sqrt P) := mul_le_mul_of_nonneg_left hsum hf0
        _ = _ := by
              have hid : sqrt P / P = 1 / sqrt P := by
                apply (div_eq_div_iff hp0.ne' hsqrt.ne').mpr
                nlinarith only [Real.sq_sqrt hp0.le]
              calc _ = (J*C*T*(X:ℝ)^2/n) * (sqrt P/P) := by dsimp only [factor]; ring
                _ = _ := by rw [hid]; ring
    have hA : A ≤ 2*(X:ℝ)^2/n := by
      have hr := Real.quadratic_le_exp_of_nonneg (div_nonneg hn0.le hX0.le)
      have he : ((n:ℝ)/X)^2 ≤ 2*exp ((n:ℝ)/X) := by linarith [div_nonneg hn0.le hX0.le]
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hX0)] at he
      dsimp only [A]
      rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) hn0]
      linarith only [he]
    have harith : ‖(A:ℂ)*(∑ q ∈ Icc 1 P, w q) - ((main n:ℝ):ℂ)‖ ≤
        24*T*((X:ℝ)^2/(n*sqrt P)) := by
      have hw : (∑ q ∈ Icc 1 P, w q) = ((∑ q ∈ Icc 1 P, bS n q : ℝ):ℂ) := by simp [w]
      have hid : (A:ℂ)*(∑ q ∈ Icc 1 P, w q) - ((main n:ℝ):ℂ) =
          ((A*((∑ q ∈ Icc 1 P, bS n q)-sing):ℝ):ℂ) := by
        rw [hw]; dsimp [main,A,sing]; push_cast; ring
      rw [hid, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hA0]
      exact (mul_le_mul hA htail (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hraw : ‖((main n:ℝ):ℂ) - coeff n‖ ≤ (J*C+24)*T*((X:ℝ)^2/(n*sqrt P)) := by
      rw [norm_sub_rev]
      have hh := norm_sub_le_norm_sub_add_norm_sub (coeff n) ((A:ℂ)*∑ q ∈ Icc 1 P, w q) ((main n:ℝ):ℂ)
      exact hh.trans ((add_le_add hbeta harith).trans_eq (by ring))
    have hdX : T ≤ D*(X:ℝ)^(ε/2) := by
      refine (hd n (X^2) hn hnX).trans_eq ?_
      push_cast
      rw [← Real.rpow_natCast (X:ℝ) 2, ← Real.rpow_mul hX0.le]
      congr 2; push_cast; ring
    have hq := (sqrt_cutoff_quotients X hX).2
    have hh : (X:ℝ)^2/(n*sqrt P) ≤ 2*(X:ℝ)^(7/4:ℝ)/n := by
      calc _ = ((X:ℝ)/sqrt P)*X/n := by ring
        _ ≤ (2*(X:ℝ)^(3/4:ℝ))*X/n := by gcongr
        _ = _ := by rw [show (7/4:ℝ) = 3/4+1 by norm_num, Real.rpow_add hX0, Real.rpow_one]; ring
    refine hraw.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hdX (by positivity)) hh (by positivity) (by positivity)).trans_eq ?_)
    dsimp [K]; rw [Real.rpow_add hX0]; ring
  let F (n : ℤ) := if n ≤ ((X^2:ℕ):ℤ) then ‖((main n.toNat:ℝ):ℂ)-coeff n‖ else 0
  have hh := integer_inverse_frequency_energy X (by omega) (K*(X:ℝ)^(7/4+ε/2)) F (fun n hn => by
    have hc : (n.toNat:ℤ) = n := Int.toNat_of_nonneg (by omega)
    dsimp only [F]
    split_ifs with hle
    · have h := hpoint n.toNat (by omega) (by omega)
      have hr : (n.toNat:ℝ) = (n:ℝ) := by exact_mod_cast hc
      rw [hc, hr] at h
      exact ⟨norm_nonneg _, h⟩
    · exact ⟨le_rfl, div_nonneg (by positivity) (by exact_mod_cast (show (0:ℤ) ≤ n by omega))⟩)
  refine le_trans ?_ (hh.trans_eq ?_)
  · apply le_of_eq
    apply tsum_congr
    intro n
    by_cases hlo : (X:ℤ) < n <;> by_cases hhi : n ≤ ((X^2:ℕ):ℤ) <;>
      simp [F, main, coeff, P, hlo, hhi]
  · rw [mul_pow, ← Real.rpow_mul_natCast hX0.le]
    have he : (7/4+ε/2)*(2:ℝ) = 5/2+ε+1 := by ring
    push_cast
    rw [he, Real.rpow_add hX0, Real.rpow_one]
    field_simp

end LeanLab.ExceptionalSet.BG2026
