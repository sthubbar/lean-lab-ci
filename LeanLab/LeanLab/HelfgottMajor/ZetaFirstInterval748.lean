import LeanLab.HelfgottMajor.ZetaAnchorVariation748
import LeanLab.HelfgottMajor.ZetaAnchorSum748
import LeanLab.HelfgottMajor.ZetaRectangle748
import LeanLab.HelfgottMajor.ZetaFiveTerm748
import LeanLab.HelfgottMajor.ZetaLineThirteen1129
import LeanLab.HelfgottMajor.ZetaLineTwelveThirteen1129

/-! Critical line estimates near the first zeta zero. AI wrote the Lean code. -/

namespace LeanLab.HelfgottMajor
open Complex Set MeasureTheory

/-- The critical line is zero free from height fourteen through 14.134. -/
theorem zeta_ten_short_interval_nonzero {t : ℝ} (ht : 14 ≤ t) (hu : t ≤ 14.134) :
    riemannZeta (1/2+(t:ℂ)*I) ≠ 0 := by
  let s : ℂ := 1/2+(t:ℂ)*I
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let y := 14.134-t
  let L := fun n : ℕ => Real.log n
  let A := fun n : ℕ => zetaTenTerm a n
  let E := fun n : ℕ => Complex.exp (((L n*y:ℝ):ℂ)*I)
  let S := Finset.Icc 1 10
  have hy : 0 ≤ y := sub_nonneg.mpr hu
  have hy' : y ≤ 0.134 := by dsimp [y]; linarith
  have ha : ‖zetaTenBoundary a‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    norm_num [a,zetaTenBoundary,div_re,div_im,sub_re,sub_im,mul_re,mul_im,add_re,add_im,
      Complex.normSq_apply]
  have hlog10 : Real.log 10 ≤ 2.31 := by
    rw [show (10:ℝ) = 2*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have hpow (u : ℂ) (hr : u.re=1/2) (n : ℕ) (hn : 1 ≤ n) : ‖(n:ℂ)^(-u)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast (show 0<n by omega))]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
    simp [hr]
  have hA (n : ℕ) (hn : n ∈ S) : ‖A n‖ ≤ 1 := by
    obtain ⟨hn', _⟩ := Finset.mem_Icc.mp hn
    have hb := hpow a (by norm_num [a]) n hn'
    dsimp only [A,zetaTenTerm]
    split_ifs
    · rw [norm_mul]
      exact (mul_le_mul hb ha (norm_nonneg _) zero_le_one).trans (by norm_num)
    · simpa using hb
  have hrot (n : ℕ) (hn : 1 ≤ n) : (n:ℂ)^(-s) = (n:ℂ)^(-a)*E n := by
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
    have he : -s = -a + (y:ℂ)*I := by dsimp [s,a,y]; push_cast; ring
    rw [he, Complex.cpow_add _ _ hnC]
    congr 1
    dsimp [E,L]
    rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.ofReal_natCast n, ← Complex.ofReal_log hn0.le]
    push_cast
    congr 1
    ring
  have hterm (n : ℕ) (hn : n ∈ S) :
      (zetaTenTerm s n).im ≤ (A n * E n).im + (if n=10 then 0.065*y else 0) := by
    have hn' := (Finset.mem_Icc.mp hn).1
    by_cases he : n = 10
    · subst n
      simp only [ite_true]
      have hid : zetaTenTerm s 10 - A 10 * E 10 = (10:ℂ)^(-s) *
          (zetaTenBoundary s-zetaTenBoundary a) := by
        simp only [zetaTenTerm,A,ite_true,Nat.cast_ofNat]
        have h := hrot 10 (by decide)
        norm_num only [Nat.cast_ofNat] at h
        rw [h]
        ring
      have hb : ‖(10:ℂ)^(-s)‖ ≤ 1 := hpow s (by norm_num [s]) 10 (by decide)
      have hv := zeta_ten_boundary_variation ht hu
      change ‖zetaTenBoundary s-zetaTenBoundary a‖ ≤ 0.065*y at hv
      have hnrm : ‖zetaTenTerm s 10-A 10*E 10‖ ≤ 0.065*y := by
        rw [hid,norm_mul]
        simpa using mul_le_mul hb hv (norm_nonneg _) zero_le_one
      have hi := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hnrm)
      rw [sub_im] at hi
      linarith only [hi]
    · simp only [he,ite_false,add_zero]
      dsimp only [A,zetaTenTerm]
      simp only [he,ite_false,mul_one,hrot n hn']
      rfl
  have hsum : (∑ n ∈ S, (zetaTenTerm s n).im) ≤
      ∑ n ∈ S, ((A n).im + (A n).re*L n*y + (-(A n).im*(L n)^2/2)*y^2 +
        2.75*y^3 + (if n=10 then 0.065*y else 0)) := by
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hn1,hn2⟩ := Finset.mem_Icc.mp hn
    have hL0 : 0 ≤ L n := Real.log_nonneg (by exact_mod_cast hn1)
    have hL1 : L n ≤ 2.31 := (Real.log_le_log (by exact_mod_cast (show 0<n by omega))
      (by exact_mod_cast hn2)).trans hlog10
    exact (hterm n hn).trans (add_le_add_left
      (zeta_rotating_term_im_le (A n) (hA n hn) hL0 hL1 hy hy') _)
  have hcard : S.card = 10 := by decide
  have hmem : 10 ∈ S := by decide
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul,
    hcard, Nat.cast_ofNat, Finset.sum_ite_eq',hmem,ite_true] at hsum
  obtain ⟨hc,hs,hq⟩ := zeta_ten_anchor_coefficients
  change (∑ n ∈ S, (A n).im) ≤ -0.00035 at hc
  change (∑ n ∈ S, (A n).re * L n) ≤ -0.75 at hs
  change (∑ n ∈ S, -(A n).im * (L n)^2 / 2) ≤ 0.3 at hq
  have him : (∑ n ∈ S, (zetaTenTerm s n).im) ≤ -0.00035 := by
    refine hsum.trans ?_
    calc _ ≤ -0.00035 + (-0.75)*y + 0.3*y^2 + (10*2.75)*y^3 + 0.065*y := by gcongr
         _ ≤ _ := by
           have hh : 0.3 + 27.5*y ≤ 4 := by linarith
           have hhy := mul_le_mul_of_nonneg_right hh hy
           have hcoef : -0.75 + (0.3 + 27.5*y)*y + 0.065 ≤ 0 := by linarith
           nlinarith only [mul_nonpos_of_nonpos_of_nonneg hcoef hy]
  have he := zeta_ten_term_em6_error s (by norm_num [s]) (by simpa [s] using ht) (by simpa [s] using hu)
  intro hz
  change riemannZeta s = 0 at hz
  rw [hz,zero_sub,norm_neg] at he
  have hh := (Complex.abs_im_le_norm _).trans he
  rw [Complex.im_sum,abs_le] at hh
  exact (by linarith only [hh.1,him] : False)

/-- The combined critical line certificate includes the upper endpoint 14.134. -/
theorem zeta_no_critical_zero_below_14134 {t : ℝ} (hp : 0 < t) (ht : t ≤ 14.134) :
    riemannZeta (1/2+(t:ℂ)*I) ≠ 0 := by
  by_cases h10 : t ≤ 10
  · intro hz
    have h := zeta_zero_height_above_ten hz (by norm_num) (by norm_num)
    simp [abs_of_pos hp] at h
    linarith
  by_cases h12 : t ≤ 12
  · exact ZetaLineEMN1129.riemannZeta_critical_line_ne_zero_ten_twelve_proved (by linarith) h12
  by_cases h13 : t ≤ 13
  · exact ZetaLineTwelveThirteen1129.riemannZeta_critical_line_ne_zero_twelve_thirteen_proved (by linarith) h13
  by_cases hh : t ≤ 27/2
  · exact ZetaLineThirteen1129.riemannZeta_critical_line_ne_zero_thirteen_27_2 (by linarith) hh
  by_cases h14 : t ≤ 14
  · exact zeta_critical_line_nonzero_thirteen_half_fourteen (by linarith) h14
  exact zeta_ten_short_interval_nonzero (by linarith) ht

end LeanLab.HelfgottMajor
