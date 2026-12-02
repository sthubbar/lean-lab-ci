import LeanLab.HelfgottMajor.ZetaFirstIsolation748
import LeanLab.HelfgottMajor.ZetaFirstBracket748
import LeanLab.HelfgottMajor.ZetaStripApproximation748
import LeanLab.HelfgottMajor.SPLIT_zeta_zero_mult_sum_height_twenty_le_one

/-! Zeta in the strip containing its first positive zero. AI wrote the Lean code. -/

namespace LeanLab.HelfgottMajor
open Complex Set MeasureTheory

/-- Every zeta zero in the right half of the strip from height 14 to 14.2
lies within 0.009 of the critical line anchor. -/
theorem zeta_right_first_strip_localizes (s : ℂ) (hr : 1/2 ≤ s.re) (hr' : s.re ≤ 1)
    (hi : 14 ≤ s.im) (hi' : s.im ≤ 14.2) (hz : riemannZeta s = 0) :
    ‖s-(1/2+(14.134:ℂ)*I)‖ < 0.009 := by
  let a : ℂ := 1/2+(14.134:ℂ)*I
  let d := s-a
  let y := ‖s-a‖
  let L := fun n : ℕ => Real.log n
  let A := fun n : ℕ => zetaTenTerm a n
  let W := fun n : ℕ => -(s-a)*(L n:ℂ)
  let S := Finset.Icc 1 10
  let D := fun k : ℕ => ∑ n ∈ S, A n*(L n:ℂ)^k
  let P := ∑ n ∈ S, A n
  let C := ∑ n ∈ S, A n*(L n:ℂ)
  have hy : 0 ≤ y := norm_nonneg _
  have hy' : y ≤ 0.52 := by
    apply (sq_le_sq₀ hy (by norm_num : (0:ℝ)≤0.52)).mp
    dsimp only [y]
    rw [Complex.sq_norm,Complex.normSq_apply]
    norm_num [a,sub_re,sub_im]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hr),
      mul_nonneg (sub_nonneg.mpr hi') (sub_nonneg.mpr hi)]
  have hlog10 : Real.log 10 ≤ 2.31 := by
    rw [show (10:ℝ) = 2*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have rot (n : ℕ) (hn : 1 ≤ n) : (n:ℂ)^(-s) = (n:ℂ)^(-a)*Complex.exp (W n) := by
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
    rw [show -s = -a+(-(s-a)) by ring,Complex.cpow_add _ _ hnC]
    congr 1
    rw [Complex.cpow_def_of_ne_zero hnC,← Complex.ofReal_natCast n,← Complex.ofReal_log hn0.le]
    dsimp only [W,L]
    ring_nf
  have hb (n : ℕ) (hn : n ∈ S) :
      ‖zetaTenTerm s n - A n*Complex.exp (W n)‖ ≤ if n=10 then 0.065*y else 0 := by
    have hn' := (Finset.mem_Icc.mp hn).1
    by_cases he : n = 10
    · subst n
      simp only [ite_true]
      have hid : zetaTenTerm s 10 - A 10 * Complex.exp (W 10) = (10:ℂ)^(-s) *
          (zetaTenBoundary s-zetaTenBoundary a) := by
        simp only [zetaTenTerm,A,ite_true,Nat.cast_ofNat]
        have hh := rot 10 (by decide)
        norm_num only [Nat.cast_ofNat] at hh
        rw [hh]
        ring
      have hp : ‖(10:ℂ)^(-s)‖ ≤ 1 := by
        change ‖((10:ℝ):ℂ)^(-s)‖ ≤ 1
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp; linarith)
      have hv := zeta_first_disk_boundary_variation s (by linarith) (by linarith)
        (by linarith) (by linarith)
      rw [hid,norm_mul]
      simpa only [one_mul] using mul_le_mul hp hv (norm_nonneg _) zero_le_one
    · simp only [A,zetaTenTerm,he,ite_false,mul_one,rot n hn',sub_self,norm_zero,le_refl]
  let T := fun n : ℕ => ∑ k ∈ Finset.range 5, (W n)^k/k.factorial
  let K := (2/120:ℝ)*2.31^3
  have hterm (n : ℕ) (hn : n ∈ S) :
      ‖zetaTenTerm s n-A n*T n‖ ≤ (‖A n‖*(L n)^2)*K*y^5+
        (if n=10 then 0.065*y else 0) := by
    obtain ⟨hn1,hn2⟩ := Finset.mem_Icc.mp hn
    have hL : 0 ≤ L n := Real.log_nonneg (by exact_mod_cast hn1)
    have hL' : L n ≤ 2.31 := (Real.log_le_log (by exact_mod_cast (show 0<n by omega))
      (by exact_mod_cast hn2)).trans hlog10
    have hw : ‖W n‖ = y*L n := by
      simp only [W,y,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hL]
    have he := Complex.exp_bound' (x := W n) (n := 5) (by
      rw [hw]
      calc _ ≤ (0.52:ℝ)*2.31/6 := by gcongr <;> norm_num
           _ ≤ _ := by norm_num)
    change ‖Complex.exp (W n)-T n‖ ≤ ‖W n‖^5/120*2 at he
    rw [hw] at he
    have hp : ‖A n*(Complex.exp (W n)-T n)‖ ≤ (‖A n‖*(L n)^2)*K*y^5 := by
      rw [norm_mul]
      calc _ ≤ ‖A n‖*((y*L n)^5/120*2) := by gcongr
           _ = (‖A n‖*(L n)^2)*((2/120)*(L n)^3)*y^5 := by ring
           _ ≤ _ := by dsimp [K]; gcongr
    calc _ = ‖A n*(Complex.exp (W n)-T n)+(zetaTenTerm s n-A n*Complex.exp (W n))‖ := by congr 1; ring
         _ ≤ _ := (norm_add_le _ _).trans (add_le_add hp (hb n hn))
  let Q := ∑ k ∈ Finset.range 5, ((-d)^k/k.factorial)*D k
  have hq : (∑ n ∈ S, A n*T n) = Q := by
    dsimp only [Q,T,D]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [W,d]
    rw [mul_pow]
    ring
  have hres : ‖(∑ n ∈ S, zetaTenTerm s n)-Q‖ ≤ 3.8*y^5+0.065*y := by
    rw [← hq,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    have hm : 10 ∈ S := by decide
    simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_ite_eq',hm,ite_true]
    have hW := zeta_anchor_weighted_log_square
    change (∑ n ∈ S, ‖A n‖*(L n)^2) ≤ 18 at hW
    calc _ ≤ 18*K*y^5+0.065*y := by dsimp [K]; gcongr
         _ ≤ _ := by dsimp [K]; gcongr <;> norm_num
  have hp0 : D 0=P := by simp [D,P]
  have hp1 : D 1=C := by simp [D,C]
  have qeq : Q=(P-d*C)+((-d)^2/2*D 2+(-d)^3/6*D 3+(-d)^4/24*D 4) := by
    norm_num [Q,Finset.sum_range_succ,Nat.factorial,hp0,hp1]
    ring
  have hc := zeta_anchor_higher_coefficients
  change ‖D 2‖ ≤ 1 ∧ ‖D 3‖ ≤ 1.2 ∧ ‖D 4‖ ≤ 2.4 at hc
  have qtail : ‖Q-(P-d*C)‖ ≤ 0.5*y^2+0.2*y^3+0.1*y^4 := by
    rw [qeq,add_sub_cancel_left]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    simp only [norm_mul,norm_div,norm_pow,norm_neg,Complex.norm_ofNat]
    change y^2/2*‖D 2‖+y^3/6*‖D 3‖+y^4/24*‖D 4‖ ≤ _
    calc _ ≤ y^2/2*1+y^3/6*1.2+y^4/24*2.4 := by
                gcongr <;> first | exact hc.1 | exact hc.2.1 | exact hc.2.2
         _ = _ := by ring
  have hEM := zeta_ten_term_error_in_first_strip s (by linarith) hr' hi hi'
  rw [hz,zero_sub,norm_neg] at hEM
  change ‖∑ n ∈ S, zetaTenTerm s n‖ ≤ 0.00045 at hEM
  have hP : ‖P‖ ≤ 0.00085 := zeta_ten_anchor_estimates.1
  have hC : 0.75 ≤ ‖C‖ := zeta_first_slope_norm
  have hnQ := norm_le_insert' Q (∑ n ∈ S, zetaTenTerm s n)
  rw [norm_sub_rev Q] at hnQ
  have hnA := norm_le_insert' (P-d*C) Q
  rw [norm_sub_rev (P-d*C) Q] at hnA
  have hnC := norm_sub_le P (P-d*C)
  rw [show P-(P-d*C)=d*C by ring,norm_mul] at hnC
  change y*‖C‖ ≤ _ at hnC
  have key : 0.75*y ≤ (0.065+0.5*y+0.2*y^2+0.1*y^3+3.8*y^4)*y+0.0013 := by
    nlinarith only [mul_le_mul_of_nonneg_left hC hy,hnC,hnA,hnQ,hEM,hP,hres,qtail]
  change y < 0.009
  by_cases hs : y ≤ 0.2
  · have hcoef : 0.065+0.5*y+0.2*y^2+0.1*y^3+3.8*y^4 ≤ 0.2 := by
      calc _ ≤ 0.065+0.5*0.2+0.2*0.2^2+0.1*0.2^3+3.8*(0.2:ℝ)^4 := by gcongr
           _ ≤ _ := by norm_num
    linarith only [key,mul_le_mul_of_nonneg_right hcoef hy]
  · have hcoef : 0.065+0.5*y+0.2*y^2+0.1*y^3+3.8*y^4 ≤ 0.7 := by
      calc _ ≤ 0.065+0.5*0.52+0.2*0.52^2+0.1*0.52^3+3.8*(0.52:ℝ)^4 := by gcongr
           _ ≤ _ := by norm_num
    linarith only [key,mul_le_mul_of_nonneg_right hcoef hy, not_le.mp hs]

/-- Reflection localizes all zeros in the indicated height strip. -/
theorem zeta_first_strip_localizes {s : ℂ} (hz : riemannZeta s=0) (hr : 0<s.re) (hr' : s.re<1)
    (hi : 14 ≤ s.im) (hi' : s.im ≤ 14.2) : ‖s-(1/2+(14.134:ℂ)*I)‖ < 0.009 := by
  by_cases hh : 1/2 ≤ s.re
  · exact zeta_right_first_strip_localizes s hh hr'.le hi hi' hz
  · let a : ℂ := 1/2+(14.134:ℂ)*I
    let r := 1-starRingEnd ℂ s
    have hflip : riemannZeta r=0 := ZetaFirstZero1123.zeta_zero_one_sub
      (ZetaFirstZero1123.zeta_zero_conj hz) (by simpa using hr) (by simpa using hr')
    have h := zeta_right_first_strip_localizes r (by simp [r,sub_re]; linarith)
      (by simp [r,sub_re]; linarith) (by simpa [r,sub_im] using hi) (by simpa [r,sub_im] using hi') hflip
    have eq : r-a = -starRingEnd ℂ (s-a) := by
      dsimp only [r]
      apply Complex.ext <;> simp only [sub_re,sub_im,neg_re,neg_im,conj_re,conj_im] <;> norm_num [a] <;> ring
    change ‖r-a‖ < _ at h
    rwa [eq,norm_neg,Complex.norm_conj] at h

/-- The sealed multiplicity bound in the first zero box follows from local
uniqueness and the certified derivative bound. -/
theorem zeta_first_box_multiplicity_proved :
    type_of% @ZeroCount1623.zeta_first_zero_box_mult_sum_le_one := by
  intro S hS
  have hd (z : ℂ) (hz : z ∈ S) : ‖z-(1/2+(14.134:ℂ)*I)‖ ≤ 0.009 := by
    obtain ⟨h0,hr,hr',hi,hi'⟩ := hS z hz
    exact (zeta_first_strip_localizes h0 hr hr' (by linarith) (by linarith)).le
  have hc : S.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    exact zeta_first_disk_unique (hd a ha) (hd b hb) (hS a ha).1 (hS b hb).1
  calc
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z:ℝ)) = ∑ _z ∈ S, (1:ℝ) := by
      apply Finset.sum_congr rfl
      intro z hz
      exact_mod_cast zeta_first_disk_order_one (hd z hz) (hS z hz).1
    _ = S.card := by simp
    _ ≤ 1 := by exact_mod_cast hc

/-- The unique nontrivial zeta zero in the height strip is the simple
critical line zero in the certified decimal bracket. -/
theorem zeta_first_strip_unique_simple :
    ∃ t : ℝ, 14.134<t ∧ t<14.135 ∧ riemannZeta (1/2+(t:ℂ)*I)=0 ∧
      analyticOrderNatAt riemannZeta (1/2+(t:ℂ)*I)=1 ∧
      ∀ z : ℂ, riemannZeta z=0 → 0<z.re → z.re<1 → 14≤z.im → z.im≤14.2 → z=1/2+(t:ℂ)*I := by
  obtain ⟨t,tl,tu,hz,ho,_⟩ := zeta_first_critical_line_zero_bracket
  have hd := zeta_first_strip_localizes hz (by norm_num) (by norm_num)
    (by norm_num; linarith) (by norm_num; linarith)
  refine ⟨t,tl,tu,hz,ho,?_⟩
  intro z h0 hr hr' hi hi'
  exact zeta_first_disk_unique (zeta_first_strip_localizes h0 hr hr' hi hi').le hd.le h0 hz

end LeanLab.HelfgottMajor
