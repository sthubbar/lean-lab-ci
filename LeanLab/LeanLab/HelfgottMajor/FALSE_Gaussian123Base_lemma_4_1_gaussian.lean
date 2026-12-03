import LeanLab.HelfgottMajor.Lemma41Frontier1122
import LeanLab.HelfgottMajor.LogDeriv309

/-!
Counterexample to the sealed Gaussian explicit formula in P0014 pages 31 to 35.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Real LeanLab.HelfgottArcs SplitGaussian123

/-- P0014 pages 31 to 35, displays 4.1 to 4.3, specialized on page 44.
The sealed Gaussian formula fails for the even quadratic character modulo five
at x equal to 256, shift zero and cutoff one hundred. -/
theorem printed_gaussian_lemma_4_1_false : ¬ (type_of% @SplitGaussian123.lemma_4_1_gaussian) := by
  intro hprinted
  obtain ⟨χ, hχ, _, he⟩ := LogDeriv309.exists_even_primitive_mod_five
  have ht : max (4*π^2*|(0:ℝ)|) 100 ≤ 100 := by norm_num
  obtain ⟨c, hc, hp⟩ := hprinted 256 (by norm_num) 5 χ hχ 0 100 ht
  obtain ⟨d, hd, hf⟩ := Lemma41Frontier1122.lemma_4_1_gaussian_corrected_frontier
    256 (by norm_num) 5 χ hχ 0 100 ht
  let a := deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1
  let b : ℂ := ((log (2*π/5) + eulerMascheroniConstant : ℝ) : ℂ)
  let w := Schi etaHeart χ 0 256 + lowZeros χ 0 256 100 + highZeros χ 0 256 100
  have hq : (5:ℕ) ≠ 1 := by decide
  simp only [residueMain, ite_eq_right hq, sub_zero, ite_eq_left (show (5:ℕ) ≠ 1 ∧ χ.Even from ⟨hq,he⟩),
    Nat.cast_ofNat, neg_zero,abs_zero,mul_zero,zero_mul,add_zero] at hp hf
  have hV : (log 5 + 6.01)*sqrt (sqrt π/4)/sqrt 256 ≤ 1 := by
    have hx : sqrt (256:ℝ) = 16 := by norm_num
    rw [hx,div_le_iff₀ (by norm_num)]
    have hlog := log_le_sub_one_of_pos (x := 5) (by norm_num)
    have hfac := Lemma41Terms.sqrt_nTwoP.2
    nlinarith [mul_le_mul_of_nonneg_right hlog (sqrt_nonneg (sqrt π/4))]
  have h1 : |(w+(b-a+c)).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hp.trans hV)
  have h2 : |(w+(b-(starRingEnd ℂ) a+(log 256 : ℝ)+d)).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (hf.trans hV)
  have hcc := (Complex.abs_re_le_norm c).trans hc
  have hdd := (Complex.abs_re_le_norm d).trans hd
  norm_num [Lemma41Terms.c0] at hcc hdd
  have hl : 5 < log 256 := by
    rw [show (256:ℝ)=2^8 by norm_num,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [log_two_gt_d9]
  simp only [Complex.add_re, Complex.sub_re, Complex.conj_re, Complex.ofReal_re] at h1 h2
  rcases abs_le.mp h1 with ⟨hp1,_⟩
  rcases abs_le.mp h2 with ⟨_,hf2⟩
  linarith [(abs_le.mp hcc).2,(abs_le.mp hdd).1]

end LeanLab.HelfgottMajor
