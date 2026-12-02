import Mathlib

/-! Certified powers for the finite sums of Edwards chapter 6. AI wrote the Lean code. -/

namespace LeanLab.HelfgottMajor
open Complex Set

/-- A scaled exponential Taylor certificate for one term of a Dirichlet polynomial.
The input logarithm, Taylor polynomial and final power each have an explicit error. -/
theorem nat_cpow_taylor_certificate {n K : ℕ} (hn : 0<n) (hK : 0<K)
    (s A B : ℂ) (l δ e d : ℝ) (hl : 0 ≤ l) (hs : 0 ≤ s.re)
    (hlog : |Real.log n-l| ≤ δ) (hclose : ‖s‖*δ < 1)
    (hz : ‖(-s)*(l:ℂ)/K‖ ≤ 0.6) (hA : ‖A‖ ≤ 1)
    (hTaylor : ‖(∑ j ∈ Finset.range 10, ((-s)*(l:ℂ)/K)^j / j.factorial)-A‖ ≤ e)
    (hPow : ‖A^K-B‖ ≤ d) :
    ‖(n:ℂ)^(-s)-B‖ ≤ 2*‖s‖*δ + K*(0.000000002+e)+d := by
  let z := (-s)*(l:ℂ)/K
  have hK' : (K:ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hlr : ((-s)*(l:ℂ)).re ≤ 0 := by
    simp only [mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hl
  have hzr : z.re ≤ 0 := by
    dsimp [z]
    rw [← Complex.ofReal_natCast K, Complex.div_ofReal_re]
    exact div_nonpos_of_nonpos_of_nonneg hlr (Nat.cast_nonneg _)
  have hb : ‖Complex.exp z‖ ≤ 1 := by rw [Complex.norm_exp,Real.exp_le_one_iff]; exact hzr
  have hlarge : ‖Complex.exp ((-s)*(l:ℂ))‖ ≤ 1 := by rw [Complex.norm_exp,Real.exp_le_one_iff]; exact hlr
  have hδ : ‖(-s)*(Real.log n:ℂ)-(-s)*(l:ℂ)‖ ≤ ‖s‖*δ := by
    rw [← mul_sub, ← Complex.ofReal_sub,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hlog (norm_nonneg _)
  have hdiff := Complex.locally_lipschitz_exp zero_le_one le_rfl ((-s)*(l:ℂ))
    ((-s)*(Real.log n:ℂ)) (hδ.trans_lt hclose)
  have hd : ‖(n:ℂ)^(-s)-Complex.exp ((-s)*(l:ℂ))‖ ≤ 2*‖s‖*δ := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'),← Complex.ofReal_natCast n,
      ← Complex.ofReal_log (by exact_mod_cast hn.le : (0:ℝ) ≤ n),mul_comm _ (-s)]
    calc _ ≤ (1+1)*‖Complex.exp ((-s)*(l:ℂ))‖*‖(-s)*(Real.log n:ℂ)-(-s)*(l:ℂ)‖ := hdiff
         _ ≤ (1+1)*1*(‖s‖*δ) := by gcongr
         _ = _ := by ring
  let P := ∑ j ∈ Finset.range 10, z^j/j.factorial
  have he : ‖Complex.exp z-P‖ ≤ 0.000000002 := by
    have h := Complex.exp_bound (hz.trans (by norm_num)) (by decide : 0<10)
    refine h.trans ?_
    calc _ ≤ (0.6:ℝ)^10*((11:ℝ)*((Nat.factorial 10:ℝ)*10)⁻¹) := by gcongr <;> norm_num
         _ ≤ _ := by norm_num [Nat.factorial]
  have hbase : ‖Complex.exp z-A‖ ≤ 0.000000002+e :=
    (norm_sub_le_norm_sub_add_norm_sub _ P _).trans (add_le_add he hTaylor)
  have hpower (k : ℕ) : ‖Complex.exp z^k-A^k‖ ≤ k*(0.000000002+e) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hid : Complex.exp z^(k+1)-A^(k+1) =
          (Complex.exp z^k-A^k)*A + Complex.exp z^k*(Complex.exp z-A) := by ring
      rw [hid]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul,norm_pow]
      have hk := pow_le_one₀ (norm_nonneg _) hb (n := k)
      calc _ ≤ (k*(0.000000002+e))*1+1*(0.000000002+e) := by
               have hae := (norm_nonneg _).trans hbase
               have hk' := (norm_nonneg _).trans ih
               gcongr
           _ = _ := by push_cast; ring
  have hprod : Complex.exp ((-s)*(l:ℂ)) = Complex.exp z^K := by
    rw [← Complex.exp_nat_mul]
    dsimp [z]
    congr 1
    field_simp
  calc _ ≤ ‖(n:ℂ)^(-s)-Complex.exp ((-s)*(l:ℂ))‖+
          ‖Complex.exp ((-s)*(l:ℂ))-B‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
       _ ≤ 2*‖s‖*δ + (‖Complex.exp z^K-A^K‖+‖A^K-B‖) := by
         apply add_le_add hd
         rw [hprod]
         exact norm_sub_le_norm_sub_add_norm_sub _ _ _
       _ ≤ _ := by linarith only [hpower K,hPow]

end LeanLab.HelfgottMajor
