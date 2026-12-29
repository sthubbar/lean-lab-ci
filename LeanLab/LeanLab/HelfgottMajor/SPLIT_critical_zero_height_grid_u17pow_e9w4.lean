import LeanLab.HelfgottMajor.SPLIT_critical_zero_height_grid_u17n20base_e9w4

/-! Shared pow16 enclosure helpers for conductor 17 upper/lower grids, tag e9w4. -/
namespace LeanLab.HelfgottMajor.B1129S3_czh
open Complex Set
set_option maxRecDepth 200000


theorem sum_Icc1_eq_sum_range_gen_e9w4 {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, f m = ∑ j ∈ Finset.range n, f (j + 1) := by
  have hset : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hset, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg f (Nat.add_comm 1 j)

theorem norm_ofReal_add_ofReal_mul_I_le_e9w4 (a b : ℝ) :
    ‖((a : ℂ) + (b : ℂ) * Complex.I)‖ ≤ |a| + |b| := by
  have hre : (((a : ℂ) + (b : ℂ) * Complex.I).re) = a := by simp
  have him : (((a : ℂ) + (b : ℂ) * Complex.I).im) = b := by simp
  simpa [hre, him] using norm_le_abs_re_add_abs_im_e9w4 (((a : ℂ) + (b : ℂ) * Complex.I))

private theorem horner_exp16_pair_q1_e9w4 (L TT : ℤ) :
    let gmul : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ := fun u v =>
      (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)
    let Z : ℤ × ℤ := (-100000 * L, -2 * TT * L)
    let D : ℤ := 3200000000000000
    let E : ℤ := 362880 * D ^ 9
    let q9 : ℤ × ℤ := (1, 0)
    let q8 : ℤ × ℤ := let v := gmul Z q9; (9 * D + v.1, v.2)
    let q7 : ℤ × ℤ := let v := gmul Z q8; (72 * D ^ 2 + v.1, v.2)
    let q6 : ℤ × ℤ := let v := gmul Z q7; (504 * D ^ 3 + v.1, v.2)
    let q5 : ℤ × ℤ := let v := gmul Z q6; (3024 * D ^ 4 + v.1, v.2)
    let q4 : ℤ × ℤ := let v := gmul Z q5; (15120 * D ^ 5 + v.1, v.2)
    let q3 : ℤ × ℤ := let v := gmul Z q4; (60480 * D ^ 6 + v.1, v.2)
    let q2 : ℤ × ℤ := let v := gmul Z q3; (181440 * D ^ 7 + v.1, v.2)
    let q1 : ℤ × ℤ := let v := gmul Z q2; (362880 * D ^ 8 + v.1, v.2)
    let q0 : ℤ × ℤ := let v := gmul Z q1; (362880 * D ^ 9 + v.1, v.2)
    let pairC : ℤ × ℤ → ℂ := fun u => (u.1 : ℂ) + (u.2 : ℂ) * Complex.I
    pairC q0 = (E : ℂ) * (∑ j ∈ Finset.range 10, (pairC Z / (D : ℂ)) ^ j / (j.factorial : ℂ)) := by
  intros gmul Z D E q9 q8 q7 q6 q5 q4 q3 q2 q1 q0 pairC
  have hgmulC (u v : ℤ × ℤ) : pairC (gmul u v) = pairC u * pairC v := by
    dsimp only [pairC]
    apply Complex.ext <;> simp [gmul] <;> ring
  have hstepC (c : ℤ) (v : ℤ × ℤ) : pairC (c + v.1, v.2) = (c : ℂ) + pairC v := by
    dsimp only [pairC]
    apply Complex.ext <;> simp <;> ring
  have hq9 : pairC q9 = 1 := by simp [q9, pairC]
  have hq8 : pairC q8 = (9 * D : ℂ) + pairC Z * pairC q9 := by
    rw [show pairC q8 = pairC (let v := gmul Z q9; (9 * D + v.1, v.2)) from rfl, hstepC, hgmulC]
    simp
  have hq7 : pairC q7 = (72 * D ^ 2 : ℂ) + pairC Z * pairC q8 := by
    rw [show pairC q7 = pairC (let v := gmul Z q8; (72 * D ^ 2 + v.1, v.2)) from rfl, hstepC, hgmulC, hq8]
    simp
  have hq6 : pairC q6 = (504 * D ^ 3 : ℂ) + pairC Z * pairC q7 := by
    rw [show pairC q6 = pairC (let v := gmul Z q7; (504 * D ^ 3 + v.1, v.2)) from rfl, hstepC, hgmulC, hq7]
    simp
  have hq5 : pairC q5 = (3024 * D ^ 4 : ℂ) + pairC Z * pairC q6 := by
    rw [show pairC q5 = pairC (let v := gmul Z q6; (3024 * D ^ 4 + v.1, v.2)) from rfl, hstepC, hgmulC, hq6]
    simp
  have hq4 : pairC q4 = (15120 * D ^ 5 : ℂ) + pairC Z * pairC q5 := by
    rw [show pairC q4 = pairC (let v := gmul Z q5; (15120 * D ^ 5 + v.1, v.2)) from rfl, hstepC, hgmulC, hq5]
    simp
  have hq3 : pairC q3 = (60480 * D ^ 6 : ℂ) + pairC Z * pairC q4 := by
    rw [show pairC q3 = pairC (let v := gmul Z q4; (60480 * D ^ 6 + v.1, v.2)) from rfl, hstepC, hgmulC, hq4]
    simp
  have hq2 : pairC q2 = (181440 * D ^ 7 : ℂ) + pairC Z * pairC q3 := by
    rw [show pairC q2 = pairC (let v := gmul Z q3; (181440 * D ^ 7 + v.1, v.2)) from rfl, hstepC, hgmulC, hq3]
    simp
  have hq1 : pairC q1 = (362880 * D ^ 8 : ℂ) + pairC Z * pairC q2 := by
    rw [show pairC q1 = pairC (let v := gmul Z q2; (362880 * D ^ 8 + v.1, v.2)) from rfl, hstepC, hgmulC, hq2]
    simp
  have hq0 : pairC q0 = (362880 * D ^ 9 : ℂ) + pairC Z * pairC q1 := by
    rw [show pairC q0 = pairC (let v := gmul Z q1; (362880 * D ^ 9 + v.1, v.2)) from rfl, hstepC, hgmulC, hq1]
    simp
  rw [hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9]
  have hDne : (D : ℂ) ≠ 0 := by norm_num [D]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial]
  dsimp only [pairC, D, E]
  apply Complex.ext <;> field_simp [hDne] <;> ring



private theorem nat_cpow_taylor_cert_q1_e9w4 {n K : ℕ} (hn : 0<n) (hK : 0<K)
    (s A B : ℂ) (l δ e d : ℝ) (hl : 0 ≤ l) (hs : 0 ≤ s.re)
    (hlog : |Real.log n-l| ≤ δ) (hclose : ‖s‖*δ < 1)
    (hz : ‖(-s)*(l:ℂ)/K‖ ≤ 0.6) (hA : ‖A‖ ≤ 1)
    (hTaylor : ‖(∑ j ∈ Finset.range 10, ((-s)*(l:ℂ)/K)^j / j.factorial)-A‖ ≤ e)
    (hPow : ‖A^K-B‖ ≤ d) :
    ‖(n:ℂ)^(-s)-B‖ ≤ 2*‖s‖*δ + K*(2 / 1000000000 + e)+d := by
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
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'),← Complex.ofReal_natCast n, ← Complex.ofReal_log (by exact_mod_cast hn.le : (0:ℝ) ≤ n),mul_comm _ (-s)]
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
    field_simp <;> ring
  calc _ ≤ ‖(n:ℂ)^(-s)-Complex.exp ((-s)*(l:ℂ))‖+
          ‖Complex.exp ((-s)*(l:ℂ))-B‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
       _ ≤ 2*‖s‖*δ + (‖Complex.exp z^K-A^K‖+‖A^K-B‖) := by
         apply add_le_add hd
         rw [hprod]
         exact norm_sub_le_norm_sub_add_norm_sub _ _ _
       _ ≤ _ := by linarith only [hpower K,hPow]

theorem pow16_enclosure_q1_e9w4 (n : ℕ) (hn1 : 1 ≤ n) (L TT : ℤ)
    (hLnonneg : 0 ≤ L) (hLupper : L ≤ 6000000000) (hLone : n = 1 → L = 0)
    (hlog : |Real.log n - (L : ℝ) / 1000000000| ≤ 1 / 50000000)
    (hTT : |TT| ≤ 55000)
    (gmul : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ)
    (hgmul : gmul = fun u v =>
      (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1))
    (powQ : ℤ → ℤ → ℤ × ℤ)
    (hpowQ : powQ = fun L TT =>
      let Z : ℤ × ℤ := (-100000 * L, -2 * TT * L)
      let D : ℤ := 3200000000000000
      let q9 : ℤ × ℤ := (1, 0)
      let q8 : ℤ × ℤ := let v := gmul Z q9; (9 * D + v.1, v.2)
      let q7 : ℤ × ℤ := let v := gmul Z q8; (72 * D ^ 2 + v.1, v.2)
      let q6 : ℤ × ℤ := let v := gmul Z q7; (504 * D ^ 3 + v.1, v.2)
      let q5 : ℤ × ℤ := let v := gmul Z q6; (3024 * D ^ 4 + v.1, v.2)
      let q4 : ℤ × ℤ := let v := gmul Z q5; (15120 * D ^ 5 + v.1, v.2)
      let q3 : ℤ × ℤ := let v := gmul Z q4; (60480 * D ^ 6 + v.1, v.2)
      let q2 : ℤ × ℤ := let v := gmul Z q3; (181440 * D ^ 7 + v.1, v.2)
      let q1 : ℤ × ℤ := let v := gmul Z q2; (362880 * D ^ 8 + v.1, v.2)
      let q0 : ℤ × ℤ := let v := gmul Z q1; (362880 * D ^ 9 + v.1, v.2)
      q0)
    (E : ℤ)
    (hE : E = 362880 * (3200000000000000 : ℤ) ^ 9)
    (powFormula : ℤ → ℤ → ℤ × ℤ)
    (hpowFormula : powFormula = fun L TT =>
      let q := powQ L TT
      let a0 : ℤ × ℤ := ((1000000000 * q.1) / E, (1000000000 * q.2) / E)
      let a2 : ℤ × ℤ := gmul a0 a0
      let a4 : ℤ × ℤ := gmul a2 a2
      let a8 : ℤ × ℤ := gmul a4 a4
      let a16 : ℤ × ℤ := gmul a8 a8
      (a16.1 / (1000000000 : ℤ) ^ 15, a16.2 / (1000000000 : ℤ) ^ 15))
    (pairC : ℤ × ℤ → ℂ)
    (hpairC : pairC = fun u => (u.1 : ℂ) + (u.2 : ℂ) * Complex.I)
    :
    ‖(n : ℂ) ^ (-(1 / 2 + ((TT : ℝ) / 100000 : ℂ) * Complex.I)) -
      pairC (powFormula L TT) / 1000000000‖ ≤ 1 / 10000000  := by
  let gmulL : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ := fun u v =>
    (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)
  let powQL : ℤ → ℤ → ℤ × ℤ := fun L TT =>
    let Z : ℤ × ℤ := (-100000 * L, -2 * TT * L)
    let D : ℤ := 3200000000000000
    let q9 : ℤ × ℤ := (1, 0)
    let q8 : ℤ × ℤ := let v := gmulL Z q9; (9 * D + v.1, v.2)
    let q7 : ℤ × ℤ := let v := gmulL Z q8; (72 * D ^ 2 + v.1, v.2)
    let q6 : ℤ × ℤ := let v := gmulL Z q7; (504 * D ^ 3 + v.1, v.2)
    let q5 : ℤ × ℤ := let v := gmulL Z q6; (3024 * D ^ 4 + v.1, v.2)
    let q4 : ℤ × ℤ := let v := gmulL Z q5; (15120 * D ^ 5 + v.1, v.2)
    let q3 : ℤ × ℤ := let v := gmulL Z q4; (60480 * D ^ 6 + v.1, v.2)
    let q2 : ℤ × ℤ := let v := gmulL Z q3; (181440 * D ^ 7 + v.1, v.2)
    let q1 : ℤ × ℤ := let v := gmulL Z q2; (362880 * D ^ 8 + v.1, v.2)
    let q0 : ℤ × ℤ := let v := gmulL Z q1; (362880 * D ^ 9 + v.1, v.2)
    q0
  let EL : ℤ := 362880 * (3200000000000000 : ℤ) ^ 9
  let powFormulaL : ℤ → ℤ → ℤ × ℤ := fun L TT =>
    let q := powQL L TT
    let a0 : ℤ × ℤ := ((1000000000 * q.1) / EL, (1000000000 * q.2) / EL)
    let a2 : ℤ × ℤ := gmulL a0 a0
    let a4 : ℤ × ℤ := gmulL a2 a2
    let a8 : ℤ × ℤ := gmulL a4 a4
    let a16 : ℤ × ℤ := gmulL a8 a8
    (a16.1 / (1000000000 : ℤ) ^ 15, a16.2 / (1000000000 : ℤ) ^ 15)
  let pairCL : ℤ × ℤ → ℂ := fun u => (u.1 : ℂ) + (u.2 : ℂ) * Complex.I
  have hcore : ‖(n : ℂ) ^ (-(1 / 2 + ((TT : ℝ) / 100000 : ℂ) * Complex.I)) -
      pairCL (powFormulaL L TT) / 1000000000‖ ≤ 1 / 10000000 := by
      have hLnn : (0 : ℤ) ≤ L := hLnonneg
      have hLle : L ≤ 6000000000 := hLupper
      have hl0 : (0 : ℝ) ≤ (L : ℝ) / 1000000000 := by
        exact div_nonneg (by exact_mod_cast hLnn) (by norm_num)
      have hl6 : (L : ℝ) / 1000000000 ≤ 6 := by
        have hL6 : (L : ℝ) ≤ 6000000000 := by exact_mod_cast hLle
        rw [div_le_iff₀ (by norm_num)]
        norm_num
        linarith
      let s : ℂ := 1 / 2 + ((TT : ℝ) / 100000 : ℂ) * Complex.I
      let l : ℝ := (L : ℝ) / 1000000000
      let z : ℂ := (-s) * (l : ℂ) / 16
      have htabs : |(TT : ℝ)| ≤ 55000 := by exact_mod_cast hTT
      have hnim : |((TT : ℝ) / 100000)| ≤ 55 / 100 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100000)]
        have : |(TT : ℝ)| / 100000 ≤ 55000 / 100000 :=
          div_le_div_of_nonneg_right htabs (by norm_num)
        norm_num at this ⊢
        linarith
      have hsnorm : ‖s‖ ≤ 3 / 4 := by
        have hsq : ‖s‖ ^ 2 = (1 / 2) ^ 2 + ((TT : ℝ) / 100000) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; ring
        have hsqle : ((TT : ℝ) / 100000) ^ 2 ≤ (55 / 100) ^ 2 := by
          nlinarith [sq_abs ((TT : ℝ) / 100000), hnim, abs_nonneg ((TT : ℝ) / 100000)]
        have hsq2 : ‖s‖ ^ 2 ≤ (3 / 4) ^ 2 := by rw [hsq]; nlinarith
        nlinarith [norm_nonneg s]
      have hz16 : ‖(-s) * (l : ℂ) / 16‖ ≤ 0.6 := by
        have hl : ‖(l : ℂ)‖ = l := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
        rw [norm_div, norm_mul, norm_neg, hl, Complex.norm_ofNat]
        have hnum : ‖s‖ * l ≤ (3 / 4) * 6 := by
          exact mul_le_mul hsnorm hl6 hl0 (by norm_num)
        nlinarith
      have hclose : ‖s‖ * (1 / 50000000) < 1 := by nlinarith [norm_nonneg s, hsnorm]
      let Z : ℤ × ℤ := (-100000 * L, -2 * TT * L)
      let D : ℤ := 3200000000000000
      let Q : ℤ × ℤ := powQL L TT
      let Aint : ℤ × ℤ := ((1000000000 * Q.1) / EL, (1000000000 * Q.2) / EL)
      let A : ℂ := pairCL Aint / 1000000000
      let B : ℂ := pairCL (powFormulaL L TT) / 1000000000
      have hgmulC (u v : ℤ × ℤ) : pairCL (gmulL u v) = pairCL u * pairCL v := by
        dsimp only [pairCL]
        apply Complex.ext <;> simp [gmulL] <;> ring
      have hQpair : pairCL Q = (EL : ℂ) * (∑ j ∈ Finset.range 10, (pairCL Z / (D : ℂ)) ^ j / (j.factorial : ℂ)) := horner_exp16_pair_q1_e9w4 L TT
      have hzD : (-s) * (l : ℂ) / 16 = pairCL Z / (D : ℂ) := by
        dsimp only [pairCL]
        apply Complex.ext <;> simp [s, l, Z, D] <;> field_simp <;> ring
      have hP : (∑ j ∈ Finset.range 10, ((-s) * (l : ℂ) / 16) ^ j / (j.factorial : ℂ)) = pairCL Q / (EL : ℂ) := by
        rw [hzD, hQpair]
        have hEne : (EL : ℂ) ≠ 0 := by norm_num [EL]
        field_simp [hEne] <;> ring
      have hfloor_err (u v : ℤ) (M : ℤ) (hM : 0 < M) :
          ‖pairCL (u, v) / (M : ℂ) - pairCL (u / M, v / M)‖ ≤ 2 := by
        have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
        have hre : (pairCL (u, v) / (M : ℂ) - pairCL (u / M, v / M)).re =
            (u : ℝ) / (M : ℝ) - ((u / M : ℤ) : ℝ) := by simp [pairCL]
        have him : (pairCL (u, v) / (M : ℂ) - pairCL (u / M, v / M)).im =
            (v : ℝ) / (M : ℝ) - ((v / M : ℤ) : ℝ) := by simp [pairCL]
        refine (norm_le_abs_re_add_abs_im_e9w4 _).trans ?_
        rw [hre, him]
        have coord (x : ℤ) : |(x : ℝ) / (M : ℝ) - ((x / M : ℤ) : ℝ)| < 1 := by
          have hdec := Int.mul_ediv_add_emod x M
          have hmod0 := Int.emod_nonneg x (ne_of_gt hM)
          have hmodlt := Int.emod_lt_of_pos x hM
          have hdecR : (M : ℝ) * ((x / M : ℤ) : ℝ) + ((x % M : ℤ) : ℝ) = (x : ℝ) := by
            exact_mod_cast hdec
          have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
          have hxeq : (x : ℝ) / (M : ℝ) - ((x / M : ℤ) : ℝ) = ((x % M : ℤ) : ℝ) / (M : ℝ) := by
            field_simp [ne_of_gt hMpos]; linarith
          rw [hxeq, abs_of_nonneg (by positivity)]
          rw [div_lt_one hMpos]
          exact_mod_cast hmodlt
        have h1 := coord u
        have h2 := coord v
        have := abs_nonneg ((u : ℝ) / (M : ℝ) - ((u / M : ℤ) : ℝ))
        have := abs_nonneg ((v : ℝ) / (M : ℝ) - ((v / M : ℤ) : ℝ))
        linarith
      have hTaylor_bound : ‖(∑ j ∈ Finset.range 10, ((-s) * (l : ℂ) / 16) ^ j / (j.factorial : ℂ)) - A‖ ≤ 2 / 1000000000 := by
        rw [hP]
        have hEne : (EL : ℂ) ≠ 0 := by norm_num [EL]
        have hscale : pairCL Q / (EL : ℂ) - pairCL Aint / 1000000000 =
            (pairCL (1000000000 * Q.1, 1000000000 * Q.2) / (EL : ℂ) - pairCL Aint) / 1000000000 := by
          dsimp only [pairCL]
          apply Complex.ext <;> simp [Aint] <;> field_simp [hEne] <;> ring
        have hAint : Aint = ((1000000000 * Q.1) / EL, (1000000000 * Q.2) / EL) := rfl
        dsimp only [A]
        rw [hscale]
        simp only [Aint]
        rw [norm_div, Complex.norm_ofNat]
        have hfe := hfloor_err (1000000000 * Q.1) (1000000000 * Q.2) EL (by norm_num [EL])
        linarith [hfe]
      have hPow_bound : ‖A ^ 16 - B‖ ≤ 2 / 1000000000 := by
        have hpowC (u : ℤ × ℤ) : pairCL (gmulL u u) = pairCL u * pairCL u := by
          rw [hgmulC]
        let a0 : ℤ × ℤ := Aint
        let a2 : ℤ × ℤ := gmulL a0 a0
        let a4 : ℤ × ℤ := gmulL a2 a2
        let a8 : ℤ × ℤ := gmulL a4 a4
        let a16 : ℤ × ℤ := gmulL a8 a8
        have hA0 : pairCL a0 = pairCL Aint := rfl
        have hA2 : pairCL a2 = pairCL Aint ^ 2 := by
          dsimp only [a2, a0]; rw [hgmulC]; ring
        have hA4 : pairCL a4 = pairCL Aint ^ 4 := by
          dsimp only [a4, a2, a0]; simp only [hgmulC]; ring
        have hA8 : pairCL a8 = pairCL Aint ^ 8 := by
          dsimp only [a8, a4, a2, a0]; simp only [hgmulC]; ring
        have hA16 : pairCL a16 = pairCL Aint ^ 16 := by
          dsimp only [a16, a8]
          rw [hgmulC, hA8]
          ring
        have hBeq : B = pairCL (a16.1 / (1000000000 : ℤ) ^ 15, a16.2 / (1000000000 : ℤ) ^ 15) / 1000000000 := by
          dsimp only [B, a16, a8, a4, a2, a0]
        have hA16pow : A ^ 16 = pairCL a16 / ((1000000000 : ℂ) ^ 16) := by
          dsimp only [A]
          rw [div_pow, ← hA16]
        have hdiff : A ^ 16 - B = ((pairCL a16 / ((1000000000 : ℤ) ^ 15 : ℂ)) - pairCL (a16.1 / (1000000000 : ℤ) ^ 15, a16.2 / (1000000000 : ℤ) ^ 15)) / 1000000000 := by
          rw [hA16pow, hBeq]
          have hS15 : ((1000000000 : ℤ) ^ 15 : ℂ) = (1000000000 : ℂ) ^ 15 := by norm_num
          rw [hS15]
          field_simp <;> ring
        rw [hdiff, norm_div, Complex.norm_ofNat]
        have hfe := hfloor_err a16.1 a16.2 ((1000000000 : ℤ) ^ 15 : ℤ) (by norm_num)
        linarith
      have hexp_z_bound : ‖Complex.exp z - (∑ j ∈ Finset.range 10, z^j / (j.factorial : ℂ))‖ ≤ 2 / 1000000000 := by
        have h := Complex.exp_bound (x := z) (n := 10) (by
          have : ‖z‖ = ‖(-s) * (l : ℂ) / 16‖ := rfl
          rw [this]; linarith) (by decide)
        refine h.trans ?_
        have hz06 : ‖z‖ ≤ 0.6 := by simpa only [z] using hz16
        have hp : ‖z‖ ^ 10 ≤ (0.6 : ℝ) ^ 10 := pow_le_pow_left₀ (norm_nonneg z) hz06 10
        have hfac : (0 : ℝ) ≤ ((Nat.succ 10 : ℝ) * ((Nat.factorial 10 : ℝ) * (10 : ℝ))⁻¹) := by positivity
        have hstep := mul_le_mul_of_nonneg_right hp hfac
        refine hstep.trans ?_
        norm_num [Nat.factorial]
      have hA_le_one : ‖A‖ ≤ 1 := by
        by_cases hn1eq : n = 1
        · subst n
          have hL0 : L = 0 := hLone (by rfl)
          have hQone : Q = (EL, 0) := by
            dsimp only [Q, powQL, gmulL, Z]
            rw [hL0]
            simp
            rfl
          have hAint : Aint = (1000000000, 0) := by
            dsimp only [Aint]
            rw [hQone]
            decide
          have hA1 : A = 1 := by
            dsimp only [A, pairCL]
            rw [hAint]
            apply Complex.ext <;> simp
          rw [hA1]; norm_num
        · have hn2 : 2 ≤ n := by omega
          have hnR2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          have hl_ge : (1 / 2 : ℝ) ≤ l := by
            have hlog2 := Real.log_le_log (by norm_num : (0:ℝ) < 2) hnR2
            have hgt := Real.log_two_gt_d9
            have hlb := abs_le.mp hlog
            dsimp only [l]
            linarith
          have hz_re : z.re = - (l / 32) := by
            dsimp only [z]
            simp [s, Complex.mul_re, Complex.div_ofNat_re]; ring
          have hznorm : ‖Complex.exp z‖ ≤ 64 / 65 := by
            rw [Complex.norm_exp, hz_re, Real.exp_neg]
            have hpos : (0 : ℝ) < l / 32 := by linarith
            have hle : (1 : ℝ) + l / 32 ≤ (l / 32).exp := by
              have h := Real.add_one_le_exp (l / 32)
              linarith
            have hge : (1 : ℝ) / (l / 32).exp ≤ 1 / (1 + l / 32) := by
              apply one_div_le_one_div_of_le (by positivity) hle
            have hle2 : (1 : ℝ) / (1 + l / 32) ≤ 1 / (1 + (1/2) / 32) := by
              apply one_div_le_one_div_of_le (by norm_num) (by linarith)
            calc ((l / 32).exp)⁻¹ = 1 / (l / 32).exp := by rw [one_div]
              _ ≤ 1 / (1 + l / 32) := hge
              _ ≤ 1 / (1 + (1/2) / 32) := hle2
              _ ≤ 64 / 65 := by norm_num
          have hP_eq : (∑ j ∈ Finset.range 10, z^j / (j.factorial : ℂ)) = pairCL Q / (EL : ℂ) := by
            dsimp only [z]
            rw [hzD, hQpair]
            have hEne : (EL : ℂ) ≠ 0 := by norm_num [EL]
            field_simp [hEne] <;> ring
          have hA_bound : ‖A - pairCL Q / (EL : ℂ)‖ ≤ 2 / 1000000000 := by
            rw [← hP_eq, norm_sub_rev]
            simpa [z] using hTaylor_bound
          have hP_norm : ‖pairCL Q / (EL : ℂ)‖ ≤ 64 / 65 + 2 / 1000000000 := by
            have h := norm_add_le (pairCL Q / (EL : ℂ) - Complex.exp z) (Complex.exp z)
            have hone : pairCL Q / (EL : ℂ) - Complex.exp z + Complex.exp z = pairCL Q / (EL : ℂ) := by ring
            rw [hone] at h
            have hdiff : ‖pairCL Q / (EL : ℂ) - Complex.exp z‖ ≤ 2 / 1000000000 := by
              rw [← hP_eq, norm_sub_rev]
              exact hexp_z_bound
            linarith [h, hznorm, hdiff]
          calc ‖A‖ = ‖(A - pairCL Q / (EL : ℂ)) + pairCL Q / (EL : ℂ)‖ := by congr 1; ring
            _ ≤ ‖A - pairCL Q / (EL : ℂ)‖ + ‖pairCL Q / (EL : ℂ)‖ := norm_add_le _ _
            _ ≤ 1 := by linarith [hA_bound, hP_norm]
      have hpowcert := nat_cpow_taylor_cert_q1_e9w4 (n := n) (K := 16) (by omega) (by decide) s A B l (1 / 50000000) (2 / 1000000000) (2 / 1000000000)
        hl0 (by rw [show s.re = 1 / 2 by simp [s]]; norm_num) hlog hclose hz16 hA_le_one hTaylor_bound hPow_bound
      have hBeq : B = pairCL (powFormulaL L TT) / 1000000000 := by
        rfl
      rw [hBeq] at hpowcert
      refine hpowcert.trans ?_
      have h1 : 2 * ‖s‖ * (1 / 50000000 : ℝ) ≤ 2 * (3 / 4) * (1 / 50000000) := by
        nlinarith [norm_nonneg s, hsnorm]
      have h2 : ((16 : ℕ) : ℝ) * ((2 / 1000000000 : ℝ) + 2 / 1000000000) + 2 / 1000000000 ≤ 1 / 10000000 := by norm_num
      linarith [h1, h2]
  have hgL : gmulL = gmul := hgmul.symm
  have hEL : EL = E := hE.symm
  have hpQL : powQL = powQ := by
    rw [hpowQ]
    dsimp only [powQL]
    simp only [hgL]
  have hpfL : powFormulaL = powFormula := by
    rw [hpowFormula]
    dsimp only [powFormulaL]
    simp only [hpQL, hEL, hgL]
  have hpCL : pairCL = pairC := hpairC.symm
  rw [hpCL, hpfL] at hcore
  exact hcore

private theorem horner_exp16_pair_low_e9w4 (L TT : ℤ) :
    let gmul : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ := fun u v =>
      (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)
    let Z : ℤ × ℤ := (-256000 * L, -2 * TT * L)
    let D : ℤ := 8192000000000000
    let E : ℤ := 362880 * D ^ 9
    let q9 : ℤ × ℤ := (1, 0)
    let q8 : ℤ × ℤ := let v := gmul Z q9; (9 * D + v.1, v.2)
    let q7 : ℤ × ℤ := let v := gmul Z q8; (72 * D ^ 2 + v.1, v.2)
    let q6 : ℤ × ℤ := let v := gmul Z q7; (504 * D ^ 3 + v.1, v.2)
    let q5 : ℤ × ℤ := let v := gmul Z q6; (3024 * D ^ 4 + v.1, v.2)
    let q4 : ℤ × ℤ := let v := gmul Z q5; (15120 * D ^ 5 + v.1, v.2)
    let q3 : ℤ × ℤ := let v := gmul Z q4; (60480 * D ^ 6 + v.1, v.2)
    let q2 : ℤ × ℤ := let v := gmul Z q3; (181440 * D ^ 7 + v.1, v.2)
    let q1 : ℤ × ℤ := let v := gmul Z q2; (362880 * D ^ 8 + v.1, v.2)
    let q0 : ℤ × ℤ := let v := gmul Z q1; (362880 * D ^ 9 + v.1, v.2)
    let pairC : ℤ × ℤ → ℂ := fun u => (u.1 : ℂ) + (u.2 : ℂ) * Complex.I
    pairC q0 = (E : ℂ) * (∑ j ∈ Finset.range 10, (pairC Z / (D : ℂ)) ^ j / (j.factorial : ℂ)) := by
  intros gmul Z D E q9 q8 q7 q6 q5 q4 q3 q2 q1 q0 pairC
  have hgmulC (u v : ℤ × ℤ) : pairC (gmul u v) = pairC u * pairC v := by
    dsimp only [pairC]
    apply Complex.ext <;> simp [gmul] <;> ring
  have hstepC (c : ℤ) (v : ℤ × ℤ) : pairC (c + v.1, v.2) = (c : ℂ) + pairC v := by
    dsimp only [pairC]
    apply Complex.ext <;> simp <;> ring
  have hq9 : pairC q9 = 1 := by simp [q9, pairC]
  have hq8 : pairC q8 = (9 * D : ℂ) + pairC Z * pairC q9 := by
    rw [show pairC q8 = pairC (let v := gmul Z q9; (9 * D + v.1, v.2)) from rfl, hstepC, hgmulC]
    simp
  have hq7 : pairC q7 = (72 * D ^ 2 : ℂ) + pairC Z * pairC q8 := by
    rw [show pairC q7 = pairC (let v := gmul Z q8; (72 * D ^ 2 + v.1, v.2)) from rfl, hstepC, hgmulC, hq8]
    simp
  have hq6 : pairC q6 = (504 * D ^ 3 : ℂ) + pairC Z * pairC q7 := by
    rw [show pairC q6 = pairC (let v := gmul Z q7; (504 * D ^ 3 + v.1, v.2)) from rfl, hstepC, hgmulC, hq7]
    simp
  have hq5 : pairC q5 = (3024 * D ^ 4 : ℂ) + pairC Z * pairC q6 := by
    rw [show pairC q5 = pairC (let v := gmul Z q6; (3024 * D ^ 4 + v.1, v.2)) from rfl, hstepC, hgmulC, hq6]
    simp
  have hq4 : pairC q4 = (15120 * D ^ 5 : ℂ) + pairC Z * pairC q5 := by
    rw [show pairC q4 = pairC (let v := gmul Z q5; (15120 * D ^ 5 + v.1, v.2)) from rfl, hstepC, hgmulC, hq5]
    simp
  have hq3 : pairC q3 = (60480 * D ^ 6 : ℂ) + pairC Z * pairC q4 := by
    rw [show pairC q3 = pairC (let v := gmul Z q4; (60480 * D ^ 6 + v.1, v.2)) from rfl, hstepC, hgmulC, hq4]
    simp
  have hq2 : pairC q2 = (181440 * D ^ 7 : ℂ) + pairC Z * pairC q3 := by
    rw [show pairC q2 = pairC (let v := gmul Z q3; (181440 * D ^ 7 + v.1, v.2)) from rfl, hstepC, hgmulC, hq3]
    simp
  have hq1 : pairC q1 = (362880 * D ^ 8 : ℂ) + pairC Z * pairC q2 := by
    rw [show pairC q1 = pairC (let v := gmul Z q2; (362880 * D ^ 8 + v.1, v.2)) from rfl, hstepC, hgmulC, hq2]
    simp
  have hq0 : pairC q0 = (362880 * D ^ 9 : ℂ) + pairC Z * pairC q1 := by
    rw [show pairC q0 = pairC (let v := gmul Z q1; (362880 * D ^ 9 + v.1, v.2)) from rfl, hstepC, hgmulC, hq1]
    simp
  rw [hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9]
  have hDne : (D : ℂ) ≠ 0 := by norm_num [D]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial]
  dsimp only [pairC, D, E]
  apply Complex.ext <;> field_simp [hDne] <;> ring



private theorem nat_cpow_taylor_cert_low_e9w4 {n K : ℕ} (hn : 0<n) (hK : 0<K)
    (s A B : ℂ) (l δ e d : ℝ) (hl : 0 ≤ l) (hs : 0 ≤ s.re)
    (hlog : |Real.log n-l| ≤ δ) (hclose : ‖s‖*δ < 1)
    (hz : ‖(-s)*(l:ℂ)/K‖ ≤ 0.6) (hA : ‖A‖ ≤ 1)
    (hTaylor : ‖(∑ j ∈ Finset.range 10, ((-s)*(l:ℂ)/K)^j / j.factorial)-A‖ ≤ e)
    (hPow : ‖A^K-B‖ ≤ d) :
    ‖(n:ℂ)^(-s)-B‖ ≤ 2*‖s‖*δ + K*(2 / 1000000000 + e)+d := by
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
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'),← Complex.ofReal_natCast n, ← Complex.ofReal_log (by exact_mod_cast hn.le : (0:ℝ) ≤ n),mul_comm _ (-s)]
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
    field_simp <;> ring
  calc _ ≤ ‖(n:ℂ)^(-s)-Complex.exp ((-s)*(l:ℂ))‖+
          ‖Complex.exp ((-s)*(l:ℂ))-B‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
       _ ≤ 2*‖s‖*δ + (‖Complex.exp z^K-A^K‖+‖A^K-B‖) := by
         apply add_le_add hd
         rw [hprod]
         exact norm_sub_le_norm_sub_add_norm_sub _ _ _
       _ ≤ _ := by linarith only [hpower K,hPow]

theorem pow16_enclosure_low_e9w4 (n : ℕ) (hn1 : 1 ≤ n) (L TT : ℤ)
    (hLnonneg : 0 ≤ L) (hLupper : L ≤ 6000000000) (hLone : n = 1 → L = 0)
    (hlog : |Real.log n - (L : ℝ) / 1000000000| ≤ 1 / 50000000)
    (hTT : |TT| ≤ 97000)
    (gmul : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ)
    (hgmul : gmul = fun u v =>
      (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1))
    (powQ : ℤ → ℤ → ℤ × ℤ)
    (hpowQ : powQ = fun L TT =>
      let Z : ℤ × ℤ := (-256000 * L, -2 * TT * L)
      let D : ℤ := 8192000000000000
      let q9 : ℤ × ℤ := (1, 0)
      let q8 : ℤ × ℤ := let v := gmul Z q9; (9 * D + v.1, v.2)
      let q7 : ℤ × ℤ := let v := gmul Z q8; (72 * D ^ 2 + v.1, v.2)
      let q6 : ℤ × ℤ := let v := gmul Z q7; (504 * D ^ 3 + v.1, v.2)
      let q5 : ℤ × ℤ := let v := gmul Z q6; (3024 * D ^ 4 + v.1, v.2)
      let q4 : ℤ × ℤ := let v := gmul Z q5; (15120 * D ^ 5 + v.1, v.2)
      let q3 : ℤ × ℤ := let v := gmul Z q4; (60480 * D ^ 6 + v.1, v.2)
      let q2 : ℤ × ℤ := let v := gmul Z q3; (181440 * D ^ 7 + v.1, v.2)
      let q1 : ℤ × ℤ := let v := gmul Z q2; (362880 * D ^ 8 + v.1, v.2)
      let q0 : ℤ × ℤ := let v := gmul Z q1; (362880 * D ^ 9 + v.1, v.2)
      q0)
    (E : ℤ)
    (hE : E = 362880 * (8192000000000000 : ℤ) ^ 9)
    (powFormula : ℤ → ℤ → ℤ × ℤ)
    (hpowFormula : powFormula = fun L TT =>
      let q := powQ L TT
      let a0 : ℤ × ℤ := ((1000000000 * q.1) / E, (1000000000 * q.2) / E)
      let a2 : ℤ × ℤ := gmul a0 a0
      let a4 : ℤ × ℤ := gmul a2 a2
      let a8 : ℤ × ℤ := gmul a4 a4
      let a16 : ℤ × ℤ := gmul a8 a8
      (a16.1 / (1000000000 : ℤ) ^ 15, a16.2 / (1000000000 : ℤ) ^ 15))
    (pairC : ℤ × ℤ → ℂ)
    (hpairC : pairC = fun u => (u.1 : ℂ) + (u.2 : ℂ) * Complex.I)
    :
    ‖(n : ℂ) ^ (-(1 / 2 + ((TT : ℝ) / 256000 : ℂ) * Complex.I)) -
      pairC (powFormula L TT) / 1000000000‖ ≤ 1 / 10500000  := by
  let gmulL : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ := fun u v =>
    (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)
  let powQL : ℤ → ℤ → ℤ × ℤ := fun L TT =>
    let Z : ℤ × ℤ := (-256000 * L, -2 * TT * L)
    let D : ℤ := 8192000000000000
    let q9 : ℤ × ℤ := (1, 0)
    let q8 : ℤ × ℤ := let v := gmulL Z q9; (9 * D + v.1, v.2)
    let q7 : ℤ × ℤ := let v := gmulL Z q8; (72 * D ^ 2 + v.1, v.2)
    let q6 : ℤ × ℤ := let v := gmulL Z q7; (504 * D ^ 3 + v.1, v.2)
    let q5 : ℤ × ℤ := let v := gmulL Z q6; (3024 * D ^ 4 + v.1, v.2)
    let q4 : ℤ × ℤ := let v := gmulL Z q5; (15120 * D ^ 5 + v.1, v.2)
    let q3 : ℤ × ℤ := let v := gmulL Z q4; (60480 * D ^ 6 + v.1, v.2)
    let q2 : ℤ × ℤ := let v := gmulL Z q3; (181440 * D ^ 7 + v.1, v.2)
    let q1 : ℤ × ℤ := let v := gmulL Z q2; (362880 * D ^ 8 + v.1, v.2)
    let q0 : ℤ × ℤ := let v := gmulL Z q1; (362880 * D ^ 9 + v.1, v.2)
    q0
  let EL : ℤ := 362880 * (8192000000000000 : ℤ) ^ 9
  let powFormulaL : ℤ → ℤ → ℤ × ℤ := fun L TT =>
    let q := powQL L TT
    let a0 : ℤ × ℤ := ((1000000000 * q.1) / EL, (1000000000 * q.2) / EL)
    let a2 : ℤ × ℤ := gmulL a0 a0
    let a4 : ℤ × ℤ := gmulL a2 a2
    let a8 : ℤ × ℤ := gmulL a4 a4
    let a16 : ℤ × ℤ := gmulL a8 a8
    (a16.1 / (1000000000 : ℤ) ^ 15, a16.2 / (1000000000 : ℤ) ^ 15)
  let pairCL : ℤ × ℤ → ℂ := fun u => (u.1 : ℂ) + (u.2 : ℂ) * Complex.I
  have hcore : ‖(n : ℂ) ^ (-(1 / 2 + ((TT : ℝ) / 256000 : ℂ) * Complex.I)) -
      pairCL (powFormulaL L TT) / 1000000000‖ ≤ 1 / 10500000 := by
      have hLnn : (0 : ℤ) ≤ L := hLnonneg
      have hLle : L ≤ 6000000000 := hLupper
      have hl0 : (0 : ℝ) ≤ (L : ℝ) / 1000000000 := by
        exact div_nonneg (by exact_mod_cast hLnn) (by norm_num)
      have hl6 : (L : ℝ) / 1000000000 ≤ 6 := by
        have hL6 : (L : ℝ) ≤ 6000000000 := by exact_mod_cast hLle
        rw [div_le_iff₀ (by norm_num)]
        norm_num
        linarith
      let s : ℂ := 1 / 2 + ((TT : ℝ) / 256000 : ℂ) * Complex.I
      let l : ℝ := (L : ℝ) / 1000000000
      let z : ℂ := (-s) * (l : ℂ) / 16
      have htabs : |(TT : ℝ)| ≤ 97000 := by exact_mod_cast hTT
      have hnim : |((TT : ℝ) / 256000)| ≤ 39 / 100 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256000)]
        have : |(TT : ℝ)| / 256000 ≤ 97000 / 256000 :=
          div_le_div_of_nonneg_right htabs (by norm_num)
        norm_num at this ⊢
        linarith
      have hsnorm : ‖s‖ ≤ 7 / 10 := by
        have hsq : ‖s‖ ^ 2 = (1 / 2) ^ 2 + ((TT : ℝ) / 256000) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; ring
        have hsqle : ((TT : ℝ) / 256000) ^ 2 ≤ (39 / 100) ^ 2 := by
          nlinarith [sq_abs ((TT : ℝ) / 256000), hnim, abs_nonneg ((TT : ℝ) / 256000)]
        have hsq2 : ‖s‖ ^ 2 ≤ (7 / 10) ^ 2 := by rw [hsq]; nlinarith
        nlinarith [norm_nonneg s]
      have hz16 : ‖(-s) * (l : ℂ) / 16‖ ≤ 0.6 := by
        have hl : ‖(l : ℂ)‖ = l := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
        rw [norm_div, norm_mul, norm_neg, hl, Complex.norm_ofNat]
        have hnum : ‖s‖ * l ≤ (7 / 10) * 6 := by
          exact mul_le_mul hsnorm hl6 hl0 (by norm_num)
        nlinarith
      have hclose : ‖s‖ * (1 / 50000000) < 1 := by nlinarith [norm_nonneg s, hsnorm]
      let Z : ℤ × ℤ := (-256000 * L, -2 * TT * L)
      let D : ℤ := 8192000000000000
      let Q : ℤ × ℤ := powQL L TT
      let Aint : ℤ × ℤ := ((1000000000 * Q.1) / EL, (1000000000 * Q.2) / EL)
      let A : ℂ := pairCL Aint / 1000000000
      let B : ℂ := pairCL (powFormulaL L TT) / 1000000000
      have hgmulC (u v : ℤ × ℤ) : pairCL (gmulL u v) = pairCL u * pairCL v := by
        dsimp only [pairCL]
        apply Complex.ext <;> simp [gmulL] <;> ring
      have hQpair : pairCL Q = (EL : ℂ) * (∑ j ∈ Finset.range 10, (pairCL Z / (D : ℂ)) ^ j / (j.factorial : ℂ)) := horner_exp16_pair_low_e9w4 L TT
      have hzD : (-s) * (l : ℂ) / 16 = pairCL Z / (D : ℂ) := by
        dsimp only [pairCL]
        apply Complex.ext <;> simp [s, l, Z, D] <;> field_simp <;> ring
      have hP : (∑ j ∈ Finset.range 10, ((-s) * (l : ℂ) / 16) ^ j / (j.factorial : ℂ)) = pairCL Q / (EL : ℂ) := by
        rw [hzD, hQpair]
        have hEne : (EL : ℂ) ≠ 0 := by norm_num [EL]
        field_simp [hEne] <;> ring
      have hfloor_err (u v : ℤ) (M : ℤ) (hM : 0 < M) :
          ‖pairCL (u, v) / (M : ℂ) - pairCL (u / M, v / M)‖ ≤ 2 := by
        have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
        have hre : (pairCL (u, v) / (M : ℂ) - pairCL (u / M, v / M)).re =
            (u : ℝ) / (M : ℝ) - ((u / M : ℤ) : ℝ) := by simp [pairCL]
        have him : (pairCL (u, v) / (M : ℂ) - pairCL (u / M, v / M)).im =
            (v : ℝ) / (M : ℝ) - ((v / M : ℤ) : ℝ) := by simp [pairCL]
        refine (norm_le_abs_re_add_abs_im_e9w4 _).trans ?_
        rw [hre, him]
        have coord (x : ℤ) : |(x : ℝ) / (M : ℝ) - ((x / M : ℤ) : ℝ)| < 1 := by
          have hdec := Int.mul_ediv_add_emod x M
          have hmod0 := Int.emod_nonneg x (ne_of_gt hM)
          have hmodlt := Int.emod_lt_of_pos x hM
          have hdecR : (M : ℝ) * ((x / M : ℤ) : ℝ) + ((x % M : ℤ) : ℝ) = (x : ℝ) := by
            exact_mod_cast hdec
          have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
          have hxeq : (x : ℝ) / (M : ℝ) - ((x / M : ℤ) : ℝ) = ((x % M : ℤ) : ℝ) / (M : ℝ) := by
            field_simp [ne_of_gt hMpos]; linarith
          rw [hxeq, abs_of_nonneg (by positivity)]
          rw [div_lt_one hMpos]
          exact_mod_cast hmodlt
        have h1 := coord u
        have h2 := coord v
        have := abs_nonneg ((u : ℝ) / (M : ℝ) - ((u / M : ℤ) : ℝ))
        have := abs_nonneg ((v : ℝ) / (M : ℝ) - ((v / M : ℤ) : ℝ))
        linarith
      have hTaylor_bound : ‖(∑ j ∈ Finset.range 10, ((-s) * (l : ℂ) / 16) ^ j / (j.factorial : ℂ)) - A‖ ≤ 2 / 1000000000 := by
        rw [hP]
        have hEne : (EL : ℂ) ≠ 0 := by norm_num [EL]
        have hscale : pairCL Q / (EL : ℂ) - pairCL Aint / 1000000000 =
            (pairCL (1000000000 * Q.1, 1000000000 * Q.2) / (EL : ℂ) - pairCL Aint) / 1000000000 := by
          dsimp only [pairCL]
          apply Complex.ext <;> simp [Aint] <;> field_simp [hEne] <;> ring
        have hAint : Aint = ((1000000000 * Q.1) / EL, (1000000000 * Q.2) / EL) := rfl
        dsimp only [A]
        rw [hscale]
        simp only [Aint]
        rw [norm_div, Complex.norm_ofNat]
        have hfe := hfloor_err (1000000000 * Q.1) (1000000000 * Q.2) EL (by norm_num [EL])
        linarith [hfe]
      have hPow_bound : ‖A ^ 16 - B‖ ≤ 2 / 1000000000 := by
        have hpowC (u : ℤ × ℤ) : pairCL (gmulL u u) = pairCL u * pairCL u := by
          rw [hgmulC]
        let a0 : ℤ × ℤ := Aint
        let a2 : ℤ × ℤ := gmulL a0 a0
        let a4 : ℤ × ℤ := gmulL a2 a2
        let a8 : ℤ × ℤ := gmulL a4 a4
        let a16 : ℤ × ℤ := gmulL a8 a8
        have hA0 : pairCL a0 = pairCL Aint := rfl
        have hA2 : pairCL a2 = pairCL Aint ^ 2 := by
          dsimp only [a2, a0]; rw [hgmulC]; ring
        have hA4 : pairCL a4 = pairCL Aint ^ 4 := by
          dsimp only [a4, a2, a0]; simp only [hgmulC]; ring
        have hA8 : pairCL a8 = pairCL Aint ^ 8 := by
          dsimp only [a8, a4, a2, a0]; simp only [hgmulC]; ring
        have hA16 : pairCL a16 = pairCL Aint ^ 16 := by
          dsimp only [a16, a8]
          rw [hgmulC, hA8]
          ring
        have hBeq : B = pairCL (a16.1 / (1000000000 : ℤ) ^ 15, a16.2 / (1000000000 : ℤ) ^ 15) / 1000000000 := by
          dsimp only [B, a16, a8, a4, a2, a0]
        have hA16pow : A ^ 16 = pairCL a16 / ((1000000000 : ℂ) ^ 16) := by
          dsimp only [A]
          rw [div_pow, ← hA16]
        have hdiff : A ^ 16 - B = ((pairCL a16 / ((1000000000 : ℤ) ^ 15 : ℂ)) - pairCL (a16.1 / (1000000000 : ℤ) ^ 15, a16.2 / (1000000000 : ℤ) ^ 15)) / 1000000000 := by
          rw [hA16pow, hBeq]
          have hS15 : ((1000000000 : ℤ) ^ 15 : ℂ) = (1000000000 : ℂ) ^ 15 := by norm_num
          rw [hS15]
          field_simp <;> ring
        rw [hdiff, norm_div, Complex.norm_ofNat]
        have hfe := hfloor_err a16.1 a16.2 ((1000000000 : ℤ) ^ 15 : ℤ) (by norm_num)
        linarith
      have hexp_z_bound : ‖Complex.exp z - (∑ j ∈ Finset.range 10, z^j / (j.factorial : ℂ))‖ ≤ 2 / 1000000000 := by
        have h := Complex.exp_bound (x := z) (n := 10) (by
          have : ‖z‖ = ‖(-s) * (l : ℂ) / 16‖ := rfl
          rw [this]; linarith) (by decide)
        refine h.trans ?_
        have hz06 : ‖z‖ ≤ 0.6 := by simpa only [z] using hz16
        have hp : ‖z‖ ^ 10 ≤ (0.6 : ℝ) ^ 10 := pow_le_pow_left₀ (norm_nonneg z) hz06 10
        have hfac : (0 : ℝ) ≤ ((Nat.succ 10 : ℝ) * ((Nat.factorial 10 : ℝ) * (10 : ℝ))⁻¹) := by positivity
        have hstep := mul_le_mul_of_nonneg_right hp hfac
        refine hstep.trans ?_
        norm_num [Nat.factorial]
      have hA_le_one : ‖A‖ ≤ 1 := by
        by_cases hn1eq : n = 1
        · subst n
          have hL0 : L = 0 := hLone (by rfl)
          have hQone : Q = (EL, 0) := by
            dsimp only [Q, powQL, gmulL, Z]
            rw [hL0]
            simp
            rfl
          have hAint : Aint = (1000000000, 0) := by
            dsimp only [Aint]
            rw [hQone]
            decide
          have hA1 : A = 1 := by
            dsimp only [A, pairCL]
            rw [hAint]
            apply Complex.ext <;> simp
          rw [hA1]; norm_num
        · have hn2 : 2 ≤ n := by omega
          have hnR2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          have hl_ge : (1 / 2 : ℝ) ≤ l := by
            have hlog2 := Real.log_le_log (by norm_num : (0:ℝ) < 2) hnR2
            have hgt := Real.log_two_gt_d9
            have hlb := abs_le.mp hlog
            dsimp only [l]
            linarith
          have hz_re : z.re = - (l / 32) := by
            dsimp only [z]
            simp [s, Complex.mul_re, Complex.div_ofNat_re]; ring
          have hznorm : ‖Complex.exp z‖ ≤ 64 / 65 := by
            rw [Complex.norm_exp, hz_re, Real.exp_neg]
            have hpos : (0 : ℝ) < l / 32 := by linarith
            have hle : (1 : ℝ) + l / 32 ≤ (l / 32).exp := by
              have h := Real.add_one_le_exp (l / 32)
              linarith
            have hge : (1 : ℝ) / (l / 32).exp ≤ 1 / (1 + l / 32) := by
              apply one_div_le_one_div_of_le (by positivity) hle
            have hle2 : (1 : ℝ) / (1 + l / 32) ≤ 1 / (1 + (1/2) / 32) := by
              apply one_div_le_one_div_of_le (by norm_num) (by linarith)
            calc ((l / 32).exp)⁻¹ = 1 / (l / 32).exp := by rw [one_div]
              _ ≤ 1 / (1 + l / 32) := hge
              _ ≤ 1 / (1 + (1/2) / 32) := hle2
              _ ≤ 64 / 65 := by norm_num
          have hP_eq : (∑ j ∈ Finset.range 10, z^j / (j.factorial : ℂ)) = pairCL Q / (EL : ℂ) := by
            dsimp only [z]
            rw [hzD, hQpair]
            have hEne : (EL : ℂ) ≠ 0 := by norm_num [EL]
            field_simp [hEne] <;> ring
          have hA_bound : ‖A - pairCL Q / (EL : ℂ)‖ ≤ 2 / 1000000000 := by
            rw [← hP_eq, norm_sub_rev]
            simpa [z] using hTaylor_bound
          have hP_norm : ‖pairCL Q / (EL : ℂ)‖ ≤ 64 / 65 + 2 / 1000000000 := by
            have h := norm_add_le (pairCL Q / (EL : ℂ) - Complex.exp z) (Complex.exp z)
            have hone : pairCL Q / (EL : ℂ) - Complex.exp z + Complex.exp z = pairCL Q / (EL : ℂ) := by ring
            rw [hone] at h
            have hdiff : ‖pairCL Q / (EL : ℂ) - Complex.exp z‖ ≤ 2 / 1000000000 := by
              rw [← hP_eq, norm_sub_rev]
              exact hexp_z_bound
            linarith [h, hznorm, hdiff]
          calc ‖A‖ = ‖(A - pairCL Q / (EL : ℂ)) + pairCL Q / (EL : ℂ)‖ := by congr 1; ring
            _ ≤ ‖A - pairCL Q / (EL : ℂ)‖ + ‖pairCL Q / (EL : ℂ)‖ := norm_add_le _ _
            _ ≤ 1 := by linarith [hA_bound, hP_norm]
      have hpowcert := nat_cpow_taylor_cert_low_e9w4 (n := n) (K := 16) (by omega) (by decide) s A B l (1 / 50000000) (2 / 1000000000) (2 / 1000000000)
        hl0 (by rw [show s.re = 1 / 2 by simp [s]]; norm_num) hlog hclose hz16 hA_le_one hTaylor_bound hPow_bound
      have hBeq : B = pairCL (powFormulaL L TT) / 1000000000 := by
        rfl
      rw [hBeq] at hpowcert
      refine hpowcert.trans ?_
      have h1 : 2 * ‖s‖ * (1 / 50000000 : ℝ) ≤ 2 * (7 / 10) * (1 / 50000000) := by
        nlinarith [norm_nonneg s, hsnorm]
      have h2 : ((16 : ℕ) : ℝ) * ((2 / 1000000000 : ℝ) + 2 / 1000000000) + 2 / 1000000000 ≤ 1 / 10500000 := by norm_num
      linarith [h1, h2]
  have hgL : gmulL = gmul := hgmul.symm
  have hEL : EL = E := hE.symm
  have hpQL : powQL = powQ := by
    rw [hpowQ]
    dsimp only [powQL]
    simp only [hgL]
  have hpfL : powFormulaL = powFormula := by
    rw [hpowFormula]
    dsimp only [powFormulaL]
    simp only [hpQL, hEL, hgL]
  have hpCL : pairCL = pairC := hpairC.symm
  rw [hpCL, hpfL] at hcore
  exact hcore

end LeanLab.HelfgottMajor.B1129S3_czh
