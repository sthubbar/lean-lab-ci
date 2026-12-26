import LeanLab.HelfgottMajor.Feed1122BandZeroFreeGeneric_z4q7

namespace LeanLab.HelfgottMajor.LowZeroUniqueAux_x9v4m

open Complex
open LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
open MeasureTheory Set Filter Topology HurwitzZeta

variable {q : ℕ} [NeZero q]

lemma cpow_half_auxN_x9v4m (q N a : ℕ) (hq : 0 < q) (hM : 0 < q*N+a) (s : ℂ) :
    (q:ℂ)^(-s) * ((((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s)) / 2) =
      (((q*N+a:ℕ):ℂ))^(-s) * (1 / 2) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hbase : ((N:ℂ) + (a:ℂ) / (q:ℂ)) = ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) := by
    push_cast; field_simp [hqC]
  rw [hbase]
  have h := cpow_mul_div_base_nat_z4q7 q (q*N+a) hq hM s
  calc (q:ℂ)^(-s) * (((((q*N+a:ℕ):ℂ)) / (q:ℂ))^(-s) / 2)
      = ((q:ℂ)^(-s) * (((((q*N+a:ℕ):ℂ)) / (q:ℂ))^(-s))) / 2 := by ring
    _ = (((q*N+a:ℕ):ℂ))^(-s) / 2 := by rw [h]
    _ = (((q*N+a:ℕ):ℂ))^(-s) * (1 / 2) := by ring

lemma cpow_pole_auxN_x9v4m (q N a : ℕ) (hq : 0 < q) (hM : 0 < q*N+a) (s : ℂ) :
    (q:ℂ)^(-s) * ((((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s)) / (s - 1)) =
      (((q*N+a:ℕ):ℂ))^(-s) *
        (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)⁻¹)) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hbase : ((N:ℂ) + (a:ℂ) / (q:ℂ)) = ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) := by
    push_cast; field_simp [hqC]
  set M : ℕ := q*N + a
  have hMC : ((M:ℕ):ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [hbase, cpow_div_nat_z4q7 q M hq hM (1 - s)]
  rw [cpow_one_sub_nat_z4q7 M hM s, cpow_one_sub_nat_z4q7 q hq s]
  have hqpow : (q:ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hqC
  have hMpow : ((M:ℕ):ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hMC
  field_simp [hqC, hMC, hqpow, hMpow]

lemma cpow_B2_auxN_x9v4m (q N a : ℕ) (hq : 0 < q) (hM : 0 < q*N+a) (s : ℂ) :
    (q:ℂ)^(-s) * (s * ((((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1))) / 12) =
      (((q*N+a:ℕ):ℂ))^(-s) *
        (((q:ℂ) * s) / (12 * ((((q*N+a:ℕ):ℂ))))) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hbase : ((N:ℂ) + (a:ℂ) / (q:ℂ)) = ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) := by
    push_cast; field_simp [hqC]
  set M : ℕ := q*N + a
  have hMC : ((M:ℕ):ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [hbase, cpow_div_nat_z4q7 q M hq hM (-s - 1)]
  rw [cpow_neg_sub_one_nat_z4q7 M hM s, cpow_neg_sub_one_nat_z4q7 q hq s]
  have hqpow : (q:ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hqC
  have hMpow : ((M:ℕ):ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hMC
  field_simp [hqC, hMC, hqpow, hMpow]

lemma EM2_single_eq_gen_x9v4m (q N a : ℕ) (hq : 0 < q) (ha1 : 1 ≤ a) (s : ℂ)
    (hs1 : s ≠ 1) :
    (q:ℂ)^(-s) *
      ((∑ n ∈ Finset.range N, ((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s)) +
        ((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s) / (s - 1) +
        ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s) / 2 +
        s * ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1) / 12) =
    (∑ n ∈ Finset.range N, (((q*n+a:ℕ):ℂ))^(-s)) +
      (((q*N+a:ℕ):ℂ))^(-s) *
        (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)⁻¹) + 1 / 2 +
          (q:ℂ) * s / (12 * ((((q*N+a:ℕ):ℂ))))) := by
  have hMpos : 0 < q*N + a := by omega
  have hsum : (q:ℂ)^(-s) * (∑ n ∈ Finset.range N, ((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s))
      = ∑ n ∈ Finset.range N, (((q*n+a:ℕ):ℂ))^(-s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hna : 0 < q*n + a := by
      have : 0 ≤ q*n := by positivity
      omega
    exact cpow_frac_aux_z4q7 q n a hq hna s
  rw [mul_add, mul_add, mul_add, hsum, cpow_pole_auxN_x9v4m q N a hq hMpos s,
    cpow_half_auxN_x9v4m q N a hq hMpos s, cpow_B2_auxN_x9v4m q N a hq hMpos s]
  ring

lemma hasDerivAt_nat_cpow_neg_x9v4m (m : ℕ) (hm : 0 < m) (s : ℂ) :
    HasDerivAt (fun z : ℂ => ((m:ℂ))^(-z)) (-(Real.log m : ℂ) * ((m:ℂ))^(-s)) s := by
  have hmc : ((m:ℂ)) ≠ 0 := by exact_mod_cast hm.ne'
  have h : HasDerivAt (fun z : ℂ => ((m:ℂ))^((-z))) (((m:ℂ))^(-s) * Complex.log ((m:ℂ)) * (-1)) s := by
    simpa using (hasDerivAt_neg' s).const_cpow (c := ((m:ℂ))) (Or.inl hmc)
  have hlog : Complex.log ((m:ℂ)) = (Real.log m : ℂ) := by
    rw [← Complex.ofReal_natCast m, ← Complex.ofReal_log (Nat.cast_nonneg m)]
  convert h using 1
  rw [hlog]
  ring

lemma hasDerivAt_Pj_x9v4m (m j : ℕ) (hm : 0 < m) (s : ℂ) :
    HasDerivAt (fun z : ℂ => (-(Real.log m : ℂ))^j * ((m:ℂ))^(-z))
      ((-(Real.log m : ℂ))^(j+1) * ((m:ℂ))^(-s)) s := by
  have h := (hasDerivAt_nat_cpow_neg_x9v4m m hm s).const_mul ((-(Real.log m : ℂ))^j)
  convert h using 1
  ring

lemma hasDerivAt_R0_x9v4m (q N a : ℕ) (s : ℂ) (hs1 : s ≠ 1) :
    HasDerivAt
      (fun z : ℂ => (((q*N+a:ℕ):ℂ)) / (q:ℂ) * (z - 1)⁻¹ + 1 / 2 +
        (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ)))))
      (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)^2)⁻¹ +
        (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ))))) s := by
  have hden : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hinv : HasDerivAt (fun z : ℂ => (z - 1)⁻¹) (-((s - 1)^2)⁻¹) s := by
    have h := ((hasDerivAt_id s).sub_const (1 : ℂ)).inv hden
    convert h using 1
    · ext z; rfl
    · simp only [id_eq]; ring
  have hlin : HasDerivAt (fun z : ℂ => (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ)))))
      ((q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ))))) s := by
    have h1 : HasDerivAt (fun z : ℂ => (q:ℂ) * z) (q:ℂ) s := by
      simpa using (hasDerivAt_id s).const_mul (q:ℂ)
    exact h1.div_const (12 * ((((q*N+a:ℕ):ℂ))))
  have h := ((hinv.const_mul ((((q*N+a:ℕ):ℂ)) / (q:ℂ))).add_const (1/2)).add hlin
  convert h using 1
  ring

lemma hasDerivAt_R1_x9v4m (q N a : ℕ) (s : ℂ) (hs1 : s ≠ 1) :
    HasDerivAt
      (fun z : ℂ => -((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
        (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))
      (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)^3)⁻¹) s := by
  have hden : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hbase : HasDerivAt (fun z : ℂ => (z - 1)^2) (2 * (s - 1)) s := by
    have h := ((hasDerivAt_id s).sub_const (1 : ℂ)).pow 2
    convert h using 1
    · ext z; rfl
    · simp only [id_eq]; ring
  have hp : (s - 1)^2 ≠ 0 := pow_ne_zero 2 hden
  have h2 : HasDerivAt (fun z : ℂ => ((z - 1)^2)⁻¹) (-2 * ((s - 1)^3)⁻¹) s := by
    have h := hbase.inv hp
    convert h using 1
    field_simp [hden]
  have h := (h2.const_mul (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)))).add_const ((q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))
  convert h using 1
  ring

lemma hasDerivAt_R2_x9v4m (q N a : ℕ) (s : ℂ) (hs1 : s ≠ 1) :
    HasDerivAt
      (fun z : ℂ => 2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹)
      (-6 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)^4)⁻¹) s := by
  have hden : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hbase : HasDerivAt (fun z : ℂ => (z - 1)^3) (3 * (s - 1)^2) s := by
    have h := ((hasDerivAt_id s).sub_const (1 : ℂ)).pow 3
    convert h using 1
    · ext z; rfl
    · simp only [id_eq]; ring
  have hp : (s - 1)^3 ≠ 0 := pow_ne_zero 3 hden
  have h := hbase.inv hp
  have h' := h.const_mul (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)))
  convert h' using 1
  field_simp [hden]
  ring

lemma hasDerivAt_T0_x9v4m (q N a : ℕ) (hq : 0 < q) (ha : 1 ≤ a)
    (s : ℂ) (hs1 : s ≠ 1) :
    HasDerivAt
      (fun z : ℂ => (Finset.range N).sum (fun n => (((q*n+a:ℕ):ℂ))^(-z)) +
        (((q*N+a:ℕ):ℂ))^(-z) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))))
      ((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ)) * (((q*n+a:ℕ):ℂ))^(-s)) +
        (-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-s)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (s - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * s / (12 * ((((q*N+a:ℕ):ℂ))))) +
        (((q*N+a:ℕ):ℂ))^(-s) *
          (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))) s := by
  have hsum : HasDerivAt (fun z : ℂ => (Finset.range N).sum (fun n => (((q*n+a:ℕ):ℂ))^(-z)))
      ((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ)) * (((q*n+a:ℕ):ℂ))^(-s))) s := by
    refine HasDerivAt.fun_sum ?_
    intro n hn
    have hpos : 0 < q*n + a := by
      have : 0 ≤ q*n := by positivity
      omega
    have h := hasDerivAt_Pj_x9v4m (q*n+a) 0 hpos s
    simpa using h
  have hmbpos : 0 < q*N + a := by omega
  have hp := hasDerivAt_Pj_x9v4m (q*N+a) 0 hmbpos s
  have hR := hasDerivAt_R0_x9v4m q N a s hs1
  have hprod := hp.mul hR
  have htot := hsum.add hprod
  convert htot using 1
  · ext z; simp only [Pi.add_apply, Pi.mul_apply]; push_cast; ring_nf
  · simp only [show (0 + 1 : ℕ) = 1 by norm_num, pow_one, pow_zero, one_mul]
    push_cast; ring_nf

lemma hasDerivAt_T1_x9v4m (q N a : ℕ) (hq : 0 < q) (ha : 1 ≤ a)
    (s : ℂ) (hs1 : s ≠ 1) :
    HasDerivAt
      (fun z : ℂ =>
        (Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ)) * (((q*n+a:ℕ):ℂ))^(-z)) +
        (-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))) +
        (((q*N+a:ℕ):ℂ))^(-z) *
          (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ))))))
      ((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-s)) +
        ((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-s)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (s - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * s / (12 * ((((q*N+a:ℕ):ℂ))))) +
        2 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-s)) *
          (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))) +
        (((q*N+a:ℕ):ℂ))^(-s) *
          (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)^3)⁻¹)) s := by
  have hsum : HasDerivAt
      (fun z : ℂ => (Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ)) * (((q*n+a:ℕ):ℂ))^(-z)))
      ((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-s))) s := by
    refine HasDerivAt.fun_sum ?_
    intro n hn
    have hpos : 0 < q*n + a := by
      have : 0 ≤ q*n := by positivity
      omega
    have h := hasDerivAt_Pj_x9v4m (q*n+a) 1 hpos s
    convert h using 1
    · push_cast; ring_nf
    · simp only [show (1 + 1 : ℕ) = 2 by norm_num, pow_one]
      push_cast; ring_nf
  have hmbpos : 0 < q*N + a := by omega
  have hp1 := hasDerivAt_Pj_x9v4m (q*N+a) 1 hmbpos s
  have hp0 := hasDerivAt_Pj_x9v4m (q*N+a) 0 hmbpos s
  have hR0 := hasDerivAt_R0_x9v4m q N a s hs1
  have hR1 := hasDerivAt_R1_x9v4m q N a s hs1
  have hterm1 := hp1.mul hR0
  have hterm2 := hp0.mul hR1
  have htot := (hsum.add hterm1).add hterm2
  convert htot using 1
  · ext z; simp only [Pi.add_apply, Pi.mul_apply]; push_cast; ring_nf
  · simp only [show (0 + 1 : ℕ) = 1 by norm_num, show (1 + 1 : ℕ) = 2 by norm_num,
      pow_one, pow_zero, one_mul]
    push_cast; ring_nf

lemma hasDerivAt_T2_x9v4m (q N a : ℕ) (hq : 0 < q) (ha : 1 ≤ a)
    (s : ℂ) (hs1 : s ≠ 1) :
    HasDerivAt
      (fun z : ℂ =>
        (Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-z)) +
        ((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-z)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (z - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * z / (12 * ((((q*N+a:ℕ):ℂ))))) +
        2 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-z)) *
          (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))) +
        (((q*N+a:ℕ):ℂ))^(-z) *
          (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((z - 1)^3)⁻¹))
      ((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^3 * (((q*n+a:ℕ):ℂ))^(-s)) +
        ((-(Real.log (q*N+a) : ℂ))^3 * (((q*N+a:ℕ):ℂ))^(-s)) *
          (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * (s - 1)⁻¹ + 1 / 2 +
            (q:ℂ) * s / (12 * ((((q*N+a:ℕ):ℂ))))) +
        3 * (((-(Real.log (q*N+a) : ℂ))^2 * (((q*N+a:ℕ):ℂ))^(-s)) *
          (-((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)^2)⁻¹ +
            (q:ℂ) / (12 * ((((q*N+a:ℕ):ℂ)))))) +
        3 * ((-(Real.log (q*N+a) : ℂ) * (((q*N+a:ℕ):ℂ))^(-s)) *
          (2 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)^3)⁻¹)) +
        (((q*N+a:ℕ):ℂ))^(-s) *
          (-6 * ((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)^4)⁻¹)) s := by
  have hsum : HasDerivAt
      (fun z : ℂ => (Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^2 * (((q*n+a:ℕ):ℂ))^(-z)))
      ((Finset.range N).sum (fun n => (-(Real.log (q*n+a) : ℂ))^3 * (((q*n+a:ℕ):ℂ))^(-s))) s := by
    refine HasDerivAt.fun_sum ?_
    intro n hn
    have hpos : 0 < q*n + a := by
      have : 0 ≤ q*n := by positivity
      omega
    have h := hasDerivAt_Pj_x9v4m (q*n+a) 2 hpos s
    convert h using 1
    · push_cast; ring_nf
    · simp only [show (2 + 1 : ℕ) = 3 by norm_num]
      push_cast; ring_nf
  have hmbpos : 0 < q*N + a := by omega
  have hp2 := hasDerivAt_Pj_x9v4m (q*N+a) 2 hmbpos s
  have hp1 := hasDerivAt_Pj_x9v4m (q*N+a) 1 hmbpos s
  have hp0 := hasDerivAt_Pj_x9v4m (q*N+a) 0 hmbpos s
  have hR0 := hasDerivAt_R0_x9v4m q N a s hs1
  have hR1 := hasDerivAt_R1_x9v4m q N a s hs1
  have hR2 := hasDerivAt_R2_x9v4m q N a s hs1
  have ht1 := hp2.mul hR0
  have ht2 := (hp1.mul hR1).const_mul 2
  have ht3 := hp0.mul hR2
  have htot := ((hsum.add ht1).add ht2).add ht3
  convert htot using 1
  · ext z; simp only [Pi.add_apply, Pi.mul_apply]; push_cast; ring_nf
  · simp only [show (0 + 1 : ℕ) = 1 by norm_num, show (1 + 1 : ℕ) = 2 by norm_num,
      show (2 + 1 : ℕ) = 3 by norm_num, pow_one, pow_zero, one_mul]
    push_cast; ring_nf

open MeasureTheory Set Filter Topology HurwitzZeta

lemma L_sub_P0_x9v4m (χ : DirichletCharacter ℂ q) (hq : 0 < q) {N : ℕ}
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    DirichletCharacter.LFunction χ s -
      (Finset.Icc 1 q).sum (fun a => χ a *
        ((Finset.range N).sum (fun n => (((q*n+a:ℕ):ℂ))^(-s)) +
          (((q*N+a:ℕ):ℂ))^(-s) *
            (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)⁻¹) + 1 / 2 +
              (q:ℂ) * s / (12 * ((((q*N+a:ℕ):ℂ))))))) =
      (q:ℂ)^(-s) *
        (Finset.Icc 1 q).sum (fun a => χ a *
          (-(s * (s + 1) / 2) *
            ∫ u in Ioi (N:ℝ),
              ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
                ((((u : ℝ) + (a : ℝ) / q : ℝ)) : ℂ) ^ (-s - 2))) := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hP : (Finset.Icc 1 q).sum (fun a => χ a *
        ((Finset.range N).sum (fun n => (((q*n+a:ℕ):ℂ))^(-s)) +
          (((q*N+a:ℕ):ℂ))^(-s) *
            (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)⁻¹) + 1 / 2 +
              (q:ℂ) * s / (12 * ((((q*N+a:ℕ):ℂ)))))))
      = (q:ℂ)^(-s) *
        (Finset.Icc 1 q).sum (fun a =>
          χ a * ((∑ n ∈ Finset.range N, (((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s))) +
            ((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s) / (s - 1) +
            ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s) / 2 +
            s * ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1) / 12)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hsingle := EM2_single_eq_gen_x9v4m q N a hq ha1 s hs1
    rw [← hsingle]
    ring
  have hL := LFunction_eq_sum_Icc_z4q7 χ s
  have hsum : ∀ a ∈ Finset.Icc 1 q,
      (q:ℂ)^(-s) * (χ a * hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s) -
        (q:ℂ)^(-s) * (χ a *
          ((∑ n ∈ Finset.range N, (((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s))) +
            ((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s) / (s - 1) +
            ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s) / 2 +
            s * ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1) / 12))
      = (q:ℂ)^(-s) * (χ a *
          (-(s * (s + 1) / 2) *
            ∫ u in Ioi (N:ℝ),
              ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
                ((((u : ℝ) + (a : ℝ) / q : ℝ)) : ℂ) ^ (-s - 2))) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haq : a ≤ q := (Finset.mem_Icc.mp ha).2
    have hβ0 : 0 < (a : ℝ) / q := div_pos (by exact_mod_cast (show 0 < a by omega)) hqR
    have hβ1 : (a : ℝ) / q ≤ 1 := (div_le_one hqR).mpr (by exact_mod_cast haq)
    have hEM := hurwitzZeta_EM2_z4q7 hβ0 hβ1 hs hs1 N
    have hEM' : hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s -
        (∑ n ∈ Finset.range N, (((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s))) =
        ((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s) / (s - 1) +
          ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s) / 2 +
          s * ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1) / 12 -
          s * (s + 1) / 2 *
            ∫ u in Ioi (N:ℝ),
              ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
                ((((u : ℝ) + (a : ℝ) / q : ℝ)) : ℂ) ^ (-s - 2) := by
      convert hEM using 2 <;> push_cast <;> ring
    have hdel : hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s -
        ((∑ n ∈ Finset.range N, (((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s))) +
          ((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s) / (s - 1) +
          ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s) / 2 +
          s * ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1) / 12) =
        -(s * (s + 1) / 2 *
          ∫ u in Ioi (N:ℝ),
            ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
              ((((u : ℝ) + (a : ℝ) / q : ℝ)) : ℂ) ^ (-s - 2)) := by
      calc hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s -
          ((∑ n ∈ Finset.range N, (((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s))) +
            ((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s) / (s - 1) +
            ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s) / 2 +
            s * ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1) / 12) =
            (hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s -
              (∑ n ∈ Finset.range N, (((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s)))) -
            (((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s) / (s - 1) +
              ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s) / 2 +
              s * ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1) / 12) := by ring
        _ = - (s * (s + 1) / 2 *
          ∫ u in Ioi (N:ℝ),
            ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
              ((((u : ℝ) + (a : ℝ) / q : ℝ)) : ℂ) ^ (-s - 2)) := by
          rw [hEM']; ring
    have hfactor : (q:ℂ)^(-s) * (χ a * hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s) -
        (q:ℂ)^(-s) * (χ a *
          ((∑ n ∈ Finset.range N, (((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s))) +
            ((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s) / (s - 1) +
            ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s) / 2 +
            s * ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1) / 12)) =
        (q:ℂ)^(-s) * χ a *
          (hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s -
            ((∑ n ∈ Finset.range N, (((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s))) +
              ((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s) / (s - 1) +
              ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s) / 2 +
              s * ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1) / 12)) := by ring
    rw [hfactor, hdel]
    ring
  calc DirichletCharacter.LFunction χ s -
      (Finset.Icc 1 q).sum (fun a => χ a *
        ((Finset.range N).sum (fun n => (((q*n+a:ℕ):ℂ))^(-s)) +
          (((q*N+a:ℕ):ℂ))^(-s) *
            (((((q*N+a:ℕ):ℂ)) / (q:ℂ)) * ((s - 1)⁻¹) + 1 / 2 +
              (q:ℂ) * s / (12 * ((((q*N+a:ℕ):ℂ)))))))
      = (q:ℂ)^(-s) *
          (Finset.Icc 1 q).sum (fun a => χ a * hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s) -
        (q:ℂ)^(-s) *
          (Finset.Icc 1 q).sum (fun a => χ a *
            ((∑ n ∈ Finset.range N, (((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s))) +
              ((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s) / (s - 1) +
              ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s) / 2 +
              s * ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1) / 12)) := by
        rw [hL, hP]
    _ = (Finset.Icc 1 q).sum (fun a =>
          ((q:ℂ)^(-s) * (χ a * hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s) -
            (q:ℂ)^(-s) * (χ a *
              ((∑ n ∈ Finset.range N, (((n:ℂ) + (a:ℂ) / (q:ℂ))^(-s))) +
                ((N:ℂ) + (a:ℂ) / (q:ℂ))^(1 - s) / (s - 1) +
                ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s) / 2 +
                s * ((N:ℂ) + (a:ℂ) / (q:ℂ))^(-s - 1) / 12)))) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_sub_distrib]
    _ = (Finset.Icc 1 q).sum (fun a => (q:ℂ)^(-s) * (χ a *
          (-(s * (s + 1) / 2) *
            ∫ u in Ioi (N:ℝ),
              ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
                ((((u : ℝ) + (a : ℝ) / q : ℝ)) : ℂ) ^ (-s - 2)))) :=
        Finset.sum_congr rfl hsum
    _ = (q:ℂ)^(-s) * (Finset.Icc 1 q).sum (fun a => χ a *
          (-(s * (s + 1) / 2) *
            ∫ u in Ioi (N:ℝ),
              ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
                ((((u : ℝ) + (a : ℝ) / q : ℝ)) : ℂ) ^ (-s - 2))) := by
        rw [Finset.mul_sum]

lemma hasDerivAt_Eterm_x9v4m (q N a : ℕ) (hq : 0 < q) (ha : 1 ≤ a)
    {s : ℂ} (hs : -1 < s.re) :
    let β : ℝ := (a : ℝ) / q
    let J : ℂ → ℂ := fun z => ∫ u in Ioi (N:ℝ),
      ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
        ((((u : ℝ) + β : ℝ)) : ℂ) ^ (-z - 2)
    HasDerivAt (fun z : ℂ => -(z * (z + 1) / 2) * J z)
      (-((2 * s + 1) / 2) * J s +
        -(s * (s + 1) / 2) *
          (∫ u in Ioi (N:ℝ),
            ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
              (-(((Real.log (u + β) : ℝ) : ℂ))) *
              ((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2))) s := by
  intro β J
  have hβ0 : 0 < β := div_pos (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast hq)
  have hJ := hasDerivAt_B2_integral_z4q7 (β := β) hβ0 N (s := s) hs
  have hpoly : HasDerivAt (fun z : ℂ => -(z * (z + 1) / 2)) (-((2 * s + 1) / 2)) s := by
    have h1 : HasDerivAt (fun z : ℂ => z * (z + 1)) (2 * s + 1) s := by
      have h := (hasDerivAt_id s).mul ((hasDerivAt_id s).add_const (1:ℂ))
      convert h using 1
      · ext z; simp only [Pi.mul_apply, id_eq]
      · simp [id_eq]; ring
    have h2 := h1.div_const 2
    have h2neg := h2.neg
    convert h2neg using 1
  have h := hpoly.mul hJ
  simpa only [J, Pi.mul_def] using h

lemma integrableOn_log_rpow_shift_x9v4m {β : ℝ} (hβ : 0 < β) {N : ℕ}
    (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun u : ℝ => Real.log (u + β) * (u + β) ^ (-p - 1)) (Ioi (N:ℝ)) := by
  have hN0 : (0:ℝ) ≤ (N:ℝ) := by positivity
  have hdom : IntegrableOn (fun u : ℝ => (2 / p) * (u + β) ^ (-(p / 2) - 1)) (Ioi (N:ℝ)) := by
    have ha : -(p / 2) - 1 < -1 := by linarith
    exact (integrableOn_shift_rpow_z4q7 hN0 hβ ha).const_mul (2 / p)
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    have huN : (N:ℝ) < u := mem_Ioi.mp hu
    have hup : 0 < u + β := by linarith
    have hcu : ContinuousAt (fun x : ℝ => x + β) u := continuousAt_id.add_const β
    have hc1 : ContinuousAt (fun x : ℝ => Real.log (x + β)) u := hcu.log hup.ne'
    have hc2 : ContinuousAt (fun x : ℝ => (x + β) ^ (-p - 1)) u :=
      hcu.rpow_const (p := -p - 1) (Or.inl hup.ne')
    exact (hc1.mul hc2).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have huN : (N:ℝ) < u := mem_Ioi.mp hu
    have hup : 0 < u + β := by linarith
    have hulog : 0 ≤ Real.log (u + β) := by
      apply Real.log_nonneg
      have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hpowpos : 0 ≤ (u + β) ^ (-p - 1) := Real.rpow_nonneg hup.le _
    have hfnn : 0 ≤ Real.log (u + β) * (u + β) ^ (-p - 1) := mul_nonneg hulog hpowpos
    rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
    have hlog : Real.log (u + β) ≤ (u + β) ^ (p / 2) / (p / 2) :=
      Real.log_le_rpow_div hup.le (by positivity)
    calc Real.log (u + β) * (u + β) ^ (-p - 1)
        ≤ ((u + β) ^ (p / 2) / (p / 2)) * (u + β) ^ (-p - 1) :=
          mul_le_mul_of_nonneg_right hlog hpowpos
      _ = (2 / p) * (u + β) ^ (-(p / 2) - 1) := by
          have hpow : (u + β) ^ (p / 2) * (u + β) ^ (-p - 1) =
              (u + β) ^ (-(p / 2) - 1) := by
            rw [← Real.rpow_add hup (p / 2) (-p - 1)]
            congr 1
            ring
          calc ((u + β) ^ (p / 2) / (p / 2)) * (u + β) ^ (-p - 1)
              = (1 / (p / 2)) * ((u + β) ^ (p / 2) * (u + β) ^ (-p - 1)) := by ring
            _ = (2 / p) * (u + β) ^ (-(p / 2) - 1) := by rw [hpow]; ring

lemma integral_Ioi_log_rpow_shift_x9v4m {β : ℝ} (hβ : 0 < β) {N : ℕ}
    (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p) :
    ∫ u in Ioi (N:ℝ), Real.log (u + β) * (u + β) ^ (-p - 1) =
      (N + β) ^ (-p) * (Real.log ((N:ℝ) + β) / p + 1 / p ^ 2) := by
  have hN0 : (0:ℝ) ≤ (N:ℝ) := by positivity
  have hint := integrableOn_log_rpow_shift_x9v4m hβ hN hp
  let H : ℝ → ℝ := fun y => -(y ^ (-p) * (Real.log y / p + 1 / p ^ 2))
  have hderiv : ∀ y ∈ Set.Ioi (0:ℝ), HasDerivAt H (Real.log y * y ^ (-p - 1)) y := by
    intro y hy
    have hypos : 0 < y := hy
    have hpow := Real.hasDerivAt_rpow_const (x := y) (p := (-p)) (Or.inl hypos.ne')
    have hlog := (Real.hasDerivAt_log hypos.ne').div_const p
    have hsum := hlog.add_const (1 / p ^ 2)
    have hprod := hpow.mul hsum
    have hneg := hprod.neg
    convert hneg using 1
    have hsplit : y ^ (-p) = y ^ (-p - 1) * y := by
      rw [← Real.rpow_add_one hypos.ne' (-p - 1)]
      congr 1
      ring
    have hpow1 : y ^ (-p - 1) * y = y ^ (-p - 1) * y := rfl
    rw [show y ^ (-p) = y ^ (-p - 1) * y from hsplit]
    field_simp [hypos.ne', hp.ne']
    ring
  have hFin : ∀ M : ℕ,
      ∫ u in (N:ℝ)..(M:ℝ), Real.log (u + β) * (u + β) ^ (-p - 1) =
        ∫ y in ((N:ℝ) + β)..((M:ℝ) + β), Real.log y * y ^ (-p - 1) := by
    intro M
    have h := intervalIntegral.integral_comp_add_right
      (f := fun y : ℝ => Real.log y * y ^ (-p - 1))
      (a := (N:ℝ)) (b := (M:ℝ)) (d := β)
    simpa using h
  have hFTC : ∀ M : ℕ,
      ∫ y in ((N:ℝ) + β)..((M:ℝ) + β), Real.log y * y ^ (-p - 1) =
        H ((M:ℝ) + β) - H ((N:ℝ) + β) := by
    intro M
    have hcont : ContinuousOn (fun y : ℝ => Real.log y * y ^ (-p - 1))
        (Set.uIcc ((N:ℝ) + β) ((M:ℝ) + β)) := by
      intro y hy
      have hmin : (0:ℝ) < min ((N:ℝ) + β) ((M:ℝ) + β) := by
        apply lt_min
        · linarith
        · have : (0:ℝ) ≤ (M:ℝ) := by positivity
          linarith
      have hmem : y ∈ Set.Icc (min ((N:ℝ) + β) ((M:ℝ) + β))
          (max ((N:ℝ) + β) ((M:ℝ) + β)) := by
        simpa [Set.uIcc] using hy
      have hypos : 0 < y := lt_of_lt_of_le hmin hmem.1
      exact ((Real.continuousAt_log hypos.ne').mul
        (Real.continuousAt_rpow_const y (-p - 1) (Or.inl hypos.ne'))).continuousWithinAt
    have hder : ∀ y ∈ Set.uIcc ((N:ℝ) + β) ((M:ℝ) + β),
        HasDerivAt H (Real.log y * y ^ (-p - 1)) y := by
      intro y hy
      have hmin : (0:ℝ) < min ((N:ℝ) + β) ((M:ℝ) + β) := by
        apply lt_min
        · linarith
        · have : (0:ℝ) ≤ (M:ℝ) := by positivity
          linarith
      have hmem : y ∈ Set.Icc (min ((N:ℝ) + β) ((M:ℝ) + β))
          (max ((N:ℝ) + β) ((M:ℝ) + β)) := by simpa [Set.uIcc] using hy
      exact hderiv y (lt_of_lt_of_le hmin hmem.1)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
  have hL : Tendsto (fun M : ℕ =>
      ∫ u in (N:ℝ)..(M:ℝ), Real.log (u + β) * (u + β) ^ (-p - 1)) atTop
      (𝓝 (∫ u in Ioi (N:ℝ), Real.log (u + β) * (u + β) ^ (-p - 1))) :=
    intervalIntegral_tendsto_integral_Ioi (N:ℝ) hint tendsto_natCast_atTop_atTop
  have hyT : Tendsto (fun M : ℕ => (M:ℝ) + β) atTop atTop :=
    tendsto_atTop_add_const_right atTop β tendsto_natCast_atTop_atTop
  have hpow0 : Tendsto (fun M : ℕ => ((M:ℝ) + β) ^ (-p)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp).comp hyT
  have hlog0 : Tendsto (fun M : ℕ =>
      Real.log ((M:ℝ) + β) / ((M:ℝ) + β) ^ p) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero).comp hyT
  have hlogmul : Tendsto (fun M : ℕ =>
      Real.log ((M:ℝ) + β) * ((M:ℝ) + β) ^ (-p)) atTop (𝓝 0) := by
    refine hlog0.congr' ?_
    filter_upwards with M
    have hpos : (0:ℝ) < (M:ℝ) + β := by positivity
    rw [Real.rpow_neg hpos.le p, div_eq_mul_inv]
  have hH0 : Tendsto (fun M : ℕ => H ((M:ℝ) + β)) atTop (𝓝 0) := by
    have h1 := hlogmul.div_const p
    have h2 := hpow0.const_mul (1 / p ^ 2)
    have h3 := (h1.add h2).neg
    convert h3 using 1
    · ext M
      simp only [H]
      field_simp [hp.ne']
    · norm_num
  have hR : Tendsto (fun M : ℕ => H ((M:ℝ) + β) - H ((N:ℝ) + β)) atTop
      (𝓝 (0 - H ((N:ℝ) + β))) := hH0.sub_const _
  -- simpler: show limit equals 0 - H(N+β)
  have hR2 : Tendsto (fun M : ℕ =>
      ∫ u in (N:ℝ)..(M:ℝ), Real.log (u + β) * (u + β) ^ (-p - 1)) atTop
      (𝓝 (0 - H ((N:ℝ) + β))) := by
    refine hR.congr' ?_
    filter_upwards with M
    rw [hFin M, hFTC M]
  have heq := tendsto_nhds_unique hL hR2
  rw [heq]
  simp only [H]
  have hcpos : 0 < (N:ℝ) + β := by positivity
  field_simp [hcpos.ne', hp.ne']
  ring

lemma norm_B2_integral_log_le_x9v4m {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 1 ≤ N)
    {s : ℂ} (hs : -1 < s.re) :
    ‖∫ u in Ioi (N:ℝ),
        ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
          (-(((Real.log (u + β) : ℝ) : ℂ))) *
          ((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2)‖ ≤
      (1 / 6) * ((N + β) ^ (-s.re - 1) *
        (Real.log ((N:ℝ) + β) / (s.re + 1) + 1 / (s.re + 1) ^ 2)) := by
  have hN0 : (0:ℝ) ≤ (N:ℝ) := by positivity
  have hNβ : (0:ℝ) < (N:ℝ) + β := by linarith
  have hp : 0 < s.re + 1 := by linarith
  have hexp : -s.re - 2 < -1 := by linarith
  have hintlog := integrableOn_log_rpow_shift_x9v4m hβ hN hp
  have hdomInt : IntegrableOn (fun u : ℝ =>
      (1 / 6) * (Real.log (u + β) * (u + β) ^ (-(s.re + 1) - 1))) (Ioi (N:ℝ)) :=
    hintlog.const_mul (1 / 6)
  have hval : ∫ u in Ioi (N:ℝ),
      (1 / 6) * (Real.log (u + β) * (u + β) ^ (-(s.re + 1) - 1)) =
      (1 / 6) * ((N + β) ^ (-s.re - 1) *
        (Real.log ((N:ℝ) + β) / (s.re + 1) + 1 / (s.re + 1) ^ 2)) := by
    rw [integral_const_mul, integral_Ioi_log_rpow_shift_x9v4m hβ hN hp]
    have hexp' : -(s.re + 1) = -s.re - 1 := by ring
    rw [hexp']
  rw [← hval]
  set f : ℝ → ℂ := fun u => ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
      (-(((Real.log (u + β) : ℝ) : ℂ))) * ((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2) with hf
  have hnn : ∀ u ∈ Ioi (N:ℝ), ‖f u‖ =
      |(Int.fract u) ^ 2 - Int.fract u + 1 / 6| * Real.log (u + β) * (u + β) ^ (-s.re - 2) := by
    intro u hu
    have huN : (N:ℝ) < u := mem_Ioi.mp hu
    have hup : 0 < u + β := by linarith
    have hulog : 0 ≤ Real.log (u + β) := by
      apply Real.log_nonneg
      have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
      linarith
    rw [hf]
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg hulog]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hup]
    have hre : ((-s - 2 : ℂ)).re = -s.re - 2 := by simp
    rw [hre]
  have hmeasf : AEStronglyMeasurable (fun u : ℝ => ‖f u‖) (volume.restrict (Ioi (N:ℝ))) := by
    rw [hf]
    refine Measurable.aestronglyMeasurable ?_
    have hm1 : Measurable (fun u : ℝ =>
        ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ)) :=
      Complex.measurable_ofReal.comp
        (((measurable_fract_z4q7.pow_const 2).sub measurable_fract_z4q7).add_const _)
    have hm2 : Measurable (fun u : ℝ =>
        (-(((Real.log (u + β) : ℝ) : ℂ)))) :=
      (Complex.measurable_ofReal.comp
        (Real.measurable_log.comp (measurable_id.add_const β))).neg
    have hm3 : Measurable (fun u : ℝ =>
        ((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2)) :=
      (Complex.measurable_ofReal.comp (measurable_id.add_const β)).pow_const _
    exact ((hm1.mul hm2).mul hm3).norm
  have hle : ∀ᵐ u ∂(volume.restrict (Ioi (N:ℝ))),
      ‖f u‖ ≤ (1 / 6) * (Real.log (u + β) * (u + β) ^ (-(s.re + 1) - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have huN : (N:ℝ) < u := mem_Ioi.mp hu
    have hup : 0 < u + β := by linarith
    have hulog : 0 ≤ Real.log (u + β) := by
      apply Real.log_nonneg
      have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
      linarith
    rw [hnn u (mem_Ioi.mpr huN)]
    have hB := abs_B2_le_z4q7 u
    have hpowpos : 0 ≤ (u + β) ^ (-s.re - 2) := Real.rpow_nonneg hup.le _
    have h1 : |(Int.fract u) ^ 2 - Int.fract u + 1 / 6| * Real.log (u + β) * (u + β) ^ (-s.re - 2)
        ≤ (1 / 6) * (Real.log (u + β) * (u + β) ^ (-s.re - 2)) := by
      have hlogpow : 0 ≤ Real.log (u + β) * (u + β) ^ (-s.re - 2) := mul_nonneg hulog hpowpos
      calc _ = |(Int.fract u) ^ 2 - Int.fract u + 1 / 6| *
              (Real.log (u + β) * (u + β) ^ (-s.re - 2)) := by ring
        _ ≤ (1 / 6) * (Real.log (u + β) * (u + β) ^ (-s.re - 2)) :=
              mul_le_mul_of_nonneg_right hB hlogpow
        _ = _ := by ring
    have hexp' : -(s.re + 1) - 1 = -s.re - 2 := by ring
    have hpow_eq : (u + β) ^ (-(s.re + 1) - 1) = (u + β) ^ (-s.re - 2) := by rw [hexp']
    rw [hpow_eq]
    exact h1
  have hint : IntegrableOn (fun u : ℝ => ‖f u‖) (Ioi (N:ℝ)) := by
    refine hdomInt.mono' hmeasf ?_
    filter_upwards [hle] with u hu
    rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (f u))]
  calc ‖∫ u in Ioi (N:ℝ), f u‖ ≤ ∫ u in Ioi (N:ℝ), ‖f u‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ _ := integral_mono_ae hint hdomInt hle

lemma hasDerivAt_Efun_x9v4m (q N : ℕ) (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : -1 < s.re) :
    let β : ℕ → ℝ := fun a => (a : ℝ) / q
    let J : ℕ → ℂ → ℂ := fun a z => ∫ u in Ioi (N:ℝ),
      ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
        ((((u : ℝ) + β a : ℝ)) : ℂ) ^ (-z - 2)
    let E : ℂ → ℂ := fun z => (q:ℂ)^(-z) *
      (Finset.Icc 1 q).sum (fun a => χ a * (-(z * (z + 1) / 2) * J a z))
    HasDerivAt E
      ((q:ℂ)^(-s) *
        ((Finset.Icc 1 q).sum (fun a => χ a *
            (-((2 * s + 1) / 2) * J a s +
              -(s * (s + 1) / 2) *
                (∫ u in Ioi (N:ℝ),
                  ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
                    (-(((Real.log (u + β a) : ℝ) : ℂ))) *
                    ((((u : ℝ) + β a : ℝ)) : ℂ) ^ (-s - 2))))
          - (Real.log q : ℂ) *
            (Finset.Icc 1 q).sum (fun a => χ a * (-(s * (s + 1) / 2) * J a s)))) s := by
  intro β J E
  have hsum : HasDerivAt
      (fun z : ℂ => (Finset.Icc 1 q).sum (fun a => χ a * (-(z * (z + 1) / 2) * J a z)))
      ((Finset.Icc 1 q).sum (fun a => χ a *
        (-((2 * s + 1) / 2) * J a s +
          -(s * (s + 1) / 2) *
            (∫ u in Ioi (N:ℝ),
              ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
                (-(((Real.log (u + β a) : ℝ) : ℂ))) *
                ((((u : ℝ) + β a : ℝ)) : ℂ) ^ (-s - 2))))) s := by
    refine HasDerivAt.fun_sum ?_
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have h' := hasDerivAt_Eterm_x9v4m q N a hq ha1 (s := s) hs
    convert h'.const_mul (χ a) using 1
  have hqpow := hasDerivAt_nat_cpow_neg_x9v4m q hq s
  have htot := hqpow.mul hsum
  convert htot using 1
  ring

lemma sqrt_three_bounds_x9v4m :
    (173205080 / 100000000 : ℝ) ≤ Real.sqrt 3 ∧
      Real.sqrt 3 ≤ (173205081 / 100000000 : ℝ) := by
  constructor
  · nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma root12_error_x9v4m :
    ‖Complex.exp (2 * Real.pi * Complex.I / 12) -
      ((((173205080 : ℚ) / 200000000 : ℚ) : ℂ) +
        (((1 : ℚ) / 2 : ℚ) : ℂ) * Complex.I)‖ ≤ 1 / 10000000 := by
  have he : (2 * (Real.pi : ℂ) * Complex.I / 12) =
      ((Real.pi / 6 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hroot : Complex.exp (2 * Real.pi * Complex.I / 12) =
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * Complex.I := by
    rw [he, Complex.exp_ofReal_mul_I, Real.cos_pi_div_six, Real.sin_pi_div_six]
    push_cast; ring
  rw [hroot]
  have hsub : (((Real.sqrt 3 / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * Complex.I) -
      ((((173205080 : ℚ) / 200000000 : ℚ) : ℂ) +
        (((1 : ℚ) / 2 : ℚ) : ℂ) * Complex.I) =
      ((((Real.sqrt 3 / 2 - (173205080 / 200000000 : ℝ)) : ℝ)) : ℂ) := by
    apply Complex.ext <;> simp
  rw [hsub, Complex.norm_real, Real.norm_eq_abs]
  have hS := sqrt_three_bounds_x9v4m
  rw [abs_le]
  constructor <;> nlinarith

lemma norm_pow_sub_pow_le_bound_x9v4m (z w : ℂ) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hz : ‖z‖ ≤ 1 + δ) (hw : ‖w‖ ≤ 1 + δ) :
    ‖z ^ n - w ^ n‖ ≤ n * (1 + δ) ^ n * ‖z - w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hid : z ^ (n + 1) - w ^ (n + 1) = (z ^ n - w ^ n) * z + w ^ n * (z - w) := by ring
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    have hwn : ‖w ^ n‖ ≤ (1 + δ) ^ n := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg w) hw n
    have hzn : ‖z ^ n - w ^ n‖ ≤ n * (1 + δ) ^ n * ‖z - w‖ := ih
    have h1δ : 0 ≤ 1 + δ := by linarith
    have hpow_nonneg : 0 ≤ (1 + δ) ^ n := pow_nonneg h1δ n
    have hmul1 : ‖(z ^ n - w ^ n) * z‖ ≤ (n * (1 + δ) ^ n * ‖z - w‖) * (1 + δ) := by
      rw [norm_mul]
      exact mul_le_mul hzn hz (norm_nonneg z) (by positivity)
    have hmul2 : ‖w ^ n * (z - w)‖ ≤ (1 + δ) ^ n * ‖z - w‖ := by
      rw [norm_mul]
      exact mul_le_mul hwn le_rfl (norm_nonneg (z - w)) (by positivity)
    calc ‖(z ^ n - w ^ n) * z‖ + ‖w ^ n * (z - w)‖
        ≤ (n * (1 + δ) ^ n * ‖z - w‖) * (1 + δ) +
            ((1 + δ) ^ n) * ‖z - w‖ := add_le_add hmul1 hmul2
      _ ≤ (n + 1 : ℕ) * (1 + δ) ^ (n + 1) * ‖z - w‖ := by
          rw [pow_succ]
          push_cast
          have hA : 0 ≤ (1 + δ) ^ n * ‖z - w‖ := by positivity
          nlinarith [mul_nonneg hδ hA]

lemma pow_mod_order_x9v4m {z : ℂ} {n : ℕ} (hz : z ^ n = 1) (m : ℕ) :
    z ^ m = z ^ (m % n) := by
  have hdm : m = m % n + n * (m / n) := (Nat.mod_add_div m n).symm
  conv_lhs => rw [hdm]
  rw [pow_add, pow_mul, hz, one_pow, mul_one]

lemma thirteen_units_powers_x9v4m (a : ZMod 13) (ha : a ≠ 0) :
    ∃ j : Fin 12, a = (2 : ZMod 13) ^ (j : ℕ) := by
  have h : ∀ a : ZMod 13, a ≠ 0 → ∃ j : Fin 12, a = (2 : ZMod 13) ^ (j : ℕ) := by decide
  exact h a ha

lemma thirteen_primitive_ne_one_x9v4m (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have hc : χ.conductor = 1 := by rw [h, DirichletCharacter.conductor_one]
  have hp : χ.conductor = 13 := hχ
  omega

lemma thirteen_primitive_gen_ne_one_x9v4m (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) : χ 2 ≠ 1 := by
  have : Nontrivial (ZMod 13) := ⟨⟨0, 1, by decide⟩⟩
  intro h
  apply thirteen_primitive_ne_one_x9v4m χ hχ
  ext a
  obtain ⟨j, hj⟩ := thirteen_units_powers_x9v4m (a : ZMod 13) (Units.ne_zero a)
  rw [hj, map_pow, map_pow, h, MulChar.one_apply (show IsUnit (2 : ZMod 13) from
      ⟨⟨2, 7, by decide, by decide⟩, rfl⟩)]

lemma thirteen_primitive_gen_exp_x9v4m (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 11 ∧
      χ (2 : ZMod 13) = (Complex.exp (2 * Real.pi * Complex.I / 12)) ^ k := by
  have hroot : (χ (2 : ZMod 13)) ^ 12 = 1 := by
    rw [← map_pow, show (2 : ZMod 13) ^ 12 = 1 by decide, map_one]
  obtain ⟨j, hj, he⟩ := (Complex.isPrimitiveRoot_exp 12 (by decide)).eq_pow_of_pow_eq_one hroot
  have hj0 : j ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at he
    exact thirteen_primitive_gen_ne_one_x9v4m χ hχ he.symm
  exact ⟨j, Nat.pos_of_ne_zero hj0, by omega, he.symm⟩

lemma thirteen_chi_value_x9v4m (χ : DirichletCharacter ℂ 13)
    (z : ℂ) (k : ℕ) (hk : χ (2 : ZMod 13) = z ^ k) (hzord : z ^ 12 = 1)
    (a : ℕ) (ha1 : 1 ≤ a) (ha12 : a ≤ 12) :
    let e : ℕ → ℕ := fun a => match a with
      | 1 => 0 | 2 => 1 | 3 => 4 | 4 => 2 | 5 => 9 | 6 => 5
      | 7 => 11 | 8 => 3 | 9 => 8 | 10 => 10 | 11 => 7 | _ => 6
    χ ((a : ℕ) : ZMod 13) = z ^ ((k * e a) % 12) := by
  intro e
  have hp : (2 : ZMod 13) ^ (e a) = ((a : ℕ) : ZMod 13) := by
    dsimp only [e]
    interval_cases a <;> decide
  rw [← hp, map_pow, hk, ← pow_mul, pow_mod_order_x9v4m hzord]

lemma Rc_spec_x9v4m (q N a r : ℕ) (hq : 0 < q) (t : ℚ)
    (hx : (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1 ≠ 0) (hr : r ≤ 3) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (c : ℚ) (z : ℚ × ℚ) => (c*z.1, c*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let s : ℚ × ℚ := (1 / 2, t)
    let M := q*N + a
    let inv := ginv (gsub s (1, 0))
    let A : ℚ := (M : ℚ)/(q : ℚ)
    let Bc : ℚ := (q : ℚ)/(12 * (M : ℚ))
    let Rc : ℕ → ℚ × ℚ := fun r =>
      if r = 0 then gadd (gadd (gscale A inv) ((1/2, 0) : ℚ×ℚ)) (gscale Bc s)
      else if r = 1 then gadd (gscale (-A) (gmul inv inv)) ((Bc, 0) : ℚ×ℚ)
      else if r = 2 then gscale (2*A) (gpow inv 3)
      else gscale (-6*A) (gpow inv 4)
    let s0 : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    let A_C : ℂ := ((M : ℕ) : ℂ) / (q : ℂ)
    let B_C : ℂ := (q : ℂ) / (12 * ((M : ℕ) : ℂ))
    TC (Rc r) =
      if r = 0 then A_C * (s0 - 1)⁻¹ + 1 / 2 + B_C * s0
      else if r = 1 then -(A_C) * ((s0 - 1)^2)⁻¹ + B_C
      else if r = 2 then 2 * A_C * ((s0 - 1)^3)⁻¹
      else -6 * A_C * ((s0 - 1)^4)⁻¹ := by
  intro TC gadd gsub gmul gscale gpow ginv s M inv A Bc Rc s0 A_C B_C
  have Hadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by
    intro z w; dsimp only [TC, gadd]; exact pair_add_toC_z4q7 z w
  have Hsub : ∀ z w : ℚ × ℚ, TC (gsub z w) = TC z - TC w := by
    intro z w; dsimp only [TC, gsub]; exact pair_sub_toC_z4q7 z w
  have Hmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by
    intro z w; dsimp only [TC, gmul]; exact pair_mul_toC_z4q7 z w
  have Hscale : ∀ (c : ℚ) (z : ℚ × ℚ), TC (gscale c z) = (c : ℂ) * TC z := by
    intro c z; dsimp only [TC, gscale]; exact pair_scale_toC_z4q7 c z
  have Hpow : ∀ (z : ℚ × ℚ) (n : ℕ), TC (gpow z n) = (TC z)^n := by
    intro z n; induction n with
    | zero => dsimp only [gpow, TC]; norm_num
    | succ n ih =>
      have hstep : gpow z (n+1) = gmul z (gpow z n) := rfl
      rw [hstep, Hmul, ih, pow_succ]; ring
  have Hinv : ∀ z : ℚ × ℚ, TC z ≠ 0 → TC (ginv z) = (TC z)⁻¹ := by
    intro z hz; dsimp only [TC, ginv]; exact pair_inv_toC_z4q7 z hz
  have hsTC : TC s = s0 := by dsimp only [TC, s, s0]; norm_num
  have hsubTC : TC (gsub s (1, 0)) = s0 - 1 := by
    rw [Hsub, hsTC]; dsimp only [TC]; norm_num
  have hsubne : TC (gsub s (1,0)) ≠ 0 := by rw [hsubTC]; exact hx
  have hinvTC : TC inv = (s0 - 1)⁻¹ := by
    dsimp only [inv]; rw [Hinv _ hsubne, hsubTC]
  have hATC : TC ((A, (0:ℚ)) : ℚ×ℚ) = A_C := by dsimp only [TC, A, A_C]; push_cast; ring
  have hBcTC : TC ((Bc, (0:ℚ)) : ℚ×ℚ) = B_C := by dsimp only [TC, Bc, B_C]; push_cast; ring
  have hhalf : TC (((1/2:ℚ), (0:ℚ)) : ℚ×ℚ) = (1/2 : ℂ) := by dsimp only [TC]; norm_num
  have hscaleA : ∀ z, TC (gscale A z) = A_C * TC z := by
    intro z; rw [Hscale]; have : (A:ℂ)=A_C := by dsimp only [A,A_C]; push_cast; ring
    rw [this]
  have hscaleBc : ∀ z, TC (gscale Bc z) = B_C * TC z := by
    intro z; rw [Hscale]; have : (Bc:ℂ)=B_C := by dsimp only [Bc,B_C]; push_cast; ring
    rw [this]
  have hscaleneg : ∀ (c:ℚ) z, TC (gscale (-c) z) = -((c:ℂ) * TC z) := by
    intro c z; rw [Hscale]; push_cast; ring
  have hpowinv : ∀ r : ℕ, TC (gpow inv r) = ((s0 - 1)^r)⁻¹ := by
    intro r; rw [Hpow, hinvTC, inv_pow]
  interval_cases r
  · simp only [if_true, Rc]
    rw [Hadd, Hadd, hscaleA, hinvTC, hhalf, Hscale, hsTC]
    have hBcast : (Bc : ℂ) * s0 = B_C * s0 := by
      have hbc : (Bc : ℂ) = B_C := by dsimp only [Bc, B_C]; push_cast; ring
      rw [hbc]
    rw [hBcast]
  · simp only [Nat.one_ne_zero, if_false, if_true, Rc]
    rw [Hadd, hscaleneg, Hmul, hinvTC]
    have hAcast : (A : ℂ) = A_C := by dsimp only [A, A_C]; push_cast; ring
    rw [hAcast, hBcTC]
    have hx' : s0 - 1 ≠ 0 := by simpa [s0] using hx
    field_simp [hx']
  · simp only [show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 0 by decide,
      if_false, if_true, Rc]
    rw [Hscale, hpowinv]
    have h2A : ((2 * A : ℚ) : ℂ) = 2 * A_C := by dsimp only [A, A_C]; push_cast; ring
    rw [h2A]
  · simp only [show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 0 by decide, if_false, Rc]
    rw [Hscale, hpowinv]
    have h6A : ((-6 * A : ℚ) : ℂ) = -6 * A_C := by
      dsimp only [A, A_C]; push_cast; ring
    rw [h6A]

lemma Tpair_spec_x9v4m (q N a j : ℕ) (hq : 0 < q) (t : ℚ) (B : ℕ → ℚ × ℚ)
    (LC : ℕ → ℚ) (hj : j ≤ 3) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (c : ℚ) (z : ℚ × ℚ) => (c*z.1, c*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let s : ℚ × ℚ := (1 / 2, t)
    let M := q*N + a
    let inv := ginv (gsub s (1, 0))
    let A : ℚ := (M : ℚ)/(q : ℚ)
    let Bc : ℚ := (q : ℚ)/(12 * (M : ℚ))
    let Rc : ℕ → ℚ × ℚ := fun r =>
      match r with
      | 0 => gadd (gadd (gscale A inv) ((1/2, 0) : ℚ×ℚ)) (gscale Bc s)
      | 1 => gadd (gscale (-A) (gmul inv inv)) ((Bc, 0) : ℚ×ℚ)
      | 2 => gscale (2*A) (gpow inv 3)
      | _ => gscale (-6*A) (gpow inv 4)
    let Tpair : ℚ × ℚ :=
      gadd ((Finset.range N).sum (fun n => gscale ((-(LC (q*n+a)))^j) (B (q*n+a))))
        (gmul (B M) ((Finset.range (j+1)).sum
          (fun r => gscale ((Nat.choose j r : ℚ) * ((-(LC M))^(j-r))) (Rc r))))
    TC Tpair =
      (Finset.range N).sum (fun n =>
          (((-(LC (q*n+a)) : ℚ) : ℂ)^j) * TC (B (q*n+a))) +
        TC (B M) * (Finset.range (j+1)).sum (fun r =>
          (((Nat.choose j r : ℚ) : ℂ) * (((-(LC M) : ℚ) : ℂ)^(j-r))) * TC (Rc r)) := by
  intro TC gadd gsub gmul gscale gpow ginv s M inv A Bc Rc Tpair
  have Hadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by
    intro z w; dsimp only [TC, gadd]; exact pair_add_toC_z4q7 z w
  have Hmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by
    intro z w; dsimp only [TC, gmul]; exact pair_mul_toC_z4q7 z w
  have Hscale : ∀ (c : ℚ) (z : ℚ × ℚ), TC (gscale c z) = (c : ℂ) * TC z := by
    intro c z; dsimp only [TC, gscale]; exact pair_scale_toC_z4q7 c z
  have Hsum : ∀ (sf : Finset ℕ) (f : ℕ → ℚ × ℚ), TC (sf.sum f) =
      sf.sum (fun n => TC (f n)) := by
    intro sf f; dsimp only [TC]; exact pair_sum_toC_z4q7 sf f
  dsimp only [Tpair]
  rw [Hadd, Hmul, Hsum, Hsum]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro n hn; rw [Hscale]
    congr 1
    push_cast; ring
  · congr 1
    refine Finset.sum_congr rfl ?_
    intro r hr; rw [Hscale]
    congr 1
    push_cast; ring

lemma log_le_six_nat_x9v4m {m : ℕ} (hm1 : 1 ≤ m) (hm64 : m ≤ 64) :
    |Real.log m| ≤ 6 := by
  have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hnonneg : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1)
  rw [abs_of_nonneg hnonneg]
  have hm64R : (m:ℝ) ≤ 64 := by exact_mod_cast hm64
  have hlog64 : Real.log 64 = 6 * Real.log 2 := by
    have h64 : (64:ℝ) = (2:ℝ)^6 := by norm_num
    rw [h64, Real.log_pow]
    norm_num
  have hlog2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hlogle : Real.log (m:ℝ) ≤ Real.log 64 := Real.log_le_log hmpos hm64R
  rw [hlog64] at hlogle
  linarith

lemma Pj_err_x9v4m (m : ℕ) (hm1 : 1 ≤ m) (t : ℚ) (Bm : ℚ × ℚ) (lm : ℚ)
    (hB : ‖((m:ℂ))^(-(((1/2:ℝ):ℂ) + (t:ℂ) * Complex.I)) -
      ((Bm.1 : ℂ) + (Bm.2 : ℂ) * Complex.I)‖ ≤ 1 / 50000)
    (hlog : |Real.log m - (lm:ℝ)| ≤ 1 / 100000)
    (hlogabs : |Real.log m| ≤ 7) (hlmabs : |(lm:ℝ)| ≤ 7) :
    (‖((m:ℂ))^(-(((1/2:ℝ):ℂ) + (t:ℂ) * Complex.I)) -
      ((Bm.1 : ℂ) + (Bm.2 : ℂ) * Complex.I)‖ ≤ 1 / 50000) ∧
    (‖ (-(Real.log m : ℂ)) * ((m:ℂ))^(-(((1/2:ℝ):ℂ) + (t:ℂ) * Complex.I)) -
      (((-(lm:ℚ) : ℚ) : ℂ) * ((Bm.1 : ℂ) + (Bm.2 : ℂ) * Complex.I))‖ ≤ 3 / 20000) ∧
    (‖ (-(Real.log m : ℂ))^2 * ((m:ℂ))^(-(((1/2:ℝ):ℂ) + (t:ℂ) * Complex.I)) -
      ((((-(lm:ℚ))^2 : ℚ) : ℂ) * ((Bm.1 : ℂ) + (Bm.2 : ℂ) * Complex.I))‖ ≤ 7 / 6250) ∧
    (‖ (-(Real.log m : ℂ))^3 * ((m:ℂ))^(-(((1/2:ℝ):ℂ) + (t:ℂ) * Complex.I)) -
      ((((-(lm:ℚ))^3 : ℚ) : ℂ) * ((Bm.1 : ℂ) + (Bm.2 : ℂ) * Complex.I))‖ ≤ 833 / 100000) := by
  have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hxnorm : ‖((m:ℂ))^(-(((1/2:ℝ):ℂ) + (t:ℂ) * Complex.I))‖ ≤ 1 := by
    have hbase : ((m:ℂ)) = ((m:ℝ):ℂ) := by push_cast; ring
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hmpos]
    have hre : ((-(((1/2:ℝ):ℂ) + (t:ℂ) * Complex.I))).re = -(1/2:ℝ) := by simp
    rw [hre]
    rw [Real.rpow_neg hmpos.le]
    rw [show (m : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (m : ℝ) from (Real.sqrt_eq_rpow (m : ℝ)).symm]
    have hsqrt : (1:ℝ) ≤ Real.sqrt (m:ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      norm_num
      exact_mod_cast hm1
    have hle := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hsqrt
    simpa [one_div] using hle
  let x := ((m:ℂ))^(-(((1/2:ℝ):ℂ) + (t:ℂ) * Complex.I))
  let y := ((Bm.1 : ℂ) + (Bm.2 : ℂ) * Complex.I)
  let a := -(Real.log m : ℂ)
  let b := (((-(lm:ℚ)) : ℚ) : ℂ)
  have hx : ‖x‖ ≤ 1 := hxnorm
  have hxy : ‖x - y‖ ≤ 1/50000 := hB
  have hab : ‖a - b‖ ≤ 1/100000 := by
    have h : a - b = -(((Real.log m - (lm:ℝ)) : ℝ) : ℂ) := by
      dsimp only [a, b]; apply Complex.ext <;> simp; ring
    rw [h, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact hlog
  have habs : ‖a‖ ≤ 7 := by
    dsimp only [a]; rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; exact hlogabs
  have hbabs : ‖b‖ ≤ 7 := by
    have hcast : b = (((-(lm : ℝ)) : ℝ) : ℂ) := by dsimp only [b]; push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    exact hlmabs
  refine ⟨hB, ?_, ?_, ?_⟩
  · have hdecomp : a * x - b * y = (a - b) * x + b * (x - y) := by ring
    have hbx : ‖b * (x - y)‖ ≤ 7 * (1/50000) := by
      rw [norm_mul]; exact mul_le_mul hbabs hxy (norm_nonneg _) (by norm_num)
    have hax : ‖(a - b) * x‖ ≤ (1/100000) * 1 := by
      rw [norm_mul]; exact mul_le_mul hab hx (norm_nonneg _) (by norm_num)
    calc ‖a * x - b * y‖ = ‖(a - b) * x + b * (x - y)‖ := by rw [hdecomp]
      _ ≤ ‖(a - b) * x‖ + ‖b * (x - y)‖ := norm_add_le _ _
      _ ≤ (1/100000) * 1 + 7 * (1/50000) := add_le_add hax hbx
      _ = 3 / 20000 := by norm_num
  · have hb2 : ((((-(lm : ℚ)) ^ 2 : ℚ) : ℂ)) = b ^ 2 := by
      dsimp only [b]; push_cast; ring
    rw [hb2]
    change ‖a^2 * x - b^2 * y‖ ≤ 7 / 6250
    have hdecomp : a^2 * x - b^2 * y = (a^2 - b^2) * x + b^2 * (x - y) := by ring
    have hfac : a^2 - b^2 = (a - b) * (a + b) := by ring
    have hsum : ‖a + b‖ ≤ 14 := by
      calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
        _ ≤ 7 + 7 := add_le_add habs hbabs
        _ = 14 := by norm_num
    have hdiff2 : ‖a^2 - b^2‖ ≤ 14 * (1/100000) := by
      rw [hfac, norm_mul]
      simpa [mul_comm] using mul_le_mul hab hsum (norm_nonneg _) (by norm_num)
    have hb2 : ‖b^2‖ ≤ 49 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hbabs 2 |>.trans (by norm_num)
    have hterm1 : ‖(a^2 - b^2) * x‖ ≤ (14 * (1/100000)) * 1 := by
      rw [norm_mul]; exact mul_le_mul hdiff2 hx (norm_nonneg _) (by norm_num)
    have hterm2 : ‖b^2 * (x - y)‖ ≤ 49 * (1/50000) := by
      rw [norm_mul]; exact mul_le_mul hb2 hxy (norm_nonneg _) (by norm_num)
    calc ‖a^2 * x - b^2 * y‖ = ‖(a^2 - b^2) * x + b^2 * (x - y)‖ := by rw [hdecomp]
      _ ≤ ‖(a^2 - b^2) * x‖ + ‖b^2 * (x - y)‖ := norm_add_le _ _
      _ ≤ (14 * (1/100000)) * 1 + 49 * (1/50000) := add_le_add hterm1 hterm2
      _ = 7 / 6250 := by norm_num
  · have hb3 : ((((-(lm : ℚ)) ^ 3 : ℚ) : ℂ)) = b ^ 3 := by
      dsimp only [b]; push_cast; ring
    rw [hb3]
    change ‖a^3 * x - b^3 * y‖ ≤ 833 / 100000
    have hdecomp : a^3 * x - b^3 * y = (a^3 - b^3) * x + b^3 * (x - y) := by ring
    have hfac : a^3 - b^3 = (a - b) * (a^2 + a * b + b^2) := by ring
    have hpoly : ‖a^2 + a * b + b^2‖ ≤ 147 := by
      have h1 : ‖a^2‖ ≤ 49 := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) habs 2 |>.trans (by norm_num)
      have h2 : ‖a * b‖ ≤ 49 := by
        rw [norm_mul]; exact (mul_le_mul habs hbabs (norm_nonneg _) (by norm_num)).trans (by norm_num)
      have h3 : ‖b^2‖ ≤ 49 := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hbabs 2 |>.trans (by norm_num)
      calc ‖a^2 + a * b + b^2‖ ≤ ‖a^2 + a * b‖ + ‖b^2‖ := norm_add_le _ _
        _ ≤ (‖a^2‖ + ‖a * b‖) + ‖b^2‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ (49 + 49) + 49 := by linarith
        _ = 147 := by norm_num
    have hdiff3 : ‖a^3 - b^3‖ ≤ 147 * (1/100000) := by
      rw [hfac, norm_mul]
      simpa [mul_comm] using mul_le_mul hab hpoly (norm_nonneg _) (by norm_num)
    have hb3 : ‖b^3‖ ≤ 343 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hbabs 3 |>.trans (by norm_num)
    have hterm1 : ‖(a^3 - b^3) * x‖ ≤ (147 * (1/100000)) * 1 := by
      rw [norm_mul]; exact mul_le_mul hdiff3 hx (norm_nonneg _) (by norm_num)
    have hterm2 : ‖b^3 * (x - y)‖ ≤ 343 * (1/50000) := by
      rw [norm_mul]; exact mul_le_mul hb3 hxy (norm_nonneg _) (by norm_num)
    calc ‖a^3 * x - b^3 * y‖ = ‖(a^3 - b^3) * x + b^3 * (x - y)‖ := by rw [hdecomp]
      _ ≤ ‖(a^3 - b^3) * x‖ + ‖b^3 * (x - y)‖ := norm_add_le _ _
      _ ≤ (147 * (1/100000)) * 1 + 343 * (1/50000) := add_le_add hterm1 hterm2
      _ = 833 / 100000 := by norm_num

lemma norm_add4_le_x9v4m (a b c d : ℂ) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have h1 : ‖a + b + c + d‖ ≤ ‖a + b + c‖ + ‖d‖ := norm_add_le _ _
  have h2 : ‖a + b + c‖ ≤ ‖a + b‖ + ‖c‖ := norm_add_le _ _
  have h3 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
  linarith [norm_nonneg a, norm_nonneg b, norm_nonneg c, norm_nonneg d]

lemma deriv_ne_zero_on_ball_x9v4m {f : ℂ → ℂ} {c : ℂ} {r L D : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ Metric.closedBall c r, DifferentiableAt ℂ (deriv f) z)
    (hD : ∀ z ∈ Metric.closedBall c r, ‖deriv (deriv f) z‖ ≤ D)
    (hL : L ≤ ‖deriv f c‖) (hLD : r * D < L) :
    ∀ z, ‖z - c‖ < r → deriv f z ≠ 0 := by
  intro z hz hzero
  have hmem : ∀ x, x ∈ Metric.closedBall c r ↔ ‖x - c‖ ≤ r := by
    intro x; simp [Metric.mem_closedBall, dist_eq_norm]
  have hkey := (convex_closedBall c r).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => hf x hx) (fun x hx => hD x hx)
    ((hmem c).mpr (by simpa using hr.le)) ((hmem z).mpr hz.le)
  rw [hzero, zero_sub, norm_neg] at hkey
  have hDnn : 0 ≤ D := (norm_nonneg (deriv (deriv f) c)).trans (hD c ((hmem c).mpr (by simpa using hr.le)))
  have hle : ‖deriv f c‖ ≤ r * D := by
    calc ‖deriv f c‖ ≤ D * ‖z - c‖ := hkey
      _ ≤ D * r := mul_le_mul_of_nonneg_left hz.le hDnn
      _ = r * D := by ring
  linarith

lemma zero_free_on_ball_x9v4m {f : ℂ → ℂ} {c : ℂ} {r L D : ℝ} (hr : 0 < r)
    (hf : ∀ z, ‖z - c‖ ≤ r → DifferentiableAt ℂ f z)
    (hD : ∀ z, ‖z - c‖ ≤ r → ‖deriv f z‖ ≤ D)
    (hL : r * D < ‖f c‖) :
    ∀ z, ‖z - c‖ < r → f z ≠ 0 := by
  intro z hz hzero
  have hmem : ∀ x, x ∈ Metric.closedBall c r ↔ ‖x - c‖ ≤ r := by
    intro x; simp [Metric.mem_closedBall, dist_eq_norm]
  have hkey := (convex_closedBall c r).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => hf x ((hmem x).mp hx)) (fun x hx => hD x ((hmem x).mp hx))
    ((hmem c).mpr (by simpa using hr.le)) ((hmem z).mpr hz.le)
  have hDnn : 0 ≤ D := (norm_nonneg (deriv f c)).trans (hD c (by simpa using hr.le))
  have hle : ‖f c‖ ≤ r * D := by
    have h1 : ‖f c‖ = ‖f z - f c‖ := by rw [hzero, zero_sub, norm_neg]
    calc ‖f c‖ = ‖f z - f c‖ := h1
      _ ≤ D * ‖z - c‖ := hkey
      _ ≤ D * r := mul_le_mul_of_nonneg_left hz.le hDnn
      _ = r * D := by ring
  linarith

lemma norm_ge_of_rat_sq_x9v4m (z : ℚ × ℚ) {L : ℚ} (hL : 0 ≤ L)
    (h : L^2 ≤ z.1^2 + z.2^2) :
    (L : ℝ) ≤ ‖((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)‖ := by
  have hsq := TC_norm_sq_z4q7 z
  have hLr : (0:ℝ) ≤ (L:ℝ) := by exact_mod_cast hL
  have h2 : ((L:ℝ))^2 ≤ ‖((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)‖^2 := by
    rw [hsq]
    exact_mod_cast h
  nlinarith [norm_nonneg ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)]

lemma norm_le_of_rat_sq_x9v4m (z : ℚ × ℚ) {U : ℚ} (hU : 0 ≤ U)
    (h : z.1^2 + z.2^2 ≤ U^2) :
    ‖((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)‖ ≤ (U : ℝ) := by
  have hsq := TC_norm_sq_z4q7 z
  have hUr : (0:ℝ) ≤ (U:ℝ) := by exact_mod_cast hU
  have h2 : ‖((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)‖^2 ≤ ((U:ℝ))^2 := by
    rw [hsq]
    exact_mod_cast h
  nlinarith [norm_nonneg ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)]

theorem table_data_13_x9v4m :
  ∃ (B : ℕ → ℚ × ℚ) (LC : ℕ → ℚ),
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (c : ℚ) (z : ℚ × ℚ) => (c*z.1, c*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let t : ℚ := 88396 / 100000
    let s : ℚ × ℚ := (1 / 2, t)
    let rootBox : ℚ × ℚ := (4330127 / 5000000, 1 / 2)
    let powBox : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let e : ℕ → ℕ := fun a => match a with
      | 1 => 0
      | 2 => 1
      | 3 => 4
      | 4 => 2
      | 5 => 9
      | 6 => 5
      | 7 => 11
      | 8 => 3
      | 9 => 8
      | 10 => 10
      | 11 => 7
      | _ => 6
    let chiBox : ℕ → ℕ → ℚ × ℚ := fun k a => powBox rootBox ((k * e a) % 12)
    let M : ℕ → ℕ := fun a => 13*3 + a
    let inv : ℚ × ℚ := ginv (gsub s (1, 0))
    let Rc : ℕ → ℕ → ℚ × ℚ := fun a r =>
      let A : ℚ := (M a : ℚ)/(13 : ℚ)
      let Bc : ℚ := (13 : ℚ)/(12 * (M a : ℚ))
      match r with
      | 0 => gadd (gadd (gscale A inv) ((1/2, 0) : ℚ×ℚ)) (gscale Bc s)
      | 1 => gadd (gscale (-A) (gmul inv inv)) ((Bc, 0) : ℚ×ℚ)
      | 2 => gscale (2*A) (gpow inv 3)
      | _ => gscale (-6*A) (gpow inv 4)
    let Tpair : ℕ → ℕ → ℚ × ℚ := fun j a =>
      gadd ((Finset.range 3).sum (fun n => gscale ((-(LC (13*n+a)))^j) (B (13*n+a))))
        (gmul (B (M a)) ((Finset.range (j+1)).sum
          (fun r => gscale ((Nat.choose j r : ℚ) * ((-(LC (M a)))^(j-r))) (Rc a r))))
    let Pbox : ℕ → ℕ → ℚ × ℚ := fun k j =>
      (Finset.Icc 1 12).sum (fun a => gmul (chiBox k a) (Tpair j a))
    (∀ m : ℕ, 1 ≤ m → m ≤ 64 →
      ‖((m:ℂ))^(-(((1/2:ℝ):ℂ) + (t:ℂ) * Complex.I)) - TC (B m)‖ ≤ 1 / 50000) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 64 → |Real.log m - (LC m:ℝ)| ≤ 1 / 100000) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 64 → |Real.log m| ≤ 6) ∧
    (∀ k, 1 ≤ k → k ≤ 11 → k ≠ 5 → (9/20 : ℝ) ≤ ‖TC (Pbox k 0)‖) ∧
    (∀ k, 1 ≤ k → k ≤ 11 → ‖TC (Pbox k 1)‖ ≤ 2) ∧
    (5/6 : ℝ) ≤ ‖TC (Pbox 5 1)‖ ∧
    ‖TC (Pbox 5 2)‖ ≤ 1 ∧
    ‖TC (Pbox 5 3)‖ ≤ 2 := by
  let B : ℕ → ℚ × ℚ := fun n => match n with
      | 1 => ((1 : ℚ), (0 : ℚ))
      | 2 => ((144619197 : ℚ) / 250000000, (-8133001 : ℚ) / 20000000)
      | 3 => ((10182427 : ℚ) / 31250000, (-476616119 : ℚ) / 1000000000)
      | 4 => ((84635603 : ℚ) / 500000000, (-235237689 : ℚ) / 500000000)
      | 5 => ((16499557 : ℚ) / 250000000, (-110579183 : ℚ) / 250000000)
      | 6 => ((-2663213 : ℚ) / 500000000, (-12756669 : ℚ) / 31250000)
      | 7 => ((-878509 : ℚ) / 15625000, (-373759073 : ℚ) / 1000000000)
      | 8 => ((-93399397 : ℚ) / 1000000000, (-42624169 : ℚ) / 125000000)
      | 9 => ((-60496381 : ℚ) / 500000000, (-155299539 : ℚ) / 500000000)
      | 10 => ((-141689727 : ℚ) / 1000000000, (-8834633 : ℚ) / 31250000)
      | 11 => ((-39324913 : ℚ) / 250000000, (-64306809 : ℚ) / 250000000)
      | 12 => ((-10567579 : ℚ) / 62500000, (-116988037 : ℚ) / 500000000)
      | 13 => ((-11120857 : ℚ) / 62500000, (-212750133 : ℚ) / 1000000000)
      | 14 => ((-184513807 : ℚ) / 1000000000, (-38669459 : ℚ) / 200000000)
      | 15 => ((-189310637 : ℚ) / 1000000000, (-87789667 : ℚ) / 500000000)
      | 16 => ((-192694407 : ℚ) / 1000000000, (-79637967 : ℚ) / 500000000)
      | 17 => ((-38989881 : ℚ) / 200000000, (-18035649 : ℚ) / 125000000)
      | 18 => ((-1962967 : ℚ) / 10000000, (-8154543 : ℚ) / 62500000)
      | 19 => ((-98455049 : ℚ) / 500000000, (-117719821 : ℚ) / 1000000000)
      | 20 => ((-98463803 : ℚ) / 500000000, (-52961033 : ℚ) / 500000000)
      | 21 => ((-39291949 : ℚ) / 200000000, (-11873411 : ℚ) / 125000000)
      | 22 => ((-19559573 : ℚ) / 100000000, (-42417053 : ℚ) / 500000000)
      | 23 => ((-1518813 : ℚ) / 7812500, (-18847641 : ℚ) / 250000000)
      | 24 => ((-192956033 : ℚ) / 1000000000, (-16648213 : ℚ) / 250000000)
      | 25 => ((-95644199 : ℚ) / 500000000, (-29192131 : ℚ) / 500000000)
      | 26 => ((-37889087 : ℚ) / 200000000, (-50714283 : ℚ) / 1000000000)
      | 27 => ((-18746059 : ℚ) / 100000000, (-43537797 : ℚ) / 1000000000)
      | 28 => ((-185361707 : ℚ) / 1000000000, (-4601799 : ℚ) / 125000000)
      | 29 => ((-183172073 : ℚ) / 1000000000, (-30507809 : ℚ) / 1000000000)
      | 30 => ((-11306951 : ℚ) / 62500000, (-24585407 : ℚ) / 1000000000)
      | 31 => ((-178595543 : ℚ) / 1000000000, (-9508877 : ℚ) / 500000000)
      | 32 => ((-44059717 : ℚ) / 250000000, (-13778249 : ℚ) / 1000000000)
      | 33 => ((-86926427 : ℚ) / 500000000, (-4421389 : ℚ) / 500000000)
      | 34 => ((-42861837 : ℚ) / 250000000, (-837891 : ℚ) / 200000000)
      | 35 => ((-6761227 : ℚ) / 40000000, (201631 : ℚ) / 1000000000)
      | 36 => ((-41652467 : ℚ) / 250000000, (2174317 : ℚ) / 500000000)
      | 37 => ((-20523861 : ℚ) / 125000000, (8268141 : ℚ) / 1000000000)
      | 38 => ((-40444687 : ℚ) / 250000000, (5987657 : ℚ) / 500000000)
      | 39 => ((-19922213 : ℚ) / 125000000, (483877 : ℚ) / 31250000)
      | 40 => ((-3924783 : ℚ) / 25000000, (3761433 : ℚ) / 200000000)
      | 41 => ((-1207989 : ℚ) / 7812500, (1097817 : ℚ) / 50000000)
      | 42 => ((-152274039 : ℚ) / 1000000000, (6235607 : ℚ) / 250000000)
      | 43 => ((-74973873 : ℚ) / 500000000, (13887697 : ℚ) / 500000000)
      | 44 => ((-29529087 : ℚ) / 200000000, (3808057 : ℚ) / 125000000)
      | 45 => ((-145368527 : ℚ) / 1000000000, (6603629 : ℚ) / 200000000)
      | 46 => ((-5724727 : ℚ) / 40000000, (8861091 : ℚ) / 250000000)
      | 47 => ((-70447651 : ℚ) / 500000000, (37750437 : ℚ) / 1000000000)
      | 48 => ((-69350311 : ℚ) / 500000000, (9985793 : ℚ) / 250000000)
      | 49 => ((-136534691 : ℚ) / 1000000000, (42028899 : ℚ) / 1000000000)
      | 50 => ((-33599477 : ℚ) / 250000000, (22006753 : ℚ) / 500000000)
      | 51 => ((-132290553 : ℚ) / 1000000000, (45902489 : ℚ) / 1000000000)
      | 52 => ((-130212803 : ℚ) / 1000000000, (47700973 : ℚ) / 1000000000)
      | 53 => ((-128164717 : ℚ) / 1000000000, (24706869 : ℚ) / 500000000)
      | 54 => ((-126146289 : ℚ) / 1000000000, (51045269 : ℚ) / 1000000000)
      | 55 => ((-31039363 : ℚ) / 250000000, (26299873 : ℚ) / 500000000)
      | 56 => ((-122198063 : ℚ) / 1000000000, (27040547 : ℚ) / 500000000)
      | 57 => ((-120267933 : ℚ) / 1000000000, (5549299 : ℚ) / 100000000)
      | 58 => ((-23673367 : ℚ) / 200000000, (56838891 : ℚ) / 1000000000)
      | 59 => ((-23298901 : ℚ) / 200000000, (1453051 : ℚ) / 25000000)
      | 60 => ((-28662659 : ℚ) / 250000000, (59345487 : ℚ) / 1000000000)
      | 61 => ((-28208729 : ℚ) / 250000000, (30256049 : ℚ) / 500000000)
      | 62 => ((-55523493 : ℚ) / 500000000, (2464983 : ℚ) / 40000000)
      | 63 => ((-21857299 : ℚ) / 200000000, (12537093 : ℚ) / 200000000)
      | 64 => ((-107553059 : ℚ) / 1000000000, (63697163 : ℚ) / 1000000000)
      | _ => (0, 0)
  let LC : ℕ → ℚ := fun n => match n with
      | 1 => (0 : ℚ) / 1
      | 2 => (34657359 : ℚ) / 50000000
      | 3 => (1098612287 : ℚ) / 1000000000
      | 4 => (34657359 : ℚ) / 25000000
      | 5 => (160943791 : ℚ) / 100000000
      | 6 => (1791759467 : ℚ) / 1000000000
      | 7 => (1945910147 : ℚ) / 1000000000
      | 8 => (103972077 : ℚ) / 50000000
      | 9 => (87888983 : ℚ) / 40000000
      | 10 => (230258509 : ℚ) / 100000000
      | 11 => (239789527 : ℚ) / 100000000
      | 12 => (2484906647 : ℚ) / 1000000000
      | 13 => (512989871 : ℚ) / 200000000
      | 14 => (2639057327 : ℚ) / 1000000000
      | 15 => (1354025099 : ℚ) / 500000000
      | 16 => (34657359 : ℚ) / 12500000
      | 17 => (2833213341 : ℚ) / 1000000000
      | 18 => (578074351 : ℚ) / 200000000
      | 19 => (46006859 : ℚ) / 15625000
      | 20 => (299573227 : ℚ) / 100000000
      | 21 => (1522261217 : ℚ) / 500000000
      | 22 => (61820849 : ℚ) / 20000000
      | 23 => (3135494213 : ℚ) / 1000000000
      | 24 => (3178053827 : ℚ) / 1000000000
      | 25 => (1609437911 : ℚ) / 500000000
      | 26 => (651619307 : ℚ) / 200000000
      | 27 => (3295836863 : ℚ) / 1000000000
      | 28 => (3332204507 : ℚ) / 1000000000
      | 29 => (3367295827 : ℚ) / 1000000000
      | 30 => (1700598689 : ℚ) / 500000000
      | 31 => (3433987201 : ℚ) / 1000000000
      | 32 => (34657359 : ℚ) / 10000000
      | 33 => (1748253779 : ℚ) / 500000000
      | 34 => (3526360521 : ℚ) / 1000000000
      | 35 => (1777674029 : ℚ) / 500000000
      | 36 => (716703787 : ℚ) / 200000000
      | 37 => (3610917909 : ℚ) / 1000000000
      | 38 => (909396539 : ℚ) / 250000000
      | 39 => (1831780821 : ℚ) / 500000000
      | 40 => (73777589 : ℚ) / 20000000
      | 41 => (3713572063 : ℚ) / 1000000000
      | 42 => (1868834807 : ℚ) / 500000000
      | 43 => (235075007 : ℚ) / 62500000
      | 44 => (378418963 : ℚ) / 100000000
      | 45 => (1903331243 : ℚ) / 500000000
      | 46 => (3828641393 : ℚ) / 1000000000
      | 47 => (1925073799 : ℚ) / 500000000
      | 48 => (3871201007 : ℚ) / 1000000000
      | 49 => (1945910147 : ℚ) / 500000000
      | 50 => (1956011501 : ℚ) / 500000000
      | 51 => (3931825629 : ℚ) / 1000000000
      | 52 => (790248743 : ℚ) / 200000000
      | 53 => (397029191 : ℚ) / 100000000
      | 54 => (3988984043 : ℚ) / 1000000000
      | 55 => (4007333181 : ℚ) / 1000000000
      | 56 => (4025351687 : ℚ) / 1000000000
      | 57 => (15793169 : ℚ) / 3906250
      | 58 => (4060443007 : ℚ) / 1000000000
      | 59 => (25484609 : ℚ) / 6250000
      | 60 => (2047172279 : ℚ) / 500000000
      | 61 => (205543693 : ℚ) / 50000000
      | 62 => (4127134381 : ℚ) / 1000000000
      | 63 => (4143134723 : ℚ) / 1000000000
      | 64 => (103972077 : ℚ) / 25000000
      | _ => 0
  refine ⟨B, LC, ?_⟩
  intro TC gadd gsub gmul gscale gpow ginv t s rootBox powBox e chiBox M inv Rc Tpair Pbox
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm1 hm64
    rcases eq_or_lt_of_le hm1 with rfl | hmgt
    · simp [TC, B]
    · have hm2 : 2 ≤ m := by omega
      have h := base_chain_approx32_z4q7 m hm2 hm64 (1/2) (88396/100000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B m)
        (by interval_cases m <;> decide +kernel)
      simpa [TC, t] using h
  · intro m hm1 hm64
    rcases eq_or_lt_of_le hm1 with rfl | hmgt
    · simp [LC]
    · have hm2 : 2 ≤ m := by omega
      have h := log_series_error_z4q7 (n := m) (by omega) (by omega)
      have heq : (let b := Nat.clog 2 m
        let x : ℚ := 1 - (m : ℚ) / 2^b
        let u : ℚ := b * (69314718 / 100000000 : ℚ) -
          ∑ j ∈ Finset.range 30, x ^ (j + 1) / (j + 1)
        let l : ℚ := (⌊(10:ℚ)^9 * u⌋ : ℚ) / 10^9
        l) = LC m := by
        interval_cases m <;> decide +kernel
      dsimp only at h
      dsimp only at heq
      rw [heq] at h
      linarith
  · intro m hm1 hm64
    exact log_le_six_nat_x9v4m hm1 hm64
  · intro k hk1 hk11 hk5
    have h := norm_ge_of_rat_sq_x9v4m (Pbox k 0) (L := (9 / 20 : ℚ)) (by norm_num)
      (by interval_cases k <;> first | (exfalso; exact hk5 rfl) | decide +kernel)
    dsimp only [TC]
    norm_num at h ⊢
    exact h
  · intro k hk1 hk11
    have h := norm_le_of_rat_sq_x9v4m (Pbox k 1) (U := (2 : ℚ)) (by norm_num)
      (by interval_cases k <;> decide +kernel)
    dsimp only [TC]
    norm_num at h ⊢
    exact h
  · have h := norm_ge_of_rat_sq_x9v4m (Pbox 5 1) (L := (5 / 6 : ℚ)) (by norm_num)
      (by decide +kernel)
    dsimp only [TC]
    norm_num at h ⊢
    exact h
  · have h := norm_le_of_rat_sq_x9v4m (Pbox 5 2) (U := (1 : ℚ)) (by norm_num)
      (by decide +kernel)
    dsimp only [TC]
    norm_num at h ⊢
    exact h
  · have h := norm_le_of_rat_sq_x9v4m (Pbox 5 3) (U := (2 : ℚ)) (by norm_num)
      (by decide +kernel)
    dsimp only [TC]
    norm_num at h ⊢
    exact h

lemma q_log_lower_x9v4m {q : ℕ} (hq : q = 13 ∨ q = 17) :
    (248 / 100 : ℝ) ≤ Real.log q := by
  have hq12 : (12 : ℝ) ≤ q := by
    rcases hq with h | h <;> rw [h] <;> norm_num
  have hlog12 : Real.log (12 : ℝ) = Real.log 3 + 2 * Real.log 2 := by
    have h12 : (12 : ℝ) = 3 * (2 ^ 2) := by norm_num
    rw [h12, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hlog12ge : (248 / 100 : ℝ) ≤ Real.log 12 := by
    nlinarith [Real.log_three_gt_d9, Real.log_two_gt_d9]
  have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 12) hq12
  linarith

lemma three_le_rpow_q_x9v4m {q : ℕ} (hq : q = 13 ∨ q = 17) :
    (3 : ℝ) ≤ (q : ℝ) ^ (49 / 100 : ℝ) := by
  have hlogq := q_log_lower_x9v4m hq
  have hqpos : (0 : ℝ) < q := by
    rcases hq with h | h <;> rw [h] <;> norm_num
  have hlog3 : Real.log 3 ≤ (49 / 100) * Real.log q := by
    have hu : Real.log 3 < 11 / 10 := by linarith [Real.log_three_lt_d9]
    nlinarith
  exact (Real.le_rpow_iff_log_le (by norm_num : (0 : ℝ) < 3) hqpos).2 hlog3

lemma two_le_rpow_q_x9v4m {q : ℕ} (hq : q = 13 ∨ q = 17) :
    (2 : ℝ) ≤ (q : ℝ) ^ (3 / 10 : ℝ) := by
  have hlogq := q_log_lower_x9v4m hq
  have hqpos : (0 : ℝ) < q := by
    rcases hq with h | h <;> rw [h] <;> norm_num
  have hlog2 : Real.log 2 ≤ (3 / 10) * Real.log q := by
    have hu : Real.log 2 < 694 / 1000 := by linarith [Real.log_two_lt_d9]
    nlinarith
  exact (Real.le_rpow_iff_log_le (by norm_num : (0 : ℝ) < 2) hqpos).2 hlog2

lemma rpow_neg_le_third_x9v4m {q : ℕ} (hq : q = 13 ∨ q = 17) {σ : ℝ}
    (hσ : 49 / 100 ≤ σ) : (q : ℝ) ^ (-σ) ≤ 1 / 3 := by
  have hqpos : (0 : ℝ) < q := by
    rcases hq with h | h <;> rw [h] <;> norm_num
  have hq1 : (1 : ℝ) ≤ q := by
    have hq1n : (1 : ℕ) ≤ q := by rcases hq with h | h <;> omega
    exact_mod_cast hq1n
  have hbase : (3 : ℝ) ≤ (q : ℝ) ^ σ :=
    (three_le_rpow_q_x9v4m hq).trans (Real.rpow_le_rpow_of_exponent_le hq1 hσ)
  have hposσ : 0 < (q : ℝ) ^ σ := Real.rpow_pos_of_pos hqpos σ
  have hinv := (inv_le_inv₀ hposσ (by norm_num : (0 : ℝ) < 3)).2 hbase
  rw [Real.rpow_neg hqpos.le σ, one_div]
  simpa using hinv

lemma rpow_neg_le_half_x9v4m {q : ℕ} (hq : q = 13 ∨ q = 17) {σ : ℝ}
    (hσ : 3 / 10 ≤ σ) : (q : ℝ) ^ (-σ) ≤ 1 / 2 := by
  have hqpos : (0 : ℝ) < q := by
    rcases hq with h | h <;> rw [h] <;> norm_num
  have hq1 : (1 : ℝ) ≤ q := by
    have hq1n : (1 : ℕ) ≤ q := by rcases hq with h | h <;> omega
    exact_mod_cast hq1n
  have hbase : (2 : ℝ) ≤ (q : ℝ) ^ σ :=
    (two_le_rpow_q_x9v4m hq).trans (Real.rpow_le_rpow_of_exponent_le hq1 hσ)
  have hposσ : 0 < (q : ℝ) ^ σ := Real.rpow_pos_of_pos hqpos σ
  have hinv := (inv_le_inv₀ hposσ (by norm_num : (0 : ℝ) < 2)).2 hbase
  rw [Real.rpow_neg hqpos.le σ, one_div]
  simpa using hinv

lemma TC_powBox_x9v4m (z : ℚ × ℚ) (n : ℕ) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let powBox : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    TC (powBox z n) = (TC z)^n := by
  intro TC gmul powBox
  induction n with
  | zero => dsimp only [powBox, TC]; norm_num
  | succ n ih =>
      have hstep : powBox z (n + 1) = gmul z (powBox z n) := rfl
      have hmul : TC (gmul z (powBox z n)) = TC z * TC (powBox z n) := by
        simpa only [TC, gmul] using pair_mul_toC_z4q7 z (powBox z n)
      rw [hstep, hmul, ih, pow_succ]
      ring

lemma chi_pow_box_error_x9v4m {z w : ℂ} {n : ℕ} (hn : n ≤ 16)
    (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ 1 + 1 / 100000)
    (hδ : ‖z - w‖ ≤ 1 / 10000000) :
    ‖z ^ n - w ^ n‖ ≤ 1 / 500000 := by
  have h := norm_pow_sub_pow_le_bound_x9v4m z w n (by norm_num : (0 : ℝ) ≤ 1 / 100000)
    (by rw [hz]; norm_num) hw
  have hprod : (n : ℝ) * (1 + 1 / 100000) ^ n * ‖z - w‖ ≤
      (16 : ℝ) * (1 + 1 / 100000) ^ 16 * (1 / 10000000) := by
    have hnR : (n : ℝ) ≤ 16 := by exact_mod_cast hn
    have hpow_le : (1 + 1 / 100000 : ℝ) ^ n ≤ (1 + 1 / 100000) ^ 16 := by
      exact pow_le_pow_right₀ (by norm_num) hn
    have hb1 : (0 : ℝ) ≤ (1 + 1 / 100000 : ℝ) ^ 16 := by positivity
    have h1 : (n : ℝ) * (1 + 1 / 100000) ^ n ≤
        (16 : ℝ) * (1 + 1 / 100000) ^ 16 := by
      exact mul_le_mul hnR hpow_le (by positivity) (by positivity)
    exact mul_le_mul h1 hδ (norm_nonneg _) (by positivity)
  refine h.trans ?_
  refine hprod.trans ?_
  norm_num

lemma complex_R_bounds_x9v4m (A B s : ℂ) (hA : ‖A‖ ≤ 4) (hB : ‖B‖ ≤ 1 / 20)
    (hs : ‖s‖ ≤ 3 / 2) (hinv : ‖(s - 1)⁻¹‖ ≤ 2) :
    ‖A * (s - 1)⁻¹ + 1 / 2 + B * s‖ ≤ 10 ∧
      ‖-A * ((s - 1) ^ 2)⁻¹ + B‖ ≤ 17 ∧
      ‖2 * A * ((s - 1) ^ 3)⁻¹‖ ≤ 64 ∧
      ‖-6 * A * ((s - 1) ^ 4)⁻¹‖ ≤ 400 := by
  have hinv2 : ‖((s - 1) ^ 2)⁻¹‖ ≤ 4 := by
    rw [← inv_pow, norm_pow]
    have h2 : ‖(s - 1)⁻¹‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (s - 1)⁻¹, hinv]
    simpa using h2
  have hinv3 : ‖((s - 1) ^ 3)⁻¹‖ ≤ 8 := by
    rw [← inv_pow, norm_pow]
    have h2 : ‖(s - 1)⁻¹‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (s - 1)⁻¹, hinv]
    have h3 : ‖(s - 1)⁻¹‖ ^ 3 = ‖(s - 1)⁻¹‖ ^ 2 * ‖(s - 1)⁻¹‖ := by ring
    rw [h3]; nlinarith [norm_nonneg (s - 1)⁻¹, hinv]
  have hinv4 : ‖((s - 1) ^ 4)⁻¹‖ ≤ 16 := by
    rw [← inv_pow, norm_pow]
    have h2 : ‖(s - 1)⁻¹‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (s - 1)⁻¹, hinv]
    have h4 : ‖(s - 1)⁻¹‖ ^ 4 = ‖(s - 1)⁻¹‖ ^ 2 * ‖(s - 1)⁻¹‖ ^ 2 := by ring
    rw [h4]; nlinarith [pow_nonneg (norm_nonneg (s - 1)⁻¹) 2]
  have hinv' : ‖(s - 1)⁻¹‖ ≤ 2 := hinv
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ‖A * (s - 1)⁻¹‖ ≤ 8 := by
      rw [norm_mul]; nlinarith [norm_nonneg A, norm_nonneg (s - 1)⁻¹, hA, hinv']
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h3 : ‖B * s‖ ≤ (1 / 20) * (3 / 2) := by
      rw [norm_mul]; nlinarith [norm_nonneg B, norm_nonneg s, hB, hs]
    have htri1 : ‖A * (s - 1)⁻¹ + 1 / 2‖ ≤ ‖A * (s - 1)⁻¹‖ + ‖(1 / 2 : ℂ)‖ :=
      norm_add_le _ _
    have htri2 : ‖A * (s - 1)⁻¹ + 1 / 2 + B * s‖ ≤
        ‖A * (s - 1)⁻¹ + 1 / 2‖ + ‖B * s‖ := norm_add_le _ _
    nlinarith
  · have h1 : ‖A * ((s - 1) ^ 2)⁻¹‖ ≤ 16 := by
      rw [norm_mul]; nlinarith [norm_nonneg A, norm_nonneg (((s - 1) ^ 2)⁻¹), hA, hinv2]
    have htri : ‖-A * ((s - 1) ^ 2)⁻¹ + B‖ = ‖-(A * ((s - 1) ^ 2)⁻¹) + B‖ := by ring_nf
    rw [htri]
    calc ‖-(A * ((s - 1) ^ 2)⁻¹) + B‖ ≤ ‖-(A * ((s - 1) ^ 2)⁻¹)‖ + ‖B‖ := norm_add_le _ _
      _ = ‖A * ((s - 1) ^ 2)⁻¹‖ + ‖B‖ := by rw [norm_neg]
      _ ≤ 16 + 1 / 20 := by nlinarith
      _ ≤ 17 := by norm_num
  · calc ‖2 * A * ((s - 1) ^ 3)⁻¹‖ = ‖2 * (A * ((s - 1) ^ 3)⁻¹)‖ := by ring_nf
      _ = ‖(2 : ℂ)‖ * ‖A * ((s - 1) ^ 3)⁻¹‖ := norm_mul _ _
      _ = 2 * ‖A * ((s - 1) ^ 3)⁻¹‖ := by norm_num
      _ ≤ 2 * (4 * 8) := by
        have h1 : ‖A * ((s - 1) ^ 3)⁻¹‖ ≤ 32 := by
          rw [norm_mul]; nlinarith [norm_nonneg A, norm_nonneg (((s - 1) ^ 3)⁻¹), hA, hinv3]
        nlinarith
      _ ≤ 64 := by norm_num
  · calc ‖-6 * A * ((s - 1) ^ 4)⁻¹‖ = ‖-6 * (A * ((s - 1) ^ 4)⁻¹)‖ := by ring_nf
      _ = ‖(-6 : ℂ)‖ * ‖A * ((s - 1) ^ 4)⁻¹‖ := norm_mul _ _
      _ = 6 * ‖A * ((s - 1) ^ 4)⁻¹‖ := by norm_num
      _ ≤ 6 * (4 * 16) := by
        have h1 : ‖A * ((s - 1) ^ 4)⁻¹‖ ≤ 64 := by
          rw [norm_mul]; nlinarith [norm_nonneg A, norm_nonneg (((s - 1) ^ 4)⁻¹), hA, hinv4]
        nlinarith
      _ ≤ 400 := by norm_num

lemma Rc_norm_bounds_x9v4m (q N a : ℕ) (hq : 0 < q) (t : ℚ)
    (hqlo : 13 ≤ q) (hqhi : q ≤ 17) (hMlo : 35 ≤ q*N+a) (hA4 : q*N+a ≤ 4*q)
    (ht : |(t : ℝ)| ≤ 1) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (c : ℚ) (z : ℚ × ℚ) => (c*z.1, c*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let s : ℚ × ℚ := (1 / 2, t)
    let M := q*N + a
    let inv := ginv (gsub s (1, 0))
    let A : ℚ := (M : ℚ)/(q : ℚ)
    let Bc : ℚ := (q : ℚ)/(12 * (M : ℚ))
    let Rc : ℕ → ℚ × ℚ := fun r =>
      match r with
      | 0 => gadd (gadd (gscale A inv) ((1/2, 0) : ℚ×ℚ)) (gscale Bc s)
      | 1 => gadd (gscale (-A) (gmul inv inv)) ((Bc, 0) : ℚ×ℚ)
      | 2 => gscale (2*A) (gpow inv 3)
      | _ => gscale (-6*A) (gpow inv 4)
    ‖TC (Rc 0)‖ ≤ 10 ∧ ‖TC (Rc 1)‖ ≤ 17 ∧ ‖TC (Rc 2)‖ ≤ 64 ∧ ‖TC (Rc 3)‖ ≤ 400 := by
  intro TC gadd gsub gmul gscale gpow ginv s M inv A Bc Rc
  let s0 : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  let A_C : ℂ := ((M : ℕ) : ℂ) / (q : ℂ)
  let B_C : ℂ := (q : ℂ) / (12 * ((M : ℕ) : ℂ))
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hs0norm : ‖s0‖ ≤ 3 / 2 := by
    have h := Complex.norm_le_abs_re_add_abs_im s0
    have hre : s0.re = 1 / 2 := by simp [s0]
    have him : s0.im = (t : ℝ) := by simp [s0]
    rw [hre, him] at h
    have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [hhalf] at h
    linarith
  have hs0sub : (1 / 2 : ℝ) ≤ ‖s0 - 1‖ := by
    have h := Complex.abs_re_le_norm (s0 - 1)
    have hre : (s0 - 1).re = -(1 / 2 : ℝ) := by simp [s0] <;> norm_num
    rw [hre] at h
    have habs : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [habs] at h
    exact h
  have hs0pos : 0 < ‖s0 - 1‖ := by linarith
  have hinv : ‖(s0 - 1)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    have hinvle := (inv_le_inv₀ hs0pos (by norm_num : (0 : ℝ) < 1 / 2)).2 hs0sub
    norm_num at hinvle ⊢
    exact hinvle
  have hA : ‖A_C‖ ≤ 4 := by
    have hval : ‖A_C‖ = ((M : ℕ) : ℝ) / (q : ℝ) := by
      dsimp only [A_C]
      rw [norm_div]
      simp
    rw [hval]
    rw [div_le_iff₀ hqR]
    have hM4 : ((M : ℕ) : ℝ) ≤ 4 * (q : ℝ) := by exact_mod_cast hA4
    linarith
  have hB : ‖B_C‖ ≤ 1 / 20 := by
    have hval : ‖B_C‖ = (q : ℝ) / (12 * ((M : ℕ) : ℝ)) := by
      dsimp only [B_C]
      rw [norm_div]
      have h1 : ‖(q : ℂ)‖ = (q : ℝ) := by simp
      have h2 : ‖(12 : ℂ) * ((M : ℕ) : ℂ)‖ = 12 * ((M : ℕ) : ℝ) := by
        rw [norm_mul]
        have hMnorm : ‖((M : ℕ) : ℂ)‖ = (M : ℝ) := by simp
        have h12norm : ‖(12 : ℂ)‖ = (12 : ℝ) := by norm_num
        rw [hMnorm, h12norm]
      rw [h1, h2]
    rw [hval, div_le_iff₀ (by positivity)]
    have hM35 : (35 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMlo
    have hq17 : (q : ℝ) ≤ 17 := by exact_mod_cast hqhi
    nlinarith
  have hx : ((((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [s0] at hre <;> norm_num at hre
  have hspec0 := Rc_spec_x9v4m q N a 0 hq t (by simpa [s0] using hx) (by norm_num)
  have hspec1 := Rc_spec_x9v4m q N a 1 hq t (by simpa [s0] using hx) (by norm_num)
  have hspec2 := Rc_spec_x9v4m q N a 2 hq t (by simpa [s0] using hx) (by norm_num)
  have hspec3 := Rc_spec_x9v4m q N a 3 hq t (by simpa [s0] using hx) (by norm_num)
  have heq0 : TC (Rc 0) = A_C * (s0 - 1)⁻¹ + 1 / 2 + B_C * s0 := by
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, s, M, inv, A, Bc, Rc, s0, A_C, B_C]
      using hspec0
  have heq1 : TC (Rc 1) = -A_C * ((s0 - 1) ^ 2)⁻¹ + B_C := by
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, s, M, inv, A, Bc, Rc, s0, A_C, B_C]
      using hspec1
  have heq2 : TC (Rc 2) = 2 * A_C * ((s0 - 1) ^ 3)⁻¹ := by
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, s, M, inv, A, Bc, Rc, s0, A_C, B_C]
      using hspec2
  have heq3 : TC (Rc 3) = -6 * A_C * ((s0 - 1) ^ 4)⁻¹ := by
    simpa [TC, gadd, gsub, gmul, gscale, gpow, ginv, s, M, inv, A, Bc, Rc, s0, A_C, B_C]
      using hspec3
  have hc := complex_R_bounds_x9v4m A_C B_C s0 hA hB hs0norm hinv
  rw [heq0, heq1, heq2, heq3]
  exact hc

lemma rpow_neg_three_half_le_x9v4m {x C : ℝ} (hx : 0 < x) (hC : 0 < C)
    (h : 1 ≤ C ^ 2 * x ^ 3) : x ^ (-(3 / 2 : ℝ)) ≤ C := by
  have hLR : 0 ≤ x ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hx.le _
  have hL2 : (x ^ (-(3 / 2 : ℝ))) ^ 2 = ((x ^ 3)⁻¹) := by
    rw [← Real.rpow_mul_natCast hx.le (-(3 / 2 : ℝ)) 2]
    have hexp : (-(3 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -(3 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hx.le]
    have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h3, Real.rpow_natCast]
  have hx3pos : 0 < x ^ 3 := by positivity
  have hinv : ((x ^ 3)⁻¹) ≤ C ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hx3pos]
    nlinarith
  have hsq : (x ^ (-(3 / 2 : ℝ))) ^ 2 ≤ C ^ 2 := by rw [hL2]; exact hinv
  have hs := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hLR, Real.sqrt_sq hC.le] at hs
  exact hs

lemma sum_S13_x9v4m :
    (∑ a ∈ Finset.Icc 1 12, ((3:ℝ) + ((a:ℕ):ℝ)/13) ^ (-(3 / 2 : ℝ))) ≤ (1854 / 1000 : ℝ) := by
  let c : ℕ → ℚ := fun a => match a with
    | 1 => (1853 : ℚ) / 10000
    | 2 => (1786 : ℚ) / 10000
    | 3 => (1723 : ℚ) / 10000
    | 4 => (1663 : ℚ) / 10000
    | 5 => (1606 : ℚ) / 10000
    | 6 => (1553 : ℚ) / 10000
    | 7 => (1503 : ℚ) / 10000
    | 8 => (1455 : ℚ) / 10000
    | 9 => (1410 : ℚ) / 10000
    | 10 => (1367 : ℚ) / 10000
    | 11 => (1326 : ℚ) / 10000
    | _ => (1287 : ℚ) / 10000
  have hterm : ∀ a ∈ Finset.Icc 1 12,
      ((3:ℝ) + ((a:ℕ):ℝ)/13) ^ (-(3 / 2 : ℝ)) ≤ (c a : ℝ) := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha2 := (Finset.mem_Icc.mp ha).2
    interval_cases a <;> dsimp only [c] <;>
      (apply rpow_neg_three_half_le_x9v4m <;> norm_num)
  calc (∑ a ∈ Finset.Icc 1 12, ((3:ℝ) + ((a:ℕ):ℝ)/13) ^ (-(3 / 2 : ℝ)))
      ≤ ∑ a ∈ Finset.Icc 1 12, (c a : ℝ) := Finset.sum_le_sum hterm
    _ ≤ (1854 / 1000 : ℝ) := by
        push_cast
        norm_num [Finset.sum_Icc_succ_top, c]

lemma rpow_neg_13_10_le_x9v4m {x C : ℝ} (hx : 0 < x) (hC : 0 < C)
    (h : 1 ≤ C ^ 10 * x ^ 13) : x ^ (-(13 / 10 : ℝ)) ≤ C := by
  have hLR : 0 ≤ x ^ (-(13 / 10 : ℝ)) := Real.rpow_nonneg hx.le _
  have hL10 : (x ^ (-(13 / 10 : ℝ))) ^ 10 = ((x ^ 13)⁻¹) := by
    rw [← Real.rpow_mul_natCast hx.le (-(13 / 10 : ℝ)) 10]
    have hexp : (-(13 / 10 : ℝ)) * ((10 : ℕ) : ℝ) = -(13 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hx.le]
    have h13 : (13 : ℝ) = ((13 : ℕ) : ℝ) := by norm_num
    rw [h13, Real.rpow_natCast]
  have hx13pos : 0 < x ^ 13 := by positivity
  have hinv : ((x ^ 13)⁻¹) ≤ C ^ 10 := by
    rw [inv_le_iff_one_le_mul₀ hx13pos]
    nlinarith
  have hsq : (x ^ (-(13 / 10 : ℝ))) ^ 10 ≤ C ^ 10 := by rw [hL10]; exact hinv
  exact le_of_pow_le_pow_left₀ (by norm_num) hC.le hsq

lemma sum_S13_13_x9v4m :
    (∑ a ∈ Finset.Icc 1 12, ((3:ℝ) + ((a:ℕ):ℝ)/13) ^ (-(13 / 10 : ℝ))) ≤ (2376 / 1000 : ℝ) := by
  let c : ℕ → ℚ := fun a => match a with
    | 1 => (2320 : ℚ) / 10000
    | 2 => (2247 : ℚ) / 10000
    | 3 => (2178 : ℚ) / 10000
    | 4 => (2112 : ℚ) / 10000
    | 5 => (2050 : ℚ) / 10000
    | 6 => (1991 : ℚ) / 10000
    | 7 => (1935 : ℚ) / 10000
    | 8 => (1882 : ℚ) / 10000
    | 9 => (1831 : ℚ) / 10000
    | 10 => (1782 : ℚ) / 10000
    | 11 => (1736 : ℚ) / 10000
    | _ => (1692 : ℚ) / 10000
  have hterm : ∀ a ∈ Finset.Icc 1 12,
      ((3:ℝ) + ((a:ℕ):ℝ)/13) ^ (-(13 / 10 : ℝ)) ≤ (c a : ℝ) := by
    intro a ha
    have ha1 := (Finset.mem_Icc.mp ha).1
    have ha2 := (Finset.mem_Icc.mp ha).2
    interval_cases a <;> dsimp only [c] <;>
      (apply rpow_neg_13_10_le_x9v4m <;> norm_num)
  calc (∑ a ∈ Finset.Icc 1 12, ((3:ℝ) + ((a:ℕ):ℝ)/13) ^ (-(13 / 10 : ℝ)))
      ≤ ∑ a ∈ Finset.Icc 1 12, (c a : ℝ) := Finset.sum_le_sum hterm
    _ ≤ (2376 / 1000 : ℝ) := by
        push_cast
        norm_num [Finset.sum_Icc_succ_top, c]

lemma sum_elim_last_x9v4m {q : ℕ} (hq : 1 ≤ q) (f : ℕ → ℂ)
    (hlast : f q = 0) :
    (∑ a ∈ Finset.Icc 1 q, f a) = ∑ a ∈ Finset.Icc 1 (q - 1), f a := by
  have hset : Finset.Icc 1 q = insert q (Finset.Icc 1 (q - 1)) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hset, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hlast, zero_add]

lemma sum_elim_last_real_x9v4m {q : ℕ} (hq : 1 ≤ q) (f : ℕ → ℝ)
    (hlast : f q = 0) :
    (∑ a ∈ Finset.Icc 1 q, f a) = ∑ a ∈ Finset.Icc 1 (q - 1), f a := by
  have hset : Finset.Icc 1 q = insert q (Finset.Icc 1 (q - 1)) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hset, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hlast, zero_add]

lemma E_value_bound_x9v4m (q N : ℕ) (hq : 0 < q) (hN : 1 ≤ N)
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re)
    (hchiq : χ ((q : ℕ) : ZMod q) = 0)
    {σmin rhoS qneg pb S : ℝ}
    (hσmin0 : 0 < σmin) (hσ : σmin ≤ s.re) (hrhoS : rhoS ≤ σmin + 1)
    (hqneg0 : 0 ≤ qneg) (hqpow : (q : ℝ) ^ (-s.re) ≤ qneg)
    (hpb0 : 0 ≤ pb) (hpb : ‖s * (s + 1) / 2‖ ≤ pb)
    (hS0 : 0 ≤ S)
    (hS : (∑ a ∈ Finset.Icc 1 (q - 1),
      ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-rhoS : ℝ)) ≤ S) :
    let β : ℕ → ℝ := fun a => (a : ℝ) / q
    let J : ℕ → ℂ → ℂ := fun a z => ∫ u in Ioi (N:ℝ),
      ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
        ((((u : ℝ) + β a : ℝ)) : ℂ) ^ (-z - 2)
    let E : ℂ → ℂ := fun z => (q:ℂ)^(-z) *
      (Finset.Icc 1 q).sum (fun a => χ a * (-(z * (z + 1) / 2) * J a z))
    ‖E s‖ ≤ qneg * (pb * ((1 / (6 * (σmin + 1))) * S)) := by
  intro β J E
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by
    have : (1 : ℕ) ≤ q := by omega
    exact_mod_cast this
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hqNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hsneg : -1 < s.re := by linarith
  -- norm of q^{-s}
  have hqpow_norm : ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) := by
    have hbase : ((q : ℕ) : ℂ) = ((q : ℝ) : ℂ) := by push_cast; ring
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hqR]
    simp
  have hterm : ∀ a ∈ Finset.Icc 1 q,
      ‖χ a * (-(s * (s + 1) / 2) * J a s)‖ ≤
        pb * ((1 / (6 * (σmin + 1))) *
          ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-rhoS : ℝ)) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haq : a ≤ q := (Finset.mem_Icc.mp ha).2
    have hapos : 0 < a := by omega
    have hβ0 : 0 < β a := div_pos (by exact_mod_cast hapos) hqR
    have hβ1 : β a ≤ 1 := by
      dsimp only [β]
      rw [div_le_one hqR]
      exact_mod_cast haq
    have hJle := norm_B2_integral_le_z4q7 (β := β a) hβ0 N (s := s) hsneg
    have hχle : ‖χ a‖ ≤ 1 := χ.norm_le_one a
    have hJle' : ‖J a s‖ ≤ (1 / (6 * (σmin + 1))) *
        ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-rhoS : ℝ) := by
      have hβeq : (N : ℝ) + β a = (N : ℝ) + (a : ℝ) / (q : ℝ) := by
        dsimp only [β]
      refine hJle.trans ?_
      rw [hβeq]
      have hbase1 : (1 : ℝ) ≤ (N : ℝ) + (a : ℝ) / (q : ℝ) := by
        have hnonneg : (0 : ℝ) ≤ (a : ℝ) / (q : ℝ) := by positivity
        linarith
      have hexp : -(s.re) - 1 ≤ -rhoS := by linarith
      have hpowle := Real.rpow_le_rpow_of_exponent_le hbase1 hexp
      have hden1 : (1 : ℝ) / (s.re + 1) ≤ 1 / (σmin + 1) := by
        apply one_div_le_one_div_of_le ?_ ?_
        · linarith
        · linarith
      have hnonneg_pow : 0 ≤ ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s.re - 1) :=
        Real.rpow_nonneg (by linarith) _
      calc (1 / 6) * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s.re - 1) / (s.re + 1)
          = (1 / (s.re + 1)) * ((1 / 6) * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s.re - 1)) := by ring
        _ ≤ (1 / (σmin + 1)) * ((1 / 6) * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s.re - 1)) := by
            gcongr
        _ ≤ (1 / (σmin + 1)) * ((1 / 6) * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-rhoS)) := by
            gcongr
        _ = (1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-rhoS) := by
            have hpos : σmin + 1 ≠ 0 := by linarith
            field_simp [hpos] <;> ring
    have hnormJ : ‖-(s * (s + 1) / 2) * J a s‖ ≤
        pb * ((1 / (6 * (σmin + 1))) *
          ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-rhoS : ℝ)) := by
      rw [norm_mul, norm_neg]
      exact mul_le_mul hpb hJle' (norm_nonneg _) hpb0
    calc ‖χ a * (-(s * (s + 1) / 2) * J a s)‖
        = ‖χ a‖ * ‖-(s * (s + 1) / 2) * J a s‖ := norm_mul _ _
      _ ≤ 1 * (pb * ((1 / (6 * (σmin + 1))) *
          ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-rhoS : ℝ))) := by
          exact mul_le_mul hχle hnormJ (norm_nonneg _) (by linarith)
      _ = _ := by ring
  -- factor out q^{-s}
  have hEdef : E s = (q : ℂ) ^ (-s) *
      (Finset.Icc 1 q).sum (fun a => χ a * (-(s * (s + 1) / 2) * J a s)) := rfl
  rw [hEdef, norm_mul, hqpow_norm]
  refine mul_le_mul hqpow ?_ (norm_nonneg _) hqneg0
  refine (norm_sum_le _ _).trans ?_
  have hsum_eq : (∑ a ∈ Finset.Icc 1 q,
      ‖χ a * (-(s * (s + 1) / 2) * J a s)‖) =
      ∑ a ∈ Finset.Icc 1 (q - 1),
        ‖χ a * (-(s * (s + 1) / 2) * J a s)‖ := by
    apply sum_elim_last_real_x9v4m (by omega)
    rw [hchiq, zero_mul, norm_zero]
  rw [hsum_eq]
  calc (∑ a ∈ Finset.Icc 1 (q - 1),
        ‖χ a * (-(s * (s + 1) / 2) * J a s)‖)
      ≤ ∑ a ∈ Finset.Icc 1 (q - 1),
          pb * ((1 / (6 * (σmin + 1))) *
            ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-rhoS : ℝ)) :=
        Finset.sum_le_sum (fun a ha => hterm a (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp ha).1, by have := (Finset.mem_Icc.mp ha).2; omega⟩))
    _ = pb * ((1 / (6 * (σmin + 1))) *
          ∑ a ∈ Finset.Icc 1 (q - 1),
            ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-rhoS : ℝ)) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [← Finset.mul_sum]
    _ ≤ pb * ((1 / (6 * (σmin + 1))) * S) := by
        have hdenpos : 0 < σmin + 1 := by linarith
        have hfacnn : 0 ≤ 1 / (6 * (σmin + 1)) := by
          rw [one_div]
          exact inv_nonneg.mpr (by linarith)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hfacnn) hpb0

set_option maxHeartbeats 800000 in
lemma E_deriv_bound_x9v4m (q N : ℕ) (hq : 0 < q) (hN : 1 ≤ N) (hN3 : N ≤ 3)
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re)
    (hchiq : χ ((q : ℕ) : ZMod q) = 0)
    {σmin rhoS qneg pb dpb logqb S : ℝ}
    (hσmin0 : 0 < σmin) (hσ : σmin ≤ s.re) (hrhoS : rhoS ≤ σmin + 1)
    (hqneg0 : 0 ≤ qneg) (hqpow : (q : ℝ) ^ (-s.re) ≤ qneg)
    (hpb0 : 0 ≤ pb) (hpb : ‖s * (s + 1) / 2‖ ≤ pb)
    (hdpb0 : 0 ≤ dpb) (hdpb : ‖s + 1 / 2‖ ≤ dpb)
    (hlogq0 : 0 ≤ logqb) (hlogq : Real.log q ≤ logqb)
    (hS0 : 0 ≤ S)
    (hS : (∑ a ∈ Finset.Icc 1 (q - 1),
      ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-rhoS : ℝ)) ≤ S) :
    let β : ℕ → ℝ := fun a => (a : ℝ) / q
    let J : ℕ → ℂ → ℂ := fun a z => ∫ u in Ioi (N:ℝ),
      ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
        ((((u : ℝ) + β a : ℝ)) : ℂ) ^ (-z - 2)
    let Jlog : ℕ → ℂ → ℂ := fun a z => ∫ u in Ioi (N:ℝ),
      ((((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ)) : ℂ) *
        (-(((Real.log (u + β a) : ℝ) : ℂ))) *
        ((((u : ℝ) + β a : ℝ)) : ℂ) ^ (-z - 2)
    let E : ℂ → ℂ := fun z => (q:ℂ)^(-z) *
      (Finset.Icc 1 q).sum (fun a => χ a * (-(z * (z + 1) / 2) * J a z))
    ‖(q:ℂ)^(-s) *
      ((Finset.Icc 1 q).sum (fun a => χ a *
          (-((2 * s + 1) / 2) * J a s + -(s * (s + 1) / 2) * Jlog a s)) -
        (Real.log q : ℂ) * (Finset.Icc 1 q).sum (fun a =>
          χ a * (-(s * (s + 1) / 2) * J a s)))‖
      ≤ qneg * ((dpb + pb * (2 + 1 / (σmin + 1)) +
        logqb * pb) * ((1 / (6 * (σmin + 1))) * S)) := by
  intro β J Jlog E
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by
    have : (1 : ℕ) ≤ q := by omega
    exact_mod_cast this
  have hqNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsneg : -1 < s.re := by linarith
  have hqpow_norm : ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) := by
    have hbase : ((q : ℕ) : ℂ) = ((q : ℝ) : ℂ) := by push_cast; ring
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hqR]
    simp
  let T0 : ℕ → ℂ := fun a => J a s
  let T1 : ℕ → ℂ := fun a => Jlog a s
  have hbase_le : ∀ a ∈ Finset.Icc 1 q,
      (0 : ℝ) < (N : ℝ) + (a : ℝ) / (q : ℝ) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have : (0 : ℝ) ≤ (a : ℝ)/(q:ℝ) := by positivity
    linarith
  have hpow_single : ∀ a ∈ Finset.Icc 1 (q - 1),
      ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s.re - 1) ≤
        ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-rhoS : ℝ) := by
    intro a ha
    have hbase1 : (1 : ℝ) ≤ (N : ℝ) + (a : ℝ)/(q : ℝ) := by
      have hnonneg : (0 : ℝ) ≤ (a : ℝ) / (q : ℝ) := by positivity
      have := (Finset.mem_Icc.mp ha).1
      have hN1 : 1 ≤ N := hN
      have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
      have hpos : (0:ℝ) ≤ (a:ℝ)/(q:ℝ) := by positivity
      linarith
    exact Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith)
  have hlog_le : ∀ a ∈ Finset.Icc 1 q,
      Real.log ((N : ℝ) + (a : ℝ) / (q : ℝ)) ≤ 2 := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haq : a ≤ q := (Finset.mem_Icc.mp ha).2
    have hβle : (a : ℝ) / (q : ℝ) ≤ 1 := by
      rw [div_le_one hqR]
      have : a ≤ q := by omega
      exact_mod_cast this
    have hposr : (0 : ℝ) < (N : ℝ) + (a : ℝ)/(q : ℝ) := hbase_le a ha
    have hle4 : (N : ℝ) + (a : ℝ)/(q : ℝ) ≤ 4 := by
      have hNR : (N : ℝ) ≤ 3 := by exact_mod_cast hN3
      linarith
    have hmono := Real.log_le_log hposr hle4
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      rw [h4]
      have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    linarith
  have hdenpos : 0 < σmin + 1 := by linarith
  -- term bounds for both sums on Icc 1 q
  have hAterm : ∀ a ∈ Finset.Icc 1 q,
      ‖χ a * (-((2 * s + 1) / 2) * J a s + -(s * (s + 1) / 2) * Jlog a s)‖ ≤
        (dpb + pb * (2 + 1 / (σmin + 1))) *
          ((1 / (6 * (σmin + 1))) *
            ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ)) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haq : a ≤ q := (Finset.mem_Icc.mp ha).2
    have hapos : 0 < a := by omega
    have hβ0 : 0 < β a := div_pos (by exact_mod_cast hapos) hqR
    have hβ1 : β a ≤ 1 := by
      dsimp only [β]
      rw [div_le_one hqR]
      exact_mod_cast haq
    have hβeq : (N : ℝ) + β a = (N : ℝ) + (a : ℝ) / (q : ℝ) := by dsimp only [β]
    have hχle : ‖χ a‖ ≤ 1 := χ.norm_le_one a
    have hJle := norm_B2_integral_le_z4q7 (β := β a) hβ0 N (s := s) hsneg
    have hJlogle := norm_B2_integral_log_le_x9v4m (β := β a) hβ0 hN hsneg
    -- derive bounds with rhoS
    have hbase1 : (1 : ℝ) ≤ (N : ℝ) + (a : ℝ)/(q : ℝ) := by
      have hnonneg : (0 : ℝ) ≤ (a : ℝ)/(q : ℝ) := by positivity
      linarith
    have hpowle : ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-s.re - 1) ≤
        ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith)
    have hden1 : (1 : ℝ) / (s.re + 1) ≤ 1 / (σmin + 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hden2 : (1 : ℝ) / (s.re + 1) ^ 2 ≤ 1 / (σmin + 1) ^ 2 := by
      apply one_div_le_one_div_of_le <;> nlinarith
    have hlog2le : Real.log ((N : ℝ) + β a) ≤ 2 := by
      have := hlog_le a ha
      simpa [hβeq] using this
    have hbasepos : 0 < (N : ℝ) + (a : ℝ)/(q : ℝ) := by linarith
    have hnonnegpow : 0 ≤ ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-s.re - 1) :=
      Real.rpow_nonneg hbasepos.le _
    have hJle' : ‖J a s‖ ≤ (1 / (6 * (σmin + 1))) *
        ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ) := by
      refine hJle.trans ?_
      rw [hβeq]
      calc (1 / 6) * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s.re - 1) / (s.re + 1)
          = (1 / (s.re + 1)) * ((1 / 6) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-s.re - 1)) := by ring
        _ ≤ (1 / (σmin + 1)) * ((1 / 6) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-s.re - 1)) := by
            gcongr
        _ ≤ (1 / (σmin + 1)) * ((1 / 6) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS)) := by
            gcongr
        _ = (1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS) := by
            have hpos : σmin + 1 ≠ 0 := by linarith
            field_simp [hpos] <;> ring
    have hJlogle' : ‖Jlog a s‖ ≤
        (1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ) *
          (2 + 1 / (σmin + 1)) := by
      refine hJlogle.trans ?_
      rw [hβeq]
      have hfac : Real.log ((N : ℝ) + (a : ℝ)/(q : ℝ)) / (s.re + 1) +
          1 / (s.re + 1) ^ 2 ≤
          2 / (σmin + 1) + 1 / (σmin + 1) ^ 2 := by
        have hlst : Real.log ((N : ℝ) + (a : ℝ)/(q : ℝ)) * (1 / (s.re + 1)) ≤
            2 / (σmin + 1) := by
          have := hlog_le a ha
          have hlog_nonneg : 0 ≤ Real.log ((N : ℝ) + (a : ℝ)/(q : ℝ)) :=
            Real.log_nonneg hbase1
          calc Real.log ((N : ℝ) + (a : ℝ)/(q : ℝ)) * (1 / (s.re + 1))
              ≤ 2 * (1 / (σmin + 1)) := by
                gcongr
          _ = 2 / (σmin + 1) := by ring
        have hdiv : Real.log ((N : ℝ) + (a : ℝ)/(q : ℝ)) / (s.re + 1) =
            Real.log ((N : ℝ) + (a : ℝ)/(q : ℝ)) * (1 / (s.re + 1)) := by ring
        rw [hdiv]
        have h2 : 1 / (s.re + 1) ^ 2 ≤ 1 / (σmin + 1) ^ 2 := hden2
        linarith
      have hnonneg' : 0 ≤ (1 / 6) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-s.re - 1) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg hbasepos.le _)
      have hfacpos : 0 ≤ 2 / (σmin + 1) + 1 / (σmin + 1) ^ 2 := by
        have hpos : 0 < σmin + 1 := by linarith
        have h1 : 0 ≤ 2 / (σmin + 1) := div_nonneg (by norm_num) hpos.le
        have h2 : 0 ≤ 1 / (σmin + 1) ^ 2 := by
          rw [one_div]
          exact inv_nonneg.mpr (sq_nonneg _)
        linarith
      calc (1 / 6) * (((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s.re - 1) *
            (Real.log ((N : ℝ) + (a : ℝ) / (q : ℝ)) / (s.re + 1) + 1 / (s.re + 1) ^ 2))
          = (Real.log ((N : ℝ) + (a : ℝ)/(q : ℝ)) / (s.re + 1) + 1 / (s.re + 1) ^ 2) *
              ((1 / 6) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-s.re - 1)) := by ring
        _ ≤ ((2 / (σmin + 1) + 1 / (σmin + 1) ^ 2) *
              ((1 / 6) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-s.re - 1))) := by
            exact mul_le_mul_of_nonneg_right hfac hnonneg'
        _ ≤ ((2 / (σmin + 1) + 1 / (σmin + 1) ^ 2) *
              ((1 / 6) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS))) := by
            have h1 : ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-s.re - 1) ≤
                ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS) := hpowle
            have h2 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 1/6 by norm_num)
            exact mul_le_mul_of_nonneg_left h2 hfacpos
        _ = (1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS) *
              (2 + 1 / (σmin + 1)) := by
            have hpos : σmin + 1 ≠ 0 := by linarith
            field_simp [hpos] <;> ring
    have hterm1 : ‖χ a * (-((2 * s + 1) / 2) * J a s)‖ ≤
        dpb * ((1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS)) := by
      have hcoef : -((2 * s + 1) / 2) = -(s + 1 / 2) := by ring
      rw [norm_mul, hcoef]
      calc ‖χ a‖ * ‖-(s + 1 / 2) * J a s‖
          = ‖χ a‖ * (‖s + 1 / 2‖ * ‖J a s‖) := by rw [norm_mul, norm_neg]
        _ ≤ 1 * (dpb * ((1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS))) := by
            gcongr
        _ = _ := by ring
    have hterm2 : ‖χ a * (-(s * (s + 1) / 2) * Jlog a s)‖ ≤
        pb * ((1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS) *
          (2 + 1 / (σmin + 1))) := by
      rw [norm_mul]
      calc ‖χ a‖ * ‖-(s * (s + 1) / 2) * Jlog a s‖
          = ‖χ a‖ * (‖s * (s + 1) / 2‖ * ‖Jlog a s‖) := by rw [norm_mul, norm_neg]
        _ ≤ 1 * (pb * ((1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS) *
              (2 + 1 / (σmin + 1)))) := by
            gcongr
        _ = _ := by ring
    have htri : ‖χ a * (-((2 * s + 1) / 2) * J a s + -(s * (s + 1) / 2) * Jlog a s)‖
        ≤ ‖χ a * (-((2 * s + 1) / 2) * J a s)‖ +
          ‖χ a * (-(s * (s + 1) / 2) * Jlog a s)‖ := by
      have heq : χ a * (-((2 * s + 1) / 2) * J a s + -(s * (s + 1) / 2) * Jlog a s) =
          χ a * (-((2 * s + 1) / 2) * J a s) + χ a * (-(s * (s + 1) / 2) * Jlog a s) := by ring
      rw [heq]
      exact norm_add_le _ _
    calc ‖χ a * (-((2 * s + 1) / 2) * J a s + -(s * (s + 1) / 2) * Jlog a s)‖
        ≤ ‖χ a * (-((2 * s + 1) / 2) * J a s)‖ +
          ‖χ a * (-(s * (s + 1) / 2) * Jlog a s)‖ := htri
      _ ≤ (dpb + pb * (2 + 1 / (σmin + 1))) *
          ((1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS)) := by
          have := add_le_add hterm1 hterm2
          nlinarith
  have hBterm : ∀ a ∈ Finset.Icc 1 q,
      ‖χ a * (-(s * (s + 1) / 2) * J a s)‖ ≤
        pb * ((1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ)) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haq : a ≤ q := (Finset.mem_Icc.mp ha).2
    have hapos : 0 < a := by omega
    have hβ0 : 0 < β a := div_pos (by exact_mod_cast hapos) hqR
    have hβ1 : β a ≤ 1 := by
      dsimp only [β]; rw [div_le_one hqR]; exact_mod_cast haq
    have hβeq : (N : ℝ) + β a = (N : ℝ) + (a : ℝ) / (q : ℝ) := by dsimp only [β]
    have hχle : ‖χ a‖ ≤ 1 := χ.norm_le_one a
    have hJle := norm_B2_integral_le_z4q7 (β := β a) hβ0 N (s := s) hsneg
    have hbase1 : (1 : ℝ) ≤ (N : ℝ) + (a : ℝ)/(q : ℝ) := by
      have hnonneg : (0 : ℝ) ≤ (a : ℝ)/(q : ℝ) := by positivity
      linarith
    have hpowle : ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-s.re - 1) ≤
        ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith)
    have hden1 : (1 : ℝ) / (s.re + 1) ≤ 1 / (σmin + 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hJle' : ‖J a s‖ ≤ (1 / (6 * (σmin + 1))) *
        ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ) := by
      refine hJle.trans ?_
      rw [hβeq]
      calc (1 / 6) * ((N : ℝ) + (a : ℝ) / (q : ℝ)) ^ (-s.re - 1) / (s.re + 1)
          = (1 / (s.re + 1)) * ((1 / 6) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-s.re - 1)) := by ring
        _ ≤ (1 / (σmin + 1)) * ((1 / 6) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-s.re - 1)) := by gcongr
        _ ≤ (1 / (σmin + 1)) * ((1 / 6) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS)) := by gcongr
        _ = (1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS) := by
            have hpos : σmin + 1 ≠ 0 := by linarith
            field_simp [hpos] <;> ring
    rw [norm_mul]
    calc ‖χ a‖ * ‖-(s * (s + 1) / 2) * J a s‖
        = ‖χ a‖ * (‖s * (s + 1) / 2‖ * ‖J a s‖) := by rw [norm_mul, norm_neg]
      _ ≤ 1 * (pb * ((1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS))) := by
          gcongr
      _ = _ := by ring
  -- sums over Icc q reduce to Icc (q-1)
  have hsumAeq : (∑ a ∈ Finset.Icc 1 q,
      χ a * (-((2 * s + 1) / 2) * J a s + -(s * (s + 1) / 2) * Jlog a s)) =
      ∑ a ∈ Finset.Icc 1 (q - 1),
      χ a * (-((2 * s + 1) / 2) * J a s + -(s * (s + 1) / 2) * Jlog a s) := by
    apply sum_elim_last_x9v4m (by omega)
    rw [hchiq, zero_mul]
  have hsumBeq : (∑ a ∈ Finset.Icc 1 q,
      χ a * (-(s * (s + 1) / 2) * J a s)) =
      ∑ a ∈ Finset.Icc 1 (q - 1),
      χ a * (-(s * (s + 1) / 2) * J a s) := by
    apply sum_elim_last_x9v4m (by omega)
    rw [hchiq, zero_mul]
  have hA_sum : ‖∑ a ∈ Finset.Icc 1 q,
      χ a * (-((2 * s + 1) / 2) * J a s + -(s * (s + 1) / 2) * Jlog a s)‖ ≤
      (dpb + pb * (2 + 1 / (σmin + 1))) *
        ((1 / (6 * (σmin + 1))) * S) := by
    rw [hsumAeq]
    refine (norm_sum_le _ _).trans ?_
    calc (∑ a ∈ Finset.Icc 1 (q - 1),
          ‖χ a * (-((2 * s + 1) / 2) * J a s + -(s * (s + 1) / 2) * Jlog a s)‖)
        ≤ ∑ a ∈ Finset.Icc 1 (q - 1),
          (dpb + pb * (2 + 1 / (σmin + 1))) *
            ((1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ)) :=
          Finset.sum_le_sum (fun a ha => hAterm a (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp ha).1, by have := (Finset.mem_Icc.mp ha).2; omega⟩))
      _ ≤ (dpb + pb * (2 + 1 / (σmin + 1))) *
            ((1 / (6 * (σmin + 1))) * S) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          have hsumS : (∑ a ∈ Finset.Icc 1 (q - 1),
              ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ)) ≤ S := hS
          have : (0 : ℝ) ≤ 1 / (6 * (σmin + 1)) := by
            rw [one_div]
            exact inv_nonneg.mpr (by linarith)
          calc (dpb + pb * (2 + 1 / (σmin + 1))) *
                ((1 / (6 * (σmin + 1))) * ∑ a ∈ Finset.Icc 1 (q - 1),
                  ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ))
              = (dpb + pb * (2 + 1 / (σmin + 1))) *
                ((1 / (6 * (σmin + 1))) * ∑ a ∈ Finset.Icc 1 (q - 1),
                  ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ)) := rfl
            _ ≤ _ := by
              have hCnn : 0 ≤ dpb + pb * (2 + 1 / (σmin + 1)) := by
                have h1 : 0 ≤ 2 / (σmin + 1) := div_nonneg (by norm_num) hdenpos.le
                have h2 : 0 ≤ 1 / (σmin + 1) ^ 2 := by
                  rw [one_div]
                  exact inv_nonneg.mpr (sq_nonneg _)
                have h12 : 0 ≤ 2 + 1 / (σmin + 1) := by
                  have hone : 0 ≤ 1 / (σmin + 1) := by
                    rw [one_div]
                    exact inv_nonneg.mpr hdenpos.le
                  linarith
                nlinarith [hpb0, hdpb0]
              have hfacnn : 0 ≤ 1 / (6 * (σmin + 1)) := by
                rw [one_div]
                exact inv_nonneg.mpr (by linarith)
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsumS hfacnn) hCnn
  have hB_sum : ‖∑ a ∈ Finset.Icc 1 q, χ a * (-(s * (s + 1) / 2) * J a s)‖ ≤
      pb * ((1 / (6 * (σmin + 1))) * S) := by
    rw [hsumBeq]
    refine (norm_sum_le _ _).trans ?_
    calc (∑ a ∈ Finset.Icc 1 (q - 1), ‖χ a * (-(s * (s + 1) / 2) * J a s)‖)
        ≤ ∑ a ∈ Finset.Icc 1 (q - 1),
          pb * ((1 / (6 * (σmin + 1))) * ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ)) :=
          Finset.sum_le_sum (fun a ha => hBterm a (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp ha).1, by have := (Finset.mem_Icc.mp ha).2; omega⟩))
      _ = pb * ((1 / (6 * (σmin + 1))) *
            ∑ a ∈ Finset.Icc 1 (q - 1), ((N : ℝ) + (a : ℝ)/(q : ℝ)) ^ (-rhoS : ℝ)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ pb * ((1 / (6 * (σmin + 1))) * S) := by
          have hdenpos : 0 < σmin + 1 := by linarith
          have hfacnn : 0 ≤ 1 / (6 * (σmin + 1)) := by
            rw [one_div]
            exact inv_nonneg.mpr (by linarith)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hfacnn) hpb0
  have hlogq_norm : ‖(Real.log q : ℂ)‖ = Real.log q := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (Real.log_nonneg hq1)
  have hinner : ‖(∑ a ∈ Finset.Icc 1 q,
      χ a * (-((2 * s + 1) / 2) * J a s + -(s * (s + 1) / 2) * Jlog a s)) -
      (Real.log q : ℂ) * (∑ a ∈ Finset.Icc 1 q,
        χ a * (-(s * (s + 1) / 2) * J a s))‖ ≤
      (dpb + pb * (2 + 1 / (σmin + 1))) *
        ((1 / (6 * (σmin + 1))) * S) +
      logqb * (pb * ((1 / (6 * (σmin + 1))) * S)) := by
    refine (norm_sub_le _ _).trans ?_
    have hlogmul : ‖(Real.log q : ℂ) * (∑ a ∈ Finset.Icc 1 q,
        χ a * (-(s * (s + 1) / 2) * J a s))‖ ≤
        logqb * (pb * ((1 / (6 * (σmin + 1))) * S)) := by
      rw [norm_mul, hlogq_norm]
      exact mul_le_mul hlogq hB_sum (norm_nonneg _) hlogq0
    exact add_le_add hA_sum hlogmul
  have hEb : ‖(q : ℂ) ^ (-s) *
      ((∑ a ∈ Finset.Icc 1 q,
        χ a * (-((2 * s + 1) / 2) * J a s + -(s * (s + 1) / 2) * Jlog a s)) -
        (Real.log q : ℂ) * (∑ a ∈ Finset.Icc 1 q,
          χ a * (-(s * (s + 1) / 2) * J a s)))‖ ≤
      qneg * ((dpb + pb * (2 + 1 / (σmin + 1))) *
        ((1 / (6 * (σmin + 1))) * S) +
      logqb * (pb * ((1 / (6 * (σmin + 1))) * S))) := by
    rw [norm_mul, hqpow_norm]
    exact mul_le_mul hqpow hinner (norm_nonneg _) hqneg0
  refine hEb.trans ?_
  have h0 : 0 ≤ (1 / (6 * (σmin + 1))) * S := by
    have hden : 0 < σmin + 1 := by linarith
    exact mul_nonneg (by rw [one_div]; exact inv_nonneg.mpr (by linarith)) hS0
  nlinarith

lemma sum_compare_x9v4m {ι : Type*} (S : Finset ι) (χ : ι → ℂ)
    (A b c : ι → ℂ) {ε δ M : ℝ} (hε0 : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hM0 : 0 ≤ M)
    (hχn : ∀ i ∈ S, ‖χ i‖ ≤ 1)
    (hA : ∀ i ∈ S, ‖A i - c i‖ ≤ ε)
    (hB : ∀ i ∈ S, ‖χ i - b i‖ ≤ δ)
    (hC : ∀ i ∈ S, ‖c i‖ ≤ M) :
    ‖(∑ i ∈ S, χ i * A i) - (∑ i ∈ S, b i * c i)‖ ≤
      (S.card : ℝ) * ε + (S.card : ℝ) * δ * M := by
  have hsplit : (∑ i ∈ S, χ i * A i) - (∑ i ∈ S, b i * c i) =
      ∑ i ∈ S, (χ i * (A i - c i) + (χ i - b i) * c i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi; ring
  rw [hsplit]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ S, ‖χ i * (A i - c i) + (χ i - b i) * c i‖ ≤ ε + δ * M := by
    intro i hi
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖χ i * (A i - c i)‖ ≤ 1 * ε := by
      rw [norm_mul]
      exact mul_le_mul (hχn i hi) (hA i hi) (norm_nonneg _) (by linarith)
    have h2 : ‖(χ i - b i) * c i‖ ≤ δ * M := by
      rw [norm_mul]
      exact mul_le_mul (hB i hi) (hC i hi) (norm_nonneg _) hδ0
    linarith
  calc (∑ i ∈ S, ‖χ i * (A i - c i) + (χ i - b i) * c i‖)
      ≤ ∑ i ∈ S, (ε + δ * M) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (ε + δ * M) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ = (S.card : ℝ) * ε + (S.card : ℝ) * δ * M := by ring

end LeanLab.HelfgottMajor.LowZeroUniqueAux_x9v4m
