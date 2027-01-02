import LeanLab.RieselVaughan1983.SPLIT_a4_lower_214
import LeanLab.RieselVaughan1983.DecompF6381CertK7q2

/-!
Counterexample to the leaf `leaf_stieltjes1_upper` of `SPLIT_a4_lower_214`.

The true value is gamma_1 = -0.0728158454836..., which is larger than
-7281586/100000000 = -0.07281586.  We prove the negation using the
Euler-Maclaurin monotone lower envelope `cseq n - (log n + 4)/(8 n^2)`
and a two-sided evaluation at n = 100000.
-/

namespace LeanLab.RieselVaughan1983.S143SplitLemma3
open Real Finset Filter Topology MeasureTheory
open LeanLab.RieselVaughan1983.DecompF6381AuxK7q2

noncomputable section

set_option maxRecDepth 10000000
set_option maxHeartbeats 0
set_option maxErrors 30
set_option Elab.async false

private lemma cseq_sub_T_mono_w9k3 :
    ∀ (n m : ℕ), 20 ≤ n → n ≤ m →
      cseq n - (Real.log (n : ℝ) + 4) / (8 * (n : ℝ) ^ 2) ≤
        cseq m - (Real.log (m : ℝ) + 4) / (8 * (m : ℝ) ^ 2) := by
  intro n m hn hnm
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
      have hstep : cseq k - (Real.log (k : ℝ) + 4) / (8 * (k : ℝ) ^ 2) ≤
          cseq (k + 1) - (Real.log ((k + 1 : ℕ) : ℝ) + 4) /
            (8 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
        have h1 := (abs_le.mp (cseq_step_sharp_k7q2 k (by omega))).1
        have h2 : (Real.log (k : ℝ) + 2) / (4 * (k : ℝ) ^ 3) ≤
            (Real.log (k : ℝ) + 4) / (8 * (k : ℝ) ^ 2) -
              (Real.log ((k + 1 : ℕ) : ℝ) + 4) / (8 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
          simpa using t_step_k7q2 k (by omega)
        have h1' : -((Real.log (k : ℝ) + 2) / (4 * (k : ℝ) ^ 3)) ≤
            cseq (k + 1) - cseq k := by
          simpa using h1
        linarith
      exact ih.trans hstep

private lemma T_tendsto_zero_w9k3 :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ) + 4) / (8 * (n : ℝ) ^ 2))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (8 * (n : ℝ))) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 8 0 1 (by norm_num)).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h
  have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hs := h1.add h2
  rw [add_zero] at hs
  refine squeeze_zero' ?_ ?_ hs
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) < n := by linarith
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hpos : (0 : ℝ) < 8 * (n : ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ hpos]
    have hnne : (n : ℝ) ≠ 0 := hn0.ne'
    have e : (Real.log (n : ℝ) / (8 * (n : ℝ)) + 1 / (n : ℝ)) * (8 * (n : ℝ) ^ 2) =
        (n : ℝ) * Real.log (n : ℝ) + 8 * (n : ℝ) := by field_simp; try ring
    rw [e]
    nlinarith [hln, hn1]

private lemma stieltjes_ge_cseq_sub_T_w9k3 (n : ℕ) (hn : 20 ≤ n) :
    cseq n - (Real.log (n : ℝ) + 4) / (8 * (n : ℝ) ^ 2) ≤ stieltjes1 := by
  have ht : Tendsto (fun m : ℕ =>
      cseq m - (Real.log (m : ℝ) + 4) / (8 * (m : ℝ) ^ 2)) atTop (𝓝 stieltjes1) := by
    have := cseq_tendsto_stieltjes1.sub T_tendsto_zero_w9k3
    simpa using this
  exact ge_of_tendsto ht
    (Filter.eventually_atTop.2 ⟨n, fun m hm => cseq_sub_T_mono_w9k3 n m hn hm⟩)

private lemma log_term_lower_w9k3 (m : ℕ) (hm1 : 2 ≤ m) (hm2 : m < 8192) :
    (((⌈(((Nat.log 2 m : ℚ) * (6931471805599454 / 10 ^ 16) +
        (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
          ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) /
            ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1)))) +
        3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 18 / (m : ℚ)⌉ : ℤ)) : ℝ) / 10 ^ 18
      - 1 / 10 ^ 18 - (5 / 10 ^ 12 : ℝ) / (m : ℝ)
      ≤ Real.log (m : ℝ) / (m : ℝ) := by
  let qlo : ℚ := (Nat.log 2 m : ℚ) * (6931471805599453 / 10 ^ 16) +
      (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
        ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) /
          ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1)))
  let qhi : ℚ := (Nat.log 2 m : ℚ) * (6931471805599454 / 10 ^ 16) +
      (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
        ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) /
          ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1))) +
      3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)
  let qc : ℚ := qhi * 10 ^ 18 / (m : ℚ)
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlo : (qlo : ℝ) ≤ Real.log (m : ℝ) := by
    dsimp [qlo]
    simpa using log_lo_le_k7q2 m 12 (by omega)
  have hb : Nat.log 2 m ≤ 12 := by
    have hpow : m < 2 ^ 13 := by norm_num; omega
    have := Nat.log_lt_of_lt_pow (b := 2) (x := 13) (y := m) (by omega) hpow
    omega
  have hbq : (Nat.log 2 m : ℚ) ≤ 12 := by exact_mod_cast hb
  have hdiff : (qhi - qlo : ℚ) ≤ 5 / 10 ^ 12 := by
    have hdq : qhi - qlo = (Nat.log 2 m : ℚ) * (1 / 10 ^ 16) +
        3 * (1 / 3 : ℚ) ^ (2 * 12 + 1) := by dsimp [qhi, qlo]; ring
    rw [hdq]
    have h1 : (Nat.log 2 m : ℚ) * (1 / 10 ^ 16) ≤ 12 * (1 / 10 ^ 16) := by
      exact mul_le_mul_of_nonneg_right hbq (by norm_num)
    have h2 : (3 : ℚ) * (1 / 3 : ℚ) ^ (2 * 12 + 1) ≤ 4 / 10 ^ 12 := by norm_num
    norm_num at h1 ⊢
    linarith
  have hceil_lt : ((((⌈qc⌉ : ℤ)) : ℝ) - 1) / 10 ^ 18 < (qhi : ℝ) / (m : ℝ) := by
    have hgt0 : (((⌈qc⌉ : ℤ)) : ℚ) < qc + 1 := Int.ceil_lt_add_one qc
    have hgt : (((⌈qc⌉ : ℤ)) : ℝ) < (qc : ℝ) + 1 := by exact_mod_cast hgt0
    have hqcR : (qc : ℝ) = (qhi : ℝ) * 10 ^ 18 / (m : ℝ) := by
      dsimp [qc]; push_cast; ring
    rw [hqcR] at hgt
    have h18 : (0 : ℝ) < 10 ^ 18 := by norm_num
    have hdiv := div_lt_div_of_pos_right (by linarith : ((((⌈qc⌉ : ℤ)) : ℝ) - 1) <
      (qhi : ℝ) * 10 ^ 18 / (m : ℝ)) h18
    have heq : (qhi : ℝ) * 10 ^ 18 / (m : ℝ) / 10 ^ 18 = (qhi : ℝ) / (m : ℝ) := by
      field_simp [hm0.ne']
    rw [heq] at hdiv
    have hsplit : ((((⌈qc⌉ : ℤ)) : ℝ) - 1) / 10 ^ 18 =
        (((⌈qc⌉ : ℤ)) : ℝ) / 10 ^ 18 - 1 / 10 ^ 18 := by ring
    linarith
  have hqhi_ge : (qhi : ℝ) / (m : ℝ) - (5 / 10 ^ 12 : ℝ) / (m : ℝ) ≤ (qlo : ℝ) / (m : ℝ) := by
    have hdR' : ((qhi - qlo : ℚ) : ℝ) ≤ ((5 / 10 ^ 12 : ℚ) : ℝ) := by exact_mod_cast hdiff
    have hdR : (qhi : ℝ) - (qlo : ℝ) ≤ (5 / 10 ^ 12 : ℝ) := by
      have hcast : ((5 / 10 ^ 12 : ℚ) : ℝ) = (5 / 10 ^ 12 : ℝ) := by push_cast; ring
      rw [hcast] at hdR'
      simpa using hdR' 
    have hdiv := div_le_div_of_nonneg_right hdR hm0.le
    rw [sub_div] at hdiv
    linarith
  have hlogdiv : (qlo : ℝ) / (m : ℝ) ≤ Real.log (m : ℝ) / (m : ℝ) :=
    div_le_div_of_nonneg_right hlo hm0.le
  have hmain : (((⌈qc⌉ : ℤ)) : ℝ) / 10 ^ 18 - 1 / 10 ^ 18 -
      (5 / 10 ^ 12 : ℝ) / (m : ℝ) ≤ Real.log (m : ℝ) / (m : ℝ) := by linarith
  dsimp [qc, qhi] at hmain ⊢
  exact hmain

private lemma inv_sum_8192_le_w9k3 :
    (∑ m ∈ Finset.Ico (2 : ℕ) 8192, (1 : ℝ) / (m : ℝ)) ≤ 13 := by
  have hIcc : Finset.Ico (2 : ℕ) 8192 = Finset.Icc (2 : ℕ) 8191 := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIcc]
  have hh : ((harmonic 8191 : ℚ) : ℝ) =
      1 + ∑ m ∈ Finset.Icc (2 : ℕ) 8191, (1 : ℝ) / (m : ℝ) := by
    conv_lhs => rw [harmonic_eq_sum_Icc]
    have hI : Finset.Icc 1 8191 = insert (1 : ℕ) (Finset.Icc (2 : ℕ) 8191) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp), Rat.cast_add, Rat.cast_sum]
    congr 1
    · simp
    · apply Finset.sum_congr rfl
      intro m hm
      push_cast
      rw [div_eq_mul_inv]
      ring
  have hlog_le : Real.log (8191 : ℝ) ≤ 13 := by
    have h1 : Real.log (8191 : ℝ) ≤ Real.log (8192 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    have h2 : Real.log (8192 : ℝ) = 13 * Real.log 2 := by
      rw [show (8192 : ℝ) = 2 ^ 13 by norm_num, Real.log_pow]; norm_num
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at this; exact this
    nlinarith
  have hle : ((harmonic 8191 : ℚ) : ℝ) ≤ 14 := by
    have h : ((harmonic 8191 : ℚ) : ℝ) ≤ 1 + Real.log (8191 : ℝ) :=
      harmonic_le_one_add_log 8191
    linarith
  linarith

private lemma Lsum_prefix_lower_w9k3 :
    ((40524913838182970042 : ℝ) / 10 ^ 18) - 7 / 10 ^ 11 ≤
      ∑ m ∈ Finset.Ico (2 : ℕ) 8192, Real.log (m : ℝ) / (m : ℝ) := by
  have hcertR : (∑ m ∈ Finset.Ico (2 : ℕ) 8192,
      (((⌈(((Nat.log 2 m : ℚ) * (6931471805599454 / 10 ^ 16) +
        (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
          ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) /
            ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1)))) +
        3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 18 / (m : ℚ)⌉ : ℤ)) : ℝ))
      = (40524913838182970042 : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) Lsum_up_to_8192_k7q2
    push_cast at h
    simpa using h
  have hterm : ∀ m ∈ Finset.Ico (2 : ℕ) 8192,
      (((⌈(((Nat.log 2 m : ℚ) * (6931471805599454 / 10 ^ 16) +
        (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
          ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) /
            ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1)))) +
        3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 18 / (m : ℚ)⌉ : ℤ)) : ℝ) / 10 ^ 18
        - 1 / 10 ^ 18 - (5 / 10 ^ 12 : ℝ) / (m : ℝ)
        ≤ Real.log (m : ℝ) / (m : ℝ) := by
    intro m hm
    exact log_term_lower_w9k3 m (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2
  have hsum : (∑ m ∈ Finset.Ico (2 : ℕ) 8192, (
      (((⌈(((Nat.log 2 m : ℚ) * (6931471805599454 / 10 ^ 16) +
        (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
          ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) /
            ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1)))) +
        3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 18 / (m : ℚ)⌉ : ℤ)) : ℝ) / 10 ^ 18
        - 1 / 10 ^ 18 - (5 / 10 ^ 12 : ℝ) / (m : ℝ)))
      ≤ ∑ m ∈ Finset.Ico (2 : ℕ) 8192, Real.log (m : ℝ) / (m : ℝ) :=
    Finset.sum_le_sum hterm
  have hsum_eq : (∑ m ∈ Finset.Ico (2 : ℕ) 8192, (
      (((⌈(((Nat.log 2 m : ℚ) * (6931471805599454 / 10 ^ 16) +
        (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
          ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) /
            ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1)))) +
        3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 18 / (m : ℚ)⌉ : ℤ)) : ℝ) / 10 ^ 18
        - 1 / 10 ^ 18 - (5 / 10 ^ 12 : ℝ) / (m : ℝ)))
      = (∑ m ∈ Finset.Ico (2 : ℕ) 8192,
          (((⌈(((Nat.log 2 m : ℚ) * (6931471805599454 / 10 ^ 16) +
            (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
              ((((m : ℚ) - (2 : ℚ) ^ Nat.log 2 m) /
                ((m : ℚ) + (2 : ℚ) ^ Nat.log 2 m)) ^ (2 * k + 1)))) +
            3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)) * 10 ^ 18 / (m : ℚ)⌉ : ℤ)) : ℝ)) / 10 ^ 18
        - (8190 : ℝ) / 10 ^ 18
        - (5 / 10 ^ 12 : ℝ) * (∑ m ∈ Finset.Ico (2 : ℕ) 8192, (1 : ℝ) / (m : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    congr 1
    · congr 1
      · rw [Finset.sum_div]
      · rw [Finset.sum_const]
        simp
        norm_num
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      simp only [div_eq_mul_inv]
      ring
  have hharm := inv_sum_8192_le_w9k3
  have hb : (40524913838182970042 : ℝ) / 10 ^ 18 - 7 / 10 ^ 11 ≤
      (40524913838182970042 : ℝ) / 10 ^ 18 - (8190 : ℝ) / 10 ^ 18
        - (5 / 10 ^ 12 : ℝ) * 13 := by norm_num
  have hbound : (40524913838182970042 : ℝ) / 10 ^ 18 - (8190 : ℝ) / 10 ^ 18
        - (5 / 10 ^ 12 : ℝ) * 13
      ≤ (40524913838182970042 : ℝ) / 10 ^ 18 - (8190 : ℝ) / 10 ^ 18
        - (5 / 10 ^ 12 : ℝ) * (∑ m ∈ Finset.Ico (2 : ℕ) 8192, (1 : ℝ) / (m : ℝ)) := by
    have hnn : (0 : ℝ) ≤ 5 / 10 ^ 12 := by norm_num
    nlinarith
  rw [hsum_eq, hcertR] at hsum
  linarith

private lemma log_div_hasDerivAt_w9k3 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.log y / y) ((1 - Real.log x) / x ^ 2) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hlog := Real.hasDerivAt_log hx0
  have h := hlog.div (hasDerivAt_id x) hx0
  have hfun : (Real.log / id : ℝ → ℝ) = fun y : ℝ => Real.log y / y := rfl
  rw [hfun] at h
  convert h using 1
  simp only [id_eq]
  field_simp [hx0]

private lemma log_div_deriv2_w9k3 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (1 - Real.log y) / y ^ 2) ((2 * Real.log x - 3) / x ^ 3) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have h1 : HasDerivAt (fun y : ℝ => 1 - Real.log y) (-(x⁻¹)) x := by
    have := (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_log hx0)
    convert this using 1; try ring
  have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hdiv := h1.div h2 (pow_ne_zero 2 hx0)
  convert hdiv using 1
  field_simp [hx0]; ring

private lemma log_div_deriv3_w9k3 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (2 * Real.log y - 3) / y ^ 3) ((11 - 6 * Real.log x) / x ^ 4) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have h1 : HasDerivAt (fun y : ℝ => 2 * Real.log y - 3) (2 * x⁻¹) x := by
    have := ((Real.hasDerivAt_log hx0).const_mul 2).sub_const 3
    convert this using 1; try ring
  have h2 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have hdiv := h1.div h2 (pow_ne_zero 3 hx0)
  convert hdiv using 1
  field_simp [hx0]; ring

private lemma f2_antitone_w9k3 :
    AntitoneOn (fun x : ℝ => (2 * Real.log x - 3) / x ^ 3) (Set.Ici (8191 : ℝ)) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (8191 : ℝ))
  · apply continuousOn_of_forall_continuousAt
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) (Set.mem_Ici.mp hx)
    have hc1 : ContinuousAt (fun y : ℝ => 2 * Real.log y - 3) x :=
      (continuousAt_const.mul (Real.continuousAt_log hxpos.ne')).sub continuousAt_const
    have hc2 : ContinuousAt (fun y : ℝ => y ^ 3) x := continuousAt_pow x 3
    exact hc1.div hc2 (pow_ne_zero 3 hxpos.ne')
  · rw [interior_Ici]
    intro x hx
    have hxpos : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    exact (log_div_deriv3_w9k3 x hxpos).hasDerivWithinAt
  · rw [interior_Ici]
    intro x hx
    have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    have hx8 : (8191 : ℝ) ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
    have hlogx : 2 ≤ Real.log x := by
      have h8 : Real.log 8 ≤ Real.log x :=
        Real.log_le_log (by norm_num) (by linarith)
      have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      have hl2 := Real.log_two_gt_d9
      linarith
    have hnum : 11 - 6 * Real.log x ≤ 0 := by linarith
    exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)

private lemma integral_log_div_x_w9k3 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ x in a..b, Real.log x / x = Real.log b ^ 2 / 2 - Real.log a ^ 2 / 2 := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => Real.log y ^ 2 / 2) (Real.log x / x) x := by
    intro x hx
    have hxpos : 0 < x := by
      rw [Set.mem_uIcc] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have hlog := Real.hasDerivAt_log hxpos.ne'
    have hsq := hlog.pow 2
    convert hsq.div_const 2 using 1
    field_simp [hxpos.ne']
    norm_num
    ring
  have hint : IntervalIntegrable (fun x : ℝ => Real.log x / x) volume a b := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div ?_ continuousOn_id ?_
    · refine ContinuousOn.log continuousOn_id ?_
      intro x hx
      rw [Set.mem_uIcc] at hx
      have hxpos : (0 : ℝ) < x := by
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      simpa using hxpos.ne'
    · intro x hx
      rw [Set.mem_uIcc] at hx
      have hxpos : (0 : ℝ) < x := by
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      exact hxpos.ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma midpoint_ineq_w9k3 (m : ℕ) (hm : 8192 ≤ m) :
    (∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), Real.log x / x) ≤
      Real.log (m : ℝ) / (m : ℝ) +
        ((2 * Real.log ((m : ℝ) - 1 / 2) - 3) / ((m : ℝ) - 1 / 2) ^ 3) / 24 := by
  set mr : ℝ := (m : ℝ) with hmr
  have hmr8 : (8192 : ℝ) ≤ mr := by rw [hmr]; exact_mod_cast hm
  have hmr0 : 0 < mr := by linarith
  set a : ℝ := mr - 1 / 2 with ha
  set b : ℝ := mr + 1 / 2 with hb
  have ha0 : 0 < a := by rw [ha]; linarith
  have ha8191 : (8191 : ℝ) ≤ a := by rw [ha]; linarith
  have hb0 : 0 < b := by rw [hb]; linarith
  have hab : a ≤ b := by rw [ha, hb]; linarith
  have hmr_mem : mr ∈ Set.Icc a b := by
    constructor <;> [rw [ha]; rw [hb]] <;> linarith
  set fm : ℝ := Real.log mr / mr with hfm
  set f'm : ℝ := (1 - Real.log mr) / mr ^ 2 with hf'm
  set B : ℝ := (2 * Real.log a - 3) / a ^ 3 with hB
  set H : ℝ → ℝ := fun x =>
    Real.log x / x - fm - f'm * (x - mr) - B / 2 * (x - mr) ^ 2 with hH
  set G : ℝ → ℝ := fun x =>
    (1 - Real.log x) / x ^ 2 - f'm - B * (x - mr) with hG
  have hHderiv : ∀ x ∈ Set.Icc a b, HasDerivAt H (G x) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha0 hx.1
    have h1 := log_div_hasDerivAt_w9k3 x hxpos
    have h2 : HasDerivAt (fun _ : ℝ => fm) 0 x := hasDerivAt_const x fm
    have h3 : HasDerivAt (fun y : ℝ => f'm * (y - mr)) f'm x := by
      have := ((hasDerivAt_id x).sub_const mr).const_mul f'm
      simpa using this
    have h4 : HasDerivAt (fun y : ℝ => B / 2 * (y - mr) ^ 2) (B * (x - mr)) x := by
      have hsub : HasDerivAt (fun y : ℝ => y - mr) 1 x := by
        simpa using (hasDerivAt_id x).sub_const mr
      have hp := (hasDerivAt_pow 2 (x - mr)).comp x hsub
      have hc := hp.const_mul (B / 2)
      convert hc using 1
      · funext y; simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
      · ring
    have hs := ((h1.sub h2).sub h3).sub h4
    convert hs using 1
    · rw [hG]; ring
  have hHmr : H mr = 0 := by
    dsimp [H, fm]; field_simp [hmr0.ne']; ring
  have hGcont : ContinuousOn G (Set.Icc a b) := by
    apply continuousOn_of_forall_continuousAt
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha0 hx.1
    have hc1 : ContinuousAt (fun y : ℝ => (1 - Real.log y) / y ^ 2) x := by
      have hnum : ContinuousAt (fun y : ℝ => 1 - Real.log y) x :=
        continuousAt_const.sub (Real.continuousAt_log hxpos.ne')
      have hden : ContinuousAt (fun y : ℝ => y ^ 2) x := continuousAt_pow x 2
      exact hnum.div hden (pow_ne_zero 2 hxpos.ne')
    have hc2 : ContinuousAt (fun _ : ℝ => f'm) x := continuousAt_const
    have hc3 : ContinuousAt (fun y : ℝ => B * (y - mr)) x :=
      continuousAt_const.mul (continuousAt_id.sub continuousAt_const)
    exact (hc1.sub hc2).sub hc3
  have hGmr : G mr = 0 := by
    dsimp [G, f'm]; field_simp [hmr0.ne']; ring
  have hGanti : AntitoneOn G (Set.Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    · exact hGcont
    · rw [interior_Icc]
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le ha0 (le_of_lt hx.1)
      have hd1 := log_div_deriv2_w9k3 x hxpos
      have hd2 : HasDerivAt (fun _ : ℝ => f'm) 0 x := hasDerivAt_const x f'm
      have hd3 : HasDerivAt (fun y : ℝ => B * (y - mr)) B x := by
        have := ((hasDerivAt_id x).sub_const mr).const_mul B
        simpa using this
      have hd := (hd1.sub hd2).sub hd3
      have hd' : HasDerivAt G ((2 * Real.log x - 3) / x ^ 3 - B) x := by
        have hfun : (fun y : ℝ => (1 - Real.log y) / y ^ 2 - f'm - B * (y - mr)) =
            (((fun y : ℝ => (1 - Real.log y) / y ^ 2) - fun _ : ℝ => f'm) -
            fun y : ℝ => B * (y - mr)) := by
          funext y; simp [Pi.sub_def]
        rw [hG, hfun]
        simpa using hd
      exact hd'.hasDerivWithinAt
    · rw [interior_Icc]
      intro x hx
      have hxa : a ≤ x := le_of_lt hx.1
      have hxa8191 : (8191 : ℝ) ≤ x := le_trans ha8191 hxa
      have hf2 := f2_antitone_w9k3 (Set.mem_Ici.mpr ha8191)
        (Set.mem_Ici.mpr hxa8191) hxa
      have hBdef : B = (2 * Real.log a - 3) / a ^ 3 := rfl
      linarith
  have hH_nonpos : ∀ x ∈ Set.Icc a b, H x ≤ 0 := by
    intro x hx
    have hsub : Set.uIcc mr x ⊆ Set.Icc a b := by
      intro t ht
      rw [Set.mem_uIcc] at ht
      constructor
      · rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          linarith [hx.1, hx.2, hmr_mem.1, hmr_mem.2]
      · rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          linarith [hx.1, hx.2, hmr_mem.1, hmr_mem.2]
    have hintG : IntervalIntegrable G volume mr x :=
      (hGcont.mono hsub).intervalIntegrable
    have hFTC : H x = ∫ t in mr..x, G t := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hHderiv t (hsub ht)) hintG
      rw [hHmr, sub_zero] at h
      exact h.symm
    rw [hFTC]
    rcases le_total x mr with hxm | hmx
    · have hnonneg : ∀ t ∈ Set.Icc x mr, 0 ≤ G t := by
        intro t ht
        have htmem : t ∈ Set.Icc a b := ⟨le_trans hx.1 ht.1, le_trans ht.2 hmr_mem.2⟩
        have hle := hGanti htmem hmr_mem ht.2
        rw [hGmr] at hle
        exact hle
      have h0 : 0 ≤ ∫ t in x..mr, G t :=
        intervalIntegral.integral_nonneg hxm hnonneg
      rw [intervalIntegral.integral_symm x mr]
      linarith
    · have hnonpos : ∀ t ∈ Set.Icc mr x, G t ≤ 0 := by
        intro t ht
        have htmem : t ∈ Set.Icc a b := ⟨le_trans hmr_mem.1 ht.1, le_trans ht.2 hx.2⟩
        have hle := hGanti hmr_mem htmem ht.1
        rw [hGmr] at hle
        exact hle
      have hnegnonneg : ∀ t ∈ Set.Icc mr x, 0 ≤ -G t := fun t ht =>
        by linarith [hnonpos t ht]
      have h0 : 0 ≤ ∫ t in mr..x, (-G t) :=
        intervalIntegral.integral_nonneg hmx hnegnonneg
      rw [intervalIntegral.integral_neg] at h0
      linarith
  have hHcont : ContinuousOn H (Set.Icc a b) := by
    apply continuousOn_of_forall_continuousAt
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha0 hx.1
    have hc1 : ContinuousAt (fun y : ℝ => Real.log y / y) x :=
      (Real.continuousAt_log hxpos.ne').div continuousAt_id hxpos.ne'
    have hc2 : ContinuousAt (fun _ : ℝ => fm) x := continuousAt_const
    have hc3 : ContinuousAt (fun y : ℝ => f'm * (y - mr)) x :=
      continuousAt_const.mul (continuousAt_id.sub continuousAt_const)
    have hc4 : ContinuousAt (fun y : ℝ => B / 2 * (y - mr) ^ 2) x := by
      have hsub : ContinuousAt (fun y : ℝ => y - mr) x :=
        continuousAt_id.sub continuousAt_const
      exact continuousAt_const.mul (hsub.pow 2)
    exact ((hc1.sub hc2).sub hc3).sub hc4
  have hintF : IntervalIntegrable (fun x : ℝ => Real.log x / x) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_of_forall_continuousAt
    intro x hx
    have hxab : a ≤ x := by
      rw [Set.uIcc_of_le hab] at hx; exact hx.1
    have hxpos : 0 < x := lt_of_lt_of_le ha0 hxab
    exact (Real.continuousAt_log hxpos.ne').div continuousAt_id hxpos.ne'
  have hint_c : IntervalIntegrable (fun _ : ℝ => fm) volume a b := intervalIntegrable_const
  have hint_lin : IntervalIntegrable (fun x : ℝ => f'm * (x - mr)) volume a b := by
    apply Continuous.intervalIntegrable; fun_prop
  have hint_sq : IntervalIntegrable (fun x : ℝ => B / 2 * (x - mr) ^ 2) volume a b := by
    apply Continuous.intervalIntegrable; fun_prop
  have hintH_eq : (∫ x in a..b, H x) =
      (∫ x in a..b, Real.log x / x) - fm * (b - a)
        - f'm * (∫ x in a..b, (x - mr))
        - B / 2 * (∫ x in a..b, (x - mr) ^ 2) := by
    have hfun : H = fun x : ℝ =>
        ((Real.log x / x - fm) - f'm * (x - mr)) - B / 2 * (x - mr) ^ 2 := by
      funext x; simp [hH]
    rw [hfun]
    have hi1 : IntervalIntegrable (fun x : ℝ => Real.log x / x - fm) volume a b :=
      hintF.sub hint_c
    have hi2 : IntervalIntegrable (fun x : ℝ =>
        (Real.log x / x - fm) - f'm * (x - mr)) volume a b := hi1.sub hint_lin
    rw [intervalIntegral.integral_sub hi2 hint_sq]
    rw [intervalIntegral.integral_sub hi1 hint_lin]
    rw [intervalIntegral.integral_sub hintF hint_c]
    simp only [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
    ring
  have hint_lin_val : (∫ x in a..b, (x - mr)) = 0 := by
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun y : ℝ => (y - mr) ^ 2 / 2) (x - mr) x := by
      intro x hx
      have hsub : HasDerivAt (fun y : ℝ => y - mr) 1 x := by
        simpa using (hasDerivAt_id x).sub_const mr
      have hp := (hasDerivAt_pow 2 (x - mr)).comp x hsub
      convert hp.div_const 2 using 1
      · funext y; simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
      · ring
    have hint : IntervalIntegrable (fun x : ℝ => x - mr) volume a b := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hae : a - mr = -1 / 2 := by rw [ha]; ring
    have hbe : b - mr = 1 / 2 := by rw [hb]; ring
    rw [hbe, hae]; norm_num
  have hint_sq_val : (∫ x in a..b, (x - mr) ^ 2) = 1 / 12 := by
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun y : ℝ => (y - mr) ^ 3 / 3) ((x - mr) ^ 2) x := by
      intro x hx
      have hsub : HasDerivAt (fun y : ℝ => y - mr) 1 x := by
        simpa using (hasDerivAt_id x).sub_const mr
      have hp := (hasDerivAt_pow 3 (x - mr)).comp x hsub
      convert hp.div_const 3 using 1
      · funext y; simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
      · ring
    have hint : IntervalIntegrable (fun x : ℝ => (x - mr) ^ 2) volume a b := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hae : a - mr = -1 / 2 := by rw [ha]; ring
    have hbe : b - mr = 1 / 2 := by rw [hb]; ring
    rw [hbe, hae]; norm_num
  have hba : b - a = 1 := by rw [ha, hb]; ring
  have hint0 : (∫ x in a..b, (0 : ℝ)) = 0 := by simp
  have hHint : IntervalIntegrable H volume a b := by
    have hcont : ContinuousOn H (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]; exact hHcont
    exact hcont.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hab
    hHint (intervalIntegrable_const) (fun x hx => hH_nonpos x hx)
  rw [hint0, hintH_eq, hint_lin_val, hint_sq_val, hba] at hmono
  have hres : (∫ x in a..b, Real.log x / x) ≤ fm + B / 24 := by
    have hB24 : B / 2 * (1 / 12) = B / 24 := by ring
    linarith
  simpa only [← hB, ← hfm, ← ha, ← hb, ← hmr] using hres

private lemma sum_inv_cube_le_w9k3 :
    (∑ m ∈ Finset.Ico (8192 : ℕ) 100001, (1 : ℝ) / (((m : ℝ) - 1 / 2) ^ 3))
      ≤ 1 / (2 * (8190 : ℝ) ^ 2) := by
  have hstep : ∀ m ∈ Finset.Ico (8192 : ℕ) 100001,
      (1 : ℝ) / (((m : ℝ) - 1 / 2) ^ 3) ≤
        (1 / (2 * (((m : ℝ) - 1) - 1 / 2) ^ 2)) -
          (1 / (2 * (((m : ℝ) - 1 / 2) ^ 2))) := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
    have hm1R : (8192 : ℝ) ≤ m := by exact_mod_cast hm1
    set u : ℝ := (m : ℝ) - 1 / 2 with hu
    have hu0 : 0 < u := by rw [hu]; linarith
    have hv0 : 0 < u - 1 := by rw [hu]; linarith
    have hcalc : (1 : ℝ) / u ^ 3 ≤ 1 / (2 * (u - 1) ^ 2) - 1 / (2 * u ^ 2) := by
      have hdiff : 1 / (2 * (u - 1) ^ 2) - 1 / (2 * u ^ 2) =
          (2 * u - 1) / (2 * (u - 1) ^ 2 * u ^ 2) := by
        field_simp [hu0.ne', hv0.ne']; ring
      rw [hdiff]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiffpoly : (2 * u - 1) * u ^ 3 - 2 * (u - 1) ^ 2 * u ^ 2 =
          u ^ 2 * (3 * u - 2) := by ring
      have h3 : 0 ≤ 3 * u - 2 := by linarith
      have hpos : 0 ≤ u ^ 2 * (3 * u - 2) := mul_nonneg (sq_nonneg u) h3
      linarith [hdiffpoly, hpos]
    have hmeq : ((m : ℝ) - 1) - 1 / 2 = u - 1 := by rw [hu]; ring
    rw [hmeq]
    exact hcalc
  have hsum := Finset.sum_le_sum hstep
  have hLrew : (∑ m ∈ Finset.Ico (8192 : ℕ) 100001, (1 : ℝ) / (((m : ℝ) - 1 / 2) ^ 3)) =
      ∑ k ∈ Finset.range 91809, (1 : ℝ) / ((((8192 + k : ℕ) : ℝ) - 1 / 2) ^ 3) := by
    rw [Finset.sum_Ico_eq_sum_range]
  have hRrew : (∑ m ∈ Finset.Ico (8192 : ℕ) 100001,
        ((1 / (2 * (((m : ℝ) - 1) - 1 / 2) ^ 2)) -
          (1 / (2 * (((m : ℝ) - 1 / 2) ^ 2))))) =
      (1 / (2 * (((8191 : ℝ) - 1 / 2) ^ 2))) -
        (1 / (2 * (((100000 : ℝ) - 1 / 2) ^ 2))) := by
    rw [Finset.sum_Ico_eq_sum_range]
    let f : ℕ → ℝ := fun k => (1 : ℝ) / (2 * ((((8191 + k : ℕ) : ℝ) - 1 / 2) ^ 2))
    have hterm : ∀ k : ℕ,
        ((1 / (2 * (((((8192 + k : ℕ) : ℝ) - 1) - 1 / 2) ^ 2)) -
          (1 / (2 * ((((8192 + k : ℕ) : ℝ) - 1 / 2) ^ 2))))) =
        (f k - f (k + 1)) := by
      intro k
      dsimp [f]
      have harg1 : ((((8192 + k : ℕ) : ℝ) - 1) - 1 / 2) =
          (((8191 + k : ℕ) : ℝ) - 1 / 2) := by push_cast; ring
      have harg2 : ((((8192 + k : ℕ) : ℝ) - 1 / 2)) =
          (((8191 + (k + 1) : ℕ) : ℝ) - 1 / 2) := by push_cast; ring
      rw [harg1, harg2]
    rw [Finset.sum_congr rfl (fun k _ => hterm k)]
    rw [Finset.sum_range_sub' f]
    dsimp [f]
  let T1 : ℝ := ∑ k ∈ Finset.range 91809, (1 : ℝ) / ((((8192 + k : ℕ) : ℝ) - 1 / 2) ^ 3)
  let T2 : ℝ := (1 / (2 * (((8191 : ℝ) - 1 / 2) ^ 2))) -
        (1 / (2 * (((100000 : ℝ) - 1 / 2) ^ 2)))
  have hS1T1 : (∑ m ∈ Finset.Ico (8192 : ℕ) 100001,
      (1 : ℝ) / (((m : ℝ) - 1 / 2) ^ 3)) = T1 := hLrew
  have hS2T2 : (∑ m ∈ Finset.Ico (8192 : ℕ) 100001,
      ((1 / (2 * (((m : ℝ) - 1) - 1 / 2) ^ 2)) -
        (1 / (2 * (((m : ℝ) - 1 / 2) ^ 2))))) = T2 := hRrew
  have hT : T1 ≤ T2 := by
    calc T1 = (∑ m ∈ Finset.Ico (8192 : ℕ) 100001,
        (1 : ℝ) / (((m : ℝ) - 1 / 2) ^ 3)) := hS1T1.symm
      _ ≤ (∑ m ∈ Finset.Ico (8192 : ℕ) 100001,
        ((1 / (2 * (((m : ℝ) - 1) - 1 / 2) ^ 2)) -
          (1 / (2 * (((m : ℝ) - 1 / 2) ^ 2))))) := hsum
      _ = T2 := hS2T2
  have hbound : (1 / (2 * (((8191 : ℝ) - 1 / 2) ^ 2))) ≤ 1 / (2 * (8190 : ℝ) ^ 2) := by
    norm_num
  have htailpos : 0 ≤ 1 / (2 * (((100000 : ℝ) - 1 / 2) ^ 2)) := by positivity
  have hTbound : T2 ≤ 1 / (2 * (8190 : ℝ) ^ 2) := by
    have hsub : T2 ≤ 1 / (2 * (((8191 : ℝ) - 1 / 2) ^ 2)) := by
      dsimp [T2]
      exact sub_le_self _ (by positivity)
    exact hsub.trans hbound
  exact (hS1T1.trans_le hT).trans hTbound

private lemma sum_tail_integral_eq_w9k3 :
    (∑ m ∈ Finset.Ico (8192 : ℕ) 100001,
        ∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), Real.log x / x) =
      ∫ x in ((8192 : ℝ) - 1 / 2)..((100001 : ℝ) - 1 / 2), Real.log x / x := by
  have hint : ∀ k ∈ Set.Ico (8192 : ℕ) 100001,
      IntervalIntegrable (fun x : ℝ => Real.log x / x) volume
        ((k : ℝ) - 1 / 2) (((k + 1 : ℕ) : ℝ) - 1 / 2) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Set.mem_Ico.mp hk
    have hk0 : (0 : ℝ) < (k : ℝ) - 1 / 2 := by
      have : (8192 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_of_forall_continuousAt
    intro x hx
    have hx0 : 0 < x := by
      rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
      linarith [hx.1]
    exact (Real.continuousAt_log hx0.ne').div continuousAt_id hx0.ne'
  have hsummand : ∀ m : ℕ,
      (∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), Real.log x / x) =
      ∫ x in ((m : ℝ) - 1 / 2)..(((m + 1 : ℕ) : ℝ) - 1 / 2), Real.log x / x := by
    intro m
    congr 1
    push_cast
    try ring
  have htele0 := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := fun k : ℕ => (k : ℝ) - 1 / 2)
    (f := fun x : ℝ => Real.log x / x) (μ := volume) (m := 8192) (n := 100001)
    (by norm_num) hint
  calc (∑ m ∈ Finset.Ico (8192 : ℕ) 100001,
        ∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), Real.log x / x)
      = (∑ m ∈ Finset.Ico (8192 : ℕ) 100001,
          ∫ x in ((m : ℝ) - 1 / 2)..(((m + 1 : ℕ) : ℝ) - 1 / 2), Real.log x / x) :=
        Finset.sum_congr rfl (fun m _ => hsummand m)
    _ = ∫ x in ((8192 : ℝ) - 1 / 2)..((100001 : ℝ) - 1 / 2), Real.log x / x := by
        exact htele0

private lemma Lsum_tail_lower_w9k3 :
    (∫ x in ((8192 : ℝ) - 1 / 2)..((100001 : ℝ) - 1 / 2), Real.log x / x)
      - 1 / (2 * (8190 : ℝ) ^ 2) ≤
      ∑ m ∈ Finset.Ico (8192 : ℕ) 100001, Real.log (m : ℝ) / (m : ℝ) := by
  have hmid : ∀ m ∈ Finset.Ico (8192 : ℕ) 100001,
      (∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), Real.log x / x) -
        (((2 * Real.log ((m : ℝ) - 1 / 2) - 3) / ((m : ℝ) - 1 / 2) ^ 3) / 24)
      ≤ Real.log (m : ℝ) / (m : ℝ) := by
    intro m hm
    have h := midpoint_ineq_w9k3 m (Finset.mem_Ico.mp hm).1
    linarith
  have hBle : ∀ m ∈ Finset.Ico (8192 : ℕ) 100001,
      (((2 * Real.log ((m : ℝ) - 1 / 2) - 3) / ((m : ℝ) - 1 / 2) ^ 3) / 24)
      ≤ (1 : ℝ) / (((m : ℝ) - 1 / 2) ^ 3) := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
    have hm1R : (8192 : ℝ) ≤ m := by exact_mod_cast hm1
    have hm2R : (m : ℝ) < 100001 := by exact_mod_cast hm2
    have hu : (0 : ℝ) < (m : ℝ) - 1 / 2 := by linarith
    have hlog : Real.log ((m : ℝ) - 1 / 2) ≤ 12 := by
      have hm2le : (m : ℝ) ≤ 100000 := by exact_mod_cast (by omega : m ≤ 100000)
      have hlt : (m : ℝ) - 1 / 2 ≤ 100000 := by linarith
      have hle : Real.log ((m : ℝ) - 1 / 2) ≤ Real.log (100000 : ℝ) :=
        Real.log_le_log hu hlt
      have h12 : Real.log (100000 : ℝ) ≤ 12 := by
        have h := log_le_hi_k7q2 100000 12 (by norm_num)
        let q : ℚ := (Nat.log 2 100000 : ℚ) * (6931471805599454 / 10 ^ 16) +
          (∑ k ∈ Finset.range 12, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
            ((((100000 : ℚ) - (2 : ℚ) ^ Nat.log 2 100000) /
              ((100000 : ℚ) + (2 : ℚ) ^ Nat.log 2 100000)) ^ (2 * k + 1))) +
          3 * (1 / 3 : ℚ) ^ (2 * 12 + 1)
        have hR : Real.log 100000 ≤ (q : ℝ) := by simpa [q] using h
        have hqQ : q ≤ 12 := by dsimp [q]; norm_num [Finset.sum_range_succ]
        exact hR.trans (by exact_mod_cast hqQ)
      linarith
    have hnum : (2 * Real.log ((m : ℝ) - 1 / 2) - 3) ≤ 24 := by linarith
    have hrew : (((2 * Real.log ((m : ℝ) - 1 / 2) - 3) / ((m : ℝ) - 1 / 2) ^ 3) / 24)
        = ((2 * Real.log ((m : ℝ) - 1 / 2) - 3) / 24) * (1 / ((m : ℝ) - 1 / 2) ^ 3) := by
      field_simp [hu.ne']; try ring
    rw [hrew]
    have hnn : (0 : ℝ) ≤ 1 / ((m : ℝ) - 1 / 2) ^ 3 := by positivity
    have hratio : (2 * Real.log ((m : ℝ) - 1 / 2) - 3) / 24 ≤ 1 := by linarith
    calc ((2 * Real.log ((m : ℝ) - 1 / 2) - 3) / 24) *
          (1 / ((m : ℝ) - 1 / 2) ^ 3)
        ≤ 1 * (1 / ((m : ℝ) - 1 / 2) ^ 3) :=
          mul_le_mul_of_nonneg_right hratio hnn
      _ = (1 : ℝ) / ((m : ℝ) - 1 / 2) ^ 3 := by ring
  have hsum := Finset.sum_le_sum hmid
  have hsumB := Finset.sum_le_sum hBle
  have hcorr := sum_inv_cube_le_w9k3
  have hsum_sub : (∑ m ∈ Finset.Ico (8192 : ℕ) 100001,
        ((∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), Real.log x / x) -
          (((2 * Real.log ((m : ℝ) - 1 / 2) - 3) / ((m : ℝ) - 1 / 2) ^ 3) / 24))) =
      (∑ m ∈ Finset.Ico (8192 : ℕ) 100001,
        ∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), Real.log x / x) -
      (∑ m ∈ Finset.Ico (8192 : ℕ) 100001,
        (((2 * Real.log ((m : ℝ) - 1 / 2) - 3) / ((m : ℝ) - 1 / 2) ^ 3) / 24)) :=
    by rw [Finset.sum_sub_distrib]
  have hsum' : (∑ m ∈ Finset.Ico (8192 : ℕ) 100001,
        ∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), Real.log x / x) -
      (∑ m ∈ Finset.Ico (8192 : ℕ) 100001,
        (((2 * Real.log ((m : ℝ) - 1 / 2) - 3) / ((m : ℝ) - 1 / 2) ^ 3) / 24))
      ≤ ∑ m ∈ Finset.Ico (8192 : ℕ) 100001, Real.log (m : ℝ) / (m : ℝ) := by
    calc _ = (∑ m ∈ Finset.Ico (8192 : ℕ) 100001,
        ((∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), Real.log x / x) -
          (((2 * Real.log ((m : ℝ) - 1 / 2) - 3) / ((m : ℝ) - 1 / 2) ^ 3) / 24))) :=
        hsum_sub.symm
      _ ≤ _ := hsum
  have hIeq := sum_tail_integral_eq_w9k3
  have hsumBcorr : (∑ m ∈ Finset.Ico (8192 : ℕ) 100001,
      (((2 * Real.log ((m : ℝ) - 1 / 2) - 3) / ((m : ℝ) - 1 / 2) ^ 3) / 24))
      ≤ 1 / (2 * (8190 : ℝ) ^ 2) := hsumB.trans hcorr
  calc (∫ x in ((8192 : ℝ) - 1 / 2)..((100001 : ℝ) - 1 / 2), Real.log x / x)
        - 1 / (2 * (8190 : ℝ) ^ 2)
      = (∑ m ∈ Finset.Ico (8192 : ℕ) 100001,
          ∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), Real.log x / x)
          - 1 / (2 * (8190 : ℝ) ^ 2) := by rw [hIeq]
    _ ≤ (∑ m ∈ Finset.Ico (8192 : ℕ) 100001,
          ∫ x in ((m : ℝ) - 1 / 2)..((m : ℝ) + 1 / 2), Real.log x / x)
          - (∑ m ∈ Finset.Ico (8192 : ℕ) 100001,
            (((2 * Real.log ((m : ℝ) - 1 / 2) - 3) / ((m : ℝ) - 1 / 2) ^ 3) / 24)) :=
          sub_le_sub_left hsumBcorr _
    _ ≤ ∑ m ∈ Finset.Ico (8192 : ℕ) 100001, Real.log (m : ℝ) / (m : ℝ) := hsum'

private lemma log100000_bounds_w9k3 :
    (11512925464970 : ℝ) / 10 ^ 12 ≤ Real.log (100000 : ℝ) ∧
      Real.log (100000 : ℝ) ≤ (11512925464971 : ℝ) / 10 ^ 12 := by
  constructor
  · have h := log_lo_le_k7q2 100000 14 (by norm_num)
    let q : ℚ := (Nat.log 2 100000 : ℚ) * (6931471805599453 / 10 ^ 16) +
      (∑ k ∈ Finset.range 14, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
        ((((100000 : ℚ) - (2 : ℚ) ^ Nat.log 2 100000) /
          ((100000 : ℚ) + (2 : ℚ) ^ Nat.log 2 100000)) ^ (2 * k + 1)))
    have hR : (q : ℝ) ≤ Real.log 100000 := by simpa [q] using h
    have hqQ : (11512925464970 : ℚ) / 10 ^ 12 ≤ q := by
      dsimp [q]; norm_num [Finset.sum_range_succ]
    have hqR : (11512925464970 : ℝ) / 10 ^ 12 ≤ (q : ℝ) := by
      have : (((11512925464970 : ℚ) / 10 ^ 12 : ℚ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqQ
      simpa using this
    linarith
  · have h := log_le_hi_k7q2 100000 14 (by norm_num)
    let q : ℚ := (Nat.log 2 100000 : ℚ) * (6931471805599454 / 10 ^ 16) +
      (∑ k ∈ Finset.range 14, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
        ((((100000 : ℚ) - (2 : ℚ) ^ Nat.log 2 100000) /
          ((100000 : ℚ) + (2 : ℚ) ^ Nat.log 2 100000)) ^ (2 * k + 1))) +
      3 * (1 / 3 : ℚ) ^ (2 * 14 + 1)
    have hR : Real.log 100000 ≤ (q : ℝ) := by simpa [q] using h
    have hqQ : q ≤ (11512925464971 : ℚ) / 10 ^ 12 := by
      dsimp [q]; norm_num [Finset.sum_range_succ]
    have hqR : (q : ℝ) ≤ (11512925464971 : ℝ) / 10 ^ 12 := by
      have : (q : ℝ) ≤ (((11512925464971 : ℚ) / 10 ^ 12 : ℚ) : ℝ) := by exact_mod_cast hqQ
      simpa using this
    linarith

private lemma Lsum_100000_lower_w9k3 :
    ((40524913838182970042 : ℝ) / 10 ^ 18) - 7 / 10 ^ 11
      + ((1151293046495 : ℝ) / 10 ^ 11) ^ 2 / 2 - ((901085231027 : ℝ) / 10 ^ 11) ^ 2 / 2
      - 1 / (2 * (8190 : ℝ) ^ 2)
      ≤ Lsum 100000 := by
  have hsplit : Lsum 100000 = (∑ m ∈ Finset.Ico (2 : ℕ) 8192, Real.log (m : ℝ) / (m : ℝ)) +
      (∑ m ∈ Finset.Ico (8192 : ℕ) 100001, Real.log (m : ℝ) / (m : ℝ)) := by
    unfold Lsum
    have hI : (Finset.Icc 1 100000 : Finset ℕ) = insert 1 (Finset.Icc (2 : ℕ) 100000) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp)]
    simp
    have hIcc : (Finset.Icc (2 : ℕ) 100000 : Finset ℕ) = Finset.Ico (2 : ℕ) 100001 := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc]
    rw [← Finset.Ico_union_Ico_eq_Ico (by norm_num : (2 : ℕ) ≤ 8192)
      (by norm_num : (8192 : ℕ) ≤ 100001)]
    rw [Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 2 8192 100001)]
  have hIntval : (∫ x in ((8192 : ℝ) - 1 / 2)..((100001 : ℝ) - 1 / 2),
      Real.log x / x) =
      (Real.log ((200001 : ℝ) / 2)) ^ 2 / 2 - (Real.log ((16383 : ℝ) / 2)) ^ 2 / 2 := by
    rw [integral_log_div_x_w9k3 _ _ (by norm_num) (by norm_num)]
    have ea : ((8192 : ℝ) - 1 / 2) = (16383 : ℝ) / 2 := by norm_num
    have eb : ((100001 : ℝ) - 1 / 2) = (200001 : ℝ) / 2 := by norm_num
    rw [ea, eb]
  have hLb : (1151293046495 : ℝ) / 10 ^ 11 ≤ Real.log ((200001 : ℝ) / 2) := by
    have hlogeq : Real.log ((200001 : ℝ) / 2) = Real.log (200001 : ℝ) - Real.log 2 := by
      rw [show ((200001 : ℝ) / 2) = (200001 : ℝ) / (2 : ℝ) by norm_num,
        Real.log_div (by norm_num) (by norm_num)]
    rw [hlogeq]
    have hlo := log_lo_le_k7q2 200001 14 (by norm_num)
    let q : ℚ := (Nat.log 2 200001 : ℚ) * (6931471805599453 / 10 ^ 16) +
      (∑ k ∈ Finset.range 14, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
        ((((200001 : ℚ) - (2 : ℚ) ^ Nat.log 2 200001) /
          ((200001 : ℚ) + (2 : ℚ) ^ Nat.log 2 200001)) ^ (2 * k + 1)))
    have hloR : (q : ℝ) ≤ Real.log (200001 : ℝ) := by simpa [q] using hlo
    have hqQ : (1151293046495 : ℚ) / 10 ^ 11 + (6931471805599454 / 10 ^ 16) ≤ q := by
      dsimp [q]; norm_num [Finset.sum_range_succ]
    have hqR : (1151293046495 : ℝ) / 10 ^ 11 + (6931471805599454 : ℝ) / 10 ^ 16 ≤ (q : ℝ) := by
      have hcast : ((((1151293046495 : ℚ) / 10 ^ 11) + (6931471805599454 / 10 ^ 16) : ℚ) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast hqQ
      have heq : ((((1151293046495 : ℚ) / 10 ^ 11) + (6931471805599454 / 10 ^ 16) : ℚ) : ℝ) =
          (1151293046495 : ℝ) / 10 ^ 11 + (6931471805599454 : ℝ) / 10 ^ 16 := by
        push_cast; ring
      linarith
    have hL2 := log_two_bounds16_k7q2.2
    linarith
  have hLa : Real.log ((16383 : ℝ) / 2) ≤ (901085231027 : ℝ) / 10 ^ 11 := by
    have hlogeq : Real.log ((16383 : ℝ) / 2) = Real.log (16383 : ℝ) - Real.log 2 := by
      rw [show ((16383 : ℝ) / 2) = (16383 : ℝ) / (2 : ℝ) by norm_num,
        Real.log_div (by norm_num) (by norm_num)]
    rw [hlogeq]
    have hhi := log_le_hi_k7q2 16383 14 (by norm_num)
    let q : ℚ := (Nat.log 2 16383 : ℚ) * (6931471805599454 / 10 ^ 16) +
      (∑ k ∈ Finset.range 14, (2 : ℚ) * (1 / (2 * (k : ℚ) + 1)) *
        ((((16383 : ℚ) - (2 : ℚ) ^ Nat.log 2 16383) /
          ((16383 : ℚ) + (2 : ℚ) ^ Nat.log 2 16383)) ^ (2 * k + 1))) +
      3 * (1 / 3 : ℚ) ^ (2 * 14 + 1)
    have hhiR : Real.log (16383 : ℝ) ≤ (q : ℝ) := by simpa [q] using hhi
    have hqQ : q ≤ (901085231027 : ℚ) / 10 ^ 11 + (6931471805599453 / 10 ^ 16) := by
      dsimp [q]; norm_num [Finset.sum_range_succ]
    have hqR : (q : ℝ) ≤ (901085231027 : ℝ) / 10 ^ 11 + (6931471805599453 : ℝ) / 10 ^ 16 := by
      have hcast : (q : ℝ) ≤ ((((901085231027 : ℚ) / 10 ^ 11) + (6931471805599453 / 10 ^ 16) : ℚ) : ℝ) := by
        exact_mod_cast hqQ
      have heq : ((((901085231027 : ℚ) / 10 ^ 11) + (6931471805599453 / 10 ^ 16) : ℚ) : ℝ) =
          (901085231027 : ℝ) / 10 ^ 11 + (6931471805599453 : ℝ) / 10 ^ 16 := by
        push_cast; ring
      linarith
    have hL2 := log_two_bounds16_k7q2.1
    linarith
  have hLbpos : (0 : ℝ) ≤ Real.log ((200001 : ℝ) / 2) := by
    have hpos : (0 : ℝ) < (1151293046495 : ℝ) / 10 ^ 11 := by norm_num
    linarith
  have hLapos : (0 : ℝ) ≤ Real.log ((16383 : ℝ) / 2) := by
    apply Real.log_nonneg
    norm_num
  have hsq1 : ((1151293046495 : ℝ) / 10 ^ 11) ^ 2 ≤
      (Real.log ((200001 : ℝ) / 2)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hLb 2
  have hsq2 : (Real.log ((16383 : ℝ) / 2)) ^ 2 ≤ ((901085231027 : ℝ) / 10 ^ 11) ^ 2 :=
    pow_le_pow_left₀ hLapos hLa 2
  have hInt_lower : ((1151293046495 : ℝ) / 10 ^ 11) ^ 2 / 2 -
      ((901085231027 : ℝ) / 10 ^ 11) ^ 2 / 2 ≤
      ∫ x in ((8192 : ℝ) - 1 / 2)..((100001 : ℝ) - 1 / 2), Real.log x / x := by
    rw [hIntval]; linarith
  have hpref := Lsum_prefix_lower_w9k3
  have htail := Lsum_tail_lower_w9k3
  have htail2 : ((1151293046495 : ℝ) / 10 ^ 11) ^ 2 / 2 -
      ((901085231027 : ℝ) / 10 ^ 11) ^ 2 / 2 - 1 / (2 * (8190 : ℝ) ^ 2) ≤
      ∑ m ∈ Finset.Ico (8192 : ℕ) 100001, Real.log (m : ℝ) / (m : ℝ) := by
    have hsub := sub_le_sub_right hInt_lower (1 / (2 * (8190 : ℝ) ^ 2))
    exact hsub.trans htail
  have hsum2 := add_le_add hpref htail2
  rw [hsplit]
  have hgoal_eq : ((40524913838182970042 : ℝ) / 10 ^ 18) - 7 / 10 ^ 11
      + ((1151293046495 : ℝ) / 10 ^ 11) ^ 2 / 2 - ((901085231027 : ℝ) / 10 ^ 11) ^ 2 / 2
      - 1 / (2 * (8190 : ℝ) ^ 2)
      = (((40524913838182970042 : ℝ) / 10 ^ 18) - 7 / 10 ^ 11) +
        (((1151293046495 : ℝ) / 10 ^ 11) ^ 2 / 2 -
          ((901085231027 : ℝ) / 10 ^ 11) ^ 2 / 2 - 1 / (2 * (8190 : ℝ) ^ 2)) := by ring
  rw [hgoal_eq]
  exact hsum2

private lemma cseq_100000_lower_w9k3 :
    (-72815859 / 1000000000 : ℝ) ≤ cseq 100000 := by
  have hL := Lsum_100000_lower_w9k3
  have hlog := log100000_bounds_w9k3
  have hlogpos : (0 : ℝ) ≤ Real.log (100000 : ℝ) := by linarith [hlog.1]
  have hsq : Real.log (100000 : ℝ) ^ 2 / 2 ≤
      ((11512925464971 : ℝ) / 10 ^ 12) ^ 2 / 2 := by
    have hsqle : Real.log (100000 : ℝ) ^ 2 ≤
        ((11512925464971 : ℝ) / 10 ^ 12) ^ 2 :=
      pow_le_pow_left₀ hlogpos hlog.2 2
    linarith
  have hdiv : Real.log (100000 : ℝ) / (2 * (100000 : ℝ)) ≤
      ((11512925464971 : ℝ) / 10 ^ 12) / (2 * (100000 : ℝ)) := by
    apply div_le_div_of_nonneg_right hlog.2 (by norm_num)
  have hrat : (-72815859 / 1000000000 : ℝ) ≤
      ((40524913838182970042 : ℝ) / 10 ^ 18) - 7 / 10 ^ 11
        + ((1151293046495 : ℝ) / 10 ^ 11) ^ 2 / 2 - ((901085231027 : ℝ) / 10 ^ 11) ^ 2 / 2
        - 1 / (2 * (8190 : ℝ) ^ 2)
        - ((11512925464971 : ℝ) / 10 ^ 12) ^ 2 / 2
        - ((11512925464971 : ℝ) / 10 ^ 12) / (2 * (100000 : ℝ)) := by norm_num
  unfold cseq
  linarith

theorem not_leaf_stieltjes1_upper : ¬ (type_of% @leaf_stieltjes1_upper) := by
  intro h
  have hc := cseq_100000_lower_w9k3
  have hT := stieltjes_ge_cseq_sub_T_w9k3 100000 (by norm_num)
  have hlog := log100000_bounds_w9k3
  have hlog12 : Real.log (100000 : ℝ) ≤ 12 := by linarith [hlog.2]
  have hTle : (Real.log (100000 : ℝ) + 4) / (8 * (100000 : ℝ) ^ 2) ≤
      (16 : ℝ) / (8 * (100000 : ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have hTle2 : (16 : ℝ) / (8 * (100000 : ℝ) ^ 2) = 2 / 10 ^ 10 := by norm_num
  rw [hTle2] at hTle
  have hge : (-7281586 / 100000000 : ℝ) < stieltjes1 := by
    have hcalc : (-7281586 / 100000000 : ℝ) <
        (-72815859 / 1000000000 : ℝ) - 2 / 10 ^ 10 := by norm_num
    linarith
  linarith

end

end LeanLab.RieselVaughan1983.S143SplitLemma3