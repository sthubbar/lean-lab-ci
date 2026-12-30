import LeanLab.HeathBrownPuchta.Decomp130C2
import LeanLab.AlmostPrimes.Decomp1528b

/-!
Split leaves for the totient-ratio estimate `liu_liu_wang215`.
The prime factors of `mprod n` are separated at `n + 1` into the small
odd primes and the large prime factors, and the two products are bounded
separately.
-/

namespace LeanLab.HeathBrownPuchta.Decomp130

/-- LEAF. Factor the totient ratio as the product of `p / (p - 1)` over the
prime factors of `mprod n`. -/
theorem liu_liu_wang215_phi_factor_x7q2k (n : ℕ) :
    (LeanLab.HeathBrownPuchta.SReduction.mprod n : ℝ) /
        (Nat.totient (LeanLab.HeathBrownPuchta.SReduction.mprod n) : ℝ) =
      ∏ p ∈ (LeanLab.HeathBrownPuchta.SReduction.mprod n).primeFactors,
        (p : ℝ) / ((p : ℝ) - 1) := by
  set m := LeanLab.HeathBrownPuchta.SReduction.mprod n with hm
  have hm0 : m ≠ 0 := LeanLab.HeathBrownPuchta.SReduction.mprod_ne_zero n
  have hodd : ¬ 2 ∣ m := LeanLab.HeathBrownPuchta.SReduction.mprod_odd n
  have htot : (Nat.totient m : ℝ) = m * ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors m)
    push_cast at this
    exact this
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  have hpf3 : ∀ p ∈ m.primeFactors, (3 : ℝ) ≤ p := fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      intro h
      exact hodd (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have h2 := hpr.two_le
    exact_mod_cast (show 3 ≤ p by omega)
  rw [htot]
  have hquot : (m : ℝ) / (m * ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹)) =
      ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [div_mul_cancel_left₀ hmR, Finset.prod_inv_distrib]
  rw [hquot]
  refine Finset.prod_congr rfl fun p hp => ?_
  have h3 := hpf3 p hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h1 : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / p := by field_simp
  rw [h1, inv_div]


private lemma log_ge_two_terms_z8m3v (x : ℝ) (hx : 1 ≤ x) :
    2 * (((x - 1) / (x + 1)) + ((x - 1) / (x + 1)) ^ 3 / 3) ≤ Real.log x := by
  let f : ℝ → ℝ := fun t => Real.log t -
    2 * (((t - 1) / (t + 1)) + ((t - 1) / (t + 1)) ^ 3 / 3)
  have hderiv : ∀ t : ℝ, 1 ≤ t →
      HasDerivAt f ((t - 1) ^ 4 / (t * (t + 1) ^ 4)) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := by linarith
    have ht1 : t + 1 ≠ 0 := by linarith
    have hq : HasDerivAt (fun u : ℝ => (u - 1) / (u + 1)) (2 / (t + 1) ^ 2) t := by
      have h1 : HasDerivAt (fun u : ℝ => u - 1) 1 t := by
        simpa using (hasDerivAt_id t).sub_const (1 : ℝ)
      have h2 : HasDerivAt (fun u : ℝ => u + 1) 1 t := by
        simpa using (hasDerivAt_id t).add_const (1 : ℝ)
      have := h1.div h2 ht1
      convert this using 1
      field_simp [ht1]
      ring
    have hlog : HasDerivAt (fun u : ℝ => Real.log u) t⁻¹ t :=
      Real.hasDerivAt_log ht0.ne'
    have h3 : HasDerivAt (fun u : ℝ => ((u - 1) / (u + 1)) ^ 3 / 3)
        ((((t - 1) / (t + 1)) ^ 2) * (2 / (t + 1) ^ 2)) t := by
      have := (hq.pow 3).div_const (3 : ℝ)
      convert this using 1
      ring
    have h4 := hlog.sub ((hq.add h3).const_mul (2 : ℝ))
    convert h4 using 1
    field_simp [ht0.ne', ht1]
    ring
  have hcont : ContinuousOn f (Set.Ici (1 : ℝ)) := by
    dsimp only [f]
    have hlogcont : ContinuousOn (fun t : ℝ => Real.log t) (Set.Ici (1 : ℝ)) :=
      continuousOn_id.log (fun t ht => ne_of_gt (show (0 : ℝ) < t by
        have := Set.mem_Ici.mp ht; linarith))
    have hrat : ContinuousOn (fun t : ℝ =>
        2 * (((t - 1) / (t + 1)) + ((t - 1) / (t + 1)) ^ 3 / 3)) (Set.Ici (1 : ℝ)) := by
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.add
      · apply ContinuousOn.div (by fun_prop) (by fun_prop)
        intro t ht; have := Set.mem_Ici.mp ht; linarith
      · apply ContinuousOn.div
        · apply ContinuousOn.pow
          apply ContinuousOn.div (by fun_prop) (by fun_prop)
          intro t ht; have := Set.mem_Ici.mp ht; linarith
        · fun_prop
        · intro t ht; norm_num
    exact hlogcont.sub hrat
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ici (1 : ℝ))) := by
    intro t ht
    have ht1 : 1 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    exact (hderiv t ht1).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ t ∈ interior (Set.Ici (1 : ℝ)), 0 ≤ deriv f t := by
    intro t ht
    have ht1 : 1 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    rw [(hderiv t ht1).deriv]
    have ht0 : (0 : ℝ) < t := by linarith
    positivity
  have hmono : MonotoneOn f (Set.Ici (1 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (1 : ℝ)) hcont hdiff hnonneg
  have hf1 : f 1 = 0 := by simp [f]
  have hle := hmono (by simp : (1 : ℝ) ∈ Set.Ici (1 : ℝ)) hx hx
  rw [hf1] at hle
  dsimp only [f] at hle
  linarith

private lemma gamma_gt_z8m3v : (573 / 1000 : ℝ) < Real.eulerMascheroniConstant := by
  have hH : (54253 / 10000 : ℚ) ≤ harmonic 127 := by
    simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hHR : (54253 / 10000 : ℝ) ≤ (harmonic 127 : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hH
    push_cast at this
    exact this
  have h1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 127
  have hl : Real.log ((127 : ℕ) + 1) = 7 * Real.log 2 := by
    rw [show ((127 : ℕ) : ℝ) + 1 = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
  unfold Real.eulerMascheroniSeq at h1
  rw [hl] at h1
  have h2 := Real.log_two_lt_d9
  norm_num at h2
  linarith

private lemma exp_gamma_gt_177_z8m3v :
    (177 / 100 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant := by
  have h := Real.sum_le_exp_of_nonneg (x := (573 / 1000 : ℝ)) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  have hs : (177 / 100 : ℝ) ≤
      ∑ m ∈ Finset.range 8, (573 / 1000 : ℝ) ^ m / (m.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have he := Real.exp_le_exp.2 gamma_gt_z8m3v.le
  linarith

private lemma log_four_thirds_le_z8m3v : Real.log (4 / 3 : ℝ) ≤ 2877 / 10000 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1 / 4 : ℝ)) (by norm_num) 8
  rw [abs_le] at h
  have hS : (∑ i ∈ Finset.range 8, (1 / 4 : ℝ) ^ (i + 1) / (i + 1)) =
      5278979 / 18350080 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hlog : Real.log ((1 / 4 : ℝ) - 1) = Real.log (3 / 4) := by norm_num
  -- the theorem is stated with log (1 - x)
  have hx : (1 : ℝ) - (1 / 4 : ℝ) = 3 / 4 := by norm_num
  rw [hx] at h
  have h34 : Real.log (3 / 4 : ℝ) = - Real.log (4 / 3 : ℝ) := by
    rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [h34, hS] at h
  norm_num at h ⊢
  linarith

private lemma log9_ge_z8m3v : (2197 / 1000 : ℝ) ≤ Real.log 9 := by
  have h3 := Real.log_three_gt_d9
  have h : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith

private lemma log18_ge_z8m3v : (2890 / 1000 : ℝ) ≤ Real.log 18 := by
  have h2 := Real.log_two_gt_d9
  have h9 := log9_ge_z8m3v
  have h : Real.log (18 : ℝ) = Real.log 2 + Real.log 9 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith

private lemma log58_ge_z8m3v : (4059 / 1000 : ℝ) ≤ Real.log 58 := by
  have h2 := Real.log_two_gt_d9
  have h := log_ge_two_terms_z8m3v (x := (29 / 16 : ℝ)) (by norm_num)
  have hlog : Real.log (58 : ℝ) = 5 * Real.log 2 + Real.log (29 / 16) := by
    have e : (58 : ℝ) = 2 ^ 5 * (29 / 16) := by norm_num
    rw [e, Real.log_mul (by positivity) (by norm_num), Real.log_pow]; norm_num
  have hrat : (5938 / 10000 : ℝ) ≤ 2 * ((((29 / 16 : ℝ) - 1) / ((29 / 16 : ℝ) + 1)) +
      (((29 / 16 : ℝ) - 1) / ((29 / 16 : ℝ) + 1)) ^ 3 / 3) := by norm_num
  linarith

private lemma log276_ge_z8m3v : (5620 / 1000 : ℝ) ≤ Real.log 276 := by
  have h2 := Real.log_two_gt_d9
  have h := log_ge_two_terms_z8m3v (x := (69 / 64 : ℝ)) (by norm_num)
  have hlog : Real.log (276 : ℝ) = 8 * Real.log 2 + Real.log (69 / 64) := by
    have e : (276 : ℝ) = 2 ^ 8 * (69 / 64) := by norm_num
    rw [e, Real.log_mul (by positivity) (by norm_num), Real.log_pow]; norm_num
  have hrat : (752 / 10000 : ℝ) ≤ 2 * ((((69 / 64 : ℝ) - 1) / ((69 / 64 : ℝ) + 1)) +
      (((69 / 64 : ℝ) - 1) / ((69 / 64 : ℝ) + 1)) ^ 3 / 3) := by norm_num
  linarith

private lemma loglog9_ge_z8m3v : (783 / 1000 : ℝ) ≤ Real.log (Real.log 9) := by
  have hlog := log9_ge_z8m3v
  have hmono : Real.log (2197 / 1000 : ℝ) ≤ Real.log (Real.log 9) :=
    Real.log_le_log (by norm_num) hlog
  have ht := log_ge_two_terms_z8m3v (x := (2197 / 1000 : ℝ)) (by norm_num)
  have hrat : (783 / 1000 : ℝ) ≤ 2 * ((((2197 / 1000 : ℝ) - 1) / ((2197 / 1000 : ℝ) + 1)) +
      (((2197 / 1000 : ℝ) - 1) / ((2197 / 1000 : ℝ) + 1)) ^ 3 / 3) := by norm_num
  linarith

private lemma loglog18_ge_z8m3v : (1048 / 1000 : ℝ) ≤ Real.log (Real.log 18) := by
  have hlog := log18_ge_z8m3v
  have hmono : Real.log (2890 / 1000 : ℝ) ≤ Real.log (Real.log 18) :=
    Real.log_le_log (by norm_num) hlog
  have ht := log_ge_two_terms_z8m3v (x := (2890 / 1000 : ℝ)) (by norm_num)
  have hrat : (1048 / 1000 : ℝ) ≤ 2 * ((((2890 / 1000 : ℝ) - 1) / ((2890 / 1000 : ℝ) + 1)) +
      (((2890 / 1000 : ℝ) - 1) / ((2890 / 1000 : ℝ) + 1)) ^ 3 / 3) := by norm_num
  linarith

private lemma loglog58_ge_z8m3v : (1356 / 1000 : ℝ) ≤ Real.log (Real.log 58) := by
  have hlog := log58_ge_z8m3v
  have hmono : Real.log (4059 / 1000 : ℝ) ≤ Real.log (Real.log 58) :=
    Real.log_le_log (by norm_num) hlog
  have ht := log_ge_two_terms_z8m3v (x := (4059 / 1000 : ℝ)) (by norm_num)
  have hrat : (1356 / 1000 : ℝ) ≤ 2 * ((((4059 / 1000 : ℝ) - 1) / ((4059 / 1000 : ℝ) + 1)) +
      (((4059 / 1000 : ℝ) - 1) / ((4059 / 1000 : ℝ) + 1)) ^ 3 / 3) := by norm_num
  linarith

private lemma loglog276_ge_z8m3v : (1622 / 1000 : ℝ) ≤ Real.log (Real.log 276) := by
  have hlog := log276_ge_z8m3v
  have hmono : Real.log (5620 / 1000 : ℝ) ≤ Real.log (Real.log 276) :=
    Real.log_le_log (by norm_num) hlog
  have ht := log_ge_two_terms_z8m3v (x := (5620 / 1000 : ℝ)) (by norm_num)
  have hrat : (1622 / 1000 : ℝ) ≤ 2 * ((((5620 / 1000 : ℝ) - 1) / ((5620 / 1000 : ℝ) + 1)) +
      (((5620 / 1000 : ℝ) - 1) / ((5620 / 1000 : ℝ) + 1)) ^ 3 / 3) := by norm_num
  linarith

private theorem w_sum_le_ceil_z8m3v (Pr : ℕ → Bool) (b K : ℕ)
    (hPr : ∀ p < b + 2, Pr p = true ↔ Nat.Prime p)
    (hK : (∑ p ∈ (Finset.range (b + 2)).filter (fun p => Pr p = true ∧ p ≠ 2),
        ((1000000 * (2 * p - 1) + (2 * p * (p - 1) - 1)) / (2 * p * (p - 1)))) = K) :
    (∑ p ∈ (Finset.range (b + 2)).filter (fun p => Pr p = true ∧ p ≠ 2),
      ((1 : ℝ) / (p : ℝ) + 1 / (2 * (p : ℝ) * ((p : ℝ) - 1)))) ≤
        (K : ℝ) / 1000000 := by
  classical
  set S := (Finset.range (b + 2)).filter (fun p => Pr p = true ∧ p ≠ 2) with hS
  have hterm : ∀ p ∈ S,
      ((1 : ℝ) / (p : ℝ) + 1 / (2 * (p : ℝ) * ((p : ℝ) - 1))) ≤
        ((((1000000 * (2 * p - 1) + (2 * p * (p - 1) - 1)) /
          (2 * p * (p - 1)) : ℕ) : ℝ) / 1000000) := by
    intro p hp
    have hpinfo := Finset.mem_filter.mp hp
    have hp_range : p < b + 2 := Finset.mem_range.mp hpinfo.1
    have hPb : Pr p = true := hpinfo.2.1
    have hpP : Nat.Prime p := (hPr p hp_range).mp hPb
    have hp2 : p ≠ 2 := hpinfo.2.2
    have hp3 : 3 ≤ p := by
      have := hpP.two_le; omega
    let d : ℕ := 2 * p * (p - 1)
    let A : ℕ := 1000000 * (2 * p - 1)
    let q : ℕ := (A + (d - 1)) / d
    have hdpos : 0 < d := by
      have hp0 : 0 < p := by omega
      have hp1 : 0 < p - 1 := by omega
      dsimp [d]; positivity
    have hqb : A ≤ d * q := by
      have hmod := Nat.div_add_mod (A + (d - 1)) d
      have hr : (A + (d - 1)) % d < d := Nat.mod_lt _ hdpos
      dsimp [q]
      omega
    have hqR : (A : ℝ) ≤ (d : ℝ) * (q : ℝ) := by exact_mod_cast hqb
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
    have hsummand : ((1 : ℝ) / (p : ℝ) + 1 / (2 * (p : ℝ) * ((p : ℝ) - 1))) =
        (A : ℝ) / (1000000 * (d : ℝ)) := by
      have hp0 : (p : ℝ) ≠ 0 := by
        have : p ≠ 0 := by omega
        exact_mod_cast this
      have hp1 : (p : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
        linarith
      have h2p_cast : ((2 * p - 1 : ℕ) : ℝ) = 2 * (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * p)]
        push_cast
        ring
      have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p)]
        push_cast
        ring
      have hA_cast : (A : ℝ) = 1000000 * (2 * (p : ℝ) - 1) := by
        dsimp [A]
        simp only [Nat.cast_mul, h2p_cast]
        norm_num
      have hd_cast : (d : ℝ) = 2 * (p : ℝ) * ((p : ℝ) - 1) := by
        dsimp [d]
        simp only [Nat.cast_mul, hp1_cast]
        push_cast
        ring
      rw [hA_cast, hd_cast]
      field_simp
      ring
    have hbound : (A : ℝ) / (1000000 * (d : ℝ)) ≤ (q : ℝ) / 1000000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul_of_nonneg_left hqR (by norm_num : (0 : ℝ) ≤ 1000000)
      nlinarith
    rw [hsummand]
    simpa only [q, A, d] using hbound
  calc (∑ p ∈ S,
      ((1 : ℝ) / (p : ℝ) + 1 / (2 * (p : ℝ) * ((p : ℝ) - 1))))
      ≤ ∑ p ∈ S, ((((1000000 * (2 * p - 1) + (2 * p * (p - 1) - 1)) /
          (2 * p * (p - 1)) : ℕ) : ℝ) / 1000000) := Finset.sum_le_sum hterm
    _ = ((∑ p ∈ S, ((1000000 * (2 * p - 1) + (2 * p * (p - 1) - 1)) /
          (2 * p * (p - 1)) : ℕ)) : ℝ) / 1000000 := by
        rw [Finset.sum_div]
    _ = (K : ℝ) / 1000000 := by
        have hKr : ((∑ p ∈ S, ((1000000 * (2 * p - 1) + (2 * p * (p - 1) - 1)) /
            (2 * p * (p - 1)) : ℕ)) : ℝ) = (K : ℝ) := by
          exact_mod_cast hK
        rw [hKr]

private lemma loglog_mono_z8m3v {a n : ℕ} (ha : 9 ≤ a) (han : a ≤ n) :
    Real.log (Real.log a) ≤ Real.log (Real.log n) := by
  have haR : (9 : ℝ) ≤ a := by exact_mod_cast ha
  have hnR : (9 : ℝ) ≤ n := by exact_mod_cast (ha.trans han)
  have hla : (1 : ℝ) < Real.log a := by
    have h9 := log9_ge_z8m3v
    have hmono : Real.log (9 : ℝ) ≤ Real.log a :=
      Real.log_le_log (by norm_num) haR
    linarith
  have hln : Real.log a ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast han)
  exact Real.log_le_log (by positivity) hln

private lemma odd_prod_le_exp_of_sum_le_z8m3v (Pr : ℕ → Bool) (n b K : ℕ)
    (hn9 : 9 ≤ n) (hnb : n ≤ b)
    (hPr : ∀ p < b + 2, Pr p = true ↔ Nat.Prime p)
    (hK : (∑ p ∈ (Finset.range (b + 2)).filter (fun p => Pr p = true ∧ p ≠ 2),
        ((1000000 * (2 * p - 1) + (2 * p * (p - 1) - 1)) / (2 * p * (p - 1)))) = K) :
    (∏ p ∈ (Finset.range (n + 2)).filter (fun p => Nat.Prime p ∧ p ≠ 2),
        (p : ℝ) / ((p : ℝ) - 1)) ≤ Real.exp ((K : ℝ) / 1000000) := by
  classical
  set Sn := (Finset.range (n + 2)).filter (fun p => Nat.Prime p ∧ p ≠ 2) with hSn
  set Sb := (Finset.range (b + 2)).filter (fun p => Pr p = true ∧ p ≠ 2) with hSb
  have hfac_pos : ∀ p ∈ Sn, (0 : ℝ) < (p : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    have h := Finset.mem_filter.mp hp
    have hpP : Nat.Prime p := h.2.1
    have hp2 : p ≠ 2 := h.2.2
    have hp3 : 3 ≤ p := by have := hpP.two_le; omega
    have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have h1 : (0 : ℝ) < (p : ℝ) := by linarith
    have h2 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  have hprod_pos : (0 : ℝ) <
      ∏ p ∈ Sn, (p : ℝ) / ((p : ℝ) - 1) := Finset.prod_pos hfac_pos
  have hlog_eq : Real.log (∏ p ∈ Sn, (p : ℝ) / ((p : ℝ) - 1)) =
      ∑ p ∈ Sn, Real.log ((p : ℝ) / ((p : ℝ) - 1)) :=
    Real.log_prod (fun p hp => (hfac_pos p hp).ne')
  have hterm : ∀ p ∈ Sn, Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤
      ((1 : ℝ) / (p : ℝ) + 1 / (2 * (p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    have h := Finset.mem_filter.mp hp
    have hpP : Nat.Prime p := h.2.1
    have hp2 : p ≠ 2 := h.2.2
    have hp3 : 3 ≤ p := by have := hpP.two_le; omega
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
    have hpos : 0 < (p : ℝ) := by linarith
    have hratio : (p : ℝ) / ((p : ℝ) - 1) = (1 - 1 / (p : ℝ))⁻¹ := by
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith [show (p : ℝ) > 1 by linarith]
      field_simp
    rw [hratio, Real.log_inv]
    have hb := LeanLab.AlmostPrimes.Decomp1528b.neg_log_one_sub_inv_bounds hpR
    linarith
  have hsub : Sn ⊆ Sb := by
    intro p hp
    have h := Finset.mem_filter.mp hp
    have hp_range : p < n + 2 := Finset.mem_range.mp h.1
    have hp_lt_b : p < b + 2 := by omega
    have hPrime : Nat.Prime p := h.2.1
    have hPtrue : Pr p = true := (hPr p hp_lt_b).mpr hPrime
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hp_lt_b, hPtrue, h.2.2⟩
  have hw_nonneg : ∀ p ∈ Sb, (0 : ℝ) ≤
      ((1 : ℝ) / (p : ℝ) + 1 / (2 * (p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    have h := Finset.mem_filter.mp hp
    have hp_lt_b : p < b + 2 := Finset.mem_range.mp h.1
    have hpP : Nat.Prime p := (hPr p hp_lt_b).mp h.2.1
    have hp2 : p ≠ 2 := h.2.2
    have hp3 : 3 ≤ p := by have := hpP.two_le; omega
    have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  have hsum_le : ∑ p ∈ Sn, Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤
      ∑ p ∈ Sn, ((1 : ℝ) / (p : ℝ) + 1 / (2 * (p : ℝ) * ((p : ℝ) - 1))) :=
    Finset.sum_le_sum hterm
  have hsum_le_b : ∑ p ∈ Sn, ((1 : ℝ) / (p : ℝ) + 1 / (2 * (p : ℝ) * ((p : ℝ) - 1))) ≤
      ∑ p ∈ Sb, ((1 : ℝ) / (p : ℝ) + 1 / (2 * (p : ℝ) * ((p : ℝ) - 1))) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hw_nonneg p hp)
  have hsum_b := w_sum_le_ceil_z8m3v Pr b K hPr hK
  have hlog_le : Real.log (∏ p ∈ Sn, (p : ℝ) / ((p : ℝ) - 1)) ≤ (K : ℝ) / 1000000 := by
    rw [hlog_eq]
    linarith
  calc (∏ p ∈ Sn, (p : ℝ) / ((p : ℝ) - 1))
      = Real.exp (Real.log (∏ p ∈ Sn, (p : ℝ) / ((p : ℝ) - 1))) :=
        (Real.exp_log hprod_pos).symm
    _ ≤ Real.exp ((K : ℝ) / 1000000) := Real.exp_le_exp.mpr hlog_le

private lemma small_finite_z8m3v (n : ℕ) (hn9 : 9 ≤ n) (hn999 : n < 1000) :
    (∏ p ∈ (Finset.range (n + 2)).filter (fun p => Nat.Prime p ∧ p ≠ 2),
        (p : ℝ) / ((p : ℝ) - 1)) ≤
      (3 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log n := by
  let goZ : ℕ → ℕ → ℕ → Bool := fun n f =>
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ ih d => if n < d * d then true else if n % d = 0 then false else ih (d + 1)) f
  let isPZ : ℕ → Bool := fun n => decide (2 ≤ n) && goZ n 200 2
  have go_zero : ∀ n d, goZ n 0 d = false := fun n d => rfl
  have go_succ : ∀ n f d, goZ n (f + 1) d =
      (if n < d * d then true else if n % d = 0 then false else goZ n f (d + 1)) :=
    fun n f d => rfl
  have isPZ_iff : ∀ m : ℕ, m < 40000 → (isPZ m = true ↔ Nat.Prime m) := by
    intro m hm
    have go_sound : ∀ (f d : ℕ), goZ m f d = true → ∀ k, d ≤ k → k * k ≤ m → ¬ k ∣ m := by
      intro f
      induction f with
      | zero => intro d h; rw [go_zero] at h; exact absurd h Bool.false_ne_true
      | succ f ih =>
        intro d h k hdk hkk hkn
        rw [go_succ] at h
        by_cases h1 : m < d * d
        · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
          omega
        · rw [if_neg h1] at h
          by_cases h2 : m % d = 0
          · rw [if_pos h2] at h; exact Bool.false_ne_true h
          · rw [if_neg h2] at h
            rcases Nat.eq_or_lt_of_le hdk with h3 | h3
            · subst h3; exact h2 (Nat.mod_eq_zero_of_dvd hkn)
            · exact ih (d + 1) h k h3 hkk hkn
    have go_complete : ∀ (f d : ℕ), m < (d + f) * (d + f) →
        (∀ k, d ≤ k → k * k ≤ m → ¬ k ∣ m) → goZ m (f + 1) d = true := by
      intro f
      induction f with
      | zero =>
        intro d h _
        rw [go_succ]
        simp at h
        simp [h]
      | succ f ih =>
        intro d h hk
        rw [show goZ m (f + 1 + 1) d =
          (if m < d * d then true else if m % d = 0 then false else goZ m (f + 1) (d + 1)) from
            go_succ m (f + 1) d]
        by_cases h1 : m < d * d
        · simp [h1]
        · rw [if_neg h1]
          have h2 : ¬ m % d = 0 := fun h0 => hk d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero h0)
          rw [if_neg h2]
          exact ih (d + 1) (by
            have : d + 1 + f = d + (f + 1) := by omega
            rw [this]; exact h)
            (fun k hk1 hk2 => hk k (by omega) hk2)
    rw [Nat.prime_def_le_sqrt]
    simp only [isPZ, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h2, hg⟩
      refine ⟨h2, fun k hk hks => go_sound 200 2 hg k hk (Nat.le_sqrt.mp hks)⟩
    · rintro ⟨h2, hk⟩
      refine ⟨h2, go_complete 199 2 (by omega) ?_⟩
      intro k hkk1 hkk2
      exact hk k hkk1 (Nat.le_sqrt.mpr hkk2)
  have hγ := gamma_gt_z8m3v
  have hlog43 := log_four_thirds_le_z8m3v
  have hlnpos : 0 < Real.log n := by
    apply Real.log_pos
    exact_mod_cast (show 1 < n by omega)
  have hexp_eq (c : ℝ) : Real.exp (Real.log (3 / 4 : ℝ) +
      Real.eulerMascheroniConstant + c) =
      (3 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.exp c := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]
  have h34 : Real.log (3 / 4 : ℝ) = - Real.log (4 / 3 : ℝ) := by
    rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hK17 : (∑ p ∈ (Finset.range (17 + 2)).filter (fun p => isPZ p = true ∧ p ≠ 2),
      ((1000000 * (2 * p - 1) + (2 * p * (p - 1) - 1)) / (2 * p * (p - 1)))) =
        1032675 := by decide +kernel
  have hK57 : (∑ p ∈ (Finset.range (57 + 2)).filter (fun p => isPZ p = true ∧ p ≠ 2),
      ((1000000 * (2 * p - 1) + (2 * p * (p - 1) - 1)) / (2 * p * (p - 1)))) =
        1315321 := by decide +kernel
  have hK275 : (∑ p ∈ (Finset.range (275 + 2)).filter (fun p => isPZ p = true ∧ p ≠ 2),
      ((1000000 * (2 * p - 1) + (2 * p * (p - 1) - 1)) / (2 * p * (p - 1)))) =
        1635077 := by decide +kernel
  have hK999 : (∑ p ∈ (Finset.range (999 + 2)).filter (fun p => isPZ p = true ∧ p ≠ 2),
      ((1000000 * (2 * p - 1) + (2 * p * (p - 1) - 1)) / (2 * p * (p - 1)))) =
        1834679 := by decide +kernel
  have hfinish : ∀ (b K a : ℕ) (q : ℝ),
      b ≤ 999 → 9 ≤ a → a ≤ n → n ≤ b →
      (∑ p ∈ (Finset.range (b + 2)).filter (fun p => isPZ p = true ∧ p ≠ 2),
        ((1000000 * (2 * p - 1) + (2 * p * (p - 1) - 1)) / (2 * p * (p - 1)))) = K →
      Real.log (Real.log a) ≥ q →
      (K : ℝ) / 1000000 ≤ (573 / 1000 : ℝ) - 2877 / 10000 + q →
      (∏ p ∈ (Finset.range (n + 2)).filter (fun p => Nat.Prime p ∧ p ≠ 2),
          (p : ℝ) / ((p : ℝ) - 1)) ≤
        (3 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log n := by
    intro b K a q hb999 ha han hnb hK hq hconst
    have hPrb : ∀ p < b + 2, isPZ p = true ↔ Nat.Prime p := fun p hp =>
      isPZ_iff p (by omega)
    have hprod := odd_prod_le_exp_of_sum_le_z8m3v isPZ n b K hn9 hnb hPrb hK
    have hloglog : q ≤ Real.log (Real.log n) :=
      hq.trans (loglog_mono_z8m3v ha han)
    have hbound : (K : ℝ) / 1000000 ≤
        Real.log (3 / 4 : ℝ) + Real.eulerMascheroniConstant + Real.log (Real.log n) := by
      rw [h34]
      linarith
    have hexp := Real.exp_le_exp.mpr hbound
    calc (∏ p ∈ (Finset.range (n + 2)).filter (fun p => Nat.Prime p ∧ p ≠ 2),
          (p : ℝ) / ((p : ℝ) - 1))
        ≤ Real.exp ((K : ℝ) / 1000000) := hprod
      _ ≤ Real.exp (Real.log (3 / 4 : ℝ) +
          Real.eulerMascheroniConstant + Real.log (Real.log n)) := hexp
      _ = (3 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant *
          Real.exp (Real.log (Real.log n)) := hexp_eq _
      _ = (3 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log n := by
          rw [Real.exp_log (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))]
  by_cases h17 : n ≤ 17
  · exact hfinish 17 1032675 9 (783 / 1000) (by norm_num) (by norm_num) hn9 h17 hK17
      loglog9_ge_z8m3v (by norm_num)
  · by_cases h57 : n ≤ 57
    · exact hfinish 57 1315321 18 (1048 / 1000) (by norm_num) (by norm_num) (by omega) h57
        hK57 loglog18_ge_z8m3v (by norm_num)
    · by_cases h275 : n ≤ 275
      · exact hfinish 275 1635077 58 (1356 / 1000) (by norm_num) (by norm_num) (by omega) h275
          hK275 loglog58_ge_z8m3v (by norm_num)
      · exact hfinish 999 1834679 276 (1622 / 1000) (by norm_num) (by norm_num) (by omega) (by omega)
          hK999 loglog276_ge_z8m3v (by norm_num)

private lemma log_factorial_eq_z8m3v (n : ℕ) :
    Real.log ((n.factorial : ℕ) : ℝ) =
      ∑ p ∈ Nat.primesLE n, ((n.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hle : p ≤ n := (Nat.Prime.dvd_factorial hpp).1 (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.primesLE_eq_filter_Icc_zero, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.zero_le _, hle⟩, hpp⟩
  · intro p _; simp

private lemma two_terms_le_z8m3v (n p : ℕ) (hp : p.Prime) :
    n / p + n / p ^ 2 ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (b := Nat.log p n + 3) (by omega)]
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Ico 1 (Nat.log p n + 3) := by
    intro i hi; simp at hi; simp; omega
  calc n / p + n / p ^ 2 = ∑ i ∈ ({1, 2} : Finset ℕ), n / p ^ i := by
        rw [Finset.sum_pair (by norm_num)]; simp
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

private lemma div_sub_one_le_z8m3v (n d : ℕ) (hd : 0 < d) :
    (n : ℝ) / d - 1 ≤ ((n / d : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := n) hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sub_le_iff_le_add, div_le_iff₀ hd']
  have : (n : ℝ) < ((n / d : ℕ) : ℝ) * d + d := by exact_mod_cast h
  nlinarith

private lemma legendre_lower_z8m3v (n : ℕ) (hn : 13 ≤ n) :
    (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log p / p - ∑ p ∈ Nat.primesLE n, Real.log p
      + ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), ((n : ℝ) / p ^ 2 - 1) * Real.log p ≤
        Real.log ((n.factorial : ℕ) : ℝ) := by
  rw [log_factorial_eq_z8m3v]
  set Qz : Finset ℕ := {2, 3, 5, 7, 11, 13} with hQz
  have hQprime : ∀ p ∈ Qz, p.Prime := by
    intro p hp; simp [Qz] at hp
    rcases hp with h | h | h | h | h | h <;> subst h <;> norm_num
  have hQsub : Qz ⊆ Nat.primesLE n := by
    intro p hp
    have hle : p ≤ 13 := by simp [Qz] at hp; omega
    rw [Nat.primesLE_eq_filter_Icc_zero, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.zero_le _, by omega⟩, hQprime p hp⟩
  have key : ∀ p ∈ Nat.primesLE n,
      ((n : ℝ) / p - 1) * Real.log p +
        (if p ∈ Qz then ((n : ℝ) / p ^ 2 - 1) * Real.log p else 0) ≤
        ((n.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp0 : 0 < p := hpp.pos
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    have h1 := div_sub_one_le_z8m3v n p hp0
    have h2 := div_sub_one_le_z8m3v n (p ^ 2) (by positivity)
    have h3 : ((n / p : ℕ) : ℝ) + ((n / p ^ 2 : ℕ) : ℝ) ≤
        ((n.factorial.factorization p : ℕ) : ℝ) := by
      exact_mod_cast two_terms_le_z8m3v n p hpp
    have h20 : (0 : ℝ) ≤ ((n / p ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at h2
    split_ifs
    · nlinarith
    · nlinarith
  have hsumR : (∑ p ∈ Nat.primesLE n, (((n : ℝ) / p - 1) * Real.log p
          + (if p ∈ Qz then ((n : ℝ) / p ^ 2 - 1) * Real.log p else 0))) =
      (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log p / p) -
          ∑ p ∈ Nat.primesLE n, Real.log p +
          ∑ p ∈ Qz, ((n : ℝ) / p ^ 2 - 1) * Real.log p := by
    rw [Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hQsub,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro p hp; ring
  rw [← hsumR]
  exact Finset.sum_le_sum key

private lemma log_two_bounds_z8m3v :
    0.6931471803 < Real.log 2 ∧ Real.log 2 < 0.6931471808 :=
  ⟨Real.log_two_gt_d9, Real.log_two_lt_d9⟩

private lemma log_ge_of_pow_z8m3v (p a b : ℕ) (h : 2 ^ a ≤ p ^ b) (hb : 0 < b) :
    (a : ℝ) / b * Real.log 2 ≤ Real.log p := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have := Real.log_le_log hp (by exact_mod_cast h : (2 : ℝ) ^ a ≤ (p : ℝ) ^ b)
  rw [Real.log_pow, Real.log_pow] at this
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_mul_eq_mul_div, div_le_iff₀ hb']; linarith

private lemma log_le_of_pow_z8m3v (p a : ℕ) (hp : 0 < p) (h : p ≤ 2 ^ a) :
    Real.log p ≤ a * Real.log 2 := by
  have := Real.log_le_log (by exact_mod_cast hp)
    (by exact_mod_cast h : ((p : ℕ) : ℝ) ≤ ((2 ^ a : ℕ) : ℝ))
  push_cast at this; rw [Real.log_pow] at this; exact this

private lemma TQ_ge_z8m3v :
    2 * Real.log 2 - 1 + 0.04 <
      ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), Real.log p / (p : ℝ) ^ 2 := by
  have l3 := log_ge_of_pow_z8m3v 3 19 12 (by norm_num) (by norm_num)
  have l5 := log_ge_of_pow_z8m3v 5 23 10 (by norm_num) (by norm_num)
  have l7 := log_ge_of_pow_z8m3v 7 14 5 (by norm_num) (by norm_num)
  have l11 := log_ge_of_pow_z8m3v 11 10 3 (by norm_num) (by norm_num)
  have l13 := log_ge_of_pow_z8m3v 13 11 3 (by norm_num) (by norm_num)
  have h2 := log_two_bounds_z8m3v
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  push_cast at l3 l5 l7 l11 l13 ⊢
  norm_num at l3 l5 l7 l11 l13 ⊢
  linarith

private lemma thetaQ_le_z8m3v :
    ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), Real.log p ≤ 17 * Real.log 2 := by
  have l3 := log_le_of_pow_z8m3v 3 2 (by norm_num) (by norm_num)
  have l5 := log_le_of_pow_z8m3v 5 3 (by norm_num) (by norm_num)
  have l7 := log_le_of_pow_z8m3v 7 3 (by norm_num) (by norm_num)
  have l11 := log_le_of_pow_z8m3v 11 4 (by norm_num) (by norm_num)
  have l13 := log_le_of_pow_z8m3v 13 4 (by norm_num) (by norm_num)
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  push_cast at l3 l5 l7 l11 l13 ⊢
  norm_num at l3 l5 l7 l11 l13 ⊢
  linarith

private lemma e1p_upper_nat_z8m3v (n : ℕ) (hn : 1000 ≤ n) :
    ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ Real.log n := by
  have hn13 : 13 ≤ n := by omega
  have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL := legendre_lower_z8m3v n hn13
  have hfac : Real.log ((n.factorial : ℕ) : ℝ) ≤ n * Real.log n - n + Real.log n + 1 := by
    have h := Real.sum_log_le (x := (n : ℝ)) (by linarith)
    rw [Nat.floor_natCast, Real.sum_log_eq_log_factorial] at h
    exact h
  have hθ : ∑ p ∈ Nat.primesLE n, Real.log p ≤ Real.log 4 * n := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]; exact Chebyshev.theta_le_log4_mul_x hn0.le
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hQs : ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ),
      ((n : ℝ) / p ^ 2 - 1) * Real.log p
      = n * ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), Real.log p / (p : ℝ) ^ 2 -
          ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), Real.log p := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro p _; ring
  have hT := TQ_ge_z8m3v
  have hθQ := thetaQ_le_z8m3v
  have h2 := log_two_bounds_z8m3v
  have hlogn : Real.log n ≤ n / 100 + 5 := by
    have h1 := Real.log_le_sub_one_of_pos (x := (n : ℝ) / 100) (by positivity)
    rw [Real.log_div hn0.ne' (by norm_num)] at h1
    have : Real.log 100 ≤ 7 * Real.log 2 := by
      have := log_le_of_pow_z8m3v 100 7 (by norm_num) (by norm_num)
      push_cast at this; exact this
    linarith
  rw [hQs] at hL
  set T := ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), Real.log p / (p : ℝ) ^ 2
  set S := ∑ p ∈ Nat.primesLE n, Real.log p / p
  rw [hlog4] at hθ
  have hnT := mul_lt_mul_of_pos_left hT hn0
  have e1 : (n : ℝ) * (2 * Real.log 2 - 1 + 4e-2) =
      2 * Real.log 2 * n - n + 4e-2 * n := by ring
  rw [e1] at hnT
  have hmain : n * S < n * Real.log n := by
    linarith [h2.2]
  exact le_of_lt (lt_of_mul_lt_mul_left hmain hn0.le)

private lemma e1p_upper_real_z8m3v {t : ℝ} (ht : 1000 ≤ t) :
    ∑ p ∈ Nat.primesLE ⌊t⌋₊, Real.log p / p ≤ Real.log t := by
  have ht0 : (0 : ℝ) < t := by linarith
  have htn : 1000 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  have h := e1p_upper_nat_z8m3v ⌊t⌋₊ htn
  have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0.le
  have hlog : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t :=
    Real.log_le_log (by exact_mod_cast (show 0 < ⌊t⌋₊ by omega)) hfl
  linarith

private lemma e1p_lower_real_z8m3v {t : ℝ} (ht : 1000 ≤ t) :
    Real.log t - 1964 / 1000 ≤ ∑ p ∈ Nat.primesLE ⌊t⌋₊, Real.log p / p := by
  have ht0 : (0 : ℝ) < t := by linarith
  have htn : 1000 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  have h := LeanLab.AlmostPrimes.Decomp1528a.mertens1_lower_nat ⌊t⌋₊ (by omega)
  have hfl := LeanLab.AlmostPrimes.Decomp1528a.log_le_log_floor_add
    (x := t) (by norm_num; linarith)
  have hcast : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0.le
  have hlog : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t :=
    Real.log_le_log (by exact_mod_cast (show 0 < ⌊t⌋₊ by omega)) hcast
  -- h : log floor - 1.7635 ≤ sum; hfl : log t ≤ log floor + 0.2
  linarith [h, hfl]

private lemma block_recip_z8m3v {y x : ℝ} (hy : 1000 ≤ y) (hyx : y ≤ x) :
    |(∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      (Real.log (Real.log x) - Real.log (Real.log y))| ≤
      (1964 / 1000 : ℝ) / Real.log y := by
  have hy2 : (2 : ℝ) ≤ y := by linarith
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlyx : Real.log y ≤ Real.log x := Real.log_le_log (by linarith) hyx
  let A : ℝ → ℝ := fun t => ∑ p ∈ Nat.primesLE ⌊t⌋₊, Real.log p / p
  let w : ℝ → ℝ := fun t => 1 / (t * Real.log t ^ 2)
  have hw : ContinuousOn w (Set.Icc y x) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hden : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hl)
    apply ContinuousAt.continuousWithinAt
    dsimp [w]
    fun_prop (disch := assumption)
  have hwi : IntervalIntegrable w MeasureTheory.volume y x := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hyx]
  let c : ℕ → ℝ := fun n => if n.Prime then Real.log n / n else 0
  have hs (t : ℝ) : (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) = A t := by
    dsimp [A, c]
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_Icc, Nat.mem_primesLE, Nat.primesLE_eq_filter_Icc_zero,
      Finset.mem_filter, and_comm]
  have hAi : IntervalIntegrable (fun t => A t / (t * Real.log t ^ 2)) MeasureTheory.volume y x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hyx]
    have hi := integrableOn_mul_sum_Icc c (m := 0) (by linarith : (0 : ℝ) ≤ y)
      hw.integrableOn_Icc
    simpa only [hs, w, one_div, div_eq_mul_inv, mul_comm, one_mul] using hi
  have hIi : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t)) MeasureTheory.volume y x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hyx]
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hden : t * Real.log t ≠ 0 := mul_ne_zero ht0 hl
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := assumption)
  have hIntW : (∫ t in y..x, 1 / (t * Real.log t ^ 2)) =
      1 / Real.log y - 1 / Real.log x := by
    have hd : ∀ t ∈ Set.uIcc y x,
        HasDerivAt (fun t : ℝ => -(Real.log t)⁻¹) (1 / (t * Real.log t ^ 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le hyx] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hl : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      convert ((Real.hasDerivAt_log ht0).inv hl).neg using 1
      field_simp [ht0, hl]
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hwi
    rw [hf]
    ring
  have hI_eq : (∫ t in y..x, A t / (t * Real.log t ^ 2)) -
      (Real.log (Real.log x) - Real.log (Real.log y)) =
      ∫ t in y..x, (A t / (t * Real.log t ^ 2) - 1 / (t * Real.log t)) := by
    have hintlog := LeanLab.AlmostPrimes.Decomp1528b.integral_inv_mul_log
      (y := y) (x := x) (by linarith) hyx
    rw [← hintlog]
    exact (intervalIntegral.integral_sub hAi hIi).symm
  have hab := LeanLab.AlmostPrimes.Decomp1528b.abel_recip hy2 hyx
  set Ex : ℝ := A x - Real.log x with hExdef
  set Ey : ℝ := A y - Real.log y with hEydef
  have hErr_eq :
      (∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log x) - Real.log (Real.log y)) =
      Ex / Real.log x - Ey / Real.log y +
        ∫ t in y..x, (A t / (t * Real.log t ^ 2) - 1 / (t * Real.log t)) := by
    rw [hab]
    have hb1 : A x / Real.log x - A y / Real.log y =
        Ex / Real.log x - Ey / Real.log y := by
      dsimp [Ex, Ey]
      field_simp [hly.ne', hlx.ne']
      ring
    rw [hb1]
    change (Ex / Real.log x - Ey / Real.log y +
        ∫ t in y..x, A t / (t * Real.log t ^ 2)) -
        (Real.log (Real.log x) - Real.log (Real.log y)) =
      Ex / Real.log x - Ey / Real.log y +
        ∫ t in y..x, (A t / (t * Real.log t ^ 2) - 1 / (t * Real.log t))
    have hring : (Ex / Real.log x - Ey / Real.log y +
        ∫ t in y..x, A t / (t * Real.log t ^ 2)) -
        (Real.log (Real.log x) - Real.log (Real.log y)) =
      Ex / Real.log x - Ey / Real.log y +
        ((∫ t in y..x, A t / (t * Real.log t ^ 2)) -
          (Real.log (Real.log x) - Real.log (Real.log y))) := by ring
    rw [hring, hI_eq]
  have hEx_le : Ex ≤ 0 := by
    dsimp [Ex]
    have := e1p_upper_real_z8m3v (t := x) (by linarith)
    linarith
  have hEx_ge : -(1964 / 1000 : ℝ) ≤ Ex := by
    dsimp [Ex]
    have := e1p_lower_real_z8m3v (t := x) (by linarith)
    linarith
  have hEy_le : Ey ≤ 0 := by
    dsimp [Ey]
    have := e1p_upper_real_z8m3v (t := y) hy
    linarith
  have hEy_ge : -(1964 / 1000 : ℝ) ≤ Ey := by
    dsimp [Ey]
    have := e1p_lower_real_z8m3v (t := y) hy
    linarith
  have hfE_eq_pos (t : ℝ) (ht : t ∈ Set.Icc y x) :
      (A t / (t * Real.log t ^ 2) - 1 / (t * Real.log t)) =
        (A t - Real.log t) / (t * Real.log t ^ 2) := by
    have ht0 : 0 < t := by linarith [ht.1]
    have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    field_simp [ht0.ne', hlt.ne']
  have hfE_le0 : ∀ t ∈ Set.Icc y x,
      (A t / (t * Real.log t ^ 2) - 1 / (t * Real.log t)) ≤ 0 := by
    intro t ht
    rw [hfE_eq_pos t ht]
    have htn : 1000 ≤ t := le_trans hy ht.1
    have hup := e1p_upper_real_z8m3v (t := t) htn
    have ht0 : 0 < t := by linarith [ht.1]
    have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    apply div_nonpos_of_nonpos_of_nonneg
    · linarith
    · positivity
  have hfE_ge : ∀ t ∈ Set.Icc y x,
      (-(1964 / 1000 : ℝ)) * w t ≤
        (A t / (t * Real.log t ^ 2) - 1 / (t * Real.log t)) := by
    intro t ht
    rw [hfE_eq_pos t ht]
    have htn : 1000 ≤ t := le_trans hy ht.1
    have hlow := e1p_lower_real_z8m3v (t := t) htn
    have ht0 : 0 < t := by linarith [ht.1]
    have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hL : (-(1964 / 1000 : ℝ)) * w t =
        (-(1964 / 1000 : ℝ)) / (t * Real.log t ^ 2) := by
      dsimp [w]
      field_simp [ht0.ne', hlt.ne']
    rw [hL]
    have hpos : 0 < t * Real.log t ^ 2 := by positivity
    rw [div_le_div_iff₀ hpos hpos]
    nlinarith [hlow, hpos]
  have hfE_int : IntervalIntegrable
      (fun t => (A t / (t * Real.log t ^ 2) - 1 / (t * Real.log t))) MeasureTheory.volume y x :=
    hAi.sub hIi
  have hfE_upper : (∫ t in y..x,
      (A t / (t * Real.log t ^ 2) - 1 / (t * Real.log t))) ≤ 0 := by
    have h := intervalIntegral.integral_mono_on (hyx)
      (f := fun t => (A t / (t * Real.log t ^ 2) - 1 / (t * Real.log t)))
      (g := fun _ : ℝ => (0 : ℝ)) hfE_int (by simp) hfE_le0
    simpa using h
  have hw_int : IntervalIntegrable
      (fun t => (-(1964 / 1000 : ℝ)) * w t) MeasureTheory.volume y x :=
    hwi.const_mul (-(1964 / 1000 : ℝ))
  have hfE_lower : -((1964 / 1000 : ℝ)) * (1 / Real.log y - 1 / Real.log x) ≤
      ∫ t in y..x, (A t / (t * Real.log t ^ 2) - 1 / (t * Real.log t)) := by
    have h := intervalIntegral.integral_mono_on (hyx)
      (f := fun t => (-(1964 / 1000 : ℝ)) * w t)
      (g := fun t => (A t / (t * Real.log t ^ 2) - 1 / (t * Real.log t)))
      hw_int hfE_int hfE_ge
    rw [intervalIntegral.integral_const_mul] at h
    rw [hIntW] at h
    linarith
  have htotal_upper :
      (∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log x) - Real.log (Real.log y)) ≤
      (1964 / 1000 : ℝ) / Real.log y := by
    rw [hErr_eq]
    have h1 : Ex / Real.log x ≤ 0 := div_nonpos_of_nonpos_of_nonneg hEx_le hlx.le
    have h2 : -(Ey / Real.log y) ≤ (1964 / 1000 : ℝ) / Real.log y := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hly.le
    have hEq : Ex / Real.log x - Ey / Real.log y +
        (∫ t in y..x, (A t / (t * Real.log t ^ 2) - 1 / (t * Real.log t))) =
        Ex / Real.log x + -(Ey / Real.log y) +
        (∫ t in y..x, (A t / (t * Real.log t ^ 2) - 1 / (t * Real.log t))) := by ring
    linarith [hEq, h1, h2, hfE_upper]
  have htotal_lower :
      -((1964 / 1000 : ℝ) / Real.log y) ≤
      (∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log x) - Real.log (Real.log y)) := by
    rw [hErr_eq]
    have h1 : -((1964 / 1000 : ℝ) / Real.log x) ≤ Ex / Real.log x := by
      have hd := div_le_div_of_nonneg_right hEx_ge hlx.le
      have hnegx : (-(1964 / 1000 : ℝ)) / Real.log x =
          -((1964 / 1000 : ℝ) / Real.log x) := by ring
      rw [← hnegx]
      exact hd
    have h2 : 0 ≤ -(Ey / Real.log y) := by
      have hd : 0 ≤ (-Ey) / Real.log y := div_nonneg (by linarith) hly.le
      have hnegy : (-Ey) / Real.log y = -(Ey / Real.log y) := by ring
      rw [← hnegy]
      exact hd
    have hEq : Ex / Real.log x - Ey / Real.log y +
        (∫ t in y..x, (A t / (t * Real.log t ^ 2) - 1 / (t * Real.log t))) =
        Ex / Real.log x + -(Ey / Real.log y) +
        (∫ t in y..x, (A t / (t * Real.log t ^ 2) - 1 / (t * Real.log t))) := by ring
    have h3 : (-(1964 / 1000 : ℝ)) * (1 / Real.log y - 1 / Real.log x) =
        -((1964 / 1000 : ℝ) / Real.log y) + (1964 / 1000 : ℝ) / Real.log x := by
      field_simp [hly.ne', hlx.ne']; ring
    linarith [hEq, h1, h2, h3, hfE_lower]
  rw [abs_le]
  exact ⟨htotal_lower, htotal_upper⟩

private lemma tail_log_prod_lower_z8m3v {x : ℝ} (hx : 1000 ≤ x) :
    Real.log (∏ p ∈ (Finset.Ioc 1000 ⌊x⌋₊).filter Nat.Prime,
        (1 - (1 : ℝ) / (p : ℝ))) ≥
      -(Real.log (Real.log x) - Real.log (Real.log 1000)) -
        (1964 / 1000 : ℝ) / Real.log 1000 - 1 / 2000 := by
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hly : 0 < Real.log (1000 : ℝ) := Real.log_pos (by norm_num)
  have hfloor1000 : (⌊(1000 : ℝ)⌋₊ : ℕ) = 1000 := by norm_num
  have hblock := block_recip_z8m3v (y := 1000) (x := x) (by norm_num) hx
  rw [hfloor1000] at hblock
  have hS_upper :
      (∑ p ∈ (Finset.Ioc 1000 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log x) - Real.log (Real.log 1000)) ≤
      (1964 / 1000 : ℝ) / Real.log 1000 := (abs_le.mp hblock).2
  set N : ℕ := ⌊x⌋₊ with hN
  have hNge : 1000 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  set S := (Finset.Ioc 1000 N).filter Nat.Prime with hS
  have hlogprod : Real.log (∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))) =
      ∑ p ∈ S, Real.log (1 - (1 : ℝ) / (p : ℝ)) :=
    LeanLab.AlmostPrimes.Decomp1528b.log_prod_block 1000 N
  have hsplit : ∑ p ∈ S, Real.log (1 - (1 : ℝ) / (p : ℝ)) =
      -(∑ p ∈ S, (1 : ℝ) / (p : ℝ)) -
        ∑ p ∈ S, (-Real.log (1 - (1 : ℝ) / (p : ℝ)) - 1 / (p : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  have hc_bound : ∀ p ∈ S, 0 ≤ -Real.log (1 - (1 : ℝ) / (p : ℝ)) - 1 / (p : ℝ) ∧
      -Real.log (1 - (1 : ℝ) / (p : ℝ)) - 1 / (p : ℝ) ≤
        (1 / 2) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    have hpP : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
    have h := LeanLab.AlmostPrimes.Decomp1528b.neg_log_one_sub_inv_bounds hp2
    refine ⟨h.1, ?_⟩
    have e : (1 / 2 : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) =
        1 / (2 * (p : ℝ) * ((p : ℝ) - 1)) := by field_simp
    rw [e]
    exact h.2
  have hT := LeanLab.AlmostPrimes.Decomp1528b.sum_inv_pp1_tail 1000 N (by norm_num)
  have hc_nonneg : 0 ≤ ∑ p ∈ S,
      (-Real.log (1 - (1 : ℝ) / (p : ℝ)) - 1 / (p : ℝ)) :=
    Finset.sum_nonneg fun p hp => (hc_bound p hp).1
  have hc_le : ∑ p ∈ S,
      (-Real.log (1 - (1 : ℝ) / (p : ℝ)) - 1 / (p : ℝ)) ≤ 1 / 2000 := by
    calc ∑ p ∈ S, (-Real.log (1 - (1 : ℝ) / (p : ℝ)) - 1 / (p : ℝ))
        ≤ ∑ p ∈ S, (1 / 2) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
          Finset.sum_le_sum fun p hp => (hc_bound p hp).2
      _ = (1 / 2) * (∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
          rw [Finset.mul_sum]
      _ ≤ (1 / 2) * (1 / 1000) := by
          have := mul_le_mul_of_nonneg_left hT (by norm_num : (0 : ℝ) ≤ 1 / 2)
          simpa using this
      _ = 1 / 2000 := by norm_num
  have hgoal : Real.log (∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))) ≥
      -(Real.log (Real.log x) - Real.log (Real.log 1000)) -
        (1964 / 1000 : ℝ) / Real.log 1000 - 1 / 2000 := by
    rw [hlogprod, hsplit]
    unfold N at *
    linarith [hS_upper, hc_le]
  simpa only [hS, hN] using hgoal

private lemma prod_odd_1000_le_exp_z8m3v :
    (∏ p ∈ (Finset.range (999 + 2)).filter (fun p => Nat.Prime p ∧ p ≠ 2),
        (p : ℝ) / ((p : ℝ) - 1)) ≤ Real.exp (1834679 / 1000000) := by
  let goZ : ℕ → ℕ → ℕ → Bool := fun n f =>
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ ih d => if n < d * d then true else if n % d = 0 then false else ih (d + 1)) f
  let isPZ : ℕ → Bool := fun n => decide (2 ≤ n) && goZ n 200 2
  have go_zero : ∀ n d, goZ n 0 d = false := fun n d => rfl
  have go_succ : ∀ n f d, goZ n (f + 1) d =
      (if n < d * d then true else if n % d = 0 then false else goZ n f (d + 1)) :=
    fun n f d => rfl
  have isPZ_iff : ∀ m : ℕ, m < 40000 → (isPZ m = true ↔ Nat.Prime m) := by
    intro m hm
    have go_sound : ∀ (f d : ℕ), goZ m f d = true → ∀ k, d ≤ k → k * k ≤ m → ¬ k ∣ m := by
      intro f
      induction f with
      | zero => intro d h; rw [go_zero] at h; exact absurd h Bool.false_ne_true
      | succ f ih =>
        intro d h k hdk hkk hkn
        rw [go_succ] at h
        by_cases h1 : m < d * d
        · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
          omega
        · rw [if_neg h1] at h
          by_cases h2 : m % d = 0
          · rw [if_pos h2] at h; exact Bool.false_ne_true h
          · rw [if_neg h2] at h
            rcases Nat.eq_or_lt_of_le hdk with h3 | h3
            · subst h3; exact h2 (Nat.mod_eq_zero_of_dvd hkn)
            · exact ih (d + 1) h k h3 hkk hkn
    have go_complete : ∀ (f d : ℕ), m < (d + f) * (d + f) →
        (∀ k, d ≤ k → k * k ≤ m → ¬ k ∣ m) → goZ m (f + 1) d = true := by
      intro f
      induction f with
      | zero =>
        intro d h _
        rw [go_succ]
        simp at h
        simp [h]
      | succ f ih =>
        intro d h hk
        rw [show goZ m (f + 1 + 1) d =
          (if m < d * d then true else if m % d = 0 then false else goZ m (f + 1) (d + 1)) from
            go_succ m (f + 1) d]
        by_cases h1 : m < d * d
        · simp [h1]
        · rw [if_neg h1]
          have h2 : ¬ m % d = 0 := fun h0 => hk d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero h0)
          rw [if_neg h2]
          exact ih (d + 1) (by
            have : d + 1 + f = d + (f + 1) := by omega
            rw [this]; exact h)
            (fun k hk1 hk2 => hk k (by omega) hk2)
    rw [Nat.prime_def_le_sqrt]
    simp only [isPZ, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h2, hg⟩
      refine ⟨h2, fun k hk hks => go_sound 200 2 hg k hk (Nat.le_sqrt.mp hks)⟩
    · rintro ⟨h2, hk⟩
      refine ⟨h2, go_complete 199 2 (by omega) ?_⟩
      intro k hkk1 hkk2
      exact hk k hkk1 (Nat.le_sqrt.mpr hkk2)
  have hK999 : (∑ p ∈ (Finset.range (999 + 2)).filter (fun p => isPZ p = true ∧ p ≠ 2),
      ((1000000 * (2 * p - 1) + (2 * p * (p - 1) - 1)) / (2 * p * (p - 1)))) =
        1834679 := by decide +kernel
  have hPrb : ∀ p < 999 + 2, isPZ p = true ↔ Nat.Prime p := fun p hp =>
    isPZ_iff p (by omega)
  exact odd_prod_le_exp_of_sum_le_z8m3v isPZ 999 999 1834679 (by norm_num) le_rfl hPrb hK999

private lemma exp_1834679_le_64_z8m3v :
    Real.exp (1834679 / 1000000 : ℝ) ≤ 64 / 10 := by
  have hsplit : Real.exp (1834679 / 1000000 : ℝ) =
      Real.exp 1 * Real.exp (834679 / 1000000 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [hsplit]
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_bound' (x := (834679 / 1000000 : ℝ))
    (by norm_num) (by norm_num) (n := 8) (by norm_num)
  have h2' : Real.exp (834679 / 1000000 : ℝ) ≤ 23041 / 10000 := by
    refine le_trans h2 ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hpos : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hmul : Real.exp 1 * Real.exp (834679 / 1000000 : ℝ) ≤
      2.7182818286 * (23041 / 10000) :=
    mul_le_mul h1.le h2' (Real.exp_pos _).le (by norm_num)
  linarith [hmul]

private lemma log1000_ge_z8m3v : (69 / 10 : ℝ) ≤ Real.log 1000 := by
  have h2 := Real.log_two_gt_d9
  have h5 := Real.log_five_gt_d9
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := Real.log_ten_eq
  have h1000 : Real.log (1000 : ℝ) = 3 * Real.log 10 := by
    rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, Real.log_pow]
    norm_num
  nlinarith

private lemma log_succ_le_ratio_z8m3v {n : ℕ} (hn : 1000 ≤ n) :
    Real.log ((n : ℝ) + 1) ≤ Real.log n * (10002 / 10000) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hln : (69 / 10 : ℝ) ≤ Real.log n :=
    le_trans log1000_ge_z8m3v (Real.log_le_log (by norm_num) hnR)
  have hsplit : Real.log ((n : ℝ) + 1) =
      Real.log n + Real.log (1 + 1 / (n : ℝ)) := by
    have h : ((n : ℝ) + 1) = (n : ℝ) * (1 + 1 / (n : ℝ)) := by
      field_simp [hnpos.ne']
    rw [h, Real.log_mul hnpos.ne' (by positivity)]
  rw [hsplit]
  have hb : Real.log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) := by
    have h := Real.log_le_sub_one_of_pos
      (x := 1 + 1 / (n : ℝ)) (by positivity)
    linarith
  have hi : 1 / (n : ℝ) ≤ (1 : ℝ) / 1000 :=
    one_div_le_one_div_of_le (by norm_num) hnR
  have hle : Real.log (1 + 1 / (n : ℝ)) ≤ (1 / 1000 : ℝ) := le_trans hb hi
  nlinarith [hln, hle]

/-- LEAF. The product of `p / (p - 1)` over the odd primes at most `n + 1`
is at most `(3 / 4) * exp gamma * log n` for `n ≥ 9`. -/
theorem liu_liu_wang215_small_x7q2k (n : ℕ) (hn : 9 ≤ n) :
    (∏ p ∈ (Finset.range (n + 2)).filter (fun p => Nat.Prime p ∧ p ≠ 2),
        (p : ℝ) / ((p : ℝ) - 1)) ≤
      (3 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log n := by
  by_cases h999 : n < 1000
  · exact small_finite_z8m3v n hn h999
  have hn1000 : 1000 ≤ n := by omega
  have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hn1000
  have hnpos : (0 : ℝ) < n := by linarith
  set x : ℝ := (n : ℝ) + 1 with hxdef
  have hx : 1000 ≤ x := by
    rw [hxdef]; linarith
  have hxfloor : ⌊x⌋₊ = n + 1 := by
    rw [hxdef, Nat.floor_add_one (by positivity), Nat.floor_natCast]
  set S1 : Finset ℕ := (Finset.range (999 + 2)).filter
    (fun p => Nat.Prime p ∧ p ≠ 2) with hS1
  set S2 : Finset ℕ := (Finset.Ioc 1000 (n + 1)).filter Nat.Prime with hS2
  set St : Finset ℕ := (Finset.range (n + 2)).filter
    (fun p => Nat.Prime p ∧ p ≠ 2) with hSt
  have hset : St = S1 ∪ S2 := by
    ext p
    simp only [hSt, hS1, hS2, Finset.mem_filter, Finset.mem_range, Finset.mem_union,
      Finset.mem_Ioc]
    constructor
    · rintro ⟨hr, hpP, hp2⟩
      by_cases hp1000 : p ≤ 1000
      · left; exact ⟨by omega, hpP, hp2⟩
      · right; exact ⟨⟨by omega, by omega⟩, hpP⟩
    · rintro (⟨hr, hpP, hp2⟩ | ⟨⟨h1000, hpn1⟩, hpP⟩)
      · exact ⟨by omega, hpP, hp2⟩
      · have hp2 : p ≠ 2 := by have := hpP.two_le; omega
        exact ⟨by omega, hpP, hp2⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [hS1, hS2, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp1 hp2
    omega
  have hprod_split :
      (∏ p ∈ St, (p : ℝ) / ((p : ℝ) - 1)) =
        (∏ p ∈ S1, (p : ℝ) / ((p : ℝ) - 1)) *
          (∏ p ∈ S2, (p : ℝ) / ((p : ℝ) - 1)) := by
    rw [hset, Finset.prod_union hdisj]
  have hfirst : (∏ p ∈ S1, (p : ℝ) / ((p : ℝ) - 1)) ≤ 64 / 10 := by
    have h1' : S1 = (Finset.range (999 + 2)).filter (fun p => Nat.Prime p ∧ p ≠ 2) := rfl
    rw [h1']
    exact (prod_odd_1000_le_exp_z8m3v).trans exp_1834679_le_64_z8m3v
  have hPpos : 0 < ∏ p ∈ S2, (1 - (1 : ℝ) / (p : ℝ)) := by
    apply Finset.prod_pos
    intro p hp
    have hpP : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have h : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one hp0).mpr (by linarith)
    linarith
  have htail_prod_eq :
      (∏ p ∈ S2, (p : ℝ) / ((p : ℝ) - 1)) =
        (∏ p ∈ S2, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hpP : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp0.ne', hp1]
  have hlogtail := tail_log_prod_lower_z8m3v hx
  rw [hxfloor] at hlogtail
  have hlogtail' : Real.log (∏ p ∈ S2, (1 - (1 : ℝ) / (p : ℝ))) ≥
      -(Real.log (Real.log x) - Real.log (Real.log 1000)) -
        (1964 / 1000 : ℝ) / Real.log 1000 - 1 / 2000 := by
    simpa only [hS2] using hlogtail
  have htail_le :
      (∏ p ∈ S2, (p : ℝ) / ((p : ℝ) - 1)) ≤
        (Real.log x / Real.log 1000) *
          Real.exp ((1964 / 1000 : ℝ) / Real.log 1000 + 1 / 2000) := by
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hlog1000 : 0 < Real.log (1000 : ℝ) := Real.log_pos (by norm_num)
    have htail_nonneg : 0 ≤ ∏ p ∈ S2, (p : ℝ) / ((p : ℝ) - 1) := by
      apply Finset.prod_nonneg
      intro p hp
      have hpP : Nat.Prime p := (Finset.mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
      have hp0 : (0 : ℝ) < p := by linarith
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    calc (∏ p ∈ S2, (p : ℝ) / ((p : ℝ) - 1))
        = (∏ p ∈ S2, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ := htail_prod_eq
      _ = Real.exp (- Real.log (∏ p ∈ S2, (1 - (1 : ℝ) / (p : ℝ)))) := by
          rw [Real.exp_neg, Real.exp_log hPpos]
      _ ≤ Real.exp (Real.log (Real.log x) - Real.log (Real.log 1000) +
            (1964 / 1000 : ℝ) / Real.log 1000 + 1 / 2000) := by
          apply Real.exp_le_exp.mpr
          linarith [hlogtail']
      _ = (Real.log x / Real.log 1000) *
            Real.exp ((1964 / 1000 : ℝ) / Real.log 1000 + 1 / 2000) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_sub, Real.exp_log hlogx,
            Real.exp_log hlog1000]
          ring_nf
          rw [Real.exp_add]
          ring
  set err : ℝ := (1964 / 1000 : ℝ) / Real.log 1000 + 1 / 2000 with herrdef
  have hlog1000_ge := log1000_ge_z8m3v
  have hlog1000_pos : 0 < Real.log (1000 : ℝ) := by linarith
  have herr_le : err ≤ 571 / 2000 := by
    have h1 : (1964 / 1000 : ℝ) / Real.log 1000 ≤ 285 / 1000 := by
      rw [div_le_iff₀ hlog1000_pos]
      nlinarith [hlog1000_ge]
    dsimp [err]
    linarith
  have herr_lt1 : err < 1 := by linarith [herr_le]
  have hexp_err_le : Real.exp err ≤ 2000 / 1429 := by
    have hstep : Real.exp err ≤ 1 / (1 - err) := by
      have h1 := Real.add_one_le_exp (-err)
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos err).le
      have hee : Real.exp err * Real.exp (-err) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [le_div_iff₀ (by linarith)]
      nlinarith [hmul, hee]
    have hden : (0 : ℝ) < 1 - err := by linarith
    have hinc : 1 / (1 - err) ≤ 1 / (1 - 571 / 2000) := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith [herr_le]
    have heq : (1 : ℝ) / (1 - 571 / 2000) = 2000 / 1429 := by norm_num
    linarith [hstep, hinc, heq]
  have hlog_ratio := log_succ_le_ratio_z8m3v hn1000
  rw [← hxdef] at hlog_ratio
  have hlogn_nonneg : 0 ≤ Real.log n := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ n by omega)
  have hlogdiv_le : Real.log x / Real.log 1000 ≤
      (Real.log n * (10002 / 10000)) / (69 / 10) := by
    calc Real.log x / Real.log 1000
        ≤ (Real.log n * (10002 / 10000)) / Real.log 1000 :=
          div_le_div_of_nonneg_right hlog_ratio hlog1000_pos.le
      _ ≤ (Real.log n * (10002 / 10000)) / (69 / 10) := by
          apply div_le_div_of_nonneg_left
          · exact mul_nonneg hlogn_nonneg (by norm_num)
          · norm_num
          · exact hlog1000_ge
  have hconst_le : (64 / 10) * ((10002 / 10000) / (69 / 10) * (2000 / 1429)) ≤
      (3 / 4 : ℝ) * (177 / 100) := by norm_num
  have hexp_gamma_lo : (177 / 100 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant :=
    exp_gamma_gt_177_z8m3v
  have htotal_le : (∏ p ∈ St, (p : ℝ) / ((p : ℝ) - 1)) ≤
      (3 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log n := by
    rw [hprod_split]
    have hstep1 : (∏ p ∈ S1, (p : ℝ) / ((p : ℝ) - 1)) *
        (∏ p ∈ S2, (p : ℝ) / ((p : ℝ) - 1)) ≤
        (64 / 10) * ((Real.log x / Real.log 1000) * Real.exp err) := by
      have htail_nonneg : 0 ≤ ∏ p ∈ S2, (p : ℝ) / ((p : ℝ) - 1) := by
        apply Finset.prod_nonneg
        intro p hp
        have hpP : Nat.Prime p := (Finset.mem_filter.mp hp).2
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
        have hp0 : (0 : ℝ) < p := by linarith
        have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
      have htail' : (∏ p ∈ S2, (p : ℝ) / ((p : ℝ) - 1)) ≤
          (Real.log x / Real.log 1000) * Real.exp err := by
        simpa only [herrdef] using htail_le
      exact mul_le_mul hfirst htail' htail_nonneg (by norm_num)
    have hstep2 : (64 / 10) * ((Real.log x / Real.log 1000) * Real.exp err) ≤
        (64 / 10) * (((Real.log n * (10002 / 10000)) / (69 / 10)) *
          (2000 / 1429)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hlogdiv_le hexp_err_le (Real.exp_pos err).le
        (div_nonneg (mul_nonneg hlogn_nonneg (by norm_num)) (by norm_num))
    have hstep3 : (64 / 10) * (((Real.log n * (10002 / 10000)) / (69 / 10)) *
          (2000 / 1429)) =
        ((64 / 10) * ((10002 / 10000) / (69 / 10) * (2000 / 1429))) * Real.log n := by
      ring
    have hstep4 : ((64 / 10) * ((10002 / 10000) / (69 / 10) * (2000 / 1429))) *
          Real.log n ≤ ((3 / 4 : ℝ) * (177 / 100)) * Real.log n :=
      mul_le_mul_of_nonneg_right hconst_le hlogn_nonneg
    have hstep5 : ((3 / 4 : ℝ) * (177 / 100)) * Real.log n ≤
        (3 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log n := by
      have h := mul_le_mul_of_nonneg_left hexp_gamma_lo (by norm_num : (0 : ℝ) ≤ 3 / 4)
      exact mul_le_mul_of_nonneg_right h hlogn_nonneg
    linarith [hstep1, hstep2, hstep3, hstep4, hstep5]
  simpa only [hSt] using htotal_le

/-- LEAF. The product of `p / (p - 1)` over the prime factors of `mprod n`
strictly larger than `n + 1` is at most `4 / 3` for `n ≥ 9`. -/
theorem liu_liu_wang215_large_x7q2k (n : ℕ) (hn : 9 ≤ n) :
    (∏ p ∈ (LeanLab.HeathBrownPuchta.SReduction.mprod n).primeFactors.filter
        (fun p => n + 1 < p),
        (p : ℝ) / ((p : ℝ) - 1)) ≤
      (4 / 3 : ℝ) := by
  sorry

private theorem liu_liu_wang215_odd_prime_dvd_mprod_x7q2k (n p : ℕ)
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hpn : p ≤ n + 1) :
    p ∣ LeanLab.HeathBrownPuchta.SReduction.mprod n := by
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    omega
  have he1 : 1 ≤ p - 1 := by omega
  have hen : p - 1 ≤ n := by omega
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr (by
      intro h
      have h2 := hp.two_le
      exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) h) h2))
  have hmod : 2 ^ (p - 1) ≡ 1 [MOD p] :=
    Nat.ModEq.pow_card_sub_one_eq_one hp hcop
  have hpow : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  have hdvd : p ∣ 2 ^ (p - 1) - 1 := by
    rw [← Nat.modEq_iff_dvd' hpow]
    exact hmod.symm
  exact hdvd.trans (LeanLab.HeathBrownPuchta.SReduction.dvd_mprod he1 hen)

private theorem liu_liu_wang215_factor_nonneg_x7q2k (n p : ℕ)
    (hp : p ∈ (LeanLab.HeathBrownPuchta.SReduction.mprod n).primeFactors) :
    (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    intro h
    exact LeanLab.HeathBrownPuchta.SReduction.mprod_odd n
      (h ▸ Nat.dvd_of_mem_primeFactors hp)
  have hp3 : 3 ≤ p := by
    have h2 := hpr.two_le
    omega
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  exact div_nonneg (Nat.cast_nonneg p) (by linarith)

private theorem liu_liu_wang215_small_factor_nonneg_x7q2k (n p : ℕ)
    (hp : p ∈ (Finset.range (n + 2)).filter (fun p => Nat.Prime p ∧ p ≠ 2)) :
    (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hmem := Finset.mem_filter.mp hp
  have hpr : Nat.Prime p := hmem.2.1
  have hp2 : p ≠ 2 := hmem.2.2
  have hp3 : 3 ≤ p := by
    have h2 := hpr.two_le
    omega
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  exact div_nonneg (Nat.cast_nonneg p) (by linarith)

private theorem liu_liu_wang215_filter_eq_x7q2k (n : ℕ) (hn : 9 ≤ n) :
    (LeanLab.HeathBrownPuchta.SReduction.mprod n).primeFactors.filter
        (fun p => ¬ n + 1 < p) =
      (Finset.range (n + 2)).filter (fun p => Nat.Prime p ∧ p ≠ 2) := by
  apply Finset.ext
  intro p
  constructor
  · intro hp
    rw [Finset.mem_filter] at hp
    have hpr := Nat.prime_of_mem_primeFactors hp.1
    have hp2 : p ≠ 2 := by
      intro h
      exact LeanLab.HeathBrownPuchta.SReduction.mprod_odd n
        (h ▸ Nat.dvd_of_mem_primeFactors hp.1)
    have hle : p ≤ n + 1 := by omega
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hpr, hp2⟩
  · intro hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hlt, hpr, hp2⟩ := hp
    have hle : p ≤ n + 1 := by omega
    have hdvd := liu_liu_wang215_odd_prime_dvd_mprod_x7q2k n p hpr hp2 hle
    have hmem : p ∈ (LeanLab.HeathBrownPuchta.SReduction.mprod n).primeFactors :=
      (Nat.mem_primeFactors).mpr
        ⟨hpr, hdvd, LeanLab.HeathBrownPuchta.SReduction.mprod_ne_zero n⟩
    rw [Finset.mem_filter]
    exact ⟨hmem, by omega⟩

/-- Assembly of `liu_liu_wang215` from its three split leaves. -/
theorem liu_liu_wang215_split : LeanLab.HeathBrownPuchta.SReduction.LLW := by
  intro n hn
  have hfac := liu_liu_wang215_phi_factor_x7q2k n
  have hsplit := Finset.prod_filter_mul_prod_filter_not
    ((LeanLab.HeathBrownPuchta.SReduction.mprod n).primeFactors)
    (fun p => n + 1 < p)
    (fun p : ℕ => (p : ℝ) / ((p : ℝ) - 1))
  have hset := liu_liu_wang215_filter_eq_x7q2k n hn
  have hprod_eq :
      (∏ p ∈ (LeanLab.HeathBrownPuchta.SReduction.mprod n).primeFactors,
          (p : ℝ) / ((p : ℝ) - 1)) =
        (∏ p ∈ (Finset.range (n + 2)).filter (fun p => Nat.Prime p ∧ p ≠ 2),
            (p : ℝ) / ((p : ℝ) - 1)) *
          (∏ p ∈ (LeanLab.HeathBrownPuchta.SReduction.mprod n).primeFactors.filter
              (fun p => n + 1 < p),
              (p : ℝ) / ((p : ℝ) - 1)) := by
    rw [← hsplit, hset]
    ring
  have hsmall := liu_liu_wang215_small_x7q2k n hn
  have hlarge := liu_liu_wang215_large_x7q2k n hn
  have hsmall_nn :
      (0 : ℝ) ≤ ∏ p ∈ (Finset.range (n + 2)).filter (fun p => Nat.Prime p ∧ p ≠ 2),
          (p : ℝ) / ((p : ℝ) - 1) :=
    Finset.prod_nonneg (fun p hp => liu_liu_wang215_small_factor_nonneg_x7q2k n p hp)
  have hlarge_nn :
      (0 : ℝ) ≤ ∏ p ∈ (LeanLab.HeathBrownPuchta.SReduction.mprod n).primeFactors.filter
          (fun p => n + 1 < p), (p : ℝ) / ((p : ℝ) - 1) :=
    Finset.prod_nonneg (fun p hp => by
      have hmem := (Finset.mem_filter.mp hp).1
      exact liu_liu_wang215_factor_nonneg_x7q2k n p hmem)
  have hlog_nn : (0 : ℝ) ≤ Real.log n := by
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hrhs_nn :
      (0 : ℝ) ≤ (3 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log n := by
    positivity
  have hmul := mul_le_mul hsmall hlarge hlarge_nn hrhs_nn
  have hrhs_eq :
      ((3 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log n) * (4 / 3) =
        Real.exp Real.eulerMascheroniConstant * Real.log n := by
    ring
  calc
    (LeanLab.HeathBrownPuchta.SReduction.mprod n : ℝ) /
        (Nat.totient (LeanLab.HeathBrownPuchta.SReduction.mprod n) : ℝ)
        = ∏ p ∈ (LeanLab.HeathBrownPuchta.SReduction.mprod n).primeFactors,
            (p : ℝ) / ((p : ℝ) - 1) := hfac
    _ = (∏ p ∈ (Finset.range (n + 2)).filter (fun p => Nat.Prime p ∧ p ≠ 2),
            (p : ℝ) / ((p : ℝ) - 1)) *
          (∏ p ∈ (LeanLab.HeathBrownPuchta.SReduction.mprod n).primeFactors.filter
              (fun p => n + 1 < p),
              (p : ℝ) / ((p : ℝ) - 1)) := hprod_eq
    _ ≤ ((3 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log n) * (4 / 3) := hmul
    _ = Real.exp Real.eulerMascheroniConstant * Real.log n := hrhs_eq

end LeanLab.HeathBrownPuchta.Decomp130
