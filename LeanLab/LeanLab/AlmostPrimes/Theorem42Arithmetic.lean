import LeanLab.AlmostPrimes.Burst8P2
import LeanLab.ChenExplicit.TwinCNumeric
import LeanLab.Helfgott2013.GammaFine

/-!
Arithmetic for Johnston and Starichkova, arXiv:2208.01229v3, pp. 11 to 13.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.AlmostPrimes.Theorem42Arithmetic

open LeanLab.AlmostPrimes.Burst4Split LeanLab.AlmostPrimes.Burst8P2 Real Finset

/-- A Taylor lower bound for the logarithm of the printed starting point. -/
theorem log_X2_ge_2690 : (2690 : ℝ) ≤ log X2v3 := by
  have hsplit : exp 7.9 = exp 1 ^ 7 * exp 0.9 := by
    rw [← exp_nat_mul, ← exp_add]
    norm_num
  have hsmall : (2.455 : ℝ) ≤ exp 0.9 := by
    have ht := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.9) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at ht
    linarith
  have hpow : (2.71828 : ℝ) ^ 7 ≤ exp 1 ^ 7 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 7
  rw [log_X2, L0, hsplit]
  calc
    (2690 : ℝ) ≤ 2.71828 ^ 7 * 2.455 := by norm_num
    _ ≤ exp 1 ^ 7 * exp 0.9 := mul_le_mul hpow hsmall (by norm_num) (by positivity)

/-- The logarithm of x₁ takes its least value at the printed starting point on this range. -/
theorem log_x1_lower {x : ℝ} (hx : X2v3 ≤ x) :
    log X2v3 - 39.5 ≤ log (x1 x) := by
  have hXpos : 0 < X2v3 := exp_pos _
  have hxpos := hXpos.trans_le hx
  have hL : log X2v3 ≤ log x := log_le_log hXpos hx
  have hLpos : 0 < log x := by linarith [log_X2_ge_2690]
  have h0 : 0 < log X2v3 := by linarith [log_X2_ge_2690]
  have hlog : log (log X2v3) = 7.9 := by rw [log_X2, L0, log_exp]
  have hdiff : log (log x) - 7.9 ≤ (log x - log X2v3) / log X2v3 := by
    have hb := log_le_sub_one_of_pos (div_pos hLpos h0)
    rw [log_div hLpos.ne' h0.ne', hlog] at hb
    rwa [sub_div, div_self h0.ne']
  have hratio : (log x - log X2v3) / log X2v3 ≤ (log x - log X2v3) / 5 :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hL) (by norm_num)
      (by linarith [log_X2_ge_2690])
  rw [log_x1_eq hxpos hLpos]
  linarith

/-- The logarithmic cutoff condition holds throughout the printed range at Y₀ = 7.8852. -/
theorem loglog_x1_gt_78852 {x : ℝ} (hx : X2v3 ≤ x) :
    7.8852 < log (log (x1 x)) := by
  have hstep : (1.01490952 : ℝ) ≤ exp 0.0148 := by
    have ht := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.0148) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at ht
    linarith
  have hs : 1.01490952 * exp 7.8852 ≤ log X2v3 := by
    calc
      1.01490952 * exp 7.8852 ≤ exp 0.0148 * exp 7.8852 :=
        mul_le_mul_of_nonneg_right hstep (exp_pos _).le
      _ = log X2v3 := by rw [log_X2, L0, ← exp_add]; norm_num
  have h : exp 7.8852 < log (x1 x) := by linarith [log_x1_lower hx, log_X2_ge_2690]
  simpa only [log_exp] using log_lt_log (exp_pos _) h

/-- Upper estimate for the logarithm at the printed starting point. -/
theorem log_X2_le_2700 : log X2v3 ≤ 2700 := by
  have hsplit : exp 7.9 = exp 1 ^ 7 * exp 0.9 := by
    rw [← exp_nat_mul, ← exp_add]
    norm_num
  have hsmall : exp 0.9 ≤ (2.46 : ℝ) := by
    have ht := Real.exp_bound' (n := 8) (by norm_num : (0 : ℝ) ≤ 0.9) (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at ht
    linarith
  have hpow : exp 1 ^ 7 ≤ (2.71829 : ℝ) ^ 7 :=
    pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) 7
  rw [log_X2, L0, hsplit]
  calc
    exp 1 ^ 7 * exp 0.9 ≤ 2.71829 ^ 7 * 2.46 :=
      mul_le_mul hpow hsmall (exp_pos _).le (by positivity)
    _ ≤ 2700 := by norm_num

/-- A valid upper bound for the value of h used in Theorem 4.2 case b. -/
theorem h_cAlpha_lt_one_div_ten_thousand : hfun cAlpha < 1e-4 := by
  have hc := cAlpha_bounds.1
  have hbase : (2970 : ℝ) ≤ exp 8 := by
    have hpow : (2.71828 : ℝ) ^ 8 ≤ exp 1 ^ 8 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 8
    rw [← exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  have hfrac : (1.23 : ℝ) ≤ exp 0.23 := by linarith [add_one_le_exp (0.23 : ℝ)]
  have he : 2970 * 1.23 ≤ exp cAlpha := by
    calc
      2970 * 1.23 ≤ exp 8 * exp 0.23 := mul_le_mul hbase hfrac (by norm_num) (exp_pos _).le
      _ = exp 8.23 := by rw [← exp_add]; norm_num
      _ ≤ exp cAlpha := exp_le_exp.mpr hc
  have hh : hfun cAlpha = 3 / cAlpha * exp (-cAlpha) := by
    simp [hfun, show ¬ cAlpha ≤ 2 by linarith, show ¬ cAlpha ≤ 3 by linarith]
  rw [hh, exp_neg, ← div_eq_mul_inv, div_div,
    div_lt_iff₀ (mul_pos (by linarith) (exp_pos _))]
  have hprod := mul_le_mul hc he (by norm_num : (0 : ℝ) ≤ 2970 * 1.23) (by linarith : 0 ≤ cAlpha)
  linarith

/-- The normalizing constant in Theorem 4.2 lies between 0.729 and 0.743. -/
theorem theorem42_normalizer_bounds :
    (0.729 : ℝ) < 2 * exp (-eulerMascheroniConstant) * twinProd ∧
      2 * exp (-eulerMascheroniConstant) * twinProd < 0.743 := by
  classical
  have hprod : twinProd = LeanLab.ChenExplicit.twinC := by
    unfold twinProd LeanLab.ChenExplicit.twinC
    let s : Set ℕ := {p | p.Prime ∧ 2 < p}
    let f (p : ℕ) := (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2
    change (∏' n : ℕ, (1 + twinTerm n)) = ∏' p : s, f p
    rw [_root_.tprod_subtype s f]
    apply tprod_congr
    intro p
    by_cases hp : p.Prime ∧ 2 < p
    · simp [twinTerm, s, f, hp, sub_eq_add_neg]
    · simp [twinTerm, s, f, hp]
  rw [hprod, exp_neg]
  have hγ0 := exp_pos eulerMascheroniConstant
  have hγlo := LeanLab.Helfgott2013.GammaFine.exp_gamma_gt
  have hγhi := LeanLab.Helfgott2013.GammaFine.exp_gamma_lt
  have hlo := LeanLab.ChenExplicit.twinC_ge_065
  have hhi := LeanLab.ChenExplicit.twinC_le_06614
  have heq : 2 * (exp eulerMascheroniConstant)⁻¹ * LeanLab.ChenExplicit.twinC =
      2 * LeanLab.ChenExplicit.twinC / exp eulerMascheroniConstant := by ring
  rw [heq, lt_div_iff₀ hγ0, div_lt_iff₀ hγ0]
  constructor <;> linarith

/-- Rewriting the weaker Table 6 row with a squared log gives a coefficient above 400. -/
theorem table6_78_effective_constant_gt_400 {x : ℝ} (hx : X2v3 ≤ x) :
    400 < (0.16 : ℝ) * log (x1 x) := by
  linarith [log_x1_lower hx, log_X2_ge_2690]

/-- Bound the contribution of the weaker Table 6 row before the strong row begins. -/
theorem table6_78_small_moduli_coeff_le {x y : ℝ} (hx : X2v3 ≤ x)
    (hwindow : log (log (x1 x)) ≤ 7.9) (hy : x1 x ≤ y) (hyX : y ≤ X2v3) :
    1.1 * log (log (x1 x) ^ 7) * (0.16 * log y) ≤ 26300 := by
  have hxpos : 0 < x := (exp_pos _ : 0 < X2v3).trans_le hx
  have hlogx : 0 < log x := by linarith [log_X2_ge_2690.trans (log_le_log (exp_pos _) hx)]
  have hax : 0 < x1 x := div_pos hxpos (pow_pos hlogx 5)
  have hla : 0 < log (x1 x) := by linarith [log_x1_lower hx, log_X2_ge_2690]
  have hy1 : 1 < y := ((log_pos_iff hax.le).mp hla).trans_le hy
  have hqy : (0.16 : ℝ) * log y ≤ 432 := by
    linarith [log_X2_le_2700, log_le_log (by linarith : 0 < y) hyX]
  rw [log_pow]
  have hq : 1.1 * ((7 : ℕ) : ℝ) * log (log (x1 x)) ≤ (60.83 : ℝ) := by
    norm_num
    linarith
  calc
    _ = (1.1 * ((7 : ℕ) : ℝ) * log (log (x1 x))) * (0.16 * log y) := by ring
    _ ≤ 60.83 * 432 := mul_le_mul hq hqy (by positivity [log_pos hy1]) (by norm_num)
    _ ≤ 26300 := by norm_num

/-- With the weaker Table 6 row throughout the window, the final remainder term
alone makes the scaled case b expression negative at the printed starting point.
Here c is any remainder coefficient above the small-modulus contribution to p₂. -/
theorem theorem42_case_b_weaker_row_negative {ξ c : ℝ} (hξ : ξ ≤ 801)
    (hc : 1.1 * (7 * log (log (x1 X2v3))) * (0.16 * log (x1 X2v3)) ≤ c) :
    40 * (1 + ξ / log X2v3 ^ 2) -
      c / (2 * exp (-eulerMascheroniConstant) * twinProd * log X2v3) *
        (1.3841 * (7 * log (log (x1 X2v3))) / log (7 * log (log (x1 X2v3)))) < 0 := by
  set L := log X2v3
  set Q := 7 * log (log (x1 X2v3))
  set W := 2 * exp (-eulerMascheroniConstant) * twinProd
  have hL0 : 0 < L := by linarith [log_X2_ge_2690]
  have hW0 : 0 < W := by dsimp [W]; positivity [twinProd_pos]
  have hQlo : 55 ≤ Q := by dsimp [Q]; linarith [loglog_x1_gt_78852 (x := X2v3) le_rfl]
  have hQhi : Q ≤ 56 := by dsimp [Q]; linarith [loglog_x1_X2_lt]
  have hclo : 24000 ≤ c := by
    change 1.1 * Q * (0.16 * log (x1 X2v3)) ≤ c at hc
    have h := mul_le_mul (show 1.1 * (55 : ℝ) ≤ 1.1 * Q by linarith)
      (table6_78_effective_constant_gt_400 (x := X2v3) le_rfl).le
      (by norm_num : (0 : ℝ) ≤ 400) (by linarith : 0 ≤ 1.1 * Q)
    linarith
  have hlogQ0 : 0 < log Q := log_pos (by linarith)
  have hlogQ : log Q ≤ 5 := by
    have h56 : (56 : ℝ) ≤ exp 5 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7)
        (by linarith [exp_one_gt_d9] : (2.7 : ℝ) ≤ exp 1) 5
      rw [← exp_nat_mul] at h
      norm_num at h
      linarith
    exact (log_le_iff_le_exp (by linarith)).mpr (hQhi.trans h56)
  have hratio : (15 : ℝ) ≤ 1.3841 * Q / log Q := by
    rw [le_div_iff₀ hlogQ0]
    linarith
  have hdenom : W * L ≤ 5600 := by
    have hW2 : W ≤ 2 := by linarith [theorem42_normalizer_bounds.2]
    have h := mul_le_mul hW2 log_X2_le_2700 hL0.le
      (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hrem : (60 : ℝ) ≤ c / (W * L) * (1.3841 * Q / log Q) := by
    have hquot : (4 : ℝ) ≤ c / (W * L) := by
      rw [le_div_iff₀ (mul_pos hW0 hL0)]
      linarith
    have h := mul_le_mul hquot hratio (by norm_num : (0 : ℝ) ≤ 15) (by positivity)
    norm_num at h ⊢
    exact h
  have hxi : ξ / L ^ 2 ≤ (0.001 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [log_X2_ge_2690]
  change 40 * (1 + ξ / L ^ 2) - c / (W * L) * (1.3841 * Q / log Q) < 0
  linarith

/-- The sifted set in Section 2 is the coprimality filter for the paper's product P of z. -/
theorem siftedSet_eq_filter_coprime (N : ℕ) (z : ℝ) :
    siftedSet N z =
      (setA N).filter (fun a =>
        Nat.Coprime (∏ q ∈ (Nat.primesBelow ⌈z⌉₊).filter (fun q => ¬ q ∣ N), q) a) := by
  classical
  ext a
  rw [siftedSet, Finset.mem_filter, Finset.mem_filter, Nat.coprime_prod_left_iff]
  refine and_congr_right (fun _ => ?_)
  simp only [Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_ceil]
  constructor
  · intro hs q hq
    exact (hq.1.2.coprime_iff_not_dvd).2 (hs q hq.1.2 hq.1.1 hq.2)
  · intro hs q hq hz hd
    exact hq.coprime_iff_not_dvd.mp (hs q ⟨⟨hz, hq⟩, hd⟩)


/-- There is an even integer in the uncovered range satisfying all the other conditions
in display 4.3. -/
theorem even_at_printed_cutoff :
    ∃ N : ℕ, Even N ∧ X2v3 ≤ (N : ℝ) ∧ Conditions43 N ∧ log (log (x1 N)) < 7.9 := by
  let N : ℕ := 2 * ⌈X2v3 / 2⌉₊
  have hX0 : 0 < X2v3 := exp_pos _
  have hX2 : 2 ≤ X2v3 := by linarith [paramConditions43.1]
  have hNcast : (N : ℝ) = 2 * (⌈X2v3 / 2⌉₊ : ℝ) := by simp [N]
  have hN : X2v3 ≤ (N : ℝ) := by
    rw [hNcast]
    linarith [Nat.le_ceil (X2v3 / 2)]
  have hN' : (N : ℝ) ≤ 2 * X2v3 := by
    rw [hNcast]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ X2v3 / 2 by positivity)]
  have hNe : Even N := by
    refine ⟨⌈X2v3 / 2⌉₊, ?_⟩
    omega
  have hL : log X2v3 ≤ log N := log_le_log hX0 hN
  have hL0 : 0 < log X2v3 := by linarith [log_X2_ge_2690]
  have hL' : log N ≤ log X2v3 + 1 := by
    have h := log_le_log (hX0.trans_le hN) hN'
    rw [log_mul (two_ne_zero) hX0.ne'] at h
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hLL : (7.9 : ℝ) ≤ log (log N) := by
    have h := log_le_log hL0 hL
    rwa [log_X2, L0, log_exp] at h
  have hxL : log (x1 N) < log X2v3 := by
    rw [log_x1_eq (hX0.trans_le hN) (hL0.trans_le hL)]
    linarith
  refine ⟨N, hNe, hN, conditions43 N hN, ?_⟩
  have h := log_lt_log (show 0 < log (x1 N) by linarith [log_x1_lower hN, log_X2_ge_2690]) hxL
  rwa [log_X2, L0, log_exp] at h


/-- The largest prime entering epsilon one in Theorem 4.2 is 13 at the printed cutoff. -/
theorem epsilon_one_cutoff :
    IsGreatest {p : ℕ | Nat.Prime p ∧
      ((∏ q ∈ (Nat.primesLE p).filter (fun q => 2 < q), q : ℕ) : ℝ) ≤
        log (x1 X2v3) ^ (1.3 : ℝ)} 13 := by
  have hprod13 : (∏ q ∈ (Nat.primesLE 13).filter (fun q => 2 < q), q : ℕ) = 15015 := by
    decide +kernel
  have hprod17 : (∏ q ∈ (Nat.primesLE 17).filter (fun q => 2 < q), q : ℕ) = 255255 := by
    decide +kernel
  set t := log (x1 X2v3)
  have htlo : 2650 ≤ t := by linarith [log_x1_lower (x := X2v3) le_rfl, log_X2_ge_2690]
  have ht0 : 0 ≤ t := by linarith
  have htup : t ≤ 2800 := by
    have hL : 0 < log X2v3 := by linarith [log_X2_ge_2690]
    have hLL : log (log X2v3) = 7.9 := by rw [log_X2, L0, log_exp]
    rw [show t = log X2v3 - 5 * log (log X2v3) by
      exact log_x1_eq (exp_pos _) hL, hLL]
    linarith [log_X2_le_2700]
  have hpow : (t ^ (1.3 : ℝ)) ^ (10 : ℕ) = t ^ (13 : ℕ) := by
    rw [← rpow_natCast, ← rpow_mul ht0]
    norm_num [show (1.3 : ℝ) * (10 : ℝ) = (13 : ℕ) by norm_num, rpow_natCast]
  have hlow : (15015 : ℝ) ≤ t ^ (1.3 : ℝ) := by
    rw [← pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : (10 : ℕ) ≠ 0), hpow]
    exact (show (15015 : ℝ) ^ (10 : ℕ) ≤ (2650 : ℝ) ^ (13 : ℕ) by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) htlo 13)
  have hupper : t ^ (1.3 : ℝ) < 255255 := by
    rw [← pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (10 : ℕ) ≠ 0), hpow]
    exact (pow_le_pow_left₀ ht0 htup 13).trans_lt (by norm_num)
  refine ⟨⟨by decide, by simpa only [hprod13, Nat.cast_ofNat] using hlow⟩, ?_⟩
  intro p hp
  obtain ⟨hp, hprod⟩ := hp
  by_contra h
  have hp17 : 17 ≤ p := by
    by_contra hn
    push Not at h hn
    interval_cases p <;> norm_num at hp
  have hsubset : (Nat.primesLE 17).filter (fun q => 2 < q) ⊆ (Nat.primesLE p).filter (fun q => 2 < q) := by
    refine filter_subset_filter _ ?_
    intro q hq
    simp only [Nat.primesLE, Nat.mem_primesBelow] at hq ⊢
    exact ⟨by omega, hq.2⟩
  have hle := prod_le_prod_of_subset_of_one_le (f := fun q : ℕ => q) hsubset (fun q hq _ => by
    have hq2 := (mem_filter.mp hq).2
    omega)
  rw [hprod17] at hle
  have hle' : (255255 : ℝ) ≤
      ((∏ q ∈ (Nat.primesLE p).filter (fun q => 2 < q), q : ℕ) : ℝ) := by exact_mod_cast hle
  exact (not_le_of_gt hupper) (hle'.trans hprod)

/-- The multiples of d in A are the primes in the class of N, with prime divisors of N removed. -/
theorem card_setA_dvd_eq (N d : ℕ) (hN : N ≠ 0) :
    ((setA N).filter (fun a => d ∣ a)).card =
      ((Nat.primesLE N).filter (fun p => p ≡ N [MOD d])).card -
        (N.primeFactors.filter (fun p => p ≡ N [MOD d])).card := by
  classical
  let P := (Nat.primesLE N).filter (fun p => p ≡ N [MOD d])
  let Q := N.primeFactors.filter (fun p => p ≡ N [MOD d])
  have hQP : Q ⊆ P := by
    intro p hp
    obtain ⟨hpQ, hmod⟩ := mem_filter.mp hp
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hpQ
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdvd, hprime⟩, hmod⟩
  have hpre : (((range (N + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N)).filter
      (fun p => d ∣ N - p)) = P \ Q := by
    ext p
    simp only [P, Q, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Nat.mem_primesLE,
      Nat.mem_primeFactors, Nat.lt_succ_iff]
    by_cases hp : p ≤ N
    · rw [← Nat.modEq_iff_dvd' hp]
      tauto
    · simp [hp]
  unfold setA
  rw [filter_image, hpre, card_image_of_injOn, card_sdiff_of_subset hQP]
  intro p hp q hq he
  have hp' : p ∈ P \ Q := hp
  have hq' : q ∈ P \ Q := hq
  have hpn := (Nat.mem_primesLE.mp (mem_filter.mp (mem_sdiff.mp hp').1).1).1
  have hqn := (Nat.mem_primesLE.mp (mem_filter.mp (mem_sdiff.mp hq').1).1).1
  change N - p = N - q at he
  omega

/-- Exact cardinality of A, the first line in the proof of Lemma 3.1. -/
theorem card_setA_eq (N : ℕ) (hN : N ≠ 0) :
    (setA N).card = Nat.primeCounting N - N.primeFactors.card := by
  have he (s : Finset ℕ) : s.filter (fun p => p ≡ N [MOD 1]) = s := by
    ext p
    simp [Nat.ModEq, Nat.mod_one]
  have hc := card_setA_dvd_eq N 1 hN
  rw [he, he, Nat.primesLE_card_eq_primeCounting] at hc
  simpa using hc

/-- The sieve remainder in BJS display 123. -/
theorem setA_remainder_eq (N d : ℕ) (hN : N ≠ 0) :
    (((setA N).filter (fun a => d ∣ a)).card : ℝ) - (setA N).card / (d.totient : ℝ) =
      (((Nat.primesLE N).filter (fun p => p ≡ N [MOD d])).card : ℝ) -
        (N.primeFactors.filter (fun p => p ≡ N [MOD d])).card -
        ((Nat.primeCounting N : ℝ) - N.primeFactors.card) / (d.totient : ℝ) := by
  have hsubset : N.primeFactors ⊆ Nat.primesLE N := by
    intro p hp
    obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdiv, hprime⟩
  have htotal := card_le_card hsubset
  rw [Nat.primesLE_card_eq_primeCounting] at htotal
  have hclass := card_le_card (filter_subset_filter (fun p => p ≡ N [MOD d]) hsubset)
  rw [card_setA_dvd_eq N d hN, card_setA_eq N hN, Nat.cast_sub htotal, Nat.cast_sub hclass]

theorem exp_two_le_eight : exp 2 ≤ 8 := by
  have he : exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
  rw [he]
  have h := pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 2.72) 2
  linarith

/-- The last term of c₄ and c₄ star in Section 2.1 is less than one. -/
theorem theorem42_remainder_tail_lt_one :
    0.9 * sqrt (x1 X2v3) * log X2v3 ^ 4 /
      (X2v3 * log (x1 X2v3) ^ 7 * log (log X2v3)) < 1 := by
  have hx0 : 0 < X2v3 := exp_pos _
  have hx1 : 1 ≤ X2v3 := by
    unfold X2v3
    exact one_le_exp (exp_pos _).le
  have hL0 : 0 < log X2v3 := by linarith [log_X2_ge_2690]
  have hl : 2650 ≤ log (x1 X2v3) := by linarith [log_x1_lower (x := X2v3) le_rfl, log_X2_ge_2690]
  have hLL : log (log X2v3) = 7.9 := by rw [log_X2, L0, log_exp]
  have ha : x1 X2v3 ≤ X2v3 := by
    unfold x1
    exact div_le_self hx0.le (one_le_pow₀ (by linarith [log_X2_ge_2690]))
  have hs := (sqrt_le_sqrt ha).trans (sqrt_le_self_iff.mpr (Or.inr hx1))
  have hnum : 0.9 * sqrt (x1 X2v3) ≤ X2v3 := by linarith [sqrt_nonneg (x1 X2v3)]
  have hpower : log X2v3 ^ 4 < log (x1 X2v3) ^ 7 * 7.9 := by
    calc
      _ ≤ (2700 : ℝ) ^ 4 := pow_le_pow_left₀ hL0.le log_X2_le_2700 4
      _ < (2650 : ℝ) ^ 7 * 7.9 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) hl 7) (by norm_num)
  rw [hLL, mul_assoc X2v3, div_lt_one (by positivity : 0 < X2v3 * (log (x1 X2v3) ^ 7 * 7.9))]
  exact (mul_le_mul_of_nonneg_right hnum (by positivity)).trans_lt
    (mul_lt_mul_of_pos_left hpower hx0)

/-- Convert upper bounds for the remainder coefficients into the two scaled sieve budgets. -/
theorem theorem42_remainder_budgets {x c cstar : ℝ} (hx : X2v3 ≤ x)
    (hc : c ≤ 3700) (hcs : cstar ≤ 3550) :
    c / (2 * exp (-eulerMascheroniConstant) * twinProd * log x) ≤ 1.9 ∧
      cstar / (2 * exp (-eulerMascheroniConstant) * twinProd * log x) *
        (1.3841 * log (log (x1 x) ^ 7) / log (log (log (x1 x) ^ 7))) ≤ 34.7 := by
  set W := 2 * exp (-eulerMascheroniConstant) * twinProd
  set L := log x
  set Q := 7 * log (log (x1 x))
  have hW : (0.729 : ℝ) ≤ W := theorem42_normalizer_bounds.1.le
  have hW0 : 0 < W := by linarith
  have hx0 : 0 < x := (exp_pos _ : 0 < X2v3).trans_le hx
  have hLlo : 2690 ≤ L := log_X2_ge_2690.trans (log_le_log (exp_pos _) hx)
  have hL0 : 0 < L := by linarith
  have hWL : (0.729 : ℝ) * 2690 ≤ W * L :=
    mul_le_mul hW hLlo (by norm_num) hW0.le
  constructor
  · calc
      c / (W * L) ≤ 3700 / (W * L) := div_le_div_of_nonneg_right hc (by positivity)
      _ ≤ 3700 / (0.729 * 2690) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hWL
      _ ≤ 1.9 := by norm_num
  have hQ : 55 ≤ Q := by dsimp [Q]; linarith [loglog_x1_gt_78852 hx]
  have hQ0 : 0 < Q := by linarith
  have hlogQ : 4 ≤ log Q := by
    apply (le_log_iff_exp_le hQ0).mpr
    have hpow := pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 2.72) 4
    rw [← exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  have hlogQ0 : 0 < log Q := by linarith
  have hx1L : log (x1 x) ≤ L := by
    rw [log_x1_eq hx0 hL0]
    have : 0 ≤ log L := log_nonneg (by linarith)
    linarith
  have hx1L0 : 0 < log (x1 x) := by linarith [log_x1_lower hx, log_X2_ge_2690]
  have hQup : Q ≤ 7 * log L := by dsimp [Q]; linarith [log_le_log hx1L0 hx1L]
  have hlog2690 : log (2690 : ℝ) ≤ 7.9 := by
    have h := log_X2_ge_2690
    rw [log_X2, L0] at h
    exact (log_le_iff_le_exp (by norm_num)).mpr h
  have he : exp 1 ≤ (2690 : ℝ) := by linarith [exp_one_lt_d9]
  have hanti := log_div_self_antitoneOn (show (2690 : ℝ) ∈ Set.Ici (exp 1) from he)
    (show L ∈ Set.Ici (exp 1) from he.trans hLlo) hLlo
  have hQdiv : Q / L ≤ (55.3 : ℝ) / 2690 := by
    calc
      Q / L ≤ (7 * log L) / L := div_le_div_of_nonneg_right hQup hL0.le
      _ = 7 * (log L / L) := by ring
      _ ≤ 7 * (log 2690 / 2690) := mul_le_mul_of_nonneg_left hanti (by norm_num)
      _ ≤ 55.3 / 2690 := by linarith
  have hrat : 1.3841 * (Q / L) / log Q ≤ 1.3841 * (55.3 / 2690) / 4 := by
    calc
      _ ≤ 1.3841 * (55.3 / 2690) / log Q :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQdiv (by norm_num)) hlogQ0.le
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogQ
  have hcoeff : cstar / W ≤ 3550 / 0.729 := by
    calc
      _ ≤ 3550 / W := div_le_div_of_nonneg_right hcs hW0.le
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hW
  simp only [log_pow, Nat.cast_ofNat]
  change cstar / (W * L) * (1.3841 * Q / log Q) ≤ 34.7
  calc
    _ = (cstar / W) * (1.3841 * (Q / L) / log Q) := by ring
    _ ≤ (3550 / 0.729) * (1.3841 * (55.3 / 2690) / 4) :=
      mul_le_mul hcoeff hrat (by positivity) (by norm_num)
    _ ≤ 34.7 := by norm_num

/-- The hypothesis on the scaled remainder in case a gives a coefficient of at least 38. -/
theorem case_a_margin {L ξ f R : ℝ} (hL : 2690 ≤ L) (hξ : ξ ≤ 801)
    (hf : 1 - 1.05e-4 ≤ f) (hR : R ≤ 1.9) :
    38 ≤ 40 * (1 - ξ / L ^ 2) * (f - (5.543e-4 * 114) * (exp 2 * hfun 10)) - R := by
  have hL0 : 0 < L := by linarith
  have hfrac : ξ / L ^ 2 ≤ 0.0002 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hh := mul_le_mul exp_two_le_eight h10_le
    (show 0 ≤ hfun 10 by norm_num [hfun]; positivity) (by norm_num : (0 : ℝ) ≤ 8)
  have hb : (0.998 : ℝ) ≤ f - (5.543e-4 * 114) * (exp 2 * hfun 10) := by linarith
  have hp := mul_le_mul (show (39.99 : ℝ) ≤ 40 * (1 - ξ / L ^ 2) by linarith) hb
    (by norm_num : (0 : ℝ) ≤ 0.998) (show 0 ≤ 40 * (1 - ξ / L ^ 2) by linarith)
  linarith

/-- With the corrected bound on h and the stated remainder budget, the scaled case b
expression is at least five. -/
theorem case_b_margin {L ξ f F a R : ℝ} (hL : 2690 ≤ L) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 801)
    (hf : 1 - 1.05e-4 ≤ f) (hF : F - 1 ≤ 5e-6)
    (ha0 : 0 ≤ a) (ha : a ≤ 0.005) (hR : R ≤ 34.7) :
    5 ≤ 40 * (1 + ξ / L ^ 2) *
      (f - (1 / 11) * (1 - f)
        - ((1 + 1 / 11) * 5.543e-4 * 114) * (exp 2 * hfun cAlpha)
        - (3 / 11 + a) * (max (1 - f) (F - 1) + (5.543e-4 * 113) * (exp 2 * hfun cAlpha))
        - a - 2 * (ξ / L ^ 2)) - R := by
  have hL0 : 0 < L := by linarith
  have hfrac0 : 0 ≤ ξ / L ^ 2 := by positivity
  have hfrac : ξ / L ^ 2 ≤ 0.00015 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hc := cAlpha_bounds.1
  have hh0 : 0 ≤ hfun cAlpha := by
    have hs : hfun cAlpha = 3 / cAlpha * exp (-cAlpha) := by
      simp [hfun, show ¬ cAlpha ≤ 2 by linarith, show ¬ cAlpha ≤ 3 by linarith]
    rw [hs]
    have : 0 < cAlpha := by linarith
    positivity
  have he := mul_le_mul exp_two_le_eight h_cAlpha_lt_one_div_ten_thousand.le hh0
    (by norm_num : (0 : ℝ) ≤ 8)
  have hm : max (1 - f) (F - 1) ≤ (0.000105 : ℝ) :=
    max_le (by linarith) (by linarith)
  have hm' : max (1 - f) (F - 1) + (5.543e-4 * 113) * (exp 2 * hfun cAlpha) ≤
      (0.00016 : ℝ) := by linarith
  have hcost :
      (3 / 11 + a) * (max (1 - f) (F - 1) + (5.543e-4 * 113) * (exp 2 * hfun cAlpha)) ≤
        (0.00005 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hm' (show 0 ≤ 3 / 11 + a by linarith)
    linarith
  set b := f - (1 / 11) * (1 - f)
        - ((1 + 1 / 11) * 5.543e-4 * 114) * (exp 2 * hfun cAlpha)
        - (3 / 11 + a) * (max (1 - f) (F - 1) + (5.543e-4 * 113) * (exp 2 * hfun cAlpha))
        - a - 2 * (ξ / L ^ 2)
  have hb : 0.994 ≤ b := by dsimp [b]; linarith
  have hp := mul_le_mul (show (40 : ℝ) ≤ 40 * (1 + ξ / L ^ 2) by linarith) hb
    (by norm_num : (0 : ℝ) ≤ 0.994) (show 0 ≤ 40 * (1 + ξ / L ^ 2) by linarith)
  linarith

end LeanLab.AlmostPrimes.Theorem42Arithmetic
