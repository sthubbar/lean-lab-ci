/-
Split of `lemma10_large_L` in LeanLab.BakerHarmanPintz1997.DecompJ381 into leaves.
P0069 page 24, proof of Lemma 10, the case L > qT. The sealed statement is unchanged and is
restated verbatim in `lemma10_large_L_split`.

The paper bounds ||MNL||_1 by sup |L| times ||M||_2 ||N||_2, then uses Lemma 1 for the two mean
squares and the size conditions (3.37) with (3.38) or (3.39) for the exponents.
Step 0, already proved in DecompJ381: `Reflection425.longSup_product_bound`, the Cauchy Schwarz
step from `LongSup` and the principal height condition.
Step 1, degenerate lengths, PROVED here as `leaf_large_degenerate`: if c2 M < 1 or c2 N < 1
the polynomial has only the term n = 0, which vanishes, so the product norm is 0.
Leaf 2, the mean squares: Lemma 1 with the coefficient bound (3.1) gives
||M||_2 ||N||_2 << L^B' (qT + M)^(1/2) (qT + N)^(1/2). HARD.
Leaf 3, the exponent count: (L^B + 2 L^(1/2)/T) times that bound is << x^(1/2) / L^A, from
T0 <= T <= T1, LMN = x, qT < L and (3.38) or (3.39). MEDIUM.
The assembly multiplies the three bounds. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BakerHarmanPintz1997.SPLIT_lemma10_large_L_p2_meansq

namespace LeanLab.BakerHarmanPintz1997
open Finset
open scoped Real

set_option maxHeartbeats 2400000

/-- Proved helper: a polynomial supported on n < 1, that is on n = 0 only, vanishes at
1/2 + it, since 0^(-1/2-it) = 0. -/
theorem split_large_eval_zero (P : DP) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    (h : ∀ n ∈ P.supp, (n : ℝ) < 1) : P.eval χ (half t) = 0 := by
  unfold DP.eval
  apply sum_eq_zero
  intro n hn
  have hn0 : n = 0 := by
    have := h n hn
    have : n < 1 := by exact_mod_cast this
    omega
  subst hn0
  have hne : -(half t) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp [half] at this
  simp [Complex.zero_cpow hne]

/-- PROVED, formerly planned as a leaf: page 24, the implicit convention M, N >> 1 of Lemma 10.
If c2 M < 1 or c2 N < 1 then by the length condition every n in the support is 0, the term
n^(-1/2-it) vanishes, so ||MNP||_1 = 0.
Non-vacuity: Ml = 1/(2 c2) with a nonempty support {0} is allowed by `FamOK`. -/
theorem leaf_large_degenerate :
  ∀ (B c1 c2 : ℝ) (M N : ℝ → DP) (Ml Nl : ℝ → ℝ),
    FamOK (fun x => [M x, N x]) [Ml, Nl] B c1 c2 →
    ∀ (x : ℝ) (c : Cfg) (P : DP), (c2 * Ml x < 1 ∨ c2 * Nl x < 1) →
      norm1prod [M x, N x, P] c = 0 := by
  intro B c1 c2 M N Ml Nl hfam x c P hdeg
  obtain ⟨-, hget⟩ := hfam x
  have hM : (M x).HasLen (Ml x) c1 c2 := (hget 0 (by simp) (by simp)).1
  have hN : (N x).HasLen (Nl x) c1 c2 := (hget 1 (by simp) (by simp)).1
  unfold norm1prod
  apply sum_eq_zero
  intro e he
  rcases hdeg with h | h
  · have h0 := split_large_eval_zero (M x) e.2 e.1 (fun n hn => (hM n hn).2.trans h)
    simp [h0]
  · have h0 := split_large_eval_zero (N x) e.2 e.1 (fun n hn => (hN n hn).2.trans h)
    simp [h0]

/-- LEAF: page 24, the two mean squares in the case L > qT: Lemma 1, (3.3), with (3.1) giving
G(F) << L^B'' for F at most a constant times x. HARD, it rests on the cited Lemma 1 and a
divisor sum bound. M <= c2 x / 2 follows from LMN = x, qT < L and c2 N >= 1.
Non-vacuity: any family with M, N of length about x^(1/3) and q = 1. -/
theorem leaf_large_mean_square :
  ∀ (B c1 c2 : ℝ) (M N : ℝ → DP) (Ml Nl Ll : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    FamOK (fun x => [M x, N x]) [Ml, Nl] B c1 c2 →
    (∀ x, Ml x * Nl x * Ll x = x) →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x) →
    (∀ x, ∀ c ∈ 𝒮 x, (c.q : ℝ) * c.T < Ll x) →
    ∃ B' K X0 : ℝ, 0 ≤ K ∧ ∀ x, X0 ≤ x → ∀ c ∈ 𝒮 x, 1 ≤ c2 * Ml x → 1 ≤ c2 * Nl x →
      pnorm (M x) c 2 * pnorm (N x) c 2 ≤
        K * (L x ^ B' * ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))) := by
  -- PROVED in burst-20261122 from `meanSquare_of_lemma1_P2`, CONDITIONAL ON the cited `lemma1`.
  intro B c1 c2 M N Ml Nl Ll 𝒮 hc1 hc2 hfam hprod hstd hlarge
  have hc2p : 0 < c2 := by linarith
  obtain ⟨E, K, X0, hK, hb⟩ :=
    meanSquare_of_lemma1_P2 lemma1 B c1 c2 (c2 + 1) hc1 hc2 (by linarith)
  refine ⟨E + E, K * K, max X0 3, mul_nonneg hK hK, ?_⟩
  intro x hx c hc hm hn
  have hX0 : X0 ≤ x := (le_max_left _ _).trans hx
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hLpos : 0 < L x := Real.log_pos (by linarith)
  obtain ⟨-, hget⟩ := hfam x
  have hM := hget 0 (by simp) (by simp)
  have hN := hget 1 (by simp) (by simp)
  have hst := hstd x c hc
  obtain ⟨-, hq1, -, hT2, -⟩ := hst
  have hq1' : (1 : ℝ) ≤ c.q := by exact_mod_cast hq1
  have hqT : 2 < (c.q : ℝ) * c.T := by nlinarith
  have hLl : 2 < Ll x := lt_trans hqT (hlarge x c hc)
  have hMpos : 0 < Ml x := pos_of_mul_pos_right (by linarith : 0 < c2 * Ml x) hc2p.le
  have hNpos : 0 < Nl x := pos_of_mul_pos_right (by linarith : 0 < c2 * Nl x) hc2p.le
  have hxe : (c2 + 1) * x = c2 * x + x := by ring
  have hMl : Ml x ≤ (c2 + 1) * x := by
    have h1 : 1 ≤ (c2 * Nl x) * Ll x := one_le_mul_of_one_le_of_one_le hn (by linarith)
    have h2 : Ml x * ((c2 * Nl x) * Ll x) = c2 * x := by linear_combination c2 * hprod x
    have h3 : Ml x ≤ Ml x * ((c2 * Nl x) * Ll x) := le_mul_of_one_le_right hMpos.le h1
    linarith
  have hNl : Nl x ≤ (c2 + 1) * x := by
    have h1 : 1 ≤ (c2 * Ml x) * Ll x := one_le_mul_of_one_le_of_one_le hm (by linarith)
    have h2 : Nl x * ((c2 * Ml x) * Ll x) = c2 * x := by linear_combination c2 * hprod x
    have h3 : Nl x ≤ Nl x * ((c2 * Ml x) * Ll x) := le_mul_of_one_le_right hNpos.le h1
    linarith
  have h1 := hb x hX0 (Ml x) (M x) c hM.1 hM.2 (hstd x c hc) hMl
  have h2 := hb x hX0 (Nl x) (N x) c hN.1 hN.2 (hstd x c hc) hNl
  rw [max_eq_left hMpos.le] at h1
  rw [max_eq_left hNpos.le] at h2
  have hp0 : ∀ P : DP, 0 ≤ pnorm P c 2 := fun P =>
    Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
  calc pnorm (M x) c 2 * pnorm (N x) c 2
      ≤ (K * (L x ^ E * (c.q * c.T + Ml x) ^ (1 / 2 : ℝ))) *
          (K * (L x ^ E * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))) :=
        mul_le_mul h1 h2 (hp0 _) ((hp0 _).trans h1)
    _ = K * K * (L x ^ (E + E) * ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) *
          (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))) := by
        rw [Real.rpow_add hLpos]
        ring

/-! ### Private helpers for `leaf_large_exponent`

The exponent count is pure real analysis: with `L = log x`, `T0 = exp(L^(1/3))`, `M N Ll = x`,
`q ≤ L^A0`, `T0 ≤ T ≤ x^(0.45 - 2ε/3)` and `qT < Ll`, every degenerate case of the product
`(L^B + 2 Ll^(1/2)/T) L^B' ((qT+M)^(1/2) (qT+N)^(1/2))` is controlled by `x^(1/2)/T0^(1/2)`,
and `T0^(1/2) = exp(L^(1/3)/2)` beats every fixed power of `L`. -/

/-- Proved helper: `(a + b)^(1/2) ≤ a^(1/2) + b^(1/2)` for nonnegative `a`, `b`. -/
private theorem rpow_half_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (1 / 2 : ℝ) ≤ a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) := by
  have hnn : 0 ≤ Real.sqrt a + Real.sqrt b := by positivity
  have hsq : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    have hc : 0 ≤ Real.sqrt a * Real.sqrt b :=
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
    linarith
  have h : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    calc Real.sqrt (a + b) ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt a + Real.sqrt b := Real.sqrt_sq hnn
  simpa only [Real.sqrt_eq_rpow] using h

/-- Proved helper: `t^(1/2) / t = 1 / t^(1/2)` for `t > 0`. -/
private theorem rpow_half_div_self {t : ℝ} (ht : 0 < t) :
    t ^ (1 / 2 : ℝ) / t = 1 / t ^ (1 / 2 : ℝ) := by
  have hsq : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by
    rw [← Real.rpow_add ht, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  rw [div_eq_div_iff ht.ne' (ne_of_gt (Real.rpow_pos_of_pos ht _)), one_mul]
  exact hsq

/-- Proved helper: `exp(L^(1/3)/2) = T0^(1/2)`. -/
private theorem T0_rpow_half (x : ℝ) :
    T0 x ^ (1 / 2 : ℝ) = Real.exp (L x ^ (1 / 3 : ℝ) / 2) := by
  rw [T0, ← Real.exp_mul]
  congr 1
  ring

/-- Proved helper: every fixed power of `L`, times any fixed constant, is dominated by
`T0^(1/2) = exp(L^(1/3)/2)` — this is where `T0` beats all powers of `L`. -/
private theorem eventually_const_mul_L_pow_le_T0_half (P C : ℝ) (hC : 0 < C) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → C * L x ^ P ≤ T0 x ^ (1 / 2 : ℝ) := by
  set m : ℕ := ⌈3 * P⌉₊ + 1 with hm
  have hm3P1 : 3 * P + 1 ≤ (m : ℝ) := by
    have h1 : 3 * P ≤ ((⌈3 * P⌉₊ : ℕ) : ℝ) := Nat.le_ceil (3 * P)
    have h2 : ((⌈3 * P⌉₊ : ℕ) : ℝ) + 1 = (m : ℝ) := by rw [hm]; push_cast; ring
    linarith
  have hm3P : 3 * P ≤ (m : ℝ) := by
    have h1 : 3 * P ≤ ((⌈3 * P⌉₊ : ℕ) : ℝ) := Nat.le_ceil (3 * P)
    have h2 : ((⌈3 * P⌉₊ : ℕ) : ℝ) ≤ (m : ℝ) := by rw [hm]; push_cast; linarith
    linarith
  have hmfact : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  refine ⟨Real.exp ((2 * (C * 2 ^ (3 * P) * (m.factorial : ℝ) + 1)) ^ 3), ?_⟩
  intro x hx
  set R : ℝ := C * 2 ^ (3 * P) * (m.factorial : ℝ) + 1 with hR
  have hRc : 0 ≤ C * 2 ^ (3 * P) * (m.factorial : ℝ) := by positivity
  have hR1 : 1 ≤ R := by rw [hR]; linarith
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hLbig : (2 * R) ^ 3 ≤ L x := by
    rw [L, ← Real.log_exp ((2 * R) ^ 3)]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hLbig' : (2 * R) ^ ((3 : ℕ) : ℝ) ≤ L x := by rw [Real.rpow_natCast]; exact hLbig
  have hL0 : 0 ≤ L x := by
    have : (0 : ℝ) ≤ (2 * R) ^ 3 := by positivity
    linarith
  have h2R1 : (1 : ℝ) ≤ 2 * R := by linarith
  have h2R3 : (1 : ℝ) ≤ (2 * R) ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h2R1 3
    simpa using h
  have hL1 : 1 ≤ L x := by linarith
  set u : ℝ := L x ^ (1 / 3 : ℝ) / 2 with hu
  have h2R : 0 ≤ 2 * R := by linarith
  have hroot : 2 * R ≤ L x ^ (1 / 3 : ℝ) := by
    have h2 := Real.rpow_le_rpow (show (0 : ℝ) ≤ (2 * R) ^ ((3 : ℕ) : ℝ) by positivity) hLbig'
      (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    have heq : ((2 * R) ^ ((3 : ℕ) : ℝ)) ^ (1 / 3 : ℝ) = 2 * R := by
      rw [← Real.rpow_mul h2R, show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one]
    rwa [heq] at h2
  have hu_ge : R ≤ u := by have := hroot; rw [hu]; linarith
  have hu1 : 1 ≤ u := le_trans hR1 hu_ge
  have hu0 : 0 ≤ u := by linarith
  have hupos : 0 < u := by linarith
  have h2u : 2 * u = L x ^ (1 / 3 : ℝ) := by rw [hu]; ring
  have hLcube : L x = (2 * u) ^ (3 : ℝ) := by
    rw [h2u, ← Real.rpow_mul hL0, show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one]
  have hstep1 : C * L x ^ P = C * 2 ^ (3 * P) * u ^ (3 * P) := by
    have h1 : ((2 * u) ^ (3 : ℝ)) ^ P = (2 * u) ^ (3 * P) :=
      (Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * u) 3 P).symm
    have h2 : (2 * u) ^ (3 * P) = 2 ^ (3 * P) * u ^ (3 * P) := Real.mul_rpow (by norm_num) hu0
    rw [hLcube, h1, h2]
    ring
  have huconst : C * 2 ^ (3 * P) * (m.factorial : ℝ) ≤ u := by
    have hle : C * 2 ^ (3 * P) * (m.factorial : ℝ) ≤ R := by rw [hR]; linarith
    linarith
  have hkey : C * 2 ^ (3 * P) * u ^ (3 * P) ≤ u ^ m / (m.factorial : ℝ) := by
    have h3P : 0 ≤ u ^ (3 * P) := Real.rpow_nonneg hu0 _
    have hA : u ^ (3 * P) * (C * 2 ^ (3 * P) * (m.factorial : ℝ)) ≤ u ^ (3 * P) * u :=
      mul_le_mul_of_nonneg_left huconst h3P
    have hpu : u ^ (3 * P) * u = u ^ (3 * P + 1) := by
      calc u ^ (3 * P) * u = u ^ (3 * P) * u ^ (1 : ℝ) := by rw [Real.rpow_one u]
        _ = u ^ (3 * P + 1) := (Real.rpow_add hupos (3 * P) 1).symm
    have hB : u ^ (3 * P) * u ≤ u ^ (m : ℝ) := by
      rw [hpu]
      exact Real.rpow_le_rpow_of_exponent_le hu1 hm3P1
    have hC1 : u ^ (3 * P) * u ≤ u ^ (m : ℝ) := hB
    have hrm : u ^ (m : ℝ) = u ^ m := Real.rpow_natCast u m
    have hfin : C * 2 ^ (3 * P) * u ^ (3 * P) = u ^ (3 * P) * (C * 2 ^ (3 * P) * (m.factorial : ℝ))
        / (m.factorial : ℝ) := by
      field_simp
    rw [hfin]
    calc u ^ (3 * P) * (C * 2 ^ (3 * P) * (m.factorial : ℝ)) / (m.factorial : ℝ)
        ≤ u ^ (3 * P) * u / (m.factorial : ℝ) := by
          apply div_le_div_of_nonneg_right hA hmfact.le
      _ ≤ u ^ (m : ℝ) / (m.factorial : ℝ) := by
          apply div_le_div_of_nonneg_right hC1 hmfact.le
      _ = u ^ m / (m.factorial : ℝ) := by rw [hrm]
  calc C * L x ^ P = C * 2 ^ (3 * P) * u ^ (3 * P) := hstep1
    _ ≤ u ^ m / (m.factorial : ℝ) := hkey
    _ ≤ Real.exp u := Real.pow_div_factorial_le_exp u hu0 m
    _ = T0 x ^ (1 / 2 : ℝ) := (T0_rpow_half x).symm

/-- Proved helper: `T0^(1/2) = exp(L^(1/3)/2)` is eventually below `x^(ε/4)`. -/
private theorem eventually_T0_half_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → T0 x ^ (1 / 2 : ℝ) ≤ x ^ (ε / 4) := by
  refine ⟨Real.exp ((2 / ε) ^ (3 / 2 : ℝ)) + 1, ?_⟩
  intro x hx
  have hXpos : 0 < Real.exp ((2 / ε) ^ (3 / 2 : ℝ)) + 1 := by positivity
  have hxpos : 0 < x := lt_of_lt_of_le hXpos hx
  have hpos2ε : 0 < 2 / ε := by positivity
  have h1e : Real.exp ((2 / ε) ^ (3 / 2 : ℝ)) ≤ x := by linarith
  have hLge : (2 / ε) ^ (3 / 2 : ℝ) ≤ L x := by
    rw [L, ← Real.log_exp ((2 / ε) ^ (3 / 2 : ℝ))]
    exact Real.log_le_log (Real.exp_pos _) h1e
  have hL0 : 0 ≤ L x := le_trans (Real.rpow_nonneg hpos2ε.le _) hLge
  rw [T0_rpow_half, Real.rpow_def_of_pos hxpos]
  apply Real.exp_le_exp.mpr
  set v : ℝ := L x ^ (1 / 3 : ℝ) with hv
  have hvpos : 0 < v := by
    have h2 : (0 : ℝ) < L x := lt_of_lt_of_le (Real.rpow_pos_of_pos hpos2ε _) hLge
    rw [hv]
    exact Real.rpow_pos_of_pos h2 _
  have hv2ε : (2 / ε) ^ (1 / 2 : ℝ) ≤ v := by
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hpos2ε.le _) hLge (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    have heq : ((2 / ε) ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) = (2 / ε) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul hpos2ε.le, show (3 / 2 : ℝ) * (1 / 3) = 1 / 2 by norm_num]
    rw [heq] at h2
    rw [hv]
    exact h2
  have hsq : (2 / ε) ^ (1 / 2 : ℝ) * (2 / ε) ^ (1 / 2 : ℝ) = 2 / ε := by
    rw [← Real.rpow_add hpos2ε, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hkey : 2 ≤ ε * (v * v) := by
    have h := mul_le_mul hv2ε hv2ε (Real.rpow_nonneg hpos2ε.le _) (le_trans (Real.rpow_nonneg hpos2ε.le _) hv2ε)
    rw [hsq] at h
    have h2 : ε * (2 / ε) ≤ ε * (v * v) := mul_le_mul_of_nonneg_left h hε.le
    have h3 : ε * (2 / ε) = 2 := by field_simp
    linarith [h3 ▸ h2]
  have hv3 : v ^ 3 = L x := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hL0]
    norm_num
  have hgoal : v / 2 ≤ ε / 4 * v ^ 3 := by nlinarith [hkey, hvpos]
  calc v / 2 ≤ ε / 4 * v ^ 3 := hgoal
    _ = ε / 4 * L x := by rw [hv3]
    _ = Real.log x * (ε / 4) := by rw [L]; ring

/-- LEAF: page 24, the exponent count of the case L > qT. MEDIUM.
With MN = x/L, T0 <= T <= T1 = x^(0.45 - 2 eps/3), q <= L^A0, qT < L, M N >= T0 eventually and
(3.38) or (3.39): each of (qT)^2, qT M, qT N is at most L^c x^(1 - eps/2), MN < x/T0, and the
polar terms are at most x^(1/2) times L^c / T0^(1/2); T0 = exp(L^(1/3)) beats every power of L.
Non-vacuity: Ml = Nl = x^(0.4), Ll = x^(0.2), q = 1, T = x^(0.1) satisfy every hypothesis. -/
theorem leaf_large_exponent :
  ∀ ε : ℝ, 0 < ε → ε < 1 / 100 →
  ∀ (A0 c2 : ℝ) (Ml Nl Ll : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c2 →
    (∀ x, Ml x * Nl x * Ll x = x) →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0 ∧ T0 x ≤ c.T ∧ c.T ≤ T1 ε x) →
    (∀ x, ∀ c ∈ 𝒮 x, (c.q : ℝ) * c.T < Ll x) →
    (∀ x, max (Ml x) (x ^ (0.45 : ℝ)) * max (Nl x) (x ^ (0.225 : ℝ)) ≤ x ^ (0.775 + ε / 8) ∨
      max (Ml x) (Nl x) ≤ x ^ (0.46 + ε / 8)) →
    (∃ X1 : ℝ, ∀ x, X1 ≤ x → T0 x ≤ Ml x * Nl x) →
    ∀ B B' A : ℝ, 0 < A → ∃ C X0 : ℝ, 0 ≤ C ∧ ∀ x, X0 ≤ x → ∀ c ∈ 𝒮 x,
      1 ≤ c2 * Ml x → 1 ≤ c2 * Nl x →
      (L x ^ B + 2 * Ll x ^ (1 / 2 : ℝ) / c.T) *
        (L x ^ B' * ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))) ≤
        C * x ^ (1 / 2 : ℝ) / L x ^ A := by
  intro ε hε hε100 A0 c2 Ml Nl Ll 𝒮 hc2 hprod hstd hlarge hor hMN B B' A hA
  obtain ⟨X1, hX1⟩ := hMN
  set A1 : ℝ := max A0 0 with hA1def
  have hA1nn : 0 ≤ A1 := by rw [hA1def]; exact le_max_right _ _
  have hA0A1 : A0 ≤ A1 := by rw [hA1def]; exact le_max_left _ _
  set K : ℝ := |B| + |B'| + A1 + 1 with hKdef
  have hKnn : 0 ≤ K := by
    rw [hKdef]
    have h1 := abs_nonneg B
    have h2 := abs_nonneg B'
    linarith
  have hsumK : B + B' + A1 ≤ K := by
    have h1 : B ≤ |B| := le_abs_self B
    have h2 : B' ≤ |B'| := le_abs_self B'
    rw [hKdef]; linarith
  have hB'K : B' + A1 ≤ K := by
    have h1 : B' ≤ |B'| := le_abs_self B'
    have h2 : 0 ≤ |B| := abs_nonneg B
    rw [hKdef]; linarith
  set C1 : ℝ := 8 + 4 * Real.sqrt c2 with hC1def
  have hC1pos : 0 < C1 := by rw [hC1def]; positivity
  obtain ⟨Xg, hXg⟩ := eventually_const_mul_L_pow_le_T0_half (K + A) C1 hC1pos
  obtain ⟨Xe, hXe⟩ := eventually_T0_half_le_rpow ε hε
  refine ⟨1, max X1 (max 3 (max Xg (max Xe 1))), by norm_num, ?_⟩
  intro x hx c hc hm hn
  have hxX1 : X1 ≤ x := le_trans (le_max_left _ _) hx
  have hxa : max 3 (max Xg (max Xe 1)) ≤ x := le_trans (le_max_right _ _) hx
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hxa
  have hxb : max Xg (max Xe 1) ≤ x := le_trans (le_max_right _ _) hxa
  have hxXg : Xg ≤ x := le_trans (le_max_left _ _) hxb
  have hxc : max Xe 1 ≤ x := le_trans (le_max_right _ _) hxb
  have hxXe : Xe ≤ x := le_trans (le_max_left _ _) hxc
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hxc
  have hx0 : 0 < x := by linarith
  have hLpos : 0 < L x := by rw [L]; exact Real.log_pos (by linarith)
  have hLnn : 0 ≤ L x := hLpos.le
  have hL1 : 1 ≤ L x := by
    rw [L, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
  obtain ⟨hstdx, hQle0, hTge0, hTle0⟩ := hstd x c hc
  obtain ⟨-, hq1n, -, hTn, -⟩ := hstdx
  have hq1 : (1 : ℝ) ≤ (c.q : ℝ) := by exact_mod_cast hq1n
  have hTpos : 0 < c.T := by linarith
  have hTle : c.T ≤ x ^ (0.45 - 2 * ε / 3) := by
    have h := hTle0
    rw [T1] at h
    exact h
  have hQpos : 0 < (c.q : ℝ) := by linarith
  have hMpos : 0 < Ml x :=
    pos_of_mul_pos_right (by linarith : (0 : ℝ) < c2 * Ml x) hc2.le
  have hNpos : 0 < Nl x :=
    pos_of_mul_pos_right (by linarith : (0 : ℝ) < c2 * Nl x) hc2.le
  have hMNpos : 0 < Ml x * Nl x := mul_pos hMpos hNpos
  obtain hxMN : Ml x * Nl x * Ll x = x := hprod x
  have hLgpos : 0 < Ll x := by
    by_contra h
    push_neg at h
    have hle : Ml x * Nl x * Ll x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hMNpos.le h
    linarith
  have hT0pos : 0 < T0 x := Real.exp_pos _
  have hT0ge1 : 1 ≤ T0 x := Real.one_le_exp (Real.rpow_nonneg hLnn _)
  have hTleLg : c.T ≤ Ll x := by
    have h1 : c.T ≤ (c.q : ℝ) * c.T := by nlinarith
    linarith [hlarge x c hc]
  have hT0Lg : T0 x ≤ Ll x := le_trans hTge0 hTleLg
  have hMNle : Ml x * Nl x ≤ x / T0 x := by
    have h1 : Ml x * Nl x = x / Ll x := by
      rw [eq_div_iff (ne_of_gt hLgpos)]
      exact hxMN
    rw [h1]
    exact div_le_div_of_nonneg_left hx0.le hT0pos hT0Lg
  have hLgle : Ll x ≤ x / T0 x := by
    have h1 : Ll x = x / (Ml x * Nl x) := by
      rw [eq_div_iff (ne_of_gt hMNpos), mul_comm]
      exact hxMN
    rw [h1]
    exact div_le_div_of_nonneg_left hx0.le hT0pos (hX1 x hxX1)
  have hMle : Ml x ≤ x ^ (0.55 + ε / 8) := by
    rcases hor x with hcase | hcase
    · have h1 : Ml x * x ^ (0.225 : ℝ) ≤ x ^ (0.775 + ε / 8) := by
        have h2 : Ml x * x ^ (0.225 : ℝ) ≤
            max (Ml x) (x ^ (0.45 : ℝ)) * max (Nl x) (x ^ (0.225 : ℝ)) :=
          mul_le_mul (le_max_left _ _) (le_max_right _ _) (Real.rpow_nonneg hx0.le _)
            (le_trans hMpos.le (le_max_left _ _))
        linarith
      have h3 : Ml x ≤ x ^ (0.775 + ε / 8) / x ^ (0.225 : ℝ) :=
        (le_div_iff₀ (Real.rpow_pos_of_pos hx0 _)).mpr h1
      have h4 : x ^ (0.775 + ε / 8) / x ^ (0.225 : ℝ) = x ^ (0.775 + ε / 8 - 0.225) := by
        rw [← Real.rpow_sub hx0]
      have h5 : x ^ (0.775 + ε / 8 - 0.225) ≤ x ^ (0.55 + ε / 8) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      linarith
    · have h1 : Ml x ≤ x ^ (0.46 + ε / 8) := le_trans (le_max_left _ _) hcase
      exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hNle : Nl x ≤ x ^ (0.55 + ε / 8) := by
    rcases hor x with hcase | hcase
    · have h1 : Nl x * x ^ (0.45 : ℝ) ≤ x ^ (0.775 + ε / 8) := by
        have h3 : Nl x * x ^ (0.45 : ℝ) ≤
            max (Nl x) (x ^ (0.225 : ℝ)) * max (Ml x) (x ^ (0.45 : ℝ)) :=
          mul_le_mul (le_max_left _ _) (le_max_right _ _) (Real.rpow_nonneg hx0.le _)
            (le_trans hNpos.le (le_max_left _ _))
        rw [mul_comm (max (Nl x) (x ^ (0.225 : ℝ)))] at h3
        linarith
      have h3 : Nl x ≤ x ^ (0.775 + ε / 8) / x ^ (0.45 : ℝ) :=
        (le_div_iff₀ (Real.rpow_pos_of_pos hx0 _)).mpr h1
      have h4 : x ^ (0.775 + ε / 8) / x ^ (0.45 : ℝ) = x ^ (0.775 + ε / 8 - 0.45) := by
        rw [← Real.rpow_sub hx0]
      have h5 : x ^ (0.775 + ε / 8 - 0.45) ≤ x ^ (0.55 + ε / 8) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      linarith
    · have h1 : Nl x ≤ x ^ (0.46 + ε / 8) := le_trans (le_max_right _ _) hcase
      exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hQle : (c.q : ℝ) ≤ L x ^ A1 :=
    le_trans hQle0 (Real.rpow_le_rpow_of_exponent_le hL1 hA0A1)
  have hQTle : (c.q : ℝ) * c.T ≤ L x ^ A1 * x ^ (0.45 - 2 * ε / 3) := by
    have h1 : (c.q : ℝ) * c.T ≤ L x ^ A0 * x ^ (0.45 - 2 * ε / 3) :=
      mul_le_mul hQle0 hTle hTpos.le (Real.rpow_pos_of_pos hLpos A0).le
    have h2 : L x ^ A0 * x ^ (0.45 - 2 * ε / 3) ≤ L x ^ A1 * x ^ (0.45 - 2 * ε / 3) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL1 hA0A1)
        (Real.rpow_nonneg hx0.le _)
    linarith
  have hQTMle : (c.q : ℝ) * c.T * Ml x ≤ L x ^ A1 * x ^ (1 - ε / 2) := by
    have h1 : (c.q : ℝ) * c.T * Ml x ≤
        (L x ^ A1 * x ^ (0.45 - 2 * ε / 3)) * x ^ (0.55 + ε / 8) :=
      mul_le_mul hQTle hMle hMpos.le (by positivity)
    have h2 : (L x ^ A1 * x ^ (0.45 - 2 * ε / 3)) * x ^ (0.55 + ε / 8)
        = L x ^ A1 * x ^ (1 - 13 * ε / 24) := by
      rw [mul_assoc, ← Real.rpow_add hx0,
        show 0.45 - 2 * ε / 3 + (0.55 + ε / 8) = 1 - 13 * ε / 24 by ring]
    have h3 : L x ^ A1 * x ^ (1 - 13 * ε / 24) ≤ L x ^ A1 * x ^ (1 - ε / 2) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (Real.rpow_nonneg hLnn A1)
    linarith
  have hQTNle : (c.q : ℝ) * c.T * Nl x ≤ L x ^ A1 * x ^ (1 - ε / 2) := by
    have h1 : (c.q : ℝ) * c.T * Nl x ≤
        (L x ^ A1 * x ^ (0.45 - 2 * ε / 3)) * x ^ (0.55 + ε / 8) :=
      mul_le_mul hQTle hNle hNpos.le (by positivity)
    have h2 : (L x ^ A1 * x ^ (0.45 - 2 * ε / 3)) * x ^ (0.55 + ε / 8)
        = L x ^ A1 * x ^ (1 - 13 * ε / 24) := by
      rw [mul_assoc, ← Real.rpow_add hx0,
        show 0.45 - 2 * ε / 3 + (0.55 + ε / 8) = 1 - 13 * ε / 24 by ring]
    have h3 : L x ^ A1 * x ^ (1 - 13 * ε / 24) ≤ L x ^ A1 * x ^ (1 - ε / 2) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (Real.rpow_nonneg hLnn A1)
    linarith
  set BB : ℝ := L x ^ A1 * x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) with hBB
  have hT0hpos : 0 < T0 x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hT0pos _
  have hBB0 : 0 ≤ BB := by rw [hBB]; positivity
  have hAAsq : ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ)
      = (c.q : ℝ) * c.T := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < (c.q : ℝ) * c.T),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hxsplit0 : x ^ (0.45 - 2 * ε / 3) ≤ x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := by
    have h3 : T0 x ^ (1 / 2 : ℝ) ≤ x ^ (ε / 4) := hXe x hxXe
    have h4 : x ^ (0.45 - 2 * ε / 3) * T0 x ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      have h5 : x ^ (0.45 - 2 * ε / 3) * T0 x ^ (1 / 2 : ℝ) ≤
          x ^ (0.45 - 2 * ε / 3) * x ^ (ε / 4) :=
        mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hx0.le _)
      have h6 : x ^ (0.45 - 2 * ε / 3) * x ^ (ε / 4) = x ^ (0.45 - 2 * ε / 3 + ε / 4) :=
        (Real.rpow_add hx0 _ _).symm
      have h7 : x ^ (0.45 - 2 * ε / 3 + ε / 4) ≤ x ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      linarith
    exact (le_div_iff₀ hT0hpos).mpr h4
  have hAC : ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) ≤ BB := by
    rw [hAAsq, hBB]
    calc (c.q : ℝ) * c.T ≤ L x ^ A1 * x ^ (0.45 - 2 * ε / 3) := hQTle
      _ ≤ L x ^ A1 * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hxsplit0 (Real.rpow_nonneg hLnn A1)
      _ = L x ^ A1 * x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := by ring
  have hhalf_le : x ^ (1 / 2 - ε / 4) ≤ x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := by
    have h3 : T0 x ^ (1 / 2 : ℝ) ≤ x ^ (ε / 4) := hXe x hxXe
    have h4 : x ^ (1 / 2 - ε / 4) * T0 x ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      have h5 : x ^ (1 / 2 - ε / 4) * T0 x ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 - ε / 4) * x ^ (ε / 4) :=
        mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hx0.le _)
      have h6 : x ^ (1 / 2 - ε / 4) * x ^ (ε / 4) = x ^ (1 / 2 - ε / 4 + ε / 4) :=
        (Real.rpow_add hx0 _ _).symm
      have h7 : x ^ (1 / 2 - ε / 4 + ε / 4) = x ^ (1 / 2 : ℝ) := by
        rw [show (1 : ℝ) / 2 - ε / 4 + ε / 4 = 1 / 2 by ring]
      linarith
    exact (le_div_iff₀ hT0hpos).mpr h4
  have hQTMh : ((c.q : ℝ) * c.T * Ml x) ^ (1 / 2 : ℝ) ≤ BB := by
    rw [hBB]
    have h2 : ((c.q : ℝ) * c.T * Ml x) ^ (1 / 2 : ℝ) ≤
        (L x ^ A1 * x ^ (1 - ε / 2)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hQTMle (by norm_num)
    have h3 : (L x ^ A1 * x ^ (1 - ε / 2)) ^ (1 / 2 : ℝ)
        = L x ^ (A1 / 2) * x ^ (1 / 2 - ε / 4) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hLnn A1) (Real.rpow_nonneg hx0.le _),
        ← Real.rpow_mul hLnn, ← Real.rpow_mul hx0.le,
        show A1 * (1 / 2) = A1 / 2 by ring,
        show (1 - ε / 2) * (1 / 2) = 1 / 2 - ε / 4 by ring]
    calc ((c.q : ℝ) * c.T * Ml x) ^ (1 / 2 : ℝ)
        ≤ (L x ^ A1 * x ^ (1 - ε / 2)) ^ (1 / 2 : ℝ) := h2
      _ = L x ^ (A1 / 2) * x ^ (1 / 2 - ε / 4) := h3
      _ ≤ L x ^ A1 * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hhalf_le
            (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hLnn A1)
      _ = L x ^ A1 * x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := by ring
  have hQTNh : ((c.q : ℝ) * c.T * Nl x) ^ (1 / 2 : ℝ) ≤ BB := by
    rw [hBB]
    have h2 : ((c.q : ℝ) * c.T * Nl x) ^ (1 / 2 : ℝ) ≤
        (L x ^ A1 * x ^ (1 - ε / 2)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hQTNle (by norm_num)
    have h3 : (L x ^ A1 * x ^ (1 - ε / 2)) ^ (1 / 2 : ℝ)
        = L x ^ (A1 / 2) * x ^ (1 / 2 - ε / 4) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hLnn A1) (Real.rpow_nonneg hx0.le _),
        ← Real.rpow_mul hLnn, ← Real.rpow_mul hx0.le,
        show A1 * (1 / 2) = A1 / 2 by ring,
        show (1 - ε / 2) * (1 / 2) = 1 / 2 - ε / 4 by ring]
    calc ((c.q : ℝ) * c.T * Nl x) ^ (1 / 2 : ℝ)
        ≤ (L x ^ A1 * x ^ (1 - ε / 2)) ^ (1 / 2 : ℝ) := h2
      _ = L x ^ (A1 / 2) * x ^ (1 / 2 - ε / 4) := h3
      _ ≤ L x ^ A1 * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hhalf_le
            (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hLnn A1)
      _ = L x ^ A1 * x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := by ring
  have hAD : ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ) ≤ BB := by
    have h1 : ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ)
        = ((c.q : ℝ) * c.T * Nl x) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by positivity) hNpos.le]
    rw [h1]; exact hQTNh
  have hBC : (Ml x) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) ≤ BB := by
    have h1 : (Ml x) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ)
        = ((c.q : ℝ) * c.T * Ml x) ^ (1 / 2 : ℝ) := by
      rw [mul_comm, Real.mul_rpow (by positivity) hMpos.le]
    rw [h1]; exact hQTMh
  have hBD : (Ml x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ) ≤ BB := by
    have h1 : (Ml x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ)
        = (Ml x * Nl x) ^ (1 / 2 : ℝ) := (Real.mul_rpow hMpos.le hNpos.le).symm
    rw [h1, hBB]
    have h2 : (Ml x * Nl x) ^ (1 / 2 : ℝ) ≤ (x / T0 x) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hMNpos.le hMNle (by norm_num)
    have h3 : (x / T0 x) ^ (1 / 2 : ℝ) = x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) :=
      Real.div_rpow hx0.le hT0pos.le _
    calc (Ml x * Nl x) ^ (1 / 2 : ℝ) ≤ (x / T0 x) ^ (1 / 2 : ℝ) := h2
      _ = x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := h3
      _ ≤ L x ^ A1 * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) := by
          have h4 : 1 ≤ L x ^ A1 := Real.one_le_rpow hL1 hA1nn
          calc x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)
              = 1 * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) := by ring
            _ ≤ L x ^ A1 * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = L x ^ A1 * x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := by ring
  have hQTdivhalf : ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) / c.T ≤
      L x ^ (A1 / 2) / T0 x ^ (1 / 2 : ℝ) := by
    have hT1 : c.T ^ (1 / 2 : ℝ) / c.T = 1 / c.T ^ (1 / 2 : ℝ) := rpow_half_div_self hTpos
    have h1 : ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) / c.T
        = (c.q : ℝ) ^ (1 / 2 : ℝ) / c.T ^ (1 / 2 : ℝ) := by
      have hmr : ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ)
          = (c.q : ℝ) ^ (1 / 2 : ℝ) * c.T ^ (1 / 2 : ℝ) :=
        Real.mul_rpow (by positivity : (0 : ℝ) ≤ (c.q : ℝ)) hTpos.le
      rw [hmr]
      calc (c.q : ℝ) ^ (1 / 2 : ℝ) * c.T ^ (1 / 2 : ℝ) / c.T
          = (c.q : ℝ) ^ (1 / 2 : ℝ) * (c.T ^ (1 / 2 : ℝ) / c.T) := by ring
        _ = (c.q : ℝ) ^ (1 / 2 : ℝ) * (1 / c.T ^ (1 / 2 : ℝ)) := by rw [hT1]
        _ = (c.q : ℝ) ^ (1 / 2 : ℝ) / c.T ^ (1 / 2 : ℝ) := by ring
    have h2 : (c.q : ℝ) ^ (1 / 2 : ℝ) ≤ L x ^ (A1 / 2) := by
      have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (c.q : ℝ)) hQle (show (0:ℝ) ≤ 1/2 by norm_num)
      rwa [← Real.rpow_mul hLnn, show A1 * (1 / 2) = A1 / 2 by ring] at h
    have h3 : 1 / c.T ^ (1 / 2 : ℝ) ≤ 1 / T0 x ^ (1 / 2 : ℝ) := by
      apply one_div_le_one_div_of_le hT0hpos
      exact Real.rpow_le_rpow hT0pos.le hTge0 (by norm_num)
    rw [h1]
    calc (c.q : ℝ) ^ (1 / 2 : ℝ) / c.T ^ (1 / 2 : ℝ)
        = (c.q : ℝ) ^ (1 / 2 : ℝ) * (1 / c.T ^ (1 / 2 : ℝ)) := by ring
      _ ≤ L x ^ (A1 / 2) * (1 / T0 x ^ (1 / 2 : ℝ)) :=
          mul_le_mul h2 h3 (by positivity) (Real.rpow_nonneg hLnn (A1 / 2))
      _ = L x ^ (A1 / 2) / T0 x ^ (1 / 2 : ℝ) := by ring
  have hLM : (Ll x) ^ (1 / 2 : ℝ) * (Ml x) ^ (1 / 2 : ℝ) ≤
      x ^ (1 / 2 : ℝ) / (Nl x) ^ (1 / 2 : ℝ) := by
    have h1 : (Ll x) ^ (1 / 2 : ℝ) * (Ml x) ^ (1 / 2 : ℝ) = (Ll x * Ml x) ^ (1 / 2 : ℝ) :=
      (Real.mul_rpow hLgpos.le hMpos.le).symm
    have h2 : Ll x * Ml x = x / Nl x := by
      rw [eq_div_iff (ne_of_gt hNpos)]
      linarith [hxMN]
    rw [h1, h2, Real.div_rpow hx0.le hNpos.le]
  have hLN : (Ll x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ) ≤
      x ^ (1 / 2 : ℝ) / (Ml x) ^ (1 / 2 : ℝ) := by
    have h1 : (Ll x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ) = (Ll x * Nl x) ^ (1 / 2 : ℝ) :=
      (Real.mul_rpow hLgpos.le hNpos.le).symm
    have h2 : Ll x * Nl x = x / Ml x := by
      rw [eq_div_iff (ne_of_gt hMpos)]
      linarith [hxMN]
    rw [h1, h2, Real.div_rpow hx0.le hMpos.le]
  have hNrecip : 1 / (Nl x) ^ (1 / 2 : ℝ) ≤ Real.sqrt c2 := by
    have h1 : 1 / Nl x ≤ c2 := by rw [div_le_iff₀ hNpos]; linarith
    have h2 : (1 / Nl x) ^ (1 / 2 : ℝ) ≤ c2 ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : (1 / Nl x) ^ (1 / 2 : ℝ) = 1 / (Nl x) ^ (1 / 2 : ℝ) := by
      rw [Real.div_rpow (by norm_num) hNpos.le]; norm_num
    have h4 : c2 ^ (1 / 2 : ℝ) = Real.sqrt c2 := (Real.sqrt_eq_rpow c2).symm
    linarith
  have hMrecip : 1 / (Ml x) ^ (1 / 2 : ℝ) ≤ Real.sqrt c2 := by
    have h1 : 1 / Ml x ≤ c2 := by rw [div_le_iff₀ hMpos]; linarith
    have h2 : (1 / Ml x) ^ (1 / 2 : ℝ) ≤ c2 ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : (1 / Ml x) ^ (1 / 2 : ℝ) = 1 / (Ml x) ^ (1 / 2 : ℝ) := by
      rw [Real.div_rpow (by norm_num) hMpos.le]; norm_num
    have h4 : c2 ^ (1 / 2 : ℝ) = Real.sqrt c2 := (Real.sqrt_eq_rpow c2).symm
    linarith
  have hIIa : ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
      (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ)) ≤ BB := by
    have h1 : ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
        (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ))
        = (c.q : ℝ) * (Ll x) ^ (1 / 2 : ℝ) := by
      rw [hAAsq]
      field_simp
    rw [h1, hBB]
    have h2 : (Ll x) ^ (1 / 2 : ℝ) ≤ (x / T0 x) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hLgpos.le hLgle (by norm_num)
    have h3 : (x / T0 x) ^ (1 / 2 : ℝ) = x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) :=
      Real.div_rpow hx0.le hT0pos.le _
    calc (c.q : ℝ) * (Ll x) ^ (1 / 2 : ℝ)
        ≤ L x ^ A1 * (x / T0 x) ^ (1 / 2 : ℝ) :=
          mul_le_mul hQle h2 (by positivity) (Real.rpow_nonneg hLnn A1)
      _ = L x ^ A1 * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) := by rw [h3]
      _ = L x ^ A1 * x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := by ring
  have hIIb : ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
      ((Ml x) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ)) ≤ Real.sqrt c2 * BB := by
    have heq : ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
        ((Ml x) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ))
        = ((Ll x) ^ (1 / 2 : ℝ) * (Ml x) ^ (1 / 2 : ℝ)) *
          (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) / c.T) := by ring
    rw [heq]
    have hAB : 0 ≤ x ^ (1 / 2 : ℝ) / (Nl x) ^ (1 / 2 : ℝ) := by positivity
    calc ((Ll x) ^ (1 / 2 : ℝ) * (Ml x) ^ (1 / 2 : ℝ)) *
          (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) / c.T)
        ≤ (x ^ (1 / 2 : ℝ) / (Nl x) ^ (1 / 2 : ℝ)) *
          (L x ^ (A1 / 2) / T0 x ^ (1 / 2 : ℝ)) :=
          mul_le_mul hLM hQTdivhalf (by positivity) hAB
      _ = (1 / (Nl x) ^ (1 / 2 : ℝ)) *
          (x ^ (1 / 2 : ℝ) * L x ^ (A1 / 2) / T0 x ^ (1 / 2 : ℝ)) := by ring
      _ ≤ Real.sqrt c2 * (x ^ (1 / 2 : ℝ) * L x ^ (A1 / 2) / T0 x ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hNrecip (by positivity)
      _ ≤ Real.sqrt c2 * BB := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg c2)
          rw [hBB]
          have hA1h : L x ^ (A1 / 2) ≤ L x ^ A1 :=
            Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          calc x ^ (1 / 2 : ℝ) * L x ^ (A1 / 2) / T0 x ^ (1 / 2 : ℝ)
              = L x ^ (A1 / 2) * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) := by ring
            _ ≤ L x ^ A1 * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_right hA1h (by positivity)
            _ = L x ^ A1 * x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := by ring
  have hIIc : ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
      ((Nl x) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ)) ≤ Real.sqrt c2 * BB := by
    have heq : ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
        ((Nl x) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ))
        = ((Ll x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ)) *
          (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) / c.T) := by ring
    rw [heq]
    have hAB : 0 ≤ x ^ (1 / 2 : ℝ) / (Ml x) ^ (1 / 2 : ℝ) := by positivity
    calc ((Ll x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ)) *
          (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) / c.T)
        ≤ (x ^ (1 / 2 : ℝ) / (Ml x) ^ (1 / 2 : ℝ)) *
          (L x ^ (A1 / 2) / T0 x ^ (1 / 2 : ℝ)) :=
          mul_le_mul hLN hQTdivhalf (by positivity) hAB
      _ = (1 / (Ml x) ^ (1 / 2 : ℝ)) *
          (x ^ (1 / 2 : ℝ) * L x ^ (A1 / 2) / T0 x ^ (1 / 2 : ℝ)) := by ring
      _ ≤ Real.sqrt c2 * (x ^ (1 / 2 : ℝ) * L x ^ (A1 / 2) / T0 x ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hMrecip (by positivity)
      _ ≤ Real.sqrt c2 * BB := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg c2)
          rw [hBB]
          have hA1h : L x ^ (A1 / 2) ≤ L x ^ A1 :=
            Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          calc x ^ (1 / 2 : ℝ) * L x ^ (A1 / 2) / T0 x ^ (1 / 2 : ℝ)
              = L x ^ (A1 / 2) * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) := by ring
            _ ≤ L x ^ A1 * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_right hA1h (by positivity)
            _ = L x ^ A1 * x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := by ring
  have hT0halfle : T0 x ^ (1 / 2 : ℝ) ≤ T0 x := by
    have h := Real.rpow_le_rpow_of_exponent_le hT0ge1 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  have hIId : ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
      ((Ml x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ)) ≤ BB := by
    have h1 : ((Ll x) ^ (1 / 2 : ℝ) / c.T) * ((Ml x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ))
        = ((Ll x) ^ (1 / 2 : ℝ) * ((Ml x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ))) / c.T := by ring
    have h2 : (Ll x) ^ (1 / 2 : ℝ) * ((Ml x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ))
        = x ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow hMpos.le hNpos.le,
        ← Real.mul_rpow hLgpos.le (mul_nonneg hMpos.le hNpos.le),
        show Ll x * (Ml x * Nl x) = x from by rw [mul_comm]; exact hxMN]
    rw [h1, h2]
    calc x ^ (1 / 2 : ℝ) / c.T ≤ x ^ (1 / 2 : ℝ) / T0 x :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hx0.le _) hT0pos hTge0
      _ ≤ x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hx0.le _) hT0hpos hT0halfle
      _ ≤ BB := by
          rw [hBB]
          have h4 : 1 ≤ L x ^ A1 := Real.one_le_rpow hL1 hA1nn
          calc x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)
              = 1 * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) := by ring
            _ ≤ L x ^ A1 * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_right h4 (by positivity)
            _ = L x ^ A1 * x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := by ring
  have hPexp : (c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ) ≤
      ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) +
      ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ) +
      (Ml x) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) +
      (Ml x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ) := by
    have h1 : (c.q * c.T + Ml x) ^ (1 / 2 : ℝ) ≤
        ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) + (Ml x) ^ (1 / 2 : ℝ) :=
      rpow_half_add_le (by positivity) hMpos.le
    have h2 : (c.q * c.T + Nl x) ^ (1 / 2 : ℝ) ≤
        ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) + (Nl x) ^ (1 / 2 : ℝ) :=
      rpow_half_add_le (by positivity) hNpos.le
    have hpos2 : 0 ≤ ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) + (Nl x) ^ (1 / 2 : ℝ) := by positivity
    have h3 : (c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ) ≤
        (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) + (Ml x) ^ (1 / 2 : ℝ)) *
          (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) + (Nl x) ^ (1 / 2 : ℝ)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have hexp : (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) + (Ml x) ^ (1 / 2 : ℝ)) *
          (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) + (Nl x) ^ (1 / 2 : ℝ)) =
        ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) +
        ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ) +
        (Ml x) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) +
        (Ml x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ) := by ring
    rw [hexp] at h3
    exact h3
  have hP4 : (c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ) ≤ 4 * BB := by
    linarith [hPexp, hAC, hAD, hBC, hBD]
  have hII : ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
      ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ)) ≤
      (2 + 2 * Real.sqrt c2) * BB := by
    have hmul := mul_le_mul_of_nonneg_left hPexp
      (by positivity : (0 : ℝ) ≤ (Ll x) ^ (1 / 2 : ℝ) / c.T)
    have hexp2 : ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
        (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) +
        ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ) +
        (Ml x) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) +
        (Ml x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ)) =
        ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
          (((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ)) +
        ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
          ((Ml x) ^ (1 / 2 : ℝ) * (Nl x) ^ (1 / 2 : ℝ)) +
        ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
          ((Nl x) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ)) +
        ((Ll x) ^ (1 / 2 : ℝ) / c.T) *
          ((Ml x) ^ (1 / 2 : ℝ) * ((c.q : ℝ) * c.T) ^ (1 / 2 : ℝ)) := by ring
    rw [hexp2] at hmul
    linarith [hmul, hIIa, hIId, hIIc, hIIb]
  have eBB1 : L x ^ (B + B') * BB = L x ^ (B + B' + A1) * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) := by
    have hp : L x ^ (B + B' + A1) = L x ^ (B + B') * L x ^ A1 := by
      rw [Real.rpow_add hLpos]
    rw [hBB, hp]
    ring
  have eBB2 : L x ^ B' * BB = L x ^ (B' + A1) * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) := by
    have hp : L x ^ (B' + A1) = L x ^ B' * L x ^ A1 := Real.rpow_add hLpos B' A1
    rw [hBB, hp]
    ring
  have e1 : L x ^ B * (L x ^ B' *
      ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))) ≤
      4 * (L x ^ K * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ))) := by
    have hcomb : L x ^ B * (L x ^ B' *
        ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ)))
        = L x ^ (B + B') *
          ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ)) := by
      rw [Real.rpow_add hLpos]; ring
    rw [hcomb]
    calc L x ^ (B + B') * ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))
        ≤ L x ^ (B + B') * (4 * BB) := mul_le_mul_of_nonneg_left hP4 (Real.rpow_nonneg hLnn _)
      _ = 4 * (L x ^ (B + B') * BB) := by ring
      _ = 4 * (L x ^ (B + B' + A1) * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ))) := by rw [eBB1]
      _ ≤ 4 * (L x ^ K * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL1 hsumK) (by positivity)
  have e2 : 2 * ((Ll x) ^ (1 / 2 : ℝ) / c.T) * (L x ^ B' *
      ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))) ≤
      (4 + 4 * Real.sqrt c2) * (L x ^ K * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ))) := by
    have hcomm : 2 * ((Ll x) ^ (1 / 2 : ℝ) / c.T) * (L x ^ B' *
        ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ)))
        = 2 * L x ^ B' * (((Ll x) ^ (1 / 2 : ℝ) / c.T) *
          ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))) := by ring
    rw [hcomm]
    calc 2 * L x ^ B' * (((Ll x) ^ (1 / 2 : ℝ) / c.T) *
          ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ)))
        ≤ 2 * L x ^ B' * ((2 + 2 * Real.sqrt c2) * BB) :=
          mul_le_mul_of_nonneg_left hII (by positivity)
      _ = (4 + 4 * Real.sqrt c2) * (L x ^ B' * BB) := by ring
      _ = (4 + 4 * Real.sqrt c2) * (L x ^ (B' + A1) * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ))) := by
          rw [eBB2]
      _ ≤ (4 + 4 * Real.sqrt c2) * (L x ^ K * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL1 hB'K) (by positivity)
  have hEfin : (L x ^ B + 2 * ((Ll x) ^ (1 / 2 : ℝ) / c.T)) * (L x ^ B' *
      ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))) ≤
      C1 * (L x ^ K * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ))) := by
    have hsplit : (L x ^ B + 2 * ((Ll x) ^ (1 / 2 : ℝ) / c.T)) * (L x ^ B' *
        ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ)))
        = L x ^ B * (L x ^ B' *
          ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))) +
          2 * ((Ll x) ^ (1 / 2 : ℝ) / c.T) * (L x ^ B' *
          ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))) := by ring
    rw [hsplit, hC1def]
    linarith [e1, e2]
  have hfin : C1 * (L x ^ K * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ))) ≤ x ^ (1 / 2 : ℝ) / L x ^ A := by
    have hg := hXg x hxXg
    have hTA : C1 * L x ^ (K + A) = C1 * L x ^ K * L x ^ A := by
      rw [Real.rpow_add hLpos]
      ring
    have hsplit : C1 * L x ^ K = C1 * L x ^ (K + A) / L x ^ A := by
      rw [hTA]
      field_simp
    have hLA : 0 < L x ^ A := Real.rpow_pos_of_pos hLpos A
    have h1 : C1 * L x ^ (K + A) / L x ^ A ≤ T0 x ^ (1 / 2 : ℝ) / L x ^ A :=
      div_le_div_of_nonneg_right hg hLA.le
    have h2 : 0 ≤ x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ) := by positivity
    have h3 : (C1 * L x ^ K) * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) ≤
        (T0 x ^ (1 / 2 : ℝ) / L x ^ A) * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right h1 h2
    have h4 : T0 x ^ (1 / 2 : ℝ) / L x ^ A * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ))
        = x ^ (1 / 2 : ℝ) / L x ^ A := by
      field_simp
    calc C1 * (L x ^ K * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)))
        = (C1 * L x ^ K) * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) := by ring
      _ ≤ (T0 x ^ (1 / 2 : ℝ) / L x ^ A) * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ)) := h3
      _ = x ^ (1 / 2 : ℝ) / L x ^ A := h4
  have hid : (L x ^ B + 2 * Ll x ^ (1 / 2 : ℝ) / c.T) * (L x ^ B' *
      ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ)))
      = (L x ^ B + 2 * ((Ll x) ^ (1 / 2 : ℝ) / c.T)) * (L x ^ B' *
      ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))) := by ring
  rw [hid]
  calc (L x ^ B + 2 * ((Ll x) ^ (1 / 2 : ℝ) / c.T)) * (L x ^ B' *
      ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) * (c.q * c.T + Nl x) ^ (1 / 2 : ℝ)))
      ≤ C1 * (L x ^ K * (x ^ (1 / 2 : ℝ) / T0 x ^ (1 / 2 : ℝ))) := hEfin
    _ ≤ x ^ (1 / 2 : ℝ) / L x ^ A := hfin
    _ = 1 * x ^ (1 / 2 : ℝ) / L x ^ A := by ring


/-- `lemma10_large_L`, verbatim. CONDITIONAL ON `leaf_large_mean_square` and `leaf_large_exponent`, and on the proved
`leaf_large_degenerate` and `Reflection425.longSup_product_bound`. -/
theorem lemma10_large_L_split :
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
  ∀ (A0 B c1 c2 : ℝ) (M N : ℝ → DP) (Ml Nl Ll : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    FamOK (fun x => [M x, N x]) [Ml, Nl] B c1 c2 →
    (∀ x, Ml x * Nl x * Ll x = x) →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0 ∧ T0 x ≤ c.T ∧ c.T ≤ T1 ε x ∧
      ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1| ∧ |e.1| ≤ c.T) →
    (∀ x, ∀ c ∈ 𝒮 x, (c.q : ℝ) * c.T < Ll x) →
    (∀ x, max (Ml x) (x ^ (0.45 : ℝ)) * max (Nl x) (x ^ (0.225 : ℝ)) ≤ x ^ (0.775 + ε / 8) ∨
      max (Ml x) (Nl x) ≤ x ^ (0.46 + ε / 8)) →
    (∃ X1 : ℝ, ∀ x, X1 ≤ x → T0 x ≤ Ml x * Nl x) →
    LongSup c1 c2 Ll 𝒮 →
    Concl39 (fun x => [M x, N x, (⟨fun _ => 1, Finset.Ioo ⌊c1 * Ll x⌋₊ ⌈c2 * Ll x⌉₊⟩ : DP)]) 𝒮 := by
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro ε hε hε0 A0 B c1 c2 M N Ml Nl Ll 𝒮 hc1 hc2 hfam hprod hcase hlarge hor hMN hsup A hA
  have hstd : ∀ x, ∀ c ∈ 𝒮 x, c.Std x := fun x c hc => (hcase x c hc).1
  have hLl : ∀ x, ∀ c ∈ 𝒮 x, 0 ≤ Ll x := by
    intro x c hc
    have h := hlarge x c hc
    obtain ⟨-, hq, -, hT, -⟩ := hstd x c hc
    have hq' : (1 : ℝ) ≤ c.q := by exact_mod_cast hq
    nlinarith
  have hheight : ∀ x, ∀ c ∈ 𝒮 x, ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1| :=
    fun x c hc e he h1 => ((hcase x c hc).2.2.2.2 e he h1).1
  obtain ⟨B1, K1, X1, hK1, hpb⟩ :=
    Reflection425.longSup_product_bound c1 c2 M N Ll 𝒮 hsup hstd hLl hheight
  obtain ⟨B2, K2, X2, hK2, hms⟩ :=
    leaf_large_mean_square B c1 c2 M N Ml Nl Ll 𝒮 hc1 hc2 hfam hprod hstd hlarge
  obtain ⟨C, X3, hC, hexp⟩ := leaf_large_exponent ε hε hε0 A0 c2 Ml Nl Ll 𝒮 (by linarith)
    hprod (fun x c hc => ⟨(hcase x c hc).1, (hcase x c hc).2.1, (hcase x c hc).2.2.1,
      (hcase x c hc).2.2.2.1⟩) hlarge hor hMN B1 B2 A hA
  refine ⟨K1 * K2 * C, max (max X1 X2) (max X3 1), ?_⟩
  intro x hx c hc
  have hx1 : X1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : X3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxone : 1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hLx : 0 ≤ L x := Real.log_nonneg hxone
  have hrhs : 0 ≤ K1 * K2 * C * x ^ (1 / 2 : ℝ) / L x ^ A :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK1 hK2) hC)
      (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg hLx _)
  show norm1prod [M x, N x, longDP c1 c2 (Ll x)] c ≤ K1 * K2 * C * x ^ (1 / 2 : ℝ) / L x ^ A
  by_cases hdeg : c2 * Ml x < 1 ∨ c2 * Nl x < 1
  · rw [leaf_large_degenerate B c1 c2 M N Ml Nl hfam x c _ hdeg]
    exact hrhs
  · rw [not_or, not_lt, not_lt] at hdeg
    obtain ⟨hm, hn⟩ := hdeg
    have h1 := hpb x hx1 c hc
    have h2 := hms x hx2 c hc hm hn
    have h3 := hexp x hx3 c hc hm hn
    have hT : 0 < c.T := by
      have := (hstd x c hc).2.2.2.1
      linarith
    have hS : 0 ≤ L x ^ B1 + 2 * Ll x ^ (1 / 2 : ℝ) / c.T := by
      have := Real.rpow_nonneg hLx B1
      have := Real.rpow_nonneg (hLl x c hc) (1 / 2 : ℝ)
      positivity
    calc norm1prod [M x, N x, longDP c1 c2 (Ll x)] c
        ≤ K1 * (L x ^ B1 + 2 * Ll x ^ (1 / 2 : ℝ) / c.T) * pnorm (M x) c 2 *
            pnorm (N x) c 2 := h1
      _ = K1 * ((L x ^ B1 + 2 * Ll x ^ (1 / 2 : ℝ) / c.T) *
            (pnorm (M x) c 2 * pnorm (N x) c 2)) := by ring
      _ ≤ K1 * ((L x ^ B1 + 2 * Ll x ^ (1 / 2 : ℝ) / c.T) *
            (K2 * (L x ^ B2 * ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) *
              (c.q * c.T + Nl x) ^ (1 / 2 : ℝ))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hS) hK1
      _ = K1 * K2 * ((L x ^ B1 + 2 * Ll x ^ (1 / 2 : ℝ) / c.T) *
            (L x ^ B2 * ((c.q * c.T + Ml x) ^ (1 / 2 : ℝ) *
              (c.q * c.T + Nl x) ^ (1 / 2 : ℝ)))) := by ring
      _ ≤ K1 * K2 * (C * x ^ (1 / 2 : ℝ) / L x ^ A) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hK1 hK2)
      _ = K1 * K2 * C * x ^ (1 / 2 : ℝ) / L x ^ A := by ring

#print axioms split_large_eval_zero
#print axioms leaf_large_degenerate
#print axioms leaf_large_mean_square
#print axioms lemma10_large_L_split

end LeanLab.BakerHarmanPintz1997
