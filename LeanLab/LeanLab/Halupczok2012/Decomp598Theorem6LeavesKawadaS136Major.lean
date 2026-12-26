import LeanLab.Halupczok2012.Decomp598Theorem6LeavesKawada

/-!
S136 split of `leaf_major_arcs` of `Decomp598Theorem6LeavesKawada`, Halupczok P0077
page 339, Theorem 2.2, display 2.4, adapted from Kawada 1993 Theorem 2, section 3.
https://doi.org/10.5802/jtnb.839

Kawada's major arc argument for `k = 2`, `a0 = 1`, `b0 = 0`, `a1 = -1`, `b1 = 2k1`:
* section 3, first paragraph: the cases `σ(b;a,q) = 0`, here `Sqa = 0`, are admissible
  directly, since then the count is `≪ (log x)^{k+1}`; leaf `leaf_major_sigma_zero`;
* displays 3.7 to 3.11 with 3.14: the major arc integral equals the truncated singular series
  `S(b;a,q) N` of Kawada page 49 up to an admissible error; leaf `leaf_major_truncated`;
* displays 3.12 and 3.13, section 6: `S(b;a,q) = σ(b;a,q) + O(q^{-1} τ_K(q) τ_K(R(b)) L^{-C+1})`
  summed; leaf `leaf_singular_truncation`.
The assembly `leaf_major_arcs_of_leaves` has the statement of `leaf_major_arcs` byte for byte.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Decomp598Theorem6LeavesKawadaS136Major

open Finset MeasureTheory
open scoped Classical
open LeanLab.Halupczok2012 LeanLab.Halupczok2012.Decomp598Theorem6LeavesKawada

/-- The Ramanujan sum of Kawada page 49, `c_q(n) = ∑_{m=1, (m,q)=1}^{q} e(mn/q)`. -/
noncomputable def ramC (q : ℕ) (n : ℤ) : ℂ :=
  ∑ m ∈ (Icc 1 q).filter (fun m => Nat.Coprime m q), eA ((m : ℝ) / q * n)

/-- Kawada page 49, the truncated singular series `S(b;a,q)` below display 3.11, for `k = 2`,
`a0 = 1`, `b0 = 0`, `a1 = -1`, `b1 = m`, so `r = q1`, with `Q1 = L^C` of Kawada page 46:
`∑_{q1 ≤ Q1} μ(q1) / (φ([q,q1]) φ(q1)) ∑^#_d c_{q1}(m - d)`, where `d` runs over
`1 ≤ d ≤ q1`, `a ≡ d (mod (q,q1))`, `(d,q1) = 1`. -/
noncomputable def kTruncS (C Y : ℝ) (m q : ℕ) (a : ℤ) : ℂ :=
  ∑ q1 ∈ Icc 1 ⌊Real.log Y ^ C⌋₊,
    (((ArithmeticFunction.moebius q1 : ℤ) : ℝ) /
        ((Nat.totient (Nat.lcm q q1) : ℝ) * (Nat.totient q1 : ℝ)) : ℂ) *
      ∑ d ∈ (Icc 1 q1).filter (fun d : ℕ => (d : ℤ) ≡ a [ZMOD (Nat.gcd q q1 : ℤ)] ∧
          Nat.Coprime d q1),
        ramC q1 ((m : ℤ) - d)


/-! ### Private helpers for `leaf_major_sigma_zero`

Kawada section 3, first paragraph, is a count bound, not a major arc bound. It is combined here
with `leaf_circle_identity` (this file's parent) and `leaf_minor_arcs` (the parent's sibling leaf)
exactly as in `Decomp598Theorem6LeavesKawadaS136bSigmaZero`; the helpers are inlined because that
module imports this file. `twinC_pos_aux` replaces `Decomp329e.twinC_pos`, whose module closure
contains `sorry`, and is proved from Mathlib alone. -/

private theorem twinC_pos_aux : 0 < twinC := by
  set G : ℕ → ℝ := fun n =>
    if n.Prime then (if n = 2 then 0 else -(1 / ((n : ℝ) - 1) ^ 2)) else 0 with hG
  have hbase : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : (1 : ℕ) < 2))
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hb : Summable (fun n : ℕ => 4 / ((n : ℝ) + 1) ^ 2) := by
    simpa [div_eq_mul_inv] using hbase.mul_left 4
  have hGb : ∀ n : ℕ, ‖G n‖ ≤ 4 / ((n : ℝ) + 1) ^ 2 := by
    intro n
    simp only [hG]
    split_ifs with hp h2
    · simpa [h2] using (show (0 : ℝ) ≤ 4 / ((n : ℝ) + 1) ^ 2 by positivity)
    · have hn3 : (3 : ℝ) ≤ (n : ℝ) := by
        have h3 : 3 ≤ n := by have := hp.two_le; omega
        exact_mod_cast h3
      have hp1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hp2 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : ((n : ℝ) + 1) ^ 2 ≤ (2 * ((n : ℝ) - 1)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [h4]
    · simpa using (show (0 : ℝ) ≤ 4 / ((n : ℝ) + 1) ^ 2 by positivity)
  have hGsum : Summable G := hb.of_norm_bounded hGb
  have hG'sum : Summable (fun p : Nat.Primes => G p) :=
    hGsum.subtype {n : ℕ | n.Prime}
  have hlogs : Summable (fun p : Nat.Primes =>
      Real.log (if (p : ℕ) = 2 then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2)) := by
    have h := Real.summable_log_one_add_of_summable (f := fun p : Nat.Primes => G p) hG'sum
    refine h.congr (fun p => ?_)
    congr 1
    have hp : (p : ℕ).Prime := p.property
    simp only [hG, hp]
    split_ifs with h2 <;> ring
  have hfpos : ∀ p : Nat.Primes, 0 < (if (p : ℕ) = 2 then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    intro p
    split_ifs with h2
    · norm_num
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have h3 : 3 ≤ (p : ℕ) := by have := p.property.two_le; omega
        exact_mod_cast h3
      have hd : 1 < ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hden : 0 < ((p : ℝ) - 1) ^ 2 := by positivity
      exact sub_pos.mpr ((div_lt_one hden).mpr hd)
  unfold twinC
  rw [← Real.rexp_tsum_eq_tprod hfpos hlogs]
  exact Real.exp_pos _

/-- Kawada section 3 first paragraph, case `(a2, q2) > 1`: no prime `p2 > X2 ≥ q2` is
`≡ a2 (q2)`, so the count vanishes. -/
private theorem binSumAP_eq_zero_of_gcd (X2 Y : ℝ) (q2 : ℕ) (a2 : ℤ) (m : ℕ)
    (hq1 : 1 ≤ q2) (hq : (q2 : ℝ) ≤ X2) (hg : Int.gcd a2 q2 ≠ 1) :
    binSumAP X2 Y q2 a2 m = 0 := by
  unfold binSumAP
  refine sum_eq_zero fun p hp => ?_
  exfalso
  obtain ⟨-, hpp, -, hXp, -, hmod⟩ := mem_filter.mp hp
  have hlt : q2 < p := by exact_mod_cast lt_of_le_of_lt hq hXp
  have hnd : ¬ p ∣ q2 := fun h => absurd (Nat.le_of_dvd hq1 h) (not_le.mpr hlt)
  have hcop : IsCoprime (p : ℤ) (q2 : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hnd)
  obtain ⟨t, ht⟩ := hmod.dvd
  have ha : a2 = (p : ℤ) + (q2 : ℤ) * t := by linarith
  have : IsCoprime a2 (q2 : ℤ) := by
    rw [ha]; exact hcop.add_mul_left_left t
  exact hg (Int.isCoprime_iff_gcd_eq_one.mp this)

/-- Kawada section 3 first paragraph, case `(a2 - m, q2) > 1`: every `p3 = m - p2` divides
`q2`, so the count is at most `d(q2) (log m)^2`. -/
private theorem binSumAP_le_of_gcd_sub (X2 Y : ℝ) (q2 : ℕ) (a2 : ℤ) (m : ℕ)
    (hq1 : 1 ≤ q2) (hg : Int.gcd (a2 - m) q2 ≠ 1) :
    binSumAP X2 Y q2 a2 m ≤ (q2.divisors.card : ℝ) * Real.log m ^ 2 := by
  unfold binSumAP
  set s := (range (m + 1)).filter (fun p => p.Prime ∧ (m - p).Prime ∧ X2 < p ∧
    (p : ℝ) ≤ X2 + Y ∧ (p : ℤ) ≡ a2 [ZMOD q2]) with hs
  have hdiv : ∀ p ∈ s, (m - p) ∣ q2 := by
    intro p hp
    obtain ⟨hpm, -, hp3, -, -, hmod⟩ := mem_filter.mp hp
    have hpm' : p ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hpm)
    by_contra hnd
    have hcop : IsCoprime ((m - p : ℕ) : ℤ) (q2 : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp3).mpr hnd)
    obtain ⟨t, ht⟩ := hmod.dvd
    have ha : a2 - m = -((m - p : ℕ) : ℤ) + (q2 : ℤ) * t := by
      push_cast [hpm']; linarith
    have : IsCoprime (a2 - m) (q2 : ℤ) := by
      rw [ha]; exact hcop.neg_left.add_mul_left_left t
    exact hg (Int.isCoprime_iff_gcd_eq_one.mp this)
  have hcard : s.card ≤ q2.divisors.card := by
    refine card_le_card_of_injOn (fun p => m - p) (fun p hp => ?_) ?_
    · exact Nat.mem_divisors.mpr ⟨hdiv p hp, by omega⟩
    · intro p hp p' hp' h
      have h1 := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
      have h2 := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp').1)
      simp only at h
      omega
  have hterm : ∀ p ∈ s, Real.log p * Real.log ((m - p : ℕ) : ℝ) ≤ Real.log m ^ 2 := by
    intro p hp
    obtain ⟨hpm, hp2, hp3, -⟩ := mem_filter.mp hp
    have hpm' : p ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hpm)
    have l1 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have l2 : 0 ≤ Real.log ((m - p : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have u1 : Real.log p ≤ Real.log m :=
      Real.log_le_log (by exact_mod_cast hp2.pos) (by exact_mod_cast hpm')
    have u2 : Real.log ((m - p : ℕ) : ℝ) ≤ Real.log m :=
      Real.log_le_log (by exact_mod_cast hp3.pos) (by exact_mod_cast Nat.sub_le m p)
    rw [sq]; exact mul_le_mul u1 u2 l2 (l1.trans u1)
  calc _ ≤ ∑ p ∈ s, Real.log m ^ 2 := sum_le_sum hterm
    _ = s.card * Real.log m ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)


/-- `Sqa (2k) q2 a2 = 0` forces one of the two gcd cases, since `S` of an even number is
positive by `twinC_pos`. -/
private theorem sqa_zero_cases (k q2 : ℕ) (a2 : ℤ) (hq : 1 ≤ q2) (h : Sqa (2 * k) q2 a2 = 0) :
    Int.gcd a2 q2 ≠ 1 ∨ Int.gcd (a2 - ((2 * k : ℕ) : ℤ)) q2 ≠ 1 := by
  by_contra hc
  push_neg at hc
  unfold Sqa at h
  have hev : Even (2 * k * q2) := (even_two_mul k).mul_right q2
  rw [if_pos ⟨even_two_mul k, hc.1, hc.2⟩] at h
  have hS : 0 < S (2 * k * q2) := by
    unfold S
    rw [if_pos hev]
    have := twinC_pos_aux
    refine mul_pos (by positivity) (prod_pos fun p hp => ?_)
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp1
    have h3 : (3 : ℝ) ≤ p := by
      have := hpp.two_le
      exact_mod_cast (show 3 ≤ p by omega)
    exact div_pos (by linarith) (by linarith)
  have htot : (0 : ℝ) < Nat.totient q2 := by exact_mod_cast Nat.totient_pos.mpr hq
  exact (div_pos hS htot).ne' h

private theorem binSumAP_nonneg (X2 Y : ℝ) (q2 : ℕ) (a2 : ℤ) (m : ℕ) : 0 ≤ binSumAP X2 Y q2 a2 m := by
  unfold binSumAP
  exact sum_nonneg fun p _ => mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

private theorem kRange_card_le (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    ((kRange X Y).card : ℝ) ≤ Y + 1 := by
  have hsub : kRange X Y ⊆ Ioc ⌊X⌋₊ ⌊X + Y⌋₊ := by
    intro k hk
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hk
    exact mem_Ioc.mpr ⟨(Nat.floor_lt hX).mpr h1, Nat.le_floor h2⟩
  have hle : ⌊X⌋₊ ≤ ⌊X + Y⌋₊ := Nat.floor_le_floor (by linarith)
  have h1 := card_le_card hsub
  rw [Nat.card_Ioc] at h1
  have h2 : ((kRange X Y).card : ℝ) ≤ ((⌊X + Y⌋₊ - ⌊X⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
  rw [Nat.cast_sub hle] at h2
  have h3 : (⌊X + Y⌋₊ : ℝ) ≤ X + Y := Nat.floor_le (by linarith)
  have h4 : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
  linarith

/-- LEAF: Kawada 1993 section 3, first paragraph, for k = 2: when `Sqa (2k) q2 a2 = 0`,
either `(a2, q2) > 1` and no prime `p2 > X2 ≥ q2` is `≡ a2 (q2)`, or `(2k - a2, q2) > 1` and
`p3 = 2k - p2` divides `q2`, so each count is `≪ ω(q2) L^2`; summed over `k` and
`q2 ≤ Q2 ≪ Y X2^{-1/2}` this is `≪ Y^{3/2} L^3`. Class MEDIUM. -/
private theorem leaf_sigma_zero_count :
    ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ B : ℝ, 0 < B ∧
    ∀ c1 c3 : ℝ, 0 < c1 → 0 < c3 → ∀ a2 : ℤ, ∃ K Y0 : ℝ,
    ∀ X1 X2 Y Q2 : ℝ, Y0 ≤ Y → c1 * X1 ^ (2 / 3 + ε) ≤ Y →
      Y ≤ X1 → Y ≤ X2 → X2 ≤ 2 * X1 - Y →
      1 ≤ Q2 → Q2 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-B) →
      ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 = 0),
        |binSumAP X2 Y q2 a2 (2 * k)| ≤ K * Y ^ 2 * Real.log Y ^ (-A) := by
  intro A ε hA hε
  refine ⟨A + 3, by linarith, fun c1 c3 hc1 hc3 a2 => ?_⟩
  refine ⟨18 * c3 ^ 2, max (max (c3 ^ 2) 1) (Real.exp (1 + |Real.log c1|)), ?_⟩
  intro X1 X2 Y Q2 hY0 h1 h2 h3 h4 hQ1 hQ2
  have hYc : c3 ^ 2 ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY0
  have hY1 : 1 ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY0
  have hYe : Real.exp (1 + |Real.log c1|) ≤ Y := le_trans (le_max_right _ _) hY0
  have hYpos : 0 < Y := by linarith
  set L := Real.log Y with hLdef
  have hLe : 1 + |Real.log c1| ≤ L := by
    rw [← Real.log_exp (1 + |Real.log c1|)]
    exact Real.log_le_log (Real.exp_pos _) hYe
  have hL : 1 ≤ L := by have := abs_nonneg (Real.log c1); linarith
  have hLpos : 0 < L := by linarith
  have hX2 : 0 < X2 := by linarith
  have hX1 : 1 ≤ X1 := by linarith
  set s := X2 ^ (-(1 / 2) : ℝ) with hsdef
  have hs0 : 0 < s := Real.rpow_pos_of_pos hX2 _
  have hs2 : s ^ 2 * X2 = 1 := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hX2.le]
    norm_num
    rw [Real.rpow_neg_one]; field_simp
  set T := L ^ (-(A + 3)) with hTdef
  have hT0 : 0 < T := Real.rpow_pos_of_pos hLpos _
  have hT1 : T ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  have hQ2' : Q2 ≤ c3 * Y * s * T := hQ2
  -- q2 ≤ X2
  have hqX : ∀ q2 ∈ Icc 1 ⌊Q2⌋₊, (q2 : ℝ) ≤ X2 := by
    intro q2 hq
    have hqQ : (q2 : ℝ) ≤ Q2 := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le (by linarith))
    have hA : c3 * Y * s * T ≤ c3 * X2 * s := by
      have : c3 * Y * s * T ≤ c3 * Y * s := by
        have : 0 ≤ c3 * Y * s := by positivity
        nlinarith
      refine this.trans ?_
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hc3.le) hs0.le
      linarith
    have hB : c3 * X2 * s ≤ X2 := by
      have hsq : (c3 * X2 * s) ^ 2 ≤ X2 ^ 2 := by
        have : (c3 * X2 * s) ^ 2 = c3 ^ 2 * X2 * (s ^ 2 * X2) := by ring
        rw [this, hs2]; nlinarith
      exact (pow_le_pow_iff_left₀ (by positivity) hX2.le two_ne_zero).mp hsq
    linarith
  -- log bound
  have hlogX1 : Real.log (4 * X1) ≤ 3 * L := by
    have hc := Real.log_le_log (by positivity) h1
    rw [Real.log_mul hc1.ne' (by positivity), Real.log_rpow (by linarith)] at hc
    have hl1 : 0 ≤ Real.log X1 := Real.log_nonneg hX1
    have hab := neg_abs_le (Real.log c1)
    have hl4 : Real.log 4 < 3 / 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9; linarith
    rw [Real.log_mul (by norm_num) (by linarith)]
    nlinarith
  have hterm : ∀ q2 ∈ Icc 1 ⌊Q2⌋₊, ∀ k ∈ kRange X1 Y,
      |binSumAP X2 Y q2 a2 (2 * k)| * (if Sqa (2 * k) q2 a2 = 0 then 1 else 0) ≤
        (q2 : ℝ) * (9 * L ^ 2) := by
    intro q2 hq k hk
    have hq1 : 1 ≤ q2 := (mem_Icc.mp hq).1
    have hqpos : (0 : ℝ) ≤ q2 := Nat.cast_nonneg _
    split_ifs with hz
    · rw [mul_one, abs_of_nonneg (binSumAP_nonneg _ _ _ _ _)]
      obtain ⟨-, hk1, hk2⟩ := mem_filter.mp hk
      have hk0 : (1 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
        push_cast; have : (1 : ℝ) ≤ k := by
          have : (0 : ℕ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
          exact_mod_cast this
        linarith
      have hlk : Real.log ((2 * k : ℕ) : ℝ) ≤ 3 * L := by
        refine le_trans (Real.log_le_log (by linarith) ?_) hlogX1
        push_cast; linarith
      have hlk0 : 0 ≤ Real.log ((2 * k : ℕ) : ℝ) := Real.log_nonneg hk0
      have hsq : Real.log ((2 * k : ℕ) : ℝ) ^ 2 ≤ 9 * L ^ 2 := by nlinarith
      rcases sqa_zero_cases k q2 a2 hq1 hz with hg | hg
      · rw [binSumAP_eq_zero_of_gcd X2 Y q2 a2 _ hq1 (hqX q2 hq) hg]
        positivity
      · refine (binSumAP_le_of_gcd_sub X2 Y q2 a2 (2 * k) hq1 hg).trans ?_
        have hd : (q2.divisors.card : ℝ) ≤ q2 := by exact_mod_cast Nat.card_divisors_le_self q2
        exact mul_le_mul hd hsq (sq_nonneg _) hqpos
    · rw [mul_zero]; positivity
  have hcard := kRange_card_le X1 Y (by linarith) hYpos.le
  have hsumq : ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, (q2 : ℝ) ≤ Q2 ^ 2 := by
    have hn : (⌊Q2⌋₊ : ℝ) ≤ Q2 := Nat.floor_le (by linarith)
    calc ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, (q2 : ℝ) ≤ ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, (⌊Q2⌋₊ : ℝ) :=
          sum_le_sum fun q2 hq => Nat.cast_le.mpr (mem_Icc.mp hq).2
      _ = (Icc 1 ⌊Q2⌋₊).card * (⌊Q2⌋₊ : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (⌊Q2⌋₊ : ℝ) * ⌊Q2⌋₊ := by
          rw [Nat.card_Icc]; gcongr; simp
      _ ≤ Q2 ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) ⌊Q2⌋₊]
  have hQsq : Q2 ^ 2 ≤ c3 ^ 2 * Y ^ 2 * s ^ 2 * T ^ 2 := by
    have : Q2 ^ 2 ≤ (c3 * Y * s * T) ^ 2 := pow_le_pow_left₀ (by linarith) hQ2' 2
    linarith [show (c3 * Y * s * T) ^ 2 = c3 ^ 2 * Y ^ 2 * s ^ 2 * T ^ 2 by ring]
  have hTL : T ^ 2 * L ^ 2 ≤ L ^ (-A) := by
    rw [hTdef, ← Real.rpow_natCast, ← Real.rpow_natCast L 2, ← Real.rpow_mul hLpos.le,
      ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL (by push_cast; linarith)
  have hYs : Y * s ^ 2 ≤ 1 := by
    rw [← hs2]; nlinarith [sq_nonneg s]
  calc _ = ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, ∑ k ∈ kRange X1 Y,
        |binSumAP X2 Y q2 a2 (2 * k)| * (if Sqa (2 * k) q2 a2 = 0 then 1 else 0) := by
        refine sum_congr rfl fun q2 _ => ?_
        rw [sum_filter]; refine sum_congr rfl fun k _ => ?_
        split_ifs <;> simp
    _ ≤ ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, ∑ k ∈ kRange X1 Y, (q2 : ℝ) * (9 * L ^ 2) :=
        sum_le_sum fun q2 hq => sum_le_sum fun k hk => hterm q2 hq k hk
    _ = (∑ q2 ∈ Icc 1 ⌊Q2⌋₊, (q2 : ℝ)) * ((kRange X1 Y).card * (9 * L ^ 2)) := by
        rw [sum_mul]; refine sum_congr rfl fun q2 _ => ?_
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ (c3 ^ 2 * Y ^ 2 * s ^ 2 * T ^ 2) * ((2 * Y) * (9 * L ^ 2)) := by
        apply mul_le_mul (hsumq.trans hQsq) _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 18 * c3 ^ 2 * Y ^ 2 * (Y * s ^ 2) * (T ^ 2 * L ^ 2) := by ring
    _ ≤ 18 * c3 ^ 2 * Y ^ 2 * 1 * L ^ (-A) := by
        have h0 : 0 ≤ T ^ 2 * L ^ 2 := by positivity
        have h5 : 0 ≤ 18 * c3 ^ 2 * Y ^ 2 := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hYs h5) hTL h0 (by positivity)
    _ = _ := by ring

/-- Assembly: `leaf_major_sigma_zero` from `leaf_sigma_zero_count`, `leaf_circle_identity`
and `leaf_minor_arcs`. Statement identical to
`Decomp598Theorem6LeavesKawadaS136Major.leaf_major_sigma_zero`. -/
private theorem leaf_major_sigma_zero_of_leaves :
    ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ C0 : ℝ, ∀ C : ℝ, C0 ≤ C → ∃ B : ℝ, 0 < B ∧
    ∀ c1 c3 : ℝ, 0 < c1 → 0 < c3 → ∀ a2 : ℤ, ∃ K Y0 : ℝ,
    ∀ X1 X2 Y Q2 : ℝ, Y0 ≤ Y → c1 * X1 ^ (2 / 3 + ε) ≤ Y →
      Y ≤ X1 → Y ≤ X2 → X2 ≤ 2 * X1 - Y →
      1 ≤ Q2 → Q2 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-B) →
      ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 = 0),
        ‖∫ α in unitDom X1 ∩ kMajor A C Y, circF X1 X2 Y q2 a2 (2 * k) α‖ ≤
          K * Y ^ 2 * Real.log Y ^ (-A) := by
  intro A ε hA hε
  obtain ⟨Cm, hm⟩ := leaf_minor_arcs A ε hA hε
  obtain ⟨Bc, hBc, hc⟩ := leaf_sigma_zero_count A ε hA hε
  refine ⟨Cm, fun C hC => ?_⟩
  obtain ⟨Bm, hBm, hm⟩ := hm C hC
  refine ⟨max Bm Bc, lt_max_of_lt_left hBm, fun c1 c3 hc1 hc3 a2 => ?_⟩
  obtain ⟨Km, Ym, hm⟩ := hm c1 c3 hc1 hc3 a2
  obtain ⟨Kc, Yc, hc⟩ := hc c1 c3 hc1 hc3 a2
  refine ⟨Kc + Km, max (max Ym Yc) (Real.exp 1), ?_⟩
  intro X1 X2 Y Q2 hY0 h1 h2 h3 h4 hQ1 hQ2
  have hYe : Real.exp 1 ≤ Y := le_trans (le_max_right _ _) hY0
  have hYpos : 0 < Y := lt_of_lt_of_le (Real.exp_pos 1) hYe
  have hL : 1 ≤ Real.log Y := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hYe
  have hX2pos : 0 < X2 := lt_of_lt_of_le hYpos h3
  have hbase : 0 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) := by
    have := Real.rpow_pos_of_pos hX2pos (-(1 / 2) : ℝ)
    positivity
  have hQ : ∀ Bi, Bi ≤ max Bm Bc →
      Q2 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-Bi) := fun Bi hBi =>
    hQ2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg hBi)) hbase)
  have bm := hm X1 X2 Y Q2 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY0)
    h1 h2 h3 h4 hQ1 (hQ Bm (le_max_left _ _))
  have bc := hc X1 X2 Y Q2 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY0)
    h1 h2 h3 h4 hQ1 (hQ Bc (le_max_right _ _))
  have hpt : ∀ q2 ∈ Icc 1 ⌊Q2⌋₊,
      ∀ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 = 0),
      ‖∫ α in unitDom X1 ∩ kMajor A C Y, circF X1 X2 Y q2 a2 (2 * k) α‖ ≤
        |binSumAP X2 Y q2 a2 (2 * k)| +
        ‖∫ α in unitDom X1 \ kMajor A C Y, circF X1 X2 Y q2 a2 (2 * k) α‖ := by
    intro q2 _ k hk
    have hid := leaf_circle_identity X1 X2 Y q2 a2 k hYpos h4 (mem_filter.mp hk).1
    rw [← circ_split X1 X2 Y q2 a2 (2 * k) (kMajor A C Y) (majorArcs_measurable _ _)] at hid
    have heq : (∫ α in unitDom X1 ∩ kMajor A C Y, circF X1 X2 Y q2 a2 (2 * k) α) =
        ((binSumAP X2 Y q2 a2 (2 * k) : ℝ) : ℂ) -
          ∫ α in unitDom X1 \ kMajor A C Y, circF X1 X2 Y q2 a2 (2 * k) α := by
      rw [hid]; ring
    rw [heq]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hsub : ∀ q2 ∈ Icc 1 ⌊Q2⌋₊,
      ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 = 0),
        ‖∫ α in unitDom X1 \ kMajor A C Y, circF X1 X2 Y q2 a2 (2 * k) α‖ ≤
      ∑ k ∈ kRange X1 Y,
        ‖∫ α in unitDom X1 \ kMajor A C Y, circF X1 X2 Y q2 a2 (2 * k) α‖ :=
    fun q2 _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => norm_nonneg _)
  calc
    _ ≤ ∑ q2 ∈ Icc 1 ⌊Q2⌋₊,
        (∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 = 0),
          |binSumAP X2 Y q2 a2 (2 * k)| +
        ∑ k ∈ kRange X1 Y,
          ‖∫ α in unitDom X1 \ kMajor A C Y, circF X1 X2 Y q2 a2 (2 * k) α‖) := by
      refine sum_le_sum fun q2 hq => ?_
      refine (sum_le_sum fun k hk => hpt q2 hq k hk).trans ?_
      rw [sum_add_distrib]
      exact add_le_add le_rfl (hsub q2 hq)
    _ = _ + _ := sum_add_distrib
    _ ≤ Kc * Y ^ 2 * Real.log Y ^ (-A) + Km * Y ^ 2 * Real.log Y ^ (-A) := add_le_add bc bm
    _ = _ := by ring

/-- LEAF: Kawada 1993 section 3, first paragraph, for k = 2: when `σ(b;a,q) = 0`, here
`Sqa (2k) q2 a2 = 0`, the count is `≪ L^{k+1}` and the terms are admissible; with display 3.4
and the minor arc bound 3.6 this bounds the major arc integral. Class MEDIUM. -/
theorem leaf_major_sigma_zero :
    ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ C0 : ℝ, ∀ C : ℝ, C0 ≤ C → ∃ B : ℝ, 0 < B ∧
    ∀ c1 c3 : ℝ, 0 < c1 → 0 < c3 → ∀ a2 : ℤ, ∃ K Y0 : ℝ,
    ∀ X1 X2 Y Q2 : ℝ, Y0 ≤ Y → c1 * X1 ^ (2 / 3 + ε) ≤ Y →
      Y ≤ X1 → Y ≤ X2 → X2 ≤ 2 * X1 - Y →
      1 ≤ Q2 → Q2 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-B) →
      ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 = 0),
        ‖∫ α in unitDom X1 ∩ kMajor A C Y, circF X1 X2 Y q2 a2 (2 * k) α‖ ≤
          K * Y ^ 2 * Real.log Y ^ (-A) :=
  leaf_major_sigma_zero_of_leaves

/-- LEAF: Kawada 1993 displays 3.7 to 3.11 with 3.14, for k = 2: Lemma 1, Siegel Walfisz
approximation `P(α) = μ(q)/φ(q) T(β) + O(y exp(-δ0 L^{1/5}))` on the major arcs, display 3.7,
the tail bound 3.8 via 3.10, the evaluation 3.9 of `J0`, and the Bombieri Vinogradov type
Lemma 3 in 3.14 using `Q2 ≪ Y X2^{-1/2} L^{-B}`; the main term is the truncated singular series
`S(b;a,q) N` of Kawada page 49 with `N = Y`. Class HARD. -/
theorem leaf_major_truncated :
    ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ C0 : ℝ, ∀ C : ℝ, C0 ≤ C → ∃ B : ℝ, 0 < B ∧
    ∀ c1 c3 : ℝ, 0 < c1 → 0 < c3 → ∀ a2 : ℤ, ∃ K Y0 : ℝ,
    ∀ X1 X2 Y Q2 : ℝ, Y0 ≤ Y → c1 * X1 ^ (2 / 3 + ε) ≤ Y →
      Y ≤ X1 → Y ≤ X2 → X2 ≤ 2 * X1 - Y →
      1 ≤ Q2 → Q2 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-B) →
      ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 ≠ 0),
        ‖(∫ α in unitDom X1 ∩ kMajor A C Y, circF X1 X2 Y q2 a2 (2 * k) α) -
          kTruncS C Y (2 * k) q2 a2 * (Y : ℂ)‖ ≤
          K * Y ^ 2 * Real.log Y ^ (-A) := by
  sorry


private lemma eA_zero_z6p3v : eA 0 = 1 := by simp [eA]

private lemma eA_add_z6p3v (x y : ℝ) : eA (x + y) = eA x * eA y := by
  unfold eA
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma eA_nat_mul_z6p3v (x : ℝ) (n : ℕ) : eA ((n : ℝ) * x) = eA x ^ n := by
  unfold eA
  rw [show ((2 : ℂ) * Real.pi * Complex.I * (((n : ℝ) * x : ℝ) : ℂ)) =
    (n : ℂ) * (2 * Real.pi * Complex.I * (x : ℂ)) by push_cast; ring]
  rw [Complex.exp_nat_mul]

private lemma eA_int_z6p3v (n : ℤ) : eA (n : ℝ) = 1 := by
  unfold eA
  rw [show ((2 : ℂ) * Real.pi * Complex.I * ((n : ℝ) : ℂ)) =
    (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma eA_eq_one_iff_z6p3v {x : ℝ} : eA x = 1 ↔ ∃ n : ℤ, x = n := by
  unfold eA
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hne : ((2 : ℂ) * Real.pi * Complex.I) ≠ 0 := by
      simp [Complex.ext_iff, Real.pi_ne_zero]
    have h2 : ((2 : ℂ) * Real.pi * Complex.I) * (x : ℂ) =
        ((2 : ℂ) * Real.pi * Complex.I) * (n : ℂ) := by
      rw [hn]
      push_cast
      ring
    have := mul_left_cancel₀ hne h2
    push_cast at this ⊢
    exact_mod_cast this
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    ring

private lemma eA_div_eq_one_iff_dvd_z6p3v (k : ℤ) {q : ℕ} (hq : 0 < q) :
    eA ((k : ℝ) / q) = 1 ↔ (q : ℤ) ∣ k := by
  rw [eA_eq_one_iff_z6p3v]
  constructor
  · rintro ⟨n, hn⟩
    have hq' : ((q : ℝ)) ≠ 0 := by exact_mod_cast hq.ne'
    rw [div_eq_iff hq'] at hn
    refine ⟨n, ?_⟩
    have h2 : (k : ℝ) = (q : ℝ) * (n : ℝ) := by rw [mul_comm]; exact hn
    exact_mod_cast h2
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    push_cast
    field_simp

private lemma sum_eA_mul_div_z6p3v (k : ℤ) {q : ℕ} (hq : 0 < q) :
    ∑ c ∈ Finset.range q, eA ((k : ℝ) * (c : ℝ) / q) =
      if (q : ℤ) ∣ k then (q : ℂ) else 0 := by
  split_ifs with hdvd
  · obtain ⟨t, rfl⟩ := hdvd
    have h1 : ∀ c ∈ Finset.range q, eA ((((q : ℤ) * t : ℤ) : ℝ) * (c : ℝ) / q) = 1 := by
      intro c _
      have : (((q : ℤ) * t : ℤ) : ℝ) * (c : ℝ) / q = ((t * c : ℤ) : ℝ) := by
        have hq' : ((q : ℝ)) ≠ 0 := by exact_mod_cast hq.ne'
        push_cast
        field_simp
      rw [this]
      exact eA_int_z6p3v _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have hne : eA ((k : ℝ) / q) ≠ 1 := fun h => hdvd ((eA_div_eq_one_iff_dvd_z6p3v k hq).mp h)
    have hpow : ∀ c ∈ Finset.range q, eA ((k : ℝ) * (c : ℝ) / q) = eA ((k : ℝ) / q) ^ c := by
      intro c _
      rw [← eA_nat_mul_z6p3v]
      congr 1
      have hq' : ((q : ℝ)) ≠ 0 := by exact_mod_cast hq.ne'
      push_cast
      field_simp
    rw [Finset.sum_congr rfl hpow]
    have hqpow : eA ((k : ℝ) / q) ^ q = 1 := by
      rw [← eA_nat_mul_z6p3v]
      have : ((q : ℝ)) * ((k : ℝ) / q) = ((k : ℝ)) := by
        have hq' : ((q : ℝ)) ≠ 0 := by exact_mod_cast hq.ne'
        field_simp
      rw [this]
      exact eA_int_z6p3v k
    have hg := geom_sum_eq hne q
    rw [hqpow, sub_self, zero_div] at hg
    exact hg

private lemma sum_moebius_divisors_z6p3v (n : ℕ) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← h]
  simp [ArithmeticFunction.intCoe_apply]

private lemma ramanujan_range_eq_divisor_sum_z6p3v {q : ℕ} (hq : 1 ≤ q) (n : ℤ) :
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        eA ((a : ℝ) * (n : ℝ) / (q : ℝ)) = ∑ d ∈ (Nat.gcd q n.natAbs).divisors,
      (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) := by
  rw [Nat.gcd_comm q n.natAbs]
  rw [Finset.sum_filter]
  have step1 : ∀ r ∈ Finset.range q,
      (if Nat.Coprime r q then eA ((r : ℝ) * (n : ℝ) / q) else 0) =
      ∑ d ∈ (Nat.gcd r q).divisors, (((ArithmeticFunction.moebius d : ℤ) : ℂ) * eA ((r : ℝ) * (n : ℝ) / q)) := by
    intro r _
    rw [← Finset.sum_mul, sum_moebius_divisors_z6p3v]
    simp only [Nat.Coprime]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl step1]
  rw [Finset.sum_comm' (t' := q.divisors)
    (s' := fun d => (Finset.range q).filter (fun r => d ∣ r))]
  · have step2 : ∀ d ∈ q.divisors, ∑ r ∈ (Finset.range q).filter (fun r => d ∣ r),
        (((ArithmeticFunction.moebius d : ℤ) : ℂ) * eA ((r : ℝ) * (n : ℝ) / q)) =
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (if (((q / d : ℕ) : ℤ)) ∣ n then ((q / d : ℕ) : ℂ) else 0) := by
      intro d hd
      have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
      have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
      have hqd : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdq) hd0
      rw [← Finset.mul_sum, ← sum_eA_mul_div_z6p3v n hqd]
      congr 1
      refine Finset.sum_nbij' (fun r => r / d) (fun s => d * s) ?_ ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr
        rw [Finset.mem_range]
        exact Nat.div_lt_div_of_lt_of_dvd hdq hr.1
      · intro s hs
        rw [Finset.mem_range] at hs
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, dvd_mul_right d s⟩
        have := Nat.mul_lt_mul_of_pos_left hs hd0
        rwa [Nat.mul_div_cancel' hdq] at this
      · intro r hr
        rw [Finset.mem_filter] at hr
        exact Nat.mul_div_cancel' hr.2
      · intro s _; exact Nat.mul_div_cancel_left s hd0
      · intro r hr
        rw [Finset.mem_filter] at hr
        obtain ⟨s, rfl⟩ := hr.2
        rw [Nat.mul_div_cancel_left s hd0, Nat.cast_div hdq (by exact_mod_cast hd0.ne')]
        congr 1
        push_cast
        field_simp
    rw [Finset.sum_congr rfl step2]
    rw [← Finset.sum_filter_add_sum_filter_not q.divisors (fun d => (((q / d : ℕ) : ℤ)) ∣ n)]
    rw [Finset.sum_eq_zero (s := q.divisors.filter (fun d => ¬ (((q / d : ℕ) : ℤ)) ∣ n))
      (fun d hd => by rw [Finset.mem_filter] at hd; rw [if_neg hd.2, mul_zero]), add_zero]
    refine Finset.sum_nbij' (fun d => q / d) (fun e => q / e) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      rw [Nat.mem_divisors]
      refine ⟨Nat.dvd_gcd (Int.natCast_dvd.mp hd.2) (Nat.div_dvd_of_dvd hd.1.1), ?_⟩
      exact (Nat.gcd_pos_of_pos_right n.natAbs (by omega)).ne'
    · intro e he
      rw [Nat.mem_divisors] at he
      have heq : e ∣ q := (Nat.dvd_gcd_iff.1 he.1).2
      have hen : e ∣ n.natAbs := (Nat.dvd_gcd_iff.1 he.1).1
      have he0 : 0 < e := Nat.pos_of_dvd_of_pos heq (by omega)
      rw [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨Nat.div_dvd_of_dvd heq, by omega⟩, ?_⟩
      rw [Nat.div_div_self heq (by omega)]; exact Int.natCast_dvd.mpr hen
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 (by omega)
    · intro e he
      rw [Nat.mem_divisors] at he
      exact Nat.div_div_self (Nat.dvd_gcd_iff.1 he.1).2 (by omega)
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      rw [if_pos hd.2, Nat.div_div_self hd.1.1 (by omega)]
      ring
  · intro r d
    simp only [Finset.mem_range, Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff, ne_eq,
      Nat.gcd_eq_zero_iff]
    constructor
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩; exact ⟨⟨h1, h2⟩, h3, by omega⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, ⟨h2, h3⟩, by omega⟩

private lemma ramanujan_Icc_eq_range_z6p3v (q : ℕ) (m : ℤ) :
    ∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
        eA ((h : ℝ) * (m : ℝ) / (q : ℝ)) =
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        eA ((a : ℝ) * (m : ℝ) / (q : ℝ)) := by
  rw [Finset.sum_filter, Finset.sum_filter]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hI : Icc 1 q = Finset.Ico 1 (q + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hI, Finset.sum_Ico_succ_top hq, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hq,
    add_comm]
  congr 1
  by_cases h1 : q = 1
  · subst h1
    have e1 : ((0 : ℕ) : ℝ) * (m : ℝ) / ((1 : ℕ) : ℝ) = ((0 : ℤ) : ℝ) := by simp
    have e2 : ((1 : ℕ) : ℝ) * (m : ℝ) / ((1 : ℕ) : ℝ) = ((m : ℤ) : ℝ) := by simp
    rw [e1, e2, eA_int_z6p3v, eA_int_z6p3v]
    simp
  · rw [if_neg (fun h => h1 ((Nat.coprime_self q).mp h)),
      if_neg (fun h => h1 ((Nat.coprime_zero_left q).mp h))]

private lemma ramC_eq_divisor_sum_z6p3v {q : ℕ} (hq : 1 ≤ q) (m : ℤ) :
    ramC q m = ∑ d ∈ (Nat.gcd q m.natAbs).divisors,
      (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) := by
  unfold ramC
  have h := ramanujan_Icc_eq_range_z6p3v q m
  rw [← ramanujan_range_eq_divisor_sum_z6p3v hq m, ← h]
  apply sum_congr rfl
  intro a _
  congr 1
  ring



private theorem kluyver_prime_val_z6p3v {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∑ d ∈ (Nat.gcd p n).divisors, (d : ℂ) * ((ArithmeticFunction.moebius (p / d) : ℤ) : ℂ) =
      if p ∣ n then (p : ℂ) - 1 else -1 := by
  by_cases h : p ∣ n
  · rw [if_pos h, Nat.gcd_eq_left h, hp.divisors, Finset.sum_pair hp.one_lt.ne,
      Nat.div_one, Nat.div_self hp.pos, ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.moebius_apply_one]
    push_cast
    ring
  · have hc : Nat.Coprime p n := hp.coprime_iff_not_dvd.mpr h
    rw [if_neg h, Nat.coprime_iff_gcd_eq_one.mp hc, Nat.divisors_one, Finset.sum_singleton,
      Nat.div_one, ArithmeticFunction.moebius_apply_prime hp]
    push_cast
    ring

private lemma divisors_filter_dvd_gcd_z6p3v {q N : ℕ} (hq : 1 ≤ q) :
    q.divisors.filter (fun d => d ∣ N) = (Nat.gcd q N).divisors := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h3⟩, (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left q N) (by omega)).ne'⟩
  · rintro ⟨⟨h1, h2⟩, _⟩
    exact ⟨⟨h1, by omega⟩, h2⟩

private theorem kluyver_mul_z6p3v {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : Nat.Coprime a b) (n : ℕ) :
    ∑ d ∈ (Nat.gcd (a * b) n).divisors,
        (d : ℂ) * ((ArithmeticFunction.moebius (a * b / d) : ℤ) : ℂ) =
      (∑ d ∈ (Nat.gcd a n).divisors, (d : ℂ) * ((ArithmeticFunction.moebius (a / d) : ℤ) : ℂ)) *
        ∑ d ∈ (Nat.gcd b n).divisors, (d : ℂ) * ((ArithmeticFunction.moebius (b / d) : ℤ) : ℂ) := by
  obtain ⟨h, hh⟩ : ∃ h : ArithmeticFunction ℂ, ∀ d, h d = if d ∣ n then (d : ℂ) else 0 :=
    ⟨⟨fun d => if d ∣ n then (d : ℂ) else 0, by simp⟩, fun d => rfl⟩
  have hmul : h.IsMultiplicative := by
    refine ⟨by rw [hh]; simp, ?_⟩
    intro x y hxy
    rw [hh, hh, hh]
    by_cases hx : x ∣ n
    · by_cases hy : y ∣ n
      · rw [if_pos hx, if_pos hy, if_pos (hxy.mul_dvd_of_dvd_of_dvd hx hy)]
        push_cast
        ring
      · rw [if_neg hy, if_neg (fun hd => hy (dvd_trans (dvd_mul_left y x) hd)), mul_zero]
    · rw [if_neg hx, if_neg (fun hd => hx (dvd_trans (dvd_mul_right x y) hd)), zero_mul]
  have key : ∀ q : ℕ, 1 ≤ q →
      ∑ d ∈ (Nat.gcd q n).divisors, (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) =
        (h * (ArithmeticFunction.moebius : ArithmeticFunction ℂ)) q := by
    intro q hq
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal
        (fun i j => h i * (ArithmeticFunction.moebius : ArithmeticFunction ℂ) j),
      ← divisors_filter_dvd_gcd_z6p3v hq, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [hh]
    split_ifs <;> simp [ArithmeticFunction.intCoe_apply]
  have hab1 : 1 ≤ a * b := Nat.mul_pos ha hb
  rw [key _ hab1, key a ha, key b hb]
  exact (hmul.mul ArithmeticFunction.isMultiplicative_moebius.intCast).map_mul_of_coprime hab

private theorem pintz_pole_term_one_z6p3v (n : ℕ) :
    ((ArithmeticFunction.moebius 1 : ℤ) : ℂ) ^ 2 * ((Nat.totient 1 : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd 1 n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (1 / d) : ℤ) : ℂ) = 1 := by
  simp

private theorem pintz_pole_term_mul_z6p3v {a b : ℕ} (hab : Nat.Coprime a b) (n : ℕ) :
    ((ArithmeticFunction.moebius (a * b) : ℤ) : ℂ) ^ 2 * ((Nat.totient (a * b) : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd (a * b) n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (a * b / d) : ℤ) : ℂ) =
      (((ArithmeticFunction.moebius a : ℤ) : ℂ) ^ 2 * ((Nat.totient a : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd a n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (a / d) : ℤ) : ℂ)) *
      (((ArithmeticFunction.moebius b : ℤ) : ℂ) ^ 2 * ((Nat.totient b : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd b n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (b / d) : ℤ) : ℂ)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  rw [kluyver_mul_z6p3v ha hb hab n, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab,
    Nat.totient_mul hab]
  push_cast
  ring

private lemma ramC_divisor_z6p3v {q : ℕ} (hq : 0 < q) (m : ℤ) :
    ramC q m = ∑ d ∈ (q.gcd m.natAbs).divisors, (d : ℂ) * (ArithmeticFunction.moebius (q / d) : ℂ) := by
  exact ramC_eq_divisor_sum_z6p3v (by omega) m

private lemma ramC_neg_z6p3v {q : ℕ} (hq : 0 < q) (m : ℤ) : ramC q (-m) = ramC q m := by
  rw [ramC_divisor_z6p3v hq, ramC_divisor_z6p3v hq]
  simp only [Int.natAbs_neg]

private lemma ramC_mul_z6p3v {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hcop : q.Coprime r) (m : ℤ) : ramC (q * r) m = ramC q m * ramC r m := by
  rw [ramC_divisor_z6p3v (Nat.mul_pos hq hr), ramC_divisor_z6p3v hq, ramC_divisor_z6p3v hr]
  exact kluyver_mul_z6p3v (by omega) (by omega) hcop m.natAbs

private lemma ramC_congr_z6p3v {q : ℕ} (hq : 0 < q) {a b : ℤ}
    (h : a ≡ b [ZMOD q]) : ramC q a = ramC q b := by
  rw [ramC_divisor_z6p3v hq, ramC_divisor_z6p3v hq]
  have hg {d : ℕ} (hd : d ∣ q) : d ∣ a.natAbs ↔ d ∣ b.natAbs := by
    rw [← Int.natCast_dvd, ← Int.natCast_dvd]
    exact (h.of_dvd (by exact_mod_cast hd)).dvd_iff
  have hi : q.gcd a.natAbs = q.gcd b.natAbs := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((hg (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((hg (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _))
  rw [hi]

private lemma card_redRes_z6p3v {q : ℕ} :
    ((Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q)).card = Nat.totient q := by
  rw [← Nat.filter_coprime_Ico_eq_totient q 1]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, Nat.coprime_comm]
  omega

theorem rankin_weight_mul_z6p3v (σ : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    Hs σ (m * n) ≤ Hs σ m * Hs σ n := by
  let g : ℕ → ℝ := fun p => 1 + (p : ℝ) ^ σ / ((p : ℝ) - 1)
  have hg {p : ℕ} (hp : p.Prime) : 1 ≤ g p := by
    dsimp [g]
    refine le_add_of_nonneg_right (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_)
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  change (∏ p ∈ (m * n).primeFactors, g p) ≤ _
  rw [Nat.primeFactors_mul hm hn]
  have hprod := Finset.prod_union_inter (s₁ := m.primeFactors) (s₂ := n.primeFactors) (f := g)
  refine (le_mul_of_one_le_right ?_ ?_).trans_eq hprod
  · refine prod_nonneg fun p hp => (zero_le_one : (0 : ℝ) ≤ 1).trans (hg ?_)
    rcases mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primeFactors h
    · exact Nat.prime_of_mem_primeFactors h
  · exact one_le_prod₀ fun p hp => hg (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1)

/-- LEAF. Kawada pages 49 and 56 displays 3.13 and 6.5. Class MEDIUM.
The Rankin weight at one quarter has a bounded first moment on the adapted argument window.
The error from the reflected interval is bounded by the square root of its upper scale. -/
theorem rankin_even_window_z6p3v (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (∑ k ∈ kRange X Y, Hs (1 / 4) (2 * k)) ≤
      Hs (1 / 4) 2 * Kc (1 / 4) * (Y + 1 + Real.sqrt (X + Y + 1)) := by
  let N : ℕ := ⌊X + Y⌋₊ + 1
  let W := kRange X Y
  let V := W.image (fun k => N - k)
  have hK (k : ℕ) (hk : k ∈ W) : 0 < k ∧ k < N := by
    obtain ⟨hlo, hhi⟩ := (Fourier398.window_mem _ _ _).mp hk
    exact ⟨by exact_mod_cast hX.trans_lt hlo, Nat.lt_succ_of_le (Nat.le_floor hhi)⟩
  have hV (v : ℕ) (hv : v ∈ V) : (N : ℝ) - X - Y - 1 < (v : ℝ) ∧
      (v : ℝ) ≤ (N : ℝ) - X - Y - 1 + (Y + 1) ∧ v < N := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
    have ⟨hk0, hkN⟩ := hK k hk
    obtain ⟨hlo, hhi⟩ := (Fourier398.window_mem _ _ _).mp hk
    rw [Nat.cast_sub hkN.le]
    exact ⟨by linarith, by linarith, by omega⟩
  have hab := sum_Hs_sq_le (σ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    (show 0 ≤ Y + 1 by linarith) hV
  have hsum : (∑ k ∈ W, Hs (1 / 4) k ^ 2) = ∑ v ∈ V, Hs (1 / 4) (N - v) ^ 2 := by
    unfold V
    rw [sum_image]
    · exact sum_congr rfl fun k hk => by rw [Nat.sub_sub_self (hK k hk).2.le]
    · intro k hk j hj he
      have := (hK k hk).2
      have := (hK j hj).2
      change N - k = N - j at he
      omega
  have h1 (k : ℕ) : 1 ≤ Hs (1 / 4) k := by
    unfold Hs
    apply one_le_prod₀
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact le_add_of_nonneg_right (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith))
  have hN : (N : ℝ) ≤ X + Y + 1 := by
    dsimp [N]
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ X + Y by linarith)]
  calc
    _ ≤ ∑ k ∈ W, Hs (1 / 4) 2 * Hs (1 / 4) k ^ 2 := by
      apply sum_le_sum
      intro k hk
      refine (rankin_weight_mul_z6p3v (1 / 4) (m := 2) (by decide) (Nat.ne_of_gt (hK k hk).1)).trans ?_
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ (h1 k) (by norm_num)) (Hs_nonneg _ _)
    _ = Hs (1 / 4) 2 * ∑ v ∈ V, Hs (1 / 4) (N - v) ^ 2 := by rw [← mul_sum, hsum]
    _ ≤ Hs (1 / 4) 2 * (Kc (1 / 4) * (Y + 1 + Real.sqrt (X + Y + 1))) := by
      apply mul_le_mul_of_nonneg_left _ (Hs_nonneg _ _)
      refine hab.trans ?_
      rw [show (2 * (1 / 4) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      have hc : 0 ≤ Kc (1 / 4) := by unfold Kc; positivity
      gcongr
    _ = _ := by ring

/-- LEAF. Kawada page 49 display 3.13 and page 56 display 6.5. Class MEDIUM.
The progression dependent Rankin bound sums over arguments and moduli with one
logarithm in the modulus range. -/
theorem tail_sum_of_rankin_z6p3v (X Y z : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hz : 0 < z) (Q : ℕ) (a : ℤ) (D : ℕ → ℕ → ℝ)
    (hD : ∀ q ∈ Icc 1 Q, ∀ k ∈ (kRange X Y).filter (fun k => Sqa (2 * k) q a ≠ 0),
      D q k ≤ z ^ (-(1 / 4 : ℝ)) * Kc (1 / 4) *
        (Hs (1 / 4) (2 * k * q) / q.totient)) :
    (∑ q ∈ Icc 1 Q, ∑ k ∈ (kRange X Y).filter (fun k => Sqa (2 * k) q a ≠ 0), D q k) ≤
      Hs (1 / 4) 2 * Kc (1 / 4) ^ 3 * z ^ (-(1 / 4 : ℝ)) *
        (Y + 1 + Real.sqrt (X + Y + 1)) * (1 + Real.log Q) := by
  let C := z ^ (-(1 / 4 : ℝ)) * Kc (1 / 4)
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg hz.le _) (Kc_pos _).le
  have hprod (q : ℕ) (hq : q ∈ Icc 1 Q) (k : ℕ) (hk : k ∈ kRange X Y) :
      Hs (1 / 4) (2 * k * q) ≤ Hs (1 / 4) (2 * k) * Hs (1 / 4) q := by
    have hkpos := hX.trans_lt ((Fourier398.window_mem _ _ _).mp hk).1
    have hk0 : 0 < k := by exact_mod_cast hkpos
    have hq1 := (mem_Icc.mp hq).1
    exact rankin_weight_mul_z6p3v _ (by omega) (by omega)
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ k ∈ (kRange X Y).filter (fun k => Sqa (2 * k) q a ≠ 0),
        (C * (Hs (1 / 4) q / q.totient)) * Hs (1 / 4) (2 * k) := by
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro k hk
      refine (hD q hq k hk).trans ?_
      change C * (Hs (1 / 4) (2 * k * q) / q.totient) ≤ _
      refine (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (hprod q hq k (mem_filter.mp hk).1) (Nat.cast_nonneg _)) hC).trans_eq ?_
      ring
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ k ∈ kRange X Y,
        (C * (Hs (1 / 4) q / q.totient)) * Hs (1 / 4) (2 * k) := by
      apply sum_le_sum
      intro q hq
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => by
        exact mul_nonneg (mul_nonneg hC (div_nonneg (Hs_nonneg _ _) (Nat.cast_nonneg _))) (Hs_nonneg _ _)
    _ = C * (∑ q ∈ Icc 1 Q, Hs (1 / 4) q / q.totient) * ∑ k ∈ kRange X Y, Hs (1 / 4) (2 * k) := by
      simp_rw [← mul_sum, mul_assoc C]
      rw [← mul_sum, ← sum_mul, mul_assoc]
    _ ≤ C * (Kc (1 / 4) * (1 + Real.log Q)) *
        (Hs (1 / 4) 2 * Kc (1 / 4) * (Y + 1 + Real.sqrt (X + Y + 1))) := by
      have hq := sum_Hs_div_totient_le (σ := (1 / 4 : ℝ)) (by norm_num) (by norm_num) Q
      have hk := rankin_even_window_z6p3v X Y hX hY
      have h1 : 0 ≤ C * (Kc (1 / 4) * (1 + Real.log Q)) :=
        mul_nonneg hC (mul_nonneg (Kc_pos _).le (by linarith [Real.log_natCast_nonneg Q]))
      apply mul_le_mul (mul_le_mul_of_nonneg_left hq hC) hk
      · exact sum_nonneg fun _ _ => Hs_nonneg _ _
      · exact h1
    _ = _ := by dsimp [C]; ring

/-- LEAF. Kawada pages 49 and 56 displays 3.12, 3.13 and 6.5. Class MEDIUM.
The Rankin bound for each progression dependent coefficient gives the singular series
truncation estimate on the adapted argument window. -/
theorem singular_truncation_core_z6p3v
    (hpoint : ∀ C Y : ℝ, 0 < Y → 1 ≤ Real.log Y → ∀ r q : ℕ, 0 < r → 0 < q →
      ∀ a : ℤ, Sqa r q a ≠ 0 →
      ‖kTruncS C Y r q a - (Sqa r q a : ℂ)‖ ≤
        (Real.log Y ^ C) ^ (-(1 / 4 : ℝ)) * Kc (1 / 4) * (Hs (1 / 4) (r * q) / q.totient)) :
    ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ C0 : ℝ, ∀ C : ℝ, C0 ≤ C → ∃ B : ℝ, 0 < B ∧
    ∀ c1 c3 : ℝ, 0 < c1 → 0 < c3 → ∀ a2 : ℤ, ∃ K Y0 : ℝ,
    ∀ X1 X2 Y Q2 : ℝ, Y0 ≤ Y → c1 * X1 ^ (2 / 3 + ε) ≤ Y →
      Y ≤ X1 → Y ≤ X2 → X2 ≤ 2 * X1 - Y →
      1 ≤ Q2 → Q2 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-B) →
      ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 ≠ 0),
        ‖kTruncS C Y (2 * k) q2 a2 - (Sqa (2 * k) q2 a2 : ℂ)‖ * Y ≤
          K * Y ^ 2 * Real.log Y ^ (-A) := by
  intro A ε hA hε
  refine ⟨4 * (A + 1), fun C hC => ⟨1, by norm_num, ?_⟩⟩
  intro c1 c3 hc1 hc3 a
  let K := Hs (1 / 4) 2 * Kc (1 / 4) ^ 3
  refine ⟨K * (2 + 2 / c1) * 2, max (Real.exp 1) (c3 ^ 2), ?_⟩
  intro X1 X2 Y Q hY hlen hY1 hY2 _hX2 hQ1 hQ2
  have hYe : Real.exp 1 ≤ Y := (le_max_left _ _).trans hY
  have hYp : 0 < Y := (Real.exp_pos _).trans_le hYe
  have hYone : 1 ≤ Y := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hX1one : 1 ≤ X1 := hYone.trans hY1
  let L := Real.log Y
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hYp).mpr hYe
  have hLp : 0 < L := by linarith
  have hQY : Q ≤ Y := by
    have hcY : c3 ≤ Real.sqrt Y := (Real.le_sqrt hc3.le hYp.le).mpr ((le_max_right _ _).trans hY)
    have hx : Y ^ (-(1 / 2 : ℝ)) ≥ X2 ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hYp hY2 (by norm_num)
    have hx0 : 0 ≤ X2 ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (hYp.le.trans hY2) _
    have hl : L ^ (-(1 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
    change Q ≤ c3 * Y * X2 ^ (-(1 / 2 : ℝ)) * L ^ (-(1 : ℝ)) at hQ2
    calc
      _ ≤ _ := hQ2
      _ ≤ Real.sqrt Y * Y * Y ^ (-(1 / 2 : ℝ)) * 1 := by gcongr
      _ = _ := by
        rw [Real.rpow_neg hYp.le, ← Real.sqrt_eq_rpow]
        field_simp [(Real.sqrt_pos.2 hYp).ne']
  have hQlog : 1 + Real.log ⌊Q⌋₊ ≤ 2 * L := by
    have hq : 0 < (⌊Q⌋₊ : ℝ) := by exact_mod_cast (Nat.le_floor (by simpa using hQ1) : 1 ≤ ⌊Q⌋₊)
    have hl := Real.log_le_log hq ((Nat.floor_le (by linarith)).trans hQY)
    dsimp [L] at *
    linarith
  have hsize : Y + 1 + Real.sqrt (X1 + Y + 1) ≤ (2 + 2 / c1) * Y := by
    have hsq : c1 * Real.sqrt X1 ≤ Y := by
      rw [Real.sqrt_eq_rpow]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1one (by linarith)) hc1.le).trans hlen
    have hroot : Real.sqrt (X1 + Y + 1) ≤ 2 * Real.sqrt X1 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ X1)]
      nlinarith
    have hh : Real.sqrt X1 ≤ Y / c1 := (le_div_iff₀ hc1).mpr (by linarith)
    linarith [hroot, hh, show (2 + 2 / c1) * Y = 2 * Y + 2 * (Y / c1) by ring]
  have hcut : (L ^ C) ^ (-(1 / 4 : ℝ)) * L ≤ L ^ (-A) := by
    rw [← Real.rpow_mul hLp.le]
    conv_lhs => congr; rfl; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hLp]
    apply Real.rpow_le_rpow_of_exponent_le hL1
    linarith
  let D := fun q k => ‖kTruncS C Y (2 * k) q a - (Sqa (2 * k) q a : ℂ)‖
  have hD q (hq : q ∈ Icc 1 ⌊Q⌋₊) k
      (hk : k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q a ≠ 0)) := by
    have hkp : (0 : ℝ) < k := (by linarith : 0 ≤ X1).trans_lt
      ((Fourier398.window_mem _ _ _).mp (mem_filter.mp hk).1).1
    have hkn : 0 < k := by exact_mod_cast hkp
    have hq1 := (mem_Icc.mp hq).1
    exact hpoint C Y hYp hL1 (2 * k) q (by omega) (by omega) a (mem_filter.mp hk).2
  have hs := tail_sum_of_rankin_z6p3v X1 Y (L ^ C) (by linarith) hYp.le
    (Real.rpow_pos_of_pos hLp _) ⌊Q⌋₊ a D hD
  simp_rw [← sum_mul]
  change (∑ q ∈ Icc 1 ⌊Q⌋₊, ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q a ≠ 0), D q k) * Y ≤ _
  calc
    _ ≤ K * (L ^ C) ^ (-(1 / 4 : ℝ)) * (Y + 1 + Real.sqrt (X1 + Y + 1)) *
        (1 + Real.log ⌊Q⌋₊) * Y := mul_le_mul_of_nonneg_right hs hYp.le
    _ ≤ K * (L ^ C) ^ (-(1 / 4 : ℝ)) * ((2 + 2 / c1) * Y) * (2 * L) * Y := by
      have hK : 0 ≤ K := mul_nonneg (Hs_nonneg _ _) (pow_nonneg (Kc_pos _).le _)
      have hlog : 0 ≤ 1 + Real.log ⌊Q⌋₊ := by linarith [Real.log_natCast_nonneg ⌊Q⌋₊]
      have hpow := Real.rpow_nonneg (Real.rpow_nonneg hLp.le C) (-(1 / 4 : ℝ))
      gcongr
    _ = K * (2 + 2 / c1) * 2 * Y ^ 2 * ((L ^ C) ^ (-(1 / 4 : ℝ)) * L) := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left hcut (by dsimp [K]; positivity [Hs_nonneg (1 / 4) 2, Kc_pos (1 / 4)])

theorem ramC_squarefree_product_z6p3v (r q : ℕ) :
    ((ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) * ramC q (-(r : ℤ)) =
      if Squarefree q then (gS r q 0 : ℂ) else 0 := by
  by_cases hq : Squarefree q
  · rw [ite_eq_left hq]
    let f : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ) ^ 2 * ((n.totient : ℂ) ^ 2)⁻¹ *
      ∑ d ∈ (n.gcd r).divisors, (d : ℂ) * (ArithmeticFunction.moebius (n / d) : ℂ)
    have hf (n : ℕ) (hn : 0 < n) : ((ArithmeticFunction.moebius n : ℂ) ^ 2 / (n.totient : ℂ) ^ 2) * ramC n (-(r : ℤ)) = f n := by
      dsimp [f]
      rw [ramC_divisor_z6p3v hn]
      simp only [Int.natAbs_neg, Int.natAbs_natCast, div_eq_mul_inv]
    rw [hf q (Nat.pos_of_ne_zero hq.ne_zero)]
    rw [Nat.multiplicative_factorization f (fun _ _ hc => pintz_pole_term_mul_z6p3v hc r)
      (pintz_pole_term_one_z6p3v r) hq.ne_zero]
    unfold Finsupp.prod gS gW
    rw [Complex.ofReal_prod]
    apply prod_congr rfl
    intro p hp
    change p ∈ q.primeFactors at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    simp only [Nat.factorization_eq_one_of_squarefree hq hpp (Nat.dvd_of_mem_primeFactors hp), pow_one]
    have hv := kluyver_prime_val_z6p3v hpp r
    have hne : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr hpp.ne_one)
    dsimp [f]
    rw [hv, ArithmeticFunction.moebius_apply_prime hpp, Nat.totient_prime hpp, Nat.cast_pred hpp.pos]
    simp only [sub_zero, cPZ, Int.natCast_dvd_natCast]
    split_ifs <;> push_cast <;> field_simp
  · simp [hq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]

/-- LEAF. Kawada page 56 display 6.5 in the unprogressed binary case. Class EASY.
The usual positive-argument Ramanujan series truncated by the modulus has a Rankin tail
bounded by a negative power of the cutoff times the Rankin weight of the argument. -/
theorem ramanujan_rankin_tail_z6p3v {σ z : ℝ} (hσ : 0 < σ) (hσ2 : σ ≤ 1 / 2) (hz : 0 < z)
    {r : ℕ} (hr : 0 < r) :
    ‖(∑ q ∈ Icc 1 ⌊z⌋₊, ((ArithmeticFunction.moebius q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) * ramC q (-(r : ℤ))) - (S r : ℂ)‖ ≤
      z ^ (-σ) * (Kc σ * Hs σ r) := by
  have hZ : Zsq z z = (Icc 1 ⌊z⌋₊).filter Squarefree := by
    ext q
    simp only [Zsq, mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2,
      (Nat.le_floor_iff hz.le).mp (mem_Icc.mp h.1).2⟩⟩
  simp_rw [ramC_squarefree_product_z6p3v]
  rw [← sum_filter, ← hZ, ← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  simpa using tail_pointwise (σ := σ) hσ hσ2 (m := 0) (n := r) hr hz le_rfl


theorem ramC_unrestricted_z6p3v {q : ℕ} (hq : 0 < q) (m : ℤ) :
    (∑ d ∈ (Icc 1 q).filter (fun d : ℕ => d.Coprime q), ramC q (m - d)) =
      (ArithmeticFunction.moebius q : ℂ) * ramC q m := by
  let W := (Icc 1 q).filter (fun d : ℕ => d.Coprime q)
  have hp (b : ℕ) (hb : b ∈ W) : ramC q (-(b : ℤ)) = (ArithmeticFunction.moebius q : ℂ) := by
    have hc : q.gcd b = 1 := ((mem_filter.mp hb).2.symm).gcd_eq_one
    rw [ramC_divisor_z6p3v hq, Int.natAbs_neg, Int.natAbs_natCast, hc, Nat.divisors_one, sum_singleton, Nat.div_one]
    norm_num
  have he (u v : ℝ) : eA (u + v) = eA u * eA v := by
    unfold eA
    push_cast
    rw [mul_add, Complex.exp_add]
  change ∑ d ∈ W, ramC q (m - (d : ℤ)) = (ArithmeticFunction.moebius q : ℂ) * ramC q m
  unfold ramC
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro b hb
  have hs (d : ℕ) : eA ((b : ℝ) / q * ((m - (d : ℤ) : ℤ) : ℝ)) =
      eA ((b : ℝ) / q * m) * eA ((d : ℝ) / q * ((-(b : ℤ) : ℤ) : ℝ)) := by
    rw [← he]
    push_cast
    congr 1
    ring
  simp_rw [hs, ← mul_sum]
  have hPb := hp b hb
  unfold ramC at hPb
  rw [hPb, mul_comm]

private theorem residue_sum_swap_z6p3v {M : Type*} [AddCommMonoid M] {q : ℕ}
    (hq : 0 < q) (f : ℕ → M) (h : f q = f 0) :
    (∑ n ∈ Icc 1 q, f n) = ∑ n ∈ range q, f n := by
  have e : Icc 1 q = Ico 1 (q + 1) := by
    ext n
    simp only [mem_Icc, mem_Ico]
    omega
  rw [e, sum_Ico_succ_top (by omega), range_eq_Ico, sum_eq_sum_Ico_succ_bot hq, h, add_comm]

private theorem gcd_modEq_z6p3v {q : ℕ} {a b : ℤ}
    (h : a ≡ b [ZMOD q]) : Int.gcd a q = Int.gcd b q := by
  have hg {d : ℕ} (hd : d ∣ q) : d ∣ a.natAbs ↔ d ∣ b.natAbs := by
    rw [← Int.natCast_dvd, ← Int.natCast_dvd]
    exact (h.of_dvd (by exact_mod_cast hd)).dvd_iff
  change a.natAbs.gcd q = b.natAbs.gcd q
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd ((hg (Nat.gcd_dvd_right _ _)).mp (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
  · exact Nat.dvd_gcd ((hg (Nat.gcd_dvd_right _ _)).mpr (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)

theorem ramC_residue_split_z6p3v {g d : ℕ} (hg : 0 < g) (hd : 0 < d) (hgd : g.Coprime d)
    (m a : ℤ) (ha : Int.gcd a g = 1) :
    (∑ b ∈ (Icc 1 (g * d)).filter (fun b : ℕ => (b : ℤ) ≡ a [ZMOD g] ∧ b.Coprime (g * d)),
      ramC (g * d) (m - b)) =
      ramC g (m - a) * ∑ b ∈ (Icc 1 d).filter (fun b : ℕ => b.Coprime d), ramC d (m - b) := by
  let n := g * d
  have hn : 0 < n := Nat.mul_pos hg hd
  have hgI : (0 : ℤ) < g := by exact_mod_cast hg
  have hm {t u : ℕ} (h : t ≡ u [MOD d]) : (m - (t : ℤ)) ≡ (m - (u : ℤ)) [ZMOD d] :=
    (Int.ModEq.refl m).sub (Int.natCast_modEq_iff.mpr h)
  have hng : n ≡ 0 [MOD g] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hnn : n ≡ 0 [MOD n] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  have hdd : d ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  have hn0 : (n : ℤ) ≡ 0 [ZMOD n] := Int.natCast_modEq_iff.mpr hnn
  have ha0 : ((n : ℤ) ≡ a [ZMOD g]) ↔ (0 : ℤ) ≡ a [ZMOD g] :=
    ⟨fun h => (Int.natCast_modEq_iff.mpr hng).symm.trans h,
      fun h => (Int.natCast_modEq_iff.mpr hng).trans h⟩
  have hc0 : n.Coprime n ↔ (0 : ℕ).Coprime n := by
    change Int.gcd (n : ℤ) n = 1 ↔ Int.gcd (0 : ℤ) n = 1
    rw [gcd_modEq_z6p3v hn0]
  have hleft (b : ℕ) : b.Coprime n ↔ b.Coprime g ∧ b.Coprime d := Nat.coprime_mul_iff_right
  let f : ℕ → ℂ := fun b => if (b : ℤ) ≡ a [ZMOD g] ∧ b.Coprime n then ramC n (m - b) else 0
  let j : ℕ → ℂ := fun b => if b.Coprime d then ramC d (m - b) else 0
  have hf0 : f n = f 0 := by
    dsimp [f]
    simp only [ha0, hc0, ramC_congr_z6p3v hn ((Int.ModEq.refl m).sub hn0)]
  have hj0 : j d = j 0 := by
    have hcc : d.Coprime d ↔ (0 : ℕ).Coprime d := by
      change Int.gcd (d : ℤ) d = 1 ↔ Int.gcd (0 : ℤ) d = 1
      have hdd' : (d : ℤ) ≡ 0 [ZMOD d] := by simpa only [Nat.cast_zero] using Int.natCast_modEq_iff.mpr hdd
      rw [gcd_modEq_z6p3v hdd']
    dsimp [j]
    simp only [hcc, ramC_congr_z6p3v hd (hm hdd), Nat.cast_zero]
  change (∑ b ∈ (Icc 1 n).filter (fun b : ℕ => (b : ℤ) ≡ a [ZMOD g] ∧ b.Coprime n), ramC n (m - b)) = _
  rw [sum_filter, residue_sum_swap_z6p3v hn f hf0, sum_filter, residue_sum_swap_z6p3v hd j hj0]
  dsimp [f, j]
  rw [← sum_filter, ← sum_filter, mul_sum]
  let R := (range n).filter (fun b : ℕ => (b : ℤ) ≡ a [ZMOD g] ∧ b.Coprime n)
  let T := (range d).filter (fun b : ℕ => b.Coprime d)
  change ∑ b ∈ R, ramC n (m - b) = ∑ b ∈ T, ramC g (m - a) * ramC d (m - b)
  have hmod {b : ℕ} : b % d ≡ b [MOD d] := Nat.mod_modEq _ _
  have hcd {b t : ℕ} (hbt : b ≡ t [MOD d]) : b.Coprime d ↔ t.Coprime d := by
    change Int.gcd (b : ℤ) d = 1 ↔ Int.gcd (t : ℤ) d = 1
    rw [gcd_modEq_z6p3v (Int.natCast_modEq_iff.mpr hbt)]
  apply sum_bij (fun b _ => b % d)
  · intro b hb
    obtain ⟨_, _, hc⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd), (hcd hmod).mpr ((hleft b).mp hc).2⟩
  · intro b hb c hc hbc
    obtain ⟨hb₀, hb₁, _⟩ := mem_filter.mp hb
    obtain ⟨hc₀, hc₁, _⟩ := mem_filter.mp hc
    have h₁ := Int.natCast_modEq_iff.mp (hb₁.trans hc₁.symm)
    have h₂ : b ≡ c [MOD d] := hbc
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hgd).mp ⟨h₁, h₂⟩).eq_of_lt_of_lt (mem_range.mp hb₀) (mem_range.mp hc₀)
  · intro t ht
    let b0 := (a % (g : ℤ)).toNat
    let b : ℕ := Nat.chineseRemainder hgd b0 t
    have hmodg : (b : ℤ) ≡ a [ZMOD g] := by
      have hb : b ≡ b0 [MOD g] := (Nat.chineseRemainder hgd b0 t).2.1
      have h0 : (b0 : ℤ) = a % (g : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hgI.ne')
      exact (Int.natCast_modEq_iff.mpr hb).trans (by rw [h0]; exact Int.mod_modEq a (g : ℤ))
    have hmodd : b ≡ t [MOD d] := (Nat.chineseRemainder hgd b0 t).2.2
    have hcopg : b.Coprime g := by
      change Int.gcd (b : ℤ) g = 1
      rw [gcd_modEq_z6p3v hmodg, ha]
    refine ⟨b, mem_filter.mpr ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul hgd b0 t hg.ne' hd.ne'), hmodg,
      (hleft b).mpr ⟨hcopg, (hcd hmodd).mpr (mem_filter.mp ht).2⟩⟩, ?_⟩
    exact (show b % d = t % d from hmodd).trans (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ht).1))
  · intro b hb
    rw [ramC_mul_z6p3v hg hd hgd]
    congr 1
    · exact ramC_congr_z6p3v hg ((Int.ModEq.refl m).sub (mem_filter.mp hb).2.1)
    · exact ramC_congr_z6p3v hd (hm hmod.symm)

/-- LEAF. Kawada page 55 display 6.2 for two primes. Class MEDIUM.
On the admissible residue classes, each term of the progression dependent truncation
is the ordinary binary Ramanujan term at r times q divided by the totient of q. -/
theorem ramC_progression_coefficient_z6p3v {r q n : ℕ} (hq : 0 < q) (hn : 0 < n) (a : ℤ)
    (ha : Int.gcd a q = 1) (har : Int.gcd ((r : ℤ) - a) q = 1) :
    (((ArithmeticFunction.moebius n : ℝ) / ((Nat.totient (Nat.lcm q n) : ℝ) * (n.totient : ℝ)) : ℝ) : ℂ) *
      (∑ b ∈ (Icc 1 n).filter (fun b : ℕ => (b : ℤ) ≡ a [ZMOD (Nat.gcd q n : ℤ)] ∧ b.Coprime n),
        ramC n ((r : ℤ) - b)) =
    ((ArithmeticFunction.moebius n : ℂ) ^ 2 / (n.totient : ℂ) ^ 2) * ramC n ((r * q : ℕ) : ℤ) / (q.totient : ℂ) := by
  by_cases hsf : Squarefree n
  · let g := n.gcd q
    let d := n / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
    have hgn : g ∣ n := Nat.gcd_dvd_left _ _
    have hgq : g ∣ q := Nat.gcd_dvd_right _ _
    have hnd : g * d = n := Nat.mul_div_cancel' hgn
    have hd : 0 < d := by
      apply Nat.pos_of_ne_zero
      intro he
      exact hn.ne' (by simpa [he] using hnd.symm)
    have hgd : g.Coprime d := Nat.coprime_of_squarefree_mul (hnd ▸ hsf)
    have hdq : d.Coprime q := Nat.coprime_div_gcd_of_squarefree hsf hq.ne'
    have hga : Int.gcd a g = 1 := by
      change a.natAbs.gcd g = 1
      apply Nat.dvd_one.mp
      rw [← ha]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hgq)
    have hgr : g.gcd ((r : ℤ) - a).natAbs = 1 := by
      apply Nat.dvd_one.mp
      rw [← har]
      change _ ∣ ((r : ℤ) - a).natAbs.gcd q
      exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans hgq)
    have h1 : ramC g ((r : ℤ) - a) = (ArithmeticFunction.moebius g : ℂ) := by
      rw [ramC_divisor_z6p3v hg, hgr, Nat.divisors_one, sum_singleton, Nat.div_one]
      norm_num
    have hdg : d.gcd (r * q) = d.gcd r := by
      apply Nat.dvd_antisymm
      · have hv := Nat.gcd_dvd_left d (r * q)
        exact Nat.dvd_gcd hv ((hdq.of_dvd_left hv).dvd_mul_right.mp (Nat.gcd_dvd_right _ _))
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _))
    have h2 : ramC d ((r * q : ℕ) : ℤ) = ramC d (r : ℤ) := by
      rw [ramC_divisor_z6p3v hd, ramC_divisor_z6p3v hd, Int.natAbs_natCast,
        Int.natAbs_natCast, hdg]
    have h3 : ramC g ((r * q : ℕ) : ℤ) = (g.totient : ℂ) := by
      obtain ⟨s, hs⟩ := hgq.trans (dvd_mul_left q r)
      have hphase (t : ℤ) : eA (t : ℝ) = 1 := by
        unfold eA
        rw [show (2 : ℂ) * Real.pi * Complex.I * ((t : ℝ) : ℂ) =
          (t : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I t
      have hap (b : ℕ) : eA ((b : ℝ) / g * (((r * q : ℕ) : ℤ) : ℝ)) = 1 := by
        have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
        rw [show (b : ℝ) / g * (((r * q : ℕ) : ℤ) : ℝ) = (((b * s : ℕ) : ℤ) : ℝ) by
          rw [hs]
          push_cast
          field_simp]
        exact hphase _
      simp only [ramC, hap, sum_const, nsmul_eq_mul, mul_one]
      rw [← card_redRes_z6p3v (q := g)]
    have hsum : (∑ b ∈ (Icc 1 n).filter (fun b : ℕ => (b : ℤ) ≡ a [ZMOD (Nat.gcd q n : ℤ)] ∧ b.Coprime n),
        ramC n ((r : ℤ) - b)) = (ArithmeticFunction.moebius n : ℂ) * ramC d (r : ℤ) := by
      have hh := ramC_residue_split_z6p3v hg hd hgd (r : ℤ) a hga
      rw [← Nat.gcd_comm n q, ← show g = n.gcd q by rfl, ← hnd]
      rw [hh, h1, ramC_unrestricted_z6p3v hd]
      simp only [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hgd, Int.cast_mul, mul_assoc]
    have hL : Nat.lcm q n = q * d := by
      apply Nat.eq_of_mul_eq_mul_left hg
      calc
        g * Nat.lcm q n = n * q := by rw [Nat.lcm_comm]; exact Nat.gcd_mul_lcm _ _
        _ = g * (q * d) := by rw [← hnd]; ring
    have hφn : n.totient = g.totient * d.totient := by rw [← hnd, Nat.totient_mul hgd]
    have hφL : (Nat.lcm q n).totient = q.totient * d.totient := by rw [hL, Nat.totient_mul hdq.symm]
    have hrC : ramC n ((r * q : ℕ) : ℤ) = (g.totient : ℂ) * ramC d (r : ℤ) := by
      rw [← hnd, ramC_mul_z6p3v hg hd hgd, h2, h3]
    rw [hsum, hrC, hφn, hφL]
    have hgφ : (g.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hg).ne'
    have hdφ : (d.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd).ne'
    have hqφ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
    push_cast
    field_simp
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]

theorem kTruncS_progression_truncation_eq_z6p3v (C Y : ℝ) (r q : ℕ) (hq : 0 < q)
    (a : ℤ) (h : Sqa r q a ≠ 0) :
    kTruncS C Y r q a =
      (∑ n ∈ Icc 1 ⌊Real.log Y ^ C⌋₊,
        ((ArithmeticFunction.moebius n : ℂ) ^ 2 / (n.totient : ℂ) ^ 2) * ramC n (-((r * q : ℕ) : ℤ))) / (q.totient : ℂ) := by
  have h0 : Even r ∧ Int.gcd a q = 1 ∧ Int.gcd (a - (r : ℤ)) q = 1 := by
    by_contra h0
    simp [Sqa, h0] at h
  have h1 : Int.gcd ((r : ℤ) - a) q = 1 := by
    have e : (r : ℤ) - a = -(a - (r : ℤ)) := by ring
    rw [e]
    change (-(a - (r : ℤ))).natAbs.gcd q = 1
    rw [Int.natAbs_neg]
    exact h0.2.2
  rw [kTruncS, sum_div]
  apply sum_congr rfl
  intro n hn
  have hn1 := (mem_Icc.mp hn).1
  have hcoef := ramC_progression_coefficient_z6p3v hq hn1 a h0.2.1 h1
  push_cast at hcoef ⊢
  rw [hcoef]
  rw [ramC_neg_z6p3v (by omega : 0 < n) ((r : ℤ) * (q : ℤ))]

theorem pointwise_tail_z6p3v (C Y : ℝ) (_hY : 0 < Y) (hL : 1 ≤ Real.log Y)
    (r q : ℕ) (hr : 0 < r) (hq : 0 < q) (a : ℤ) (h : Sqa r q a ≠ 0) :
    ‖kTruncS C Y r q a - (Sqa r q a : ℂ)‖ ≤
      (Real.log Y ^ C) ^ (-(1 / 4 : ℝ)) * Kc (1 / 4) * (Hs (1 / 4) (r * q) / q.totient) := by
  have h0 : Even r ∧ Int.gcd a q = 1 ∧ Int.gcd (a - (r : ℤ)) q = 1 := by
    by_contra h0
    simp [Sqa, h0] at h
  rw [kTruncS_progression_truncation_eq_z6p3v C Y r q hq a h]
  rw [Sqa, ite_eq_left h0, Complex.ofReal_div, Complex.ofReal_natCast, ← sub_div, norm_div, Complex.norm_natCast]
  have hb := ramanujan_rankin_tail_z6p3v (σ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    (Real.rpow_pos_of_pos (by linarith : 0 < Real.log Y) C) (Nat.mul_pos hr hq)
  refine (div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)).trans_eq ?_
  ring

/-- LEAF: Kawada 1993 display 3.12, proved in section 6, and display 3.13, for k = 2:
`S(b;a,q) = σ(b;a,q) + O(q^{-1} τ_K(q) τ_K(R(b)) L^{-C+1})` under 3.1 to 3.3, here
`Sqa ≠ 0`, summed with `∑ τ_K(q)/q ≪ L^K` and `∑_b τ_K(R(b)) ≪ y L^{K1}`. Class HARD. -/
theorem leaf_singular_truncation :
    ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ C0 : ℝ, ∀ C : ℝ, C0 ≤ C → ∃ B : ℝ, 0 < B ∧
    ∀ c1 c3 : ℝ, 0 < c1 → 0 < c3 → ∀ a2 : ℤ, ∃ K Y0 : ℝ,
    ∀ X1 X2 Y Q2 : ℝ, Y0 ≤ Y → c1 * X1 ^ (2 / 3 + ε) ≤ Y →
      Y ≤ X1 → Y ≤ X2 → X2 ≤ 2 * X1 - Y →
      1 ≤ Q2 → Q2 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-B) →
      ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 ≠ 0),
        ‖kTruncS C Y (2 * k) q2 a2 - (Sqa (2 * k) q2 a2 : ℂ)‖ * Y ≤
          K * Y ^ 2 * Real.log Y ^ (-A) :=
  singular_truncation_core_z6p3v pointwise_tail_z6p3v

/-- Assembly: `leaf_major_arcs` from the three leaves. Statement identical to
`Decomp598Theorem6LeavesKawada.leaf_major_arcs`. -/
theorem leaf_major_arcs_of_leaves :
    ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ C0 : ℝ, ∀ C : ℝ, C0 ≤ C → ∃ B : ℝ, 0 < B ∧
    ∀ c1 c3 : ℝ, 0 < c1 → 0 < c3 → ∀ a2 : ℤ, ∃ K Y0 : ℝ,
    ∀ X1 X2 Y Q2 : ℝ, Y0 ≤ Y → c1 * X1 ^ (2 / 3 + ε) ≤ Y →
      Y ≤ X1 → Y ≤ X2 → X2 ≤ 2 * X1 - Y →
      1 ≤ Q2 → Q2 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-B) →
      ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, ∑ k ∈ kRange X1 Y,
        ‖(∫ α in unitDom X1 ∩ kMajor A C Y, circF X1 X2 Y q2 a2 (2 * k) α) -
          (Sqa (2 * k) q2 a2 * Y : ℝ)‖ ≤
          K * Y ^ 2 * Real.log Y ^ (-A) := by
  intro A ε hA hε
  obtain ⟨C1, h1⟩ := leaf_major_sigma_zero A ε hA hε
  obtain ⟨C2, h2⟩ := leaf_major_truncated A ε hA hε
  obtain ⟨C3, h3⟩ := leaf_singular_truncation A ε hA hε
  refine ⟨max C1 (max C2 C3), fun C hC => ?_⟩
  obtain ⟨B1, hB1, g1⟩ := h1 C (le_trans (le_max_left _ _) hC)
  obtain ⟨B2, hB2, g2⟩ := h2 C (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC)
  obtain ⟨B3, hB3, g3⟩ := h3 C (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC)
  refine ⟨max B1 (max B2 B3), lt_max_of_lt_left hB1, fun c1 c3 hc1 hc3 a2 => ?_⟩
  obtain ⟨K1, Y1, g1⟩ := g1 c1 c3 hc1 hc3 a2
  obtain ⟨K2, Y2, g2⟩ := g2 c1 c3 hc1 hc3 a2
  obtain ⟨K3, Y3, g3⟩ := g3 c1 c3 hc1 hc3 a2
  refine ⟨K1 + K2 + K3, max (max Y1 (max Y2 Y3)) (Real.exp 1), ?_⟩
  intro X1 X2 Y Q2 hY0 e1 e2 e3 e4 hQ1 hQ2
  have hYe : Real.exp 1 ≤ Y := le_trans (le_max_right _ _) hY0
  have hYm : max Y1 (max Y2 Y3) ≤ Y := le_trans (le_max_left _ _) hY0
  have hYpos : 0 < Y := lt_of_lt_of_le (Real.exp_pos 1) hYe
  have hL : 1 ≤ Real.log Y := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hYe
  have hX2pos : 0 < X2 := lt_of_lt_of_le hYpos e3
  have hbase : 0 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) := by
    have := Real.rpow_pos_of_pos hX2pos (-(1 / 2) : ℝ)
    positivity
  have hQ : ∀ Bi, Bi ≤ max B1 (max B2 B3) →
      Q2 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-Bi) := fun Bi hBi =>
    hQ2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg hBi)) hbase)
  have b1 := g1 X1 X2 Y Q2 (le_trans (le_max_left _ _) hYm) e1 e2 e3 e4 hQ1
    (hQ B1 (le_max_left _ _))
  have b2 := g2 X1 X2 Y Q2 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hYm)
    e1 e2 e3 e4 hQ1 (hQ B2 (le_trans (le_max_left _ _) (le_max_right _ _)))
  have b3 := g3 X1 X2 Y Q2 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hYm)
    e1 e2 e3 e4 hQ1 (hQ B3 (le_trans (le_max_right _ _) (le_max_right _ _)))
  set I : ℕ → ℕ → ℂ := fun q2 k => ∫ α in unitDom X1 ∩ kMajor A C Y,
    circF X1 X2 Y q2 a2 (2 * k) α with hI
  have hsplit : ∀ q2, ∑ k ∈ kRange X1 Y, ‖I q2 k - ((Sqa (2 * k) q2 a2 * Y : ℝ) : ℂ)‖ ≤
      ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 = 0), ‖I q2 k‖ +
      (∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 ≠ 0),
        ‖I q2 k - kTruncS C Y (2 * k) q2 a2 * (Y : ℂ)‖ +
      ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 ≠ 0),
        ‖kTruncS C Y (2 * k) q2 a2 - (Sqa (2 * k) q2 a2 : ℂ)‖ * Y) := by
    intro q2
    rw [← sum_filter_add_sum_filter_not (kRange X1 Y) (fun k => Sqa (2 * k) q2 a2 = 0),
      ← sum_add_distrib]
    refine add_le_add (le_of_eq (sum_congr rfl fun k hk => ?_))
      (sum_le_sum fun k hk => ?_)
    · rw [(mem_filter.mp hk).2]
      simp
    · have hcalc : I q2 k - ((Sqa (2 * k) q2 a2 * Y : ℝ) : ℂ) =
          (I q2 k - kTruncS C Y (2 * k) q2 a2 * (Y : ℂ)) +
            (kTruncS C Y (2 * k) q2 a2 - (Sqa (2 * k) q2 a2 : ℂ)) * (Y : ℂ) := by
        push_cast
        ring
      rw [hcalc]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hYpos]
  calc _ ≤ ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, (∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 = 0),
        ‖I q2 k‖ +
      (∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 ≠ 0),
        ‖I q2 k - kTruncS C Y (2 * k) q2 a2 * (Y : ℂ)‖ +
      ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 ≠ 0),
        ‖kTruncS C Y (2 * k) q2 a2 - (Sqa (2 * k) q2 a2 : ℂ)‖ * Y)) :=
        sum_le_sum fun q2 _ => hsplit q2
    _ = ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 = 0),
          ‖I q2 k‖ +
        (∑ q2 ∈ Icc 1 ⌊Q2⌋₊, ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 ≠ 0),
          ‖I q2 k - kTruncS C Y (2 * k) q2 a2 * (Y : ℂ)‖ +
        ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 ≠ 0),
          ‖kTruncS C Y (2 * k) q2 a2 - (Sqa (2 * k) q2 a2 : ℂ)‖ * Y) := by
      simp_rw [sum_add_distrib]
    _ ≤ K1 * Y ^ 2 * Real.log Y ^ (-A) +
        (K2 * Y ^ 2 * Real.log Y ^ (-A) + K3 * Y ^ 2 * Real.log Y ^ (-A)) :=
        add_le_add b1 (add_le_add b2 b3)
    _ = _ := by ring


private theorem log_rpow_le_eventually_z6p3v (r : ℝ) {s : ℝ} (hs : 0 < s) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ r ≤ c * x ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop r hs).bound hc
  filter_upwards [h, Filter.eventually_ge_atTop 1] with x hx hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
  exact hx

private theorem reduced_eq_z6p3v {q a q' a' : ℕ} (hq : 0 < q) (ha : a.Coprime q) (ha' : a'.Coprime q')
    (h : a * q' = a' * q) : q = q' ∧ a = a' := by
  have h1 : q ∣ q' := by
    have : q ∣ a * q' := ⟨a', by rw [h]; ring⟩
    exact (Nat.Coprime.symm ha).dvd_of_dvd_mul_left this
  have h2 : q' ∣ q := by
    have : q' ∣ a' * q := ⟨a, by rw [← h]; ring⟩
    exact (Nat.Coprime.symm ha').dvd_of_dvd_mul_left this
  have hqq := Nat.dvd_antisymm h1 h2
  subst hqq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq h⟩

private theorem major_arc_geometry_z6p3v (R w s : ℝ) (hR : 0 < R) (hw : 0 ≤ w) (hws : w ≤ s)
    (hs : s + w ≤ 1 / R) (hsep : 2 * w * R ^ 2 < 1) :
    (∀ q ∈ Icc 1 ⌊R⌋₊, ∀ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
      Set.Icc ((a : ℝ) / q - w) ((a : ℝ) / q + w) ⊆ Set.Icc s (1 + s)) ∧
    (∀ q ∈ Icc 1 ⌊R⌋₊, ∀ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
      ∀ q' ∈ Icc 1 ⌊R⌋₊, ∀ a' ∈ (Icc 1 q').filter (fun a => Nat.Coprime a q'), (q, a) ≠ (q', a') →
      Disjoint (Set.Icc ((a : ℝ) / q - w) ((a : ℝ) / q + w))
        (Set.Icc ((a' : ℝ) / q' - w) ((a' : ℝ) / q' + w))) := by
  have hqR {q : ℕ} (hq : q ∈ Icc 1 ⌊R⌋₊) : (0 : ℝ) < q ∧ (q : ℝ) ≤ R :=
    ⟨by exact_mod_cast (mem_Icc.mp hq).1, (Nat.le_floor_iff hR.le).mp (mem_Icc.mp hq).2⟩
  refine ⟨?_, ?_⟩
  · intro q hq a ha x hx
    obtain ⟨hq0, hqr⟩ := hqR hq
    obtain ⟨ha1, haq⟩ := mem_Icc.mp (mem_filter.mp ha).1
    have ha0 : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have har : (a : ℝ) ≤ q := by exact_mod_cast haq
    have hsmall : 1 / R ≤ (a : ℝ) / q := (one_div_le_one_div_of_le hq0 hqr).trans
      (div_le_div_of_nonneg_right ha0 hq0.le)
    have hbig : (a : ℝ) / q ≤ 1 := (div_le_one hq0).mpr har
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro q hq a ha q' hq' a' ha' hne
    obtain ⟨hq0, hqr⟩ := hqR hq
    obtain ⟨hq'0, hq'r⟩ := hqR hq'
    let d : ℤ := (a : ℤ) * q' - (a' : ℤ) * q
    have hd : d ≠ 0 := by
      intro he
      have he' : a * q' = a' * q := by
        have hi : (a : ℤ) * q' = (a' : ℤ) * q := by dsimp [d] at he; omega
        exact_mod_cast hi
      obtain ⟨e1, e2⟩ := reduced_eq_z6p3v (mem_Icc.mp hq).1
        (mem_filter.mp ha).2 (mem_filter.mp ha').2 he'
      exact hne (by rw [e1, e2])
    have hd1 : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd
    rw [Set.disjoint_left]
    intro x hx hx'
    have hh : |(a : ℝ) / q - (a' : ℝ) / q'| ≤ 2 * w := by
      apply abs_le.mpr
      constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
    have he : (a : ℝ) / q - (a' : ℝ) / q' = (d : ℝ) / ((q : ℝ) * q') := by
      dsimp [d]
      push_cast
      field_simp
    rw [he, abs_div, abs_of_pos (mul_pos hq0 hq'0), div_le_iff₀ (mul_pos hq0 hq'0)] at hh
    have hqq : (q : ℝ) * q' ≤ R ^ 2 := by rw [pow_two]; exact mul_le_mul hqr hq'r hq'0.le hR.le
    have hl : |(d : ℝ)| ≤ 2 * w * R ^ 2 := hh.trans (mul_le_mul_of_nonneg_left hqq (by positivity))
    linarith

private theorem major_width_geometry_z6p3v (A C ε c : ℝ) (hε : 0 < ε) (hc : 0 < c) :
    ∃ Y₀ : ℝ, ∀ X Y : ℝ, Y₀ ≤ Y → c * X ^ (2 / 3 + ε) ≤ Y → Y ≤ X →
      let R := Real.log Y ^ C
      let w := Y⁻¹ * Real.log Y ^ (2 * A + 2 * C + 2)
      let s := X ^ (-(1 / 6) : ℝ)
      0 < R ∧ 0 < w ∧ w ≤ 1 / 2 ∧ w ≤ s ∧ s + w ≤ 1 / R ∧ 2 * w * R ^ 2 < 1 := by
  let D := 2 * A + 2 * C + 2
  have h1 := log_rpow_le_eventually_z6p3v D (show (0 : ℝ) < 3 / 4 by norm_num)
    (show 0 < c ^ (1 / 4 : ℝ) by positivity)
  have h2 := log_rpow_le_eventually_z6p3v C (show (0 : ℝ) < 1 / 6 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have h3 := log_rpow_le_eventually_z6p3v (D + 2 * C) (show (0 : ℝ) < 1 by norm_num)
    (show (0 : ℝ) < 1 / 4 by norm_num)
  have h4 := log_rpow_le_eventually_z6p3v D (show (0 : ℝ) < 1 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp (h1.and (h2.and (h3.and h4)))
  refine ⟨max Y₀ (Real.exp 1), ?_⟩
  intro X Y hY hxy hyx
  obtain ⟨b1, b2, b3, b4⟩ := hY₀ Y ((le_max_left _ _).trans hY)
  let R := Real.log Y ^ C
  let w := Y⁻¹ * Real.log Y ^ D
  let s := X ^ (-(1 / 6) : ℝ)
  change 0 < R ∧ 0 < w ∧ w ≤ 1 / 2 ∧ w ≤ s ∧ s + w ≤ 1 / R ∧ 2 * w * R ^ 2 < 1
  have hYe : Real.exp 1 ≤ Y := (le_max_right _ _).trans hY
  have hYp : 0 < Y := (Real.exp_pos _).trans_le hYe
  have hY1 : 1 ≤ Y := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hX1 := hY1.trans hyx
  have hXp : 0 < X := by linarith
  have hLp : 0 < Real.log Y := by linarith [(Real.le_log_iff_exp_le hYp).mpr hYe]
  have hR : 0 < R := Real.rpow_pos_of_pos hLp _
  have hw : 0 < w := mul_pos (inv_pos.mpr hYp) (Real.rpow_pos_of_pos hLp _)
  have hs : w ≤ s := by
    have hh : c * X ^ (2 / 3 : ℝ) ≤ Y :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) hc.le).trans hxy
    have hp := Real.rpow_le_rpow (by positivity : 0 ≤ c * X ^ (2 / 3 : ℝ)) hh (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hXp.le (2 / 3 : ℝ)), ← Real.rpow_mul hXp.le,
      show (2 / 3 : ℝ) * (1 / 4) = 1 / 6 by norm_num] at hp
    dsimp [w, s]
    rw [Real.rpow_neg hXp.le, ← one_div (X ^ (1 / 6 : ℝ)), le_div_iff₀ (Real.rpow_pos_of_pos hXp _)]
    calc
      _ ≤ Y⁻¹ * (c ^ (1 / 4 : ℝ) * Y ^ (3 / 4 : ℝ)) * X ^ (1 / 6 : ℝ) := by gcongr
      _ = Y⁻¹ * (Y ^ (3 / 4 : ℝ) * (c ^ (1 / 4 : ℝ) * X ^ (1 / 6 : ℝ))) := by ring
      _ ≤ Y⁻¹ * (Y ^ (3 / 4 : ℝ) * Y ^ (1 / 4 : ℝ)) := by gcongr
      _ = _ := by
        rw [← Real.rpow_add hYp, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one, inv_mul_cancel₀ hYp.ne']
  refine ⟨hR, hw, ?_, hs, ?_, ?_⟩
  · dsimp [w]
    rw [Real.rpow_one] at b4
    refine (mul_le_mul_of_nonneg_left b4 (inv_nonneg.mpr hYp.le)).trans_eq ?_
    field_simp
  · have hsy : s ≤ Y ^ (-(1 / 6) : ℝ) := Real.rpow_le_rpow_of_nonpos hYp hyx (by norm_num)
    have hSR : (s + w) * R ≤ 1 := by
      calc
        _ ≤ (2 * Y ^ (-(1 / 6) : ℝ)) * ((1 / 2 : ℝ) * Y ^ (1 / 6 : ℝ)) := by
          apply mul_le_mul (by linarith) b2 hR.le (by positivity)
        _ = _ := by
          rw [show (2 * Y ^ (-(1 / 6) : ℝ)) * (1 / 2 * Y ^ (1 / 6 : ℝ)) =
            Y ^ (-(1 / 6) : ℝ) * Y ^ (1 / 6 : ℝ) by ring]
          rw [← Real.rpow_add hYp, show (-(1 / 6) : ℝ) + 1 / 6 = 0 by norm_num, Real.rpow_zero]
    exact (le_div_iff₀ hR).mpr hSR
  · dsimp only [w, R]
    let L := Real.log Y
    change 2 * (Y⁻¹ * L ^ D) * (L ^ C) ^ 2 < 1
    have e : L ^ D * (L ^ C) ^ 2 = L ^ (D + 2 * C) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLp.le, ← Real.rpow_add hLp]
      congr 1
      push_cast
      ring
    rw [Real.rpow_one] at b3
    calc
      _ = 2 * Y⁻¹ * (L ^ D * (L ^ C) ^ 2) := by ring
      _ = 2 * Y⁻¹ * L ^ (D + 2 * C) := by rw [e]
      _ ≤ 2 * Y⁻¹ * ((1 / 4 : ℝ) * Y) := mul_le_mul_of_nonneg_left b3 (by positivity)
      _ = 1 / 2 := by field_simp; norm_num
      _ < _ := by norm_num

private theorem major_translate_integral_z6p3v (R w s : ℝ) (hR : 0 < R) (hw : 0 ≤ w) (hws : w ≤ s)
    (hs : s + w ≤ 1 / R) (hsep : 2 * w * R ^ 2 < 1) {F : ℝ → ℂ} (hF : Continuous F) :
    (∫ x in Set.Icc s (1 + s) ∩ majorArcs R w, F x) =
      ∑ q ∈ Icc 1 ⌊R⌋₊, ∑ a ∈ (Icc 1 q).filter (fun a => Nat.Coprime a q),
        ∫ x in Set.Ioo (-w) w, F ((a : ℝ) / q + x) := by
  obtain ⟨hsub, hdisj⟩ := major_arc_geometry_z6p3v R w s hR hw hws hs hsep
  let S := (Icc 1 ⌊R⌋₊).sigma (fun q => (Icc 1 q).filter (fun a => Nat.Coprime a q))
  let arc := fun p : Σ _ : ℕ, ℕ => Set.Icc ((p.2 : ℝ) / p.1 - w) ((p.2 : ℝ) / p.1 + w)
  have hU : majorArcs R w = ⋃ p ∈ S, arc p := by
    ext x
    simp only [majorArcs, Set.mem_iUnion, S, Finset.mem_sigma, exists_prop, Sigma.exists, arc,
      Finset.mem_filter, mem_Icc]
    constructor
    · rintro ⟨q, hq, a, ha, h⟩
      exact ⟨q, a, ⟨hq, ha⟩, h⟩
    · rintro ⟨q, a, ⟨hq, ha⟩, h⟩
      exact ⟨q, hq, a, ha, h⟩
  have hbase : majorArcs R w ⊆ Set.Icc s (1 + s) := by
    rw [hU]
    intro x hx
    obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hq, ha⟩ := mem_sigma.mp hp
    exact hsub p.1 hq p.2 ha hx
  rw [Set.inter_eq_right.mpr hbase, hU, integral_biUnion_finset S
    (fun _ _ => measurableSet_Icc) ?_ (fun _ _ => hF.integrableOn_Icc)]
  · unfold S
    rw [sum_sigma]
    apply sum_congr rfl
    intro q hq
    apply sum_congr rfl
    intro a ha
    dsimp [arc]
    rw [integral_Icc_eq_integral_Ioc, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : (a : ℝ) / q - w ≤ (a : ℝ) / q + w),
      ← intervalIntegral.integral_of_le (by linarith : -w ≤ w), intervalIntegral.integral_comp_add_left,
      ← sub_eq_add_neg]
  · intro p hp p' hp' hne
    obtain ⟨hq, ha⟩ := mem_sigma.mp (mem_coe.mp hp)
    obtain ⟨hq', ha'⟩ := mem_sigma.mp (mem_coe.mp hp')
    exact hdisj p.1 hq p.2 ha p'.1 hq' p'.2 ha' (fun h => hne
      (Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))))

end LeanLab.Halupczok2012.Decomp598Theorem6LeavesKawadaS136Major
