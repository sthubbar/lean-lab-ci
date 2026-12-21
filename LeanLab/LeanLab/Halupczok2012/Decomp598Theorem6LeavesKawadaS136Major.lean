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
          K * Y ^ 2 * Real.log Y ^ (-A) := by
  intro A ε hA hε
  obtain ⟨C0', h0⟩ := leaf_major_truncated A ε hA hε
  obtain ⟨Cm, hm⟩ := leaf_major_arcs A ε hA hε
  refine ⟨max C0' Cm, fun C hC => ?_⟩
  obtain ⟨B1, hB1, h1⟩ := h0 C (le_trans (le_max_left _ _) hC)
  obtain ⟨B2, hB2, h2⟩ := hm C (le_trans (le_max_right _ _) hC)
  refine ⟨max B1 B2, lt_max_of_lt_left hB1, fun c1 c3 hc1 hc3 a2 => ?_⟩
  obtain ⟨K1, Y1, h1⟩ := h1 c1 c3 hc1 hc3 a2
  obtain ⟨K2, Y2, h2⟩ := h2 c1 c3 hc1 hc3 a2
  refine ⟨K1 + K2, max (max Y1 Y2) (Real.exp 1), ?_⟩
  intro X1 X2 Y Q2 hY0 e1 e2 e3 e4 hQ1 hQ2
  have hYmax : max Y1 Y2 ≤ Y := le_trans (le_max_left _ _) hY0
  have hYe : Real.exp 1 ≤ Y := le_trans (le_max_right _ _) hY0
  have hYpos : 0 < Y := lt_of_lt_of_le (Real.exp_pos 1) hYe
  have hL : 1 ≤ Real.log Y := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hYe
  have hX2pos : 0 < X2 := lt_of_lt_of_le hYpos e3
  have hbase : 0 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) := by
    have := Real.rpow_pos_of_pos hX2pos (-(1 / 2) : ℝ)
    positivity
  have hQ : ∀ Bi, Bi ≤ max B1 B2 →
      Q2 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-Bi) := fun Bi hBi =>
    hQ2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg hBi)) hbase)
  have btr := h1 X1 X2 Y Q2 (le_trans (le_max_left _ _) hYmax) e1 e2 e3 e4 hQ1
    (hQ B1 (le_max_left _ _))
  have bma := h2 X1 X2 Y Q2 (le_trans (le_max_right _ _) hYmax) e1 e2 e3 e4 hQ1
    (hQ B2 (le_max_right _ _))
  set I : ℕ → ℕ → ℂ := fun q2 k => ∫ α in unitDom X1 ∩ kMajor A C Y,
    circF X1 X2 Y q2 a2 (2 * k) α with hI
  have hpt : ∀ q2 ∈ Icc 1 ⌊Q2⌋₊,
      ∀ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 ≠ 0),
      ‖kTruncS C Y (2 * k) q2 a2 - (Sqa (2 * k) q2 a2 : ℂ)‖ * Y ≤
        ‖I q2 k - kTruncS C Y (2 * k) q2 a2 * (Y : ℂ)‖ +
        ‖I q2 k - ((Sqa (2 * k) q2 a2 * Y : ℝ) : ℂ)‖ := by
    intro q2 _ k _
    calc
      ‖kTruncS C Y (2 * k) q2 a2 - (Sqa (2 * k) q2 a2 : ℂ)‖ * Y
          = ‖(kTruncS C Y (2 * k) q2 a2 - (Sqa (2 * k) q2 a2 : ℂ)) *
              (Y : ℂ)‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hYpos.le]
      _ = ‖(kTruncS C Y (2 * k) q2 a2 * (Y : ℂ) - I q2 k) +
            (I q2 k - ((Sqa (2 * k) q2 a2 * Y : ℝ) : ℂ))‖ := by
              congr 1
              push_cast
              ring
      _ ≤ ‖kTruncS C Y (2 * k) q2 a2 * (Y : ℂ) - I q2 k‖ +
            ‖I q2 k - ((Sqa (2 * k) q2 a2 * Y : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = ‖I q2 k - kTruncS C Y (2 * k) q2 a2 * (Y : ℂ)‖ +
            ‖I q2 k - ((Sqa (2 * k) q2 a2 * Y : ℝ) : ℂ)‖ := by
              rw [norm_sub_rev (kTruncS C Y (2 * k) q2 a2 * (Y : ℂ)) (I q2 k)]
  have btr' : ∑ q2 ∈ Icc 1 ⌊Q2⌋₊,
      ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 ≠ 0),
        ‖I q2 k - kTruncS C Y (2 * k) q2 a2 * (Y : ℂ)‖ ≤
      K1 * Y ^ 2 * Real.log Y ^ (-A) := by
    simpa only [I] using btr
  have bma' : ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, ∑ k ∈ kRange X1 Y,
        ‖I q2 k - ((Sqa (2 * k) q2 a2 * Y : ℝ) : ℂ)‖ ≤
      K2 * Y ^ 2 * Real.log Y ^ (-A) := by
    simpa only [I] using bma
  calc
    ∑ q2 ∈ Icc 1 ⌊Q2⌋₊,
        ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 ≠ 0),
          ‖kTruncS C Y (2 * k) q2 a2 - (Sqa (2 * k) q2 a2 : ℂ)‖ * Y
        ≤ ∑ q2 ∈ Icc 1 ⌊Q2⌋₊,
          ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 ≠ 0),
            (‖I q2 k - kTruncS C Y (2 * k) q2 a2 * (Y : ℂ)‖ +
             ‖I q2 k - ((Sqa (2 * k) q2 a2 * Y : ℝ) : ℂ)‖) :=
          sum_le_sum fun q2 hq => sum_le_sum fun k hk => hpt q2 hq k hk
    _ = (∑ q2 ∈ Icc 1 ⌊Q2⌋₊,
          ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 ≠ 0),
            ‖I q2 k - kTruncS C Y (2 * k) q2 a2 * (Y : ℂ)‖) +
        (∑ q2 ∈ Icc 1 ⌊Q2⌋₊,
          ∑ k ∈ (kRange X1 Y).filter (fun k => Sqa (2 * k) q2 a2 ≠ 0),
            ‖I q2 k - ((Sqa (2 * k) q2 a2 * Y : ℝ) : ℂ)‖) := by
          simp_rw [sum_add_distrib]
    _ ≤ K1 * Y ^ 2 * Real.log Y ^ (-A) +
          K2 * Y ^ 2 * Real.log Y ^ (-A) := by
          refine add_le_add btr' ?_
          exact (sum_le_sum fun q2 _ =>
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun _ _ _ => norm_nonneg _)).trans bma'
    _ = (K1 + K2) * Y ^ 2 * Real.log Y ^ (-A) := by ring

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

end LeanLab.Halupczok2012.Decomp598Theorem6LeavesKawadaS136Major
