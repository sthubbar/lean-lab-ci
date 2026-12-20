import LeanLab.Halupczok2012.Decomp598Theorem6LeavesKawada
import LeanLab.Halupczok2012.U1462Pointwise
import LeanLab.Halupczok2012.U1460Reduction
import LeanLab.Halupczok2012.Split398aMajor
import LeanLab.Halupczok2012.Decomp398a
import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_elaz_sing_series1129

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


/-- LEAF. Kawada page 56 display 6.5. Class EASY.
The nonnegative product used to dominate the singular series tail is submultiplicative. -/
theorem leaf_rankin_weight_mul (σ : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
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
theorem leaf_rankin_even_window (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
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
      refine (leaf_rankin_weight_mul (1 / 4) (m := 2) (by decide) (Nat.ne_of_gt (hK k hk).1)).trans ?_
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
theorem leaf_major_tail_sum_of_rankin (X Y z : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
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
    exact leaf_rankin_weight_mul _ (by omega) (by omega)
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
      have hk := leaf_rankin_even_window X Y hX hY
      have h1 : 0 ≤ C * (Kc (1 / 4) * (1 + Real.log Q)) :=
        mul_nonneg hC (mul_nonneg (Kc_pos _).le (by linarith [Real.log_natCast_nonneg Q]))
      apply mul_le_mul (mul_le_mul_of_nonneg_left hq hC) hk
      · exact sum_nonneg fun _ _ => Hs_nonneg _ _
      · exact h1
    _ = _ := by dsimp [C]; ring

/-- LEAF. Kawada pages 49 and 56 displays 3.12, 3.13 and 6.5. Class MEDIUM.
The Rankin bound for each progression dependent coefficient gives the singular series
truncation estimate on the adapted argument window. -/
theorem leaf_singular_truncation_of_rankin
    (hpoint : ∀ C Y : ℝ, 0 < Y → 1 ≤ Real.log Y → ∀ r q : ℕ, 0 < r → 0 < q →
      ∀ a : ℤ, Sqa r q a ≠ 0 →
      ‖kTruncS C Y r q a - (Sqa r q a : ℂ)‖ ≤
        (Real.log Y ^ C) ^ (-(1 / 4 : ℝ)) * Kc (1 / 4) * (Hs (1 / 4) (r * q) / q.totient)) :
    type_of% @Decomp598Theorem6LeavesKawadaS136Major.leaf_singular_truncation := by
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
  have hs := leaf_major_tail_sum_of_rankin X1 Y (L ^ C) (by linarith) hYp.le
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

open Finset Split398aMajor Decomp398a
open scoped Classical ArithmeticFunction.Moebius

private theorem kawada_pp_phase (x : ℝ) : Decomp398a.phase x = LeanLab.LPZ2007.phase131 x := by
  unfold Decomp398a.phase LeanLab.PNTPort.LargeSieve.e LeanLab.LPZ2007.phase131
  push_cast
  ring_nf

/-- LEAF. Kawada page 55 display 6.2 for the binary Ramanujan coefficient. Class MEDIUM.
The coefficient of the binary series equals the product of its prime coefficients on
squarefree moduli and vanishes on the other moduli. -/
theorem leaf_ramanujan_squarefree_product (r q : ℕ) :
    ((μ q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) * ramanujanSum q (-(r : ℤ)) =
      if Squarefree q then (gS r q 0 : ℂ) else 0 := by
  by_cases hq : Squarefree q
  · rw [ite_eq_left hq]
    let f : ℕ → ℂ := fun n => (μ n : ℂ) ^ 2 * ((n.totient : ℂ) ^ 2)⁻¹ *
      ∑ d ∈ (n.gcd r).divisors, (d : ℂ) * (μ (n / d) : ℂ)
    have hf (n : ℕ) (hn : 0 < n) : ((μ n : ℂ) ^ 2 / (n.totient : ℂ) ^ 2) * ramanujanSum n (-(r : ℤ)) = f n := by
      simp only [Split398aMajor.ramanujanSum, Split398aMajor.redRes, kawada_pp_phase]
      rw [LeanLab.LPZ2007.ramanujan_kluyver1129 hn, Int.natAbs_neg, Int.natAbs_natCast, div_eq_mul_inv]
    rw [hf q (Nat.pos_of_ne_zero hq.ne_zero)]
    rw [Nat.multiplicative_factorization f (fun _ _ hc => LeanLab.LPZ2007.pintz_pole_term_mul1129 hc r)
      (LeanLab.LPZ2007.pintz_pole_term_one1129 r) hq.ne_zero]
    unfold Finsupp.prod gS gW
    rw [Complex.ofReal_prod]
    apply prod_congr rfl
    intro p hp
    change p ∈ q.primeFactors at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    simp only [Nat.factorization_eq_one_of_squarefree hq hpp (Nat.dvd_of_mem_primeFactors hp), pow_one]
    have hv := LeanLab.LPZ2007.kluyver_prime_val1129 hpp r
    have hne : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr hpp.ne_one)
    dsimp [f]
    rw [hv, ArithmeticFunction.moebius_apply_prime hpp, Nat.totient_prime hpp, Nat.cast_pred hpp.pos]
    simp only [sub_zero, cPZ, Int.natCast_dvd_natCast]
    split_ifs <;> push_cast <;> field_simp
  · simp [hq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]

/-- LEAF. Kawada page 56 display 6.5 in the unprogressed binary case. Class EASY.
The usual positive-argument Ramanujan series truncated by the modulus has a Rankin tail
bounded by a negative power of the cutoff times the Rankin weight of the argument. -/
theorem leaf_ramanujan_rankin_tail {σ z : ℝ} (hσ : 0 < σ) (hσ2 : σ ≤ 1 / 2) (hz : 0 < z)
    {r : ℕ} (hr : 0 < r) :
    ‖(∑ q ∈ Icc 1 ⌊z⌋₊, ((μ q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) * ramanujanSum q (-(r : ℤ))) - (S r : ℂ)‖ ≤
      z ^ (-σ) * (Kc σ * Hs σ r) := by
  have hZ : Zsq z z = (Icc 1 ⌊z⌋₊).filter Squarefree := by
    ext q
    simp only [Zsq, mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2,
      (Nat.le_floor_iff hz.le).mp (mem_Icc.mp h.1).2⟩⟩
  simp_rw [leaf_ramanujan_squarefree_product]
  rw [← sum_filter, ← hZ, ← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  simpa using tail_pointwise (σ := σ) hσ hσ2 (m := 0) (n := r) hr hz le_rfl

open Finset Decomp598Theorem6LeavesKawada Decomp598Theorem6LeavesKawadaS136Major Split398aMajor
open scoped Classical ArithmeticFunction.Moebius

private theorem kawada_phase_lp (x : ℝ) : eA x = LeanLab.LPZ2007.phase131 x := by
  unfold eA LeanLab.LPZ2007.phase131
  ring_nf

/-- LEAF. Kawada page 49 and page 55 display 6.2. Class EASY.
The integer Ramanujan sum of Kawada equals the Kluyver divisor sum. -/
theorem leaf_kawada_ramanujan_divisor {q : ℕ} (hq : 0 < q) (m : ℤ) :
    ramC q m = ∑ d ∈ (q.gcd m.natAbs).divisors, (d : ℂ) * (μ (q / d) : ℂ) := by
  unfold ramC
  have he (b : ℕ) : eA ((b : ℝ) / q * m) = LeanLab.LPZ2007.phase131 ((b : ℝ) * (m : ℝ) / q) := by
    rw [kawada_phase_lp]
    congr 1
    ring
  simp_rw [he]
  exact LeanLab.LPZ2007.ramanujan_kluyver1129 hq m

/-- LEAF. Kawada page 54, the multiplicativity before display 6.2. Class EASY.
For coprime positive moduli the integer Ramanujan sums multiply. -/
theorem leaf_kawada_ramanujan_mul {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hcop : q.Coprime r) (m : ℤ) : ramC (q * r) m = ramC q m * ramC r m := by
  rw [leaf_kawada_ramanujan_divisor (Nat.mul_pos hq hr), leaf_kawada_ramanujan_divisor hq,
    leaf_kawada_ramanujan_divisor hr]
  exact LeanLab.LPZ2007.kluyver_mul1129 hq hr hcop _

/-- LEAF. Kawada page 54, the residue class change before display 6.2. Class EASY.
The integer Ramanujan sum depends only on the argument modulo its modulus. -/
theorem leaf_kawada_ramanujan_congr {q : ℕ} (hq : 0 < q) {a b : ℤ}
    (h : a ≡ b [ZMOD q]) : ramC q a = ramC q b := by
  rw [leaf_kawada_ramanujan_divisor hq, leaf_kawada_ramanujan_divisor hq]
  have hg {d : ℕ} (hd : d ∣ q) : d ∣ a.natAbs ↔ d ∣ b.natAbs := by
    rw [← Int.natCast_dvd, ← Int.natCast_dvd]
    exact (h.of_dvd (by exact_mod_cast hd)).dvd_iff
  have hi : q.gcd a.natAbs = q.gcd b.natAbs := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((hg (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((hg (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _))
  rw [hi]

/-- LEAF. Kawada page 55, display 6.2 in the binary case. Class MEDIUM.
Summing the shifted Ramanujan sums over all reduced residues multiplies the unshifted
Ramanujan sum by the Möbius value. -/
theorem leaf_kawada_unrestricted_residues {q : ℕ} (hq : 0 < q) (m : ℤ) :
    (∑ d ∈ (Icc 1 q).filter (fun d : ℕ => d.Coprime q), ramC q (m - d)) =
      (μ q : ℂ) * ramC q m := by
  let W := (Icc 1 q).filter (fun d : ℕ => d.Coprime q)
  have hp (b : ℕ) (hb : b ∈ W) : ramC q (-(b : ℤ)) = (μ q : ℂ) := by
    have hc : q.gcd b = 1 := ((mem_filter.mp hb).2.symm).gcd_eq_one
    rw [leaf_kawada_ramanujan_divisor hq, Int.natAbs_neg, Int.natAbs_natCast, hc, Nat.divisors_one, sum_singleton, Nat.div_one]
    norm_num
  have he (u v : ℝ) : eA (u + v) = eA u * eA v := by
    unfold eA
    push_cast
    rw [mul_add, Complex.exp_add]
  change ∑ d ∈ W, ramC q (m - (d : ℤ)) = (μ q : ℂ) * ramC q m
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

private theorem kawada_residue_sum_swap {M : Type*} [AddCommMonoid M] {q : ℕ}
    (hq : 0 < q) (f : ℕ → M) (h : f q = f 0) :
    (∑ n ∈ Icc 1 q, f n) = ∑ n ∈ range q, f n := by
  have e : Icc 1 q = Ico 1 (q + 1) := by
    ext n
    simp only [mem_Icc, mem_Ico]
    omega
  rw [e, sum_Ico_succ_top (by omega), range_eq_Ico, sum_eq_sum_Ico_succ_bot hq, h, add_comm]

private theorem kawada_gcd_modEq {q : ℕ} {a b : ℤ}
    (h : a ≡ b [ZMOD q]) : Int.gcd a q = Int.gcd b q := by
  have hg {d : ℕ} (hd : d ∣ q) : d ∣ a.natAbs ↔ d ∣ b.natAbs := by
    rw [← Int.natCast_dvd, ← Int.natCast_dvd]
    exact (h.of_dvd (by exact_mod_cast hd)).dvd_iff
  change a.natAbs.gcd q = b.natAbs.gcd q
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd ((hg (Nat.gcd_dvd_right _ _)).mp (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
  · exact Nat.dvd_gcd ((hg (Nat.gcd_dvd_right _ _)).mpr (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)

/-- LEAF. Kawada page 54 before display 6.2. Class MEDIUM.
A reduced residue sum with one prescribed congruence splits into the fixed local value
and the unrestricted reduced residue sum over the coprime complement. -/
theorem leaf_kawada_residue_split {g d : ℕ} (hg : 0 < g) (hd : 0 < d) (hgd : g.Coprime d)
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
    rw [kawada_gcd_modEq hn0]
  have hleft (b : ℕ) : b.Coprime n ↔ b.Coprime g ∧ b.Coprime d := Nat.coprime_mul_iff_right
  let f : ℕ → ℂ := fun b => if (b : ℤ) ≡ a [ZMOD g] ∧ b.Coprime n then ramC n (m - b) else 0
  let j : ℕ → ℂ := fun b => if b.Coprime d then ramC d (m - b) else 0
  have hf0 : f n = f 0 := by
    dsimp [f]
    simp only [ha0, hc0, leaf_kawada_ramanujan_congr hn ((Int.ModEq.refl m).sub hn0)]
  have hj0 : j d = j 0 := by
    have hcc : d.Coprime d ↔ (0 : ℕ).Coprime d := by
      change Int.gcd (d : ℤ) d = 1 ↔ Int.gcd (0 : ℤ) d = 1
      have hdd' : (d : ℤ) ≡ 0 [ZMOD d] := by simpa only [Nat.cast_zero] using Int.natCast_modEq_iff.mpr hdd
      rw [kawada_gcd_modEq hdd']
    dsimp [j]
    simp only [hcc, leaf_kawada_ramanujan_congr hd (hm hdd), Nat.cast_zero]
  change (∑ b ∈ (Icc 1 n).filter (fun b : ℕ => (b : ℤ) ≡ a [ZMOD g] ∧ b.Coprime n), ramC n (m - b)) = _
  rw [sum_filter, kawada_residue_sum_swap hn f hf0, sum_filter, kawada_residue_sum_swap hd j hj0]
  dsimp [f, j]
  rw [← sum_filter, ← sum_filter, mul_sum]
  let R := (range n).filter (fun b : ℕ => (b : ℤ) ≡ a [ZMOD g] ∧ b.Coprime n)
  let T := (range d).filter (fun b : ℕ => b.Coprime d)
  change ∑ b ∈ R, ramC n (m - b) = ∑ b ∈ T, ramC g (m - a) * ramC d (m - b)
  have hmod {b : ℕ} : b % d ≡ b [MOD d] := Nat.mod_modEq _ _
  have hcd {b t : ℕ} (hbt : b ≡ t [MOD d]) : b.Coprime d ↔ t.Coprime d := by
    change Int.gcd (b : ℤ) d = 1 ↔ Int.gcd (t : ℤ) d = 1
    rw [kawada_gcd_modEq (Int.natCast_modEq_iff.mpr hbt)]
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
      rw [kawada_gcd_modEq hmodg, ha]
    refine ⟨b, mem_filter.mpr ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul hgd b0 t hg.ne' hd.ne'), hmodg,
      (hleft b).mpr ⟨hcopg, (hcd hmodd).mpr (mem_filter.mp ht).2⟩⟩, ?_⟩
    exact (show b % d = t % d from hmodd).trans (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ht).1))
  · intro b hb
    rw [leaf_kawada_ramanujan_mul hg hd hgd]
    congr 1
    · exact leaf_kawada_ramanujan_congr hg ((Int.ModEq.refl m).sub (mem_filter.mp hb).2.1)
    · exact leaf_kawada_ramanujan_congr hd (hm hmod.symm)

/-- LEAF. Kawada page 55 display 6.2 for two primes. Class MEDIUM.
On the admissible residue classes, each term of the progression dependent truncation
is the ordinary binary Ramanujan term at r times q divided by the totient of q. -/
theorem leaf_kawada_progression_coefficient {r q n : ℕ} (hq : 0 < q) (hn : 0 < n) (a : ℤ)
    (ha : Int.gcd a q = 1) (har : Int.gcd ((r : ℤ) - a) q = 1) :
    (((μ n : ℝ) / ((Nat.totient (Nat.lcm q n) : ℝ) * (n.totient : ℝ)) : ℝ) : ℂ) *
      (∑ b ∈ (Icc 1 n).filter (fun b : ℕ => (b : ℤ) ≡ a [ZMOD (Nat.gcd q n : ℤ)] ∧ b.Coprime n),
        ramC n ((r : ℤ) - b)) =
    ((μ n : ℂ) ^ 2 / (n.totient : ℂ) ^ 2) * ramC n ((r * q : ℕ) : ℤ) / (q.totient : ℂ) := by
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
    have h1 : ramC g ((r : ℤ) - a) = (μ g : ℂ) := by
      rw [leaf_kawada_ramanujan_divisor hg, hgr, Nat.divisors_one, sum_singleton, Nat.div_one]
      norm_num
    have hdg : d.gcd (r * q) = d.gcd r := by
      apply Nat.dvd_antisymm
      · have hv := Nat.gcd_dvd_left d (r * q)
        exact Nat.dvd_gcd hv ((hdq.of_dvd_left hv).dvd_mul_right.mp (Nat.gcd_dvd_right _ _))
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _))
    have h2 : ramC d ((r * q : ℕ) : ℤ) = ramC d (r : ℤ) := by
      rw [leaf_kawada_ramanujan_divisor hd, leaf_kawada_ramanujan_divisor hd, Int.natAbs_natCast,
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
      rw [← card_redRes (q := g)]
      rfl
    have hsum : (∑ b ∈ (Icc 1 n).filter (fun b : ℕ => (b : ℤ) ≡ a [ZMOD (Nat.gcd q n : ℤ)] ∧ b.Coprime n),
        ramC n ((r : ℤ) - b)) = (μ n : ℂ) * ramC d (r : ℤ) := by
      have hh := leaf_kawada_residue_split hg hd hgd (r : ℤ) a hga
      rw [← Nat.gcd_comm n q, ← show g = n.gcd q by rfl, ← hnd]
      rw [hh, h1, leaf_kawada_unrestricted_residues hd]
      simp only [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hgd, Int.cast_mul, mul_assoc]
    have hL : Nat.lcm q n = q * d := by
      apply Nat.eq_of_mul_eq_mul_left hg
      calc
        g * Nat.lcm q n = n * q := by rw [Nat.lcm_comm]; exact Nat.gcd_mul_lcm _ _
        _ = g * (q * d) := by rw [← hnd]; ring
    have hφn : n.totient = g.totient * d.totient := by rw [← hnd, Nat.totient_mul hgd]
    have hφL : (Nat.lcm q n).totient = q.totient * d.totient := by rw [hL, Nat.totient_mul hdq.symm]
    have hrC : ramC n ((r * q : ℕ) : ℤ) = (g.totient : ℂ) * ramC d (r : ℤ) := by
      rw [← hnd, leaf_kawada_ramanujan_mul hg hd hgd, h2, h3]
    rw [hsum, hrC, hφn, hφL]
    have hgφ : (g.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hg).ne'
    have hdφ : (d.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd).ne'
    have hqφ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
    push_cast
    field_simp
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]

/-- LEAF. Kawada pages 49 and 55, displays 3.12 and 6.2. Class MEDIUM.
The admissible progression dependent truncated series is the ordinary truncated series
for the argument times the progression modulus divided by its totient. -/
theorem leaf_kawada_progression_truncation_eq (C Y : ℝ) (r q : ℕ) (hq : 0 < q)
    (a : ℤ) (h : Sqa r q a ≠ 0) :
    kTruncS C Y r q a =
      (∑ n ∈ Icc 1 ⌊Real.log Y ^ C⌋₊,
        ((μ n : ℂ) ^ 2 / (n.totient : ℂ) ^ 2) * ramanujanSum n (-((r * q : ℕ) : ℤ))) / (q.totient : ℂ) := by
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
  have hcoef := leaf_kawada_progression_coefficient hq hn1 a h0.2.1 h1
  push_cast at hcoef ⊢
  rw [hcoef]
  congr 1
  congr 1
  change ramC n ((r * q : ℕ) : ℤ) = ramanujanSum n (-((r * q : ℕ) : ℤ))
  rw [leaf_kawada_ramanujan_divisor hn1, Int.natAbs_natCast]
  have hc := LeanLab.LPZ2007.ramanujan_kluyver1129 hn1 (-((r * q : ℕ) : ℤ))
  simp only [Int.natAbs_neg, Int.natAbs_natCast] at hc
  rw [← hc]
  apply sum_congr rfl
  intro b _
  unfold Decomp398a.phase LeanLab.PNTPort.LargeSieve.e LeanLab.LPZ2007.phase131
  push_cast
  ring_nf

/-- LEAF. Kawada page 56 display 6.5 for two primes. Class EASY.
The ordinary Rankin tail gives the pointwise progression dependent truncation bound. -/
theorem leaf_kawada_pointwise_tail (C Y : ℝ) (_hY : 0 < Y) (hL : 1 ≤ Real.log Y)
    (r q : ℕ) (hr : 0 < r) (hq : 0 < q) (a : ℤ) (h : Sqa r q a ≠ 0) :
    ‖kTruncS C Y r q a - (Sqa r q a : ℂ)‖ ≤
      (Real.log Y ^ C) ^ (-(1 / 4 : ℝ)) * Kc (1 / 4) * (Hs (1 / 4) (r * q) / q.totient) := by
  have h0 : Even r ∧ Int.gcd a q = 1 ∧ Int.gcd (a - (r : ℤ)) q = 1 := by
    by_contra h0
    simp [Sqa, h0] at h
  rw [leaf_kawada_progression_truncation_eq C Y r q hq a h]
  rw [Sqa, ite_eq_left h0, Complex.ofReal_div, Complex.ofReal_natCast, ← sub_div, norm_div, Complex.norm_natCast]
  have hb := leaf_ramanujan_rankin_tail (σ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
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
  leaf_singular_truncation_of_rankin leaf_kawada_pointwise_tail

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
