/-
AI-written Lean code for the OMOS split of prime_reciprocal_eq7.
The interval estimate for the reciprocal prime sum is split into the upper and
lower absolute halves of the explicit two-sided estimate, and assembled here.
The shared primesIco definition keeps its statement and body.
-/
import Mathlib
import LeanLab.LiuWang2002.RSMertens1122
import LeanLab.BS2022GRH.PortedMertens

open Finset Real MeasureTheory Filter Topology
open scoped Classical

noncomputable section
namespace LeanLab.ChenExplicit.D1552

/-- Primes `p` with `a ≤ p < b`. -/
def primesIco (a b : ℝ) : Finset ℕ := (range ⌈b⌉₊).filter fun p => p.Prime ∧ a ≤ (p : ℝ)

/-- The limit form of the Meissel-Mertens constant equals Dusart's
constant in arXiv 1002.0442 page 10 Theorem 6.10. -/
theorem dusart_mertens_constant_eq :
    LeanLab.AlmostPrimes.MertensRS320.B =
      eulerMascheroniConstant + ∑' p : ℕ, if p.Prime then log (1-1/(p : ℝ))+1/(p : ℝ) else 0 := by
  let F := LeanLab.AlmostPrimes.MertensRS320.F
  have hf (n : ℕ) : (range (n+1)).filter Nat.Prime = Nat.primesLE n := by
    rw [Nat.primesLE_eq_filter_Icc_one]
    ext p
    simp only [mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨h, hp⟩
      exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩
    · rintro ⟨⟨_, h⟩, hp⟩
      exact ⟨by omega, hp⟩
  have ht : Tendsto F atTop
      (𝓝 (eulerMascheroniConstant + ∑' p : Nat.Primes, (log (1-1/(p : ℝ))+1/(p : ℝ)))) := by
    convert LeanLab.BS2022GRH.PortedMertens.solution using 1
    funext x
    unfold F LeanLab.AlmostPrimes.MertensRS320.F LeanLab.AlmostPrimes.MertensRS320.S
    rw [hf]
  rw [LeanLab.AlmostPrimes.MertensRS320.B, ht.limUnder_eq]
  congr 1
  exact LeanLab.BS2022GRH.PortedMertens.Mertens.tsum_primes_eq_tsum_ite
    (fun n : ℕ => log (1-1/(n : ℝ))+1/(n : ℝ))

private theorem prime_reciprocal_halfopen_subset {x y : ℝ} (hyx : y < x) :
    (range (⌊y⌋₊+1)).filter Nat.Prime ⊆ primesIco 2 x := by
  intro p hp
  obtain ⟨hn, hprime⟩ := mem_filter.mp hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
  have hy : (0 : ℝ) ≤ y := by
    by_contra! h
    have hp1 : p < 1 := by simpa only [Nat.floor_of_nonpos h.le, zero_add] using mem_range.mp hn
    exact (Nat.not_lt_of_ge hprime.two_le) (hp1.trans (by decide : 1 < 2))
  have hpY : (p : ℝ) ≤ y := (by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hn)) :
    (p : ℝ) ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le hy)
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (hpY.trans_lt hyx)), hprime, hp2⟩

/-- The half-open form of Dusart 2010 page 10 Theorem 6.10 above 10^10.
CONDITIONAL on Dusart Theorem 5.2 with k equal to two. -/
theorem prime_reciprocal_abs_large_of_dusart
    (hD : LeanLab.Common.ThetaWindow.DusartThm52k2) {x : ℝ} (hx : 10^10 < x) :
    |(∑ p ∈ primesIco 2 x, (1 : ℝ)/p) - log (log x) -
      (eulerMascheroniConstant + ∑' p : ℕ, if p.Prime then log (1-1/(p : ℝ))+1/(p : ℝ) else 0)| ≤
      0.01/log x^2 := by
  let S := LeanLab.AlmostPrimes.MertensRS320.S
  let B := LeanLab.AlmostPrimes.MertensRS320.B
  let P := ∑ p ∈ primesIco 2 x, (1 : ℝ)/p
  change |P - log (log x) - _| ≤ _
  rw [← dusart_mertens_constant_eq, abs_le]
  have hcount (y : ℝ) (hy : 10^10 ≤ y) :
      |S y - log (log y) - B| ≤ 0.01/log y^2 :=
    LeanLab.AlmostPrimes.MertensRS320.mertens_explicit hD hy
  have hx0 : 0 < x := by linarith
  have hlog : 0 < log x := log_pos (by linarith)
  have hsup : P ≤ S x := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      have hpX : (p : ℝ) < x := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hp).1)
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hpX.le)), (mem_filter.mp hp).2.1⟩
    · intro p _ _
      positivity
  refine ⟨?_, by linarith [(abs_le.mp (hcount x hx.le)).2]⟩
  let f := fun y : ℝ => log (log y) + B - 0.01/log y^2
  have hContinuous : ContinuousAt f x := by
    have hxne := hx0.ne'
    have hlne := hlog.ne'
    have hs : log x^2 ≠ 0 := pow_ne_zero 2 hlne
    dsimp [f]
    fun_prop
  have hfinal : f x ≤ P := by
    have ht : Tendsto f (𝓝[Set.Iio x] x) (𝓝 (f x)) := hContinuous.continuousWithinAt
    refine le_of_tendsto ht ?_
    have he : ∀ᶠ y in 𝓝[Set.Iio x] x, (10^10 : ℝ) < y :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hx)
    filter_upwards [self_mem_nhdsWithin, he] with y hy hy10
    have hP' : S y ≤ P := by
      apply sum_le_sum_of_subset_of_nonneg (prime_reciprocal_halfopen_subset hy)
      intro p _ _
      positivity
    have h := (abs_le.mp (hcount y hy10.le)).1
    change log (log y)+B-0.01/log y^2 ≤ P
    linarith
  change log (log x)+B-0.01/log x^2 ≤ P at hfinal
  linarith

private theorem reciprocal_allowance_ge {x : ℝ} (hx : 1 < x) :
    0.01/log x^2 ≤ 1/(10*log x^2) + 4/(15*log x^3) := by
  have hlog := log_pos hx
  have h := div_le_div_of_nonneg_right (show (0.01 : ℝ) ≤ 1/10 by norm_num) (sq_nonneg (log x))
  have he : (1 / 10 : ℝ) / log x^2 = 1/(10*log x^2) := by ring
  rw [he] at h
  exact h.trans (le_add_of_nonneg_right (by positivity))

/-- LEAF: the upper absolute half of the explicit two-sided reciprocal prime
estimate, at large arguments. For every real `x` at least `10372`, the sum of
`1/p` over primes `p < x` is at most `log log x` plus the Mertens constant
`Real.eulerMascheroniConstant + ∑' n, if n.Prime then ...` plus the two explicit
error terms `1/(10 log² x)` and `4/(15 log³ x)`. This bounds a cumulative sum
from above, not an interval difference. -/
theorem prime_reciprocal_abs_upper (x : ℝ) (hx : 10372 ≤ x) :
    ∑ p ∈ primesIco 2 x, (1 : ℝ) / p ≤
      log (log x) +
        (Real.eulerMascheroniConstant +
          ∑' n : ℕ, (if n.Prime then Real.log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0)) +
        1 / (10 * log x ^ 2) + 4 / (15 * log x ^ 3) := by
  by_cases hLarge : (10 : ℝ)^10 < x
  · have h := prime_reciprocal_abs_large_of_dusart LeanLab.LiuWang2002.RSMertens1122.dusart_thm52_k2 hLarge
    linarith [(abs_le.mp h).2, reciprocal_allowance_ge (by linarith : 1 < x)]
  · sorry

/-- LEAF: the lower absolute half of the explicit two-sided reciprocal prime
estimate. For every real `x` above `1`, the sum of `1/p` over primes `p < x`
is at least `log log x` plus the same Mertens constant minus the two explicit
error terms `1/(10 log² x)` and `4/(15 log³ x)`. This bounds a cumulative sum
from below and needs no lower cutoff on `x`. -/
theorem prime_reciprocal_abs_lower (x : ℝ) (hx : 1 < x) :
    log (log x) +
        (Real.eulerMascheroniConstant +
          ∑' n : ℕ, (if n.Prime then Real.log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0)) -
      1 / (10 * log x ^ 2) - 4 / (15 * log x ^ 3) ≤
    ∑ p ∈ primesIco 2 x, (1 : ℝ) / p := by
  by_cases hLarge : (10 : ℝ)^10 < x
  · have h := prime_reciprocal_abs_large_of_dusart LeanLab.LiuWang2002.RSMertens1122.dusart_thm52_k2 hLarge
    linarith [(abs_le.mp h).1, reciprocal_allowance_ge hx]
  · sorry

/-- Membership in `primesIco a b`: primes `p` with `a ≤ p < b`. -/
private lemma mem_primesIco {a b : ℝ} {p : ℕ} :
    p ∈ primesIco a b ↔ p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b := by
  unfold primesIco
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hp, hprime, ha⟩
    exact ⟨hprime, ha, Nat.lt_ceil.mp hp⟩
  · rintro ⟨hprime, ha, hb⟩
    exact ⟨Nat.lt_ceil.mpr hb, hprime, ha⟩

/-- `primesIco a b` is the part of the cumulative prime set below `b` above `a`. -/
private lemma primesIco_eq_filter (a b : ℝ) :
    primesIco a b = (primesIco 2 b).filter (fun p : ℕ => a ≤ (p : ℝ)) := by
  ext p
  simp only [mem_primesIco, mem_filter]
  constructor
  · rintro ⟨hp, ha, hb⟩
    refine ⟨⟨hp, ?_, hb⟩, ha⟩
    exact_mod_cast hp.two_le
  · rintro ⟨⟨hp, _, hb⟩, ha⟩
    exact ⟨hp, ha, hb⟩

/-- The cumulative prime set below `a` is the part of the one below `b` with `p < a`. -/
private lemma primesIco_two_eq_filter (a b : ℝ) (hab : a ≤ b) :
    primesIco 2 a = (primesIco 2 b).filter (fun p : ℕ => ¬ (a ≤ (p : ℝ))) := by
  ext p
  simp only [mem_primesIco, mem_filter]
  constructor
  · rintro ⟨hp, h2, hlt⟩
    exact ⟨⟨hp, h2, lt_of_lt_of_le hlt hab⟩, not_le.mpr hlt⟩
  · rintro ⟨⟨hp, h2, _⟩, hnot⟩
    exact ⟨hp, h2, not_le.mp hnot⟩

/-- The interval prime sum is the difference of the two cumulative sums. -/
private lemma sum_primesIco_eq_sub (a b : ℝ) (hab : a ≤ b) :
    ∑ p ∈ primesIco a b, (1 : ℝ) / p =
      (∑ p ∈ primesIco 2 b, (1 : ℝ) / p) - ∑ p ∈ primesIco 2 a, (1 : ℝ) / p := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := primesIco 2 b)
    (p := fun p : ℕ => a ≤ (p : ℝ)) (f := fun p : ℕ => (1 : ℝ) / p)
  rw [← primesIco_eq_filter a b, ← primesIco_two_eq_filter a b hab] at hsplit
  linarith

/-- The explicit error `1/(10 t²) + 4/(15 t³)` is strictly decreasing in `t > 0`. -/
private lemma eps_lt {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    1 / (10 * v ^ 2) + 4 / (15 * v ^ 3) <
      1 / (10 * u ^ 2) + 4 / (15 * u ^ 3) := by
  have h2 : u ^ 2 < v ^ 2 := pow_lt_pow_left₀ huv hu.le (by norm_num)
  have h3 : u ^ 3 < v ^ 3 := pow_lt_pow_left₀ huv hu.le (by norm_num)
  have h1 : 1 / (10 * v ^ 2) < 1 / (10 * u ^ 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have h1' : 1 / (15 * v ^ 3) < 1 / (15 * u ^ 3) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have h2' : 4 / (15 * v ^ 3) < 4 / (15 * u ^ 3) := by
    have h := mul_lt_mul_of_pos_left h1' (by norm_num : (0 : ℝ) < 4)
    calc 4 / (15 * v ^ 3) = 4 * (1 / (15 * v ^ 3)) := by ring
      _ < 4 * (1 / (15 * u ^ 3)) := h
      _ = 4 / (15 * u ^ 3) := by ring
  linarith

/-- The split assembly: subtract the lower cumulative bound at `a` from the
upper cumulative bound at `b`, then use strict decrease of the explicit error
when `a < b`, and the empty interval when `a = b`. -/
theorem prime_reciprocal_eq7_split (a b : ℝ) (ha : 1 < a) (hb : 10372 < b) (hab : a ≤ b) :
    ∑ p ∈ primesIco a b, (1 : ℝ) / p <
      log (log b) - log (log a) + 1 / (5 * log a ^ 2) + 8 / (15 * log a ^ 3) := by
  set C : ℝ := Real.eulerMascheroniConstant +
    ∑' n : ℕ, (if n.Prime then Real.log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0) with hC
  have hup := prime_reciprocal_abs_upper b (le_of_lt hb)
  have hlow := prime_reciprocal_abs_lower a ha
  rw [← hC] at hup hlow
  have hdiff := sum_primesIco_eq_sub a b hab
  have hloga : 0 < log a := log_pos ha
  have hmain : ∑ p ∈ primesIco a b, (1 : ℝ) / p ≤
      log (log b) - log (log a) +
        (1 / (10 * log a ^ 2) + 4 / (15 * log a ^ 3)) +
        (1 / (10 * log b ^ 2) + 4 / (15 * log b ^ 3)) := by
    linarith
  rcases lt_or_eq_of_le hab with hlt | heq
  · have hlb : log a < log b := log_lt_log (by linarith) hlt
    have hmono := eps_lt hloga hlb
    have hE : 1 / (5 * log a ^ 2) + 8 / (15 * log a ^ 3) =
        2 * (1 / (10 * log a ^ 2) + 4 / (15 * log a ^ 3)) := by
      field_simp [hloga.ne']
      ring
    linarith
  · subst heq
    have hempty : primesIco a a = ∅ := by
      ext p
      simp only [mem_primesIco, Finset.notMem_empty]
      constructor
      · rintro ⟨_, hle, hlt⟩
        exact absurd hle (not_le.mpr hlt)
      · intro h
        exact h.elim
    rw [hempty]
    simp only [sum_empty]
    have hpos : 0 < 1 / (5 * log a ^ 2) + 8 / (15 * log a ^ 3) := by positivity
    have hcancel : log (log a) - log (log a) = 0 := sub_self _
    rw [hcancel, zero_add]
    exact hpos

end LeanLab.ChenExplicit.D1552
