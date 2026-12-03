/-
Split of s145r_compositeCofactor_count, MMS arXiv 1610.02017v2 page 11 bottom
display, composite rough cofactors via their least prime factor.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Ternary.Feed1122Decomp581bS145a

namespace LeanLab.Ternary.MMS.Task581.Feed1122
open Finset MeasureTheory

/-- Removing the least prime factor q of m not one: m is rough at y iff y is at most q
and m over q is rough at q. Derived, MMS page 11 bottom display. -/
theorem s145e_rough_leastPrime {m : ℕ} (hm : m ≠ 1) (y : ℝ) :
    Task361.roughIndicator m y =
      if y ≤ (m.minFac : ℝ) then Task361.roughIndicator (m / m.minFac) m.minFac else 0 := by
  classical
  have hq : m.minFac.Prime := Nat.minFac_prime hm
  by_cases hy : y ≤ (m.minFac : ℝ)
  · rw [if_pos hy]
    unfold Task361.roughIndicator
    rw [if_pos, if_pos]
    · intro p hp hpq hpd
      have := Nat.minFac_le_of_dvd hp.two_le (hpd.trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd m)))
      have : (m.minFac : ℝ) ≤ p := by exact_mod_cast this
      linarith
    · intro p hp hpy hpd
      have := Nat.minFac_le_of_dvd hp.two_le hpd
      have : (m.minFac : ℝ) ≤ p := by exact_mod_cast this
      linarith
  · rw [if_neg hy]
    unfold Task361.roughIndicator
    rw [if_neg]
    push Not at hy
    intro h
    exact h m.minFac hq hy (Nat.minFac_dvd m)
/-- Exact least prime identity for the composite rough cofactor count. Derived,
MMS page 11 bottom display, first Buchstab step. -/
theorem s145e_composite_leastPrime_eq {x : ℝ} (hx : 1 < x) {p : ℕ × ℕ × ℕ}
    (hp : p ∈ primeTriples x) (a b : ℝ) :
    (∑ n ∈ ints x (x + Task379.referenceLength x),
        if tripleProduct p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b then
          (if (n / tripleProduct p).Prime then 0 else
            Task361.roughIndicator (n / tripleProduct p) p.1) else 0) =
      ∑ n ∈ ints x (x + Task379.referenceLength x),
        if tripleProduct p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b then
          (if (n / tripleProduct p).Prime then 0 else
            if (p.1 : ℝ) ≤ ((n / tripleProduct p).minFac : ℝ) then
              Task361.roughIndicator (n / tripleProduct p / (n / tripleProduct p).minFac)
                (n / tripleProduct p).minFac else 0) else 0 := by
  classical
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Task379.referenceLength x := by
    unfold Task379.referenceLength; positivity
  have hdpos : 0 < tripleProduct p := tripleProduct_pos hp
  have hd : (0:ℝ) < tripleProduct p := by exact_mod_cast hdpos
  have hp1 : (2:ℝ) ≤ p.1 := by exact_mod_cast ((mem_filter.mp hp).2.1.two_le)
  have hdp : (tripleProduct p : ℝ) * p.1 ≤ x := by
    have := (s145r_triple_logs hx hp).2
    exact (Real.log_le_log_iff (by positivity) hx0).mp this
  have hdx : (tripleProduct p : ℝ) < x := by nlinarith
  refine sum_congr rfl fun n hn => ?_
  have hxn : x ≤ n := ((s145r_mem_ints (by positivity) n).mp hn).1
  by_cases hc : tripleProduct p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b
  · rw [if_pos hc, if_pos hc]
    by_cases hpr : (n / tripleProduct p).Prime
    · rw [if_pos hpr, if_pos hpr]
    · rw [if_neg hpr, if_neg hpr]
      have hm1 : n / tripleProduct p ≠ 1 := by
        intro h1
        have : n = tripleProduct p := by
          have := Nat.div_mul_cancel hc.1
          rw [h1, one_mul] at this; exact this.symm
        have : (n : ℝ) = tripleProduct p := by exact_mod_cast this
        linarith
      exact s145e_rough_leastPrime hm1 _
  · rw [if_neg hc, if_neg hc]

/-- The least prime main term: for each prime q with p one at most q and
d q squared at most x, the rough density of m over q at modulus d q,
log x over d q log q times buchstab of log of x over d q over log q. MMS arXiv 1610.02017v2 p. 11 bottom display; new definition, needed to state the least prime recursion. -/
noncomputable def s145e_leastPrimeMain (x : ℝ) (p : ℕ × ℕ × ℕ) : ℝ :=
  ∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter
      (fun q : ℕ => q.Prime ∧ p.1 ≤ q ∧ (tripleProduct p : ℝ) * q * q ≤ x),
    Real.log x / ((tripleProduct p : ℝ) * q * Real.log q) *
      Task571.buchstabModel (Real.log (x / ((tripleProduct p : ℝ) * q)) / Real.log q)

/-! CNTHELP-START ### Exact reduction of the composite rough cofactor count

The weight on the cofactor is the indicator of a composite cofactor whose least
prime factor is at least `p one`, so the counting leaf is a statement about
`p one` rough composites in the window and nothing else. -/

/-- The cofactor weight is the indicator of a composite cofactor with least prime
factor at least `p one`: the cofactor over the least prime factor has all its
prime factors at least the least prime factor, so the rough indicator is one. -/
private theorem s145e_rough_weight {m p1 : ℕ} (hp1 : p1.Prime) :
    (if m.Prime then 0 else
        if (p1 : ℝ) ≤ (m.minFac : ℝ) then
          Task361.roughIndicator (m / m.minFac) (m.minFac : ℝ) else 0) =
      (if (¬ m.Prime ∧ p1 ≤ m.minFac) then 1 else 0) := by
  classical
  by_cases hmp : m.Prime
  · rw [if_pos hmp]
    simp [hmp]
  · rw [if_neg hmp]
    by_cases hle : (p1 : ℝ) ≤ (m.minFac : ℝ)
    · have hle' : p1 ≤ m.minFac := by exact_mod_cast hle
      rw [if_pos hle]
      have hiff : (¬ m.Prime ∧ p1 ≤ m.minFac) := ⟨hmp, hle'⟩
      rw [if_pos hiff]
      by_cases hm1 : m = 1
      · subst hm1
        rw [Nat.minFac_one] at hle'
        have h2 := hp1.two_le
        omega
      · have hq : m.minFac.Prime := Nat.minFac_prime hm1
        rw [Task361.roughIndicator, if_pos]
        intro p hpp hplt hpdvd
        have hdm : p ∣ m := by
          have h1 : m = m.minFac * (m / m.minFac) :=
            (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
          rw [h1]
          exact dvd_mul_of_dvd_right hpdvd m.minFac
        have hle2 : m.minFac ≤ p := Nat.minFac_le_of_dvd hpp.two_le hdm
        have hcast : (m.minFac : ℝ) ≤ (p : ℝ) := by exact_mod_cast hle2
        linarith
    · rw [if_neg hle]
      rw [if_neg (fun h => hle (by exact_mod_cast h.2))]

/-- Reindexing the window sum along the multiples of the modulus: the sum over
the integers of the window with the divisibility test is the sum over the
rescaled window without it. -/
private theorem s145e_reindex {x : ℝ} (hx : 1 < x) {d : ℕ} (hd : 0 < d)
    (a b : ℝ) (f : ℕ → ℝ) :
    (∑ n ∈ ints x (x + Task379.referenceLength x),
        if d ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b then f (n / d) else 0) =
      ∑ m ∈ ints (x / d) ((x + Task379.referenceLength x) / d),
        if a < (d : ℝ) * m ∧ (d : ℝ) * m < b then f m else 0 := by
  classical
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Task379.referenceLength x := by
    unfold Task379.referenceLength; positivity
  have hmem : ∀ m : ℕ, m ∈ ints (x / d) ((x + Task379.referenceLength x) / d) ↔
      d * m ∈ ints x (x + Task379.referenceLength x) := by
    intro m
    rw [s145r_mem_ints (by positivity), s145r_mem_ints (by positivity), div_le_iff₀ hdR,
      le_div_iff₀ hdR]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  symm
  refine Finset.sum_bij_ne_zero (fun m _ _ => d * m) ?_ ?_ ?_ ?_
  · intro m hm _
    exact (hmem m).mp hm
  · intro m₁ _ _ m₂ _ _ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro n hn hne
    have hdn : d ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b := by
      by_contra hc
      exact hne (if_neg hc)
    obtain ⟨k, rfl⟩ := hdn.1
    have hdk : ((d * k : ℕ) : ℝ) = (d : ℝ) * k := by push_cast; ring
    have hq : a < (d : ℝ) * k ∧ (d : ℝ) * k < b := by
      constructor
      · rw [← hdk]; exact hdn.2.1
      · rw [← hdk]; exact hdn.2.2
    refine ⟨k, (hmem k).mpr hn, ?_, rfl⟩
    intro hfk
    refine hne ?_
    by_cases hc2 : (d ∣ d * k ∧ a < ((d * k : ℕ) : ℝ) ∧ ((d * k : ℕ) : ℝ) < b)
    · rw [if_pos hc2, Nat.mul_div_cancel_left k hd]
      rw [if_pos hq] at hfk
      exact hfk
    · rw [if_neg hc2]
  · intro m hm _
    have hdm : ((d * m : ℕ) : ℝ) = (d : ℝ) * m := by push_cast; ring
    rw [Nat.mul_div_cancel_left m hd]
    by_cases hq : a < (d : ℝ) * m ∧ (d : ℝ) * m < b
    · rw [if_pos hq, if_pos ⟨dvd_mul_right d m, by rw [hdm]; exact hq.1,
        by rw [hdm]; exact hq.2⟩]
    · rw [if_neg hq, if_neg (fun h => hq ⟨by rw [← hdm]; exact h.2.1,
        by rw [← hdm]; exact h.2.2⟩)]

/-- The window sum of the composite rough cofactor weight is the number of
`p one` rough composite multiples of the modulus in the window. -/
private theorem s145e_leaf_count {x : ℝ} (hx : 1 < x) {p : ℕ × ℕ × ℕ}
    (hp : p ∈ primeTriples x) (a b : ℝ) :
    (∑ n ∈ ints x (x + Task379.referenceLength x),
        if tripleProduct p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b then
          (if (n / tripleProduct p).Prime then 0 else
            if (p.1 : ℝ) ≤ ((n / tripleProduct p).minFac : ℝ) then
              Task361.roughIndicator ((n / tripleProduct p) / (n / tripleProduct p).minFac)
                ((n / tripleProduct p).minFac) else 0) else 0) =
      (((ints (x / tripleProduct p)
          ((x + Task379.referenceLength x) / tripleProduct p)).filter
        (fun m : ℕ => ¬ m.Prime ∧ p.1 ≤ m.minFac ∧
          a < (tripleProduct p : ℝ) * m ∧ (tripleProduct p : ℝ) * m < b)).card : ℝ) := by
  classical
  have hp1 : p.1.Prime := (mem_filter.mp hp).2.1
  rw [s145e_reindex hx (tripleProduct_pos hp) a b
    (fun m => if m.Prime then 0 else
      if (p.1 : ℝ) ≤ (m.minFac : ℝ) then
        Task361.roughIndicator (m / m.minFac) (m.minFac : ℝ) else 0)]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [s145e_rough_weight hp1]
  by_cases hw : (¬ m.Prime ∧ p.1 ≤ m.minFac)
  · by_cases hq : a < (tripleProduct p : ℝ) * m ∧ (tripleProduct p : ℝ) * m < b
    · have hiff : (¬ m.Prime ∧ p.1 ≤ m.minFac ∧
          a < (tripleProduct p : ℝ) * m ∧ (tripleProduct p : ℝ) * m < b) := by
        refine ⟨hw.1, hw.2, ?_⟩
        exact ⟨hq.1, hq.2⟩
      rw [if_pos hiff, if_pos hw]
      split_ifs <;> norm_num
    · have hiff : ¬ (¬ m.Prime ∧ p.1 ≤ m.minFac ∧
          a < (tripleProduct p : ℝ) * m ∧ (tripleProduct p : ℝ) * m < b) := by
        intro h
        exact hq ⟨h.2.2.1, h.2.2.2⟩
      rw [if_neg hiff, if_pos hw]
      split_ifs <;> norm_num
  · have hiff : ¬ (¬ m.Prime ∧ p.1 ≤ m.minFac ∧
        a < (tripleProduct p : ℝ) * m ∧ (tripleProduct p : ℝ) * m < b) := by
      intro h
      exact hw ⟨h.1, h.2.1⟩
    rw [if_neg hiff, if_neg hw]
    split_ifs <;> norm_num

/-- The rough indicator is the least prime factor test at a prime level: an
integer at least two has no prime factor below `q` exactly when its least prime
factor is at least `q`. -/
private theorem s145e_roughIndicator_iff {r q : ℕ} (hq : q.Prime) (hr : 2 ≤ r) :
    Task361.roughIndicator r (q : ℝ) = 1 ↔ q ≤ r.minFac := by
  have hrp : r.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : r.minFac ∣ r := Nat.minFac_dvd r
  constructor
  · intro h1
    by_contra hlt
    push_neg at hlt
    have hcast : (r.minFac : ℝ) < (q : ℝ) := by exact_mod_cast hlt
    have hnot : ¬ ∀ p : ℕ, p.Prime → (p : ℝ) < (q : ℝ) → ¬ p ∣ r :=
      fun h => h r.minFac hrp hcast hdvd
    rw [Task361.roughIndicator, if_neg hnot] at h1
    exact zero_ne_one h1
  · intro hle
    rw [Task361.roughIndicator, if_pos]
    intro p hpp hplt hpdvd
    have hle2 : r.minFac ≤ p := Nat.minFac_le_of_dvd hpp.two_le hpdvd
    have hcast2 : (q : ℝ) ≤ (r.minFac : ℝ) := by exact_mod_cast hle
    have hcast3 : (r.minFac : ℝ) ≤ (p : ℝ) := by exact_mod_cast hle2
    linarith

/-- The least prime factor of a prime times a cofactor whose least prime factor is
at least that prime is the prime itself. -/
private theorem s145e_minFac_mul {q r : ℕ} (hq : q.Prime) (hr : 2 ≤ r) (hqr : q ≤ r.minFac) :
    (q * r).minFac = q := by
  have hqr1 : q * r ≠ 1 := by
    have h1 : 1 < q := hq.one_lt
    have h2 : 1 < r := by omega
    nlinarith
  refine le_antisymm (Nat.minFac_le_of_dvd hq.two_le (dvd_mul_right q r)) ?_
  have hp : (q * r).minFac.Prime := Nat.minFac_prime hqr1
  rcases hp.dvd_mul.mp (Nat.minFac_dvd (q * r)) with h | h
  · have heq : q = (q * r).minFac := (hq.dvd_iff_eq hp.ne_one).mp h
    exact le_of_eq heq
  · have hle : r.minFac ≤ (q * r).minFac := Nat.minFac_le_of_dvd hp.two_le h
    omega

/-! CNTHELP-END -/










/-- LEAF: MMS page 11 bottom display, after the proved least prime identity:
for each least prime q at least p one of m equal to n over d, the count of m
over q rough at q at modulus d q, at most x to the nine tenths, from the
hypothesis by a bounded depth recursion, summed over q; q squared above x over
d and prime powers are negligible. Class HARD. -/
theorem s145e_leastPrime_count (hPNT : s145r_PNTHyp) :
    ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ p ∈ primeTriples x,
      ∀ a b : ℝ, x ≤ a → a ≤ b → b ≤ x + Task379.referenceLength x →
      |Real.log x * (∑ n ∈ ints x (x + Task379.referenceLength x),
          if tripleProduct p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b then
            (if (n / tripleProduct p).Prime then 0 else
              if (p.1 : ℝ) ≤ ((n / tripleProduct p).minFac : ℝ) then
                Task361.roughIndicator (n / tripleProduct p / (n / tripleProduct p).minFac)
                  (n / tripleProduct p).minFac else 0) else 0) -
          (b - a) * s145e_leastPrimeMain x p| ≤
        ε * Task379.referenceLength x / tripleProduct p := by
  sorry

/-! ### Helpers for the Buchstab prime sum leaf

Ported from `Feed1122Decomp581a` (`s145_primesLE_split`, `s145_block_error`,
`s145_log_floor_lower`, `s145_window_error`) with the Mertens bounds taken directly
from `LeanLab.PNTSieve.Mertens`. `C w - C y` is the block sum of `log p / p`. -/

/-- A prime sum splits at an integer endpoint. -/
private theorem s145e_primesLE_split (g : ℕ → ℝ) {y w : ℕ} (hyw : y ≤ w) :
    ∑ p ∈ Nat.primesLE w, g p =
      ∑ p ∈ Nat.primesLE y, g p + ∑ p ∈ (Ioc y w).filter Nat.Prime, g p := by
  classical
  rw [Nat.primesLE_eq_filter_Icc_zero, Nat.primesLE_eq_filter_Icc_zero, ← sum_union]
  · congr 1
    ext n
    simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨_, h⟩, hp⟩
      by_cases hny : n ≤ y
      · exact Or.inl ⟨⟨Nat.zero_le _, hny⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h⟩, hp⟩
    · rintro (⟨⟨_, h⟩, hp⟩ | ⟨⟨_, h⟩, hp⟩)
      · exact ⟨⟨Nat.zero_le _, by omega⟩, hp⟩
      · exact ⟨⟨Nat.zero_le _, h⟩, hp⟩
  · apply disjoint_left.mpr
    intro n h₁ h₂
    have h₁' := (mem_filter.mp h₁).1
    have h₂' := (mem_filter.mp h₂).1
    rw [mem_Icc] at h₁'
    rw [mem_Ioc] at h₂'
    omega

/-- The block sum of `log p / p` over `(y, w]` is `log w - log y` up to the
Mertens constants, fourteen in total. -/
private theorem s145e_block_error (y w : ℕ) (hy : 1 ≤ y) (hyw : y ≤ w) :
    |(∑ p ∈ (Ioc y w).filter Nat.Prime, Real.log p / p) -
      (Real.log w - Real.log y)| ≤ 14 := by
  have hs := s145e_primesLE_split (fun p : ℕ => Real.log p / p) hyw
  have h1 : LeanLab.PNTSieve.Mertens.C w ≤ Real.log (w : ℝ) + 7 :=
    LeanLab.PNTSieve.Mertens.C_le w (hy.trans hyw)
  have h1' : Real.log (w : ℝ) - 7 ≤ LeanLab.PNTSieve.Mertens.C w :=
    LeanLab.PNTSieve.Mertens.C_ge w
  have h2 : Real.log (y : ℝ) - 7 ≤ LeanLab.PNTSieve.Mertens.C y :=
    LeanLab.PNTSieve.Mertens.C_ge y
  have h2' : LeanLab.PNTSieve.Mertens.C y ≤ Real.log (y : ℝ) + 7 :=
    LeanLab.PNTSieve.Mertens.C_le y hy
  have h3 : LeanLab.PNTSieve.Mertens.C w =
      ∑ p ∈ Nat.primesLE w, Real.log p / p := LeanLab.PNTSieve.Mertens.C_eq w
  have h4 : LeanLab.PNTSieve.Mertens.C y =
      ∑ p ∈ Nat.primesLE y, Real.log p / p := LeanLab.PNTSieve.Mertens.C_eq y
  rw [h3] at h1 h1'
  rw [h4] at h2 h2'
  have hsum : (∑ p ∈ (Ioc y w).filter Nat.Prime, Real.log p / p) =
      ∑ p ∈ Nat.primesLE w, Real.log p / p - ∑ p ∈ Nat.primesLE y, Real.log p / p := by
    linarith
  rw [hsum]
  refine abs_le.mpr ⟨by linarith [h1', h2', hs], by linarith [h1, h2, hs]⟩

/-- The logarithm of a natural floor loses at most log two above two. -/
private theorem s145e_log_floor_lower {r : ℝ} (hr : 2 ≤ r) : Real.log r - Real.log 2 ≤ Real.log (⌊r⌋₊ : ℝ) := by
  have hf := Nat.lt_floor_add_one r
  have hhalf : r / 2 ≤ (⌊r⌋₊ : ℝ) := by linarith
  have hpos : 0 < r / 2 := by linarith
  have hl := Real.log_le_log hpos hhalf
  rwa [Real.log_div (by linarith : r ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)] at hl

/-- Window mass of `log p / p` between the exponents `a` and `b`, normalized by
`log x`, is `b - a` up to the Mertens and rounding constants. -/
private theorem s145e_window_error {x a b : ℝ} (hx : 1 < x) (_ha : 0 < a)
    (hab : a ≤ b) (hsize : 2 ≤ x ^ a) :
    |(∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
      Real.log p / p) / Real.log x - (b - a)| ≤
        (14 + 2 * Real.log 2) / Real.log x := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx
  have hpow : x ^ a ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le hx.le hab
  have hy : 1 ≤ ⌊x ^ a⌋₊ := (Nat.one_le_floor_iff _).mpr (by linarith)
  have hyw := Nat.floor_mono hpow
  have herr := s145e_block_error ⌊x ^ a⌋₊ ⌊x ^ b⌋₊ hy hyw
  have hloA := s145e_log_floor_lower hsize
  have hloB := s145e_log_floor_lower (hsize.trans hpow)
  have hfloorA : (0 : ℝ) < ⌊x ^ a⌋₊ := by exact_mod_cast (show 0 < ⌊x ^ a⌋₊ by omega)
  have hfloorB : (0 : ℝ) < ⌊x ^ b⌋₊ := by exact_mod_cast (show 0 < ⌊x ^ b⌋₊ by omega)
  have hhiA := Real.log_le_log hfloorA (Nat.floor_le (Real.rpow_nonneg hx0.le a))
  have hhiB := Real.log_le_log hfloorB (Nat.floor_le (Real.rpow_nonneg hx0.le b))
  rw [Real.log_rpow hx0] at hloA hloB hhiA hhiB
  have hlog2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hb : |(∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
      Real.log p / p) - (b - a) * Real.log x| ≤ 14 + 2 * Real.log 2 := by
    rcases abs_le.mp herr with ⟨h₁, h₂⟩
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have he : (∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
      Real.log p / p) / Real.log x - (b - a) =
      ((∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
        Real.log p / p) - (b - a) * Real.log x) / Real.log x := by
    field_simp
  rw [he, abs_div, abs_of_pos hlx]
  exact div_le_div_of_nonneg_right hb hlx.le

/-- The window limits, as a hypothesis in the form the quadrature takes. -/
private theorem s145e_window_limit (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∀ δ : ℝ, 0 < δ → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      |(∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
        Real.log p / p) / Real.log x - (b - a)| ≤ δ := by
  intro δ hδ
  apply Filter.eventually_atTop.mp
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop ha).eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_ge_atTop ((14 + 2 * Real.log 2) / δ)]
    with x hx hp hl
  have hx1 : 1 < x := by linarith
  apply (s145e_window_error hx1 ha hab hp).trans
  apply (div_le_iff₀ (Real.log_pos hx1)).mpr
  have h := (div_le_iff₀ hδ).mp hl
  linarith

/-- Splitting a sum over consecutive blocks. -/
private theorem s145e_sum_Ioc_split (g : ℕ → ℝ) (F : ℕ → ℕ) (hF : Monotone F) (N : ℕ) :
    ∑ p ∈ Ioc (F 0) (F N), g p = ∑ k ∈ range N, ∑ p ∈ Ioc (F k) (F (k + 1)), g p := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih, sum_Ioc_consecutive _ (hF (Nat.zero_le n)) (hF (Nat.le_succ n))]

/-- A block sum of `f` against the prime weight is the value at the left endpoint
times the block mass, up to the oscillation of `f`. -/
private theorem s145e_window_term (f : ℝ → ℝ) {x s t ε : ℝ} (hx : 1 < x)
    (hunif : ∀ a : ℝ, s < a → a ≤ t → |f a - f s| ≤ ε) :
    |(∑ p ∈ (Ioc ⌊x ^ s⌋₊ ⌊x ^ t⌋₊).filter Nat.Prime,
        f (Real.log p / Real.log x) * ((Real.log p / p) / Real.log x)) -
      f s * ((∑ p ∈ (Ioc ⌊x ^ s⌋₊ ⌊x ^ t⌋₊).filter Nat.Prime, Real.log p / p) /
        Real.log x)| ≤
      ε * ((∑ p ∈ (Ioc ⌊x ^ s⌋₊ ⌊x ^ t⌋₊).filter Nat.Prime, Real.log p / p) /
        Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx
  rw [sum_div, mul_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  obtain ⟨hI, hpr⟩ := mem_filter.mp hp
  obtain ⟨h1, h2⟩ := mem_Ioc.mp hI
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hlp : 0 < Real.log p := Real.log_pos hp1
  have hw : 0 ≤ (Real.log p / p) / Real.log x := by positivity
  have hlt : x ^ s < p := Nat.lt_of_floor_lt h1
  have hle : (p : ℝ) ≤ x ^ t := (Nat.le_floor_iff (Real.rpow_nonneg hx0.le t)).mp h2
  have ha1 : s < Real.log p / Real.log x := by
    rw [lt_div_iff₀ hlx]
    have := Real.log_lt_log (Real.rpow_pos_of_pos hx0 s) hlt
    rwa [Real.log_rpow hx0] at this
  have ha2 : Real.log p / Real.log x ≤ t := by
    rw [div_le_iff₀ hlx]
    have := Real.log_le_log hp0 hle
    rwa [Real.log_rpow hx0] at this
  rw [← sub_mul, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_right (hunif _ ha1 ha2) hw

/-- The integral of `f` over a block is its left endpoint value times the length,
up to the oscillation of `f`. -/
private theorem s145e_integral_term (f : ℝ → ℝ) {s t ε : ℝ} (hst : s ≤ t)
    (hf : IntervalIntegrable f volume s t)
    (hunif : ∀ a : ℝ, s < a → a ≤ t → |f a - f s| ≤ ε) :
    |(∫ a in s..t, f a) - f s * (t - s)| ≤ ε * (t - s) := by
  have h : (∫ a in s..t, f a) - f s * (t - s) = ∫ a in s..t, (f a - f s) := by
    rw [intervalIntegral.integral_sub hf intervalIntegrable_const]
    simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [h]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := ε)
    (f := fun a => f a - f s) (fun a ha => by
      rw [Set.uIoc_of_le hst] at ha
      exact hunif a ha.1 ha.2)
  simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using this

/-- The Mertens window limit, uniform over the whole exponent box. The error
constant of `s145e_window_error` does not depend on the exponents, only on
`log x`, so one `X` serves every pair. -/
private theorem s145e_window_limit_uniform :
    ∀ δ : ℝ, 0 < δ → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ a b : ℝ,
      1 / 10 ≤ a → a ≤ b → b ≤ 1 / 2 →
      |(∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
        Real.log p / p) / Real.log x - (b - a)| ≤ δ := by
  intro δ hδ
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1
    (Real.tendsto_log_atTop.eventually_ge_atTop ((14 + 2 * Real.log 2) / δ))
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_ge_atTop 2)
  refine ⟨max (max X₀ X₁) 2, fun x hx a b ha hab hb => ?_⟩
  have hx1 : 1 < x := by linarith [le_max_right (max X₀ X₁) 2]
  have hl := hX₀ x ((le_max_left X₀ X₁).trans ((le_max_left _ _).trans hx))
  have hp := hX₁ x ((le_max_right X₀ X₁).trans ((le_max_left _ _).trans hx))
  have ha10 : 2 ≤ x ^ a := le_trans hp (Real.rpow_le_rpow_of_exponent_le hx1.le ha)
  refine (s145e_window_error hx1 (by linarith) hab ha10).trans ?_
  rw [div_le_iff₀ (Real.log_pos hx1)]
  have := (div_le_iff₀ hδ).mp hl
  linarith

/-- The clamped Buchstab kernel in the quadrature coordinates is jointly
continuous on the exponent box. -/
private theorem s145e_kernel_continuousOn :
    ContinuousOn (fun z : ℝ × ℝ => Task571.buchstabStage 8 (max 1 ((z.1 - z.2) / z.2)) / z.2 ^ 2)
      (Set.Icc (1 / 5 : ℝ) 1 ×ˢ Set.Icc (1 / 10 : ℝ) (1 / 2)) := by
  have hω : Continuous fun u : ℝ => Task571.buchstabStage 8 (max 1 u) :=
    Task571.buchstabStage_continuous_clamp 8
  have hne : ∀ z : ℝ × ℝ, z ∈ Set.Icc (1 / 5 : ℝ) 1 ×ˢ Set.Icc (1 / 10 : ℝ) (1 / 2) → z.2 ≠ 0 := by
    intro z hz
    have h : (0 : ℝ) < z.2 := by linarith [hz.2.1]
    exact h.ne'
  have harg : ContinuousOn (fun z : ℝ × ℝ => (z.1 - z.2) / z.2)
      (Set.Icc (1 / 5 : ℝ) 1 ×ˢ Set.Icc (1 / 10 : ℝ) (1 / 2)) :=
    ((continuous_fst.sub continuous_snd).continuousOn).div continuous_snd.continuousOn hne
  refine ContinuousOn.div (hω.comp_continuousOn harg) (continuous_snd.continuousOn.pow 2) ?_
  intro z hz
  have h : (0 : ℝ) < z.2 := by linarith [hz.2.1]
  positivity

set_option maxHeartbeats 4000000 in
/-- Prime quadrature over a variable exponent interval with a kernel family that
is jointly continuous on the exponent box: the prime sum against `log p / p`
divided by `log x` converges to the integral, uniformly in the kernel parameter
and in both endpoints. -/
private theorem s145e_quadrature
    (hW : ∀ δ : ℝ, 0 < δ → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ a b : ℝ,
      1 / 10 ≤ a → a ≤ b → b ≤ 1 / 2 →
      |(∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
        Real.log p / p) / Real.log x - (b - a)| ≤ δ)
    (f : ℝ → ℝ → ℝ)
    (hcont : ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2)
      (Set.Icc (1 / 5 : ℝ) 1 ×ˢ Set.Icc (1 / 10 : ℝ) (1 / 2))) :
    ∀ δ : ℝ, 0 < δ → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ t a b : ℝ,
      1 / 5 ≤ t → t ≤ 1 → 1 / 10 ≤ a → a ≤ b → b ≤ 1 / 2 →
      |(∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
          f t (Real.log p / Real.log x) * ((Real.log p / p) / Real.log x)) -
        ∫ s in a..b, f t s| ≤ δ := by
  have hK : IsCompact (Set.Icc (1 / 5 : ℝ) 1 ×ˢ Set.Icc (1 / 10 : ℝ) (1 / 2)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨Cu, hCu⟩ := hK.exists_bound_of_continuousOn hcont
  have hCu0 : 0 ≤ Cu :=
    (norm_nonneg _).trans (hCu (1, 1 / 4) ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, by norm_num⟩⟩)
  have hbnd : ∀ t s : ℝ, 1 / 5 ≤ t → t ≤ 1 → 1 / 10 ≤ s → s ≤ 1 / 2 → |f t s| ≤ Cu := by
    intro t s h1 h2 h3 h4
    have := hCu (t, s) ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    rwa [Real.norm_eq_abs] at this
  have hsec : ∀ t : ℝ, 1 / 5 ≤ t → t ≤ 1 →
      ContinuousOn (fun s : ℝ => f t s) (Set.Icc (1 / 10 : ℝ) (1 / 2)) := by
    intro t h1 h2
    have hpair : Continuous fun s : ℝ => ((t : ℝ), s) := by fun_prop
    refine hcont.comp hpair.continuousOn ?_
    intro s hs
    exact ⟨⟨h1, h2⟩, hs⟩
  have huni : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 1 / 5 ≤ t → t ≤ 1 →
      ∀ s : ℝ, 1 / 10 ≤ s → s ≤ 1 / 2 → ∀ s' : ℝ, 1 / 10 ≤ s' → s' ≤ 1 / 2 →
      |s' - s| < η → |f t s' - f t s| ≤ ε := by
    intro ε hε
    obtain ⟨η, hη, hU⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous hcont) ε hε
    refine ⟨η, hη, fun t h1 h2 s h3 h4 s' h5 h6 hd => ?_⟩
    have hp : (t, s') ∈ Set.Icc (1 / 5 : ℝ) 1 ×ˢ Set.Icc (1 / 10 : ℝ) (1 / 2) :=
      ⟨⟨h1, h2⟩, ⟨h5, h6⟩⟩
    have hq : (t, s) ∈ Set.Icc (1 / 5 : ℝ) 1 ×ˢ Set.Icc (1 / 10 : ℝ) (1 / 2) :=
      ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have hd' : dist (t, s') (t, s) < η := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm t t, sub_self, abs_zero,
        max_eq_right (abs_nonneg (s' - s))]
      exact hd
    have hle : |f t s' - f t s| < ε := by
      have hUU := hU _ hp _ hq hd'
      rwa [Real.dist_eq] at hUU
    exact hle.le
  intro δ hδ
  set ε : ℝ := δ / 8 with hεd
  have hε0 : 0 < ε := by positivity
  obtain ⟨η, hη0, huni'⟩ := huni ε hε0
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((2 / 5 : ℝ) / η) 1)
  have hNpos : 0 < N := by
    have h : (0 : ℝ) < (N : ℝ) := lt_trans (by norm_num) hN
    exact_mod_cast h
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hsmall : (2 / 5 : ℝ) / (N : ℝ) < η := by
    have h1 : (2 / 5 : ℝ) / η < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    rw [div_lt_iff₀ hη0] at h1
    rw [div_lt_iff₀ hNR]
    linarith
  set δ' : ℝ := δ / (4 * (N : ℝ) * (Cu + ε + 1)) with hδ'd
  have hδ'0 : 0 < δ' := by rw [hδ'd]; positivity
  obtain ⟨X, hX⟩ := hW δ' hδ'0
  refine ⟨max X 2, fun x hx t a b ht1 ht2 ha hab hb => ?_⟩
  have hx1 : 1 < x := by linarith [le_max_right X 2]
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hxw : X ≤ x := (le_max_left X 2).trans hx
  have ha0 : 0 < a := by linarith
  set h : ℝ := (b - a) / (N : ℝ) with hhd
  have hh0 : 0 ≤ h := by rw [hhd]; positivity
  have hhη : h < η := by
    have hba : b - a ≤ 2 / 5 := by linarith
    have hle : (b - a) / (N : ℝ) ≤ (2 / 5 : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right hba hNR.le
    linarith
  set node : ℕ → ℝ := fun k : ℕ => a + (k : ℝ) * (b - a) / (N : ℝ) with hnode
  have hstep : ∀ k : ℕ, node (k + 1) - node k = h := by
    intro k
    simp only [hnode, hhd]
    push_cast
    field_simp
    ring
  have hnode0 : node 0 = a := by simp [hnode]
  have hnodeN : node N = b := by
    simp only [hnode]
    have hc : ((N : ℕ) : ℝ) * (b - a) / (N : ℝ) = b - a := by field_simp
    rw [hc]; ring
  have hnode_ge : ∀ k : ℕ, 1 / 10 ≤ node k := by
    intro k
    simp only [hnode]
    have h1 : (0 : ℝ) ≤ (k : ℝ) * (b - a) / (N : ℝ) := by
      apply div_nonneg (mul_nonneg (by positivity) (by linarith)) hNR.le
    linarith
  have hnode_le : ∀ k : ℕ, k ≤ N → node k ≤ 1 / 2 := by
    intro k hk
    simp only [hnode]
    have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    have h1 : (k : ℝ) * (b - a) / (N : ℝ) ≤ b - a := by
      rw [div_le_iff₀ hNR]
      nlinarith
    linarith
  have hmono : Monotone node := by
    intro i j hij
    simp only [hnode]
    have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    have h1 : (i : ℝ) * (b - a) / (N : ℝ) ≤ (j : ℝ) * (b - a) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hNR.le
      exact mul_le_mul_of_nonneg_right hij' (by linarith)
    linarith
  set g : ℕ → ℝ := fun p => f t (Real.log p / Real.log x) * ((Real.log p / p) / Real.log x)
    with hg
  have hFmono : Monotone (fun k => ⌊x ^ node k⌋₊) := fun i j hij =>
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1.le (hmono hij))
  have hsum : (∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime, g p) =
      ∑ k ∈ range N, ∑ p ∈ (Ioc ⌊x ^ node k⌋₊ ⌊x ^ node (k + 1)⌋₊).filter Nat.Prime, g p := by
    rw [← hnode0, ← hnodeN, sum_filter,
      s145e_sum_Ioc_split _ (fun k => ⌊x ^ node k⌋₊) hFmono N]
    simp only [sum_filter]
  have hcontT : ContinuousOn (fun s : ℝ => f t s) (Set.Icc (1 / 10 : ℝ) (1 / 2)) := hsec t ht1 ht2
  have hint : (∫ s in a..b, f t s) =
      ∑ k ∈ range N, ∫ s in node k..node (k + 1), f t s := by
    rw [← hnode0, ← hnodeN, intervalIntegral.sum_integral_adjacent_intervals]
    intro k hk
    have hk' : k + 1 ≤ N := Nat.succ_le_of_lt hk
    apply ContinuousOn.intervalIntegrable
    apply hcontT.mono
    intro s hs
    rw [Set.uIcc_of_le (hmono (Nat.le_succ k))] at hs
    exact ⟨le_trans (hnode_ge k) hs.1, le_trans hs.2 (hnode_le (k + 1) hk')⟩
  rw [hsum, hint, ← sum_sub_distrib]
  have hk : ∀ k ∈ range N,
      |(∑ p ∈ (Ioc ⌊x ^ node k⌋₊ ⌊x ^ node (k + 1)⌋₊).filter Nat.Prime, g p) -
        ∫ s in node k..node (k + 1), f t s| ≤ ε * (2 * h + δ') + Cu * δ' := by
    intro k hkN
    have hkN' : k + 1 ≤ N := Nat.succ_le_of_lt (mem_range.mp hkN)
    have hle : node k ≤ node (k + 1) := hmono (Nat.le_succ k)
    have hkg : 1 / 10 ≤ node k := hnode_ge k
    have hkg' : 1 / 10 ≤ node (k + 1) := hnode_ge (k + 1)
    have hkl : node k ≤ 1 / 2 := hnode_le k (Nat.le_of_succ_le hkN')
    have hkl' : node (k + 1) ≤ 1 / 2 := hnode_le (k + 1) hkN'
    have hunif : ∀ u : ℝ, node k < u → u ≤ node (k + 1) → |f t u - f t (node k)| ≤ ε := by
      intro u hu1 hu2
      apply huni' t ht1 ht2 (node k) hkg hkl u (by linarith) (by linarith)
      rw [abs_of_pos (by linarith)]
      linarith [hstep k]
    have hwt := s145e_window_term (fun s => f t s) hx1 hunif
    have hintk : IntervalIntegrable (fun s : ℝ => f t s) volume (node k) (node (k + 1)) := by
      apply ContinuousOn.intervalIntegrable
      apply hcontT.mono
      intro s hs
      rw [Set.uIcc_of_le hle] at hs
      exact ⟨le_trans hkg hs.1, le_trans hs.2 hkl'⟩
    have hit := s145e_integral_term (fun s : ℝ => f t s) hle hintk hunif
    have hwin : |(∑ p ∈ (Ioc ⌊x ^ node k⌋₊ ⌊x ^ node (k + 1)⌋₊).filter Nat.Prime,
        Real.log p / p) / Real.log x - (node (k + 1) - node k)| ≤ δ' :=
      hX x hxw (node k) (node (k + 1)) hkg hle hkl'
    rw [hstep k] at hit hwin
    set S : ℝ := ∑ p ∈ (Ioc ⌊x ^ node k⌋₊ ⌊x ^ node (k + 1)⌋₊).filter Nat.Prime, g p with hS
    set m : ℝ := (∑ p ∈ (Ioc ⌊x ^ node k⌋₊ ⌊x ^ node (k + 1)⌋₊).filter Nat.Prime,
      Real.log p / p) / Real.log x with hm
    set F : ℝ := f t (node k) with hFdef
    have hmle : m ≤ h + δ' := by
      have := (abs_le.mp hwin).2
      linarith
    have hEm : ε * m ≤ ε * (h + δ') := mul_le_mul_of_nonneg_left hmle hε0.le
    have hprod : |F * m - F * h| ≤ Cu * δ' := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (by rw [hFdef]; exact hbnd t (node k) ht1 ht2 hkg hkl) hwin (abs_nonneg _) hCu0
    rcases abs_le.mp hwt with ⟨w1, w2⟩
    rcases abs_le.mp hit with ⟨i1, i2⟩
    rcases abs_le.mp hprod with ⟨q1, q2⟩
    have e1 : S - F * m ≤ ε * m := by linarith [w2]
    have e2 : -(ε * m) ≤ S - F * m := by linarith [w1]
    have e3 : (∫ s in node k..node (k + 1), f t s) - F * h ≤ ε * h := by
      linarith [i2]
    have e4 : -(ε * h) ≤ (∫ s in node k..node (k + 1), f t s) - F * h := by
      linarith [i1]
    have e5 : F * m - F * h ≤ Cu * δ' := by linarith [q2]
    have e6 : -(Cu * δ') ≤ F * m - F * h := by linarith [q1]
    have hident : S - ∫ s in node k..node (k + 1), f t s =
        (S - F * m) + (F * m - F * h) +
          -((∫ s in node k..node (k + 1), f t s) - F * h) := by ring
    rw [hident]
    rw [abs_le]
    constructor <;> nlinarith
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hk).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  have hNh : (N : ℝ) * h = b - a := by rw [hhd]; field_simp
  have hNd : (N : ℝ) * δ' = δ / (4 * (Cu + ε + 1)) := by rw [hδ'd]; field_simp
  have hlast : δ / (4 * (Cu + ε + 1)) * (ε + Cu) ≤ δ / 4 := by
    calc δ / (4 * (Cu + ε + 1)) * (ε + Cu) ≤
        δ / (4 * (Cu + ε + 1)) * (Cu + ε + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = δ / 4 := by field_simp
  have hba3 : b - a ≤ 2 / 5 := by linarith
  have e : (N : ℝ) * (ε * (2 * h + δ') + Cu * δ') =
      2 * ε * ((N : ℝ) * h) + ((N : ℝ) * δ') * (ε + Cu) := by ring
  rw [e, hNh, hNd]
  rw [hεd] at hlast ⊢
  nlinarith [hlast, hba3]
/-! ### The Buchstab integral identity in the quadrature coordinates

Ported from `Feed1122Decomp581bS145f` (round 6 there), where it was proved:
with `v = theta / s - 1` the substitution is monotone, `Task571.buchstabModel_recursion`
turns the integral of omega into `u omega u - 1`. -/

private theorem s145e_image (α θ : ℝ) (hα : 0 < α) (h2 : 2 * α ≤ θ) :
    (fun s : ℝ => θ / s - 1) '' Set.Icc α (θ / 2) = Set.Icc 1 (θ / α - 1) := by
  have hθ : 0 < θ := by linarith
  ext v
  constructor
  · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
    have hs : 0 < s := by linarith
    constructor
    · have : 2 ≤ θ / s := by rw [le_div_iff₀ hs]; linarith
      linarith
    · have : θ / s ≤ θ / α := div_le_div_of_nonneg_left hθ.le hα hs1
      linarith
  · rintro ⟨hv1, hv2⟩
    have hv : 0 < v + 1 := by linarith
    refine ⟨θ / (v + 1), ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hv]
      have : v + 1 ≤ θ / α := by linarith
      rw [le_div_iff₀ hα] at this; linarith
    · rw [div_le_div_iff₀ hv (by norm_num)]; nlinarith
    · field_simp; ring

private theorem s145e_buchstab_identity (α θ : ℝ) (hα : 1 / 10 ≤ α) (h2 : 2 * α ≤ θ)
    (hθ : θ ≤ 1) :
    (∫ s in α..θ / 2, Task571.buchstabModel ((θ - s) / s) / s ^ 2) =
      Task571.buchstabModel (θ / α) / α - 1 / θ := by
  have hαp : 0 < α := by linarith
  have hθp : 0 < θ := by linarith
  set w := Task571.buchstabModel with hw
  have hS : MeasurableSet (Set.Icc α (θ / 2)) := measurableSet_Icc
  have hder : ∀ x ∈ Set.Icc α (θ / 2),
      HasDerivWithinAt (fun s : ℝ => θ / s - 1) (-θ / x ^ 2) (Set.Icc α (θ / 2)) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have h := ((hasDerivAt_inv hx0).const_mul θ).sub_const 1
    have h' : HasDerivAt (fun s : ℝ => θ / s - 1) (-θ / x ^ 2) x := by
      convert h using 1
      · ext s; simp [div_eq_mul_inv]
      · field_simp
    exact h'.hasDerivWithinAt
  have hinj : Set.InjOn (fun s : ℝ => θ / s - 1) (Set.Icc α (θ / 2)) := by
    intro a ha b hb hab
    have ha0 : 0 < a := by linarith [ha.1]
    have hb0 : 0 < b := by linarith [hb.1]
    simp only at hab
    have : θ / a = θ / b := by linarith
    field_simp at this
    nlinarith
  have key := integral_image_eq_integral_abs_deriv_smul hS hder hinj w
  rw [s145e_image α θ hαp h2] at key
  have hle1 : α ≤ θ / 2 := by linarith
  have hL : (∫ s in α..θ / 2, w ((θ - s) / s) / s ^ 2) =
      ∫ x in Set.Icc α (θ / 2), w (θ / x - 1) / x ^ 2 := by
    rw [intervalIntegral.integral_of_le hle1, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    simp only
    congr 2
    field_simp
  have hR : (∫ x in Set.Icc α (θ / 2), |-θ / x ^ 2| • w (θ / x - 1)) =
      θ * ∫ x in Set.Icc α (θ / 2), w (θ / x - 1) / x ^ 2 := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    simp only [smul_eq_mul]
    rw [abs_div, abs_neg, abs_of_pos hθp, abs_of_pos (by positivity : (0:ℝ) < x ^ 2)]
    ring
  have hu2 : 2 ≤ θ / α := by rw [le_div_iff₀ hαp]; linarith
  have hu10 : θ / α ≤ 10 := by rw [div_le_iff₀ hαp]; linarith
  have hrec : θ / α * w (θ / α) = 1 + ∫ x in Set.Icc 1 (θ / α - 1), w x := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    rcases eq_or_lt_of_le hu2 with he | hlt
    · rw [← he]
      have : w 2 = 1 / 2 := by
        rw [hw]; unfold Task571.buchstabModel; rw [Task571.buchstabStage, if_pos le_rfl]
      rw [this]; norm_num
    · rw [hw, Task571.buchstabModel_recursion hlt hu10]
      have : θ / α ≠ 0 := by positivity
      field_simp
  rw [hL]
  have hI : (∫ x in Set.Icc α (θ / 2), w (θ / x - 1) / x ^ 2) =
      (∫ x in Set.Icc 1 (θ / α - 1), w x) / θ := by
    rw [key, hR]; field_simp
  rw [hI]
  have : (∫ x in Set.Icc 1 (θ / α - 1), w x) = θ / α * w (θ / α) - 1 := by linarith
  rw [this]
  field_simp

/-- Reindexing the least prime sum: the range with the prime and divisibility
tests is the interval of primes from `n one` up to `W`, where `W` is the integer
part of the square root of `x` over the modulus. -/
private theorem s145e_sum_reindex {x : ℝ} (hx : 1 < x) {d n₀ W : ℕ} (hd : 0 < d) (hn₀ : 2 ≤ n₀)
    (hW : ∀ q : ℕ, q ≤ W ↔ (d : ℝ) * q * q ≤ x) (h : ℕ → ℝ) :
    (∑ q ∈ (range (⌊x⌋₊ + 1)).filter
        (fun q : ℕ => q.Prime ∧ n₀ ≤ q ∧ (d : ℝ) * q * q ≤ x), h q) =
      ∑ q ∈ (Ioc (n₀ - 1) W).filter Nat.Prime, h q := by
  classical
  have hx0 : 0 < x := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsub : (Ioc (n₀ - 1) W).filter Nat.Prime ⊆ range (⌊x⌋₊ + 1) := by
    intro q hq
    obtain ⟨hI, hpr⟩ := mem_filter.mp hq
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hI
    have hq1 : (1 : ℝ) ≤ q := by
      have : (1 : ℕ) ≤ q := by omega
      exact_mod_cast this
    have hqx : (q : ℝ) ≤ x := by
      have hdq : (d : ℝ) * q * q ≤ x := (hW q).mp h2
      have h1 : (q : ℝ) ≤ (d : ℝ) * q := by
        calc (q : ℝ) = 1 * q := by ring
          _ ≤ (d : ℝ) * q := mul_le_mul_of_nonneg_right hd1 (by positivity)
      have h2' : (d : ℝ) * q ≤ (d : ℝ) * q * q := by
        calc (d : ℝ) * q = (d : ℝ) * q * 1 := by ring
          _ ≤ (d : ℝ) * q * q := mul_le_mul_of_nonneg_left hq1 (by positivity)
      linarith
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hqx))
  set F : ℕ → ℝ := fun q => if (q ∈ Ioc (n₀ - 1) W ∧ q.Prime) then h q else 0 with hF
  have hsmall : ∀ q ∈ (Ioc (n₀ - 1) W).filter Nat.Prime, F q = h q := by
    intro q hq
    simp only [hF]
    exact if_pos ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
  have hzeros : ∀ q ∈ range (⌊x⌋₊ + 1), q ∉ (Ioc (n₀ - 1) W).filter Nat.Prime → F q = 0 := by
    intro q hq hqs
    simp only [hF]
    exact if_neg (fun hc => hqs (mem_filter.mpr hc))
  have hRF : (∑ q ∈ range (⌊x⌋₊ + 1), F q) =
      ∑ q ∈ (Ioc (n₀ - 1) W).filter Nat.Prime, F q :=
    (Finset.sum_subset (f := F) hsub hzeros).symm
  have hR : (∑ q ∈ range (⌊x⌋₊ + 1), F q) =
      ∑ q ∈ (Ioc (n₀ - 1) W).filter Nat.Prime, h q :=
    hRF.trans (Finset.sum_congr rfl hsmall)
  rw [Finset.sum_filter, ← hR]
  refine Finset.sum_congr rfl fun q hq => ?_
  simp only [hF]
  by_cases hp : q.Prime
  · by_cases hn : n₀ ≤ q
    · by_cases hdle : (d : ℝ) * q * q ≤ x
      · rw [if_pos ⟨hp, hn, hdle⟩, if_pos ⟨mem_Ioc.mpr ⟨by omega, (hW q).mpr hdle⟩, hp⟩]
      · rw [if_neg (fun hc => hdle hc.2.2), if_neg (fun hc => hdle ((hW q).mp (mem_Ioc.mp hc.1).2))]
    · have hnot : ¬ (q ∈ Ioc (n₀ - 1) W ∧ q.Prime) := by
        rintro ⟨h1, -⟩
        have h2 := (mem_Ioc.mp h1).1
        omega
      rw [if_neg (fun hc => hn hc.2.1), if_neg hnot]
  · rw [if_neg (fun hc => hp hc.1), if_neg (fun hc => hp hc.2)]

/-- The Buchstab coefficient is at most one on arguments at least one. -/
private theorem s145e_buchstabModel_le_one {u : ℝ} (hu : 1 ≤ u) : Task571.buchstabModel u ≤ 1 := by
  refine (Task571.buchstabStage_le_referenceEnvelope 8 hu).trans ?_
  unfold Task571.referenceEnvelope
  split_ifs with h2 h3
  · rw [div_le_one (by linarith)]; linarith
  · rw [div_le_one (by linarith)]
    have hlog := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < u - 1)
    linarith
  · rw [div_le_one (by norm_num)]
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith

/-- One summand of the least prime main term written through the quadrature
kernel: `log x` over `q log q` times the Buchstab coefficient is the kernel at
`s = log q / log x` times `s / q`. -/
private theorem s145e_term_eq {x d t : ℝ} (hlx : 0 < Real.log x) (hdR : 0 < d) {q : ℕ} (hq : 2 ≤ q)
    (harg : (t - Real.log q / Real.log x) / (Real.log q / Real.log x) =
      Real.log (x / (d * q)) / Real.log q)
    (hbig : 1 ≤ (t - Real.log q / Real.log x) / (Real.log q / Real.log x)) :
    Real.log x / (q * Real.log q) * Task571.buchstabModel (Real.log (x / (d * q)) / Real.log q)
      = (Task571.buchstabStage 8 (max 1 ((t - Real.log q / Real.log x) /
          (Real.log q / Real.log x))) / (Real.log q / Real.log x) ^ 2) *
        ((Real.log q / q) / Real.log x) := by
  have hq0 : (0 : ℝ) < q := by
    have : (0 : ℕ) < q := by omega
    exact_mod_cast this
  have hq1 : (1 : ℝ) < q := by
    have : (1 : ℕ) < q := by omega
    exact_mod_cast this
  have hlq : 0 < Real.log q := Real.log_pos hq1
  have hmax : max 1 ((t - Real.log q / Real.log x) / (Real.log q / Real.log x)) =
      (t - Real.log q / Real.log x) / (Real.log q / Real.log x) := max_eq_right hbig
  rw [hmax, ← harg]
  simp only [Task571.buchstabModel]
  have hcoe : Real.log x / (q * Real.log q) =
      1 / (Real.log q / Real.log x) ^ 2 * ((Real.log q / q) / Real.log x) := by
    have hs : Real.log q / Real.log x ≠ 0 := by positivity
    field_simp
  rw [hcoe]
  ring_nf

set_option maxHeartbeats 2000000
/-- LEAF: MMS page 11 bottom display, Buchstab prime sum: by Mertens and
partial summation the sum over primes q of buchstab of log of x over d q over
log q divided by q log q equals buchstab of u over log p one minus one over
log of x over d, u equal to log of x over d over log p one. Class MEDIUM. -/
theorem s145e_buchstab_prime_sum :
    ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ p ∈ primeTriples x,
      |s145e_leastPrimeMain x p - (cofactorModel x p - Real.log x /
            ((tripleProduct p : ℝ) * Real.log (x / tripleProduct p)))| ≤
        ε / tripleProduct p := by
  classical
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  set f : ℝ → ℝ → ℝ := fun t s => Task571.buchstabStage 8 (max 1 ((t - s) / s)) / s ^ 2 with hf
  have hfcont : ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2)
      (Set.Icc (1 / 5 : ℝ) 1 ×ˢ Set.Icc (1 / 10 : ℝ) (1 / 2)) := by
    rw [hf]
    exact s145e_kernel_continuousOn
  obtain ⟨X₁, hX₁⟩ := s145e_quadrature s145e_window_limit_uniform f hfcont (ε / 2) hε2
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_ge_atTop (max (20 / ε) 2))
  refine ⟨max X₁ (max X₂ 2), fun x hx p hp => ?_⟩
  have hx1 : 1 < x := by
    have h2 : (2 : ℝ) ≤ x :=
      le_trans (le_max_right X₂ 2) (le_trans (le_max_right X₁ (max X₂ 2)) hx)
    linarith
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hxX1 : X₁ ≤ x := (le_max_left _ _).trans hx
  have hxX2 : X₂ ≤ x := (le_max_left X₂ 2).trans ((le_max_right X₁ (max X₂ 2)).trans hx)
  have hxrpow : 20 / ε ≤ x ^ (1 / 10 : ℝ) := le_trans (le_max_left _ _) (hX₂ x hxX2)
  have hpmem : p ∈ primeTriples x := hp
  unfold primeTriples at hp
  simp only [Finset.mem_filter] at hp
  obtain ⟨-, hp1, hp2, hp3, hgt, hlt1, hlt2, hlt3⟩ := hp
  have hp1pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp1.pos
  have hp1one : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp1.one_lt
  have hp1ge2 : 2 ≤ p.1 := hp1.two_le
  have hd : 0 < tripleProduct p := tripleProduct_pos hpmem
  have hdR : (0 : ℝ) < (tripleProduct p : ℝ) := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ (tripleProduct p : ℝ) := by exact_mod_cast hd
  have h13 : (p.1 : ℝ) < (p.2.2 : ℝ) := by
    have h : p.1 < p.2.2 := lt_trans hlt1 hlt2
    exact_mod_cast h
  have hp1lt : (p.1 : ℝ) < x ^ (1 / 4 : ℝ) := lt_trans h13 hlt3
  have hld : Real.log (tripleProduct p : ℝ) + Real.log (p.1 : ℝ) ≤ Real.log x := by
    have h := (s145r_triple_logs hx1 hpmem).2
    rwa [Real.log_mul hdR.ne' hp1pos.ne'] at h
  set A : ℝ := Real.log (p.1 : ℝ) / Real.log x with hA
  set T : ℝ := Real.log (x / (tripleProduct p : ℝ)) / Real.log x with hT
  have hAlog : A * Real.log x = Real.log (p.1 : ℝ) := by
    rw [hA]; field_simp
  have hTlog : T * Real.log x = Real.log (x / (tripleProduct p : ℝ)) := by
    rw [hT]; field_simp
  have hA10 : 1 / 10 ≤ A := by
    rw [hA, le_div_iff₀ hlx]
    have h := Real.log_lt_log (Real.rpow_pos_of_pos hx0 _) hgt
    rw [Real.log_rpow hx0] at h
    linarith
  have hAle : A ≤ 1 / 4 := by
    rw [hA, div_le_iff₀ hlx]
    have h := Real.log_lt_log hp1pos hp1lt
    rw [Real.log_rpow hx0] at h
    linarith
  have hTle : T ≤ 1 := by
    rw [hT, div_le_one hlx]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hdR]
    nlinarith [hd1, hx0]
  have hAT : A ≤ T := by
    rw [hA, hT, div_le_div_iff_of_pos_right hlx]
    rw [Real.log_div hx0.ne' hdR.ne']
    linarith
  set W : ℕ := ⌊Real.sqrt (x / (tripleProduct p : ℝ))⌋₊ with hWdef
  have hWiff : ∀ q : ℕ, q ≤ W ↔ (tripleProduct p : ℝ) * q * q ≤ x := by
    intro q
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hxd : (0 : ℝ) ≤ x / (tripleProduct p : ℝ) := by positivity
    rw [hWdef, Nat.le_floor_iff (Real.sqrt_nonneg _), Real.le_sqrt hq0 hxd]
    constructor
    · intro h2
      rw [le_div_iff₀ hdR] at h2
      nlinarith
    · intro h2
      rw [le_div_iff₀ hdR]
      nlinarith
  have hxpowA : x ^ A = (p.1 : ℝ) := by
    rw [hA, Real.rpow_def_of_pos hx0]
    have h1 : Real.log x * (Real.log (p.1 : ℝ) / Real.log x) = Real.log (p.1 : ℝ) := by
      field_simp
    rw [h1, Real.exp_log hp1pos]
  have hxpowT : x ^ (T / 2) = Real.sqrt (x / (tripleProduct p : ℝ)) := by
    rw [hT, Real.rpow_def_of_pos hx0, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
    have h1 : Real.log x * (Real.log (x / (tripleProduct p : ℝ)) / Real.log x / 2) =
        Real.log (x / (tripleProduct p : ℝ)) * (1 / 2) := by
      field_simp
    rw [h1]
  set g : ℕ → ℝ := fun q => Task571.buchstabStage 8 (max 1 ((T - Real.log q / Real.log x) /
    (Real.log q / Real.log x))) / (Real.log q / Real.log x) ^ 2 *
    ((Real.log q / q) / Real.log x) with hg
  by_cases hbig : 2 * A ≤ T
  · -- the main case: the quadrature, the identity and one extra prime
    have hp1sq : (p.1 : ℝ) ^ 2 ≤ x / (tripleProduct p : ℝ) := by
      have h2 : 2 * Real.log (p.1 : ℝ) ≤ Real.log (x / (tripleProduct p : ℝ)) := by
        nlinarith [hbig, hAlog, hTlog, hlx]
      have hlog : Real.log ((p.1 : ℝ) ^ 2) ≤ Real.log (x / (tripleProduct p : ℝ)) := by
        rw [Real.log_pow]
        linarith
      exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
    have hp1W : p.1 ≤ W := by
      apply Nat.le_floor
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact hp1sq
    have hq := hX₁ x hxX1 T A (T / 2) (by linarith only [hbig, hA10]) hTle hA10
      (by linarith only [hbig]) (by linarith only [hTle])
    have hflA : ⌊x ^ A⌋₊ = p.1 := by rw [hxpowA, Nat.floor_natCast]
    have hflT : ⌊x ^ (T / 2)⌋₊ = W := by rw [hxpowT, ← hWdef]
    rw [hflA, hflT] at hq
    have hquad : |(∑ q ∈ (Ioc p.1 W).filter Nat.Prime, g q) - (∫ s in A..(T / 2), f T s)| ≤ ε / 2 := by
      simpa only [hg, hf] using hq
    have hid : (∫ s in A..(T / 2), f T s) =
        Task571.buchstabModel (T / A) / A - 1 / T := by
      have hcongr : (∫ s in A..(T / 2), f T s) =
          ∫ s in A..(T / 2), Task571.buchstabModel ((T - s) / s) / s ^ 2 := by
        apply intervalIntegral.integral_congr
        intro s hs
        have hle2 : A ≤ T / 2 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
          linarith only [hbig]
        rw [Set.uIcc_of_le hle2] at hs
        have hs0 : (0 : ℝ) < s := by linarith [hs.1, hA10]
        have hmax : max 1 ((T - s) / s) = (T - s) / s := by
          rw [max_eq_right]
          rw [le_div_iff₀ hs0]
          linarith [hs.2]
        simp only [hf, hmax, Task571.buchstabModel]
      exact hcongr.trans (s145e_buchstab_identity A T hA10 hbig hTle)
    have hIoc : (Ioc (p.1 - 1) W).filter Nat.Prime
        = insert p.1 ((Ioc p.1 W).filter Nat.Prime) := by
      ext q
      simp only [mem_filter, mem_insert]
      constructor
      · intro h
        obtain ⟨hqI, hqp⟩ := h
        obtain ⟨h1, h2⟩ := mem_Ioc.mp hqI
        rcases eq_or_lt_of_le (by omega : p.1 ≤ q) with he | hl
        · exact Or.inl he.symm
        · exact Or.inr ⟨mem_Ioc.mpr ⟨hl, h2⟩, hqp⟩
      · intro h
        rcases h with he | h
        · subst he
          exact ⟨mem_Ioc.mpr ⟨by omega, hp1W⟩, hp1⟩
        · obtain ⟨hqI, hqp⟩ := h
          obtain ⟨h1, h2⟩ := mem_Ioc.mp hqI
          exact ⟨mem_Ioc.mpr ⟨by omega, h2⟩, hqp⟩
    have hterm : ∀ q ∈ (Ioc (p.1 - 1) W).filter Nat.Prime,
        Real.log x / ((tripleProduct p : ℝ) * q * Real.log q) *
            Task571.buchstabModel (Real.log (x / ((tripleProduct p : ℝ) * q)) / Real.log q)
          = g q / (tripleProduct p : ℝ) := by
      intro q hq
      obtain ⟨hqI, hqp⟩ := mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := mem_Ioc.mp hqI
      have hq2' : 2 ≤ q := by omega
      have hqone : (1 : ℝ) < q := by
        have : (1 : ℕ) < q := by omega
        exact_mod_cast this
      have hdq : (tripleProduct p : ℝ) * q * q ≤ x := (hWiff q).mp hq2
      have harg : (T - Real.log q / Real.log x) / (Real.log q / Real.log x) =
          Real.log (x / ((tripleProduct p : ℝ) * q)) / Real.log q := by
        have h1 : Real.log (x / ((tripleProduct p : ℝ) * q)) =
            Real.log (x / (tripleProduct p : ℝ)) - Real.log q := by
          rw [show x / ((tripleProduct p : ℝ) * q) = (x / (tripleProduct p : ℝ)) / q by
            field_simp]
          rw [Real.log_div (by positivity) (by positivity)]
        rw [h1, hT]
        field_simp
      have hbig1 : 1 ≤ (T - Real.log q / Real.log x) / (Real.log q / Real.log x) := by
        rw [harg, le_div_iff₀ (Real.log_pos hqone)]
        have hle : (q : ℝ) ≤ x / ((tripleProduct p : ℝ) * q) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        have h := Real.log_le_log (by positivity) hle
        linarith
      have hstep := s145e_term_eq (x := x) (d := (tripleProduct p : ℝ)) (t := T) hlx hdR
        hq2' harg hbig1
      simp only [hg]
      rw [← hstep]
      have hq0 : (0 : ℝ) < q := by linarith
      have hlq : 0 < Real.log q := Real.log_pos hqone
      field_simp
    have hsum2 : s145e_leastPrimeMain x p =
        (g p.1 + ∑ q ∈ (Ioc p.1 W).filter Nat.Prime, g q) / (tripleProduct p : ℝ) := by
      rw [s145e_leastPrimeMain, s145e_sum_reindex hx1 hd hp1ge2 hWiff]
      rw [show (∑ q ∈ (Ioc (p.1 - 1) W).filter Nat.Prime,
          Real.log x / ((tripleProduct p : ℝ) * q * Real.log q) *
            Task571.buchstabModel (Real.log (x / ((tripleProduct p : ℝ) * q)) / Real.log q))
          = ∑ q ∈ (Ioc (p.1 - 1) W).filter Nat.Prime, g q / (tripleProduct p : ℝ) from
        Finset.sum_congr rfl hterm]
      rw [hIoc, sum_insert (by simp), ← Finset.sum_div, ← add_div]
    have hgp1 : |g p.1| ≤ 10 / (p.1 : ℝ) := by
      have hval : g p.1 = Task571.buchstabStage 8 (max 1 ((T - Real.log (p.1 : ℝ) / Real.log x) /
          (Real.log (p.1 : ℝ) / Real.log x))) / (Real.log (p.1 : ℝ) / Real.log x) ^ 2 *
          ((Real.log (p.1 : ℝ) / (p.1 : ℝ)) / Real.log x) := by
        simp only [hg]
      rw [hval]
      have hS0 : 0 < Real.log (p.1 : ℝ) / Real.log x := div_pos (Real.log_pos hp1one) hlx
      have hu : 1 ≤ max 1 ((T - Real.log (p.1 : ℝ) / Real.log x) /
          (Real.log (p.1 : ℝ) / Real.log x)) := le_max_left 1 _
      have hb1 : Task571.buchstabStage 8 (max 1 ((T - Real.log (p.1 : ℝ) / Real.log x) /
          (Real.log (p.1 : ℝ) / Real.log x))) ≤ 1 := s145e_buchstabModel_le_one hu
      have hb0 : 0 ≤ Task571.buchstabStage 8 (max 1 ((T - Real.log (p.1 : ℝ) / Real.log x) /
          (Real.log (p.1 : ℝ) / Real.log x))) := Task571.buchstabStage_nonneg 8 hu
      have hnon : 0 ≤ Task571.buchstabStage 8 (max 1 ((T - Real.log (p.1 : ℝ) / Real.log x) /
          (Real.log (p.1 : ℝ) / Real.log x))) / (Real.log (p.1 : ℝ) / Real.log x) ^ 2 *
          ((Real.log (p.1 : ℝ) / (p.1 : ℝ)) / Real.log x) := by
        apply mul_nonneg
        · exact div_nonneg hb0 (by positivity)
        · positivity
      rw [abs_of_nonneg hnon]
      have hstep1 : Task571.buchstabStage 8 (max 1 ((T - Real.log (p.1 : ℝ) / Real.log x) /
          (Real.log (p.1 : ℝ) / Real.log x))) / (Real.log (p.1 : ℝ) / Real.log x) ^ 2 *
          ((Real.log (p.1 : ℝ) / (p.1 : ℝ)) / Real.log x) ≤
          1 / (Real.log (p.1 : ℝ) / Real.log x) ^ 2 *
            ((Real.log (p.1 : ℝ) / (p.1 : ℝ)) / Real.log x) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_right hb1 (by positivity)
      have hstep2 : (1 : ℝ) / (Real.log (p.1 : ℝ) / Real.log x) ^ 2 *
          ((Real.log (p.1 : ℝ) / (p.1 : ℝ)) / Real.log x) =
          1 / ((Real.log (p.1 : ℝ) / Real.log x) * (p.1 : ℝ)) := by
        field_simp
      have hstep3 : (1 : ℝ) / ((Real.log (p.1 : ℝ) / Real.log x) * (p.1 : ℝ)) =
          Real.log x / Real.log (p.1 : ℝ) / (p.1 : ℝ) := by
        field_simp
      have hratio : Real.log x / Real.log (p.1 : ℝ) ≤ 10 := by
        rw [div_le_iff₀ (Real.log_pos hp1one)]
        have h := hA10
        rw [hA, le_div_iff₀ hlx] at h
        linarith
      calc Task571.buchstabStage 8 (max 1 ((T - Real.log (p.1 : ℝ) / Real.log x) /
            (Real.log (p.1 : ℝ) / Real.log x))) / (Real.log (p.1 : ℝ) / Real.log x) ^ 2 *
            ((Real.log (p.1 : ℝ) / (p.1 : ℝ)) / Real.log x)
          ≤ 1 / (Real.log (p.1 : ℝ) / Real.log x) ^ 2 *
            ((Real.log (p.1 : ℝ) / (p.1 : ℝ)) / Real.log x) := hstep1
        _ = 1 / ((Real.log (p.1 : ℝ) / Real.log x) * (p.1 : ℝ)) := hstep2
        _ = Real.log x / Real.log (p.1 : ℝ) / (p.1 : ℝ) := hstep3
        _ ≤ 10 / (p.1 : ℝ) := div_le_div_of_nonneg_right hratio hp1pos.le
    have hgp1' : |g p.1| ≤ ε / 2 := by
      refine hgp1.trans ?_
      have h1 : (20 : ℝ) / ε < (p.1 : ℝ) := lt_of_le_of_lt hxrpow hgt
      have h2 : 20 < ε * (p.1 : ℝ) := by
        have h3 := (div_lt_iff₀ hε).mp h1
        linarith
      rw [div_le_iff₀ hp1pos]
      nlinarith
    have hmodel : cofactorModel x p - Real.log x /
        ((tripleProduct p : ℝ) * Real.log (x / tripleProduct p)) =
        (Task571.buchstabModel (T / A) / A - 1 / T) / (tripleProduct p : ℝ) := by
      have harg : Real.log (x / (tripleProduct p : ℝ)) / Real.log (p.1 : ℝ) = T / A := by
        rw [hT, hA]
        field_simp
      have hfirst : Real.log x / ((tripleProduct p : ℝ) * Real.log (p.1 : ℝ)) =
          (1 / A) / (tripleProduct p : ℝ) := by
        rw [hA]
        field_simp
      have hlast : Real.log x / ((tripleProduct p : ℝ) *
          Real.log (x / (tripleProduct p : ℝ))) = (1 / T) / (tripleProduct p : ℝ) := by
        rw [hT]
        field_simp
      rw [cofactorModel, harg, hfirst, hlast]
      ring
    have hkey : |(g p.1 + ∑ q ∈ (Ioc p.1 W).filter Nat.Prime, g q) -
        (Task571.buchstabModel (T / A) / A - 1 / T)| ≤ ε := by
      have hb : |(∑ q ∈ (Ioc p.1 W).filter Nat.Prime, g q) -
          (Task571.buchstabModel (T / A) / A - 1 / T)| ≤ ε / 2 := by
        have e1 := hquad
        rw [hid] at e1
        exact e1
      have e : (g p.1 + ∑ q ∈ (Ioc p.1 W).filter Nat.Prime, g q) -
          (Task571.buchstabModel (T / A) / A - 1 / T) =
          g p.1 + ((∑ q ∈ (Ioc p.1 W).filter Nat.Prime, g q) -
            (Task571.buchstabModel (T / A) / A - 1 / T)) := by ring
      rw [e]
      calc |g p.1 + ((∑ q ∈ (Ioc p.1 W).filter Nat.Prime, g q) -
            (Task571.buchstabModel (T / A) / A - 1 / T))|
          ≤ |g p.1| + |(∑ q ∈ (Ioc p.1 W).filter Nat.Prime, g q) -
            (Task571.buchstabModel (T / A) / A - 1 / T)| := abs_add_le _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add hgp1' hb
        _ = ε := by ring
    rw [hsum2, hmodel, div_sub_div_same, abs_div, abs_of_pos hdR]
    exact div_le_div_of_nonneg_right hkey hdR.le
  · -- the empty case: no least prime fits, and the model vanishes
    have hTA : T / A ≤ 2 := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < A)]
      linarith
    have hTA1 : 1 ≤ T / A := by
      rw [le_div_iff₀ (by linarith : (0:ℝ) < A)]
      linarith
    have hL0 : s145e_leastPrimeMain x p = 0 := by
      rw [s145e_leastPrimeMain]
      have hempty : (range (⌊x⌋₊ + 1)).filter
          (fun q : ℕ => q.Prime ∧ p.1 ≤ q ∧ (tripleProduct p : ℝ) * q * q ≤ x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro q hq
        rintro ⟨hqp, hqge, hqd⟩
        exfalso
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (le_trans hp1ge2 hqge : 2 ≤ q)
        have hqge' : (p.1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqge
        have hsq : (q : ℝ) ^ 2 ≤ x / (tripleProduct p : ℝ) := by
          rw [le_div_iff₀ hdR]
          nlinarith
        have h1 : (q : ℝ) ≤ Real.sqrt (x / (tripleProduct p : ℝ)) := by
          rw [Real.le_sqrt (by positivity) (by positivity)]
          exact hsq
        have hp1sqx : x / (tripleProduct p : ℝ) < (p.1 : ℝ) ^ 2 := by
          have h3 : Real.log (x / (tripleProduct p : ℝ)) < Real.log ((p.1 : ℝ) ^ 2) := by
            rw [Real.log_pow]
            nlinarith [hbig, hAlog, hTlog, hlx]
          have h4 := Real.exp_lt_exp.mpr h3
          rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at h4
        have h2 : Real.sqrt (x / (tripleProduct p : ℝ)) < (p.1 : ℝ) := by
          have h4 := Real.sqrt_lt_sqrt (by positivity : (0:ℝ) ≤ x / (tripleProduct p : ℝ)) hp1sqx
          rwa [Real.sqrt_sq (by positivity : (0:ℝ) ≤ (p.1 : ℝ))] at h4
        linarith
      rw [hempty, Finset.sum_empty]
    have hC0 : cofactorModel x p - Real.log x /
        ((tripleProduct p : ℝ) * Real.log (x / (tripleProduct p))) = 0 := by
      have harg : Real.log (x / (tripleProduct p : ℝ)) / Real.log (p.1 : ℝ) = T / A := by
        rw [hT, hA]
        field_simp
      have hfirst : Real.log x / ((tripleProduct p : ℝ) * Real.log (p.1 : ℝ)) =
          (1 / A) / (tripleProduct p : ℝ) := by
        rw [hA]
        field_simp
      have hlast : Real.log x / ((tripleProduct p : ℝ) *
          Real.log (x / (tripleProduct p : ℝ))) = (1 / T) / (tripleProduct p : ℝ) := by
        rw [hT]
        field_simp
      have hbm : Task571.buchstabModel (T / A) = 1 / (T / A) :=
        Task571.buchstabStage_initial 8 hTA
      rw [cofactorModel, harg, hfirst, hlast, hbm, one_div_div]
      field_simp
      rw [hA]
      have hl1 : Real.log (p.1 : ℝ) ≠ 0 := (Real.log_pos hp1one).ne'
      field_simp
      ring
    rw [hL0, hC0]
    simpa using div_nonneg hε.le hdR.le

/-- s145r_compositeCofactor_count from the two leaves. Glue proved. -/
theorem s145r_compositeCofactor_count_of_s145e_leaves (hPNT : s145r_PNTHyp) :
    ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ p ∈ primeTriples x,
      ∀ a b : ℝ, x ≤ a → a ≤ b → b ≤ x + Task379.referenceLength x →
      |Real.log x * (∑ n ∈ ints x (x + Task379.referenceLength x),
          if tripleProduct p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b then
            (if (n / tripleProduct p).Prime then 0 else
              Task361.roughIndicator (n / tripleProduct p) p.1) else 0) -
          (b - a) * (cofactorModel x p - Real.log x /
            ((tripleProduct p : ℝ) * Real.log (x / tripleProduct p)))| ≤
        ε * Task379.referenceLength x / tripleProduct p := by
  intro ε hε
  obtain ⟨X₁, h₁⟩ := s145e_leastPrime_count hPNT (ε / 2) (by linarith)
  obtain ⟨X₂, h₂⟩ := s145e_buchstab_prime_sum (ε / 2) (by linarith)
  refine ⟨max (max X₁ X₂) 2, fun x hx p hp a b ha hab hb => ?_⟩
  have hx1 : 1 < x := by linarith [le_max_right (max X₁ X₂) 2]
  have hx' : max X₁ X₂ ≤ x := (le_max_left _ _).trans hx
  rw [s145e_composite_leastPrime_eq hx1 hp a b]
  have e1 := h₁ x ((le_max_left _ _).trans hx') p hp a b ha hab hb
  have e2 := h₂ x ((le_max_right _ _).trans hx') p hp
  set C := ∑ n ∈ ints x (x + Task379.referenceLength x),
          if tripleProduct p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b then
            (if (n / tripleProduct p).Prime then 0 else
              if (p.1 : ℝ) ≤ ((n / tripleProduct p).minFac : ℝ) then
                Task361.roughIndicator (n / tripleProduct p / (n / tripleProduct p).minFac)
                  (n / tripleProduct p).minFac else 0) else 0
  set M := s145e_leastPrimeMain x p
  set T := cofactorModel x p - Real.log x /
            ((tripleProduct p : ℝ) * Real.log (x / tripleProduct p))
  set L := Task379.referenceLength x
  have hd : (0:ℝ) < tripleProduct p := by exact_mod_cast tripleProduct_pos hp
  have hba : 0 ≤ b - a := by linarith
  have hbaL : b - a ≤ L := by linarith
  have hsplit : Real.log x * C - (b - a) * T =
      (Real.log x * C - (b - a) * M) + (b - a) * (M - T) := by ring
  rw [hsplit]
  have h2 : |(b - a) * (M - T)| ≤ ε / 2 * L / tripleProduct p := by
    rw [abs_mul, abs_of_nonneg hba]
    have hε2 : 0 ≤ ε / 2 / tripleProduct p := by positivity
    calc (b - a) * |M - T| ≤ L * (ε / 2 / tripleProduct p) :=
          mul_le_mul hbaL e2 (abs_nonneg _) (hba.trans hbaL)
      _ = ε / 2 * L / tripleProduct p := by ring
  have hh := abs_add_le (Real.log x * C - (b - a) * M) ((b - a) * (M - T))
  have he : ε / 2 * L / tripleProduct p + ε / 2 * L / tripleProduct p =
      ε * L / tripleProduct p := by ring
  linarith

end LeanLab.Ternary.MMS.Task581.Feed1122
