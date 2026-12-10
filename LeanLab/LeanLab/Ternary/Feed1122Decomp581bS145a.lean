/-
Split of roughCount_of_shortIntervalPNT, MMS arXiv 1610.02017v2 page 11 bottom
display, first Buchstab step on the rough cofactor. AI wrote the Lean code.
Binary Goldbach is open.
-/
import LeanLab.Ternary.Feed1122Decomp581b

namespace LeanLab.Ternary.MMS.Task581.Feed1122
open Finset MeasureTheory

/-- Membership in ints by the real bounds. Derived. -/
theorem s145r_mem_ints {u v : ℝ} (hv : 0 ≤ v) (m : ℕ) :
    m ∈ ints u v ↔ u ≤ m ∧ (m : ℝ) ≤ v := by
  unfold ints
  rw [mem_Icc, Nat.ceil_le, Nat.le_floor_iff hv]

/-- Logarithmic size of the triple product. -/
theorem s145r_triple_logs {x : ℝ} (hx : 1 < x) {p : ℕ × ℕ × ℕ} (hp : p ∈ primeTriples x) :
    Real.log (tripleProduct p : ℝ) ≤ 3 / 4 * Real.log x ∧
      Real.log ((tripleProduct p : ℝ) * p.1) ≤ Real.log x := by
  classical
  have h := (mem_filter.mp hp).2
  obtain ⟨h1, h12, h23, h3⟩ := primeTriple_log_coordinates hx hp
  have hlx : 0 < Real.log x := Real.log_pos hx
  have h₁ : (0 : ℝ) < p.1 := by exact_mod_cast h.1.pos
  have h₂ : (0 : ℝ) < p.2.1 := by exact_mod_cast h.2.1.pos
  have h₃ : (0 : ℝ) < p.2.2 := by exact_mod_cast h.2.2.1.pos
  have hpLog : Real.log (tripleProduct p : ℝ) =
      Real.log p.1 + Real.log p.2.1 + Real.log p.2.2 := by
    simp only [tripleProduct, Nat.cast_mul]
    rw [Real.log_mul (mul_ne_zero h₁.ne' h₂.ne') h₃.ne', Real.log_mul h₁.ne' h₂.ne']
  have hd : (0:ℝ) < tripleProduct p := by exact_mod_cast tripleProduct_pos hp
  rw [div_le_div_iff_of_pos_right hlx] at h12 h23
  rw [div_le_iff₀ hlx] at h3
  rw [Real.log_mul hd.ne' h₁.ne', hpLog]
  constructor <;> linarith


/-- Reindexing n equal to d m in the prime cofactor count. Derived,
MMS page 11 equation 5.1. -/
theorem s145r_prime_count_eq {x : ℝ} (hx : 1 < x) {p : ℕ × ℕ × ℕ} (hp : p ∈ primeTriples x)
    (a b : ℝ) (ha : x ≤ a) :
    (∑ n ∈ ints x (x + Task379.referenceLength x),
        if tripleProduct p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b then
          (if (n / tripleProduct p).Prime then
            Task361.roughIndicator (n / tripleProduct p) p.1 else 0) else 0) =
      (((ints (x / tripleProduct p) ((x + Task379.referenceLength x) / tripleProduct p)).filter
          (fun m : ℕ => m.Prime ∧ a < (tripleProduct p : ℝ) * m ∧
            (tripleProduct p : ℝ) * m < b)).card : ℝ) := by
  classical
  set d := tripleProduct p with hd_def
  have hdpos : 0 < d := tripleProduct_pos hp
  have hd : (0:ℝ) < d := by exact_mod_cast hdpos
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Task379.referenceLength x := by
    unfold Task379.referenceLength; positivity
  have hdp : (d : ℝ) * p.1 ≤ x := by
    have := (s145r_triple_logs hx hp).2
    have hp1 : (0:ℝ) < p.1 := by exact_mod_cast ((mem_filter.mp hp).2.1.pos)
    exact (Real.log_le_log_iff (by positivity) hx0).mp this
  have hmem : ∀ m : ℕ, m ∈ ints (x / d) ((x + Task379.referenceLength x) / d) ↔
      d * m ∈ ints x (x + Task379.referenceLength x) := by
    intro m
    rw [s145r_mem_ints (by positivity), s145r_mem_ints (by positivity), div_le_iff₀ hd,
      le_div_iff₀ hd]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [Finset.card_filter, Nat.cast_sum]
  symm
  refine Finset.sum_bij_ne_zero (fun m _ _ => d * m) ?_ ?_ ?_ ?_
  · intro m hm _
    exact (hmem m).mp hm
  · intro m₁ _ _ m₂ _ _ h
    exact Nat.eq_of_mul_eq_mul_left hdpos h
  · intro n hn hne
    have hdn : d ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b := by
      by_contra hc; exact hne (if_neg hc)
    obtain ⟨k, rfl⟩ := hdn.1
    refine ⟨k, (hmem k).mpr hn, ?_, rfl⟩
    have hk : (d * k) / d = k := Nat.mul_div_cancel_left k hdpos
    rw [hk] at hne
    have hkp : k.Prime := by
      by_contra hc; exact hne (by simp [hdn.1, hc])
    push_cast at hdn
    simp [hkp, hdn.2]
  · intro m hm _
    have hk : (d * m) / d = m := Nat.mul_div_cancel_left m hdpos
    rw [hk]
    have hxm : x ≤ (d : ℝ) * m := by
      have := (s145r_mem_ints (by positivity) _).mp ((hmem m).mp hm)
      push_cast at this; exact this.1
    by_cases hpm : m.Prime ∧ a < (d : ℝ) * m ∧ (d : ℝ) * m < b
    · have hp1m : (p.1 : ℝ) ≤ m := by
        by_contra hc
        push Not at hc
        have : (d : ℝ) * m < d * p.1 := mul_lt_mul_of_pos_left hc hd
        linarith
      rw [if_pos hpm, if_pos ⟨dvd_mul_right d m, by push_cast; exact hpm.2⟩, if_pos hpm.1,
        Task361.roughIndicator_prime hpm.1 hp1m]
      simp
    · rw [if_neg hpm]
      by_cases hq : a < (d : ℝ) * m ∧ (d : ℝ) * m < b
      · have : ¬ m.Prime := fun h => hpm ⟨h, hq⟩
        simp [this]
      · push_cast
        rw [if_neg (fun h => hq h.2)]


/-- The cited short interval prime number theorem at every rescaled scale, the
hypothesis of roughCount_of_shortIntervalPNT, as a proposition. -/
def s145r_PNTHyp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ d : ℕ, 1 ≤ d →
      (d : ℝ) ≤ x ^ (9 / 10 : ℝ) → ∀ a b : ℝ, x ≤ a → a ≤ b →
      b ≤ x + Task379.referenceLength x →
      |Real.log (x / d) * (((ints (x / d) ((x + Task379.referenceLength x) / d)).filter
          (fun m : ℕ => m.Prime ∧ a < (d : ℝ) * m ∧ (d : ℝ) * m < b)).card : ℝ) -
          (b - a) / d| ≤ ε * Task379.referenceLength x / d

/-- MMS page 11 bottom display, first Buchstab step, the prime cofactors.
PROVED from the hypothesis: reindex n equal to d m, a prime cofactor is at
least p one, and log x over log of x over d is at most four. -/
theorem s145r_primeCofactor_count (hPNT : s145r_PNTHyp) :
    ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ p ∈ primeTriples x,
      ∀ a b : ℝ, x ≤ a → a ≤ b → b ≤ x + Task379.referenceLength x →
      |Real.log x * (∑ n ∈ ints x (x + Task379.referenceLength x),
          if tripleProduct p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b then
            (if (n / tripleProduct p).Prime then
              Task361.roughIndicator (n / tripleProduct p) p.1 else 0) else 0) -
          (b - a) * (Real.log x /
            ((tripleProduct p : ℝ) * Real.log (x / tripleProduct p)))| ≤
        ε * Task379.referenceLength x / tripleProduct p := by
  intro ε hε
  obtain ⟨X, hX⟩ := hPNT (ε / 4) (by linarith)
  refine ⟨max X 2, fun x hx p hp a b ha hab hb => ?_⟩
  have hx1 : 1 < x := by linarith [le_max_right X 2]
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hdpos : 0 < tripleProduct p := tripleProduct_pos hp
  have hd : (0:ℝ) < tripleProduct p := by exact_mod_cast hdpos
  have hlogd := (s145r_triple_logs hx1 hp).1
  have hd910 : (tripleProduct p : ℝ) ≤ x ^ (9 / 10 : ℝ) := by
    apply (Real.log_le_log_iff hd (Real.rpow_pos_of_pos hx0 _)).mp
    rw [Real.log_rpow hx0]; linarith
  have h := hX x ((le_max_left _ _).trans hx) (tripleProduct p) hdpos hd910 a b ha hab hb
  rw [s145r_prime_count_eq hx1 hp a b ha]
  set N := (((ints (x / tripleProduct p) ((x + Task379.referenceLength x) / tripleProduct p)).filter
          (fun m : ℕ => m.Prime ∧ a < (tripleProduct p : ℝ) * m ∧
            (tripleProduct p : ℝ) * m < b)).card : ℝ)
  have hlxd : Real.log (x / tripleProduct p) = Real.log x - Real.log (tripleProduct p) :=
    Real.log_div hx0.ne' hd.ne'
  have hlq : Real.log x / 4 ≤ Real.log (x / tripleProduct p) := by rw [hlxd]; linarith
  have hlq0 : 0 < Real.log (x / tripleProduct p) := by linarith
  set r := Real.log x / Real.log (x / tripleProduct p) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr4 : r ≤ 4 := by rw [hr, div_le_iff₀ hlq0]; linarith
  have heq : Real.log x * N - (b - a) * (Real.log x /
      ((tripleProduct p : ℝ) * Real.log (x / tripleProduct p))) =
      r * (Real.log (x / tripleProduct p) * N - (b - a) / tripleProduct p) := by
    rw [hr]; field_simp
  rw [heq, abs_mul, abs_of_nonneg hr0]
  have hL : 0 ≤ ε / 4 * Task379.referenceLength x / tripleProduct p := by
    unfold Task379.referenceLength; positivity
  calc r * |Real.log (x / tripleProduct p) * N - (b - a) / tripleProduct p|
      ≤ 4 * (ε / 4 * Task379.referenceLength x / tripleProduct p) :=
        mul_le_mul hr4 h (abs_nonneg _) (by norm_num)
    _ = ε * Task379.referenceLength x / tripleProduct p := by ring

/-- Removing the least prime factor q of m not one: m is rough at y iff y is at most q
and m over q is rough at q. Derived, MMS page 11 bottom display. -/
private theorem s145e_rough_leastPrime {m : ℕ} (hm : m ≠ 1) (y : ℝ) :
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
private theorem s145e_composite_leastPrime_eq {x : ℝ} (hx : 1 < x) {p : ℕ × ℕ × ℕ}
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

/-! ### The first Buchstab step for the least prime recursion

The counting leaf is the count of `p one` rough composites in the window. The exact
combinatorial content of the recursion is the identity proved here: such a composite
`m` is `q * r` with `q` its least prime factor and `r` a `q` rough integer at least
two, and the map `m` to `(q, r)` is a bijection. The right hand side is again the
count of a rough window, at modulus `d * q`, so the identity can be iterated; it is
stated in generic form so that it applies at every level. -/

/-- The first Buchstab step in generic form: the composite integers with least
prime factor at least `p1` in a window are the disjoint union, over the primes `q`
from `p1` up, of the `q` rough integers `r` at least two whose multiple `q * r`
falls in the window. -/
private theorem s145e_leastPrime_step_generic {d u v a b : ℝ} (hd : 0 < d) (hu : 0 < u)
    (hv : 0 ≤ v) {p1 : ℕ} (hp1 : p1.Prime) :
    ((((ints u v).filter (fun m : ℕ => ¬ m.Prime ∧ p1 ≤ m.minFac ∧
        a < d * m ∧ d * m < b)).card) : ℝ) =
      ∑ q ∈ (Finset.range (⌊v⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ p1 ≤ q),
        ((((ints (u / q) (v / q)).filter (fun r : ℕ => 2 ≤ r ∧ q ≤ r.minFac ∧
          a < (d * q) * r ∧ (d * q) * r < b)).card) : ℝ) := by
  classical
  have hvq : ∀ q : ℕ, 0 ≤ v / q := fun q => div_nonneg hv (Nat.cast_nonneg q)
  set S : Finset ℕ := (ints u v).filter (fun m : ℕ => ¬ m.Prime ∧ p1 ≤ m.minFac ∧
    a < d * m ∧ d * m < b) with hS
  set T : ℕ → Finset ℕ := fun q : ℕ => (ints (u / q) (v / q)).filter (fun r : ℕ => 2 ≤ r ∧
    q ≤ r.minFac ∧ a < (d * q) * r ∧ (d * q) * r < b) with hT
  set Q : Finset ℕ := (Finset.range (⌊v⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ p1 ≤ q) with hQ
  have hTq : ∀ q : ℕ, T q = (ints (u / q) (v / q)).filter (fun r : ℕ => 2 ≤ r ∧
      q ≤ r.minFac ∧ a < (d * q) * r ∧ (d * q) * r < b) := fun q => by rw [hT]
  have hmem : ∀ m : ℕ, m ∈ S ↔ m ∈ ints u v ∧ ¬ m.Prime ∧ p1 ≤ m.minFac ∧
      a < d * m ∧ d * m < b := by
    intro m; rw [hS, mem_filter]
  have hmin : ∀ m ∈ S, m.minFac ∈ Q := by
    intro m hm
    obtain ⟨hmints, hnp, hle, -, -⟩ := (hmem m).mp hm
    obtain ⟨hum, hmv⟩ := (s145r_mem_ints hv m).mp hmints
    have h2 : 2 ≤ m.minFac := le_trans hp1.two_le hle
    have hm1 : m ≠ 1 := by rintro rfl; rw [Nat.minFac_one] at h2; omega
    have hmpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hu hum
    have hm0 : 0 < m := by exact_mod_cast hmpos
    have : (m.minFac : ℝ) ≤ v :=
      le_trans (by exact_mod_cast Nat.minFac_le hm0) hmv
    rw [hQ, mem_filter, mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor this), Nat.minFac_prime hm1, hle⟩
  have hone : ∀ m ∈ S, (1 : ℝ) = ∑ q ∈ Q, (if m.minFac = q then (1 : ℝ) else 0) := by
    intro m hm
    have hQm := hmin m hm
    rw [Finset.sum_eq_single m.minFac]
    · simp
    · intro q _ hne
      exact if_neg (fun h => hne h.symm)
    · intro hnot
      exact absurd hQm hnot
  have hfiber : ∀ q ∈ Q, (((S.filter (fun m : ℕ => m.minFac = q)).card) : ℝ) = ((T q).card : ℝ) := by
    intro q hq
    rw [hQ, mem_filter] at hq
    obtain ⟨-, hp1q⟩ := hq
    have hqP : q.Prime := hp1q.1
    have hp1q' : p1 ≤ q := hp1q.2
    have hq2 : 2 ≤ q := hqP.two_le
    have hq0 : 0 < q := hqP.pos
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
    have hdiv : ∀ m : ℕ, m.minFac = q → q * (m / q) = m := by
      intro m hqme
      exact Nat.mul_div_cancel' (by rw [← hqme]; exact Nat.minFac_dvd m)
    have hcast : ∀ m : ℕ, m.minFac = q → ((m / q : ℕ) : ℝ) = (m : ℝ) / (q : ℝ) := by
      intro m hqme
      have h2 : ((q * (m / q) : ℕ) : ℝ) = (q : ℝ) * ((m / q : ℕ) : ℝ) := by push_cast; ring
      rw [hdiv m hqme] at h2
      rw [h2]
      field_simp
    congr 1
    refine Finset.card_bij (fun m _ => m / q) ?_ ?_ ?_
    · intro m hm
      obtain ⟨hmS, hmq⟩ := mem_filter.mp hm
      obtain ⟨hmints, hnp, hle, ha, hb⟩ := (hmem m).mp hmS
      obtain ⟨hum, hmv⟩ := (s145r_mem_ints hv m).mp hmints
      have hdvd : q ∣ m := by rw [← hmq]; exact Nat.minFac_dvd m
      have hmul : q * (m / q) = m := Nat.mul_div_cancel' hdvd
      have hcancel : ((m / q : ℕ) : ℝ) = (m : ℝ) / (q : ℝ) := hcast m hmq
      have hm0 : 0 < m := by
        have : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hu hum
        exact_mod_cast this
      have hmq0 : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm0 hdvd) hq0
      have hmq2 : 2 ≤ m / q := by
        have hmq1 : m / q ≠ 1 := by
          intro h1
          have hmq1' : m = q := by rw [← hmul, h1, mul_one]
          exact hnp (hmq1' ▸ hqP)
        omega
      have hrough : q ≤ (m / q).minFac := by
        have hmq1 : m / q ≠ 1 := by omega
        have hp : (m / q).minFac.Prime := Nat.minFac_prime hmq1
        have hstep : m / q ∣ m := ⟨q, by rw [mul_comm]; exact hmul.symm⟩
        have hdvd2 : (m / q).minFac ∣ m := (Nat.minFac_dvd (m / q)).trans hstep
        have h2 := Nat.minFac_le_of_dvd hp.two_le hdvd2
        rw [hmq] at h2
        exact h2
      have hbounds : d * (q:ℝ) * ((m / q : ℕ) : ℝ) = d * (m : ℝ) := by
        rw [hcancel]; field_simp
      rw [hTq, mem_filter]
      refine ⟨?_, hmq2, hrough, ?_, ?_⟩
      · exact (s145r_mem_ints (hvq q) (m / q)).mpr
          ⟨by rw [hcancel]; exact div_le_div_of_nonneg_right hum hqR.le,
           by rw [hcancel]; exact div_le_div_of_nonneg_right hmv hqR.le⟩
      · rw [hbounds]; exact ha
      · rw [hbounds]; exact hb
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := hdiv m₁ (mem_filter.mp hm₁).2
      have h2 := hdiv m₂ (mem_filter.mp hm₂).2
      rw [← h1, ← h2, heq]
    · intro r hr
      obtain ⟨hrints, hr2, hrq, ha, hb⟩ := by
        rw [hTq, mem_filter] at hr
        exact hr
      obtain ⟨hur, hrv⟩ := (s145r_mem_ints (hvq q) r).mp hrints
      have hur' : u ≤ ((q * r : ℕ) : ℝ) := by
        rw [div_le_iff₀ hqR] at hur
        rw [Nat.cast_mul]
        linarith
      have hrv' : ((q * r : ℕ) : ℝ) ≤ v := by
        rw [le_div_iff₀ hqR] at hrv
        rw [Nat.cast_mul]
        linarith
      have hminq : (q * r).minFac = q := s145e_minFac_mul hqP hr2 hrq
      have hnp : ¬ (q * r).Prime := by
        intro hp
        have hdvd : q ∣ q * r := dvd_mul_right q r
        have hqeq : q * r = q := (hp.dvd_iff_eq (by omega : q ≠ 1)).mp hdvd
        have hr1 : r = 1 := by
          have h2 : q * r = q * 1 := by rw [mul_one]; exact hqeq
          exact Nat.eq_of_mul_eq_mul_left hq0 h2
        omega
      have hcast2 : ((q * r : ℕ) : ℝ) = (q : ℝ) * (r : ℝ) := by push_cast; ring
      refine ⟨q * r, ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨?_, hminq⟩
        rw [hmem]
        refine ⟨(s145r_mem_ints hv (q * r)).mpr ⟨hur', hrv'⟩, hnp, ?_, ?_, ?_⟩
        · rw [hminq]; exact hp1q'
        · rw [hcast2]; ring_nf; exact ha
        · rw [hcast2]; ring_nf; exact hb
      · exact Nat.mul_div_cancel_left r hq0
  calc (((S.card : ℝ)))
      = ∑ m ∈ S, (1 : ℝ) := by rw [Finset.card_eq_sum_ones, Nat.cast_sum]; simp
    _ = ∑ m ∈ S, ∑ q ∈ Q, (if m.minFac = q then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun m hm => hone m hm)
    _ = ∑ q ∈ Q, ∑ m ∈ S, (if m.minFac = q then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ q ∈ Q, (((S.filter (fun m : ℕ => m.minFac = q)).card) : ℝ) := by
        refine Finset.sum_congr rfl (fun q _ => ?_)
        have h1 : ((S.filter (fun m : ℕ => m.minFac = q)).card : ℝ)
            = ∑ m ∈ S, ((if m.minFac = q then 1 else 0 : ℕ) : ℝ) := by
          rw [← Nat.cast_sum, ← Finset.card_filter]
        rw [h1]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        split_ifs <;> simp
    _ = ∑ q ∈ Q, ((T q).card : ℝ) := Finset.sum_congr rfl hfiber

/-- The least prime recursion on the counted window itself: the left side of
`s145e_leastPrime_count` is, exactly, the sum over the least prime `q` of the
`q` rough count at modulus `d * q` in the rescaled window. Iterating this identity
at most nine times, since every prime factor exceeds `x` to the one tenth, leaves
only prime counts, which the short interval hypothesis supplies. -/
private theorem s145e_leastPrime_recursion {x : ℝ} (hx : 1 < x) {p : ℕ × ℕ × ℕ}
    (hp : p ∈ primeTriples x) (a b : ℝ) :
    (∑ n ∈ ints x (x + Task379.referenceLength x),
        if tripleProduct p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b then
          (if (n / tripleProduct p).Prime then 0 else
            if (p.1 : ℝ) ≤ ((n / tripleProduct p).minFac : ℝ) then
              Task361.roughIndicator ((n / tripleProduct p) / (n / tripleProduct p).minFac)
                ((n / tripleProduct p).minFac) else 0) else 0) =
      ∑ q ∈ (Finset.range (⌊(x + Task379.referenceLength x) /
            (tripleProduct p : ℝ)⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ p.1 ≤ q),
          ((((ints (x / ((tripleProduct p : ℝ) * q))
            ((x + Task379.referenceLength x) / ((tripleProduct p : ℝ) * q))).filter
            (fun r : ℕ => 2 ≤ r ∧ q ≤ r.minFac ∧
              a < ((tripleProduct p : ℝ) * q) * r ∧
              ((tripleProduct p : ℝ) * q) * r < b)).card) : ℝ) := by
  classical
  have hd : (0 : ℝ) < (tripleProduct p : ℝ) := by exact_mod_cast tripleProduct_pos hp
  have hx0 : 0 < x := by linarith
  have hu : 0 < x / (tripleProduct p : ℝ) := div_pos hx0 hd
  have hv : 0 ≤ (x + Task379.referenceLength x) / (tripleProduct p : ℝ) := by
    have : 0 ≤ Task379.referenceLength x := by unfold Task379.referenceLength; positivity
    positivity
  have hp1 : p.1.Prime := (mem_filter.mp hp).2.1
  rw [s145e_leaf_count hx hp a b]
  have h := s145e_leastPrime_step_generic (d := (tripleProduct p : ℝ))
    (u := x / (tripleProduct p : ℝ))
    (v := (x + Task379.referenceLength x) / (tripleProduct p : ℝ)) (a := a) (b := b)
    hd hu hv hp1
  simpa only [div_div] using h

/-- The least prime factor of a prime is itself, so the rough test at a prime level
is the size test. -/
private theorem s145e_minFac_prime {q : ℕ} (hq : q.Prime) : q.minFac = q := by
  have hq1 : q ≠ 1 := hq.ne_one
  have hp : q.minFac.Prime := Nat.minFac_prime hq1
  refine le_antisymm (Nat.minFac_le_of_dvd hq.two_le (dvd_refl q)) ?_
  exact (hq.dvd_iff_eq hp.ne_one).mp (Nat.minFac_dvd q) |> le_of_eq

/-- The induction step of the recursion: the rough integers at least two in a
window are the primes at least `q` plus the composite ones least prime factor at
least `q`, and the latter are the sum over `q'` of the `q'` rough windows. -/
private theorem s145e_rough_split {D u v a b : ℝ} (hD : 0 < D) (hu : 0 < u) (hv : 0 ≤ v)
    {q : ℕ} (hq : q.Prime) :
    ((((ints u v).filter (fun r : ℕ => 2 ≤ r ∧ q ≤ r.minFac ∧
        a < D * r ∧ D * r < b)).card) : ℝ) =
      ((((ints u v).filter (fun r : ℕ => r.Prime ∧ q ≤ r ∧
        a < D * r ∧ D * r < b)).card) : ℝ) +
      ∑ q' ∈ (Finset.range (⌊v⌋₊ + 1)).filter (fun q' : ℕ => q'.Prime ∧ q ≤ q'),
        ((((ints (u / q') (v / q')).filter (fun r : ℕ => 2 ≤ r ∧ q' ≤ r.minFac ∧
          a < (D * q') * r ∧ (D * q') * r < b)).card) : ℝ) := by
  classical
  have hstep := s145e_leastPrime_step_generic (d := D) (u := u) (v := v) (a := a) (b := b) hD hu hv hq
  have hq2 : 2 ≤ q := hq.two_le
  have hsplit : (ints u v).filter (fun r : ℕ => 2 ≤ r ∧ q ≤ r.minFac ∧ a < D * r ∧ D * r < b)
      = ((ints u v).filter (fun r : ℕ => r.Prime ∧ q ≤ r ∧ a < D * r ∧ D * r < b)) ∪
        ((ints u v).filter (fun r : ℕ => ¬ r.Prime ∧ q ≤ r.minFac ∧
          a < D * r ∧ D * r < b)) := by
    ext r
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hr, h2, hqr, ha, hb⟩
      by_cases hp : r.Prime
      · exact Or.inl ⟨hr, hp, le_trans hqr (Nat.minFac_le (by omega)), ha, hb⟩
      · exact Or.inr ⟨hr, hp, hqr, ha, hb⟩
    · rintro (⟨hr, hp, hqr, ha, hb⟩ | ⟨hr, hnp, hqr, ha, hb⟩)
      · exact ⟨hr, hp.two_le, by rw [s145e_minFac_prime hp]; exact hqr, ha, hb⟩
      · have hr0 : 0 < r := by
          have h1 : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le hu ((s145r_mem_ints hv r).mp hr).1
          exact_mod_cast h1
        have hne1 : r ≠ 1 := by
          intro h1; rw [h1, Nat.minFac_one] at hqr; omega
        exact ⟨hr, by omega, hqr, ha, hb⟩
  have hdisj : Disjoint ((ints u v).filter (fun r : ℕ => r.Prime ∧ q ≤ r ∧
        a < D * r ∧ D * r < b))
      ((ints u v).filter (fun r : ℕ => ¬ r.Prime ∧ q ≤ r.minFac ∧
        a < D * r ∧ D * r < b)) := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    exact (mem_filter.mp hr').2.1 (mem_filter.mp hr).2.1
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Nat.cast_add, hstep]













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
private theorem s145e_buchstab_prime_sum :
    ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ p ∈ primeTriples x,
      |(∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ p.1 ≤ q ∧ (tripleProduct p : ℝ) * q * q ≤ x), Real.log x / ((tripleProduct p : ℝ) * q * Real.log q) * Task571.buchstabModel (Real.log (x / ((tripleProduct p : ℝ) * q)) / Real.log q)) - (cofactorModel x p - Real.log x /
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
    have hsum2 : (∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ p.1 ≤ q ∧ (tripleProduct p : ℝ) * q * q ≤ x), Real.log x / ((tripleProduct p : ℝ) * q * Real.log q) * Task571.buchstabModel (Real.log (x / ((tripleProduct p : ℝ) * q)) / Real.log q)) =
        (g p.1 + ∑ q ∈ (Ioc p.1 W).filter Nat.Prime, g q) / (tripleProduct p : ℝ) := by
      rw [s145e_sum_reindex hx1 hd hp1ge2 hWiff]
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
    have hL0 : (∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ p.1 ≤ q ∧ (tripleProduct p : ℝ) * q * q ≤ x), Real.log x / ((tripleProduct p : ℝ) * q * Real.log q) * Task571.buchstabModel (Real.log (x / ((tripleProduct p : ℝ) * q)) / Real.log q)) = 0 := by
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

/-- The prime part of a level. From the cited short interval prime number theorem
at modulus `D`, the number of primes of the rescaled window above the level `z`,
multiplied by `log x`, is the prime density `log x` over `D log (x / D)` of the
level model, uniformly in the modulus and in the level, provided the level
satisfies `D z squared` at most the window top. -/
private theorem s145e_level_prime (hPNT : s145r_PNTHyp) :
    ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ (D z : ℕ), 1 ≤ D →
      (D : ℝ) ≤ x ^ (9 / 10 : ℝ) → z.Prime →
      (D : ℝ) * z * z ≤ x + Task379.referenceLength x →
      ∀ a b : ℝ, x ≤ a → a ≤ b → b ≤ x + Task379.referenceLength x →
      |Real.log x * ((((ints (x / (D : ℝ))
            ((x + Task379.referenceLength x) / (D : ℝ))).filter
          (fun r : ℕ => r.Prime ∧ z ≤ r ∧ a < (D : ℝ) * r ∧ (D : ℝ) * r < b)).card : ℝ)) -
        (b - a) * (Real.log x / ((D : ℝ) * Real.log (x / (D : ℝ))))| ≤
        ε * Task379.referenceLength x / (D : ℝ) := by
  intro ε hε
  have hε20 : 0 < ε / 20 := by linarith
  obtain ⟨X, hX⟩ := hPNT (ε / 20) hε20
  refine ⟨max X 4, fun x hx D z hD hDx hz hDzz a b ha hab hb => ?_⟩
  have hx4 : (4 : ℝ) ≤ x := le_trans (le_max_right X 4) hx
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hXx : X ≤ x := (le_max_left X 4).trans hx
  have hDpos : 0 < D := hD
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hz0 : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz.pos
  have hz2 : 2 ≤ z := hz.two_le
  have hL0 : 0 ≤ Task379.referenceLength x := by
    unfold Task379.referenceLength; positivity
  have hLx : Task379.referenceLength x ≤ x := by
    unfold Task379.referenceLength
    have h : Real.exp (-Real.sqrt (Real.log x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.sqrt_nonneg (Real.log x)])
    calc x * Real.exp (-Real.sqrt (Real.log x)) ≤ x * 1 :=
          mul_le_mul_of_nonneg_left h hx0.le
      _ = x := by ring
  have hDz : (D : ℝ) * z ≤ a := by
    have hz2R : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
    have h1 : (D : ℝ) * z * z ≤ 2 * x := by linarith
    have h2 : (D : ℝ) * z ≤ 2 * x / z := by
      rw [le_div_iff₀ hz0]; linarith
    have h3 : 2 * x / z ≤ x := by
      rw [div_le_iff₀ hz0]; nlinarith
    linarith
  have hfilt : (ints (x / (D : ℝ)) ((x + Task379.referenceLength x) / (D : ℝ))).filter
        (fun r : ℕ => r.Prime ∧ z ≤ r ∧ a < (D : ℝ) * r ∧ (D : ℝ) * r < b)
      = (ints (x / (D : ℝ)) ((x + Task379.referenceLength x) / (D : ℝ))).filter
        (fun r : ℕ => r.Prime ∧ a < (D : ℝ) * r ∧ (D : ℝ) * r < b) := by
    apply Finset.filter_congr
    intro r _
    constructor
    · intro h; exact ⟨h.1, h.2.2.1, h.2.2.2⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ?_, h2, h3⟩
      by_contra hlt
      push_neg at hlt
      have hzr : (r : ℝ) < (z : ℝ) := by exact_mod_cast hlt
      have : (D : ℝ) * r < (D : ℝ) * z := by nlinarith
      linarith
  rw [hfilt]
  have hN := hX x hXx D hD hDx a b ha hab hb
  set N : ℝ := (((ints (x / (D : ℝ))
      ((x + Task379.referenceLength x) / (D : ℝ))).filter
      (fun r : ℕ => r.Prime ∧ a < (D : ℝ) * r ∧ (D : ℝ) * r < b)).card : ℝ) with hNdef
  have hlD : Real.log (D : ℝ) ≤ 9 / 10 * Real.log x := by
    rw [Real.rpow_def_of_pos hx0] at hDx
    have h := Real.log_le_log hDR hDx
    rw [Real.log_exp, mul_comm] at h
    exact h
  have hlq : Real.log x / 10 ≤ Real.log (x / (D : ℝ)) := by
    rw [Real.log_div hx0.ne' hDR.ne']; linarith
  have hlq0 : 0 < Real.log (x / (D : ℝ)) := by linarith
  set r := Real.log x / Real.log (x / (D : ℝ)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr10 : r ≤ 10 := by
    rw [hr, div_le_iff₀ hlq0]; linarith
  have heq : Real.log x * N - (b - a) * (Real.log x / ((D : ℝ) * Real.log (x / (D : ℝ)))) =
      r * (Real.log (x / (D : ℝ)) * N - (b - a) / (D : ℝ)) := by
    rw [hr]; field_simp
  rw [heq, abs_mul, abs_of_nonneg hr0]
  calc r * |Real.log (x / (D : ℝ)) * N - (b - a) / (D : ℝ)|
      ≤ 10 * (ε / 20 * Task379.referenceLength x / (D : ℝ)) :=
        mul_le_mul hr10 hN (abs_nonneg _) (by norm_num)
    _ ≤ ε * Task379.referenceLength x / (D : ℝ) := by
        have h1 : 0 < Task379.referenceLength x / (D : ℝ) := by
          apply div_pos _ hDR
          unfold Task379.referenceLength; positivity
        have e1 : 10 * (ε / 20 * Task379.referenceLength x / (D : ℝ)) =
            ε / 2 * (Task379.referenceLength x / (D : ℝ)) := by ring
        have e2 : ε / 2 * (Task379.referenceLength x / (D : ℝ)) ≤
            ε * (Task379.referenceLength x / (D : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ h1.le
          linarith
        have e3 : ε * (Task379.referenceLength x / (D : ℝ)) =
            ε * Task379.referenceLength x / (D : ℝ) := by ring
        rw [e1]
        linarith [e2, e3.le, e3.ge]

/-- The prime mass of an exponent window: the sum of the reciprocals of the primes
between `y` and `W` is at most seventeen as long as `log y` is at least a tenth of
`log x` and `log W` at most `log x`. Partial summation on the Mertens block bound
`s145e_block_error`. This is the convergence factor of the bounded depth recursion:
the weight `17` per level dominates `sum 1 / q` over the primes of the level. -/
private theorem s145e_prime_mass {x : ℝ} {y W : ℕ} (hx : 23 ≤ Real.log x) (hyW : y ≤ W)
    (hly : Real.log x / 10 ≤ Real.log y) (hlW : Real.log W ≤ Real.log x) :
    (∑ p ∈ (Ioc y W).filter Nat.Prime, 1 / (p : ℝ)) ≤ 17 := by
  have hly0 : 0 < Real.log y := by linarith
  have hy1 : 1 ≤ y := by
    rcases Nat.eq_zero_or_pos y with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at hly0
      exact absurd hly0 (lt_irrefl 0)
    · exact h
  have hblock := s145e_block_error y W hy1 hyW
  have hmono : ∀ p ∈ (Ioc y W).filter Nat.Prime,
      1 / (p : ℝ) ≤ (Real.log p / p) / Real.log y := by
    intro p hp
    obtain ⟨hI, hpr⟩ := mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := mem_Ioc.mp hI
    have hpy : (y : ℝ) ≤ (p : ℝ) := by
      have : y ≤ p := le_of_lt hp1
      exact_mod_cast this
    have hp0 : (0 : ℝ) < (p : ℝ) := by
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
      linarith
    have hlp : Real.log y ≤ Real.log p := Real.log_le_log (by positivity) hpy
    have hstep : (1 : ℝ) / (p : ℝ) = (1 / Real.log y) * (Real.log y / (p : ℝ)) := by
      field_simp
    rw [hstep]
    have hmono2 : Real.log y / (p : ℝ) ≤ Real.log p / (p : ℝ) :=
      div_le_div_of_nonneg_right hlp hp0.le
    calc (1 / Real.log y) * (Real.log y / (p : ℝ))
        ≤ (1 / Real.log y) * (Real.log p / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hmono2 (by positivity)
      _ = (Real.log p / p) / Real.log y := by ring
  refine (Finset.sum_le_sum hmono).trans ?_
  rw [← Finset.sum_div]
  have hupper : (∑ p ∈ (Ioc y W).filter Nat.Prime, Real.log p / p) ≤
      Real.log W - Real.log y + 14 := by
    have := (abs_le.mp hblock).2
    linarith
  have hdiv : (∑ p ∈ (Ioc y W).filter Nat.Prime, Real.log p / p) / Real.log y ≤
      (Real.log W - Real.log y + 14) / Real.log y :=
    div_le_div_of_nonneg_right hupper hly0.le
  refine hdiv.trans ?_
  rw [div_le_iff₀ hly0]
  nlinarith [hly, hlW, hx]

/-- No composite cofactor above the level model's range. If the window top is at most
`D q q`, a composite `r` whose least prime factor is at least `q` is at least `q q`
(the cofactor of its least prime factor is at least that prime factor again), so it
cannot satisfy `D r < b`: the counted cofactors at such a level are primes. -/
private theorem s145e_composite_free {D : ℝ} (hD : 0 < D) {q : ℕ} (hq : 2 ≤ q)
    {u v a b : ℝ} (ha : 0 ≤ a) (hfree : b ≤ D * q * q) :
    ((ints u v).filter (fun r : ℕ =>
      ¬ r.Prime ∧ q ≤ r.minFac ∧ a < D * r ∧ D * r < b)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro r hr
  obtain ⟨-, hnp, hqr, hlt, hrb⟩ := mem_filter.mp hr
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · exfalso
      rw [h, Nat.cast_zero, mul_zero] at hlt
      linarith
    · exact h
  have hdvd : r.minFac ∣ r := Nat.minFac_dvd r
  have hle : r.minFac ≤ r / r.minFac := Nat.minFac_le_div hr0 hnp
  have hk : r.minFac * (r / r.minFac) = r := Nat.mul_div_cancel' hdvd
  have hsq : q * q ≤ r := by
    have h1 : r.minFac * r.minFac ≤ r.minFac * (r / r.minFac) := Nat.mul_le_mul_left _ hle
    have h3 : q * q ≤ r.minFac * r.minFac := Nat.mul_le_mul hqr hqr
    rw [hk] at h1
    exact le_trans h3 h1
  have hcast : ((q : ℝ) * q) ≤ (r : ℝ) := by exact_mod_cast hsq
  have hposq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hreal : D * q * q ≤ D * r := by nlinarith
  linarith



/-- The level model recursion. For a modulus `D` and a prime `z` above `x` to the
one tenth, the discrete sum of the level model `M (D q) q` over the primes `q` from
`z` up to the square root of `x` over `D` equals the level model `M D z` minus the
prime density term, uniformly in `D` and in `z`. This is the Buchstab prime sum of
the leaf `s145e_buchstab_prime_sum` at an arbitrary level of the bounded depth
recursion which `s145e_leastPrime_count` unfolds. -/
private theorem s145e_level_model :
    ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ (D z : ℕ),
      1 ≤ D → z.Prime → x ^ (1 / 10 : ℝ) < z →
      |(∑ q ∈ (range (⌊x⌋₊ + 1)).filter
            (fun q : ℕ => q.Prime ∧ z ≤ q ∧ (D : ℝ) * q * q ≤ x),
          Real.log x / ((D : ℝ) * q * Real.log q) *
            Task571.buchstabModel (Real.log (x / ((D : ℝ) * q)) / Real.log q)) -
        (Real.log x / ((D : ℝ) * Real.log z) *
            Task571.buchstabModel (Real.log (x / (D : ℝ)) / Real.log z)
          - Real.log x / ((D : ℝ) * Real.log (x / (D : ℝ))))| ≤ ε / (D : ℝ) := by
  classical
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  set f : ℝ → ℝ → ℝ := fun t s => Task571.buchstabStage 8 (max 1 ((t - s) / s)) / s ^ 2 with hf
  have hfcont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2)
      (Set.Icc (1 / 5 : ℝ) 1 ×ˢ Set.Icc (1 / 10 : ℝ) (1 / 2)) := by
    rw [hf]
    exact s145e_kernel_continuousOn
  obtain ⟨X₁, hX₁⟩ := s145e_quadrature s145e_window_limit_uniform f hfcont (ε / 2) hε2
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_ge_atTop (max (20 / ε) 2))
  refine ⟨max X₁ (max X₂ 2), fun x hx D z hD hz hzgt => ?_⟩
  have hx1 : 1 < x := by
    have h2 : (2 : ℝ) ≤ x :=
      le_trans (le_max_right X₂ 2) (le_trans (le_max_right X₁ (max X₂ 2)) hx)
    linarith
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hxX1 : X₁ ≤ x := (le_max_left _ _).trans hx
  have hxX2 : X₂ ≤ x := (le_max_left X₂ 2).trans ((le_max_right X₁ (max X₂ 2)).trans hx)
  have hxrpow : 20 / ε ≤ x ^ (1 / 10 : ℝ) := le_trans (le_max_left _ _) (hX₂ x hxX2)
  have hDpos : 0 < D := hD
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz.pos
  have hzone : (1 : ℝ) < (z : ℝ) := by exact_mod_cast hz.one_lt
  have hzge2 : 2 ≤ z := hz.two_le
  set A : ℝ := Real.log (z : ℝ) / Real.log x with hA
  set T : ℝ := Real.log (x / (D : ℝ)) / Real.log x with hT
  have hAlog : A * Real.log x = Real.log (z : ℝ) := by
    rw [hA]; field_simp
  have hTlog : T * Real.log x = Real.log (x / (D : ℝ)) := by
    rw [hT]; field_simp
  have hA10 : 1 / 10 ≤ A := by
    rw [hA, le_div_iff₀ hlx]
    have h := Real.log_lt_log (Real.rpow_pos_of_pos hx0 _) hzgt
    rw [Real.log_rpow hx0] at h
    linarith
  have hTle : T ≤ 1 := by
    rw [hT, div_le_one hlx]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hDR]
    nlinarith
  set W : ℕ := ⌊Real.sqrt (x / (D : ℝ))⌋₊ with hWdef
  have hWiff : ∀ q : ℕ, q ≤ W ↔ (D : ℝ) * q * q ≤ x := by
    intro q
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hxd : (0 : ℝ) ≤ x / (D : ℝ) := by positivity
    rw [hWdef, Nat.le_floor_iff (Real.sqrt_nonneg _), Real.le_sqrt hq0 hxd]
    constructor
    · intro h2
      rw [le_div_iff₀ hDR] at h2
      nlinarith
    · intro h2
      rw [le_div_iff₀ hDR]
      nlinarith
  have hxpowA : x ^ A = (z : ℝ) := by
    rw [hA, Real.rpow_def_of_pos hx0]
    have h1 : Real.log x * (Real.log (z : ℝ) / Real.log x) = Real.log (z : ℝ) := by
      field_simp
    rw [h1, Real.exp_log hzpos]
  have hxpowT : x ^ (T / 2) = Real.sqrt (x / (D : ℝ)) := by
    rw [hT, Real.rpow_def_of_pos hx0, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
    have h1 : Real.log x * (Real.log (x / (D : ℝ)) / Real.log x / 2) =
        Real.log (x / (D : ℝ)) * (1 / 2) := by
      field_simp
    rw [h1]
  set g : ℕ → ℝ := fun q => Task571.buchstabStage 8 (max 1 ((T - Real.log q / Real.log x) /
    (Real.log q / Real.log x))) / (Real.log q / Real.log x) ^ 2 *
    ((Real.log q / q) / Real.log x) with hg
  by_cases hbig : 2 * A ≤ T
  · have hzsq : (z : ℝ) ^ 2 ≤ x / (D : ℝ) := by
      have h2 : 2 * Real.log (z : ℝ) ≤ Real.log (x / (D : ℝ)) := by
        nlinarith [hbig, hAlog, hTlog, hlx]
      have hlog : Real.log ((z : ℝ) ^ 2) ≤ Real.log (x / (D : ℝ)) := by
        rw [Real.log_pow]
        linarith
      exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
    have hzW : z ≤ W := by
      apply Nat.le_floor
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact hzsq
    have hq := hX₁ x hxX1 T A (T / 2) (by linarith only [hbig, hA10]) hTle hA10
      (by linarith only [hbig]) (by linarith only [hTle])
    have hflA : ⌊x ^ A⌋₊ = z := by rw [hxpowA, Nat.floor_natCast]
    have hflT : ⌊x ^ (T / 2)⌋₊ = W := by rw [hxpowT, ← hWdef]
    rw [hflA, hflT] at hq
    have hquad : |(∑ q ∈ (Ioc z W).filter Nat.Prime, g q) - (∫ s in A..(T / 2), f T s)| ≤ ε / 2 := by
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
    have hIoc : (Ioc (z - 1) W).filter Nat.Prime
        = insert z ((Ioc z W).filter Nat.Prime) := by
      ext q
      simp only [mem_filter, mem_insert]
      constructor
      · intro h
        obtain ⟨hqI, hqp⟩ := h
        obtain ⟨h1, h2⟩ := mem_Ioc.mp hqI
        rcases eq_or_lt_of_le (by omega : z ≤ q) with he | hl
        · exact Or.inl he.symm
        · exact Or.inr ⟨mem_Ioc.mpr ⟨hl, h2⟩, hqp⟩
      · intro h
        rcases h with he | h
        · subst he
          exact ⟨mem_Ioc.mpr ⟨by omega, hzW⟩, hz⟩
        · obtain ⟨hqI, hqp⟩ := h
          obtain ⟨h1, h2⟩ := mem_Ioc.mp hqI
          exact ⟨mem_Ioc.mpr ⟨by omega, h2⟩, hqp⟩
    have hterm : ∀ q ∈ (Ioc (z - 1) W).filter Nat.Prime,
        Real.log x / ((D : ℝ) * q * Real.log q) *
            Task571.buchstabModel (Real.log (x / ((D : ℝ) * q)) / Real.log q)
          = g q / (D : ℝ) := by
      intro q hq
      obtain ⟨hqI, hqp⟩ := mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := mem_Ioc.mp hqI
      have hq2' : 2 ≤ q := by omega
      have hqone : (1 : ℝ) < q := by
        have : (1 : ℕ) < q := by omega
        exact_mod_cast this
      have hdq : (D : ℝ) * q * q ≤ x := (hWiff q).mp hq2
      have harg : (T - Real.log q / Real.log x) / (Real.log q / Real.log x) =
          Real.log (x / ((D : ℝ) * q)) / Real.log q := by
        have h1 : Real.log (x / ((D : ℝ) * q)) =
            Real.log (x / (D : ℝ)) - Real.log q := by
          rw [show x / ((D : ℝ) * q) = (x / (D : ℝ)) / q by field_simp]
          rw [Real.log_div (by positivity) (by positivity)]
        rw [h1, hT]
        field_simp
      have hbig1 : 1 ≤ (T - Real.log q / Real.log x) / (Real.log q / Real.log x) := by
        rw [harg, le_div_iff₀ (Real.log_pos hqone)]
        have hle : (q : ℝ) ≤ x / ((D : ℝ) * q) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        have h := Real.log_le_log (by positivity) hle
        linarith
      have hstep := s145e_term_eq (x := x) (d := (D : ℝ)) (t := T) hlx hDR
        hq2' harg hbig1
      simp only [hg]
      rw [← hstep]
      have hq0 : (0 : ℝ) < q := by linarith
      have hlq : 0 < Real.log q := Real.log_pos hqone
      field_simp
    have hsum2 : (∑ q ∈ (range (⌊x⌋₊ + 1)).filter
            (fun q : ℕ => q.Prime ∧ z ≤ q ∧ (D : ℝ) * q * q ≤ x),
          Real.log x / ((D : ℝ) * q * Real.log q) *
            Task571.buchstabModel (Real.log (x / ((D : ℝ) * q)) / Real.log q)) =
        (g z + ∑ q ∈ (Ioc z W).filter Nat.Prime, g q) / (D : ℝ) := by
      rw [s145e_sum_reindex hx1 hDpos hzge2 hWiff]
      rw [show (∑ q ∈ (Ioc (z - 1) W).filter Nat.Prime,
          Real.log x / ((D : ℝ) * q * Real.log q) *
            Task571.buchstabModel (Real.log (x / ((D : ℝ) * q)) / Real.log q))
          = ∑ q ∈ (Ioc (z - 1) W).filter Nat.Prime, g q / (D : ℝ) from
        Finset.sum_congr rfl hterm]
      rw [hIoc, sum_insert (by simp), ← Finset.sum_div, ← add_div]
    have hgz : |g z| ≤ 10 / (z : ℝ) := by
      have hval : g z = Task571.buchstabStage 8 (max 1 ((T - Real.log (z : ℝ) / Real.log x) /
          (Real.log (z : ℝ) / Real.log x))) / (Real.log (z : ℝ) / Real.log x) ^ 2 *
          ((Real.log (z : ℝ) / (z : ℝ)) / Real.log x) := by
        simp only [hg]
      rw [hval]
      have hS0 : 0 < Real.log (z : ℝ) / Real.log x := div_pos (Real.log_pos hzone) hlx
      have hu : 1 ≤ max 1 ((T - Real.log (z : ℝ) / Real.log x) /
          (Real.log (z : ℝ) / Real.log x)) := le_max_left 1 _
      have hb1 : Task571.buchstabStage 8 (max 1 ((T - Real.log (z : ℝ) / Real.log x) /
          (Real.log (z : ℝ) / Real.log x))) ≤ 1 := s145e_buchstabModel_le_one hu
      have hb0 : 0 ≤ Task571.buchstabStage 8 (max 1 ((T - Real.log (z : ℝ) / Real.log x) /
          (Real.log (z : ℝ) / Real.log x))) := Task571.buchstabStage_nonneg 8 hu
      have hnon : 0 ≤ Task571.buchstabStage 8 (max 1 ((T - Real.log (z : ℝ) / Real.log x) /
          (Real.log (z : ℝ) / Real.log x))) / (Real.log (z : ℝ) / Real.log x) ^ 2 *
          ((Real.log (z : ℝ) / (z : ℝ)) / Real.log x) := by
        apply mul_nonneg
        · exact div_nonneg hb0 (by positivity)
        · positivity
      rw [abs_of_nonneg hnon]
      have hstep1 : Task571.buchstabStage 8 (max 1 ((T - Real.log (z : ℝ) / Real.log x) /
          (Real.log (z : ℝ) / Real.log x))) / (Real.log (z : ℝ) / Real.log x) ^ 2 *
          ((Real.log (z : ℝ) / (z : ℝ)) / Real.log x) ≤
          1 / (Real.log (z : ℝ) / Real.log x) ^ 2 *
            ((Real.log (z : ℝ) / (z : ℝ)) / Real.log x) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_right hb1 (by positivity)
      have hstep2 : (1 : ℝ) / (Real.log (z : ℝ) / Real.log x) ^ 2 *
          ((Real.log (z : ℝ) / (z : ℝ)) / Real.log x) =
          1 / ((Real.log (z : ℝ) / Real.log x) * (z : ℝ)) := by
        field_simp
      have hstep3 : (1 : ℝ) / ((Real.log (z : ℝ) / Real.log x) * (z : ℝ)) =
          Real.log x / Real.log (z : ℝ) / (z : ℝ) := by
        field_simp
      have hratio : Real.log x / Real.log (z : ℝ) ≤ 10 := by
        rw [div_le_iff₀ (Real.log_pos hzone)]
        have h := hA10
        rw [hA, le_div_iff₀ hlx] at h
        linarith
      calc Task571.buchstabStage 8 (max 1 ((T - Real.log (z : ℝ) / Real.log x) /
            (Real.log (z : ℝ) / Real.log x))) / (Real.log (z : ℝ) / Real.log x) ^ 2 *
            ((Real.log (z : ℝ) / (z : ℝ)) / Real.log x)
          ≤ 1 / (Real.log (z : ℝ) / Real.log x) ^ 2 *
            ((Real.log (z : ℝ) / (z : ℝ)) / Real.log x) := hstep1
        _ = 1 / ((Real.log (z : ℝ) / Real.log x) * (z : ℝ)) := hstep2
        _ = Real.log x / Real.log (z : ℝ) / (z : ℝ) := hstep3
        _ ≤ 10 / (z : ℝ) := div_le_div_of_nonneg_right hratio hzpos.le
    have hgz' : |g z| ≤ ε / 2 := by
      refine hgz.trans ?_
      have h1 : (20 : ℝ) / ε < (z : ℝ) := lt_of_le_of_lt hxrpow hzgt
      have h2 : 20 < ε * (z : ℝ) := by
        have h3 := (div_lt_iff₀ hε).mp h1
        linarith
      rw [div_le_iff₀ hzpos]
      nlinarith
    have hmodel : Real.log x / ((D : ℝ) * Real.log z) *
        Task571.buchstabModel (Real.log (x / (D : ℝ)) / Real.log z) - Real.log x /
        ((D : ℝ) * Real.log (x / (D : ℝ))) =
        (Task571.buchstabModel (T / A) / A - 1 / T) / (D : ℝ) := by
      have harg : Real.log (x / (D : ℝ)) / Real.log (z : ℝ) = T / A := by
        rw [hT, hA]
        field_simp
      have hfirst : Real.log x / ((D : ℝ) * Real.log (z : ℝ)) =
          (1 / A) / (D : ℝ) := by
        rw [hA]
        field_simp
      have hlast : Real.log x / ((D : ℝ) *
          Real.log (x / (D : ℝ))) = (1 / T) / (D : ℝ) := by
        rw [hT]
        field_simp
      rw [harg, hfirst, hlast]
      ring
    have hkey : |(g z + ∑ q ∈ (Ioc z W).filter Nat.Prime, g q) -
        (Task571.buchstabModel (T / A) / A - 1 / T)| ≤ ε := by
      have hb : |(∑ q ∈ (Ioc z W).filter Nat.Prime, g q) -
          (Task571.buchstabModel (T / A) / A - 1 / T)| ≤ ε / 2 := by
        have e1 := hquad
        rw [hid] at e1
        exact e1
      have e : (g z + ∑ q ∈ (Ioc z W).filter Nat.Prime, g q) -
          (Task571.buchstabModel (T / A) / A - 1 / T) =
          g z + ((∑ q ∈ (Ioc z W).filter Nat.Prime, g q) -
            (Task571.buchstabModel (T / A) / A - 1 / T)) := by ring
      rw [e]
      calc |g z + ((∑ q ∈ (Ioc z W).filter Nat.Prime, g q) -
            (Task571.buchstabModel (T / A) / A - 1 / T))|
          ≤ |g z| + |(∑ q ∈ (Ioc z W).filter Nat.Prime, g q) -
            (Task571.buchstabModel (T / A) / A - 1 / T)| := abs_add_le _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add hgz' hb
        _ = ε := by ring
    rw [hsum2, hmodel, div_sub_div_same, abs_div, abs_of_pos hDR]
    exact div_le_div_of_nonneg_right hkey hDR.le
  · have hTA : T / A ≤ 2 := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < A)]
      linarith
    have hzsqx : x < (D : ℝ) * z * z := by
      have h2 : Real.log (x / (D : ℝ)) < 2 * Real.log (z : ℝ) := by
        nlinarith [hAlog, hTlog, hlx, not_le.mp hbig]
      have hl2 : Real.log ((z : ℝ) * z) = 2 * Real.log (z : ℝ) := by
        rw [Real.log_mul hzpos.ne' hzpos.ne'] ; ring
      have hmono := Real.exp_lt_exp.mpr h2
      rw [Real.exp_log (by positivity : (0:ℝ) < x / (D:ℝ)), ← hl2,
        Real.exp_log (by positivity : (0:ℝ) < (z:ℝ) * z)] at hmono
      rw [div_lt_iff₀ hDR] at hmono
      nlinarith
    have hL0 : (∑ q ∈ (range (⌊x⌋₊ + 1)).filter
            (fun q : ℕ => q.Prime ∧ z ≤ q ∧ (D : ℝ) * q * q ≤ x),
          Real.log x / ((D : ℝ) * q * Real.log q) *
            Task571.buchstabModel (Real.log (x / ((D : ℝ) * q)) / Real.log q)) = 0 := by
      have hempty : (range (⌊x⌋₊ + 1)).filter
          (fun q : ℕ => q.Prime ∧ z ≤ q ∧ (D : ℝ) * q * q ≤ x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro q hq
        rintro ⟨hqp, hqge, hqd⟩
        exfalso
        have hzq : (z : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqge
        have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
        have hsq : (z : ℝ) * z ≤ (q : ℝ) * q := by nlinarith
        have hDq : (D : ℝ) * z * z ≤ (D : ℝ) * q * q := by nlinarith
        linarith
      rw [hempty, Finset.sum_empty]
    have hC0 : Real.log x / ((D : ℝ) * Real.log z) *
        Task571.buchstabModel (Real.log (x / (D : ℝ)) / Real.log z) - Real.log x /
        ((D : ℝ) * Real.log (x / (D : ℝ))) = 0 := by
      have harg : Real.log (x / (D : ℝ)) / Real.log (z : ℝ) = T / A := by
        rw [hT, hA]
        field_simp
      have hfirst : Real.log x / ((D : ℝ) * Real.log (z : ℝ)) = (1 / A) / (D : ℝ) := by
        rw [hA]
        field_simp
      have hlast : Real.log x / ((D : ℝ) * Real.log (x / (D : ℝ))) = (1 / T) / (D : ℝ) := by
        rw [hT]
        field_simp
      have hbm : Task571.buchstabModel (T / A) = 1 / (T / A) :=
        Task571.buchstabStage_initial 8 hTA
      rw [harg, hbm]
      rcases eq_or_ne (Real.log (x / (D : ℝ))) 0 with h0 | hne
      · have hT0 : T = 0 := by rw [hT, h0, zero_div]
        rw [hT0, h0]
        simp
      · have hTne : T ≠ 0 := by
          intro h
          apply hne
          rw [← hTlog, h]
          ring
        have hAne : A ≠ 0 := by linarith
        have hzlog : Real.log (z : ℝ) ≠ 0 := (Real.log_pos hzone).ne'
        have hlxne : Real.log x ≠ 0 := hlx.ne'
        have hDne : (D : ℝ) ≠ 0 := hDR.ne'
        rw [one_div_div]
        rw [show Real.log (z : ℝ) = A * Real.log x from hAlog.symm]
        rw [show Real.log (x / (D : ℝ)) = T * Real.log x from hTlog.symm]
        field_simp
        try ring
    rw [hL0, hC0, sub_zero, abs_zero]
    positivity


end LeanLab.Ternary.MMS.Task581.Feed1122

namespace LeanLab.Ternary.MMS.Task581.Feed1122
open Finset MeasureTheory

/-! ### A level prime count with the filter vacuity read off `D z ≤ x`

`s145e_level_prime` assumes `D z squared` at most the window top to see that the
level filter is vacuous. In the recursion the level hypothesis is `D z ≤ x`, which
already forces it, since the window bottom `x / D` is at least `z`. The statement
below is the same asymptotic prime count with that weaker hypothesis, which is what
the level recursion needs in the regime where `D z squared` exceeds the window. -/

/-- The prime part of a level, with the level filter vacuous by `D z ≤ x`: every
`r` of the rescaled window satisfies `r ≥ x / D ≥ z`. -/
private theorem s145e_level_prime' (hPNT : s145r_PNTHyp) :
    ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ (D z : ℕ), 1 ≤ D →
      z.Prime → x ^ (1 / 10 : ℝ) < z → (D : ℝ) * z ≤ x →
      ∀ a b : ℝ, x ≤ a → a ≤ b → b ≤ x + Task379.referenceLength x →
      |Real.log x * ((((ints (x / (D : ℝ))
            ((x + Task379.referenceLength x) / (D : ℝ))).filter
          (fun r : ℕ => r.Prime ∧ z ≤ r ∧ a < (D : ℝ) * r ∧ (D : ℝ) * r < b)).card : ℝ)) -
        (b - a) * (Real.log x / ((D : ℝ) * Real.log (x / (D : ℝ))))| ≤
        ε * Task379.referenceLength x / (D : ℝ) := by
  intro ε hε
  have hε20 : 0 < ε / 20 := by linarith
  obtain ⟨X, hX⟩ := hPNT (ε / 20) hε20
  refine ⟨max X 1024, fun x hx D z hD hz hzx hDz a b ha hab hb => ?_⟩
  have hx1 : 1 < x := by linarith [le_trans (le_max_right X 1024) hx]
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hXx : X ≤ x := (le_max_left X 1024).trans hx
  have h1024 : (1024 : ℝ) ≤ x := le_trans (le_max_right X 1024) hx
  have hDpos : 0 < D := hD
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hz0 : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz.pos
  have hz2 : 2 ≤ z := hz.two_le
  have hL0 : 0 ≤ Task379.referenceLength x := by
    unfold Task379.referenceLength; positivity
  have hLx : Task379.referenceLength x ≤ x := by
    unfold Task379.referenceLength
    have h : Real.exp (-Real.sqrt (Real.log x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.sqrt_nonneg (Real.log x)])
    calc x * Real.exp (-Real.sqrt (Real.log x)) ≤ x * 1 :=
          mul_le_mul_of_nonneg_left h hx0.le
      _ = x := by ring
  have hDza : (D : ℝ) * z ≤ a := le_trans hDz ha
  have hDx : (D : ℝ) ≤ x ^ (9 / 10 : ℝ) := by
    have hlogz : Real.log x / 10 < Real.log (z : ℝ) := by
      have h := Real.log_lt_log (Real.rpow_pos_of_pos hx0 _) hzx
      rw [Real.log_rpow hx0] at h
      linarith
    refine (Real.log_le_log_iff hDR (Real.rpow_pos_of_pos hx0 _)).mp ?_
    rw [Real.log_rpow hx0]
    have h1 : Real.log ((D : ℝ)) ≤ Real.log x - Real.log (z : ℝ) := by
      have hDle' : (D : ℝ) ≤ x / (z : ℝ) := (le_div_iff₀ hz0).mpr hDz
      have h := Real.log_le_log hDR hDle'
      rw [Real.log_div hx0.ne' hz0.ne'] at h
      linarith
    linarith
  have hfilt : (ints (x / (D : ℝ)) ((x + Task379.referenceLength x) / (D : ℝ))).filter
        (fun r : ℕ => r.Prime ∧ z ≤ r ∧ a < (D : ℝ) * r ∧ (D : ℝ) * r < b)
      = (ints (x / (D : ℝ)) ((x + Task379.referenceLength x) / (D : ℝ))).filter
        (fun r : ℕ => r.Prime ∧ a < (D : ℝ) * r ∧ (D : ℝ) * r < b) := by
    apply Finset.filter_congr
    intro r _
    constructor
    · intro h; exact ⟨h.1, h.2.2.1, h.2.2.2⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ?_, h2, h3⟩
      by_contra hlt
      push_neg at hlt
      have hzr : (r : ℝ) < (z : ℝ) := by exact_mod_cast hlt
      have hDr : (D : ℝ) * r < (D : ℝ) * z := by nlinarith
      linarith
  rw [hfilt]
  have hN := hX x hXx D hD hDx a b ha hab hb
  set N : ℝ := (((ints (x / (D : ℝ))
      ((x + Task379.referenceLength x) / (D : ℝ))).filter
      (fun r : ℕ => r.Prime ∧ a < (D : ℝ) * r ∧ (D : ℝ) * r < b)).card : ℝ) with hNdef
  have hlD : Real.log (D : ℝ) ≤ 9 / 10 * Real.log x := by
    rw [Real.rpow_def_of_pos hx0] at hDx
    have h := Real.log_le_log hDR hDx
    rw [Real.log_exp, mul_comm] at h
    exact h
  have hlq : Real.log x / 10 ≤ Real.log (x / (D : ℝ)) := by
    rw [Real.log_div hx0.ne' hDR.ne']; linarith
  have hlq0 : 0 < Real.log (x / (D : ℝ)) := by linarith
  set r := Real.log x / Real.log (x / (D : ℝ)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr10 : r ≤ 10 := by
    rw [hr, div_le_iff₀ hlq0]; linarith
  have heq : Real.log x * N - (b - a) * (Real.log x / ((D : ℝ) * Real.log (x / (D : ℝ)))) =
      r * (Real.log (x / (D : ℝ)) * N - (b - a) / (D : ℝ)) := by
    rw [hr]; field_simp
  rw [heq, abs_mul, abs_of_nonneg hr0]
  calc r * |Real.log (x / (D : ℝ)) * N - (b - a) / (D : ℝ)|
      ≤ 10 * (ε / 20 * Task379.referenceLength x / (D : ℝ)) :=
        mul_le_mul hr10 hN (abs_nonneg _) (by norm_num)
    _ ≤ ε * Task379.referenceLength x / (D : ℝ) := by
        have h1 : 0 < Task379.referenceLength x / (D : ℝ) := by
          apply div_pos _ hDR
          unfold Task379.referenceLength; positivity
        have e1 : 10 * (ε / 20 * Task379.referenceLength x / (D : ℝ)) =
            ε / 2 * (Task379.referenceLength x / (D : ℝ)) := by ring
        have e2 : ε / 2 * (Task379.referenceLength x / (D : ℝ)) ≤
            ε * (Task379.referenceLength x / (D : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ h1.le
          linarith
        have e3 : ε * (Task379.referenceLength x / (D : ℝ)) =
            ε * Task379.referenceLength x / (D : ℝ) := by ring
        rw [e1]
        linarith [e2, e3.le, e3.ge]

/-! ### Elementary size bounds for the level recursion

The recursion's budget is `epsilon * L / D` with `L` the reference length
`x * exp (-sqrt (log x))`, so every level needs the elementary facts that a small
power of `x` beats `log x` and that `exp (sqrt (log x))` is bounded by a small power
of `x`. They are collected here once, with explicit thresholds. -/

/-- `log` is dominated by the power `x ^ (1 / 40)`: `log x ≤ c * x ^ (1 / 40)` once
`x ≥ (80 / c) ^ 80`. From `log y ≤ y - 1` applied at `x ^ (1 / 80)`. -/
private theorem s145e_log_le_rpow {c x : ℝ} (hc : 0 < c) (hx : (80 / c) ^ (80 : ℕ) ≤ x) :
    Real.log x ≤ c * x ^ (1 / 40 : ℝ) := by
  have hbase : (0 : ℝ) < 80 / c := by positivity
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  set s : ℝ := x ^ (1 / 80 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hx0 _
  have hsc : 80 / c ≤ s := by
    have hbase0 : (0 : ℝ) ≤ (80 / c) ^ (80 : ℕ) := by positivity
    have h1 : ((80 / c) ^ (80 : ℕ) : ℝ) ^ (1 / 80 : ℝ) ≤ x ^ (1 / 80 : ℝ) :=
      Real.rpow_le_rpow hbase0 hx (by norm_num : (0 : ℝ) ≤ 1 / 80)
    have h2 : ((80 / c) ^ (80 : ℕ) : ℝ) ^ (1 / 80 : ℝ) = 80 / c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
      norm_num
    rw [h2] at h1
    rw [← hs] at h1
    exact h1
  have hlog : Real.log x = 80 * Real.log s := by
    rw [hs, Real.log_rpow hx0]
    norm_num
    ring
  have hle : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs0
  have hsplit : x ^ (1 / 40 : ℝ) = s * s := by
    rw [hs, ← Real.rpow_add hx0]
    norm_num
  have h2 : 80 ≤ c * s := by
    have h := mul_le_mul_of_nonneg_left hsc hc.le
    have hc1 : c * (80 / c) = 80 := by field_simp
    linarith
  rw [hsplit]
  nlinarith [hlog, hle, h2, hs0]

/-- The exponential of the square root of the logarithm is dominated by the power
`x ^ c` once `log x ≥ 1 / c squared`. -/
private theorem s145e_exp_sqrt_le_rpow {c x : ℝ} (hc : 0 < c) (hx : 0 < x)
    (ht : 1 / c ^ 2 ≤ Real.log x) : Real.exp (Real.sqrt (Real.log x)) ≤ x ^ c := by
  have ht0 : 0 < Real.log x := lt_of_lt_of_le (by positivity) ht
  have hct : 1 ≤ c ^ 2 * Real.log x := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < c ^ 2)] at ht
    linarith
  have hsqrt : Real.sqrt (Real.log x) ≤ c * Real.log x := by
    rw [Real.sqrt_le_iff]
    refine ⟨le_of_lt (mul_pos hc ht0), ?_⟩
    nlinarith [ht0, hct]
  calc Real.exp (Real.sqrt (Real.log x)) ≤ Real.exp (c * Real.log x) :=
        Real.exp_le_exp.mpr hsqrt
    _ = x ^ c := by rw [Real.rpow_def_of_pos hx, mul_comm]

/-- The reference length is at least `x ^ (19 / 20)` once `log x ≥ 400`. -/
private theorem s145e_rl_ge {x : ℝ} (hx0 : 0 < x) (ht : 400 ≤ Real.log x) :
    x ^ (19 / 20 : ℝ) ≤ Task379.referenceLength x := by
  have hsqrt : Real.sqrt (Real.log x) ≤ Real.log x / 20 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    nlinarith
  have h1 : x ^ (19 / 20 : ℝ) = x * x ^ (-(1 / 20) : ℝ) := by
    have h19 : (19 / 20 : ℝ) = 1 + -(1 / 20) := by norm_num
    rw [h19, Real.rpow_add hx0, Real.rpow_one]
  rw [h1]
  have h2 : x ^ (-(1 / 20) : ℝ) = Real.exp (-(Real.log x) / 20) := by
    rw [Real.rpow_def_of_pos hx0]
    congr 1
    ring
  rw [h2]
  unfold Task379.referenceLength
  refine mul_le_mul_of_nonneg_left ?_ hx0.le
  exact Real.exp_le_exp.mpr (by linarith)

/-- The modulus of a level is at most `x ^ (9 / 10)`: it is at most `x / z` and the
level is above `x ^ (1 / 10)`. -/
private theorem s145e_D_le_rpow {x : ℝ} {D z : ℕ} (hx0 : 0 < x) (hD : 0 < D)
    (hz : 0 < z) (hzx : x ^ (1 / 10 : ℝ) < z) (hDz : (D : ℝ) * z ≤ x) :
    (D : ℝ) ≤ x ^ (9 / 10 : ℝ) := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hz0 : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hlogz : Real.log x / 10 < Real.log (z : ℝ) := by
    have h := Real.log_lt_log (Real.rpow_pos_of_pos hx0 _) hzx
    rw [Real.log_rpow hx0] at h
    linarith
  refine (Real.log_le_log_iff hDR (Real.rpow_pos_of_pos hx0 _)).mp ?_
  rw [Real.log_rpow hx0]
  have h1 : Real.log ((D : ℝ)) ≤ Real.log x - Real.log (z : ℝ) := by
    have hDle' : (D : ℝ) ≤ x / (z : ℝ) := (le_div_iff₀ hz0).mpr hDz
    have h := Real.log_le_log hDR hDle'
    rw [Real.log_div hx0.ne' hz0.ne'] at h
    linarith
  linarith

/-- `log x` times `exp (-sqrt (log x))` is at most `27 / sqrt (log x)`, from
`exp s ≥ s ^ 3 / 27`. -/
private theorem s145e_log_exp_neg_le {x : ℝ} (ht : 0 < Real.log x) :
    Real.log x * Real.exp (-Real.sqrt (Real.log x)) ≤ 27 / Real.sqrt (Real.log x) := by
  set t : ℝ := Real.log x with hdef
  set s : ℝ := Real.sqrt t with hs
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr ht
  have hsq : s * s = t := by simpa [hs, pow_two] using Real.sq_sqrt ht.le
  have hexp3 : (s / 3) ^ 3 ≤ Real.exp s := by
    have h := Real.add_one_le_exp (s / 3)
    have h3 : (s / 3) ^ 3 ≤ (Real.exp (s / 3)) ^ 3 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    calc (s / 3) ^ 3 ≤ (Real.exp (s / 3)) ^ 3 := h3
      _ = Real.exp s := by
          rw [← Real.exp_nat_mul]
          norm_num
          ring
  have hmain : t / Real.exp s ≤ 27 / s := by
    rw [div_le_div_iff₀ (Real.exp_pos s) hs0]
    nlinarith [hexp3, hs0]
  have hgoal : Real.log x * Real.exp (-Real.sqrt (Real.log x)) = t / Real.exp s := by
    rw [Real.exp_neg]
    have : Real.sqrt (Real.log x) = s := by rw [hs, hdef]
    rw [this, hdef]
    ring
  rw [hgoal]
  exact hmain

/-- The square root difference bound `sqrt u - sqrt v ≤ (u - v) / (2 sqrt v)`. -/
private theorem s145e_sqrt_diff_le {u v : ℝ} (hv : 0 < v) (huv : v ≤ u) :
    Real.sqrt u - Real.sqrt v ≤ (u - v) / (2 * Real.sqrt v) := by
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr (lt_of_lt_of_le hv huv)
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hsvu : Real.sqrt v ≤ Real.sqrt u := Real.sqrt_le_sqrt huv
  have h1 : (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) = u - v := by
    nlinarith [Real.sq_sqrt (le_of_lt hv),
      Real.sq_sqrt (le_of_lt (lt_of_lt_of_le hv huv))]
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * Real.sqrt v)]
  nlinarith [h1, hsvu, hsv, hsu]

set_option maxHeartbeats 1600000 in
/-- The tail of a level, the primes `q` above the level whose `D q squared` lies beyond
the window: a child there counts only cofactors of size at least `q`, so it is empty
unless `D q squared` is itself inside the window, and each surviving child counts at
most `1 + L / (D sqrt (x / D))`. The whole tail is then negligible against the level
budget. -/
private theorem s145e_tail_sum {x a b : ℝ} (hx : 1 < x) (ha : x ≤ a) (hab : a ≤ b)
    (hb : b ≤ x + Task379.referenceLength x)
    {D : ℝ} (hD1 : 1 ≤ D) {z : ℕ} (hz : z.Prime)
    (hzx : x ^ (1 / 10 : ℝ) < z) (hDz : D * z ≤ x)
    {ε : ℝ} (hε : 0 < ε)
    (hL19 : x ^ (19 / 20 : ℝ) ≤ Task379.referenceLength x)
    (hDg : D ≤ x ^ (9 / 10 : ℝ))
    (hlog40 : Real.log x ≤ ε * x ^ (1 / 40 : ℝ) / 8)
    (hexpn : Real.log x * Real.exp (-Real.sqrt (Real.log x)) ≤ ε / 2) :
    Real.log x *
      (∑ q ∈ (((Finset.range (⌊(x + Task379.referenceLength x) / D⌋₊ + 1)).filter
          (fun q : ℕ => q.Prime ∧ z ≤ q)).filter (fun q : ℕ => ¬ (D * q * q ≤ x))),
        (((ints (x / D / q) ((x + Task379.referenceLength x) / D / q)).filter
          (fun r : ℕ => 2 ≤ r ∧ q ≤ r.minFac ∧ a < (D * q) * r ∧ (D * q) * r < b)).card : ℝ))
      ≤ ε * Task379.referenceLength x / D := by
  classical
  set L : ℝ := Task379.referenceLength x with hL
  have hx0 : 0 < x := by linarith
  have hL0 : 0 ≤ L := by rw [hL]; unfold Task379.referenceLength; positivity
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  set s : ℝ := Real.sqrt (x / D) with hsdef
  have hs0 : 0 < s := by
    rw [hsdef]
    exact Real.sqrt_pos.mpr (by positivity)
  have hxs : s * s = x / D := by
    rw [hsdef]
    exact Real.mul_self_sqrt (by positivity)
  let F : ℕ → ℝ := fun q =>
    (((ints (x / D / q) ((x + L) / D / q)).filter
      (fun r : ℕ => 2 ≤ r ∧ q ≤ r.minFac ∧ a < (D * q) * r ∧ (D * q) * r < b)).card : ℝ)
  let TF : Finset ℕ := ((Finset.range (⌊(x + L) / D⌋₊ + 1)).filter
      (fun q : ℕ => q.Prime ∧ z ≤ q)).filter (fun q : ℕ => ¬ (D * q * q ≤ x))
  let T : Finset ℕ := TF.filter (fun q : ℕ => (D * q) * q < b)
  change Real.log x * (∑ q ∈ TF, F q) ≤ ε * L / D
  have hb'0 : 0 ≤ L / (D * s) := by positivity
  -- (1) a child whose `D q squared` is at least the window top has no cofactor
  have hsub : T ⊆ TF := fun q hq => Finset.mem_of_mem_filter q hq
  have hzero : ∀ q ∈ TF, q ∉ T → F q = 0 := by
    intro q hqTF hqT
    have hltb : ¬ ((D * q) * q < b) := fun h =>
      hqT (Finset.mem_filter.mpr ⟨hqTF, h⟩)
    have hble : b ≤ (D * q) * q := le_of_not_gt hltb
    have hempty : (ints (x / D / q) ((x + L) / D / q)).filter
        (fun r : ℕ => 2 ≤ r ∧ q ≤ r.minFac ∧ a < (D * q) * r ∧ (D * q) * r < b) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨-, h2, hmf, -, hlt2⟩ := Finset.mem_filter.mp hr
      have hqr : q ≤ r := le_trans hmf (Nat.minFac_le (by omega))
      have hcast : (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hqr
      have hDq : 0 ≤ D * q := by positivity
      have hle : (D * q) * q ≤ (D * q) * r := mul_le_mul_of_nonneg_left hcast hDq
      linarith
    show (((ints (x / D / q) ((x + L) / D / q)).filter
      (fun r : ℕ => 2 ≤ r ∧ q ≤ r.minFac ∧ a < (D * q) * r ∧ (D * q) * r < b)).card : ℝ) = 0
    rw [hempty]
    simp
  have hstep1 : (∑ q ∈ T, F q) = ∑ q ∈ TF, F q := Finset.sum_subset hsub hzero
  -- (2) a surviving child counts at most one plus the cofactor window
  have hcard : ∀ q ∈ T, F q ≤ 1 + L / (D * s) := by
    intro q hq
    obtain ⟨hqTF, hltb⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqinner, hnotle⟩ := Finset.mem_filter.mp hqTF
    obtain ⟨hqrange, hqP⟩ := Finset.mem_filter.mp hqinner
    have hq2 : 2 ≤ q := hqP.1.two_le
    have hgt : x < (D * q) * q := not_le.mp hnotle
    have hDq : 0 < D * q := by positivity
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hsub2 : (ints (x / D / q) ((x + L) / D / q)).filter
        (fun r : ℕ => 2 ≤ r ∧ q ≤ r.minFac ∧ a < (D * q) * r ∧ (D * q) * r < b)
        ⊆ Finset.Icc q ⌊(x + L) / (D * q)⌋₊ := by
      intro r hr
      obtain ⟨-, h2r, hmf, -, hlt2⟩ := Finset.mem_filter.mp hr
      rw [Finset.mem_Icc]
      refine ⟨le_trans hmf (Nat.minFac_le (by omega)), ?_⟩
      apply Nat.le_floor
      rw [le_div_iff₀ hDq]
      have h4 : ((D * q) * r) < x + L := by linarith
      nlinarith
    have hMI : ((ints (x / D / q) ((x + L) / D / q)).filter
        (fun r : ℕ => 2 ≤ r ∧ q ≤ r.minFac ∧ a < (D * q) * r ∧ (D * q) * r < b)).card
        ≤ ⌊(x + L) / (D * q)⌋₊ + 1 - q := by
      have h1 := Finset.card_le_card hsub2
      rwa [Nat.card_Icc] at h1
    have hMreal : (⌊(x + L) / (D * q)⌋₊ : ℝ) ≤ (x + L) / (D * q) :=
      Nat.floor_le (by positivity)
    by_cases hne : (ints (x / D / q) ((x + L) / D / q)).filter
        (fun r : ℕ => 2 ≤ r ∧ q ≤ r.minFac ∧ a < (D * q) * r ∧ (D * q) * r < b) = ∅
    · have hF0 : F q = 0 := by
        show (((ints (x / D / q) ((x + L) / D / q)).filter
          (fun r : ℕ => 2 ≤ r ∧ q ≤ r.minFac ∧ a < (D * q) * r ∧ (D * q) * r < b)).card : ℝ) = 0
        rw [hne]
        simp
      rw [hF0]
      have : (0 : ℝ) ≤ L / (D * s) := by positivity
      linarith
    · obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hr' := Finset.mem_filter.mp hr
      have hqr : q ≤ r := le_trans hr'.2.2.1 (Nat.minFac_le (by omega))
      have hrM : r ≤ ⌊(x + L) / (D * q)⌋₊ := (Finset.mem_Icc.mp (hsub2 hr)).2
      have hqM : q ≤ ⌊(x + L) / (D * q)⌋₊ + 1 := by omega
      have hcast : ((⌊(x + L) / (D * q)⌋₊ + 1 - q : ℕ) : ℝ)
          = (⌊(x + L) / (D * q)⌋₊ : ℝ) + 1 - q := by
        push_cast [hqM]
        ring
      have h3 : F q ≤ ((⌊(x + L) / (D * q)⌋₊ + 1 - q : ℕ) : ℝ) := by
        show (((ints (x / D / q) ((x + L) / D / q)).filter
          (fun r : ℕ => 2 ≤ r ∧ q ≤ r.minFac ∧ a < (D * q) * r ∧ (D * q) * r < b)).card : ℝ) ≤ _
        exact_mod_cast hMI
      rw [hcast] at h3
      have hstep : 1 + ((x + L) / (D * q) - q) ≤ 1 + L / (D * s) := by
        have hnum : (x + L) / (D * q) - q = ((x + L) - (D * q) * q) / (D * q) := by
          field_simp
          try ring
        have hlt : ((x + L) - (D * q) * q) / (D * q) < L / (D * q) := by
          apply div_lt_div_of_pos_right _ hDq
          linarith
        have hle : L / (D * q) ≤ L / (D * s) := by
          have hsq : s ≤ (q : ℝ) := by
            rw [hsdef]
            rw [Real.sqrt_le_iff]
            refine ⟨le_of_lt hq0, ?_⟩
            rw [div_le_iff₀ hD0]
            nlinarith
          have hpos : 0 < D * s := by positivity
          rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < D * q) hpos]
          exact mul_le_mul_of_nonneg_left (by nlinarith [hsq, hD0, hs0]) hL0
        rw [hnum]
        linarith
      linarith
  -- (3) the number of surviving tail primes
  have hTcard : (T.card : ℝ) ≤ 1 + L / (D * s) := by
    set m : ℕ := ⌊Real.sqrt (x / D)⌋₊ with hm
    set M : ℕ := ⌊Real.sqrt (b / D)⌋₊ with hM
    have hsub3 : T ⊆ Finset.Icc (m + 1) M := by
      intro q hq
      obtain ⟨hqTF, hltb⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqinner, hnotle⟩ := Finset.mem_filter.mp hqTF
      obtain ⟨-, hqP⟩ := Finset.mem_filter.mp hqinner
      have hgt : x < (D * q) * q := not_le.mp hnotle
      have hq0 : (0 : ℝ) < (q : ℝ) := by
        exact_mod_cast (Nat.Prime.pos hqP.1)
      rw [Finset.mem_Icc]
      constructor
      · have hlt : Real.sqrt (x / D) < (q : ℝ) := by
          rw [Real.sqrt_lt' hq0]
          rw [div_lt_iff₀ hD0]
          nlinarith
        have hmle : (m : ℝ) ≤ Real.sqrt (x / D) := by
          rw [hm]
          exact Nat.floor_le (Real.sqrt_nonneg _)
        have h2 : (m : ℝ) < (q : ℝ) := lt_of_le_of_lt hmle hlt
        have h3 : m < q := by exact_mod_cast h2
        omega
      · have hle : (q : ℝ) ≤ Real.sqrt (b / D) := by
          rw [Real.le_sqrt (le_of_lt hq0) (le_of_lt (div_pos (by linarith : (0:ℝ) < b) hD0))]
          rw [le_div_iff₀ hD0]
          nlinarith
        rw [hM]
        exact Nat.le_floor hle
    have hcardT : T.card ≤ M - m := by
      have h1 := Finset.card_le_card hsub3
      rw [Nat.card_Icc] at h1
      omega
    have hMle : (M : ℝ) ≤ Real.sqrt (b / D) := by
      rw [hM]
      exact Nat.floor_le (Real.sqrt_nonneg _)
    have hmgt : Real.sqrt (x / D) - 1 < (m : ℝ) := by
      have h := Nat.lt_floor_add_one (Real.sqrt (x / D))
      rw [hm]
      linarith
    have hdiff : Real.sqrt (b / D) - Real.sqrt (x / D) ≤ L / (D * s) / 2 := by
      have hxD0 : 0 < x / D := by positivity
      have hle : x / D ≤ b / D := by
        exact div_le_div_of_nonneg_right (by linarith) hD0.le
      have h1 := s145e_sqrt_diff_le hxD0 hle
      have hnum : b / D - x / D ≤ L / D := by
        have he : b / D - x / D = (b - x) / D := by field_simp
        rw [he, div_le_div_iff₀ hD0 hD0]
        nlinarith
      have hs' : Real.sqrt (x / D) = s := by rw [hsdef]
      have h2 : (b / D - x / D) / (2 * Real.sqrt (x / D)) ≤ L / (D * s) / 2 := by
        rw [hs']
        have h3 : (b / D - x / D) / (2 * s) ≤ (L / D) / (2 * s) :=
          div_le_div_of_nonneg_right hnum (by positivity)
        have h4 : (L / D) / (2 * s) = L / (D * s) / 2 := by
          field_simp
          try ring
        rw [← h4]
        exact h3
      linarith
    by_cases hmM : m ≤ M
    · have hcastM : ((M - m : ℕ) : ℝ) = (M : ℝ) - m := by
        push_cast [hmM]
        ring
      have h2 : (T.card : ℝ) ≤ ((M - m : ℕ) : ℝ) := by exact_mod_cast hcardT
      rw [hcastM] at h2
      linarith
    · have hzeroT : T.card = 0 := by
        have h1 : M - m = 0 := by omega
        omega
      rw [hzeroT, Nat.cast_zero]
      have hble : Real.sqrt (x / D) ≤ Real.sqrt (b / D) := by
        apply Real.sqrt_le_sqrt
        exact div_le_div_of_nonneg_right (by linarith) hD0.le
      linarith
  -- (4) assembling
  have hsum : (∑ q ∈ TF, F q) ≤ (1 + L / (D * s)) * (1 + L / (D * s)) := by
    rw [← hstep1]
    have h1 : (∑ q ∈ T, F q) ≤ ∑ q ∈ T, (1 + L / (D * s)) := Finset.sum_le_sum hcard
    have h2 : (∑ q ∈ T, (1 + L / (D * s))) = (T.card : ℝ) * (1 + L / (D * s)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (0 : ℝ) ≤ 1 + L / (D * s) := by linarith
    have h4 : (T.card : ℝ) * (1 + L / (D * s)) ≤ (1 + L / (D * s)) * (1 + L / (D * s)) :=
      mul_le_mul_of_nonneg_right hTcard h3
    linarith [h1, h4]
  -- (5) the arithmetic of the budget
  have hfin : Real.log x * ((1 + L / (D * s)) * (1 + L / (D * s))) ≤ ε * L / D := by
    have hlx : 0 < Real.log x := Real.log_pos hx
    have hx1 : 1 ≤ x := le_of_lt hx
    have hspos : (0 : ℝ) < D * s := by positivity
    have hxpow : x ^ (1 / 10 : ℝ) * x ^ (9 / 10 : ℝ) = x := by
      rw [← Real.rpow_add hx0]
      norm_num
    have hs_low : x ^ (1 / 20 : ℝ) ≤ s := by
      have h2 : x ^ (1 / 10 : ℝ) ≤ x / D := by
        rw [le_div_iff₀ hD0]
        calc x ^ (1 / 10 : ℝ) * D ≤ x ^ (1 / 10 : ℝ) * x ^ (9 / 10 : ℝ) :=
              mul_le_mul_of_nonneg_left hDg (Real.rpow_nonneg (le_of_lt hx0) _)
          _ = x := hxpow
      have h3 : x ^ (1 / 20 : ℝ) * x ^ (1 / 20 : ℝ) = x ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_add hx0]
        norm_num
      have h4 : (0 : ℝ) ≤ x ^ (1 / 20 : ℝ) := Real.rpow_nonneg (le_of_lt hx0) _
      nlinarith [h2, h3, h4, hs0, hxs]
    -- (a) the constant term
    have ha : Real.log x ≤ ε * L / D / 4 := by
      have h1 : x ^ (1 / 40 : ℝ) * D ≤ 2 * L := by
        have h2 : x ^ (1 / 40 : ℝ) * D ≤ x ^ (1 / 40 : ℝ) * x ^ (9 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left hDg (Real.rpow_nonneg (le_of_lt hx0) _)
        have h3 : x ^ (1 / 40 : ℝ) * x ^ (9 / 10 : ℝ) = x ^ (37 / 40 : ℝ) := by
          rw [← Real.rpow_add hx0]
          norm_num
        have h4 : x ^ (37 / 40 : ℝ) ≤ x ^ (19 / 20 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hx1
          norm_num
        rw [h3] at h2
        linarith
      calc Real.log x ≤ ε * x ^ (1 / 40 : ℝ) / 8 := hlog40
        _ ≤ ε * L / D / 4 := by
            field_simp
            nlinarith [h1, hε, hD0]
    -- (b) the linear term
    have hb1 : Real.log x * (L / (D * s)) ≤ ε * L / D / 8 := by
      have hlog_s : Real.log x / s ≤ ε / 8 := by
        rw [div_le_div_iff₀ hs0 (by norm_num : (0 : ℝ) < 8)]
        have h2 : 8 * Real.log x ≤ ε * x ^ (1 / 40 : ℝ) := by nlinarith [hlog40]
        have h3 : x ^ (1 / 40 : ℝ) ≤ s :=
          le_trans (by
            apply Real.rpow_le_rpow_of_exponent_le hx1
            norm_num) hs_low
        nlinarith [h2, h3, hε]
      calc Real.log x * (L / (D * s)) = (Real.log x / s) * (L / D) := by
            ring_nf
        _ ≤ (ε / 8) * (L / D) := mul_le_mul_of_nonneg_right hlog_s (by positivity)
        _ = ε * L / D / 8 := by ring
    -- (c) the quadratic term
    have hc1 : Real.log x * ((L / (D * s)) * (L / (D * s))) ≤ ε * L / D / 2 := by
      have hbsq : (L / (D * s)) * (L / (D * s)) = L * L / (D * x) := by
        have hDx : (D * s) * (D * s) = D * x := by
          have h1 : (D * s) * (D * s) = D * (D * (s * s)) := by ring
          rw [h1, hxs]
          field_simp
        rw [div_mul_div_comm, hDx]
      rw [hbsq]
      have hlogL : Real.log x * (L / x) ≤ ε / 2 := by
        have hLdef : L = x * Real.exp (-Real.sqrt (Real.log x)) := by
          rw [hL]
          unfold Task379.referenceLength
          rfl
        rw [hLdef]
        have h5 : x * Real.exp (-Real.sqrt (Real.log x)) / x =
            Real.exp (-Real.sqrt (Real.log x)) := by
          rw [div_eq_iff hx0.ne']
          ring
        rw [h5]
        exact hexpn
      calc Real.log x * (L * L / (D * x)) = (Real.log x * (L / x)) * (L / D) := by
            ring_nf
        _ ≤ (ε / 2) * (L / D) := mul_le_mul_of_nonneg_right hlogL (by positivity)
        _ = ε * L / D / 2 := by ring
    have hexpand : (1 + L / (D * s)) * (1 + L / (D * s)) =
        1 + 2 * (L / (D * s)) + (L / (D * s)) * (L / (D * s)) := by ring
    rw [hexpand]
    have hexpand2 : Real.log x * (1 + 2 * (L / (D * s)) + (L / (D * s)) * (L / (D * s))) =
        Real.log x + 2 * (Real.log x * (L / (D * s))) +
          Real.log x * ((L / (D * s)) * (L / (D * s))) := by ring
    rw [hexpand2]
    linarith [ha, hb1, hc1]
  calc Real.log x * (∑ q ∈ TF, F q) ≤ Real.log x * ((1 + L / (D * s)) * (1 + L / (D * s))) :=
        mul_le_mul_of_nonneg_left hsum (Real.log_pos hx).le
    _ ≤ ε * L / D := hfin

/-- The truncation of the model sum is the same at the ambient range `x` and at the
window top: both filters already force `q ≤ x` because `D ≥ 1`. -/
private theorem s145e_model_range {x : ℝ} (hx0 : 0 < x) {D : ℕ} (hD : 1 ≤ D) {z : ℕ} :
    ∀ f : ℕ → ℝ,
      (∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter
          (fun q : ℕ => q.Prime ∧ z ≤ q ∧ (D : ℝ) * q * q ≤ x), f q) =
        ∑ q ∈ (Finset.range (⌊(x + Task379.referenceLength x) / (D : ℝ)⌋₊ + 1)).filter
          (fun q : ℕ => q.Prime ∧ z ≤ q ∧ (D : ℝ) * q * q ≤ x), f q := by
  intro f
  have hL0 : 0 ≤ Task379.referenceLength x := by
    unfold Task379.referenceLength; positivity
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hset : (Finset.range (⌊x⌋₊ + 1)).filter
        (fun q : ℕ => q.Prime ∧ z ≤ q ∧ (D : ℝ) * q * q ≤ x)
      = (Finset.range (⌊(x + Task379.referenceLength x) / (D : ℝ)⌋₊ + 1)).filter
        (fun q : ℕ => q.Prime ∧ z ≤ q ∧ (D : ℝ) * q * q ≤ x) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, h2, h3, h4⟩
      refine ⟨?_, h2, h3, h4⟩
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (Nat.Prime.one_lt h2).le
      have hsq : (q : ℝ) * (q : ℝ) ≤ x := by nlinarith [h4, hq0, hD1, hDpos]
      have hqD : (q : ℝ) ≤ x / (D : ℝ) := by
        rw [le_div_iff₀ hDpos]
        nlinarith [h4, hq0, hq1, hDpos]
      have hle : x / (D : ℝ) ≤ (x + Task379.referenceLength x) / (D : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hDpos.le
      exact Nat.lt_succ_of_le (Nat.le_floor (le_trans hqD hle))
    · rintro ⟨-, h2, h3, h4⟩
      refine ⟨?_, h2, h3, h4⟩
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast Nat.Prime.one_le h2
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hsq : (q : ℝ) * (q : ℝ) ≤ x := by nlinarith [h4, hq0, hD1, hDpos]
      have hqx : (q : ℝ) ≤ x := by nlinarith
      exact Nat.lt_succ_of_le (Nat.le_floor hqx)
  rw [hset]

/-- The explicit largeness of `x` which every level of the recursion uses. -/
private theorem s145e_level_xbig {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      (1024 : ℝ) ≤ x ∧ 400 ≤ Real.log x ∧
      x ^ (19 / 20 : ℝ) ≤ Task379.referenceLength x ∧
      Real.log x ≤ ε * x ^ (1 / 40 : ℝ) / 8 ∧
      Real.log x * Real.exp (-Real.sqrt (Real.log x)) ≤ ε / 2 := by
  have hc : 0 < ε / 8 := by linarith
  refine ⟨max ((640 / ε) ^ (80 : ℕ))
    (max 1024 (Real.exp (max 400 ((54 / ε) ^ 2)))), ?_⟩
  intro x hx
  set M : ℝ := max 400 ((54 / ε) ^ 2) with hMdef
  have hA : ((640 / ε) ^ (80 : ℕ)) ≤ x := (le_max_left _ _).trans hx
  have hB2 : max 1024 (Real.exp M) ≤ x := (le_max_right _ _).trans hx
  have h1024 : (1024 : ℝ) ≤ x := (le_max_left _ _).trans hB2
  have hexpM : Real.exp M ≤ x := (le_max_right _ _).trans hB2
  have hlogM : M ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos M) hexpM
    rwa [Real.log_exp] at h
  have hlog400 : 400 ≤ Real.log x := le_trans (le_max_left _ _) hlogM
  have hx0 : 0 < x := by linarith
  refine ⟨h1024, hlog400, s145e_rl_ge hx0 hlog400, ?_, ?_⟩
  · have h80 : (80 / (ε / 8)) ^ (80 : ℕ) ≤ x := by
      have he : 80 / (ε / 8) = 640 / ε := by
        field_simp
        try ring
      rw [he]
      exact hA
    have h1 := s145e_log_le_rpow hc h80
    calc Real.log x ≤ ε / 8 * x ^ (1 / 40 : ℝ) := h1
      _ = ε * x ^ (1 / 40 : ℝ) / 8 := by ring
  · have h54 : (54 / ε) ^ 2 ≤ Real.log x := le_trans (le_max_right _ _) hlogM
    have ht0 : 0 < Real.log x := by linarith
    have hle := s145e_log_exp_neg_le ht0
    have hsqrt : 54 / ε ≤ Real.sqrt (Real.log x) := by
      rw [← Real.sqrt_sq (le_of_lt (by positivity : (0 : ℝ) < 54 / ε))]
      exact Real.sqrt_le_sqrt h54
    have hpos : (0 : ℝ) < 54 / ε := by positivity
    have h27 : 27 / Real.sqrt (Real.log x) ≤ 27 / (54 / ε) := by
      have h1 : (Real.sqrt (Real.log x))⁻¹ ≤ (54 / ε)⁻¹ := by
        rw [← one_div, ← one_div]
        exact one_div_le_one_div_of_le hpos hsqrt
      calc 27 / Real.sqrt (Real.log x) = 27 * (Real.sqrt (Real.log x))⁻¹ := by
            rw [div_eq_mul_inv]
        _ ≤ 27 * (54 / ε)⁻¹ := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 27 / (54 / ε) := by ring_nf
    calc Real.log x * Real.exp (-Real.sqrt (Real.log x))
        ≤ 27 / Real.sqrt (Real.log x) := hle
      _ ≤ 27 / (54 / ε) := h27
      _ = ε / 2 := by field_simp; ring

set_option maxHeartbeats 1600000 in
/-- The level recursion of the least prime count, by induction on the number of
Buchstab steps `k`. One step replaces the level count by the prime count of the window
plus the counts of the `q` rough children, replaces the level model by the prime
density plus the truncated sum of the child models, and pays for the sum of the
reciprocals of the level's primes with the weight `17`. -/
private theorem s145e_level_count_all (hPNT : s145r_PNTHyp) :
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ (D z : ℕ), 1 ≤ D →
      z.Prime → x ^ (1 / 10 : ℝ) < z → (D : ℝ) * z ≤ x →
      ⌊Real.log (x / (D : ℝ)) / Real.log (z : ℝ)⌋₊ ≤ k →
      ∀ a b : ℝ, x ≤ a → a ≤ b → b ≤ x + Task379.referenceLength x →
      |Real.log x * ((((ints (x / (D : ℝ))
            ((x + Task379.referenceLength x) / (D : ℝ))).filter
          (fun r : ℕ => 2 ≤ r ∧ z ≤ r.minFac ∧
            a < (D : ℝ) * r ∧ (D : ℝ) * r < b)).card : ℝ)) -
        (b - a) * (Real.log x / ((D : ℝ) * Real.log (z : ℝ)) *
          Task571.buchstabModel (Real.log (x / (D : ℝ)) / Real.log (z : ℝ)))| ≤
        ε * Task379.referenceLength x / ((D : ℝ) * 17 ^ k) := by
  intro k
  induction k with
  | zero =>
    intro ε hε
    refine ⟨1, fun x hx D z hD hz hzx hDz hfl a b ha hab hb => ?_⟩
    exfalso
    have hx0 : 0 < x := by linarith
    have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast hz.one_lt
    have hzlog : 0 < Real.log (z : ℝ) := Real.log_pos hz1
    have hu1 : Real.log (x / (D : ℝ)) / Real.log (z : ℝ) < 1 := by
      have h0 : ⌊Real.log (x / (D : ℝ)) / Real.log (z : ℝ)⌋₊ = 0 := Nat.le_zero.mp hfl
      have h := Nat.lt_floor_add_one (Real.log (x / (D : ℝ)) / Real.log (z : ℝ))
      rw [h0] at h
      simpa using h
    have hlog : Real.log (x / (D : ℝ)) < Real.log (z : ℝ) := by
      rw [div_lt_one hzlog] at hu1
      exact hu1
    have hlt : x / (D : ℝ) < (z : ℝ) := by
      by_contra hcon
      push_neg at hcon
      have h := Real.log_le_log (by positivity) hcon
      linarith
    rw [div_lt_iff₀ hDR] at hlt
    linarith
  | succ k ih =>
    intro ε hε
    have hεa : (0 : ℝ) < ε / 2000 := by linarith
    have hεb : (0 : ℝ) < ε / (4 * 17 ^ (k + 1)) := by positivity
    obtain ⟨X1, hX1⟩ := ih (ε / 2000) hεa
    obtain ⟨X2, hX2⟩ := s145e_level_prime' hPNT (ε / (4 * 17 ^ (k + 1))) hεb
    obtain ⟨X3, hX3⟩ := s145e_level_model (ε / (4 * 17 ^ (k + 1))) hεb
    obtain ⟨X4, hX4⟩ := s145e_level_xbig (ε := ε / (4 * 17 ^ (k + 1))) hεb
    refine ⟨max (max X1 X2) (max X3 X4), ?_⟩
    intro x hx D z hD hz hzx hDz hfl a b ha hab hb
    have hxX1 : X1 ≤ x := (le_max_left X1 X2).trans ((le_max_left _ _).trans hx)
    have hxX2 : X2 ≤ x := (le_max_right X1 X2).trans ((le_max_left _ _).trans hx)
    have hxX3 : X3 ≤ x := (le_max_left X3 X4).trans ((le_max_right _ _).trans hx)
    have hxX4 : X4 ≤ x := (le_max_right X3 X4).trans ((le_max_right _ _).trans hx)
    obtain ⟨hx1024, hlog400, hL19, hlog40, hexpn⟩ := hX4 x hxX4
    have hx0 : 0 < x := by linarith
    have hx1 : 1 < x := by linarith
    have hlx : 0 < Real.log x := Real.log_pos hx1
    have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hD1R : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast hz.one_lt
    have hz0 : (0 : ℝ) < (z : ℝ) := lt_trans zero_lt_one hz1
    have hzlog : 0 < Real.log (z : ℝ) := Real.log_pos hz1
    have hDg : (D : ℝ) ≤ x ^ (9 / 10 : ℝ) :=
      s145e_D_le_rpow hx0 (by omega : 0 < D) hz.pos hzx hDz
    set L : ℝ := Task379.referenceLength x with hL
    have hL0 : 0 ≤ L := by rw [hL]; unfold Task379.referenceLength; positivity
    have hba : b - a ≤ L := by rw [hL]; linarith
    have hba0 : 0 ≤ b - a := by linarith
    set u : ℝ := x / (D : ℝ) with hu
    set v : ℝ := (x + L) / (D : ℝ) with hv
    have hu0 : 0 < u := by rw [hu]; positivity
    have hv0 : 0 ≤ v := by rw [hv]; positivity
    set T : ℝ := ε * L / ((D : ℝ) * 17 ^ (k + 1)) with hT
    set CZ : ℝ := (((ints u v).filter (fun r : ℕ => 2 ≤ r ∧ z ≤ r.minFac ∧
      a < (D : ℝ) * r ∧ (D : ℝ) * r < b)).card : ℝ) with hCZ
    set PZ : ℝ := (((ints u v).filter (fun r : ℕ => r.Prime ∧ z ≤ r ∧
      a < (D : ℝ) * r ∧ (D : ℝ) * r < b)).card : ℝ) with hPZ
    set pterm : ℝ := Real.log x / ((D : ℝ) * Real.log u) with hpterm
    set MZ : ℝ := Real.log x / ((D : ℝ) * Real.log (z : ℝ)) *
      Task571.buchstabModel (Real.log u / Real.log (z : ℝ)) with hMZ
    set Cq : ℕ → ℝ := fun q => (((ints (u / q) (v / q)).filter
      (fun r : ℕ => 2 ≤ r ∧ q ≤ r.minFac ∧ a < ((D : ℝ) * q) * r ∧
        ((D : ℝ) * q) * r < b)).card : ℝ) with hCq
    set mq : ℕ → ℝ := fun q => Real.log x / ((D : ℝ) * q * Real.log q) *
      Task571.buchstabModel (Real.log (x / ((D : ℝ) * q)) / Real.log q) with hmq
    set Q : Finset ℕ := (Finset.range (⌊v⌋₊ + 1)).filter
      (fun q : ℕ => q.Prime ∧ z ≤ q) with hQ
    set QA : Finset ℕ := Q.filter (fun q : ℕ => (D : ℝ) * q * q ≤ x) with hQA
    set QB : Finset ℕ := Q.filter (fun q : ℕ => ¬ ((D : ℝ) * q * q ≤ x)) with hQB
    -- the prime part
    have hP : |Real.log x * PZ - (b - a) * pterm| ≤ T / 4 := by
      have h := hX2 x hxX2 D z hD hz hzx hDz a b ha hab hb
      have h1 : |Real.log x * PZ - (b - a) * pterm| ≤
          ε / (4 * 17 ^ (k + 1)) * Task379.referenceLength x / (D : ℝ) := by
        simpa [hPZ, hpterm, hu, hv] using h
      have h2 : ε / (4 * 17 ^ (k + 1)) * Task379.referenceLength x / (D : ℝ) = T / 4 := by
        rw [hT, hL]
        field_simp
        try ring
      rw [h2] at h1
      exact h1
    -- the children inside the model range
    have hchild : ∀ q ∈ QA,
        |Real.log x * Cq q - (b - a) * mq q| ≤
          ε / 2000 * L / ((D : ℝ) * q * 17 ^ k) := by
      intro q hq
      obtain ⟨hqQ, hqA⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hqP⟩ := Finset.mem_filter.mp hqQ
      have hqprime : q.Prime := hqP.1
      have hzq : z ≤ q := hqP.2
      have hq2 : 2 ≤ q := hqprime.two_le
      have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hDq1 : 1 ≤ D * q :=
        Nat.one_le_iff_ne_zero.mpr (by positivity : D * q ≠ 0)
      have hqx : x ^ (1 / 10 : ℝ) < (q : ℝ) :=
        lt_of_lt_of_le hzx (by exact_mod_cast hzq)
      have hDqq : ((D * q : ℕ) : ℝ) * q ≤ x := by
        rw [Nat.cast_mul]
        push_cast
        exact hqA
      have hflq : ⌊Real.log (x / ((D * q : ℕ) : ℝ)) / Real.log (q : ℝ)⌋₊ ≤ k := by
        have hDq0 : (0 : ℝ) < ((D * q : ℕ) : ℝ) := by
          rw [Nat.cast_mul]
          positivity
        have hqlog : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hqprime.one_lt)
        have hxqlog : Real.log (x / ((D * q : ℕ) : ℝ)) =
            Real.log (x / (D : ℝ)) - Real.log (q : ℝ) := by
          rw [Nat.cast_mul, Real.log_div hx0.ne' (by positivity),
            Real.log_div hx0.ne' hDR.ne', Real.log_mul hDR.ne' hq0.ne']
          ring
        have hU0 : 0 ≤ Real.log (x / (D : ℝ)) := by
          apply Real.log_nonneg
          rw [le_div_iff₀ hDR]
          have hz1re : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz.one_le
          nlinarith [hDz, hz1re, hDR]
        have hzlog' : Real.log (z : ℝ) ≤ Real.log (q : ℝ) :=
          Real.log_le_log hz0 (by exact_mod_cast hzq)
        have hmono : Real.log (x / ((D * q : ℕ) : ℝ)) / Real.log (q : ℝ) ≤
            Real.log (x / (D : ℝ)) / Real.log (z : ℝ) - 1 := by
          rw [hxqlog, sub_div, div_self hqlog.ne']
          have h1 : Real.log (x / (D : ℝ)) / Real.log (q : ℝ) ≤
              Real.log (x / (D : ℝ)) / Real.log (z : ℝ) :=
            div_le_div_of_nonneg_left hU0 hzlog hzlog'
          linarith
        have hu2 : Real.log (x / (D : ℝ)) / Real.log (z : ℝ) < (k : ℝ) + 2 := by
          have h := Nat.lt_floor_add_one (Real.log (x / (D : ℝ)) / Real.log (z : ℝ))
          have h2 : ((⌊Real.log (x / (D : ℝ)) / Real.log (z : ℝ)⌋₊ : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
            exact_mod_cast hfl
          linarith
        have hflt : ⌊Real.log (x / ((D * q : ℕ) : ℝ)) / Real.log (q : ℝ)⌋₊ < k + 1 := by
          rcases lt_or_ge (Real.log (x / ((D * q : ℕ) : ℝ)) / Real.log (q : ℝ)) 1 with h1 | h1
          · rw [Nat.floor_eq_zero.mpr (by linarith : Real.log (x / ((D * q : ℕ) : ℝ)) /
              Real.log (q : ℝ) < 1)]
            omega
          · have h2 : Real.log (x / ((D * q : ℕ) : ℝ)) / Real.log (q : ℝ) <
                ((k + 1 : ℕ) : ℝ) := by
              have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
              rw [hk1]
              linarith [hmono, hu2]
            exact (Nat.floor_lt (by linarith)).mpr h2
        omega
      have h := hX1 x hxX1 (D * q) q hDq1 hqprime hqx hDqq hflq a b ha hab hb
      have h5 : ε / 2000 * Task379.referenceLength x / (((D * q : ℕ) : ℝ) * 17 ^ k) =
          ε / 2000 * L / ((D : ℝ) * q * 17 ^ k) := by
        rw [hL, Nat.cast_mul]
        try field_simp
      rw [h5] at h
      simpa [hCq, hmq, hu, hv, Nat.cast_mul, div_div] using h
    have h2sum : (∑ q ∈ QA, |Real.log x * Cq q - (b - a) * mq q|) ≤ T / 4 := by
      have h1 : (∑ q ∈ QA, |Real.log x * Cq q - (b - a) * mq q|) ≤
          ∑ q ∈ QA, ε / 2000 * L / ((D : ℝ) * q * 17 ^ k) := Finset.sum_le_sum hchild
      have h2 : (∑ q ∈ QA, ε / 2000 * L / ((D : ℝ) * q * 17 ^ k)) =
          ε / 2000 * L / 17 ^ k / (D : ℝ) * (∑ q ∈ QA, 1 / (q : ℝ)) := by
        have hsplit : ∀ q : ℕ, ε / 2000 * L / ((D : ℝ) * q * 17 ^ k) =
            (ε / 2000 * L / 17 ^ k / (D : ℝ)) * (1 / (q : ℝ)) := by
          intro q
          field_simp
          try ring
        simp only [hsplit]
        rw [Finset.mul_sum]
      have h3 : (∑ q ∈ QA, 1 / (q : ℝ)) ≤ 18 := by
        have hsub : QA ⊆ insert z ((Finset.Ioc z ⌊x⌋₊).filter Nat.Prime) := by
          intro q hq
          obtain ⟨hqQ, hqA⟩ := Finset.mem_filter.mp hq
          obtain ⟨hqrange, hqP⟩ := Finset.mem_filter.mp hqQ
          have hqprime : q.Prime := hqP.1
          have hzq : z ≤ q := hqP.2
          have hqx : (q : ℝ) ≤ x := by
            have hsq : ((q : ℝ)) * ((q : ℝ)) ≤ x := by nlinarith
            have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqprime.one_le
            nlinarith
          have hqx' : q ≤ ⌊x⌋₊ := Nat.le_floor hqx
          rcases eq_or_lt_of_le hzq with h | h
          · rw [← h]
            exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h, hqx'⟩, hqprime⟩)
        have hle1 : (∑ q ∈ QA, 1 / (q : ℝ)) ≤
            ∑ q ∈ insert z ((Finset.Ioc z ⌊x⌋₊).filter Nat.Prime), 1 / (q : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro q _ _
          have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
          exact div_nonneg (by norm_num) hq0
        have hsplit : (∑ q ∈ insert z ((Finset.Ioc z ⌊x⌋₊).filter Nat.Prime), 1 / (q : ℝ))
            = 1 / (z : ℝ) + ∑ q ∈ (Finset.Ioc z ⌊x⌋₊).filter Nat.Prime, 1 / (q : ℝ) := by
          rw [Finset.sum_insert]
          simp
        have hzW : z ≤ ⌊x⌋₊ := by
          apply Nat.le_floor
          have hzR : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg z
          nlinarith [hDz, hD1R, hzR]
        have hpm : (∑ q ∈ (Finset.Ioc z ⌊x⌋₊).filter Nat.Prime, 1 / (q : ℝ)) ≤ 17 := by
          apply s145e_prime_mass (x := x) (by linarith) (y := z) (W := ⌊x⌋₊) hzW
          · have h := Real.log_lt_log (Real.rpow_pos_of_pos hx0 _) hzx
            rw [Real.log_rpow hx0] at h
            linarith
          · have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (le_of_lt hx0)
            have h1 : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by
              have h2 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by
                have h3 : (1 : ℝ) ≤ x := le_of_lt hx1
                simpa using h3)
              exact_mod_cast (by omega : 0 < ⌊x⌋₊)
            exact Real.log_le_log h1 hle
        have hz1' : 1 / (z : ℝ) ≤ 1 := by
          rw [div_le_one hz0]
          exact_mod_cast hz.one_le
        rw [hsplit] at hle1
        linarith [hle1, hpm, hz1']
      rw [h2] at h1
      have h4 : ε / 2000 * L / 17 ^ k / (D : ℝ) * (∑ q ∈ QA, 1 / (q : ℝ)) ≤ T / 4 := by
        have h17k : (0 : ℝ) < 17 ^ k := by positivity
        have hc0 : (0 : ℝ) ≤ ε / 2000 * L / 17 ^ k / (D : ℝ) := by positivity
        have hstep : ε / 2000 * L / 17 ^ k / (D : ℝ) * (∑ q ∈ QA, 1 / (q : ℝ)) ≤
            ε / 2000 * L / 17 ^ k / (D : ℝ) * 18 :=
          mul_le_mul_of_nonneg_left h3 hc0
        have hpow : (17 : ℝ) ^ (k + 1) = 17 ^ k * 17 := pow_succ 17 k
        have hEq : ε / 2000 * L / 17 ^ k / (D : ℝ) * 18 =
            ε * L / ((D : ℝ) * (17 ^ k * 17)) / 4 * (18 * 68 / 2000) := by
          field_simp
          try ring
        have hfac : 18 * 68 / 2000 ≤ (1 : ℝ) := by norm_num
        have hpos : (0 : ℝ) ≤ ε * L / ((D : ℝ) * (17 ^ k * 17)) / 4 := by positivity
        have hfin : ε / 2000 * L / 17 ^ k / (D : ℝ) * 18 ≤
            ε * L / ((D : ℝ) * (17 ^ k * 17)) / 4 := by
          rw [hEq]
          calc ε * L / ((D : ℝ) * (17 ^ k * 17)) / 4 * (18 * 68 / 2000)
              ≤ ε * L / ((D : ℝ) * (17 ^ k * 17)) / 4 * 1 :=
                mul_le_mul_of_nonneg_left hfac hpos
            _ = ε * L / ((D : ℝ) * (17 ^ k * 17)) / 4 := by ring
        rw [hT, hpow]
        linarith
      linarith [h1, h4]
    -- the model part: the truncated sum of the child models is the level model
    have hM : |(b - a) * (∑ q ∈ QA, mq q) - (b - a) * (MZ - pterm)| ≤ T / 4 := by
      have hMform : (b - a) * (∑ q ∈ QA, mq q) - (b - a) * (MZ - pterm)
          = (b - a) * ((∑ q ∈ QA, mq q) - (MZ - pterm)) := by ring
      rw [hMform]
      have hm := hX3 x hxX3 D z hD hz hzx
      have hrange := s145e_model_range (D := D) (z := z) hx0 hD mq
      have hQAeq : (∑ q ∈ (Finset.range (⌊v⌋₊ + 1)).filter
          (fun q : ℕ => q.Prime ∧ z ≤ q ∧ (D : ℝ) * q * q ≤ x), mq q) =
          ∑ q ∈ QA, mq q := by
        rw [hQA, hQ, Finset.filter_filter]
        congr 1
        ext q
        simp only [Finset.mem_filter]
        tauto
      have hsum_eq : (∑ q ∈ QA, mq q) = (∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter
          (fun q : ℕ => q.Prime ∧ z ≤ q ∧ (D : ℝ) * q * q ≤ x), mq q) := by
        rw [← hQAeq, ← hrange]
      have h1 : |(∑ q ∈ QA, mq q) - (MZ - pterm)| ≤
          ε / (4 * 17 ^ (k + 1)) / (D : ℝ) := by
        rw [hsum_eq]
        simpa [hMZ, hpterm, hu] using hm
      have h2 : |(b - a) * ((∑ q ∈ QA, mq q) - (MZ - pterm))| =
          (b - a) * |(∑ q ∈ QA, mq q) - (MZ - pterm)| := by
        rw [abs_mul, abs_of_nonneg hba0]
      rw [h2]
      calc (b - a) * |(∑ q ∈ QA, mq q) - (MZ - pterm)|
          ≤ L * (ε / (4 * 17 ^ (k + 1)) / (D : ℝ)) :=
            mul_le_mul hba h1 (abs_nonneg _) hL0
        _ = T / 4 := by rw [hT]; field_simp; try ring
    -- the tail
    have hB : |Real.log x * (∑ q ∈ QB, Cq q)| ≤ T / 4 := by
      have hsum_nonneg : 0 ≤ ∑ q ∈ QB, Cq q :=
        Finset.sum_nonneg (fun q _ => by rw [hCq]; positivity)
      have h := s145e_tail_sum (x := x) (a := a) (b := b) hx1 ha hab hb hD1R hz hzx hDz hεb
        hL19 hDg hlog40 hexpn
      have h1 : Real.log x * (∑ q ∈ QB, Cq q) ≤
          ε / (4 * 17 ^ (k + 1)) * Task379.referenceLength x / (D : ℝ) := by
        simpa [hQB, hQ, hv, hL, hCq, hu] using h
      rw [abs_of_nonneg (mul_nonneg hlx.le hsum_nonneg)]
      calc Real.log x * (∑ q ∈ QB, Cq q)
          ≤ ε / (4 * 17 ^ (k + 1)) * Task379.referenceLength x / (D : ℝ) := h1
        _ = T / 4 := by rw [hT, hL]; field_simp; try ring
    -- the assembly
    have hrough := s145e_rough_split (D := (D : ℝ)) (a := a) (b := b) hDR hu0 hv0 (q := z) hz
    have hCsplit : CZ = PZ + ((∑ q ∈ QA, Cq q) + ∑ q ∈ QB, Cq q) := by
      have hsplit : (∑ q ∈ QA, Cq q) + ∑ q ∈ QB, Cq q = ∑ q ∈ Q, Cq q := by
        rw [hQA, hQB]
        exact Finset.sum_filter_add_sum_filter_not Q
          (fun q : ℕ => (D : ℝ) * q * q ≤ x) Cq
      rw [hsplit]
      exact hrough
    have hid : Real.log x * CZ - (b - a) * MZ =
        (Real.log x * PZ - (b - a) * pterm)
        + (∑ q ∈ QA, (Real.log x * Cq q - (b - a) * mq q))
        + ((b - a) * (∑ q ∈ QA, mq q) - (b - a) * (MZ - pterm))
        + Real.log x * (∑ q ∈ QB, Cq q) := by
      rw [hCsplit]
      have e1 : Real.log x * (PZ + ((∑ q ∈ QA, Cq q) + ∑ q ∈ QB, Cq q)) =
          Real.log x * PZ + (∑ q ∈ QA, Real.log x * Cq q)
            + Real.log x * (∑ q ∈ QB, Cq q) := by
        rw [mul_add, mul_add, Finset.mul_sum]
        ring
      have e2 : (∑ q ∈ QA, (Real.log x * Cq q - (b - a) * mq q)) =
          (∑ q ∈ QA, Real.log x * Cq q) - (b - a) * (∑ q ∈ QA, mq q) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
      rw [e1, e2]
      ring
    have habs : |Real.log x * CZ - (b - a) * MZ| ≤
        |Real.log x * PZ - (b - a) * pterm|
        + (∑ q ∈ QA, |Real.log x * Cq q - (b - a) * mq q|)
        + |(b - a) * (∑ q ∈ QA, mq q) - (b - a) * (MZ - pterm)|
        + |Real.log x * (∑ q ∈ QB, Cq q)| := by
      have h4 := Finset.abs_sum_le_sum_abs
        (fun q => Real.log x * Cq q - (b - a) * mq q) QA
      have t1 := abs_add_le (Real.log x * PZ - (b - a) * pterm
        + (∑ q ∈ QA, (Real.log x * Cq q - (b - a) * mq q))
        + ((b - a) * (∑ q ∈ QA, mq q) - (b - a) * (MZ - pterm)))
        (Real.log x * (∑ q ∈ QB, Cq q))
      have t2 := abs_add_le (Real.log x * PZ - (b - a) * pterm
        + (∑ q ∈ QA, (Real.log x * Cq q - (b - a) * mq q)))
        ((b - a) * (∑ q ∈ QA, mq q) - (b - a) * (MZ - pterm))
      have t3 := abs_add_le (Real.log x * PZ - (b - a) * pterm)
        (∑ q ∈ QA, (Real.log x * Cq q - (b - a) * mq q))
      rw [hid]
      linarith
    have hT4 : T / 4 + T / 4 + T / 4 + T / 4 = T := by ring
    linarith [habs, hP, h2sum, hM, hB, hT4]

/-- LEAF: MMS page 11 bottom display, after the proved least prime identity:
for each least prime q at least p one of m equal to n over d, the count of m
over q rough at q at modulus d q, at most x to the nine tenths, from the
hypothesis by a bounded depth recursion, summed over q; q squared above x over
d and prime powers are negligible. Class HARD. -/
private theorem s145e_leastPrime_count (hPNT : s145r_PNTHyp) :
    ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ p ∈ primeTriples x,
      ∀ a b : ℝ, x ≤ a → a ≤ b → b ≤ x + Task379.referenceLength x →
      |Real.log x * (∑ n ∈ ints x (x + Task379.referenceLength x),
          if tripleProduct p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b then
            (if (n / tripleProduct p).Prime then 0 else
              if (p.1 : ℝ) ≤ ((n / tripleProduct p).minFac : ℝ) then
                Task361.roughIndicator (n / tripleProduct p / (n / tripleProduct p).minFac)
                  (n / tripleProduct p).minFac else 0) else 0) -
          (b - a) * (∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ p.1 ≤ q ∧ (tripleProduct p : ℝ) * q * q ≤ x), Real.log x / ((tripleProduct p : ℝ) * q * Real.log q) * Task571.buchstabModel (Real.log (x / ((tripleProduct p : ℝ) * q)) / Real.log q))| ≤
        ε * Task379.referenceLength x / tripleProduct p := by
  intro ε hε
  have hε4 : (0 : ℝ) < ε / 4 := by linarith
  obtain ⟨X1, hX1⟩ := s145e_level_count_all hPNT 9 (ε / 4) hε4
  obtain ⟨X2, hX2⟩ := s145e_level_model (ε / 4) hε4
  obtain ⟨X3, hX3⟩ := s145e_level_prime' hPNT (ε / 4) hε4
  refine ⟨max (max X1 X2) (max X3 1024), fun x hx p hp a b ha hab hb => ?_⟩
  have hxX1 : X1 ≤ x := (le_max_left X1 X2).trans ((le_max_left _ _).trans hx)
  have hxX2 : X2 ≤ x := (le_max_right X1 X2).trans ((le_max_left _ _).trans hx)
  have hxX3 : X3 ≤ x := (le_max_left X3 1024).trans ((le_max_right _ _).trans hx)
  have hx1024 : (1024 : ℝ) ≤ x := (le_max_right X3 1024).trans ((le_max_right _ _).trans hx)
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hp1 : p.1.Prime := (mem_filter.mp hp).2.1
  have hp1gt : x ^ (1 / 10 : ℝ) < (p.1 : ℝ) := (mem_filter.mp hp).2.2.2.2.1
  have hp1pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp1.pos
  have hp1log : 0 < Real.log (p.1 : ℝ) := Real.log_pos (by exact_mod_cast hp1.one_lt)
  have hdpos : 0 < tripleProduct p := tripleProduct_pos hp
  have hdR : (0 : ℝ) < (tripleProduct p : ℝ) := by exact_mod_cast hdpos
  have hL0 : 0 ≤ Task379.referenceLength x := by
    unfold Task379.referenceLength; positivity
  have hdp : (tripleProduct p : ℝ) * p.1 ≤ x :=
    (Real.log_le_log_iff (by positivity) hx0).mp (s145r_triple_logs hx1 hp).2
  have hba : b - a ≤ Task379.referenceLength x := by linarith
  have hba0 : 0 ≤ b - a := by linarith
  -- the depth is at most nine
  have hfl : ⌊Real.log (x / (tripleProduct p : ℝ)) / Real.log (p.1 : ℝ)⌋₊ ≤ 9 := by
    have hd1 : (1 : ℝ) ≤ (tripleProduct p : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hdpos.ne')
    have h1 : Real.log (x / (tripleProduct p : ℝ)) ≤ Real.log x := by
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hdR]
      nlinarith [hd1, hx0, hdR]
    have h2 : Real.log x / 10 < Real.log (p.1 : ℝ) := by
      have h := Real.log_lt_log (Real.rpow_pos_of_pos hx0 _) hp1gt
      rw [Real.log_rpow hx0] at h
      linarith
    have h3 : Real.log (x / (tripleProduct p : ℝ)) / Real.log (p.1 : ℝ) < 10 := by
      rw [div_lt_iff₀ hp1log]
      linarith
    have hp1one : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp1.one_le
    have hnonneg : (0 : ℝ) ≤ Real.log (x / (tripleProduct p : ℝ)) / Real.log (p.1 : ℝ) := by
      apply div_nonneg _ hp1log.le
      apply Real.log_nonneg
      rw [le_div_iff₀ hdR]
      nlinarith [hdp, hp1one, hdR]
    have h4 : ⌊Real.log (x / (tripleProduct p : ℝ)) / Real.log (p.1 : ℝ)⌋₊ < 10 :=
      (Nat.floor_lt hnonneg).mpr h3
    omega
  -- the level objects
  set C : ℝ := (((ints (x / (tripleProduct p : ℝ))
      ((x + Task379.referenceLength x) / (tripleProduct p : ℝ))).filter
      (fun r : ℕ => 2 ≤ r ∧ p.1 ≤ r.minFac ∧ a < (tripleProduct p : ℝ) * r ∧
        (tripleProduct p : ℝ) * r < b)).card : ℝ) with hC
  set P : ℝ := (((ints (x / (tripleProduct p : ℝ))
      ((x + Task379.referenceLength x) / (tripleProduct p : ℝ))).filter
      (fun r : ℕ => r.Prime ∧ p.1 ≤ r ∧ a < (tripleProduct p : ℝ) * r ∧
        (tripleProduct p : ℝ) * r < b)).card : ℝ) with hP
  set Mz : ℝ := Real.log x / ((tripleProduct p : ℝ) * Real.log (p.1 : ℝ)) *
      Task571.buchstabModel (Real.log (x / (tripleProduct p : ℝ)) / Real.log (p.1 : ℝ)) with hMz
  set qterm : ℝ := Real.log x /
      ((tripleProduct p : ℝ) * Real.log (x / (tripleProduct p : ℝ))) with hqterm
  set S : ℝ := ∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter
      (fun q : ℕ => q.Prime ∧ p.1 ≤ q ∧ (tripleProduct p : ℝ) * q * q ≤ x),
      Real.log x / ((tripleProduct p : ℝ) * q * Real.log q) *
        Task571.buchstabModel (Real.log (x / ((tripleProduct p : ℝ) * q)) / Real.log q) with hS
  have hM : (∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ p.1 ≤ q ∧ (tripleProduct p : ℝ) * q * q ≤ x), Real.log x / ((tripleProduct p : ℝ) * q * Real.log q) * Task571.buchstabModel (Real.log (x / ((tripleProduct p : ℝ) * q)) / Real.log q)) = S := by
    rw [hS]
  -- the three estimates
  have hlev : |Real.log x * C - (b - a) * Mz| ≤
      ε / 4 * Task379.referenceLength x / ((tripleProduct p : ℝ) * 17 ^ 9) := by
    have h := hX1 x hxX1 (tripleProduct p) p.1 (by omega) hp1 hp1gt hdp hfl a b ha hab hb
    simpa [hC, hMz] using h
  have hlev' : |Real.log x * C - (b - a) * Mz| ≤
      ε / 4 * Task379.referenceLength x / (tripleProduct p : ℝ) := by
    refine le_trans hlev ?_
    have h17 : (1 : ℝ) ≤ 17 ^ 9 := by norm_num
    have hEL : (0 : ℝ) ≤ ε / 4 * Task379.referenceLength x := by positivity
    have hstep : (tripleProduct p : ℝ) ≤ (tripleProduct p : ℝ) * 17 ^ 9 := by
      nlinarith [hdR, h17]
    exact div_le_div_of_nonneg_left hEL hdR hstep
  have hmod : |S - (Mz - qterm)| ≤ ε / 4 / (tripleProduct p : ℝ) := by
    have h := hX2 x hxX2 (tripleProduct p) p.1 (by omega) hp1 hp1gt
    simpa [hS, hMz, hqterm] using h
  have hPvacf : (ints (x / (tripleProduct p : ℝ))
      ((x + Task379.referenceLength x) / (tripleProduct p : ℝ))).filter
      (fun r : ℕ => r.Prime ∧ p.1 ≤ r ∧ a < (tripleProduct p : ℝ) * r ∧
        (tripleProduct p : ℝ) * r < b) =
      (ints (x / (tripleProduct p : ℝ))
      ((x + Task379.referenceLength x) / (tripleProduct p : ℝ))).filter
      (fun r : ℕ => r.Prime ∧ a < (tripleProduct p : ℝ) * r ∧
        (tripleProduct p : ℝ) * r < b) := by
    apply Finset.filter_congr
    intro r _
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h3.1, h3.2⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ?_, h2, h3⟩
      by_contra hlt
      push_neg at hlt
      have h2' : (r : ℝ) < (p.1 : ℝ) := by exact_mod_cast hlt
      have h3' : (tripleProduct p : ℝ) * r < (tripleProduct p : ℝ) * p.1 := by nlinarith
      linarith [hdp, ha]
  have hPvac : (((ints (x / (tripleProduct p : ℝ))
      ((x + Task379.referenceLength x) / (tripleProduct p : ℝ))).filter
      (fun r : ℕ => r.Prime ∧ p.1 ≤ r ∧ a < (tripleProduct p : ℝ) * r ∧
        (tripleProduct p : ℝ) * r < b)).card : ℝ) =
      (((ints (x / (tripleProduct p : ℝ))
      ((x + Task379.referenceLength x) / (tripleProduct p : ℝ))).filter
      (fun r : ℕ => r.Prime ∧ a < (tripleProduct p : ℝ) * r ∧
        (tripleProduct p : ℝ) * r < b)).card : ℝ) := by
    rw [hPvacf]
  have hpr : |(b - a) * qterm - Real.log x * P| ≤
      ε / 4 * Task379.referenceLength x / (tripleProduct p : ℝ) := by
    have h := hX3 x hxX3 (tripleProduct p) p.1 (by omega) hp1 hp1gt hdp a b ha hab hb
    have h1 : |Real.log x * P - (b - a) * qterm| ≤
        ε / 4 * Task379.referenceLength x / (tripleProduct p : ℝ) := by
      simpa [hP, hqterm, hPvac] using h
    rwa [abs_sub_comm]
  -- the split of the leaf count
  have hSLCP :
      (∑ n ∈ ints x (x + Task379.referenceLength x),
        if tripleProduct p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b then
          (if (n / tripleProduct p).Prime then 0 else
            if (p.1 : ℝ) ≤ ((n / tripleProduct p).minFac : ℝ) then
              Task361.roughIndicator (n / tripleProduct p / (n / tripleProduct p).minFac)
                (n / tripleProduct p).minFac else 0) else 0) = C - P := by
    have hrec := s145e_leastPrime_recursion hx1 hp a b
    have hrough := s145e_rough_split (D := (tripleProduct p : ℝ))
      (u := x / (tripleProduct p : ℝ))
      (v := (x + Task379.referenceLength x) / (tripleProduct p : ℝ))
      (a := a) (b := b) hdR (by positivity) (by positivity) (q := p.1) hp1
    have h2 : C = P + ((∑ q ∈ (Finset.range
        (⌊(x + Task379.referenceLength x) / (tripleProduct p : ℝ)⌋₊ + 1)).filter
          (fun q : ℕ => q.Prime ∧ p.1 ≤ q),
          (((ints ((x / (tripleProduct p : ℝ)) / q)
            (((x + Task379.referenceLength x) / (tripleProduct p : ℝ)) / q)).filter
            (fun r : ℕ => 2 ≤ r ∧ q ≤ r.minFac ∧
              a < ((tripleProduct p : ℝ) * q) * r ∧
              ((tripleProduct p : ℝ) * q) * r < b)).card : ℝ))) := by
      rw [hC, hP]
      exact hrough
    rw [hrec, h2]
    simp only [div_div]
    ring
  -- assembling
  have hid : Real.log x *
      (∑ n ∈ ints x (x + Task379.referenceLength x),
        if tripleProduct p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b then
          (if (n / tripleProduct p).Prime then 0 else
            if (p.1 : ℝ) ≤ ((n / tripleProduct p).minFac : ℝ) then
              Task361.roughIndicator (n / tripleProduct p / (n / tripleProduct p).minFac)
                (n / tripleProduct p).minFac else 0) else 0) -
      (b - a) * (∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ p.1 ≤ q ∧ (tripleProduct p : ℝ) * q * q ≤ x), Real.log x / ((tripleProduct p : ℝ) * q * Real.log q) * Task571.buchstabModel (Real.log (x / ((tripleProduct p : ℝ) * q)) / Real.log q)) =
      (Real.log x * C - (b - a) * Mz) + ((b - a) * qterm - Real.log x * P)
        - (b - a) * (S - (Mz - qterm)) := by
    rw [hSLCP, hM]
    ring
  have h3 : |(b - a) * (S - (Mz - qterm))| ≤
      ε / 4 * Task379.referenceLength x / (tripleProduct p : ℝ) := by
    rw [abs_mul, abs_of_nonneg hba0]
    calc (b - a) * |S - (Mz - qterm)|
        ≤ Task379.referenceLength x * (ε / 4 / (tripleProduct p : ℝ)) :=
          mul_le_mul hba hmod (abs_nonneg _) hL0
      _ = ε / 4 * Task379.referenceLength x / (tripleProduct p : ℝ) := by ring
  rw [hid]
  have t1 := abs_add_le (Real.log x * C - (b - a) * Mz)
    ((b - a) * qterm - Real.log x * P)
  have t2 := abs_add_le ((Real.log x * C - (b - a) * Mz) + ((b - a) * qterm - Real.log x * P))
    (-((b - a) * (S - (Mz - qterm))))
  have t3 : abs (-((b - a) * (S - (Mz - qterm)))) = abs ((b - a) * (S - (Mz - qterm))) :=
    abs_neg _
  rw [t3] at t2
  have hsum3 : |Real.log x * C - (b - a) * Mz| + |(b - a) * qterm - Real.log x * P|
      + |(b - a) * (S - (Mz - qterm))| ≤
      ε / 4 * Task379.referenceLength x / (tripleProduct p : ℝ)
        + ε / 4 * Task379.referenceLength x / (tripleProduct p : ℝ)
        + ε / 4 * Task379.referenceLength x / (tripleProduct p : ℝ) := by
    linarith [hlev', hpr, h3]
  have hfin : ε / 4 * Task379.referenceLength x / (tripleProduct p : ℝ)
        + ε / 4 * Task379.referenceLength x / (tripleProduct p : ℝ)
        + ε / 4 * Task379.referenceLength x / (tripleProduct p : ℝ)
      ≤ ε * Task379.referenceLength x / (tripleProduct p : ℝ) := by
    have heq : ε * Task379.referenceLength x / (tripleProduct p : ℝ)
        = 4 * (ε / 4 * Task379.referenceLength x / (tripleProduct p : ℝ)) := by ring
    rw [heq]
    have hnon : (0 : ℝ) ≤ ε / 4 * Task379.referenceLength x / (tripleProduct p : ℝ) := by
      positivity
    linarith
  have hconv : |Real.log x * C - (b - a) * Mz + ((b - a) * qterm - Real.log x * P)
      - (b - a) * (S - (Mz - qterm))|
      = |(Real.log x * C - (b - a) * Mz + ((b - a) * qterm - Real.log x * P))
          + (-((b - a) * (S - (Mz - qterm))))| := by rw [sub_eq_add_neg]
  rw [hconv]
  have hstep1 :
      |(Real.log x * C - (b - a) * Mz + ((b - a) * qterm - Real.log x * P))
          + (-((b - a) * (S - (Mz - qterm))))|
      ≤ |Real.log x * C - (b - a) * Mz| + |(b - a) * qterm - Real.log x * P|
        + |(b - a) * (S - (Mz - qterm))| := by
    have h1 := abs_add_le
      (Real.log x * C - (b - a) * Mz + ((b - a) * qterm - Real.log x * P))
      (-((b - a) * (S - (Mz - qterm))))
    rw [abs_neg] at h1
    have h2 := abs_add_le (Real.log x * C - (b - a) * Mz)
      ((b - a) * qterm - Real.log x * P)
    linarith [h1, h2]
  exact le_trans hstep1 (le_trans hsum3 hfin)

/- Proof plan for the LEAF below: Remove the least prime factor q of m, at least p one, and recurse on
m over q, rough at q, at most nine levels since every factor exceeds x to the one
tenth; the last prime lies in a short interval at scale at least x to the one
tenth, where the hypothesis applies with modulus d times the removed primes, at
most x to the nine tenths; prime powers and the boundary of the ordering cost
o of the reference length over d; the prime sums over the removed primes become
the Buchstab integrals by partial summation, and the sum of the errors over the
removed primes is bounded by a power of the reciprocal prime mass. -/
/-- PROVED: MMS page 11 bottom display, Buchstab recursion for the composite
rough cofactors m equal to n over d, density buchstab of u minus one over u
divided by log p one with u frozen at log of x over d over log p one.
Class HARD. Ported, as private helpers above, from the complete in-tree
argument of Ternary/Feed1122Decomp581bS145e, which imports this file and so
cannot be imported here. -/
theorem s145r_compositeCofactor_count (hPNT : s145r_PNTHyp) :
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
  set M : ℝ := (∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ p.1 ≤ q ∧ (tripleProduct p : ℝ) * q * q ≤ x), Real.log x / ((tripleProduct p : ℝ) * q * Real.log q) * Task571.buchstabModel (Real.log (x / ((tripleProduct p : ℝ) * q)) / Real.log q))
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

/-- The rough cofactor count is the prime part plus the composite part.
Derived first Buchstab step, MMS page 11 bottom display. -/
theorem s145r_count_split (x a b : ℝ) (p : ℕ × ℕ × ℕ) :
    (∑ n ∈ ints x (x + Task379.referenceLength x),
        if tripleProduct p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b then
          Task361.roughIndicator (n / tripleProduct p) p.1 else 0) =
      (∑ n ∈ ints x (x + Task379.referenceLength x),
        if tripleProduct p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b then
          (if (n / tripleProduct p).Prime then
            Task361.roughIndicator (n / tripleProduct p) p.1 else 0) else 0) +
      (∑ n ∈ ints x (x + Task379.referenceLength x),
        if tripleProduct p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b then
          (if (n / tripleProduct p).Prime then 0 else
            Task361.roughIndicator (n / tripleProduct p) p.1) else 0) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> simp

/-- roughCount_of_shortIntervalPNT from the two leaves above.
CONDITIONAL ON s145r_primeCofactor_count and s145r_compositeCofactor_count,
each itself conditional on the cited hypothesis. -/
theorem roughCount_of_shortIntervalPNT_of_s145_leaves
    (hPNT : ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ d : ℕ, 1 ≤ d →
      (d : ℝ) ≤ x ^ (9 / 10 : ℝ) → ∀ a b : ℝ, x ≤ a → a ≤ b →
      b ≤ x + Task379.referenceLength x →
      |Real.log (x / d) * (((ints (x / d) ((x + Task379.referenceLength x) / d)).filter
          (fun m : ℕ => m.Prime ∧ a < (d : ℝ) * m ∧ (d : ℝ) * m < b)).card : ℝ) -
          (b - a) / d| ≤ ε * Task379.referenceLength x / d) :
    ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ p ∈ primeTriples x,
      ∀ a b : ℝ, x ≤ a → a ≤ b → b ≤ x + Task379.referenceLength x →
      |Real.log x * (∑ n ∈ ints x (x + Task379.referenceLength x),
          if tripleProduct p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b then
            Task361.roughIndicator (n / tripleProduct p) p.1 else 0) -
          (b - a) * cofactorModel x p| ≤
        ε * Task379.referenceLength x / tripleProduct p := by
  intro ε hε
  obtain ⟨X₁, h₁⟩ := s145r_primeCofactor_count hPNT (ε / 2) (by linarith)
  obtain ⟨X₂, h₂⟩ := s145r_compositeCofactor_count hPNT (ε / 2) (by linarith)
  refine ⟨max X₁ X₂, fun x hx p hp a b ha hab hb => ?_⟩
  have e1 := h₁ x ((le_max_left _ _).trans hx) p hp a b ha hab hb
  have e2 := h₂ x ((le_max_right _ _).trans hx) p hp a b ha hab hb
  rw [s145r_count_split]
  set A := ∑ n ∈ ints x (x + Task379.referenceLength x),
        if tripleProduct p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b then
          (if (n / tripleProduct p).Prime then
            Task361.roughIndicator (n / tripleProduct p) p.1 else 0) else 0
  set B := ∑ n ∈ ints x (x + Task379.referenceLength x),
        if tripleProduct p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b then
          (if (n / tripleProduct p).Prime then 0 else
            Task361.roughIndicator (n / tripleProduct p) p.1) else 0
  set P := Real.log x / ((tripleProduct p : ℝ) * Real.log (x / tripleProduct p))
  have hsplit : Real.log x * (A + B) - (b - a) * cofactorModel x p =
      (Real.log x * A - (b - a) * P) +
        (Real.log x * B - (b - a) * (cofactorModel x p - P)) := by ring
  rw [hsplit]
  have hh := abs_add_le (Real.log x * A - (b - a) * P)
    (Real.log x * B - (b - a) * (cofactorModel x p - P))
  have he : ε / 2 * Task379.referenceLength x / tripleProduct p +
      ε / 2 * Task379.referenceLength x / tripleProduct p =
      ε * Task379.referenceLength x / tripleProduct p := by ring
  linarith

end LeanLab.Ternary.MMS.Task581.Feed1122