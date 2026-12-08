/-
P0088 page 10 Lemma 3.1, counterexample support at y = sqrt x.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Real
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- For n at least one, the divisor sum with M = 1 and w = 1 equals one. -/
lemma coeff_M1_eq_one (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors.filter (fun d : ℕ => (1 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 1),
      (fun _ : ℕ => (1 : ℂ)) d) = 1 := by
  have h : n.divisors.filter (fun d : ℕ => (1 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 1) = {1} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, hn0⟩, h1, h2⟩
      have h3 : d < 2 := by exact_mod_cast (by linarith : (d : ℝ) < 2)
      have h4 : 1 ≤ d := by exact_mod_cast h1
      omega
    · rintro rfl
      exact ⟨⟨one_dvd _, by omega⟩, by norm_num, by norm_num⟩
  rw [h]; simp

/-- Two squares in a window of length sqrt x above t at least x coincide. -/
lemma window_unique (x : ℝ) (hx : 0 < x) (t : ℝ) (ht : x ≤ t) {n m : ℕ}
    (hn : t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + Real.sqrt x)
    (hm : t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + Real.sqrt x) : n = m := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hss : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have key : ∀ a b : ℕ, a < b → (a : ℝ) ^ 2 > t → (b : ℝ) ^ 2 ≤ t + Real.sqrt x → False := by
    intro a b hab ha hb
    have h1 : Real.sqrt x < (a : ℝ) := by
      by_contra hc
      push Not at hc
      have : (a : ℝ) ^ 2 ≤ Real.sqrt x ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
      linarith
    have h2 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
    have h3 : ((a : ℝ) + 1) ^ 2 ≤ (b : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    nlinarith
  rcases lt_trichotomy n m with h | h | h
  · exact (key n m h hn.1 hm.2).elim
  · exact h
  · exact (key m n h hm.1 hn.2).elim

/-- On [x, 2x] the integrand equals the sum of window indicators. -/
lemma integrand_eq (x : ℝ) (hx : 100 ≤ x) (α : ℝ) (t : ℝ) (ht : x ≤ t) :
    ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + Real.sqrt x),
        (∑ d ∈ n.divisors.filter (fun d : ℕ => (1 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 1),
            (fun _ : ℕ => (1 : ℂ)) d) *
          fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2
      = ∑ n ∈ Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1),
          Set.indicator (Set.Ico ((n : ℝ) ^ 2 - Real.sqrt x) ((n : ℝ) ^ 2))
            (fun _ => (1 : ℝ)) t := by
  have hx0 : 0 < x := by linarith
  set R := Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1) with hR
  set S := R.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + Real.sqrt x) with hS
  have hRHS : ∑ n ∈ R, Set.indicator (Set.Ico ((n : ℝ) ^ 2 - Real.sqrt x) ((n : ℝ) ^ 2))
            (fun _ => (1 : ℝ)) t = (S.card : ℝ) := by
    rw [hS, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases h : t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + Real.sqrt x
    · have : t ∈ Set.Ico ((n : ℝ) ^ 2 - Real.sqrt x) ((n : ℝ) ^ 2) := ⟨by linarith [h.2], h.1⟩
      rw [Set.indicator_of_mem this, if_pos h]; simp
    · have : t ∉ Set.Ico ((n : ℝ) ^ 2 - Real.sqrt x) ((n : ℝ) ^ 2) := by
        intro hm
        exact h ⟨hm.2, by linarith [hm.1]⟩
      rw [Set.indicator_of_notMem this, if_neg h]; simp
  rw [hRHS]
  have hcard : S.card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb
    rw [hS, Finset.mem_filter] at ha hb
    exact window_unique x hx0 t ht ha.2 hb.2
  have hnorm : ∀ k : ℕ, ‖fourier ((k ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ = 1 := by
    intro k
    rw [fourier_apply]
    exact Circle.norm_coe _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    rw [h0]; simp
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
    have haS : a ∈ S := by rw [ha]; exact Finset.mem_singleton_self a
    rw [hS, Finset.mem_filter] at haS
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · exfalso
        have := haS.2.1
        rw [h] at this
        simp at this
        linarith
      · exact h
    rw [ha, Finset.sum_singleton, coeff_M1_eq_one a ha1, one_mul, hnorm]
    simp

/-- Window integral over [x, 2x] equals the window length when the window lies inside. -/
lemma window_integral (x s : ℝ) (hx : x ≤ 2 * x) (hs : 0 ≤ s) (q : ℝ) (h1 : x < q - s)
    (h2 : q ≤ 2 * x) :
    ∫ t in x..2 * x, Set.indicator (Set.Ico (q - s) q) (fun _ => (1 : ℝ)) t = s := by
  rw [intervalIntegral.integral_of_le hx, integral_indicator measurableSet_Ico,
    Measure.restrict_restrict measurableSet_Ico]
  have hsub : Set.Ico (q - s) q ∩ Set.Ioc x (2 * x) = Set.Ico (q - s) q := by
    apply Set.inter_eq_left.2
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hsub, setIntegral_const, Real.volume_real_Ico_of_le (by linarith)]
  simp

theorem type_one_window_lower (x : ℝ) (hx : 100 ≤ x) (α : ℝ) :
    x / 6 ≤ ∫ t in x..2 * x,
      ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + Real.sqrt x),
        (∑ d ∈ n.divisors.filter (fun d : ℕ => (1 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 1),
            (fun _ : ℕ => (1 : ℂ)) d) *
          fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hle : x ≤ 2 * x := by linarith
  set s := Real.sqrt x with hsdef
  have hs2 : s ^ 2 = x := Real.sq_sqrt hx0.le
  have hs10 : 10 ≤ s := by
    rw [hsdef]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hs0 : 0 < s := by linarith
  rw [intervalIntegral.integral_congr (g := fun t =>
    ∑ n ∈ Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1),
      Set.indicator (Set.Ico ((n : ℝ) ^ 2 - s) ((n : ℝ) ^ 2)) (fun _ => (1 : ℝ)) t)
    (fun t ht => by
      rw [Set.uIcc_of_le hle] at ht
      exact integrand_eq x hx α t ht.1)]
  have hint : ∀ n ∈ Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1),
      IntervalIntegrable (fun t => Set.indicator
        (Set.Ico ((n : ℝ) ^ 2 - s) ((n : ℝ) ^ 2)) (fun _ => (1 : ℝ)) t) volume x (2 * x) := by
    intro n _
    have : Integrable (Set.indicator (Set.Ico ((n : ℝ) ^ 2 - s) ((n : ℝ) ^ 2))
        (fun _ => (1 : ℝ))) volume := by
      rw [integrable_indicator_iff measurableSet_Ico]
      exact integrableOn_const (by simp)
    exact this.intervalIntegrable
  rw [intervalIntegral.integral_finsetSum hint]
  set a := ⌈(21 / 20 : ℝ) * s⌉₊ with ha
  set b := ⌊(7 / 5 : ℝ) * s⌋₊ with hb
  have hmem : ∀ n ∈ Finset.Icc a b, n ∈ Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.le_floor
    have h1 : (n : ℝ) ≤ (7 / 5 : ℝ) * s := by
      have : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast hn.2
      exact this.trans (Nat.floor_le (by positivity))
    have h2 : (7 / 5 : ℝ) * s ≤ Real.sqrt (3 * x) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    linarith
  have hlow : ∀ n ∈ Finset.Icc a b,
      s ≤ ∫ t in x..2 * x, Set.indicator (Set.Ico ((n : ℝ) ^ 2 - s) ((n : ℝ) ^ 2))
        (fun _ => (1 : ℝ)) t := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have h1 : (21 / 20 : ℝ) * s ≤ (n : ℝ) := by
      have : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
      exact (Nat.le_ceil _).trans this
    have h2 : (n : ℝ) ≤ (7 / 5 : ℝ) * s := by
      have : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast hn.2
      exact this.trans (Nat.floor_le (by positivity))
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    rw [window_integral x s hle hs0.le _ _ _]
    · nlinarith
    · nlinarith
  have hnn : ∀ n ∈ Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1),
      0 ≤ ∫ t in x..2 * x, Set.indicator (Set.Ico ((n : ℝ) ^ 2 - s) ((n : ℝ) ^ 2))
        (fun _ => (1 : ℝ)) t := by
    intro n _
    apply intervalIntegral.integral_nonneg hle
    intro t _
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) t
  have hsum : ∑ n ∈ Finset.Icc a b, s ≤ ∑ n ∈ Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1),
      ∫ t in x..2 * x, Set.indicator (Set.Ico ((n : ℝ) ^ 2 - s) ((n : ℝ) ^ 2))
        (fun _ => (1 : ℝ)) t :=
    (Finset.sum_le_sum hlow).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hmem (fun n hn _ => hnn n hn))
  refine le_trans ?_ hsum
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hb1 : (7 / 5 : ℝ) * s < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  have ha1 : (a : ℝ) < (21 / 20 : ℝ) * s + 1 := Nat.ceil_lt_add_one (by positivity)
  have hab : a ≤ b + 1 := by
    have : (a : ℝ) ≤ (b : ℝ) + 1 := by linarith
    exact_mod_cast this
  rw [Nat.cast_sub hab, Nat.cast_add, Nat.cast_one]
  nlinarith

#print axioms type_one_window_lower

end LeanLab.KumchevLiu2007.BlockSplit628
