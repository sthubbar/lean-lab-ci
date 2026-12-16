/-
Split of s145c_bucketRoughCount into a prime cofactor part and a two prime
cofactor part. MMS arXiv 1610.02017v2 page 11 bottom display.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Ternary.Feed1122Decomp581aS145
import LeanLab.Ternary.Feed1122Decomp581bS145a

namespace LeanLab.Ternary.MMS.Task581
open Finset MeasureTheory
attribute [local instance] Classical.propDecidable

/-- The prime cofactor main density, log x over p log of x over p, the u at
most two branch of the Buchstab function at scale x over p. MMS arXiv 1610.02017v2 p. 11 bottom display; new definition, needed to separate the prime cofactor piece. -/
noncomputable def s145d_primeModel (x : ℝ) (p : ℕ) : ℝ :=
  Real.log x / (p * Real.log (x / p))

/-- Reindexing n equal to p m in the prime cofactor count, single prime
version of Feed1122.s145r_prime_count_eq. Derived, MMS page 11 bottom display. -/
theorem s145d_prime_count_eq {x : ℝ} {p : ℕ} (hp : s145c_lpfAdmissible x p)
    (a b : ℝ) :
    (∑ n ∈ ints x (x + Task379.referenceLength x),
        if p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b ∧ (n / p).Prime then
          Task361.roughIndicator (n / p) p else 0) =
      (((ints (x / p) ((x + Task379.referenceLength x) / p)).filter
          (fun m : ℕ => m.Prime ∧ a < (p : ℝ) * m ∧ (p : ℝ) * m < b)).card : ℝ) := by
  classical
  have hdpos : 0 < p := hp.1.pos
  have hd : (0:ℝ) < (p:ℝ) := by exact_mod_cast hdpos
  have hp2 : (p:ℝ) ^ 2 ≤ x := hp.2.2
  have hp2m : (p:ℝ) * (p:ℝ) ≤ x := by rw [← pow_two]; exact hp2
  have hx0 : 0 < x := by
    have h1 : (0:ℝ) < (p:ℝ) * (p:ℝ) := by positivity
    linarith
  have hL : 0 ≤ Task379.referenceLength x := by
    unfold Task379.referenceLength
    exact mul_nonneg hx0.le (Real.exp_nonneg _)
  have hxL0 : 0 ≤ x + Task379.referenceLength x := by linarith
  have hmem : ∀ m : ℕ, m ∈ ints (x / p) ((x + Task379.referenceLength x) / p) ↔
      p * m ∈ ints x (x + Task379.referenceLength x) := by
    intro m
    rw [Feed1122.s145r_mem_ints (div_nonneg hxL0 hd.le), Feed1122.s145r_mem_ints hxL0,
      div_le_iff₀ hd, le_div_iff₀ hd]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [Finset.card_filter, Nat.cast_sum]
  symm
  refine Finset.sum_bij_ne_zero (fun m _ _ => p * m) ?_ ?_ ?_ ?_
  · intro m hm _
    exact (hmem m).mp hm
  · intro m₁ _ _ m₂ _ _ h
    exact Nat.eq_of_mul_eq_mul_left hdpos h
  · intro n hn hne
    have hdn : p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b ∧ (n / p).Prime := by
      by_contra hc; exact hne (if_neg hc)
    obtain ⟨k, rfl⟩ := hdn.1
    refine ⟨k, (hmem k).mpr hn, ?_, rfl⟩
    have hk : (p * k) / p = k := Nat.mul_div_cancel_left k hdpos
    rw [hk] at hne hdn
    push_cast at hdn
    simp [hdn]
  · intro m hm _
    have hk : (p * m) / p = m := Nat.mul_div_cancel_left m hdpos
    rw [hk]
    have hxm : x ≤ (p:ℝ) * m := by
      have hmem' := (Feed1122.s145r_mem_ints (div_nonneg hxL0 hd.le) m).mp hm
      rw [div_le_iff₀ hd] at hmem'
      rw [mul_comm (p:ℝ) m]
      exact hmem'.1
    have hp1m : (p:ℝ) ≤ m := by
      by_contra hc
      have hlt : (m:ℝ) < (p:ℝ) := not_le.mp hc
      have h1 : (p:ℝ) * m < (p:ℝ) * (p:ℝ) := mul_lt_mul_of_pos_left hlt hd
      linarith
    by_cases hpm : m.Prime ∧ a < (p : ℝ) * m ∧ (p : ℝ) * m < b
    · have hcond : p ∣ p * m ∧ a < ((p * m : ℕ) : ℝ) ∧
        ((p * m : ℕ) : ℝ) < b ∧ m.Prime :=
        ⟨dvd_mul_right p m, by push_cast; exact hpm.2.1,
          by push_cast; exact hpm.2.2, hpm.1⟩
      rw [if_pos hcond, Task361.roughIndicator_prime hpm.1 hp1m]
      simp [hpm]
    · have hcond : ¬(p ∣ p * m ∧ a < ((p * m : ℕ) : ℝ) ∧
        ((p * m : ℕ) : ℝ) < b ∧ m.Prime) := by
        rintro ⟨-, h1, h2, h3⟩
        exact hpm ⟨h3, by exact_mod_cast h1, by exact_mod_cast h2⟩
      rw [if_neg hcond]
      simp [hpm]

/-- LEAF: MMS arXiv 1610.02017v2 p. 11 bottom display, prime cofactor part: n = p m in (a,b) with m prime is counted by the short interval prime number theorem at scale x/p, interval length (b-a)/p at least x^(3/4) exp(-sqrt log x) times x^(-1/2), Huxley 1972 or Vinogradov Korobov, single modulus p, as in shortIntervalPNT_scaled of Feed1122Decomp581b. Class HARD. -/
theorem s145d_primePart :
    ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ p : ℕ, s145c_lpfAdmissible x p →
      ∀ a b : ℝ, x ≤ a → a ≤ b → b ≤ x + Task379.referenceLength x →
      |Real.log x * (∑ n ∈ ints x (x + Task379.referenceLength x),
          if p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b ∧ (n / p).Prime then
            Task361.roughIndicator (n / p) p else 0) -
          (b - a) * s145d_primeModel x p| ≤
        ε * Task379.referenceLength x / p := by
  intro ε hε
  obtain ⟨X, hX⟩ := Feed1122.shortIntervalPNT_scaled (ε / 2) (by linarith)
  refine ⟨max X 2, fun x hx p hp a b ha hab hb => ?_⟩
  have hx1 : 1 < x := by linarith [le_max_right X 2]
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hdpos : 0 < p := hp.1.pos
  have hd : (0:ℝ) < (p:ℝ) := by exact_mod_cast hdpos
  have hp2 : (p:ℝ) ^ 2 ≤ x := hp.2.2
  have hpsqrt : (p:ℝ) ≤ Real.sqrt x :=
    (Real.le_sqrt (by positivity) (by positivity)).2 hp2
  have hlp : Real.log (p:ℝ) ≤ Real.log x / 2 := by
    have h1 : Real.log (p:ℝ) ≤ Real.log (Real.sqrt x) :=
      (Real.log_le_log_iff hd (Real.sqrt_pos.mpr hx0)).2 hpsqrt
    rw [Real.log_sqrt hx0.le] at h1
    linarith
  have hd910 : (p:ℝ) ≤ x ^ (9 / 10 : ℝ) := by
    refine (Real.log_le_log_iff hd (Real.rpow_pos_of_pos hx0 (9 / 10 : ℝ))).mp ?_
    rw [Real.log_rpow hx0]
    linarith
  have h := hX x ((le_max_left _ _).trans hx) p hdpos hd910 a b ha hab hb
  rw [s145d_prime_count_eq hp a b]
  set N := (((ints (x / p) ((x + Task379.referenceLength x) / p)).filter
      (fun m : ℕ => m.Prime ∧ a < (p : ℝ) * m ∧ (p : ℝ) * m < b)).card : ℝ) with hN
  have hlxd : Real.log (x / p) = Real.log x - Real.log (p:ℝ) :=
    Real.log_div hx0.ne' hd.ne'
  have hlq : Real.log x / 2 ≤ Real.log (x / p) := by rw [hlxd]; linarith
  have hlq0 : 0 < Real.log (x / p) := by linarith
  set r := Real.log x / Real.log (x / p) with hr
  have hr0 : 0 ≤ r := by
    rw [hr]
    exact div_nonneg (Real.log_nonneg (by linarith)) hlq0.le
  have hr2 : r ≤ 2 := by rw [hr, div_le_iff₀ hlq0]; linarith
  have hmodel : s145d_primeModel x p = Real.log x / (↑p * Real.log (x / p)) := rfl
  have heq : Real.log x * N - (b - a) * s145d_primeModel x p =
      r * (Real.log (x / p) * N - (b - a) / (p:ℝ)) := by
    rw [hr, hmodel]
    field_simp [hlq0.ne', hd.ne']
  rw [heq, abs_mul, abs_of_nonneg hr0]
  calc r * |Real.log (x / p) * N - (b - a) / (p:ℝ)|
      ≤ 2 * |Real.log (x / p) * N - (b - a) / (p:ℝ)| :=
        mul_le_mul_of_nonneg_right hr2 (abs_nonneg _)
    _ ≤ 2 * (ε / 2 * Task379.referenceLength x / (p:ℝ)) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
    _ = ε * Task379.referenceLength x / (p:ℝ) := by ring

/-- LEAF: MMS arXiv 1610.02017v2 p. 11 bottom display, two prime cofactor part: composite m = n/p rough at p with m < p^3 is q1 q2, p <= q1 <= q2; summing the prime count at scale x/(p q1) over q1 gives the Buchstab integral term, bucketModel minus the prime model. Class HARD. -/
theorem s145d_twoPrimePart :
    ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ p : ℕ, s145c_lpfAdmissible x p →
      ∀ a b : ℝ, x ≤ a → a ≤ b → b ≤ x + Task379.referenceLength x →
      |Real.log x * (∑ n ∈ ints x (x + Task379.referenceLength x),
          if p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b ∧ ¬(n / p).Prime then
            Task361.roughIndicator (n / p) p else 0) -
          (b - a) * (s145c_bucketModel x p - s145d_primeModel x p)| ≤
        ε * Task379.referenceLength x / p := by
  intro ε hε
  obtain ⟨X1, h1⟩ := s145c_bucketRoughCount (ε / 2) (by positivity)
  obtain ⟨X2, h2⟩ := s145d_primePart (ε / 2) (by positivity)
  refine ⟨max X1 X2, fun x hx p hp a b ha hab hb => ?_⟩
  have hsplit :
      (∑ n ∈ ints x (x + Task379.referenceLength x),
          if p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b then
            Task361.roughIndicator (n / p) p else 0) =
      (∑ n ∈ ints x (x + Task379.referenceLength x),
          if p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b ∧ (n / p).Prime then
            Task361.roughIndicator (n / p) p else 0) +
      (∑ n ∈ ints x (x + Task379.referenceLength x),
          if p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b ∧ ¬(n / p).Prime then
            Task361.roughIndicator (n / p) p else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hc : p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b
    · obtain ⟨hc, h2, h3⟩ := hc
      by_cases hq : (n / p).Prime <;> simp [hc, h2, h3, hq]
    · by_cases hq : (n / p).Prime
      · simp only [if_neg hc]
        rw [if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩),
          if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩)]; simp
      · simp only [if_neg hc]
        rw [if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩),
          if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩)]; simp
  have eB := h1 x ((le_max_left _ _).trans hx) p hp a b ha hab hb
  have eP := h2 x ((le_max_right _ _).trans hx) p hp a b ha hab hb
  rw [hsplit] at eB
  set P := (∑ n ∈ ints x (x + Task379.referenceLength x),
          if p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b ∧ (n / p).Prime then
            Task361.roughIndicator (n / p) p else 0)
  set T := (∑ n ∈ ints x (x + Task379.referenceLength x),
          if p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b ∧ ¬(n / p).Prime then
            Task361.roughIndicator (n / p) p else 0)
  have key : Real.log x * T - (b - a) * (s145c_bucketModel x p - s145d_primeModel x p) =
      (Real.log x * (P + T) - (b - a) * s145c_bucketModel x p) -
        (Real.log x * P - (b - a) * s145d_primeModel x p) := by ring
  rw [key]
  calc
    _ ≤ |Real.log x * (P + T) - (b - a) * s145c_bucketModel x p| +
        |Real.log x * P - (b - a) * s145d_primeModel x p| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        (abs_add_le (Real.log x * (P + T) - (b - a) * s145c_bucketModel x p)
          (-(Real.log x * P - (b - a) * s145d_primeModel x p)))
    _ ≤ ε / 2 * Task379.referenceLength x / p + ε / 2 * Task379.referenceLength x / p :=
      add_le_add eB eP
    _ = ε * Task379.referenceLength x / p := by ring

/-- Exact decomposition of the bucket count into prime and non prime cofactors. -/
theorem s145d_split_sum (x : ℝ) (p : ℕ) (a b : ℝ) :
    (∑ n ∈ ints x (x + Task379.referenceLength x),
          if p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b then
            Task361.roughIndicator (n / p) p else 0) =
      (∑ n ∈ ints x (x + Task379.referenceLength x),
          if p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b ∧ (n / p).Prime then
            Task361.roughIndicator (n / p) p else 0) +
      (∑ n ∈ ints x (x + Task379.referenceLength x),
          if p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b ∧ ¬(n / p).Prime then
            Task361.roughIndicator (n / p) p else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h1 : p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b
  · obtain ⟨h1, h2, h3⟩ := h1
    by_cases hq : (n / p).Prime <;> simp [h1, h2, h3, hq]
  · by_cases hq : (n / p).Prime
    · simp only [if_neg h1]
      rw [if_neg (fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩),
        if_neg (fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩)]; simp
    · simp only [if_neg h1]
      rw [if_neg (fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩),
        if_neg (fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩)]; simp

theorem s145c_bucketRoughCount_of_s145d_leaves :
    ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ p : ℕ, s145c_lpfAdmissible x p →
      ∀ a b : ℝ, x ≤ a → a ≤ b → b ≤ x + Task379.referenceLength x →
      |Real.log x * (∑ n ∈ ints x (x + Task379.referenceLength x),
          if p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b then
            Task361.roughIndicator (n / p) p else 0) -
          (b - a) * s145c_bucketModel x p| ≤
        ε * Task379.referenceLength x / p := by
  intro ε hε
  obtain ⟨X1, h1⟩ := s145d_primePart (ε / 2) (by positivity)
  obtain ⟨X2, h2⟩ := s145d_twoPrimePart (ε / 2) (by positivity)
  refine ⟨max X1 X2, fun x hx p hp a b ha hab hb => ?_⟩
  have e1 := h1 x ((le_max_left _ _).trans hx) p hp a b ha hab hb
  have e2 := h2 x ((le_max_right _ _).trans hx) p hp a b ha hab hb
  rw [s145d_split_sum]
  set P := (∑ n ∈ ints x (x + Task379.referenceLength x),
          if p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b ∧ (n / p).Prime then
            Task361.roughIndicator (n / p) p else 0)
  set T := (∑ n ∈ ints x (x + Task379.referenceLength x),
          if p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b ∧ ¬(n / p).Prime then
            Task361.roughIndicator (n / p) p else 0)
  have key : Real.log x * (P + T) - (b - a) * s145c_bucketModel x p =
      (Real.log x * P - (b - a) * s145d_primeModel x p) +
      (Real.log x * T - (b - a) * (s145c_bucketModel x p - s145d_primeModel x p)) := by ring
  rw [key]
  calc _ ≤ |Real.log x * P - (b - a) * s145d_primeModel x p| +
        |Real.log x * T - (b - a) * (s145c_bucketModel x p - s145d_primeModel x p)| :=
          abs_add_le _ _
    _ ≤ ε / 2 * Task379.referenceLength x / p + ε / 2 * Task379.referenceLength x / p :=
          add_le_add e1 e2
    _ = ε * Task379.referenceLength x / p := by ring

end LeanLab.Ternary.MMS.Task581
