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


/-- Reindexing n equal to p m in the prime cofactor count. Derived,
MMS page 11 bottom display. -/
theorem s145d_prime_count_eq {x : ℝ} (hx : 1 < x) {p : ℕ}
    (hp : s145c_lpfAdmissible x p) (a b : ℝ) (ha : x ≤ a) :
    (∑ n ∈ ints x (x + Task379.referenceLength x),
        if p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b ∧ (n / p).Prime then
          Task361.roughIndicator (n / p) p else 0) =
      (((ints (x / p) ((x + Task379.referenceLength x) / p)).filter
          (fun m : ℕ => m.Prime ∧ a < (p : ℝ) * m ∧ (p : ℝ) * m < b)).card : ℝ) := by
  classical
  have hppos : 0 < p := hp.1.pos
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hppos
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Task379.referenceLength x := by
    unfold Task379.referenceLength
    positivity
  have hpp : (p : ℝ) * p ≤ x := by nlinarith [hp.2.2]
  have hmem : ∀ m : ℕ, m ∈ ints (x / p) ((x + Task379.referenceLength x) / p) ↔
      p * m ∈ ints x (x + Task379.referenceLength x) := by
    intro m
    rw [Feed1122.s145r_mem_ints (by positivity),
      Feed1122.s145r_mem_ints (by positivity), div_le_iff₀ hp0, le_div_iff₀ hp0]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [Finset.card_filter, Nat.cast_sum]
  symm
  refine Finset.sum_bij_ne_zero (fun m _ _ => p * m) ?_ ?_ ?_ ?_
  · intro m hm _
    exact (hmem m).mp hm
  · intro m₁ _ _ m₂ _ _ h
    exact Nat.eq_of_mul_eq_mul_left hppos h
  · intro n hn hne
    have hpn : p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b := by
      by_contra hc
      apply hne
      rw [if_neg]
      exact fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩
    obtain ⟨k, rfl⟩ := hpn.1
    refine ⟨k, (hmem k).mpr hn, ?_, rfl⟩
    have hk : (p * k) / p = k := Nat.mul_div_cancel_left k hppos
    rw [hk] at hne
    have hkp : k.Prime := by
      by_contra hc
      exact hne (by simp [hpn.1, hc])
    push_cast at hpn
    simp [hkp, hpn.2]
  · intro m hm _
    have hk : (p * m) / p = m := Nat.mul_div_cancel_left m hppos
    rw [hk]
    have hxm : x ≤ (p : ℝ) * m := by
      have := (Feed1122.s145r_mem_ints (by positivity) _).mp ((hmem m).mp hm)
      push_cast at this
      exact this.1
    by_cases hpm : m.Prime ∧ a < (p : ℝ) * m ∧ (p : ℝ) * m < b
    · have hpm_lower : (p : ℝ) ≤ m := by
        by_contra hc
        push Not at hc
        have : (p : ℝ) * m < p * p := mul_lt_mul_of_pos_left hc hp0
        linarith
      rw [if_pos hpm, if_pos ⟨dvd_mul_right p m, by push_cast; exact hpm.2, hpm.1⟩,
        Task361.roughIndicator_prime hpm.1 hpm_lower]
      simp
    · rw [if_neg hpm]
      by_cases hq : a < (p : ℝ) * m ∧ (p : ℝ) * m < b
      · have hnp : ¬m.Prime := fun h => hpm ⟨h, hq⟩
        push_cast
        simp [hq.1, hq.2, hnp]
      · push_cast
        rw [if_neg (fun h => hq h.2)]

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
  have hppos : 0 < p := hp.1.pos
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hppos
  have hlogp : Real.log p ≤ Real.log x / 2 := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (p : ℝ) ^ 2) hp.2.2
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have hp910 : (p : ℝ) ≤ x ^ (9 / 10 : ℝ) := by
    apply (Real.log_le_log_iff hp0 (Real.rpow_pos_of_pos hx0 _)).mp
    rw [Real.log_rpow hx0]
    linarith
  have h := hX x ((le_max_left _ _).trans hx) p hppos hp910 a b ha hab hb
  rw [s145d_prime_count_eq hx1 hp a b ha]
  unfold s145d_primeModel
  set N := (((ints (x / p) ((x + Task379.referenceLength x) / p)).filter
          (fun m : ℕ => m.Prime ∧ a < (p : ℝ) * m ∧ (p : ℝ) * m < b)).card : ℝ)
  have hlxd : Real.log (x / p) = Real.log x - Real.log p :=
    Real.log_div hx0.ne' hp0.ne'
  have hlq : Real.log x / 2 ≤ Real.log (x / p) := by rw [hlxd]; linarith
  have hlq0 : 0 < Real.log (x / p) := by linarith
  set r := Real.log x / Real.log (x / p) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr2 : r ≤ 2 := by rw [hr, div_le_iff₀ hlq0]; linarith
  have heq : Real.log x * N - (b - a) * (Real.log x /
      ((p : ℝ) * Real.log (x / p))) =
      r * (Real.log (x / p) * N - (b - a) / p) := by
    rw [hr]
    field_simp
  rw [heq, abs_mul, abs_of_nonneg hr0]
  have hL : 0 ≤ ε / 2 * Task379.referenceLength x / p := by
    unfold Task379.referenceLength
    positivity
  calc r * |Real.log (x / p) * N - (b - a) / p|
      ≤ 2 * (ε / 2 * Task379.referenceLength x / p) :=
        mul_le_mul hr2 h (abs_nonneg _) (by norm_num)
    _ = ε * Task379.referenceLength x / p := by ring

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
  have e1 := h1 x ((le_max_left _ _).trans hx) p hp a b ha hab hb
  have e2 := h2 x ((le_max_right _ _).trans hx) p hp a b ha hab hb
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
    by_cases h1 : p ∣ n ∧ a < (n : ℝ) ∧ (n : ℝ) < b
    · obtain ⟨h1, h2, h3⟩ := h1
      by_cases hq : (n / p).Prime <;> simp [h1, h2, h3, hq]
    · by_cases hq : (n / p).Prime
      · simp only [if_neg h1]
        rw [if_neg (fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩),
          if_neg (fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩)]
        simp
      · simp only [if_neg h1]
        rw [if_neg (fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩),
          if_neg (fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩)]
        simp
  rw [hsplit] at e1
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
  have htri := abs_sub_le
    (Real.log x * (P + T) - (b - a) * s145c_bucketModel x p) 0
    (Real.log x * P - (b - a) * s145d_primeModel x p)
  simp only [sub_zero, zero_sub, abs_neg] at htri
  calc _ ≤ |Real.log x * (P + T) - (b - a) * s145c_bucketModel x p| +
        |Real.log x * P - (b - a) * s145d_primeModel x p| := htri
    _ ≤ ε / 2 * Task379.referenceLength x / p + ε / 2 * Task379.referenceLength x / p :=
        add_le_add e1 e2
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
