import LeanLab.ChenExplicit.Bridge
import LeanLab.ChenExplicit.BJSCbar
import LeanLab.AlmostPrimeSums.S146PiBounds
import LeanLab.AlmostPrimes.Decomp1528b
import LeanLab.AlmostPrimeSums.Decomp1527b

/-!
AI wrote this Lean code for AGY task208. Binary Goldbach is open.
Upstream helper module for `Decomp1527c.SB_upper`, containing the unconditional
triple mass upper bound and switched linear sieve upper bound adapted from
`Decomp1552a`, `Prime243`, `Abel243`, `Triple243`, `PrimeCount243`, `Mass243`,
`Double243`, and `Decomp243cFeed1122Switched` without importing `Decomp1527c`.
BJS https://arxiv.org/abs/2207.09452 pp. 56 to 60, Lemma 52 and equation 191.
-/

namespace LeanLab.AlmostPrimeSums.SBUpper208

open Finset Real Filter Topology MeasureTheory LeanLab.ChenExplicit
open LeanLab.AlmostPrimeSums.Decomp1527a
open scoped Classical

noncomputable section

/-- Copy of `Decomp1527c.TSet` without importing `Decomp1527c`. -/
def TSet208 (N : ℕ) (z y : ℝ) : Finset ℕ :=
  (range N).filter fun m => Nat.Coprime m N ∧ ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
    z ≤ p₁ ∧ (p₁ : ℝ) < y ∧ y ≤ p₂ ∧ p₂ ≤ p₃ ∧ m = p₁ * p₂ * p₃

/-- Primes `p` with `a ≤ p < b`. -/
def primesIco208 (a b : ℝ) : Finset ℕ :=
  (range ⌈b⌉₊).filter fun p => p.Prime ∧ a ≤ (p : ℝ)

/-- Cutoff `z = N^{1/8}`. -/
def z8_208 (N : ℕ) : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8)

/-- Cutoff `y = N^{1/3}`. -/
def y3_208 (N : ℕ) : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)

/-- `h_{p₁}(t) = 1 / log(N/(p₁ t))`. -/
def hP208 (N : ℕ) (p₁ : ℕ) (t : ℝ) : ℝ := 1 / log (N / (p₁ * t))

/-- `H(u) = ∫_y^{(N/u)^{1/2}} dt / (t log t log(N/(ut)))`. -/
def H208 (N : ℕ) (u : ℝ) : ℝ :=
  ∫ t in y3_208 N..((N : ℝ) / u) ^ ((1 : ℝ) / 2), 1 / (t * log t * log (N / (u * t)))

/-- `c̄ = ∫_{1/8}^{1/3} log(2 - 3β) / (β(1-β)) dβ`. -/
def I73_208 : ℝ := ∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))

/-- All primes in the middle interval `[N^{1/8}, N^{1/3})`. -/
def middlePrimes208 (N : ℕ) : Finset ℕ :=
  (range ⌈((N : ℝ) ^ ((1 : ℝ) / 3))⌉₊).filter
    (fun q => q.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ (q : ℝ))

/-- Double prime counting majorant for the unsifted triple set. -/
def primeTripleMajorant208 (N : ℕ) : ℝ :=
  ∑ p₁ ∈ middlePrimes208 N,
    ∑ p₂ ∈ primesIco208 ((N : ℝ) ^ ((1 : ℝ) / 3)) (√((N : ℝ) / p₁)),
      (Nat.primeCounting ⌊(N : ℝ) / (p₁ * p₂)⌋₊ : ℝ)

/-- Double logarithmic prime kernel before the two Abel evaluations. -/
def doubleKernel208 (N : ℕ) : ℝ :=
  ∑ p₁ ∈ middlePrimes208 N, (1 / (p₁ : ℝ)) *
    ∑ p₂ ∈ primesIco208 ((N : ℝ) ^ ((1 : ℝ) / 3)) (√((N : ℝ) / p₁)),
      1 / ((p₂ : ℝ) * log ((N : ℝ) / (p₁ * p₂)))

/-- Twin sieve product at cutoff `N^θ`. -/
def sieveProduct208 (N : ℕ) (θ : ℝ) : ℝ :=
  ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
    (p : ℝ) < (N : ℝ) ^ θ ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))

/-- Logarithmically reduced square root distribution level. -/
def sieveLevel208 (N : ℕ) (B : ℝ) : ℝ := √(N : ℝ) / log N ^ B

/-- Switched sifting primorial `P(y) = ∏_{2 < p < N^{1/3}, p ∤ N} p`. -/
def switchedPrimorial208 (N : ℕ) : ℕ :=
  ∏ p ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
    (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N), p

/-- Switched remainder `Σ_{d ∣ P(y), d < D} |#B_d - #T/φ(d)|`. -/
def switchedRemainder208 (N : ℕ) (B : ℝ) : ℝ :=
  ∑ d ∈ (switchedPrimorial208 N).divisors.filter (fun d : ℕ => (d : ℝ) < sieveLevel208 N B),
    |(#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
      - (#(TSet208 N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) /
          (d.totient : ℝ)|

/-! ### Part 0: Elementary Abel and integral identities (adapted from Decomp1552a) -/

private theorem finite_abel_identity {ι : Type*} (s : Finset ι) (v c : ι → ℝ)
    (a b : ℝ) (hab : a ≤ b) (hv : ∀ i ∈ s, v i ∈ Set.Icc a b)
    (f f' : ℝ → ℝ) (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hc : ContinuousOn f' (Set.Icc a b)) :
    ∑ i ∈ s, c i * f (v i) = f b * ∑ i ∈ s, c i -
      ∫ t in a..b, f' t * ∑ i ∈ s.filter (fun i => v i < t), c i := by
  have hint : IntervalIntegrable f' volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hab]
  have hinti (i : ι) : IntervalIntegrable
      (fun t => if v i < t then f' t else 0) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hint.1.indicator measurableSet_Ioi
  have hi (i : ι) (his : i ∈ s) :
      (∫ t in a..b, if v i < t then f' t else 0) = f b - f (v i) := by
    have hp := hv i his
    have hset : Set.Ioi (v i) ∩ Set.Ioc a b = Set.Ioc (v i) b := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      constructor
      · tauto
      · rintro ⟨ht, htb⟩
        exact ⟨ht, lt_of_le_of_lt hp.1 ht, htb⟩
    have heq : (∫ t in a..b, if v i < t then f' t else 0) = ∫ t in v i..b, f' t := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hp.2]
      change (∫ t in Set.Ioc a b, (Set.Ioi (v i)).indicator f' t) = _
      rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hset]
    rw [heq]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hp.2] at ht
      exact hf t ⟨hp.1.trans ht.1, ht.2⟩
    · apply hint.mono_set
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le hp.2]
      exact Set.Icc_subset_Icc hp.1 le_rfl
  have hs : (∫ t in a..b, f' t * ∑ i ∈ s.filter (fun i => v i < t), c i) =
      ∑ i ∈ s, c i * (f b - f (v i)) := by
    calc
      _ = ∫ t in a..b, ∑ i ∈ s, c i * (if v i < t then f' t else 0) := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp only
        rw [sum_filter, mul_sum]
        apply sum_congr rfl
        intro i hi
        split_ifs <;> ring
      _ = ∑ i ∈ s, ∫ t in a..b, c i * (if v i < t then f' t else 0) :=
        intervalIntegral.integral_finsetSum (fun i hi => (hinti i).const_mul _)
      _ = _ := by
        apply sum_congr rfl
        intro i his
        rw [intervalIntegral.integral_const_mul, hi i his]
  rw [hs]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul]
  ring

private theorem finite_abel_antitone {ι : Type*} (s : Finset ι) (v c : ι → ℝ)
    (a b E : ℝ) (hab : a ≤ b) (hv : ∀ i ∈ s, v i ∈ Set.Ico a b)
    (f f' g g' : ℝ → ℝ)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hfc : ContinuousOn f' (Set.Icc a b)) (hgc : ContinuousOn g' (Set.Icc a b))
    (hfb : 0 ≤ f b) (hf' : ∀ t ∈ Set.Icc a b, f' t ≤ 0)
    (hprefix : ∀ t ∈ Set.Icc a b,
      ∑ i ∈ s.filter (fun i => v i < t), c i ≤ g t - g a + E) :
    ∑ i ∈ s, c i * f (v i) ≤ (∫ t in a..b, f t * g' t) + E * f a := by
  have hu (t : ℝ) (ht : t ∈ Set.uIcc a b) : t ∈ Set.Icc a b := by
    rwa [Set.uIcc_of_le hab] at ht
  have hfi : IntervalIntegrable f' volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hab]
  have hgi : IntervalIntegrable g' volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hab]
  have hcontf : ContinuousOn f (Set.Icc a b) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hcontg : ContinuousOn g (Set.Icc a b) :=
    fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hstep (i : ι) : IntervalIntegrable
      (fun t => c i * (if v i < t then f' t else 0)) volume a b := by
    apply IntervalIntegrable.const_mul
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hfi.1.indicator measurableSet_Ioi
  have hpi : IntervalIntegrable
      (fun t => f' t * ∑ i ∈ s.filter (fun i => v i < t), c i) volume a b := by
    have hh := IntervalIntegrable.sum s (fun i hi => hstep i)
    apply hh.congr
    intro t ht
    simp only [Finset.sum_apply]
    rw [sum_filter, mul_sum]
    apply sum_congr rfl
    intro i hi
    split_ifs <;> ring
  have hbi : IntervalIntegrable (fun t => f' t * (g t - g a + E)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hfc.mul ((hcontg.sub continuousOn_const).add continuousOn_const)
  have hi := intervalIntegral.integral_mono_on hab hbi hpi (fun t ht =>
    mul_le_mul_of_nonpos_left (hprefix t ht) (hf' t ht))
  have htotal : ∑ i ∈ s, c i ≤ g b - g a + E := by
    have hh := hprefix b ⟨hab, le_rfl⟩
    have he : s.filter (fun i => v i < b) = s := filter_eq_self.mpr (fun i hi => (hv i hi).2)
    rwa [he] at hh
  have hid := finite_abel_identity s v c a b hab
    (fun i hi => ⟨(hv i hi).1, (hv i hi).2.le⟩) f f' hf hfc
  have hmain := mul_le_mul_of_nonneg_left htotal hfb
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht => hf t (hu t ht))
    (fun t ht => (hg t (hu t ht)).sub_const (g a - E)) hfi hgi
  have heq : (∫ t in a..b, f' t * (g t - g a + E)) =
      f b * (g b - g a + E) - f a * E - ∫ t in a..b, f t * g' t := by
    have hgeq : (fun t => f' t * (g t - (g a - E))) = (fun t => f' t * (g t - g a + E)) := by
      funext t
      ring
    rw [hgeq] at hparts
    linarith
  rw [heq] at hi
  linarith

private theorem finite_abel_monotone {ι : Type*} (s : Finset ι) (v c : ι → ℝ)
    (a b E : ℝ) (hab : a ≤ b) (hv : ∀ i ∈ s, v i ∈ Set.Ico a b)
    (f f' g g' : ℝ → ℝ)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hfc : ContinuousOn f' (Set.Icc a b)) (hgc : ContinuousOn g' (Set.Icc a b))
    (hfa : 0 ≤ f a) (hf' : ∀ t ∈ Set.Icc a b, 0 ≤ f' t)
    (hsuffix : ∀ t ∈ Set.Icc a b,
      ∑ i ∈ s.filter (fun i => t ≤ v i), c i ≤ g b - g t + E) :
    ∑ i ∈ s, c i * f (v i) ≤ (∫ t in a..b, f t * g' t) + E * f b := by
  have hu (t : ℝ) (ht : t ∈ Set.uIcc a b) : t ∈ Set.Icc a b := by
    rwa [Set.uIcc_of_le hab] at ht
  have hfi : IntervalIntegrable f' volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hab]
  have hgi : IntervalIntegrable g' volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hab]
  have hcontg : ContinuousOn g (Set.Icc a b) :=
    fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hstep (i : ι) : IntervalIntegrable
      (fun t => c i * (if t ≤ v i then f' t else 0)) volume a b := by
    apply IntervalIntegrable.const_mul
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hfi.1.indicator measurableSet_Iic
  have hsi : IntervalIntegrable
      (fun t => f' t * ∑ i ∈ s.filter (fun i => t ≤ v i), c i) volume a b := by
    have hh := IntervalIntegrable.sum s (fun i hi => hstep i)
    apply hh.congr
    intro t ht
    simp only [Finset.sum_apply]
    rw [sum_filter, mul_sum]
    apply sum_congr rfl
    intro i hi
    split_ifs <;> ring
  have hbi : IntervalIntegrable (fun t => f' t * (g b - g t + E)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hfc.mul ((continuousOn_const.sub hcontg).add continuousOn_const)
  have hi := intervalIntegral.integral_mono_on hab hsi hbi (fun t ht =>
    mul_le_mul_of_nonneg_left (hsuffix t ht) (hf' t ht))
  have htotal : ∑ i ∈ s, c i ≤ g b - g a + E := by
    have hh := hsuffix a ⟨le_rfl, hab⟩
    have he : s.filter (fun i => a ≤ v i) = s := filter_eq_self.mpr (fun i hi => (hv i hi).1)
    rwa [he] at hh
  have hid := finite_abel_identity s v c a b hab
    (fun i hi => ⟨(hv i hi).1, (hv i hi).2.le⟩) f f' hf hfc
  have hsplit (t : ℝ) :
      f' t * ∑ i ∈ s.filter (fun i => v i < t), c i =
        f' t * ∑ i ∈ s, c i - f' t * ∑ i ∈ s.filter (fun i => t ≤ v i), c i := by
    rw [sum_filter, sum_filter, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    by_cases h : v i < t
    · simp [h, not_le.mpr h]
    · simp [h, le_of_not_gt h]
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hf t (hu t ht)) hfi
  have hidentity : ∑ i ∈ s, c i * f (v i) = f a * ∑ i ∈ s, c i +
      ∫ t in a..b, f' t * ∑ i ∈ s.filter (fun i => t ≤ v i), c i := by
    simp_rw [hsplit] at hid
    rw [intervalIntegral.integral_sub (hfi.mul_const _) hsi,
      intervalIntegral.integral_mul_const, hft] at hid
    linarith
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht => hf t (hu t ht))
    (fun t ht => ((hg t (hu t ht)).const_sub (g b + E))) hfi hgi.neg
  have heq : (∫ t in a..b, f' t * (g b - g t + E)) =
      (∫ t in a..b, f t * g' t) + f b * E - f a * (g b - g a + E) := by
    have hgeq : (fun t => f' t * (g b + E - g t)) =
        (fun t => f' t * (g b - g t + E)) := by funext t; ring
    rw [hgeq] at hparts
    rw [show (fun t => f t * -g' t) = (fun t => -(f t * g' t)) by funext t; ring,
      intervalIntegral.integral_neg] at hparts
    linarith
  have hmain := mul_le_mul_of_nonneg_left htotal hfa
  rw [heq] at hi
  linarith

private theorem prime_abel_antitone (a b E : ℝ) (ha : 1 < a) (hab : a ≤ b)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b)
    (f f' : ℝ → ℝ) (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hfc : ContinuousOn f' (Set.Icc a b))
    (hfb : 0 ≤ f b) (hf' : ∀ t ∈ Set.Icc a b, f' t ≤ 0)
    (hM : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
      ∑ p ∈ primesIco208 x y, (1 : ℝ) / p ≤ log (log y) - log (log x) + E) :
    ∑ p ∈ s, f p / p ≤ (∫ t in a..b, f t / (t * log t)) + E * f a := by
  have hg : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun t => log (log t)) (1 / (t * log t)) t := by
    intro t ht
    have ht1 : 1 < t := ha.trans_le ht.1
    convert ((hasDerivAt_log (by linarith : t ≠ 0)).log (log_pos ht1).ne') using 1 <;> field_simp
  have hgc : ContinuousOn (fun t => 1 / (t * log t)) (Set.Icc a b) := by
    apply continuousOn_const.div (continuousOn_id.mul (continuousOn_log.mono ?_))
    · intro t ht
      have : 1 < t := ha.trans_le ht.1
      exact mul_ne_zero (ne_of_gt (by linarith : 0 < t)) (log_pos this).ne'
    · intro t ht
      have : 1 < t := ha.trans_le ht.1
      exact ne_of_gt (by linarith)
  have hh := finite_abel_antitone s (fun p => (p : ℝ)) (fun p => (1 : ℝ) / p)
    a b E hab (fun p hp => ⟨(hs p hp).2.1, (hs p hp).2.2⟩)
    f f' (fun t => log (log t)) (fun t => 1 / (t * log t)) hf hg hfc hgc hfb hf' ?_
  · simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using hh
  · intro t ht
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun p hp hn => by positivity))
      (hM a t le_rfl ht.1 ht.2)
    intro p hp
    obtain ⟨hps, hpt⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hpt), (hs p hps).1, (hs p hps).2.1⟩

private theorem prime_abel_monotone (a b E : ℝ) (ha : 1 < a) (hab : a ≤ b)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b)
    (f f' : ℝ → ℝ) (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hfc : ContinuousOn f' (Set.Icc a b))
    (hfa : 0 ≤ f a) (hf' : ∀ t ∈ Set.Icc a b, 0 ≤ f' t)
    (hM : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
      ∑ p ∈ primesIco208 x y, (1 : ℝ) / p ≤ log (log y) - log (log x) + E) :
    ∑ p ∈ s, f p / p ≤ (∫ t in a..b, f t / (t * log t)) + E * f b := by
  have hg : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun t => log (log t)) (1 / (t * log t)) t := by
    intro t ht
    have ht1 : 1 < t := ha.trans_le ht.1
    convert ((hasDerivAt_log (by linarith : t ≠ 0)).log (log_pos ht1).ne') using 1 <;> field_simp
  have hgc : ContinuousOn (fun t => 1 / (t * log t)) (Set.Icc a b) := by
    apply continuousOn_const.div (continuousOn_id.mul (continuousOn_log.mono ?_))
    · intro t ht
      have : 1 < t := ha.trans_le ht.1
      exact mul_ne_zero (ne_of_gt (by linarith : 0 < t)) (log_pos this).ne'
    · intro t ht
      have : 1 < t := ha.trans_le ht.1
      exact ne_of_gt (by linarith)
  have hh := finite_abel_monotone s (fun p => (p : ℝ)) (fun p => (1 : ℝ) / p)
    a b E hab (fun p hp => ⟨(hs p hp).2.1, (hs p hp).2.2⟩)
    f f' (fun t => log (log t)) (fun t => 1 / (t * log t)) hf hg hfc hgc hfa hf' ?_
  · simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using hh
  · intro t ht
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun p hp hn => by positivity))
      (hM t b ht.1 ht.2 le_rfl)
    intro p hp
    obtain ⟨hps, hpt⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (hs p hps).2.2), (hs p hps).1, hpt⟩

private theorem H_rpow_eq (N : ℕ) (hN : (1 : ℝ) < N) (α : ℝ) (hα : α ≤ 1 / 3) :
    H208 N ((N : ℝ) ^ α) = log (2 - 3 * α) / ((1 - α) * log N) := by
  have hNp : (0 : ℝ) < N := by linarith
  set L := log (N : ℝ) with hLdef
  have hL : 0 < L := log_pos hN
  set c := (1 - α) * L with hc
  have hcpos : 0 < c := by dsimp [c]; exact mul_pos (by linarith) hL
  have hcmin : 2 * L / 3 ≤ c := by dsimp [c]; nlinarith
  have hy : y3_208 N = exp (L / 3) := by
    rw [y3_208, rpow_def_of_pos hNp, ← hLdef]; congr 1; ring
  have hu : (N : ℝ) ^ α = exp (α * L) := by
    rw [rpow_def_of_pos hNp, ← hLdef]; congr 1; ring
  have htop : ((N : ℝ) / (N : ℝ) ^ α) ^ ((1 : ℝ) / 2) = exp (c / 2) := by
    rw [hu, show (N : ℝ) = exp L by exact (exp_log hNp).symm,
      ← exp_sub, rpow_def_of_pos (exp_pos _), log_exp]
    congr 1
    dsimp [c]
    ring
  unfold H208
  rw [hy, htop, hu]
  set a := exp (L / 3) with ha
  set b := exp (c / 2) with hb
  have hab : a ≤ b := exp_le_exp.mpr (by linarith)
  have hI : ∀ t ∈ Set.uIcc a b, 0 < t ∧ 0 < log t ∧ 0 < c - log t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 := (exp_pos (L / 3)).trans_le ht.1
    have hlo : L / 3 ≤ log t := by
      simpa only [log_exp] using log_le_log (exp_pos _) ht.1
    have hhi : log t ≤ c / 2 := by
      simpa only [hb, log_exp] using log_le_log ht0 ht.2
    exact ⟨ht0, by linarith, by linarith⟩
  have hlogarg (t : ℝ) (ht : 0 < t) :
      log (N / (exp (α * L) * t)) = c - log t := by
    rw [log_div hNp.ne' (by positivity), log_mul (exp_pos _).ne' ht.ne', log_exp]
    dsimp [c, L]
    ring
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun t => (log (log t) - log (c - log t)) / c)
        (1 / (t * log t * (c - log t))) t := by
    intro t ht
    obtain ⟨ht0, hlt, hct⟩ := hI t ht
    have d := (((hasDerivAt_log ht0.ne').log hlt.ne').sub
      (((hasDerivAt_log ht0.ne').const_sub c).log hct.ne')).div_const c
    convert d using 1
    field_simp
    ring
  have hcont : ContinuousOn (fun t => 1 / (t * log t * (c - log t))) (Set.uIcc a b) := by
    apply ContinuousOn.div continuousOn_const
    · exact (continuousOn_id.mul (continuousOn_log.mono fun t ht => (hI t ht).1.ne')).mul
        (continuousOn_const.sub (continuousOn_log.mono fun t ht => (hI t ht).1.ne'))
    · intro t ht
      obtain ⟨ht0, hlt, hct⟩ := hI t ht
      positivity
  rw [intervalIntegral.integral_congr (fun t ht => by rw [hlogarg t (hI t ht).1]),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  have hla : log a = L / 3 := by rw [ha, log_exp]
  have hlb : log b = c / 2 := by rw [hb, log_exp]
  rw [hla, hlb, show c - c / 2 = c / 2 by ring, sub_self, zero_div, zero_sub]
  have hp : 0 < 2 - 3 * α := by linarith
  have he : c - L / 3 = (2 - 3 * α) * (L / 3) := by dsimp [c]; ring
  rw [he, log_mul hp.ne' (by positivity)]
  dsimp [c]
  ring

private theorem eq116_integral (N : ℕ) (hN : exp (exp 36) < N) :
    (∫ u in z8_208 N..y3_208 N, H208 N u / (u * log u)) = I73_208 / log N := by
  have hNp : (0 : ℝ) < N := (exp_pos _).trans hN
  have hL : exp 36 < log N := by simpa using log_lt_log (exp_pos _) hN
  have hLp : 0 < log N := (exp_pos _).trans hL
  have hN1 : (1 : ℝ) < N := by
    have := add_one_le_exp (exp 36)
    have := exp_pos (36 : ℝ)
    linarith
  set L := log (N : ℝ) with hLdef
  have hz : log (z8_208 N) = L / 8 := by rw [z8_208, log_rpow hNp]; ring
  have hy : log (y3_208 N) = L / 3 := by rw [y3_208, log_rpow hNp]; ring
  have hzpos : 0 < z8_208 N := rpow_pos_of_pos hNp _
  have hzy : z8_208 N ≤ y3_208 N := rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
  have hfacts : ∀ u ∈ Set.uIcc (z8_208 N) (y3_208 N),
      0 < u ∧ 1 / 8 ≤ log u / L ∧ log u / L ≤ 1 / 3 := by
    intro u hu
    rw [Set.uIcc_of_le hzy] at hu
    have hu0 := hzpos.trans_le hu.1
    have hlo := log_le_log hzpos hu.1
    have hhi := log_le_log hu0 hu.2
    rw [hz] at hlo
    rw [hy] at hhi
    exact ⟨hu0, (le_div_iff₀ hLp).2 (by linarith), (div_le_iff₀ hLp).2 (by linarith)⟩
  let g : ℝ → ℝ := fun β => log (2 - 3 * β) / (β * (1 - β))
  have hg : ContinuousOn g (Set.Icc (1 / 8) (1 / 3)) := by
    apply ContinuousOn.div
    · apply ContinuousOn.log
      · fun_prop
      · intro β hβ
        have : 0 < 2 - 3 * β := by obtain ⟨_, h⟩ := hβ; linarith
        exact this.ne'
    · fun_prop
    · intro β hβ
      obtain ⟨hlo, hhi⟩ := hβ
      have : 0 < β := by linarith
      have : 0 < 1 - β := by linarith
      positivity
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (f := fun u : ℝ => log u / L) (f' := fun u : ℝ => u⁻¹ / L) (g := g)
    (a := z8_208 N) (b := y3_208 N)
    (fun u hu => (hasDerivAt_log (hfacts u hu).1.ne').div_const L)
    ((continuousOn_inv₀.mono fun u hu => (hfacts u hu).1.ne').div_const L)
    (hg.mono (by
      rintro β ⟨u, hu, rfl⟩
      exact ⟨(hfacts u hu).2.1, (hfacts u hu).2.2⟩))
  have hze : log (z8_208 N) / L = (1 / 8 : ℝ) := by rw [hz]; field_simp
  have hye : log (y3_208 N) / L = (1 / 3 : ℝ) := by rw [hy]; field_simp
  rw [hze, hye] at hsub
  calc
    _ = ∫ u in z8_208 N..y3_208 N, (1 / L) * ((g ∘ (fun u : ℝ => log u / L)) u * (u⁻¹ / L)) := by
      apply intervalIntegral.integral_congr
      intro u hu
      obtain ⟨hu0, hlo, hhi⟩ := hfacts u hu
      have he : (N : ℝ) ^ (log u / L) = u := by
        rw [rpow_def_of_pos hNp]
        have : log (N : ℝ) * (log u / L) = log u := by rw [← hLdef]; field_simp
        rw [this, exp_log hu0]
      have hH := H_rpow_eq N hN1 (log u / L) hhi
      rw [he, ← hLdef] at hH
      dsimp only
      rw [hH]
      dsimp [g, Function.comp_def]
      field_simp
    _ = (1 / L) * I73_208 := by rw [intervalIntegral.integral_const_mul, hsub]; rfl
    _ = _ := by dsimp [L]; ring

private theorem Hz_eq (N : ℕ) (hN : exp (exp 36) < N) :
    H208 N (z8_208 N) = 8 / 7 * log (13 / 8) / log N := by
  have hN1 : (1 : ℝ) < N := by
    have := add_one_le_exp (exp 36)
    have := exp_pos (36 : ℝ)
    linarith
  have hh := H_rpow_eq N hN1 (1 / 8) (by norm_num)
  change H208 N ((N : ℝ) ^ ((1 : ℝ) / 8)) = _
  rw [hh]
  norm_num
  ring

/-! ### Part 1: Triple mass upper bound (adapted from Prime243, Abel243, Triple243, PrimeCount243, Mass243, Double243) -/

private theorem prime_endpoint_error (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    |(∑ p ∈ primesIco208 a b, (1 : ℝ) / p) -
      ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p| ≤ 2 / a := by
  classical
  let S := primesIco208 a b
  let T := (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
  have hb : 0 < b := ha.trans_le hab
  have hS (p : ℕ) : p ∈ S ↔ p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b := by
    simp only [S, primesIco208, mem_filter, mem_range, Nat.lt_ceil]
    tauto
  have hT (p : ℕ) : p ∈ T ↔ p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b := by
    simp only [T, mem_filter, mem_Ioc, Nat.floor_lt ha.le, Nat.le_floor_iff hb.le]
    tauto
  have hleft : ∀ p ∈ S \ T, (p : ℝ) = a := by
    intro p hp
    obtain ⟨hpS, hpT⟩ := mem_sdiff.mp hp
    obtain ⟨hpr, hpa, hpb⟩ := (hS p).mp hpS
    have hn : ¬ a < (p : ℝ) := by
      intro h
      exact hpT ((hT p).mpr ⟨hpr, h, hpb.le⟩)
    linarith
  have hright : ∀ p ∈ T \ S, (p : ℝ) = b := by
    intro p hp
    obtain ⟨hpT, hpS⟩ := mem_sdiff.mp hp
    obtain ⟨hpr, hpa, hpb⟩ := (hT p).mp hpT
    have hn : ¬ (p : ℝ) < b := by
      intro h
      exact hpS ((hS p).mpr ⟨hpr, hpa.le, h⟩)
    linarith
  have hcardL : #(S \ T) ≤ 1 := card_le_one.mpr (by
    intro p hp q hq
    exact_mod_cast (hleft p hp).trans (hleft q hq).symm)
  have hcardR : #(T \ S) ≤ 1 := card_le_one.mpr (by
    intro p hp q hq
    exact_mod_cast (hright p hp).trans (hright q hq).symm)
  have hsmall (E : Finset ℕ) (hcard : #E ≤ 1) (hmin : ∀ p ∈ E, a ≤ (p : ℝ)) :
      (∑ p ∈ E, (1 : ℝ) / p) ≤ 1 / a := by
    calc
      _ ≤ ∑ _p ∈ E, (1 : ℝ) / a := sum_le_sum (fun p hp =>
        one_div_le_one_div_of_le ha (hmin p hp))
      _ = (#E : ℝ) * (1 / a) := by simp
      _ ≤ 1 * (1 / a) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := one_mul _
  have hL := hsmall (S \ T) hcardL (fun p hp => by rw [hleft p hp])
  have hR := hsmall (T \ S) hcardR (fun p hp => by rw [hright p hp]; exact hab)
  have heq : (∑ p ∈ S, (1 : ℝ) / p) - ∑ p ∈ T, (1 : ℝ) / p =
      (∑ p ∈ S \ T, (1 : ℝ) / p) - ∑ p ∈ T \ S, (1 : ℝ) / p :=
    sum_sdiff_sub_sum_sdiff.symm
  change |(∑ p ∈ S, (1 : ℝ) / p) - ∑ p ∈ T, (1 : ℝ) / p| ≤ _
  rw [heq]
  have hnL : 0 ≤ ∑ p ∈ S \ T, (1 : ℝ) / p := sum_nonneg (fun _ _ => by positivity)
  have hnR : 0 ≤ ∑ p ∈ T \ S, (1 : ℝ) / p := sum_nonneg (fun _ _ => by positivity)
  rw [show (2 : ℝ) / a = 2 * (1 / a) by ring, abs_le]
  constructor <;> linarith

private theorem prime_interval_error (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    |(∑ p ∈ primesIco208 a b, (1 : ℝ) / p) - (log (log b) - log (log a))| ≤ 6 / log a := by
  have ha0 : 0 < a := by linarith
  have hla : 0 < log a := log_pos (by linarith)
  have hM := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block ha hab
  have hE := prime_endpoint_error a b ha0 hab
  have htotal : |(∑ p ∈ primesIco208 a b, (1 : ℝ) / p) - (log (log b) - log (log a))| ≤
      2 / a + 4 / log a := by
    calc
      _ ≤ |(∑ p ∈ primesIco208 a b, (1 : ℝ) / p) -
          ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p| +
        |(∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
          (log (log b) - log (log a))| := by
        convert abs_add_le
          ((∑ p ∈ primesIco208 a b, (1 : ℝ) / p) -
            ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p)
          ((∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
            (log (log b) - log (log a))) using 1 <;> ring
      _ ≤ _ := add_le_add hE hM
  have hinv : 1 / a ≤ 1 / log a := one_div_le_one_div_of_le hla
    (by have := log_le_sub_one_of_pos ha0; linarith)
  simp only [div_eq_mul_inv, one_mul] at htotal hinv ⊢
  linarith only [htotal, hinv]

private theorem prime_abel_monotone_bound (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b)
    (f f' : ℝ → ℝ) (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hfc : ContinuousOn f' (Set.Icc a b))
    (hfa : 0 ≤ f a) (hf' : ∀ t ∈ Set.Icc a b, 0 ≤ f' t) :
    ∑ p ∈ s, f p / p ≤ (∫ t in a..b, f t / (t * log t)) + 6 / log a * f b := by
  apply prime_abel_monotone a b (6 / log a) (by linarith) hab s hs f f' hf hfc hfa hf'
  intro x y hax hxy _hyb
  have hx2 : 2 ≤ x := ha.trans hax
  have h := (le_abs_self _).trans (prime_interval_error x y hx2 hxy)
  have hlog : 0 < log a := log_pos (by linarith)
  have hle : 6 / log x ≤ 6 / log a := by
    apply div_le_div_of_nonneg_left (by norm_num) hlog
    exact log_le_log (by linarith) hax
  linarith

private theorem prime_abel_antitone_bound (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b)
    (f f' : ℝ → ℝ) (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hfc : ContinuousOn f' (Set.Icc a b))
    (hfb : 0 ≤ f b) (hf' : ∀ t ∈ Set.Icc a b, f' t ≤ 0) :
    ∑ p ∈ s, f p / p ≤ (∫ t in a..b, f t / (t * log t)) + 6 / log a * f a := by
  apply prime_abel_antitone a b (6 / log a) (by linarith) hab s hs f f' hf hfc hfb hf'
  intro x y hax hxy _hyb
  have hx2 : 2 ≤ x := ha.trans hax
  have h := (le_abs_self _).trans (prime_interval_error x y hx2 hxy)
  have hlog : 0 < log a := log_pos (by linarith)
  have hle : 6 / log x ≤ 6 / log a := by
    apply div_le_div_of_nonneg_left (by norm_num) hlog
    exact log_le_log (by linarith) hax
  linarith

private theorem hP_prime_sum_coarse (N p : ℕ) (hN : (0 : ℝ) < N) (hp : (0 : ℝ) < p)
    (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b)
    (hb : 0 < log (N / (p * b))) (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime ∧ a ≤ (q : ℝ) ∧ (q : ℝ) < b) :
    ∑ q ∈ s, 1 / ((q : ℝ) * log (N / (p * q))) ≤
      (∫ t in a..b, 1 / (t * log t * log (N / (p * t)))) +
        6 / log a * hP208 N p b := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 < a := by linarith
  have htpos : ∀ t ∈ Set.Icc a b, 0 < t := fun t ht => ha0.trans_le ht.1
  have hlpos : ∀ t ∈ Set.Icc a b, 0 < log (N / (p * t)) := by
    intro t ht
    apply hb.trans_le
    apply log_le_log (div_pos hN (mul_pos hp (ha0.trans_le hab)))
    apply div_le_div_of_nonneg_left hN.le (mul_pos hp (htpos t ht))
    exact mul_le_mul_of_nonneg_left ht.2 hp.le
  let f' : ℝ → ℝ := fun t => 1 / (t * log (N / (p * t)) ^ 2)
  have hf : ∀ t ∈ Set.Icc a b, HasDerivAt (hP208 N p) (f' t) t := by
    intro t ht
    have ht0 := htpos t ht
    have harg := div_pos hN (mul_pos hp ht0)
    have hd := (((hasDerivAt_const t (N : ℝ)).div
      ((hasDerivAt_id t).const_mul (p : ℝ)) (mul_pos hp ht0).ne').log harg.ne').inv
      (hlpos t ht).ne'
    convert hd using 1
    · funext u
      simp [hP208, one_div]
    · dsimp [f']
      field_simp
      <;> ring
  have hfc : ContinuousOn f' (Set.Icc a b) := by
    intro t ht
    have ht0 := htpos t ht
    have hl0 := hlpos t ht
    have hp0 := hp.ne'
    have hpt : (p : ℝ) * t ≠ 0 := (mul_pos hp ht0).ne'
    have harg := (div_pos hN (mul_pos hp ht0)).ne'
    have hd : t * log (N / (p * t)) ^ 2 ≠ 0 := mul_ne_zero ht0.ne' (pow_ne_zero 2 hl0.ne')
    apply ContinuousAt.continuousWithinAt
    dsimp [f']
    fun_prop (disch := assumption)
  have hh := prime_abel_monotone_bound a b ha hab s hs
    (hP208 N p) f' hf hfc (by dsimp [hP208]; exact (one_div_pos.mpr (hlpos a ⟨le_rfl, hab⟩)).le)
    (fun t ht => by have ht0 := htpos t ht; dsimp [f']; positivity)
  convert hh using 1
  · apply sum_congr rfl
    intro q hq
    dsimp [hP208]
    ring
  · congr 1
    · apply intervalIntegral.integral_congr
      intro t ht
      dsimp [hP208]
      ring

private theorem chen_weight_sum_coarse (L a b : ℝ) (hL : 0 < L) (ha : 2 ≤ a)
    (hab : a ≤ b) (hb : log b ≤ L / 3) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b)
    (f : ℝ → ℝ)
    (hformula : ∀ t ∈ Set.Icc a b,
      f t = log (2 - 3 * (log t / L)) / ((1 - log t / L) * L)) :
    ∑ p ∈ s, f p / p ≤ (∫ t in a..b, f t / (t * log t)) + 6 / log a * f a := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 < a := by linarith
  have hfacts : ∀ t ∈ Set.Icc a b,
      0 < t ∧ log t / L ∈ Set.Icc (0 : ℝ) (1 / 3) := by
    intro t ht
    have ht0 := ha0.trans_le ht.1
    have htl : 0 < log t := log_pos (ha1.trans_le ht.1)
    have hhi := (log_le_log ht0 ht.2).trans hb
    exact ⟨ht0, (div_pos htl hL).le, (div_le_iff₀ hL).2 (by linarith)⟩
  let F : ℝ → ℝ := fun α => log (2 - 3 * α) / (1 - α)
  let F' : ℝ → ℝ := fun α =>
    ((-3 / (2 - 3 * α)) * (1 - α) + log (2 - 3 * α)) / (1 - α) ^ 2
  have hderiv : ∀ α ∈ Set.Icc (0 : ℝ) (1 / 3), HasDerivAt F (F' α) α := by
    intro α hα
    have hp : 0 < 2 - 3 * α := by have := hα.2; linarith
    have hd : 0 < 1 - α := by have := hα.2; linarith
    have d1 := (((hasDerivAt_id α).const_mul 3).const_sub 2).log hp.ne'
    have d2 := (hasDerivAt_id α).const_sub 1
    convert d1.div d2 hd.ne' using 1
    · rfl
    · dsimp [F']; ring
  have hnonpos : ∀ α ∈ Set.Icc (0 : ℝ) (1 / 3), F' α ≤ 0 := by
    intro α hα
    have hp : 0 < 2 - 3 * α := by have := hα.2; linarith
    have hl := log_le_sub_one_of_pos hp
    have hlg : log (2 - 3 * α) ≤ 1 := by have := hα.1; linarith
    have hr : (-3 / (2 - 3 * α)) * (1 - α) ≤ -1 := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hp).2
      linarith
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  let G : ℝ → ℝ := fun t => F (log t / L) / L
  let G' : ℝ → ℝ := fun t => (F' (log t / L) * (t⁻¹ / L)) / L
  have hG : ∀ t ∈ Set.Icc a b, HasDerivAt G (G' t) t := by
    intro t ht
    exact ((hderiv (log t / L) (hfacts t ht).2).comp t
      ((hasDerivAt_log (hfacts t ht).1.ne').div_const L)).div_const L
  have hGc : ContinuousOn G' (Set.Icc a b) := by
    intro t ht
    obtain ⟨ht0, hαlo, hαhi⟩ := hfacts t ht
    have hp : 2 - 3 * (log t / L) ≠ 0 := by linarith
    have hd : 1 - log t / L ≠ 0 := by linarith
    have hd2 : (1 - log t / L) ^ 2 ≠ 0 := pow_ne_zero 2 hd
    have htne := ht0.ne'
    have hF : ContinuousAt F' ((fun u : ℝ => log u / L) t) := by
      dsimp [F']
      fun_prop (disch := assumption)
    have hti : ContinuousAt (fun t : ℝ => t⁻¹) t := by fun_prop (disch := assumption)
    exact (((hF.comp (f := fun u : ℝ => log u / L) ((continuousAt_log htne).div_const L)).mul
      (hti.div_const L)).div_const L).continuousWithinAt
  have heq : ∀ t ∈ Set.Icc a b, G t = f t := by
    intro t ht
    rw [hformula t ht]
    dsimp [G, F]
    rw [div_div]
  have hGb : 0 ≤ G b := by
    obtain ⟨hαlo, hαhi⟩ := (hfacts b ⟨hab, le_rfl⟩).2
    dsimp [G, F]
    apply div_nonneg _ hL.le
    apply div_nonneg _ (by linarith)
    exact log_nonneg (by linarith)
  have hh := prime_abel_antitone_bound a b ha hab s hs G G'
    hG hGc hGb (fun t ht => div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (hnonpos _ (hfacts t ht).2)
        (div_nonneg (inv_nonneg.mpr (hfacts t ht).1.le) hL.le)) hL.le)
  convert hh using 1
  · apply sum_congr rfl
    intro p hp
    rw [heq p ⟨(hs p hp).2.1, (hs p hp).2.2.le⟩]
  · congr 1
    · apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      dsimp only
      rw [heq t ht]
    · rw [heq a ⟨le_rfl, hab⟩]

private theorem triple_count_le_prime_majorant (N : ℕ) :
    (#(TSet208 N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) ≤
      primeTripleMajorant208 N := by
  classical
  let S := TSet208 N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))
  let T := (middlePrimes208 N).sigma fun p₁ =>
    (primesIco208 ((N : ℝ) ^ ((1 : ℝ) / 3)) (√((N : ℝ) / p₁))).sigma fun p₂ =>
      Nat.primesLE ⌊(N : ℝ) / (p₁ * p₂)⌋₊
  have hwit : ∀ m ∈ S, ∃ p₁ p₂ p₃ : ℕ,
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ (N : ℝ) ^ ((1 : ℝ) / 8) ≤ p₁ ∧
      (p₁ : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ (N : ℝ) ^ ((1 : ℝ) / 3) ≤ p₂ ∧
      p₂ ≤ p₃ ∧ m = p₁ * p₂ * p₃ := by
    intro m hm
    exact (mem_filter.mp hm).2.2
  choose p q r hp hq hr hzp hpy hyq hqr he using hwit
  let f : S → T := fun x => ⟨⟨p x.1 x.2, ⟨q x.1 x.2, r x.1 x.2⟩⟩, by
    have hpp : (0 : ℝ) < p x.1 x.2 := by exact_mod_cast (hp x.1 x.2).pos
    have hqp : (0 : ℝ) < q x.1 x.2 := by exact_mod_cast (hq x.1 x.2).pos
    have hprodNat : p x.1 x.2 * q x.1 x.2 * r x.1 x.2 < N := by
      rw [← he x.1 x.2]
      exact mem_range.mp (mem_filter.mp x.2).1
    have hprod : (p x.1 x.2 : ℝ) * q x.1 x.2 * r x.1 x.2 < N := by
      exact_mod_cast hprodNat
    have hqrR : (q x.1 x.2 : ℝ) ≤ r x.1 x.2 := by exact_mod_cast hqr x.1 x.2
    have hqb : (q x.1 x.2 : ℝ) < √((N : ℝ) / p x.1 x.2) := by
      apply (lt_sqrt (by positivity)).2
      apply (lt_div_iff₀ hpp).2
      have hh := mul_le_mul_of_nonneg_left hqrR (mul_nonneg hpp.le hqp.le)
      nlinarith
    have hrb : r x.1 x.2 ≤ ⌊(N : ℝ) / (p x.1 x.2 * q x.1 x.2)⌋₊ := by
      apply Nat.le_floor
      apply (le_div_iff₀ (mul_pos hpp hqp)).2
      nlinarith
    exact mem_sigma.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_ceil.mpr (hpy x.1 x.2)), hp x.1 x.2, hzp x.1 x.2⟩,
      mem_sigma.mpr ⟨mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_ceil.mpr hqb), hq x.1 x.2, hyq x.1 x.2⟩,
        Nat.mem_primesLE.mpr ⟨hrb, hr x.1 x.2⟩⟩⟩⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have hpq : p x.1 x.2 = p y.1 y.2 := congrArg (fun z : T => z.1.1) hxy
    have hqq : q x.1 x.2 = q y.1 y.2 := congrArg (fun z : T => z.1.2.1) hxy
    have hrq : r x.1 x.2 = r y.1 y.2 := congrArg (fun z : T => z.1.2.2) hxy
    apply Subtype.ext
    rw [he x.1 x.2, he y.1 y.2, hpq, hqq, hrq]
  have hc := Finset.card_le_card_of_injective hinj
  have hcR : (S.card : ℝ) ≤ T.card := by exact_mod_cast hc
  simpa only [S, T, primeTripleMajorant208, card_sigma,
    Nat.primesLE_card_eq_primeCounting, Nat.cast_sum] using hcR

private theorem primeCounting_real_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1 + ε) * x / log x := by
  have hnat : ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ) ≤ (1 + ε / 2) * n / log n := by
    obtain ⟨N₀, hN₀⟩ := LeanLab.AlmostPrimeSums.S146PiBounds.pi_upper_nat
    have hlog := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 / ε)
    filter_upwards [eventually_ge_atTop (max N₀ 3), hlog] with n hn hln
    have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
    have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hl : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
    have h1 := hN₀ n hn0
    have h2 : 2 * (n : ℝ) / log n ^ 2 ≤ (ε / 2) * n / log n := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hl) hl]
      have : 4 ≤ ε * log (n : ℝ) := (div_le_iff₀ hε).mp hln
      nlinarith [mul_pos hnp hl]
    have h3 : (n : ℝ) / log n + (ε / 2) * n / log n = (1 + ε / 2) * n / log n := by ring
    linarith
  have hfloor := (tendsto_nat_floor_atTop :
    Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop).eventually hnat
  have hlog := tendsto_log_atTop.eventually_ge_atTop (2 * (1 + ε) * log 2 / ε)
  filter_upwards [hfloor, hlog, eventually_ge_atTop (4 : ℝ)] with x hπ hthreshold hx4
  have hx : 0 < x := by linarith
  have hxlog : 0 < log x := log_pos (by linarith)
  have hfl : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
    have hh := Nat.lt_floor_add_one x
    linarith
  have hflpos : 0 < (⌊x⌋₊ : ℝ) := (div_pos hx (by norm_num)).trans_le hfl
  have hlogfl : 0 < log (⌊x⌋₊ : ℝ) := log_pos (by linarith)
  have hden : 0 < log x - log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by linarith))
  have hloglo : log x - log 2 ≤ log (⌊x⌋₊ : ℝ) := by
    have hh := log_le_log (div_pos hx (by norm_num)) hfl
    rwa [log_div hx.ne' (by norm_num)] at hh
  have hcoef : (1 + ε / 2) / (log x - log 2) ≤ (1 + ε) / log x := by
    rw [div_le_div_iff₀ hden hxlog]
    have hh := (div_le_iff₀ hε).mp hthreshold
    nlinarith
  calc
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1 + ε / 2) * (⌊x⌋₊ : ℝ) / log (⌊x⌋₊ : ℝ) := hπ
    _ ≤ (1 + ε / 2) * x / log (⌊x⌋₊ : ℝ) := by
      apply div_le_div_of_nonneg_right _ hlogfl.le
      exact mul_le_mul_of_nonneg_left (Nat.floor_le hx.le) (by positivity)
    _ ≤ (1 + ε / 2) * x / (log x - log 2) := by
      exact div_le_div_of_nonneg_left (by positivity) hden hloglo
    _ = x * ((1 + ε / 2) / (log x - log 2)) := by ring
    _ ≤ x * ((1 + ε) / log x) := mul_le_mul_of_nonneg_left hcoef hx.le
    _ = (1 + ε) * x / log x := by ring

private theorem primeCounting_triple_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ∀ p₁ ∈ middlePrimes208 N,
      ∀ p₂ ∈ primesIco208 ((N : ℝ) ^ ((1 : ℝ) / 3)) (√((N : ℝ) / p₁)),
      (Nat.primeCounting ⌊(N : ℝ) / (p₁ * p₂)⌋₊ : ℝ) ≤
        (1 + ε) * N * (1 / (p₁ : ℝ)) *
          (1 / ((p₂ : ℝ) * log ((N : ℝ) / (p₁ * p₂)))) := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp (primeCounting_real_upper ε hε)
  have hy : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hy.eventually_ge_atTop X] with N hN
  intro p₁ hp₁ p₂ hp₂
  have hp1 : p₁.Prime := (mem_filter.mp hp₁).2.1
  have hp2 : p₂.Prime := (mem_filter.mp hp₂).2.1
  have hp1R : (0 : ℝ) < p₁ := by exact_mod_cast hp1.pos
  have hp2R : (0 : ℝ) < p₂ := by exact_mod_cast hp2.pos
  have hlow : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ p₂ := (mem_filter.mp hp₂).2.2
  have hupp : (p₂ : ℝ) < √((N : ℝ) / p₁) :=
    Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hp₂).1)
  have hsquare : (p₂ : ℝ) ^ 2 < (N : ℝ) / p₁ := (lt_sqrt hp2R.le).mp hupp
  rw [lt_div_iff₀ hp1R] at hsquare
  have hquot : (p₂ : ℝ) < (N : ℝ) / (p₁ * p₂) := by
    apply (lt_div_iff₀ (mul_pos hp1R hp2R)).mpr
    nlinarith only [hsquare]
  have hh := hX ((N : ℝ) / (p₁ * p₂)) (hN.trans (hlow.trans hquot.le))
  convert hh using 1 <;> simp only [div_eq_mul_inv, mul_inv_rev, one_mul] <;> ring

private theorem triple_count_le_double_kernel (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (#(TSet208 N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) ≤
        (1 + ε) * N * doubleKernel208 N := by
  filter_upwards [primeCounting_triple_uniform ε hε] with N hπ
  refine (triple_count_le_prime_majorant N).trans ?_
  dsimp [primeTripleMajorant208, doubleKernel208]
  rw [mul_sum]
  apply sum_le_sum
  intro p₁ hp₁
  have hh := sum_le_sum (fun p₂ hp₂ => hπ p₁ hp₁ p₂ hp₂)
  simpa only [mul_sum, mul_assoc] using hh

private theorem large_log (N : ℕ) (hN : exp (exp 36) < N) : 144 < log (N : ℝ) := by
  have hL : exp 36 < log (N : ℝ) := by simpa using log_lt_log (exp_pos _) hN
  have hh := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 36) 3
  simp [Finset.sum_range_succ, Nat.factorial] at hh
  norm_num at hh
  linarith

private theorem inner_kernel_upper (N : ℕ) (hN : exp (exp 36) < N) (p : ℕ)
    (hp : p ∈ middlePrimes208 N) :
    (∑ q ∈ primesIco208 (y3_208 N) (√((N : ℝ) / p)),
      1 / ((q : ℝ) * log ((N : ℝ) / (p * q)))) ≤ H208 N p + 54 / log N ^ 2 := by
  have hNp : (0 : ℝ) < N := (exp_pos _).trans hN
  have hLbig := large_log N hN
  have hLp : 0 < log (N : ℝ) := by linarith
  have hpp : (0 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1.pos
  have hpy : (p : ℝ) < y3_208 N := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hp).1)
  have hy0 : 0 < y3_208 N := rpow_pos_of_pos hNp _
  have hly : log (y3_208 N) = log N / 3 := by rw [y3_208, log_rpow hNp]; ring
  have hlp : log (p : ℝ) < log N / 3 := by
    have hh := log_lt_log hpp hpy
    rwa [hly] at hh
  have hy2 : 2 ≤ y3_208 N := by
    have hh := add_one_le_exp (log (y3_208 N))
    rw [exp_log hy0, hly] at hh
    linarith
  have hq : 0 < (N : ℝ) / p := div_pos hNp hpp
  have hs0 : 0 < √((N : ℝ) / p) := sqrt_pos_of_pos hq
  have hls : log (√((N : ℝ) / p)) = (log N - log p) / 2 := by
    rw [log_sqrt hq.le, log_div hNp.ne' hpp.ne']
  have hys : y3_208 N ≤ √((N : ℝ) / p) := by
    apply (log_le_log_iff hy0 hs0).mp
    rw [hly, hls]
    linarith
  have hlog : 0 < log (N / (p * √(N / p))) := by
    rw [log_div hNp.ne' (mul_pos hpp hs0).ne', log_mul hpp.ne' hs0.ne', hls]
    linarith
  have hh := hP_prime_sum_coarse N p hNp hpp (y3_208 N) (√((N : ℝ) / p)) hy2 hys hlog
    (primesIco208 (y3_208 N) (√((N : ℝ) / p)))
    (by
      intro q hq
      exact ⟨(mem_filter.mp hq).2.1, (mem_filter.mp hq).2.2,
        Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hq).1)⟩)
  have hH : (∫ t in y3_208 N..√((N : ℝ) / p), 1 / (t * log t * log (N / (p * t)))) = H208 N p := by
    simp only [H208, sqrt_eq_rpow]
  rw [hH] at hh
  have hweight : hP208 N p (√((N : ℝ) / p)) ≤ 3 / log N := by
    unfold hP208
    have hg : log (N : ℝ) / 3 ≤ log (N / (p * √(N / p))) := by
      rw [log_div hNp.ne' (mul_pos hpp hs0).ne', log_mul hpp.ne' hs0.ne', hls]
      linarith
    have hr := one_div_le_one_div_of_le (by positivity : 0 < log (N : ℝ) / 3) hg
    convert hr using 1 <;> field_simp <;> ring
  have herr : 6 / log (y3_208 N) * hP208 N p (√((N : ℝ) / p)) ≤ 54 / log N ^ 2 := by
    calc
      _ ≤ 6 / log (y3_208 N) * (3 / log N) := mul_le_mul_of_nonneg_left hweight
        (by rw [hly]; positivity)
      _ = _ := by rw [hly]; field_simp; ring
  exact hh.trans (by linarith [herr])

private theorem outer_kernel_upper (N : ℕ) (hN : exp (exp 36) < N) :
    (∑ p ∈ middlePrimes208 N, H208 N p / p) ≤ I73_208 / log N +
      (384 / 7 * log (13 / 8 : ℝ)) / log N ^ 2 := by
  have hNp : (0 : ℝ) < N := (exp_pos _).trans hN
  have hLbig := large_log N hN
  have hLp : 0 < log (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) < N := (one_lt_exp_iff.mpr (exp_pos 36)).trans hN
  have hz : log (z8_208 N) = log N / 8 := by rw [z8_208, log_rpow hNp]; ring
  have hy : log (y3_208 N) = log N / 3 := by rw [y3_208, log_rpow hNp]; ring
  have hz0 : 0 < z8_208 N := rpow_pos_of_pos hNp _
  have hzy : z8_208 N ≤ y3_208 N := rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
  have hz2 : 2 ≤ z8_208 N := by
    have hh := add_one_le_exp (log (z8_208 N))
    rw [exp_log hz0, hz] at hh
    linarith
  have hs := chen_weight_sum_coarse (log N) (z8_208 N) (y3_208 N) hLp hz2 hzy hy.le
    (middlePrimes208 N)
    (by
      intro p hp
      exact ⟨(mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2,
        Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hp).1)⟩) (H208 N)
    (by
      intro u hu
      have hu0 := hz0.trans_le hu.1
      have hlogu : log u / log N ≤ 1 / 3 := by
        apply (div_le_iff₀ hLp).2
        have hh := log_le_log hu0 hu.2
        rw [hy] at hh
        linarith
      have he : (N : ℝ) ^ (log u / log N) = u := by
        rw [rpow_def_of_pos hNp]
        have hh : log (N : ℝ) * (log u / log N) = log u := by field_simp
        rw [hh, exp_log hu0]
      have hh := H_rpow_eq N hN1 (log u / log N) hlogu
      rwa [he] at hh)
  rw [eq116_integral N hN, Hz_eq N hN, hz] at hs
  convert hs using 1 <;> field_simp <;> ring

private theorem middle_reciprocal_le_two (N : ℕ) (hN : exp (exp 36) < N) :
    (∑ p ∈ middlePrimes208 N, (1 : ℝ) / p) ≤ 2 := by
  have hNp : (0 : ℝ) < N := (exp_pos _).trans hN
  have hLbig := large_log N hN
  have hLp : 0 < log (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) < N := (one_lt_exp_iff.mpr (exp_pos 36)).trans hN
  have hz : log (z8_208 N) = log N / 8 := by rw [z8_208, log_rpow hNp]; ring
  have hy : log (y3_208 N) = log N / 3 := by rw [y3_208, log_rpow hNp]; ring
  have hz0 : 0 < z8_208 N := rpow_pos_of_pos hNp _
  have hzy : z8_208 N ≤ y3_208 N := rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
  have hz2 : 2 ≤ z8_208 N := by
    have hh := add_one_le_exp (log (z8_208 N))
    rw [exp_log hz0, hz] at hh
    linarith
  have hsum := (le_abs_self _).trans (prime_interval_error (z8_208 N) (y3_208 N) hz2 hzy)
  have hmain : log (log (y3_208 N)) - log (log (z8_208 N)) = log (8 / 3 : ℝ) := by
    rw [hz, hy, log_div hLp.ne' (by norm_num), log_div hLp.ne' (by norm_num),
      log_div (by norm_num : (8 : ℝ) ≠ 0) (by norm_num)]
    ring
  rw [hmain, hz] at hsum
  have he : 6 / (log (N : ℝ) / 8) = 48 / log N := by field_simp; ring
  rw [he] at hsum
  have h48 : 48 / log (N : ℝ) ≤ 1 / 3 := by
    rw [div_le_iff₀ hLp]
    linarith
  have hlog := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 3)
  change (∑ p ∈ primesIco208 (z8_208 N) (y3_208 N), (1 : ℝ) / p) ≤ 2
  linarith

private theorem double_kernel_upper (N : ℕ) (hN : exp (exp 36) < N) :
    doubleKernel208 N ≤ I73_208 / log N +
      (384 / 7 * log (13 / 8 : ℝ) + 108) / log N ^ 2 := by
  have houter := outer_kernel_upper N hN
  have hrecip := middle_reciprocal_le_two N hN
  have hstep : doubleKernel208 N ≤ (∑ p ∈ middlePrimes208 N, H208 N p / p) +
      (54 / log N ^ 2) * ∑ p ∈ middlePrimes208 N, (1 : ℝ) / p := by
    dsimp [doubleKernel208]
    have hh := sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left
      (inner_kernel_upper N hN p hp) (by positivity : 0 ≤ 1 / (p : ℝ)))
    convert hh using 1
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    ring
  calc
    doubleKernel208 N ≤ _ := hstep
    _ ≤ (I73_208 / log N + (384 / 7 * log (13 / 8 : ℝ)) / log N ^ 2) +
        (54 / log N ^ 2) * 2 := add_le_add houter
          (mul_le_mul_of_nonneg_left hrecip (by positivity))
    _ = _ := by ring

private theorem double_kernel_upper_eventual (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, log N * doubleKernel208 N ≤ I73_208 + ε := by
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have herr := hlog.const_div_atTop (384 / 7 * log (13 / 8 : ℝ) + 108)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (exp (exp (36 : ℝ))),
    herr.eventually (gt_mem_nhds hε)] with N hN hsmall
  have hLp : 0 < log (N : ℝ) := by have := large_log N hN; linarith
  have hh := mul_le_mul_of_nonneg_left (double_kernel_upper N hN) hLp.le
  have he : log (N : ℝ) * (I73_208 / log N +
      (384 / 7 * log (13 / 8 : ℝ) + 108) / log N ^ 2) =
      I73_208 + (384 / 7 * log (13 / 8 : ℝ) + 108) / log N := by field_simp
  rw [he] at hh
  exact hh.trans (by linarith)

/-- Unconditional upper bound for the unsifted Chen triple count, BJS Lemma 52. -/
theorem triple_mass_upper_208 :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (#(TSet208 N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ)
        ≤ ((∫ β in (1 / 8 : ℝ)..(1 / 3), log (2 - 3 * β) / (β * (1 - β))) + ε) *
          ((N : ℝ) / log N) := by
  intro ε hε
  let δ := min 1 (ε / 4)
  have hδ : 0 < δ := by dsimp [δ]; exact lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε / 4 := min_le_right _ _
  have hcb : I73_208 < 1 := by
    have hh := BJS.cbar_lt
    unfold BJS.cbar at hh
    unfold I73_208
    linarith
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith
  have hprod := mul_le_mul_of_nonneg_left hcb.le hδ.le
  have hcoeff : (1 + δ) * (I73_208 + δ) ≤ I73_208 + ε := by nlinarith [hprod]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((triple_count_le_double_kernel δ hδ).and
      ((double_kernel_upper_eventual δ hδ).and (eventually_ge_atTop (2 : ℕ))))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hcount, hker, hN2⟩ := hN₀ N hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLp : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hmain : (1 + δ) * N * doubleKernel208 N ≤ (1 + δ) * (I73_208 + δ) * (N / log N) := by
    have hh := mul_le_mul_of_nonneg_left hker (show 0 ≤ (1 + δ) * N / log N by positivity)
    convert hh using 1 <;> field_simp <;> ring
  exact hcount.trans (hmain.trans (mul_le_mul_of_nonneg_right hcoeff (div_nonneg hNp.le hLp.le)))

/-! ### Part 2: Switched linear sieve upper bound (adapted from Decomp243cFeed1122Switched) -/

private theorem sieveProduct208_pos (N : ℕ) (θ : ℝ) : 0 < sieveProduct208 N θ := by
  apply prod_pos
  intro p hp
  have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.2.1
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

private theorem sw_loglog_le (B : ℝ) (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, B * log (log (N : ℝ)) ≤ log (N : ℝ) / 24 := by
  have hlittle : (fun x : ℝ => log (log x)) =o[atTop] (fun x : ℝ => log x) :=
    Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
  have hev : ∀ᶠ x : ℝ in atTop, |log (log x)| ≤ (1 / (24 * B)) * |log x| :=
    hlittle.bound (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hev, eventually_ge_atTop 3]
    with N hN hN3
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hL : 0 < log (N : ℝ) := log_pos hN1
  rw [abs_of_pos hL] at hN
  have h1 : log (log (N : ℝ)) ≤ |log (log (N : ℝ))| := le_abs_self _
  have h1' : B * log (log (N : ℝ)) ≤ B * |log (log (N : ℝ))| :=
    mul_le_mul_of_nonneg_left h1 hB.le
  have h2 : B * |log (log (N : ℝ))| ≤ log (N : ℝ) / 24 := by
    calc B * |log (log (N : ℝ))| ≤ B * ((1 / (24 * B)) * log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hN hB.le
      _ = log (N : ℝ) / 24 := by field_simp
  linarith [h1', h2]

private lemma s146_fac_ge_one {p : ℝ} (hp : 2 ≤ p) : 1 ≤ (1 - 1 / p)⁻¹ := by
  have h1 : 0 < 1 - 1 / p := by
    have : 1 / p ≤ 1 / 2 := by gcongr
    linarith
  have h2 : 1 - 1 / p ≤ 1 := by
    have : 0 ≤ 1 / p := by positivity
    linarith
  exact one_le_inv₀ h1 |>.mpr h2

private lemma s146_fac_le_exp {q w : ℝ} (hw : 2 ≤ w) (hq : w ≤ q) : (1 - 1 / q)⁻¹ ≤ exp (2 / log w) := by
  have hq2 : 2 ≤ q := le_trans hw hq
  have hqp : 0 < q - 1 := by linarith
  have heq : (1 - 1 / q)⁻¹ = 1 + 1 / (q - 1) := by
    field_simp
    ring
  rw [heq]
  have hx := add_one_le_exp (1 / (q - 1))
  refine le_trans (by rw [add_comm]; exact hx) (exp_le_exp.mpr ?_)
  have hlw : 0 < log w := log_pos (by linarith)
  have hlw2 : log w ≤ w - 1 := by
    have := log_le_sub_one_of_pos (show 0 < w by linarith); linarith
  rw [div_le_div_iff₀ hqp hlw]
  nlinarith

private lemma s146_exp_le_one_add {t c : ℝ} (ht : 0 ≤ t) (htc : t ≤ c) : exp t ≤ 1 + exp c * t := by
  have h1 := add_one_le_exp (-t)
  have h2 : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
  have h3 : exp t ≤ exp c := exp_le_exp.mpr htc
  have h4 : 0 < exp t := exp_pos t
  nlinarith

private theorem s3_mertens_block_subset :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset ℕ) (w w' : ℝ), 2 ≤ w → w < w' →
      (∀ p ∈ S, p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w') →
      ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ log w' / log w * (1 + K / log w) := by
  have hL2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨exp (7 / log 2) * 7, by positivity, fun S w w' hw hww' hS => ?_⟩
  have hw0 : 0 < w := by linarith
  have hlw : 0 < log w := log_pos (by linarith)
  have hlw' : 0 < log w' := log_pos (by linarith)
  set T := (Ioc ⌊w⌋₊ ⌊w'⌋₊).filter Nat.Prime with hT
  set q : ℕ := ⌈w⌉₊ with hq
  have hwq : w ≤ (q : ℝ) := Nat.le_ceil w
  have hq2 : (2 : ℝ) ≤ q := le_trans hw hwq
  have hsub : S ⊆ insert q T := by
    intro p hp
    obtain ⟨hpp, hwp, hpw'⟩ := hS p hp
    rcases eq_or_ne p q with h | h
    · rw [h]; exact mem_insert_self _ _
    · apply mem_insert_of_mem
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hpp⟩
      · have hqp : q ≤ p := Nat.ceil_le.mpr hwp
        have hqp' : q < p := lt_of_le_of_ne hqp (Ne.symm h)
        have : ⌊w⌋₊ ≤ q := Nat.floor_le_ceil w
        omega
      · exact Nat.le_floor hpw'.le
  have hge : ∀ p ∈ insert q T, 1 ≤ (1 - 1 / (p : ℝ))⁻¹ := by
    intro p hp
    rcases mem_insert.mp hp with h | h
    · rw [h]; exact s146_fac_ge_one hq2
    · exact s146_fac_ge_one (by exact_mod_cast (mem_filter.mp h).2.two_le)
  have h1 : ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ ∏ p ∈ insert q T, (1 - 1 / (p : ℝ))⁻¹ :=
    prod_le_prod_of_subset_of_one_le₀ hsub
      (fun p hp => le_trans zero_le_one (hge p (hsub hp))) (fun p hp _ => hge p hp)
  have hTnn : 0 ≤ ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ :=
    prod_nonneg fun p hp => le_trans zero_le_one (hge p (mem_insert_of_mem hp))
  have h2 : ∏ p ∈ insert q T, (1 - 1 / (p : ℝ))⁻¹ ≤
      (1 - 1 / (q : ℝ))⁻¹ * ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ := by
    by_cases hqT : q ∈ T
    · rw [insert_eq_of_mem hqT]
      exact le_mul_of_one_le_left hTnn (s146_fac_ge_one hq2)
    · rw [prod_insert hqT]
  have hM := LeanLab.AlmostPrimes.Decomp1528b.mertens3_block hw hww'.le
  set A := ∏ p ∈ T, (1 - (1 : ℝ) / p) with hA
  have hApos : 0 < A := prod_pos fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
    linarith
  have hfl : (w / 2) ≤ (⌊w⌋₊ : ℝ) := by
    have h := Nat.lt_floor_add_one w
    have : (1 : ℝ) ≤ ⌊w⌋₊ := by exact_mod_cast Nat.le_floor (by norm_num; linarith)
    linarith
  have hE : 4 / log w + 1 / (2 * (⌊w⌋₊ : ℝ)) ≤ 5 / log w := by
    have hlw2 : log w ≤ w - 1 := by
      have := log_le_sub_one_of_pos hw0; linarith
    have : 1 / (2 * (⌊w⌋₊ : ℝ)) ≤ 1 / log w := by
      apply one_div_le_one_div_of_le hlw; linarith
    have e : 5 / log w = 4 / log w + 1 / log w := by ring
    linarith
  have hlogA : -(log (log w') - log (log w)) - 5 / log w ≤ log A := by
    have := (abs_le.mp hM).1; linarith
  have hTinv : ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ = A⁻¹ := by
    rw [hA, prod_inv_distrib]
  have h3 : A⁻¹ ≤ log w' / log w * exp (5 / log w) := by
    rw [← exp_log hApos, ← exp_neg]
    calc exp (-log A) ≤ exp (log (log w') - log (log w) + 5 / log w) := exp_le_exp.mpr (by linarith)
      _ = log w' / log w * exp (5 / log w) := by
        rw [exp_add, exp_sub, exp_log hlw', exp_log hlw]
  have hq3 := s146_fac_le_exp hw hwq
  have ht0 : 0 ≤ 7 / log w := by positivity
  have htc : 7 / log w ≤ 7 / log 2 := by
    gcongr
  have h4 := s146_exp_le_one_add ht0 htc
  have hratio : 0 ≤ log w' / log w := by positivity
  calc ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ (1 - 1 / (q : ℝ))⁻¹ * ∏ p ∈ T, (1 - 1 / (p : ℝ))⁻¹ :=
        h1.trans h2
    _ ≤ exp (2 / log w) * (log w' / log w * exp (5 / log w)) := by
        rw [hTinv]
        exact mul_le_mul hq3 h3 (inv_nonneg.mpr hApos.le) (exp_pos _).le
    _ = log w' / log w * exp (7 / log w) := by
        rw [mul_left_comm, ← exp_add]; congr 2; ring
    _ ≤ log w' / log w * (1 + exp (7 / log 2) * 7 / log w) := by
        apply mul_le_mul_of_nonneg_left _ hratio
        calc exp (7 / log w) ≤ 1 + exp (7 / log 2) * (7 / log w) := h4
          _ = 1 + exp (7 / log 2) * 7 / log w := by ring

private theorem s3_extra_factor_tail :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset ℕ) (w : ℝ), 2 ≤ w →
      (∀ p ∈ S, p.Prime ∧ 2 < p ∧ w ≤ (p : ℝ)) →
      ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 1 + K / log w := by
  refine ⟨6, by norm_num, fun S w hw hS => ?_⟩
  set a : ℕ := max 3 ⌈w⌉₊ with ha
  have ha3 : 3 ≤ a := le_max_left _ _
  have hwa : w ≤ (a : ℝ) := le_trans (Nat.le_ceil w) (by exact_mod_cast le_max_right _ _)
  set b : ℕ := S.sup id + 1 with hb
  have hsub : S ⊆ Finset.image (fun i => a + i) (range b) := by
    intro p hp
    obtain ⟨hpp, h2p, hwp⟩ := hS p hp
    have hap : a ≤ p := by
      apply max_le (by omega)
      exact Nat.ceil_le.mpr hwp
    have hpb : p ≤ S.sup id := Finset.le_sup (f := id) hp
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨p - a, by omega, by omega⟩
  set g : ℕ → ℝ := fun n => 1 / ((n : ℝ) - 2) with hg
  have hterm : ∀ n : ℕ, 3 ≤ n → 1 / ((n : ℝ) * ((n : ℝ) - 2)) ≤ g n - g (n + 1) := by
    intro n hn
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [hg]; push_cast
    have h1 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have h2 : (0 : ℝ) < (n : ℝ) + 1 - 2 := by linarith
    rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hnn : ∀ p ∈ S, 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
    intro p hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2.1
    have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity
  set T := ∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 2)) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg hnn
  have hTle : T ≤ g a := by
    have e1 : T ≤ ∑ n ∈ Finset.image (fun i => a + i) (range b), 1 / ((n : ℝ) * ((n : ℝ) - 2)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n hn _
      simp only [Finset.mem_image, Finset.mem_range] at hn
      obtain ⟨i, _, rfl⟩ := hn
      have h3 : (3 : ℝ) ≤ ((a + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ a + i)
      have : (0 : ℝ) < ((a + i : ℕ) : ℝ) - 2 := by linarith
      positivity
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)] at e1
    have e2 : ∑ i ∈ range b, 1 / (((a + i : ℕ) : ℝ) * (((a + i : ℕ) : ℝ) - 2)) ≤
        ∑ i ∈ range b, (g (a + i) - g (a + (i + 1))) :=
      Finset.sum_le_sum fun i _ => by
        have := hterm (a + i) (by omega); simpa [add_assoc] using this
    rw [Finset.sum_range_sub' (fun i => g (a + i))] at e2
    have hgpos : 0 ≤ g (a + b) := by
      simp only [hg]
      have : (3 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ a + b)
      apply div_nonneg zero_le_one; linarith
    simp only [add_zero] at e2
    linarith
  have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha3
  have hga1 : g a ≤ 1 := by
    simp only [hg]; rw [div_le_one (by linarith)]; linarith
  have hga3 : g a ≤ 3 / w := by
    simp only [hg]
    have hw0 : 0 < w := by linarith
    rw [div_le_div_iff₀ (by linarith) hw0]; nlinarith
  have hlog : 0 < log w := log_pos (by linarith)
  have hlogw : log w ≤ w := le_trans (log_le_sub_one_of_pos (by linarith)) (by linarith)
  have h3w : 3 / w ≤ 3 / log w := div_le_div_of_nonneg_left (by norm_num) hlog hlogw
  have hprod : ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ exp T := by
    rw [hT, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun p hp => by linarith [hnn p hp])
      (fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _)
  have hexp : exp T ≤ 1 + 2 * T := by
    have h := Real.abs_exp_sub_one_le (x := T) (by rw [abs_of_nonneg hT0]; linarith)
    rw [abs_of_nonneg hT0] at h
    linarith [le_abs_self (exp T - 1)]
  have : 2 * T ≤ 6 / log w := by
    have : T ≤ 3 / log w := by linarith
    calc 2 * T ≤ 2 * (3 / log w) := by linarith
      _ = 6 / log w := by ring
  linarith

private theorem s3_local_factor_split {p : ℝ} (hp : 3 ≤ p) :
    (1 - 1 / (p - 1))⁻¹ = (1 - 1 / p)⁻¹ * (1 + 1 / (p * (p - 2))) := by
  have h1 : p - 1 ≠ 0 := by intro h; linarith
  have h2 : p - 2 ≠ 0 := by intro h; linarith
  have h0 : p ≠ 0 := by intro h; linarith
  have h3 : 1 - 1 / (p - 1) = (p - 2) / (p - 1) := by field_simp; ring
  have h4 : 1 - 1 / p = (p - 1) / p := by field_simp
  rw [h3, h4, inv_div, inv_div]
  field_simp
  ring

private theorem s3_two_lt_of_mem_primeFactors {N P p : ℕ}
    (hP : P = ∏ q ∈ (range N).filter (fun q : ℕ => q.Prime ∧ 2 < q ∧
      (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ q ∣ N), q)
    (hp : p ∈ P.primeFactors) : 2 < p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  rw [hP] at hd
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hd
  obtain ⟨-, hq1, hq2, -⟩ := mem_filter.mp hq
  rw [(Nat.prime_dvd_prime_iff_eq hpp hq1).mp hpq]
  exact hq2

private theorem s3_linearDensity :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N P : ℕ),
      P = ∏ q ∈ (range N).filter (fun q : ℕ => q.Prime ∧ 2 < q ∧
        (q : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ q ∣ N), q →
      ∀ (w w' : ℝ), 2 ≤ w → w < w' →
      ∏ p ∈ P.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'),
        (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤ log w' / log w * (1 + K / log w) := by
  obtain ⟨K1, hK1, hM⟩ := s3_mertens_block_subset
  obtain ⟨K2, hK2, hE⟩ := s3_extra_factor_tail
  refine ⟨K1 + K2 + K1 * K2 / log 2, by positivity, fun N P hP w w' hw hww' => ?_⟩
  set S := P.primeFactors.filter
    (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w')
  have hmem : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < w' := by
    intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hp1, s3_two_lt_of_mem_primeFactors hP hp1, hp2, hp3⟩
  have hsplit : ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ =
      (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have h3 : (3 : ℝ) ≤ p := by
      have := (hmem p hp).2.1; exact_mod_cast this
    exact s3_local_factor_split h3
  have hA := hM S w w' hw hww' (fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.2⟩)
  have hB := hE S w hw (fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.1, (hmem p hp).2.2.1⟩)
  have hBnn : 0 ≤ ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    refine prod_nonneg fun p hp => ?_
    have h3 : (3 : ℝ) ≤ p := by
      have := (hmem p hp).2.1; exact_mod_cast this
    have : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
      apply div_nonneg zero_le_one; nlinarith
    linarith
  have hL2 : 0 < log 2 := log_pos (by norm_num)
  have hLw : log 2 ≤ log w := log_le_log (by norm_num) hw
  have hL : 0 < log w := lt_of_lt_of_le hL2 hLw
  have hL' : 0 < log w' := log_pos (by linarith)
  have hR1 : 0 ≤ log w' / log w * (1 + K1 / log w) := by positivity
  rw [hsplit]
  calc (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))
      ≤ (log w' / log w * (1 + K1 / log w)) * (1 + K2 / log w) :=
        mul_le_mul hA hB hBnn hR1
    _ ≤ log w' / log w * (1 + (K1 + K2 + K1 * K2 / log 2) / log w) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hq : K1 * K2 / log w / log w ≤ K1 * K2 / log 2 / log w := by
          apply div_le_div_of_nonneg_right _ hL.le
          exact div_le_div_of_nonneg_left (by positivity) hL2 hLw
        have : (1 + K1 / log w) * (1 + K2 / log w) =
            1 + (K1 + K2) / log w + K1 * K2 / log w / log w := by
          field_simp; ring
        rw [this]
        have : 1 + (K1 + K2 + K1 * K2 / log 2) / log w =
            1 + (K1 + K2) / log w + K1 * K2 / log 2 / log w := by
          field_simp; ring
        rw [this]; linarith

private theorem sw_primeFactors (N : ℕ) (P : ℕ) (hP : P = switchedPrimorial208 N) :
    P.primeFactors = (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N) := by
  subst hP
  unfold switchedPrimorial208
  exact Nat.primeFactors_prod (fun p hp => (mem_filter.mp hp).2.1)

private theorem sw_coprime_iff_sifted (N : ℕ) (hN : Even N) (hN1 : 1 ≤ N) (P : ℕ)
    (hP : P = switchedPrimorial208 N) (b : ℕ) :
    Nat.Coprime P b ↔ SiftedBy N ((N : ℝ) ^ ((1 : ℝ) / 3)) b := by
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hyN : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ N := by
    calc (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le hN1r (by norm_num)
      _ = N := rpow_one _
  constructor
  · rintro h3 r hr hry hrN hrb
    have hrT : r ∈ (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
        (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N) := by
      refine mem_filter.mpr ⟨mem_range.mpr ?_, hr, ?_, hry, hrN⟩
      · have : (r : ℝ) < N := lt_of_lt_of_le hry hyN
        exact_mod_cast this
      · rcases Nat.lt_or_ge 2 r with h | h
        · exact h
        · have hr2 : r = 2 := Nat.le_antisymm h hr.two_le
          subst hr2
          exact absurd (even_iff_two_dvd.mp hN) hrN
    rw [hP] at h3
    unfold switchedPrimorial208 at h3
    have h4 := Nat.coprime_prod_left_iff.mp h3 r hrT
    exact (Nat.Prime.coprime_iff_not_dvd hr).mp h4 hrb
  · intro h3
    rw [hP]
    unfold switchedPrimorial208
    apply Nat.coprime_prod_left_iff.mpr
    intro r hr
    obtain ⟨-, hr1, -, hr3, hr4⟩ := mem_filter.mp hr
    exact (Nat.Prime.coprime_iff_not_dvd hr1).mpr (h3 r hr1 hr3 hr4)

private theorem sw_instance (N : ℕ) (hN : Even N) (hN1 : 1 ≤ N) (P : ℕ)
    (hP : P = switchedPrimorial208 N) :
    ∃ s : BoundingSieve, s.prodPrimes = P ∧
      s.totalMass = (#(TSet208 N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) ∧
      (∀ p ∈ s.prodPrimes.primeFactors, s.nu p = 1 / ((p : ℝ) - 1)) ∧
      s.siftedSum = (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ∧
      ∀ d ∈ s.prodPrimes.divisors, s.rem d =
        (#((BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter (d ∣ ·)) : ℝ)
          - (#(TSet208 N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) / (d.totient : ℝ) := by
  classical
  have hpf := sw_primeFactors N P hP
  have hsq : Squarefree P := by
    rw [hP]
    unfold switchedPrimorial208
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q' hq' hpq
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hq').2.1).mpr hpq)
    · intro p hp; exact (mem_filter.mp hp).2.1.squarefree
  let nu : ArithmeticFunction ℝ := ⟨fun d => 1 / (d.totient : ℝ), by simp⟩
  have hnu : ∀ d, nu d = 1 / (d.totient : ℝ) := fun d => rfl
  have hnu_mult : nu.IsMultiplicative := by
    refine ⟨by rw [hnu]; simp, fun {m n} hmn => ?_⟩
    rw [hnu, hnu, hnu, Nat.totient_mul hmn]; push_cast; rw [one_div_mul_one_div]
  have hmemP : ∀ p, p.Prime → p ∣ P → 2 < p := by
    intro p hp hd
    have hmem : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hsq.ne_zero⟩
    rw [hpf] at hmem
    exact (mem_filter.mp hmem).2.2.1
  refine ⟨BoundingSieve.mk (BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) P hsq
      (fun _ => 1) (fun _ => zero_le_one)
      (#(TSet208 N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ)
      nu hnu_mult ?_ ?_, rfl, rfl, ?_, ?_, ?_⟩
  · intro p hp _
    rw [hnu]; have := Nat.totient_pos.mpr hp.pos; positivity
  · intro p hp hd
    have h2 := hmemP p hp hd
    rw [hnu, Nat.totient_prime hp]
    have h3 : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ p - 1)
    rw [div_lt_one (by linarith)]; linarith
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    show nu p = _
    rw [hnu, Nat.totient_prime hp', Nat.cast_sub hp'.one_le, Nat.cast_one]
  · show (∑ d ∈ BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)),
        if Nat.Coprime P d then (1 : ℝ) else 0) = _
    rw [sum_boole]
    have hS : (BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter
          (fun d => Nat.Coprime P d) =
        (BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))).filter
          (SiftedBy N ((N : ℝ) ^ ((1 : ℝ) / 3))) := by
      apply filter_congr
      intro b _
      exact sw_coprime_iff_sifted N hN hN1 P hP b
    rw [hS]
    unfold SB
    rfl
  · intro d _
    show (∑ n ∈ BSet N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)),
        if d ∣ n then (1 : ℝ) else 0) - nu d *
        (#(TSet208 N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) = _
    rw [sum_boole, hnu]; ring

private lemma sw_error_factor {a b : ℝ} (hb : 0 < b) (ha : b / 3 ≤ a) :
    a ^ (-(1 / 3 : ℝ)) ≤ 3 * b ^ (-(1 / 3 : ℝ)) := by
  have hc : (-(1 / 3 : ℝ)) ≤ 0 := by norm_num
  have ha0 : 0 < a := by linarith
  have h1 : a ^ (-(1 / 3 : ℝ)) ≤ (b / 3) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) ha hc
  have hbc : 0 < b ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hb _
  have h2 : (b / 3) ^ (-(1 / 3 : ℝ)) = b ^ (-(1 / 3 : ℝ)) / (3 : ℝ) ^ (-(1 / 3 : ℝ)) :=
    Real.div_rpow hb.le (by norm_num) (-(1 / 3 : ℝ))
  have h4 : 0 < (3 : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have h3 : (1 : ℝ) ≤ 3 * (3 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ (3 : ℝ))
      (by norm_num : (-(1 : ℝ)) ≤ -(1 / 3 : ℝ))
    rw [Real.rpow_neg_one] at h
    nlinarith [h]
  calc a ^ (-(1 / 3 : ℝ)) ≤ (b / 3) ^ (-(1 / 3 : ℝ)) := h1
    _ = b ^ (-(1 / 3 : ℝ)) / (3 : ℝ) ^ (-(1 / 3 : ℝ)) := h2
    _ ≤ 3 * b ^ (-(1 / 3 : ℝ)) := by
        rw [div_le_iff₀ h4]
        have h5 : b ^ (-(1 / 3 : ℝ)) * 1 ≤
            b ^ (-(1 / 3 : ℝ)) * (3 * (3 : ℝ) ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left h3 hbc.le
        linarith [h5]

/-- Upper linear sieve applied to the switched set `B` at `y = N^{1/3}`, level `sieveLevel208 N B`,
mass `#T`, density `g(d) = 1/φ(d)`, with relative error `O((log N)^{-1/3})`. BJS p. 59 eq. 191. -/
theorem leaf_switched_linear_sieve_upper_208 (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)
        ≤ (#(TSet208 N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) *
            sieveProduct208 N (1 / 3) *
            Fsieve (log (sieveLevel208 N B) / log ((N : ℝ) ^ ((1 : ℝ) / 3)))
          + C * ((#(TSet208 N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) *
              sieveProduct208 N (1 / 3)) / log N ^ ((1 : ℝ) / 3)
          + switchedRemainder208 N B := by
  obtain ⟨K, hK, hden⟩ := s3_linearDensity
  obtain ⟨C, hC, hjr⟩ := Decomp1527b.jr_upper K hK
  obtain ⟨Nlog, hlog⟩ := eventually_atTop.mp (sw_loglog_le B hB)
  refine ⟨3 * C, by positivity, max (max Nlog 4096) 3, fun N hEven hN => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNlog, hN4096⟩, hN3⟩ := hN
  have hNr : (4096 : ℝ) ≤ N := by exact_mod_cast hN4096
  have hN0 : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ log (N : ℝ) := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (by have := exp_one_lt_d9; linarith)
  have hLpos : 0 < log (N : ℝ) := by linarith
  set L := log (N : ℝ) with hLdef
  set z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3) with hz
  set D : ℝ := sieveLevel208 N B with hDdef
  set P : ℕ := switchedPrimorial208 N with hPdef
  set X : ℝ := (#(TSet208 N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3))) : ℝ) with hXdef
  set V : ℝ := sieveProduct208 N ((1 : ℝ) / 3) with hVdef
  have hz2 : 2 ≤ z := by
    rw [hz, show (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num]
    exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hzpos : 0 < z := Real.rpow_pos_of_pos hN0 _
  have hLBpos : 0 < log (N : ℝ) ^ B := Real.rpow_pos_of_pos hLpos B
  have hLB1 : 1 ≤ log (N : ℝ) ^ B := Real.one_le_rpow hL1 hB.le
  have hlogB : log (N : ℝ) ^ B ≤ (N : ℝ) ^ ((1 : ℝ) / 24) := by
    have h1 : log (N : ℝ) ^ B = exp (B * log (log (N : ℝ))) := by
      rw [Real.rpow_def_of_pos hLpos]
      congr 1
      ring
    have h3 : (N : ℝ) ^ ((1 : ℝ) / 24) = exp (log (N : ℝ) / 24) := by
      rw [Real.rpow_def_of_pos hN0]
      congr 1
      ring
    rw [h1, h3]
    exact exp_le_exp.mpr (hlog N hNlog)
  have hDpos : 0 < D := by
    rw [hDdef]
    unfold sieveLevel208
    exact div_pos (Real.sqrt_pos.mpr hN0) hLBpos
  have hzD : z ≤ D := by
    rw [hz, hDdef]
    unfold sieveLevel208
    rw [le_div_iff₀ hLBpos]
    calc (N : ℝ) ^ ((1 : ℝ) / 3) * log (N : ℝ) ^ B
        ≤ (N : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 24) :=
          mul_le_mul_of_nonneg_left hlogB (by positivity)
      _ = (N : ℝ) ^ ((3 : ℝ) / 8) := by
          rw [← Real.rpow_add hN0]; norm_num
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = √(N : ℝ) := (Real.sqrt_eq_rpow N).symm
  have hDz : D ≤ z ^ 5 := by
    have h1 : D ≤ √(N : ℝ) := by
      rw [hDdef]
      unfold sieveLevel208
      rw [div_le_iff₀ hLBpos]
      calc √(N : ℝ) = √(N : ℝ) * 1 := by ring
        _ ≤ √(N : ℝ) * log (N : ℝ) ^ B :=
            mul_le_mul_of_nonneg_left hLB1 (Real.sqrt_nonneg N)
    have h2 : √(N : ℝ) ≤ z ^ 5 := by
      have h5 : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ (5 : ℕ) = (N : ℝ) ^ ((5 : ℝ) / 3) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 3)) 5, ← Real.rpow_mul hN0.le]
        norm_num
      rw [hz, h5, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact h1.trans h2
  obtain ⟨s, hsP, hsX, hsnu, hsS, hsrem⟩ := sw_instance N hEven (by omega : 1 ≤ N) P hPdef
  have hsp : s.prodPrimes.primeFactors = (range N).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      (p : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) ∧ ¬ p ∣ N) := by
    rw [hsP]
    exact sw_primeFactors N P hPdef
  have hPsmall : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z := by
    intro p hp
    rw [hsp, ← hz] at hp
    exact (mem_filter.mp hp).2.2.2.1
  have hLD : Decomp1527b.LinearDensity s K := by
    intro w w' hw hww'
    have h := hden N P hPdef w w' hw hww'
    have hprod : ∏ p ∈ s.prodPrimes.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'), (1 - s.nu p)⁻¹ =
        ∏ p ∈ P.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w'), (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
      rw [hsP]
      apply Finset.prod_congr rfl
      intro p hp
      have hp' : p ∈ s.prodPrimes.primeFactors := by rw [hsP]; exact (mem_filter.mp hp).1
      rw [hsnu p hp']
    rw [hprod]
    exact h
  have hXt : 0 ≤ s.totalMass := by rw [hsX]; positivity
  have hmain := hjr s z D hz2 hzD hDz hPsmall hLD hXt
  have hVs : (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) = V := by
    rw [hsp, hVdef]
    unfold sieveProduct208
    apply Finset.prod_congr rfl
    intro p hp
    have hp' : p ∈ s.prodPrimes.primeFactors := by rw [hsp]; exact hp
    rw [hsnu p hp']
  have hremc : (∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < D), |s.rem d|)
      = switchedRemainder208 N B := by
    unfold switchedRemainder208
    rw [← hDdef, hsP, hPdef]
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
    rw [hsrem d (by rw [hsP, hPdef]; exact hd1)]
  have hLd : log (N : ℝ) / 3 ≤ log D := by
    rw [hDdef]
    unfold sieveLevel208
    rw [log_div (Real.sqrt_pos.mpr hN0).ne' hLBpos.ne', Real.log_sqrt hN0.le, log_rpow hLpos]
    linarith [hlog N hNlog]
  have herrL : log D ^ (-(1 / 3 : ℝ)) ≤ 3 * log (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
    sw_error_factor hLpos hLd
  have hX0 : 0 ≤ X := by rw [hXdef]; positivity
  have hV0 : 0 ≤ V := by rw [hVdef]; exact (sieveProduct208_pos _ _).le
  rw [hsS, hsX, hVs, hremc] at hmain
  have hF : Fsieve (log D / log z) = Fsieve (log (sieveLevel208 N B) / log ((N : ℝ) ^ ((1 : ℝ) / 3))) := by
    rw [hDdef, hz]
  have hErr : X * V * (C * log D ^ (-(1 / 3 : ℝ))) ≤
      3 * C * (X * V) / log (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : C * log D ^ (-(1 / 3 : ℝ)) ≤ 3 * C * log (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
      calc C * log D ^ (-(1 / 3 : ℝ)) ≤ C * (3 * log (N : ℝ) ^ (-(1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left herrL hC.le
        _ = 3 * C * log (N : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
    have h2 : X * V * (C * log D ^ (-(1 / 3 : ℝ))) ≤
        X * V * (3 * C * log (N : ℝ) ^ (-(1 / 3 : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : X * V * (3 * C * log (N : ℝ) ^ (-(1 / 3 : ℝ))) =
        3 * C * (X * V) / log (N : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [Real.rpow_neg hLpos.le (1 / 3)]
      ring
    rw [← h3]
    exact h2
  calc (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)
      ≤ X * (V * (Fsieve (log D / log z) + C * log D ^ (-(1 / 3 : ℝ)))) + switchedRemainder208 N B :=
        hmain
    _ = X * V * Fsieve (log D / log z) + X * V * (C * log D ^ (-(1 / 3 : ℝ)))
          + switchedRemainder208 N B := by ring
    _ ≤ X * V * Fsieve (log (sieveLevel208 N B) / log ((N : ℝ) ^ ((1 : ℝ) / 3)))
          + 3 * C * (X * V) / log (N : ℝ) ^ ((1 : ℝ) / 3) + switchedRemainder208 N B := by
        rw [hF]
        linarith [hErr]
    _ = (X * V) * Fsieve (log (sieveLevel208 N B) / log ((N : ℝ) ^ ((1 : ℝ) / 3)))
          + 3 * C * (X * V) / log (N : ℝ) ^ ((1 : ℝ) / 3) + switchedRemainder208 N B := by ring
    _ = _ := by rw [hVdef, hXdef]

end
end LeanLab.AlmostPrimeSums.SBUpper208
