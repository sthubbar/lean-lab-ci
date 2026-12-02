/-
AI wrote this Lean code for CODEX task759. Goldbach is open.
Estimates for the actual prime prefix recursion.
-/
import LeanLab.AlmostPrimeSums.RosserPartial759
import LeanLab.AlmostPrimeSums.RosserRecursion759
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace LeanLab.AlmostPrimeSums.Decomp1527b
open LeanLab.AlmostPrimeSums.RosserRecursion759
open Finset Real BoundingSieve Filter
open scoped Topology

/-- The generating volume expands over the largest prime selected.
This is the counting product in Iwaniec p. 198 equation 8.4. -/
theorem stoppingGenerating759_expand (s : BoundingSieve) (T z : ℝ) :
    (∏ p ∈ s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z), (1 + T * s.nu p)) - 1 =
      ∑ p ∈ s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z), (T * s.nu p) *
        ∏ q ∈ s.prodPrimes.primeFactors.filter (fun q : ℕ => q < p), (1 + T * s.nu q) := by
  have h := Finset.prod_one_sub_ordered
    (s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z)) (fun p => -(T * s.nu p))
  simp only [sub_neg_eq_add, neg_mul, sum_neg_distrib, sub_neg_eq_add] at h
  rw [h, add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  congr 1
  ext q
  simp only [Finset.mem_filter]
  have hpz := (Finset.mem_filter.mp hp).2
  constructor
  · exact fun hq => ⟨hq.1.1, hq.2⟩
  · exact fun hq => ⟨⟨hq.1, (Nat.cast_lt.mpr hq.2).trans hpz⟩, hq.2⟩

/-- A nonnegative generating weight bounds the sum over stopping
lengths by the complete prime product. The proof discards each cube
gate only after choosing the largest prime. Derived from Nathanson
pp. 242 to 244 and Iwaniec p. 198 equation 8.4. -/
theorem stoppingGenerating759_le (s : BoundingSieve) (T : ℝ) (hT : 0 ≤ T) (n : ℕ)
    (D z : ℝ) :
    (∑ k ∈ range n, T ^ (k + 1) * stopping535 s k D z) ≤
      (∏ p ∈ s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z), (1 + T * s.nu p)) - 1 := by
  induction n generalizing D z with
  | zero =>
    rw [range_zero, sum_empty]
    apply sub_nonneg.mpr
    apply Finset.one_le_prod₀
    intro p hp
    have h := mul_nonneg hT (s.nu_pos_of_dvd_prodPrimes
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)).le
    linarith
  | succ n ih =>
    let Q := s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z)
    have hTν (p : ℕ) (hp : p ∈ Q) : 0 ≤ T * s.nu p :=
      mul_nonneg hT (s.nu_pos_of_dvd_prodPrimes
        (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)).le
    have hbase : T * stopping535 s 0 D z ≤ ∑ p ∈ Q, T * s.nu p := by
      rw [stopping535, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      split_ifs with hc
      · rw [← mul_assoc]
        apply mul_le_of_le_one_right (hTν p hp)
        apply Finset.prod_le_one₀ (fun q hq => ?_) (fun q hq => ?_)
        · exact (sub_pos.mpr (s.nu_lt_one_of_prime q
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)
            (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1))).le
        · exact sub_le_self _ (s.nu_pos_of_dvd_prodPrimes
            (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).le
      · simpa only [mul_zero] using hTν p hp
    have hsucc (k : ℕ) :
        T ^ (k + 1 + 1) * stopping535 s (k + 1) D z ≤
          ∑ p ∈ Q, (T * s.nu p) * (T ^ (k + 1) * stopping535 s k (D / p) p) := by
      rw [stopping535, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      split_ifs with hc
      · rw [mul_zero]
        exact mul_nonneg (hTν p hp) (mul_nonneg (pow_nonneg hT _) (stopping535_nonneg ..))
      · rw [pow_succ]
        ring_nf
        exact le_rfl
    have hsum := Finset.sum_le_sum (fun k (_ : k ∈ range n) => hsucc k)
    rw [Finset.sum_comm] at hsum
    simp_rw [← Finset.mul_sum] at hsum
    have hpartial :
        (∑ p ∈ Q, (T * s.nu p) *
          ∑ k ∈ range n, T ^ (k + 1) * stopping535 s k (D / p) p) ≤
        (∑ p ∈ Q, (T * s.nu p) *
          ((∏ q ∈ s.prodPrimes.primeFactors.filter (fun q : ℕ => q < p), (1 + T * s.nu q)) - 1)) := by
      apply Finset.sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_lt] using ih (D / p) p) (hTν p hp)
    rw [Finset.sum_range_succ', pow_one, stoppingGenerating759_expand]
    calc
      _ ≤ (∑ p ∈ Q, (T * s.nu p) *
          ((∏ q ∈ s.prodPrimes.primeFactors.filter (fun q : ℕ => q < p), (1 + T * s.nu q)) - 1)) +
            ∑ p ∈ Q, T * s.nu p :=
        add_le_add (hsum.trans hpartial) hbase
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p hp
        ring

/-- The high ratio bound for the actual stopping recursion follows by
counting the length of a first failure. This is the growing prime
count in Iwaniec p. 198 equation 8.4. -/
theorem allStopping535_le_exp_of_level759 (s : BoundingSieve)
    (K z D E T : ℝ) (m : ℕ) (b : Bool) (hK : 0 ≤ K) (hT : 1 ≤ T)
    (hz : 2 < z) (hD : 0 < D) (hden : LinearDensity s K)
    (hm : (1 + T) * (log (log z / log 2) + K / log 2) + E ≤ m * log T)
    (hlevel : m = 0 ∨ ((m : ℝ) + 1) * log z < log D) :
    allStopping535 s b D z ≤ prefixVolume535 s z * exp (-E) := by
  classical
  let P := s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z)
  let V := prefixVolume535 s z
  let B := log (log z / log 2) + K / log 2
  let n := s.prodPrimes.primeFactors.card
  have hp (p : ℕ) (hp : p ∈ P) : p ∈ s.prodPrimes.primeFactors :=
    (Finset.mem_filter.mp hp).1
  have hV : 0 < V := Finset.prod_pos fun p h => sub_pos.mpr
    (s.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors (hp p h))
      (Nat.dvd_of_mem_primeFactors (hp p h)))
  have hlratio : 0 < log z / log 2 :=
    div_pos (log_pos (by linarith)) (log_pos (by norm_num))
  have hfilter : s.prodPrimes.primeFactors.filter
      (fun p : ℕ => (2 : ℝ) ≤ p ∧ (p : ℝ) < z) = P := by
    ext p
    simp only [P, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · rintro ⟨h, hpz⟩
      exact ⟨h, by exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le, hpz⟩
  have hmass := linearDensity_interval_sum s K hK hden 2 z le_rfl hz
  rw [hfilter] at hmass
  have hVinv : V⁻¹ ≤ exp B := by
    have h := hden 2 z le_rfl hz
    rw [hfilter, Finset.prod_inv_distrib] at h
    calc
      V⁻¹ ≤ log z / log 2 * (1 + K / log 2) := h
      _ ≤ log z / log 2 * exp (K / log 2) :=
        mul_le_mul_of_nonneg_left (by simpa only [add_comm] using add_one_le_exp (K / log 2))
          hlratio.le
      _ = exp B := by dsimp only [B]; rw [exp_add, exp_log hlratio]
  have hVlow : exp (-B) ≤ V := by
    rw [exp_neg]
    exact (inv_anti₀ (inv_pos.mpr hV) hVinv).trans_eq (inv_inv _)
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hgen : (∏ p ∈ P, (1 + T * s.nu p)) ≤ exp (T * B) := by
    calc
      _ ≤ ∏ p ∈ P, exp (T * s.nu p) := by
        apply Finset.prod_le_prod₀
        · intro p h
          exact add_nonneg zero_le_one (mul_nonneg hT0.le
            (s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_primeFactors (hp p h))).le)
        · intro p _
          simpa only [add_comm] using add_one_le_exp (T * s.nu p)
      _ = exp (T * ∑ p ∈ P, s.nu p) := by rw [← exp_sum, Finset.mul_sum]
      _ ≤ exp (T * B) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmass hT0.le)
  have hTm : 0 < T ^ m := pow_pos hT0 _
  have hcount (k : ℕ) : stopping535 s k D z ≤
      (T ^ (k + 1) * stopping535 s k D z) / T ^ m := by
    by_cases hk : m ≤ k + 1
    · apply (le_div_iff₀ hTm).mpr
      rw [mul_comm (stopping535 s k D z)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT hk) (stopping535_nonneg ..)
    have hmlog : ((m : ℝ) + 1) * log z < log D := by
      rcases hlevel with he | he
      · omega
      · exact he
    have hkl : ((k + 3 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
      have h : k + 3 ≤ m + 1 := by omega
      exact_mod_cast h
    have hz0 : 0 < z := by linarith
    have hpow : z ^ (k + 3) ≤ D := by
      apply (log_le_log_iff (pow_pos hz0 _) hD).mp
      rw [log_pow]
      exact (mul_le_mul_of_nonneg_right hkl (log_nonneg (by linarith))).trans hmlog.le
    rw [stopping535_eq_zero_of_level s k D z hz.le hpow, mul_zero, zero_div]
  have hsum : allStopping535 s b D z ≤
      (∑ k ∈ range n, T ^ (k + 1) * stopping535 s k D z) / T ^ m := by
    rw [Finset.sum_div]
    unfold allStopping535
    apply Finset.sum_le_sum
    intro k hk
    split_ifs
    · exact hcount k
    · exact div_nonneg (mul_nonneg (pow_nonneg hT0.le _) (stopping535_nonneg ..)) hTm.le
  calc
    _ ≤ (∏ p ∈ P, (1 + T * s.nu p)) / T ^ m := by
      apply hsum.trans
      refine div_le_div_of_nonneg_right ?_ hTm.le
      exact (stoppingGenerating759_le s T hT0.le n D z).trans (sub_le_self _ zero_le_one)
    _ ≤ exp (T * B) / T ^ m := div_le_div_of_nonneg_right hgen hTm.le
    _ = exp (T * B - (m : ℝ) * log T) := by rw [exp_sub, exp_nat_mul, exp_log hT0]
    _ ≤ exp (-B - E) := exp_le_exp.mpr (by change (1 + T) * B + E ≤ m * log T at hm; linarith)
    _ = exp (-B) * exp (-E) := by rw [← exp_add, sub_eq_add_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_right hVlow (exp_nonneg _)

/-- One step of the actual stopping recursion above a moving prime
cutoff. The small prime contribution stays in the formula. The sum
above the cutoff is bounded by the child profile integral and its
density loss. Derived from BJS p. 11 equation 34. -/
theorem allStopping535_step_le759 (s : BoundingSieve) (b : Bool)
    (K D a z : ℝ) (hK : 0 ≤ K) (hden : LinearDensity s K)
    (ha : 2 ≤ a) (haz : a ≤ z) (hD : 1 < D) (hgate : b = true → z ^ 3 ≤ D)
    (H : ℝ → ℝ) (hcont : ContinuousOn H (Set.Icc (log D / log z) (log D / log a)))
    (hpos : ∀ t ∈ Set.Icc (log D / log z) (log D / log a), 0 ≤ H t)
    (hmono : AntitoneOn H (Set.Icc (log D / log z) (log D / log a)))
    (hchild : ∀ p ∈ s.prodPrimes.primeFactors, a ≤ (p : ℝ) → (p : ℝ) < z →
      allStopping535 s (!b) (D / p) p ≤
        (∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < p), (1 - s.nu q)) *
          H (log D / log (p : ℝ))) :
    allStopping535 s b D z ≤
      (∑ p ∈ s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z ∧ (p : ℝ) < a),
        s.nu p * allStopping535 s (!b) (D / p) p) +
      rosserPrefixProduct326 s z *
        ((K / log a) * H (log D / log z) + ((1 + K / log a) * log z / log D) *
          ∫ t in (log D / log z)..(log D / log a), H t) := by
  classical
  let P := s.prodPrimes.primeFactors
  let f : ℕ → ℝ := fun p => s.nu p * allStopping535 s (!b) (D / p) p
  have hrec : allStopping535 s b D z =
      ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < z), f p := by
    rw [allStopping535_first_prime]
    have hb : (if b then stopping535 s 0 D z else 0) = 0 := by
      cases b
      · rfl
      · rw [ite_eq_left (show true = true from rfl)]
        exact stopping535_eq_zero_of_level s 0 D z (ha.trans haz) (by simpa using hgate rfl)
    rw [hb, zero_add]
    apply Finset.sum_congr rfl
    intro p hp
    have hpass : ¬ (b = true ∧ D ≤ (p : ℝ) ^ 3) := by
      rintro ⟨hpar, hfail⟩
      have hz := (Finset.mem_filter.mp hp).2
      have hlt := pow_lt_pow_left₀ hz (Nat.cast_nonneg p) (by norm_num : (3 : ℕ) ≠ 0)
      exact (not_lt_of_ge hfail) (hlt.trans_le (hgate hpar))
    rw [ite_eq_right hpass]
  have hpart := Finset.sum_filter_add_sum_filter_not
    (P.filter (fun p : ℕ => (p : ℝ) < z)) (fun p : ℕ => a ≤ (p : ℝ)) f
  simp only [Finset.filter_filter, not_le] at hpart
  rw [hrec, ← hpart, add_comm]
  apply add_le_add_right
  calc
    _ ≤ ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < z ∧ a ≤ p),
        (s.nu p * ∏ q ∈ P.filter (fun q => q < p), (1 - s.nu q)) *
          H (log D / log (p : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hp, hpa, hpz⟩ := Finset.mem_filter.mp hp
      have hh := mul_le_mul_of_nonneg_left (hchild p hp hpz hpa)
        (s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_primeFactors hp)).le
      simpa only [f, P, mul_assoc] using hh
    _ ≤ _ := by
      simpa only [P, and_comm] using rosser_weighted_stopping_log_le759 s K a z (log D) hK hden ha haz
        (log_pos hD) H hcont hpos hmono

/-- For sufficiently large log level, a ratio at least its sixth root
puts the full stopping sum in the exponentially small regime. This
bound works at every prime prefix and for both parities. Derived
large ratio estimate from Iwaniec p. 198 equation 8.4. -/
theorem allStopping535_high_ratio759 (K : ℝ) (hK : 0 ≤ K) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (s : BoundingSieve) (z D : ℝ) (b : Bool),
      2 < z → 0 < D → L₀ ≤ log D →
      (log D) ^ (1 / 6 : ℝ) ≤ log D / log z → LinearDensity s K →
      allStopping535 s b D z ≤ prefixVolume535 s z * exp (-2 * (log D / log z)) := by
  let C := K / log 2 - log (log 2)
  let T := exp 4
  have hT : 1 ≤ T := one_le_exp_iff.mpr (by norm_num)
  have hT0 : 0 < 1 + T := by linarith
  have hroot : Filter.Tendsto (fun L : ℝ => L ^ (1 / 6 : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).bound
    (inv_pos.mpr hT0)
  have hlarge := hroot.eventually_ge_atTop (max 4 ((1 + T) * C + 12))
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.mp (hlog.and hlarge)
  refine ⟨max L₁ 1, le_max_right _ _, ?_⟩
  intro s z D b hz hD hL hratio hden
  let L := log D
  let u := L / log z
  have hL1 : 1 ≤ L := (le_max_right L₁ 1).trans hL
  obtain ⟨hsmall, hlarge⟩ := hL₁ L ((le_max_left L₁ 1).trans hL)
  have hlogz : 0 < log z := log_pos (by linarith)
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hu4 : 4 ≤ u := (le_max_left _ _).trans (hlarge.trans hratio)
  have hu1 : 1 ≤ u := by linarith
  have hlz : log z ≤ L := by
    simpa [u] using (le_div_iff₀ hlogz).mp hu1
  have hB : log (log z / log 2) + K / log 2 ≤ log L + C := by
    rw [log_div hlogz.ne' hlog2.ne']
    dsimp [C]
    linarith [log_le_log hlogz hlz]
  have hmul : (1 + T) * log L ≤ L ^ (1 / 6 : ℝ) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hL1),
      abs_of_nonneg (rpow_nonneg (zero_le_one.trans hL1) _)] at hsmall
    have hh := mul_le_mul_of_nonneg_left hsmall hT0.le
    rw [← mul_assoc, mul_inv_cancel₀ hT0.ne', one_mul] at hh
    exact hh
  let m := ⌊u⌋₊ - 2
  have hfloor : 2 ≤ ⌊u⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hm : (m : ℝ) + 2 = (⌊u⌋₊ : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hfloor
  have hh1 : (m : ℝ) + 1 < u := by
    linarith [Nat.floor_le (show 0 ≤ u by linarith)]
  have hh2 : u - 3 ≤ (m : ℝ) := by
    linarith [Nat.lt_floor_add_one u]
  have hbudget : (1 + T) * (log (log z / log 2) + K / log 2) + 2 * u ≤ m * log T := by
    have hB' := mul_le_mul_of_nonneg_left hB hT0.le
    have hC := (le_max_right 4 ((1 + T) * C + 12)).trans (hlarge.trans hratio)
    have hR := hmul.trans hratio
    rw [show log T = 4 by simp [T]]
    linarith only [hB', hC, hR, hh2, mul_add (1 + T) (log L) C]
  simpa only [u, L, neg_mul] using
    allStopping535_le_exp_of_level759 s K z D (2 * u) T m b hK hT hz hD hden
      hbudget (Or.inr ((lt_div_iff₀ hlogz).mp hh1))

/-- A small prime next step forces a high child level ratio. The full
small prime part of the recursion is therefore exponentially small.
Derived separation estimate for Iwaniec p. 199 equation 8.8. -/
theorem allStopping535_small_prime_sum_le759 (K : ℝ) (hK : 0 ≤ K) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (s : BoundingSieve) (b : Bool) (D a z R : ℝ),
      0 < D → L₀ ≤ log D → 2 ≤ a → a ≤ z → 1 ≤ R →
      (log D) ^ (1 / 6 : ℝ) ≤ R → log a ≤ log D / (2 * R) → LinearDensity s K →
      (∑ p ∈ s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z ∧ (p : ℝ) < a),
        s.nu p * allStopping535 s b (D / p) p) ≤ exp (-2 * (2 * R - 1)) := by
  classical
  obtain ⟨L₁, hL₁, hhigh⟩ := allStopping535_high_ratio759 K hK
  refine ⟨2 * L₁, by linarith, ?_⟩
  intro s b D a z R hD hL _ha _haz hR hroot hcut hden
  let P := s.prodPrimes.primeFactors
  let Q := P.filter (fun p : ℕ => (p : ℝ) < z ∧ (p : ℝ) < a)
  let E := exp (-2 * (2 * R - 1))
  have hV0 (x : ℝ) : 0 ≤ prefixVolume535 s x := by
    apply Finset.prod_nonneg
    intro p hp
    have hpp := (Finset.mem_filter.mp hp).1
    exact (sub_pos.mpr (s.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hpp)
      (Nat.dvd_of_mem_primeFactors hpp))).le
  have hnu (p : ℕ) (hp : p ∈ P) : 0 ≤ s.nu p :=
    (s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_primeFactors hp)).le
  have hchild (p : ℕ) (hp : p ∈ P) (hpa : (p : ℝ) < a) :
      allStopping535 s b (D / p) p ≤ prefixVolume535 s p * E := by
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    rcases hp2.eq_or_lt with he | he
    · subst p
      have hQ2 : P.filter (fun q : ℕ => (q : ℝ) < 2) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro q hq
        exact not_lt.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le)
      have hz2 : allStopping535 s b (D / 2) 2 = 0 := by
        unfold allStopping535
        apply Finset.sum_eq_zero
        intro k _
        have hk : (P.filter (fun q : ℕ => (q : ℝ) < 2)).card ≤ k := by
          rw [hQ2, Finset.card_empty]
          exact Nat.zero_le _
        rw [stopping535_eq_zero_of_card s k (D / 2) 2 hk]
        split_ifs <;> rfl
      norm_num only [Nat.cast_ofNat]
      rw [hz2]
      exact mul_nonneg (hV0 2) (exp_nonneg _)
    have hp2' : (2 : ℝ) < p := by exact_mod_cast he
    have hp0 : 0 < (p : ℝ) := by linarith
    have hlogp : 0 < log (p : ℝ) := log_pos (by linarith)
    have hlogpa := log_le_log hp0 hpa.le
    have hlogscale := (le_div_iff₀ (by linarith : 0 < 2 * R)).mp (hlogpa.trans hcut)
    have hLhalf : log (p : ℝ) ≤ log D / 2 := by
      have hh := mul_le_mul_of_nonneg_left hR hlogp.le
      linarith
    have hchildLog : L₁ ≤ log (D / p) := by
      rw [log_div hD.ne' hp0.ne']
      linarith
    have hchildLog' : log (D / p) ≤ log D := by
      rw [log_div hD.ne' hp0.ne']
      linarith
    have hratio : 2 * R - 1 ≤ log (D / p) / log (p : ℝ) := by
      rw [log_div hD.ne' hp0.ne']
      apply (le_div_iff₀ hlogp).mpr
      linarith
    have hchildroot : log (D / p) ^ (1 / 6 : ℝ) ≤ log (D / p) / log (p : ℝ) :=
      (rpow_le_rpow (by linarith) hchildLog' (by norm_num : (0 : ℝ) ≤ 1 / 6)).trans
        (hroot.trans (by linarith))
    have hExp : exp (-2 * (log (D / p) / log (p : ℝ))) ≤ E :=
      exp_le_exp.mpr (by linarith)
    exact (hhigh s p (D / p) b hp2' (div_pos hD hp0) hchildLog hchildroot hden).trans
      (mul_le_mul_of_nonneg_left hExp (hV0 _))
  have htotal : (∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < z), s.nu p * prefixVolume535 s p) ≤ 1 := by
    have h := prefixVolume535_first_prime s z
    linarith [hV0 z]
  change (∑ p ∈ Q, s.nu p * allStopping535 s b (D / p) p) ≤ E
  calc
    _ ≤ ∑ p ∈ Q, (s.nu p * prefixVolume535 s p) * E := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hp, _, hpA⟩ := Finset.mem_filter.mp hp
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hchild p hp hpA) (hnu p hp)
    _ = (∑ p ∈ Q, s.nu p * prefixVolume535 s p) * E := (Finset.sum_mul ..).symm
    _ ≤ 1 * E := by
      apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_).trans htotal
      · intro p hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
      · intro p hp _
        exact mul_nonneg (hnu p (Finset.mem_filter.mp hp).1) (hV0 _)
    _ = E := one_mul _

/-- At the sixth root cutoff the small prime sum costs an arbitrarily
small part of the logarithmic error after division by the sieve product.
Derived from Iwaniec p. 199 equations 8.8 and 8.9. -/
theorem allStopping535_small_prime_relative759 (K ε : ℝ) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (s : BoundingSieve) (b : Bool) (D a z : ℝ),
      0 < D → L₀ ≤ log D → 2 ≤ a → a ≤ z → 2 < z → z ≤ D →
      log D / log z ≤ (log D) ^ (1 / 6 : ℝ) →
      log a ≤ log D / (2 * (log D) ^ (1 / 6 : ℝ)) → LinearDensity s K →
      (∑ p ∈ s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z ∧ (p : ℝ) < a),
        s.nu p * allStopping535 s b (D / p) p) ≤
        ε * prefixVolume535 s z * log D ^ (-(1 / 3 : ℝ)) *
          (exp (-(log D / log z)) / (log D / log z)) := by
  classical
  obtain ⟨L₁, hL₁, hsmall⟩ := allStopping535_small_prime_sum_le759 K hK
  let C := (1 + K / log 2) / log 2
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  have hroot : Filter.Tendsto (fun L : ℝ => L ^ (1 / 6 : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hfast : Filter.Tendsto
      (fun R : ℝ => C * (R ^ (9 : ℕ) * exp (-3 * R) * exp 2)) Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa only [rpow_natCast, zero_mul, mul_zero] using
      (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((9 : ℕ) : ℝ) 3 (by norm_num)).mul_const (exp 2)).const_mul C)
  obtain ⟨L₂, h₂⟩ := Filter.eventually_atTop.mp
    ((hfast.comp hroot).eventually_le_const hε)
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), ?_⟩
  intro s b D a z hD hL ha haz hz hzD hratio hcut hden
  let L := log D
  let R := L ^ (1 / 6 : ℝ)
  let u := L / log z
  let V := prefixVolume535 s z
  have hL1 : 1 ≤ L := hL₁.trans ((le_max_left L₁ L₂).trans hL)
  have hLp : 0 < L := zero_lt_one.trans_le hL1
  have hR1 : 1 ≤ R := one_le_rpow hL1 (by norm_num)
  have hRp : 0 < R := zero_lt_one.trans_le hR1
  have hul : u ≤ R := hratio
  have hlz : 0 < log z := log_pos (by linarith)
  have hup : 0 < u := div_pos hLp hlz
  have hV : 0 < V := by
    apply Finset.prod_pos
    intro p hp
    obtain ⟨hp, _⟩ := Finset.mem_filter.mp hp
    exact sub_pos.mpr (s.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp))
  have hVinv : V⁻¹ ≤ C * L := by
    have hfilter :
        s.prodPrimes.primeFactors.filter (fun p : ℕ => (2 : ℝ) ≤ p ∧ (p : ℝ) < z) =
          s.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · exact fun hp => ⟨hp.1, hp.2.2⟩
      · rintro ⟨hp, hpz⟩
        exact ⟨hp, by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le, hpz⟩
    have h := hden 2 z le_rfl hz
    rw [hfilter, Finset.prod_inv_distrib] at h
    change V⁻¹ ≤ _ at h
    have he : log z / log 2 * (1 + K / log 2) = C * log z := by dsimp [C]; ring
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_left (log_le_log (by linarith : 0 < z) hzD) hC.le)
  have hVlow : (C * L)⁻¹ ≤ V :=
    (inv_anti₀ (inv_pos.mpr hV) hVinv).trans_eq (inv_inv _)
  have hpow : R ^ (6 : ℕ) = L := by
    dsimp [R]
    rw [← rpow_mul_natCast hLp.le]
    norm_num
  have herr : log D ^ (-(1 / 3 : ℝ)) = (R ^ (2 : ℕ))⁻¹ := by
    change L ^ (-(1 / 3 : ℝ)) = (R ^ (2 : ℕ))⁻¹
    rw [rpow_neg hLp.le]
    dsimp [R]
    rw [← rpow_mul_natCast hLp.le]
    norm_num
  have hfast' : C * (R ^ (9 : ℕ) * exp (-3 * R) * exp 2) ≤ ε :=
    h₂ L ((le_max_right L₁ L₂).trans hL)
  have hscalar : exp (-2 * (2 * R - 1)) ≤
      ε * (C * L)⁻¹ * log D ^ (-(1 / 3 : ℝ)) * (exp (-R) / R) := by
    have he : exp (-2 * (2 * R - 1)) = (exp (-3 * R) * exp 2) * exp (-R) := by
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    rw [he, herr, ← hpow]
    have hnorm :
        ε * (C * R ^ (6 : ℕ))⁻¹ * (R ^ (2 : ℕ))⁻¹ * (exp (-R) / R) =
          (ε / (C * R ^ (9 : ℕ))) * exp (-R) := by
      field_simp [hC.ne', hRp.ne']
    rw [hnorm]
    apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
    apply (le_div_iff₀ (by positivity : 0 < C * R ^ (9 : ℕ))).mpr
    convert hfast' using 1
    ring
  have hres : exp (-R) / R ≤ exp (-u) / u :=
    div_le_div₀ (exp_nonneg _) (exp_le_exp.mpr (neg_le_neg hul)) hup hul
  refine (hsmall s b D a z R hD ((le_max_left L₁ L₂).trans hL) ha haz hR1 le_rfl hcut hden).trans ?_
  refine hscalar.trans ?_
  apply mul_le_mul _ hres (div_nonneg (exp_nonneg _) hRp.le) (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVlow hε.le) (rpow_nonneg hLp.le _)

/-- Below ratio three the complete upper stopping sum changes by the
difference of sieve products at the two cutoffs. The higher odd terms
stay fixed. Nathanson pp. 245 and 256 and BJS p. 12 equation 39. -/
theorem allStopping535_upper_cube759 (s : BoundingSieve) (D z : ℝ)
    (hD : 0 < D) (hz : 0 ≤ z) (hDz : D ≤ z ^ 3) :
    allStopping535 s true D z =
      allStopping535 s true D (exp (log D / 3)) +
        (prefixVolume535 s (exp (log D / 3)) - prefixVolume535 s z) := by
  let w := exp (log D / 3)
  have hw0 : 0 ≤ w := (exp_pos _).le
  have hwD : w ^ 3 = D := rosser_first_threshold_cube D hD
  have hwz : w ≤ z :=
    le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) hz (hwD ▸ hDz)
  have hstop (v : ℝ) : stopping535 s 0 D v = rosserIntervalBoundary326 s w v := by
    classical
    unfold stopping535 rosserIntervalBoundary326
    simp_rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    have hiff : D ≤ (p : ℝ) ^ 3 ↔ w ≤ p := by
      rw [← hwD]
      exact ⟨le_of_pow_le_pow_left₀ (by norm_num) (Nat.cast_nonneg p),
        fun h => pow_le_pow_left₀ hw0 h 3⟩
    simp only [hiff]
    split_ifs <;> simp_all
  change allStopping535 s true D z =
    allStopping535 s true D w + (prefixVolume535 s w - prefixVolume535 s z)
  rw [allStopping535_upper_eq_first_add s D z, allStopping535_upper_eq_first_add s D w,
    higherOdd535_eq_cube_cutoff s D z hD hz hDz, hstop, hstop,
    rosserIntervalBoundary_eq_sub326 s w z hwz, rosserIntervalBoundary_eq_zero326 s w w le_rfl]
  change prefixVolume535 s w - prefixVolume535 s z + higherOdd535 s D w = _
  ring

/-- A normalized upper stopping bound at the cube endpoint transports
to shorter ratios in any enclosing prime prefix. The formula retains
the exact product loss of the density condition. Derived from BJS p. 12
equation 39. -/
theorem allStopping535_upper_cube_le759 (s : BoundingSieve) (K D z R : ℝ)
    (hK : 0 ≤ K) (hD : 8 ≤ D) (hz : 2 ≤ z) (hDz : D ≤ z ^ 3)
    (hR : -1 ≤ R) (hden : LinearDensity s K)
    (hend : allStopping535 s true D (exp (log D / 3)) ≤
      prefixVolume535 s (exp (log D / 3)) * R) :
    allStopping535 s true D z ≤ prefixVolume535 s z *
      (3 / (log D / log z) * (1 + 3 * K / log D) * (1 + R) - 1) := by
  let w := exp (log D / 3)
  have hD0 : 0 < D := by linarith
  have hL : 0 < log D := log_pos (by linarith)
  have hz0 : 0 ≤ z := by linarith
  have hlz : 0 < log z := log_pos (by linarith)
  have hwD : w ^ 3 = D := rosser_first_threshold_cube D hD0
  have hw : 2 ≤ w := le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0)
    (exp_pos _).le (by rw [hwD]; norm_num; exact hD)
  have hwz : w ≤ z :=
    le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) hz0 (hwD ▸ hDz)
  have hV : 0 ≤ prefixVolume535 s z :=
    Finset.prod_nonneg fun p hp =>
      (sub_pos.mpr (s.nu_lt_one_of_prime p
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
        (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1))).le
  have hprefix : prefixVolume535 s w ≤ prefixVolume535 s z *
      (log z / log w * (1 + K / log w)) := by
    rcases hwz.eq_or_lt with h | h
    · rw [h, div_self hlz.ne', one_mul]
      exact le_mul_of_one_le_right hV (by linarith [div_nonneg hK hlz.le])
    · have hB := rosserIntervalBoundary_le_density326 s K w z hden hw h
      rw [rosserIntervalBoundary_eq_sub326 s w z hwz] at hB
      change prefixVolume535 s w - prefixVolume535 s z ≤
        prefixVolume535 s z * (_ - 1) at hB
      linarith only [hB]
  have hratio : log z / log w = 3 / (log D / log z) := by
    dsimp [w]
    rw [log_exp]
    field_simp
  have herror : K / log w = 3 * K / log D := by
    dsimp [w]
    rw [log_exp]
    ring
  rw [hratio, herror] at hprefix
  have he := allStopping535_upper_cube759 s D z hD0 hz0 hDz
  change allStopping535 s true D z =
    allStopping535 s true D w + (prefixVolume535 s w - prefixVolume535 s z) at he
  change allStopping535 s true D w ≤ prefixVolume535 s w * R at hend
  rw [he]
  calc
    _ ≤ prefixVolume535 s w * (1 + R) - prefixVolume535 s z := by linarith only [hend]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hprefix (show 0 ≤ 1 + R by linarith)
      linarith only [h]

/-- At the high ratio cutoff the positive stopping sum is bounded by
any fixed fraction of the logarithmic error envelope. The large ratio
estimate in Iwaniec p. 198 equation 8.4 supplies the exponential. -/
theorem allStopping535_high_ratio_relative759 (K ε : ℝ) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (s : BoundingSieve) (z D : ℝ) (b : Bool),
      2 < z → 0 < D → L₀ ≤ log D → (log D) ^ (1 / 6 : ℝ) ≤ log D / log z →
      LinearDensity s K →
      allStopping535 s b D z ≤ ε * prefixVolume535 s z * log D ^ (-(1 / 3 : ℝ)) *
        (exp (-(log D / log z)) / (log D / log z)) := by
  obtain ⟨L₁, hL₁, hhigh⟩ := allStopping535_high_ratio759 K hK
  have hlim : Tendsto (fun u : ℝ => u ^ (3 : ℕ) * exp (-u)) atTop (𝓝 0) := by
    simpa only [rpow_natCast, neg_mul, one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((3 : ℕ) : ℝ) 1 zero_lt_one
  have hroot : Tendsto (fun L : ℝ => L ^ (1 / 6 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  obtain ⟨u₀, hdecay⟩ := eventually_atTop.mp (hlim.eventually_le_const hε)
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.mp (hroot.eventually_ge_atTop u₀)
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), ?_⟩
  intro s z D b hz hD hL ht hden
  let L := log D
  let t := L / log z
  let R := L ^ (1 / 6 : ℝ)
  have hL₁' : L₁ ≤ L := (le_max_left L₁ L₂).trans hL
  have hLp : 0 < L := zero_lt_one.trans_le (hL₁.trans hL₁')
  have htp : 0 < t := div_pos hLp (log_pos (by linarith))
  have hG : R ^ (2 : ℕ) = L ^ (1 / 3 : ℝ) := by
    dsimp [R]
    rw [← rpow_mul_natCast hLp.le]
    norm_num
  have hC : L ^ (1 / 3 : ℝ) * t * exp (-t) ≤ ε := by
    calc
      _ ≤ t ^ (3 : ℕ) * exp (-t) := by
        rw [← hG]
        apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
        rw [pow_succ]
        apply mul_le_mul_of_nonneg_right _ htp.le
        exact pow_le_pow_left₀ (rpow_nonneg hLp.le _) ht 2
      _ ≤ ε := hdecay t ((hL₂ L ((le_max_right _ _).trans hL)).trans ht)
  have hscale : exp (-t) ≤ ε * L ^ (-(1 / 3 : ℝ)) / t := by
    rw [rpow_neg hLp.le, ← div_eq_mul_inv, div_div]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hC]
  have hV : 0 ≤ prefixVolume535 s z :=
    Finset.prod_nonneg fun p hp => (sub_pos.mpr (s.nu_lt_one_of_prime p
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1))).le
  refine (hhigh s z D b hz hD hL₁' ht hden).trans ?_
  change prefixVolume535 s z * exp (-2 * t) ≤
    ε * prefixVolume535 s z * L ^ (-(1 / 3 : ℝ)) * (exp (-t) / t)
  rw [show -2 * t = -t + -t by ring, exp_add]
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hscale (exp_nonneg (-t))) hV
  convert h using 1
  ring

/-- A bounded logarithmic level gives a uniform bound for the stopping
sums relative to the sieve product. The first failure count estimate
before Iwaniec p. 198 equation 8.4 is used with counting weight one. -/
theorem allStopping535_bounded_level759 (K L : ℝ) (hK : 0 ≤ K)
    (s : BoundingSieve) (z D : ℝ) (b : Bool) (hz : 2 < z) (hzD : z ≤ D)
    (hL : log D ≤ L) (hden : LinearDensity s K) :
    allStopping535 s b D z ≤ prefixVolume535 s z *
      exp (2 * (log (L / log 2) + K / log 2)) := by
  let B := log (log z / log 2) + K / log 2
  have hlz : 0 < log z := log_pos (by linarith)
  have hD : 0 < D := by linarith
  have ht : log z ≤ L := (log_le_log (by linarith : 0 < z) hzD).trans hL
  have hB : B ≤ log (L / log 2) + K / log 2 := by
    dsimp only [B]
    have h2 : 0 < log 2 := log_pos (by norm_num)
    linarith only [log_le_log (div_pos hlz h2) (div_le_div_of_nonneg_right ht h2.le)]
  have hcount : (1 + (1 : ℝ)) * B + (-2 * B) ≤ (0 : ℕ) * log 1 := by norm_num
  have hbound := allStopping535_le_exp_of_level759 s K z D (-2 * B) 1 0 b
    hK le_rfl hz hD hden hcount (Or.inl rfl)
  refine hbound.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) ?_)
  exact Finset.prod_nonneg fun p hp => (sub_pos.mpr (s.nu_lt_one_of_prime p
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1))).le

end LeanLab.AlmostPrimeSums.Decomp1527b
