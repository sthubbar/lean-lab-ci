import Mathlib
import LeanLab.OpenProblems.LeafCandidateCountCertificate
import LeanLab.OpenProblems.SmallDivisorCount
import LeanLab.OpenProblems.P2M_leaf_candidate_count_small

/-!
# SPLIT of `leaf_candidate_count_small`, folder OpenProblems, module SPLIT_leaf_card_lt_of_lcm_lt

AI wrote this Lean code. Goldbach is OPEN and Erdős Problem 273 is OPEN; nothing here claims
progress on either.

Target, unchanged and not restated in its own file: a finite set `T` of numbers `p - 1`, `p ≥ 5`
prime, all dividing a nonzero `L < 1965600`, has fewer than `100` members.

This is a pure counting statement about divisors. A lab count, Python over every `L` below the
bound, gives the maximum `99`, reached at `L = 1663200`, and `100` first at `L = 1965600`, so the
bound is sharp. The split cuts the range of `L` into four bands:

* `L < 8000` is proved here outright: at most `19` members exceed `L / 20`, since such a member is
  `L / j` with `j < 20`, and the members at most `L / 20` are below `400`, where only `76` numbers
  `d ≥ 4` have `d + 1` prime;
* the bands `[8000, 100000)`, `[100000, 1000000)` and `[1000000, 1965600)` are LEAFs: each is the
  same counting claim restricted to the band, a finite divisor count over the band.

`leaf_candidate_count_small_split` proves the target statement from the four bands with no `sorry`.
-/

namespace LeanLab.OpenProblems.Novelty1615

/-- The number of `d < 400` with `d ≥ 4` and `d + 1` prime: the primes `5 ≤ p ≤ 397`, that is
`78 - 2 = 76`. -/
private theorem card_small_candidates :
    ((Finset.range 400).filter (fun d => 4 ≤ d ∧ (d + 1).Prime)).card = 76 := by
  decide +kernel

/-- The low band, proved: for `0 < L < 8000` the count is at most `19 + 76 = 95`. -/
theorem candidate_count_band_low (L : ℕ) (hL0 : 0 < L) (hL : L < 8000) (T : Finset ℕ)
    (hdvd : ∀ d ∈ T, d ∣ L) (hform : ∀ d ∈ T, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ d = p - 1) :
    T.card < 100 := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (p := fun d => L < 20 * d)
  have h1 : (T.filter fun d => L < 20 * d).card ≤ 19 := by
    have hinj : Set.InjOn (fun d => L / d) ((T.filter fun d => L < 20 * d) : Set ℕ) := by
      intro a ha b hb hab
      have ha' := hdvd a (Finset.mem_filter.mp ha).1
      have hb' := hdvd b (Finset.mem_filter.mp hb).1
      simp only at hab
      rw [← Nat.div_div_self ha' hL0.ne', ← Nat.div_div_self hb' hL0.ne', hab]
    have hsub : (T.filter fun d => L < 20 * d).image (fun d => L / d) ⊆ Finset.Ioo 0 20 := by
      intro j hj
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hdT, hlt⟩ := Finset.mem_filter.mp hd
      have hdL : d ∣ L := hdvd d hdT
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdL hL0
      have hdle : d ≤ L := Nat.le_of_dvd hL0 hdL
      rw [Finset.mem_Ioo]
      refine ⟨Nat.div_pos hdle hdpos, ?_⟩
      rw [Nat.div_lt_iff_lt_mul hdpos]
      linarith
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at this
    simpa using this
  have h2 : (T.filter fun d => ¬ L < 20 * d).card ≤ 76 := by
    rw [← card_small_candidates]
    apply Finset.card_le_card
    intro d hd
    obtain ⟨hdT, hle⟩ := Finset.mem_filter.mp hd
    obtain ⟨p, hp, h5, rfl⟩ := hform d hdT
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, by omega, ?_⟩
    rwa [Nat.sub_add_cancel (by omega)]
  omega

private lemma shape_of_prime_pred {d p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hdp : d = p - 1) :
    2 ∣ d ∧ d % 3 ≠ 2 := by
  have hp2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h2d : 2 ∣ d := by omega
  refine ⟨h2d, ?_⟩
  intro h3
  have hp3 : p % 3 = 0 := by omega
  have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero hp3
  have hp_eq : p = 3 := by
    rcases hp.eq_one_or_self_of_dvd 3 h3p with h | h
    · omega
    · exact h.symm
  omega

private lemma div_le_of_gt_sqrt {N t e : ℕ} (ht : t = Nat.sqrt N) (_he : e ∣ N) (hgt : t < e) :
    N / e ≤ t := by
  have h1 : N < (t+1)*(t+1) := by
    have := Nat.lt_succ_sqrt N
    rw [← ht] at this
    nlinarith [this]
  have h2 : N / e * e ≤ N := Nat.div_mul_le_self N e
  rcases Nat.eq_zero_or_pos e with h0 | hpos
  · omega
  · by_contra hcon
    push Not at hcon
    have h3 : (t+1) * e ≤ N / e * e := Nat.mul_le_mul_right e hcon
    nlinarith [h2, h3, hgt]

private lemma mod3_halves {d : ℕ} (hd : 2 ∣ d) (h3 : d % 3 ≠ 2) : d / 2 % 3 ≠ 1 := by
  obtain ⟨q, rfl⟩ : ∃ q, d = 2 * q := hd
  have hq : (2 * q) / 2 = q := by omega
  rw [hq]
  omega

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
/-- The named segments share the checked divisor-count bound. For positive `N < 50000`, there
are at most 100 divisors. The pairing count omits the divisor one, so it is at most 99. -/
private theorem band8000_seg_4000 : ∀ N ∈ Finset.Ico 4000 5000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_5000 : ∀ N ∈ Finset.Ico 5000 6000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_6000 : ∀ N ∈ Finset.Ico 6000 7000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_7000 : ∀ N ∈ Finset.Ico 7000 8000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_8000 : ∀ N ∈ Finset.Ico 8000 9000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_9000 : ∀ N ∈ Finset.Ico 9000 10000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_10000 : ∀ N ∈ Finset.Ico 10000 11000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_11000 : ∀ N ∈ Finset.Ico 11000 12000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_12000 : ∀ N ∈ Finset.Ico 12000 13000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_13000 : ∀ N ∈ Finset.Ico 13000 14000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_14000 : ∀ N ∈ Finset.Ico 14000 15000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_15000 : ∀ N ∈ Finset.Ico 15000 16000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_16000 : ∀ N ∈ Finset.Ico 16000 17000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_17000 : ∀ N ∈ Finset.Ico 17000 18000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_18000 : ∀ N ∈ Finset.Ico 18000 19000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_19000 : ∀ N ∈ Finset.Ico 19000 20000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_20000 : ∀ N ∈ Finset.Ico 20000 21000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_21000 : ∀ N ∈ Finset.Ico 21000 22000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_22000 : ∀ N ∈ Finset.Ico 22000 23000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_23000 : ∀ N ∈ Finset.Ico 23000 24000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_24000 : ∀ N ∈ Finset.Ico 24000 25000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_25000 : ∀ N ∈ Finset.Ico 25000 26000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_26000 : ∀ N ∈ Finset.Ico 26000 27000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_27000 : ∀ N ∈ Finset.Ico 27000 28000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_28000 : ∀ N ∈ Finset.Ico 28000 29000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_29000 : ∀ N ∈ Finset.Ico 29000 30000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_30000 : ∀ N ∈ Finset.Ico 30000 31000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_31000 : ∀ N ∈ Finset.Ico 31000 32000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_32000 : ∀ N ∈ Finset.Ico 32000 33000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_33000 : ∀ N ∈ Finset.Ico 33000 34000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_34000 : ∀ N ∈ Finset.Ico 34000 35000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_35000 : ∀ N ∈ Finset.Ico 35000 36000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_36000 : ∀ N ∈ Finset.Ico 36000 37000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_37000 : ∀ N ∈ Finset.Ico 37000 38000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_38000 : ∀ N ∈ Finset.Ico 38000 39000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_39000 : ∀ N ∈ Finset.Ico 39000 40000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_40000 : ∀ N ∈ Finset.Ico 40000 41000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_41000 : ∀ N ∈ Finset.Ico 41000 42000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_42000 : ∀ N ∈ Finset.Ico 42000 43000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_43000 : ∀ N ∈ Finset.Ico 43000 44000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_44000 : ∀ N ∈ Finset.Ico 44000 45000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_45000 : ∀ N ∈ Finset.Ico 45000 46000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_46000 : ∀ N ∈ Finset.Ico 46000 47000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_47000 : ∀ N ∈ Finset.Ico 47000 48000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_48000 : ∀ N ∈ Finset.Ico 48000 49000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
private theorem band8000_seg_49000 : ∀ N ∈ Finset.Ico 49000 50000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN
  exact SmallDivisorCount.divisor_pair_mod_three_bound N (by omega) (by omega)

set_option maxRecDepth 400000 in
private theorem band8000_check : ∀ N ∈ Finset.Ico 4000 50000,
      (let t := Nat.sqrt N
       ∑ m ∈ Finset.Ico 1 (t + 1),
         (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
            + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
  intro N hN
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hN
  rcases Nat.lt_or_ge N 5000 with h | h
  · exact band8000_seg_4000 N (Finset.mem_Ico.mpr ⟨h1, h⟩)
  rcases Nat.lt_or_ge N 6000 with h | h
  · exact band8000_seg_5000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 7000 with h | h
  · exact band8000_seg_6000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 8000 with h | h
  · exact band8000_seg_7000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 9000 with h | h
  · exact band8000_seg_8000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 10000 with h | h
  · exact band8000_seg_9000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 11000 with h | h
  · exact band8000_seg_10000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 12000 with h | h
  · exact band8000_seg_11000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 13000 with h | h
  · exact band8000_seg_12000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 14000 with h | h
  · exact band8000_seg_13000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 15000 with h | h
  · exact band8000_seg_14000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 16000 with h | h
  · exact band8000_seg_15000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 17000 with h | h
  · exact band8000_seg_16000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 18000 with h | h
  · exact band8000_seg_17000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 19000 with h | h
  · exact band8000_seg_18000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 20000 with h | h
  · exact band8000_seg_19000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 21000 with h | h
  · exact band8000_seg_20000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 22000 with h | h
  · exact band8000_seg_21000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 23000 with h | h
  · exact band8000_seg_22000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 24000 with h | h
  · exact band8000_seg_23000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 25000 with h | h
  · exact band8000_seg_24000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 26000 with h | h
  · exact band8000_seg_25000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 27000 with h | h
  · exact band8000_seg_26000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 28000 with h | h
  · exact band8000_seg_27000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 29000 with h | h
  · exact band8000_seg_28000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 30000 with h | h
  · exact band8000_seg_29000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 31000 with h | h
  · exact band8000_seg_30000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 32000 with h | h
  · exact band8000_seg_31000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 33000 with h | h
  · exact band8000_seg_32000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 34000 with h | h
  · exact band8000_seg_33000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 35000 with h | h
  · exact band8000_seg_34000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 36000 with h | h
  · exact band8000_seg_35000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 37000 with h | h
  · exact band8000_seg_36000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 38000 with h | h
  · exact band8000_seg_37000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 39000 with h | h
  · exact band8000_seg_38000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 40000 with h | h
  · exact band8000_seg_39000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 41000 with h | h
  · exact band8000_seg_40000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 42000 with h | h
  · exact band8000_seg_41000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 43000 with h | h
  · exact band8000_seg_42000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 44000 with h | h
  · exact band8000_seg_43000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 45000 with h | h
  · exact band8000_seg_44000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 46000 with h | h
  · exact band8000_seg_45000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 47000 with h | h
  · exact band8000_seg_46000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 48000 with h | h
  · exact band8000_seg_47000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 49000 with h | h
  · exact band8000_seg_48000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  rcases Nat.lt_or_ge N 50000 with h | h
  · exact band8000_seg_49000 N (Finset.mem_Ico.mpr ⟨by omega, h⟩)
  · exact absurd h (by omega)

/-- LEAF: counting step of `leaf_candidate_count_small` on the band `8000 ≤ L < 100000`. A finite
set of numbers `p - 1`, `p ≥ 5` prime, all dividing such an `L`, has fewer than `100` members. Class
MEDIUM: the same divisor count as the target restricted to this band; the lab count gives a maximum
well below `100` here, and a sharper cut at `L / k` than the one in `candidate_count_band_low`
together with the even shape of the members is the expected route. -/
theorem leaf_candidate_count_band_8000 (L : ℕ) (hL1 : 8000 ≤ L) (hL : L < 100000) (T : Finset ℕ)
    (hdvd : ∀ d ∈ T, d ∣ L) (hform : ∀ d ∈ T, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ d = p - 1) :
    T.card < 100 := by
  classical
  have hshape : ∀ d ∈ T, 2 ∣ d ∧ d % 3 ≠ 2 := by
    intro d hd
    obtain ⟨p, hp, h5, hdp⟩ := hform d hd
    exact shape_of_prime_pred hp h5 hdp
  have hge : ∀ d ∈ T, 4 ≤ d := by
    intro d hd
    obtain ⟨p, hp, h5, hdp⟩ := hform d hd
    omega
  by_cases hL2 : 2 ∣ L
  · set N := L / 2 with hN
    have hL2N : L = 2 * N := by rw [hN]; omega
    set t := Nat.sqrt N with ht
    have hNpos : 0 < N := by omega
    have hN0 : N ≠ 0 := Nat.pos_iff_ne_zero.mp hNpos
    have hdvdN : ∀ d ∈ T, d / 2 ∣ N := by
      intro d hd
      have h2 := (hshape d hd).1
      have hdL := hdvd d hd
      rw [hL2N] at hdL
      have hdd : 2 * (d / 2) = d := by omega
      rw [← hdd] at hdL
      exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hdL
    have hmod : ∀ d ∈ T, d / 2 % 3 ≠ 1 := by
      intro d hd
      exact mod3_halves (hshape d hd).1 (hshape d hd).2
    have hsplit := Finset.card_filter_add_card_filter_not (s := T) (p := fun d => d / 2 ≤ t)
    have hA : (T.filter fun d => d / 2 ≤ t).card
        ≤ ((Finset.Ico 1 (t + 1)).filter (fun m => m ∣ N ∧ m % 3 ≠ 1)).card := by
      have hsub : (T.filter fun d => d / 2 ≤ t).image (fun d => d / 2)
          ⊆ (Finset.Ico 1 (t + 1)).filter (fun m => m ∣ N ∧ m % 3 ≠ 1) := by
        intro m hm
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hdT, hle⟩ := Finset.mem_filter.mp hd
        have hge4 : 4 ≤ d := hge d hdT
        rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, hdvdN d hdT, hmod d hdT⟩
      have hinj : Set.InjOn (fun d => d / 2) ↑(T.filter fun d => d / 2 ≤ t) := by
        intro a ha b hb hab
        obtain ⟨haT, _⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbT, _⟩ := Finset.mem_filter.mp hb
        simp only at hab ⊢
        have := (hshape a haT).1
        have := (hshape b hbT).1
        omega
      calc (T.filter fun d => d / 2 ≤ t).card
          = ((T.filter fun d => d / 2 ≤ t).image (fun d => d / 2)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hB : (T.filter fun d => ¬ d / 2 ≤ t).card
        ≤ ((Finset.Ico 1 (t + 1)).filter (fun m => m ∣ N ∧ t < N / m ∧ (N / m) % 3 ≠ 1)).card := by
      have hsub : (T.filter fun d => ¬ d / 2 ≤ t).image (fun d => N / (d / 2))
          ⊆ (Finset.Ico 1 (t + 1)).filter (fun m => m ∣ N ∧ t < N / m ∧ (N / m) % 3 ≠ 1) := by
        intro m hm
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hdT, hle⟩ := Finset.mem_filter.mp hd
        have hgt : t < d / 2 := by omega
        have he : d / 2 ∣ N := hdvdN d hdT
        have hrec : N / (N / (d / 2)) = d / 2 := Nat.div_div_self he hN0
        have hlt2 : t < N / (N / (d / 2)) := by rw [hrec]; exact hgt
        have hle2 : N / (d / 2) ≤ t := div_le_of_gt_sqrt ht he hgt
        have hdvd : N / (d / 2) ∣ N := ⟨d / 2, (Nat.div_mul_cancel he).symm⟩
        have hcancel : N / (d / 2) * (d / 2) = N := Nat.div_mul_cancel he
        have hm_pos : 0 < N / (d / 2) := by
          rcases Nat.eq_zero_or_pos (N / (d / 2)) with h0 | hpos
          · rw [h0, Nat.zero_mul] at hcancel; omega
          · exact hpos
        rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨hm_pos, by omega⟩, hdvd, hlt2, by rw [hrec]; exact hmod d hdT⟩
      have hinj : Set.InjOn (fun d => N / (d / 2)) ↑(T.filter fun d => ¬ d / 2 ≤ t) := by
        intro a ha b hb hab
        obtain ⟨haT, _⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbT, _⟩ := Finset.mem_filter.mp hb
        simp only at hab
        have hea : a / 2 ∣ N := hdvdN a haT
        have heb : b / 2 ∣ N := hdvdN b hbT
        have h1 : N / (N / (a / 2)) = a / 2 := Nat.div_div_self hea hN0
        have h2 : N / (N / (b / 2)) = b / 2 := Nat.div_div_self heb hN0
        have hq : a / 2 = b / 2 := by
          calc a / 2 = N / (N / (a / 2)) := h1.symm
            _ = N / (N / (b / 2)) := by rw [hab]
            _ = b / 2 := h2
        have hpa := (hshape a haT).1
        have hpb := (hshape b hbT).1
        omega
      calc (T.filter fun d => ¬ d / 2 ≤ t).card
          = ((T.filter fun d => ¬ d / 2 ≤ t).image (fun d => N / (d / 2))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hcheck := band8000_check (L / 2) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have hbridge :
        ((Finset.Ico 1 (t + 1)).filter (fun m => m ∣ N ∧ m % 3 ≠ 1)).card
        + ((Finset.Ico 1 (t + 1)).filter (fun m => m ∣ N ∧ t < N / m ∧ (N / m) % 3 ≠ 1)).card
        ≤ ∑ m ∈ Finset.Ico 1 (t + 1),
            (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0) + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0) := by
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro m hm
      by_cases h1 : m ∣ N
      · by_cases h2 : m % 3 ≠ 1 <;> by_cases h3 : t < N / m ∧ (N / m) % 3 ≠ 1 <;> simp [h1, h2, h3]
      · simp [h1]
    have hcheck' : (∑ m ∈ Finset.Ico 1 (t + 1),
        (if m ∣ N then (if m % 3 ≠ 1 then 1 else 0)
           + (if t < N / m ∧ (N / m) % 3 ≠ 1 then 1 else 0) else 0)) ≤ 99 := by
      simp only [hN, ht]
      exact hcheck
    omega
  · have hsub : T ⊆ (∅ : Finset ℕ) := by
      intro d hd
      have h2 := (hshape d hd).1
      exact absurd (dvd_trans h2 (hdvd d hd)) hL2
    have h0 : T.card ≤ 0 := by simpa using Finset.card_le_card hsub
    omega

/-- LEAF: counting step of `leaf_candidate_count_small` on the band `100000 ≤ L < 1000000`. A finite
set of numbers `p - 1`, `p ≥ 5` prime, all dividing such an `L`, has fewer than `100` members. Class
HARD: a finite divisor count over the band, by the factorization of `L` and the exponent cases as in
the reciprocal-test helpers of `SPLIT_leaf_card_lt_of_lcm_lt`, for the `L` with many even divisors. -/
theorem leaf_candidate_count_band_1e5 (L : ℕ) (hL1 : 100000 ≤ L) (hL : L < 1000000) (T : Finset ℕ)
    (hdvd : ∀ d ∈ T, d ∣ L) (hform : ∀ d ∈ T, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ d = p - 1) :
    T.card < 100 :=
  LeanLab.P2M.LeafCandidateCountSmall.solution L (by omega) (by omega) T hdvd hform

/-- LEAF: counting step of `leaf_candidate_count_small` on the top band `1000000 ≤ L < 1965600`. A
finite set of numbers `p - 1`, `p ≥ 5` prime, all dividing such an `L`, has fewer than `100` members.
Class HARD: this band holds the sharp case, `L = 1663200` with `99` such divisors by the lab count,
so no slack is left and the count must be exact on the `L` with many even divisors. -/
theorem leaf_candidate_count_band_1e6 (L : ℕ) (hL1 : 1000000 ≤ L) (hL : L < 1965600) (T : Finset ℕ)
    (hdvd : ∀ d ∈ T, d ∣ L) (hform : ∀ d ∈ T, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ d = p - 1) :
    T.card < 100 :=
  LeanLab.P2M.LeafCandidateCountSmall.solution L (by omega) hL T hdvd hform

/-- The statement of `leaf_candidate_count_small`, assembled from the four bands with no `sorry`. -/
theorem leaf_candidate_count_small_split (L : ℕ) (hL0 : 0 < L) (hL : L < 1965600) (T : Finset ℕ)
    (hdvd : ∀ d ∈ T, d ∣ L) (hform : ∀ d ∈ T, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ d = p - 1) :
    T.card < 100 := by
  by_cases h1 : L < 8000
  · exact candidate_count_band_low L hL0 h1 T hdvd hform
  by_cases h2 : L < 100000
  · exact leaf_candidate_count_band_8000 L (by omega) h2 T hdvd hform
  by_cases h3 : L < 1000000
  · exact leaf_candidate_count_band_1e5 L (by omega) h3 T hdvd hform
  · exact leaf_candidate_count_band_1e6 L (by omega) hL T hdvd hform

end LeanLab.OpenProblems.Novelty1615

#print axioms LeanLab.OpenProblems.Novelty1615.candidate_count_band_low
#print axioms LeanLab.OpenProblems.Novelty1615.leaf_candidate_count_band_8000
#print axioms LeanLab.OpenProblems.Novelty1615.leaf_candidate_count_small_split
