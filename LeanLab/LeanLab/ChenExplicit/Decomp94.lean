/-
AI wrote this Lean code. CODEX task94.
P0009 arXiv 2207.09452 v6, Lemma 42, eq 125, pages 39 and 40.
The final statement is the existing PrintedWiring.PrintedLemma42.
The explicit prime counting bounds stay CONDITIONAL ON Rosser and Schoenfeld.
We use the elementary bound 2 log N for excluded prime divisors.
This follows the counting argument with Lemma 22 eq 64 instead of eq 65.
Binary Goldbach is OPEN.
-/
import LeanLab.ChenExplicit.PrintedWiring
import LeanLab.ChenExplicit.Thm48
import LeanLab.ChenExplicit.SPLIT_prime_counting_bounds

open Real Finset

namespace LeanLab.ChenExplicit.Decomp94

/-- P0009 page 40 eq 130, from Rosser and Schoenfeld Theorem 2.
CONDITIONAL on the cited Dusart theta estimate used in the split. -/
theorem prime_counting_bounds (N : ℕ) (hL : (40000 : ℝ) ≤ log N) :
    (N : ℝ) / (log N - 1 / 2) < Nat.primeCounting N ∧
      (Nat.primeCounting N : ℝ) < N / (log N - 3 / 2) := by
  exact prime_counting_bounds_split N hL

/-- LEAF. P0009 page 40, first display of the proof of Lemma 42.
Discarding primes dividing N loses at most the number of distinct prime factors. -/
theorem count_sandwich (N : ℕ) (hN : N ≠ 0) :
    Nat.primeCounting N ≤ PrintedWiring.cardA N + #N.primeFactors ∧
      PrintedWiring.cardA N ≤ Nat.primeCounting N := by
  constructor
  · simpa only [PrintedWiring.cardA, Yamada.Acard] using
      Yamada.primeCounting_le_Acard_add N hN
  · rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card
    intro p hp
    simp only [PrintedWiring.cardA, mem_filter, mem_range] at hp
    simp only [Nat.primesLE, Nat.primesBelow, mem_filter, mem_range]
    exact ⟨by omega, hp.2.1⟩

/-- LEAF. P0009 page 20, Lemma 22 eq 64, used in the page 40 counting step.
The elementary bound log N over log 2 is at most 2 log N. -/
theorem excluded_primes_le (N : ℕ) (hN : N ≠ 0) :
    (#N.primeFactors : ℝ) ≤ 2 * log N := by
  exact Yamada.card_primeFactors_le_log N hN

/-- LEAF. P0009 pages 39 and 40, the size condition before eq 125.
The lab threshold exp exp 32.155 gives log N at least 40000. -/
theorem log_floor (N : ℕ) (hN : PrintedWiring.X2 ≤ (N : ℝ)) :
    (40000 : ℝ) ≤ log N := by
  have hx : 0 < PrintedWiring.X2 := exp_pos _
  have hlog := Real.log_le_log hx hN
  change log (exp (exp (32155 / 1000))) ≤ log (N : ℝ) at hlog
  rw [log_exp] at hlog
  have hp := Real.pow_div_factorial_le_exp (32 : ℝ) (by norm_num) 5
  norm_num at hp
  have hm : exp (32 : ℝ) ≤ exp (32155 / 1000) := exp_le_exp.mpr (by norm_num)
  linarith

/-- LEAF. P0009 page 40, eq 130 implies the lower bound in eq 125.
The main term gap absorbs the elementary bound for excluded primes. -/
theorem lower_gap (L : ℝ) (hL : 40000 ≤ L) :
    exp L / L + 2 * L ≤ exp L / (L - 1 / 2) := by
  have hL0 : 0 < L := by linarith
  have hLh : 0 < L - 1 / 2 := by linarith
  have h4 := Real.pow_div_factorial_le_exp L hL0.le 4
  norm_num [Nat.factorial] at h4
  have hL3 : 4 * L ^ 3 ≤ exp L := by
    have hm := mul_nonneg (pow_nonneg hL0.le 3) (show 0 ≤ L - 96 by linarith)
    nlinarith
  rw [div_add' _ _ _ hL0.ne', div_le_div_iff₀ hL0 hLh]
  nlinarith

/-- LEAF. P0009 page 40, eq 130 implies the upper bound in eq 125. -/
theorem upper_gap (L : ℝ) (hL : 40000 ≤ L) :
    exp L / (L - 3 / 2) < 1.00005 * exp L / L := by
  have hL0 : 0 < L := by linarith
  have hLh : 0 < L - 3 / 2 := by linarith
  rw [div_lt_div_iff₀ hLh hL0]
  have hg : L < 1.00005 * (L - 3 / 2) := by linarith
  have hm := mul_lt_mul_of_pos_left hg (exp_pos L)
  nlinarith

/-- Lemma 42 eq 125 assembled from an explicit prime counting input.
CONDITIONAL ON hprime. This theorem itself has only the permitted axioms. -/
theorem lemma42_of_bounds
    (hprime : ∀ N : ℕ, (40000 : ℝ) ≤ log N →
      (N : ℝ) / (log N - 1 / 2) < Nat.primeCounting N ∧
        (Nat.primeCounting N : ℝ) < N / (log N - 3 / 2)) :
    PrintedWiring.PrintedLemma42 := by
  intro _ N hpos _ hN
  have hL := log_floor N hN
  have h0 : N ≠ 0 := Nat.ne_of_gt hpos
  have hn : (0 : ℝ) < N := by exact_mod_cast hpos
  have he : exp (log (N : ℝ)) = N := exp_log hn
  obtain ⟨hpLo, hpHi⟩ := hprime N hL
  obtain ⟨hcLo, hcHi⟩ := count_sandwich N h0
  have hcLo' : (Nat.primeCounting N : ℝ) ≤ PrintedWiring.cardA N + #N.primeFactors := by
    exact_mod_cast hcLo
  have hcHi' : (PrintedWiring.cardA N : ℝ) ≤ Nat.primeCounting N := by exact_mod_cast hcHi
  have hw := excluded_primes_le N h0
  have hg := lower_gap (log N) hL
  have hu := upper_gap (log N) hL
  rw [he] at hg hu
  constructor <;> linarith

/-- Lemma 42 eq 125 in the exact existing lab form.
CONDITIONAL ON the published leaf prime_counting_bounds.
The assembly has no sorry but inherits sorryAx from that leaf. -/
theorem lemma42 : PrintedWiring.PrintedLemma42 :=
  lemma42_of_bounds prime_counting_bounds

/-- Yamada 2015 page 11. The primes through N partition into the primes
which are counted by A and the prime divisors of N. -/
theorem acard_eq_primeCounting_sub (N : ℕ) (hN : N ≠ 0) :
    Yamada.Acard N = Nat.primeCounting N - #N.primeFactors := by
  classical
  have hdiv : (Nat.primesLE N).filter (fun p => p ∣ N) = N.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.primesLE, Nat.primesBelow, Finset.mem_range,
      Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_, hp⟩, hd⟩
      exact ⟨hp, hd, hN⟩
    · rintro ⟨hp, hd, _⟩
      exact ⟨⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hd), hp⟩, hd⟩
  have hndiv : (Nat.primesLE N).filter (fun p => ¬ p ∣ N) =
      (range N).filter (fun p => p.Prime ∧ ¬ p ∣ N) := by
    ext p
    simp only [Finset.mem_filter, Nat.primesLE, Nat.primesBelow, Finset.mem_range]
    constructor
    · rintro ⟨⟨hple, hp⟩, hnd⟩
      refine ⟨lt_of_le_of_ne (Nat.le_of_lt_succ hple) ?_, hp, hnd⟩
      rintro rfl
      exact hnd dvd_rfl
    · rintro ⟨hlt, hp, hnd⟩
      exact ⟨⟨hlt.trans (Nat.lt_succ_self N), hp⟩, hnd⟩
  have hpart := card_filter_add_card_filter_not (s := Nat.primesLE N) (fun p => p ∣ N)
  rw [hdiv, hndiv, Nat.primesLE_card_eq_primeCounting] at hpart
  unfold Yamada.Acard
  omega

/-- Yamada 2015 page 12 eq 48. CONDITIONAL on Dusart's explicit theta bound. -/
theorem yamada_eq48_of_dusart : Yamada.Thm48 := by
  intro N _ hN
  have hpos : (0 : ℝ) < N := (exp_pos _).trans hN
  have hN0 : N ≠ 0 := by exact_mod_cast hpos.ne'
  have hlarge : exp 36 < log (N : ℝ) := (lt_log_iff_exp_lt hpos).mpr hN
  have h40000 : (40000 : ℝ) ≤ log N := by
    have hpow := Real.pow_div_factorial_le_exp (36 : ℝ) (by norm_num) 5
    norm_num at hpow
    linarith
  have hp := (prime_counting_bounds N h40000).1
  have hc := Yamada.primeCounting_le_Acard_add N hN0
  have hcast : (Nat.primeCounting N : ℝ) ≤ (Yamada.Acard N : ℝ) + #N.primeFactors := by
    exact_mod_cast hc
  have hg := lower_gap (log (N : ℝ)) h40000
  rw [exp_log hpos] at hg
  linarith [excluded_primes_le N hN0]

/-- Concrete count instance from the statement twin. -/
example : PrintedWiring.cardA 6 = 1 := by decide

/-- Concrete prime count instance from the statement twin. -/
example : Nat.primeCounting 6 = 3 := by decide

#print axioms prime_counting_bounds
#print axioms count_sandwich
#print axioms excluded_primes_le
#print axioms log_floor
#print axioms lower_gap
#print axioms upper_gap
#print axioms lemma42_of_bounds
#print axioms lemma42
#print axioms acard_eq_primeCounting_sub
#print axioms yamada_eq48_of_dusart

end LeanLab.ChenExplicit.Decomp94
