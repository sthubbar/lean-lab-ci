/-
Baker, Harman and Pintz 1997, page 53.
The existing divisor count proofs are available before the window estimates.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DecompC165dBase312

namespace LeanLab.BHP1997.DecompC165d

open Classical DecompC165b

/-- Real absolute value of a finite sum of terms of absolute value at most one is at most the
number of terms. PROVED. -/
theorem route1207_abs_sum_le_card {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, |f i| ≤ 1) : |∑ i ∈ S, f i| ≤ (S.card : ℝ) := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have := Finset.sum_le_card_nsmul S (fun i => |f i|) 1 hf
  simpa using this

/-- The sifting indicator has absolute value at most one. PROVED. -/
theorem route1207_upperRough_abs (n : ℕ) (w : ℝ) : |upperRough n w| ≤ 1 := by
  unfold upperRough
  split_ifs <;> norm_num

/-- The number of distinct prime factors is at most the number of divisors. PROVED. -/
theorem route1207_omega_le_d (m : ℕ) : (m.primeFactors.card : ℝ) ≤ (m.divisors.card : ℝ) := by
  by_cases hm : m = 0
  · subst hm; simp
  · exact_mod_cast Finset.card_le_card
      (fun p hp => Nat.mem_divisors.mpr ⟨(Nat.mem_primeFactors.mp hp).2.1, hm⟩)

/-- The prime factors of `m / p` are prime factors of `m` when `p` is one. PROVED. -/
theorem route1207_pf_div {m p : ℕ} (hp : p ∈ m.primeFactors) :
    (m / p).primeFactors ⊆ m.primeFactors := by
  obtain ⟨_, hpm, hm0⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpm) hm0

/-- Divisor bound for the kept part of k_m, with exponent three. PROVED. -/
theorem route1207_kept_bound (ε : ℝ) :
    ∃ C : ℝ, ∀ (x : ℝ) (k : ℕ),
      |(fun (x : ℝ) (m : ℕ) => upperKept ε (x ^ (11 / 20 + ε)) m) x k| ≤
        C * ((k.divisors.card : ℕ) : ℝ) ^ (3 : ℝ) := by
  refine ⟨1, fun x k => ?_⟩
  have e3 : ((k.divisors.card : ℕ) : ℝ) ^ (3 : ℝ) = ((k.divisors.card : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast Real.rpow_natCast ((k.divisors.card : ℕ) : ℝ) 3
  rw [e3, one_mul]
  show |upperKept ε (x ^ (11 / 20 + ε)) k| ≤ _
  unfold upperKept
  have hω := route1207_omega_le_d k
  have hω0 : (0 : ℝ) ≤ (k.primeFactors.card : ℝ) := Nat.cast_nonneg _
  have hinner : ∀ (p1 p2 : ℕ), p1 ∈ k.primeFactors → p2 ∈ (k / p1).primeFactors →
      ((k / p1 / p2).primeFactors.card : ℝ) ≤ (k.primeFactors.card : ℝ) := by
    intro p1 p2 hp1 hp2
    exact_mod_cast Finset.card_le_card
      ((route1207_pf_div hp2).trans (route1207_pf_div hp1))
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => (k.primeFactors.card : ℝ) ^ 2)
    (fun p1 hp1 => ?_)) ?_
  · have hp1' := (Finset.mem_filter.mp hp1).1
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum (g := fun _ => (k.primeFactors.card : ℝ))
      (fun p2 hp2 => ?_)) ?_
    · have hp2' := (Finset.mem_filter.mp hp2).1
      refine le_trans (route1207_abs_sum_le_card _ _ (fun p3 _ => ?_)) ?_
      · split_ifs
        · exact route1207_upperRough_abs _ _
        · simp
      · refine le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ?_
        exact hinner p1 p2 hp1' hp2'
    · rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (((k / p1).primeFactors.filter (fun p : ℕ =>
          (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))).card : ℝ)
          ≤ (k.primeFactors.card : ℝ) := by
        refine le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ?_
        exact_mod_cast Finset.card_le_card (route1207_pf_div hp1')
      calc _ ≤ (k.primeFactors.card : ℝ) * (k.primeFactors.card : ℝ) :=
            mul_le_mul_of_nonneg_right hc hω0
        _ = (k.primeFactors.card : ℝ) ^ 2 := by ring
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((k.primeFactors.filter (fun p : ℕ =>
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ)
        ≤ (k.primeFactors.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    calc _ ≤ (k.primeFactors.card : ℝ) * (k.primeFactors.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ (k.divisors.card : ℝ) ^ 3 := by
          have : (k.primeFactors.card : ℝ) ^ 3 ≤ (k.divisors.card : ℝ) ^ 3 :=
            pow_le_pow_left₀ hω0 hω 3
          nlinarith

end LeanLab.BHP1997.DecompC165d
