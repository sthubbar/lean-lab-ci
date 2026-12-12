/-
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.VDecay1122b

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- Proposition 4.1 iv and v. Restrict the full period inversion to the supported
denominators and apply the quadratic estimate for the reduced coefficients. -/
theorem selberg_fourier_certificate : type_of% @paper_enveloping_fourier_decay_input := by
  obtain ⟨D, hD, hdec⟩ := enveloping_v_decay_twin
  refine ⟨D, hD, ?_⟩
  intro J w hJ hw b hb hbW hamen M hM
  have hw5 : 5 ≤ w := by
    have ht : (10 : ℝ) ≤ wBig := by
      unfold wBig
      exact (by norm_num : (10 : ℝ) ≤ 10 ^ (1 : ℝ)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.one_le_rpow (by norm_num) (by positivity)))
    exact_mod_cast (show (5 : ℝ) ≤ w by linarith)
  let P := envelopingPrimeProduct w ((M : ℝ) ^ ((1 : ℝ) / 10))
  have hP : P ≠ 0 := envelopingPrimeProduct_ne_zero _ _
  refine ⟨envelopingV w (WW J w) b M, ?_, ?_, hdec J w hJ hw b hb hbW hamen M hM, ?_⟩
  · simpa [envelopingV] using enveloping_vraw_one_zero hJ hw hb hbW hamen hM
  · intro q a h hq
    apply ite_eq_right
    rintro ⟨_, hsq, hcop, _, _⟩
    rcases h with h | h
    · exact h hsq
    · exact hq (Nat.Coprime.eq_one_of_dvd hcop (Int.natCast_dvd.mp h))
  · intro n _
    rw [envelopingBeta_eq_F, enveloping_fourier_inversion]
    apply sum_congr_of_eq_on_inter
    · intro q hq hQ
      apply sum_eq_zero
      intro a ha
      have hlarge : ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊ < q := by
        exact lt_of_not_ge (fun he => hQ (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hq, he⟩))
      rw [enveloping_vraw_vanish _ _ _ _ _ _ (Nat.dvd_of_mem_divisors hq) hlarge
        (mem_filter.mp ha).2, zero_mul]
    · intro q _ hq
      apply sum_eq_zero
      intro a _
      have hn : ¬ q ∣ P := fun h => hq (Nat.mem_divisors.mpr ⟨h, hP⟩)
      rw [envelopingV, ite_eq_right (fun hh => hn hh.1), zero_mul]
    · intro q hq _
      have hd := Nat.dvd_of_mem_divisors hq
      obtain ⟨hsq, hcop⟩ := enveloping_divisor_support (J := J) hw5 hd
      apply sum_congr rfl
      intro a ha
      obtain ⟨har, hac⟩ := mem_filter.mp ha
      congr 1
      exact (ite_eq_left ⟨hd, hsq, hcop, mem_range.mp har, hac⟩).symm

end LeanLab.Teravainen2016
