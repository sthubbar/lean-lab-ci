/-
Split of the major arc asymptotic in `LeanLab.Song2020.DecompF6019`.

The target integral over the cosine arc is split along four steps: the cubic
integrand is expanded into a finite sum of single-frequency Fourier integrals
over the arc, the nonzero Fourier coefficients in the range fixed by the window
vanish, the zero Fourier coefficient is asserted to equal one (this is the
failing step: the actual value is one half), and the resulting ordered prime
triple count is matched to the main term by the full-interval estimate.
-/
import LeanLab.Song2020.DecompF6019

namespace LeanLab.Song2020.DecompF6019

open LeanLab.Song2020 LeanLab.Song2020.State1562

noncomputable section

/-- LEAF: expansion step. Expand the cube of the finite prime exponential sum
and integrate term by term over the cosine arc times the unit interval, so the
restricted cubic integral is a finite sum of single-frequency Fourier integrals
over that arc. -/
theorem major_arc_cube_expansion_F6019 (n : ℕ) (y : ℝ) :
    (∫ α in majorArcSetF6019 n y ∩ Set.Ioc (0 : ℝ) 1,
        gS n y α ^ 3 * eC (-(n * α))) =
      ∑ p ∈ windowPrimes n y, ∑ q ∈ windowPrimes n y, ∑ r ∈ windowPrimes n y,
        ∫ α in majorArcSetF6019 n y ∩ Set.Ioc (0 : ℝ) 1,
          eC ((((p : ℤ) + (q : ℤ) + (r : ℤ) - (n : ℤ) : ℤ) : ℝ) * α) := by
  sorry

/-- LEAF: nonzero frequency step. For positive n and every integer frequency k
strictly between minus n and n with k nonzero, the Fourier integral of e(k alpha)
over the cosine arc times the unit interval vanishes. -/
theorem major_arc_nonzero_fourier_F6019 (n : ℕ) (hn : 0 < n) (y : ℝ) (k : ℤ)
    (hlo : -(n : ℤ) < k) (hhi : k < (n : ℤ)) (hk : k ≠ 0) :
    (∫ α in majorArcSetF6019 n y ∩ Set.Ioc (0 : ℝ) 1,
      eC ((k : ℝ) * α)) = 0 := by
  sorry

/-- LEAF: zero frequency step. For positive n and every y, the zero-frequency
Fourier integral of the constant function one over the cosine arc times the unit
interval is asserted to be one. This is the point where the cosine arc differs
from the full interval: the actual value is one half. -/
theorem major_arc_zero_fourier_F6019 :
    ∀ n : ℕ, 0 < n → ∀ y : ℝ,
      (∫ α in majorArcSetF6019 n y ∩ Set.Ioc (0 : ℝ) 1,
        eC (((0 : ℤ) : ℝ) * α)) = 1 := by
  sorry

/-- LEAF: prime triple count estimate. The ordered count of prime triples in the
window whose sum is n matches the main term up to a constant times y squared over
the fourth power of log n, uniformly for odd n with n to the 7/8 at most y at most
n over 3. -/
theorem full_interval_triple_count_asymptotic_F6019 :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, Odd n → N₀ ≤ n → ∀ y : ℝ,
      (n : ℝ) ^ ((7 : ℝ) / 8) ≤ y → y ≤ (n : ℝ) / 3 →
      ‖(∑ p ∈ windowPrimes n y, ∑ q ∈ windowPrimes n y, ∑ r ∈ windowPrimes n y,
          if p + q + r = n then (1 : ℂ) else 0) - (mainTerm n y : ℂ)‖ ≤
        C * (y ^ 2 / Real.log n ^ 4) := by
  sorry

/-- Assembly of the exact target from the four leaves. -/
theorem major_arc_asymptotic_F6019_split :
    ∃ A : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, Odd n → N₀ ≤ n → ∀ y : ℝ,
      (n : ℝ) ^ ((7 : ℝ) / 8) ≤ y → y ≤ (n : ℝ) / 3 →
      ‖(∫ α in majorArcSetF6019 n y ∩ Set.Ioc (0 : ℝ) 1,
        gS n y α ^ 3 * eC (-(n * α))) - (mainTerm n y : ℂ)‖ ≤
        A * (y ^ 2 / Real.log n ^ 4) := by
  obtain ⟨C, N₀, hC⟩ := full_interval_triple_count_asymptotic_F6019
  refine ⟨C, N₀, ?_⟩
  intro n hn hnN y hy hy3
  have hnpos : 0 < n := by
    rcases hn with ⟨m, hm⟩
    omega
  have hterm : ∀ p ∈ windowPrimes n y, ∀ q ∈ windowPrimes n y,
      ∀ r ∈ windowPrimes n y,
      (∫ α in majorArcSetF6019 n y ∩ Set.Ioc (0 : ℝ) 1,
        eC ((((p : ℤ) + (q : ℤ) + (r : ℤ) - (n : ℤ) : ℤ) : ℝ) * α)) =
        if p + q + r = n then (1 : ℂ) else 0 := by
    intro p hp q hq r hr
    have hplt : (p : ℝ) < 2 * (n : ℝ) / 3 := by
      have h := (abs_lt.mp (Finset.mem_filter.mp hp).2.2).2
      linarith
    have hqlt : (q : ℝ) < 2 * (n : ℝ) / 3 := by
      have h := (abs_lt.mp (Finset.mem_filter.mp hq).2.2).2
      linarith
    have hrlt : (r : ℝ) < 2 * (n : ℝ) / 3 := by
      have h := (abs_lt.mp (Finset.mem_filter.mp hr).2.2).2
      linarith
    have hsumlt_real : (p : ℝ) + (q : ℝ) + (r : ℝ) < 2 * (n : ℝ) := by
      linarith
    have hsumlt_nat : p + q + r < 2 * n := by
      by_contra hcon
      have hge : 2 * n ≤ p + q + r := by omega
      have hgeR : 2 * (n : ℝ) ≤ (p : ℝ) + (q : ℝ) + (r : ℝ) := by
        exact_mod_cast hge
      linarith
    have hsumlt : (p : ℤ) + (q : ℤ) + (r : ℤ) < 2 * (n : ℤ) := by
      exact_mod_cast hsumlt_nat
    have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.1.two_le
    have hq2 : 2 ≤ q := (Finset.mem_filter.mp hq).2.1.two_le
    have hr2 : 2 ≤ r := (Finset.mem_filter.mp hr).2.1.two_le
    have hsum6 : (6 : ℤ) ≤ (p : ℤ) + (q : ℤ) + (r : ℤ) := by
      have hnat : 6 ≤ p + q + r := by omega
      exact_mod_cast hnat
    have hklo : -((n : ℤ)) < (p : ℤ) + (q : ℤ) + (r : ℤ) - (n : ℤ) := by
      omega
    have hkhi : (p : ℤ) + (q : ℤ) + (r : ℤ) - (n : ℤ) < (n : ℤ) := by
      omega
    by_cases hsum : p + q + r = n
    · have hk0 : (p : ℤ) + (q : ℤ) + (r : ℤ) - (n : ℤ) = 0 := by
        omega
      rw [if_pos hsum, hk0]
      exact major_arc_zero_fourier_F6019 n hnpos y
    · have hkne : (p : ℤ) + (q : ℤ) + (r : ℤ) - (n : ℤ) ≠ 0 := by
        intro h0
        apply hsum
        omega
      rw [if_neg hsum]
      exact major_arc_nonzero_fourier_F6019 n hnpos y _ hklo hkhi hkne
  have hsum_eq :
      (∑ p ∈ windowPrimes n y, ∑ q ∈ windowPrimes n y, ∑ r ∈ windowPrimes n y,
        ∫ α in majorArcSetF6019 n y ∩ Set.Ioc (0 : ℝ) 1,
          eC ((((p : ℤ) + (q : ℤ) + (r : ℤ) - (n : ℤ) : ℤ) : ℝ) * α)) =
      ∑ p ∈ windowPrimes n y, ∑ q ∈ windowPrimes n y, ∑ r ∈ windowPrimes n y,
        if p + q + r = n then (1 : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    refine Finset.sum_congr rfl fun q hq => ?_
    refine Finset.sum_congr rfl fun r hr => ?_
    exact hterm p hp q hq r hr
  rw [major_arc_cube_expansion_F6019 n y, hsum_eq]
  exact hC n hn hnN y hy hy3

end

end LeanLab.Song2020.DecompF6019

#print axioms LeanLab.Song2020.DecompF6019.major_arc_cube_expansion_F6019
#print axioms LeanLab.Song2020.DecompF6019.major_arc_nonzero_fourier_F6019
#print axioms LeanLab.Song2020.DecompF6019.major_arc_zero_fourier_F6019
#print axioms LeanLab.Song2020.DecompF6019.full_interval_triple_count_asymptotic_F6019
#print axioms LeanLab.Song2020.DecompF6019.major_arc_asymptotic_F6019_split
