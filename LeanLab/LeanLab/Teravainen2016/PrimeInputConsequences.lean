import LeanLab.Teravainen2016.RestrictionInputTwins
import LeanLab.Teravainen2016.Statements

open Finset Complex
open scoped Classical
namespace LeanLab.Teravainen2016

/-- The surviving lower bounds in the binary assembly are both forms of
Proposition 3.2, on the dyadic interval and on the shorter interval. -/
theorem binary_of_weighted_primes (h32 : Prop32) (hhalf : Prop32Half) : Theorem11 :=
  theorem11_after_prop21 paper_smooth_cutoff_input h32 hhalf (prop33_of_cross paper_cross_scale_restriction_input)

/-- Proposition 3.2 is the only remaining cited input for Theorem 1.2. -/
theorem ternary_of_weighted_primes (h32 : Prop32) : Theorem12 :=
  theorem12_conditional TernaryTransference.ternary_transference h32 paper_cross_scale_restriction_input

/-- Display 11.1 alone gives the sealed approximation input using the proved cutoff. -/
theorem approximation_of_prime_lower_bound (h11 : type_of% @leaf_lower_bound_11_1) :
    type_of% @paper_dyadic_approximation_input := by
  intro ξ hξ hξ0 κ θ hθ0 hθ1
  intro X
  obtain ⟨C, hC, hB⟩ := h11 ξ hξ hξ0 κ θ hθ0 hθ1
  obtain ⟨A₀, hA₀, hA⟩ := Vinogradov.vinogradov_cutoff C hC
  obtain ⟨δ₀, hδ₀, hN⟩ := hB A₀ hA₀
  obtain ⟨N, hXN, hsum⟩ := hN X
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hXN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
  have hη0 : 0 < (N : ℝ) ^ (-θ) := Real.rpow_pos_of_pos (by linarith) _
  have hη1 : (N : ℝ) ^ (-θ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN1 (by linarith)
  obtain ⟨χ₀, c, h01, hsupp, hc0, hsum_c, hexp, hcη, htail⟩ := hA _ hη0 hη1
  have hlow := hsum χ₀ c h01 hsupp hc0 hsum_c hexp hcη htail
  have hpos : 0 < δ₀ * (N : ℝ) ^ (-θ) * N / Real.log N ^ ((3 : ℝ) / 2) := by
    have hlog : 0 < Real.log N := Real.log_pos hN1
    have : 0 < Real.log N ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlog _
    positivity
  have hne : ∃ p ∈ (Ioc N (2 * N)).filter InP, χ₀ (ξ * p + κ) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    rw [Finset.sum_eq_zero hcon] at hlow
    linarith
  obtain ⟨p, hp, hχ⟩ := hne
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  refine ⟨N, p, le_trans (max_le_max (by norm_num) le_rfl) hXN, hp.1.1.le, hp.1.2, hp.2, ?_⟩
  by_contra hd
  exact hχ (hsupp _ (lt_of_not_ge hd))


/-- Theorem 1.4 from the weighted prime lower bound on page 45. -/
theorem theorem14_of_prime_lower_bound (h11 : type_of% @leaf_lower_bound_11_1) : Theorem14 :=
  theorem14_of_dyadic_input (approximation_of_prime_lower_bound h11)

#print axioms paper_cross_scale_restriction_input
#print axioms binary_of_weighted_primes
#print axioms ternary_of_weighted_primes
#print axioms approximation_of_prime_lower_bound
#print axioms theorem14_of_prime_lower_bound
end LeanLab.Teravainen2016
