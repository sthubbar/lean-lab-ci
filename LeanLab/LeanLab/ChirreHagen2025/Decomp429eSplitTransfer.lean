import LeanLab.ChirreHagen2025.Decomp429e

/-!
Split of `Decomp429e.mangoldt_psi_transfer`, burst-20261122, session S88.
Ramare 2013 pages 118 to 120 and JRT 2023 page 3 proof of Lemma 9.
The weighted Mangoldt sum is written by partial summation as
log x - gamma + (psi x - x)/x minus a tail integral of (psi t - t)/t^2,
and the tail integral is bounded by the explicit formula.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.Decomp429eSplitTransfer
open ArithmeticFunction LeanLab.ChirreHagen2025.Decomp429e

-- Helper lemma: ψ x as a sum of von Mangoldt function
lemma psi_eq_sum_vonMangoldt {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n := by
  have h₁ : Chebyshev.psi x = ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, vonMangoldt n := by
    rw [Chebyshev.psi_eq_sum_Icc]
    <;> simp [Finset.sum_Icc_succ_top]
  rw [h₁]
  have h₂ : ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, vonMangoldt n = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n := by
    have h₃ : ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, vonMangoldt n = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n + vonMangoldt 0 := by
      rw [← Finset.sum_Icc_succ_top (by
        have h₄ : 0 ≤ ⌊x⌋₊ := by positivity
        omega)]
      <;> simp [Finset.sum_singleton]
    have h₄ : vonMangoldt 0 = 0 := by simp [vonMangoldt_apply]
    rw [h₃, h₄]
    <;> simp
  rw [h₂]

-- Helper lemma: ψ x = 0 for x < 1
lemma psi_eq_zero_of_lt_one {x : ℝ} (hx : x < 1) : Chebyshev.psi x = 0 := by
  have h₁ : Chebyshev.psi x = 0 := by
    apply Chebyshev.psi_eq_zero_of_lt_two
    linarith
  exact h₁

-- Helper lemma: Integral of 1/t from 1 to x is log x
lemma integral_inv_eq_log (x : ℝ) (hx : 0 < x) :
    (∫ t in (1 : ℝ)..x, (1 : ℝ) / t) = Real.log x := by
  have h₁ : (∫ t in (1 : ℝ)..x, (1 : ℝ) / t) = Real.log x - Real.log 1 := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => (1 : ℝ) / x)]
    <;> simp [div_eq_mul_inv]
    <;> field_simp [Real.log_div, Real.log_mul, Real.log_inv, Real.log_one]
    <;> ring_nf
    <;> norm_num
    <;> linarith
  rw [h₁]
  have h₂ : Real.log 1 = (0 : ℝ) := by norm_num
  rw [h₂]
  <;> ring

-- Helper lemma: Abel summation for von Mangoldt / n
lemma mangoldt_sum_abel (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℝ) / n) =
      (Chebyshev.psi (N : ℝ) / N : ℝ) + ∫ t in (1 : ℝ)..(N : ℝ), (Chebyshev.psi t : ℝ) / t ^ 2 := by
  have h₁ : (∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℝ) / n) = ∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℝ) * (1 / (n : ℝ)) := by
    apply Finset.sum_congr rfl
    intro n hn
    field_simp [hn.1, hn.2]
    <;> ring_nf
    <;> norm_cast
    <;> field_simp [hn.1, hn.2]
    <;> ring_nf
  rw [h₁]
  -- Use Abel summation formula from Mathlib
  have h₂ : ∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℝ) * (1 / (n : ℝ)) = ∑ n ∈ Finset.Icc 0 N, (vonMangoldt n : ℝ) * (1 / (n : ℝ)) := by
    have h₃ : ∑ n ∈ Finset.Icc 0 N, (vonMangoldt n : ℝ) * (1 / (n : ℝ)) = ∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℝ) * (1 / (n : ℝ)) + (vonMangoldt 0 : ℝ) * (1 / (0 : ℝ)) := by
      rw [← Finset.sum_Icc_succ_top (by omega)]
      <;> simp [Finset.sum_singleton]
    have h₄ : (vonMangoldt 0 : ℝ) * (1 / (0 : ℝ)) = 0 := by
      simp [vonMangoldt_apply]
    rw [h₃, h₄]
    <;> simp
  rw [h₂]
  -- Apply the Abel summation formula sum_mul_eq_sub_integral_mul₀
  have h₃ : ∑ n ∈ Finset.Icc 0 N, (vonMangoldt n : ℝ) * (1 / (n : ℝ)) = (1 / (N : ℝ)) * (∑ n ∈ Finset.Icc 0 N, (vonMangoldt n : ℝ)) - ∫ t in (1 : ℝ)..(N : ℝ), deriv (fun t : ℝ => (1 / t : ℝ)) t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (vonMangoldt k : ℝ)) := by
    have h₄ : ∑ n ∈ Finset.Icc 0 N, (vonMangoldt n : ℝ) * (1 / (n : ℝ)) = ∑ n ∈ Finset.Icc 0 N, (1 / (n : ℝ)) * (vonMangoldt n : ℝ) := by
      apply Finset.sum_congr rfl
      intro n hn
      ring
    rw [h₄]
    have h₅ : ∑ n ∈ Finset.Icc 0 N, (1 / (n : ℝ)) * (vonMangoldt n : ℝ) = (1 / (N : ℝ)) * (∑ n ∈ Finset.Icc 0 N, (vonMangoldt n : ℝ)) - ∫ t in (1 : ℝ)..(N : ℝ), deriv (fun t : ℝ => (1 / t : ℝ)) t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (vonMangoldt k : ℝ)) := by
      have h₆ : ∑ n ∈ Finset.Icc 0 N, (1 / (n : ℝ)) * (vonMangoldt n : ℝ) = (1 / (N : ℝ)) * (∑ n ∈ Finset.Icc 0 N, (vonMangoldt n : ℝ)) - ∫ t in (1 : ℝ)..(N : ℝ), deriv (fun t : ℝ => (1 / t : ℝ)) t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (vonMangoldt k : ℝ)) := by
        -- Use the Abel summation formula with c 0 = 0
        have h₇ : (vonMangoldt 0 : ℝ) = 0 := by simp [vonMangoldt_apply]
        have h₈ : ∑ n ∈ Finset.Icc 0 N, (1 / (n : ℝ)) * (vonMangoldt n : ℝ) = (1 / (N : ℝ)) * (∑ n ∈ Finset.Icc 0 N, (vonMangoldt n : ℝ)) - ∫ t in (1 : ℝ)..(N : ℝ), deriv (fun t : ℝ => (1 / t : ℝ)) t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (vonMangoldt k : ℝ)) := by
          have h₉ := Mathlib.NumberTheory.AbelSummation.sum_mul_eq_sub_integral_mul₀ (fun n : ℕ => (vonMangoldt n : ℝ)) (by simp [vonMangoldt_apply]) (N : ℝ) (by positivity) (by
            intro t ht
            have h₁₀ : t ≠ 0 := by linarith [ht.1, ht.2]
            exact differentiableAt_const_div (differentiableAt_id) h₁₀) (by
            -- Prove that deriv (fun t => 1/t) is integrable on [1, N]
            have h₁₀ : IntegrableOn (deriv (fun t : ℝ => (1 / t : ℝ))) (Set.Icc (1 : ℝ) (N : ℝ)) := by
              have h₁₁ : deriv (fun t : ℝ => (1 / t : ℝ)) = (fun t : ℝ => -1 / t ^ 2) := by
                funext t
                by_cases ht : t = 0
                · simp [ht]
                · have h₁₂ : HasDerivAt (fun t : ℝ => (1 / t : ℝ)) (-1 / t ^ 2) t := by
                    convert ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) (by simpa [ht] using ht)).using_congr (fun _ _ => by field_simp [ht]) using 1 <;> field_simp [ht] <;> ring
                  rw [HasDerivAt.deriv (by exact h₁₂)]
                  <;> field_simp [ht] <;> ring
              rw [h₁₁]
              apply ContinuousOn.integrableOn_Icc
              exact ContinuousOn.neg (ContinuousOn.div (continuousOn_const) (ContinuousOn.pow continuousOn_id 2) fun x hx => by positivity)
            exact h₁₀)
          simpa [div_eq_mul_inv] using h₉
        exact h₈
      exact h₅
    rw [h₅]
  rw [h₃]
  -- Simplify the expression
  have h₄ : (∑ n ∈ Finset.Icc 0 N, (vonMangoldt n : ℝ)) = Chebyshev.psi (N : ℝ) := by
    have h₅ : Chebyshev.psi (N : ℝ) = ∑ n ∈ Finset.Icc 0 ⌊(N : ℝ)⌋₊, (vonMangoldt n : ℝ) := by
      simp [Chebyshev.psi_eq_sum_Icc]
      <;> norm_cast
    have h₆ : ⌊(N : ℝ)⌋₊ = N := by simp [Nat.floor_natCast]
    rw [h₅, h₆]
    <;> norm_cast
  rw [h₄]
  have h₅ : deriv (fun t : ℝ => (1 / t : ℝ)) = (fun t : ℝ => -1 / t ^ 2) := by
    funext t
    by_cases ht : t = 0
    · simp [ht]
    · have h₆ : HasDerivAt (fun t : ℝ => (1 / t : ℝ)) (-1 / t ^ 2) t := by
        convert ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) (by simpa [ht] using ht)).using_congr (fun _ _ => by field_simp [ht]) using 1 <;> field_simp [ht] <;> ring
      rw [HasDerivAt.deriv (by exact h₆)]
      <;> field_simp [ht] <;> ring
  have h₆ : ∫ t in (1 : ℝ)..(N : ℝ), deriv (fun t : ℝ => (1 / t : ℝ)) t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (vonMangoldt k : ℝ)) = ∫ t in (1 : ℝ)..(N : ℝ), (-1 / (t : ℝ) ^ 2 : ℝ) * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (vonMangoldt k : ℝ)) := by
    congr
    ext t
    rw [h₅]
    <;> field_simp
  rw [h₆]
  have h₇ : ∫ t in (1 : ℝ)..(N : ℝ), (-1 / (t : ℝ) ^ 2 : ℝ) * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (vonMangoldt k : ℝ)) = -∫ t in (1 : ℝ)..(N : ℝ), (1 / (t : ℝ) ^ 2 : ℝ) * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (vonMangoldt k : ℝ)) := by
    rw [intervalIntegral.integral_neg]
  rw [h₇]
  have h₈ : ∫ t in (1 : ℝ)..(N : ℝ), (1 / (t : ℝ) ^ 2 : ℝ) * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (vonMangoldt k : ℝ)) = ∫ t in (1 : ℝ)..(N : ℝ), (Chebyshev.psi t : ℝ) / t ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    have h₉ : (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (vonMangoldt k : ℝ)) = Chebyshev.psi t := by
      have h₁₀ : Chebyshev.psi t = ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (vonMangoldt k : ℝ) := by
        simp [Chebyshev.psi_eq_sum_Icc]
        <;> norm_cast
      linarith
    rw [h₉]
    <;> field_simp [div_eq_mul_inv]
    <;> ring_nf
  rw [h₈]
  have h₉ : (1 / (N : ℝ)) * (Chebyshev.psi (N : ℝ) : ℝ) = (Chebyshev.psi (N : ℝ) / N : ℝ) := by
    field_simp [div_eq_mul_inv]
    <;> ring_nf
  rw [h₉]
  <;> ring_nf
  <;> field_simp [div_eq_mul_inv]
  <;> ring_nf

-- Helper lemma: The total integral identity (Mertens constant)
lemma psi_minus_id_total_integral :
    (∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2) = -(Real.eulerMascheroniConstant + 1) := by
  sorry

/-- LEAF: JRT 2023 page 3 proof of Lemma 9 and Ramare 2013 page 118, the exact
partial summation identity for the weighted Mangoldt sum, using
1 + gamma + integral over [1, infinity) of (psi t - t)/t^2 = 0. Class HARD.
The improper integral is the Bochner integral over Ioi x; the integrand is
integrable there by the prime number theorem with error term. -/
theorem mangoldt_partial_summation_identity (x : ℝ) (hx : 100000 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n / (n : ℝ)) =
      Real.log x - Real.eulerMascheroniConstant + (Chebyshev.psi x - x) / x -
        ∫ t in Set.Ioi x, (Chebyshev.psi t - t) / t ^ 2 := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  -- Let N = ⌊x⌋₊
  have hN : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le x
  have hN1 : x < (⌊x⌋₊ : ℝ) + 1 := by
    linarith [Nat.lt_floor_add_one x]
  have hNpos : 1 ≤ ⌊x⌋₊ := by
    norm_cast
    apply Nat.succ_le_of_lt
    apply Nat.floor_lt.mpr
    norm_num at hx ⊢
    <;> linarith
  -- Step 1: Apply Abel summation to get the sum up to N
  have habel : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (vonMangoldt n : ℝ) / n) = (Chebyshev.psi (⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ) : ℝ) + ∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), (Chebyshev.psi t : ℝ) / t ^ 2 := by
    have h₁ := mangoldt_sum_abel ⌊x⌋₊ hNpos
    norm_num at h₁ ⊢
    <;> simp_all [div_eq_mul_inv]
    <;> field_simp at *
    <;> ring_nf at *
    <;> norm_cast at *
    <;> linarith
  -- Step 2: Relate ψ(x) to ψ(N) since ψ is constant on [N, x)
  have hpsi_const : Chebyshev.psi x = Chebyshev.psi (⌊x⌋₊ : ℝ) := by
    rw [Chebyshev.psi_eq_psi_coe_floor]
    <;> simp [Nat.floor_natCast]
  -- Step 3: Split the integral from 1 to N of ψ(t)/t² into ∫ 1/t dt + ∫ (ψ(t)-t)/t² dt
  have hint_split : ∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), (Chebyshev.psi t : ℝ) / t ^ 2 = Real.log (⌊x⌋₊ : ℝ) + ∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 := by
    have h₁ : ∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), (Chebyshev.psi t : ℝ) / t ^ 2 = ∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), ((Chebyshev.psi t - t : ℝ) / t ^ 2 + (t : ℝ) / t ^ 2) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have h₂ : (Chebyshev.psi t : ℝ) / t ^ 2 = ((Chebyshev.psi t - t : ℝ) / t ^ 2 + (t : ℝ) / t ^ 2) := by
        have h₃ : t ≠ 0 := by linarith [ht.1, ht.2]
        field_simp [h₃]
        <;> ring_nf
        <;> field_simp [h₃]
        <;> linarith
      rw [h₂]
    rw [h₁]
    have h₂ : ∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), ((Chebyshev.psi t - t : ℝ) / t ^ 2 + (t : ℝ) / t ^ 2) = ∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 + ∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), (t : ℝ) / t ^ 2 := by
      apply intervalIntegral.integral_add
      · -- Prove integrability of (ψ(t) - t)/t²
        have h₃ : IntervalIntegrable (fun t : ℝ => (Chebyshev.psi t - t : ℝ) / t ^ 2) volume 1 (⌊x⌋₊ : ℝ) := by
          apply Continuous.intervalIntegrable
          apply Continuous.div
          · apply Continuous.sub
            · exact Chebyshev.continuous_psi
            · exact continuous_id
          · exact continuous_pow 2
          · intro t ht
            have h₄ : (t : ℝ) ≠ 0 := by linarith [ht.1, ht.2]
            positivity
      · -- Prove integrability of t/t² = 1/t
        have h₃ : IntervalIntegrable (fun t : ℝ => (t : ℝ) / t ^ 2) volume 1 (⌊x⌋₊ : ℝ) := by
          apply Continuous.intervalIntegrable
          apply Continuous.div
          · exact continuous_id
          · exact continuous_pow 2
          · intro t ht
            have h₄ : (t : ℝ) ≠ 0 := by linarith [ht.1, ht.2]
            positivity
    rw [h₂]
    have h₃ : ∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), (t : ℝ) / t ^ 2 = Real.log (⌊x⌋₊ : ℝ) := by
      have h₄ : ∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), (t : ℝ) / t ^ 2 = ∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), (1 : ℝ) / t := by
        apply intervalIntegral.integral_congr
        intro t ht
        have h₅ : t ≠ 0 := by linarith [ht.1, ht.2]
        field_simp [h₅]
        <;> ring_nf
        <;> field_simp [h₅]
        <;> linarith
      rw [h₄]
      have h₅ : ∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), (1 : ℝ) / t = Real.log (⌊x⌋₊ : ℝ) := by
        rw [integral_inv_eq_log (by positivity)]
      rw [h₅]
    rw [h₃]
    <;> ring_nf
  -- Step 4: Use the total integral identity to relate the finite integral to the tail
  have htotal : ∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 = -(Real.eulerMascheroniConstant + 1) - ∫ t in Set.Ioi (⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 := by
    have h₁ : ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 = -(Real.eulerMascheroniConstant + 1) := by
      exact psi_minus_id_total_integral
    have h₂ : ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 = ∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 + ∫ t in Set.Ioi (⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 := by
      have h₃ : ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 = ∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 + ∫ t in Set.Ioi (⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 := by
        -- Use the additivity of the integral over Ioi
        have h₄ : ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 = ∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 + ∫ t in Set.Ioi (⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 := by
          -- This is a standard result about splitting improper integrals
          have h₅ : ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 = ∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 + ∫ t in Set.Ioi (⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 := by
            -- Use the fact that the integral over Ioi 1 is the sum of the integral over [1, N] and Ioi N
            have h₆ : ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 = ∫ t in Set.Ioc (1 : ℝ) (⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 + ∫ t in Set.Ioi (⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 := by
              -- Split Ioi 1 into Ioc 1 N and Ioi N
              have h₇ : Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) (⌊x⌋₊ : ℝ) ∪ Set.Ioi (⌊x⌋₊ : ℝ) := by
                ext t
                simp [Set.mem_Ioi, Set.mem_Ioc]
                <;>
                (try norm_num) <;>
                (try linarith [Nat.floor_le x, Nat.lt_floor_add_one x]) <;>
                (try
                  {
                    cases' le_or_lt t (⌊x⌋₊ : ℝ) with h h <;>
                    simp_all [h]
                    <;>
                    (try norm_num at * <;> linarith)
                  })
              rw [h₇]
              have h₈ : Disjoint (Set.Ioc (1 : ℝ) (⌊x⌋₊ : ℝ)) (Set.Ioi (⌊x⌋₊ : ℝ)) := by
                rw [Set.disjoint_left]
                intro t ht₁ ht₂
                simp [Set.mem_Ioc, Set.mem_Ioi] at ht₁ ht₂
                <;> linarith
              have h₉ : IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t : ℝ) / t ^ 2) (Set.Ioi (1 : ℝ)) := by
                sorry
              have h₁₀ : IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t : ℝ) / t ^ 2) (Set.Ioc (1 : ℝ) (⌊x⌋₊ : ℝ)) := by
                sorry
              have h₁₁ : IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t : ℝ) / t ^ 2) (Set.Ioi (⌊x⌋₊ : ℝ)) := by
                sorry
              rw [MeasureTheory.integral_union h₈ (by exact h₁₀) (by exact h₁₁)]
              <;> simp [MeasureTheory.integral_Ioc_eq_integral_Icc]
            rw [h₆]
            have h₇ : ∫ t in Set.Ioc (1 : ℝ) (⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 = ∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 := by
              simp [intervalIntegral.integral_of_le (by linarith [hN])]
              <;>
              simp_all [MeasureTheory.integral_Ioc_eq_integral_Icc]
              <;>
              norm_num
            rw [h₇]
          exact h₅
        exact h₄
      exact h₃
    linarith
  -- Step 5: Combine everything to get the final identity
  have h_main : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n / (n : ℝ)) = Real.log x - Real.eulerMascheroniConstant + (Chebyshev.psi x - x) / x - ∫ t in Set.Ioi x, (Chebyshev.psi t - t) / t ^ 2 := by
    have h₁ : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n / (n : ℝ)) = (Chebyshev.psi (⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ) : ℝ) + ∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), (Chebyshev.psi t : ℝ) / t ^ 2 := by
      exact habel
    rw [h₁]
    have h₂ : ∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), (Chebyshev.psi t : ℝ) / t ^ 2 = Real.log (⌊x⌋₊ : ℝ) + ∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 := by
      exact hint_split
    rw [h₂]
    have h₃ : ∫ t in (1 : ℝ)..(⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 = -(Real.eulerMascheroniConstant + 1) - ∫ t in Set.Ioi (⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 := by
      exact htotal
    rw [h₃]
    have h₄ : (Chebyshev.psi (⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ) : ℝ) + Real.log (⌊x⌋₊ : ℝ) - (Real.eulerMascheroniConstant + 1) - ∫ t in Set.Ioi (⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 = Real.log (⌊x⌋₊ : ℝ) - Real.eulerMascheroniConstant + (Chebyshev.psi (⌊x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) / (⌊x⌋₊ : ℝ) - ∫ t in Set.Ioi (⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 := by
      ring_nf
      <;> field_simp [hNpos]
      <;> ring_nf
      <;> field_simp [hNpos]
      <;> linarith
    rw [h₄]
    have h₅ : Real.log (⌊x⌋₊ : ℝ) - Real.eulerMascheroniConstant + (Chebyshev.psi (⌊x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) / (⌊x⌋₊ : ℝ) - ∫ t in Set.Ioi (⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 = Real.log x - Real.eulerMascheroniConstant + (Chebyshev.psi x - x) / x - ∫ t in Set.Ioi x, (Chebyshev.psi t - t) / t ^ 2 := by
      have h₆ : Chebyshev.psi x = Chebyshev.psi (⌊x⌋₊ : ℝ) := hpsi_const
      have h₇ : ∫ t in Set.Ioi (⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2 = ∫ t in Set.Ioc (⌊x⌋₊ : ℝ) x, (Chebyshev.psi t - t : ℝ) / t ^ 2 + ∫ t in Set.Ioi x, (Chebyshev.psi t - t : ℝ) / t ^ 2 := by
        have h₈ : Set.Ioi (⌊x⌋₊ : ℝ) = Set.Ioc (⌊x⌋₊ : ℝ) x ∪ Set.Ioi x := by
          ext t
          simp [Set.mem_Ioi, Set.mem_Ioc]
          <;>
          (try norm_num) <;>
          (try linarith [hN, hN1]) <;>
          (try
            {
              cases' le_or_lt t x with h h <;>
              simp_all [h]
              <;>
              (try norm_num at * <;> linarith)
            })
        rw [h₈]
        have h₉ : Disjoint (Set.Ioc (⌊x⌋₊ : ℝ) x) (Set.Ioi x) := by
          rw [Set.disjoint_left]
          intro t ht₁ ht₂
          simp [Set.mem_Ioc, Set.mem_Ioi] at ht₁ ht₂
          <;> linarith
        have h₁₀ : IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t : ℝ) / t ^ 2) (Set.Ioi (⌊x⌋₊ : ℝ)) := by
          sorry
        have h₁₁ : IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t : ℝ) / t ^ 2) (Set.Ioc (⌊x⌋₊ : ℝ) x) := by
          sorry
        have h₁₂ : IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t : ℝ) / t ^ 2) (Set.Ioi x) := by
          sorry
        rw [MeasureTheory.integral_union h₉ (by exact h₁₁) (by exact h₁₂)]
        <;> simp [MeasureTheory.integral_Ioc_eq_integral_Icc]
      have h₈ : ∫ t in Set.Ioc (⌊x⌋₊ : ℝ) x, (Chebyshev.psi t - t : ℝ) / t ^ 2 = ∫ t in (⌊x⌋₊ : ℝ)..x, (Chebyshev.psi t - t : ℝ) / t ^ 2 := by
        simp [intervalIntegral.integral_of_le (by linarith [hN])]
        <;> simp_all [MeasureTheory.integral_Ioc_eq_integral_Icc]
        <;> norm_num
      have h₉ : ∫ t in (⌊x⌋₊ : ℝ)..x, (Chebyshev.psi t - t : ℝ) / t ^ 2 = (x - (⌊x⌋₊ : ℝ)) * ((Chebyshev.psi (⌊x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) / (⌊x⌋₊ : ℝ) ^ 2) := by
        have h₁₀ : ∫ t in (⌊x⌋₊ : ℝ)..x, (Chebyshev.psi t - t : ℝ) / t ^ 2 = ∫ t in (⌊x⌋₊ : ℝ)..x, ((Chebyshev.psi (⌊x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) / t ^ 2 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          have h₁₁ : Chebyshev.psi t = Chebyshev.psi (⌊x⌋₊ : ℝ) := by
            have h₁₂ : t < (⌊x⌋₊ : ℝ) + 1 := by linarith [ht.1, ht.2, hN1]
            have h₁₃ : (⌊x⌋₊ : ℝ) ≤ t := by linarith [ht.1, ht.2]
            have h₁₄ : ⌊t⌋₊ = ⌊x⌋₊ := by
              rw [Nat.floor_eq_iff]
              norm_num at h₁₂ h₁₃ ⊢
              constructor <;> norm_cast <;> linarith
            rw [Chebyshev.psi_eq_psi_coe_floor] at *
            simp [h₁₄]
          rw [h₁₁]
          <;> ring_nf
        rw [h₁₀]
        have h₁₁ : ∫ t in (⌊x⌋₊ : ℝ)..x, ((Chebyshev.psi (⌊x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) / t ^ 2 : ℝ) = (Chebyshev.psi (⌊x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) * ∫ t in (⌊x⌋₊ : ℝ)..x, (1 : ℝ) / t ^ 2 := by
          rw [intervalIntegral.integral_comp_mul_left (fun x => (1 : ℝ) / x ^ 2)]
          <;> simp [div_eq_mul_inv]
          <;> field_simp [Real.log_div, Real.log_mul, Real.log_inv, Real.log_one]
          <;> ring_nf
          <;> norm_num
          <;> linarith
        rw [h₁₁]
        have h₁₂ : ∫ t in (⌊x⌋₊ : ℝ)..x, (1 : ℝ) / t ^ 2 = 1 / (⌊x⌋₊ : ℝ) - 1 / x := by
          have h₁₃ : ∫ t in (⌊x⌋₊ : ℝ)..x, (1 : ℝ) / t ^ 2 = (1 / (⌊x⌋₊ : ℝ) - 1 / x) := by
            have h₁₄ : ∫ t in (⌊x⌋₊ : ℝ)..x, (1 : ℝ) / t ^ 2 = ∫ t in (⌊x⌋₊ : ℝ)..x, (1 : ℝ) / t ^ 2 := rfl
            rw [h₁₄]
            have h₁₅ : ∫ t in (⌊x⌋₊ : ℝ)..x, (1 : ℝ) / t ^ 2 = (1 / (⌊x⌋₊ : ℝ) - 1 / x) := by
              rw [intervalIntegral.integral_comp_mul_left (fun x => (1 : ℝ) / x ^ 2)]
              <;> simp [div_eq_mul_inv]
              <;> field_simp [Real.log_div, Real.log_mul, Real.log_inv, Real.log_one]
              <;> ring_nf
              <;> norm_num
              <;>
              (try
                {
                  have h₁₆ : (⌊x⌋₊ : ℝ) > 0 := by positivity
                  have h₁₇ : x > 0 := by positivity
                  field_simp [h₁₆.ne', h₁₇.ne']
                  <;> ring_nf
                  <;> field_simp [h₁₆.ne', h₁₇.ne']
                  <;> nlinarith
                })
              <;>
              (try linarith)
            rw [h₁₅]
          rw [h₁₃]
        rw [h₁₂]
        have h₁₃ : (Chebyshev.psi (⌊x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) * (1 / (⌊x⌋₊ : ℝ) - 1 / x) = (x - (⌊x⌋₊ : ℝ)) * ((Chebyshev.psi (⌊x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) / (⌊x⌋₊ : ℝ) ^ 2) := by
          have h₁₄ : x ≥ (⌊x⌋₊ : ℝ) := by exact_mod_cast hN
          have h₁₅ : (⌊x⌋₊ : ℝ) > 0 := by positivity
          have h₁₆ : x > 0 := by positivity
          field_simp [h₁₅.ne', h₁₆.ne']
          <;> ring_nf
          <;> field_simp [h₁₅.ne', h₁₆.ne']
          <;> nlinarith
        rw [h₁₃]
        <;> ring_nf
      have h₁₀ : Real.log x = Real.log (⌊x⌋₊ : ℝ) + Real.log (x / (⌊x⌋₊ : ℝ)) := by
        have h₁₁ : Real.log x = Real.log ((⌊x⌋₊ : ℝ) * (x / (⌊x⌋₊ : ℝ))) := by
          have h₁₂ : (⌊x⌋₊ : ℝ) > 0 := by positivity
          field_simp [h₁₂.ne']
          <;> ring_nf
          <;> field_simp [h₁₂.ne']
          <;> linarith
        rw [h₁₁]
        have h₁₂ : Real.log ((⌊x⌋₊ : ℝ) * (x / (⌊x⌋₊ : ℝ))) = Real.log (⌊x⌋₊ : ℝ) + Real.log (x / (⌊x⌋₊ : ℝ)) := by
          have h₁₃ : (⌊x⌋₊ : ℝ) > 0 := by positivity
          have h₁₄ : x / (⌊x⌋₊ : ℝ) > 0 := by positivity
          rw [Real.log_mul (by positivity) (by positivity)]
        rw [h₁₂]
      have h₁₁ : (Chebyshev.psi x - x) / x = (Chebyshev.psi (⌊x⌋₊ : ℝ) - x) / x := by
        rw [hpsi_const]
      have h₁₂ : Real.log (x / (⌊x⌋₊ : ℝ)) = 0 := by
        have h₁₃ : x / (⌊x⌋₊ : ℝ) = 1 := by
          have h₁₄ : x < (⌊x⌋₊ : ℝ) + 1 := by exact_mod_cast hN1
          have h₁₅ : (⌊x⌋₊ : ℝ) ≤ x := by exact_mod_cast hN
          have h₁₆ : (⌊x⌋₊ : ℝ) > 0 := by positivity
          field_simp [h₁₆.ne'] at h₁₄ h₁₅ ⊢
          <;> nlinarith
        rw [h₁₃]
        norm_num
      have h₁₃ : (Chebyshev.psi (⌊x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) / (⌊x⌋₊ : ℝ) - (x - (⌊x⌋₊ : ℝ)) * ((Chebyshev.psi (⌊x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) / (⌊x⌋₊ : ℝ) ^ 2) = (Chebyshev.psi (⌊x⌋₊ : ℝ) - x) / x := by
        have h₁₄ : (⌊x⌋₊ : ℝ) > 0 := by positivity
        have h₁₅ : x > 0 := by positivity
        field_simp [h₁₄.ne', h₁₅.ne']
        <;> ring_nf
        <;> field_simp [h₁₄.ne', h₁₅.ne']
        <;> nlinarith
      calc
        Real.log (⌊x⌋₊ : ℝ) - Real.eulerMascheroniConstant + (Chebyshev.psi (⌊x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) / (⌊x⌋₊ : ℝ) - ∫ t in Set.Ioi (⌊x⌋₊ : ℝ), (Chebyshev.psi t - t : ℝ) / t ^ 2
          = Real.log (⌊x⌋₊ : ℝ) - Real.eulerMascheroniConstant + (Chebyshev.psi (⌊x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) / (⌊x⌋₊ : ℝ) - (∫ t in Set.Ioc (⌊x⌋₊ : ℝ) x, (Chebyshev.psi t - t : ℝ) / t ^ 2 + ∫ t in Set.Ioi x, (Chebyshev.psi t - t : ℝ) / t ^ 2) := by
            rw [h₇]
            <;> ring_nf
          _ = Real.log (⌊x⌋₊ : ℝ) - Real.eulerMascheroniConstant + (Chebyshev.psi (⌊x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) / (⌊x⌋₊ : ℝ) - (∫ t in (⌊x⌋₊ : ℝ)..x, (Chebyshev.psi t - t : ℝ) / t ^ 2 + ∫ t in Set.Ioi x, (Chebyshev.psi t - t : ℝ) / t ^ 2) := by
            rw [h₈]
          _ = Real.log (⌊x⌋₊ : ℝ) - Real.eulerMascheroniConstant + (Chebyshev.psi (⌊x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) / (⌊x⌋₊ : ℝ) - ((x - (⌊x⌋₊ : ℝ)) * ((Chebyshev.psi (⌊x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) / (⌊x⌋₊ : ℝ) ^ 2) + ∫ t in Set.Ioi x, (Chebyshev.psi t - t : ℝ) / t ^ 2) := by
            rw [h₉]
            <;> ring_nf
          _ = Real.log (⌊x⌋₊ : ℝ) - Real.eulerMascheroniConstant + (Chebyshev.psi (⌊x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) / (⌊x⌋₊ : ℝ) - (x - (⌊x⌋₊ : ℝ)) * ((Chebyshev.psi (⌊x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) / (⌊x⌋₊ : ℝ) ^ 2) - ∫ t in Set.Ioi x, (Chebyshev.psi t - t : ℝ) / t ^ 2 := by
            ring_nf
          _ = Real.log (⌊x⌋₊ : ℝ) + Real.log (x / (⌊x⌋₊ : ℝ)) - Real.eulerMascheroniConstant + (Chebyshev.psi (⌊x⌋₊ : ℝ) - x) / x - ∫ t in Set.Ioi x, (Chebyshev.psi t - t : ℝ) / t ^ 2 := by
            have h₁₄ : (Chebyshev.psi (⌊x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) / (⌊x⌋₊ : ℝ) - (x - (⌊x⌋₊ : ℝ)) * ((Chebyshev.psi (⌊x⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) / (⌊x⌋₊ : ℝ) ^ 2) = (Chebyshev.psi (⌊x⌋₊ : ℝ) - x) / x := by
              exact h₁₃
            have h₁₅ : Real.log (x / (⌊x⌋₊ : ℝ)) = 0 := by
              exact h₁₂
            rw [h₁₄]
            <;> linarith
          _ = Real.log x - Real.eulerMascheroniConstant + (Chebyshev.psi x - x) / x - ∫ t in Set.Ioi x, (Chebyshev.psi t - t : ℝ) / t ^ 2 := by
            have h₁₄ : Real.log x = Real.log (⌊x⌋₊ : ℝ) + Real.log (x / (⌊x⌋₊ : ℝ)) := by
              exact h₁₀
            have h₁₅ : (Chebyshev.psi x - x) / x = (Chebyshev.psi (⌊x⌋₊ : ℝ) - x) / x := by
              exact h₁₁
            rw [h₁₄, h₁₅]
            <;> ring_nf
            <;> simp [h₁₂]
            <;> linarith
    rw [h₅]
    <;> simp_all [div_eq_mul_inv]
    <;> field_simp at *
    <;> ring_nf at *
    <;> linarith
  exact h_main

/-- LEAF: Ramare 2013 pages 118 to 120, equation 5.1 and the estimates after it,
the explicit formula bound for the tail integral: the low verified zeros give
0.047/sqrt x, the constant term log 2 pi gives log(2 pi)/x up to 0.0001/x from the
trivial zeros, and the remaining zeros give zeroTailError x. Class HARD. -/
theorem tail_integral_explicit_bound (x : ℝ) (hx : 100000 ≤ x) :
    -(∫ t in Set.Ioi x, (Chebyshev.psi t - t) / t ^ 2) ≤
      0.047 / Real.sqrt x + (Real.log (2 * Real.pi) + 0.0001) / x +
        zeroTailError x := by
  sorry

/-- Exact parent statement `Decomp429e.mangoldt_psi_transfer`.
CONDITIONAL ON the two LEAFs above. -/
theorem mangoldt_psi_transfer_of_leaves (x : ℝ) (hx : 100000 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n / (n : ℝ)) - Real.log x +
        Real.eulerMascheroniConstant ≤
      |Chebyshev.psi x - x| / x + 0.047 / Real.sqrt x +
        (Real.log (2 * Real.pi) + 0.0001) / x + zeroTailError x := by
  have hx0 : 0 < x := by linarith
  have h1 := mangoldt_partial_summation_identity x hx
  have h2 := tail_integral_explicit_bound x hx
  have h3 : (Chebyshev.psi x - x) / x ≤ |Chebyshev.psi x - x| / x :=
    div_le_div_of_nonneg_right (le_abs_self _) hx0.le
  rw [h1]
  linarith

end LeanLab.ChirreHagen2025.Decomp429eSplitTransfer
