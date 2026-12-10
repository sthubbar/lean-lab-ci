import LeanLab.ExceptionalSet.Feed1122p4_S133_completion_base

/-!
Split of `leaf_theorem2_twisted_S133base` of
`LeanLab.ExceptionalSet.Feed1122p4_S133_completion_base`, the twisted block exponential sum
over `(N/2, N]` with phase `α F(n) + β n`, for `1 < γ < 3/2`.

The argument has three estimates, each strictly smaller than the target.

* For large `N` and `0 ≤ α` the twisted sum obeys the exponential decay bound; this is the
  deep analytic half, left open as one leaf.
* Conjugating the phase maps `α < 0` to `-α > 0` without changing the norm, so the large
  length leaf only needs the nonnegative case.
* For `N` below the threshold the sum has at most `N` terms of norm 1, and that length is
  absorbed into the constant because the decay exponent is bounded above on the finite
  range.

The assembly takes the threshold `max N₀ 1`, the constant `max A₁ exp(κ' (log N₁)^(3-2γ))`,
and splits on the sign of `α`. AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Decomp553b

open Real Finset
open LeanLab.ExceptionalSet.U1539 (nu calE majorArcs eC eC_neg norm_eC)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)

/-- LEAF. Length of the sum over the integers strictly above `N / 2` and at most `N`.
There are at most `N` such integers and each summand has norm 1, so the sum has norm at most
`N`. One inequality, with no range hypothesis on `α` and no decay factor. -/
theorem leaf_F7826_trivial_bound (N : ℕ) (g : ℕ → ℝ) :
    ‖∑ n ∈ Finset.Ioc (N / 2) N, eC (g n)‖ ≤ (N : ℝ) := by
  calc
    ‖∑ n ∈ Finset.Ioc (N / 2) N, eC (g n)‖
        ≤ ∑ n ∈ Finset.Ioc (N / 2) N, ‖eC (g n)‖ := norm_sum_le _ _
    _ = ∑ n ∈ Finset.Ioc (N / 2) N, (1 : ℝ) :=
        Finset.sum_congr rfl (fun n _ => norm_eC (g n))
    _ = ((Finset.Ioc (N / 2) N).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (N : ℝ) := by
        have hcard : (Finset.Ioc (N / 2) N).card ≤ N := by
          rw [Nat.card_Ioc]
          omega
        exact_mod_cast hcard

/-- LEAF. Conjugation symmetry of the twisted sum. Replacing `(α, β)` by `(-α, -β)`
conjugates every summand, hence conjugates the sum, and the norm is unchanged. One identity.
It reduces the case `α < 0` to the case `-α > 0`. -/
theorem leaf_F7826_conj (N : ℕ) (γ α β : ℝ) :
    ‖∑ n ∈ Finset.Ioc (N / 2) N, eC (α * F γ n + β * n)‖ =
      ‖∑ n ∈ Finset.Ioc (N / 2) N, eC ((-α) * F γ n + (-β) * n)‖ := by
  have h : (∑ n ∈ Finset.Ioc (N / 2) N, eC ((-α) * F γ n + (-β) * n)) =
      (starRingEnd ℂ) (∑ n ∈ Finset.Ioc (N / 2) N, eC (α * F γ n + β * n)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [eC_neg]
    congr 1
    ring
  rw [h, norm_star]

/-- LEAF. Short length absorption. Below the threshold the length bound is at most `N`,
and the decay exponent is bounded above by its value at the threshold, so a constant at
least `exp(κ' (log N₀)^(3-2γ))` absorbs the sum. One inequality, with no range hypothesis
on `α`. -/
theorem leaf_F7826_small_length (γ : ℝ) (h2 : γ < 3 / 2) (N : ℕ) (hN : 1 ≤ N)
    (κ' A N₀ : ℝ) (hκ' : 0 < κ') (hN₀ : (N : ℝ) < N₀) (hN₀1 : 1 ≤ N₀)
    (hA : Real.exp (κ' * Real.log N₀ ^ (3 - 2 * γ)) ≤ A) (α β : ℝ) :
    ‖∑ n ∈ Finset.Ioc (N / 2) N, eC (α * F γ n + β * n)‖ ≤
      A * (N : ℝ) * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)) := by
  have hγ : 0 < 3 - 2 * γ := by linarith
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN'
  have hlogN₀ : 0 ≤ Real.log N₀ := Real.log_nonneg (by exact_mod_cast hN₀1)
  have hle : Real.log (N : ℝ) ≤ Real.log N₀ :=
    Real.log_le_log (by positivity) (le_of_lt hN₀)
  have hL : Real.log (N : ℝ) ^ (3 - 2 * γ) ≤ Real.log N₀ ^ (3 - 2 * γ) :=
    Real.rpow_le_rpow hlogN hle hγ.le
  have hkey : Real.exp (κ' * Real.log (N : ℝ) ^ (3 - 2 * γ)) ≤ A :=
    le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL hκ'.le)) hA
  have hprod : Real.exp (κ' * Real.log (N : ℝ) ^ (3 - 2 * γ)) *
      Real.exp (-κ' * Real.log (N : ℝ) ^ (3 - 2 * γ)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
  have hone : (1 : ℝ) ≤ A * Real.exp (-κ' * Real.log (N : ℝ) ^ (3 - 2 * γ)) := by
    calc
      (1 : ℝ) = Real.exp (κ' * Real.log (N : ℝ) ^ (3 - 2 * γ)) *
          Real.exp (-κ' * Real.log (N : ℝ) ^ (3 - 2 * γ)) := hprod.symm
      _ ≤ A * Real.exp (-κ' * Real.log (N : ℝ) ^ (3 - 2 * γ)) :=
          mul_le_mul_of_nonneg_right hkey (Real.exp_nonneg _)
  calc
    ‖∑ n ∈ Finset.Ioc (N / 2) N, eC (α * F γ n + β * n)‖
        ≤ (N : ℝ) := leaf_F7826_trivial_bound N (fun n => α * F γ n + β * n)
    _ = (N : ℝ) * 1 := by ring
    _ ≤ (N : ℝ) * (A * Real.exp (-κ' * Real.log (N : ℝ) ^ (3 - 2 * γ))) :=
        mul_le_mul_of_nonneg_left hone hNpos
    _ = A * (N : ℝ) * Real.exp (-κ' * Real.log (N : ℝ) ^ (3 - 2 * γ)) := by ring

/-- LEAF. Large length half, nonnegative `α`. The parameters and the range hypotheses on
`α` are the same as the target, and `0 ≤ α` is assumed. The bound is asked only for `N` at
least some positive threshold. One estimate. It says nothing about `α < 0` and nothing
about `N` below the threshold. -/
theorem leaf_F7826_twisted_large (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∀ c C' : ℝ, 0 < c → c < 1 → 0 < C' → C' < γ - 1 →
      ∃ κ' A N₀ : ℝ, 0 < κ' ∧ 0 ≤ A ∧ 0 < N₀ ∧
        ∀ N : ℕ, N₀ ≤ (N : ℝ) → ∀ α : ℝ, 0 ≤ α →
          F γ N ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C' → ∀ β : ℝ,
            ‖∑ n ∈ Finset.Ioc (N / 2) N, eC (α * F γ n + β * n)‖ ≤
              A * (N : ℝ) * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)) := by
  sorry

/-- Assembly. The statement is the one of `leaf_theorem2_twisted_S133base` copied character
for character. The large length leaf covers `N ≥ max N₀ 1` with `α ≥ 0`, conjugation covers
`α < 0`, and the short length leaf absorbs `N` below the threshold. No sorry here. -/
theorem leaf_theorem2_twisted_S133base_F7826 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∀ c C' : ℝ, 0 < c → c < 1 → 0 < C' → C' < γ - 1 →
      ∃ κ' A : ℝ, 0 < κ' ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ α : ℝ,
        F γ N ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C' → ∀ β : ℝ,
          ‖∑ n ∈ Finset.Ioc (N / 2) N, eC (α * F γ n + β * n)‖ ≤
            A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)) := by
  intro c C' hc hc1 hC' hC'γ
  obtain ⟨κ', A₁, N₀, hκ', hA₁, hN₀, hlarge⟩ :=
    leaf_F7826_twisted_large γ h1 h2 c C' hc hc1 hC' hC'γ
  set N₁ : ℝ := max N₀ 1 with hN₁def
  have hN₁ : 1 ≤ N₁ := le_max_right _ _
  set A : ℝ := max A₁ (Real.exp (κ' * Real.log N₁ ^ (3 - 2 * γ))) with hAdef
  have hA0 : 0 ≤ A := le_trans hA₁ (le_max_left _ _)
  have hA₁A : A₁ ≤ A := le_max_left _ _
  have hAexp : Real.exp (κ' * Real.log N₁ ^ (3 - 2 * γ)) ≤ A := le_max_right _ _
  refine ⟨κ', A, hκ', hA0, ?_⟩
  intro N hN α hα1 hα2 β
  by_cases hbig : N₁ ≤ (N : ℝ)
  · have hN₀N : N₀ ≤ (N : ℝ) := le_trans (le_max_left _ _) hbig
    by_cases hα0 : 0 ≤ α
    · have h := hlarge N hN₀N α hα0 hα1 hα2 β
      have hstep : A₁ * (N : ℝ) ≤ A * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hA₁A (Nat.cast_nonneg N)
      exact le_trans h (mul_le_mul_of_nonneg_right hstep (Real.exp_nonneg _))
    · rw [leaf_F7826_conj N γ α β]
      have hα0' : 0 ≤ -α := by linarith
      have habs : |-α| = |α| := abs_neg α
      have h := hlarge N hN₀N (-α) hα0' (by rw [habs]; exact hα1) (by rw [habs]; exact hα2) (-β)
      have hstep : A₁ * (N : ℝ) ≤ A * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hA₁A (Nat.cast_nonneg N)
      exact le_trans h (mul_le_mul_of_nonneg_right hstep (Real.exp_nonneg _))
  · push_neg at hbig
    exact leaf_F7826_small_length γ h2 N hN κ' A N₁ hκ' hbig hN₁ hAexp α β

end LeanLab.ExceptionalSet.Decomp553b
