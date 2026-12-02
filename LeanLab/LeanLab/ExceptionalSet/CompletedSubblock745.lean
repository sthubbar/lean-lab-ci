import LeanLab.ExceptionalSet.TwistedPhase745
import LeanLab.ExceptionalSet.Feed1122p4_S133_completion_base
import LeanLab.ExceptionalSet.ParityDetector3382

/-!
Completion of the exponential sum on subintervals of the upper half.
Brüdern and Perelli page 354 Theorem 2, page 370 display 41 and page 377.
https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.CompletedSubblock745

open Real Finset
open LeanLab.ExceptionalSet.U1539 (eC)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.Decomp553b.CompletionS133S133base (complete log_absorb)

/-- The full frequency range of the upper half bound transfers to every
subinterval of that half by finite Fourier completion. -/
theorem upper_subblock_theorem2 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∀ c C : ℝ, 0 < c → c < 1 → 0 < C → C < γ - 1 →
      ∃ κ A : ℝ, 0 < κ ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ u v : ℕ, N / 2 ≤ u → v ≤ N →
        ∀ α : ℝ, F γ N ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C →
          ‖∑ n ∈ Ioc u v, eC (α * F γ n)‖ ≤
            A * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) := by
  intro c C hc hc1 hC hCγ
  obtain ⟨κ, A, hκ, hA, hTw⟩ := TwistedPhase745.twisted_half_block γ h1 h2 c C hc hc1 hC hCγ
  obtain ⟨K, hK1, hK⟩ := log_absorb (3 - 2 * γ) (κ / 2) (by linarith) (half_pos hκ)
  refine ⟨κ / 2, K * A, half_pos hκ, by positivity, fun N hN u v hu hv α hlo hhi => ?_⟩
  have hc₁ := complete N hN (fun n => α * F γ n) u v hu hv
    (A * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ))) (fun β => hTw N hN α hlo hhi β)
  refine hc₁.trans ?_
  have hexp : Real.exp ((κ / 2) * Real.log N ^ (3 - 2 * γ)) *
      Real.exp (-κ * Real.log N ^ (3 - 2 * γ)) =
      Real.exp (-(κ / 2) * Real.log N ^ (3 - 2 * γ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (K * Real.exp ((κ / 2) * Real.log N ^ (3 - 2 * γ))) *
          (A * N * Real.exp (-κ * Real.log N ^ (3 - 2 * γ))) :=
        mul_le_mul_of_nonneg_right (hK N hN) (by positivity)
    _ = K * A * N * (Real.exp ((κ / 2) * Real.log N ^ (3 - 2 * γ)) *
          Real.exp (-κ * Real.log N ^ (3 - 2 * γ))) := by ring
    _ = _ := by rw [hexp]

/-- Completion on the upper quarter at the exact type of the existing feed. -/
theorem high_j0_block_theorem2 : type_of% @Decomp553b.leaf_high_j0_block_theorem2_split := by
  intro γ h1 h2 c C hc hc1 hC hCγ
  obtain ⟨κ, A, hκ, hA, hsum⟩ := upper_subblock_theorem2 γ h1 h2 c C hc hc1 hC hCγ
  exact ⟨κ, A, hκ, hA, fun N hN α hlo hhi =>
    hsum N hN (3 * N / 4) N (by omega) le_rfl α hlo hhi⟩

/-- The established parity detector supplies the upper even-floor block
expansion of displays 40 and 41. -/
theorem upper_even_parity_expansion :
    type_of% @Decomp553b.leaf_high_j0_parity_expansion_split := by
  intro γ _ _
  have hdet : type_of% @Decomp553b.leaf_parity_detector_S133base := by
    simpa only [eC] using ParityDetector3382.detector
  obtain ⟨C, hC, hP⟩ := Decomp553b.Feed1122p2S133base.parity_of_detector hdet
  refine ⟨C, hC, fun N H hH t => ?_⟩
  rw [Decomp553b.Feed1122p2S133base.blockPhase_shift_norm
    (Decomp553b.indices_high_j0 γ N) (fun n => F γ n) 0 t,
    Decomp553b.indices_high_j0, Decomp553b.Feed1122p2S133base.filter_parity_comm,
    Decomp553b.Feed1122p2S133base.upper_block]
  have hcard : (Ioc (3 * N / 4) N).card ≤ N := by rw [Nat.card_Ioc]; omega
  exact hP 0 (Or.inl rfl) (Ioc (3 * N / 4) N) (fun n => F γ n) N H hcard hH t

end LeanLab.ExceptionalSet.CompletedSubblock745
