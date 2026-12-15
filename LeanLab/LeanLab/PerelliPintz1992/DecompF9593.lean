/-
P0070, Sections 5 and 6, pages 365 to 372. Split of the averaged character energy decay.
The analytic work gives a fixed power saving with a logarithmic loss. The scalar absorption
step then gives every logarithmic saving. The assembly has no proof placeholder.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.PerelliPintz1992.Decomp1624

namespace LeanLab.PerelliPintz1992.Decomp1624
open Real ArithmeticFunction MeasureTheory Set Filter Topology Decomp97
noncomputable section
attribute [local instance] Classical.propDecidable

/-- LEAF. Pages 365 to 372, displays 28 through 55: the explicit formula, the primitive
conductor reduction, the zero density estimates and the zero free region give the uniform fixed
power saving `N^(-1/40)` for the averaged character energy, at the cost of a fixed power of `L`.
The large zero ordinate range supplies this exponent, while the small range has stronger than
power decay. This leaf omits the final conversion to an arbitrary logarithmic exponent. -/
theorem energyA_power_saving_F9593 (ε : ℝ) (hε : 0 < ε) (hε12 : ε < 1 / 12) :
    ∃ C c N₀ : ℝ, 0 < C ∧ ∀ N : ℕ, N₀ ≤ N → ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 →
      ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ Q N →
        energyA N ε ξ M ≤ C * (L N ^ c * (N : ℝ) ^ (-(1 / 40 : ℝ))) := by
  sorry

/-- LEAF. Page 371, final scalar absorption: the fixed power saving `N^(-1/40)` dominates
every fixed power of `L`, so multiplication by `L^c` leaves any requested power of `L` for all
sufficiently large `N`. -/
theorem eventually_power_saving_F9593 (c D : ℝ) :
    ∀ᶠ N : ℕ in atTop, L N ^ c * (N : ℝ) ^ (-(1 / 40 : ℝ)) ≤ L N ^ (-D) := by
  have h := (isLittleO_log_rpow_rpow_atTop (c + D) (by norm_num : (0 : ℝ) < 1 / 40)).def
    (by norm_num : (0 : ℝ) < 1)
  have h' := tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [h', eventually_ge_atTop 2] with N hN hN2
  have hL := L_pos hN2
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  simp only [Real.norm_eq_abs, one_mul] at hN
  change |L N ^ (c + D)| ≤ |(N : ℝ) ^ (1 / 40 : ℝ)| at hN
  rw [abs_of_nonneg (Real.rpow_nonneg hL.le _),
    abs_of_nonneg (Real.rpow_nonneg hNp.le _)] at hN
  change L N ^ (c + D) ≤ (N : ℝ) ^ (1 / 40 : ℝ) at hN
  rw [Real.rpow_add hL] at hN
  have hb := mul_le_mul_of_nonneg_right hN
    (Real.rpow_nonneg hNp.le (-(1 / 40 : ℝ)))
  have hc : (N : ℝ) ^ (1 / 40 : ℝ) * (N : ℝ) ^ (-(1 / 40 : ℝ)) = 1 := by
    rw [← Real.rpow_add hNp]
    simp
  rw [hc] at hb
  rw [Real.rpow_neg hL.le]
  rw [← one_div (L N ^ D)]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hL D)).2
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hb

/-- The averaged character energy has every logarithmic saving, assembled from the fixed
power saving and scalar absorption leaves. -/
theorem energy_decayA_F9593 : ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∀ D : ℝ, 0 < D → ∃ C N₀ : ℝ, 0 < C ∧ ∀ N : ℕ, N₀ ≤ N → ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 → ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ Q N → energyA N ε ξ M ≤ C * L N ^ (-D) := by
  intro ε hε hε12 D hD
  obtain ⟨C, c, N₁, hC, hbound⟩ := energyA_power_saving_F9593 ε hε hε12
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (eventually_power_saving_F9593 c D)
  refine ⟨C, max N₁ (N₂ : ℝ), hC, ?_⟩
  intro N hN ξ hξ hξ1 M hM hMQ
  have hN₁ : N₁ ≤ (N : ℝ) := (le_max_left _ _).trans hN
  have hN₂N : N₂ ≤ N := by
    exact_mod_cast (le_max_right N₁ (N₂ : ℝ)).trans hN
  calc
    energyA N ε ξ M ≤ C * (L N ^ c * (N : ℝ) ^ (-(1 / 40 : ℝ))) :=
      hbound N hN₁ ξ hξ hξ1 M hM hMQ
    _ ≤ C * L N ^ (-D) :=
      mul_le_mul_of_nonneg_left (hN₂ N hN₂N) hC.le

end
end LeanLab.PerelliPintz1992.Decomp1624
