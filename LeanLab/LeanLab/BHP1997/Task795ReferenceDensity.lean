/-
P0069 page 33. The lower reference density is one minus the two discarded densities.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312bFeed1122T131Leaves

namespace LeanLab.BHP1997.Task795

open Classical
open Decomp132 Decomp312c MinorantDefs1208 Regions1209 Task308
open scoped BigOperators

/-- P0069 pages 32 and 33, display 4.24.
On the reference interval the top roughness cutoff cuts out exactly the composites. -/
theorem lower_rho_eq_prime_on_reference {x : ℝ} (hx : 4 ≤ x) {k : ℕ}
    (hk : k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊) :
    lowerRho x k = primeWeight k := by
  have hx0 : 0 ≤ x := by linarith
  have hk' := Finset.mem_Ioc.mp hk
  have hkn : k ≠ 0 := by omega
  have hlo := (Nat.floor_lt' hkn).mp hk'.1
  have hhi := (Nat.le_floor_iff hx0).mp hk'.2
  have hwidth := referenceWidth_lt_half_x (show 3 ≤ x by linarith)
  have hhalf : x / 2 < (k : ℝ) := by linarith
  have hk2 : 2 ≤ k := by
    exact_mod_cast (show (2 : ℝ) ≤ k by linarith)
  by_cases hp : k.Prime
  · have hs : Real.sqrt x ≤ x / 2 := by
      have h := mul_nonneg hx0 (sub_nonneg.mpr hx)
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hcut : topCut x ≤ k := Nat.succ_le_of_lt ((Nat.floor_lt' hkn).mpr (hs.trans_lt hhalf))
    simp [lowerRho, primeWeight, hp, roughIndicator, hcut]
  · have hle := lowerRho_le_primeWeight hk2 hhi
    have hnonneg : 0 ≤ lowerRho x k := (roughIndicator_mem _ _).1
    simp only [primeWeight, ite_eq_right hp] at hle ⊢
    exact le_antisymm hle hnonneg

/-- P0069 page 33, the displayed reference interval asymptotic.
CONDITIONAL on the prime reference estimate and the two discarded region estimates.
Their densities combine as one minus the two discarded densities. -/
theorem lower_reference_density_of_parts (D4 : (Fin 4 → ℝ) → Prop)
    (D6 : (Fin 6 → ℝ) → Prop) (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) {v4 v6 : ℝ}
    (hp : ReferenceDensity 1 (fun _ k => primeWeight k))
    (h4 : ReferenceDensity v4 (buchstabSum 4 D4 lowerCut4))
    (h6 : ReferenceDensity v6 (buchstabSum 6 D6 z6)) :
    ReferenceDensity (1 - v4 - v6) (LowerSupply795.lowerCoefficient D4 D6 z6) := by
  have hρ : ReferenceDensity 1 lowerRho := by
    apply Decomp528a.referenceDensity_of_error hp
    intro A _
    refine ⟨0, 4, fun x hx => ?_⟩
    have hzero :
        (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          |primeWeight k - lowerRho x k|) = 0 := by
      exact Finset.sum_eq_zero fun k hk => by
        rw [lower_rho_eq_prime_on_reference hx hk, sub_self, abs_zero]
    simp [hzero]
  have hd : ReferenceDensity (1 - v4 - v6) (lowerMinorant D4 lowerCut4 D6 z6) := by
    change ReferenceDensity (1 - v4 - v6)
      (fun x k => lowerRho x k - buchstabSum 4 D4 lowerCut4 x k - buchstabSum 6 D6 z6 x k)
    simpa only [sub_eq_add_neg] using
      Decomp312a.reference_density_add
        (Decomp312a.reference_density_add hρ (Decomp312a.reference_density_neg h4))
        (Decomp312a.reference_density_neg h6)
  apply Decomp528a.referenceDensity_of_error hd
  intro A _
  refine ⟨0, 1, fun x _ => ?_⟩
  have he :
      (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        |lowerMinorant D4 lowerCut4 D6 z6 x k - LowerSupply795.lowerCoefficient D4 D6 z6 x k|) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hkpos := (Finset.mem_Ioc.mp hk).1
    have hkne : k ≠ 0 := by omega
    simp only [LowerSupply795.lowerCoefficient, ite_eq_right hkne, sub_self, abs_zero]
  simp [he]

/-- P0069 page 33. The exact prime input on I1 follows from the existing
per character Siegel Walfisz proof and the reference width estimates. -/
theorem prime_density_on_I1 : ReferenceDensity 1 (fun _ k => primeWeight k) :=
  Decomp312bFeed1122.t131_prime_density_I1

/-- P0069 page 33. CONDITIONAL on the reference densities of the two discarded
Buchstab sums. The prime part follows from the proved prime density on I1. -/
theorem lower_reference_density_of_discarded_parts (D4 : (Fin 4 → ℝ) → Prop)
    (D6 : (Fin 6 → ℝ) → Prop) (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) {v4 v6 : ℝ}
    (h4 : ReferenceDensity v4 (buchstabSum 4 D4 lowerCut4))
    (h6 : ReferenceDensity v6 (buchstabSum 6 D6 z6)) :
    ReferenceDensity (1 - v4 - v6) (LowerSupply795.lowerCoefficient D4 D6 z6) :=
  lower_reference_density_of_parts D4 D6 z6 prime_density_on_I1 h4 h6

end LeanLab.BHP1997.Task795
