/-
Lu 2010 page 2369. Display 38 implies display 39 for Lu's labelled zero family.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.LuWindowZeros741
import LeanLab.ExceptionalSet.LuDensity741

namespace LeanLab.ExceptionalSet.LuMass741

open Finset Lu2010Formula63 Lu2010ZeroIntegral SplitS5LuZeros SplitS5LuZerosFinite

/-- Conditional on display 38 with a uniform density constant. The full weighted
zero sum of display 39 is bounded uniformly in N, including the lower half strip. -/
theorem mass39_display_of_density38
    (h38 : ∃ A : ℝ, 0 ≤ A ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      Decomp1545a.Density38 (luFamilyH height39 N) Exponent.modulus
        (fun z => z.rho.re) (fun z => z.rho.im) A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (luZeroSet (height39 N) N).Finite ∧
      ∑ x ∈ luFamilyH height39 N, weight N x.rho ≤ C := by
  classical
  obtain ⟨A, hA, N₁, hD⟩ := h38
  obtain ⟨B, hB, N₂, hcard⟩ := LuWindowZeros741.zero_count_sqrt
  obtain ⟨N₃, hmass⟩ := LuDensity741.upper_mass_of_density38 hA
  refine ⟨502 * A + B, by positivity, max (max 1 N₁) (max N₂ ⌈N₃⌉₊), ?_⟩
  intro N hN
  have h1 : 1 ≤ N := by omega
  have hp : (0 : ℝ) < N := by exact_mod_cast h1
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast h1
  have hNr3 : N₃ ≤ (N : ℝ) :=
    (Nat.le_ceil N₃).trans (by exact_mod_cast (show ⌈N₃⌉₊ ≤ N by omega))
  let Z := luFamilyH height39 N
  have hF := luZeroSet_finite (height39 N) N
  refine ⟨hF, ?_⟩
  have hgeom (z : Exponent) (hz : z ∈ Z) :
      1 ≤ z.modulus ∧ (z.modulus : ℝ) ≤ Decomp1545a.PP N ∧
      (z.modulus : ℝ) * |z.rho.im| ≤ Decomp1545a.KK N ∧ z.rho.re ≤ 1 := by
    have hm : z ∈ luZeroSet (height39 N) N := by simpa [Z, luFamilyH, hF] using hz
    refine ⟨z.modulus_pos, hm.1, ?_, hm.2.2.1.le⟩
    have ht : height39 N z.modulus = Decomp1545a.KK N / z.modulus :=
      Decomp1545a.TT_eq hp z.modulus_pos
    have hq : (0 : ℝ) < z.modulus := by exact_mod_cast z.modulus_pos
    exact (mul_comm _ _).trans_le ((le_div_iff₀ hq).mp (hm.2.2.2.1.trans_eq ht))
  have hu := hmass N hNr3 Z Exponent.modulus (fun z => z.rho.re) (fun z => z.rho.im)
    hgeom (hD N (by omega))
  have hl := Decomp1545a.low_sum_le Z (fun z => z.rho.re) hNr
  have hc := mul_le_mul_of_nonneg_left (hcard N (by omega))
    (by positivity : 0 ≤ (N : ℝ) ^ (-(1 / 2) : ℝ))
  have he : (N : ℝ) ^ (-(1 / 2) : ℝ) * (B * (N : ℝ) ^ (1 / 2 : ℝ)) = B := by
    rw [mul_left_comm, ← Real.rpow_add hp]
    norm_num
  rw [he] at hc
  change ∑ x ∈ Z, (N : ℝ) ^ (x.rho.re - 1) ≤ _
  rw [← sum_filter_add_sum_filter_not Z (fun z => z.rho.re < 1 / 2)]
  simp only [not_lt]
  linarith [hl.trans hc]

#print axioms mass39_display_of_density38

end LeanLab.ExceptionalSet.LuMass741
