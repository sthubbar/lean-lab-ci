/-
Matomäki and Shao, arXiv:1512.03213v2, Lemma B.3, page 35.
Used in Teräväinen, arXiv:1611.08585v2, displays 8.5 to 8.7.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.PNTPort.Vinogradov.Count
import LeanLab.Teravainen2016.TypeIIEstimate

open Finset LeanLab.PNTPort.Vinogradov

namespace LeanLab.Teravainen2016

/-- The Cauchy Schwarz bound for a dyadic rational-frequency kernel
with an arbitrary weight and its second moment. -/
theorem typeII_weighted_dyadic_kernel_sq_le {q : ℕ} (hq : 1 ≤ q)
    {a : ℤ} (hcop : IsCoprime a (q : ℤ)) {α X : ℝ}
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (hX : 0 ≤ X)
    (M : ℕ) (hM : 0 < M) (w : ℕ → ℝ) :
    (∑ j ∈ Ico M (2 * M), w j * G (X / j) (α * j)) ^ 2 ≤
      (∑ j ∈ Ico M (2 * M), w j ^ 2) *
        ((X / M) * (12 * (X / q + 2 * (M : ℝ) + q) *
          (1 + Real.log q + Real.log (2 * (M : ℝ))))) := by
  let S := Ico M (2 * M)
  let F (j : ℕ) := G (X / j) (α * j)
  have hF (j : ℕ) : 0 ≤ F j := G_nonneg (by positivity) _
  have hS : S ⊆ Icc 1 (2 * M) := by
    intro j hj
    obtain ⟨hjM, hjHi⟩ := mem_Ico.mp hj
    exact mem_Icc.mpr ⟨hM.trans_le hjM, hjHi.le⟩
  have hsum : (∑ j ∈ S, F j) ≤
      12 * (X / q + 2 * (M : ℝ) + q) * (1 + Real.log q + Real.log (2 * (M : ℝ))) := by
    refine (sum_le_sum_of_subset_of_nonneg hS (fun j _ _ => hF j)).trans ?_
    simpa only [F, Nat.cast_mul, Nat.cast_ofNat] using sum_G_div_le hq hcop hα (2 * M) hX
  have hpoint (j : ℕ) (hj : j ∈ S) : F j ^ 2 ≤ (X / M) * F j := by
    have hMj : (M : ℝ) ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hFle := (G_le (X / j) (α * j)).trans (div_le_div_of_nonneg_left hX hMpos hMj)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hFle (hF j)
  change (∑ j ∈ S, w j * F j) ^ 2 ≤ _
  refine (sum_mul_sq_le_sq_mul_sq S w F).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg (fun _ _ => sq_nonneg _))
  calc
    _ ≤ ∑ j ∈ S, (X / M) * F j := sum_le_sum hpoint
    _ = (X / M) * ∑ j ∈ S, F j := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

set_option maxHeartbeats 600000 in
/-- Apply the dyadic rational-phase bound to the grouped divisor correlation
in displays 8.5 to 8.7. -/
theorem typeII_grouped_dyadic_kernel_sq_le {q : ℕ} (hq : 1 ≤ q)
    {a : ℤ} (hcop : IsCoprime a (q : ℤ)) {α X : ℝ}
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (hX : 0 ≤ X)
    (M H J : ℕ) (hM : 0 < M) (hH : 0 < H) :
    let T (h : ℕ) := (∑ n ∈ (Icc 1 H).filter (fun n => n + h ≤ H),
      (n.divisors.card : ℝ) ^ 2 * ((n + h).divisors.card : ℝ) ^ 2) / (H : ℝ)
    let U (ℓ : ℕ) := ∑ j ∈ (Icc 1 J).filter (fun j => j ∣ ℓ), T j
    (∑ ℓ ∈ Ico M (2 * M), U ℓ * G (X / ℓ) (α * ℓ)) ^ 2 ≤
      24 * X * ((1 + Real.log H) ^ 32 * (1 + Real.log (2 * (M : ℝ))) ^ 4) *
        (X / q + 2 * (M : ℝ) + q) * (1 + Real.log q + Real.log (2 * (M : ℝ))) := by
  intro T U
  have hsub : Ico M (2 * M) ⊆ Icc 1 (2 * M) := by
    intro j hj
    obtain ⟨hjlo, hjhi⟩ := mem_Ico.mp hj
    exact mem_Icc.mpr ⟨hM.trans_le hjlo, hjhi.le⟩
  have hmoment := typeII_grouped_divisor_correlation_moment (2 * M) H J hH
  change ∑ ℓ ∈ Icc 1 (2 * M), U ℓ ^ 2 ≤ _ at hmoment
  push_cast at hmoment
  refine (typeII_weighted_dyadic_kernel_sq_le hq hcop hα hX M hM U).trans ?_
  have hlogq := Real.log_natCast_nonneg q
  have hlogM : 0 ≤ Real.log (2 * (M : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Real.log_natCast_nonneg (2 * M)
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  calc
    _ ≤ (2 * (M : ℝ) * ((1 + Real.log H) ^ 32 * (1 + Real.log (2 * (M : ℝ))) ^ 4)) *
        (X / M * (12 * (X / q + 2 * (M : ℝ) + q) *
          (1 + Real.log q + Real.log (2 * (M : ℝ))))) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans hmoment
    _ = _ := by field_simp; ring

#print axioms typeII_weighted_dyadic_kernel_sq_le
#print axioms typeII_grouped_dyadic_kernel_sq_le

end LeanLab.Teravainen2016
