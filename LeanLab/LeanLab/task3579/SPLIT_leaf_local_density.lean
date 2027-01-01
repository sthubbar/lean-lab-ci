/- Split of the OPEN leaf `leaf_local_density` of task3579/DecompF3579. The raw page 53
weight is split into its sifted rough part `upperRough` and its deleted part
`upperK - upperKept` by the already proved four-term identity. The first two leaves give
the local density profiles of those two summands, the last two leaves supply the sign
inputs for the positive slack density. The assembly has no sorry of its own. AI wrote the
Lean code. Goldbach is open. -/
import LeanLab.task3579.DecompF3579

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- LEAF: first summand of the local density profile, the sifted rough part `upperRough`.
It has a positive lower bound `c > 0`, is Lipschitz with constant `K / Y` on the right
interval, stays below `w(1/c4)/c4` plus any positive `eta` eventually, and its prefix sums
minus `D / log Y` are `O(Y L^-A)` for every `A`. -/
theorem leaf_local_density_rough {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (c K : ℝ), 0 < c ∧ (∀ x m, c ≤ D x m) ∧
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
        D x m ≤ ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) + η) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRough m ((x ^ (11 / 20 + ε)) ^ upperC4 ε) -
            D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  exact upslack_rough_c4_density hω hz hε hε8

/-- LEAF: second summand of the local density profile, the deleted part `upperK - upperKept`.
It is nonnegative, is Lipschitz with constant `K / Y` on the right interval, stays below
`upperDeletedIntegral ω ε` plus any positive `eta` eventually, and its prefix sums minus
`D / log Y` are `O(Y L^-A)` for every `A`. -/
theorem leaf_local_density_deleted {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (K : ℝ), (∀ x m, 0 ≤ D x m) ∧
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
        D x m ≤ upperDeletedIntegral ω ε + η) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperK ε (x ^ (11 / 20 + ε)) m - upperKept ε (x ^ (11 / 20 + ε)) m) -
            D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  exact upslack_deleted_density hω hz hε hε8

/-- LEAF: nonnegativity of the main Buchstab density summand at the fixed argument
`1/c4`. This is the single inequality needed for the lower bound on the main term. -/
theorem leaf_local_density_buchstab_nonneg {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    0 ≤ ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) := by
  have hcpos : 0 < (1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε : ℝ) := by
    norm_num at hε8 ⊢; linarith
  have hcle : (1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε : ℝ) ≤ 1 := by
    norm_num; linarith
  have hone : (1 : ℝ) ≤ 1/(1/4+(2*(1/16-1/10^5))/8-ε) := by
    rw [le_div_iff₀ hcpos]
    linarith
  exact buchstab_nonneg hω hone

/-- The conservative deleted integral is nonnegative. Private helper, tag `_z9m4x`. -/
private theorem upperDeletedIntegral_nonneg_z9m4x {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    {ε : ℝ} (hε : 0 ≤ ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    0 ≤ upperDeletedIntegral ω ε := by
  have hmono : Monotone upperGridReal := by
    intro i j hij
    norm_num [upperGridReal, upperGridPoint, Nat.cast_add, Nat.cast_mul]
    have hR : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hle : upperGridReal 0 ≤ upperGridReal 64 := hmono (Nat.zero_le 64)
  unfold upperDeletedIntegral
  refine intervalIntegral.integral_nonneg_of_forall hle (fun a => ?_)
  refine intervalIntegral.integral_nonneg_of_forall hle (fun b => ?_)
  refine intervalIntegral.integral_nonneg_of_forall hle (fun c => ?_)
  exact upper_deleted_nonneg hω hε hε8 a b c

/-- LEAF: nonnegativity of the deleted integral `upperDeletedIntegral ω ε`. This is the
single inequality needed to keep the slack density positive. -/
theorem leaf_local_density_deleted_integral_nonneg {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    0 ≤ upperDeletedIntegral ω ε := by
  exact upperDeletedIntegral_nonneg_z9m4x hω hε.le hε8

/-- Page 53 local density profile assembled from the rough and deleted profiles, with
`v = v1 + δ` and positivity of `v` from the two sign leaves. -/
theorem leaf_local_density_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (D : ℝ → ℕ → ℝ) (c K v : ℝ),
      0 < c ∧ 0 < v ∧
      (∀ x m, c ≤ D x m) ∧
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
        D x m ≤ ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + η) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) ∧
      (v = ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
        upperDeletedIntegral ω ε + δ) := by
  obtain ⟨D₁, c, K₁, hc, hD₁c, hL₁, hconv₁, hpre₁⟩ :=
    leaf_local_density_rough hω hz hε hε8
  obtain ⟨D₂, K₂, hD₂, hL₂, hconv₂, hpre₂⟩ :=
    leaf_local_density_deleted hω hz hε hε8
  have hwc4 : 0 ≤ ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) :=
    leaf_local_density_buchstab_nonneg hω hε hε8
  have hI : 0 ≤ upperDeletedIntegral ω ε :=
    leaf_local_density_deleted_integral_nonneg hω hz hε hε8
  have hc4 : 0 < (1 / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - ε : ℝ) := by
    norm_num at hε8 ⊢; linarith
  let v : ℝ := ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
    upperDeletedIntegral ω ε + δ
  have hv : 0 < v := by
    dsimp [v]
    have hdiv : 0 ≤ ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) /
        (1/4+(2*(1/16-1/10^5))/8-ε) := div_nonneg hwc4 hc4.le
    linarith
  refine ⟨fun x m => D₁ x m + D₂ x m, c, K₁ + K₂, v, hc, hv, fun x m => ?_, ?_, ?_, ?_, ?_⟩
  · linarith [hD₁c x m, hD₂ x m]
  · intro x m hm m' hm'
    have h1 := hL₁ x m hm m' hm'
    have h2 := hL₂ x m hm m' hm'
    calc |D₁ x m + D₂ x m - (D₁ x m' + D₂ x m')|
        = |(D₁ x m - D₁ x m') + (D₂ x m - D₂ x m')| := by ring_nf
      _ ≤ |D₁ x m - D₁ x m'| + |D₂ x m - D₂ x m'| := abs_add_le _ _
      _ ≤ K₁ * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) +
            K₂ * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) := add_le_add h1 h2
      _ = (K₁ + K₂) * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) := by ring
  · intro η hη
    obtain ⟨X₁, hX₁⟩ := hconv₁ (η / 2) (by linarith)
    obtain ⟨X₂, hX₂⟩ := hconv₂ (η / 2) (by linarith)
    refine ⟨max X₁ X₂, fun x hx m hm => ?_⟩
    have a1 := hX₁ x (le_trans (le_max_left _ _) hx) m hm
    have a2 := hX₂ x (le_trans (le_max_right _ _) hx) m hm
    show D₁ x m + D₂ x m ≤ _
    linarith
  · intro A hA
    obtain ⟨C₁, hC₁⟩ := hpre₁ A hA
    obtain ⟨C₂, hC₂⟩ := hpre₂ A hA
    refine ⟨|C₁| + |C₂| + 1, fun x hx t ht => ?_⟩
    have hx1 : (1 : ℝ) ≤ x := by
      have := abs_nonneg C₁; have := abs_nonneg C₂; linarith
    have hxC₁ : C₁ ≤ x := by have := le_abs_self C₁; have := abs_nonneg C₂; linarith
    have hxC₂ : C₂ ≤ x := by have := le_abs_self C₂; have := abs_nonneg C₁; linarith
    have hY : (1 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx1 (by linarith)
    have b1 := hC₁ x hxC₁ t ht
    have b2 := hC₂ x hxC₂ t ht
    have hsplit : ∀ m : ℕ,
        upperRawWeight ε (x ^ (11 / 20 + ε)) m -
            (D₁ x m + D₂ x m) / Real.log (x ^ (11 / 20 + ε)) =
          (upperRough m ((x ^ (11 / 20 + ε)) ^ upperC4 ε) -
              D₁ x m / Real.log (x ^ (11 / 20 + ε))) +
            ((upperK ε (x ^ (11 / 20 + ε)) m - upperKept ε (x ^ (11 / 20 + ε)) m) -
              D₂ x m / Real.log (x ^ (11 / 20 + ε))) := by
      intro m
      rw [upper_rough_four_term ε hY m]
      unfold upperRawWeight
      ring
    simp only [hsplit, Finset.sum_add_distrib]
    have hZ : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
      have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
      positivity
    have e1 : C₁ * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
        |C₁| * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hZ
    have e2 : C₂ * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
        |C₂| * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hZ
    refine le_trans (abs_add_le _ _) ?_
    calc _ ≤ C₁ * x ^ (11 / 20 + ε) * Real.log x ^ (-A) +
          C₂ * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := add_le_add b1 b2
      _ ≤ (|C₁| + |C₂| + 1) * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
          nlinarith
  · rfl

end LeanLab.BHP1997.DecompC165d
