/-
SPLIT of `huxley_psi_short`, FREE-nv-9 task10571.

The short interval sum is the difference of two global Chebyshev psi errors at
integer-shifted endpoints. The analytic input is the uniform global Huxley
estimate on the window enlarged by one. The remaining two leaves are the exact
finite sum identity and the elementary comparison `windowY X ε ≤ X`.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_thetaChi_short

namespace LeanLab.KumchevLiu2007.Split1122A12Corr

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Prep1121KLMajor
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: the global Chebyshev psi error is bounded by a constant times the
window length times an arbitrary negative power of the logarithm, uniformly at
real points between `X - windowY X ε - 1` and `X`. This is the Huxley short
interval step with the Vinogradov-Korobov logarithmic saving. Class OPEN. -/
theorem huxley_global_psi_error_F10571 :
    ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X → ∀ x : ℝ,
      X - windowY X ε - 1 ≤ x → x ≤ X →
      |Chebyshev.psi x - x| ≤ C * windowY X ε * Real.log X ^ (-A) := by
  sorry

/-- LEAF: for `u ≤ v ≤ X`, the filtered complex sum of `Λ m - 1` is exactly the
real difference of the two global psi errors at `⌈v⌉₊ - 1` and `⌈u⌉₊ - 1`.
This is the finite endpoint identity used by the assembly. Class OPEN. -/
theorem filtered_sum_eq_psi_error_sub_F10571 :
    ∀ X u v : ℝ, 0 ≤ X → u ≤ v → v ≤ X →
      ∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
        (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) - 1) =
      (((Chebyshev.psi ((⌈v⌉₊ : ℝ) - 1) -
        Chebyshev.psi ((⌈u⌉₊ : ℝ) - 1) -
        ((⌈v⌉₊ : ℝ) - (⌈u⌉₊ : ℝ))) : ℝ) : ℂ) := by
  sorry

/-- LEAF: once `1 ≤ X`, the window `X^(7/12 + ε/2)` is at most `X` for the
allowed `ε ≤ 7/18`, since its exponent is at most `7/9`. This supplies
nonnegative subinterval endpoints in the assembly. Class OPEN. -/
theorem one_le_and_windowY_le_self_F10571 :
    ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → 1 ≤ X ∧ windowY X ε ≤ X := by
  sorry

/-- Assembly of the split. Apply the global psi estimate at the two shifted
integer endpoints and use the exact finite sum identity. -/
theorem huxley_psi_short_F10571 : ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 → ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X → ∀ u v : ℝ, X - windowY X ε ≤ u → u ≤ v → v ≤ X → ‖∑ m ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v), (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) - 1)‖ ≤ C * windowY X ε * Real.log X ^ (-A) := by
  intro A hA ε hε hε'
  obtain ⟨C, X1, hC, hpsi⟩ := huxley_global_psi_error_F10571 A hA ε hε hε'
  obtain ⟨X2, hwindow⟩ := one_le_and_windowY_le_self_F10571 ε hε hε'
  refine ⟨2 * C, max X1 X2, by linarith, ?_⟩
  intro X hX u v hu huv hv
  have hX1 : X1 ≤ X := (le_max_left _ _).trans hX
  have hX2 : X2 ≤ X := (le_max_right _ _).trans hX
  obtain ⟨hXone, hYX⟩ := hwindow X hX2
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := hu0.trans huv
  have haLo : X - windowY X ε - 1 ≤ (⌈u⌉₊ : ℝ) - 1 := by
    have h := Nat.le_ceil u
    linarith
  have hbLo : X - windowY X ε - 1 ≤ (⌈v⌉₊ : ℝ) - 1 := by
    have h := Nat.le_ceil v
    linarith
  have haHi : (⌈u⌉₊ : ℝ) - 1 ≤ X := by
    have h := Nat.ceil_lt_add_one hu0
    linarith
  have hbHi : (⌈v⌉₊ : ℝ) - 1 ≤ X := by
    have h := Nat.ceil_lt_add_one hv0
    linarith
  have ha := hpsi X hX1 ((⌈u⌉₊ : ℝ) - 1) haLo haHi
  have hb := hpsi X hX1 ((⌈v⌉₊ : ℝ) - 1) hbLo hbHi
  rw [filtered_sum_eq_psi_error_sub_F10571 X u v (by linarith) huv hv,
    Complex.norm_real, Real.norm_eq_abs]
  calc
    |Chebyshev.psi ((⌈v⌉₊ : ℝ) - 1) - Chebyshev.psi ((⌈u⌉₊ : ℝ) - 1) -
        ((⌈v⌉₊ : ℝ) - (⌈u⌉₊ : ℝ))| =
        |(Chebyshev.psi ((⌈v⌉₊ : ℝ) - 1) - ((⌈v⌉₊ : ℝ) - 1)) -
          (Chebyshev.psi ((⌈u⌉₊ : ℝ) - 1) - ((⌈u⌉₊ : ℝ) - 1))| := by
            congr 1
            ring
    _ ≤ |Chebyshev.psi ((⌈v⌉₊ : ℝ) - 1) - ((⌈v⌉₊ : ℝ) - 1)| +
          |Chebyshev.psi ((⌈u⌉₊ : ℝ) - 1) - ((⌈u⌉₊ : ℝ) - 1)| := abs_sub _ _
    _ ≤ C * windowY X ε * Real.log X ^ (-A) +
          C * windowY X ε * Real.log X ^ (-A) := add_le_add hb ha
    _ = 2 * C * windowY X ε * Real.log X ^ (-A) := by ring

#print axioms LeanLab.KumchevLiu2007.Split1122A12Corr.huxley_psi_short_F10571

end LeanLab.KumchevLiu2007.Split1122A12Corr
