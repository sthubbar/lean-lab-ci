/-
Split of the raw outer heights leaf into smaller leaves.
The two outer bands T <= |t| <= Y of the raw lower moment.
Uses the same zero set and the same coefficient as the target module.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.Recut941_SPLIT_P01_lower_exceptional

namespace LeanLab.BHP1997.Recut941
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165
open Fable1129EM0Count Fable1129EM0Families MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 500000

/-- LEAF: Step 1 of the two-band outer estimate. Pointwise kernel decay on
the outer bands: for real T and t the square T ^ 2 + t ^ 2 dominates twice
T times the absolute value of t. This is the step by which the kernel
1 / (T ^ 2 + t ^ 2) drops two powers of the height on either band. -/
theorem leaf_outer_kernel_decay (T t : ℝ) :
    2 * T * |t| ≤ T ^ 2 + t ^ 2 := by
  calc
    2 * T * |t| = (T + |t|) * (T - |t|) + (T ^ 2 + t ^ 2) - (T ^ 2 + t ^ 2) := by ring
    _ ≤ T ^ 2 + t ^ 2 := by
      have : (T - |t|) ^ 2 ≥ 0 := sq_nonneg (T - |t|)
      simpa [pow_two, mul_comm, mul_left_comm, mul_assoc, sub_eq_add_neg] using this

/-- LEAF: Step 2 of the two-band outer estimate. Reflection identity for a
single inner band: for integrable g the integral over (-Y)..(-T) of g equals
the integral over T..Y of g reflected through the origin. One identity; it
is what moves every estimate to the positive band. -/
theorem leaf_outer_reflect (Y T : ℝ) (g : ℝ → ℝ)
    (hg : IntervalIntegrable g MeasureTheory.volume (-Y) (-T)) :
    (∫ t in (-Y)..(-T), g t) = ∫ t in T..Y, g (-t) := by
  have h := integral_neg (f:=g) (a:=-Y) (b:=-T)
  simpa [integral_neg] using h.symm

/-- LEAF: Step 3 of the two-band outer estimate. The positive outer band,
heights from T to Y. One estimate.
CONDITIONAL on Theorem 4 and Lemma 9. -/
theorem leaf_outer_pos (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      let Y : ℝ := x ^ (11 / 20 + ε)
      let T : ℝ := Y / ((q : ℝ) * sieveQ ε x)
      let F := ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1)
      let f := fun (χ : DirichletCharacter ℂ q) (t : ℝ) =>
        ‖∑ m ∈ rightInterval ε x, (rawLower ε x m : ℂ) * χ (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)
      ∑ χ ∈ F, ∫ t in T..Y, f χ t ≤ C * (Y / T ^ 2) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Step 4 of the two-band outer estimate. The negative outer band,
heights from -Y to -T. One estimate.
CONDITIONAL on Theorem 4 and Lemma 9. -/
theorem leaf_outer_neg (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      let Y : ℝ := x ^ (11 / 20 + ε)
      let T : ℝ := Y / ((q : ℝ) * sieveQ ε x)
      let F := ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1)
      let f := fun (χ : DirichletCharacter ℂ q) (t : ℝ) =>
        ‖∑ m ∈ rightInterval ε x, (rawLower ε x m : ℂ) * χ (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)
      ∑ χ ∈ F, ∫ t in (-Y)..(-T), f χ t ≤ C * (Y / T ^ 2) * Real.log x ^ (-A) := by
  sorry

/-- The two outer height bands of the raw lower moment, assembled from the
positive and negative band leaves. CONDITIONAL on Theorem 4 and Lemma 9. -/
theorem leaf_raw_outer_heights_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      let Y : ℝ := x ^ (11 / 20 + ε)
      let T : ℝ := Y / ((q : ℝ) * sieveQ ε x)
      let F := ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1)
      let f := fun (χ : DirichletCharacter ℂ q) (t : ℝ) =>
        ‖∑ m ∈ rightInterval ε x, (rawLower ε x m : ℂ) * χ (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)
      ∑ χ ∈ F, ((∫ t in (-Y)..(-T), f χ t) + ∫ t in T..Y, f χ t) ≤
        C * (Y / T ^ 2) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨Cp, hCp⟩ := leaf_outer_pos h4 h9 hε hε8 A hA
  obtain ⟨Cn, hCn⟩ := leaf_outer_neg h4 h9 hε hε8 A hA
  refine ⟨|Cp| + |Cn| + 1, fun x hx q hq hqQ => ?_⟩
  let Y : ℝ := x ^ (11 / 20 + ε)
  let T : ℝ := Y / ((q : ℝ) * sieveQ ε x)
  let F := ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1)
  let f := fun (χ : DirichletCharacter ℂ q) (t : ℝ) =>
    ‖∑ m ∈ rightInterval ε x, (rawLower ε x m : ℂ) * χ (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)
  change ∑ χ ∈ F, ((∫ t in (-Y)..(-T), f χ t) + ∫ t in T..Y, f χ t) ≤
    (|Cp| + |Cn| + 1) * (Y / T ^ 2) * Real.log x ^ (-A)
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ' : (1 : ℝ) ≤ sieveQ ε x := by exact_mod_cast hq.trans hqQ
  have hx0 : 0 < x := by
    have h2 : (0 : ℝ) ≤ |Cp| := abs_nonneg Cp
    have h3 : (0 : ℝ) ≤ |Cn| := abs_nonneg Cn
    linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hT : 0 < T := div_pos hY (mul_pos (by linarith) (by linarith))
  have hx1 : 1 ≤ x := by
    have h1 : (1 : ℝ) ≤ |Cp| + |Cn| + 1 := by
      have h2 : (0 : ℝ) ≤ |Cn| := abs_nonneg Cn
      have h3 : (0 : ℝ) ≤ |Cp| := abs_nonneg Cp
      linarith
    exact h1.trans hx
  have hxCp : Cp ≤ x :=
    (le_abs_self Cp).trans ((by linarith [abs_nonneg Cp, abs_nonneg Cn] :
      |Cp| ≤ |Cp| + |Cn| + 1).trans hx)
  have hxCn : Cn ≤ x :=
    (le_abs_self Cn).trans ((by linarith [abs_nonneg Cp, abs_nonneg Cn] :
      |Cn| ≤ |Cp| + |Cn| + 1).trans hx)
  have hlog : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
  have hscale : 0 ≤ (Y / T ^ 2) * Real.log x ^ (-A) :=
    mul_nonneg (div_nonneg hY.le (sq_nonneg T)) hlog
  have hpos := hCp x hxCp q hq hqQ
  have hneg := hCn x hxCn q hq hqQ
  have hsum :
      ∑ χ ∈ F, ((∫ t in (-Y)..(-T), f χ t) + ∫ t in T..Y, f χ t)
        = (∑ χ ∈ F, ∫ t in (-Y)..(-T), f χ t) + ∑ χ ∈ F, ∫ t in T..Y, f χ t :=
    Finset.sum_add_distrib
  rw [hsum]
  calc (∑ χ ∈ F, ∫ t in (-Y)..(-T), f χ t) + ∑ χ ∈ F, ∫ t in T..Y, f χ t
      ≤ Cn * (Y / T ^ 2) * Real.log x ^ (-A) + Cp * (Y / T ^ 2) * Real.log x ^ (-A) :=
        add_le_add hneg hpos
    _ = (Cn + Cp) * ((Y / T ^ 2) * Real.log x ^ (-A)) := by ring
    _ ≤ (|Cp| + |Cn| + 1) * ((Y / T ^ 2) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right (by
          have h1 := le_abs_self Cp
          have h2 := le_abs_self Cn
          linarith) hscale
    _ = (|Cp| + |Cn| + 1) * (Y / T ^ 2) * Real.log x ^ (-A) := by ring

end LeanLab.BHP1997.Recut941
