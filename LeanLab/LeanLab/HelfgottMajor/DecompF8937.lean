import LeanLab.HelfgottMajor.S2G5OddSharpReflect

/-!
Decomposition of `leaf_odd_sharp_bound_large_half` from `S2G5OddSharpReflect.lean`,
FREE-nv-10 task8937. The half-period odd Polya-Vinogradov bound for `q > 1200`
with `2 * n < q`, via the box average of the Fourier expansion. AI wrote the Lean
code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.PolyaVinogradov123
open Real Finset

/-- LEAF: The cutoffs `K = ⌊√q/π⌋₊` and `H = ⌈√q⌉₊` are admissible for `q > 1200`:
`K ≤ q`, `1 ≤ H` and `H ≤ (q-1)/2`. Follows from `leaf_period_cutoffs_822` (which
assumes only `16 ≤ q`). Step 1 of the box-average argument. -/
theorem LEAF_cutoffs_large_half {q : ℕ} (hq : 1200 < q) :
    ⌊sqrt (q : ℝ) / π⌋₊ ≤ q ∧ 1 ≤ ⌈sqrt (q : ℝ)⌉₊ ∧
      ⌈sqrt (q : ℝ)⌉₊ ≤ (q - 1) / 2 := by
  have h : ⌊sqrt (q : ℝ) / π⌋₊ ≤ q ∧ 1 ≤ ⌈sqrt (q : ℝ)⌉₊ ∧ ⌈sqrt (q : ℝ)⌉₊ ≤ (q - 1) / 2 := by
    have h₁₆ : (16 : ℕ) ≤ q := by linarith
    exact leaf_period_cutoffs_822 h₁₆
  exact h

/-- LEAF: The half-period condition `2 * n < q` implies `n < q` for `q > 0`.
Trivial range check needed before applying the one-period box bound. -/
theorem LEAF_half_implies_full {q n : ℕ} (hq : 0 < q) (hn : 2 * n < q) : n < q := by
  have h₁ : n < q := by
    by_contra h
    have h₂ : q ≤ n := by linarith
    have h₃ : 2 * n < q := hn
    have h₄ : 2 * n ≥ 2 * q := by nlinarith
    linarith
  exact h₁

/-- LEAF: The explicit Polya-Vinogradov box bound for the half period.
With `K = ⌊√q/π⌋₊`, `H = ⌈√q⌉₊`, `L = 2*K+1` and `2*n < q`:
`‖∑ m ∈ Icc 1 n, χ m‖ ≤ L/2 + 1 + √q/π * (log H + γ + log 2 + 3/H + 2q/(π*L*H))`.
This is the box-average estimate, strictly easier than the target. -/
theorem LEAF_box_bound_large_half {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (h_odd : χ (-1) ≠ 1) (hq : 1200 < q) (n : ℕ) (hn : 2 * n < q) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      (2 * ⌊sqrt (q : ℝ) / π⌋₊ + 1 : ℝ) / 2 + 1 +
        sqrt (q : ℝ) / π *
          (log (⌈sqrt (q : ℝ)⌉₊ : ℝ) + eulerMascheroniConstant + log 2 +
            3 / (⌈sqrt (q : ℝ)⌉₊ : ℝ) +
            2 * (q : ℝ) / (π * (2 * ⌊sqrt (q : ℝ) / π⌋₊ + 1 : ℝ) * (⌈sqrt (q : ℝ)⌉₊ : ℝ))) := by
  obtain ⟨hK, hH1, hH2⟩ := LEAF_cutoffs_large_half hq
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
    leaf_period_box_bound_822 χ hχ h_odd (by omega : 7 ≤ q) n
      ⌊sqrt (q : ℝ) / π⌋₊ ⌈sqrt (q : ℝ)⌉₊ hK hH1 hH2

/-- LEAF: The box budget inequality for `q > 1200`: the box bound is absorbed by
the target budget with the standard cutoffs. A pure real-estimate, strictly easier
than the target. -/
theorem LEAF_box_budget_large_half {q : ℕ} (hq : 1200 < q) :
    (2 * ⌊sqrt (q : ℝ) / π⌋₊ + 1 : ℝ) / 2 + 1 +
      sqrt (q : ℝ) / π *
        (log (⌈sqrt (q : ℝ)⌉₊ : ℝ) + eulerMascheroniConstant + log 2 +
          3 / (⌈sqrt (q : ℝ)⌉₊ : ℝ) +
          2 * (q : ℝ) / (π * (2 * ⌊sqrt (q : ℝ) / π⌋₊ + 1 : ℝ) * (⌈sqrt (q : ℝ)⌉₊ : ℝ))) ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) := by
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
    leaf_period_box_budget_822 hq

/-- Assembly: exactly the statement of `leaf_odd_sharp_bound_large_half` from
`S2G5OddSharpReflect.lean`, proved from `LEAF_box_bound_large_half` and
`LEAF_box_budget_large_half` with no sorry. -/
theorem leaf_odd_sharp_bound_large_half_F8937 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (h_odd : χ (-1) ≠ 1) (hq : 1200 < q) (n : ℕ) (hn : 2 * n < q) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) := by
  have h_box := LEAF_box_bound_large_half χ hχ h_odd hq n hn
  have h_budget := LEAF_box_budget_large_half hq
  calc
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤ _ := h_box
    _ ≤ sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) := h_budget
