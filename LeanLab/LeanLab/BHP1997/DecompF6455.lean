/-
Decomposition of `Fable1129M1Lemma34Three.leaf_lemma34_range_shift` into the two dyadic
bands between the base height and the height with the constant factor four. The assembly
has the sealed statement verbatim and has no sorry. The two band estimates remain as LEAF
statements for further work.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1Lemma34Three

namespace LeanLab.BHP1997.DecompF6455
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124 Fable1129M1Kept Fable1129M1Lemma34
open scoped BigOperators
open MeasureTheory

/-- LEAF: The base height, the midpoint height with factor two, and the final height with
factor four are ordered. This is the elementary exponent comparison used to cut the window
into two bands. The test case is `x = 1`, where all three heights equal one.
-/
theorem leaf_F6455_mid_scale_order {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) {x : ℝ} (hx : 1 ≤ x) :
    (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) ≤
        (2 * x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) ∧
      (2 * x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) ≤
        scaleZ ε x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) := by
  have ha : 0 ≤ 1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε := by
    norm_num
    linarith
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx _
  have hY2 : x ^ (11 / 20 + ε) ≤ 2 * x ^ (11 / 20 + ε) := by
    nlinarith
  have h24 : 2 * x ^ (11 / 20 + ε) ≤ 4 * x ^ (11 / 20 + ε) := by
    nlinarith
  constructor
  · exact Real.rpow_le_rpow hY0 hY2 ha
  · unfold scaleZ shortY
    exact Real.rpow_le_rpow (by positivity) h24 ha

/-- LEAF: The coefficient over the full window is the sum of the coefficients over its lower
and upper bands. This is a finite-sum bookkeeping identity. The test case is `k = 1`, whose
divisor sum has one empty contribution.
-/
theorem leaf_F6455_window_split {ε : ℝ} (a : ℝ → ℕ → ℝ) (c : ℝ → ℕ → ℝ)
    (hc : ∀ x k, c x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) < (n : ℝ) ∧
          (n : ℝ) ≤ scaleZ ε x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * upperRough (k / n)
          (scaleZ ε x ^ ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε))) :
    ∀ x k, c x k =
      (∑ n ∈ k.divisors.filter (fun n : ℕ =>
            (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) < (n : ℝ) ∧
            (n : ℝ) ≤ (2 * x ^ (11 / 20 + ε)) ^
              (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
          a x n * upperRough (k / n)
            (scaleZ ε x ^ ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε))) +
      (∑ n ∈ k.divisors.filter (fun n : ℕ =>
            (2 * x ^ (11 / 20 + ε)) ^
              (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) < (n : ℝ) ∧
            (n : ℝ) ≤ scaleZ ε x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
          a x n * upperRough (k / n)
            (scaleZ ε x ^ ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε))) := by
  intro x k
  rw [hc]
  have hset : k.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) < (n : ℝ) ∧
        (n : ℝ) ≤ scaleZ ε x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)) =
      (k.divisors.filter (fun n : ℕ =>
            (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) < (n : ℝ) ∧
            (n : ℝ) ≤ (2 * x ^ (11 / 20 + ε)) ^
              (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))) ∪
        (k.divisors.filter (fun n : ℕ =>
            (2 * x ^ (11 / 20 + ε)) ^
              (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) < (n : ℝ) ∧
            (n : ℝ) ≤ scaleZ ε x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hn, hnW⟩
      rcases le_or_lt (n : ℝ)
          (2 * x ^ (11 / 20 + ε)) ^
            (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) with hnM | hnM
      · exact Or.inl ⟨hn, ⟨hnW.1, hnM⟩⟩
      · exact Or.inr ⟨hn, ⟨hnM, hnW.2⟩⟩
    · rintro (⟨hn, hnL⟩ | ⟨hn, hnU⟩)
      · exact ⟨hn, ⟨hnL.1, hnL.2⟩⟩
      · exact ⟨hn, ⟨lt_of_not_ge hnU.1, hnU.2⟩⟩
  have hdis : Disjoint
      (k.divisors.filter (fun n : ℕ =>
        (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) < (n : ℝ) ∧
        (n : ℝ) ≤ (2 * x ^ (11 / 20 + ε)) ^
          (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)))
      (k.divisors.filter (fun n : ℕ =>
        (2 * x ^ (11 / 20 + ε)) ^
          (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) < (n : ℝ) ∧
        (n : ℝ) ≤ scaleZ ε x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))) := by
    rw [Finset.disjoint_left]
    intro n hnL hnU
    exact (not_le_of_gt hnU.1) hnL.2
  rw [hset, Finset.sum_union hdis]

/-- LEAF: The lower dyadic band of the window has the full logarithmic mean square estimate.
The band runs from the base height to the height with factor two. The test case is the empty
band at `x = 1`, whose filter contains no natural number.
-/
theorem leaf_F6455_lower_band (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℝ)
    (hc : ∀ x k, c x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) < (n : ℝ) ∧
          (n : ℝ) ≤ (2 * x ^ (11 / 20 + ε)) ^
            (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * upperRough (k / n)
          (scaleZ ε x ^ ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε))) :
    Full52Paper ε c := by
  sorry

/-- LEAF: The upper dyadic band of the window has the full logarithmic mean square estimate.
The band runs from the height with factor two to the final height with factor four. The test
case is the empty band at `x = 1`, whose filter contains no natural number.
-/
theorem leaf_F6455_upper_band (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℝ)
    (hc : ∀ x k, c x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (2 * x ^ (11 / 20 + ε)) ^
            (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) < (n : ℝ) ∧
          (n : ℝ) ≤ scaleZ ε x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * upperRough (k / n)
          (scaleZ ε x ^ ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε))) :
    Full52Paper ε c := by
  sorry

/-- The sealed range-shift statement, assembled from the lower and upper band estimates and
the exact finite-sum split. The statement is copied character for character from the target.
-/
theorem leaf_lemma34_range_shift_F6455 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℝ)
    (hc : ∀ x k, c x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) < (n : ℝ) ∧
          (n : ℝ) ≤ scaleZ ε x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * upperRough (k / n)
          (scaleZ ε x ^ ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε))) :
    Full52Paper ε c := by
  let c₀ : ℝ → ℕ → ℝ := fun x k => ∑ n ∈ k.divisors.filter (fun n : ℕ =>
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) < (n : ℝ) ∧
      (n : ℝ) ≤ (2 * x ^ (11 / 20 + ε)) ^
        (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
    a x n * upperRough (k / n)
      (scaleZ ε x ^ ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε))
  let c₁ : ℝ → ℕ → ℝ := fun x k => ∑ n ∈ k.divisors.filter (fun n : ℕ =>
      (2 * x ^ (11 / 20 + ε)) ^
        (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) < (n : ℝ) ∧
      (n : ℝ) ≤ scaleZ ε x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
    a x n * upperRough (k / n)
      (scaleZ ε x ^ ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε))
  have h₀ := leaf_F6455_lower_band h4 h9 hε hε8 a ha c₀ (fun _ _ => rfl)
  have h₁ := leaf_F6455_upper_band h4 h9 hε hε8 a ha c₁ (fun _ _ => rfl)
  have hsplit := leaf_F6455_window_split a c hc
  refine full52_congr (full52_add h₀ h₁) ⟨0, fun x _ k _ => ?_⟩
  exact hsplit x k

end LeanLab.BHP1997.DecompF6455
