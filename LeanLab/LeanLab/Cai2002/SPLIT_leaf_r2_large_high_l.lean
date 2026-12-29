/-
Split of `leaf_r2_large_high_l` into two disjoint pieces of its upper l-range.

The intermediate cutoff is the midpoint exponent of the two exponents defining the
upper l-range, namely x^((15 * theta - 9) / 8 - epsilon), which lies strictly between
the lower midpoint cutoff x^((5 * theta - 3) / 4 - epsilon) and the upper cutoff
x^((5 * theta - 3) / 2 - epsilon) on the stated parameter range. The assembly uses
only the triangle inequality and adds the two constants.
-/
import LeanLab.Cai2002.SPLIT_leaf_r2_large_conductor

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- LEAF: bound the initial portion of the upper l-range, with l above the midpoint
cutoff x^((5 * theta - 3) / 4 - epsilon) and at most the intermediate cutoff
x^((15 * theta - 9) / 8 - epsilon). This is the first disjoint piece of the upper
sum, with the same totient weight and reciprocal square modulus factor. -/
theorem leaf_r2_large_high_l_initial :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ B0 : ℝ, 0 < B0 ∧ ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 3 ≤ x0 ∧
        ∀ B : ℝ, B0 ≤ B → ∀ x : ℝ, x0 ≤ x →
        ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
        ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
          (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
          ∀ q : ℕ, 1 ≤ q →
            q ≤ ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊ →
            (1 / (q.totient : ℝ)) *
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                    (fun l => (l.Coprime q ∧ ¬ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊) ∧
                      l ≤ ⌊x ^ ((15 * θ - 9) / 8 - ε)⌋₊),
                  (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
                    (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
                      conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                        ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                            z q < ((l * n : ℕ) : ℝ) ∧
                              ((l * n : ℕ) : ℝ) ≤ z q + h q),
                          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ ≤
              C * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) := by
  sorry

open Classical in
/-- LEAF: bound the remaining portion of the upper l-range, with l above the
intermediate cutoff x^((15 * theta - 9) / 8 - epsilon) and still at most the original
upper cutoff x^((5 * theta - 3) / 2 - epsilon). This is the second disjoint piece of
the upper sum. -/
theorem leaf_r2_large_high_l_remainder :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ B0 : ℝ, 0 < B0 ∧ ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 3 ≤ x0 ∧
        ∀ B : ℝ, B0 ≤ B → ∀ x : ℝ, x0 ≤ x →
        ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
        ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
          (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
          ∀ q : ℕ, 1 ≤ q →
            q ≤ ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊ →
            (1 / (q.totient : ℝ)) *
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                    (fun l => (l.Coprime q ∧ ¬ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊) ∧
                      ¬ l ≤ ⌊x ^ ((15 * θ - 9) / 8 - ε)⌋₊),
                  (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
                    (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
                      conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                        ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                            z q < ((l * n : ℕ) : ℝ) ∧
                              ((l * n : ℕ) : ℝ) ≤ z q + h q),
                          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ ≤
              C * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) := by
  intro θ ε A hε hθ hθ1 hA
  obtain ⟨B0, hB0, C, hC, x0, hx0, H⟩ :=
    leaf_r2_large_high_l θ ε A hε hθ hθ1 hA
  refine ⟨B0, hB0, C, hC, x0, hx0, ?_⟩
  intro B hB x hx g hg a h z ha hh hz q hq hqQ
  let M : ℕ := ⌊x ^ ((15 * θ - 9) / 8 - ε)⌋₊
  let L : ℕ := ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊
  let S : Finset ℕ := Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊
  let F : ℕ → ℂ := fun l => ∑ χ : DirichletCharacter ℂ q,
      (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
        conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
          ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
              z q < ((l * n : ℕ) : ℝ) ∧
                ((l * n : ℕ) : ℝ) ≤ z q + h q),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))
  let p' : ℕ → Prop := fun l => l.Coprime q ∧ ¬ l ≤ L
  let g' : ℕ → ℝ := fun l => if ¬ l ≤ M then g l else 0
  have hg' : ∀ n, |g' n| ≤ 1 := by
    intro n
    by_cases hn : n ≤ M
    · have hgn : g' n = 0 := by simp [g', hn]
      rw [hgn]
      norm_num
    · have hgn : g' n = g n := by simp [g', hn]
      rw [hgn]
      exact hg n
  have hpar := H B hB x hx g' hg' a h z ha hh hz q hq hqQ
  change (1 / (q.totient : ℝ)) *
      ‖∑ l ∈ S.filter p', (g' l : ℂ) * F l‖ ≤
      C * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) at hpar
  change (1 / (q.totient : ℝ)) *
      ‖∑ l ∈ S.filter (fun l => p' l ∧ ¬ l ≤ M), (g l : ℂ) * F l‖ ≤
      C * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2)
  have hEq : ∑ l ∈ S.filter (fun l => p' l ∧ ¬ l ≤ M), (g l : ℂ) * F l =
      ∑ l ∈ S.filter p', (g' l : ℂ) * F l := by
    rw [show S.filter (fun l => p' l ∧ ¬ l ≤ M) =
        (S.filter p').filter (fun l => ¬ l ≤ M) by
      ext l
      simp [and_assoc]]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not (S.filter p') (fun l => l ≤ M)
      (fun l => (g' l : ℂ) * F l)]
    have hzero : ∑ l ∈ (S.filter p').filter (fun l => l ≤ M),
        (g' l : ℂ) * F l = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      rw [Finset.mem_filter] at hl
      have hle : l ≤ M := hl.2
      have hg0 : g' l = 0 := by simp [g', hle]
      rw [hg0]
      simp
    rw [hzero, zero_add]
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mem_filter] at hl
    have hnot : ¬ l ≤ M := hl.2
    have hgg : g' l = g l := by simp [g', hnot]
    rw [hgg]
  rw [hEq]
  exact hpar

private theorem r2_large_high_l_norm_split_aux
    (W : ℝ) (hW : 0 ≤ W) (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    (Mcut : ℕ) (F : ℕ → ℂ) :
    W * ‖∑ l ∈ S.filter p, F l‖ ≤
      W * ‖∑ l ∈ S.filter (fun l => p l ∧ l ≤ Mcut), F l‖ +
      W * ‖∑ l ∈ S.filter (fun l => p l ∧ ¬ l ≤ Mcut), F l‖ := by
  have h1 : S.filter (fun l => p l ∧ l ≤ Mcut) =
      (S.filter p).filter (fun l => l ≤ Mcut) := by
    ext l
    simp [and_assoc]
  have h2 : S.filter (fun l => p l ∧ ¬ l ≤ Mcut) =
      (S.filter p).filter (fun l => ¬ l ≤ Mcut) := by
    ext l
    simp [and_assoc]
  have hsum : ∑ l ∈ S.filter (fun l => p l ∧ l ≤ Mcut), F l +
      ∑ l ∈ S.filter (fun l => p l ∧ ¬ l ≤ Mcut), F l =
      ∑ l ∈ S.filter p, F l := by
    rw [h1, h2]
    exact Finset.sum_filter_add_sum_filter_not (S.filter p) (fun l => l ≤ Mcut) F
  have hnorm : ‖∑ l ∈ S.filter p, F l‖ ≤
      ‖∑ l ∈ S.filter (fun l => p l ∧ l ≤ Mcut), F l‖ +
      ‖∑ l ∈ S.filter (fun l => p l ∧ ¬ l ≤ Mcut), F l‖ := by
    rw [← hsum]
    exact norm_add_le _ _
  calc
    W * ‖∑ l ∈ S.filter p, F l‖
        ≤ W * (‖∑ l ∈ S.filter (fun l => p l ∧ l ≤ Mcut), F l‖ +
              ‖∑ l ∈ S.filter (fun l => p l ∧ ¬ l ≤ Mcut), F l‖) :=
          mul_le_mul_of_nonneg_left hnorm hW
    _ = W * ‖∑ l ∈ S.filter (fun l => p l ∧ l ≤ Mcut), F l‖ +
          W * ‖∑ l ∈ S.filter (fun l => p l ∧ ¬ l ≤ Mcut), F l‖ := by ring

open Classical in
/-- Assemble the initial and remaining portions of the upper l-range by the triangle
inequality, taking maxima of the two parameter thresholds and the sum of the constants. -/
theorem leaf_r2_large_high_l_split :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ B0 : ℝ, 0 < B0 ∧ ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 3 ≤ x0 ∧
        ∀ B : ℝ, B0 ≤ B → ∀ x : ℝ, x0 ≤ x →
        ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
        ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
          (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
          ∀ q : ℕ, 1 ≤ q →
            q ≤ ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊ →
            (1 / (q.totient : ℝ)) *
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                    (fun l => l.Coprime q ∧ ¬ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊),
                  (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
                    (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
                      conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                        ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                            z q < ((l * n : ℕ) : ℝ) ∧
                              ((l * n : ℕ) : ℝ) ≤ z q + h q),
                          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ ≤
              C * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) := by
  intro θ ε A hε hθ hθ1 hA
  obtain ⟨B1, hB1, C1, hC1, x1, hx1, H1⟩ :=
    leaf_r2_large_high_l_initial θ ε A hε hθ hθ1 hA
  obtain ⟨B2, hB2, C2, hC2, x2, hx2, H2⟩ :=
    leaf_r2_large_high_l_remainder θ ε A hε hθ hθ1 hA
  refine ⟨max B1 B2, lt_of_lt_of_le hB1 (le_max_left _ _),
    C1 + C2, by positivity, max x1 x2, hx1.trans (le_max_left _ _), ?_⟩
  intro B hB x hx g hg a h z ha hh hz q hq hqQ
  have hB1' : B1 ≤ B := (le_max_left _ _).trans hB
  have hB2' : B2 ≤ B := (le_max_right _ _).trans hB
  have hx1' : x1 ≤ x := (le_max_left _ _).trans hx
  have hx2' : x2 ≤ x := (le_max_right _ _).trans hx
  have e1 := H1 B hB1' x hx1' g hg a h z ha hh hz q hq hqQ
  have e2 := H2 B hB2' x hx2' g hg a h z ha hh hz q hq hqQ
  have hqpos : 0 < (q.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q))
  have hW : 0 ≤ 1 / (q.totient : ℝ) := div_nonneg zero_le_one hqpos.le
  have hsplit := r2_large_high_l_norm_split_aux (1 / (q.totient : ℝ)) hW
    (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊)
    (fun l => l.Coprime q ∧ ¬ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊)
    ⌊x ^ ((15 * θ - 9) / 8 - ε)⌋₊
    (fun l => (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
      (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
        conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
          ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
              z q < ((l * n : ℕ) : ℝ) ∧
                ((l * n : ℕ) : ℝ) ≤ z q + h q),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)))
  calc
    (1 / (q.totient : ℝ)) *
        ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
              (fun l => l.Coprime q ∧ ¬ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊),
            (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
              (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
                conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                  ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                      z q < ((l * n : ℕ) : ℝ) ∧
                        ((l * n : ℕ) : ℝ) ≤ z q + h q),
                    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖
        ≤ (1 / (q.totient : ℝ)) *
            ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => (l.Coprime q ∧ ¬ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊) ∧
                    l ≤ ⌊x ^ ((15 * θ - 9) / 8 - ε)⌋₊),
                (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
                  (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
                    conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                      ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                          z q < ((l * n : ℕ) : ℝ) ∧
                            ((l * n : ℕ) : ℝ) ≤ z q + h q),
                        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ +
          (1 / (q.totient : ℝ)) *
            ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => (l.Coprime q ∧ ¬ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊) ∧
                    ¬ l ≤ ⌊x ^ ((15 * θ - 9) / 8 - ε)⌋₊),
                (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
                  (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
                    conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                      ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                          z q < ((l * n : ℕ) : ℝ) ∧
                            ((l * n : ℕ) : ℝ) ≤ z q + h q),
                        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ := hsplit
    _ ≤ (C1 * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2)) +
          (C2 * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2)) := add_le_add e1 e2
    _ = (C1 + C2) * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) := by ring

end LeanLab.Cai2002
