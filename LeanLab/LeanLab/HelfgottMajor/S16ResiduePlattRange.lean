import LeanLab.HelfgottArcs.Statements
import LeanLab.HelfgottMajor.ResidueZeros123

/-!
# S16: the logarithmic derivative bounds of pages 35 to 37 on the verified range

P0014, Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4. Lemma 4.2, page 35,
assumes that all non-trivial zeros of `L(s, χ)` with ordinate of absolute value at most `5/8`
lie on the critical line. The two sealed leaves `SplitGaussian123.log_derivative_norm_le` and
`SplitGaussian123.residue_log_derivative_bound` state the consequences drawn on pages 36 and 37
for every primitive character and without that hypothesis; they are off the closure of
Theorem 1.1 and DOUBTFUL, since as stated they would exclude Siegel zeros, see
`notes/fable-20261129/HelfgottMajor-S16-leaf-audit.md`.

The paper never needs them in that generality. In the proof of Theorem 1.1, section 4.6,
page 56, the conductor is at most `300000`, and the verification of GRH up to `T_q`,
section 1.2, page 6, with `T_q ≥ 200 > 5/8`, supplies the hypothesis of Lemma 4.2. This file
states and proves the two bounds, and Lemma 4.2 itself, in exactly that form: for the
conductors covered by `HelfgottArcs.HelfgottInput`, from that named input.

* `low_zeros_of_helfgottInput`: the hypothesis of Lemma 4.2 from the input. Proved.
* `lemma_4_2_of_helfgottInput`: Lemma 4.2 on the verified range. Proved, CONDITIONAL ON
  the hypothesis `HelfgottInput` only.
* `log_derivative_norm_le_of_helfgottInput`, `residue_log_derivative_bound_of_helfgottInput`:
  the conclusions of the two sealed leaves, verbatim, on the verified range. CONDITIONAL ON
  `HelfgottInput` and on the sealed display 4.20 leaf under `Residue123.charSumMax_le`.

No sorry in this file, no new definition. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16ResiduePlattRange
open Real LeanLab.HelfgottArcs

/-- P0014 section 1.2, page 6, and section 4.6, page 56, feeding Lemma 4.2, page 35: for a
primitive character whose conductor is in the verified range, odd `q ≤ 3 · 10^5` or even
`q ≤ 4 · 10^5`, every zero in the open critical strip with `|Im s| ≤ 5/8` has real part `1/2`,
because `5/8` is below both verified heights `10^8 / q` and `200 + 7.5 · 10^7 / q`. Proved from
the named input. -/
theorem low_zeros_of_helfgottInput (hG : HelfgottInput) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hrange : (¬ Even q ∧ q ≤ 300000) ∨ (Even q ∧ q ≤ 400000)) :
    ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ 5 / 8 → s.re = 1 / 2 := by
  intro s hs h0 h1 him
  have hG' := hG
  unfold HelfgottInput at hG'
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  refine hG' q χ hχ s hs h0 h1 ?_
  rcases hrange with ⟨hodd, hq3⟩ | ⟨hev, hq4⟩
  · left
    refine ⟨hodd, hq3, him.trans ?_⟩
    have hqle : (q : ℝ) ≤ 300000 := by exact_mod_cast hq3
    rw [le_div_iff₀ hqpos]
    have h8 : (10 : ℝ) ^ 8 = 100000000 := by norm_num
    rw [h8]
    linarith
  · right
    refine ⟨hev, hq4, him.trans ?_⟩
    refine le_trans ?_ (le_max_right _ _)
    have hnn : (0 : ℝ) ≤ 7.5e7 / (q : ℝ) := div_nonneg (by norm_num) hqpos.le
    linarith

/-- P0014 Lemma 4.2, pages 35 and 36, on the verified range: for `χ` primitive of conductor
`q > 1` in the range of the GRH verification, `|L'(1, χ) / L(1, χ)| ≤ 5/2 log M(q) + c` with
`M(q)` the largest partial character sum and `c = 15.07017`. The zero hypothesis of the lemma
is supplied by the named input, as in section 4.6, page 56. Proved from
`Residue123.lemma_4_2`. -/
theorem lemma_4_2_of_helfgottInput (hG : HelfgottInput) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1)
    (hrange : (¬ Even q ∧ q ≤ 300000) ∨ (Even q ∧ q ≤ 400000)) :
    ‖deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤
      5 / 2 * Real.log ((⨆ n : ℕ, ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖)) + 15.07017 :=
  Residue123.lemma_4_2 χ hχ hq (low_zeros_of_helfgottInput hG χ hχ hrange)

/-- P0014 pages 36 and 37, Lemma 4.2 with display 4.21, on the verified range: the conclusion
of the sealed leaf `SplitGaussian123.log_derivative_norm_le`, verbatim, for the conductors of
the GRH verification, where the zero hypothesis that the leaf drops is supplied by the named
input. From `Residue123.log_derivative_norm_le_of_zeros`. -/
theorem log_derivative_norm_le_of_helfgottInput (hG : HelfgottInput) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1)
    (hrange : (¬ Even q ∧ q ≤ 300000) ∨ (Even q ∧ q ≤ 400000)) :
    ‖deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤
      2 * log q + 15.07017 :=
  Residue123.log_derivative_norm_le_of_zeros χ hχ hq
    (low_zeros_of_helfgottInput hG χ hχ hrange)

/-- P0014 pages 36 and 37, the display before 4.23, on the verified range: the conclusion of
the sealed leaf `SplitGaussian123.residue_log_derivative_bound`, verbatim, for the conductors
of the GRH verification. From `ResidueZeros123.residue_log_derivative_bound_of_zeros`. -/
theorem residue_log_derivative_bound_of_helfgottInput (hG : HelfgottInput) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1)
    (hrange : (¬ Even q ∧ q ≤ 300000) ∨ (Even q ∧ q ≤ 400000)) :
    ‖((log (2 * π / q) + Real.eulerMascheroniConstant : ℝ) : ℂ) -
      deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤
      3 * log q + 15.289 :=
  ResidueZeros123.residue_log_derivative_bound_of_zeros χ hχ hq
    (low_zeros_of_helfgottInput hG χ hχ hrange)

/-- Match check: on the verified range and under the input, the conclusion is exactly that of
the sealed leaf `SplitGaussian123.log_derivative_norm_le`. -/
example (hG : HelfgottInput) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1)
    (hrange : (¬ Even q ∧ q ≤ 300000) ∨ (Even q ∧ q ≤ 400000)) :
    type_of% (SplitGaussian123.log_derivative_norm_le χ hχ hq) :=
  log_derivative_norm_le_of_helfgottInput hG χ hχ hq hrange

/-- Match check for `SplitGaussian123.residue_log_derivative_bound`. -/
example (hG : HelfgottInput) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1)
    (hrange : (¬ Even q ∧ q ≤ 300000) ∨ (Even q ∧ q ≤ 400000)) :
    type_of% (SplitGaussian123.residue_log_derivative_bound χ hχ hq) :=
  residue_log_derivative_bound_of_helfgottInput hG χ hχ hq hrange

end LeanLab.HelfgottMajor.S16ResiduePlattRange

#print axioms LeanLab.HelfgottMajor.S16ResiduePlattRange.low_zeros_of_helfgottInput
#print axioms LeanLab.HelfgottMajor.S16ResiduePlattRange.lemma_4_2_of_helfgottInput
#print axioms LeanLab.HelfgottMajor.S16ResiduePlattRange.log_derivative_norm_le_of_helfgottInput
#print axioms LeanLab.HelfgottMajor.S16ResiduePlattRange.residue_log_derivative_bound_of_helfgottInput
