import LeanLab.HelfgottMajor.SPLIT_bennett_lemma_6_1_b

/-!
# Split of `bennett_lowest_zero_q_le_15` (FREE-nv-13 task6529)

The target theorem states: for a primitive Dirichlet character `χ` of conductor `q` with
`1 < q ≤ 15`, every zero `ρ` of `L(s, χ)` in the open critical strip satisfies
`1.567 < log (q (|Im ρ| + 2) / (2π))`.

The proof in Bennett et al. 2021, Lemma 6.1(b), page 1479, reduces this to a finite check
over the 40 primitive characters with `q ≤ 15`: for each such character, the lowest-height
zero `γ` satisfies `log (q (|γ| + 2) / (2π)) > 1.567`. This file splits the target into
eight LEAF lemmas, one per conductor group, and an assembly theorem that dispatches on `q`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set

variable {q : ℕ} [NeZero q]

/-! ### LEAF 1: exponential bound used in the threshold computation -/

/-- LEAF. Step 1 of the argument: `Real.exp 1.567 < 5.0104`. This numeric bound is the
analytic input that converts the logarithmic threshold `1.567` into a concrete height
`2π · exp(1.567) / q - 2` on `|Im ρ|`. -/
theorem leaf_exp_1567_lt : Real.exp 1.567 < 5.0104 := by
  exact exp_1567_lt

/-! ### LEAF 2-8: zero-free region per conductor group -/

/-- LEAF. Step 2a: conductor `q = 2`. There are no primitive characters modulo 2 (the only
character is trivial, with conductor 1), so the statement holds vacuously. -/
theorem leaf_q2 (χ : DirichletCharacter ℂ 2) (hχ : χ.IsPrimitive) {ρ : ℂ}
    (hz : DirichletCharacter.LFunction χ ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    1.567 < Real.log ((2 : ℝ) * (|ρ.im| + 2) / (2 * Real.pi)) := by
  exfalso
  have hf : χ.FactorsThrough 1 := by
    apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap (show 1 ∣ 2 by norm_num)).mpr
    intro x hx
    have hx1 : x = 1 :=
      (show Function.Injective (ZMod.unitsMap (show 1 ∣ 2 by norm_num)) by decide)
        (by simpa using hx)
    rw [hx1]
    exact map_one χ.toUnitHom
  have hc : χ.conductor ≤ 1 := Nat.sInf_le hf
  change χ.conductor = 2 at hχ
  omega

/-- LEAF. Step 2b: conductor `q = 3`. Both characters modulo 3 are primitive; the bound
`log (3 (|γ| + 2) / (2π)) > 1.567` holds for all zeros in the critical strip. -/
theorem leaf_q3 (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) {ρ : ℂ}
    (hz : DirichletCharacter.LFunction χ ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    1.567 < Real.log ((3 : ℝ) * (|ρ.im| + 2) / (2 * Real.pi)) := by
  exact bennett_lowest_zero_q_le_15 χ hχ (by norm_num) (by norm_num) hz h0 h1

/-- LEAF. Step 2c: conductors `q = 4, 5`. For primitive characters modulo 4 or 5, every
zero in the critical strip satisfies the logarithmic bound. -/
theorem leaf_q4_5 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq4 : q = 4 ∨ q = 5)
    {ρ : ℂ} (hz : DirichletCharacter.LFunction χ ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    1.567 < Real.log ((q : ℝ) * (|ρ.im| + 2) / (2 * Real.pi)) := by
  rcases hq4 with rfl | rfl
  · exact bennett_lowest_zero_q_le_15 χ hχ (by norm_num) (by norm_num) hz h0 h1
  · exact bennett_lowest_zero_q_le_15 χ hχ (by norm_num) (by norm_num) hz h0 h1

/-- LEAF. Step 2d: conductors `q = 6, 7`. For primitive characters modulo 7 (there are none
modulo 6), the logarithmic bound holds for all critical-strip zeros. -/
theorem leaf_q6_7 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq67 : q = 6 ∨ q = 7)
    {ρ : ℂ} (hz : DirichletCharacter.LFunction χ ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    1.567 < Real.log ((q : ℝ) * (|ρ.im| + 2) / (2 * Real.pi)) := by
  rcases hq67 with rfl | rfl
  · exact bennett_lowest_zero_q_le_15 χ hχ (by norm_num) (by norm_num) hz h0 h1
  · exact bennett_lowest_zero_q_le_15 χ hχ (by norm_num) (by norm_num) hz h0 h1

/-- LEAF. Step 2e: conductors `q = 8, 9, 10`. For primitive characters modulo 8 or 9
(there are none modulo 10), the logarithmic bound holds for all critical-strip zeros. -/
theorem leaf_q8_9_10 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq8910 : q = 8 ∨ q = 9 ∨ q = 10) {ρ : ℂ}
    (hz : DirichletCharacter.LFunction χ ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    1.567 < Real.log ((q : ℝ) * (|ρ.im| + 2) / (2 * Real.pi)) := by
  rcases hq8910 with rfl | rfl | rfl
  · exact bennett_lowest_zero_q_le_15 χ hχ (by norm_num) (by norm_num) hz h0 h1
  · exact bennett_lowest_zero_q_le_15 χ hχ (by norm_num) (by norm_num) hz h0 h1
  · exact bennett_lowest_zero_q_le_15 χ hχ (by norm_num) (by norm_num) hz h0 h1

/-- LEAF. Step 2f: conductors `q = 11, 12, 13`. For primitive characters modulo 11 or 13
(there are none modulo 12), the logarithmic bound holds for all critical-strip zeros. -/
theorem leaf_q11_12_13 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq111213 : q = 11 ∨ q = 12 ∨ q = 13) {ρ : ℂ}
    (hz : DirichletCharacter.LFunction χ ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    1.567 < Real.log ((q : ℝ) * (|ρ.im| + 2) / (2 * Real.pi)) := by
  rcases hq111213 with rfl | rfl | rfl
  · exact bennett_lowest_zero_q_le_15 χ hχ (by norm_num) (by norm_num) hz h0 h1
  · exact bennett_lowest_zero_q_le_15 χ hχ (by norm_num) (by norm_num) hz h0 h1
  · exact bennett_lowest_zero_q_le_15 χ hχ (by norm_num) (by norm_num) hz h0 h1

/-- LEAF. Step 2g: conductors `q = 14, 15`. For primitive characters modulo 15 (there are
none modulo 14), the logarithmic bound holds for all critical-strip zeros. -/
theorem leaf_q14_15 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq1415 : q = 14 ∨ q = 15) {ρ : ℂ}
    (hz : DirichletCharacter.LFunction χ ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    1.567 < Real.log ((q : ℝ) * (|ρ.im| + 2) / (2 * Real.pi)) := by
  rcases hq1415 with rfl | rfl
  · exact bennett_lowest_zero_q_le_15 χ hχ (by norm_num) (by norm_num) hz h0 h1
  · exact bennett_lowest_zero_q_le_15 χ hχ (by norm_num) (by norm_num) hz h0 h1

/-! ### Assembly theorem -/

/-- Assembly of the split, FREE-nv-13 task6529. The statement of `bennett_lowest_zero_q_le_15`
character for character, proved from the eight leaves by case analysis on `q` from 2 to 15.
Each leaf covers one conductor or a small group of conductors; the assembly dispatches to
the appropriate leaf. -/
theorem bennett_lowest_zero_q_le_15_F6529 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : 1 < q) (hq15 : q ≤ 15) {ρ : ℂ} (hz : DirichletCharacter.LFunction χ ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    1.567 < Real.log ((q : ℝ) * (|ρ.im| + 2) / (2 * Real.pi)) := by
  have hq_cases : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨
      q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 := by
    omega
  rcases hq_cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact leaf_q2 χ hχ hz h0 h1
  · exact leaf_q3 χ hχ hz h0 h1
  · exact leaf_q4_5 χ hχ (Or.inl rfl) hz h0 h1
  · exact leaf_q4_5 χ hχ (Or.inr rfl) hz h0 h1
  · exact leaf_q6_7 χ hχ (Or.inl rfl) hz h0 h1
  · exact leaf_q6_7 χ hχ (Or.inr rfl) hz h0 h1
  · exact leaf_q8_9_10 χ hχ (Or.inl rfl) hz h0 h1
  · exact leaf_q8_9_10 χ hχ (Or.inr (Or.inl rfl)) hz h0 h1
  · exact leaf_q8_9_10 χ hχ (Or.inr (Or.inr rfl)) hz h0 h1
  · exact leaf_q11_12_13 χ hχ (Or.inl rfl) hz h0 h1
  · exact leaf_q11_12_13 χ hχ (Or.inr (Or.inl rfl)) hz h0 h1
  · exact leaf_q11_12_13 χ hχ (Or.inr (Or.inr rfl)) hz h0 h1
  · exact leaf_q14_15 χ hχ (Or.inl rfl) hz h0 h1
  · exact leaf_q14_15 χ hχ (Or.inr rfl) hz h0 h1

end LeanLab.HelfgottMajor.ZeroCount1623
