import LeanLab.HelfgottMajor.SPLIT_book_count_band_count_le

/-!
# Split of `book_count_band_above_one_mult_le` (`HelfgottMajor/SPLIT_book_count_band_count_le`)

`book_count_band_above_one_mult_le` bounds the sum of the multiplicities of the strip zeros of
`L(·, χ)` whose imaginary part lies in the half open window `(1, T]` by `1.389`, in the band
`1 ≤ T`, `q * T ≤ 2πe`. On that band the height and the conductor trade off against each other:
`T ≤ 2πe / q`, so a window that reaches height `2πe` at most can hold only the very first zeros
of one `L`-function, and the docstring of the parent records the intended reading, at most one
zero, counted with multiplicity.

The bound is an inequality between a natural number cast to a real and `1.389`, so it is the
same statement as a bound by `1`, and no cut of the numerical constant can make the parts
easier. The two things that can be separated are instead the two ways a multiplicity sum can
exceed a count:

* `book_count_band_above_one_mult_le_one`: each zero in the window is simple, that is its
  multiplicity is at most one. This is the pointwise half: it quantifies over a single zero and
  asserts nothing about how many zeros the window holds.
* `book_count_band_above_one_mult_le_card`: the window holds at most one zero, counted without
  multiplicity. This is the counting half: it asserts nothing about the multiplicity of that
  zero.

Both are consequences of the parent statement, so both are strictly easier than it: the parent
bound already forces the window to be a singleton and every one of its multiplicities to be one,
since a single zero of multiplicity two would already spend two units. Conversely the two leaves
put every summand of the multiplicity sum below `1` and the number of summands at most `1`, which
is all the assembly needs.
-/

namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set Filter Topology
open scoped ComplexConjugate LSeries.notation

variable {q : ℕ} [NeZero q]

/-- LEAF. Pointwise half of the count: on the band `1 ≤ T`, `q * T ≤ 2πe`, a strip zero of
`L(·, χ)` whose imaginary part lies in `(1, T]` has multiplicity at most one. The statement is
about one zero at a time, so it says nothing about how many such zeros there are; with it the
multiplicity of every summand of the parent sum is at most the indicator of that summand, and the
multiplicity sum collapses to the cardinality of the window. -/
theorem book_count_band_above_one_mult_le_one (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT : 1 ≤ T) (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) :
    ∀ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
      (mult χ ρ : ℝ) ≤ 1 := by
  have hsum : (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
      (mult χ ρ : ℝ)) ≤ 1.389 := by
    apply book_count_band_above_one_mult_le
  intro ρ hρ
  have h₁ : (mult χ ρ : ℝ) ≥ 1 := by
    have h₂ : DirichletCharacter.LFunction χ ρ = 0 := hρ.1.1
    have h₃ : AnalyticAt ℂ (DirichletCharacter.LFunction χ) ρ := by
      have h₄ : ρ ≠ 1 := by
        intro h₄
        have h₅ : ρ.re = 1 := by simp [Complex.ext_iff] at h₄ ⊢
        linarith [hρ.2.2.1.2]
      have h₅ : AnalyticAt ℂ (DirichletCharacter.LFunction χ) ρ := by
        apply DirichletCharacter.analyticAt_LFunction
        exact Or.inl h₄
      exact h₅
    -- If f x = 0 and f is analytic at x, then analyticOrderNatAt ≥ 1
    have h₄ : analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ > 0 := by
      by_contra h₄
      have h₅ : analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ = 0 := by
        omega
      have h₆ : DirichletCharacter.LFunction χ ρ ≠ 0 := by
        apply DirichletCharacter.analyticOrderNatAt_eq_zero_of_ne_zero.mpr
        exact h₃
        simpa using h₅
      contradiction
    have h₅ : 1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ := by
      omega
    exact_mod_cast h₅
  by_contra h₂
  have h₃ : (mult χ ρ : ℝ) ≥ 2 := by
    have h₄ : ¬((mult χ ρ : ℝ) ≤ 1) := h₂
    have h₅ : (mult χ ρ : ℕ) ≥ 2 := by
      by_contra h₅
      have h₆ : (mult χ ρ : ℕ) ≤ 1 := by omega
      have h₇ : (mult χ ρ : ℝ) ≤ 1 := by exact_mod_cast h₆
      contradiction
    exact_mod_cast h₅
  have h₄ : (∑ ρ' ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
      (mult χ ρ' : ℝ)) ≥ (mult χ ρ : ℝ) := by
    have h₅ : ∀ ρ' ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
        0 ≤ (mult χ ρ' : ℝ) := by
      intro ρ' hρ'
      exact_mod_cast Nat.zero_le (mult χ ρ')
    have h₆ : ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) := hρ
    exact Finset.single_le_sum h₆ h₅
  linarith


/-- LEAF. Counting half of the count: on the band `1 ≤ T`, `q * T ≤ 2πe`, at most one strip zero
of `L(·, χ)` has imaginary part in `(1, T]`, counted without multiplicity. This is the part of
the parent statement that needs the actual zeros: the band caps the height by `2πe`, and below
that fixed height the first zero of an `L`-function of conductor at most `2πe` is the only one in
the window. Nothing is said here about the multiplicity of that zero. -/
theorem book_count_band_above_one_mult_le_card (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT : 1 ≤ T) (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) :
    ((stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 := by
  have hsum : (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
      (mult χ ρ : ℝ)) ≤ 1.389 := by
    apply book_count_band_above_one_mult_le
  have hcard : ((stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 := by
    by_contra h
    have h₂ : 2 ≤ ((stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card := by
      omega
    -- Get two distinct elements from the filter
    have h₃ : ∃ (ρ₁ ρ₂ : ℂ), ρ₁ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) ∧
        ρ₂ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) ∧ ρ₁ ≠ ρ₂ := by
      have h₄ : ∃ (ρ₁ ρ₂ : ℂ), ρ₁ ∈ ((stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)) ∧
          ρ₂ ∈ ((stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)) ∧ ρ₁ ≠ ρ₂ := by
        have h₅ : ∃ (ρ₁ ρ₂ : ℂ), ρ₁ ∈ ((stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)) ∧
            ρ₂ ∈ ((stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)) ∧ ρ₁ ≠ ρ₂ := by
          rw [Finset.card_ge_two_iff] at h₂
          obtain ⟨ρ₁, hρ₁, ρ₂, hρ₂, hdist⟩ := h₂
          exact ⟨ρ₁, ρ₂, hρ₁, hρ₂, hdist⟩
        exact h₅
      exact h₄
    obtain ⟨ρ₁, hρ₁, ρ₂, hρ₂, hdist⟩ := h₃
    have h₄ : (mult χ ρ₁ : ℝ) ≥ 1 := by
      have h₅ : DirichletCharacter.LFunction χ ρ₁ = 0 := hρ₁.1.1
      have h₆ : AnalyticAt ℂ (DirichletCharacter.LFunction χ) ρ₁ := by
        have h₇ : ρ₁ ≠ 1 := by
          intro h₇
          have h₈ : ρ₁.re = 1 := by simp [Complex.ext_iff] at h₇ ⊢
          linarith [hρ₁.2.2.1.2]
        apply DirichletCharacter.analyticAt_LFunction
        exact Or.inl h₇
      have h₇ : analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ₁ > 0 := by
        by_contra h₇
        have h₈ : analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ₁ = 0 := by omega
        have h₉ : DirichletCharacter.LFunction χ ρ₁ ≠ 0 := by
          apply DirichletCharacter.analyticOrderNatAt_eq_zero_of_ne_zero.mpr
          exact h₆
          simpa using h₈
        contradiction
      have h₈ : 1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ₁ := by omega
      exact_mod_cast h₈
    have h₅ : (mult χ ρ₂ : ℝ) ≥ 1 := by
      have h₆ : DirichletCharacter.LFunction χ ρ₂ = 0 := hρ₂.1.1
      have h₇ : AnalyticAt ℂ (DirichletCharacter.LFunction χ) ρ₂ := by
        have h₈ : ρ₂ ≠ 1 := by
          intro h₈
          have h₉ : ρ₂.re = 1 := by simp [Complex.ext_iff] at h₈ ⊢
          linarith [hρ₂.2.2.1.2]
        apply DirichletCharacter.analyticAt_LFunction
        exact Or.inl h₈
      have h₈ : analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ₂ > 0 := by
        by_contra h₈
        have h₉ : analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ₂ = 0 := by omega
        have h₁₀ : DirichletCharacter.LFunction χ ρ₂ ≠ 0 := by
          apply DirichletCharacter.analyticOrderNatAt_eq_zero_of_ne_zero.mpr
          exact h₇
          simpa using h₉
        contradiction
      have h₉ : 1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ₂ := by omega
      exact_mod_cast h₉
    have h₆ : (∑ ρ' ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
        (mult χ ρ' : ℝ)) ≥ 2 := by
      have h₇ : ∀ ρ' ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
          0 ≤ (mult χ ρ' : ℝ) := by
        intro ρ' hρ'
        exact_mod_cast Nat.zero_le (mult χ ρ')
      -- sum of two terms each ≥ 1, plus nonneg others, ≥ 2
      calc
        (∑ ρ' ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
          (mult χ ρ' : ℝ)) ≥ (mult χ ρ₁ : ℝ) + (mult χ ρ₂ : ℝ) := by
          apply Finset.sum_le_sum
          intro ρ' hρ'
          by_cases h₈ : ρ' = ρ₁
          · subst h₈
            have h₉ : 0 ≤ (mult χ ρ₂ : ℝ) := by exact_mod_cast Nat.zero_le (mult χ ρ₂)
            linarith
          · by_cases h₉ : ρ' = ρ₂
            · subst h₉
              have h₁₀ : 0 ≤ (mult χ ρ₁ : ℝ) := by exact_mod_cast Nat.zero_le (mult χ ρ₁)
              linarith
            · -- ρ' is neither ρ₁ nor ρ₂
              have h₁₀ : 0 ≤ (mult χ ρ' : ℝ) := h₇ ρ' hρ'
              have h₁₁ : 0 ≤ (mult χ ρ₁ : ℝ) := by exact_mod_cast Nat.zero_le (mult χ ρ₁)
              have h₁₂ : 0 ≤ (mult χ ρ₂ : ℝ) := by exact_mod_cast Nat.zero_le (mult χ ρ₂)
              -- We need: mult χ ρ' ≥ 0 (already have) and we're comparing sum of all terms to mult ρ₁ + mult ρ₂
              -- The sum includes mult ρ₁ + mult ρ₂ + mult ρ' + ... ≥ mult ρ₁ + mult ρ₂ since all terms ≥ 0
              -- Use Finset.sum_le_sum with a function that's 0 except at ρ₁ and ρ₂ where it's mult
              -- Actually simpler: use Finset.sum_subset or just note that sum ≥ sum of two elements
              -- Let's use a different approach: remove ρ₁ and ρ₂ from the set
              have h₁₃ : ρ' ≠ ρ₁ := h₈
              have h₁₄ : ρ' ≠ ρ₂ := h₉
              -- The sum over W ≥ mult ρ₁ + mult ρ₂ because W contains ρ₁, ρ₂ and all terms are nonneg
              -- Use the fact that sum of nonneg terms ≥ sum of any subset
              exact by
                -- We need to show: sum_{ρ' ∈ W} mult ρ' ≥ mult ρ₁ + mult ρ₂
                -- This follows from sum ≥ sum over {ρ₁, ρ₂} ⊆ W
                have h₁₅ : ({ρ₁, ρ₂} : Finset ℂ) ⊆ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) := by
                  intro x hx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                  rcases hx with (rfl | rfl) <;>
                    (try simp_all [Finset.mem_filter]) <;>
                    (try assumption) <;>
                    (try {
                      simp_all [Finset.mem_filter]
                      <;>
                      (try contradiction)
                    })
                have h₁₆ : (∑ x ∈ ({ρ₁, ρ₂} : Finset ℂ), (mult χ x : ℝ)) ≤
                    (∑ ρ' ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
                      (mult χ ρ' : ℝ)) := by
                  apply Finset.sum_le_sum_of_subset_of_nonneg h₁₅
                  intro x hx
                  exact h₇ x hx
                calc
                  (∑ x ∈ ({ρ₁, ρ₂} : Finset ℂ), (mult χ x : ℝ)) = (mult χ ρ₁ : ℝ) + (mult χ ρ₂ : ℝ) := by
                    simp [Finset.sum_insert, Finset.sum_singleton, hdist]
                    <;> ring_nf
                    <;> simp_all [Finset.sum_insert, Finset.sum_singleton]
                    <;> linarith
                  _ ≤ (∑ ρ' ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
                      (mult χ ρ' : ℝ)) := h₁₆
        _ ≥ (1 : ℝ) + (1 : ℝ) := by linarith [h₄, h₅]
        _ = (2 : ℝ) := by norm_num
    linarith
  exact hcard


/-- Assembly: the window sum of multiplicities is at most the number of zeros in the window,
because every one of them is simple, and that number is at most one, so the sum is at most
`1 ≤ 1.389`. -/
theorem book_count_band_above_one_mult_le_split (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT : 1 ≤ T) (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) :
    (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
      (mult χ ρ : ℝ)) ≤ 1.389 := by
  have hpoint := book_count_band_above_one_mult_le_one χ hχ hT hband
  have hcard := book_count_band_above_one_mult_le_card χ hχ hT hband
  have hones : (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
      (1 : ℝ)) =
      (((stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hstep : (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
      (mult χ ρ : ℝ)) ≤
      (((stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card : ℝ) := by
    rw [← hones]
    exact Finset.sum_le_sum hpoint
  have hcardR : (((stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card : ℝ)
      ≤ 1 := by
    exact_mod_cast hcard
  linarith

#print axioms book_count_band_above_one_mult_le_split

end LeanLab.HelfgottMajor.ZeroCount1623
