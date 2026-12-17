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
  intro ρ hρ
  have h := book_count_band_above_one_mult_le χ hχ hT hband
  have hnonneg : ∀ x ∈ (stripZeros_finite χ T).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), 0 ≤ (mult χ x : ℝ) := fun x _ => Nat.cast_nonneg _
  have hsingle := Finset.single_le_sum (f := fun ρ => (mult χ ρ : ℝ)) hnonneg hρ
  have hlt : (mult χ ρ : ℝ) < 2 := by linarith
  have hlt' : mult χ ρ < 2 := by exact_mod_cast hlt
  have hle : mult χ ρ ≤ 1 := by omega
  exact_mod_cast hle

/-- Every zero in the filtered strip window has multiplicity at least one. The `L`-function is
analytic at every point of the open strip because `Re ρ < 1` excludes the possible pole at
`s = 1`, and it is not locally zero because `L(χ, 2) ≠ 0`. Transplanted verbatim from the pushed
branch `omos/HelfgottMajor-SPLIT_book_count_band_above_one_mult_le-c`; Mathlib only, no input. -/
private lemma one_le_mult_of_mem_strip (χ : DirichletCharacter ℂ q) {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)) :
    1 ≤ mult χ ρ := by
  have hmem := (stripZeros_finite χ T).mem_toFinset.mp (Finset.mem_filter.mp hρ).1
  obtain ⟨hL, hre0, hre1, -⟩ := hmem
  have hρ1 : ρ ≠ 1 := by
    intro h
    rw [h] at hre1
    simp at hre1
  have hdiffOn : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) ({1}ᶜ : Set ℂ) := by
    intro s hs
    have hs' : s ≠ 1 := by simpa using hs
    exact (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl hs')).differentiableWithinAt
  have hana : AnalyticAt ℂ (DirichletCharacter.LFunction χ) ρ :=
    hdiffOn.analyticAt (isOpen_compl_singleton.mem_nhds (by simpa using hρ1))
  have htop : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ ⊤ := by
    intro h
    have hzero : DirichletCharacter.LFunction χ =ᶠ[𝓝 ρ] 0 :=
      analyticOrderAt_eq_top.mp h
    have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    have hanaU : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) ({1}ᶜ : Set ℂ) :=
      hdiffOn.analyticOnNhd isOpen_compl_singleton
    have h2 : DirichletCharacter.LFunction χ (2 : ℂ) = 0 :=
      hanaU.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpc (by simpa using hρ1) hzero
        (by norm_num)
    have h2ne : DirichletCharacter.LFunction χ (2 : ℂ) ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr (by norm_num)) (by norm_num)
    exact h2ne h2
  have h0 : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ 0 :=
    hana.analyticOrderAt_ne_zero.mpr hL
  change 1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ
  rw [Nat.one_le_iff_ne_zero]
  intro hc
  apply h0
  rw [← Nat.cast_analyticOrderNatAt htop, hc]
  simp

/-- LEAF. Counting half of the count: on the band `1 ≤ T`, `q * T ≤ 2πe`, at most one strip zero
of `L(·, χ)` has imaginary part in `(1, T]`, counted without multiplicity. This is the part of
the parent statement that needs the actual zeros: the band caps the height by `2πe`, and below
that fixed height the first zero of an `L`-function of conductor at most `2πe` is the only one in
the window. Nothing is said here about the multiplicity of that zero. -/
theorem book_count_band_above_one_mult_le_card (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT : 1 ≤ T) (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) :
    ((stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 := by
  by_contra hcard
  have hlt : 1 < ((stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card := by
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
  have hsum := book_count_band_above_one_mult_le χ hχ hT hband
  have hpair_le :
      (∑ x ∈ ({a, b} : Finset ℂ), (mult χ x : ℝ)) ≤
        ∑ x ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
          (mult χ x : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => Nat.cast_nonneg _)
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have hpair_eq :
      (∑ x ∈ ({a, b} : Finset ℂ), (mult χ x : ℝ)) = (mult χ a : ℝ) + (mult χ b : ℝ) :=
    Finset.sum_pair hab
  have ha1 : (1 : ℝ) ≤ (mult χ a : ℝ) := by
    exact_mod_cast one_le_mult_of_mem_strip χ ha
  have hb1 : (1 : ℝ) ≤ (mult χ b : ℝ) := by
    exact_mod_cast one_le_mult_of_mem_strip χ hb
  linarith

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
