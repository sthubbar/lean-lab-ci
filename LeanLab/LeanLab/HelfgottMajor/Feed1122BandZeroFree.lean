import LeanLab.HelfgottMajor.Feed1122BandAboveOne
import LeanLab.HelfgottMajor.DecompF1607
import LeanLab.HelfgottMajor.DecompF3164
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux7_t316
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux9_r8k2d
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux12_z4q7
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux8_z4q7
/-!
# S125 re-split of the conductor leaves of the band above height one
`Feed1122BandAboveOne.lean` and `DecompF1607.lean` leave, for each conductor
`q ∈ {3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 17}`, one or two HARD leaves about the strip zeros
of `L(·, χ)` with imaginary part in the window `(1, 2πe / q]`: a count leaf, at most one zero,
and a multiplicity leaf, every such zero simple. Both come from P0014 page 38 display 4.26 as
used in the band of P0014 Part IV page 431, read at a small conductor.
The source of both facts at a small conductor is a rigorous low zero table: Rumely,
Numerical computations concerning the ERH, Math. Comp. 61 1993, verifies GRH with all zeros
located for every primitive character of conductor at most `13` up to height `10000` and of
conductor at most `72` up to height `2500`; Platt, Numerical computations concerning the GRH,
Math. Comp. 85 2016, does the same for conductor at most `400000`. For every conductor here except `11`, the lowest
positive zero of every primitive character lies above `2πe / q`, so the window is empty.
Conductor `11` is the exception: one character has a zero at height `1.2311…`, see below. Session S125 rechecked this numerically by two independent methods, an argument
principle count of the completed `L`-function and sign changes of the Hardy function; see the
notes file `notes/burst-20261122/HelfgottMajor-SPLIT_book_count_band_above_one_mult_le-p2.md`.
So each conductor except `11` gets ONE zero free LEAF, and both the count leaf and the
multiplicity leaf of that conductor are proved from it here, with their exact statements, as
twins with the suffix `_s125`. For the 11 conductors this turns 22 HARD leaves into 11. AI wrote this Lean code. Binary Goldbach is open.
-/
namespace LeanLab.HelfgottMajor.Feed1122BandZeroFree
open LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set Filter Topology
open MeasureTheory HurwitzZeta
open scoped ComplexConjugate
set_option maxHeartbeats 4000000
variable {q : ℕ} [NeZero q]
/-- An empty window gives the count bound: if no strip zero up to height `T` has imaginary
part above `1`, then the band filter is empty, so its card is at most one. Proved. -/
theorem band_card_le_one_of_window_free (χ : DirichletCharacter ℂ q) (T : ℝ)
    (h : ∀ ρ ∈ stripZeros χ T, ρ.im ≤ 1) :
    ((stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 := by
  have hempty : (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) = ∅ := by
    apply Finset.filter_false_of_mem
    intro ρ hρ hc
    have := h ρ ((stripZeros_finite χ T).mem_toFinset.mp hρ)
    linarith [hc.2]
  rw [hempty]
  simp
/-- An empty window gives the multiplicity bound, vacuously. Proved. -/
theorem band_mult_le_one_of_window_free (χ : DirichletCharacter ℂ q) (T : ℝ)
    (h : ∀ ρ ∈ stripZeros χ T, ρ.im ≤ 1) :
    ∀ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
      (mult χ ρ : ℝ) ≤ 1 := by
  intro ρ hρ
  have hp := Finset.mem_filter.mp hρ
  have := h ρ ((stripZeros_finite χ T).mem_toFinset.mp hp.1)
  exact absurd hp.2.2 (not_lt.mpr this)
/-! ## Conductor `3`, window `(1, 2πe / 3]`, height below `5.70` -/
/-- LEAF: P0014 page 38 display 4.26 at `q = 3`, the low zero table behind the band of
P0014 Part IV page 431, Rumely 1993 and Platt 2016. HARD.
For a primitive character of modulus exactly `3`, `L(·, χ)` has no zero of the open strip
with imaginary part in `(1, 2πe / 3]`. The window height `2πe / 3` is below `5.70`.
Session S125 found the window empty for every primitive character of conductor `3` by an
argument principle count and by sign changes of the Hardy function. -/
theorem band_window_zero_free_level_three (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 3) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  intro ρ hρ
  by_contra hle
  have hgt : 1 < ρ.im := not_le.mp hle
  have hT : ρ.im ≤ 2 * Real.pi * Real.exp 1 / (3 : ℝ) := by
    have h := hρ.2.2.2
    rw [abs_of_pos (by linarith : 0 < ρ.im)] at h
    simpa [hq] using h
  exact card6_window_no_zero_three χ hχ hq ρ hρ.1 hρ.2.1 hρ.2.2.1 hgt hT
/-- Twin of `Feed1122BandAboveOne.band_above_one_card_level_three`, same statement, from the zero free LEAF of conductor `3`. -/
theorem band_above_one_card_level_three_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 3) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 :=
  band_card_le_one_of_window_free χ _ (band_window_zero_free_level_three χ hχ hq)
/-- Twin of `Feed1122BandAboveOne.band_above_one_mult_level_three`, same statement, from the
zero free LEAF of conductor `3`. -/
theorem band_above_one_mult_level_three_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 3) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 :=
  band_mult_le_one_of_window_free χ _ (band_window_zero_free_level_three χ hχ hq)
/-! ## Conductor `4`, window `(1, 2πe / 4]`, height below `4.27` -/
/-- LEAF: P0014 page 38 display 4.26 at `q = 4`, the low zero table behind the band of
P0014 Part IV page 431, Rumely 1993 and Platt 2016. HARD.
For a primitive character of modulus exactly `4`, `L(·, χ)` has no zero of the open strip
with imaginary part in `(1, 2πe / 4]`. The window height `2πe / 4` is below `4.27`.
Session S125 found the window empty for every primitive character of conductor `4` by an
argument principle count and by sign changes of the Hardy function. -/
theorem band_window_zero_free_level_four (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 4) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  intro ρ hρ
  by_contra hle
  have hgt : 1 < ρ.im := not_le.mp hle
  have hT : ρ.im ≤ 2 * Real.pi * Real.exp 1 / (4 : ℝ) := by
    have h := hρ.2.2.2
    rw [abs_of_pos (by linarith : 0 < ρ.im)] at h
    simpa [hq] using h
  exact card6_window_no_zero_four χ hχ hq ρ hρ.1 hρ.2.1 hρ.2.2.1 hgt hT
/-- Twin of `Feed1122BandAboveOne.band_above_one_card_level_four`, same statement, from the zero free LEAF of conductor `4`. -/
theorem band_above_one_card_level_four_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 4) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 :=
  band_card_le_one_of_window_free χ _ (band_window_zero_free_level_four χ hχ hq)
/-- Twin of `Feed1122BandAboveOne.band_above_one_mult_level_four`, same statement, from the
zero free LEAF of conductor `4`. -/
theorem band_above_one_mult_level_four_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 4) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 :=
  band_mult_le_one_of_window_free χ _ (band_window_zero_free_level_four χ hχ hq)
/-! ## Conductor `5`, window `(1, 2πe / 5]`, height below `3.42` -/
/-- LEAF: P0014 page 38 display 4.26 at `q = 5`, the low zero table behind the band of
P0014 Part IV page 431, Rumely 1993 and Platt 2016. HARD.
For a primitive character of modulus exactly `5`, `L(·, χ)` has no zero of the open strip
with imaginary part in `(1, 2πe / 5]`. The window height `2πe / 5` is below `3.42`.
Session S125 found the window empty for every primitive character of conductor `5` by an
argument principle count and by sign changes of the Hardy function. -/
theorem band_window_zero_free_level_five (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 5) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  intro ρ hρ
  by_contra hle
  have hgt : 1 < ρ.im := not_le.mp hle
  have hT : ρ.im ≤ 2 * Real.pi * Real.exp 1 / (5 : ℝ) := by
    have h := hρ.2.2.2
    rw [abs_of_pos (by linarith : 0 < ρ.im)] at h
    simpa [hq] using h
  exact card6_window_no_zero_five χ hχ hq ρ hρ.1 hρ.2.1 hρ.2.2.1 hgt hT
/-- Twin of `Feed1122BandAboveOne.band_above_one_card_level_five`, same statement, from the zero free LEAF of conductor `5`. -/
theorem band_above_one_card_level_five_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 5) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 :=
  band_card_le_one_of_window_free χ _ (band_window_zero_free_level_five χ hχ hq)
/-- Twin of `Feed1122BandAboveOne.band_above_one_mult_level_five`, same statement, from the
zero free LEAF of conductor `5`. -/
theorem band_above_one_mult_level_five_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 5) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 :=
  band_mult_le_one_of_window_free χ _ (band_window_zero_free_level_five χ hχ hq)
/-! ## Conductor `7`, window `(1, 2πe / 7]`, height below `2.44` -/
/-- LEAF: P0014 page 38 display 4.26 at `q = 7`, the low zero table behind the band of
P0014 Part IV page 431, Rumely 1993 and Platt 2016. HARD.
For a primitive character of modulus exactly `7`, `L(·, χ)` has no zero of the open strip
with imaginary part in `(1, 2πe / 7]`. The window height `2πe / 7` is below `2.44`.
Session S125 found the window empty for every primitive character of conductor `7` by an
argument principle count and by sign changes of the Hardy function. -/
theorem band_window_zero_free_level_seven (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 7) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  intro ρ hρ
  subst hq
  by_contra hle
  have hgt : 1 < ρ.im := lt_of_not_le hle
  have hT : ρ.im ≤ 2 * Real.pi * Real.exp 1 / (7 : ℝ) := by
    have h : |ρ.im| ≤ 2 * Real.pi * Real.exp 1 / (7 : ℝ) := hρ.2.2.2
    have h₁ : 0 < ρ.im := by linarith
    have h₂ : |ρ.im| = ρ.im := abs_of_pos h₁
    rw [h₂] at h
    exact h
  have hL : DirichletCharacter.LFunction χ ρ = 0 := hρ.1
  have hre0 : 0 < ρ.re := hρ.2.1
  have hre1 : ρ.re < 1 := hρ.2.2.1
  have hnz : DirichletCharacter.LFunction χ ρ ≠ 0 :=
    LFunction_ne_zero_window_seven_t316 χ hχ ρ hre0 hre1 hgt hT
  exact hnz hL
/-- Twin of `Feed1122BandAboveOne.band_above_one_card_level_seven`, same statement, from the zero free LEAF of conductor `7`. -/
theorem band_above_one_card_level_seven_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 7) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 :=
  band_card_le_one_of_window_free χ _ (band_window_zero_free_level_seven χ hχ hq)
/-- Twin of `Feed1122BandAboveOne.band_above_one_mult_level_seven`, same statement, from the
zero free LEAF of conductor `7`. -/
theorem band_above_one_mult_level_seven_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 7) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 :=
  band_mult_le_one_of_window_free χ _ (band_window_zero_free_level_seven χ hχ hq)
/-! ## Conductor `8`, window `(1, 2πe / 8]`, height below `2.14` -/
/-- LEAF: P0014 page 38 display 4.26 at `q = 8`, the low zero table behind the band of
P0014 Part IV page 431, Rumely 1993 and Platt 2016. HARD.
For a primitive character of modulus exactly `8`, `L(·, χ)` has no zero of the open strip
with imaginary part in `(1, 2πe / 8]`. The window height `2πe / 8` is below `2.14`.
Session S125 found the window empty for every primitive character of conductor `8` by an
argument principle count and by sign changes of the Hardy function. -/
theorem band_window_zero_free_level_eight (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 8) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  exact LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux.band_window_zero_free_level_eight_aux_z4q7 χ hχ hq
/-- Twin of `Feed1122BandAboveOne.band_above_one_card_level_eight`, same statement, from the zero free LEAF of conductor `8`. -/
theorem band_above_one_card_level_eight_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 8) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 :=
  band_card_le_one_of_window_free χ _ (band_window_zero_free_level_eight χ hχ hq)
/-- Twin of `Feed1122BandAboveOne.band_above_one_mult_level_eight`, same statement, from the
zero free LEAF of conductor `8`. -/
theorem band_above_one_mult_level_eight_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 8) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 :=
  band_mult_le_one_of_window_free χ _ (band_window_zero_free_level_eight χ hχ hq)
/-! ## Conductor `9`, window `(1, 2πe / 9]`, height below `1.90` -/
/-- LEAF: P0014 page 38 display 4.26 at `q = 9`, the low zero table behind the band of
P0014 Part IV page 431, Rumely 1993 and Platt 2016. HARD.
For a primitive character of modulus exactly `9`, `L(·, χ)` has no zero of the open strip
with imaginary part in `(1, 2πe / 9]`. The window height `2πe / 9` is below `1.90`.
Session S125 found the window empty for every primitive character of conductor `9` by an
argument principle count and by sign changes of the Hardy function. -/
theorem band_window_zero_free_level_nine (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 9) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  exact LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux.band_window_zero_free_level_nine_aux_r8k2d χ hχ hq
/-- Twin of `Feed1122BandAboveOne.band_above_one_card_level_nine`, same statement, from the zero free LEAF of conductor `9`. -/
theorem band_above_one_card_level_nine_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 9) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 :=
  band_card_le_one_of_window_free χ _ (band_window_zero_free_level_nine χ hχ hq)
/-- Twin of `Feed1122BandAboveOne.band_above_one_mult_level_nine`, same statement, from the
zero free LEAF of conductor `9`. -/
theorem band_above_one_mult_level_nine_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 9) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 :=
  band_mult_le_one_of_window_free χ _ (band_window_zero_free_level_nine χ hχ hq)
/-! ## Conductor `11`: NOT zero free, no LEAF here
Session S125 found a zero of the open strip in the window `(1, 2πe / 11]` for the odd primitive
character of modulus `11` of order `10` with `χ(2) = exp(-3πi/5)`: `L(1/2 + iγ, χ) = 0` with
`γ = 1.2311882409…`, inside `(1, 1.5527]`. So no zero free statement is made for conductor `11`;
its count leaf and multiplicity leaf in `Feed1122BandAboveOne.lean` stay as they are, both
consistent with this one simple zero. -/
/-! ## Conductor `12`, window `(1, 2πe / 12]`, height below `1.43` -/
/-- LEAF: P0014 page 38 display 4.26 at `q = 12`, the low zero table behind the band of
P0014 Part IV page 431, Rumely 1993 and Platt 2016. HARD.
For a primitive character of modulus exactly `12`, `L(·, χ)` has no zero of the open strip
with imaginary part in `(1, 2πe / 12]`. The window height `2πe / 12` is below `1.43`.
Session S125 found the window empty for every primitive character of conductor `12` by an
argument principle count and by sign changes of the Hardy function. -/
theorem band_window_zero_free_level_twelve (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 12) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  exact LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux.band_window_zero_free_level_twelve_aux_z4q7 χ hχ hq
/-- Twin of `Feed1122BandAboveOne.band_above_one_card_level_twelve`, same statement, from the zero free LEAF of conductor `12`. -/
theorem band_above_one_card_level_twelve_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 12) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 :=
  band_card_le_one_of_window_free χ _ (band_window_zero_free_level_twelve χ hχ hq)
/-- Twin of `Feed1122BandAboveOne.band_above_one_mult_level_twelve`, same statement, from the
zero free LEAF of conductor `12`. -/
theorem band_above_one_mult_level_twelve_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 12) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 :=
  band_mult_le_one_of_window_free χ _ (band_window_zero_free_level_twelve χ hχ hq)
/-! ## Conductor `13`, window `(1, 2πe / 13]`, height below `1.32` -/
/-- LEAF: P0014 page 38 display 4.26 at `q = 13`, the low zero table behind the band of
P0014 Part IV page 431, Rumely 1993 and Platt 2016. HARD.
For a primitive character of modulus exactly `13`, `L(·, χ)` has no zero of the open strip
with imaginary part in `(1, 2πe / 13]`. The window height `2πe / 13` is below `1.32`.
Session S125 found the window empty for every primitive character of conductor `13` by an
argument principle count and by sign changes of the Hardy function. -/
theorem band_window_zero_free_level_thirteen (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 13) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  sorry
/-- Twin of `ZeroCount1623.book_count_band_above_one_mult_le_card_level_thirteen_F1607`, same statement, from the zero free LEAF of conductor `13`. -/
theorem band_above_one_card_level_thirteen_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 13) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 :=
  band_card_le_one_of_window_free χ _ (band_window_zero_free_level_thirteen χ hχ hq)
/-- Twin of `Feed1122BandAboveOne.band_above_one_mult_level_thirteen`, same statement, from the
zero free LEAF of conductor `13`. -/
theorem band_above_one_mult_level_thirteen_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 13) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 :=
  band_mult_le_one_of_window_free χ _ (band_window_zero_free_level_thirteen χ hχ hq)
private lemma conj_natCast_cpow_xh4v2 (n : ℕ) (s : ℂ) : (starRingEnd ℂ) ((n : ℂ) ^ (starRingEnd ℂ) s) = (n : ℂ) ^ s := by
  have hx : (n : ℂ).arg ≠ Real.pi := by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm
  rw [cpow_conj _ _ hx, Complex.conj_conj, Complex.conj_natCast]
private lemma conj_LSeries_xh4v2 (χ : DirichletCharacter ℂ q) (s : ℂ) : (starRingEnd ℂ) (LSeries (fun n => χ n) ((starRingEnd ℂ) s)) = LSeries (fun n => χ⁻¹ n) s := by
  rw [LSeries, LSeries, Complex.conj_tsum]; congr 1; ext n; rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀, conj_natCast_cpow_xh4v2]; congr 1; exact MulChar.star_apply' χ n
private lemma conj_LFunction_xh4v2 (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) : (starRingEnd ℂ) (DirichletCharacter.LFunction χ ((starRingEnd ℂ) s)) = DirichletCharacter.LFunction χ⁻¹ s := by
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ; have hf : Differentiable ℂ ((starRingEnd ℂ) ∘ DirichletCharacter.LFunction χ ∘ (starRingEnd ℂ)) := by intro z; have := (DirichletCharacter.differentiable_LFunction hχ ((starRingEnd ℂ) z)).conj_conj; simpa using this
  have hg := DirichletCharacter.differentiable_LFunction hχ'; have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re; have hev : ((starRingEnd ℂ) ∘ DirichletCharacter.LFunction χ ∘ (starRingEnd ℂ)) =ᶠ[nhds (2 : ℂ)]
      DirichletCharacter.LFunction χ⁻¹ := by
    filter_upwards [hopen.mem_nhds (show 1 < (2 : ℂ).re by norm_num)] with z hz
    have hz' : 1 < ((starRingEnd ℂ) z).re := by simpa using hz
    simp only [Function.comp_apply]; rw [DirichletCharacter.LFunction_eq_LSeries χ hz', DirichletCharacter.LFunction_eq_LSeries _ hz]; exact conj_LSeries_xh4v2 χ z
  have := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf.analyticAt z) (fun z _ => hg.analyticAt z) hev; exact congrFun this s
private lemma gammaFactor_ne_zero_xh4v2 (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) : DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos hs
  · rw [h.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
private lemma LFunction_inv_one_sub_eq_zero_xh4v2 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {ρ : ℂ} (hL : DirichletCharacter.LFunction χ ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : DirichletCharacter.LFunction χ⁻¹ (1 - ρ) = 0 := by
  have hρ0 : ρ ≠ 0 := by rintro rfl; simp at h0
  have h1ρ : 1 - ρ ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hΛ : DirichletCharacter.completedLFunction χ ρ = 0 := by have e := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ ρ (Or.inl hρ0); rw [hL, eq_comm, div_eq_zero_iff] at e; exact e.resolve_right (gammaFactor_ne_zero_xh4v2 χ h0)
  have hinv : (χ⁻¹).IsPrimitive := by rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]; exact (DirichletCharacter.isPrimitive_def χ).mp hχ
  have hFE := hinv.completedLFunction_one_sub ρ; rw [inv_inv, hΛ, mul_zero] at hFE; rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - ρ) (Or.inl h1ρ), hFE,
    zero_div]
private lemma ne_one_of_isPrimitive_xh4v2 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1) : χ ≠ 1 := by
  rintro rfl
  rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hχ; exact hq hχ.symm
private theorem LFunction_one_sub_conj_eq_zero_xh4v2 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1) {ρ : ℂ} (hL : DirichletCharacter.LFunction χ ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : DirichletCharacter.LFunction χ (1 - (starRingEnd ℂ) ρ) = 0 := by have h := LFunction_inv_one_sub_eq_zero_xh4v2 χ hχ hL h0 h1; have hne : χ⁻¹ ≠ 1 := inv_ne_one.mpr (ne_one_of_isPrimitive_xh4v2 χ hχ hq); have e := conj_LFunction_xh4v2 χ⁻¹ hne (1 - (starRingEnd ℂ) ρ); rw [inv_inv] at e; rw [← e]; simp [h]
private lemma interval_em_xh4v2 {f f' : ℝ → ℂ} (n : ℕ) (hf : ∀ x ∈ uIcc (n:ℝ) ((n:ℝ)+1), HasDerivAt f (f' x) x) (hf' : IntervalIntegrable f' volume (n:ℝ) ((n:ℝ)+1)) : ∫ x in (n:ℝ)..((n:ℝ)+1), f x = (f n + f ((n:ℝ)+1))/2 - ∫ x in (n:ℝ)..((n:ℝ)+1), (x - (n:ℝ) - 1/2 : ℂ) * f' x := by
  have hw : ∀ x ∈ uIcc (n:ℝ) ((n:ℝ)+1),
      HasDerivAt (fun y : ℝ => (y - (n:ℝ) - 1/2 : ℂ)) 1 x := by
    intro x _; have h1 : HasDerivAt (fun y : ℝ => (y - (n:ℝ) - 1/2 : ℝ)) 1 x := by have h2 := (hasDerivAt_id x).sub_const (n:ℝ) |>.sub_const (1/2); simpa using h2
    simpa using h1.ofReal_comp
  have hone : IntervalIntegrable (fun _ : ℝ => (1:ℂ)) volume (n:ℝ) ((n:ℝ)+1) :=
    intervalIntegrable_const
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun y : ℝ => (y - (n:ℝ) - 1/2 : ℂ)) (v := f) (u' := fun _ => (1:ℂ)) (v' := f')
    hw hf hone hf'
  have hb : (((n:ℝ)+1 : ℝ) : ℂ) - ((n:ℝ):ℂ) - 1/2 = (1/2:ℂ) := by push_cast; ring
  have ha : (((n:ℝ): ℝ) : ℂ) - ((n:ℝ):ℂ) - 1/2 = (-1/2:ℂ) := by push_cast; ring
  rw [hb, ha] at h; have h1 : ∫ x in (n:ℝ)..((n:ℝ)+1), (1:ℂ) * f x = ∫ x in (n:ℝ)..((n:ℝ)+1), f x := by simp
  rw [h1] at h; rw [h]; ring
private lemma int_fract_eq_xh4v2 (f' : ℝ → ℂ) (m : ℕ) : ∫ x in (m:ℝ)..((m:ℝ)+1), ((x : ℂ) - ((⌊x⌋:ℝ) : ℂ) - 1/2) * f' x = ∫ x in (m:ℝ)..((m:ℝ)+1), (x - (m:ℝ) - 1/2 : ℂ) * f' x := by
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ ((m:ℝ)+1) := by
    have h0 : volume ({((m:ℝ)+1)} : Set ℝ) = 0 := by simp
    rw [MeasureTheory.ae_iff]; simpa using h0
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae] with x hx hmem
  have hmem' : (m:ℝ) < x ∧ x ≤ (m:ℝ)+1 := by simpa [uIoc_of_le (by linarith : (m:ℝ) ≤ (m:ℝ)+1)] using hmem
  have hlt : x < (m:ℝ)+1 := lt_of_le_of_ne hmem'.2 hx; have hfloor : ⌊x⌋ = (m:ℤ) := by
    rw [Int.floor_eq_iff]; constructor
    · exact_mod_cast hmem'.1.le
    · push_cast; exact hlt
  have hcast : ((⌊x⌋:ℝ) : ℂ) = ((m:ℝ):ℂ) := by rw [hfloor]; push_cast; ring
  rw [hcast]
private lemma sum_em_xh4v2 {f f' : ℝ → ℂ} (N : ℕ) (hf : ∀ x, (N:ℝ) ≤ x → HasDerivAt f (f' x) x) (hff : ∀ M, N ≤ M → IntervalIntegrable f volume (N:ℝ) M) (hf' : ∀ M, N ≤ M → IntervalIntegrable f' volume (N:ℝ) M) (hW : ∀ M, N ≤ M → IntervalIntegrable (fun x => ((x : ℂ) - ((⌊x⌋:ℝ) : ℂ) - 1/2) * f' x) volume (N:ℝ) M) : ∀ M, N ≤ M → ∑ n ∈ Finset.Ico N M, f n = (∫ x in (N:ℝ)..M, f x) + (f N - f M)/2 + ∫ x in (N:ℝ)..M, ((x : ℂ) - ((⌊x⌋:ℝ) : ℂ) - 1/2) * f' x := by
  intro M hM; induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm' : (N:ℝ) ≤ m := by exact_mod_cast hm
    have hsub : uIcc (m:ℝ) ((m:ℝ)+1) ⊆ uIcc (N:ℝ) (((m+1:ℕ)):ℝ) := by
      push_cast; rw [uIcc_of_le (by linarith : (m:ℝ) ≤ (m:ℝ)+1),
        uIcc_of_le (by linarith : (N:ℝ) ≤ (m:ℝ)+1)]
      intro x hx; exact ⟨le_trans hm' hx.1, hx.2⟩
    have hfM : ∀ x ∈ uIcc (m:ℝ) ((m:ℝ)+1), HasDerivAt f (f' x) x := by intro x hx; rw [uIcc_of_le (by linarith : (m:ℝ) ≤ (m:ℝ)+1)] at hx; exact hf x (le_trans hm' hx.1)
    have hf'M : IntervalIntegrable f' volume (m:ℝ) ((m:ℝ)+1) := by have h := (hf' (m+1) (by omega)).mono_set hsub; simpa only [Nat.cast_add, Nat.cast_one] using h
    have hffM : IntervalIntegrable f volume (m:ℝ) ((m:ℝ)+1) := by have h := (hff (m+1) (by omega)).mono_set hsub; simpa only [Nat.cast_add, Nat.cast_one] using h
    have hWM : IntervalIntegrable (fun x => ((x : ℂ) - ((⌊x⌋:ℝ) : ℂ) - 1/2) * f' x)
        volume (m:ℝ) ((m:ℝ)+1) := by
      have h := (hW (m+1) (by omega)).mono_set hsub; simpa only [Nat.cast_add, Nat.cast_one] using h
    have hstep : ∫ x in (m:ℝ)..(((m+1:ℕ)):ℝ), f x
        = (f m + f (((m+1:ℕ)):ℝ))/2
          - ∫ x in (m:ℝ)..(((m+1:ℕ)):ℝ), (x - (m:ℝ) - 1/2 : ℂ) * f' x := by
      simpa only [Nat.cast_add, Nat.cast_one] using interval_em_xh4v2 (f := f) (f' := f') m hfM hf'M
    have hcongr : ∫ x in (m:ℝ)..(((m+1:ℕ)):ℝ), ((x : ℂ) - ((⌊x⌋:ℝ) : ℂ) - 1/2) * f' x
        = ∫ x in (m:ℝ)..(((m+1:ℕ)):ℝ), (x - (m:ℝ) - 1/2 : ℂ) * f' x := by
      simpa only [Nat.cast_add, Nat.cast_one] using int_fract_eq_xh4v2 f' m
    have hWsplit : (∫ x in (N:ℝ)..(m:ℝ), ((x : ℂ) - ((⌊x⌋:ℝ) : ℂ) - 1/2) * f' x)
        + ∫ x in (m:ℝ)..(((m+1:ℕ)):ℝ), ((x : ℂ) - ((⌊x⌋:ℝ) : ℂ) - 1/2) * f' x
        = ∫ x in (N:ℝ)..(((m+1:ℕ)):ℝ), ((x : ℂ) - ((⌊x⌋:ℝ) : ℂ) - 1/2) * f' x := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        intervalIntegral.integral_add_adjacent_intervals (hW m hm) hWM
    have hfsplit : (∫ x in (N:ℝ)..(m:ℝ), f x) + ∫ x in (m:ℝ)..(((m+1:ℕ)):ℝ), f x
        = ∫ x in (N:ℝ)..(((m+1:ℕ)):ℝ), f x := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        intervalIntegral.integral_add_adjacent_intervals (hff m hm) hffM
    rw [Finset.sum_Ico_succ_top hm, ih, ← hfsplit, ← hWsplit, hstep, ← hcongr]; ring
/-! ### Elementary pieces: the fractional part, `B₂`, and shifted complex powers -/
private lemma hasDerivWithinAt_fract_xh4v2 (x : ℝ) : HasDerivWithinAt Int.fract 1 (Ioi x) x := by
  have hlt : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x; have hev : Int.fract =ᶠ[𝓝[>] x] fun y => y - ⌊x⌋ := by
    filter_upwards [Ico_mem_nhdsGT hlt] with y hy
    have : ⌊y⌋ = ⌊x⌋ := by rw [Int.floor_eq_iff]; exact ⟨(Int.floor_le x).trans hy.1, hy.2⟩
    rw [Int.fract, this]
  have h1 : HasDerivWithinAt (fun y : ℝ => y - ⌊x⌋) 1 (Ioi x) x :=
    ((hasDerivAt_id x).sub_const _).hasDerivWithinAt
  exact h1.congr_of_eventuallyEq hev (by rw [Int.fract])
private lemma continuous_B2fract_xh4v2 : Continuous fun x : ℝ => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 := by
  have := ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 2 - y + 1 / 6)
    (by fun_prop) (by norm_num)
  exact this
private lemma abs_B2_le_xh4v2 (x : ℝ) : |(Int.fract x) ^ 2 - Int.fract x + 1 / 6| ≤ 1 / 6 := by have h0 := Int.fract_nonneg x; have h1 := Int.fract_lt_one x; rw [abs_le]; constructor <;> nlinarith
private lemma abs_fract_sub_half_le_xh4v2 (x : ℝ) : |Int.fract x - 1 / 2| ≤ 1 / 2 := by have h0 := Int.fract_nonneg x; have h1 := Int.fract_lt_one x; rw [abs_le]; constructor <;> linarith
private lemma hasDerivAt_shift_cpow_xh4v2 {β x : ℝ} (hx : x + β ≠ 0) {c : ℂ} (hc : c ≠ 0) : HasDerivAt (fun y : ℝ => (((y + β : ℝ)) : ℂ) ^ c) (c * ((((x + β : ℝ)) : ℂ) ^ (c - 1))) x := by
  have h1 : HasDerivAt (fun y : ℝ => y + β) 1 x := by simpa using (hasDerivAt_id x).add_const β
  have hbase : HasDerivAt (fun y : ℝ => ((y : ℂ)) ^ c) (c * ((((x + β : ℝ)) : ℂ) ^ (c - 1)))
      (x + β) := hasDerivAt_ofReal_cpow_const hx hc
  have h2 := hbase.scomp x h1; rw [one_smul] at h2; exact h2
private lemma integrableOn_shift_cpow_xh4v2 {β N : ℝ} (hN : 0 ≤ N) (hβ : 0 < β) {c : ℂ} (hc : c.re < -1) : IntegrableOn (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ c) (Ioi N) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ c) volume :=
    (((Complex.measurable_ofReal).pow_const c).comp (measurable_id.add_const β))
      |>.aestronglyMeasurable
  have hhead : IntegrableOn (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ c) (Ioc (0:ℝ) 1) := by
    refine MeasureTheory.Measure.integrableOn_of_bounded (by simp) hmeas (M := β ^ c.re) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [mem_Ioc] at hx; have hx0 : (0:ℝ) < x + β := by linarith
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]; exact Real.rpow_le_rpow_of_nonpos hβ (by linarith) (by linarith)
  have htail : IntegrableOn (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ c) (Ioi (1:ℝ)) := by
    have hbase : IntegrableOn (fun x : ℝ => x ^ c.re) (Ioi (1:ℝ)) :=
      integrableOn_Ioi_rpow_of_lt hc one_pos
    refine hbase.mono' ?_ ?_
    · exact hmeas.mono_measure Measure.restrict_le_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [mem_Ioi] at hx; have hx0 : (0:ℝ) < x + β := by linarith
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]; exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have hall : IntegrableOn (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ c) (Ioi (0:ℝ)) := by rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hhead.union htail
  exact hall.mono_set (Ioi_subset_Ioi hN)
private lemma tendsto_shift_cpow_zero_xh4v2 {β : ℝ} (hβ : 0 < β) {s : ℂ} (hs : 0 < s.re) : Tendsto (fun n : ℕ => ((((n : ℝ) + β : ℝ)) : ℂ) ^ (-s)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]; have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + β) ^ (-s.re)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun x : ℝ => x ^ (-s.re)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have h4 : Tendsto (fun n : ℕ => ((n : ℝ) + β)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact h3.comp h4
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hpos : ((0:ℝ)) < (n : ℝ) + β := by
    have : (0:ℝ) ≤ (n:ℝ) := by positivity
    linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]; simp
private lemma integral_shift_cpow_interval_xh4v2 {β a b : ℝ} (ha : 0 < a + β) (hb : 0 < b + β) {c : ℂ} (hc : c.re < -1) : ∫ x in a..b, (((x + β : ℝ)) : ℂ) ^ c = (((((b + β : ℝ)) : ℂ) ^ (c + 1)) - ((((a + β : ℝ)) : ℂ) ^ (c + 1))) / (c + 1) := by
  have hc1 : c ≠ -1 := by intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  rw [intervalIntegral.integral_comp_add_right (f := fun u : ℝ => ((u : ℂ)) ^ c) (d := β)]; have hzero : (0:ℝ) ∉ Set.uIcc (a + β) (b + β) := by intro h; rw [Set.mem_uIcc] at h; rcases h with h | h <;> linarith [h.2]
  rw [integral_cpow (Or.inr ⟨hc1, hzero⟩)]
private lemma integral_Ioi_shift_cpow_xh4v2 {β N : ℝ} (hN : 0 ≤ N) (hβ : 0 < β) {c : ℂ} (hc : c.re < -1) : ∫ x in Ioi N, (((x + β : ℝ)) : ℂ) ^ c = -((((N + β : ℝ)) : ℂ) ^ (c + 1)) / (c + 1) := by
  have hint : IntegrableOn (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ c) (Ioi N) :=
    integrableOn_shift_cpow_xh4v2 hN hβ hc
  have htail : Tendsto (fun n : ℕ => ((((n : ℝ) + β : ℝ)) : ℂ) ^ (c + 1)) atTop (𝓝 0) := by
    have h := tendsto_shift_cpow_zero_xh4v2 (β := β) hβ (s := -(c + 1)) (by simp; linarith); refine h.congr' ?_
    filter_upwards with n
    simp only [neg_neg]
  have hstep : ∀ n : ℕ, N ≤ n →
      ∫ x in ((N : ℝ))..((n : ℝ)), (((x + β : ℝ)) : ℂ) ^ c
        = (((((n : ℝ) + β : ℝ)) : ℂ) ^ (c + 1) - ((((N : ℝ) + β : ℝ)) : ℂ) ^ (c + 1)) / (c + 1) := by
    intro n hn; have hNβ : (0:ℝ) < (N : ℝ) + β := by linarith
    have hnβ : (0:ℝ) < (n : ℝ) + β := by
      have : (N:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact integral_shift_cpow_interval_xh4v2 hNβ hnβ hc
  have h1 : Tendsto (fun n : ℕ => ∫ x in (N : ℝ)..((n : ℝ)), (((x + β : ℝ)) : ℂ) ^ c)
      atTop (𝓝 (∫ x in Ioi N, (((x + β : ℝ)) : ℂ) ^ c)) :=
    intervalIntegral_tendsto_integral_Ioi (N : ℝ) hint tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => ∫ x in (N : ℝ)..((n : ℝ)), (((x + β : ℝ)) : ℂ) ^ c)
      atTop (𝓝 ((0 - ((((N + β : ℝ)) : ℂ) ^ (c + 1))) / (c + 1))) := by
    have h3 : Tendsto (fun n : ℕ => ((((n : ℝ) + β : ℝ)) : ℂ) ^ (c + 1) -
        ((((N : ℝ) + β : ℝ)) : ℂ) ^ (c + 1)) atTop
        (𝓝 (0 - ((((N + β : ℝ)) : ℂ) ^ (c + 1)))) := htail.sub_const _
    have h4 := h3.div_const (c + 1); refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil N)] with n hn
    have hNn : N ≤ (n : ℝ) := le_trans (Nat.le_ceil N) (by exact_mod_cast hn); exact (hstep n hNn).symm
  have := tendsto_nhds_unique h1 h2; rw [this]; ring
private lemma measurable_fract_xh4v2 : Measurable (Int.fract : ℝ → ℝ) := by intro s hs; rw [Int.preimage_fract]; exact MeasurableSet.iUnion fun z => measurable_id.sub_const _ (hs.inter measurableSet_Ico)
private lemma ibp_fract_to_B2_xh4v2 {β : ℝ} (hβ : 0 < β) (N : ℕ) {s : ℂ} (hs : 0 < s.re) : ∫ u in Ioi (N:ℝ), (((Int.fract u - 1/2 : ℝ)) : ℂ) * (-s * ((((u + β : ℝ)) : ℂ) ^ (-s - 1))) = s * (((((N:ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) / 12 - s * (s + 1) / 2 * ∫ u in Ioi (N:ℝ), ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * ((((u + β : ℝ)) : ℂ) ^ (-s - 2)) := by
  set B : ℝ → ℝ := fun x => (Int.fract x) ^ 2 - Int.fract x + 1/6 with hBdef; set F1 : ℝ → ℂ := fun x => (((Int.fract x - 1/2 : ℝ)) : ℂ) * (-s * ((((x + β : ℝ)) : ℂ) ^ (-s - 1))) with hF1; set F2 : ℝ → ℂ := fun x => ((B x : ℝ) : ℂ) * ((((x + β : ℝ)) : ℂ) ^ (-s - 2)) with hF2; set G : ℝ → ℂ := fun x => -s * ((B x / 2 : ℝ) : ℂ) * ((((x + β : ℝ)) : ℂ) ^ (-s - 1)) with hG; have hbase1 : IntegrableOn (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ (-s - 1)) (Ioi (N:ℝ)) :=
    integrableOn_shift_cpow_xh4v2 (N := (N:ℝ)) (by positivity) hβ (by simp; linarith)
  have hbase2 : IntegrableOn (fun x : ℝ => (((x + β : ℝ)) : ℂ) ^ (-s - 2)) (Ioi (N:ℝ)) :=
    integrableOn_shift_cpow_xh4v2 (N := (N:ℝ)) (by positivity) hβ (by simp; linarith)
  have hg1 : IntegrableOn (fun x : ℝ => (1/2) * ‖s‖ * ‖(((x + β : ℝ)) : ℂ) ^ (-s - 1)‖) (Ioi (N:ℝ)) :=
    hbase1.norm.const_mul (1/2 * ‖s‖)
  have hg2 : IntegrableOn (fun x : ℝ => (1/6) * ‖(((x + β : ℝ)) : ℂ) ^ (-s - 2)‖) (Ioi (N:ℝ)) :=
    hbase2.norm.const_mul (1/6)
  have hF1meas : AEStronglyMeasurable F1 (volume.restrict (Ioi (N:ℝ))) := by
    refine Measurable.aestronglyMeasurable ?_; exact ((Complex.measurable_ofReal.comp (measurable_fract_xh4v2.sub measurable_const)).mul
      (measurable_const.mul
        ((Complex.measurable_ofReal.pow_const _).comp (measurable_id.add_const β))))
  have hF2meas : AEStronglyMeasurable F2 (volume.restrict (Ioi (N:ℝ))) := by
    refine Measurable.aestronglyMeasurable ?_; exact ((Complex.measurable_ofReal.comp
      (((measurable_fract_xh4v2.pow_const 2).sub measurable_fract_xh4v2).add_const _)).mul
        ((Complex.measurable_ofReal.pow_const _).comp (measurable_id.add_const β)))
  have i1 : IntegrableOn F1 (Ioi (N:ℝ)) := by
    refine hg1.mono' hF1meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [hF1]; simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]; have h2 : (0:ℝ) ≤ ‖s‖ * ‖(((x + β : ℝ)) : ℂ) ^ (-s - 1)‖ := by positivity
    calc |Int.fract x - 1 / 2| * (‖s‖ * ‖(((x + β : ℝ)) : ℂ) ^ (-s - 1)‖)
        ≤ (1/2) * (‖s‖ * ‖(((x + β : ℝ)) : ℂ) ^ (-s - 1)‖) :=
          mul_le_mul_of_nonneg_right (abs_fract_sub_half_le_xh4v2 x) h2
      _ = 1/2 * ‖s‖ * ‖(((x + β : ℝ)) : ℂ) ^ (-s - 1)‖ := by ring
  have i2 : IntegrableOn F2 (Ioi (N:ℝ)) := by
    refine hg2.mono' hF2meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [hF2]; simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _); rw [hBdef]; exact abs_B2_le_xh4v2 x
  have i12 : IntegrableOn (fun x => F1 x + s * (s + 1) / 2 * F2 x) (Ioi (N:ℝ)) :=
    i1.add (i2.const_mul _)
  have hderiv : ∀ x ∈ Ioi (N:ℝ), HasDerivWithinAt G (F1 x + s * (s + 1) / 2 * F2 x) (Ioi x) x := by
    intro x hx; rw [mem_Ioi] at hx; have hx0 : (0:ℝ) < x + β := by linarith
    have hns : (-s - 1) ≠ 0 := by intro h; have hre := congrArg Complex.re h; simp at hre; linarith
    have hfr := hasDerivWithinAt_fract_xh4v2 x; have hB : HasDerivWithinAt (fun y => B y / 2) ((2 * Int.fract x * 1 - 1) / 2) (Ioi x) x := by have := ((hfr.pow 2).sub hfr).add_const (1 / 6 : ℝ); simpa [hBdef] using this.div_const 2
    have hBc := hB.ofReal_comp; have hp : HasDerivAt (fun y : ℝ => (((y + β : ℝ)) : ℂ) ^ (-s - 1))
        ((-s - 1) * ((((x + β : ℝ)) : ℂ) ^ (-s - 1 - 1))) x :=
      hasDerivAt_shift_cpow_xh4v2 hx0.ne' hns
    have hprod := (hBc.const_mul (-s)).mul hp.hasDerivWithinAt; convert hprod using 1; simp only [hF1, hF2]; rw [show (-s - 1 - 1) = -s - 2 from by ring]; push_cast; ring
  have hGcont : ∀ b : ℝ, (N:ℝ) ≤ b → ContinuousOn G (Icc (N:ℝ) b) := by
    intro b _; have hcontB : Continuous B := by rw [hBdef]; exact continuous_B2fract_xh4v2
    refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const
      (Complex.continuous_ofReal.comp_continuousOn (hcontB.div_const 2).continuousOn)) ?_
    intro x hx; have hx0 : (0:ℝ) < x + β := by linarith [hx.1]
    exact (hasDerivAt_shift_cpow_xh4v2 (x := x) hx0.ne' (by
      intro h; have hre := congrArg Complex.re h; simp at hre; linarith)).continuousAt.continuousWithinAt
  have hfin : ∀ n : ℕ, N ≤ n →
      ∫ x in ((N:ℝ))..((n:ℝ)), (F1 x + s * (s + 1) / 2 * F2 x) = G n - G N := by
    intro n hn; have hn' : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hn' (hGcont n hn')
    · intro x hx
      exact hderiv x hx.1
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn').mpr
        (i12.mono_set Ioc_subset_Ioi_self)
  have hconst : ∀ n : ℕ, B ((n:ℝ)) / 2 = 1/6/2 := by intro n; rw [hBdef]; have hf : Int.fract ((n:ℝ)) = 0 := Int.fract_natCast n; simp only [hf]; norm_num
  have hGlim : Tendsto (fun n : ℕ => G n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((((n:ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) atTop (𝓝 0) := by
      have h := tendsto_shift_cpow_zero_xh4v2 (β := β) hβ (s := s + 1) (by simp; linarith); refine h.congr' ?_
      filter_upwards with n
      rw [show -(s + 1) = -s - 1 from by ring]
    have h2 : Tendsto (fun n : ℕ => ((((B ((n:ℝ)) / 2 : ℝ)) : ℂ))) atTop
        (𝓝 (((1/6/2 : ℝ)) : ℂ)) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
        show (((1/6/2 : ℝ)) : ℂ) = ((((B ((n:ℝ)) / 2 : ℝ)) : ℂ)); rw [hconst n])
    have h3 : Tendsto (fun n : ℕ => (-s * (((B ((n:ℝ)) / 2 : ℝ)) : ℂ)) *
        ((((n:ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) atTop (𝓝 0) := by
      have hm := (h2.const_mul (-s)).mul h1; simpa using hm
    refine h3.congr' ?_
    filter_upwards with n
    rw [hG]
  have hlim : Tendsto (fun n : ℕ => ∫ x in ((N:ℝ))..((n:ℝ)), (F1 x + s * (s + 1) / 2 * F2 x))
      atTop (𝓝 (∫ x in Ioi (N:ℝ), (F1 x + s * (s + 1) / 2 * F2 x))) :=
    intervalIntegral_tendsto_integral_Ioi (N:ℝ) i12 tendsto_natCast_atTop_atTop
  have hlim2 : Tendsto (fun n : ℕ => ∫ x in ((N:ℝ))..((n:ℝ)), (F1 x + s * (s + 1) / 2 * F2 x))
      atTop (𝓝 (0 - G N)) := by
    have := hGlim.sub_const (G N); refine this.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hfin n hn).symm
  have hval := tendsto_nhds_unique hlim hlim2; have hGN : G N = -s * (((((N:ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) / 12 := by rw [hG]; simp only [hconst N]; norm_num; ring
  have hsplit : ∫ x in Ioi (N:ℝ), (F1 x + s * (s + 1) / 2 * F2 x)
      = (∫ x in Ioi (N:ℝ), F1 x) + s * (s + 1) / 2 * ∫ x in Ioi (N:ℝ), F2 x := by
    rw [integral_add i1 (i2.const_mul _), integral_const_mul]
  rw [hsplit, hGN] at hval; have hF2e : (fun x => F2 x) = fun x => ((((Int.fract x) ^ 2 - Int.fract x + 1/6 : ℝ)) : ℂ) *
      ((((x + β : ℝ)) : ℂ) ^ (-s - 2)) := by
    rw [hF2]
  rw [hF2e] at hval
  linear_combination hval
private lemma hurwitzZeta_EM2_gt_one_xh4v2 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {s : ℂ} (hs : 1 < s.re) (N : ℕ) : hurwitzZeta (β : UnitAddCircle) s - ∑ n ∈ Finset.range N, (((((n : ℝ) + β : ℝ)) : ℂ) ^ (-s)) = (((((N : ℝ) + β : ℝ)) : ℂ) ^ (1 - s)) / (s - 1) + (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s)) / 2 + s * (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) / 12 - s * (s + 1) / 2 * ∫ u in Ioi (N:ℝ), ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2)) := by
  set f : ℝ → ℂ := fun x => ((((x + β : ℝ)) : ℂ)) ^ (-s) with hfdef; set f' : ℝ → ℂ := fun x => -s * ((((x + β : ℝ)) : ℂ)) ^ (-s - 1) with hf'def; set W : ℝ → ℂ := fun x => ((x : ℂ) - ((⌊x⌋ : ℝ) : ℂ)) - 1 / 2 with hWdef; have hs0 : (0:ℝ) < s.re := by linarith
  have hne : (-s) ≠ 0 := by intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hne1 : (-s - 1) ≠ 0 := by intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hNM : ∀ M : ℕ, N ≤ M → (N:ℝ) ≤ (M:ℝ) := fun M hM => by exact_mod_cast hM
  have hsum : HasSum (fun n : ℕ => f n) (hurwitzZeta (β : UnitAddCircle) s) := by
    have h := hasSum_hurwitzZeta_of_one_lt_re (a := β) (mem_Icc.mpr ⟨hβ0.le, hβ1⟩)
      (s := s) hs
    have hp : (fun n : ℕ => 1 / ((n : ℂ) + (β : ℂ)) ^ s) = fun n : ℕ => f n := by funext n; rw [hfdef]; show 1 / ((n : ℂ) + (β : ℂ)) ^ s = ((((n : ℝ) + β : ℝ)) : ℂ) ^ (-s); rw [Complex.cpow_neg, one_div]; congr 1; push_cast; ring
    rw [hp] at h; exact h
  have hL : Tendsto (fun M : ℕ => ∑ n ∈ Finset.Ico N M, f n) atTop
      (𝓝 (hurwitzZeta (β : UnitAddCircle) s - ∑ n ∈ Finset.range N, f n)) := by
    have h := hsum.tendsto_sum_nat.sub_const (∑ n ∈ Finset.range N, f n); refine h.congr' ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    rw [eq_comm, Finset.sum_Ico_eq_sub _ hM]
  have hxβ : ∀ x : ℝ, (N:ℝ) ≤ x → (0:ℝ) < x + β := by
    intro x hx; have : (0:ℝ) ≤ (N:ℝ) := by positivity
    linarith
  have hderiv : ∀ x, (N:ℝ) ≤ x → HasDerivAt f (f' x) x := by intro x hx; rw [hfdef, hf'def]; exact hasDerivAt_shift_cpow_xh4v2 (hxβ x hx).ne' hne
  have hcont_f : ∀ M : ℕ, N ≤ M → IntervalIntegrable f volume (N:ℝ) M := by intro M hM; refine ContinuousOn.intervalIntegrable ?_; intro x hx; rw [uIcc_of_le (hNM M hM)] at hx; exact (hderiv x hx.1).continuousAt.continuousWithinAt
  have hcont_f' : ∀ M : ℕ, N ≤ M → IntervalIntegrable f' volume (N:ℝ) M := by intro M hM; refine ContinuousOn.intervalIntegrable ?_; intro x hx; rw [uIcc_of_le (hNM M hM)] at hx; rw [hf'def]; exact ((hasDerivAt_shift_cpow_xh4v2 (hxβ x hx.1).ne' hne1).const_mul (-s)).continuousAt.continuousWithinAt
  have hWb : ∀ x : ℝ, ‖W x‖ ≤ 1/2 := by
    intro x; have h1 : ((x : ℂ) - ((⌊x⌋ : ℝ) : ℂ)) - 1 / 2 = (((x - ⌊x⌋ - 1/2 : ℝ)) : ℂ) := by push_cast; ring
    have h2 : x - (⌊x⌋ : ℝ) - 1/2 = Int.fract x - 1/2 := by rw [Int.fract]
    rw [hWdef]; show ‖((x : ℂ) - ((⌊x⌋ : ℝ) : ℂ)) - 1 / 2‖ ≤ 1 / 2; rw [h1, h2, Complex.norm_real, Real.norm_eq_abs]; exact abs_fract_sub_half_le_xh4v2 x
  have hWmeas : Measurable W := by
    have h1 : W = fun x => ((((Int.fract x : ℝ)) : ℂ)) - 1/2 := by funext x; rw [hWdef, Int.fract]; push_cast; ring
    rw [h1]; exact (Complex.measurable_ofReal.comp measurable_fract_xh4v2).sub measurable_const
  have hWmeas' : AEStronglyMeasurable W volume := hWmeas.aestronglyMeasurable; have hf'meas : Measurable f' := by rw [hf'def]; exact ((Complex.measurable_ofReal.pow_const _).comp (measurable_id.add_const β)).const_mul (-s)
  have hcont_W : ∀ M : ℕ, N ≤ M → IntervalIntegrable (fun x => W x * f' x) volume (N:ℝ) M := by
    intro M hM; rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hNM M hM)]; refine MeasureTheory.Measure.integrableOn_of_bounded (by simp)
      (hWmeas.mul hf'meas).aestronglyMeasurable
      (M := 1/2 * (‖s‖ * (N + β) ^ (-s.re - 1))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [mem_Ioc] at hx; have hfb : ‖f' x‖ ≤ ‖s‖ * ((N:ℝ) + β) ^ (-s.re - 1) := by
      rw [hf'def, norm_mul, norm_neg]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s); rw [Complex.norm_cpow_eq_rpow_re_of_pos (hxβ x (le_of_lt hx.1))]; have hz : -s.re - 1 ≤ 0 := by linarith [hs]
      have h0 : (0:ℝ) < (N:ℝ) + β := by
        have h1 : (0:ℝ) ≤ (N:ℝ) := by positivity
        linarith
      exact Real.rpow_le_rpow_of_nonpos h0 (by linarith [hx.1]) hz
    rw [norm_mul]
    calc ‖W x‖ * ‖f' x‖ ≤ 1/2 * (‖s‖ * ((N:ℝ) + β) ^ (-s.re - 1)) :=
          mul_le_mul (hWb x) hfb (norm_nonneg _) (by norm_num)
      _ = 1/2 * (‖s‖ * ((N:ℝ) + β) ^ (-s.re - 1)) := rfl
  have hEM : ∀ M, N ≤ M → ∑ n ∈ Finset.Ico N M, f n
      = (∫ x in (N:ℝ)..(M:ℝ), f x) + (f N - f M)/2 + ∫ x in (N:ℝ)..(M:ℝ), W x * f' x := by
    intro M hM; refine sum_em_xh4v2 (N := N) (f := f) (f' := f') (fun x hx => hderiv x hx)
      (fun M hM => hcont_f M hM) (fun M hM => hcont_f' M hM) (fun M hM => hcont_W M hM) M hM
  have hI1 : Tendsto (fun M : ℕ => ∫ x in (N:ℝ)..(M:ℝ), f x) atTop
      (𝓝 (-(((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s + 1)) / (-s + 1))) := by
    have h := intervalIntegral_tendsto_integral_Ioi (N:ℝ)
      (integrableOn_shift_cpow_xh4v2 (N := (N:ℝ)) (by positivity) hβ0 (c := -s) (by simp; linarith))
      tendsto_natCast_atTop_atTop
    rw [integral_Ioi_shift_cpow_xh4v2 (N := (N:ℝ)) (by positivity) hβ0 (c := -s) (by simp; linarith)] at h; exact h
  have hI2 : Tendsto (fun M : ℕ => (f N - f M)/2) atTop (𝓝 ((f N - 0)/2)) :=
    (tendsto_const_nhds.sub (tendsto_shift_cpow_zero_xh4v2 hβ0 hs0)).div_const 2
  have hI3 : Tendsto (fun M : ℕ => ∫ x in (N:ℝ)..(M:ℝ), W x * f' x) atTop
      (𝓝 (∫ x in Ioi (N:ℝ), W x * f' x)) := by
    refine intervalIntegral_tendsto_integral_Ioi (N:ℝ) ?_ tendsto_natCast_atTop_atTop; have hbase : IntegrableOn (fun u : ℝ => ((((u + β : ℝ)) : ℂ)) ^ (-s - 1)) (Ioi (N:ℝ)) :=
      integrableOn_shift_cpow_xh4v2 (N := (N:ℝ)) (by positivity) hβ0 (by simp; linarith)
    have hbd : IntegrableOn (fun u : ℝ => 1/2 * (‖s‖ * ‖((((u + β : ℝ)) : ℂ)) ^ (-s - 1)‖))
        (Ioi (N:ℝ)) :=
      (hbase.norm.const_mul ‖s‖).const_mul (1/2)
    refine hbd.mono' (hWmeas.mul hf'meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx; have hfb : ‖f' x‖ = ‖s‖ * ‖((((x + β : ℝ)) : ℂ)) ^ (-s - 1)‖ := by rw [hf'def, norm_mul, norm_neg]
    rw [norm_mul, hfb]; exact mul_le_mul_of_nonneg_right (hWb x) (by positivity)
  have hR : Tendsto (fun M : ℕ => (∫ x in (N:ℝ)..(M:ℝ), f x) + (f N - f M)/2
      + ∫ x in (N:ℝ)..(M:ℝ), W x * f' x) atTop
      (𝓝 (-(((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s + 1)) / (-s + 1) + (f N - 0)/2
        + ∫ x in Ioi (N:ℝ), W x * f' x)) :=
    (hI1.add hI2).add hI3
  have heq : (fun M : ℕ => (∫ x in (N:ℝ)..(M:ℝ), f x) + (f N - f M)/2
      + ∫ x in (N:ℝ)..(M:ℝ), W x * f' x) =ᶠ[atTop] (fun M : ℕ => ∑ n ∈ Finset.Ico N M, f n) := by
    filter_upwards [eventually_ge_atTop N] with M hM
    exact (hEM M hM).symm
  have hval := tendsto_nhds_unique hL (hR.congr' heq); have hIval : ∫ x in Ioi (N:ℝ), W x * f' x
      = s * (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) / 12
        - s * (s + 1) / 2 * ∫ u in Ioi (N:ℝ),
            ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2)) := by
    rw [← ibp_fract_to_B2_xh4v2 (β := β) hβ0 N (s := s) hs0]; refine integral_congr_ae (Eventually.of_forall fun x => ?_); simp only [hWdef, hf'def]; have hfr : ((x : ℂ) - ((⌊x⌋ : ℝ) : ℂ)) - 1/2 = (((Int.fract x - 1/2 : ℝ)) : ℂ) := by rw [Int.fract]; push_cast; ring
    rw [hfr]
  have hfN : f N = (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s)) := rfl; rw [hIval, hfN, sub_zero] at hval; have harith : -(((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s + 1)) / (-s + 1)
      = ((((((N : ℝ) + β : ℝ)) : ℂ) ^ (1 - s)) / (s - 1)) := by
    have e : -s + 1 = -(s - 1) := by ring
    rw [e, neg_div_neg_eq]; congr 1; ring
  rw [harith] at hval; simp only [hfdef] at hval
  linear_combination hval
private lemma integrableOn_shift_rpow_xh4v2 {β N : ℝ} (hN : 0 ≤ N) (hβ : 0 < β) {a : ℝ} (ha : a < -1) : IntegrableOn (fun u : ℝ => (u + β) ^ a) (Ioi N) := by have h := integrableOn_shift_cpow_xh4v2 (N := N) hN hβ (c := (a : ℂ)) (by simpa using ha); have h2 : IntegrableOn (fun u : ℝ => ‖(((u + β : ℝ)) : ℂ) ^ ((a : ℂ))‖) (Ioi N) := h.norm; refine h2.congr_fun ?_ measurableSet_Ioi; intro u hu; rw [mem_Ioi] at hu; show ‖(((u + β : ℝ)) : ℂ) ^ ((a : ℂ))‖ = (u + β) ^ a; rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hN] : (0:ℝ) < u + β)]; simp
private lemma integral_Ioi_shift_rpow_xh4v2 {β N : ℝ} (hN : 0 ≤ N) (hβ : 0 < β) {a : ℝ} (ha : a < -1) : ∫ u in Ioi N, (u + β) ^ a = -((N + β) ^ (a + 1)) / (a + 1) := by
  have hNβ : (0:ℝ) < N + β := by linarith
  have hL : Tendsto (fun M : ℕ => ∫ u in (N:ℝ)..(M:ℝ), (u + β) ^ a) atTop
      (𝓝 (∫ u in Ioi (N:ℝ), (u + β) ^ a)) :=
    intervalIntegral_tendsto_integral_Ioi (N:ℝ) (integrableOn_shift_rpow_xh4v2 hN hβ ha)
      tendsto_natCast_atTop_atTop
  have hR : Tendsto (fun M : ℕ => ∫ u in (N:ℝ)..(M:ℝ), (u + β) ^ a) atTop
      (𝓝 (-((N + β) ^ (a + 1)) / (a + 1))) := by
    have h1 : ∀ M : ℕ, ∫ u in (N:ℝ)..(M:ℝ), (u + β) ^ a
        = ∫ t in (N + β)..((M:ℝ) + β), t ^ a := by
      intro M; have := intervalIntegral.integral_comp_add_right (f := fun t : ℝ => t ^ a) (a := (N:ℝ))
        (b := (M:ℝ)) (d := β)
      simpa using this
    have h2 : Tendsto (fun M : ℕ => ∫ t in (N + β)..((M:ℝ) + β), t ^ a) atTop
        (𝓝 (-((N + β) ^ (a + 1)) / (a + 1))) := by
      have hb : Tendsto (fun M : ℕ => ((M:ℝ) + β)) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have hint2 : IntegrableOn (fun t : ℝ => t ^ a) (Ioi (N + β)) :=
        integrableOn_Ioi_rpow_of_lt ha hNβ
      have := intervalIntegral_tendsto_integral_Ioi (N + β) hint2 hb
      rwa [integral_Ioi_rpow_of_lt ha hNβ] at this
    refine h2.congr' ?_
    filter_upwards with M
    exact (h1 M).symm
  exact tendsto_nhds_unique hL hR
private lemma norm_B2_integral_le_xh4v2 {β : ℝ} (hβ : 0 < β) (N : ℕ) {s : ℂ} (hs : -1 < s.re) : ‖∫ u in Ioi (N:ℝ), ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2))‖ ≤ 1/6 * (((N:ℝ) + β) ^ (-s.re - 1)) / (s.re + 1) := by
  have hN0 : (0:ℝ) ≤ (N:ℝ) := by positivity
  have hNβ : (0:ℝ) < (N:ℝ) + β := by linarith
  have hexp : -s.re - 2 < -1 := by linarith
  have hdomInt : IntegrableOn (fun u : ℝ => (1/6) * (u + β) ^ (-s.re - 2)) (Ioi (N:ℝ)) :=
    (integrableOn_shift_rpow_xh4v2 hN0 hβ hexp).const_mul _
  have hval : ∫ u in Ioi (N:ℝ), (1/6) * (u + β) ^ (-s.re - 2)
      = 1/6 * (((N:ℝ) + β) ^ (-s.re - 1)) / (s.re + 1) := by
    rw [integral_const_mul, integral_Ioi_shift_rpow_xh4v2 hN0 hβ hexp]; have e : -s.re - 2 + 1 = -s.re - 1 := by ring
    rw [e]; have h1 : s.re + 1 ≠ 0 := by linarith
    have h3 : -s.re - 1 = -(s.re + 1) := by ring
    rw [h3, neg_div_neg_eq]; ring
  rw [← hval]; set f : ℝ → ℂ := fun u => ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) *
      (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2)) with hf
  have hnn : ∀ u ∈ Ioi (N:ℝ), ‖f u‖ = |(Int.fract u) ^ 2 - Int.fract u + 1/6| * (u + β) ^ (-s.re - 2) := by intro u hu; rw [mem_Ioi] at hu; rw [hf]; simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hN0] : (0:ℝ) < u + β)]; simp
  have hmeasf : AEStronglyMeasurable (fun u : ℝ => ‖f u‖) (volume.restrict (Ioi (N:ℝ))) := by
    rw [hf]; refine Measurable.aestronglyMeasurable ?_; exact (((Complex.measurable_ofReal.comp
      (((measurable_fract_xh4v2.pow_const 2).sub measurable_fract_xh4v2).add_const _))).mul
        ((Complex.measurable_ofReal.pow_const _).comp (measurable_id.add_const β))).norm
  have hle : ∀ᵐ u ∂(volume.restrict (Ioi (N:ℝ))),
      ‖f u‖ ≤ (1/6) * (u + β) ^ (-s.re - 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [mem_Ioi] at hu; rw [hnn u (mem_Ioi.mpr hu)]; have h1 := abs_B2_le_xh4v2 u; have h2 : (0:ℝ) ≤ (u + β) ^ (-s.re - 2) := Real.rpow_nonneg (by linarith) _; nlinarith
  have hint : IntegrableOn (fun u : ℝ => ‖f u‖) (Ioi (N:ℝ)) := by
    refine hdomInt.mono' hmeasf ?_
    filter_upwards [hle] with u hu
    rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (f u))]
  calc ‖∫ u in Ioi (N:ℝ), f u‖ ≤ ∫ u in Ioi (N:ℝ), ‖f u‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ _ := integral_mono_ae hint hdomInt hle
private lemma rpow_le_two_xh4v2 {t a a1 a2 : ℝ} (ht : 0 < t) (h1 : a ≤ a1) (h2 : a2 ≤ a) : t ^ a ≤ t ^ a1 + t ^ a2 := by
  have hpos1 : (0:ℝ) ≤ t ^ a1 := le_of_lt (Real.rpow_pos_of_pos ht _); have hpos2 : (0:ℝ) ≤ t ^ a2 := le_of_lt (Real.rpow_pos_of_pos ht _); rcases le_total 1 t with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h h1
    linarith
  · have := Real.rpow_le_rpow_of_exponent_ge ht h h2
    linarith
private lemma abs_log_le_rpow_xh4v2 {t dd : ℝ} (ht : 0 < t) (hdd : 0 < dd) : |Real.log t| ≤ (t ^ dd + t ^ (-dd)) / dd := by
  have hp1 : (0:ℝ) < t ^ dd := Real.rpow_pos_of_pos ht _; have hp2 : (0:ℝ) < t ^ (-dd) := Real.rpow_pos_of_pos ht _; rcases le_total 1 t with h | h
  · have hlog := Real.log_le_rpow_div (le_of_lt ht) hdd
    rw [abs_of_nonneg (Real.log_nonneg h)]; have : 0 < t ^ dd / dd := by positivity
    have h3 : t ^ dd / dd ≤ (t ^ dd + t ^ (-dd)) / dd := by rw [div_le_div_iff_of_pos_right hdd]; linarith
    linarith
  · have hlog : Real.log (1/t) ≤ (1/t) ^ dd / dd :=
      Real.log_le_rpow_div (by positivity) hdd
    have h1t : Real.log (1/t) = -Real.log t := by rw [Real.log_div one_ne_zero (ne_of_gt ht), Real.log_one]; ring
    have h2 : (1/t) ^ dd = t ^ (-dd) := by rw [Real.div_rpow (by norm_num) (le_of_lt ht), Real.one_rpow]; rw [Real.rpow_neg (le_of_lt ht), one_div]
    rw [h1t, h2] at hlog; rw [abs_of_nonpos (Real.log_nonpos (le_of_lt ht) h)]; have h4 : (t ^ (-dd)) / dd ≤ (t ^ dd + t ^ (-dd)) / dd := by rw [div_le_div_iff_of_pos_right hdd]; linarith
    linarith
private lemma hasDerivAt_B2_integral_xh4v2 {β : ℝ} (hβ : 0 < β) (N : ℕ) {s : ℂ} (hs : -1 < s.re) : HasDerivAt (fun z : ℂ => ∫ u in Ioi (N:ℝ), ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-z - 2))) (∫ u in Ioi (N:ℝ), ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (-(((Real.log (u + β) : ℝ)) : ℂ)) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2))) s := by
  have hN0 : (0:ℝ) ≤ (N:ℝ) := by positivity
  set dd : ℝ := (s.re + 1) / 8 with hdddef; have hdd : 0 < dd := by rw [hdddef]; linarith
  have e1 : 2 * dd - s.re - 2 < -1 := by rw [hdddef]; linarith
  have e2 : -s.re - 2 < -1 := by linarith
  have e3 : -2 * dd - s.re - 2 < -1 := by rw [hdddef]; linarith
  set bound : ℝ → ℝ := fun u => (1/6) / dd *
    ((u + β) ^ (2 * dd - s.re - 2) + 2 * (u + β) ^ (-s.re - 2) + (u + β) ^ (-2 * dd - s.re - 2))
    with hbound
  have hboundint : IntegrableOn bound (Ioi (N:ℝ)) := by rw [hbound]; have h1 := integrableOn_shift_rpow_xh4v2 hN0 hβ e1; have h2 := integrableOn_shift_rpow_xh4v2 hN0 hβ e2; have h3 := integrableOn_shift_rpow_xh4v2 hN0 hβ e3; exact ((h1.add (h2.const_mul 2)).add h3).const_mul _
  set F : ℂ → ℝ → ℂ := fun z u =>
    ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-z - 2))
    with hF
  set F' : ℂ → ℝ → ℂ := fun z u =>
    ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) *
      (-(((Real.log (u + β) : ℝ)) : ℂ)) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-z - 2)) with hF'
  have hxβ : ∀ u ∈ Ioi (N:ℝ), (0:ℝ) < u + β := by intro u hu; rw [mem_Ioi] at hu; linarith
  have hmeasBase : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Ioi (N:ℝ))) := by
    intro z; refine Measurable.aestronglyMeasurable ?_; exact ((Complex.measurable_ofReal.comp
      (((measurable_fract_xh4v2.pow_const 2).sub measurable_fract_xh4v2).add_const _))).mul
        ((Complex.measurable_ofReal.pow_const _).comp (measurable_id.add_const β))
  have hmeasF' : AEStronglyMeasurable (F' s) (volume.restrict (Ioi (N:ℝ))) := by
    rw [hF']; refine Measurable.aestronglyMeasurable ?_; have hB2 : Measurable fun u : ℝ => ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) :=
      Complex.measurable_ofReal.comp
        (((measurable_fract_xh4v2.pow_const 2).sub measurable_fract_xh4v2).add_const _)
    have hl : Measurable fun u : ℝ => (-(((Real.log (u + β) : ℝ)) : ℂ)) :=
      (Complex.measurable_ofReal.comp (Real.measurable_log.comp (measurable_id.add_const β))).neg
    have hc : Measurable fun u : ℝ => (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2)) :=
      (Complex.measurable_ofReal.pow_const _).comp (measurable_id.add_const β)
    exact (hB2.mul hl).mul hc
  have hFint : IntegrableOn (F s) (Ioi (N:ℝ)) := by
    have hdom : IntegrableOn (fun u : ℝ => (1/6) * (u + β) ^ (-s.re - 2)) (Ioi (N:ℝ)) :=
      (integrableOn_shift_rpow_xh4v2 hN0 hβ e2).const_mul _
    refine hdom.mono' (hmeasBase s) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' := hxβ u hu; have hB := abs_B2_le_xh4v2 u; rw [hF]; simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; rw [Complex.norm_cpow_eq_rpow_re_of_pos hu']; have hpos : (0:ℝ) ≤ (u + β) ^ (-s.re - 2) := Real.rpow_nonneg (le_of_lt hu') _; exact mul_le_mul_of_nonneg_right hB hpos
  have hbdd : ∀ᵐ u ∂(volume.restrict (Ioi (N:ℝ))), ∀ z ∈ Metric.ball s dd, ‖F' z u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro z hz; have hu' := hxβ u hu; have ht : (0:ℝ) < u + β := hu'; have hzdd : ‖z - s‖ < dd := by rw [Metric.mem_ball, dist_eq_norm] at hz; exact hz
    have hre : |z.re - s.re| < dd := by have := Complex.abs_re_le_norm (z - s); simp only [sub_re] at this; linarith
    rw [abs_lt] at hre; have hza : -z.re - 2 ≤ -s.re - 2 + dd := by linarith [hre.1]
    have hzb : -s.re - 2 - dd ≤ -z.re - 2 := by linarith [hre.2]
    have hlogb := abs_log_le_rpow_xh4v2 ht hdd; have hnorm : ‖((((u : ℝ) + β : ℝ)) : ℂ) ^ (-z - 2)‖ = (u + β) ^ (-z.re - 2) := by rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp
    rw [hF']; simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]; rw [hnorm]; have hB := abs_B2_le_xh4v2 u; have h1 : |(Int.fract u) ^ 2 - Int.fract u + 1 / 6| * |Real.log (u + β)| * (u + β) ^ (-z.re - 2)
        ≤ (1/6) * ((u + β) ^ dd + (u + β) ^ (-dd)) / dd * (u + β) ^ (-z.re - 2) := by
      have h2 : (0:ℝ) ≤ (u + β) ^ (-z.re - 2) := Real.rpow_nonneg (le_of_lt ht) _; have h3 : |(Int.fract u) ^ 2 - Int.fract u + 1 / 6| * |Real.log (u + β)|
          ≤ (1/6) * ((u + β) ^ dd + (u + β) ^ (-dd)) / dd := by
        have h4 : (0:ℝ) < (u + β) ^ dd + (u + β) ^ (-dd) := by have := Real.rpow_pos_of_pos ht dd; have := Real.rpow_pos_of_pos ht (-dd); linarith
        calc |(Int.fract u) ^ 2 - Int.fract u + 1 / 6| * |Real.log (u + β)|
            ≤ (1/6) * |Real.log (u + β)| := mul_le_mul_of_nonneg_right hB (abs_nonneg _)
          _ ≤ (1/6) * (((u + β) ^ dd + (u + β) ^ (-dd)) / dd) := by exact mul_le_mul_of_nonneg_left hlogb (by norm_num)
          _ = (1/6) * ((u + β) ^ dd + (u + β) ^ (-dd)) / dd := by ring
      exact mul_le_mul_of_nonneg_right h3 h2
    have h5 : (u + β) ^ (-z.re - 2) ≤ (u + β) ^ (-s.re - 2 + dd) + (u + β) ^ (-s.re - 2 - dd) :=
      rpow_le_two_xh4v2 ht hza hzb
    have hsplit : ((u + β) ^ dd + (u + β) ^ (-dd)) * ((u + β) ^ (-s.re - 2 + dd)
        + (u + β) ^ (-s.re - 2 - dd))
        = (u + β) ^ (2 * dd - s.re - 2) + 2 * (u + β) ^ (-s.re - 2) + (u + β) ^ (-2 * dd - s.re - 2) := by
      rw [add_mul, mul_add, mul_add]; have ha : ∀ (a b : ℝ), (u + β) ^ a * (u + β) ^ b = (u + β) ^ (a + b) := fun a b =>
        (Real.rpow_add ht a b).symm
      rw [ha, ha, ha, ha]; have c1 : dd + (-s.re - 2 + dd) = 2 * dd - s.re - 2 := by ring
      have c2 : dd + (-s.re - 2 - dd) = -s.re - 2 := by ring
      have c3 : -dd + (-s.re - 2 + dd) = -s.re - 2 := by ring
      have c4 : -dd + (-s.re - 2 - dd) = -2 * dd - s.re - 2 := by ring
      rw [c1, c2, c3, c4]; ring
    have h6 : (u + β) ^ (-z.re - 2) ≤ (u + β) ^ (-s.re - 2 + dd) + (u + β) ^ (-s.re - 2 - dd) := h5
    calc |(Int.fract u) ^ 2 - Int.fract u + 1 / 6| * |Real.log (u + β)| * (u + β) ^ (-z.re - 2)
        ≤ ((1/6) * ((u + β) ^ dd + (u + β) ^ (-dd)) / dd) * (u + β) ^ (-z.re - 2) := h1
      _ ≤ ((1/6) * ((u + β) ^ dd + (u + β) ^ (-dd)) / dd) *
            ((u + β) ^ (-s.re - 2 + dd) + (u + β) ^ (-s.re - 2 - dd)) := by
          refine mul_le_mul_of_nonneg_left h6 ?_; have := Real.rpow_pos_of_pos ht dd; have := Real.rpow_pos_of_pos ht (-dd); have := Real.rpow_pos_of_pos ht (-z.re - 2); positivity
      _ = bound u := by
          rw [hbound]
          linear_combination ((1/6)/dd) * hsplit
  have hdiff : ∀ᵐ u ∂(volume.restrict (Ioi (N:ℝ))), ∀ z ∈ Metric.ball s dd,
      HasDerivAt (fun z : ℂ => F z u) (F' z u) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro z hz; have hu' := hxβ u hu; set C : ℂ := ((((u : ℝ) + β : ℝ)) : ℂ) with hCdef; set Bv : ℂ := ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) with hBvdef; set Lg : ℂ := ((Real.log (u + β) : ℝ) : ℂ) with hLgdef; have hCne : C ≠ 0 := by rw [hCdef]; simp only [ne_eq, Complex.ofReal_eq_zero]; exact ne_of_gt hu'
    have h1 : HasDerivAt (fun z : ℂ => (-z - 2)) (-1) z := by simpa using (hasDerivAt_id z).neg.sub_const 2
    have hlogc : Complex.log C = Lg := by rw [hCdef, hLgdef, ← Complex.ofReal_log (le_of_lt hu')]
    have h2 : HasDerivAt (fun z : ℂ => C ^ (-z - 2)) ((-1) * C ^ (-z - 2) * Lg) z := by have hh := HasDerivAt.const_cpow (c := C) h1 (Or.inl hCne); rw [hlogc] at hh; simpa [mul_comm, mul_assoc, mul_left_comm] using hh
    have h3 : HasDerivAt (fun z : ℂ => Bv * C ^ (-z - 2)) (Bv * ((-1) * C ^ (-z - 2) * Lg)) z :=
      h2.const_mul _
    have e1 : (fun z : ℂ => Bv * C ^ (-z - 2)) = (fun z : ℂ => F z u) := by funext w; simp only [hF, hCdef, hBvdef]
    have e2 : Bv * ((-1) * C ^ (-z - 2) * Lg) = F' z u := by simp only [hF', hCdef, hBvdef, hLgdef]; ring
    rw [e1, e2] at h3; exact h3
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := s) (s := Metric.ball s dd) (bound := bound)
    (μ := volume.restrict (Ioi (N:ℝ)))
    (Metric.ball_mem_nhds s hdd) (Eventually.of_forall hmeasBase) hFint hmeasF' hbdd
    hboundint hdiff
  exact hmain.2
private lemma isPreconnected_re_gt_punctured_xh4v2 : IsPreconnected ({z : ℂ | -1 < z.re} \ {(1:ℂ)}) := by
  have hA : Convex ℝ ({z : ℂ | 1 < z.re}) := (convex_Ioi (1:ℝ)).linear_preimage Complex.reLm; have hB : Convex ℝ ({z : ℂ | -1 < z.re ∧ 0 < z.im}) :=
    ((convex_Ioi (-1)).linear_preimage Complex.reLm).inter
      ((convex_Ioi (0:ℝ)).linear_preimage Complex.imLm)
  have hC : Convex ℝ ({z : ℂ | -1 < z.re ∧ z.im < 0}) :=
    ((convex_Ioi (-1)).linear_preimage Complex.reLm).inter
      ((convex_Iio (0:ℝ)).linear_preimage Complex.imLm)
  have hp1 : (2 + Complex.I) ∈ ({z : ℂ | 1 < z.re}) := by simp only [mem_ofPred_eq, add_re, Complex.I_re, Complex.ofReal_re, add_zero]; norm_num
  have hp2 : (2 + Complex.I) ∈ ({z : ℂ | -1 < z.re ∧ 0 < z.im}) := by
    simp only [mem_ofPred_eq, add_re, add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, add_zero, zero_add]
    norm_num
  have hAB : IsPreconnected ({z : ℂ | 1 < z.re} ∪ {z : ℂ | -1 < z.re ∧ 0 < z.im}) :=
    hA.isPreconnected.union' ⟨2 + Complex.I, hp1, hp2⟩ hB.isPreconnected
  have hq1 : (2 - Complex.I) ∈ (({z : ℂ | 1 < z.re} ∪ {z : ℂ | -1 < z.re ∧ 0 < z.im})) := by left; simp only [mem_ofPred_eq, sub_re, Complex.I_re, Complex.ofReal_re, sub_zero]; norm_num
  have hq2 : (2 - Complex.I) ∈ ({z : ℂ | -1 < z.re ∧ z.im < 0}) := by
    simp only [mem_ofPred_eq, sub_re, sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero, zero_sub]
    norm_num
  have hT : IsPreconnected (({z : ℂ | 1 < z.re} ∪ {z : ℂ | -1 < z.re ∧ 0 < z.im})
      ∪ {z : ℂ | -1 < z.re ∧ z.im < 0}) :=
    hAB.union' ⟨2 - Complex.I, hq1, hq2⟩ hC.isPreconnected
  refine hT.subset_closure ?_ ?_
  · intro z hzT
    simp only [Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff]; rcases hzT with (hz | hz) | hz
    · simp only [mem_ofPred_eq] at hz
      exact ⟨by linarith, by rintro rfl; norm_num at hz⟩
    · simp only [mem_ofPred_eq] at hz
      exact ⟨by linarith [hz.1], by rintro rfl; norm_num at hz⟩
    · simp only [mem_ofPred_eq] at hz
      exact ⟨by linarith [hz.1], by rintro rfl; norm_num at hz⟩
  · -- every point of the punctured half-plane is a limit of points of `T`
    intro z hz; simp only [Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff] at hz; obtain ⟨hz1, hz2⟩ := hz; rw [Metric.mem_closure_iff]; intro ε hε; set dd : ℝ := if z.im + ε/2 = 0 then ε/3 else ε/2 with hdd; have hddpos : 0 < dd := by
      rw [hdd]; split_ifs with h
      · linarith
      · linarith
    have hddlt : dd < ε := by
      rw [hdd]; split_ifs with h
      · linarith
      · linarith
    have hddne : z.im + dd ≠ 0 := by
      rw [hdd]; split_ifs with h
      · intro h'; linarith
      · exact h
    refine ⟨z + Complex.I * ((dd : ℝ) : ℂ), ?_, ?_⟩
    · -- the perturbed point lies in `T`
      have him : (z + Complex.I * ((dd : ℝ) : ℂ)).im = z.im + dd := by simp [Complex.add_im, Complex.mul_im]
      have hre : (z + Complex.I * ((dd : ℝ) : ℂ)).re = z.re := by simp [Complex.add_re, Complex.mul_re]
      have him0 : (z + Complex.I * ((dd : ℝ) : ℂ)).im ≠ 0 := by rw [him]; exact hddne
      by_cases hbig : 1 < (z + Complex.I * ((dd : ℝ) : ℂ)).re
      · exact Or.inl (Or.inl hbig)
      · rcases lt_or_gt_of_ne him0 with hneg | hpos
        · exact Or.inr ⟨by rw [hre]; exact hz1, him ▸ hneg⟩
        · exact Or.inl (Or.inr ⟨by rw [hre]; exact hz1, him ▸ hpos⟩)
    · rw [dist_eq_norm]
      have hz' : z - (z + Complex.I * ((dd : ℝ) : ℂ)) = -(Complex.I * ((dd : ℝ) : ℂ)) := by ring
      rw [hz', norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hddpos]
      exact hddlt
private lemma hurwitzZeta_EM2_xh4v2 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) (N : ℕ) : hurwitzZeta (β : UnitAddCircle) s - ∑ n ∈ Finset.range N, (((((n : ℝ) + β : ℝ)) : ℂ) ^ (-s)) = (((((N : ℝ) + β : ℝ)) : ℂ) ^ (1 - s)) / (s - 1) + (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s)) / 2 + s * (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) / 12 - s * (s + 1) / 2 * ∫ u in Ioi (N:ℝ), ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2)) := by
  set A : ℂ := ((((N : ℝ) + β : ℝ)) : ℂ) with hA; set J : ℂ → ℂ := fun z => ∫ u in Ioi (N:ℝ),
    ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-z - 2)) with hJ
  set Sm : ℂ → ℂ := fun z => ∑ n ∈ Finset.range N, (((((n : ℝ) + β : ℝ)) : ℂ) ^ (-z)) with hSm; set G : ℂ → ℂ := fun z => (Sm z + A ^ (1 - z) / (z - 1)) + A ^ (-z) / 2
    + (z * A ^ (-z - 1) / 12 - z * (z + 1) / 2 * J z) with hG
  set U : Set ℂ := {z : ℂ | -1 < z.re} \ {(1:ℂ)} with hU; have hUopen : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hUconn : IsPreconnected U := by rw [hU]; exact isPreconnected_re_gt_punctured_xh4v2
  have hcne : ∀ n : ℕ, ((((n : ℝ) + β : ℝ)) : ℂ) ≠ 0 := by
    intro n; rw [ne_eq, Complex.ofReal_eq_zero]; have : (0:ℝ) ≤ (n:ℝ) := by positivity
    linarith
  have hA0 : A ≠ 0 := by
    rw [hA]; have hpos : (0:ℝ) < (N:ℝ) + β := by
      have : (0:ℝ) ≤ (N:ℝ) := by positivity
      linarith
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  have hSmdiff : Differentiable ℂ Sm := by rw [hSm]; refine Differentiable.fun_sum ?_; intro n _; refine fun z => ?_; exact (HasDerivAt.const_cpow (hasDerivAt_neg' z) (Or.inl (hcne n))).differentiableAt
  have hFan : AnalyticOnNhd ℂ (fun z => hurwitzZeta (β : UnitAddCircle) z) U := by
    refine DifferentiableOn.analyticOnNhd ?_ hUopen; intro z hz; have hz1 : z ≠ 1 := by intro h; rw [h] at hz; exact hz.2 (by simp)
    exact (differentiableAt_hurwitzZeta _ hz1).differentiableWithinAt
  have hGan : AnalyticOnNhd ℂ G U := by
    rw [hG]; refine DifferentiableOn.analyticOnNhd ?_ hUopen; intro z hz; have hz1 : z ≠ 1 := by intro h; rw [h] at hz; exact hz.2 (by simp)
    have h1' : DifferentiableAt ℂ (fun z : ℂ => A ^ (-z)) z :=
      ((hasDerivAt_id z).neg.const_cpow (c := A) (Or.inl hA0)).differentiableAt
    have h2' : DifferentiableAt ℂ (fun z : ℂ => A ^ (-z - 1)) z :=
      (((hasDerivAt_id z).neg.sub_const 1).const_cpow (c := A) (Or.inl hA0)).differentiableAt
    have h3' : DifferentiableAt ℂ (fun z : ℂ => A ^ (1 - z)) z :=
      (((hasDerivAt_const (x := z) (c := (1:ℂ))).sub (hasDerivAt_id z)).const_cpow
        (c := A) (Or.inl hA0)).differentiableAt
    have h4' : DifferentiableAt ℂ (fun z : ℂ => z * A ^ (-z - 1) / 12) z :=
      (differentiableAt_id.mul h2').div_const 12
    have h5' : DifferentiableAt ℂ (fun z : ℂ => z * (z + 1) / 2 * J z) z :=
      (((differentiableAt_id.mul (differentiableAt_id.add_const 1)).div_const 2).mul
        ((hasDerivAt_B2_integral_xh4v2 hβ0 N (s := z) (by rw [hU] at hz; exact hz.1)).differentiableAt))
    have h7' : DifferentiableAt ℂ (fun z : ℂ => A ^ (1 - z) / (z - 1)) z :=
      h3'.div (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hz1)
    have hmain : DifferentiableAt ℂ (fun z : ℂ => (Sm z + A ^ (1 - z) / (z - 1)) + A ^ (-z) / 2
        + (z * A ^ (-z - 1) / 12 - z * (z + 1) / 2 * J z)) z :=
      (((hSmdiff z).add h7').add (h1'.div_const 2)).add (h4'.sub h5')
    exact hmain.differentiableWithinAt
  have hEq : ∀ z : ℂ, 1 < z.re → hurwitzZeta (β : UnitAddCircle) z = G z := by
    intro z hz; have hgt := hurwitzZeta_EM2_gt_one_xh4v2 hβ0 hβ1 hz N; rw [hG, hSm, hJ, hA]
    linear_combination hgt
  have hmem : ∀ᶠ z in 𝓝 (2:ℂ), hurwitzZeta (β : UnitAddCircle) z = G z := by
    have hop : {z : ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hop] with z hz
    exact hEq z hz
  have h2mem : (2:ℂ) ∈ U := by rw [hU]; simp only [Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff]; exact ⟨by norm_num, by intro h; norm_num at h⟩
  have heqOn := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hFan hGan hUconn h2mem hmem; have hsmem : s ∈ U := by rw [hU]; simp only [Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff]; exact ⟨by linarith, h1⟩
  have hval := heqOn hsmem; rw [hG, hSm, hJ, hA] at hval; have hval' : hurwitzZeta (β : UnitAddCircle) s = G s := hval; rw [hval']; ring
private lemma EM2_bound_term_xh4v2 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) (N : ℕ) : ‖hurwitzZeta (β : UnitAddCircle) s - ((∑ n ∈ Finset.range N, (((((n : ℝ) + β : ℝ)) : ℂ) ^ (-s))) + (((((N : ℝ) + β : ℝ)) : ℂ) ^ (1 - s)) / (s - 1) + (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s)) / 2 + s * (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) / 12)‖ ≤ ‖s‖ * ‖s + 1‖ / 12 * (((N : ℝ) + β) ^ (-s.re - 1)) / (s.re + 1) := by
  have h := hurwitzZeta_EM2_xh4v2 hβ0 hβ1 hs h1 N; have hEq : hurwitzZeta (β : UnitAddCircle) s - ((∑ n ∈ Finset.range N,
        (((((n : ℝ) + β : ℝ)) : ℂ) ^ (-s)))
        + (((((N : ℝ) + β : ℝ)) : ℂ) ^ (1 - s)) / (s - 1)
        + (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s)) / 2
        + s * (((((N : ℝ) + β : ℝ)) : ℂ) ^ (-s - 1)) / 12)
      = -(s * (s + 1) / 2) * ∫ u in Ioi (N:ℝ),
          ((((Int.fract u) ^ 2 - Int.fract u + 1/6 : ℝ)) : ℂ) * (((((u : ℝ) + β : ℝ)) : ℂ) ^ (-s - 2)) := by
    linear_combination h
  rw [hEq, norm_mul, norm_neg]; have hJ := norm_B2_integral_le_xh4v2 (β := β) hβ0 N (s := s) (by linarith); refine (mul_le_mul_of_nonneg_left hJ (by positivity)).trans (le_of_eq ?_); rw [norm_div, norm_mul, Complex.norm_ofNat]; ring
private lemma sum_ZMod_eq_sum_Icc_xh4v2 (χ : DirichletCharacter ℂ q) (s : ℂ) : (∑ a ∈ Finset.Icc 1 q, χ a * hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s) = ∑ j : ZMod q, χ j * hurwitzZeta (ZMod.toAddCircle j) s := by
  refine Finset.sum_bij (fun a _ => (a : ZMod q)) ?_ ?_ ?_ ?_
  · intro a ha; exact Finset.mem_univ _
  · -- injectivity on `Icc 1 q`
    intro a1 ha1 a2 ha2 heq; simp only [Finset.mem_Icc] at ha1 ha2; have hmod : a1 % q = a2 % q := by rw [← ZMod.val_natCast q a1, ← ZMod.val_natCast q a2, heq]
    have key : ∀ (a : ℕ), 1 ≤ a → a ≤ q → ∀ (b : ℕ), 1 ≤ b → b ≤ q → a % q = b % q → a = b := by
      intro a ha1' ha2' b hb1' hb2' h; rcases eq_or_lt_of_le ha2' with haq | halt
      · rcases eq_or_lt_of_le hb2' with hbq | hblt
        · rw [haq, hbq]
        · rw [haq, Nat.mod_self, Nat.mod_eq_of_lt hblt] at h
          omega
      · rcases eq_or_lt_of_le hb2' with hbq | hblt
        · rw [hbq, Nat.mod_self, Nat.mod_eq_of_lt halt] at h
          omega
        · rw [Nat.mod_eq_of_lt halt, Nat.mod_eq_of_lt hblt] at h
          exact h
    exact key a1 ha1.1 ha1.2 a2 ha2.1 ha2.2 hmod
  · -- surjectivity
    intro b _; rcases eq_or_ne b 0 with hb | hb
    · refine ⟨q, ?_, ?_⟩
      · simp only [Finset.mem_Icc]
        exact ⟨NeZero.one_le, le_rfl⟩
      · rw [hb]
        exact ZMod.natCast_self q
    · refine ⟨b.val, ?_, ?_⟩
      · simp only [Finset.mem_Icc]
        refine ⟨?_, ?_⟩
        · rcases Nat.eq_zero_or_pos b.val with h | h
          · exact absurd ((ZMod.val_eq_zero b).mp h) hb
          · exact h
        · exact le_of_lt (ZMod.val_lt b)
      · exact ZMod.natCast_zmod_val b
  · -- the summands agree
    intro a ha; simp only [Finset.mem_Icc] at ha; congr 2; rw [ZMod.toAddCircle_apply]; rcases eq_or_lt_of_le ha.2 with hq | hlt
    · rw [hq, ZMod.natCast_self, ZMod.val_zero, Nat.cast_zero, zero_div]
      have h1' : ((q : ℝ) / q) = 1 := by rw [div_self]; exact_mod_cast NeZero.ne q
      rw [h1', AddCircle.coe_period]; simp
    · rw [ZMod.val_cast_of_lt hlt]
private lemma LFunction_eq_sum_Icc_xh4v2 (χ : DirichletCharacter ℂ q) (s : ℂ) : DirichletCharacter.LFunction χ s = (q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a * hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s := by rw [DirichletCharacter.LFunction, ZMod.LFunction, sum_ZMod_eq_sum_Icc_xh4v2]
/-- Helper: Euler Maclaurin with two Bernoulli terms for the Hurwitz zeta functions of
`L(s, χ) = q^(-s) Σ_{a=1}^{q} χ(a) ζ(s, a/q)`, Davenport Chapter 9, Edwards Chapter 6, Titchmarsh
display 2.1.5 shifted by `a/q`, with the remainder bound from `|B₂| ≤ 1/6`, the shifted analogue
of `Feed1122ZetaLowBox.riemannZeta_eq_EM2` and `norm_EM2_int_le`. Class MEDIUM. -/
private theorem LFunction_EM2_bound_xh4v2 (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) (N : ℕ) : ‖DirichletCharacter.LFunction χ s - (q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a * ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) + ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 + s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ ≤ ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [LFunction_eq_sum_Icc_xh4v2, ← mul_sub, norm_mul]; have hnorm : ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) := by rw [show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; ring]; rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]; simp
  rw [hnorm]; have hsplit : (∑ a ∈ Finset.Icc 1 q,
        χ a * hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s) -
      (∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12))
      = ∑ a ∈ Finset.Icc 1 q, χ a * (hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s -
        ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl ?_; intro a ha; ring
  rw [hsplit]; have hcast : ∀ (a n : ℕ), ((n : ℂ) + (a : ℂ) / q) = (((((n : ℝ) + (a : ℝ) / q : ℝ)) : ℂ)) := by
    intro a n; have h1 : ((a : ℂ)) = (((a : ℝ)) : ℂ) := by push_cast; ring
    have h2 : ((q : ℂ)) = (((q : ℝ)) : ℂ) := by push_cast; ring
    rw [h1, h2, ← Complex.ofReal_div,
      show ((n : ℂ)) = (((n : ℝ)) : ℂ) by push_cast; ring, ← Complex.ofReal_add]
  have hb1 : ‖∑ a ∈ Finset.Icc 1 q, χ a *
        (hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s -
          ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
            ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
            s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12))‖
      ≤ ∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * (‖s‖ * ‖s + 1‖ / 12 *
        (((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_); intro a ha; simp only [Finset.mem_Icc] at ha; have hβ0 : (0:ℝ) < (a:ℝ)/q := by
      have : (0:ℝ) < (a:ℝ) := by exact_mod_cast ha.1
      positivity
    have hβ1 : (a:ℝ)/q ≤ 1 := by rw [div_le_one hq0]; exact_mod_cast ha.2
    have hconv : hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s -
          ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
            ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) +
            ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
            s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)
        = hurwitzZeta ((((a : ℝ) / q : ℝ)) : UnitAddCircle) s -
          ((∑ n ∈ Finset.range N, (((((n : ℝ) + (a : ℝ) / q : ℝ)) : ℂ) ^ (-s))) +
            (((((N : ℝ) + (a : ℝ) / q : ℝ)) : ℂ) ^ (1 - s)) / (s - 1) +
            (((((N : ℝ) + (a : ℝ) / q : ℝ)) : ℂ) ^ (-s)) / 2 +
            s * (((((N : ℝ) + (a : ℝ) / q : ℝ)) : ℂ) ^ (-s - 1)) / 12) := by
      simp only [hcast a]
    rw [norm_mul, hconv]; exact mul_le_mul_of_nonneg_left (EM2_bound_term_xh4v2 hβ0 hβ1 hs h1 N) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left hb1 (by positivity)).trans (le_of_eq ?_); rw [Finset.mul_sum]; rw [Finset.sum_congr rfl (fun a ha => by ring : ∀ a ∈ Finset.Icc 1 q,
    (q : ℝ) ^ (-s.re) * (‖χ a‖ * (‖s‖ * ‖s + 1‖ / 12 *
        (((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1)))
      = ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
          (‖χ a‖ * (((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1))) / (s.re + 1))]
  rw [← Finset.sum_div, Finset.mul_sum]
private lemma pair_mul_toC_xh4v2 (z w : ℚ × ℚ) : (((z.1*w.1 - z.2*w.2 : ℚ) : ℂ) + ((z.1*w.2 + z.2*w.1 : ℚ) : ℂ) * Complex.I) = (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) * ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)) := by
  have h1 : ((z.1*w.1 - z.2*w.2 : ℚ) : ℂ) = (z.1:ℂ)*(w.1:ℂ) - (z.2:ℂ)*(w.2:ℂ) := by push_cast; ring
  have h2 : ((z.1*w.2 + z.2*w.1 : ℚ) : ℂ) = (z.1:ℂ)*(w.2:ℂ) + (z.2:ℂ)*(w.1:ℂ) := by push_cast; ring
  rw [h1, h2]; ring_nf; simp [Complex.I_sq]; ring
private lemma pair_add_toC_xh4v2 (z w : ℚ × ℚ) : (((z.1 + w.1 : ℚ) : ℂ) + ((z.2 + w.2 : ℚ) : ℂ) * Complex.I) = (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) + ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)) := by push_cast; ring
private lemma pair_sub_toC_xh4v2 (z w : ℚ × ℚ) : (((z.1 - w.1 : ℚ) : ℂ) + ((z.2 - w.2 : ℚ) : ℂ) * Complex.I) = (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)) := by push_cast; ring
private lemma pair_scale_toC_xh4v2 (r : ℚ) (z : ℚ × ℚ) : (((r*z.1 : ℚ) : ℂ) + ((r*z.2 : ℚ) : ℂ) * Complex.I) = (r : ℂ) * ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) := by push_cast; ring
private lemma pair_pow_toC_xh4v2 (z : ℚ × ℚ) (n : ℕ) :
    let gmul : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    (((gpow z n).1 : ℂ) + ((gpow z n).2 : ℂ) * Complex.I) = (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))^n := by
  dsimp only; induction n with
  | zero => norm_num
  | succ n ih =>
    simp only []; rw [pair_mul_toC_xh4v2]; rw [ih, pow_succ]; ring
private lemma log_series_error_xh4v2 {n : ℕ} (hn : 0 < n) (hn' : n ≤ 512) :
    let b := Nat.clog 2 n
    let x : ℚ := 1 - (n : ℚ) / 2^b
    let u : ℚ := b * (69314718 / 100000000 : ℚ) -
      ∑ j ∈ Finset.range 30, x ^ (j + 1) / (j + 1)
    let l : ℚ := (⌊(10:ℚ)^9 * u⌋ : ℚ) / 10^9
    |Real.log n - (l : ℝ)| ≤ 1 / 10000000 := by
  let b := Nat.clog 2 n; let x : ℚ := 1 - (n : ℚ) / 2^b; let u : ℚ := b * (69314718 / 100000000 : ℚ) -
    ∑ j ∈ Finset.range 30, x ^ (j + 1) / (j + 1)
  let l : ℚ := (⌊(10:ℚ)^9 * u⌋ : ℚ) / 10^9; change |Real.log n - (l : ℝ)| ≤ 1 / 10000000; have htab : ∀ j : Fin 513, 0 < j.val →
      Nat.clog 2 j.val ≤ 9 ∧ j.val ≤ 2^(Nat.clog 2 j.val) ∧
      2^(Nat.clog 2 j.val) ≤ 2*j.val := by decide +kernel
  obtain ⟨hb, hl, hh⟩ := htab ⟨n, by omega⟩ hn; change b ≤ 9 at hb; change n ≤ 2^b at hl; change 2^b ≤ 2*n at hh; have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hbl : (n : ℝ) ≤ 2^b := by exact_mod_cast hl
  have hbh : (2 : ℝ)^b ≤ 2*n := by exact_mod_cast hh
  have hb9 : (b : ℝ) ≤ 9 := by exact_mod_cast hb
  have hxr : (x : ℝ) = 1 - (n : ℝ) / 2^b := by simp [x]
  have hx0 : 0 ≤ (x : ℝ) := by rw [hxr]; exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hbl)
  have hx2 : (x : ℝ) ≤ 1 / 2 := by rw [hxr]; have : (1/2 : ℝ) ≤ n / 2^b := (le_div_iff₀ (by positivity)).mpr (by linarith); linarith
  have he := Real.abs_log_sub_add_sum_range_le (x := (x : ℝ))
    (by rw [abs_of_nonneg hx0]; linarith) 30
  rw [abs_of_nonneg hx0] at he; have he' : ((x : ℝ) ^ 31) / (1 - (x : ℝ)) ≤ 1 / 100000000 := by apply (div_le_iff₀ (by linarith)).mpr; have hp := pow_le_pow_left₀ hx0 hx2 31; norm_num at hp; linarith
  have heq : Real.log (1 - (x : ℝ)) = Real.log n - b * Real.log 2 := by rw [hxr, sub_sub_cancel, Real.log_div hn0.ne' (by positivity), Real.log_pow]
  rw [heq] at he; have hu : (u : ℝ) = (b : ℝ) * (69314718 / 100000000 : ℝ) -
      ∑ j ∈ Finset.range 30, (x : ℝ) ^ (j + 1) / (j + 1) := by simp [u]
  have hfloor := Int.floor_le ((10:ℚ)^9*u); have hfloor' := Int.lt_floor_add_one ((10:ℚ)^9*u); have hround : l ≤ u ∧ u < l + 1 / 10^9 := by
    dsimp only [l]; constructor
    · exact (div_le_iff₀ (by norm_num)).mpr (by simpa [mul_comm] using hfloor)
    · rw [← add_div]
      exact (lt_div_iff₀ (by norm_num)).mpr (by simpa [mul_comm] using hfloor')
  have hround' : (l : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) < (l : ℝ) + 1 / 10^9 := by
    constructor
    · exact_mod_cast hround.1
    · have hi : (u : ℝ) < ((l + 1 / 10^9 : ℚ) : ℝ) := Rat.cast_lt.mpr hround.2
      push_cast at hi; exact hi
  obtain ⟨hlo, hup⟩ := abs_le.mp (he.trans he'); have h2lo := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) b); have h2hi := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) b); rw [abs_le]; constructor <;> linarith [hround'.1, hround'.2, Nat.cast_nonneg (α := ℝ) b]
private lemma nat_cpow_split_xh4v2 (b : ℕ) (hb : 0 < b) (s0 w : ℂ) : (b : ℂ)^(-(s0 + w)) = (b : ℂ)^(-s0) * Complex.exp (-w * (Real.log b : ℂ)) := by
  have hbne : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hlog : Complex.log (b : ℂ) = (Real.log b : ℂ) := by rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg b)]
  rw [Complex.cpow_def_of_ne_zero hbne, Complex.cpow_def_of_ne_zero hbne, hlog]; rw [← Complex.exp_add]; congr 1; ring
private lemma geom_tail_xh4v2 (x w : ℂ) (hx : x ≠ 0) (hxw : x + w ≠ 0) (N : ℕ) : (x + w)⁻¹ - ∑ j ∈ Finset.range (N + 1), (-w)^j / x^(j + 1) = (-w)^(N + 1) / (x^(N + 1) * (x + w)) := by
  induction N with
  | zero =>
      simp; field_simp [hx, hxw]; ring
  | succ N ih =>
      rw [Finset.sum_range_succ]; have hxN : x^(N + 2) ≠ 0 := pow_ne_zero _ hx
      calc (x + w)⁻¹ - (∑ j ∈ Finset.range (N + 1), (-w)^j / x^(j + 1) + (-w)^(N + 1) / x^(N + 1 + 1))
          = ((x + w)⁻¹ - ∑ j ∈ Finset.range (N + 1), (-w)^j / x^(j + 1)) - (-w)^(N + 1) / x^(N + 2) := by ring
        _ = (-w)^(N + 1) / (x^(N + 1) * (x + w)) - (-w)^(N + 1) / x^(N + 2) := by rw [ih]
        _ = (-w)^(N + 1 + 1) / (x^(N + 1 + 1) * (x + w)) := by field_simp [hx, hxw, hxN]; ring
private lemma nat_cpow_norm_le_one_xh4v2 (b : ℕ) (hb1 : 1 ≤ b) (z : ℂ) (hz : 0 ≤ z.re) : ‖(b : ℂ)^(-z)‖ ≤ 1 := by
  have hb : 0 < b := by omega
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hbc : (b : ℂ) = ((b : ℝ) : ℂ) := by push_cast; ring
  rw [hbc, Complex.norm_cpow_eq_rpow_re_of_pos hbpos]; have hbge : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  exact Real.rpow_le_one_of_one_le_of_nonpos hbge (by simp; linarith)
private lemma pair_sum_toC_xh4v2 {ι : Type*} (s : Finset ι) (f : ι → ℚ × ℚ) : (((s.sum f).1 : ℂ) + ((s.sum f).2 : ℂ) * Complex.I) = ∑ i ∈ s, (((f i).1 : ℂ) + ((f i).2 : ℂ) * Complex.I) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]; have hL : ((((f a + s.sum f).1 : ℚ) : ℂ) + ((f a + s.sum f).2 : ℚ) * Complex.I) =
          (((f a).1 : ℂ) + ((f a).2 : ℂ) * Complex.I) +
            (((s.sum f).1 : ℂ) + ((s.sum f).2 : ℂ) * Complex.I) := by
        exact pair_add_toC_xh4v2 (f a) (s.sum f)
      rw [hL, ← ih]
private lemma round9_coord_xh4v2 (u : ℚ) : |(u : ℝ) - (((⌊(10:ℚ)^9 * u⌋ : ℚ) / (10:ℚ)^9 : ℚ) : ℝ)| ≤ 1 / 1000000000 := by
  let r : ℚ := (⌊(10:ℚ)^9 * u⌋ : ℚ) / (10:ℚ)^9; change |(u : ℝ) - (r : ℝ)| ≤ 1 / 1000000000; have hl : r ≤ u := by dsimp only [r]; apply (div_le_iff₀ (by norm_num : (0:ℚ) < (10:ℚ)^9)).mpr; rw [mul_comm u]; exact Int.floor_le _
  have hh : u < r + (1:ℚ) / 1000000000 := by
    dsimp only [r]; have h := Int.lt_floor_add_one ((10:ℚ)^9 * u); have h' : (10:ℚ)^9 * u < (⌊(10:ℚ)^9 * u⌋ : ℚ) + 1 := by exact_mod_cast h
    rw [← sub_pos] at h' ⊢; have hd : (0:ℚ) < (10:ℚ)^9 := by norm_num
    field_simp [hd]; nlinarith [h']
  have hl' : (r : ℝ) ≤ (u : ℝ) := by exact_mod_cast hl
  have hh' : (u : ℝ) < (r : ℝ) + 1 / 1000000000 := by
    have hcast : ((r + (1:ℚ) / 1000000000 : ℚ) : ℝ) = (r : ℝ) + 1 / 1000000000 := by push_cast; ring
    rw [← hcast]; exact_mod_cast hh
  have hu : (0:ℝ) ≤ (u:ℝ) - (r:ℝ) := by linarith
  rw [abs_of_nonneg hu]; linarith
private lemma round9_pair_error_xh4v2 (z : ℚ × ℚ) : ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((((⌊(10:ℚ)^9 * z.1⌋ : ℚ) / (10:ℚ)^9 : ℚ) : ℂ) + (((⌊(10:ℚ)^9 * z.2⌋ : ℚ) / (10:ℚ)^9 : ℚ) : ℂ) * Complex.I))‖ ≤ 2 / 1000000000 := by
  let r1 : ℚ := (⌊(10:ℚ)^9 * z.1⌋ : ℚ) / (10:ℚ)^9; let r2 : ℚ := (⌊(10:ℚ)^9 * z.2⌋ : ℚ) / (10:ℚ)^9; change ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((r1 : ℂ) + (r2 : ℂ) * Complex.I))‖ ≤ 2 / 1000000000; refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_; have hre : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((r1 : ℂ) + (r2 : ℂ) * Complex.I)).re =
      (z.1 : ℝ) - (r1 : ℝ) := by
    simp [Complex.sub_re, Complex.add_re, Complex.mul_re]
  have him : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) - ((r1 : ℂ) + (r2 : ℂ) * Complex.I)).im =
      (z.2 : ℝ) - (r2 : ℝ) := by
    simp [Complex.sub_im, Complex.add_im, Complex.mul_im]
  rw [hre, him]; have h1 := round9_coord_xh4v2 z.1; have h2 := round9_coord_xh4v2 z.2; change |(z.1:ℝ) - (r1:ℝ)| ≤ _ at h1; change |(z.2:ℝ) - (r2:ℝ)| ≤ _ at h2; linarith
private lemma chain_sq_step_xh4v2 (u v w : ℂ) (e : ℝ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1 + 1/1000) (he : ‖u - v‖ ≤ e) (hw : ‖v^2 - w‖ ≤ 2/1000000000) : ‖u^2 - w‖ ≤ (201/100 : ℝ) * e + 2/1000000000 := by
  have h1 : ‖u^2 - v^2‖ ≤ (201/100 : ℝ) * e := by
    have hid : u^2 - v^2 = (u - v) * (u + v) := by ring
    rw [hid, norm_mul]; have huv : ‖u + v‖ ≤ 2 + 1/1000 := by have h := norm_add_le u v; linarith
    have he0 : 0 ≤ e := le_trans (norm_nonneg _) he; have hvn : 0 ≤ ‖u - v‖ := norm_nonneg _; nlinarith
  have htri := norm_sub_le_norm_sub_add_norm_sub (u^2) (v^2) w; linarith
private lemma pair_inv_toC_xh4v2 (z : ℚ × ℚ) (hz : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)) ≠ 0) : (((z.1/(z.1^2+z.2^2) : ℚ) : ℂ) + ((-z.2/(z.1^2+z.2^2) : ℚ) : ℂ) * Complex.I) = (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))⁻¹ := by
  have hd : z.1^2 + z.2^2 ≠ 0 := by
    intro h0; have hr : (z.1:ℝ)^2 + (z.2:ℝ)^2 = 0 := by
      have h1 : ((z.1^2 + z.2^2 : ℚ) : ℝ) = 0 := by exact_mod_cast h0
      push_cast at h1; exact h1
    have h1 : (z.1:ℝ) = 0 := by nlinarith [sq_nonneg (z.1:ℝ), sq_nonneg (z.2:ℝ)]
    have h2 : (z.2:ℝ) = 0 := by nlinarith [sq_nonneg (z.1:ℝ), sq_nonneg (z.2:ℝ)]
    apply hz; have hc1 : (z.1:ℂ) = 0 := by exact_mod_cast h1
    have hc2 : (z.2:ℂ) = 0 := by exact_mod_cast h2
    simp [hc1, hc2]
  apply eq_inv_of_mul_eq_one_left; have hdC : ((z.1:ℂ)^2 + (z.2:ℂ)^2) ≠ 0 := by
    have : ((z.1:ℂ)^2 + (z.2:ℂ)^2) = ((z.1^2 + z.2^2 : ℚ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast hd
  push_cast; field_simp [hdC]; ring_nf; simp [Complex.I_sq]
private lemma Rcoef_spec_xh4v2 (q : ℕ) (hq : 0 < q) (σ t : ℚ) (hx : ((σ : ℂ) + (t : ℂ) * Complex.I) - 1 ≠ 0) (a j : ℕ) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (r:ℚ) (z:ℚ × ℚ) => (r*z.1, r*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let gdiv := fun z w : ℚ × ℚ => gmul z (ginv w)
    let s : ℚ × ℚ := (σ,t)
    let Rcoef := fun a j => let M := 3*q + a; let inv := gdiv (1,0) (gsub s (1,0));
      if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s)
      else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ)
      else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1))
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let x : ℂ := s0 - 1
    let A : ℂ := ((3*q+a:ℕ):ℂ)/(q:ℂ)
    let B : ℂ := (q:ℂ)/(12*((3*q+a:ℕ):ℂ))
    TC (Rcoef a j) =
      if j = 0 then A*x⁻¹ + 1/2 + B*s0
      else if j = 1 then -(A)*(x^2)⁻¹ + B
      else ((-1:ℂ)^j) * A * ((x^(j+1))⁻¹) := by
  intro TC gadd gsub gmul gscale gpow ginv gdiv s Rcoef s0 x A B; have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hxC : x ≠ 0 := by simpa [x, s0] using hx
  have Hadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by intro z w; dsimp only [TC, gadd]; exact pair_add_toC_xh4v2 z w
  have Hsub : ∀ z w : ℚ × ℚ, TC (gsub z w) = TC z - TC w := by intro z w; dsimp only [TC, gsub]; exact pair_sub_toC_xh4v2 z w
  have Hmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by intro z w; dsimp only [TC, gmul]; exact pair_mul_toC_xh4v2 z w
  have Hscale : ∀ (r : ℚ) (z : ℚ × ℚ), TC (gscale r z) = (r : ℂ) * TC z := by intro r z; dsimp only [TC, gscale]; exact pair_scale_toC_xh4v2 r z
  have Hinv : ∀ z : ℚ × ℚ, TC z ≠ 0 → TC (ginv z) = (TC z)⁻¹ := by intro z hz; dsimp only [TC, ginv]; exact pair_inv_toC_xh4v2 z hz
  have Hdiv : ∀ z w : ℚ × ℚ, TC w ≠ 0 → TC (gdiv z w) = TC z / TC w := by intro z w hw; dsimp only [gdiv]; rw [Hmul, Hinv w hw, div_eq_mul_inv]
  have Hpow : ∀ (z : ℚ × ℚ) (n : ℕ), TC (gpow z n) = (TC z)^n := by
    intro z n; induction n with
    | zero => dsimp only [gpow, TC]; norm_num
    | succ n ih =>
      have hstep : gpow z (n+1) = gmul z (gpow z n) := rfl; rw [hstep, Hmul, ih, pow_succ]; ring
  have hsubTC : TC (gsub s (1,0)) = x := by dsimp only [TC, gsub, s, s0, x]; push_cast; ring
  have hsubne : TC (gsub s (1,0)) ≠ 0 := by rw [hsubTC]; exact hxC
  have hdivTC : TC (gdiv (1,0) (gsub s (1,0))) = x⁻¹ := by
    rw [Hdiv (1,0) (gsub s (1,0)) hsubne, hsubTC]; have h1 : TC ((1:ℚ),(0:ℚ)) = 1 := by dsimp only [TC]; norm_num
    rw [h1, one_div]
  have hsTC : TC s = s0 := by dsimp only [TC, s, s0]
  have hhalf : TC ((1/2:ℚ),(0:ℚ)) = (1/2:ℂ) := by dsimp only [TC]; norm_num
  dsimp only [Rcoef]; by_cases hj0 : j = 0
  · subst hj0
    simp only [if_true]; rw [Hadd, Hadd, Hscale, Hscale, hhalf, hsTC, hdivTC]; have hA : ((((3*q+a:ℕ):ℚ)/(q:ℚ) : ℚ) : ℂ) = A := by dsimp only [A]; push_cast; ring
    have hB : ((((q:ℚ)/(12*((3*q+a:ℕ):ℚ)) : ℚ)) : ℂ) = B := by dsimp only [B]; push_cast; ring
    rw [hA, hB]
  · by_cases hj1 : j = 1
    · subst hj1
      simp only [Nat.one_ne_zero, if_false, if_true]; rw [Hadd, Hscale, Hmul, hdivTC]; have hA' : (↑(-((((3*q+a:ℕ):ℚ)/(q:ℚ)))) : ℂ) = -A := by dsimp only [A]; push_cast; ring
      have hB'' : TC ((((q:ℚ)/(12*((3*q+a:ℕ):ℚ))), (0:ℚ)) : ℚ × ℚ) = B := by dsimp only [TC, B]; push_cast; norm_num
      rw [hA', hB'']; field_simp [hxC]
    · simp only [if_neg hj0, if_neg hj1]
      rw [Hscale]; push_cast; have hp := Hpow (gdiv (1,0) (gsub s (1,0))) (j+1); rw [hp, hdivTC]; rw [show x⁻¹ ^ (j+1) = (x^(j+1))⁻¹ by rw [inv_pow]]; have hAeq : ((((3 * (q:ℚ) + (a:ℚ)) / (q:ℚ)) : ℚ) : ℂ) = A := by dsimp only [A]; push_cast; ring
      by_cases hev : j % 2 = 0
      · rw [if_pos hev]
        have hj2 : Even j := Nat.even_iff.mpr hev; obtain ⟨m, rfl⟩ := hj2; rw [hAeq]; have hpow : (-1:ℂ)^(m+m) = 1 := by rw [show m + m = 2*m by ring, pow_mul]; norm_num
        rw [hpow]; ring
      · rw [if_neg hev]
        have hj2 : Odd j := Nat.odd_iff.mpr (by omega); obtain ⟨m, hm⟩ := hj2; rw [hm]; have hneg : ((-(((3 * (q:ℚ) + (a:ℚ)) / (q:ℚ))) : ℚ) : ℂ) = -A := by dsimp only [A]; push_cast; ring
        rw [hneg]; have hpow : (-1:ℂ)^(2*m+1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [hpow]; ring
private lemma C_sum3x_xh4v2 (f : ℕ → ℚ × ℚ) :
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let sum3 : (ℕ → ℚ × ℚ) → ℚ × ℚ := fun f => gadd (gadd (f 0) (f 1)) (f 2)
    (((sum3 f).1 : ℂ) + ((sum3 f).2 : ℂ) * Complex.I)
      = ∑ n ∈ Finset.range 3, (((f n).1 : ℂ) + ((f n).2 : ℂ) * Complex.I) := by
  intro gadd sum3; dsimp only [sum3, gadd]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; push_cast; ring
private lemma Tcoef_spec_xh4v2 (q : ℕ) (hq : 0 < q) (B : ℕ → ℚ × ℚ) (σ t : ℚ) (lQ : ℕ → ℚ) (k a : ℕ) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (r:ℚ) (z:ℚ × ℚ) => (r*z.1, r*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let gdiv := fun z w : ℚ × ℚ => gmul z (ginv w)
    let s : ℚ × ℚ := (σ,t)
    let Rcoef := fun a j => let M := 3*q + a; let inv := gdiv (1,0) (gsub s (1,0));
      if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s)
      else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ)
      else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1))
    let sum3 : (ℕ → ℚ × ℚ) → ℚ × ℚ := fun f => gadd (gadd (f 0) (f 1)) (f 2)
    let Tcoef : ℕ → ℕ → ℚ × ℚ := fun k a =>
      gadd (if k ≤ 8 then sum3 (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a))) else (0,0))
        (gmul (B (3*q+a)) ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum
          fun j => gscale ((((-1 : ℚ)^(k-j)) * (lQ (3*q+a))^(k-j)) / ((Nat.factorial (k-j) : ℚ))) (Rcoef a j)))
    TC (Tcoef k a)
      = (if k ≤ 8 then ((Finset.range 3).sum (fun n =>
          ((((-1:ℂ)^k) * (((lQ (q*n+a) : ℚ) : ℂ))^k) / ((k.factorial : ℕ) : ℂ))
            * TC (B (q*n+a)))) else 0)
        + TC (B (3*q+a)) *
          (Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j =>
            (((((-1:ℂ)^(k-j)) * (((lQ (3*q+a) : ℚ) : ℂ))^(k-j)) / (((k-j).factorial : ℕ) : ℂ))
              * TC (Rcoef a j))) := by
  intro TC gadd gsub gmul gscale gpow ginv gdiv s Rcoef sum3 Tcoef; have Hadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by intro z w; dsimp only [TC, gadd]; exact pair_add_toC_xh4v2 z w
  have Hmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by intro z w; dsimp only [TC, gmul]; exact pair_mul_toC_xh4v2 z w
  have Hscale : ∀ (r : ℚ) (z : ℚ × ℚ), TC (gscale r z) = (r : ℂ) * TC z := by intro r z; dsimp only [TC, gscale]; exact pair_scale_toC_xh4v2 r z
  have Hsum3 : ∀ f : ℕ → ℚ × ℚ, TC (sum3 f) = ∑ n ∈ Finset.range 3, TC (f n) := by intro f; exact C_sum3x_xh4v2 f
  have HsumIcc : ∀ (sf : Finset ℕ) (f : ℕ → ℚ × ℚ), TC (sf.sum f) = sf.sum (fun j => TC (f j)) := by intro sf f; dsimp only [TC]; exact pair_sum_toC_xh4v2 sf f
  dsimp only [Tcoef]; by_cases hk : k ≤ 8
  · simp only [if_pos hk]
    rw [Hadd, Hmul]; have hS : TC (sum3 (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))) =
        (Finset.range 3).sum (fun n => ((((-1:ℂ)^k) * (((lQ (q*n+a) : ℚ) : ℂ))^k) / ((k.factorial : ℕ) : ℂ)) * TC (B (q*n+a))) := by
      rw [show TC (sum3 (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))) =
          (Finset.range 3).sum (fun n => TC (gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))) from Hsum3 (fun n => gscale (((-1 : ℚ)^k) * (lQ (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a)))]
      refine Finset.sum_congr rfl ?_; intro n hn; rw [Hscale]; congr 1
      push_cast; ring
    rw [hS]; congr 1; rw [HsumIcc]; exact congrArg (fun z => TC (B (3*q+a)) * z) (Finset.sum_congr rfl (fun j hj => by
      rw [Hscale]; congr 1; push_cast; ring))
  · simp only [if_neg hk]
    rw [Hadd, Hmul]; have h0 : TC ((0:ℚ),(0:ℚ)) = 0 := by dsimp only [TC]; norm_num
    simp only [h0, zero_add]; rw [HsumIcc]; exact congrArg (fun z => TC (B (3*q+a)) * z) (Finset.sum_congr rfl (fun j hj => by
      rw [Hscale]; congr 1; push_cast; ring))
private lemma E_poly2_xh4v2 (l w : ℂ) : (∑ m ∈ Finset.range 9, (-w * l)^m / (m.factorial : ℂ)) = ∑ m ∈ Finset.range 9, ((((-1:ℂ)^m) * l^m) / (m.factorial : ℂ)) * w^m := by
  refine Finset.sum_congr rfl ?_; intro m hm; have h1 : (-w * l)^m = (-1:ℂ)^m * l^m * w^m := by rw [show (-w * l) = ((-1) * w) * l by ring, mul_pow, mul_pow]; ring
  rw [h1]; ring
private lemma R_poly2_xh4v2 (q a : ℕ) (s0 w : ℂ) (hs1 : s0 - 1 ≠ 0) :
    let A : ℂ := ((3*q+a:ℕ):ℂ)/(q:ℂ)
    let B : ℂ := (q:ℂ)/(12*((3*q+a:ℕ):ℂ))
    let R : ℂ := A * (∑ j ∈ Finset.range 9, (-w)^j / (s0-1)^(j+1)) + 1/2 + B*(s0+w)
    let g : ℕ → ℂ := fun j => if j=0 then A*(s0-1)⁻¹ + 1/2 + B*s0
      else if j=1 then -(A)*((s0-1)^2)⁻¹ + B
      else ((-1:ℂ)^j) * A * ((s0-1)^(j+1))⁻¹
    R = ∑ j ∈ Finset.range 9, g j * w^j := by
  intro A B R g; have hsum : (∑ j ∈ Finset.range 9, (-w)^j / (s0-1)^(j+1))
      = ∑ j ∈ Finset.range 9, ((-1:ℂ)^j * w^j) / (s0-1)^(j+1) := by
    refine Finset.sum_congr rfl ?_; intro j hj; rw [show (-w)^j = (-1:ℂ)^j * w^j by
      rw [show (-w:ℂ) = (-1)*w by ring, mul_pow]]
  dsimp only [R, g]; rw [hsum]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; field_simp [hs1]; ring
private lemma conv9_xh4v2 (f g : ℕ → ℂ) (w : ℂ) : (∑ m ∈ Finset.range 9, f m * w^m) * (∑ j ∈ Finset.range 9, g j * w^j) = ∑ k ∈ Finset.range 17, (∑ j ∈ Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8), f (k - j) * g j) * w^k := by
  have hL : (∑ m ∈ Finset.range 9, f m * w^m) * (∑ j ∈ Finset.range 9, g j * w^j)
      = ∑ p ∈ (Finset.range 9) ×ˢ (Finset.range 9), f p.1 * g p.2 * w^(p.1+p.2) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']; refine Finset.sum_congr rfl ?_; intro p hp; rw [pow_add]; ring
  have hR : (∑ k ∈ Finset.range 17,
        (∑ j ∈ Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8), f (k - j) * g j) * w^k)
      = ∑ x ∈ (Finset.range 17).sigma (fun k => Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)),
          f (x.1 - x.2) * g x.2 * w^x.1 := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl ?_; intro k hk; rw [Finset.sum_mul]
  rw [hL, hR]; refine Finset.sum_nbij' (fun p : ℕ × ℕ => (⟨p.1 + p.2, p.2⟩ : Sigma fun k => ℕ))
    (fun x : Sigma fun k => ℕ => (x.1 - x.2, x.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp; simp only [Finset.mem_range] at hp1 hp2; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]; refine ⟨?_, ?_, ?_⟩
    · omega
    · by_cases h : p.1 + p.2 ≤ 8 <;> simp [h] <;> omega
    · simp only [min_def]; by_cases h : p.1 + p.2 ≤ 8 <;> simp [h] <;> omega
  · intro x hx
    rcases x with ⟨k, j⟩; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx; obtain ⟨hk, hjlo, hjhi⟩ := hx; have hj8 : j ≤ 8 := by simp only [min_def] at hjhi; by_cases h : k ≤ 8 <;> simp [h] at hjhi <;> omega
    have hjle : j ≤ k := by simp only [min_def] at hjhi; by_cases h : k ≤ 8 <;> simp [h] at hjhi <;> omega
    simp only [Finset.mem_product, Finset.mem_range]; constructor
    · by_cases h : k ≤ 8
      · simp only [h, if_true] at hjlo; omega
      · simp only [h, if_false] at hjlo; omega
    · exact lt_of_le_of_lt hj8 (by norm_num)
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp; simp only [Finset.mem_range] at hp1 hp2; ext
    · show p.1 + p.2 - p.2 = p.1
      omega
    · rfl
  · intro x hx
    rcases x with ⟨k, j⟩; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx; obtain ⟨hk, hjlo, hjhi⟩ := hx; have hjle : j ≤ k := by simp only [min_def] at hjhi; by_cases h : k ≤ 8 <;> simp [h] at hjhi <;> omega
    ext
    · show k - j + j = k
      omega
    · rfl
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp; simp only [Finset.mem_range] at hp1 hp2; have hsub : p.1 + p.2 - p.2 = p.1 := by omega
    rw [hsub, pow_add]
private lemma sum9_17_xh4v2 (f : ℕ → ℂ) (w : ℂ) : (Finset.range 9).sum (fun m => f m * w^m) = (Finset.range 17).sum (fun k => (if k ≤ 8 then f k else 0) * w^k) := by
  rw [show (17:ℕ) = 9 + 8 by decide, Finset.sum_range_add]; have htail : (Finset.range 8).sum (fun x => (if 9 + x ≤ 8 then f (9 + x) else 0) * w^(9+x)) = 0 := by apply Finset.sum_eq_zero; intro x hx; have hx8 := Finset.mem_range.mp hx; rw [if_neg (by omega), zero_mul]
  rw [htail, add_zero]; refine Finset.sum_congr rfl ?_; intro k hk; have hk8 : k ≤ 8 := by have := Finset.mem_range.mp hk; omega
  rw [if_pos hk8]
private lemma cpow_div_nat_xh4v2 (q M : ℕ) (hq : 0 < q) (hM : 0 < M) (w : ℂ) : ((M:ℂ)/(q:ℂ))^w = (M:ℂ)^w / (q:ℂ)^w := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hMC : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hMR : (0:ℝ) < M := by exact_mod_cast hM
  have hlogM : Complex.log (M:ℂ) = (Real.log M : ℂ) := by rw [← Complex.ofReal_natCast M, Complex.ofReal_log (Nat.cast_nonneg M)]
  have hlogq : Complex.log (q:ℂ) = (Real.log q : ℂ) := by rw [← Complex.ofReal_natCast q, Complex.ofReal_log (Nat.cast_nonneg q)]
  have hlogdiv : Complex.log ((M:ℂ)/(q:ℂ)) = ((Real.log M - Real.log q : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast M, ← Complex.ofReal_natCast q, ← Complex.ofReal_div,
      ← Complex.ofReal_log (by positivity)]
    congr 1; exact Real.log_div hMR.ne' hqR.ne'
  rw [Complex.cpow_def_of_ne_zero (div_ne_zero hMC hqC), Complex.cpow_def_of_ne_zero hMC,
    Complex.cpow_def_of_ne_zero hqC, hlogdiv, hlogM, hlogq, ← Complex.exp_sub]
  congr 1; push_cast; ring
private lemma cpow_mul_div_base_nat_xh4v2 (q M : ℕ) (hq : 0 < q) (hM : 0 < M) (s : ℂ) : (q:ℂ)^(-s) * (((M:ℂ)/(q:ℂ)))^(-s) = (M:ℂ)^(-s) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [cpow_div_nat_xh4v2 q M hq hM (-s)]; have hqpow : (q:ℂ)^(-s) ≠ 0 := by simp [hqC]
  field_simp [hqpow]
private lemma cpow_one_sub_nat_xh4v2 (M : ℕ) (hM : 0 < M) (s : ℂ) : (M:ℂ)^(1-s) = (M:ℂ) * (M:ℂ)^(-s) := by
  have hne : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [show (1:ℂ)-s = 1 + (-s) by ring, Complex.cpow_add _ _ hne, Complex.cpow_one]
private lemma cpow_neg_sub_one_nat_xh4v2 (M : ℕ) (hM : 0 < M) (s : ℂ) : (M:ℂ)^(-s-1) = (M:ℂ)^(-s) / (M:ℂ) := by
  have hne : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [show (-s-1:ℂ) = (-s) + (-1) by ring, Complex.cpow_add _ _ hne,
    Complex.cpow_neg_one, div_eq_mul_inv]
private lemma cpow_frac_aux_xh4v2 (q n a : ℕ) (hq : 0 < q) (hna : 0 < q*n+a) (s : ℂ) : (q:ℂ)^(-s) * (((n:ℂ) + ((a:ℕ):ℂ)/(q:ℂ))^(-s)) = (((q*n+a:ℕ):ℂ))^(-s) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hbase : ((n:ℂ) + ((a:ℕ):ℂ)/(q:ℂ)) = (((q*n+a:ℕ):ℂ)/(q:ℂ)) := by push_cast; field_simp [hqC]
  rw [hbase]; exact cpow_mul_div_base_nat_xh4v2 q (q*n+a) hq hna s
private lemma cpow_half_aux_xh4v2 (q a : ℕ) (hq : 0 < q) (s : ℂ) : (q:ℂ)^(-s) * ((((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ))^(-s))/2) = (((3*q+a:ℕ):ℂ))^(-s) * (1/2) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hMpos : 0 < 3*q+a := by omega
  have hbase : ((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ)) = (((3*q+a:ℕ):ℂ)/(q:ℂ)) := by push_cast; field_simp [hqC]
  rw [hbase]; have h := cpow_mul_div_base_nat_xh4v2 q (3*q+a) hq hMpos s
  calc (q:ℂ)^(-s) * (((((3*q+a:ℕ):ℂ)/(q:ℂ))^(-s))/2)
      = ((q:ℂ)^(-s) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))^(-s)))/2 := by ring
    _ = (((3*q+a:ℕ):ℂ))^(-s)/2 := by rw [h]
    _ = (((3*q+a:ℕ):ℂ))^(-s) * (1/2) := by ring
private lemma cpow_pole_aux_xh4v2 (q a : ℕ) (hq : 0 < q) (s : ℂ) : (q:ℂ)^(-s) * ((((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ))^(1-s))/(s-1)) = (((3*q+a:ℕ):ℂ))^(-s) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*((s-1)⁻¹)) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hMpos : 0 < 3*q+a := by omega
  have hbase : ((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ)) = (((3*q+a:ℕ):ℂ)/(q:ℂ)) := by push_cast; field_simp [hqC]
  rw [hbase, cpow_div_nat_xh4v2 q (3*q+a) hq hMpos (1-s)]; rw [cpow_one_sub_nat_xh4v2 (3*q+a) hMpos s, cpow_one_sub_nat_xh4v2 q hq s]; have hMC : ((3*q+a:ℕ):ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  have hqpow : (q:ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hqC
  have hMpow : ((3*q+a:ℕ):ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hMC
  field_simp [hqC, hMC, hqpow, hMpow]
private lemma cpow_B2_aux_xh4v2 (q a : ℕ) (hq : 0 < q) (s : ℂ) : (q:ℂ)^(-s) * (s * ((((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ))^(-s-1))) / 12) = (((3*q+a:ℕ):ℂ))^(-s) * (((q:ℂ)*s)/(12*(((3*q+a:ℕ):ℂ)))) := by
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hMpos : 0 < 3*q+a := by omega
  have hMC : ((3*q+a:ℕ):ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  have hbase : ((3:ℂ) + ((a:ℕ):ℂ)/(q:ℂ)) = (((3*q+a:ℕ):ℂ)/(q:ℂ)) := by push_cast; field_simp [hqC]
  rw [hbase, cpow_div_nat_xh4v2 q (3*q+a) hq hMpos (-s-1)]; rw [cpow_neg_sub_one_nat_xh4v2 (3*q+a) hMpos s, cpow_neg_sub_one_nat_xh4v2 q hq s]; have hqpow : (q:ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hqC
  have hMpow : ((3*q+a:ℕ):ℂ)^(-s) ≠ 0 := by rw [Complex.cpow_ne_zero_iff]; exact Or.inl hMC
  field_simp [hqC, hMC, hqpow, hMpow]
private lemma EM2_single_eq_xh4v2 (q : ℕ) (hq : 0 < q) (a : ℕ) (ha1 : 1 ≤ a) (s : ℂ) (hs1 : s ≠ 1) : (q:ℂ)^(-s) * ( ((∑ n ∈ Finset.range 3, ((n:ℂ) + (a:ℂ)/q)^(-s))) + ((3:ℂ) + (a:ℂ)/q)^(1-s)/(s-1) + ((3:ℂ) + (a:ℂ)/q)^(-s)/2 + s * ((3:ℂ) + (a:ℂ)/q)^(-s-1)/12) = (∑ n ∈ Finset.range 3, (((q*n+a:ℕ):ℂ))^(-s)) + (((3*q+a:ℕ):ℂ))^(-s) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*((s-1)⁻¹) + 1/2 + (q:ℂ)*s/(12*((3*q+a:ℕ):ℂ))) := by
  have hsum : (q:ℂ)^(-s) * (∑ n ∈ Finset.range 3, ((n:ℂ) + (a:ℂ)/q)^(-s))
      = ∑ n ∈ Finset.range 3, (((q*n+a:ℕ):ℂ))^(-s) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro n hn; have hna : 0 < q*n+a := by
      have : 0 ≤ q*n := by positivity
      omega
    exact cpow_frac_aux_xh4v2 q n a hq hna s
  rw [mul_add, mul_add, mul_add, hsum, cpow_pole_aux_xh4v2 q a hq s, cpow_half_aux_xh4v2 q a hq s, cpow_B2_aux_xh4v2 q a hq s]; ring
private lemma TC_norm_sq_xh4v2 (z : ℚ × ℚ) : ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))‖^2 = ((z.1^2 + z.2^2 : ℚ) : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]; have hre : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)).re = (z.1 : ℝ) := by simp
  have him : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)).im = (z.2 : ℝ) := by simp
  rw [hre, him]; push_cast; ring
private lemma TC_norm_le_gabs1_xh4v2 (z : ℚ × ℚ) : ‖(((z.1 : ℂ) + (z.2 : ℂ) * Complex.I))‖ ≤ ((|z.1| + |z.2| : ℚ) : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_; have hre : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)).re = (z.1 : ℝ) := by simp
  have him : (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)).im = (z.2 : ℝ) := by simp
  rw [hre, him]; have h1 : ((|z.1| + |z.2| : ℚ) : ℝ) = |(z.1 : ℝ)| + |(z.2 : ℝ)| := by push_cast; simp [Rat.cast_abs]
  rw [h1]
private lemma two_pi_exp_le_xh4v2 : 2 * Real.pi * Real.exp 1 ≤ 171 / 10 := by
  have hpi : Real.pi ≤ (31416 / 10000 : ℝ) := by have := Real.pi_lt_d4; norm_num at this ⊢; linarith
  have he : Real.exp 1 ≤ (27182818286 / 10000000000 : ℝ) := by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hprod : Real.pi * Real.exp 1 ≤ (31416 / 10000 : ℝ) * (27182818286 / 10000000000 : ℝ) :=
    mul_le_mul hpi he (le_of_lt (Real.exp_pos 1)) (by norm_num)
  norm_num at hprod ⊢; linarith
private lemma Ubound_xh4v2 (b : ℕ) (hb : 0 < b) (u : ℚ) (hu : 0 < u) (hsq : (1 / ((b : ℝ) * (u : ℝ)))^2 ≤ (b : ℝ)) : ((b : ℝ)) ^ (-3/2 : ℝ) ≤ (u : ℝ) := by
  have hb0 : (0:ℝ) < (b:ℝ) := by exact_mod_cast hb
  have huR : (0:ℝ) < (u:ℝ) := by exact_mod_cast hu
  have hsqrt : (1 / ((b:ℝ)*(u:ℝ))) ≤ Real.sqrt (b:ℝ) := Real.le_sqrt_of_sq_le hsq; have hpos : 0 < (b:ℝ) * (u:ℝ) := by positivity
  have hleft : ((b:ℝ)*(u:ℝ)) * (1/((b:ℝ)*(u:ℝ))) = 1 := by field_simp
  have h2 : (1:ℝ) ≤ (b:ℝ)*(u:ℝ)*Real.sqrt (b:ℝ) := by rw [← hleft]; exact mul_le_mul_of_nonneg_left hsqrt hpos.le
  have hrpow : ((b:ℝ)) ^ (-3/2 : ℝ) = 1 / ((b:ℝ) * Real.sqrt (b:ℝ)) := by
    rw [show (-3/2:ℝ) = (-1:ℝ) + (-(1/2):ℝ) by norm_num, Real.rpow_add hb0,
      Real.rpow_neg_one, Real.rpow_neg hb0.le, Real.sqrt_eq_rpow]
    field_simp [hb0.ne']
  rw [hrpow, div_le_iff₀ (by positivity : 0 < (b:ℝ)*Real.sqrt (b:ℝ))]; nlinarith [h2]
private lemma term_chi_rpow_le_xh4v2 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a b : ℕ) (hb1 : 1 ≤ b) (sre : ℝ) (hsre : 1/2 ≤ sre) (U : ℚ) (hU : ((b : ℝ)) ^ (-3/2 : ℝ) ≤ (U : ℝ)) : ‖χ a‖ * ((b : ℕ) : ℝ)^(-sre - 1) ≤ (U : ℝ) := by
  have hnorm : ‖χ a‖ ≤ 1 := DirichletCharacter.norm_le_one χ (a : ZMod q); have hnonneg : 0 ≤ (((b : ℕ) : ℝ))^(-sre - 1) := Real.rpow_nonneg (by positivity) _; have h1 : ‖χ a‖ * (((b : ℕ) : ℝ))^(-sre - 1) ≤ 1 * (((b : ℕ) : ℝ))^(-sre - 1) :=
    mul_le_mul_of_nonneg_right hnorm hnonneg
  have hb1' : (1:ℝ) ≤ ((b : ℕ) : ℝ) := by exact_mod_cast hb1
  have h2 : (((b : ℕ) : ℝ))^(-sre - 1) ≤ (((b : ℕ) : ℝ))^(-3/2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hb1' (by linarith)
  have h3 : (((b : ℕ) : ℝ))^(-3/2 : ℝ) ≤ (U : ℝ) := by simpa using hU
  rw [one_mul] at h1; linarith
open Complex
private lemma q_rpow_base_eq_xh4v2 (q a : ℕ) (hq : 0 < q) (s : ℝ) : (q : ℝ)^(-s) * ((3 : ℝ) + (a : ℝ) / (q : ℝ))^(-s-1) = (q : ℝ) * ((3*q + a : ℕ) : ℝ)^(-s-1) := by
  have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hM0 : (0:ℝ) < ((3*q + a : ℕ):ℝ) := by positivity
  have hbase : (3:ℝ) + (a:ℝ)/(q:ℝ) = ((3*q+a:ℕ):ℝ)/(q:ℝ) := by push_cast; field_simp [hq0.ne']
  rw [hbase, Real.div_rpow hM0.le hq0.le]; have hqid : (q:ℝ)^(-s) = (q:ℝ) * (q:ℝ)^(-s-1) := by
    calc (q:ℝ)^(-s) = (q:ℝ)^(1 + (-s-1)) := by congr 1; ring
      _ = (q:ℝ)^1 * (q:ℝ)^(-s-1) := Real.rpow_add hq0 1 _
      _ = (q:ℝ) * (q:ℝ)^(-s-1) := by rw [Real.rpow_one]
  have hqpow : (q:ℝ)^(-s-1) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'; have hMpow : ((3*q+a:ℕ):ℝ)^(-s-1) ≠ 0 := (Real.rpow_pos_of_pos hM0 _).ne'; rw [mul_div_assoc', div_eq_iff hqpow, hqid] <;> ring
private lemma q_rpow_sum_eq_xh4v2 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (sre : ℝ) : (q:ℝ)^(-sre) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-sre-1)) = (q:ℝ) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3*q + a : ℕ) : ℝ)^(-sre-1)) := by
  have hq : 0 < q := NeZero.pos q; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro a ha; have hb := q_rpow_base_eq_xh4v2 q a hq sre
  calc (q:ℝ)^(-sre) * (‖χ a‖ * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-sre-1))
      = ‖χ a‖ * ((q:ℝ)^(-sre) * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-sre-1)) := by ring
    _ = ‖χ a‖ * ((q:ℝ) * ((3*q + a : ℕ) : ℝ)^(-sre-1)) := by rw [hb]
    _ = (q:ℝ) * (‖χ a‖ * ((3*q + a : ℕ) : ℝ)^(-sre-1)) := by ring
open Complex
private lemma LFunction_sub_Tactual_bound_xh4v2 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) : ‖DirichletCharacter.LFunction χ s - ∑ a ∈ Finset.Icc 1 q, χ a * ((∑ n ∈ Finset.range 3, (((q*n+a:ℕ):ℂ)^(-s))) + (((3*q+a:ℕ):ℂ)^(-s)) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*(s-1)⁻¹ + 1/2 + (q:ℂ)*s/(12*(((3*q+a:ℕ):ℂ)))))‖ ≤ ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) := by
  have hEM := LFunction_EM2_bound_xh4v2 χ hs h1 3; have hqpos : 0 < q := NeZero.pos q; have heq : (q:ℂ)^(-s) * (∑ a ∈ Finset.Icc 1 q, χ a *
      ((∑ n ∈ Finset.range 3, ((n:ℂ) + (a:ℂ)/q)^(-s)) +
        (((3:ℕ):ℂ)+(a:ℂ)/q)^(1-s)/(s-1) + (((3:ℕ):ℂ)+(a:ℂ)/q)^(-s)/2 +
        s * (((3:ℕ):ℂ)+(a:ℂ)/q)^(-s-1)/12))
      = ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, (((q*n+a:ℕ):ℂ)^(-s))) +
          (((3*q+a:ℕ):ℂ)^(-s)) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*(s-1)⁻¹ + 1/2 + (q:ℂ)*s/(12*(((3*q+a:ℕ):ℂ))))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro a ha; have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1; have hsingle := EM2_single_eq_xh4v2 q hqpos a ha1 s h1; have hsingle' : (q:ℂ)^(-s) * (
        ((∑ n ∈ Finset.range 3, ((n:ℂ) + (a:ℂ)/q)^(-s)))
          + (((3:ℕ):ℂ) + (a:ℂ)/q)^(1-s)/(s-1)
          + (((3:ℕ):ℂ) + (a:ℂ)/q)^(-s)/2
          + s * (((3:ℕ):ℂ) + (a:ℂ)/q)^(-s-1)/12)
        = (∑ n ∈ Finset.range 3, (((q*n+a:ℕ):ℂ)^(-s)))
          + (((3*q+a:ℕ):ℂ)^(-s)) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*((s-1)⁻¹) + 1/2 + (q:ℂ)*s/(12*((3*q+a:ℕ):ℂ))) := by
      simpa using hsingle
    calc (q:ℂ)^(-s) * (χ a *
          ((∑ n ∈ Finset.range 3, ((n:ℂ) + (a:ℂ)/q)^(-s)) +
            (((3:ℕ):ℂ)+(a:ℂ)/q)^(1-s)/(s-1) + (((3:ℕ):ℂ)+(a:ℂ)/q)^(-s)/2 +
            s * (((3:ℕ):ℂ)+(a:ℂ)/q)^(-s-1)/12))
        = χ a * ((q:ℂ)^(-s) * ((∑ n ∈ Finset.range 3, ((n:ℂ) + (a:ℂ)/q)^(-s)) +
            (((3:ℕ):ℂ)+(a:ℂ)/q)^(1-s)/(s-1) + (((3:ℕ):ℂ)+(a:ℂ)/q)^(-s)/2 +
            s * (((3:ℕ):ℂ)+(a:ℂ)/q)^(-s-1)/12)) := by ring
      _ = χ a * ((∑ n ∈ Finset.range 3, (((q*n+a:ℕ):ℂ)^(-s))) +
          (((3*q+a:ℕ):ℂ)^(-s)) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*(s-1)⁻¹ + 1/2 + (q:ℂ)*s/(12*(((3*q+a:ℕ):ℂ))))) := by rw [hsingle']
  rw [heq] at hEM; exact hEM
private lemma logC_eq_series_check_xh4v2 (n : ℕ) (hn2 : 2 ≤ n) (hn64 : n ≤ 64) :
    let b := Nat.clog 2 n
    let x : ℚ := 1 - (n : ℚ) / 2^b
    let u : ℚ := b * (69314718 / 100000000 : ℚ) -
      ∑ j ∈ Finset.range 30, x ^ (j + 1) / (j + 1)
    let l : ℚ := (⌊(10:ℚ)^9 * u⌋ : ℚ) / 10^9
    let logC : ℕ → ℚ := fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0
    l = logC n := by
  interval_cases n <;> decide +kernel
private theorem logC_bound_xh4v2 (n : ℕ) (hn2 : 2 ≤ n) (hn64 : n ≤ 64) : |Real.log n - (((fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0) n : ℚ) : ℝ)| ≤ 1 / 100000 := by
  have h1 := log_series_error_xh4v2 (n := n) (by omega) (by omega); have h2 := logC_eq_series_check_xh4v2 n hn2 hn64; dsimp only at h1 h2; rw [h2] at h1; linarith
private lemma logC_bound_tight_xh4v2 (n : ℕ) (hn2 : 2 ≤ n) (hn64 : n ≤ 64) : |Real.log n - ((fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0) n : ℝ)| ≤ 1 / 10000000 := by
  have h1 := log_series_error_xh4v2 (n := n) (by omega) (by omega); have h2 := logC_eq_series_check_xh4v2 n hn2 hn64; dsimp only at h1 h2; rw [h2] at h1; linarith
private lemma exp_483_le_xh4v2 : Real.exp (360 / 1000 : ℝ) ≤ 5 / 3 := by
  have h := Real.exp_bound (x := (360 / 1000 : ℝ)) (by norm_num) (n := 5) (by decide); rw [abs_le] at h; have hsum_eq : (∑ m ∈ Finset.range 5, (360 / 1000 : ℝ) ^ m / (m.factorial : ℝ)) =
      1 + 360/1000 + (360/1000)^2/2 + (360/1000)^3/6 + (360/1000)^4/24 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hsum : (∑ m ∈ Finset.range 5, (360 / 1000 : ℝ) ^ m / (m.factorial : ℝ)) ≤ 166 / 100 := by
    rw [hsum_eq]; norm_num
  have hcoefb : (((Nat.succ 5 : ℕ) : ℝ) * (((Nat.factorial 5 : ℕ) : ℝ) * ((5:ℕ):ℝ))⁻¹) = 1 / 100 := by
    norm_num [Nat.factorial]
  have hpow : |(360 / 1000 : ℝ)| ^ 5 * (((Nat.succ 5 : ℕ) : ℝ) *
      (((Nat.factorial 5 : ℕ) : ℝ) * ((5:ℕ):ℝ))⁻¹) ≤ 1 / 1500 := by
    rw [hcoefb]; norm_num
  have h2 := h.2; rw [show (∑ m ∈ Finset.range 5, (360 / 1000 : ℝ) ^ m / (↑m.factorial : ℝ)) =
      ∑ m ∈ Finset.range 5, (360 / 1000 : ℝ) ^ m / ((m.factorial : ℕ) : ℝ) from rfl] at h2
  have hbr : (360 / 1000 : ℝ) ^ 5 * (((Nat.succ 5 : ℕ) : ℝ) *
      (((Nat.factorial 5 : ℕ) : ℝ) * ((5:ℕ):ℝ))⁻¹) =
      |(360 / 1000 : ℝ)| ^ 5 * (((Nat.succ 5 : ℕ) : ℝ) *
      (((Nat.factorial 5 : ℕ) : ℝ) * ((5:ℕ):ℝ))⁻¹) := by
    rw [abs_of_nonneg (by norm_num)]
  linarith [h2, hsum, hpow, hbr]
private lemma norm_exp_neg_mul_le_xh4v2 (w : ℂ) (l : ℝ) (hw : ‖w‖ ≤ 72 / 1000) (hl3 : |l| ≤ 5) : ‖Complex.exp (-w * (l : ℂ))‖ ≤ 5 / 3 := by
  rw [Complex.norm_exp]; have hre : (-w * (l : ℂ)).re ≤ ‖w‖ * |l| := by
    have h1 := Complex.re_le_norm (-w * (l : ℂ)); rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs] at h1; exact h1
  have h2 : ‖w‖ * |l| ≤ 72 / 1000 * 5 := by
    have := abs_nonneg l; nlinarith [norm_nonneg w]
  calc Real.exp (-w * (l : ℂ)).re ≤ Real.exp (‖w‖ * |l|) := Real.exp_le_exp.mpr hre
    _ ≤ Real.exp (360 / 1000 : ℝ) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 5 / 3 := exp_483_le_xh4v2
private lemma exp_poly_error_xh4v2 (z : ℂ) (hz : ‖z‖ ≤ 360 / 1000) : ‖Complex.exp z - ∑ m ∈ Finset.range 9, z ^ m / (m.factorial : ℂ)‖ ≤ 1 / 3500 := by
  have h := Complex.exp_bound (x := z) (by linarith) (n := 9) (by decide); refine h.trans ?_; have hzpow : ‖z‖ ^ 9 ≤ (360 / 1000 : ℝ) ^ 9 := by
    exact pow_le_pow_left₀ (norm_nonneg z) hz 9
  have hcoef : ((((Nat.succ 9 : ℕ) : ℝ) * ((((Nat.factorial 9 : ℕ) : ℝ) * ((9:ℕ):ℝ))⁻¹))) ≤ 1 / 300000 := by
    norm_num [Nat.factorial]
  calc ‖z‖ ^ 9 * ((((Nat.succ 9 : ℕ) : ℝ) * ((((Nat.factorial 9 : ℕ) : ℝ) * ((9:ℕ):ℝ))⁻¹)))
      ≤ (360 / 1000 : ℝ) ^ 9 * (1 / 300000) := by
        exact mul_le_mul hzpow hcoef (by positivity) (by positivity)
    _ ≤ 1 / 3500 := by norm_num
private lemma exp_lip_le_xh4v2 (w : ℂ) (lb l : ℝ) (hw : ‖w‖ ≤ 72 / 1000) (hl : |lb - l| ≤ 1 / 100000) (hl3 : |l| ≤ 5) : ‖Complex.exp (-w * (lb : ℂ)) - Complex.exp (-w * (l : ℂ))‖ ≤ 1 / 100000 := by
  set z0 : ℂ := -w * (l : ℂ); set z1 : ℂ := -w * (lb : ℂ); have hzd : ‖z1 - z0‖ ≤ 72 / 1000 * (1 / 100000) := by
    have e : z1 - z0 = -w * ((lb - l : ℝ) : ℂ) := by
      simp only [z0, z1, Complex.ofReal_sub]; ring
    rw [e, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul hw hl (abs_nonneg _) (by norm_num)
  have hclose : ‖z1 - z0‖ < 1 := by linarith
  have hdiff := Complex.locally_lipschitz_exp zero_le_one le_rfl z0 z1 hclose; have hz0 : ‖Complex.exp z0‖ ≤ 5 / 3 := norm_exp_neg_mul_le_xh4v2 w l hw hl3; have hbound : ‖Complex.exp z1 - Complex.exp z0‖ ≤
      (1 + 1) * (5 / 3) * (72 / 1000 * (1 / 100000)) := by
    refine hdiff.trans ?_; have hz0non : 0 ≤ ‖Complex.exp z0‖ := norm_nonneg _; have hdist : 0 ≤ ‖z1 - z0‖ := norm_nonneg _
    calc (1 + 1) * ‖Complex.exp z0‖ * ‖z1 - z0‖
        ≤ (1 + 1) * (5 / 3) * (72 / 1000 * (1 / 100000)) := by
          gcongr
    _ = _ := rfl
  have hswap := norm_sub_rev (Complex.exp z1) (Complex.exp z0); have hfin : (1 + 1 : ℝ) * (5 / 3) * (72 / 1000 * (1 / 100000)) ≤ 1 / 100000 := by norm_num
  linarith
private lemma power_term_error_xh4v2 (b : ℕ) (hb1 : 1 ≤ b) (s0 w : ℂ) (hs0 : 0 ≤ s0.re) (hw : ‖w‖ ≤ 72 / 1000) (B : ℂ) (hB : ‖(b : ℂ)^(-s0) - B‖ ≤ 1 / 1000) (l : ℝ) (hl : |Real.log b - l| ≤ 1 / 100000) (hl3 : |l| ≤ 5) : ‖(b : ℂ)^(-(s0 + w)) - B * (∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ))‖ ≤ 1 / 500 := by
  have hb : 0 < b := by omega
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hlog_nonneg : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb1); have hbase_norm : ‖(b : ℂ)^(-s0)‖ ≤ 1 := by
    have hbc : (b : ℂ) = ((b : ℝ) : ℂ) := by push_cast; ring
    rw [hbc, Complex.norm_cpow_eq_rpow_re_of_pos hbpos]; have hbge : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    exact Real.rpow_le_one_of_one_le_of_nonpos hbge (by simp; linarith)
  set E : ℂ := Complex.exp (-w * (Real.log b : ℂ)); set E0 : ℂ := Complex.exp (-w * (l : ℂ)); set P : ℂ := ∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ); have hlz : ‖-w * (l : ℂ)‖ ≤ 360 / 1000 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    calc ‖w‖ * |l| ≤ (72 / 1000) * 5 := by
          exact mul_le_mul hw hl3 (abs_nonneg l) (by norm_num)
      _ = 360 / 1000 := by norm_num
  have hE0norm : ‖E0‖ ≤ 5 / 3 := norm_exp_neg_mul_le_xh4v2 w l hw hl3; have hlip : ‖E - E0‖ ≤ 1 / 100000 := exp_lip_le_xh4v2 w (Real.log b) l hw hl hl3; have herr : ‖E0 - P‖ ≤ 1 / 3500 := exp_poly_error_xh4v2 (-w * (l : ℂ)) hlz; have hPnorm : ‖P‖ ≤ 17 / 10 := by
    have htri : ‖P‖ ≤ ‖E0‖ + ‖E0 - P‖ := by
      calc ‖P‖ = ‖E0 - (E0 - P)‖ := by congr 1; ring
        _ ≤ ‖E0‖ + ‖E0 - P‖ := norm_sub_le _ _
    linarith
  have hsplit : (b : ℂ)^(-(s0 + w)) - B * P =
      (b : ℂ)^(-s0) * (E - E0) + (b : ℂ)^(-s0) * (E0 - P) + ((b : ℂ)^(-s0) - B) * P := by
    rw [nat_cpow_split_xh4v2 b hb s0 w]; dsimp only [E, E0, P]; ring
  rw [hsplit]; refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  calc ‖(b : ℂ)^(-s0) * (E - E0)‖ + ‖(b : ℂ)^(-s0) * (E0 - P)‖ + ‖((b : ℂ)^(-s0) - B) * P‖
      ≤ 1 * (1 / 100000) + 1 * (1 / 3500) + (1 / 1000) * (17 / 10) := by
        rw [norm_mul, norm_mul, norm_mul]; gcongr
    _ ≤ 1 / 500 := by norm_num
private lemma R_taylor_tail_xh4v2 (q a : ℕ) (hq : 3 ≤ q) (hq16 : q ≤ 16) (ha1 : 1 ≤ a) (haq : a ≤ q) (σ t : ℚ) (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) (ht1 : 1 ≤ t) (ht6 : t ≤ 57 / 10) (w : ℂ) (hw : ‖w‖ ≤ 72 / 1000) :
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let M : ℕ := 3*q + a
    let A : ℂ := (M : ℂ) / (q : ℂ)
    let B : ℂ := (q : ℂ) / (12 * (M : ℂ))
    let x : ℂ := s0 - 1
    let Rpoly : ℂ := A * (∑ j ∈ Finset.range 9, (-w)^j / x^(j + 1)) + 1 / 2 + B * (s0 + w)
    ‖(A * (s0 + w - 1)⁻¹ + 1 / 2 + B * (s0 + w)) - Rpoly‖ ≤ 1 / 2000 := by
  intro s0 M A B x Rpoly; have hx : x ≠ 0 := by
    intro h; have him := congrArg Complex.im h; simp [x, s0] at him; linarith [ht1]
  have hxge : (1 : ℝ) ≤ ‖x‖ := by
    have hsq : (1 : ℝ)^2 ≤ ‖x‖^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; have hre : x.re = (σ : ℝ) - 1 := by simp [x, s0]
      have him : x.im = (t : ℝ) := by simp [x, s0]
      rw [hre, him]; have ht1' : (1 : ℝ) ≤ (t : ℝ) := by
        have h2 : (((1 : ℚ) : ℚ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
        norm_num at h2 ⊢; exact h2
      nlinarith [sq_nonneg ((σ:ℝ)-1)]
    nlinarith [norm_nonneg x]
  have hxwge : (9 / 10 : ℝ) ≤ ‖x + w‖ := by
    have h := norm_add_le (x + w) (-w); rw [add_neg_cancel_right, norm_neg] at h; linarith
  have hxw : x + w ≠ 0 := by
    intro h; rw [h, norm_zero] at hxwge; norm_num at hxwge
  have hAnorm : ‖A‖ ≤ 5 := by
    have hqpos : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hMle : (M : ℝ) ≤ 4 * (q : ℝ) := by
      have : (M:ℕ) ≤ 4*q := by omega
      exact_mod_cast this
    simp only [A]; rw [norm_div]; have hqn : ‖(q:ℂ)‖ = (q:ℝ) := by simp [Complex.norm_natCast]
    have hMn : ‖(M:ℂ)‖ = (M:ℝ) := by simp [Complex.norm_natCast]
    rw [hqn, hMn, div_le_iff₀ hqpos]; have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (by omega : 2 ≤ q)
    linarith
  have hdiff : (A * (s0 + w - 1)⁻¹ + 1 / 2 + B * (s0 + w)) - Rpoly =
      A * ((x + w)⁻¹ - ∑ j ∈ Finset.range 9, (-w)^j / x^(j + 1)) := by
    have hxw' : s0 + w - 1 = x + w := by simp [x, s0]; ring
    rw [hxw']; dsimp only [Rpoly]; ring
  rw [hdiff, geom_tail_xh4v2 x w hx hxw 8]; have hquotnorm : ‖(-w)^9 / (x^9 * (x + w))‖ = ‖w‖^9 / (‖x‖^9 * ‖x + w‖) := by
    simp only [norm_div, norm_pow, norm_mul, norm_neg]
  have hxpos : 0 < ‖x‖ := by linarith
  have hxwpos : 0 < ‖x + w‖ := by linarith
  have hwpow : ‖w‖^9 ≤ (72 / 1000)^9 := by gcongr
  have hxpow : (1 : ℝ)^9 ≤ ‖x‖^9 := by gcongr
  have hden : (1 : ℝ)^9 * (9 / 10) ≤ ‖x‖^9 * ‖x + w‖ := by gcongr
  have hnumden : ‖w‖^9 / (‖x‖^9 * ‖x + w‖) ≤
      (72 / 1000)^9 / ((1 : ℝ)^9 * (9 / 10)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; exact mul_le_mul hwpow hden (by positivity) (by positivity)
  have hnum : ‖A * ((-w)^9 / (x^9 * (x + w)))‖ ≤
      (5:ℝ) * ((72 / 1000)^9 / ((1 : ℝ)^9 * (9 / 10))) := by
    rw [norm_mul, hquotnorm]; exact mul_le_mul hAnorm hnumden (by positivity) (by norm_num)
  have hfin : (5:ℝ) * ((72 / 1000)^9 / ((1 : ℝ)^9 * (9 / 10))) ≤ 1 / 2000 := by norm_num
  exact hnum.trans hfin
private lemma Rcomplex_norm_le_xh4v2 (q a : ℕ) (hq : 3 ≤ q) (hq16 : q ≤ 16) (ha1 : 1 ≤ a) (haq : a ≤ q) {s : ℂ} (hsre0 : 1 / 2 ≤ s.re) (hsre1 : s.re ≤ 1) (hsim0 : 1 ≤ s.im) (hsimT : s.im ≤ 57 / 10) : ‖((3*q+a : ℕ) : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (((3*q+a : ℕ) : ℂ)))‖ ≤ 6 := by
  set M : ℕ := 3*q + a; set A : ℂ := (M : ℂ) / (q : ℂ); set B : ℂ := (q : ℂ) / (12 * (M : ℂ)); have hqpos : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hAnorm : ‖A‖ ≤ 5 := by
    have hMle : (M : ℝ) ≤ 4 * (q : ℝ) := by
      have : (M:ℕ) ≤ 4*q := by omega
      exact_mod_cast this
    simp only [A]; rw [norm_div]; have hqn : ‖(q:ℂ)‖ = (q:ℝ) := by simp [Complex.norm_natCast]
    have hMn : ‖(M:ℂ)‖ = (M:ℝ) := by simp [Complex.norm_natCast]
    rw [hqn, hMn, div_le_iff₀ hqpos]; have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (by omega : 2 ≤ q)
    linarith
  have hBnorm : ‖B‖ ≤ 1 / 36 := by
    simp only [B]; rw [norm_div]; have hqn : ‖(q:ℂ)‖ = (q:ℝ) := by simp
    have hMn : ‖(M:ℂ)‖ = (M:ℝ) := by simp
    have h12 : ‖(12:ℂ) * (M:ℂ)‖ = 12 * (M:ℝ) := by
      rw [norm_mul]; norm_num
    rw [h12, hqn, div_le_iff₀ (by positivity)]; have hMge : (3 * (q:ℝ)) ≤ (M:ℝ) := by
      have : 3*q ≤ M := by omega
      exact_mod_cast this
    have hqpos' : (0:ℝ) < q := by positivity
    nlinarith
  have hxnorm : (1:ℝ) ≤ ‖s - 1‖ := by
    have h := Complex.im_le_norm (s - 1); have h' : s.im ≤ ‖s - 1‖ := by simpa using h
    linarith
  have hsnorm : ‖s‖ ≤ 6 := by
    have hsq : ‖s‖^2 ≤ 36 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; have hre1 : s.re^2 ≤ 1 := by nlinarith
      have him2 : s.im^2 ≤ (57/10)^2 := by
        have : 0 ≤ s.im := by linarith
        nlinarith [sq_nonneg (s.im - 57/10)]
      nlinarith
    nlinarith [norm_nonneg s]
  have hdiff : ((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ))) =
      A * (s - 1)⁻¹ + 1 / 2 + B * s := by
    simp only [A, B]; ring
  rw [hdiff]; have h1 : ‖A * (s - 1)⁻¹‖ ≤ 5 := by
    rw [norm_mul, norm_inv]; have hpos : 0 < ‖s - 1‖ := by linarith
    have hinv : ‖s - 1‖⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hpos]; exact hxnorm
    have := mul_le_mul hAnorm hinv (by positivity) (by norm_num); linarith
  have h2 : ‖B * s‖ ≤ 1 / 6 := by
    rw [norm_mul]; have := mul_le_mul hBnorm hsnorm (norm_nonneg s) (by norm_num); linarith
  calc ‖A * (s - 1)⁻¹ + 1 / 2 + B * s‖
      ≤ ‖A * (s - 1)⁻¹‖ + ‖(1 / 2 : ℂ)‖ + ‖B * s‖ := by
        calc ‖A * (s - 1)⁻¹ + 1 / 2 + B * s‖
            ≤ ‖A * (s - 1)⁻¹ + 1 / 2‖ + ‖B * s‖ := norm_add_le _ _
          _ ≤ (‖A * (s - 1)⁻¹‖ + ‖(1 / 2 : ℂ)‖) + ‖B * s‖ := by
                have := norm_add_le (A * (s - 1)⁻¹) (1 / 2 : ℂ); linarith
    _ ≤ 5 + 1 / 2 + 1 / 6 := by
          have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
          linarith [h1, h2]
    _ ≤ 6 := by norm_num
private lemma E8_norm_le_xh4v2 (w : ℂ) (hw : ‖w‖ ≤ 72 / 1000) (l : ℝ) (hl3 : |l| ≤ 5) : ‖∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ)‖ ≤ 17 / 10 := by
  have hlz : ‖-w * (l : ℂ)‖ ≤ 360 / 1000 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    calc ‖w‖ * |l| ≤ (72 / 1000) * 5 := by
          exact mul_le_mul hw hl3 (abs_nonneg l) (by norm_num)
      _ = 360 / 1000 := by norm_num
  have hE0 : ‖Complex.exp (-w * (l : ℂ))‖ ≤ 5 / 3 := norm_exp_neg_mul_le_xh4v2 w l hw hl3; have herr : ‖Complex.exp (-w * (l : ℂ)) - ∑ m ∈ Finset.range 9,
      (-w * (l : ℂ))^m / (m.factorial : ℂ)‖ ≤ 1 / 3500 :=
    exp_poly_error_xh4v2 (-w * (l : ℂ)) hlz
  have htri : ‖∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ)‖ ≤
      ‖Complex.exp (-w * (l : ℂ))‖ + ‖Complex.exp (-w * (l : ℂ)) -
        ∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ)‖ := by
    have h := norm_sub_le (∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ))
      (Complex.exp (-w * (l : ℂ)))
    calc ‖∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ)‖
        = ‖Complex.exp (-w * (l : ℂ)) - (Complex.exp (-w * (l : ℂ)) -
          ∑ m ∈ Finset.range 9, (-w * (l : ℂ))^m / (m.factorial : ℂ))‖ := by
            congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  linarith
private lemma term_poly_error_xh4v2 (q a : ℕ) (hq : 3 ≤ q) (hq16 : q ≤ 16) (ha1 : 1 ≤ a) (haq : a ≤ q) (σ t : ℚ) (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) (ht1 : 1 ≤ t) (ht6 : t ≤ 57 / 10) (s : ℂ) (hsre0 : 1 / 2 ≤ s.re) (hsre1 : s.re ≤ 1) (hsim0 : 1 ≤ s.im) (hsimT : s.im ≤ 57 / 10) (hcell : ‖s - ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 72 / 1000) (B : ℕ → ℂ) (l : ℕ → ℝ) (hB : ∀ n : ℕ, 2 ≤ n → n ≤ 64 → ‖(n : ℂ)^(-((σ : ℂ) + (t : ℂ) * Complex.I)) - B n‖ ≤ 1 / 1000) (hB1 : B 1 = 1) (hl : ∀ n : ℕ, 2 ≤ n → n ≤ 64 → |Real.log n - l n| ≤ 1 / 100000) (hl1 : l 1 = 0) (hl3 : ∀ n : ℕ, 2 ≤ n → n ≤ 64 → |l n| ≤ 5) (ca : ℂ) (hca : ‖ca‖ ≤ 1) :
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let w : ℂ := s - s0
    let E8 : ℕ → ℂ := fun n => ∑ m ∈ Finset.range 9, (-w * (l n : ℂ))^m / (m.factorial : ℂ)
    let Tpoly : ℂ := (∑ n ∈ Finset.range 3, B (q*n+a) * E8 (q*n+a)) +
      B (3*q+a) * E8 (3*q+a) *
        (((3*q+a : ℕ) : ℂ) / (q : ℂ) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
          1 / 2 + ((q : ℂ) / (12 * ((3*q+a : ℕ) : ℂ))) * s)
    ‖ca * ((∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) +
        (((3*q+a : ℕ) : ℂ)^(-s)) *
          (((3*q+a : ℕ) : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 +
            (q : ℂ) * s / (12 * (((3*q+a : ℕ) : ℂ))))) - ca * Tpoly‖ ≤ 19 / 1000 := by
  intro s0 w E8 Tpoly; have hwdef : w = s - s0 := rfl; have hw : ‖w‖ ≤ 72 / 1000 := by simpa [w] using hcell
  have hs0re : 0 ≤ s0.re := by
    have : s0.re = (σ : ℝ) := by simp [s0]
    rw [this]; exact_mod_cast (le_trans (by norm_num : (0:ℚ) ≤ 1/2) hσ0)
  have hs_eq : s = s0 + w := by simp [w]
  set M : ℕ := 3*q + a; have hM1 : 1 ≤ M := by omega
  have hM64 : M ≤ 64 := by omega
  have hM2 : 2 ≤ M := by omega
  have base_bounds : ∀ n : ℕ, n < 3 →
      (1 ≤ q*n+a ∧ q*n+a ≤ 64) ∧
      ‖(((q*n+a : ℕ) : ℂ))^(-s0) - B (q*n+a)‖ ≤ 1 / 1000 ∧
      |Real.log ((q*n+a : ℕ)) - l (q*n+a)| ≤ 1 / 100000 ∧ |l (q*n+a)| ≤ 5 := by
    intro n hn; have hb1 : 1 ≤ q*n+a := by
      have hqn0 : 0 ≤ q*n := by positivity
      omega
    have hb64 : q*n+a ≤ 64 := by
      have hqn2 : q*n ≤ 2*q := by nlinarith [hq, hn]
      omega
    refine ⟨⟨hb1,hb64⟩, ?_, ?_, ?_⟩
    · by_cases hb : q*n+a = 1
      · rw [hb]
        rw [hB1]; simp
      · have hb2 : 2 ≤ q*n+a := by omega
        exact hB (q*n+a) hb2 hb64
    · by_cases hb : q*n+a = 1
      · rw [hb, hl1]; simp
      · have hb2 : 2 ≤ q*n+a := by omega
        exact hl (q*n+a) hb2 hb64
    · by_cases hb : q*n+a = 1
      · rw [hb, hl1]; simp
      · have hb2 : 2 ≤ q*n+a := by omega
        exact hl3 (q*n+a) hb2 hb64
  have hpow_sum : ‖(∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) -
      (∑ n ∈ Finset.range 3, B (q*n+a) * E8 (q*n+a))‖ ≤ 3 / 500 := by
    rw [← Finset.sum_sub_distrib]; have hterm : ∀ n ∈ Finset.range 3,
        ‖(((q*n+a : ℕ) : ℂ)^(-s) - B (q*n+a) * E8 (q*n+a))‖ ≤ 1 / 500 := by
      intro n hn; obtain ⟨⟨hb1,hb64⟩, hBn, hln, hl3n⟩ := base_bounds n (Finset.mem_range.mp hn); rw [hs_eq]; dsimp only [E8]; exact power_term_error_xh4v2 (q*n+a) hb1 s0 w hs0re hw (B (q*n+a)) hBn (l (q*n+a)) hln hl3n
    calc ‖∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s) - B (q*n+a) * E8 (q*n+a))‖
        ≤ ∑ n ∈ Finset.range 3, ‖((q*n+a : ℕ) : ℂ)^(-s) - B (q*n+a) * E8 (q*n+a)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.range 3, (1 / 500 : ℝ) := Finset.sum_le_sum hterm
      _ = 3 / 500 := by norm_num
  have hMbound : ‖(M : ℂ)^(-s0) - B M‖ ≤ 1 / 1000 := hB M hM2 hM64; have hlM : |Real.log M - l M| ≤ 1 / 100000 := hl M hM2 hM64; have hl3M : |l M| ≤ 5 := hl3 M hM2 hM64; have hpowM : ‖(M : ℂ)^(-s) - B M * E8 M‖ ≤ 1 / 500 := by
    have h := power_term_error_xh4v2 M hM1 s0 w hs0re hw (B M) hMbound (l M) hlM hl3M; rw [hs_eq]; dsimp only [E8]; exact h
  have hRle : ‖(((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 +
      (q : ℂ) * s / (12 * (M : ℂ))))‖ ≤ 6 := by
    have h := Rcomplex_norm_le_xh4v2 q a hq hq16 ha1 haq hsre0 hsre1 hsim0 hsimT; simpa [M] using h
  have hRtail : ‖(((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) -
      (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
        1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w))‖ ≤ 1 / 2000 := by
    have h := R_taylor_tail_xh4v2 q a hq hq16 ha1 haq σ t hσ0 hσ1 ht1 ht6 w hw; have e : (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) -
        (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
          1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w)) =
        ((((3*q+a : ℕ) : ℂ) / (q : ℂ)) * (s0 + w - 1)⁻¹ -
          ((((3*q+a : ℕ) : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))))) := by
      rw [hs_eq]; simp [M]; ring
    rw [e]; simpa [M, s0] using h
  have hE8M : ‖E8 M‖ ≤ 17 / 10 := by
    dsimp only [E8]; exact E8_norm_le_xh4v2 w hw (l M) hl3M
  have hBM : ‖B M‖ ≤ 11 / 10 := by
    have hbase : ‖(M : ℂ)^(-s0)‖ ≤ 1 := nat_cpow_norm_le_one_xh4v2 M hM1 s0 hs0re; have h2 : B M = (M : ℂ)^(-s0) - ((M : ℂ)^(-s0) - B M) := by ring
    calc ‖B M‖ = ‖(M : ℂ)^(-s0) - ((M : ℂ)^(-s0) - B M)‖ := congrArg norm h2
      _ ≤ ‖(M : ℂ)^(-s0)‖ + ‖(M : ℂ)^(-s0) - B M‖ := norm_sub_le _ _
      _ ≤ 11 / 10 := by linarith
  have hBE8 : ‖B M * E8 M‖ ≤ 187 / 100 := by
    rw [norm_mul]; have := mul_le_mul hBM hE8M (norm_nonneg _) (by norm_num); linarith
  have hcorr : ‖(((M : ℂ)^(-s)) *
        (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ))))) -
      (B M * E8 M * (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
        1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * s))‖ ≤ 13 / 1000 := by
    have hRpoly_eq : ((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
        1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * s =
        ((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
        1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w) := by rw [← hs_eq]
    rw [hRpoly_eq]; have hsplit : ((M : ℂ)^(-s)) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) -
        (B M * E8 M * (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
          1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w))) =
        ((M : ℂ)^(-s) - B M * E8 M) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) +
        (B M * E8 M) *
          ((((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) -
          (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
            1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w))) := by ring
    rw [hsplit]
    calc ‖((M : ℂ)^(-s) - B M * E8 M) *
            (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) +
          (B M * E8 M) *
            ((((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) -
            (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
              1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w)))‖
        ≤ ‖((M : ℂ)^(-s) - B M * E8 M) *
            (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ))))‖ +
          ‖(B M * E8 M) *
            ((((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) -
            (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
              1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w)))‖ := norm_add_le _ _
      _ ≤ (1 / 500) * 6 + (187 / 100) * (1 / 2000) := by
          have hm1 : ‖((M : ℂ)^(-s) - B M * E8 M) *
            (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ))))‖
              ≤ (1 / 500) * 6 := by
            rw [norm_mul]; exact mul_le_mul hpowM hRle (norm_nonneg _) (by norm_num)
          have hm2 : ‖(B M * E8 M) *
            ((((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))) -
            (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
              1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * (s0 + w)))‖
              ≤ (187 / 100) * (1 / 2000) := by
            rw [norm_mul]; exact mul_le_mul hBE8 hRtail (norm_nonneg _) (by norm_num)
          exact add_le_add hm1 hm2
      _ ≤ 13 / 1000 := by norm_num
  have hX : ((∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) +
        (((M : ℂ)^(-s)) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ))))) ) -
      ((∑ n ∈ Finset.range 3, B (q*n+a) * E8 (q*n+a)) +
        (B M * E8 M * (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
          1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * s))) =
      ((∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) -
        (∑ n ∈ Finset.range 3, B (q*n+a) * E8 (q*n+a))) +
      ((((M : ℂ)^(-s)) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ))))) -
        (B M * E8 M * (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
          1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * s))) := by ring
  have hnorm : ‖(((∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) +
        (((M : ℂ)^(-s)) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))))) -
      Tpoly)‖ ≤ 19 / 1000 := by
    have hT : Tpoly = (∑ n ∈ Finset.range 3, B (q*n+a) * E8 (q*n+a)) +
        (B M * E8 M * (((M : ℂ) / (q : ℂ)) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
          1 / 2 + ((q : ℂ) / (12 * (M : ℂ))) * s)) := by
      dsimp only [Tpoly, M]
    rw [hT, hX]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ 3 / 500 + 13 / 1000 := add_le_add hpow_sum hcorr
      _ ≤ 19 / 1000 := by norm_num
  have hcaX : ca * ((∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) +
        (((M : ℂ)^(-s)) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))))) -
      ca * Tpoly = ca * (((∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) +
        (((M : ℂ)^(-s)) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))))) - Tpoly) := by ring
  rw [hcaX, norm_mul]; have : ‖ca‖ * ‖(((∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) +
        (((M : ℂ)^(-s)) *
          (((M : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 + (q : ℂ) * s / (12 * (M : ℂ)))))) - Tpoly)‖
      ≤ 1 * (19 / 1000) := by
    exact mul_le_mul hca hnorm (norm_nonneg _) (by norm_num)
  linarith
private lemma poly_approx_aux_xh4v2 (q : ℕ) (hq : 3 ≤ q) (hq16 : q ≤ 16) (ca : ℕ → ℂ) (hca : ∀ a : ℕ, 1 ≤ a → a ≤ q → ‖ca a‖ ≤ 1) (σ t : ℚ) (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) (ht1 : 1 ≤ t) (ht6 : t ≤ 57 / 10) (s : ℂ) (hsre0 : 1 / 2 ≤ s.re) (hsre1 : s.re ≤ 1) (hsim0 : 1 ≤ s.im) (hsimT : s.im ≤ 57 / 10) (hcell : ‖s - ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 72 / 1000) (B : ℕ → ℂ) (l : ℕ → ℝ) (hB : ∀ n : ℕ, 2 ≤ n → n ≤ 64 → ‖(n : ℂ)^(-((σ : ℂ) + (t : ℂ) * Complex.I)) - B n‖ ≤ 1 / 1000) (hB1 : B 1 = 1) (hl : ∀ n : ℕ, 2 ≤ n → n ≤ 64 → |Real.log n - l n| ≤ 1 / 100000) (hl1 : l 1 = 0) (hl3 : ∀ n : ℕ, 2 ≤ n → n ≤ 64 → |l n| ≤ 5) :
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let w : ℂ := s - s0
    let E8 : ℕ → ℂ := fun n => ∑ m ∈ Finset.range 9, (-w * (l n : ℂ))^m / (m.factorial : ℂ)
    let Tpoly : ℕ → ℂ := fun a =>
      (∑ n ∈ Finset.range 3, B (q*n+a) * E8 (q*n+a)) +
      B (3*q+a) * E8 (3*q+a) *
        (((3*q+a : ℕ) : ℂ) / (q : ℂ) * (∑ j ∈ Finset.range 9, (-w)^j / ((s0 - 1)^(j+1))) +
          1 / 2 + ((q : ℂ) / (12 * ((3*q+a : ℕ) : ℂ))) * s)
    let Tactual : ℕ → ℂ := fun a =>
      (∑ n ∈ Finset.range 3, (((q*n+a : ℕ) : ℂ)^(-s))) +
        (((3*q+a : ℕ) : ℂ)^(-s)) *
          (((3*q+a : ℕ) : ℂ) / (q : ℂ) * (s - 1)⁻¹ + 1 / 2 +
            (q : ℂ) * s / (12 * (((3*q+a : ℕ) : ℂ))))
    ‖(∑ a ∈ Finset.Icc 1 q, ca a * Tactual a) -
      (∑ a ∈ Finset.Icc 1 q, ca a * Tpoly a)‖ ≤ (q : ℝ) * (19 / 1000) := by
  intro s0 w E8 Tpoly Tactual; have hterm : ∀ a ∈ Finset.Icc 1 q,
      ‖ca a * Tactual a - ca a * Tpoly a‖ ≤ 19 / 1000 := by
    intro a ha; obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp ha; exact term_poly_error_xh4v2 q a hq hq16 ha1 haq σ t hσ0 hσ1 ht1 ht6 s hsre0 hsre1 hsim0 hsimT hcell
      B l hB hB1 hl hl1 hl3 (ca a) (hca a ha1 haq)
  have hsplit : (∑ a ∈ Finset.Icc 1 q, ca a * Tactual a) -
      (∑ a ∈ Finset.Icc 1 q, ca a * Tpoly a) =
      ∑ a ∈ Finset.Icc 1 q, (ca a * Tactual a - ca a * Tpoly a) := by
    rw [Finset.sum_sub_distrib]
  rw [hsplit]; refine (norm_sum_le _ _).trans ?_
  calc ∑ a ∈ Finset.Icc 1 q, ‖ca a * Tactual a - ca a * Tpoly a‖
      ≤ ∑ _a ∈ Finset.Icc 1 q, (19 / 1000 : ℝ) := Finset.sum_le_sum hterm
    _ = (q : ℝ) * (19 / 1000) := by
      simp [Finset.sum_const, nsmul_eq_mul]
private lemma baseT_map32_xh4v2 (n : ℕ) (σ t : ℚ) :
    let gmul : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ := fun z w => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (r:ℚ) (z:ℚ×ℚ) => (r*z.1, r*z.2)
    let gpow : ℚ×ℚ → ℕ → ℚ×ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let logC : ℕ → ℚ := fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0
    let baseT : ℕ → ℚ → ℚ → ℚ×ℚ := fun n σ t => let l : ℚ := logC n / 32; let z : ℚ×ℚ := (-σ*l, -t*l); (Finset.range 10).sum (fun j => gscale ((j.factorial:ℚ)⁻¹) (gpow z j))
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    (((baseT n σ t).1 : ℂ) + ((baseT n σ t).2 : ℂ) * Complex.I) =
      ∑ j ∈ Finset.range 10, (((-s0) * (((logC n : ℚ) : ℝ) / 32 : ℂ))^j / (j.factorial : ℂ)) := by
  intro gmul gscale gpow logC baseT s0; have hsum : (((baseT n σ t).1 : ℂ) + ((baseT n σ t).2 : ℂ) * Complex.I) =
      ∑ j ∈ Finset.range 10, ((((gscale ((j.factorial : ℚ)⁻¹) (gpow (-σ * (logC n / 32), -t * (logC n / 32)) j)).1 : ℂ) +
        ((gscale ((j.factorial : ℚ)⁻¹) (gpow (-σ * (logC n / 32), -t * (logC n / 32)) j)).2 : ℂ) * Complex.I)) := by
    simp only [baseT]; rw [pair_sum_toC_xh4v2]
  rw [hsum]; refine Finset.sum_congr rfl ?_; intro j hj; have hscale : ((((gscale ((j.factorial : ℚ)⁻¹) (gpow (-σ * (logC n / 32), -t * (logC n / 32)) j)).1 : ℂ) +
        ((gscale ((j.factorial : ℚ)⁻¹) (gpow (-σ * (logC n / 32), -t * (logC n / 32)) j)).2 : ℂ) * Complex.I)) =
      ((((j.factorial : ℚ)⁻¹ : ℚ) : ℂ) * (((gpow (-σ * (logC n / 32), -t * (logC n / 32)) j).1 : ℂ) +
        ((gpow (-σ * (logC n / 32), -t * (logC n / 32)) j).2 : ℂ) * Complex.I)) := by
    exact pair_scale_toC_xh4v2 _ _
  rw [hscale]; have hpow := pair_pow_toC_xh4v2 (-σ * (logC n / 32), -t * (logC n / 32)) j; dsimp only at hpow; rw [hpow]; have hbase : (((-σ * (logC n / 32) : ℚ) : ℂ) + ((-t * (logC n / 32) : ℚ) : ℂ) * Complex.I) =
      (-s0) * (((logC n : ℚ) : ℂ) / 32) := by
    simp only [s0]; push_cast; ring
  have hbase2 : (-s0) * (((logC n : ℚ) : ℂ) / 32) =
      (-s0) * ((((logC n : ℚ) : ℝ) / 32 : ℂ)) := by
    push_cast; ring
  rw [hbase, hbase2]; rw [show (((j.factorial : ℚ)⁻¹ : ℚ) : ℂ) = (((j.factorial : ℕ) : ℂ))⁻¹ by
    push_cast; rfl]
  ring
private lemma base_chain_approx32_xh4v2 (n : ℕ) (hn2 : 2 ≤ n) (hn64 : n ≤ 64) (σ t : ℚ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (ht0 : -11/10 ≤ t) (ht1 : t ≤ 6 / 5) (B : ℚ × ℚ) :
    let gadd := fun z w : ℚ×ℚ => (z.1+w.1,z.2+w.2);
    let gmul := fun z w : ℚ×ℚ => (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1);
    let gscale := fun (r:ℚ) (z:ℚ×ℚ) => (r*z.1,r*z.2);
    let gpow : ℚ×ℚ → ℕ → ℚ×ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n;
    let round9 := fun x : ℚ => (⌊(10:ℚ)^9 * x⌋ : ℚ)/(10:ℚ)^9;
    let rpair := fun z : ℚ×ℚ => (round9 z.1, round9 z.2);
    let logC : ℕ → ℚ := fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0;
    let baseT : ℕ → ℚ → ℚ → ℚ×ℚ := fun n σ t => let l : ℚ := logC n / 32; let z : ℚ×ℚ := (-σ*l, -t*l); (Finset.range 10).sum (fun j => gscale ((j.factorial:ℚ)⁻¹) (gpow z j));
    let c : ℚ := 99999999/100000000;
    let r0 := rpair (gscale c (baseT n σ t));
    let r1 := rpair (gmul r0 r0);
    let r2 := rpair (gmul r1 r1);
    let r3 := rpair (gmul r2 r2);
    let r4 := rpair (gmul r3 r3);
    let r5 := rpair (gmul r4 r4);
    B = r5 →
    ‖(n : ℂ)^(-((σ : ℂ) + (t : ℂ) * Complex.I)) - (((B.1 : ℂ) + (B.2 : ℂ) * Complex.I))‖ ≤ 1 / 50000 := by
  intro gadd gmul gscale gpow round9 rpair logC baseT c r0 r1 r2 r3 r4 r5 hB; let TC : ℚ × ℚ → ℂ := fun z => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I; set s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I; set lR : ℝ := ((logC n : ℚ) : ℝ); have hlog : |Real.log n - lR| ≤ 1 / 10000000 := by
    have h := logC_bound_tight_xh4v2 n hn2 hn64; simpa [lR, logC] using h
  have hs0re : 0 ≤ s0.re := by
    have : s0.re = (σ : ℝ) := by simp [s0]
    rw [this]; exact_mod_cast hσ0
  have hσle1 : (σ : ℝ) ≤ 1 := by exact_mod_cast hσ1
  have ht0' : -(11/10 : ℝ) ≤ (t : ℝ) := by
    have h : ((-11/10 : ℚ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht0
    norm_num at h ⊢; exact h
  have ht1' : (t : ℝ) ≤ 6/5 := by
    have h : (t : ℝ) ≤ ((6/5 : ℚ) : ℝ) := by exact_mod_cast ht1
    norm_num at h ⊢; exact h
  have hs0sq : ‖s0‖^2 ≤ (8/5 : ℝ)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; have hre : s0.re = (σ : ℝ) := by simp [s0]
    have him : s0.im = (t : ℝ) := by simp [s0]
    rw [hre, him]
    have hσ2 : (σ : ℝ)^2 ≤ 1 := by
      nlinarith [mul_nonneg hσ0 (sub_nonneg.mpr hσ1)]
    have ht2 : (t : ℝ)^2 ≤ (6/5 : ℝ)^2 := by
      have hprod : 0 ≤ ((6/5 : ℝ) - (t:ℝ)) * ((t:ℝ) + 11/10) :=
        mul_nonneg (by linarith [ht1']) (by linarith [ht0'])
      nlinarith [hprod, ht1']
    nlinarith [hσ2, ht2]
  have hs0norm : ‖s0‖ ≤ 8/5 := by nlinarith [norm_nonneg s0]
  have hl69 : (69 / 100 : ℝ) ≤ lR := by
    have ht : lR = ((fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0) n : ℝ) := by simp [lR, logC]
    rw [ht]; interval_cases n <;> norm_num
  have hl_nonneg : 0 ≤ lR := by linarith
  have hl3 : lR ≤ 5 := by
    have ht : lR = ((fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0) n : ℝ) := by simp [lR, logC]
    rw [ht]; interval_cases n <;> norm_num
  have hznorm : ‖(-s0) * (lR : ℂ) / ((32:ℕ):ℂ)‖ ≤ (0.6 : ℝ) := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hl_nonneg]
    have h32 : ‖((32:ℕ):ℂ)‖ = 32 := by norm_num
    rw [h32]
    calc ‖s0‖ * lR / 32 ≤ (8/5) * 5 / 32 := by
          apply div_le_div_of_nonneg_right ?_ (by norm_num); exact mul_le_mul hs0norm hl3 hl_nonneg (by norm_num)
      _ ≤ (0.6 : ℝ) := by norm_num
  set P : ℂ := ∑ j ∈ Finset.range 10, ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ))^j / (j.factorial : ℂ); set A : ℂ := (c : ℂ) * P; have hPmap : TC (baseT n σ t) = P := by
    have h := baseT_map32_xh4v2 n σ t; have h' : TC (baseT n σ t) =
        ∑ j ∈ Finset.range 10, (((-s0) * (((logC n : ℚ) : ℝ) / 32 : ℂ))^j / (j.factorial : ℂ)) := by
      dsimp only [TC]; exact h
    rw [h']; dsimp only [P, lR]; push_cast; ring_nf
  have hPnorm : ‖P‖ ≤ 1 + 2/1000000000 := by
    have hExp := Complex.exp_bound (x := (-s0) * (lR : ℂ) / ((32:ℕ):ℂ)) (by linarith [hznorm]) (n := 10) (by decide); have hP : ‖Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ)) - P‖ ≤ 2/1000000000 := by
      refine hExp.trans ?_; have hzpow10 : ‖(-s0) * (lR : ℂ) / ((32:ℕ):ℂ)‖ ^ 10 ≤ (0.6 : ℝ) ^ 10 :=
        pow_le_pow_left₀ (norm_nonneg _) hznorm 10
      have hcoefpos : (0:ℝ) ≤ (((Nat.succ 10 : ℕ) : ℝ) * ((((Nat.factorial 10 : ℕ) : ℝ) * ((10:ℕ):ℝ))⁻¹)) := by positivity
      calc ‖(-s0) * (lR : ℂ) / ((32:ℕ):ℂ)‖ ^ 10 * ((((Nat.succ 10 : ℕ) : ℝ) * ((((Nat.factorial 10 : ℕ) : ℝ) * ((10:ℕ):ℝ))⁻¹)))
          ≤ (0.6 : ℝ) ^ 10 * ((((Nat.succ 10 : ℕ) : ℝ) * ((((Nat.factorial 10 : ℕ) : ℝ) * ((10:ℕ):ℝ))⁻¹))) := by
            exact mul_le_mul_of_nonneg_right hzpow10 hcoefpos
        _ ≤ 2/1000000000 := by norm_num [Nat.factorial]
    have hzre : ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ)).re ≤ 0 := by
      have heq : (-s0) * (lR : ℂ) / ((32:ℕ):ℂ) =
          ((-((σ : ℝ) * lR / 32) : ℝ) : ℂ) + ((-((t : ℝ) * lR / 32) : ℝ) : ℂ) * Complex.I := by
        simp only [s0]; push_cast; ring
      rw [heq]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, mul_one, Complex.add_im]
      have hσnn : (0:ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ0
      have : 0 ≤ (σ : ℝ) * lR / 32 := by positivity
      linarith
    have hE : ‖Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hzre
    have htri := norm_sub_le (Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ))) P; have : ‖P‖ ≤ ‖Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ))‖ +
        ‖Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ)) - P‖ := by
      calc ‖P‖ = ‖Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ)) -
            (Complex.exp ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ)) - P)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hA_le : ‖A‖ ≤ 1 := by
    have hcnorm : ‖(c : ℂ)‖ = (99999999:ℝ)/100000000 := by
      have hcval : (c : ℂ) = (((99999999:ℝ)/100000000 : ℝ) : ℂ) := by
        simp only [c]; push_cast; norm_num
      rw [hcval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    simp only [A, norm_mul, hcnorm]; nlinarith [hPnorm]
  have hmul : TC (gscale c (baseT n σ t)) = A := by
    have hs := pair_scale_toC_xh4v2 c (baseT n σ t); rw [show TC (gscale c (baseT n σ t)) = (c:ℂ) * TC (baseT n σ t) from by
      dsimp only [TC, gscale]; exact pair_scale_toC_xh4v2 c (baseT n σ t)]
    rw [hPmap]
  have hstep : ∀ (r s : ℚ × ℚ), s = rpair (gmul r r) → ‖TC r ^ 2 - TC s‖ ≤ 2/1000000000 := by
    intro r s hs; rw [hs]; have hm : TC (gmul r r) = TC r * TC r := by
      dsimp only [TC, gmul]; exact pair_mul_toC_xh4v2 r r
    have hrnd : ‖TC (gmul r r) - TC (rpair (gmul r r))‖ ≤ 2/1000000000 := by
      have h := round9_pair_error_xh4v2 (gmul r r); simpa [TC, rpair, round9] using h
    rw [sq, ← hm]; exact hrnd
  have he0 : ‖A - TC r0‖ ≤ 2/1000000000 := by
    have h := round9_pair_error_xh4v2 (gscale c (baseT n σ t)); have h' : ‖TC (gscale c (baseT n σ t)) - TC (rpair (gscale c (baseT n σ t)))‖ ≤ 2/1000000000 := by
      dsimp only [TC, rpair, round9]; exact h
    rw [hmul] at h'; exact h'
  have hs0 : ‖TC r0 ^ 2 - TC r1‖ ≤ 2/1000000000 := hstep r0 r1 rfl; have hs1 : ‖TC r1 ^ 2 - TC r2‖ ≤ 2/1000000000 := hstep r1 r2 rfl; have hs2 : ‖TC r2 ^ 2 - TC r3‖ ≤ 2/1000000000 := hstep r2 r3 rfl; have hs3 : ‖TC r3 ^ 2 - TC r4‖ ≤ 2/1000000000 := hstep r3 r4 rfl; have hs4 : ‖TC r4 ^ 2 - TC r5‖ ≤ 2/1000000000 := hstep r4 r5 rfl; have hA2 : ‖A^2‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hA_le
  have hA4 : ‖A^4‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hA_le
  have hA8 : ‖A^8‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hA_le
  have hA16 : ‖A^16‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hA_le
  have hv0 : ‖TC r0‖ ≤ 1 + 1/1000 := by
    have h : ‖TC r0‖ ≤ ‖A‖ + ‖A - TC r0‖ := by
      calc ‖TC r0‖ = ‖A - (A - TC r0)‖ := by congr 1; ring
        _ ≤ ‖A‖ + ‖A - TC r0‖ := norm_sub_le _ _
    have hb : ‖A - TC r0‖ ≤ 1/1000000 := by
      refine he0.trans ?_; norm_num
    calc ‖TC r0‖ ≤ ‖A‖ + ‖A - TC r0‖ := h
      _ ≤ 1 + 1/1000000 := add_le_add hA_le hb
      _ ≤ 1 + 1/1000 := by norm_num
  have he1 : ‖A^2 - TC r1‖ ≤ (201/100 : ℝ) * (2/1000000000) + 2/1000000000 :=
    chain_sq_step_xh4v2 A (TC r0) (TC r1) (2/1000000000) hA_le hv0 he0 hs0
  have hv1 : ‖TC r1‖ ≤ 1 + 1/1000 := by
    have h : ‖TC r1‖ ≤ ‖A^2‖ + ‖A^2 - TC r1‖ := by
      calc ‖TC r1‖ = ‖A^2 - (A^2 - TC r1)‖ := by congr 1; ring
        _ ≤ ‖A^2‖ + ‖A^2 - TC r1‖ := norm_sub_le _ _
    have hb : ‖A^2 - TC r1‖ ≤ 1/1000000 := by
      refine he1.trans ?_; norm_num
    calc ‖TC r1‖ ≤ ‖A^2‖ + ‖A^2 - TC r1‖ := h
      _ ≤ 1 + 1/1000000 := add_le_add hA2 hb
      _ ≤ 1 + 1/1000 := by norm_num
  have he2 : ‖A^4 - TC r2‖ ≤ (201/100 : ℝ) * ((201/100 : ℝ) * (2/1000000000) + 2/1000000000) + 2/1000000000 := by
    have heq : A^4 = (A^2)^2 := by ring
    rw [heq]; exact chain_sq_step_xh4v2 (A^2) (TC r1) (TC r2) _ hA2 hv1 he1 hs1
  have hv2 : ‖TC r2‖ ≤ 1 + 1/1000 := by
    have h : ‖TC r2‖ ≤ ‖A^4‖ + ‖A^4 - TC r2‖ := by
      calc ‖TC r2‖ = ‖A^4 - (A^4 - TC r2)‖ := by congr 1; ring
        _ ≤ ‖A^4‖ + ‖A^4 - TC r2‖ := norm_sub_le _ _
    have hb : ‖A^4 - TC r2‖ ≤ 1/1000000 := by
      refine he2.trans ?_; norm_num
    calc ‖TC r2‖ ≤ ‖A^4‖ + ‖A^4 - TC r2‖ := h
      _ ≤ 1 + 1/1000000 := add_le_add hA4 hb
      _ ≤ 1 + 1/1000 := by norm_num
  have he3 : ‖A^8 - TC r3‖ ≤ (201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * (2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000 := by
    have heq : A^8 = (A^4)^2 := by ring
    rw [heq]; exact chain_sq_step_xh4v2 (A^4) (TC r2) (TC r3) _ hA4 hv2 he2 hs2
  have hv3 : ‖TC r3‖ ≤ 1 + 1/1000 := by
    have h : ‖TC r3‖ ≤ ‖A^8‖ + ‖A^8 - TC r3‖ := by
      calc ‖TC r3‖ = ‖A^8 - (A^8 - TC r3)‖ := by congr 1; ring
        _ ≤ ‖A^8‖ + ‖A^8 - TC r3‖ := norm_sub_le _ _
    have hb : ‖A^8 - TC r3‖ ≤ 1/1000000 := by
      refine he3.trans ?_; norm_num
    calc ‖TC r3‖ ≤ ‖A^8‖ + ‖A^8 - TC r3‖ := h
      _ ≤ 1 + 1/1000000 := add_le_add hA8 hb
      _ ≤ 1 + 1/1000 := by norm_num
  have he4 : ‖A^16 - TC r4‖ ≤ (201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * (2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000 := by
    have heq : A^16 = (A^8)^2 := by ring
    rw [heq]; exact chain_sq_step_xh4v2 (A^8) (TC r3) (TC r4) _ hA8 hv3 he3 hs3
  have hv4 : ‖TC r4‖ ≤ 1 + 1/1000 := by
    have h : ‖TC r4‖ ≤ ‖A^16‖ + ‖A^16 - TC r4‖ := by
      calc ‖TC r4‖ = ‖A^16 - (A^16 - TC r4)‖ := by congr 1; ring
        _ ≤ ‖A^16‖ + ‖A^16 - TC r4‖ := norm_sub_le _ _
    have hb : ‖A^16 - TC r4‖ ≤ 1/1000000 := by
      refine he4.trans ?_; norm_num
    calc ‖TC r4‖ ≤ ‖A^16‖ + ‖A^16 - TC r4‖ := h
      _ ≤ 1 + 1/1000000 := add_le_add hA16 hb
      _ ≤ 1 + 1/1000 := by norm_num
  have he5 : ‖A^32 - TC r5‖ ≤ (201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * ((201/100 : ℝ) * (2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000) + 2/1000000000 := by
    have heq : A^32 = (A^16)^2 := by ring
    rw [heq]; exact chain_sq_step_xh4v2 (A^16) (TC r4) (TC r5) _ hA16 hv4 he4 hs4
  have hPow : ‖A^32 - TC B‖ ≤ 1/1000000 := by
    rw [hB]; refine he5.trans ?_; norm_num
  have hTaylor : ‖(∑ j ∈ Finset.range 10, ((-s0) * (lR : ℂ) / ((32:ℕ):ℂ))^j / (j.factorial : ℂ)) - A‖ ≤ 3/100000000 := by
    have h1 : P - A = (1 - (c:ℂ)) * P := by simp only [A]; ring
    have hcnorm : ‖(1 - (c:ℂ))‖ = (1:ℝ)/100000000 := by
      have hcval : (1 - (c:ℂ)) = (((1:ℝ)/100000000 : ℝ) : ℂ) := by
        simp only [c]; push_cast; norm_num
      rw [hcval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have he : ‖P - A‖ ≤ 3/100000000 := by
      calc ‖P - A‖ = ‖(1 - (c:ℂ)) * P‖ := by rw [h1]
        _ = ‖(1 - (c:ℂ))‖ * ‖P‖ := norm_mul _ _
        _ = (1/100000000) * ‖P‖ := by rw [hcnorm]
        _ ≤ (1/100000000) * (1 + 2/1000000000) := by gcongr
        _ ≤ 3/100000000 := by norm_num
    change ‖P - A‖ ≤ 3/100000000; exact he
  have hclose : ‖s0‖ * (1 / 10000000) < 1 := by
    calc ‖s0‖ * (1/10000000) ≤ (8/5) * (1/10000000) := by gcongr
      _ < 1 := by norm_num
  have hcert := LeanLab.HelfgottMajor.nat_cpow_taylor_certificate (n := n) (K := 32) (by omega) (by decide)
    s0 A (TC B) lR (1 / 10000000) (3/100000000) (1/1000000)
    hl_nonneg hs0re hlog hclose hznorm hA_le hTaylor hPow
  have hfin : 2 * ‖s0‖ * (1 / 10000000) + (32:ℝ) * (0.000000002 + 3/100000000) + 1/1000000 ≤ 1 / 50000 := by
    have := hs0norm; linarith
  exact hcert.trans hfin
private lemma poly_extract_xh4v2 (q : ℕ) (hq : 0 < q) (σ t : ℚ) (B w : ℕ → ℚ × ℚ) (s : ℂ) (hx : ((σ : ℂ) + (t : ℂ) * Complex.I) - 1 ≠ 0) :
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    let gadd := fun z w : ℚ × ℚ => (z.1+w.1, z.2+w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1-w.1, z.2-w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
    let gscale := fun (r:ℚ) (z:ℚ × ℚ) => (r*z.1, r*z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2))
    let gdiv := fun z w : ℚ × ℚ => gmul z (ginv w)
    let logC : ℕ → ℚ := fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0
    let sum3 : (ℕ → ℚ × ℚ) → ℚ × ℚ := fun f => gadd (gadd (f 0) (f 1)) (f 2)
    let sumQ : ℕ → (ℕ → ℚ × ℚ) → ℚ × ℚ := fun q f => (Finset.Icc 1 q).sum f
    let Rcoef : ℕ → ℚ → ℚ → ℕ → ℕ → ℚ × ℚ := fun q σ t a j => let M := 3*q + a; let s : ℚ×ℚ := (σ,t); let inv := gdiv (1,0) (gsub s (1,0)); if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s) else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ) else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1))
    let Tcoef : ℕ → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℕ → ℚ×ℚ := fun q B σ t k a => gadd (if k ≤ 8 then sum3 (fun n => gscale (((-1 : ℚ)^k) * (logC (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a))) else (0,0)) (gmul (B (3*q+a)) ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum fun j => gscale ((((-1 : ℚ)^(k-j)) * (logC (3*q+a))^(k-j)) / ((Nat.factorial (k-j) : ℚ))) (Rcoef q σ t a j)))
    let Acoef : ℕ → (ℕ → ℚ×ℚ) → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℚ×ℚ := fun q w B σ t k => sumQ q fun a => gmul (w a) (Tcoef q B σ t k a)
    let s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let wc : ℂ := s - s0
    (Finset.Icc 1 q).sum (fun a => TC (w a) * (
      (Finset.range 3).sum (fun n => TC (B (q*n+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (q*n+a) : ℚ) : ℂ))^m / (m.factorial : ℂ))))
      + TC (B (3*q+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (3*q+a) : ℚ) : ℂ))^m / (m.factorial : ℂ)))
        * ((((3*q+a:ℕ):ℂ)/(q:ℂ)) * ((Finset.range 9).sum (fun j => (-wc)^j / ((s0-1)^(j+1)))) + 1/2 + ((q:ℂ)/(12*((3*q+a:ℕ):ℂ))) * s)))
    = (Finset.range 17).sum (fun k => TC (Acoef q w B σ t k) * wc^k) := by
  intro TC gadd gsub gmul gscale gpow ginv gdiv logC sum3 sumQ Rcoef Tcoef Acoef s0 wc; have Hadd : ∀ z w : ℚ × ℚ, TC (gadd z w) = TC z + TC w := by
    intro z w; dsimp only [TC, gadd]; exact pair_add_toC_xh4v2 z w
  have Hmul : ∀ z w : ℚ × ℚ, TC (gmul z w) = TC z * TC w := by
    intro z w; dsimp only [TC, gmul]; exact pair_mul_toC_xh4v2 z w
  have HsumQ : ∀ (q : ℕ) (f : ℕ → ℚ × ℚ), TC (sumQ q f) = (Finset.Icc 1 q).sum (fun a => TC (f a)) := by
    intro q f; dsimp only [TC, sumQ]; exact pair_sum_toC_xh4v2 (Finset.Icc 1 q) f
  have hRnz : s0 - 1 ≠ 0 := by simpa [s0] using hx
  let lC : ℕ → ℂ := fun n => ((logC n : ℚ) : ℂ); let e : ℕ → ℕ → ℂ := fun n m => ((-1:ℂ)^m * (lC n)^m) / ((m.factorial : ℕ) : ℂ); let g : ℕ → ℕ → ℂ := fun a j =>
    let A : ℂ := ((3*q+a:ℕ):ℂ)/(q:ℂ); let Bc : ℂ := (q:ℂ)/(12*((3*q+a:ℕ):ℂ))
    if j = 0 then A*(s0-1)⁻¹ + 1/2 + Bc*s0
    else if j = 1 then -(A)*((s0-1)^2)⁻¹ + Bc
    else ((-1:ℂ)^j) * A * ((s0-1)^(j+1))⁻¹
  let E : ℕ → ℂ := fun n => (Finset.range 9).sum (fun m => e n m * wc^m); let Ra : ℕ → ℂ := fun a =>
    (((3*q+a:ℕ):ℂ)/(q:ℂ)) * ((Finset.range 9).sum (fun j => (-wc)^j / ((s0-1)^(j+1))))
      + 1/2 + ((q:ℂ)/(12*((3*q+a:ℕ):ℂ))) * s
  have hE : ∀ n : ℕ, (Finset.range 9).sum (fun m => (-wc * lC n)^m / (m.factorial : ℂ)) = E n := by
    intro n; dsimp only [E, e]; exact E_poly2_xh4v2 (lC n) wc
  have hRa : ∀ a : ℕ, Ra a = (Finset.range 9).sum (fun j => g a j * wc^j) := by
    intro a; have hs_eq : s = s0 + wc := by simp [wc]
    dsimp only [Ra, g]; rw [hs_eq]; simpa [g] using R_poly2_xh4v2 q a s0 wc hRnz
  have hRspec : ∀ a j : ℕ, j ≤ 8 → TC (Rcoef q σ t a j) = g a j := by
    intro a j hj; have h := Rcoef_spec_xh4v2 q hq σ t hx a j; simpa [TC, g, s0, Rcoef, gadd, gsub, gmul, gscale, gpow, ginv, gdiv] using h
  have hTspec : ∀ k a : ℕ, TC (Tcoef q B σ t k a) =
      (if k ≤ 8 then (Finset.range 3).sum (fun n => e (q*n+a) k * TC (B (q*n+a))) else 0)
      + TC (B (3*q+a)) * ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j => e (3*q+a) (k-j) * TC (Rcoef q σ t a j))) := by
    intro k a; have h := Tcoef_spec_xh4v2 q hq B σ t logC k a; simpa only [TC, e, lC] using h
  have hsingle : ∀ a ∈ Finset.Icc 1 q,
      ((Finset.range 3).sum (fun n => TC (B (q*n+a)) * ((Finset.range 9).sum (fun m => (-wc * lC (q*n+a))^m / (m.factorial : ℂ)))))
      + TC (B (3*q+a)) * ((Finset.range 9).sum (fun m => (-wc * lC (3*q+a))^m / (m.factorial : ℂ))) * Ra a
      = (Finset.range 17).sum (fun k => TC (Tcoef q B σ t k a) * wc^k) := by
    intro a ha; simp only [hE]; rw [hRa a]; have hsum1 : (Finset.range 3).sum (fun n => TC (B (q*n+a)) * E (q*n+a))
        = (Finset.range 9).sum (fun m => ((Finset.range 3).sum (fun n => TC (B (q*n+a)) * e (q*n+a) m)) * wc^m) := by
      calc (Finset.range 3).sum (fun n => TC (B (q*n+a)) * E (q*n+a))
          = (Finset.range 3).sum (fun n => (Finset.range 9).sum (fun m => TC (B (q*n+a)) * e (q*n+a) m * wc^m)) := by
              refine Finset.sum_congr rfl ?_; intro n hn; dsimp only [E]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro m hm; ring
        _ = (Finset.range 9).sum (fun m => (Finset.range 3).sum (fun n => TC (B (q*n+a)) * e (q*n+a) m) * wc^m) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl ?_; intro m hm; rw [Finset.sum_mul]
    have hprod : E (3*q+a) * ((Finset.range 9).sum (fun j => g a j * wc^j))
        = (Finset.range 17).sum (fun k => ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j => e (3*q+a) (k-j) * g a j)) * wc^k) := by
      have hEdef : E (3*q+a) = (Finset.range 9).sum (fun m => e (3*q+a) m * wc^m) := rfl; rw [hEdef]; exact conv9_xh4v2 (e (3*q+a)) (g a) wc
    have hL : ((Finset.range 3).sum (fun n => TC (B (q*n+a)) * E (q*n+a)))
        + TC (B (3*q+a)) * E (3*q+a) * ((Finset.range 9).sum (fun j => g a j * wc^j))
        = (Finset.range 17).sum (fun k => (
            (if k ≤ 8 then (Finset.range 3).sum (fun n => TC (B (q*n+a)) * e (q*n+a) k) else 0)
            + TC (B (3*q+a)) * ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j => e (3*q+a) (k-j) * g a j))) * wc^k) := by
      rw [hsum1, sum9_17_xh4v2 (fun m => (Finset.range 3).sum (fun n => TC (B (q*n+a)) * e (q*n+a) m)) wc]; rw [mul_assoc, hprod, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl ?_; intro k hk; ring
    rw [hL]; refine Finset.sum_congr rfl ?_; intro k hk; rw [hTspec k a]; have hfirst : (if k ≤ 8 then (Finset.range 3).sum (fun n => TC (B (q*n+a)) * e (q*n+a) k) else 0)
        = (if k ≤ 8 then (Finset.range 3).sum (fun n => e (q*n+a) k * TC (B (q*n+a))) else 0) := by
      by_cases hk8 : k ≤ 8
      · simp only [hk8, if_true]
        refine Finset.sum_congr rfl ?_; intro n hn; ring
      · simp only [hk8, if_false]
    rw [← hfirst]; have hX : TC (B (3*q+a)) * ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j => e (3*q+a) (k-j) * g a j))
        = TC (B (3*q+a)) * ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum (fun j => e (3*q+a) (k-j) * TC (Rcoef q σ t a j))) := by
      congr 1; refine Finset.sum_congr rfl ?_; intro j hj; rw [hRspec a j (by
        have hjI := Finset.mem_Icc.mp hj; exact le_trans hjI.2 (min_le_right _ _))]
    rw [hX]
  have hAcoef : ∀ k : ℕ, TC (Acoef q w B σ t k) = (Finset.Icc 1 q).sum (fun a => TC (w a) * TC (Tcoef q B σ t k a)) := by
    intro k; dsimp only [Acoef]; rw [HsumQ q (fun a => gmul (w a) (Tcoef q B σ t k a))]; refine Finset.sum_congr rfl ?_; intro a ha; exact Hmul (w a) (Tcoef q B σ t k a)
  calc (Finset.Icc 1 q).sum (fun a => TC (w a) * (
        (Finset.range 3).sum (fun n => TC (B (q*n+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (q*n+a) : ℚ) : ℂ))^m / (m.factorial : ℂ))))
        + TC (B (3*q+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (3*q+a) : ℚ) : ℂ))^m / (m.factorial : ℂ)))
          * ((((3*q+a:ℕ):ℂ)/(q:ℂ)) * ((Finset.range 9).sum (fun j => (-wc)^j / ((s0-1)^(j+1)))) + 1/2 + ((q:ℂ)/(12*((3*q+a:ℕ):ℂ))) * s)))
      = (Finset.Icc 1 q).sum (fun a => TC (w a) * (Finset.range 17).sum (fun k => TC (Tcoef q B σ t k a) * wc^k)) := by
        refine Finset.sum_congr rfl ?_; intro a ha; have h := hsingle a ha; dsimp only [lC] at h; rw [h]
    _ = (Finset.range 17).sum (fun k => (Finset.Icc 1 q).sum (fun a => TC (w a) * TC (Tcoef q B σ t k a)) * wc^k) := by
        simp only [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl ?_; intro k hk; rw [Finset.sum_mul]; refine Finset.sum_congr rfl ?_; intro a ha; ring
    _ = (Finset.range 17).sum (fun k => TC (Acoef q w B σ t k) * wc^k) := by
        refine Finset.sum_congr rfl ?_; intro k hk; rw [hAcoef k]
private lemma grid_point_bound_xh4v2 (q : ℕ) (hq3 : 3 ≤ q) (hq16 : q ≤ 16) (σ t Tb Cσ sumU : ℚ) (B w : ℕ → ℚ × ℚ) (s : ℂ) (hsre0 : 1/2 ≤ s.re) (hsre1 : s.re ≤ 1) (hsim0 : 1 ≤ s.im) (hsimTb : s.im ≤ (Tb : ℝ)) (hsim57 : s.im ≤ 57/10) (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 1) (ht1 : 1 ≤ t) (ht6 : t ≤ 57/10) (hσc0 : σ - 1/16 ≤ s.re) (hσc1 : s.re ≤ σ + 1/16) (htc0 : t - 7/200 ≤ s.im) (htc1 : s.im ≤ t + 7/200) (hcell : ‖s - ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 72/1000) (hB : ∀ n : ℕ, 2 ≤ n → n ≤ 64 → ‖(n : ℂ)^(-((σ : ℂ) + (t : ℂ) * Complex.I)) - (((B n).1 : ℂ) + ((B n).2 : ℂ) * Complex.I)‖ ≤ 1/1000) (hB1 : B 1 = (1,0)) (hwnorm : ∀ a ∈ Finset.Icc 1 q, ‖(((w a).1 : ℂ) + ((w a).2 : ℂ) * Complex.I)‖ ≤ 1) (hsumU0 : 0 ≤ sumU) (hCσ : 1/(s.re + 1) ≤ (Cσ : ℝ)) :
    let gadd := fun z w : ℚ×ℚ => (z.1+w.1,z.2+w.2); let gsub := fun z w : ℚ×ℚ => (z.1-w.1,z.2-w.2); let gmul := fun z w : ℚ×ℚ => (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1); let gscale := fun (r:ℚ) (z:ℚ×ℚ) => (r*z.1,r*z.2); let gpow : ℚ×ℚ → ℕ → ℚ×ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n; let ginv := fun z : ℚ×ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2)); let gdiv := fun z w : ℚ×ℚ => gmul z (ginv w); let gnorm2 := fun z : ℚ×ℚ => z.1^2 + z.2^2; let gabs1 := fun z : ℚ×ℚ => |z.1| + |z.2|; let round6 := fun x : ℚ => (⌊(10:ℚ)^6 * x⌋ : ℚ)/10^6; let gRound := fun z : ℚ×ℚ => (round6 z.1, round6 z.2); let logC : ℕ → ℚ := fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0; let baseT : ℕ → ℚ → ℚ → ℚ×ℚ := fun n σ t => let l : ℚ := logC n / 32; let z : ℚ×ℚ := (-σ*l, -t*l); (Finset.range 10).sum (fun j => gscale ((j.factorial:ℚ)⁻¹) (gpow z j)); let sum3 : (ℕ → ℚ×ℚ) → ℚ×ℚ := fun f => gadd (gadd (f 0) (f 1)) (f 2); let sumQ : ℕ → (ℕ → ℚ×ℚ) → ℚ×ℚ := fun q f => (Finset.Icc 1 q).sum f;  let Rcoef : ℕ → ℚ → ℚ → ℕ → ℕ → ℚ×ℚ := fun q σ t a j => let M := 3*q + a; let s : ℚ×ℚ := (σ,t); let inv := gdiv (1,0) (gsub s (1,0)); if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s) else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ) else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1)); let Tcoef : ℕ → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℕ → ℚ×ℚ := fun q B σ t k a => gadd (if k ≤ 8 then sum3 (fun n => gscale (((-1 : ℚ)^k) * (logC (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a))) else (0,0)) (gmul (B (3*q+a)) ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum fun j => gscale ((((-1 : ℚ)^(k-j)) * (logC (3*q+a))^(k-j)) / ((Nat.factorial (k-j) : ℚ))) (Rcoef q σ t a j))); let Acoef : ℕ → (ℕ → ℚ×ℚ) → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℚ×ℚ := fun q w B σ t k => sumQ q fun a => gmul (w a) (Tcoef q B σ t k a); let hrhs : ℕ → (ℕ → ℚ×ℚ) → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ := fun q w B σ t Tb Cσ sumU => let smax := min 1 (σ + 1/16); let tmax := min (t + 7/200) Tb; let Eb := (smax^2 + smax + 1/2 + tmax^2)/12 * (q : ℚ) * sumU * Cσ; let derivsum := (Finset.range 16).sum fun j => gabs1 (Acoef q w B σ t (j + 1)) * (72/1000)^(j + 1); Eb + 1/20 + (q : ℚ) * (19/1000) + derivsum + 1/100; let checkCase := fun q w B σ t Tb Cσ sumU => decide (gnorm2 (Acoef q w B σ t 0) ≥ (hrhs q w B σ t Tb Cσ sumU)^2); 
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I;
    checkCase q w B σ t Tb Cσ sumU = true →
    ‖(Finset.Icc 1 q).sum (fun a => TC (w a) *
      ((Finset.range 3).sum (fun n => (((q*n+a:ℕ):ℂ)^(-s)))
       + (((3*q+a:ℕ):ℂ)^(-s)) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*(s-1)⁻¹ + 1/2 + (q:ℂ)*s/(12*(((3*q+a:ℕ):ℂ))))))‖
      ≥ ((((min 1 (σ + 1/16))^2 + min 1 (σ + 1/16) + 1/2 + (min (t + 7/200) Tb)^2)/12 * (q : ℚ) * sumU * Cσ + 1/20 + 1/100 : ℚ) : ℝ) := by
  intro gadd gsub gmul gscale gpow ginv gdiv gnorm2 gabs1 round6 gRound logC baseT sum3 sumQ Rcoef Tcoef Acoef hrhs checkCase TC hcheck; have hqpos : 0 < q := by omega
  have hrat : gnorm2 (Acoef q w B σ t 0) ≥ (hrhs q w B σ t Tb Cσ sumU)^2 := by
    have h := hcheck; simp only [checkCase] at h; exact of_decide_eq_true h
  set s0 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hs0def; set wc : ℂ := s - s0 with hwcdef; have hwc : ‖wc‖ ≤ 72/1000 := by simpa [hwcdef, hs0def] using hcell
  have hx : s0 - 1 ≠ 0 := by
    intro hzero; have h1 : s0 = 1 := sub_eq_zero.mp hzero; have hnorm : ‖s - 1‖ ≤ 72/1000 := by rw [← h1]; simpa [hwcdef] using hcell
    have hge : (1:ℝ) ≤ ‖s - 1‖ := by
      have := Complex.im_le_norm (s - 1); have him : (s - 1).im = s.im := by simp
      rw [him] at this; linarith
    linarith
  have hident := poly_extract_xh4v2 q hqpos σ t B w s hx; let Cc : ℕ → ℂ := fun k => TC (Acoef q w B σ t k); let TpolyA : ℂ := (Finset.range 17).sum (fun k => Cc k * wc^k); have hident' : (Finset.Icc 1 q).sum (fun a => TC (w a) *
      ((Finset.range 3).sum (fun n => TC (B (q*n+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (q*n+a) : ℚ) : ℂ))^m / (m.factorial : ℂ))))
       + TC (B (3*q+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (3*q+a) : ℚ) : ℂ))^m / (m.factorial : ℂ)))
         * ((((3*q+a:ℕ):ℂ)/(q:ℂ)) * ((Finset.range 9).sum (fun j => (-wc)^j / ((s0-1)^(j+1)))) + 1/2 + ((q:ℂ)/(12*((3*q+a:ℕ):ℂ))) * s)))
      = TpolyA := by
    simpa only [TC, TpolyA, Cc, s0, wc, logC] using hident
  have hnorm_sq : ‖Cc 0‖^2 = (gnorm2 (Acoef q w B σ t 0) : ℝ) := by
    dsimp only [Cc, TC, gnorm2]; exact TC_norm_sq_xh4v2 (Acoef q w B σ t 0)
  have hC0_ge : (hrhs q w B σ t Tb Cσ sumU : ℝ) ≤ ‖Cc 0‖ := by
    by_cases hpos : (0:ℝ) ≤ (hrhs q w B σ t Tb Cσ sumU : ℝ)
    · have hsq : (hrhs q w B σ t Tb Cσ sumU : ℝ)^2 ≤ ‖Cc 0‖^2 := by
        rw [hnorm_sq]; exact_mod_cast hrat
      have hsqrt := Real.sqrt_le_sqrt hsq; rw [Real.sqrt_sq hpos, Real.sqrt_sq (norm_nonneg _)] at hsqrt; exact hsqrt
    · have hneg : (hrhs q w B σ t Tb Cσ sumU : ℝ) ≤ 0 := le_of_not_ge hpos
      exact hneg.trans (norm_nonneg _)
  let derivQ : ℚ := (Finset.range 16).sum (fun j => gabs1 (Acoef q w B σ t (j+1)) * (72/1000)^(j+1)); have hderiv : ‖TpolyA - Cc 0‖ ≤ (derivQ : ℝ) := by
    have hsp : TpolyA = Cc 0 + (Finset.range 16).sum (fun j => Cc (j+1) * wc^(j+1)) := by
      dsimp only [TpolyA]; rw [show (17:ℕ) = 16 + 1 by decide, Finset.sum_range_succ']; simp only [pow_zero, mul_one]; exact add_comm _ _
    rw [hsp, add_sub_cancel_left]; refine (norm_sum_le _ _).trans ?_
    calc (Finset.range 16).sum (fun j => ‖Cc (j+1) * wc^(j+1)‖)
        ≤ (Finset.range 16).sum (fun j => ((gabs1 (Acoef q w B σ t (j+1)) : ℚ) : ℝ) * (72/1000)^(j+1)) := by
          refine Finset.sum_le_sum ?_; intro j hj; rw [norm_mul, norm_pow]; have h1 : ‖Cc (j+1)‖ ≤ ((gabs1 (Acoef q w B σ t (j+1)) : ℚ) : ℝ) := by
            dsimp only [Cc, TC, gabs1]; exact TC_norm_le_gabs1_xh4v2 (Acoef q w B σ t (j+1))
          have h2 : ‖wc‖^(j+1) ≤ (72/1000:ℝ)^(j+1) := pow_le_pow_left₀ (norm_nonneg _) hwc _; exact mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = (derivQ : ℝ) := by
          dsimp only [derivQ]; push_cast; ring
  have hTpoly_low : (hrhs q w B σ t Tb Cσ sumU : ℝ) - (derivQ : ℝ) ≤ ‖TpolyA‖ := by
    have htri : ‖Cc 0‖ ≤ ‖TpolyA‖ + ‖Cc 0 - TpolyA‖ := by
      calc ‖Cc 0‖ = ‖TpolyA + (Cc 0 - TpolyA)‖ := by congr 1; ring
        _ ≤ ‖TpolyA‖ + ‖Cc 0 - TpolyA‖ := norm_add_le _ _
    rw [norm_sub_rev] at htri; linarith
  let Tactual : ℕ → ℂ := fun a =>
      (Finset.range 3).sum (fun n => (((q*n+a:ℕ):ℂ)^(-s)))
       + (((3*q+a:ℕ):ℂ)^(-s)) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*(s-1)⁻¹ + 1/2 + (q:ℂ)*s/(12*(((3*q+a:ℕ):ℂ))))
  let TpolyF : ℕ → ℂ := fun a =>
      (Finset.range 3).sum (fun n => TC (B (q*n+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (q*n+a) : ℚ) : ℂ))^m / (m.factorial : ℂ))))
       + TC (B (3*q+a)) * ((Finset.range 9).sum (fun m => (-wc * ((logC (3*q+a) : ℚ) : ℂ))^m / (m.factorial : ℂ)))
         * ((((3*q+a:ℕ):ℂ)/(q:ℂ)) * ((Finset.range 9).sum (fun j => (-wc)^j / ((s0-1)^(j+1)))) + 1/2 + ((q:ℂ)/(12*((3*q+a:ℕ):ℂ))) * s)
  have hpolyerr : ‖(Finset.Icc 1 q).sum (fun a => TC (w a) * Tactual a) -
      (Finset.Icc 1 q).sum (fun a => TC (w a) * TpolyF a)‖ ≤ (q : ℝ) * (19 / 1000) := by
    have hl1 : (((logC 1 : ℚ) : ℝ)) = 0 := by dsimp [logC]; norm_num
    have hl3 : ∀ n : ℕ, 2 ≤ n → n ≤ 64 → |((logC n : ℚ) : ℝ)| ≤ 5 := by
      intro n hn2 hn64; have htab : ((logC n : ℚ) : ℝ) = ((fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0) n : ℝ) := by simp [logC]
      rw [htab]; interval_cases n <;> norm_num
    have hl : ∀ n : ℕ, 2 ≤ n → n ≤ 64 → |Real.log (n : ℝ) - ((logC n : ℚ) : ℝ)| ≤ 1/100000 := by
      intro n hn2 hn64; have h := logC_bound_xh4v2 n hn2 hn64; simpa [logC] using h
    have hl1' : ∀ n, n = 1 → ((logC n : ℚ) : ℝ) = 0 := by
      intro n hn; subst hn; simp [logC]
    have hres := poly_approx_aux_xh4v2 q hq3 hq16 (fun a => TC (w a)) (fun a ha1 haq => hwnorm a (Finset.mem_Icc.mpr ⟨ha1, haq⟩))
      σ t hσ0 hσ1 ht1 ht6 s hsre0 hsre1 hsim0 hsim57 hcell
      (fun n => TC (B n)) (fun n => ((logC n : ℚ) : ℝ))
      (by
        intro n hn2 hn64; exact hB n hn2 hn64)
      (by rw [hB1]; simp [TC])
      hl (by simp [hl1]) hl3
    have hTactual : (fun a => TC (w a) * Tactual a) = fun a =>
        TC (w a) * ((Finset.range 3).sum (fun n => (((q*n+a:ℕ):ℂ)^(-s)))
         + (((3*q+a:ℕ):ℂ)^(-s)) * ((((3*q+a:ℕ):ℂ)/(q:ℂ))*(s-1)⁻¹ + 1/2 + (q:ℂ)*s/(12*(((3*q+a:ℕ):ℂ))))) := rfl
    simpa [Tactual, TpolyF, s0, wc, TC] using hres
  have hA_lower : ‖(Finset.Icc 1 q).sum (fun a => TC (w a) * Tactual a)‖ ≥
      (hrhs q w B σ t Tb Cσ sumU : ℝ) - (derivQ : ℝ) - (q : ℝ) * (19 / 1000) := by
    have hpoly_eq : (Finset.Icc 1 q).sum (fun a => TC (w a) * TpolyF a) = TpolyA := hident'; have htri : ‖TpolyA‖ ≤ ‖(Finset.Icc 1 q).sum (fun a => TC (w a) * Tactual a)‖ +
        ‖(Finset.Icc 1 q).sum (fun a => TC (w a) * Tactual a) -
         (Finset.Icc 1 q).sum (fun a => TC (w a) * TpolyF a)‖ := by
      rw [← hpoly_eq]
      calc ‖(Finset.Icc 1 q).sum (fun a => TC (w a) * TpolyF a)‖ =
          ‖(Finset.Icc 1 q).sum (fun a => TC (w a) * Tactual a) -
            ((Finset.Icc 1 q).sum (fun a => TC (w a) * Tactual a) -
             (Finset.Icc 1 q).sum (fun a => TC (w a) * TpolyF a))‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hfinal : (hrhs q w B σ t Tb Cσ sumU : ℝ) - (derivQ : ℝ) - (q : ℝ) * (19 / 1000) =
      ((((min 1 (σ + 1/16))^2 + min 1 (σ + 1/16) + 1/2 + (min (t + 7/200) Tb)^2)/12 * (q : ℚ) * sumU * Cσ) + 1/20 + 1/100 : ℚ) := by
    dsimp only [hrhs, derivQ]; push_cast; ring
  rw [← hfinal]; exact hA_lower
private lemma EM2_error_le_Eb_xh4v2 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (hsre0 : 1/2 ≤ s.re) (hsre1 : s.re ≤ 1) (hsim0 : 1 ≤ s.im) (σ t Tb Cσ sumU : ℚ) (hsimTb : s.im ≤ (Tb:ℝ)) (hσc1 : s.re ≤ (σ:ℝ) + 1/16) (htc1 : s.im ≤ (t:ℝ) + 7/200) (hCσ : 1/(s.re + 1) ≤ (Cσ:ℝ)) (hsumU0 : 0 ≤ (sumU:ℝ)) (hsumU : (q:ℝ)^(-s.re) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-s.re-1)) ≤ (q:ℝ) * (sumU:ℝ)) : ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ)^(-s.re) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) ≤ ((((min 1 (σ + 1/16))^2 + min 1 (σ + 1/16) + 1/2 + (min (t + 7/200) Tb)^2)/12 * (q:ℚ) * sumU * Cσ : ℚ) : ℝ) := by
  have hqpos : (0:ℝ) < (q:ℝ) := by exact_mod_cast (NeZero.pos q)
  let smaxR : ℝ := ((min 1 (σ + 1/16) : ℚ) : ℝ); let tmaxR : ℝ := ((min (t + 7/200) Tb : ℚ) : ℝ); have hsmax : s.re ≤ smaxR := by
    dsimp only [smaxR]; rw [Rat.cast_min]; push_cast; exact le_min hsre1 hσc1
  have htmax : s.im ≤ tmaxR := by
    dsimp only [tmaxR]; rw [Rat.cast_min]; push_cast; exact le_min htc1 hsimTb
  have hsre_nonneg : 0 ≤ s.re := by linarith
  have hsim_nonneg : 0 ≤ s.im := by linarith
  have hsmax_nonneg : 0 ≤ smaxR := by linarith
  have htmax_nonneg : 0 ≤ tmaxR := by linarith
  have hnorm_s : ‖s‖^2 = s.re^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hnorm_sp1 : ‖s + 1‖^2 = (s.re + 1)^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hre_sq : s.re^2 ≤ smaxR^2 := pow_le_pow_left₀ hsre_nonneg hsmax 2; have him_sq : s.im^2 ≤ tmaxR^2 := pow_le_pow_left₀ hsim_nonneg htmax 2; have hnorm_s_le : ‖s‖^2 ≤ smaxR^2 + tmaxR^2 := by
    rw [hnorm_s]; linarith [hre_sq, him_sq]
  have hre1_le : s.re + 1 ≤ smaxR + 1 := by linarith
  have hre1_sq : (s.re + 1)^2 ≤ (smaxR + 1)^2 :=
    pow_le_pow_left₀ (by linarith) hre1_le 2
  have hnorm_sp1_le : ‖s + 1‖^2 ≤ (smaxR + 1)^2 + tmaxR^2 := by
    rw [hnorm_sp1]; linarith [hre1_sq, him_sq]
  have hprod : ‖s‖ * ‖s + 1‖ ≤ smaxR^2 + smaxR + 1/2 + tmaxR^2 := by
    nlinarith [sq_nonneg (‖s‖ - ‖s + 1‖), hnorm_s_le, hnorm_sp1_le,
      norm_nonneg s, norm_nonneg (s + 1)]
  have hA : ‖s‖ * ‖s + 1‖ / 12 ≤ (smaxR^2 + smaxR + 1/2 + tmaxR^2)/12 := by
    linarith
  have hB0 : 0 ≤ (q:ℝ)^(-s.re) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-s.re-1)) := by
    apply mul_nonneg (Real.rpow_nonneg hqpos.le _); apply Finset.sum_nonneg; intro a ha; apply mul_nonneg (norm_nonneg _); exact Real.rpow_nonneg (by positivity) _
  have hC0 : 0 ≤ 1/(s.re + 1) := by positivity
  have hA0 : 0 ≤ ‖s‖ * ‖s + 1‖ / 12 := by positivity
  have hstep : ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ)^(-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1)
      = (‖s‖ * ‖s + 1‖ / 12) *
        ((q:ℝ)^(-s.re) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-s.re-1))) *
        (1/(s.re + 1)) := by ring
  rw [hstep]; have hmul1 : (‖s‖ * ‖s + 1‖ / 12) *
        ((q:ℝ)^(-s.re) * (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3:ℝ) + (a:ℝ)/(q:ℝ))^(-s.re-1)))
      ≤ ((smaxR^2 + smaxR + 1/2 + tmaxR^2)/12) * ((q:ℝ) * (sumU:ℝ)) := by
    exact mul_le_mul hA hsumU hB0 (by positivity)
  have hR0 : 0 ≤ ((smaxR^2 + smaxR + 1/2 + tmaxR^2)/12) * ((q:ℝ) * (sumU:ℝ)) := by
    apply mul_nonneg (by positivity) (by positivity)
  have hmul2 : ((smaxR^2 + smaxR + 1/2 + tmaxR^2)/12) * ((q:ℝ) * (sumU:ℝ)) * (1/(s.re + 1))
      ≤ ((smaxR^2 + smaxR + 1/2 + tmaxR^2)/12) * ((q:ℝ) * (sumU:ℝ)) * (Cσ:ℝ) := by
    exact mul_le_mul_of_nonneg_left hCσ hR0
  have hfinal : ((((min 1 (σ + 1/16))^2 + min 1 (σ + 1/16) + 1/2 + (min (t + 7/200) Tb)^2)/12 * (q:ℚ) * sumU * Cσ : ℚ) : ℝ)
      = ((smaxR^2 + smaxR + 1/2 + tmaxR^2)/12) * ((q:ℝ) * (sumU:ℝ)) * (Cσ:ℝ) := by
    dsimp only [smaxR, tmaxR]; rw [Rat.cast_min, Rat.cast_min]; push_cast; ring
  rw [hfinal]; have hmul1' := mul_le_mul_of_nonneg_right hmul1 hC0; exact hmul1'.trans hmul2
private lemma norm_cell_le_xh4v2 (s : ℂ) (σ t : ℚ) (hre0 : (σ:ℝ) - 1/16 ≤ s.re) (hre1 : s.re ≤ (σ:ℝ) + 1/16) (him0 : (t:ℝ) - 7/200 ≤ s.im) (him1 : s.im ≤ (t:ℝ) + 7/200) : ‖s - ((σ:ℂ) + (t:ℂ) * Complex.I)‖ ≤ 72/1000 := by
  let z : ℂ := s - ((σ:ℂ) + (t:ℂ) * Complex.I); have hre : |z.re| ≤ 1/16 := by
    have h : z.re = s.re - (σ:ℝ) := by simp [z]
    rw [h, abs_le]; constructor <;> linarith
  have him : |z.im| ≤ 7/200 := by
    have h : z.im = s.im - (t:ℝ) := by simp [z]
    rw [h, abs_le]; constructor <;> linarith
  have hsq : ‖z‖^2 ≤ (72/1000)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; have h1 : z.re^2 ≤ (1/16)^2 := by nlinarith [abs_le.mp hre]
    have h2 : z.im^2 ≤ (7/200)^2 := by nlinarith [abs_le.mp him]
    nlinarith [h1, h2]
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z; change ‖z‖ ≤ 72/1000; nlinarith [sq_nonneg (‖z‖ - 72/1000), hsq, hz0]
private lemma U_bound_all_fifteen_xh4v2 (b : ℕ) (hb46 : 46 ≤ b) (hb60 : b ≤ 60) :
    ((b : ℝ)) ^ (-3/2 : ℝ) ≤ ((fun b : ℕ => if b = 46 then ((1603:ℚ)/(500000)) else if b = 47 then ((97:ℚ)/(31250)) else if b = 48 then ((47:ℚ)/(15625)) else if b = 49 then ((729:ℚ)/(250000)) else if b = 50 then ((2829:ℚ)/(1000000)) else if b = 51 then ((1373:ℚ)/(500000)) else if b = 52 then ((2667:ℚ)/(1000000)) else if b = 53 then ((81:ℚ)/(31250)) else if b = 54 then ((2521:ℚ)/(1000000)) else if b = 55 then ((613:ℚ)/(250000)) else if b = 56 then ((2387:ℚ)/(1000000)) else if b = 57 then ((581:ℚ)/(250000)) else if b = 58 then ((283:ℚ)/(125000)) else if b = 59 then ((2207:ℚ)/(1000000)) else if b = 60 then ((269:ℚ)/(125000)) else 0) b : ℝ) := by
  interval_cases b
  · simpa using Ubound_xh4v2 46 (by norm_num) (((1603:ℚ)/(500000))) (by norm_num) (by norm_num)
  · simpa using Ubound_xh4v2 47 (by norm_num) (((97:ℚ)/(31250))) (by norm_num) (by norm_num)
  · simpa using Ubound_xh4v2 48 (by norm_num) (((47:ℚ)/(15625))) (by norm_num) (by norm_num)
  · simpa using Ubound_xh4v2 49 (by norm_num) (((729:ℚ)/(250000))) (by norm_num) (by norm_num)
  · simpa using Ubound_xh4v2 50 (by norm_num) (((2829:ℚ)/(1000000))) (by norm_num) (by norm_num)
  · simpa using Ubound_xh4v2 51 (by norm_num) (((1373:ℚ)/(500000))) (by norm_num) (by norm_num)
  · simpa using Ubound_xh4v2 52 (by norm_num) (((2667:ℚ)/(1000000))) (by norm_num) (by norm_num)
  · simpa using Ubound_xh4v2 53 (by norm_num) (((81:ℚ)/(31250))) (by norm_num) (by norm_num)
  · simpa using Ubound_xh4v2 54 (by norm_num) (((2521:ℚ)/(1000000))) (by norm_num) (by norm_num)
  · simpa using Ubound_xh4v2 55 (by norm_num) (((613:ℚ)/(250000))) (by norm_num) (by norm_num)
  · simpa using Ubound_xh4v2 56 (by norm_num) (((2387:ℚ)/(1000000))) (by norm_num) (by norm_num)
  · simpa using Ubound_xh4v2 57 (by norm_num) (((581:ℚ)/(250000))) (by norm_num) (by norm_num)
  · simpa using Ubound_xh4v2 58 (by norm_num) (((283:ℚ)/(125000))) (by norm_num) (by norm_num)
  · simpa using Ubound_xh4v2 59 (by norm_num) (((2207:ℚ)/(1000000))) (by norm_num) (by norm_num)
  · simpa using Ubound_xh4v2 60 (by norm_num) (((269:ℚ)/(125000))) (by norm_num) (by norm_num)
private lemma sum_norm_rpow_le_fifteen_xh4v2 (χ : DirichletCharacter ℂ 15) (sre : ℝ)
    (hsre : 1/2 ≤ sre) :
    ∑ a ∈ (Finset.Icc 1 15 : Finset ℕ), ‖χ a‖ * ((3*15 + a : ℕ) : ℝ)^(-sre-1) ≤ ((63/1600 : ℚ) : ℝ) := by
  let U : ℕ → ℚ := fun b : ℕ => if b = 46 then ((1603:ℚ)/(500000)) else if b = 47 then ((97:ℚ)/(31250)) else if b = 48 then ((47:ℚ)/(15625)) else if b = 49 then ((729:ℚ)/(250000)) else if b = 50 then ((2829:ℚ)/(1000000)) else if b = 51 then ((1373:ℚ)/(500000)) else if b = 52 then ((2667:ℚ)/(1000000)) else if b = 53 then ((81:ℚ)/(31250)) else if b = 54 then ((2521:ℚ)/(1000000)) else if b = 55 then ((613:ℚ)/(250000)) else if b = 56 then ((2387:ℚ)/(1000000)) else if b = 57 then ((581:ℚ)/(250000)) else if b = 58 then ((283:ℚ)/(125000)) else if b = 59 then ((2207:ℚ)/(1000000)) else if b = 60 then ((269:ℚ)/(125000)) else 0
  have hterm : ∀ a ∈ (Finset.Icc 1 15 : Finset ℕ),
      ‖χ a‖ * ((3*15 + a : ℕ) : ℝ)^(-sre-1) ≤ ((U (45+a) : ℚ) : ℝ) := by
    intro a ha
    have ha' := Finset.mem_Icc.mp ha
    simpa [U] using term_chi_rpow_le_xh4v2 χ a (45+a) (by omega) sre hsre (U (45+a))
      (U_bound_all_fifteen_xh4v2 (45+a) (by omega) (by omega))
  have hsum := Finset.sum_le_sum hterm
  have hval : (∑ a ∈ (Finset.Icc 1 15 : Finset ℕ), U (45+a)) = (63/1600 : ℚ) := by
    decide +kernel
  have hle : (∑ a ∈ (Finset.Icc 1 15 : Finset ℕ), U (45+a)) ≤ (63/1600 : ℚ) := by
    rw [hval]
  have hle' : ((∑ a ∈ (Finset.Icc 1 15 : Finset ℕ), U (45+a) : ℚ) : ℝ) ≤
      ((63/1600 : ℚ) : ℝ) := Rat.cast_le.mpr hle
  have hleR : (∑ a ∈ (Finset.Icc 1 15 : Finset ℕ), ((U (45+a) : ℚ) : ℝ)) ≤ ((63/1600 : ℚ) : ℝ) := by
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using hle'
  exact hsum.trans hleR
private lemma square_root_xh4v2 (u : ℂ) (h : u ^ 2 = 1) : u = 1 ∨ u = -1 :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (show u ^ 2 = (1 : ℂ) ^ 2 by rw [h, one_pow])
private lemma fourth_root_xh4v2 (v : ℂ) (h : v ^ 4 = 1) :
    (v = 1 ∧ v ^ 2 = 1 ∧ v ^ 3 = 1) ∨ (v = -1 ∧ v ^ 2 = 1 ∧ v ^ 3 = -1) ∨
    (v = Complex.I ∧ v ^ 2 = -1 ∧ v ^ 3 = -Complex.I) ∨
    (v = -Complex.I ∧ v ^ 2 = -1 ∧ v ^ 3 = Complex.I) := by
  have hf : (v ^ 2 - 1) * (v ^ 2 + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 hf with h1 | h1
  · have h2 : v ^ 2 = (1 : ℂ) ^ 2 := by linear_combination h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with rfl | rfl
    · exact Or.inl ⟨rfl, by norm_num, by norm_num⟩
    · exact Or.inr (Or.inl ⟨rfl, by norm_num, by norm_num⟩)
  · have h2 : v ^ 2 = Complex.I ^ 2 := by rw [Complex.I_sq]; linear_combination h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Complex.I_sq, by rw [pow_succ, Complex.I_sq]; ring⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, by rw [neg_sq, Complex.I_sq],
        by rw [pow_succ, neg_sq, Complex.I_sq]; ring⟩))
private lemma nonunit_zero_xh4v2 {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ)
    (h : ¬ Nat.Coprime k q) : χ (k : ZMod q) = 0 :=
  MulChar.map_nonunit χ (by rwa [ZMod.isUnit_iff_coprime])
private lemma toUnitHom_eq_one_of_val_xh4v2 {χ : DirichletCharacter ℂ 15}
    (x : (ZMod 15)ˣ) (hx : χ (x : ZMod 15) = 1) : χ.toUnitHom x = 1 := by
  apply Units.ext
  rw [MulChar.coe_toUnitHom, hx, Units.val_one]
private lemma ker_three_mem_xh4v2 :
    ∀ x : (ZMod 15)ˣ, (ZMod.unitsMap (show 3 ∣ 15 by norm_num) x) = 1 →
      ((x : ZMod 15) = 1 ∨ (x : ZMod 15) = 4 ∨ (x : ZMod 15) = 7 ∨ (x : ZMod 15) = 13) := by
  decide
private lemma ker_five_mem_xh4v2 :
    ∀ x : (ZMod 15)ˣ, (ZMod.unitsMap (show 5 ∣ 15 by norm_num) x) = 1 →
      ((x : ZMod 15) = 1 ∨ (x : ZMod 15) = 11) := by
  decide
private lemma not_primitive_three_xh4v2 (χ : DirichletCharacter ℂ 15)
    (hχ : χ.IsPrimitive)
    (hker : ∀ x : (ZMod 15)ˣ, (ZMod.unitsMap (show 3 ∣ 15 by norm_num) x) = 1 → χ.toUnitHom x = 1) : False := by
  have hd : (3 : ℕ) ∣ 15 := by norm_num
  have hf : χ.FactorsThrough 3 :=
    (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mpr (by
      intro x hx
      rw [MonoidHom.mem_ker] at hx ⊢
      exact hker x hx)
  have hc : χ.conductor ≤ 3 := Nat.sInf_le ((DirichletCharacter.mem_conductorSet_iff χ).mpr hf)
  have hp : χ.conductor = 15 := (DirichletCharacter.isPrimitive_def χ).mp hχ
  omega
private lemma not_primitive_five_xh4v2 (χ : DirichletCharacter ℂ 15)
    (hχ : χ.IsPrimitive)
    (hker : ∀ x : (ZMod 15)ˣ, (ZMod.unitsMap (show 5 ∣ 15 by norm_num) x) = 1 → χ.toUnitHom x = 1) : False := by
  have hd : (5 : ℕ) ∣ 15 := by norm_num
  have hf : χ.FactorsThrough 5 :=
    (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mpr (by
      intro x hx
      rw [MonoidHom.mem_ker] at hx ⊢
      exact hker x hx)
  have hc : χ.conductor ≤ 5 := Nat.sInf_le ((DirichletCharacter.mem_conductorSet_iff χ).mpr hf)
  have hp : χ.conductor = 15 := (DirichletCharacter.isPrimitive_def χ).mp hχ
  omega
private lemma character_row_fifteen_xh4v2 (χ : DirichletCharacter ℂ 15) (hχ : χ.IsPrimitive) :
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a : ℕ => if j = 0 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 1 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 2 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 8 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else (0,0)
    ∃ j : Fin 3, ∀ a ∈ Finset.Icc 1 15,
      (((wOf j.val a).1 : ℂ) + ((wOf j.val a).2 : ℂ) * Complex.I) = χ a := by
  intro wOf
  let v := χ (2 : ZMod 15)
  let u := χ (14 : ZMod 15)
  have hv4 : v ^ 4 = 1 := by
    have e : (2 : ZMod 15) ^ 4 = 1 := by decide
    rw [← map_pow, e, map_one]
  have hu2 : u ^ 2 = 1 := by
    have e : (14 : ZMod 15) ^ 2 = 1 := by decide
    rw [← map_pow, e, map_one]
  have h1 : χ (1 : ZMod 15) = 1 := map_one χ
  have h2 : χ (2 : ZMod 15) = v := rfl
  have h3 : χ (3 : ZMod 15) = 0 := by simpa using nonunit_zero_xh4v2 χ 3 (by decide)
  have h4 : χ (4 : ZMod 15) = v ^ 2 := by
    have e : (4 : ZMod 15) = (2 : ZMod 15) ^ 2 := by decide
    rw [e, map_pow]
  have h5 : χ (5 : ZMod 15) = 0 := by simpa using nonunit_zero_xh4v2 χ 5 (by decide)
  have h6 : χ (6 : ZMod 15) = 0 := by simpa using nonunit_zero_xh4v2 χ 6 (by decide)
  have h7 : χ (7 : ZMod 15) = u * v ^ 3 := by
    have e : (7 : ZMod 15) = (14 : ZMod 15) * (2 : ZMod 15) ^ 3 := by decide
    rw [e, map_mul, map_pow]
  have h8 : χ (8 : ZMod 15) = v ^ 3 := by
    have e : (8 : ZMod 15) = (2 : ZMod 15) ^ 3 := by decide
    rw [e, map_pow]
  have h9 : χ (9 : ZMod 15) = 0 := by simpa using nonunit_zero_xh4v2 χ 9 (by decide)
  have h10 : χ (10 : ZMod 15) = 0 := by simpa using nonunit_zero_xh4v2 χ 10 (by decide)
  have h11 : χ (11 : ZMod 15) = u * v ^ 2 := by
    have e : (11 : ZMod 15) = (14 : ZMod 15) * (2 : ZMod 15) ^ 2 := by decide
    rw [e, map_mul, map_pow]
  have h12 : χ (12 : ZMod 15) = 0 := by simpa using nonunit_zero_xh4v2 χ 12 (by decide)
  have h13 : χ (13 : ZMod 15) = u * v := by
    have e : (13 : ZMod 15) = (14 : ZMod 15) * (2 : ZMod 15) := by decide
    rw [e, map_mul]
  have h14 : χ (14 : ZMod 15) = u := rfl
  have h15 : χ (15 : ZMod 15) = 0 := by
    rw [show (15 : ZMod 15) = 0 by decide]; exact χ.map_zero' (by decide)
  have hI3 : (-Complex.I) ^ 3 = Complex.I := by ring_nf; simp [Complex.I_sq]
  rcases square_root_xh4v2 u hu2 with hu | hu <;>
    rcases fourth_root_xh4v2 v hv4 with ⟨hv, h2v, h3v⟩ | ⟨hv, h2v, h3v⟩ |
      ⟨hv, h2v, h3v⟩ | ⟨hv, h2v, h3v⟩
  ·
    exfalso; refine not_primitive_three_xh4v2 χ hχ ?_
    intro x hx
    rcases ker_three_mem_xh4v2 x hx with hx1 | hx4 | hx7 | hx13
    · exact toUnitHom_eq_one_of_val_xh4v2 x (by rw [hx1]; exact h1)
    · exact toUnitHom_eq_one_of_val_xh4v2 x (by rw [hx4, h4, h2v])
    · exact toUnitHom_eq_one_of_val_xh4v2 x (by rw [hx7, h7, hu, hv]; norm_num)
    · exact toUnitHom_eq_one_of_val_xh4v2 x (by rw [hx13, h13, hu, hv]; norm_num)
  ·
    exfalso; refine not_primitive_five_xh4v2 χ hχ ?_
    intro x hx
    rcases ker_five_mem_xh4v2 x hx with hx1 | hx11
    · exact toUnitHom_eq_one_of_val_xh4v2 x (by rw [hx1]; exact h1)
    · exact toUnitHom_eq_one_of_val_xh4v2 x (by rw [hx11, h11, hu, hv]; norm_num)
  ·
    refine ⟨1, ?_⟩
    intro a ha
    obtain ⟨ha1, ha15⟩ := Finset.mem_Icc.mp ha
    interval_cases a <;> simp [wOf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15, hu, hv, h2v, h3v, Complex.I_sq, hI3]
  ·
    refine ⟨2, ?_⟩
    intro a ha
    obtain ⟨ha1, ha15⟩ := Finset.mem_Icc.mp ha
    interval_cases a <;> simp [wOf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15, hu, hv, h2v, h3v, Complex.I_sq, hI3]
  ·
    refine ⟨0, ?_⟩
    intro a ha
    obtain ⟨ha1, ha15⟩ := Finset.mem_Icc.mp ha
    interval_cases a <;> simp [wOf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15, hu, hv, h2v, h3v, Complex.I_sq, hI3]
  ·
    exfalso; refine not_primitive_three_xh4v2 χ hχ ?_
    intro x hx
    rcases ker_three_mem_xh4v2 x hx with hx1 | hx4 | hx7 | hx13
    · exact toUnitHom_eq_one_of_val_xh4v2 x (by rw [hx1]; exact h1)
    · exact toUnitHom_eq_one_of_val_xh4v2 x (by rw [hx4, h4, h2v])
    · exact toUnitHom_eq_one_of_val_xh4v2 x (by rw [hx7, h7, hu, hv]; norm_num)
    · exact toUnitHom_eq_one_of_val_xh4v2 x (by rw [hx13, h13, hu, hv]; norm_num)
  ·
    exfalso; refine not_primitive_five_xh4v2 χ hχ ?_
    intro x hx
    rcases ker_five_mem_xh4v2 x hx with hx1 | hx11
    · exact toUnitHom_eq_one_of_val_xh4v2 x (by rw [hx1]; exact h1)
    · exact toUnitHom_eq_one_of_val_xh4v2 x (by rw [hx11, h11, hu, hv]; norm_num)
  ·
    exfalso; refine not_primitive_five_xh4v2 χ hχ ?_
    intro x hx
    rcases ker_five_mem_xh4v2 x hx with hx1 | hx11
    · exact toUnitHom_eq_one_of_val_xh4v2 x (by rw [hx1]; exact h1)
    · exact toUnitHom_eq_one_of_val_xh4v2 x (by rw [hx11, h11, hu, hv]; norm_num)
private theorem B_approx_fifteen_xh4v2 :
    let sigOf : ℕ → ℚ := fun i => if i = 0 ∨ i = 4 then (9/16:ℚ) else if i = 1 ∨ i = 5 then (11/16:ℚ) else if i = 2 ∨ i = 6 then (13/16:ℚ) else (15/16:ℚ)
    let tOf : ℕ → ℚ := fun i => if i < 4 then (207/200:ℚ) else (221/200:ℚ)
    let BtabAll : ℕ → ℕ → ℚ × ℚ := fun i n : ℕ => if i = 0 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((102044843:ℚ)/(200000000)), ((-445166189:ℚ)/(1000000000))) else if n = 3 then (((56634087:ℚ)/(250000000)), ((-9782493:ℚ)/(20000000))) else if n = 4 then (((62155859:ℚ)/(1000000000)), ((-454269319:ℚ)/(1000000000))) else if n = 5 then (((-9587633:ℚ)/(250000000)), ((-402594347:ℚ)/(1000000000))) else if n = 6 then (((-12769681:ℚ)/(125000000)), ((-350409697:ℚ)/(1000000000))) else if n = 7 then (((-17941091:ℚ)/(125000000)), ((-302343301:ℚ)/(1000000000))) else if n = 8 then (((-170511963:ℚ)/(1000000000)), ((-25944899:ℚ)/(100000000))) else if n = 9 then (((-187924271:ℚ)/(1000000000)), ((-221609109:ℚ)/(1000000000))) else if n = 10 then (((-198788829:ℚ)/(1000000000)), ((-23542637:ℚ)/(125000000))) else if n = 11 then (((-205076763:ℚ)/(1000000000)), ((-19885731:ℚ)/(125000000))) else if n = 12 then (((-6503557:ℚ)/(31250000)), ((-5332421:ℚ)/(40000000))) else if n = 13 then (((-208814903:ℚ)/(1000000000)), ((-110541261:ℚ)/(1000000000))) else if n = 14 then (((-207824913:ℚ)/(1000000000)), ((-45184389:ℚ)/(500000000))) else if n = 15 then (((-41121337:ℚ)/(200000000)), ((-72444093:ℚ)/(1000000000))) else if n = 16 then (((-101248661:ℚ)/(500000000)), ((-2258841:ℚ)/(40000000))) else if n = 17 then (((-198745483:ℚ)/(1000000000)), ((-42198399:ℚ)/(1000000000))) else if n = 18 then (((-12158529:ℚ)/(62500000)), ((-14706411:ℚ)/(500000000))) else if n = 19 then (((-23751191:ℚ)/(125000000)), ((-1793253:ℚ)/(100000000))) else if n = 20 then (((-46317509:ℚ)/(250000000)), ((-760213:ℚ)/(100000000))) else if n = 21 then (((-180398099:ℚ)/(1000000000)), ((1711687:ℚ)/(1000000000))) else if n = 22 then (((-35090967:ℚ)/(200000000)), ((5061891:ℚ)/(500000000))) else if n = 23 then (((-170486953:ℚ)/(1000000000)), ((8866737:ℚ)/(500000000))) else if n = 24 then (((-165530113:ℚ)/(1000000000)), ((24626981:ℚ)/(1000000000))) else if n = 25 then (((-80305753:ℚ)/(500000000)), ((482491:ℚ)/(15625000))) else if n = 26 then (((-155751713:ℚ)/(1000000000)), ((18278257:ℚ)/(500000000))) else if n = 27 then (((-150966211:ℚ)/(1000000000)), ((8343177:ℚ)/(200000000))) else if n = 28 then (((-146266483:ℚ)/(1000000000)), ((9281659:ℚ)/(200000000))) else if n = 29 then (((-141660863:ℚ)/(1000000000)), ((3167411:ℚ)/(62500000))) else if n = 30 then (((-137155221:ℚ)/(1000000000)), ((54566427:ℚ)/(1000000000))) else if n = 31 then (((-13275349:ℚ)/(100000000)), ((464857:ℚ)/(8000000))) else if n = 32 then (((-128458079:ℚ)/(1000000000)), ((30666047:ℚ)/(500000000))) else if n = 33 then (((-621351:ℚ)/(5000000)), ((6426939:ℚ)/(100000000))) else if n = 34 then (((-120190109:ℚ)/(1000000000)), ((4184009:ℚ)/(62500000))) else if n = 35 then (((-116217339:ℚ)/(1000000000)), ((34689453:ℚ)/(500000000))) else if n = 36 then (((-14043857:ℚ)/(125000000)), ((14318789:ℚ)/(200000000))) else if n = 37 then (((-10858917:ℚ)/(100000000)), ((73607551:ℚ)/(1000000000))) else if n = 38 then (((-104930457:ℚ)/(1000000000)), ((7543623:ℚ)/(100000000))) else if n = 39 then (((-101372661:ℚ)/(1000000000)), ((3083797:ℚ)/(40000000))) else if n = 40 then (((-97913513:ℚ)/(1000000000)), ((78597187:ℚ)/(1000000000))) else if n = 41 then (((-47275311:ℚ)/(500000000)), ((79955313:ℚ)/(1000000000))) else if n = 42 then (((-91281529:ℚ)/(1000000000)), ((16236101:ℚ)/(200000000))) else if n = 43 then (((-88103699:ℚ)/(1000000000)), ((20570739:ℚ)/(250000000))) else if n = 44 then (((-85014573:ℚ)/(1000000000)), ((83271987:ℚ)/(1000000000))) else if n = 45 then (((-8201161:ℚ)/(100000000)), ((84156103:ℚ)/(1000000000))) else if n = 46 then (((-39546131:ℚ)/(500000000)), ((16988621:ℚ)/(200000000))) else if n = 47 then (((-76254019:ℚ)/(1000000000)), ((85640123:ℚ)/(1000000000))) else if n = 48 then (((-73494407:ℚ)/(1000000000)), ((86253723:ℚ)/(1000000000))) else if n = 49 then (((-70811001:ℚ)/(1000000000)), ((43394961:ℚ)/(500000000))) else if n = 50 then (((-68201429:ℚ)/(1000000000)), ((340837:ℚ)/(3906250))) else if n = 51 then (((-32831689:ℚ)/(500000000)), ((87651877:ℚ)/(1000000000))) else if n = 52 then (((-63194597:ℚ)/(1000000000)), ((87987443:ℚ)/(1000000000))) else if n = 53 then (((-12158579:ℚ)/(200000000)), ((22066331:ℚ)/(250000000))) else if n = 54 then (((-58456141:ℚ)/(1000000000)), ((4424477:ℚ)/(50000000))) else if n = 55 then (((-56182281:ℚ)/(1000000000)), ((44331901:ℚ)/(500000000))) else if n = 56 then (((-26984661:ℚ)/(500000000)), ((2219789:ℚ)/(25000000))) else if n = 57 then (((-51815329:ℚ)/(1000000000)), ((88876007:ℚ)/(1000000000))) else if n = 58 then (((-9943687:ℚ)/(200000000)), ((44460047:ℚ)/(500000000))) else if n = 59 then (((-11919211:ℚ)/(250000000)), ((88926577:ℚ)/(1000000000))) else if n = 60 then (((-45688807:ℚ)/(1000000000)), ((88898011:ℚ)/(1000000000))) else if n = 61 then (((-43752647:ℚ)/(1000000000)), ((2776149:ℚ)/(31250000))) else if n = 62 then (((-20933369:ℚ)/(500000000)), ((4437253:ℚ)/(50000000))) else if n = 63 then (((-40029513:ℚ)/(1000000000)), ((17724989:ℚ)/(200000000))) else if n = 64 then (((-9559867:ℚ)/(250000000)), ((11059793:ℚ)/(125000000))) else  (0,0)) n else if i = 1 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((233938837:ℚ)/(500000000)), ((-408219187:ℚ)/(1000000000))) else if n = 3 then (((98734229:ℚ)/(500000000)), ((-426362887:ℚ)/(1000000000))) else if n = 4 then (((26133321:ℚ)/(500000000)), ((-381993443:ℚ)/(1000000000))) else if n = 5 then (((-7840437:ℚ)/(250000000)), ((-65845549:ℚ)/(200000000))) else if n = 6 then (((-40829229:ℚ)/(500000000)), ((-280096199:ℚ)/(1000000000))) else if n = 7 then (((-56269309:ℚ)/(500000000)), ((-11853131:ℚ)/(50000000))) else if n = 8 then (((-131482699:ℚ)/(1000000000)), ((-200062523:ℚ)/(1000000000))) else if n = 9 then (((-28558313:ℚ)/(200000000)), ((-16838651:ℚ)/(100000000))) else if n = 10 then (((-149070593:ℚ)/(1000000000)), ((-1412359:ℚ)/(10000000))) else if n = 11 then (((-4748893:ℚ)/(31250000)), ((-58942351:ℚ)/(500000000))) else if n = 12 then (((-76273431:ℚ)/(500000000)), ((-97716249:ℚ)/(1000000000))) else if n = 13 then (((-37884241:ℚ)/(250000000)), ((-80219783:ℚ)/(1000000000))) else if n = 14 then (((-149427873:ℚ)/(1000000000)), ((-12995183:ℚ)/(200000000))) else if n = 15 then (((-293127:ℚ)/(2000000)), ((-6455079:ℚ)/(125000000))) else if n = 16 then (((-143187231:ℚ)/(1000000000)), ((-39931047:ℚ)/(1000000000))) else if n = 17 then (((-13947333:ℚ)/(100000000)), ((-5922701:ℚ)/(200000000))) else if n = 18 then (((-67773821:ℚ)/(500000000)), ((-5123511:ℚ)/(250000000))) else if n = 19 then (((-26300329:ℚ)/(200000000)), ((-1551341:ℚ)/(125000000))) else if n = 20 then (((-127402053:ℚ)/(1000000000)), ((-653457:ℚ)/(125000000))) else if n = 21 then (((-123297579:ℚ)/(1000000000)), ((146237:ℚ)/(125000000))) else if n = 22 then (((-29805919:ℚ)/(250000000)), ((6879233:ℚ)/(1000000000))) else if n = 23 then (((-115206021:ℚ)/(1000000000)), ((599167:ℚ)/(50000000))) else if n = 24 then (((-1390787:ℚ)/(12500000)), ((16553307:ℚ)/(1000000000))) else if n = 25 then (((-26851847:ℚ)/(250000000)), ((20650317:ℚ)/(1000000000))) else if n = 26 then (((-12956007:ℚ)/(125000000)), ((4865451:ℚ)/(200000000))) else if n = 27 then (((-99990627:ℚ)/(1000000000)), ((13815003:ℚ)/(500000000))) else if n = 28 then (((-48219207:ℚ)/(500000000)), ((15299277:ℚ)/(500000000))) else if n = 29 then (((-46496487:ℚ)/(500000000)), ((6653569:ℚ)/(200000000))) else if n = 30 then (((-2241363:ℚ)/(25000000)), ((35668543:ℚ)/(1000000000))) else if n = 31 then (((-86422283:ℚ)/(1000000000)), ((7565527:ℚ)/(200000000))) else if n = 32 then (((-41647379:ℚ)/(500000000)), ((2485559:ℚ)/(62500000))) else if n = 33 then (((-16053981:ℚ)/(200000000)), ((20756779:ℚ)/(500000000))) else if n = 34 then (((-77345287:ℚ)/(1000000000)), ((43080201:ℚ)/(1000000000))) else if n = 35 then (((-37259107:ℚ)/(500000000)), ((8897109:ℚ)/(200000000))) else if n = 36 then (((-35892903:ℚ)/(500000000)), ((22872229:ℚ)/(500000000))) else if n = 37 then (((-69145081:ℚ)/(1000000000)), ((9374047:ℚ)/(200000000))) else if n = 38 then (((-4162063:ℚ)/(62500000)), ((11968701:ℚ)/(250000000))) else if n = 39 then (((-64126533:ℚ)/(1000000000)), ((24384437:ℚ)/(500000000))) else if n = 40 then (((-61742631:ℚ)/(1000000000)), ((49562077:ℚ)/(1000000000))) else if n = 41 then (((-11887661:ℚ)/(200000000)), ((5026311:ℚ)/(100000000))) else if n = 42 then (((-57210631:ℚ)/(1000000000)), ((50879821:ℚ)/(1000000000))) else if n = 43 then (((-55056751:ℚ)/(1000000000)), ((51419319:ℚ)/(1000000000))) else if n = 44 then (((-26486941:ℚ)/(500000000)), ((51888049:ℚ)/(1000000000))) else if n = 45 then (((-50959337:ℚ)/(1000000000)), ((3268241:ℚ)/(62500000))) else if n = 46 then (((-49010513:ℚ)/(1000000000)), ((1644877:ℚ)/(31250000))) else if n = 47 then (((-23562453:ℚ)/(500000000)), ((52925509:ℚ)/(1000000000))) else if n = 48 then (((-45300097:ℚ)/(1000000000)), ((10632923:ℚ)/(200000000))) else if n = 49 then (((-10883441:ℚ)/(250000000)), ((53357417:ℚ)/(1000000000))) else if n = 50 then (((-130699:ℚ)/(3125000)), ((26753799:ℚ)/(500000000))) else if n = 51 then (((-40167701:ℚ)/(1000000000)), ((10723707:ℚ)/(200000000))) else if n = 52 then (((-19281887:ℚ)/(500000000)), ((53693321:ℚ)/(1000000000))) else if n = 53 then (((-2313121:ℚ)/(62500000)), ((53734801:ℚ)/(1000000000))) else if n = 54 then (((-35504297:ℚ)/(1000000000)), ((26872787:ℚ)/(500000000))) else if n = 55 then (((-6809011:ℚ)/(200000000)), ((53728041:ℚ)/(1000000000))) else if n = 56 then (((-407881:ℚ)/(12500000)), ((5368441:ℚ)/(100000000))) else if n = 57 then (((-15629457:ℚ)/(500000000)), ((5361671:ℚ)/(100000000))) else if n = 58 then (((-1197151:ℚ)/(40000000)), ((53526817:ℚ)/(1000000000))) else if n = 59 then (((-28638547:ℚ)/(1000000000)), ((53416457:ℚ)/(1000000000))) else if n = 60 then (((-1095471:ℚ)/(40000000)), ((5328723:ℚ)/(100000000))) else if n = 61 then (((-3271509:ℚ)/(125000000)), ((415161:ℚ)/(7812500))) else if n = 62 then (((-24993101:ℚ)/(1000000000)), ((1324449:ℚ)/(25000000))) else if n = 63 then (((-23848593:ℚ)/(1000000000)), ((10560109:ℚ)/(200000000))) else if n = 64 then (((-22737323:ℚ)/(1000000000)), ((26304769:ℚ)/(500000000))) else  (0,0)) n else if i = 2 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((42904573:ℚ)/(100000000)), ((-374338647:ℚ)/(1000000000))) else if n = 3 then (((172130401:ℚ)/(1000000000)), ((-371654373:ℚ)/(1000000000))) else if n = 4 then (((43950829:ℚ)/(1000000000)), ((-160608457:ℚ)/(500000000))) else if n = 5 then (((-5129311:ℚ)/(200000000)), ((-8413471:ℚ)/(31250000))) else if n = 6 then (((-16318199:ℚ)/(250000000)), ((-223891861:ℚ)/(1000000000))) else if n = 7 then (((-88239761:ℚ)/(1000000000)), ((-185877071:ℚ)/(1000000000))) else if n = 8 then (((-5069351:ℚ)/(50000000)), ((-77134647:ℚ)/(500000000))) else if n = 9 then (((-10849813:ℚ)/(100000000)), ((-127946081:ℚ)/(1000000000))) else if n = 10 then (((-4471487:ℚ)/(40000000)), ((-52955991:ℚ)/(500000000))) else if n = 11 then (((-56303877:ℚ)/(500000000)), ((-21838529:ℚ)/(250000000))) else if n = 12 then (((-6988527:ℚ)/(62500000)), ((-14325149:ℚ)/(200000000))) else if n = 13 then (((-54985181:ℚ)/(500000000)), ((-5821549:ℚ)/(100000000))) else if n = 14 then (((-53719951:ℚ)/(500000000)), ((-5839779:ℚ)/(125000000))) else if n = 15 then (((-104475491:ℚ)/(1000000000)), ((-7362243:ℚ)/(200000000))) else if n = 16 then (((-101248663:ℚ)/(1000000000)), ((-28235513:ℚ)/(1000000000))) else if n = 17 then (((-97877989:ℚ)/(1000000000)), ((-2078183:ℚ)/(100000000))) else if n = 18 then (((-18889171:ℚ)/(200000000)), ((-7139841:ℚ)/(500000000))) else if n = 19 then (((-45504777:ℚ)/(500000000)), ((-4294603:ℚ)/(500000000))) else if n = 20 then (((-8760879:ℚ)/(100000000)), ((-3594829:ℚ)/(1000000000))) else if n = 21 then (((-84270801:ℚ)/(1000000000)), ((399797:ℚ)/(500000000))) else if n = 22 then (((-40506963:ℚ)/(500000000)), ((2337261:ℚ)/(500000000))) else if n = 23 then (((-77850103:ℚ)/(1000000000)), ((1619541:ℚ)/(200000000))) else if n = 24 then (((-74786673:ℚ)/(1000000000)), ((5563247:ℚ)/(500000000))) else if n = 25 then (((-71827649:ℚ)/(1000000000)), ((13809699:ℚ)/(1000000000))) else if n = 26 then (((-8621831:ℚ)/(125000000)), ((16189053:ℚ)/(1000000000))) else if n = 27 then (((-66227569:ℚ)/(1000000000)), ((4575099:ℚ)/(250000000))) else if n = 28 then (((-12717019:ℚ)/(200000000)), ((4034931:ℚ)/(200000000))) else if n = 29 then (((-30522521:ℚ)/(500000000)), ((10919303:ℚ)/(500000000))) else if n = 30 then (((-14651161:ℚ)/(250000000)), ((11657763:ℚ)/(500000000))) else if n = 31 then (((-56260751:ℚ)/(1000000000)), ((24625723:ℚ)/(1000000000))) else if n = 32 then (((-54009969:ℚ)/(1000000000)), ((25786969:ℚ)/(1000000000))) else if n = 33 then (((-2073951:ℚ)/(40000000)), ((26814871:ℚ)/(1000000000))) else if n = 34 then (((-24886797:ℚ)/(500000000)), ((2772317:ℚ)/(100000000))) else if n = 35 then (((-5972607:ℚ)/(125000000)), ((28524001:ℚ)/(1000000000))) else if n = 36 then (((-45867043:ℚ)/(1000000000)), ((5845621:ℚ)/(200000000))) else if n = 37 then (((-44028721:ℚ)/(1000000000)), ((932657:ℚ)/(31250000))) else if n = 38 then (((-42262549:ℚ)/(1000000000)), ((759581:ℚ)/(25000000))) else if n = 39 then (((-40565299:ℚ)/(1000000000)), ((30850319:ℚ)/(1000000000))) else if n = 40 then (((-38933873:ℚ)/(1000000000)), ((31253021:ℚ)/(1000000000))) else if n = 41 then (((-37365297:ℚ)/(1000000000)), ((31597401:ℚ)/(1000000000))) else if n = 42 then (((-17928361:ℚ)/(500000000)), ((31888891:ℚ)/(1000000000))) else if n = 43 then (((-4300679:ℚ)/(125000000)), ((32132371:ℚ)/(1000000000))) else if n = 44 then (((-8252209:ℚ)/(250000000)), ((16166119:ℚ)/(500000000))) else if n = 45 then (((-7916117:ℚ)/(250000000)), ((32492453:ℚ)/(1000000000))) else if n = 46 then (((-15184991:ℚ)/(500000000)), ((32616599:ℚ)/(1000000000))) else if n = 47 then (((-5824629:ℚ)/(200000000)), ((4088489:ℚ)/(125000000))) else if n = 48 then (((-27921837:ℚ)/(1000000000)), ((2048083:ℚ)/(62500000))) else if n = 49 then (((-26764043:ℚ)/(1000000000)), ((32803507:ℚ)/(1000000000))) else if n = 50 then (((-25647851:ℚ)/(1000000000)), ((32812869:ℚ)/(1000000000))) else if n = 51 then (((-4914289:ℚ)/(200000000)), ((32799609:ℚ)/(1000000000))) else if n = 52 then (((-23533099:ℚ)/(1000000000)), ((8191433:ℚ)/(250000000))) else if n = 53 then (((-901247:ℚ)/(40000000)), ((32713059:ℚ)/(1000000000))) else if n = 54 then (((-21564119:ℚ)/(1000000000)), ((32643257:ℚ)/(1000000000))) else if n = 55 then (((-412609:ℚ)/(20000000)), ((32557847:ℚ)/(1000000000))) else if n = 56 then (((-154131:ℚ)/(7812500)), ((32458219:ℚ)/(1000000000))) else if n = 57 then (((-3771547:ℚ)/(200000000)), ((8086411:ℚ)/(250000000))) else if n = 58 then (((-18016087:ℚ)/(1000000000)), ((3222129:ℚ)/(100000000))) else if n = 59 then (((-2150327:ℚ)/(125000000)), ((16043111:ℚ)/(500000000))) else if n = 60 then (((-1026011:ℚ)/(62500000)), ((31941421:ℚ)/(1000000000))) else if n = 61 then (((-7827839:ℚ)/(500000000)), ((31787787:ℚ)/(1000000000))) else if n = 62 then (((-14920081:ℚ)/(1000000000)), ((15813073:ℚ)/(500000000))) else if n = 63 then (((-14208401:ℚ)/(1000000000)), ((3932157:ℚ)/(125000000))) else if n = 64 then (((-6759847:ℚ)/(500000000)), ((31281819:ℚ)/(1000000000))) else  (0,0)) n else if i = 3 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((393436669:ℚ)/(1000000000)), ((-42908757:ℚ)/(125000000))) else if n = 3 then (((150043577:ℚ)/(1000000000)), ((-20247859:ℚ)/(62500000))) else if n = 4 then (((2309881:ℚ)/(62500000)), ((-54022029:ℚ)/(200000000))) else if n = 5 then (((-2097287:ℚ)/(100000000)), ((-110083933:ℚ)/(500000000))) else if n = 6 then (((-52175109:ℚ)/(1000000000)), ((-5592673:ℚ)/(31250000))) else if n = 7 then (((-69187411:ℚ)/(1000000000)), ((-145743291:ℚ)/(1000000000))) else if n = 8 then (((-39090041:ℚ)/(500000000)), ((-29739473:ℚ)/(250000000))) else if n = 9 then (((-329763:ℚ)/(4000000)), ((-24304499:ℚ)/(250000000))) else if n = 10 then (((-41914277:ℚ)/(500000000)), ((-79422783:ℚ)/(1000000000))) else if n = 11 then (((-5215239:ℚ)/(62500000)), ((-64730551:ℚ)/(1000000000))) else if n = 12 then (((-5122571:ℚ)/(62500000)), ((-1640671:ℚ)/(31250000))) else if n = 13 then (((-15961097:ℚ)/(200000000)), ((-21123489:ℚ)/(500000000))) else if n = 14 then (((-386251:ℚ)/(5000000)), ((-16795401:ℚ)/(500000000))) else if n = 15 then (((-37236857:ℚ)/(500000000)), ((-13120149:ℚ)/(500000000))) else if n = 16 then (((-71593617:ℚ)/(1000000000)), ((-4991381:ℚ)/(250000000))) else if n = 17 then (((-34343847:ℚ)/(500000000)), ((-455751:ℚ)/(31250000))) else if n = 18 then (((-32903633:ℚ)/(500000000)), ((-9949689:ℚ)/(1000000000))) else if n = 19 then (((-3149291:ℚ)/(50000000)), ((-5944413:ℚ)/(1000000000))) else if n = 20 then (((-60244713:ℚ)/(1000000000)), ((-494401:ℚ)/(200000000))) else if n = 21 then (((-28798491:ℚ)/(500000000)), ((546503:ℚ)/(1000000000))) else if n = 22 then (((-27524969:ℚ)/(500000000)), ((1588197:ℚ)/(500000000))) else if n = 23 then (((-52606961:ℚ)/(1000000000)), ((2735999:ℚ)/(500000000))) else if n = 24 then (((-25134359:ℚ)/(500000000)), ((3739401:ℚ)/(500000000))) else if n = 25 then (((-12008511:ℚ)/(250000000)), ((9235103:ℚ)/(1000000000))) else if n = 26 then (((-22950271:ℚ)/(500000000)), ((2693331:ℚ)/(250000000))) else if n = 27 then (((-21932511:ℚ)/(500000000)), ((2424209:ℚ)/(200000000))) else if n = 28 then (((-41923793:ℚ)/(1000000000)), ((13301829:ℚ)/(1000000000))) else if n = 29 then (((-5009111:ℚ)/(125000000)), ((14335907:ℚ)/(1000000000))) else if n = 30 then (((-38308211:ℚ)/(1000000000)), ((7620353:ℚ)/(500000000))) else if n = 31 then (((-2289103:ℚ)/(62500000)), ((160313:ℚ)/(10000000))) else if n = 32 then (((-35021133:ℚ)/(1000000000)), ((16720781:ℚ)/(1000000000))) else if n = 33 then (((-2093169:ℚ)/(62500000)), ((17320541:ℚ)/(1000000000))) else if n = 34 then (((-32030531:ℚ)/(1000000000)), ((17840541:ℚ)/(1000000000))) else if n = 35 then (((-15318471:ℚ)/(500000000)), ((18289503:ℚ)/(1000000000))) else if n = 36 then (((-457913:ℚ)/(15625000)), ((2334387:ℚ)/(125000000))) else if n = 37 then (((-14017833:ℚ)/(500000000)), ((9502037:ℚ)/(500000000))) else if n = 38 then (((-670537:ℚ)/(25000000)), ((19282403:ℚ)/(1000000000))) else if n = 39 then (((-5132177:ℚ)/(200000000)), ((121971:ℚ)/(6250000))) else if n = 40 then (((-24551053:ℚ)/(1000000000)), ((3941527:ℚ)/(200000000))) else if n = 41 then (((-23489321:ℚ)/(1000000000)), ((19863391:ℚ)/(1000000000))) else if n = 42 then (((-898927:ℚ)/(40000000)), ((19986339:ℚ)/(1000000000))) else if n = 43 then (((-2687531:ℚ)/(125000000)), ((1254987:ℚ)/(62500000))) else if n = 44 then (((-2571039:ℚ)/(125000000)), ((20146711:ℚ)/(1000000000))) else if n = 45 then (((-19675267:ℚ)/(1000000000)), ((20189749:ℚ)/(1000000000))) else if n = 46 then (((-18819141:ℚ)/(1000000000)), ((4042257:ℚ)/(200000000))) else if n = 47 then (((-8999037:ℚ)/(500000000)), ((1263341:ℚ)/(62500000))) else if n = 48 then (((-3442063:ℚ)/(200000000)), ((10099093:ℚ)/(500000000))) else if n = 49 then (((-2056777:ℚ)/(125000000)), ((2520901:ℚ)/(125000000))) else if n = 50 then (((-7864113:ℚ)/(500000000)), ((20122083:ℚ)/(1000000000))) else if n = 51 then (((-93943:ℚ)/(6250000)), ((10032113:ℚ)/(500000000))) else if n = 52 then (((-14360803:ℚ)/(1000000000)), ((1999491:ℚ)/(100000000))) else if n = 53 then (((-3429173:ℚ)/(250000000)), ((4978823:ℚ)/(250000000))) else if n = 54 then (((-6548661:ℚ)/(500000000)), ((9913209:ℚ)/(500000000))) else if n = 55 then (((-390673:ℚ)/(31250000)), ((493231:ℚ)/(25000000))) else if n = 56 then (((-11928243:ℚ)/(1000000000)), ((2453077:ℚ)/(125000000))) else if n = 57 then (((-11376409:ℚ)/(1000000000)), ((19513333:ℚ)/(1000000000))) else if n = 58 then (((-542253:ℚ)/(50000000)), ((193961:ℚ)/(10000000))) else if n = 59 then (((-413331:ℚ)/(40000000)), ((9636783:ℚ)/(500000000))) else if n = 60 then (((-9840181:ℚ)/(1000000000)), ((19146321:ℚ)/(1000000000))) else if n = 61 then (((-4682477:ℚ)/(500000000)), ((190149:ℚ)/(10000000))) else if n = 62 then (((-2226703:ℚ)/(250000000)), ((4719949:ℚ)/(250000000))) else if n = 63 then (((-8465013:ℚ)/(1000000000)), ((9370727:ℚ)/(500000000))) else if n = 64 then (((-8038857:ℚ)/(1000000000)), ((465007:ℚ)/(25000000))) else  (0,0)) n else if i = 4 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((97606529:ℚ)/(200000000)), ((-234694403:ℚ)/(500000000))) else if n = 3 then (((188288781:ℚ)/(1000000000)), ((-252541571:ℚ)/(500000000))) else if n = 4 then (((2231253:ℚ)/(125000000)), ((-45815427:ℚ)/(100000000))) else if n = 5 then (((-20842019:ℚ)/(250000000)), ((-98932661:ℚ)/(250000000))) else if n = 6 then (((-72594669:ℚ)/(500000000)), ((-13395113:ℚ)/(40000000))) else if n = 7 then (((-183255323:ℚ)/(1000000000)), ((-280052591:ℚ)/(1000000000))) else if n = 8 then (((-206341161:ℚ)/(1000000000)), ((-231972923:ℚ)/(1000000000))) else if n = 9 then (((-219656383:ℚ)/(1000000000)), ((-95101529:ℚ)/(500000000))) else if n = 10 then (((-226437947:ℚ)/(1000000000)), ((-153997483:ℚ)/(1000000000))) else if n = 11 then (((-114386171:ℚ)/(500000000)), ((-122588757:ℚ)/(1000000000))) else if n = 12 then (((-114022559:ℚ)/(500000000)), ((-47640551:ℚ)/(500000000))) else if n = 13 then (((-112599493:ℚ)/(500000000)), ((-35736711:ℚ)/(500000000))) else if n = 14 then (((-110444101:ℚ)/(500000000)), ((-50656829:ℚ)/(1000000000))) else if n = 15 then (((-10778711:ℚ)/(50000000)), ((-648077:ℚ)/(20000000))) else if n = 16 then (((-104793393:ℚ)/(500000000)), ((-2044517:ℚ)/(125000000))) else if n = 17 then (((-101581957:ℚ)/(500000000)), ((-553231:ℚ)/(250000000))) else if n = 18 then (((-98239371:ℚ)/(500000000)), ((10278943:ℚ)/(1000000000))) else if n = 19 then (((-94828907:ℚ)/(500000000)), ((21333333:ℚ)/(1000000000))) else if n = 20 then (((-45698467:ℚ)/(250000000)), ((15565821:ℚ)/(500000000))) else if n = 21 then (((-7038193:ℚ)/(40000000)), ((19914211:ℚ)/(500000000))) else if n = 22 then (((-84595109:ℚ)/(500000000)), ((380447:ℚ)/(8000000))) else if n = 23 then (((-162535887:ℚ)/(1000000000)), ((54427591:ℚ)/(1000000000))) else if n = 24 then (((-31203479:ℚ)/(200000000)), ((60541557:ℚ)/(1000000000))) else if n = 25 then (((-37413139:ℚ)/(250000000)), ((65982617:ℚ)/(1000000000))) else if n = 26 then (((-143453333:ℚ)/(1000000000)), ((3541227:ℚ)/(50000000))) else if n = 27 then (((-137427239:ℚ)/(1000000000)), ((37565827:ℚ)/(500000000))) else if n = 28 then (((-8223653:ℚ)/(62500000)), ((2467509:ℚ)/(31250000))) else if n = 29 then (((-125908569:ℚ)/(1000000000)), ((41179943:ℚ)/(500000000))) else if n = 30 then (((-60208653:ℚ)/(500000000)), ((42687007:ℚ)/(500000000))) else if n = 31 then (((-57551461:ℚ)/(500000000)), ((88041157:ℚ)/(1000000000))) else if n = 32 then (((-109962621:ℚ)/(1000000000)), ((9039539:ℚ)/(100000000))) else if n = 33 then (((-52496409:ℚ)/(500000000)), ((5779187:ℚ)/(62500000))) else if n = 34 then (((-100189377:ℚ)/(1000000000)), ((94282919:ℚ)/(1000000000))) else if n = 35 then (((-95547781:ℚ)/(1000000000)), ((95867221:ℚ)/(1000000000))) else if n = 36 then (((-91063249:ℚ)/(1000000000)), ((97241413:ℚ)/(1000000000))) else if n = 37 then (((-21682713:ℚ)/(250000000)), ((98424781:ℚ)/(1000000000))) else if n = 38 then (((-10318201:ℚ)/(125000000)), ((19886929:ℚ)/(200000000))) else if n = 39 then (((-15700499:ℚ)/(200000000)), ((100286601:ℚ)/(1000000000))) else if n = 40 then (((-74596559:ℚ)/(1000000000)), ((100994687:ℚ)/(1000000000))) else if n = 41 then (((-70822893:ℚ)/(1000000000)), ((101571601:ℚ)/(1000000000))) else if n = 42 then (((-16794177:ℚ)/(250000000)), ((51014413:ℚ)/(500000000))) else if n = 43 then (((-63653317:ℚ)/(1000000000)), ((102376761:ℚ)/(1000000000))) else if n = 44 then (((-60248173:ℚ)/(1000000000)), ((51312423:ℚ)/(500000000))) else if n = 45 then (((-5695687:ℚ)/(100000000)), ((102781659:ℚ)/(1000000000))) else if n = 46 then (((-1680473:ℚ)/(31250000)), ((102855001:ℚ)/(1000000000))) else if n = 47 then (((-25349429:ℚ)/(500000000)), ((102851989:ℚ)/(1000000000))) else if n = 48 then (((-5965509:ℚ)/(125000000)), ((25694777:ℚ)/(250000000))) else if n = 49 then (((-44846959:ℚ)/(1000000000)), ((20528457:ℚ)/(200000000))) else if n = 50 then (((-42063847:ℚ)/(1000000000)), ((102446941:ℚ)/(1000000000))) else if n = 51 then (((-7874243:ℚ)/(200000000)), ((20439607:ℚ)/(200000000))) else if n = 52 then (((-18382839:ℚ)/(500000000)), ((101900111:ℚ)/(1000000000))) else if n = 53 then (((-3424399:ℚ)/(100000000)), ((101557337:ℚ)/(1000000000))) else if n = 54 then (((-15901517:ℚ)/(500000000)), ((101173541:ℚ)/(1000000000))) else if n = 55 then (((-29439831:ℚ)/(1000000000)), ((20150449:ℚ)/(200000000))) else if n = 56 then (((-5430303:ℚ)/(200000000)), ((50148341:ℚ)/(500000000))) else if n = 57 then (((-12467673:ℚ)/(500000000)), ((3992393:ℚ)/(40000000))) else if n = 58 then (((-5697173:ℚ)/(250000000)), ((4964721:ℚ)/(50000000))) else if n = 59 then (((-258863:ℚ)/(12500000)), ((98752991:ℚ)/(1000000000))) else if n = 60 then (((-9346989:ℚ)/(500000000)), ((24546969:ℚ)/(250000000))) else if n = 61 then (((-4185297:ℚ)/(250000000)), ((48800609:ℚ)/(500000000))) else if n = 62 then (((-742423:ℚ)/(50000000)), ((96995013:ℚ)/(1000000000))) else if n = 63 then (((-13013663:ℚ)/(1000000000)), ((96371091:ℚ)/(1000000000))) else if n = 64 then (((-702173:ℚ)/(62500000)), ((23932789:ℚ)/(250000000))) else  (0,0)) n else if i = 5 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((27970493:ℚ)/(62500000)), ((-53803929:ℚ)/(125000000))) else if n = 3 then (((32825721:ℚ)/(200000000)), ((-440273673:ℚ)/(1000000000))) else if n = 4 then (((7505009:ℚ)/(500000000)), ((-192630139:ℚ)/(500000000))) else if n = 5 then (((-4260971:ℚ)/(62500000)), ((-8090371:ℚ)/(25000000))) else if n = 6 then (((-116055527:ℚ)/(1000000000)), ((-66920239:ℚ)/(250000000))) else if n = 7 then (((-143687617:ℚ)/(1000000000)), ((-219584831:ℚ)/(1000000000))) else if n = 8 then (((-159110787:ℚ)/(1000000000)), ((-44718893:ℚ)/(250000000))) else if n = 9 then (((-166902761:ℚ)/(1000000000)), ((-2258173:ℚ)/(15625000))) else if n = 10 then (((-169804509:ℚ)/(1000000000)), ((-3608807:ℚ)/(31250000))) else if n = 11 then (((-169523311:ℚ)/(1000000000)), ((-22709969:ℚ)/(250000000))) else if n = 12 then (((-83578221:ℚ)/(500000000)), ((-13968157:ℚ)/(200000000))) else if n = 13 then (((-163426891:ℚ)/(1000000000)), ((-51868257:ℚ)/(1000000000))) else if n = 14 then (((-39705121:ℚ)/(250000000)), ((-36422687:ℚ)/(1000000000))) else if n = 15 then (((-153668703:ℚ)/(1000000000)), ((-23098573:ℚ)/(1000000000))) else if n = 16 then (((-74100119:ℚ)/(500000000)), ((-11565537:ℚ)/(1000000000))) else if n = 17 then (((-142574041:ℚ)/(1000000000)), ((-1552959:ℚ)/(1000000000))) else if n = 18 then (((-136900963:ℚ)/(1000000000)), ((895261:ℚ)/(125000000))) else if n = 19 then (((-131258227:ℚ)/(1000000000)), ((2952871:ℚ)/(200000000))) else if n = 20 then (((-125699303:ℚ)/(1000000000)), ((2675983:ℚ)/(125000000))) else if n = 21 then (((-30065177:ℚ)/(250000000)), ((27221727:ℚ)/(1000000000))) else if n = 22 then (((-114966793:ℚ)/(1000000000)), ((32314791:ℚ)/(1000000000))) else if n = 23 then (((-10983311:ℚ)/(100000000)), ((18389637:ℚ)/(500000000))) else if n = 24 then (((-52434439:ℚ)/(500000000)), ((20346849:ℚ)/(500000000))) else if n = 25 then (((-100078697:ℚ)/(1000000000)), ((44125237:ℚ)/(1000000000))) else if n = 26 then (((-19092771:ℚ)/(200000000)), ((5891449:ℚ)/(125000000))) else if n = 27 then (((-18204651:ℚ)/(200000000)), ((49762537:ℚ)/(1000000000))) else if n = 28 then (((-86754101:ℚ)/(1000000000)), ((6507647:ℚ)/(125000000))) else if n = 29 then (((-82652413:ℚ)/(1000000000)), ((27032487:ℚ)/(500000000))) else if n = 30 then (((-78713413:ℚ)/(1000000000)), ((55806599:ℚ)/(1000000000))) else if n = 31 then (((-74931797:ℚ)/(1000000000)), ((57314633:ℚ)/(1000000000))) else if n = 32 then (((-35650969:ℚ)/(500000000)), ((58614157:ℚ)/(1000000000))) else if n = 33 then (((-33909029:ℚ)/(500000000)), ((29863623:ℚ)/(500000000))) else if n = 34 then (((-8059291:ℚ)/(125000000)), ((485387:ℚ)/(8000000))) else if n = 35 then (((-61264953:ℚ)/(1000000000)), ((3841861:ℚ)/(62500000))) else if n = 36 then (((-29092117:ℚ)/(500000000)), ((62131729:ℚ)/(1000000000))) else if n = 37 then (((-11045323:ℚ)/(200000000)), ((3133641:ℚ)/(50000000))) else if n = 38 then (((-52386697:ℚ)/(1000000000)), ((15776287:ℚ)/(250000000))) else if n = 39 then (((-12414819:ℚ)/(250000000)), ((63439511:ℚ)/(1000000000))) else if n = 40 then (((-23519673:ℚ)/(500000000)), ((63685569:ℚ)/(1000000000))) else if n = 41 then (((-8904421:ℚ)/(200000000)), ((31925987:ℚ)/(500000000))) else if n = 42 then (((-42102953:ℚ)/(1000000000)), ((31973247:ℚ)/(500000000))) else if n = 43 then (((-39777503:ℚ)/(1000000000)), ((63976111:ℚ)/(1000000000))) else if n = 44 then (((-938539:ℚ)/(25000000)), ((63947111:ℚ)/(1000000000))) else if n = 45 then (((-1769557:ℚ)/(50000000)), ((3991573:ℚ)/(62500000))) else if n = 46 then (((-833061:ℚ)/(25000000)), ((15933849:ℚ)/(250000000))) else if n = 47 then (((-7832961:ℚ)/(250000000)), ((31781213:ℚ)/(500000000))) else if n = 48 then (((-14707957:ℚ)/(500000000)), ((63350447:ℚ)/(1000000000))) else if n = 49 then (((-1723211:ℚ)/(62500000)), ((63103261:ℚ)/(1000000000))) else if n = 50 then (((-25795131:ℚ)/(1000000000)), ((7853039:ℚ)/(125000000))) else if n = 51 then (((-24084217:ℚ)/(1000000000)), ((15629183:ℚ)/(250000000))) else if n = 52 then (((-2804479:ℚ)/(125000000)), ((7772921:ℚ)/(125000000))) else if n = 53 then (((-20847301:ℚ)/(1000000000)), ((61826809:ℚ)/(1000000000))) else if n = 54 then (((-150907:ℚ)/(7812500)), ((30724707:ℚ)/(500000000))) else if n = 55 then (((-17839799:ℚ)/(1000000000)), ((12210667:ℚ)/(200000000))) else if n = 56 then (((-16416121:ℚ)/(1000000000)), ((3032027:ℚ)/(50000000))) else if n = 57 then (((-47009:ℚ)/(3125000)), ((12042563:ℚ)/(200000000))) else if n = 58 then (((-13718003:ℚ)/(1000000000)), ((59771801:ℚ)/(1000000000))) else if n = 59 then (((-2487903:ℚ)/(200000000)), ((3707437:ℚ)/(62500000))) else if n = 60 then (((-560277:ℚ)/(50000000)), ((58855757:ℚ)/(1000000000))) else if n = 61 then (((-10014287:ℚ)/(1000000000)), ((1167667:ℚ)/(20000000))) else if n = 62 then (((-1772811:ℚ)/(200000000)), ((57902917:ℚ)/(1000000000))) else if n = 63 then (((-7753219:ℚ)/(1000000000)), ((14353877:ℚ)/(250000000))) else if n = 64 then (((-3340117:ℚ)/(500000000)), ((11384417:ℚ)/(200000000))) else  (0,0)) n else if i = 6 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((410384891:ℚ)/(1000000000)), ((-394707371:ℚ)/(1000000000))) else if n = 3 then (((71534273:ℚ)/(500000000)), ((-383780197:ℚ)/(1000000000))) else if n = 4 then (((3155467:ℚ)/(250000000)), ((-161981993:ℚ)/(500000000))) else if n = 5 then (((-6968949:ℚ)/(125000000)), ((-516877:ℚ)/(1953125))) else if n = 6 then (((-5797983:ℚ)/(62500000)), ((-106983939:ℚ)/(500000000))) else if n = 7 then (((-56331599:ℚ)/(500000000)), ((-86086507:ℚ)/(500000000))) else if n = 8 then (((-122691191:ℚ)/(1000000000)), ((-5517277:ℚ)/(40000000))) else if n = 9 then (((-63409337:ℚ)/(500000000)), ((-109813787:ℚ)/(1000000000))) else if n = 10 then (((-63667707:ℚ)/(500000000)), ((-5412447:ℚ)/(62500000))) else if n = 11 then (((-25123801:ℚ)/(200000000)), ((-8414193:ℚ)/(125000000))) else if n = 12 then (((-122525213:ℚ)/(1000000000)), ((-51193097:ℚ)/(1000000000))) else if n = 13 then (((-59299441:ℚ)/(500000000)), ((-37640793:ℚ)/(1000000000))) else if n = 14 then (((-14274159:ℚ)/(125000000)), ((-26188219:ℚ)/(1000000000))) else if n = 15 then (((-54770161:ℚ)/(500000000)), ((-1029091:ℚ)/(62500000))) else if n = 16 then (((-104793393:ℚ)/(1000000000)), ((-8178069:ℚ)/(1000000000))) else if n = 17 then (((-4002159:ℚ)/(40000000)), ((-544909:ℚ)/(500000000))) else if n = 18 then (((-95388811:ℚ)/(1000000000)), ((623793:ℚ)/(125000000))) else if n = 19 then (((-90841091:ℚ)/(1000000000)), ((1277263:ℚ)/(125000000))) else if n = 20 then (((-43218941:ℚ)/(500000000)), ((3680311:ℚ)/(250000000))) else if n = 21 then (((-82195181:ℚ)/(1000000000)), ((18605367:ℚ)/(1000000000))) else if n = 22 then (((-1953033:ℚ)/(25000000)), ((1372393:ℚ)/(62500000))) else if n = 23 then (((-37109689:ℚ)/(500000000)), ((6213369:ℚ)/(250000000))) else if n = 24 then (((-35244407:ℚ)/(500000000)), ((13676367:ℚ)/(500000000))) else if n = 25 then (((-66926659:ℚ)/(1000000000)), ((1180333:ℚ)/(40000000))) else if n = 26 then (((-6352831:ℚ)/(100000000)), ((31364647:ℚ)/(1000000000))) else if n = 27 then (((-3014407:ℚ)/(50000000)), ((32959607:ℚ)/(1000000000))) else if n = 28 then (((-57199897:ℚ)/(1000000000)), ((6865137:ℚ)/(200000000))) else if n = 29 then (((-27128501:ℚ)/(500000000)), ((8872709:ℚ)/(250000000))) else if n = 30 then (((-51452749:ℚ)/(1000000000)), ((36479207:ℚ)/(1000000000))) else if n = 31 then (((-24390233:ℚ)/(500000000)), ((9327931:ℚ)/(250000000))) else if n = 32 then (((-46233587:ℚ)/(1000000000)), ((38006579:ℚ)/(1000000000))) else if n = 33 then (((-10951437:ℚ)/(250000000)), ((602807:ℚ)/(15625000))) else if n = 34 then (((-8298163:ℚ)/(200000000)), ((39044807:ℚ)/(1000000000))) else if n = 35 then (((-7856581:ℚ)/(200000000)), ((39414237:ℚ)/(1000000000))) else if n = 36 then (((-7435283:ℚ)/(200000000)), ((39698641:ℚ)/(1000000000))) else if n = 37 then (((-17583009:ℚ)/(500000000)), ((7981491:ℚ)/(200000000))) else if n = 38 then (((-33246663:ℚ)/(1000000000)), ((8009803:ℚ)/(200000000))) else if n = 39 then (((-7853393:ℚ)/(250000000)), ((20065351:ℚ)/(500000000))) else if n = 40 then (((-7415557:ℚ)/(250000000)), ((40159059:ℚ)/(1000000000))) else if n = 41 then (((-3498547:ℚ)/(125000000)), ((313593:ℚ)/(7812500))) else if n = 42 then (((-13193997:ℚ)/(500000000)), ((20039209:ℚ)/(500000000))) else if n = 43 then (((-12428649:ℚ)/(500000000)), ((2498701:ℚ)/(62500000))) else if n = 44 then (((-23392721:ℚ)/(1000000000)), ((39846423:ℚ)/(1000000000))) else if n = 45 then (((-21990899:ℚ)/(1000000000)), ((3968373:ℚ)/(100000000))) else if n = 46 then (((-2064867:ℚ)/(100000000)), ((987361:ℚ)/(25000000))) else if n = 47 then (((-19363049:ℚ)/(1000000000)), ((19640757:ℚ)/(500000000))) else if n = 48 then (((-9065613:ℚ)/(500000000)), ((610119:ℚ)/(15625000))) else if n = 49 then (((-16950557:ℚ)/(1000000000)), ((19397569:ℚ)/(500000000))) else if n = 50 then (((-15818543:ℚ)/(1000000000)), ((9631557:ℚ)/(250000000))) else if n = 51 then (((-7366417:ℚ)/(500000000)), ((38242829:ℚ)/(1000000000))) else if n = 52 then (((-13691207:ℚ)/(1000000000)), ((37946683:ℚ)/(1000000000))) else if n = 53 then (((-12691571:ℚ)/(1000000000)), ((37639369:ℚ)/(1000000000))) else if n = 54 then (((-11731947:ℚ)/(1000000000)), ((3732231:ℚ)/(100000000))) else if n = 55 then (((-10810473:ℚ)/(1000000000)), ((4624599:ℚ)/(125000000))) else if n = 56 then (((-9925377:ℚ)/(1000000000)), ((1466559:ℚ)/(40000000))) else if n = 57 then (((-9075001:ℚ)/(1000000000)), ((2270307:ℚ)/(62500000))) else if n = 58 then (((-8257763:ℚ)/(1000000000)), ((4497569:ℚ)/(125000000))) else if n = 59 then (((-3736087:ℚ)/(500000000)), ((17815879:ℚ)/(500000000))) else if n = 60 then (((-6716823:ℚ)/(1000000000)), ((35279307:ℚ)/(1000000000))) else if n = 61 then (((-5990373:ℚ)/(1000000000)), ((272843:ℚ)/(7812500))) else if n = 62 then (((-1322889:ℚ)/(250000000)), ((34566187:ℚ)/(1000000000))) else if n = 63 then (((-577397:ℚ)/(125000000)), ((2137921:ℚ)/(62500000))) else if n = 64 then (((-3972091:ℚ)/(1000000000)), ((16923037:ℚ)/(500000000))) else  (0,0)) n else if i = 7 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((75264921:ℚ)/(200000000)), ((-1447793:ℚ)/(4000000))) else if n = 3 then (((124710783:ℚ)/(1000000000)), ((-334535651:ℚ)/(1000000000))) else if n = 4 then (((10613681:ℚ)/(1000000000)), ((-68105039:ℚ)/(250000000))) else if n = 5 then (((-22795861:ℚ)/(500000000)), ((-216414289:ℚ)/(1000000000))) else if n = 6 then (((-926911:ℚ)/(12500000)), ((-171032901:ℚ)/(1000000000))) else if n = 7 then (((-44168723:ℚ)/(500000000)), ((-2699963:ℚ)/(20000000))) else if n = 8 then (((-94607841:ℚ)/(1000000000)), ((-26590013:ℚ)/(250000000))) else if n = 9 then (((-96361353:ℚ)/(1000000000)), ((-83440429:ℚ)/(1000000000))) else if n = 10 then (((-95488093:ℚ)/(1000000000)), ((-64940203:ℚ)/(1000000000))) else if n = 11 then (((-93085333:ℚ)/(1000000000)), ((-49880223:ℚ)/(1000000000))) else if n = 12 then (((-89810643:ℚ)/(1000000000)), ((-37524401:ℚ)/(1000000000))) else if n = 13 then (((-6724:ℚ)/(78125)), ((-27315919:ℚ)/(1000000000))) else if n = 14 then (((-82105927:ℚ)/(1000000000)), ((-18829553:ℚ)/(1000000000))) else if n = 15 then (((-78084099:ℚ)/(1000000000)), ((-1467143:ℚ)/(125000000))) else if n = 16 then (((-1852503:ℚ)/(25000000)), ((-5782769:ℚ)/(1000000000))) else if n = 17 then (((-7021473:ℚ)/(100000000)), ((-239:ℚ)/(312500))) else if n = 18 then (((-66464291:ℚ)/(1000000000)), ((3477133:ℚ)/(1000000000))) else if n = 19 then (((-62869229:ℚ)/(1000000000)), ((883967:ℚ)/(125000000))) else if n = 20 then (((-59439533:ℚ)/(1000000000)), ((5061577:ℚ)/(500000000))) else if n = 21 then (((-56178347:ℚ)/(1000000000)), ((6358151:ℚ)/(500000000))) else if n = 22 then (((-26542189:ℚ)/(500000000)), ((7460461:ℚ)/(500000000))) else if n = 23 then (((-5015351:ℚ)/(100000000)), ((8397329:ℚ)/(500000000))) else if n = 24 then (((-5922483:ℚ)/(125000000)), ((18385453:ℚ)/(1000000000))) else if n = 25 then (((-44756553:ℚ)/(1000000000)), ((9866703:ℚ)/(500000000))) else if n = 26 then (((-42276171:ℚ)/(1000000000)), ((834889:ℚ)/(40000000))) else if n = 27 then (((-19965557:ℚ)/(500000000)), ((21830393:ℚ)/(1000000000))) else if n = 28 then (((-18856909:ℚ)/(500000000)), ((22632079:ℚ)/(1000000000))) else if n = 29 then (((-17808447:ℚ)/(500000000)), ((23297883:ℚ)/(1000000000))) else if n = 30 then (((-1681661:ℚ)/(50000000)), ((11922717:ℚ)/(500000000))) else if n = 31 then (((-6351199:ℚ)/(200000000)), ((12144933:ℚ)/(500000000))) else if n = 32 then (((-7494693:ℚ)/(250000000)), ((12322109:ℚ)/(500000000))) else if n = 33 then (((-28295467:ℚ)/(1000000000)), ((24919769:ℚ)/(1000000000))) else if n = 34 then (((-26700359:ℚ)/(1000000000)), ((25126293:ℚ)/(1000000000))) else if n = 35 then (((-25188083:ℚ)/(1000000000)), ((25272291:ℚ)/(1000000000))) else if n = 36 then (((-11876807:ℚ)/(500000000)), ((25365173:ℚ)/(1000000000))) else if n = 37 then (((-22392263:ℚ)/(1000000000)), ((25411413:ℚ)/(1000000000))) else if n = 38 then (((-5274911:ℚ)/(250000000)), ((6354171:ℚ)/(250000000))) else if n = 39 then (((-3974333:ℚ)/(200000000)), ((5077193:ℚ)/(200000000))) else if n = 40 then (((-4676127:ℚ)/(250000000)), ((5064727:ℚ)/(200000000))) else if n = 41 then (((-17594613:ℚ)/(1000000000)), ((504671:ℚ)/(20000000))) else if n = 42 then (((-516833:ℚ)/(31250000)), ((25119119:ℚ)/(1000000000))) else if n = 43 then (((-7766769:ℚ)/(500000000)), ((24983353:ℚ)/(1000000000))) else if n = 44 then (((-7288181:ℚ)/(500000000)), ((6207229:ℚ)/(250000000))) else if n = 45 then (((-13664427:ℚ)/(1000000000)), ((986327:ℚ)/(40000000))) else if n = 46 then (((-1599401:ℚ)/(125000000)), ((12236613:ℚ)/(500000000))) else if n = 47 then (((-1495793:ℚ)/(125000000)), ((758623:ℚ)/(31250000))) else if n = 48 then (((-11175631:ℚ)/(1000000000)), ((4813593:ℚ)/(200000000))) else if n = 49 then (((-10421001:ℚ)/(1000000000)), ((23850791:ℚ)/(1000000000))) else if n = 50 then (((-388021:ℚ)/(40000000)), ((2362573:ℚ)/(100000000))) else if n = 51 then (((-9012391:ℚ)/(1000000000)), ((11696979:ℚ)/(500000000))) else if n = 52 then (((-4177451:ℚ)/(500000000)), ((926261:ℚ)/(40000000))) else if n = 53 then (((-3863233:ℚ)/(500000000)), ((11457183:ℚ)/(500000000))) else if n = 54 then (((-7125591:ℚ)/(1000000000)), ((11334159:ℚ)/(500000000))) else if n = 55 then (((-52407:ℚ)/(8000000)), ((2802391:ℚ)/(125000000))) else if n = 56 then (((-6000999:ℚ)/(1000000000)), ((11083733:ℚ)/(500000000))) else if n = 57 then (((-218989:ℚ)/(40000000)), ((21913927:ℚ)/(1000000000))) else if n = 58 then (((-4970887:ℚ)/(1000000000)), ((21659047:ℚ)/(1000000000))) else if n = 59 then (((-4488389:ℚ)/(1000000000)), ((21403301:ℚ)/(1000000000))) else if n = 60 then (((-4026197:ℚ)/(1000000000)), ((4229423:ℚ)/(200000000))) else if n = 61 then (((-3583337:ℚ)/(1000000000)), ((20890871:ℚ)/(1000000000))) else if n = 62 then (((-315889:ℚ)/(100000000)), ((20634907:ℚ)/(1000000000))) else if n = 63 then (((-275199:ℚ)/(100000000)), ((10189763:ℚ)/(500000000))) else if n = 64 then (((-2361819:ℚ)/(1000000000)), ((5031249:ℚ)/(250000000))) else  (0,0)) n else (0,0)
    ∀ i : Fin 8, ∀ n : ℕ, 2 ≤ n → n ≤ 64 →
      ‖(n : ℂ)^(-(((sigOf i.val : ℚ) : ℂ) + ((tOf i.val : ℚ) : ℂ) * Complex.I)) -
        (((BtabAll i.val n).1 : ℂ) + ((BtabAll i.val n).2 : ℂ) * Complex.I)‖ ≤ 1/1000 := by
  intro sigOf tOf BtabAll i n hn2 hn64
  fin_cases i
  · have h := base_chain_approx32_xh4v2 n hn2 hn64 (9/16 : ℚ) (207/200 : ℚ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BtabAll 0 n)
      (by interval_cases n <;> decide +kernel)
    have h' : ‖(n : ℂ)^(-(((9/16 : ℚ) : ℂ) + ((207/200 : ℚ) : ℂ) * Complex.I)) -
        (((BtabAll 0 n).1 : ℂ) + ((BtabAll 0 n).2 : ℂ) * Complex.I)‖ ≤ 1/1000 :=
      h.trans (by norm_num)
    simpa [sigOf, tOf, BtabAll] using h'
  · have h := base_chain_approx32_xh4v2 n hn2 hn64 (11/16 : ℚ) (207/200 : ℚ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BtabAll 1 n)
      (by interval_cases n <;> decide +kernel)
    have h' : ‖(n : ℂ)^(-(((11/16 : ℚ) : ℂ) + ((207/200 : ℚ) : ℂ) * Complex.I)) -
        (((BtabAll 1 n).1 : ℂ) + ((BtabAll 1 n).2 : ℂ) * Complex.I)‖ ≤ 1/1000 :=
      h.trans (by norm_num)
    simpa [sigOf, tOf, BtabAll] using h'
  · have h := base_chain_approx32_xh4v2 n hn2 hn64 (13/16 : ℚ) (207/200 : ℚ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BtabAll 2 n)
      (by interval_cases n <;> decide +kernel)
    have h' : ‖(n : ℂ)^(-(((13/16 : ℚ) : ℂ) + ((207/200 : ℚ) : ℂ) * Complex.I)) -
        (((BtabAll 2 n).1 : ℂ) + ((BtabAll 2 n).2 : ℂ) * Complex.I)‖ ≤ 1/1000 :=
      h.trans (by norm_num)
    simpa [sigOf, tOf, BtabAll] using h'
  · have h := base_chain_approx32_xh4v2 n hn2 hn64 (15/16 : ℚ) (207/200 : ℚ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BtabAll 3 n)
      (by interval_cases n <;> decide +kernel)
    have h' : ‖(n : ℂ)^(-(((15/16 : ℚ) : ℂ) + ((207/200 : ℚ) : ℂ) * Complex.I)) -
        (((BtabAll 3 n).1 : ℂ) + ((BtabAll 3 n).2 : ℂ) * Complex.I)‖ ≤ 1/1000 :=
      h.trans (by norm_num)
    simpa [sigOf, tOf, BtabAll] using h'
  · have h := base_chain_approx32_xh4v2 n hn2 hn64 (9/16 : ℚ) (221/200 : ℚ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BtabAll 4 n)
      (by interval_cases n <;> decide +kernel)
    have h' : ‖(n : ℂ)^(-(((9/16 : ℚ) : ℂ) + ((221/200 : ℚ) : ℂ) * Complex.I)) -
        (((BtabAll 4 n).1 : ℂ) + ((BtabAll 4 n).2 : ℂ) * Complex.I)‖ ≤ 1/1000 :=
      h.trans (by norm_num)
    simpa [sigOf, tOf, BtabAll] using h'
  · have h := base_chain_approx32_xh4v2 n hn2 hn64 (11/16 : ℚ) (221/200 : ℚ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BtabAll 5 n)
      (by interval_cases n <;> decide +kernel)
    have h' : ‖(n : ℂ)^(-(((11/16 : ℚ) : ℂ) + ((221/200 : ℚ) : ℂ) * Complex.I)) -
        (((BtabAll 5 n).1 : ℂ) + ((BtabAll 5 n).2 : ℂ) * Complex.I)‖ ≤ 1/1000 :=
      h.trans (by norm_num)
    simpa [sigOf, tOf, BtabAll] using h'
  · have h := base_chain_approx32_xh4v2 n hn2 hn64 (13/16 : ℚ) (221/200 : ℚ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BtabAll 6 n)
      (by interval_cases n <;> decide +kernel)
    have h' : ‖(n : ℂ)^(-(((13/16 : ℚ) : ℂ) + ((221/200 : ℚ) : ℂ) * Complex.I)) -
        (((BtabAll 6 n).1 : ℂ) + ((BtabAll 6 n).2 : ℂ) * Complex.I)‖ ≤ 1/1000 :=
      h.trans (by norm_num)
    simpa [sigOf, tOf, BtabAll] using h'
  · have h := base_chain_approx32_xh4v2 n hn2 hn64 (15/16 : ℚ) (221/200 : ℚ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (BtabAll 7 n)
      (by interval_cases n <;> decide +kernel)
    have h' : ‖(n : ℂ)^(-(((15/16 : ℚ) : ℂ) + ((221/200 : ℚ) : ℂ) * Complex.I)) -
        (((BtabAll 7 n).1 : ℂ) + ((BtabAll 7 n).2 : ℂ) * Complex.I)‖ ≤ 1/1000 :=
      h.trans (by norm_num)
    simpa [sigOf, tOf, BtabAll] using h'
private theorem grid_checks_fifteen_xh4v2 :
    let gadd := fun z w : ℚ×ℚ => (z.1+w.1,z.2+w.2); let gsub := fun z w : ℚ×ℚ => (z.1-w.1,z.2-w.2); let gmul := fun z w : ℚ×ℚ => (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1); let gscale := fun (r:ℚ) (z:ℚ×ℚ) => (r*z.1,r*z.2); let gpow : ℚ×ℚ → ℕ → ℚ×ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n; let ginv := fun z : ℚ×ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2)); let gdiv := fun z w : ℚ×ℚ => gmul z (ginv w); let gnorm2 := fun z : ℚ×ℚ => z.1^2 + z.2^2; let gabs1 := fun z : ℚ×ℚ => |z.1| + |z.2|; let round6 := fun x : ℚ => (⌊(10:ℚ)^6 * x⌋ : ℚ)/10^6; let gRound := fun z : ℚ×ℚ => (round6 z.1, round6 z.2); let logC : ℕ → ℚ := fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0; let baseT : ℕ → ℚ → ℚ → ℚ×ℚ := fun n σ t => let l : ℚ := logC n / 32; let z : ℚ×ℚ := (-σ*l, -t*l); (Finset.range 10).sum (fun j => gscale ((j.factorial:ℚ)⁻¹) (gpow z j)); let sum3 : (ℕ → ℚ×ℚ) → ℚ×ℚ := fun f => gadd (gadd (f 0) (f 1)) (f 2); let sumQ : ℕ → (ℕ → ℚ×ℚ) → ℚ×ℚ := fun q f => (Finset.Icc 1 q).sum f;  let Rcoef : ℕ → ℚ → ℚ → ℕ → ℕ → ℚ×ℚ := fun q σ t a j => let M := 3*q + a; let s : ℚ×ℚ := (σ,t); let inv := gdiv (1,0) (gsub s (1,0)); if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s) else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ) else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1)); let Tcoef : ℕ → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℕ → ℚ×ℚ := fun q B σ t k a => gadd (if k ≤ 8 then sum3 (fun n => gscale (((-1 : ℚ)^k) * (logC (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a))) else (0,0)) (gmul (B (3*q+a)) ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum fun j => gscale ((((-1 : ℚ)^(k-j)) * (logC (3*q+a))^(k-j)) / ((Nat.factorial (k-j) : ℚ))) (Rcoef q σ t a j))); let Acoef : ℕ → (ℕ → ℚ×ℚ) → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℚ×ℚ := fun q w B σ t k => sumQ q fun a => gmul (w a) (Tcoef q B σ t k a); let hrhs : ℕ → (ℕ → ℚ×ℚ) → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ := fun q w B σ t Tb Cσ sumU => let smax := min 1 (σ + 1/16); let tmax := min (t + 7/200) Tb; let Eb := (smax^2 + smax + 1/2 + tmax^2)/12 * (q : ℚ) * sumU * Cσ; let derivsum := (Finset.range 16).sum fun j => gabs1 (Acoef q w B σ t (j + 1)) * (72/1000)^(j + 1); Eb + 1/20 + (q : ℚ) * (19/1000) + derivsum + 1/100; let checkCase := fun q w B σ t Tb Cσ sumU => decide (gnorm2 (Acoef q w B σ t 0) ≥ (hrhs q w B σ t Tb Cσ sumU)^2); 
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a : ℕ => if j = 0 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 1 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 2 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 8 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else (0,0)
    let BtabAll : ℕ → ℕ → ℚ × ℚ := fun i n : ℕ => if i = 0 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((102044843:ℚ)/(200000000)), ((-445166189:ℚ)/(1000000000))) else if n = 3 then (((56634087:ℚ)/(250000000)), ((-9782493:ℚ)/(20000000))) else if n = 4 then (((62155859:ℚ)/(1000000000)), ((-454269319:ℚ)/(1000000000))) else if n = 5 then (((-9587633:ℚ)/(250000000)), ((-402594347:ℚ)/(1000000000))) else if n = 6 then (((-12769681:ℚ)/(125000000)), ((-350409697:ℚ)/(1000000000))) else if n = 7 then (((-17941091:ℚ)/(125000000)), ((-302343301:ℚ)/(1000000000))) else if n = 8 then (((-170511963:ℚ)/(1000000000)), ((-25944899:ℚ)/(100000000))) else if n = 9 then (((-187924271:ℚ)/(1000000000)), ((-221609109:ℚ)/(1000000000))) else if n = 10 then (((-198788829:ℚ)/(1000000000)), ((-23542637:ℚ)/(125000000))) else if n = 11 then (((-205076763:ℚ)/(1000000000)), ((-19885731:ℚ)/(125000000))) else if n = 12 then (((-6503557:ℚ)/(31250000)), ((-5332421:ℚ)/(40000000))) else if n = 13 then (((-208814903:ℚ)/(1000000000)), ((-110541261:ℚ)/(1000000000))) else if n = 14 then (((-207824913:ℚ)/(1000000000)), ((-45184389:ℚ)/(500000000))) else if n = 15 then (((-41121337:ℚ)/(200000000)), ((-72444093:ℚ)/(1000000000))) else if n = 16 then (((-101248661:ℚ)/(500000000)), ((-2258841:ℚ)/(40000000))) else if n = 17 then (((-198745483:ℚ)/(1000000000)), ((-42198399:ℚ)/(1000000000))) else if n = 18 then (((-12158529:ℚ)/(62500000)), ((-14706411:ℚ)/(500000000))) else if n = 19 then (((-23751191:ℚ)/(125000000)), ((-1793253:ℚ)/(100000000))) else if n = 20 then (((-46317509:ℚ)/(250000000)), ((-760213:ℚ)/(100000000))) else if n = 21 then (((-180398099:ℚ)/(1000000000)), ((1711687:ℚ)/(1000000000))) else if n = 22 then (((-35090967:ℚ)/(200000000)), ((5061891:ℚ)/(500000000))) else if n = 23 then (((-170486953:ℚ)/(1000000000)), ((8866737:ℚ)/(500000000))) else if n = 24 then (((-165530113:ℚ)/(1000000000)), ((24626981:ℚ)/(1000000000))) else if n = 25 then (((-80305753:ℚ)/(500000000)), ((482491:ℚ)/(15625000))) else if n = 26 then (((-155751713:ℚ)/(1000000000)), ((18278257:ℚ)/(500000000))) else if n = 27 then (((-150966211:ℚ)/(1000000000)), ((8343177:ℚ)/(200000000))) else if n = 28 then (((-146266483:ℚ)/(1000000000)), ((9281659:ℚ)/(200000000))) else if n = 29 then (((-141660863:ℚ)/(1000000000)), ((3167411:ℚ)/(62500000))) else if n = 30 then (((-137155221:ℚ)/(1000000000)), ((54566427:ℚ)/(1000000000))) else if n = 31 then (((-13275349:ℚ)/(100000000)), ((464857:ℚ)/(8000000))) else if n = 32 then (((-128458079:ℚ)/(1000000000)), ((30666047:ℚ)/(500000000))) else if n = 33 then (((-621351:ℚ)/(5000000)), ((6426939:ℚ)/(100000000))) else if n = 34 then (((-120190109:ℚ)/(1000000000)), ((4184009:ℚ)/(62500000))) else if n = 35 then (((-116217339:ℚ)/(1000000000)), ((34689453:ℚ)/(500000000))) else if n = 36 then (((-14043857:ℚ)/(125000000)), ((14318789:ℚ)/(200000000))) else if n = 37 then (((-10858917:ℚ)/(100000000)), ((73607551:ℚ)/(1000000000))) else if n = 38 then (((-104930457:ℚ)/(1000000000)), ((7543623:ℚ)/(100000000))) else if n = 39 then (((-101372661:ℚ)/(1000000000)), ((3083797:ℚ)/(40000000))) else if n = 40 then (((-97913513:ℚ)/(1000000000)), ((78597187:ℚ)/(1000000000))) else if n = 41 then (((-47275311:ℚ)/(500000000)), ((79955313:ℚ)/(1000000000))) else if n = 42 then (((-91281529:ℚ)/(1000000000)), ((16236101:ℚ)/(200000000))) else if n = 43 then (((-88103699:ℚ)/(1000000000)), ((20570739:ℚ)/(250000000))) else if n = 44 then (((-85014573:ℚ)/(1000000000)), ((83271987:ℚ)/(1000000000))) else if n = 45 then (((-8201161:ℚ)/(100000000)), ((84156103:ℚ)/(1000000000))) else if n = 46 then (((-39546131:ℚ)/(500000000)), ((16988621:ℚ)/(200000000))) else if n = 47 then (((-76254019:ℚ)/(1000000000)), ((85640123:ℚ)/(1000000000))) else if n = 48 then (((-73494407:ℚ)/(1000000000)), ((86253723:ℚ)/(1000000000))) else if n = 49 then (((-70811001:ℚ)/(1000000000)), ((43394961:ℚ)/(500000000))) else if n = 50 then (((-68201429:ℚ)/(1000000000)), ((340837:ℚ)/(3906250))) else if n = 51 then (((-32831689:ℚ)/(500000000)), ((87651877:ℚ)/(1000000000))) else if n = 52 then (((-63194597:ℚ)/(1000000000)), ((87987443:ℚ)/(1000000000))) else if n = 53 then (((-12158579:ℚ)/(200000000)), ((22066331:ℚ)/(250000000))) else if n = 54 then (((-58456141:ℚ)/(1000000000)), ((4424477:ℚ)/(50000000))) else if n = 55 then (((-56182281:ℚ)/(1000000000)), ((44331901:ℚ)/(500000000))) else if n = 56 then (((-26984661:ℚ)/(500000000)), ((2219789:ℚ)/(25000000))) else if n = 57 then (((-51815329:ℚ)/(1000000000)), ((88876007:ℚ)/(1000000000))) else if n = 58 then (((-9943687:ℚ)/(200000000)), ((44460047:ℚ)/(500000000))) else if n = 59 then (((-11919211:ℚ)/(250000000)), ((88926577:ℚ)/(1000000000))) else if n = 60 then (((-45688807:ℚ)/(1000000000)), ((88898011:ℚ)/(1000000000))) else if n = 61 then (((-43752647:ℚ)/(1000000000)), ((2776149:ℚ)/(31250000))) else if n = 62 then (((-20933369:ℚ)/(500000000)), ((4437253:ℚ)/(50000000))) else if n = 63 then (((-40029513:ℚ)/(1000000000)), ((17724989:ℚ)/(200000000))) else if n = 64 then (((-9559867:ℚ)/(250000000)), ((11059793:ℚ)/(125000000))) else  (0,0)) n else if i = 1 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((233938837:ℚ)/(500000000)), ((-408219187:ℚ)/(1000000000))) else if n = 3 then (((98734229:ℚ)/(500000000)), ((-426362887:ℚ)/(1000000000))) else if n = 4 then (((26133321:ℚ)/(500000000)), ((-381993443:ℚ)/(1000000000))) else if n = 5 then (((-7840437:ℚ)/(250000000)), ((-65845549:ℚ)/(200000000))) else if n = 6 then (((-40829229:ℚ)/(500000000)), ((-280096199:ℚ)/(1000000000))) else if n = 7 then (((-56269309:ℚ)/(500000000)), ((-11853131:ℚ)/(50000000))) else if n = 8 then (((-131482699:ℚ)/(1000000000)), ((-200062523:ℚ)/(1000000000))) else if n = 9 then (((-28558313:ℚ)/(200000000)), ((-16838651:ℚ)/(100000000))) else if n = 10 then (((-149070593:ℚ)/(1000000000)), ((-1412359:ℚ)/(10000000))) else if n = 11 then (((-4748893:ℚ)/(31250000)), ((-58942351:ℚ)/(500000000))) else if n = 12 then (((-76273431:ℚ)/(500000000)), ((-97716249:ℚ)/(1000000000))) else if n = 13 then (((-37884241:ℚ)/(250000000)), ((-80219783:ℚ)/(1000000000))) else if n = 14 then (((-149427873:ℚ)/(1000000000)), ((-12995183:ℚ)/(200000000))) else if n = 15 then (((-293127:ℚ)/(2000000)), ((-6455079:ℚ)/(125000000))) else if n = 16 then (((-143187231:ℚ)/(1000000000)), ((-39931047:ℚ)/(1000000000))) else if n = 17 then (((-13947333:ℚ)/(100000000)), ((-5922701:ℚ)/(200000000))) else if n = 18 then (((-67773821:ℚ)/(500000000)), ((-5123511:ℚ)/(250000000))) else if n = 19 then (((-26300329:ℚ)/(200000000)), ((-1551341:ℚ)/(125000000))) else if n = 20 then (((-127402053:ℚ)/(1000000000)), ((-653457:ℚ)/(125000000))) else if n = 21 then (((-123297579:ℚ)/(1000000000)), ((146237:ℚ)/(125000000))) else if n = 22 then (((-29805919:ℚ)/(250000000)), ((6879233:ℚ)/(1000000000))) else if n = 23 then (((-115206021:ℚ)/(1000000000)), ((599167:ℚ)/(50000000))) else if n = 24 then (((-1390787:ℚ)/(12500000)), ((16553307:ℚ)/(1000000000))) else if n = 25 then (((-26851847:ℚ)/(250000000)), ((20650317:ℚ)/(1000000000))) else if n = 26 then (((-12956007:ℚ)/(125000000)), ((4865451:ℚ)/(200000000))) else if n = 27 then (((-99990627:ℚ)/(1000000000)), ((13815003:ℚ)/(500000000))) else if n = 28 then (((-48219207:ℚ)/(500000000)), ((15299277:ℚ)/(500000000))) else if n = 29 then (((-46496487:ℚ)/(500000000)), ((6653569:ℚ)/(200000000))) else if n = 30 then (((-2241363:ℚ)/(25000000)), ((35668543:ℚ)/(1000000000))) else if n = 31 then (((-86422283:ℚ)/(1000000000)), ((7565527:ℚ)/(200000000))) else if n = 32 then (((-41647379:ℚ)/(500000000)), ((2485559:ℚ)/(62500000))) else if n = 33 then (((-16053981:ℚ)/(200000000)), ((20756779:ℚ)/(500000000))) else if n = 34 then (((-77345287:ℚ)/(1000000000)), ((43080201:ℚ)/(1000000000))) else if n = 35 then (((-37259107:ℚ)/(500000000)), ((8897109:ℚ)/(200000000))) else if n = 36 then (((-35892903:ℚ)/(500000000)), ((22872229:ℚ)/(500000000))) else if n = 37 then (((-69145081:ℚ)/(1000000000)), ((9374047:ℚ)/(200000000))) else if n = 38 then (((-4162063:ℚ)/(62500000)), ((11968701:ℚ)/(250000000))) else if n = 39 then (((-64126533:ℚ)/(1000000000)), ((24384437:ℚ)/(500000000))) else if n = 40 then (((-61742631:ℚ)/(1000000000)), ((49562077:ℚ)/(1000000000))) else if n = 41 then (((-11887661:ℚ)/(200000000)), ((5026311:ℚ)/(100000000))) else if n = 42 then (((-57210631:ℚ)/(1000000000)), ((50879821:ℚ)/(1000000000))) else if n = 43 then (((-55056751:ℚ)/(1000000000)), ((51419319:ℚ)/(1000000000))) else if n = 44 then (((-26486941:ℚ)/(500000000)), ((51888049:ℚ)/(1000000000))) else if n = 45 then (((-50959337:ℚ)/(1000000000)), ((3268241:ℚ)/(62500000))) else if n = 46 then (((-49010513:ℚ)/(1000000000)), ((1644877:ℚ)/(31250000))) else if n = 47 then (((-23562453:ℚ)/(500000000)), ((52925509:ℚ)/(1000000000))) else if n = 48 then (((-45300097:ℚ)/(1000000000)), ((10632923:ℚ)/(200000000))) else if n = 49 then (((-10883441:ℚ)/(250000000)), ((53357417:ℚ)/(1000000000))) else if n = 50 then (((-130699:ℚ)/(3125000)), ((26753799:ℚ)/(500000000))) else if n = 51 then (((-40167701:ℚ)/(1000000000)), ((10723707:ℚ)/(200000000))) else if n = 52 then (((-19281887:ℚ)/(500000000)), ((53693321:ℚ)/(1000000000))) else if n = 53 then (((-2313121:ℚ)/(62500000)), ((53734801:ℚ)/(1000000000))) else if n = 54 then (((-35504297:ℚ)/(1000000000)), ((26872787:ℚ)/(500000000))) else if n = 55 then (((-6809011:ℚ)/(200000000)), ((53728041:ℚ)/(1000000000))) else if n = 56 then (((-407881:ℚ)/(12500000)), ((5368441:ℚ)/(100000000))) else if n = 57 then (((-15629457:ℚ)/(500000000)), ((5361671:ℚ)/(100000000))) else if n = 58 then (((-1197151:ℚ)/(40000000)), ((53526817:ℚ)/(1000000000))) else if n = 59 then (((-28638547:ℚ)/(1000000000)), ((53416457:ℚ)/(1000000000))) else if n = 60 then (((-1095471:ℚ)/(40000000)), ((5328723:ℚ)/(100000000))) else if n = 61 then (((-3271509:ℚ)/(125000000)), ((415161:ℚ)/(7812500))) else if n = 62 then (((-24993101:ℚ)/(1000000000)), ((1324449:ℚ)/(25000000))) else if n = 63 then (((-23848593:ℚ)/(1000000000)), ((10560109:ℚ)/(200000000))) else if n = 64 then (((-22737323:ℚ)/(1000000000)), ((26304769:ℚ)/(500000000))) else  (0,0)) n else if i = 2 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((42904573:ℚ)/(100000000)), ((-374338647:ℚ)/(1000000000))) else if n = 3 then (((172130401:ℚ)/(1000000000)), ((-371654373:ℚ)/(1000000000))) else if n = 4 then (((43950829:ℚ)/(1000000000)), ((-160608457:ℚ)/(500000000))) else if n = 5 then (((-5129311:ℚ)/(200000000)), ((-8413471:ℚ)/(31250000))) else if n = 6 then (((-16318199:ℚ)/(250000000)), ((-223891861:ℚ)/(1000000000))) else if n = 7 then (((-88239761:ℚ)/(1000000000)), ((-185877071:ℚ)/(1000000000))) else if n = 8 then (((-5069351:ℚ)/(50000000)), ((-77134647:ℚ)/(500000000))) else if n = 9 then (((-10849813:ℚ)/(100000000)), ((-127946081:ℚ)/(1000000000))) else if n = 10 then (((-4471487:ℚ)/(40000000)), ((-52955991:ℚ)/(500000000))) else if n = 11 then (((-56303877:ℚ)/(500000000)), ((-21838529:ℚ)/(250000000))) else if n = 12 then (((-6988527:ℚ)/(62500000)), ((-14325149:ℚ)/(200000000))) else if n = 13 then (((-54985181:ℚ)/(500000000)), ((-5821549:ℚ)/(100000000))) else if n = 14 then (((-53719951:ℚ)/(500000000)), ((-5839779:ℚ)/(125000000))) else if n = 15 then (((-104475491:ℚ)/(1000000000)), ((-7362243:ℚ)/(200000000))) else if n = 16 then (((-101248663:ℚ)/(1000000000)), ((-28235513:ℚ)/(1000000000))) else if n = 17 then (((-97877989:ℚ)/(1000000000)), ((-2078183:ℚ)/(100000000))) else if n = 18 then (((-18889171:ℚ)/(200000000)), ((-7139841:ℚ)/(500000000))) else if n = 19 then (((-45504777:ℚ)/(500000000)), ((-4294603:ℚ)/(500000000))) else if n = 20 then (((-8760879:ℚ)/(100000000)), ((-3594829:ℚ)/(1000000000))) else if n = 21 then (((-84270801:ℚ)/(1000000000)), ((399797:ℚ)/(500000000))) else if n = 22 then (((-40506963:ℚ)/(500000000)), ((2337261:ℚ)/(500000000))) else if n = 23 then (((-77850103:ℚ)/(1000000000)), ((1619541:ℚ)/(200000000))) else if n = 24 then (((-74786673:ℚ)/(1000000000)), ((5563247:ℚ)/(500000000))) else if n = 25 then (((-71827649:ℚ)/(1000000000)), ((13809699:ℚ)/(1000000000))) else if n = 26 then (((-8621831:ℚ)/(125000000)), ((16189053:ℚ)/(1000000000))) else if n = 27 then (((-66227569:ℚ)/(1000000000)), ((4575099:ℚ)/(250000000))) else if n = 28 then (((-12717019:ℚ)/(200000000)), ((4034931:ℚ)/(200000000))) else if n = 29 then (((-30522521:ℚ)/(500000000)), ((10919303:ℚ)/(500000000))) else if n = 30 then (((-14651161:ℚ)/(250000000)), ((11657763:ℚ)/(500000000))) else if n = 31 then (((-56260751:ℚ)/(1000000000)), ((24625723:ℚ)/(1000000000))) else if n = 32 then (((-54009969:ℚ)/(1000000000)), ((25786969:ℚ)/(1000000000))) else if n = 33 then (((-2073951:ℚ)/(40000000)), ((26814871:ℚ)/(1000000000))) else if n = 34 then (((-24886797:ℚ)/(500000000)), ((2772317:ℚ)/(100000000))) else if n = 35 then (((-5972607:ℚ)/(125000000)), ((28524001:ℚ)/(1000000000))) else if n = 36 then (((-45867043:ℚ)/(1000000000)), ((5845621:ℚ)/(200000000))) else if n = 37 then (((-44028721:ℚ)/(1000000000)), ((932657:ℚ)/(31250000))) else if n = 38 then (((-42262549:ℚ)/(1000000000)), ((759581:ℚ)/(25000000))) else if n = 39 then (((-40565299:ℚ)/(1000000000)), ((30850319:ℚ)/(1000000000))) else if n = 40 then (((-38933873:ℚ)/(1000000000)), ((31253021:ℚ)/(1000000000))) else if n = 41 then (((-37365297:ℚ)/(1000000000)), ((31597401:ℚ)/(1000000000))) else if n = 42 then (((-17928361:ℚ)/(500000000)), ((31888891:ℚ)/(1000000000))) else if n = 43 then (((-4300679:ℚ)/(125000000)), ((32132371:ℚ)/(1000000000))) else if n = 44 then (((-8252209:ℚ)/(250000000)), ((16166119:ℚ)/(500000000))) else if n = 45 then (((-7916117:ℚ)/(250000000)), ((32492453:ℚ)/(1000000000))) else if n = 46 then (((-15184991:ℚ)/(500000000)), ((32616599:ℚ)/(1000000000))) else if n = 47 then (((-5824629:ℚ)/(200000000)), ((4088489:ℚ)/(125000000))) else if n = 48 then (((-27921837:ℚ)/(1000000000)), ((2048083:ℚ)/(62500000))) else if n = 49 then (((-26764043:ℚ)/(1000000000)), ((32803507:ℚ)/(1000000000))) else if n = 50 then (((-25647851:ℚ)/(1000000000)), ((32812869:ℚ)/(1000000000))) else if n = 51 then (((-4914289:ℚ)/(200000000)), ((32799609:ℚ)/(1000000000))) else if n = 52 then (((-23533099:ℚ)/(1000000000)), ((8191433:ℚ)/(250000000))) else if n = 53 then (((-901247:ℚ)/(40000000)), ((32713059:ℚ)/(1000000000))) else if n = 54 then (((-21564119:ℚ)/(1000000000)), ((32643257:ℚ)/(1000000000))) else if n = 55 then (((-412609:ℚ)/(20000000)), ((32557847:ℚ)/(1000000000))) else if n = 56 then (((-154131:ℚ)/(7812500)), ((32458219:ℚ)/(1000000000))) else if n = 57 then (((-3771547:ℚ)/(200000000)), ((8086411:ℚ)/(250000000))) else if n = 58 then (((-18016087:ℚ)/(1000000000)), ((3222129:ℚ)/(100000000))) else if n = 59 then (((-2150327:ℚ)/(125000000)), ((16043111:ℚ)/(500000000))) else if n = 60 then (((-1026011:ℚ)/(62500000)), ((31941421:ℚ)/(1000000000))) else if n = 61 then (((-7827839:ℚ)/(500000000)), ((31787787:ℚ)/(1000000000))) else if n = 62 then (((-14920081:ℚ)/(1000000000)), ((15813073:ℚ)/(500000000))) else if n = 63 then (((-14208401:ℚ)/(1000000000)), ((3932157:ℚ)/(125000000))) else if n = 64 then (((-6759847:ℚ)/(500000000)), ((31281819:ℚ)/(1000000000))) else  (0,0)) n else if i = 3 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((393436669:ℚ)/(1000000000)), ((-42908757:ℚ)/(125000000))) else if n = 3 then (((150043577:ℚ)/(1000000000)), ((-20247859:ℚ)/(62500000))) else if n = 4 then (((2309881:ℚ)/(62500000)), ((-54022029:ℚ)/(200000000))) else if n = 5 then (((-2097287:ℚ)/(100000000)), ((-110083933:ℚ)/(500000000))) else if n = 6 then (((-52175109:ℚ)/(1000000000)), ((-5592673:ℚ)/(31250000))) else if n = 7 then (((-69187411:ℚ)/(1000000000)), ((-145743291:ℚ)/(1000000000))) else if n = 8 then (((-39090041:ℚ)/(500000000)), ((-29739473:ℚ)/(250000000))) else if n = 9 then (((-329763:ℚ)/(4000000)), ((-24304499:ℚ)/(250000000))) else if n = 10 then (((-41914277:ℚ)/(500000000)), ((-79422783:ℚ)/(1000000000))) else if n = 11 then (((-5215239:ℚ)/(62500000)), ((-64730551:ℚ)/(1000000000))) else if n = 12 then (((-5122571:ℚ)/(62500000)), ((-1640671:ℚ)/(31250000))) else if n = 13 then (((-15961097:ℚ)/(200000000)), ((-21123489:ℚ)/(500000000))) else if n = 14 then (((-386251:ℚ)/(5000000)), ((-16795401:ℚ)/(500000000))) else if n = 15 then (((-37236857:ℚ)/(500000000)), ((-13120149:ℚ)/(500000000))) else if n = 16 then (((-71593617:ℚ)/(1000000000)), ((-4991381:ℚ)/(250000000))) else if n = 17 then (((-34343847:ℚ)/(500000000)), ((-455751:ℚ)/(31250000))) else if n = 18 then (((-32903633:ℚ)/(500000000)), ((-9949689:ℚ)/(1000000000))) else if n = 19 then (((-3149291:ℚ)/(50000000)), ((-5944413:ℚ)/(1000000000))) else if n = 20 then (((-60244713:ℚ)/(1000000000)), ((-494401:ℚ)/(200000000))) else if n = 21 then (((-28798491:ℚ)/(500000000)), ((546503:ℚ)/(1000000000))) else if n = 22 then (((-27524969:ℚ)/(500000000)), ((1588197:ℚ)/(500000000))) else if n = 23 then (((-52606961:ℚ)/(1000000000)), ((2735999:ℚ)/(500000000))) else if n = 24 then (((-25134359:ℚ)/(500000000)), ((3739401:ℚ)/(500000000))) else if n = 25 then (((-12008511:ℚ)/(250000000)), ((9235103:ℚ)/(1000000000))) else if n = 26 then (((-22950271:ℚ)/(500000000)), ((2693331:ℚ)/(250000000))) else if n = 27 then (((-21932511:ℚ)/(500000000)), ((2424209:ℚ)/(200000000))) else if n = 28 then (((-41923793:ℚ)/(1000000000)), ((13301829:ℚ)/(1000000000))) else if n = 29 then (((-5009111:ℚ)/(125000000)), ((14335907:ℚ)/(1000000000))) else if n = 30 then (((-38308211:ℚ)/(1000000000)), ((7620353:ℚ)/(500000000))) else if n = 31 then (((-2289103:ℚ)/(62500000)), ((160313:ℚ)/(10000000))) else if n = 32 then (((-35021133:ℚ)/(1000000000)), ((16720781:ℚ)/(1000000000))) else if n = 33 then (((-2093169:ℚ)/(62500000)), ((17320541:ℚ)/(1000000000))) else if n = 34 then (((-32030531:ℚ)/(1000000000)), ((17840541:ℚ)/(1000000000))) else if n = 35 then (((-15318471:ℚ)/(500000000)), ((18289503:ℚ)/(1000000000))) else if n = 36 then (((-457913:ℚ)/(15625000)), ((2334387:ℚ)/(125000000))) else if n = 37 then (((-14017833:ℚ)/(500000000)), ((9502037:ℚ)/(500000000))) else if n = 38 then (((-670537:ℚ)/(25000000)), ((19282403:ℚ)/(1000000000))) else if n = 39 then (((-5132177:ℚ)/(200000000)), ((121971:ℚ)/(6250000))) else if n = 40 then (((-24551053:ℚ)/(1000000000)), ((3941527:ℚ)/(200000000))) else if n = 41 then (((-23489321:ℚ)/(1000000000)), ((19863391:ℚ)/(1000000000))) else if n = 42 then (((-898927:ℚ)/(40000000)), ((19986339:ℚ)/(1000000000))) else if n = 43 then (((-2687531:ℚ)/(125000000)), ((1254987:ℚ)/(62500000))) else if n = 44 then (((-2571039:ℚ)/(125000000)), ((20146711:ℚ)/(1000000000))) else if n = 45 then (((-19675267:ℚ)/(1000000000)), ((20189749:ℚ)/(1000000000))) else if n = 46 then (((-18819141:ℚ)/(1000000000)), ((4042257:ℚ)/(200000000))) else if n = 47 then (((-8999037:ℚ)/(500000000)), ((1263341:ℚ)/(62500000))) else if n = 48 then (((-3442063:ℚ)/(200000000)), ((10099093:ℚ)/(500000000))) else if n = 49 then (((-2056777:ℚ)/(125000000)), ((2520901:ℚ)/(125000000))) else if n = 50 then (((-7864113:ℚ)/(500000000)), ((20122083:ℚ)/(1000000000))) else if n = 51 then (((-93943:ℚ)/(6250000)), ((10032113:ℚ)/(500000000))) else if n = 52 then (((-14360803:ℚ)/(1000000000)), ((1999491:ℚ)/(100000000))) else if n = 53 then (((-3429173:ℚ)/(250000000)), ((4978823:ℚ)/(250000000))) else if n = 54 then (((-6548661:ℚ)/(500000000)), ((9913209:ℚ)/(500000000))) else if n = 55 then (((-390673:ℚ)/(31250000)), ((493231:ℚ)/(25000000))) else if n = 56 then (((-11928243:ℚ)/(1000000000)), ((2453077:ℚ)/(125000000))) else if n = 57 then (((-11376409:ℚ)/(1000000000)), ((19513333:ℚ)/(1000000000))) else if n = 58 then (((-542253:ℚ)/(50000000)), ((193961:ℚ)/(10000000))) else if n = 59 then (((-413331:ℚ)/(40000000)), ((9636783:ℚ)/(500000000))) else if n = 60 then (((-9840181:ℚ)/(1000000000)), ((19146321:ℚ)/(1000000000))) else if n = 61 then (((-4682477:ℚ)/(500000000)), ((190149:ℚ)/(10000000))) else if n = 62 then (((-2226703:ℚ)/(250000000)), ((4719949:ℚ)/(250000000))) else if n = 63 then (((-8465013:ℚ)/(1000000000)), ((9370727:ℚ)/(500000000))) else if n = 64 then (((-8038857:ℚ)/(1000000000)), ((465007:ℚ)/(25000000))) else  (0,0)) n else if i = 4 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((97606529:ℚ)/(200000000)), ((-234694403:ℚ)/(500000000))) else if n = 3 then (((188288781:ℚ)/(1000000000)), ((-252541571:ℚ)/(500000000))) else if n = 4 then (((2231253:ℚ)/(125000000)), ((-45815427:ℚ)/(100000000))) else if n = 5 then (((-20842019:ℚ)/(250000000)), ((-98932661:ℚ)/(250000000))) else if n = 6 then (((-72594669:ℚ)/(500000000)), ((-13395113:ℚ)/(40000000))) else if n = 7 then (((-183255323:ℚ)/(1000000000)), ((-280052591:ℚ)/(1000000000))) else if n = 8 then (((-206341161:ℚ)/(1000000000)), ((-231972923:ℚ)/(1000000000))) else if n = 9 then (((-219656383:ℚ)/(1000000000)), ((-95101529:ℚ)/(500000000))) else if n = 10 then (((-226437947:ℚ)/(1000000000)), ((-153997483:ℚ)/(1000000000))) else if n = 11 then (((-114386171:ℚ)/(500000000)), ((-122588757:ℚ)/(1000000000))) else if n = 12 then (((-114022559:ℚ)/(500000000)), ((-47640551:ℚ)/(500000000))) else if n = 13 then (((-112599493:ℚ)/(500000000)), ((-35736711:ℚ)/(500000000))) else if n = 14 then (((-110444101:ℚ)/(500000000)), ((-50656829:ℚ)/(1000000000))) else if n = 15 then (((-10778711:ℚ)/(50000000)), ((-648077:ℚ)/(20000000))) else if n = 16 then (((-104793393:ℚ)/(500000000)), ((-2044517:ℚ)/(125000000))) else if n = 17 then (((-101581957:ℚ)/(500000000)), ((-553231:ℚ)/(250000000))) else if n = 18 then (((-98239371:ℚ)/(500000000)), ((10278943:ℚ)/(1000000000))) else if n = 19 then (((-94828907:ℚ)/(500000000)), ((21333333:ℚ)/(1000000000))) else if n = 20 then (((-45698467:ℚ)/(250000000)), ((15565821:ℚ)/(500000000))) else if n = 21 then (((-7038193:ℚ)/(40000000)), ((19914211:ℚ)/(500000000))) else if n = 22 then (((-84595109:ℚ)/(500000000)), ((380447:ℚ)/(8000000))) else if n = 23 then (((-162535887:ℚ)/(1000000000)), ((54427591:ℚ)/(1000000000))) else if n = 24 then (((-31203479:ℚ)/(200000000)), ((60541557:ℚ)/(1000000000))) else if n = 25 then (((-37413139:ℚ)/(250000000)), ((65982617:ℚ)/(1000000000))) else if n = 26 then (((-143453333:ℚ)/(1000000000)), ((3541227:ℚ)/(50000000))) else if n = 27 then (((-137427239:ℚ)/(1000000000)), ((37565827:ℚ)/(500000000))) else if n = 28 then (((-8223653:ℚ)/(62500000)), ((2467509:ℚ)/(31250000))) else if n = 29 then (((-125908569:ℚ)/(1000000000)), ((41179943:ℚ)/(500000000))) else if n = 30 then (((-60208653:ℚ)/(500000000)), ((42687007:ℚ)/(500000000))) else if n = 31 then (((-57551461:ℚ)/(500000000)), ((88041157:ℚ)/(1000000000))) else if n = 32 then (((-109962621:ℚ)/(1000000000)), ((9039539:ℚ)/(100000000))) else if n = 33 then (((-52496409:ℚ)/(500000000)), ((5779187:ℚ)/(62500000))) else if n = 34 then (((-100189377:ℚ)/(1000000000)), ((94282919:ℚ)/(1000000000))) else if n = 35 then (((-95547781:ℚ)/(1000000000)), ((95867221:ℚ)/(1000000000))) else if n = 36 then (((-91063249:ℚ)/(1000000000)), ((97241413:ℚ)/(1000000000))) else if n = 37 then (((-21682713:ℚ)/(250000000)), ((98424781:ℚ)/(1000000000))) else if n = 38 then (((-10318201:ℚ)/(125000000)), ((19886929:ℚ)/(200000000))) else if n = 39 then (((-15700499:ℚ)/(200000000)), ((100286601:ℚ)/(1000000000))) else if n = 40 then (((-74596559:ℚ)/(1000000000)), ((100994687:ℚ)/(1000000000))) else if n = 41 then (((-70822893:ℚ)/(1000000000)), ((101571601:ℚ)/(1000000000))) else if n = 42 then (((-16794177:ℚ)/(250000000)), ((51014413:ℚ)/(500000000))) else if n = 43 then (((-63653317:ℚ)/(1000000000)), ((102376761:ℚ)/(1000000000))) else if n = 44 then (((-60248173:ℚ)/(1000000000)), ((51312423:ℚ)/(500000000))) else if n = 45 then (((-5695687:ℚ)/(100000000)), ((102781659:ℚ)/(1000000000))) else if n = 46 then (((-1680473:ℚ)/(31250000)), ((102855001:ℚ)/(1000000000))) else if n = 47 then (((-25349429:ℚ)/(500000000)), ((102851989:ℚ)/(1000000000))) else if n = 48 then (((-5965509:ℚ)/(125000000)), ((25694777:ℚ)/(250000000))) else if n = 49 then (((-44846959:ℚ)/(1000000000)), ((20528457:ℚ)/(200000000))) else if n = 50 then (((-42063847:ℚ)/(1000000000)), ((102446941:ℚ)/(1000000000))) else if n = 51 then (((-7874243:ℚ)/(200000000)), ((20439607:ℚ)/(200000000))) else if n = 52 then (((-18382839:ℚ)/(500000000)), ((101900111:ℚ)/(1000000000))) else if n = 53 then (((-3424399:ℚ)/(100000000)), ((101557337:ℚ)/(1000000000))) else if n = 54 then (((-15901517:ℚ)/(500000000)), ((101173541:ℚ)/(1000000000))) else if n = 55 then (((-29439831:ℚ)/(1000000000)), ((20150449:ℚ)/(200000000))) else if n = 56 then (((-5430303:ℚ)/(200000000)), ((50148341:ℚ)/(500000000))) else if n = 57 then (((-12467673:ℚ)/(500000000)), ((3992393:ℚ)/(40000000))) else if n = 58 then (((-5697173:ℚ)/(250000000)), ((4964721:ℚ)/(50000000))) else if n = 59 then (((-258863:ℚ)/(12500000)), ((98752991:ℚ)/(1000000000))) else if n = 60 then (((-9346989:ℚ)/(500000000)), ((24546969:ℚ)/(250000000))) else if n = 61 then (((-4185297:ℚ)/(250000000)), ((48800609:ℚ)/(500000000))) else if n = 62 then (((-742423:ℚ)/(50000000)), ((96995013:ℚ)/(1000000000))) else if n = 63 then (((-13013663:ℚ)/(1000000000)), ((96371091:ℚ)/(1000000000))) else if n = 64 then (((-702173:ℚ)/(62500000)), ((23932789:ℚ)/(250000000))) else  (0,0)) n else if i = 5 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((27970493:ℚ)/(62500000)), ((-53803929:ℚ)/(125000000))) else if n = 3 then (((32825721:ℚ)/(200000000)), ((-440273673:ℚ)/(1000000000))) else if n = 4 then (((7505009:ℚ)/(500000000)), ((-192630139:ℚ)/(500000000))) else if n = 5 then (((-4260971:ℚ)/(62500000)), ((-8090371:ℚ)/(25000000))) else if n = 6 then (((-116055527:ℚ)/(1000000000)), ((-66920239:ℚ)/(250000000))) else if n = 7 then (((-143687617:ℚ)/(1000000000)), ((-219584831:ℚ)/(1000000000))) else if n = 8 then (((-159110787:ℚ)/(1000000000)), ((-44718893:ℚ)/(250000000))) else if n = 9 then (((-166902761:ℚ)/(1000000000)), ((-2258173:ℚ)/(15625000))) else if n = 10 then (((-169804509:ℚ)/(1000000000)), ((-3608807:ℚ)/(31250000))) else if n = 11 then (((-169523311:ℚ)/(1000000000)), ((-22709969:ℚ)/(250000000))) else if n = 12 then (((-83578221:ℚ)/(500000000)), ((-13968157:ℚ)/(200000000))) else if n = 13 then (((-163426891:ℚ)/(1000000000)), ((-51868257:ℚ)/(1000000000))) else if n = 14 then (((-39705121:ℚ)/(250000000)), ((-36422687:ℚ)/(1000000000))) else if n = 15 then (((-153668703:ℚ)/(1000000000)), ((-23098573:ℚ)/(1000000000))) else if n = 16 then (((-74100119:ℚ)/(500000000)), ((-11565537:ℚ)/(1000000000))) else if n = 17 then (((-142574041:ℚ)/(1000000000)), ((-1552959:ℚ)/(1000000000))) else if n = 18 then (((-136900963:ℚ)/(1000000000)), ((895261:ℚ)/(125000000))) else if n = 19 then (((-131258227:ℚ)/(1000000000)), ((2952871:ℚ)/(200000000))) else if n = 20 then (((-125699303:ℚ)/(1000000000)), ((2675983:ℚ)/(125000000))) else if n = 21 then (((-30065177:ℚ)/(250000000)), ((27221727:ℚ)/(1000000000))) else if n = 22 then (((-114966793:ℚ)/(1000000000)), ((32314791:ℚ)/(1000000000))) else if n = 23 then (((-10983311:ℚ)/(100000000)), ((18389637:ℚ)/(500000000))) else if n = 24 then (((-52434439:ℚ)/(500000000)), ((20346849:ℚ)/(500000000))) else if n = 25 then (((-100078697:ℚ)/(1000000000)), ((44125237:ℚ)/(1000000000))) else if n = 26 then (((-19092771:ℚ)/(200000000)), ((5891449:ℚ)/(125000000))) else if n = 27 then (((-18204651:ℚ)/(200000000)), ((49762537:ℚ)/(1000000000))) else if n = 28 then (((-86754101:ℚ)/(1000000000)), ((6507647:ℚ)/(125000000))) else if n = 29 then (((-82652413:ℚ)/(1000000000)), ((27032487:ℚ)/(500000000))) else if n = 30 then (((-78713413:ℚ)/(1000000000)), ((55806599:ℚ)/(1000000000))) else if n = 31 then (((-74931797:ℚ)/(1000000000)), ((57314633:ℚ)/(1000000000))) else if n = 32 then (((-35650969:ℚ)/(500000000)), ((58614157:ℚ)/(1000000000))) else if n = 33 then (((-33909029:ℚ)/(500000000)), ((29863623:ℚ)/(500000000))) else if n = 34 then (((-8059291:ℚ)/(125000000)), ((485387:ℚ)/(8000000))) else if n = 35 then (((-61264953:ℚ)/(1000000000)), ((3841861:ℚ)/(62500000))) else if n = 36 then (((-29092117:ℚ)/(500000000)), ((62131729:ℚ)/(1000000000))) else if n = 37 then (((-11045323:ℚ)/(200000000)), ((3133641:ℚ)/(50000000))) else if n = 38 then (((-52386697:ℚ)/(1000000000)), ((15776287:ℚ)/(250000000))) else if n = 39 then (((-12414819:ℚ)/(250000000)), ((63439511:ℚ)/(1000000000))) else if n = 40 then (((-23519673:ℚ)/(500000000)), ((63685569:ℚ)/(1000000000))) else if n = 41 then (((-8904421:ℚ)/(200000000)), ((31925987:ℚ)/(500000000))) else if n = 42 then (((-42102953:ℚ)/(1000000000)), ((31973247:ℚ)/(500000000))) else if n = 43 then (((-39777503:ℚ)/(1000000000)), ((63976111:ℚ)/(1000000000))) else if n = 44 then (((-938539:ℚ)/(25000000)), ((63947111:ℚ)/(1000000000))) else if n = 45 then (((-1769557:ℚ)/(50000000)), ((3991573:ℚ)/(62500000))) else if n = 46 then (((-833061:ℚ)/(25000000)), ((15933849:ℚ)/(250000000))) else if n = 47 then (((-7832961:ℚ)/(250000000)), ((31781213:ℚ)/(500000000))) else if n = 48 then (((-14707957:ℚ)/(500000000)), ((63350447:ℚ)/(1000000000))) else if n = 49 then (((-1723211:ℚ)/(62500000)), ((63103261:ℚ)/(1000000000))) else if n = 50 then (((-25795131:ℚ)/(1000000000)), ((7853039:ℚ)/(125000000))) else if n = 51 then (((-24084217:ℚ)/(1000000000)), ((15629183:ℚ)/(250000000))) else if n = 52 then (((-2804479:ℚ)/(125000000)), ((7772921:ℚ)/(125000000))) else if n = 53 then (((-20847301:ℚ)/(1000000000)), ((61826809:ℚ)/(1000000000))) else if n = 54 then (((-150907:ℚ)/(7812500)), ((30724707:ℚ)/(500000000))) else if n = 55 then (((-17839799:ℚ)/(1000000000)), ((12210667:ℚ)/(200000000))) else if n = 56 then (((-16416121:ℚ)/(1000000000)), ((3032027:ℚ)/(50000000))) else if n = 57 then (((-47009:ℚ)/(3125000)), ((12042563:ℚ)/(200000000))) else if n = 58 then (((-13718003:ℚ)/(1000000000)), ((59771801:ℚ)/(1000000000))) else if n = 59 then (((-2487903:ℚ)/(200000000)), ((3707437:ℚ)/(62500000))) else if n = 60 then (((-560277:ℚ)/(50000000)), ((58855757:ℚ)/(1000000000))) else if n = 61 then (((-10014287:ℚ)/(1000000000)), ((1167667:ℚ)/(20000000))) else if n = 62 then (((-1772811:ℚ)/(200000000)), ((57902917:ℚ)/(1000000000))) else if n = 63 then (((-7753219:ℚ)/(1000000000)), ((14353877:ℚ)/(250000000))) else if n = 64 then (((-3340117:ℚ)/(500000000)), ((11384417:ℚ)/(200000000))) else  (0,0)) n else if i = 6 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((410384891:ℚ)/(1000000000)), ((-394707371:ℚ)/(1000000000))) else if n = 3 then (((71534273:ℚ)/(500000000)), ((-383780197:ℚ)/(1000000000))) else if n = 4 then (((3155467:ℚ)/(250000000)), ((-161981993:ℚ)/(500000000))) else if n = 5 then (((-6968949:ℚ)/(125000000)), ((-516877:ℚ)/(1953125))) else if n = 6 then (((-5797983:ℚ)/(62500000)), ((-106983939:ℚ)/(500000000))) else if n = 7 then (((-56331599:ℚ)/(500000000)), ((-86086507:ℚ)/(500000000))) else if n = 8 then (((-122691191:ℚ)/(1000000000)), ((-5517277:ℚ)/(40000000))) else if n = 9 then (((-63409337:ℚ)/(500000000)), ((-109813787:ℚ)/(1000000000))) else if n = 10 then (((-63667707:ℚ)/(500000000)), ((-5412447:ℚ)/(62500000))) else if n = 11 then (((-25123801:ℚ)/(200000000)), ((-8414193:ℚ)/(125000000))) else if n = 12 then (((-122525213:ℚ)/(1000000000)), ((-51193097:ℚ)/(1000000000))) else if n = 13 then (((-59299441:ℚ)/(500000000)), ((-37640793:ℚ)/(1000000000))) else if n = 14 then (((-14274159:ℚ)/(125000000)), ((-26188219:ℚ)/(1000000000))) else if n = 15 then (((-54770161:ℚ)/(500000000)), ((-1029091:ℚ)/(62500000))) else if n = 16 then (((-104793393:ℚ)/(1000000000)), ((-8178069:ℚ)/(1000000000))) else if n = 17 then (((-4002159:ℚ)/(40000000)), ((-544909:ℚ)/(500000000))) else if n = 18 then (((-95388811:ℚ)/(1000000000)), ((623793:ℚ)/(125000000))) else if n = 19 then (((-90841091:ℚ)/(1000000000)), ((1277263:ℚ)/(125000000))) else if n = 20 then (((-43218941:ℚ)/(500000000)), ((3680311:ℚ)/(250000000))) else if n = 21 then (((-82195181:ℚ)/(1000000000)), ((18605367:ℚ)/(1000000000))) else if n = 22 then (((-1953033:ℚ)/(25000000)), ((1372393:ℚ)/(62500000))) else if n = 23 then (((-37109689:ℚ)/(500000000)), ((6213369:ℚ)/(250000000))) else if n = 24 then (((-35244407:ℚ)/(500000000)), ((13676367:ℚ)/(500000000))) else if n = 25 then (((-66926659:ℚ)/(1000000000)), ((1180333:ℚ)/(40000000))) else if n = 26 then (((-6352831:ℚ)/(100000000)), ((31364647:ℚ)/(1000000000))) else if n = 27 then (((-3014407:ℚ)/(50000000)), ((32959607:ℚ)/(1000000000))) else if n = 28 then (((-57199897:ℚ)/(1000000000)), ((6865137:ℚ)/(200000000))) else if n = 29 then (((-27128501:ℚ)/(500000000)), ((8872709:ℚ)/(250000000))) else if n = 30 then (((-51452749:ℚ)/(1000000000)), ((36479207:ℚ)/(1000000000))) else if n = 31 then (((-24390233:ℚ)/(500000000)), ((9327931:ℚ)/(250000000))) else if n = 32 then (((-46233587:ℚ)/(1000000000)), ((38006579:ℚ)/(1000000000))) else if n = 33 then (((-10951437:ℚ)/(250000000)), ((602807:ℚ)/(15625000))) else if n = 34 then (((-8298163:ℚ)/(200000000)), ((39044807:ℚ)/(1000000000))) else if n = 35 then (((-7856581:ℚ)/(200000000)), ((39414237:ℚ)/(1000000000))) else if n = 36 then (((-7435283:ℚ)/(200000000)), ((39698641:ℚ)/(1000000000))) else if n = 37 then (((-17583009:ℚ)/(500000000)), ((7981491:ℚ)/(200000000))) else if n = 38 then (((-33246663:ℚ)/(1000000000)), ((8009803:ℚ)/(200000000))) else if n = 39 then (((-7853393:ℚ)/(250000000)), ((20065351:ℚ)/(500000000))) else if n = 40 then (((-7415557:ℚ)/(250000000)), ((40159059:ℚ)/(1000000000))) else if n = 41 then (((-3498547:ℚ)/(125000000)), ((313593:ℚ)/(7812500))) else if n = 42 then (((-13193997:ℚ)/(500000000)), ((20039209:ℚ)/(500000000))) else if n = 43 then (((-12428649:ℚ)/(500000000)), ((2498701:ℚ)/(62500000))) else if n = 44 then (((-23392721:ℚ)/(1000000000)), ((39846423:ℚ)/(1000000000))) else if n = 45 then (((-21990899:ℚ)/(1000000000)), ((3968373:ℚ)/(100000000))) else if n = 46 then (((-2064867:ℚ)/(100000000)), ((987361:ℚ)/(25000000))) else if n = 47 then (((-19363049:ℚ)/(1000000000)), ((19640757:ℚ)/(500000000))) else if n = 48 then (((-9065613:ℚ)/(500000000)), ((610119:ℚ)/(15625000))) else if n = 49 then (((-16950557:ℚ)/(1000000000)), ((19397569:ℚ)/(500000000))) else if n = 50 then (((-15818543:ℚ)/(1000000000)), ((9631557:ℚ)/(250000000))) else if n = 51 then (((-7366417:ℚ)/(500000000)), ((38242829:ℚ)/(1000000000))) else if n = 52 then (((-13691207:ℚ)/(1000000000)), ((37946683:ℚ)/(1000000000))) else if n = 53 then (((-12691571:ℚ)/(1000000000)), ((37639369:ℚ)/(1000000000))) else if n = 54 then (((-11731947:ℚ)/(1000000000)), ((3732231:ℚ)/(100000000))) else if n = 55 then (((-10810473:ℚ)/(1000000000)), ((4624599:ℚ)/(125000000))) else if n = 56 then (((-9925377:ℚ)/(1000000000)), ((1466559:ℚ)/(40000000))) else if n = 57 then (((-9075001:ℚ)/(1000000000)), ((2270307:ℚ)/(62500000))) else if n = 58 then (((-8257763:ℚ)/(1000000000)), ((4497569:ℚ)/(125000000))) else if n = 59 then (((-3736087:ℚ)/(500000000)), ((17815879:ℚ)/(500000000))) else if n = 60 then (((-6716823:ℚ)/(1000000000)), ((35279307:ℚ)/(1000000000))) else if n = 61 then (((-5990373:ℚ)/(1000000000)), ((272843:ℚ)/(7812500))) else if n = 62 then (((-1322889:ℚ)/(250000000)), ((34566187:ℚ)/(1000000000))) else if n = 63 then (((-577397:ℚ)/(125000000)), ((2137921:ℚ)/(62500000))) else if n = 64 then (((-3972091:ℚ)/(1000000000)), ((16923037:ℚ)/(500000000))) else  (0,0)) n else if i = 7 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((75264921:ℚ)/(200000000)), ((-1447793:ℚ)/(4000000))) else if n = 3 then (((124710783:ℚ)/(1000000000)), ((-334535651:ℚ)/(1000000000))) else if n = 4 then (((10613681:ℚ)/(1000000000)), ((-68105039:ℚ)/(250000000))) else if n = 5 then (((-22795861:ℚ)/(500000000)), ((-216414289:ℚ)/(1000000000))) else if n = 6 then (((-926911:ℚ)/(12500000)), ((-171032901:ℚ)/(1000000000))) else if n = 7 then (((-44168723:ℚ)/(500000000)), ((-2699963:ℚ)/(20000000))) else if n = 8 then (((-94607841:ℚ)/(1000000000)), ((-26590013:ℚ)/(250000000))) else if n = 9 then (((-96361353:ℚ)/(1000000000)), ((-83440429:ℚ)/(1000000000))) else if n = 10 then (((-95488093:ℚ)/(1000000000)), ((-64940203:ℚ)/(1000000000))) else if n = 11 then (((-93085333:ℚ)/(1000000000)), ((-49880223:ℚ)/(1000000000))) else if n = 12 then (((-89810643:ℚ)/(1000000000)), ((-37524401:ℚ)/(1000000000))) else if n = 13 then (((-6724:ℚ)/(78125)), ((-27315919:ℚ)/(1000000000))) else if n = 14 then (((-82105927:ℚ)/(1000000000)), ((-18829553:ℚ)/(1000000000))) else if n = 15 then (((-78084099:ℚ)/(1000000000)), ((-1467143:ℚ)/(125000000))) else if n = 16 then (((-1852503:ℚ)/(25000000)), ((-5782769:ℚ)/(1000000000))) else if n = 17 then (((-7021473:ℚ)/(100000000)), ((-239:ℚ)/(312500))) else if n = 18 then (((-66464291:ℚ)/(1000000000)), ((3477133:ℚ)/(1000000000))) else if n = 19 then (((-62869229:ℚ)/(1000000000)), ((883967:ℚ)/(125000000))) else if n = 20 then (((-59439533:ℚ)/(1000000000)), ((5061577:ℚ)/(500000000))) else if n = 21 then (((-56178347:ℚ)/(1000000000)), ((6358151:ℚ)/(500000000))) else if n = 22 then (((-26542189:ℚ)/(500000000)), ((7460461:ℚ)/(500000000))) else if n = 23 then (((-5015351:ℚ)/(100000000)), ((8397329:ℚ)/(500000000))) else if n = 24 then (((-5922483:ℚ)/(125000000)), ((18385453:ℚ)/(1000000000))) else if n = 25 then (((-44756553:ℚ)/(1000000000)), ((9866703:ℚ)/(500000000))) else if n = 26 then (((-42276171:ℚ)/(1000000000)), ((834889:ℚ)/(40000000))) else if n = 27 then (((-19965557:ℚ)/(500000000)), ((21830393:ℚ)/(1000000000))) else if n = 28 then (((-18856909:ℚ)/(500000000)), ((22632079:ℚ)/(1000000000))) else if n = 29 then (((-17808447:ℚ)/(500000000)), ((23297883:ℚ)/(1000000000))) else if n = 30 then (((-1681661:ℚ)/(50000000)), ((11922717:ℚ)/(500000000))) else if n = 31 then (((-6351199:ℚ)/(200000000)), ((12144933:ℚ)/(500000000))) else if n = 32 then (((-7494693:ℚ)/(250000000)), ((12322109:ℚ)/(500000000))) else if n = 33 then (((-28295467:ℚ)/(1000000000)), ((24919769:ℚ)/(1000000000))) else if n = 34 then (((-26700359:ℚ)/(1000000000)), ((25126293:ℚ)/(1000000000))) else if n = 35 then (((-25188083:ℚ)/(1000000000)), ((25272291:ℚ)/(1000000000))) else if n = 36 then (((-11876807:ℚ)/(500000000)), ((25365173:ℚ)/(1000000000))) else if n = 37 then (((-22392263:ℚ)/(1000000000)), ((25411413:ℚ)/(1000000000))) else if n = 38 then (((-5274911:ℚ)/(250000000)), ((6354171:ℚ)/(250000000))) else if n = 39 then (((-3974333:ℚ)/(200000000)), ((5077193:ℚ)/(200000000))) else if n = 40 then (((-4676127:ℚ)/(250000000)), ((5064727:ℚ)/(200000000))) else if n = 41 then (((-17594613:ℚ)/(1000000000)), ((504671:ℚ)/(20000000))) else if n = 42 then (((-516833:ℚ)/(31250000)), ((25119119:ℚ)/(1000000000))) else if n = 43 then (((-7766769:ℚ)/(500000000)), ((24983353:ℚ)/(1000000000))) else if n = 44 then (((-7288181:ℚ)/(500000000)), ((6207229:ℚ)/(250000000))) else if n = 45 then (((-13664427:ℚ)/(1000000000)), ((986327:ℚ)/(40000000))) else if n = 46 then (((-1599401:ℚ)/(125000000)), ((12236613:ℚ)/(500000000))) else if n = 47 then (((-1495793:ℚ)/(125000000)), ((758623:ℚ)/(31250000))) else if n = 48 then (((-11175631:ℚ)/(1000000000)), ((4813593:ℚ)/(200000000))) else if n = 49 then (((-10421001:ℚ)/(1000000000)), ((23850791:ℚ)/(1000000000))) else if n = 50 then (((-388021:ℚ)/(40000000)), ((2362573:ℚ)/(100000000))) else if n = 51 then (((-9012391:ℚ)/(1000000000)), ((11696979:ℚ)/(500000000))) else if n = 52 then (((-4177451:ℚ)/(500000000)), ((926261:ℚ)/(40000000))) else if n = 53 then (((-3863233:ℚ)/(500000000)), ((11457183:ℚ)/(500000000))) else if n = 54 then (((-7125591:ℚ)/(1000000000)), ((11334159:ℚ)/(500000000))) else if n = 55 then (((-52407:ℚ)/(8000000)), ((2802391:ℚ)/(125000000))) else if n = 56 then (((-6000999:ℚ)/(1000000000)), ((11083733:ℚ)/(500000000))) else if n = 57 then (((-218989:ℚ)/(40000000)), ((21913927:ℚ)/(1000000000))) else if n = 58 then (((-4970887:ℚ)/(1000000000)), ((21659047:ℚ)/(1000000000))) else if n = 59 then (((-4488389:ℚ)/(1000000000)), ((21403301:ℚ)/(1000000000))) else if n = 60 then (((-4026197:ℚ)/(1000000000)), ((4229423:ℚ)/(200000000))) else if n = 61 then (((-3583337:ℚ)/(1000000000)), ((20890871:ℚ)/(1000000000))) else if n = 62 then (((-315889:ℚ)/(100000000)), ((20634907:ℚ)/(1000000000))) else if n = 63 then (((-275199:ℚ)/(100000000)), ((10189763:ℚ)/(500000000))) else if n = 64 then (((-2361819:ℚ)/(1000000000)), ((5031249:ℚ)/(250000000))) else  (0,0)) n else (0,0)
    let sigOf : ℕ → ℚ := fun i => if i = 0 ∨ i = 4 then (9/16:ℚ) else if i = 1 ∨ i = 5 then (11/16:ℚ) else if i = 2 ∨ i = 6 then (13/16:ℚ) else (15/16:ℚ)
    let tOf : ℕ → ℚ := fun i => if i < 4 then (207/200:ℚ) else (221/200:ℚ)
    let csigOf : ℕ → ℚ := fun i => if i = 0 ∨ i = 4 then (2/3:ℚ) else if i = 1 ∨ i = 5 then (8/13:ℚ) else if i = 2 ∨ i = 6 then (4/7:ℚ) else (8/15:ℚ)
    ∀ (i : Fin 8) (j : Fin 3),
      checkCase 15 (wOf j.val) (BtabAll i.val) (sigOf i.val) (tOf i.val) (114/100)
        (csigOf i.val) (63/1600) = true := by
  intro gadd gsub gmul gscale gpow ginv gdiv gnorm2 gabs1 round6 gRound logC baseT sum3 sumQ Rcoef Tcoef Acoef hrhs checkCase wOf BtabAll sigOf tOf csigOf i j
  fin_cases i <;> fin_cases j <;> decide +kernel
private theorem main_beats_cell_fifteen_xh4v2 :
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a : ℕ => if j = 0 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 14 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 1 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 8 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 14 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 2 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 3 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 4 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 6 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 8 then (((0:ℚ)/(1)), ((1:ℚ)/(1))) else if a = 9 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 10 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 11 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 12 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 13 then (((0:ℚ)/(1)), ((-1:ℚ)/(1))) else if a = 14 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 15 then (((0:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else (0,0)
    let BtabAll : ℕ → ℕ → ℚ × ℚ := fun i n : ℕ => if i = 0 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((102044843:ℚ)/(200000000)), ((-445166189:ℚ)/(1000000000))) else if n = 3 then (((56634087:ℚ)/(250000000)), ((-9782493:ℚ)/(20000000))) else if n = 4 then (((62155859:ℚ)/(1000000000)), ((-454269319:ℚ)/(1000000000))) else if n = 5 then (((-9587633:ℚ)/(250000000)), ((-402594347:ℚ)/(1000000000))) else if n = 6 then (((-12769681:ℚ)/(125000000)), ((-350409697:ℚ)/(1000000000))) else if n = 7 then (((-17941091:ℚ)/(125000000)), ((-302343301:ℚ)/(1000000000))) else if n = 8 then (((-170511963:ℚ)/(1000000000)), ((-25944899:ℚ)/(100000000))) else if n = 9 then (((-187924271:ℚ)/(1000000000)), ((-221609109:ℚ)/(1000000000))) else if n = 10 then (((-198788829:ℚ)/(1000000000)), ((-23542637:ℚ)/(125000000))) else if n = 11 then (((-205076763:ℚ)/(1000000000)), ((-19885731:ℚ)/(125000000))) else if n = 12 then (((-6503557:ℚ)/(31250000)), ((-5332421:ℚ)/(40000000))) else if n = 13 then (((-208814903:ℚ)/(1000000000)), ((-110541261:ℚ)/(1000000000))) else if n = 14 then (((-207824913:ℚ)/(1000000000)), ((-45184389:ℚ)/(500000000))) else if n = 15 then (((-41121337:ℚ)/(200000000)), ((-72444093:ℚ)/(1000000000))) else if n = 16 then (((-101248661:ℚ)/(500000000)), ((-2258841:ℚ)/(40000000))) else if n = 17 then (((-198745483:ℚ)/(1000000000)), ((-42198399:ℚ)/(1000000000))) else if n = 18 then (((-12158529:ℚ)/(62500000)), ((-14706411:ℚ)/(500000000))) else if n = 19 then (((-23751191:ℚ)/(125000000)), ((-1793253:ℚ)/(100000000))) else if n = 20 then (((-46317509:ℚ)/(250000000)), ((-760213:ℚ)/(100000000))) else if n = 21 then (((-180398099:ℚ)/(1000000000)), ((1711687:ℚ)/(1000000000))) else if n = 22 then (((-35090967:ℚ)/(200000000)), ((5061891:ℚ)/(500000000))) else if n = 23 then (((-170486953:ℚ)/(1000000000)), ((8866737:ℚ)/(500000000))) else if n = 24 then (((-165530113:ℚ)/(1000000000)), ((24626981:ℚ)/(1000000000))) else if n = 25 then (((-80305753:ℚ)/(500000000)), ((482491:ℚ)/(15625000))) else if n = 26 then (((-155751713:ℚ)/(1000000000)), ((18278257:ℚ)/(500000000))) else if n = 27 then (((-150966211:ℚ)/(1000000000)), ((8343177:ℚ)/(200000000))) else if n = 28 then (((-146266483:ℚ)/(1000000000)), ((9281659:ℚ)/(200000000))) else if n = 29 then (((-141660863:ℚ)/(1000000000)), ((3167411:ℚ)/(62500000))) else if n = 30 then (((-137155221:ℚ)/(1000000000)), ((54566427:ℚ)/(1000000000))) else if n = 31 then (((-13275349:ℚ)/(100000000)), ((464857:ℚ)/(8000000))) else if n = 32 then (((-128458079:ℚ)/(1000000000)), ((30666047:ℚ)/(500000000))) else if n = 33 then (((-621351:ℚ)/(5000000)), ((6426939:ℚ)/(100000000))) else if n = 34 then (((-120190109:ℚ)/(1000000000)), ((4184009:ℚ)/(62500000))) else if n = 35 then (((-116217339:ℚ)/(1000000000)), ((34689453:ℚ)/(500000000))) else if n = 36 then (((-14043857:ℚ)/(125000000)), ((14318789:ℚ)/(200000000))) else if n = 37 then (((-10858917:ℚ)/(100000000)), ((73607551:ℚ)/(1000000000))) else if n = 38 then (((-104930457:ℚ)/(1000000000)), ((7543623:ℚ)/(100000000))) else if n = 39 then (((-101372661:ℚ)/(1000000000)), ((3083797:ℚ)/(40000000))) else if n = 40 then (((-97913513:ℚ)/(1000000000)), ((78597187:ℚ)/(1000000000))) else if n = 41 then (((-47275311:ℚ)/(500000000)), ((79955313:ℚ)/(1000000000))) else if n = 42 then (((-91281529:ℚ)/(1000000000)), ((16236101:ℚ)/(200000000))) else if n = 43 then (((-88103699:ℚ)/(1000000000)), ((20570739:ℚ)/(250000000))) else if n = 44 then (((-85014573:ℚ)/(1000000000)), ((83271987:ℚ)/(1000000000))) else if n = 45 then (((-8201161:ℚ)/(100000000)), ((84156103:ℚ)/(1000000000))) else if n = 46 then (((-39546131:ℚ)/(500000000)), ((16988621:ℚ)/(200000000))) else if n = 47 then (((-76254019:ℚ)/(1000000000)), ((85640123:ℚ)/(1000000000))) else if n = 48 then (((-73494407:ℚ)/(1000000000)), ((86253723:ℚ)/(1000000000))) else if n = 49 then (((-70811001:ℚ)/(1000000000)), ((43394961:ℚ)/(500000000))) else if n = 50 then (((-68201429:ℚ)/(1000000000)), ((340837:ℚ)/(3906250))) else if n = 51 then (((-32831689:ℚ)/(500000000)), ((87651877:ℚ)/(1000000000))) else if n = 52 then (((-63194597:ℚ)/(1000000000)), ((87987443:ℚ)/(1000000000))) else if n = 53 then (((-12158579:ℚ)/(200000000)), ((22066331:ℚ)/(250000000))) else if n = 54 then (((-58456141:ℚ)/(1000000000)), ((4424477:ℚ)/(50000000))) else if n = 55 then (((-56182281:ℚ)/(1000000000)), ((44331901:ℚ)/(500000000))) else if n = 56 then (((-26984661:ℚ)/(500000000)), ((2219789:ℚ)/(25000000))) else if n = 57 then (((-51815329:ℚ)/(1000000000)), ((88876007:ℚ)/(1000000000))) else if n = 58 then (((-9943687:ℚ)/(200000000)), ((44460047:ℚ)/(500000000))) else if n = 59 then (((-11919211:ℚ)/(250000000)), ((88926577:ℚ)/(1000000000))) else if n = 60 then (((-45688807:ℚ)/(1000000000)), ((88898011:ℚ)/(1000000000))) else if n = 61 then (((-43752647:ℚ)/(1000000000)), ((2776149:ℚ)/(31250000))) else if n = 62 then (((-20933369:ℚ)/(500000000)), ((4437253:ℚ)/(50000000))) else if n = 63 then (((-40029513:ℚ)/(1000000000)), ((17724989:ℚ)/(200000000))) else if n = 64 then (((-9559867:ℚ)/(250000000)), ((11059793:ℚ)/(125000000))) else  (0,0)) n else if i = 1 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((233938837:ℚ)/(500000000)), ((-408219187:ℚ)/(1000000000))) else if n = 3 then (((98734229:ℚ)/(500000000)), ((-426362887:ℚ)/(1000000000))) else if n = 4 then (((26133321:ℚ)/(500000000)), ((-381993443:ℚ)/(1000000000))) else if n = 5 then (((-7840437:ℚ)/(250000000)), ((-65845549:ℚ)/(200000000))) else if n = 6 then (((-40829229:ℚ)/(500000000)), ((-280096199:ℚ)/(1000000000))) else if n = 7 then (((-56269309:ℚ)/(500000000)), ((-11853131:ℚ)/(50000000))) else if n = 8 then (((-131482699:ℚ)/(1000000000)), ((-200062523:ℚ)/(1000000000))) else if n = 9 then (((-28558313:ℚ)/(200000000)), ((-16838651:ℚ)/(100000000))) else if n = 10 then (((-149070593:ℚ)/(1000000000)), ((-1412359:ℚ)/(10000000))) else if n = 11 then (((-4748893:ℚ)/(31250000)), ((-58942351:ℚ)/(500000000))) else if n = 12 then (((-76273431:ℚ)/(500000000)), ((-97716249:ℚ)/(1000000000))) else if n = 13 then (((-37884241:ℚ)/(250000000)), ((-80219783:ℚ)/(1000000000))) else if n = 14 then (((-149427873:ℚ)/(1000000000)), ((-12995183:ℚ)/(200000000))) else if n = 15 then (((-293127:ℚ)/(2000000)), ((-6455079:ℚ)/(125000000))) else if n = 16 then (((-143187231:ℚ)/(1000000000)), ((-39931047:ℚ)/(1000000000))) else if n = 17 then (((-13947333:ℚ)/(100000000)), ((-5922701:ℚ)/(200000000))) else if n = 18 then (((-67773821:ℚ)/(500000000)), ((-5123511:ℚ)/(250000000))) else if n = 19 then (((-26300329:ℚ)/(200000000)), ((-1551341:ℚ)/(125000000))) else if n = 20 then (((-127402053:ℚ)/(1000000000)), ((-653457:ℚ)/(125000000))) else if n = 21 then (((-123297579:ℚ)/(1000000000)), ((146237:ℚ)/(125000000))) else if n = 22 then (((-29805919:ℚ)/(250000000)), ((6879233:ℚ)/(1000000000))) else if n = 23 then (((-115206021:ℚ)/(1000000000)), ((599167:ℚ)/(50000000))) else if n = 24 then (((-1390787:ℚ)/(12500000)), ((16553307:ℚ)/(1000000000))) else if n = 25 then (((-26851847:ℚ)/(250000000)), ((20650317:ℚ)/(1000000000))) else if n = 26 then (((-12956007:ℚ)/(125000000)), ((4865451:ℚ)/(200000000))) else if n = 27 then (((-99990627:ℚ)/(1000000000)), ((13815003:ℚ)/(500000000))) else if n = 28 then (((-48219207:ℚ)/(500000000)), ((15299277:ℚ)/(500000000))) else if n = 29 then (((-46496487:ℚ)/(500000000)), ((6653569:ℚ)/(200000000))) else if n = 30 then (((-2241363:ℚ)/(25000000)), ((35668543:ℚ)/(1000000000))) else if n = 31 then (((-86422283:ℚ)/(1000000000)), ((7565527:ℚ)/(200000000))) else if n = 32 then (((-41647379:ℚ)/(500000000)), ((2485559:ℚ)/(62500000))) else if n = 33 then (((-16053981:ℚ)/(200000000)), ((20756779:ℚ)/(500000000))) else if n = 34 then (((-77345287:ℚ)/(1000000000)), ((43080201:ℚ)/(1000000000))) else if n = 35 then (((-37259107:ℚ)/(500000000)), ((8897109:ℚ)/(200000000))) else if n = 36 then (((-35892903:ℚ)/(500000000)), ((22872229:ℚ)/(500000000))) else if n = 37 then (((-69145081:ℚ)/(1000000000)), ((9374047:ℚ)/(200000000))) else if n = 38 then (((-4162063:ℚ)/(62500000)), ((11968701:ℚ)/(250000000))) else if n = 39 then (((-64126533:ℚ)/(1000000000)), ((24384437:ℚ)/(500000000))) else if n = 40 then (((-61742631:ℚ)/(1000000000)), ((49562077:ℚ)/(1000000000))) else if n = 41 then (((-11887661:ℚ)/(200000000)), ((5026311:ℚ)/(100000000))) else if n = 42 then (((-57210631:ℚ)/(1000000000)), ((50879821:ℚ)/(1000000000))) else if n = 43 then (((-55056751:ℚ)/(1000000000)), ((51419319:ℚ)/(1000000000))) else if n = 44 then (((-26486941:ℚ)/(500000000)), ((51888049:ℚ)/(1000000000))) else if n = 45 then (((-50959337:ℚ)/(1000000000)), ((3268241:ℚ)/(62500000))) else if n = 46 then (((-49010513:ℚ)/(1000000000)), ((1644877:ℚ)/(31250000))) else if n = 47 then (((-23562453:ℚ)/(500000000)), ((52925509:ℚ)/(1000000000))) else if n = 48 then (((-45300097:ℚ)/(1000000000)), ((10632923:ℚ)/(200000000))) else if n = 49 then (((-10883441:ℚ)/(250000000)), ((53357417:ℚ)/(1000000000))) else if n = 50 then (((-130699:ℚ)/(3125000)), ((26753799:ℚ)/(500000000))) else if n = 51 then (((-40167701:ℚ)/(1000000000)), ((10723707:ℚ)/(200000000))) else if n = 52 then (((-19281887:ℚ)/(500000000)), ((53693321:ℚ)/(1000000000))) else if n = 53 then (((-2313121:ℚ)/(62500000)), ((53734801:ℚ)/(1000000000))) else if n = 54 then (((-35504297:ℚ)/(1000000000)), ((26872787:ℚ)/(500000000))) else if n = 55 then (((-6809011:ℚ)/(200000000)), ((53728041:ℚ)/(1000000000))) else if n = 56 then (((-407881:ℚ)/(12500000)), ((5368441:ℚ)/(100000000))) else if n = 57 then (((-15629457:ℚ)/(500000000)), ((5361671:ℚ)/(100000000))) else if n = 58 then (((-1197151:ℚ)/(40000000)), ((53526817:ℚ)/(1000000000))) else if n = 59 then (((-28638547:ℚ)/(1000000000)), ((53416457:ℚ)/(1000000000))) else if n = 60 then (((-1095471:ℚ)/(40000000)), ((5328723:ℚ)/(100000000))) else if n = 61 then (((-3271509:ℚ)/(125000000)), ((415161:ℚ)/(7812500))) else if n = 62 then (((-24993101:ℚ)/(1000000000)), ((1324449:ℚ)/(25000000))) else if n = 63 then (((-23848593:ℚ)/(1000000000)), ((10560109:ℚ)/(200000000))) else if n = 64 then (((-22737323:ℚ)/(1000000000)), ((26304769:ℚ)/(500000000))) else  (0,0)) n else if i = 2 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((42904573:ℚ)/(100000000)), ((-374338647:ℚ)/(1000000000))) else if n = 3 then (((172130401:ℚ)/(1000000000)), ((-371654373:ℚ)/(1000000000))) else if n = 4 then (((43950829:ℚ)/(1000000000)), ((-160608457:ℚ)/(500000000))) else if n = 5 then (((-5129311:ℚ)/(200000000)), ((-8413471:ℚ)/(31250000))) else if n = 6 then (((-16318199:ℚ)/(250000000)), ((-223891861:ℚ)/(1000000000))) else if n = 7 then (((-88239761:ℚ)/(1000000000)), ((-185877071:ℚ)/(1000000000))) else if n = 8 then (((-5069351:ℚ)/(50000000)), ((-77134647:ℚ)/(500000000))) else if n = 9 then (((-10849813:ℚ)/(100000000)), ((-127946081:ℚ)/(1000000000))) else if n = 10 then (((-4471487:ℚ)/(40000000)), ((-52955991:ℚ)/(500000000))) else if n = 11 then (((-56303877:ℚ)/(500000000)), ((-21838529:ℚ)/(250000000))) else if n = 12 then (((-6988527:ℚ)/(62500000)), ((-14325149:ℚ)/(200000000))) else if n = 13 then (((-54985181:ℚ)/(500000000)), ((-5821549:ℚ)/(100000000))) else if n = 14 then (((-53719951:ℚ)/(500000000)), ((-5839779:ℚ)/(125000000))) else if n = 15 then (((-104475491:ℚ)/(1000000000)), ((-7362243:ℚ)/(200000000))) else if n = 16 then (((-101248663:ℚ)/(1000000000)), ((-28235513:ℚ)/(1000000000))) else if n = 17 then (((-97877989:ℚ)/(1000000000)), ((-2078183:ℚ)/(100000000))) else if n = 18 then (((-18889171:ℚ)/(200000000)), ((-7139841:ℚ)/(500000000))) else if n = 19 then (((-45504777:ℚ)/(500000000)), ((-4294603:ℚ)/(500000000))) else if n = 20 then (((-8760879:ℚ)/(100000000)), ((-3594829:ℚ)/(1000000000))) else if n = 21 then (((-84270801:ℚ)/(1000000000)), ((399797:ℚ)/(500000000))) else if n = 22 then (((-40506963:ℚ)/(500000000)), ((2337261:ℚ)/(500000000))) else if n = 23 then (((-77850103:ℚ)/(1000000000)), ((1619541:ℚ)/(200000000))) else if n = 24 then (((-74786673:ℚ)/(1000000000)), ((5563247:ℚ)/(500000000))) else if n = 25 then (((-71827649:ℚ)/(1000000000)), ((13809699:ℚ)/(1000000000))) else if n = 26 then (((-8621831:ℚ)/(125000000)), ((16189053:ℚ)/(1000000000))) else if n = 27 then (((-66227569:ℚ)/(1000000000)), ((4575099:ℚ)/(250000000))) else if n = 28 then (((-12717019:ℚ)/(200000000)), ((4034931:ℚ)/(200000000))) else if n = 29 then (((-30522521:ℚ)/(500000000)), ((10919303:ℚ)/(500000000))) else if n = 30 then (((-14651161:ℚ)/(250000000)), ((11657763:ℚ)/(500000000))) else if n = 31 then (((-56260751:ℚ)/(1000000000)), ((24625723:ℚ)/(1000000000))) else if n = 32 then (((-54009969:ℚ)/(1000000000)), ((25786969:ℚ)/(1000000000))) else if n = 33 then (((-2073951:ℚ)/(40000000)), ((26814871:ℚ)/(1000000000))) else if n = 34 then (((-24886797:ℚ)/(500000000)), ((2772317:ℚ)/(100000000))) else if n = 35 then (((-5972607:ℚ)/(125000000)), ((28524001:ℚ)/(1000000000))) else if n = 36 then (((-45867043:ℚ)/(1000000000)), ((5845621:ℚ)/(200000000))) else if n = 37 then (((-44028721:ℚ)/(1000000000)), ((932657:ℚ)/(31250000))) else if n = 38 then (((-42262549:ℚ)/(1000000000)), ((759581:ℚ)/(25000000))) else if n = 39 then (((-40565299:ℚ)/(1000000000)), ((30850319:ℚ)/(1000000000))) else if n = 40 then (((-38933873:ℚ)/(1000000000)), ((31253021:ℚ)/(1000000000))) else if n = 41 then (((-37365297:ℚ)/(1000000000)), ((31597401:ℚ)/(1000000000))) else if n = 42 then (((-17928361:ℚ)/(500000000)), ((31888891:ℚ)/(1000000000))) else if n = 43 then (((-4300679:ℚ)/(125000000)), ((32132371:ℚ)/(1000000000))) else if n = 44 then (((-8252209:ℚ)/(250000000)), ((16166119:ℚ)/(500000000))) else if n = 45 then (((-7916117:ℚ)/(250000000)), ((32492453:ℚ)/(1000000000))) else if n = 46 then (((-15184991:ℚ)/(500000000)), ((32616599:ℚ)/(1000000000))) else if n = 47 then (((-5824629:ℚ)/(200000000)), ((4088489:ℚ)/(125000000))) else if n = 48 then (((-27921837:ℚ)/(1000000000)), ((2048083:ℚ)/(62500000))) else if n = 49 then (((-26764043:ℚ)/(1000000000)), ((32803507:ℚ)/(1000000000))) else if n = 50 then (((-25647851:ℚ)/(1000000000)), ((32812869:ℚ)/(1000000000))) else if n = 51 then (((-4914289:ℚ)/(200000000)), ((32799609:ℚ)/(1000000000))) else if n = 52 then (((-23533099:ℚ)/(1000000000)), ((8191433:ℚ)/(250000000))) else if n = 53 then (((-901247:ℚ)/(40000000)), ((32713059:ℚ)/(1000000000))) else if n = 54 then (((-21564119:ℚ)/(1000000000)), ((32643257:ℚ)/(1000000000))) else if n = 55 then (((-412609:ℚ)/(20000000)), ((32557847:ℚ)/(1000000000))) else if n = 56 then (((-154131:ℚ)/(7812500)), ((32458219:ℚ)/(1000000000))) else if n = 57 then (((-3771547:ℚ)/(200000000)), ((8086411:ℚ)/(250000000))) else if n = 58 then (((-18016087:ℚ)/(1000000000)), ((3222129:ℚ)/(100000000))) else if n = 59 then (((-2150327:ℚ)/(125000000)), ((16043111:ℚ)/(500000000))) else if n = 60 then (((-1026011:ℚ)/(62500000)), ((31941421:ℚ)/(1000000000))) else if n = 61 then (((-7827839:ℚ)/(500000000)), ((31787787:ℚ)/(1000000000))) else if n = 62 then (((-14920081:ℚ)/(1000000000)), ((15813073:ℚ)/(500000000))) else if n = 63 then (((-14208401:ℚ)/(1000000000)), ((3932157:ℚ)/(125000000))) else if n = 64 then (((-6759847:ℚ)/(500000000)), ((31281819:ℚ)/(1000000000))) else  (0,0)) n else if i = 3 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((393436669:ℚ)/(1000000000)), ((-42908757:ℚ)/(125000000))) else if n = 3 then (((150043577:ℚ)/(1000000000)), ((-20247859:ℚ)/(62500000))) else if n = 4 then (((2309881:ℚ)/(62500000)), ((-54022029:ℚ)/(200000000))) else if n = 5 then (((-2097287:ℚ)/(100000000)), ((-110083933:ℚ)/(500000000))) else if n = 6 then (((-52175109:ℚ)/(1000000000)), ((-5592673:ℚ)/(31250000))) else if n = 7 then (((-69187411:ℚ)/(1000000000)), ((-145743291:ℚ)/(1000000000))) else if n = 8 then (((-39090041:ℚ)/(500000000)), ((-29739473:ℚ)/(250000000))) else if n = 9 then (((-329763:ℚ)/(4000000)), ((-24304499:ℚ)/(250000000))) else if n = 10 then (((-41914277:ℚ)/(500000000)), ((-79422783:ℚ)/(1000000000))) else if n = 11 then (((-5215239:ℚ)/(62500000)), ((-64730551:ℚ)/(1000000000))) else if n = 12 then (((-5122571:ℚ)/(62500000)), ((-1640671:ℚ)/(31250000))) else if n = 13 then (((-15961097:ℚ)/(200000000)), ((-21123489:ℚ)/(500000000))) else if n = 14 then (((-386251:ℚ)/(5000000)), ((-16795401:ℚ)/(500000000))) else if n = 15 then (((-37236857:ℚ)/(500000000)), ((-13120149:ℚ)/(500000000))) else if n = 16 then (((-71593617:ℚ)/(1000000000)), ((-4991381:ℚ)/(250000000))) else if n = 17 then (((-34343847:ℚ)/(500000000)), ((-455751:ℚ)/(31250000))) else if n = 18 then (((-32903633:ℚ)/(500000000)), ((-9949689:ℚ)/(1000000000))) else if n = 19 then (((-3149291:ℚ)/(50000000)), ((-5944413:ℚ)/(1000000000))) else if n = 20 then (((-60244713:ℚ)/(1000000000)), ((-494401:ℚ)/(200000000))) else if n = 21 then (((-28798491:ℚ)/(500000000)), ((546503:ℚ)/(1000000000))) else if n = 22 then (((-27524969:ℚ)/(500000000)), ((1588197:ℚ)/(500000000))) else if n = 23 then (((-52606961:ℚ)/(1000000000)), ((2735999:ℚ)/(500000000))) else if n = 24 then (((-25134359:ℚ)/(500000000)), ((3739401:ℚ)/(500000000))) else if n = 25 then (((-12008511:ℚ)/(250000000)), ((9235103:ℚ)/(1000000000))) else if n = 26 then (((-22950271:ℚ)/(500000000)), ((2693331:ℚ)/(250000000))) else if n = 27 then (((-21932511:ℚ)/(500000000)), ((2424209:ℚ)/(200000000))) else if n = 28 then (((-41923793:ℚ)/(1000000000)), ((13301829:ℚ)/(1000000000))) else if n = 29 then (((-5009111:ℚ)/(125000000)), ((14335907:ℚ)/(1000000000))) else if n = 30 then (((-38308211:ℚ)/(1000000000)), ((7620353:ℚ)/(500000000))) else if n = 31 then (((-2289103:ℚ)/(62500000)), ((160313:ℚ)/(10000000))) else if n = 32 then (((-35021133:ℚ)/(1000000000)), ((16720781:ℚ)/(1000000000))) else if n = 33 then (((-2093169:ℚ)/(62500000)), ((17320541:ℚ)/(1000000000))) else if n = 34 then (((-32030531:ℚ)/(1000000000)), ((17840541:ℚ)/(1000000000))) else if n = 35 then (((-15318471:ℚ)/(500000000)), ((18289503:ℚ)/(1000000000))) else if n = 36 then (((-457913:ℚ)/(15625000)), ((2334387:ℚ)/(125000000))) else if n = 37 then (((-14017833:ℚ)/(500000000)), ((9502037:ℚ)/(500000000))) else if n = 38 then (((-670537:ℚ)/(25000000)), ((19282403:ℚ)/(1000000000))) else if n = 39 then (((-5132177:ℚ)/(200000000)), ((121971:ℚ)/(6250000))) else if n = 40 then (((-24551053:ℚ)/(1000000000)), ((3941527:ℚ)/(200000000))) else if n = 41 then (((-23489321:ℚ)/(1000000000)), ((19863391:ℚ)/(1000000000))) else if n = 42 then (((-898927:ℚ)/(40000000)), ((19986339:ℚ)/(1000000000))) else if n = 43 then (((-2687531:ℚ)/(125000000)), ((1254987:ℚ)/(62500000))) else if n = 44 then (((-2571039:ℚ)/(125000000)), ((20146711:ℚ)/(1000000000))) else if n = 45 then (((-19675267:ℚ)/(1000000000)), ((20189749:ℚ)/(1000000000))) else if n = 46 then (((-18819141:ℚ)/(1000000000)), ((4042257:ℚ)/(200000000))) else if n = 47 then (((-8999037:ℚ)/(500000000)), ((1263341:ℚ)/(62500000))) else if n = 48 then (((-3442063:ℚ)/(200000000)), ((10099093:ℚ)/(500000000))) else if n = 49 then (((-2056777:ℚ)/(125000000)), ((2520901:ℚ)/(125000000))) else if n = 50 then (((-7864113:ℚ)/(500000000)), ((20122083:ℚ)/(1000000000))) else if n = 51 then (((-93943:ℚ)/(6250000)), ((10032113:ℚ)/(500000000))) else if n = 52 then (((-14360803:ℚ)/(1000000000)), ((1999491:ℚ)/(100000000))) else if n = 53 then (((-3429173:ℚ)/(250000000)), ((4978823:ℚ)/(250000000))) else if n = 54 then (((-6548661:ℚ)/(500000000)), ((9913209:ℚ)/(500000000))) else if n = 55 then (((-390673:ℚ)/(31250000)), ((493231:ℚ)/(25000000))) else if n = 56 then (((-11928243:ℚ)/(1000000000)), ((2453077:ℚ)/(125000000))) else if n = 57 then (((-11376409:ℚ)/(1000000000)), ((19513333:ℚ)/(1000000000))) else if n = 58 then (((-542253:ℚ)/(50000000)), ((193961:ℚ)/(10000000))) else if n = 59 then (((-413331:ℚ)/(40000000)), ((9636783:ℚ)/(500000000))) else if n = 60 then (((-9840181:ℚ)/(1000000000)), ((19146321:ℚ)/(1000000000))) else if n = 61 then (((-4682477:ℚ)/(500000000)), ((190149:ℚ)/(10000000))) else if n = 62 then (((-2226703:ℚ)/(250000000)), ((4719949:ℚ)/(250000000))) else if n = 63 then (((-8465013:ℚ)/(1000000000)), ((9370727:ℚ)/(500000000))) else if n = 64 then (((-8038857:ℚ)/(1000000000)), ((465007:ℚ)/(25000000))) else  (0,0)) n else if i = 4 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((97606529:ℚ)/(200000000)), ((-234694403:ℚ)/(500000000))) else if n = 3 then (((188288781:ℚ)/(1000000000)), ((-252541571:ℚ)/(500000000))) else if n = 4 then (((2231253:ℚ)/(125000000)), ((-45815427:ℚ)/(100000000))) else if n = 5 then (((-20842019:ℚ)/(250000000)), ((-98932661:ℚ)/(250000000))) else if n = 6 then (((-72594669:ℚ)/(500000000)), ((-13395113:ℚ)/(40000000))) else if n = 7 then (((-183255323:ℚ)/(1000000000)), ((-280052591:ℚ)/(1000000000))) else if n = 8 then (((-206341161:ℚ)/(1000000000)), ((-231972923:ℚ)/(1000000000))) else if n = 9 then (((-219656383:ℚ)/(1000000000)), ((-95101529:ℚ)/(500000000))) else if n = 10 then (((-226437947:ℚ)/(1000000000)), ((-153997483:ℚ)/(1000000000))) else if n = 11 then (((-114386171:ℚ)/(500000000)), ((-122588757:ℚ)/(1000000000))) else if n = 12 then (((-114022559:ℚ)/(500000000)), ((-47640551:ℚ)/(500000000))) else if n = 13 then (((-112599493:ℚ)/(500000000)), ((-35736711:ℚ)/(500000000))) else if n = 14 then (((-110444101:ℚ)/(500000000)), ((-50656829:ℚ)/(1000000000))) else if n = 15 then (((-10778711:ℚ)/(50000000)), ((-648077:ℚ)/(20000000))) else if n = 16 then (((-104793393:ℚ)/(500000000)), ((-2044517:ℚ)/(125000000))) else if n = 17 then (((-101581957:ℚ)/(500000000)), ((-553231:ℚ)/(250000000))) else if n = 18 then (((-98239371:ℚ)/(500000000)), ((10278943:ℚ)/(1000000000))) else if n = 19 then (((-94828907:ℚ)/(500000000)), ((21333333:ℚ)/(1000000000))) else if n = 20 then (((-45698467:ℚ)/(250000000)), ((15565821:ℚ)/(500000000))) else if n = 21 then (((-7038193:ℚ)/(40000000)), ((19914211:ℚ)/(500000000))) else if n = 22 then (((-84595109:ℚ)/(500000000)), ((380447:ℚ)/(8000000))) else if n = 23 then (((-162535887:ℚ)/(1000000000)), ((54427591:ℚ)/(1000000000))) else if n = 24 then (((-31203479:ℚ)/(200000000)), ((60541557:ℚ)/(1000000000))) else if n = 25 then (((-37413139:ℚ)/(250000000)), ((65982617:ℚ)/(1000000000))) else if n = 26 then (((-143453333:ℚ)/(1000000000)), ((3541227:ℚ)/(50000000))) else if n = 27 then (((-137427239:ℚ)/(1000000000)), ((37565827:ℚ)/(500000000))) else if n = 28 then (((-8223653:ℚ)/(62500000)), ((2467509:ℚ)/(31250000))) else if n = 29 then (((-125908569:ℚ)/(1000000000)), ((41179943:ℚ)/(500000000))) else if n = 30 then (((-60208653:ℚ)/(500000000)), ((42687007:ℚ)/(500000000))) else if n = 31 then (((-57551461:ℚ)/(500000000)), ((88041157:ℚ)/(1000000000))) else if n = 32 then (((-109962621:ℚ)/(1000000000)), ((9039539:ℚ)/(100000000))) else if n = 33 then (((-52496409:ℚ)/(500000000)), ((5779187:ℚ)/(62500000))) else if n = 34 then (((-100189377:ℚ)/(1000000000)), ((94282919:ℚ)/(1000000000))) else if n = 35 then (((-95547781:ℚ)/(1000000000)), ((95867221:ℚ)/(1000000000))) else if n = 36 then (((-91063249:ℚ)/(1000000000)), ((97241413:ℚ)/(1000000000))) else if n = 37 then (((-21682713:ℚ)/(250000000)), ((98424781:ℚ)/(1000000000))) else if n = 38 then (((-10318201:ℚ)/(125000000)), ((19886929:ℚ)/(200000000))) else if n = 39 then (((-15700499:ℚ)/(200000000)), ((100286601:ℚ)/(1000000000))) else if n = 40 then (((-74596559:ℚ)/(1000000000)), ((100994687:ℚ)/(1000000000))) else if n = 41 then (((-70822893:ℚ)/(1000000000)), ((101571601:ℚ)/(1000000000))) else if n = 42 then (((-16794177:ℚ)/(250000000)), ((51014413:ℚ)/(500000000))) else if n = 43 then (((-63653317:ℚ)/(1000000000)), ((102376761:ℚ)/(1000000000))) else if n = 44 then (((-60248173:ℚ)/(1000000000)), ((51312423:ℚ)/(500000000))) else if n = 45 then (((-5695687:ℚ)/(100000000)), ((102781659:ℚ)/(1000000000))) else if n = 46 then (((-1680473:ℚ)/(31250000)), ((102855001:ℚ)/(1000000000))) else if n = 47 then (((-25349429:ℚ)/(500000000)), ((102851989:ℚ)/(1000000000))) else if n = 48 then (((-5965509:ℚ)/(125000000)), ((25694777:ℚ)/(250000000))) else if n = 49 then (((-44846959:ℚ)/(1000000000)), ((20528457:ℚ)/(200000000))) else if n = 50 then (((-42063847:ℚ)/(1000000000)), ((102446941:ℚ)/(1000000000))) else if n = 51 then (((-7874243:ℚ)/(200000000)), ((20439607:ℚ)/(200000000))) else if n = 52 then (((-18382839:ℚ)/(500000000)), ((101900111:ℚ)/(1000000000))) else if n = 53 then (((-3424399:ℚ)/(100000000)), ((101557337:ℚ)/(1000000000))) else if n = 54 then (((-15901517:ℚ)/(500000000)), ((101173541:ℚ)/(1000000000))) else if n = 55 then (((-29439831:ℚ)/(1000000000)), ((20150449:ℚ)/(200000000))) else if n = 56 then (((-5430303:ℚ)/(200000000)), ((50148341:ℚ)/(500000000))) else if n = 57 then (((-12467673:ℚ)/(500000000)), ((3992393:ℚ)/(40000000))) else if n = 58 then (((-5697173:ℚ)/(250000000)), ((4964721:ℚ)/(50000000))) else if n = 59 then (((-258863:ℚ)/(12500000)), ((98752991:ℚ)/(1000000000))) else if n = 60 then (((-9346989:ℚ)/(500000000)), ((24546969:ℚ)/(250000000))) else if n = 61 then (((-4185297:ℚ)/(250000000)), ((48800609:ℚ)/(500000000))) else if n = 62 then (((-742423:ℚ)/(50000000)), ((96995013:ℚ)/(1000000000))) else if n = 63 then (((-13013663:ℚ)/(1000000000)), ((96371091:ℚ)/(1000000000))) else if n = 64 then (((-702173:ℚ)/(62500000)), ((23932789:ℚ)/(250000000))) else  (0,0)) n else if i = 5 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((27970493:ℚ)/(62500000)), ((-53803929:ℚ)/(125000000))) else if n = 3 then (((32825721:ℚ)/(200000000)), ((-440273673:ℚ)/(1000000000))) else if n = 4 then (((7505009:ℚ)/(500000000)), ((-192630139:ℚ)/(500000000))) else if n = 5 then (((-4260971:ℚ)/(62500000)), ((-8090371:ℚ)/(25000000))) else if n = 6 then (((-116055527:ℚ)/(1000000000)), ((-66920239:ℚ)/(250000000))) else if n = 7 then (((-143687617:ℚ)/(1000000000)), ((-219584831:ℚ)/(1000000000))) else if n = 8 then (((-159110787:ℚ)/(1000000000)), ((-44718893:ℚ)/(250000000))) else if n = 9 then (((-166902761:ℚ)/(1000000000)), ((-2258173:ℚ)/(15625000))) else if n = 10 then (((-169804509:ℚ)/(1000000000)), ((-3608807:ℚ)/(31250000))) else if n = 11 then (((-169523311:ℚ)/(1000000000)), ((-22709969:ℚ)/(250000000))) else if n = 12 then (((-83578221:ℚ)/(500000000)), ((-13968157:ℚ)/(200000000))) else if n = 13 then (((-163426891:ℚ)/(1000000000)), ((-51868257:ℚ)/(1000000000))) else if n = 14 then (((-39705121:ℚ)/(250000000)), ((-36422687:ℚ)/(1000000000))) else if n = 15 then (((-153668703:ℚ)/(1000000000)), ((-23098573:ℚ)/(1000000000))) else if n = 16 then (((-74100119:ℚ)/(500000000)), ((-11565537:ℚ)/(1000000000))) else if n = 17 then (((-142574041:ℚ)/(1000000000)), ((-1552959:ℚ)/(1000000000))) else if n = 18 then (((-136900963:ℚ)/(1000000000)), ((895261:ℚ)/(125000000))) else if n = 19 then (((-131258227:ℚ)/(1000000000)), ((2952871:ℚ)/(200000000))) else if n = 20 then (((-125699303:ℚ)/(1000000000)), ((2675983:ℚ)/(125000000))) else if n = 21 then (((-30065177:ℚ)/(250000000)), ((27221727:ℚ)/(1000000000))) else if n = 22 then (((-114966793:ℚ)/(1000000000)), ((32314791:ℚ)/(1000000000))) else if n = 23 then (((-10983311:ℚ)/(100000000)), ((18389637:ℚ)/(500000000))) else if n = 24 then (((-52434439:ℚ)/(500000000)), ((20346849:ℚ)/(500000000))) else if n = 25 then (((-100078697:ℚ)/(1000000000)), ((44125237:ℚ)/(1000000000))) else if n = 26 then (((-19092771:ℚ)/(200000000)), ((5891449:ℚ)/(125000000))) else if n = 27 then (((-18204651:ℚ)/(200000000)), ((49762537:ℚ)/(1000000000))) else if n = 28 then (((-86754101:ℚ)/(1000000000)), ((6507647:ℚ)/(125000000))) else if n = 29 then (((-82652413:ℚ)/(1000000000)), ((27032487:ℚ)/(500000000))) else if n = 30 then (((-78713413:ℚ)/(1000000000)), ((55806599:ℚ)/(1000000000))) else if n = 31 then (((-74931797:ℚ)/(1000000000)), ((57314633:ℚ)/(1000000000))) else if n = 32 then (((-35650969:ℚ)/(500000000)), ((58614157:ℚ)/(1000000000))) else if n = 33 then (((-33909029:ℚ)/(500000000)), ((29863623:ℚ)/(500000000))) else if n = 34 then (((-8059291:ℚ)/(125000000)), ((485387:ℚ)/(8000000))) else if n = 35 then (((-61264953:ℚ)/(1000000000)), ((3841861:ℚ)/(62500000))) else if n = 36 then (((-29092117:ℚ)/(500000000)), ((62131729:ℚ)/(1000000000))) else if n = 37 then (((-11045323:ℚ)/(200000000)), ((3133641:ℚ)/(50000000))) else if n = 38 then (((-52386697:ℚ)/(1000000000)), ((15776287:ℚ)/(250000000))) else if n = 39 then (((-12414819:ℚ)/(250000000)), ((63439511:ℚ)/(1000000000))) else if n = 40 then (((-23519673:ℚ)/(500000000)), ((63685569:ℚ)/(1000000000))) else if n = 41 then (((-8904421:ℚ)/(200000000)), ((31925987:ℚ)/(500000000))) else if n = 42 then (((-42102953:ℚ)/(1000000000)), ((31973247:ℚ)/(500000000))) else if n = 43 then (((-39777503:ℚ)/(1000000000)), ((63976111:ℚ)/(1000000000))) else if n = 44 then (((-938539:ℚ)/(25000000)), ((63947111:ℚ)/(1000000000))) else if n = 45 then (((-1769557:ℚ)/(50000000)), ((3991573:ℚ)/(62500000))) else if n = 46 then (((-833061:ℚ)/(25000000)), ((15933849:ℚ)/(250000000))) else if n = 47 then (((-7832961:ℚ)/(250000000)), ((31781213:ℚ)/(500000000))) else if n = 48 then (((-14707957:ℚ)/(500000000)), ((63350447:ℚ)/(1000000000))) else if n = 49 then (((-1723211:ℚ)/(62500000)), ((63103261:ℚ)/(1000000000))) else if n = 50 then (((-25795131:ℚ)/(1000000000)), ((7853039:ℚ)/(125000000))) else if n = 51 then (((-24084217:ℚ)/(1000000000)), ((15629183:ℚ)/(250000000))) else if n = 52 then (((-2804479:ℚ)/(125000000)), ((7772921:ℚ)/(125000000))) else if n = 53 then (((-20847301:ℚ)/(1000000000)), ((61826809:ℚ)/(1000000000))) else if n = 54 then (((-150907:ℚ)/(7812500)), ((30724707:ℚ)/(500000000))) else if n = 55 then (((-17839799:ℚ)/(1000000000)), ((12210667:ℚ)/(200000000))) else if n = 56 then (((-16416121:ℚ)/(1000000000)), ((3032027:ℚ)/(50000000))) else if n = 57 then (((-47009:ℚ)/(3125000)), ((12042563:ℚ)/(200000000))) else if n = 58 then (((-13718003:ℚ)/(1000000000)), ((59771801:ℚ)/(1000000000))) else if n = 59 then (((-2487903:ℚ)/(200000000)), ((3707437:ℚ)/(62500000))) else if n = 60 then (((-560277:ℚ)/(50000000)), ((58855757:ℚ)/(1000000000))) else if n = 61 then (((-10014287:ℚ)/(1000000000)), ((1167667:ℚ)/(20000000))) else if n = 62 then (((-1772811:ℚ)/(200000000)), ((57902917:ℚ)/(1000000000))) else if n = 63 then (((-7753219:ℚ)/(1000000000)), ((14353877:ℚ)/(250000000))) else if n = 64 then (((-3340117:ℚ)/(500000000)), ((11384417:ℚ)/(200000000))) else  (0,0)) n else if i = 6 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((410384891:ℚ)/(1000000000)), ((-394707371:ℚ)/(1000000000))) else if n = 3 then (((71534273:ℚ)/(500000000)), ((-383780197:ℚ)/(1000000000))) else if n = 4 then (((3155467:ℚ)/(250000000)), ((-161981993:ℚ)/(500000000))) else if n = 5 then (((-6968949:ℚ)/(125000000)), ((-516877:ℚ)/(1953125))) else if n = 6 then (((-5797983:ℚ)/(62500000)), ((-106983939:ℚ)/(500000000))) else if n = 7 then (((-56331599:ℚ)/(500000000)), ((-86086507:ℚ)/(500000000))) else if n = 8 then (((-122691191:ℚ)/(1000000000)), ((-5517277:ℚ)/(40000000))) else if n = 9 then (((-63409337:ℚ)/(500000000)), ((-109813787:ℚ)/(1000000000))) else if n = 10 then (((-63667707:ℚ)/(500000000)), ((-5412447:ℚ)/(62500000))) else if n = 11 then (((-25123801:ℚ)/(200000000)), ((-8414193:ℚ)/(125000000))) else if n = 12 then (((-122525213:ℚ)/(1000000000)), ((-51193097:ℚ)/(1000000000))) else if n = 13 then (((-59299441:ℚ)/(500000000)), ((-37640793:ℚ)/(1000000000))) else if n = 14 then (((-14274159:ℚ)/(125000000)), ((-26188219:ℚ)/(1000000000))) else if n = 15 then (((-54770161:ℚ)/(500000000)), ((-1029091:ℚ)/(62500000))) else if n = 16 then (((-104793393:ℚ)/(1000000000)), ((-8178069:ℚ)/(1000000000))) else if n = 17 then (((-4002159:ℚ)/(40000000)), ((-544909:ℚ)/(500000000))) else if n = 18 then (((-95388811:ℚ)/(1000000000)), ((623793:ℚ)/(125000000))) else if n = 19 then (((-90841091:ℚ)/(1000000000)), ((1277263:ℚ)/(125000000))) else if n = 20 then (((-43218941:ℚ)/(500000000)), ((3680311:ℚ)/(250000000))) else if n = 21 then (((-82195181:ℚ)/(1000000000)), ((18605367:ℚ)/(1000000000))) else if n = 22 then (((-1953033:ℚ)/(25000000)), ((1372393:ℚ)/(62500000))) else if n = 23 then (((-37109689:ℚ)/(500000000)), ((6213369:ℚ)/(250000000))) else if n = 24 then (((-35244407:ℚ)/(500000000)), ((13676367:ℚ)/(500000000))) else if n = 25 then (((-66926659:ℚ)/(1000000000)), ((1180333:ℚ)/(40000000))) else if n = 26 then (((-6352831:ℚ)/(100000000)), ((31364647:ℚ)/(1000000000))) else if n = 27 then (((-3014407:ℚ)/(50000000)), ((32959607:ℚ)/(1000000000))) else if n = 28 then (((-57199897:ℚ)/(1000000000)), ((6865137:ℚ)/(200000000))) else if n = 29 then (((-27128501:ℚ)/(500000000)), ((8872709:ℚ)/(250000000))) else if n = 30 then (((-51452749:ℚ)/(1000000000)), ((36479207:ℚ)/(1000000000))) else if n = 31 then (((-24390233:ℚ)/(500000000)), ((9327931:ℚ)/(250000000))) else if n = 32 then (((-46233587:ℚ)/(1000000000)), ((38006579:ℚ)/(1000000000))) else if n = 33 then (((-10951437:ℚ)/(250000000)), ((602807:ℚ)/(15625000))) else if n = 34 then (((-8298163:ℚ)/(200000000)), ((39044807:ℚ)/(1000000000))) else if n = 35 then (((-7856581:ℚ)/(200000000)), ((39414237:ℚ)/(1000000000))) else if n = 36 then (((-7435283:ℚ)/(200000000)), ((39698641:ℚ)/(1000000000))) else if n = 37 then (((-17583009:ℚ)/(500000000)), ((7981491:ℚ)/(200000000))) else if n = 38 then (((-33246663:ℚ)/(1000000000)), ((8009803:ℚ)/(200000000))) else if n = 39 then (((-7853393:ℚ)/(250000000)), ((20065351:ℚ)/(500000000))) else if n = 40 then (((-7415557:ℚ)/(250000000)), ((40159059:ℚ)/(1000000000))) else if n = 41 then (((-3498547:ℚ)/(125000000)), ((313593:ℚ)/(7812500))) else if n = 42 then (((-13193997:ℚ)/(500000000)), ((20039209:ℚ)/(500000000))) else if n = 43 then (((-12428649:ℚ)/(500000000)), ((2498701:ℚ)/(62500000))) else if n = 44 then (((-23392721:ℚ)/(1000000000)), ((39846423:ℚ)/(1000000000))) else if n = 45 then (((-21990899:ℚ)/(1000000000)), ((3968373:ℚ)/(100000000))) else if n = 46 then (((-2064867:ℚ)/(100000000)), ((987361:ℚ)/(25000000))) else if n = 47 then (((-19363049:ℚ)/(1000000000)), ((19640757:ℚ)/(500000000))) else if n = 48 then (((-9065613:ℚ)/(500000000)), ((610119:ℚ)/(15625000))) else if n = 49 then (((-16950557:ℚ)/(1000000000)), ((19397569:ℚ)/(500000000))) else if n = 50 then (((-15818543:ℚ)/(1000000000)), ((9631557:ℚ)/(250000000))) else if n = 51 then (((-7366417:ℚ)/(500000000)), ((38242829:ℚ)/(1000000000))) else if n = 52 then (((-13691207:ℚ)/(1000000000)), ((37946683:ℚ)/(1000000000))) else if n = 53 then (((-12691571:ℚ)/(1000000000)), ((37639369:ℚ)/(1000000000))) else if n = 54 then (((-11731947:ℚ)/(1000000000)), ((3732231:ℚ)/(100000000))) else if n = 55 then (((-10810473:ℚ)/(1000000000)), ((4624599:ℚ)/(125000000))) else if n = 56 then (((-9925377:ℚ)/(1000000000)), ((1466559:ℚ)/(40000000))) else if n = 57 then (((-9075001:ℚ)/(1000000000)), ((2270307:ℚ)/(62500000))) else if n = 58 then (((-8257763:ℚ)/(1000000000)), ((4497569:ℚ)/(125000000))) else if n = 59 then (((-3736087:ℚ)/(500000000)), ((17815879:ℚ)/(500000000))) else if n = 60 then (((-6716823:ℚ)/(1000000000)), ((35279307:ℚ)/(1000000000))) else if n = 61 then (((-5990373:ℚ)/(1000000000)), ((272843:ℚ)/(7812500))) else if n = 62 then (((-1322889:ℚ)/(250000000)), ((34566187:ℚ)/(1000000000))) else if n = 63 then (((-577397:ℚ)/(125000000)), ((2137921:ℚ)/(62500000))) else if n = 64 then (((-3972091:ℚ)/(1000000000)), ((16923037:ℚ)/(500000000))) else  (0,0)) n else if i = 7 then (fun n : ℕ => if n = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if n = 2 then (((75264921:ℚ)/(200000000)), ((-1447793:ℚ)/(4000000))) else if n = 3 then (((124710783:ℚ)/(1000000000)), ((-334535651:ℚ)/(1000000000))) else if n = 4 then (((10613681:ℚ)/(1000000000)), ((-68105039:ℚ)/(250000000))) else if n = 5 then (((-22795861:ℚ)/(500000000)), ((-216414289:ℚ)/(1000000000))) else if n = 6 then (((-926911:ℚ)/(12500000)), ((-171032901:ℚ)/(1000000000))) else if n = 7 then (((-44168723:ℚ)/(500000000)), ((-2699963:ℚ)/(20000000))) else if n = 8 then (((-94607841:ℚ)/(1000000000)), ((-26590013:ℚ)/(250000000))) else if n = 9 then (((-96361353:ℚ)/(1000000000)), ((-83440429:ℚ)/(1000000000))) else if n = 10 then (((-95488093:ℚ)/(1000000000)), ((-64940203:ℚ)/(1000000000))) else if n = 11 then (((-93085333:ℚ)/(1000000000)), ((-49880223:ℚ)/(1000000000))) else if n = 12 then (((-89810643:ℚ)/(1000000000)), ((-37524401:ℚ)/(1000000000))) else if n = 13 then (((-6724:ℚ)/(78125)), ((-27315919:ℚ)/(1000000000))) else if n = 14 then (((-82105927:ℚ)/(1000000000)), ((-18829553:ℚ)/(1000000000))) else if n = 15 then (((-78084099:ℚ)/(1000000000)), ((-1467143:ℚ)/(125000000))) else if n = 16 then (((-1852503:ℚ)/(25000000)), ((-5782769:ℚ)/(1000000000))) else if n = 17 then (((-7021473:ℚ)/(100000000)), ((-239:ℚ)/(312500))) else if n = 18 then (((-66464291:ℚ)/(1000000000)), ((3477133:ℚ)/(1000000000))) else if n = 19 then (((-62869229:ℚ)/(1000000000)), ((883967:ℚ)/(125000000))) else if n = 20 then (((-59439533:ℚ)/(1000000000)), ((5061577:ℚ)/(500000000))) else if n = 21 then (((-56178347:ℚ)/(1000000000)), ((6358151:ℚ)/(500000000))) else if n = 22 then (((-26542189:ℚ)/(500000000)), ((7460461:ℚ)/(500000000))) else if n = 23 then (((-5015351:ℚ)/(100000000)), ((8397329:ℚ)/(500000000))) else if n = 24 then (((-5922483:ℚ)/(125000000)), ((18385453:ℚ)/(1000000000))) else if n = 25 then (((-44756553:ℚ)/(1000000000)), ((9866703:ℚ)/(500000000))) else if n = 26 then (((-42276171:ℚ)/(1000000000)), ((834889:ℚ)/(40000000))) else if n = 27 then (((-19965557:ℚ)/(500000000)), ((21830393:ℚ)/(1000000000))) else if n = 28 then (((-18856909:ℚ)/(500000000)), ((22632079:ℚ)/(1000000000))) else if n = 29 then (((-17808447:ℚ)/(500000000)), ((23297883:ℚ)/(1000000000))) else if n = 30 then (((-1681661:ℚ)/(50000000)), ((11922717:ℚ)/(500000000))) else if n = 31 then (((-6351199:ℚ)/(200000000)), ((12144933:ℚ)/(500000000))) else if n = 32 then (((-7494693:ℚ)/(250000000)), ((12322109:ℚ)/(500000000))) else if n = 33 then (((-28295467:ℚ)/(1000000000)), ((24919769:ℚ)/(1000000000))) else if n = 34 then (((-26700359:ℚ)/(1000000000)), ((25126293:ℚ)/(1000000000))) else if n = 35 then (((-25188083:ℚ)/(1000000000)), ((25272291:ℚ)/(1000000000))) else if n = 36 then (((-11876807:ℚ)/(500000000)), ((25365173:ℚ)/(1000000000))) else if n = 37 then (((-22392263:ℚ)/(1000000000)), ((25411413:ℚ)/(1000000000))) else if n = 38 then (((-5274911:ℚ)/(250000000)), ((6354171:ℚ)/(250000000))) else if n = 39 then (((-3974333:ℚ)/(200000000)), ((5077193:ℚ)/(200000000))) else if n = 40 then (((-4676127:ℚ)/(250000000)), ((5064727:ℚ)/(200000000))) else if n = 41 then (((-17594613:ℚ)/(1000000000)), ((504671:ℚ)/(20000000))) else if n = 42 then (((-516833:ℚ)/(31250000)), ((25119119:ℚ)/(1000000000))) else if n = 43 then (((-7766769:ℚ)/(500000000)), ((24983353:ℚ)/(1000000000))) else if n = 44 then (((-7288181:ℚ)/(500000000)), ((6207229:ℚ)/(250000000))) else if n = 45 then (((-13664427:ℚ)/(1000000000)), ((986327:ℚ)/(40000000))) else if n = 46 then (((-1599401:ℚ)/(125000000)), ((12236613:ℚ)/(500000000))) else if n = 47 then (((-1495793:ℚ)/(125000000)), ((758623:ℚ)/(31250000))) else if n = 48 then (((-11175631:ℚ)/(1000000000)), ((4813593:ℚ)/(200000000))) else if n = 49 then (((-10421001:ℚ)/(1000000000)), ((23850791:ℚ)/(1000000000))) else if n = 50 then (((-388021:ℚ)/(40000000)), ((2362573:ℚ)/(100000000))) else if n = 51 then (((-9012391:ℚ)/(1000000000)), ((11696979:ℚ)/(500000000))) else if n = 52 then (((-4177451:ℚ)/(500000000)), ((926261:ℚ)/(40000000))) else if n = 53 then (((-3863233:ℚ)/(500000000)), ((11457183:ℚ)/(500000000))) else if n = 54 then (((-7125591:ℚ)/(1000000000)), ((11334159:ℚ)/(500000000))) else if n = 55 then (((-52407:ℚ)/(8000000)), ((2802391:ℚ)/(125000000))) else if n = 56 then (((-6000999:ℚ)/(1000000000)), ((11083733:ℚ)/(500000000))) else if n = 57 then (((-218989:ℚ)/(40000000)), ((21913927:ℚ)/(1000000000))) else if n = 58 then (((-4970887:ℚ)/(1000000000)), ((21659047:ℚ)/(1000000000))) else if n = 59 then (((-4488389:ℚ)/(1000000000)), ((21403301:ℚ)/(1000000000))) else if n = 60 then (((-4026197:ℚ)/(1000000000)), ((4229423:ℚ)/(200000000))) else if n = 61 then (((-3583337:ℚ)/(1000000000)), ((20890871:ℚ)/(1000000000))) else if n = 62 then (((-315889:ℚ)/(100000000)), ((20634907:ℚ)/(1000000000))) else if n = 63 then (((-275199:ℚ)/(100000000)), ((10189763:ℚ)/(500000000))) else if n = 64 then (((-2361819:ℚ)/(1000000000)), ((5031249:ℚ)/(250000000))) else  (0,0)) n else (0,0)
    let sigOf : ℕ → ℚ := fun i => if i = 0 ∨ i = 4 then (9/16:ℚ) else if i = 1 ∨ i = 5 then (11/16:ℚ) else if i = 2 ∨ i = 6 then (13/16:ℚ) else (15/16:ℚ)
    let tOf : ℕ → ℚ := fun i => if i < 4 then (207/200:ℚ) else (221/200:ℚ)
    let csigOf : ℕ → ℚ := fun i => if i = 0 ∨ i = 4 then (2/3:ℚ) else if i = 1 ∨ i = 5 then (8/13:ℚ) else if i = 2 ∨ i = 6 then (4/7:ℚ) else (8/15:ℚ)
    ∀ (i : Fin 8) (j : Fin 3) (χ : DirichletCharacter ℂ 15),
      (∀ a : ℕ, a ∈ Finset.Icc 1 15 →
        (((wOf j.val a).1 : ℂ) + ((wOf j.val a).2 : ℂ) * Complex.I) = χ a) →
      ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → 1 < s.im → s.im ≤ (114/100 : ℝ) →
      (((sigOf i.val : ℚ) : ℝ) - 1/16 ≤ s.re) → (s.re ≤ ((sigOf i.val : ℚ) : ℝ) + 1/16) →
      ‖s - (((sigOf i.val : ℚ) : ℂ) + ((tOf i.val : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 →
      (((tOf i.val : ℚ) : ℝ) - 7/200 ≤ s.im) → (s.im ≤ ((tOf i.val : ℚ) : ℝ) + 7/200) →
      1/(s.re + 1) ≤ ((csigOf i.val : ℚ) : ℝ) →
      ‖s‖ * ‖s + 1‖ / 12 * (15 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 15 : Finset ℕ), ‖χ a‖ * ((3 : ℝ) + (a : ℝ)  / 15) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(15 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 15 : Finset ℕ), χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ)  / 15) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ)  / 15) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ)  / 15) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ)  / 15) ^ (-s - 1) / 12)‖ := by
  intro wOf BtabAll sigOf tOf csigOf i j χ hrow s hsre0 hsre1 hsim0 hsimTb hσc0 hσc1 hcell htc0 htc1 hCσ
  have hs1 : s ≠ 1 := by
    intro h; have hi := congrArg Complex.im h; simp at hi; linarith
  have hsim57 : s.im ≤ 57/10 := hsimTb.trans (by norm_num)
  have hsimTb' : s.im ≤ ((114/100 : ℚ) : ℝ) := by
    norm_num at hsimTb ⊢
    exact hsimTb
  have hσ0 : (1/2 : ℚ) ≤ sigOf i.val := by fin_cases i <;> norm_num [sigOf]
  have hσ1 : sigOf i.val ≤ (1 : ℚ) := by fin_cases i <;> norm_num [sigOf]
  have ht1 : (1 : ℚ) ≤ tOf i.val := by fin_cases i <;> norm_num [tOf]
  have ht6 : tOf i.val ≤ 57/10 := by fin_cases i <;> norm_num [tOf]
  have hB : ∀ n : ℕ, 2 ≤ n → n ≤ 64 →
      ‖(n : ℂ)^(-(((sigOf i.val : ℚ) : ℂ) + ((tOf i.val : ℚ) : ℂ) * Complex.I)) -
        (((BtabAll i.val n).1 : ℂ) + ((BtabAll i.val n).2 : ℂ) * Complex.I)‖ ≤ 1/1000 := by
    intro n hn2 hn64
    exact B_approx_fifteen_xh4v2 i n hn2 hn64
  have hB1 : BtabAll i.val 1 = (1,0) := by
    fin_cases i <;> decide +kernel
  have hwnorm : ∀ a : ℕ, a ∈ Finset.Icc 1 15 →
      ‖(((wOf j.val a).1 : ℂ) + ((wOf j.val a).2 : ℂ) * Complex.I)‖ ≤ 1 := by
    intro a ha
    obtain ⟨ha1, ha15⟩ := Finset.mem_Icc.mp ha
    interval_cases a <;> fin_cases j <;> norm_num [wOf, Complex.I_sq]
  have hsumU0q : (0 : ℚ) ≤ (63/1600 : ℚ) := by norm_num
  have hsumU0 : (0 : ℝ) ≤ ((63/1600 : ℚ) : ℝ) := by norm_num
  have hsumU : (15 : ℝ)^(-s.re) *
      (∑ a ∈ (Finset.Icc 1 15 : Finset ℕ), ‖χ a‖ * ((3 : ℝ) + (a : ℝ)/15)^(-s.re-1)) ≤
      (15 : ℝ) * ((63/1600 : ℚ) : ℝ) := by
    calc
      (15 : ℝ)^(-s.re) * (∑ a ∈ (Finset.Icc 1 15 : Finset ℕ),
          ‖χ a‖ * ((3 : ℝ) + (a : ℝ)/15)^(-s.re-1)) =
          (15 : ℝ) * (∑ a ∈ (Finset.Icc 1 15 : Finset ℕ),
          ‖χ a‖ * ((3*15 + a : ℕ) : ℝ)^(-s.re-1)) := by
            simpa using (q_rpow_sum_eq_xh4v2 (q := 15) χ s.re)
      _ ≤ (15 : ℝ) * ((63/1600 : ℚ) : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_norm_rpow_le_fifteen_xh4v2 χ s.re hsre0) (by positivity)
  have hEb := EM2_error_le_Eb_xh4v2 (q := 15) χ s hsre0 hsre1 (le_of_lt hsim0)
    (sigOf i.val) (tOf i.val) (114/100) (csigOf i.val) (63/1600)
    hsimTb' hσc1 htc1 hCσ hsumU0 hsumU
  have hcheck := grid_checks_fifteen_xh4v2 i j
  have hgridbound := grid_point_bound_xh4v2 15 (by norm_num) (by norm_num)
    (sigOf i.val) (tOf i.val) (114/100) (csigOf i.val) (63/1600)
    (BtabAll i.val) (fun a => wOf j.val a) s
    hsre0 hsre1 (le_of_lt hsim0) hsimTb' hsim57
    hσ0 hσ1 ht1 ht6 hσc0 hσc1 htc0 htc1 hcell
    hB hB1 hwnorm hsumU0q hCσ hcheck
  let Ta : ℕ → ℂ := fun a =>
    (Finset.range 3).sum (fun n => (((15*n+a : ℕ) : ℂ)^(-s))) +
      (((3*15+a : ℕ) : ℂ)^(-s)) *
        ((((3*15+a : ℕ) : ℂ)/(15 : ℂ))*(s-1)⁻¹ + 1/2 +
          (15 : ℂ)*s/(12*(((3*15+a : ℕ) : ℂ))))
  have hgrid_eq : (Finset.Icc 1 15).sum (fun a : ℕ =>
      (((wOf j.val a).1 : ℂ) + ((wOf j.val a).2 : ℂ) * Complex.I) * Ta a) =
      (Finset.Icc 1 15).sum (fun a : ℕ => χ a * Ta a) := by
    exact Finset.sum_congr rfl (fun a ha => by rw [hrow a ha])
  have hA := hgridbound
  have hA' : ‖(Finset.Icc 1 15).sum (fun a : ℕ => χ a * Ta a)‖ ≥
      (((min 1 (sigOf i.val + 1/16))^2 + min 1 (sigOf i.val + 1/16) + 1/2 +
        min (tOf i.val + 7/200) (114/100)^2)/12 * (15 : ℚ) * (63/1600) * (csigOf i.val) +
        1/20 + 1/100 : ℚ) := by
    rw [← hgrid_eq]
    exact hA
  have hmaineq : (15 : ℂ)^(-s) * ∑ a ∈ (Finset.Icc 1 15 : Finset ℕ), χ a *
      ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ)  / 15) ^ (-s)) +
        ((3 : ℂ) + (a : ℂ)  / 15) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ)  / 15) ^ (-s) / 2 +
        s * ((3 : ℂ) + (a : ℂ)  / 15) ^ (-s - 1) / 12) =
      ∑ a ∈ (Finset.Icc 1 15 : Finset ℕ), χ a * Ta a := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have hsingle := EM2_single_eq_xh4v2 15 (by norm_num) a (Finset.mem_Icc.mp ha).1 s hs1
    calc
      (15 : ℂ)^(-s) * (χ a * ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ)  / 15) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ)  / 15) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ)  / 15) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ)  / 15) ^ (-s - 1) / 12)) =
          χ a * ((15 : ℂ)^(-s) * ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ)  / 15) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ)  / 15) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ)  / 15) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ)  / 15) ^ (-s - 1) / 12)) := by ring
      _ = χ a * Ta a := by
        exact congrArg (fun z : ℂ => χ a * z) (by simpa [Ta] using hsingle)
  rw [hmaineq]
  push_cast at hA' hEb
  linarith
private lemma height_fifteen_le_xh4v2 : 2 * Real.pi * Real.exp 1 / (15 : ℝ) ≤ 114/100 := by
  have h := two_pi_exp_le_xh4v2
  norm_num at h ⊢
  linarith
private theorem LEAF_EM_main_beats_window_fifteen_xh4v2 (χ : DirichletCharacter ℂ 15) (hχ : χ.IsPrimitive) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 1 → 1 < s.im → s.im ≤ 2 * Real.pi * Real.exp 1 / (15 : ℝ) →
      ‖s‖ * ‖s + 1‖ / 12 * (15 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 15 : Finset ℕ), ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 15) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(15 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 15 : Finset ℕ), χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 15) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / 15) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 15) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / 15) ^ (-s - 1) / 12)‖ := by
  intro s hσ₀ hσ₁ ht₀ ht₁
  have hχne : χ ≠ 1 := by
    intro h
    rw [h, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hχ
    norm_num at hχ
  obtain ⟨j, hrow⟩ := character_row_fifteen_xh4v2 χ hχ
  have hTb : s.im ≤ (114/100 : ℝ) := ht₁.trans height_fifteen_le_xh4v2
  have hlow : 1 ≤ s.im := by linarith
  rcases le_or_gt s.re (5/8) with hre1 | hre1
  · have hσc0 : (((9/16 : ℚ) : ℝ)) - 1/16 ≤ s.re := by norm_num; linarith
    have hσc1 : s.re ≤ (((9/16 : ℚ) : ℝ)) + 1/16 := by norm_num; linarith
    have hCσ : 1/(s.re + 1) ≤ ((2/3 : ℚ) : ℝ) := by
      rw [div_le_iff₀ (by linarith : 0 < s.re + 1)]; norm_num; linarith
    by_cases him : s.im ≤ 107/100
    · have hcell : ‖s - (((9/16 : ℚ) : ℂ) + ((207/200 : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
        apply norm_cell_le_xh4v2 s (9/16) (207/200)
        · norm_num; linarith
        · norm_num; linarith
        · norm_num; linarith
        · norm_num; linarith
      have htc0 : (((207/200 : ℚ) : ℝ)) - 7/200 ≤ s.im := by norm_num; linarith
      have htc1 : s.im ≤ (((207/200 : ℚ) : ℝ)) + 7/200 := by norm_num; linarith
      exact main_beats_cell_fifteen_xh4v2 ⟨0, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb hσc0 hσc1 hcell htc0 htc1 hCσ
    · push_neg at him
      have hcell : ‖s - (((9/16 : ℚ) : ℂ) + ((221/200 : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
        apply norm_cell_le_xh4v2 s (9/16) (221/200)
        · norm_num; linarith
        · norm_num; linarith
        · norm_num; linarith
        · norm_num; linarith
      have htc0 : (((221/200 : ℚ) : ℝ)) - 7/200 ≤ s.im := by norm_num; linarith
      have htc1 : s.im ≤ (((221/200 : ℚ) : ℝ)) + 7/200 := by norm_num; linarith
      exact main_beats_cell_fifteen_xh4v2 ⟨4, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb hσc0 hσc1 hcell htc0 htc1 hCσ
  · rcases le_or_gt s.re (3/4) with hre2 | hre2
    · have hσc0 : (((11/16 : ℚ) : ℝ)) - 1/16 ≤ s.re := by norm_num; linarith
      have hσc1 : s.re ≤ (((11/16 : ℚ) : ℝ)) + 1/16 := by norm_num; linarith
      have hCσ : 1/(s.re + 1) ≤ ((8/13 : ℚ) : ℝ) := by
        rw [div_le_iff₀ (by linarith : 0 < s.re + 1)]; norm_num; linarith
      by_cases him : s.im ≤ 107/100
      · have hcell : ‖s - (((11/16 : ℚ) : ℂ) + ((207/200 : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
          apply norm_cell_le_xh4v2 s (11/16) (207/200)
          · norm_num; linarith
          · norm_num; linarith
          · norm_num; linarith
          · norm_num; linarith
        have htc0 : (((207/200 : ℚ) : ℝ)) - 7/200 ≤ s.im := by norm_num; linarith
        have htc1 : s.im ≤ (((207/200 : ℚ) : ℝ)) + 7/200 := by norm_num; linarith
        exact main_beats_cell_fifteen_xh4v2 ⟨1, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb hσc0 hσc1 hcell htc0 htc1 hCσ
      · push_neg at him
        have hcell : ‖s - (((11/16 : ℚ) : ℂ) + ((221/200 : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
          apply norm_cell_le_xh4v2 s (11/16) (221/200)
          · norm_num; linarith
          · norm_num; linarith
          · norm_num; linarith
          · norm_num; linarith
        have htc0 : (((221/200 : ℚ) : ℝ)) - 7/200 ≤ s.im := by norm_num; linarith
        have htc1 : s.im ≤ (((221/200 : ℚ) : ℝ)) + 7/200 := by norm_num; linarith
        exact main_beats_cell_fifteen_xh4v2 ⟨5, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb hσc0 hσc1 hcell htc0 htc1 hCσ
    · rcases le_or_gt s.re (7/8) with hre3 | hre3
      · have hσc0 : (((13/16 : ℚ) : ℝ)) - 1/16 ≤ s.re := by norm_num; linarith
        have hσc1 : s.re ≤ (((13/16 : ℚ) : ℝ)) + 1/16 := by norm_num; linarith
        have hCσ : 1/(s.re + 1) ≤ ((4/7 : ℚ) : ℝ) := by
          rw [div_le_iff₀ (by linarith : 0 < s.re + 1)]; norm_num; linarith
        by_cases him : s.im ≤ 107/100
        · have hcell : ‖s - (((13/16 : ℚ) : ℂ) + ((207/200 : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
            apply norm_cell_le_xh4v2 s (13/16) (207/200)
            · norm_num; linarith
            · norm_num; linarith
            · norm_num; linarith
            · norm_num; linarith
          have htc0 : (((207/200 : ℚ) : ℝ)) - 7/200 ≤ s.im := by norm_num; linarith
          have htc1 : s.im ≤ (((207/200 : ℚ) : ℝ)) + 7/200 := by norm_num; linarith
          exact main_beats_cell_fifteen_xh4v2 ⟨2, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb hσc0 hσc1 hcell htc0 htc1 hCσ
        · push_neg at him
          have hcell : ‖s - (((13/16 : ℚ) : ℂ) + ((221/200 : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
            apply norm_cell_le_xh4v2 s (13/16) (221/200)
            · norm_num; linarith
            · norm_num; linarith
            · norm_num; linarith
            · norm_num; linarith
          have htc0 : (((221/200 : ℚ) : ℝ)) - 7/200 ≤ s.im := by norm_num; linarith
          have htc1 : s.im ≤ (((221/200 : ℚ) : ℝ)) + 7/200 := by norm_num; linarith
          exact main_beats_cell_fifteen_xh4v2 ⟨6, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb hσc0 hσc1 hcell htc0 htc1 hCσ
      · have hσc0 : (((15/16 : ℚ) : ℝ)) - 1/16 ≤ s.re := by norm_num; linarith
        have hσc1 : s.re ≤ (((15/16 : ℚ) : ℝ)) + 1/16 := by norm_num; linarith
        have hCσ : 1/(s.re + 1) ≤ ((8/15 : ℚ) : ℝ) := by
          rw [div_le_iff₀ (by linarith : 0 < s.re + 1)]; norm_num; linarith
        by_cases him : s.im ≤ 107/100
        · have hcell : ‖s - (((15/16 : ℚ) : ℂ) + ((207/200 : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
            apply norm_cell_le_xh4v2 s (15/16) (207/200)
            · norm_num; linarith
            · norm_num; linarith
            · norm_num; linarith
            · norm_num; linarith
          have htc0 : (((207/200 : ℚ) : ℝ)) - 7/200 ≤ s.im := by norm_num; linarith
          have htc1 : s.im ≤ (((207/200 : ℚ) : ℝ)) + 7/200 := by norm_num; linarith
          exact main_beats_cell_fifteen_xh4v2 ⟨3, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb hσc0 hσc1 hcell htc0 htc1 hCσ
        · push_neg at him
          have hcell : ‖s - (((15/16 : ℚ) : ℂ) + ((221/200 : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
            apply norm_cell_le_xh4v2 s (15/16) (221/200)
            · norm_num; linarith
            · norm_num; linarith
            · norm_num; linarith
            · norm_num; linarith
          have htc0 : (((221/200 : ℚ) : ℝ)) - 7/200 ≤ s.im := by norm_num; linarith
          have htc1 : s.im ≤ (((221/200 : ℚ) : ℝ)) + 7/200 := by norm_num; linarith
          exact main_beats_cell_fifteen_xh4v2 ⟨7, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb hσc0 hσc1 hcell htc0 htc1 hCσ
private theorem LFunction_ne_zero_right_fifteen_xh4v2 (χ : DirichletCharacter ℂ 15) (hχ : χ.IsPrimitive)
    {s : ℂ} (hsre0 : 1/2 ≤ s.re) (hsre1 : s.re ≤ 1) (hsim0 : 1 < s.im)
    (hsimT : s.im ≤ 2 * Real.pi * Real.exp 1 / (15 : ℝ)) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  intro hLzero
  have hs1 : s ≠ 1 := by
    intro h; have hi := congrArg Complex.im h; simp at hi; linarith
  have hsrepos : 0 < s.re := by linarith
  have hEM := LFunction_sub_Tactual_bound_xh4v2 (q := 15) χ hsrepos hs1
  have hB := LEAF_EM_main_beats_window_fifteen_xh4v2 χ hχ s hsre0 hsre1 hsim0 hsimT
  let Ta : ℕ → ℂ := fun a =>
    (Finset.range 3).sum (fun n => (((15*n+a : ℕ) : ℂ)^(-s))) +
      (((3*15+a : ℕ) : ℂ)^(-s)) * ((((3*15+a : ℕ) : ℂ)/(15 : ℂ))*(s-1)⁻¹ + 1/2 +
        (15 : ℂ)*s/(12*(((3*15+a : ℕ) : ℂ))))
  have hmain_eq : (15 : ℂ)^(-s) * ∑ a ∈ (Finset.Icc 1 15 : Finset ℕ), χ a *
      ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 15) ^ (-s)) +
        ((3 : ℂ) + (a : ℂ) / 15) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 15) ^ (-s) / 2 +
        s * ((3 : ℂ) + (a : ℂ) / 15) ^ (-s - 1) / 12) =
      (Finset.Icc 1 15).sum (fun a : ℕ => χ a * Ta a) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have hsingle := EM2_single_eq_xh4v2 15 (by norm_num) a (Finset.mem_Icc.mp ha).1 s hs1
    calc
      (15 : ℂ)^(-s) * (χ a * ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 15) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / 15) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 15) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / 15) ^ (-s - 1) / 12)) =
          χ a * ((15 : ℂ)^(-s) * ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 15) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / 15) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 15) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / 15) ^ (-s - 1) / 12)) := by ring
      _ = χ a * Ta a := by
        exact congrArg (fun z : ℂ => χ a * z) (by simpa [Ta] using hsingle)
  have hB' : ‖(Finset.Icc 1 15).sum (fun a : ℕ => χ a * Ta a)‖ >
      ‖s‖ * ‖s + 1‖ / 12 * (15 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 15 : Finset ℕ), ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 15) ^ (-s.re - 1)) / (s.re + 1) := by
    rw [← hmain_eq]
    simpa only using hB
  have hLEA : ‖DirichletCharacter.LFunction χ s - (Finset.Icc 1 15).sum (fun a : ℕ => χ a * Ta a)‖ ≤
      ‖s‖ * ‖s + 1‖ / 12 * (15 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 15 : Finset ℕ), ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 15) ^ (-s.re - 1)) / (s.re + 1) := by
    simpa [Ta] using hEM
  have htri : ‖(Finset.Icc 1 15).sum (fun a : ℕ => χ a * Ta a)‖ ≤
      ‖DirichletCharacter.LFunction χ s‖ + ‖DirichletCharacter.LFunction χ s -
        (Finset.Icc 1 15).sum (fun a : ℕ => χ a * Ta a)‖ := by
    calc ‖(Finset.Icc 1 15).sum (fun a : ℕ => χ a * Ta a)‖
        = ‖DirichletCharacter.LFunction χ s - (DirichletCharacter.LFunction χ s -
            (Finset.Icc 1 15).sum (fun a : ℕ => χ a * Ta a))‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  rw [hLzero] at hLEA htri
  simp at hLEA htri
  linarith
private lemma window_empty_of_fifteen_xh4v2 (χ : DirichletCharacter ℂ 15) (hχ : χ.IsPrimitive) :
    (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (15 : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) = ∅ := by
  rw [Finset.filter_eq_empty_iff]; intro ρ hρmem hρim
  obtain ⟨hρim0, hρim1⟩ := hρim
  have hmem := (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (15 : ℝ))).mem_toFinset.mp hρmem
  rw [stripZeros] at hmem
  obtain ⟨hL, hre0, hre1, himabs⟩ := hmem
  have hzf : ∀ z : ℂ, 1/2 ≤ z.re → z.re ≤ 1 → 1 < z.im →
      z.im ≤ 2 * Real.pi * Real.exp 1 / (15 : ℝ) → DirichletCharacter.LFunction χ z ≠ 0 := by
    intro z h0 h1 h2 h3; exact LFunction_ne_zero_right_fifteen_xh4v2 χ hχ h0 h1 h2 h3
  have hleT : ρ.im ≤ 2 * Real.pi * Real.exp 1 / (15 : ℝ) := (abs_le.mp himabs).2
  by_cases hhalf : 1/2 ≤ ρ.re
  · exact hzf ρ hhalf (le_of_lt hre1) hρim1 hleT hL
  · push_neg at hhalf
    have hrefl := LFunction_one_sub_conj_eq_zero_xh4v2 χ hχ (by decide : (15 : ℕ) ≠ 1) hL hre0 hre1
    let z : ℂ := 1 - (starRingEnd ℂ) ρ
    have hzre : z.re = 1 - ρ.re := by simp [z]
    have hzim : z.im = ρ.im := by simp [z]
    exact hzf z (by rw [hzre]; linarith) (by rw [hzre]; linarith)
      (by rw [hzim]; exact hρim1) (by rw [hzim]; exact hleT) hrefl
/-! ## Conductor `15`, window `(1, 2πe / 15]`, height below `1.14` -/
/-- LEAF: P0014 page 38 display 4.26 at `q = 15`, the low zero table behind the band of
P0014 Part IV page 431, Rumely 1993 and Platt 2016. HARD.
For a primitive character of modulus exactly `15`, `L(·, χ)` has no zero of the open strip
with imaginary part in `(1, 2πe / 15]`. The window height `2πe / 15` is below `1.14`.
Session S125 found the window empty for every primitive character of conductor `15` by an
argument principle count and by sign changes of the Hardy function. -/
theorem band_window_zero_free_level_fifteen (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 15) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  subst hq
  intro ρ hρ
  by_contra hle
  have hgt : 1 < ρ.im := not_le.mp hle
  have hmem : ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (15 : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) := by
    refine Finset.mem_filter.mpr ⟨?_, by linarith, hgt⟩
    exact (stripZeros_finite χ _).mem_toFinset.mpr hρ
  rw [window_empty_of_fifteen_xh4v2 χ hχ] at hmem
  simp at hmem
/-- Twin of `ZeroCount1623.book_count_band_above_one_mult_le_card_level_fifteen_F1607`, same statement, from the zero free LEAF of conductor `15`. -/
theorem band_above_one_card_level_fifteen_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 15) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 :=
  band_card_le_one_of_window_free χ _ (band_window_zero_free_level_fifteen χ hχ hq)
/-- Twin of `Feed1122BandAboveOne.band_above_one_mult_level_fifteen`, same statement, from the
zero free LEAF of conductor `15`. -/
theorem band_above_one_mult_level_fifteen_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 15) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 :=
  band_mult_le_one_of_window_free χ _ (band_window_zero_free_level_fifteen χ hχ hq)
/-! ## Conductor `16`, window `(1, 2πe / 16]`, height below `1.07` -/
/-- LEAF: P0014 page 38 display 4.26 at `q = 16`, the low zero table behind the band of
P0014 Part IV page 431, Rumely 1993 and Platt 2016. HARD.
For a primitive character of modulus exactly `16`, `L(·, χ)` has no zero of the open strip
with imaginary part in `(1, 2πe / 16]`. The window height `2πe / 16` is below `1.07`.
Session S125 found the window empty for every primitive character of conductor `16` by an
argument principle count and by sign changes of the Hardy function. -/
theorem band_window_zero_free_level_sixteen (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 16) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  subst hq
  intro ρ hρ
  by_contra hle
  have hgt : 1 < ρ.im := not_le.mp hle
  have hmem : ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (16 : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) := by
    refine Finset.mem_filter.mpr ⟨?_, by linarith, hgt⟩
    exact (stripZeros_finite χ _).mem_toFinset.mpr hρ
  rw [LEAF_window_empty_sixteen_F3164 χ hχ rfl] at hmem
  simp at hmem
/-- Twin of `ZeroCount1623.book_count_band_above_one_mult_le_card_level_sixteen_F1607`, same statement, from the zero free LEAF of conductor `16`. -/
theorem band_above_one_card_level_sixteen_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 16) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 :=
  band_card_le_one_of_window_free χ _ (band_window_zero_free_level_sixteen χ hχ hq)
/-- Twin of `Feed1122BandAboveOne.band_above_one_mult_level_sixteen`, same statement, from the
zero free LEAF of conductor `16`. -/
theorem band_above_one_mult_level_sixteen_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 16) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 :=
  band_mult_le_one_of_window_free χ _ (band_window_zero_free_level_sixteen χ hχ hq)
/-! ## Conductor `17`, window `(1, 2πe / 17]`, height below `1.01` -/
/-- LEAF: P0014 page 38 display 4.26 at `q = 17`, the low zero table behind the band of
P0014 Part IV page 431, Rumely 1993 and Platt 2016. HARD.
For a primitive character of modulus exactly `17`, `L(·, χ)` has no zero of the open strip
with imaginary part in `(1, 2πe / 17]`. The window height `2πe / 17` is below `1.01`.
Session S125 found the window empty for every primitive character of conductor `17` by an
argument principle count and by sign changes of the Hardy function. -/
theorem band_window_zero_free_level_seventeen (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 17) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  sorry
/-- Twin of `ZeroCount1623.book_count_band_above_one_mult_le_card_level_seventeen_F1607`, same statement, from the zero free LEAF of conductor `17`. -/
theorem band_above_one_card_level_seventeen_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 17) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 :=
  band_card_le_one_of_window_free χ _ (band_window_zero_free_level_seventeen χ hχ hq)
/-- Twin of `Feed1122BandAboveOne.band_above_one_mult_level_seventeen`, same statement, from the
zero free LEAF of conductor `17`. -/
theorem band_above_one_mult_level_seventeen_s125 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 17) :
    ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 :=
  band_mult_le_one_of_window_free χ _ (band_window_zero_free_level_seventeen χ hχ hq)
end LeanLab.HelfgottMajor.Feed1122BandZeroFree
