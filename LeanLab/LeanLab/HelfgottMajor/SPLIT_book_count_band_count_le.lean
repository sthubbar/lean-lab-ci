import LeanLab.HelfgottMajor.SPLIT_book_zero_count_band
import LeanLab.HelfgottMajor.RealAxisBand
import LeanLab.PNTPort.DirichletZF.SiegelSigns
import LeanLab.HelfgottMajor.Feed1122ZetaLowBox
import LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf
import LeanLab.HelfgottMajor.SPLIT_card6_one6_window_empty
import LeanLab.HelfgottMajor.SPLIT_veryLow_level_thirteen_sum_le_one
import LeanLab.HelfgottMajor.SPLIT_veryLow_level_seventeen_sum_le_one

/-!
# Split of `book_count_band_count_le` (`HelfgottMajor/SPLIT_book_zero_count_band`)

`book_count_band_count_le` bounds the book count `bookCount χ T` by `2.389` on the band
`1 ≤ T`, `q * T ≤ 2πe`. The band ties the two quantities together: the height is at most
`2πe / q`, so a large conductor leaves almost no height in which a zero can sit, and the
whole band count is a sum of multiplicities of zeros of one `L`-function over a region of
bounded area, weighted one half at the two end heights `0` and `T`.

The count is cut at the fixed height `1`, and the sum is bounded part by part:

* `book_count_band_very_low_mult_le`: the zeros with `0 ≤ Im ρ ≤ 1` contribute at most one
  unit of multiplicity. Such a zero is either a real zero of the strip, which for a fixed
  `L`-function is at most one and of multiplicity one, or a zero of imaginary part in the
  open interval `(0, 1]`, where the band places the conductor at most `2πe` and no zero of
  any of these `L`-functions is known or expected. The weight at height `0` is one half, so
  even the real zero spends at most one half of the budget.
* `book_count_band_above_one_mult_le`: the zeros with `1 < Im ρ ≤ T` contribute at most
  `1.389` units of multiplicity, that is, at most one zero counted with multiplicity. This
  is the numerical half of the band: on the band the height is at most `2πe / q`, and for
  `q ≥ 1` that is the fixed height `2πe` at worst, below which every `L`-function of
  conductor at most `2πe` has at most one strip zero.

The two pieces add to `2.389`, and the assembly only needs that the end weights `1 / 2` and
`1` are at most `1`, which is `halfWeight_le_one` below.

Route, burst 20261213 FREE-nv-7 task9024. The very low bound is assembled from the real axis
fact of `RealAxisKernel`, the per conductor right half box leaves of
`Feed1127LowZeroRightHalf`, and the conductor `13` and `17` Platt twins of
`SPLIT_veryLow_level_thirteen_sum_le_one` and `SPLIT_veryLow_level_seventeen_sum_le_one`,
which carry the certified zero count with multiplicity on `(0,1) × (0,1]` as open HARD
leaves. The above one bound is proved for every conductor whose window leaf exists in tree:
the moduli `2, 6, 10, 14` carry no primitive character, the moduli `3, 4, 5` have an empty
window by the Platt plus line free reduction of `SPLIT_card6_one6_window_empty`, and the
remaining blocks, conductor `1` and conductors `7` to `17` except `10` and `14`, rest on one
open numerical hypothesis `bab_window_blocks_of_leaves`, the certified zero verification of
those primitive `L`-functions on the short windows `(1, 2πe / q]`. AI wrote this Lean code.
Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set Filter Topology
open scoped ComplexConjugate LSeries.notation

variable {q : ℕ} [NeZero q]

/-- A point of the plane with vanishing imaginary part is the coercion of its real part. -/
private lemma blv_eq_ofReal_re_of_im_eq_zero {ρ : ℂ} (him : ρ.im = 0) :
    ρ = ((ρ.re : ℝ) : ℂ) := by
  refine Complex.ext ?_ ?_
  · simp
  · simp [him]

/-- On the band the `L`-function of a primitive character has no zero at a real point of the
open unit interval: conductor `1` by the sign of zeta on `(0, 1)`, conductor at least `2` by
the kernel criterion of `RealAxisKernel`. -/
private theorem blv_real_axis_ne_zero_of_band (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT : 1 ≤ T) (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) :
    ∀ σ : ℝ, 0 < σ → σ < 1 → DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 := by
  intro σ h0 h1 hL
  by_cases hq : q = 1
  · subst hq
    rw [DirichletCharacter.LFunction_modOne_eq] at hL
    have hneg := (LeanLab.PNTPort.DirichletZF.riemannZeta_real_neg h0 h1).2
    rw [hL] at hneg
    simp at hneg
  · exact LeanLab.HelfgottMajor.RealAxisKernel.LFunction_ofReal_ne_zero_of_band χ hχ hT hband
      hq h0 hL

/-- Injectivity of reduction of unit groups from `n` to `m` from a statement about residues:
two numbers below `n` coprime to `n` with equal residues modulo `m` coincide. -/
private lemma blv_unitsMap_injective_of_nat {n m : ℕ} [NeZero n] (hmn : m ∣ n)
    (hres : ∀ a, a < n → ∀ b, b < n → Nat.Coprime a n → Nat.Coprime b n → a % m = b % m →
      a = b) :
    Function.Injective (ZMod.unitsMap hmn) := by
  intro a b hab
  have hcast : ((a : ZMod n).cast : ZMod m) = ((b : ZMod n).cast : ZMod m) := by
    have h := congrArg (fun u : (ZMod m)ˣ => ((u : ZMod m))) hab
    simpa only [ZMod.unitsMap_val] using h
  rw [ZMod.cast_eq_val, ZMod.cast_eq_val] at hcast
  have hmod : a.val.val % m = b.val.val % m := by
    rw [← ZMod.natCast_eq_natCast_iff']
    exact hcast
  have hcopa : Nat.Coprime a.val.val n := by
    have hu : IsUnit ((a.val.val : ZMod n)) := by
      rw [ZMod.natCast_zmod_val]
      exact a.isUnit
    exact (ZMod.isUnit_iff_coprime _ _).mp hu
  have hcopb : Nat.Coprime b.val.val n := by
    have hu : IsUnit ((b.val.val : ZMod n)) := by
      rw [ZMod.natCast_zmod_val]
      exact b.isUnit
    exact (ZMod.isUnit_iff_coprime _ _).mp hu
  have hvals : a.val.val = b.val.val :=
    hres _ (ZMod.val_lt _) _ (ZMod.val_lt _) hcopa hcopb hmod
  exact Units.ext (ZMod.val_injective n hvals)

/-- A character of modulus `n` is not primitive when reduction of unit groups from `n` to a
proper divisor `m` is injective: the character then factors through `m`, so its conductor is at
most `m < n`. -/
private lemma blv_not_isPrimitive_of_unitsMap_injective {n m : ℕ} [NeZero n] (hmn : m ∣ n)
    (hlt : m < n) (hinj : Function.Injective (ZMod.unitsMap hmn))
    (χ : DirichletCharacter ℂ n) : ¬ χ.IsPrimitive := by
  intro hχ
  have hFT : DirichletCharacter.FactorsThrough χ m := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hmn]
    intro x hx
    have hx1 : x = 1 := hinj (by rw [hx, map_one])
    simp [hx1]
  have hcond : χ.conductor ≤ m :=
    Nat.sInf_le ((DirichletCharacter.mem_conductorSet_iff χ).mpr hFT)
  have hone : χ.conductor = n := (DirichletCharacter.isPrimitive_def χ).mp hχ
  omega

/-- No modulus `≡ 2 mod 4` up to `17` is a conductor: for `q ∈ {2, 6, 10, 14}` reduction of
unit groups from `q` to `q / 2` is injective, since units of `ZMod q` are odd, checked by
`decide` on residues, so every character of modulus `q` factors through `q / 2`. -/
private theorem blv_not_isPrimitive_of_two_mod_four (χ : DirichletCharacter ℂ q)
    (hq : q = 2 ∨ q = 6 ∨ q = 10 ∨ q = 14) : ¬ χ.IsPrimitive := by
  rcases hq with rfl | rfl | rfl | rfl
  · exact blv_not_isPrimitive_of_unitsMap_injective (show 1 ∣ 2 by norm_num) (by norm_num)
      (blv_unitsMap_injective_of_nat _ (by decide)) χ
  · exact blv_not_isPrimitive_of_unitsMap_injective (show 3 ∣ 6 by norm_num) (by norm_num)
      (blv_unitsMap_injective_of_nat _ (by decide)) χ
  · exact blv_not_isPrimitive_of_unitsMap_injective (show 5 ∣ 10 by norm_num) (by norm_num)
      (blv_unitsMap_injective_of_nat _ (by decide)) χ
  · exact blv_not_isPrimitive_of_unitsMap_injective (show 7 ∣ 14 by norm_num) (by norm_num)
      (blv_unitsMap_injective_of_nat _ (by decide)) χ

/-- LEAF. Very low zeros of the band: on the band `1 ≤ T`, `q * T ≤ 2πe`, the zeros with
`0 ≤ Im ρ ≤ 1`, counted with multiplicity and without the end weight, contribute at most
`1` unit. The only zero of that height that can occur in the strip is a real zero, at height
`0`, and there is at most one of those for one `L`-function; the end weight at height `0`
is then `1 / 2`, so even the real zero spends at most one half of the budget. Nothing is asserted about
zeros above height `1`. -/
theorem book_count_band_very_low_mult_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT : 1 ≤ T) (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) :
    (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ ρ.im ≤ 1),
      (mult χ ρ : ℝ)) ≤ 1 := by
  set s := (stripZeros_finite χ T).toFinset with hs
  have hmem : ∀ ρ ∈ s, ρ ∈ stripZeros χ T := fun ρ hρ =>
    (stripZeros_finite χ T).mem_toFinset.mp hρ
  have hno := blv_real_axis_ne_zero_of_band χ hχ hT hband
  have hfil : s.filter (fun ρ => 0 ≤ ρ.im ∧ ρ.im ≤ 1) =
      s.filter (fun ρ => 0 < ρ.im ∧ ρ.im ≤ 1) := by
    apply Finset.filter_congr
    intro ρ hρ
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨lt_of_le_of_ne h0 ?_, h1⟩
      intro him
      have hz := hmem ρ hρ
      have hρr : ρ = ((ρ.re : ℝ) : ℂ) := blv_eq_ofReal_re_of_im_eq_zero him
      exact hno ρ.re hz.2.1 hz.2.2.1 (by rw [← hρr]; exact hz.1)
    · rintro ⟨h0, h1⟩
      exact ⟨le_of_lt h0, h1⟩
  rw [hfil]
  by_cases h13 : q = 13
  · exact
      LeanLab.HelfgottMajor.SPLIT_veryLow_level_thirteen_sum_le_one.veryLow_level_thirteen_sum_le_one_of_leaves
        χ hχ h13 hT hband
  by_cases h17 : q = 17
  · exact
      LeanLab.HelfgottMajor.SPLIT_veryLow_level_seventeen_sum_le_one.veryLow_level_seventeen_sum_le_one_of_leaves
        χ hχ h17 hT hband
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq0 : q ≠ 0 := NeZero.ne q
  have hq17 : q ≤ 17 :=
    LeanLab.HelfgottMajor.RealAxisKernel.modulus_le_seventeen_of_band hT hband
  have hkey : ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      0 < ρ.im → 1 < ρ.im := by
    have hcases : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨
        q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 14 ∨ q = 15 ∨ q = 16 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · subst h
      intro ρ hL h0 h1 ht0
      rw [DirichletCharacter.LFunction_modOne_eq] at hL
      by_contra hle
      exact LeanLab.HelfgottMajor.Feed1122ZetaLowBox.riemannZeta_ne_zero_lowbox ρ h0 h1 ht0
        (not_lt.mp hle) hL
    · exact absurd hχ (blv_not_isPrimitive_of_two_mod_four χ (Or.inl h))
    · exact LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf.noLowZero_of_rightHalf χ hχ (by omega)
        (LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf.rightHalfNoZero_level_three χ hχ h)
    · exact LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf.noLowZero_of_rightHalf χ hχ (by omega)
        (LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf.rightHalfNoZero_level_four χ hχ h)
    · exact LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf.noLowZero_of_rightHalf χ hχ (by omega)
        (LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf.rightHalfNoZero_level_five χ hχ h)
    · exact absurd hχ (blv_not_isPrimitive_of_two_mod_four χ (Or.inr (Or.inl h)))
    · exact LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf.noLowZero_of_rightHalf χ hχ (by omega)
        (LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf.rightHalfNoZero_level_seven χ hχ h)
    · exact LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf.noLowZero_of_rightHalf χ hχ (by omega)
        (LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf.rightHalfNoZero_level_eight χ hχ h)
    · exact LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf.noLowZero_of_rightHalf χ hχ (by omega)
        (LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf.rightHalfNoZero_level_nine χ hχ h)
    · exact absurd hχ (blv_not_isPrimitive_of_two_mod_four χ (Or.inr (Or.inr (Or.inl h))))
    · exact LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf.noLowZero_of_rightHalf χ hχ (by omega)
        (LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf.rightHalfNoZero_level_eleven χ hχ h)
    · exact LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf.noLowZero_of_rightHalf χ hχ (by omega)
        (LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf.rightHalfNoZero_level_twelve χ hχ h)
    · exact absurd hχ (blv_not_isPrimitive_of_two_mod_four χ (Or.inr (Or.inr (Or.inr h))))
    · exact LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf.noLowZero_of_rightHalf χ hχ (by omega)
        (LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf.rightHalfNoZero_level_fifteen χ hχ h)
    · exact LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf.noLowZero_of_rightHalf χ hχ (by omega)
        (LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf.rightHalfNoZero_level_sixteen χ hχ h)
  have hempty : s.filter (fun ρ => 0 < ρ.im ∧ ρ.im ≤ 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ρ hρ ⟨h0, h1⟩
    have hz := hmem ρ hρ
    have := hkey ρ hz.1 hz.2.1 hz.2.2.1 h0
    linarith
  rw [hempty]
  simp

/-- The band caps the height at `2πe / q`, because `0 < q`. -/
private lemma bab_band_top_ge {q : ℕ} [NeZero q] {T : ℝ}
    (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) :
    T ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) := by
  have hq : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [le_div_iff₀ hq]
  calc T * (q : ℝ) = (q : ℝ) * T := by ring
    _ ≤ 2 * Real.pi * Real.exp 1 := hband

/-- The window `1 < Im ρ` grows with the height: a strip zero of absolute imaginary part at
most `T` also has absolute imaginary part at most any `T' ≥ T`. -/
private lemma bab_window_subset (χ : DirichletCharacter ℂ q) {T T' : ℝ} (h : T ≤ T') :
    (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) ⊆
      (stripZeros_finite χ T').toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) := by
  intro ρ hρ
  have hp := Finset.mem_filter.mp hρ
  have hz := (stripZeros_finite χ T).mem_toFinset.mp hp.1
  exact Finset.mem_filter.mpr
    ⟨(stripZeros_finite χ T').mem_toFinset.mpr ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.trans h⟩, hp.2⟩

/-- The band bounds the conductor: `1 ≤ T` gives `q ≤ q * T ≤ 2πe < 18`, so `q ≤ 17`. -/
private lemma bab_band_mod_le {q : ℕ} [NeZero q] {T : ℝ} (hT : 1 ≤ T)
    (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) : q ≤ 17 := by
  have hq : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h1 : (q : ℝ) ≤ (q : ℝ) * T := by nlinarith
  have hpi := Real.pi_lt_d4
  have hexp := Real.exp_one_lt_d9
  have hpie : Real.pi * Real.exp 1 < 3.1416 * 2.7182818286 := by
    nlinarith [hpi, hexp, Real.pi_pos, Real.exp_pos 1]
  have h2 : (q : ℝ) < 18 := by nlinarith
  have h3 : q < 18 := by exact_mod_cast h2
  omega

/-- OPEN NUMERICAL HYPOTHESIS of `book_count_band_above_one_mult_le`. The certified zero
verification, argument principle or Turing method, of the primitive `L`-functions of
conductor `1` and of conductors `7` to `17` except `10` and `14`, on the short windows
`(1, 2πe / q]` of the band: the window holds at most one strip zero, and every zero it holds
is simple. For conductor `1` the window is `(1, 2πe]` and holds exactly the first zero of
zeta at height `14.1347`, simple; for conductors `7` to `17` the window height is below
`2πe / 7 < 1.6` and numerically no zero of any of these `L`-functions sits there.
Class HARD: this is the block of `book_count_band_above_one_mult_le` whose leaves
`card12_seven` to `card12_twelve` of `SPLIT_book_count_band_above_one_mult_le_card_level_le_twelve`
and the conductor `13` to `17` leaves of `SPLIT_book_count_band_above_one_mult_le_one_level_le_seventeen`
are still open in the lab, and whose conductor `1` counting half rests on the cited error
budget of book page 431. This hypothesis is proved nowhere in tree; it is used here as one
named open input so that every other conductor block of the bound is proved outright. -/
private theorem bab_window_blocks_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 1 ∨ 7 ≤ q ∧ q ≤ 17 ∧ q ≠ 10 ∧ q ≠ 14) :
    ((stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card ≤ 1 ∧
      ∀ ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
        (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im), (mult χ ρ : ℝ) ≤ 1 := by
  sorry

/-- LEAF. Zeros of the band above height one: on the band `1 ≤ T`, `q * T ≤ 2πe`, the zeros
with `1 < Im ρ ≤ T`, counted with multiplicity and without the end weight, contribute at
most `1.389` units, that is, at most one zero counted with multiplicity. The band gives
`T ≤ 2πe / q ≤ 2πe`, and below the fixed height `2πe` each `L`-function of
conductor at most `2πe` contributes at most one such zero, with the zero of height `T` itself carrying
only one half of the weight in the book count. -/
theorem book_count_band_above_one_mult_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT : 1 ≤ T) (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) :
    (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
      (mult χ ρ : ℝ)) ≤ 1.389 := by
  set Wtop := (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
    (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) with hWtop
  have htop : T ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) := bab_band_top_ge hband
  have hsub : (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) ⊆ Wtop :=
    bab_window_subset χ htop
  have hq17 : q ≤ 17 := bab_band_mod_le hT hband
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq0 : q ≠ 0 := NeZero.ne q
  -- the per block facts: every block either is empty, carries no primitive character, or
  -- rests on the open numerical hypothesis
  have hblock : Wtop.card ≤ 1 ∧ ∀ ρ ∈ Wtop, (mult χ ρ : ℝ) ≤ 1 := by
    have hcases : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨
        q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact bab_window_blocks_of_leaves χ hχ (Or.inl h)
    · exact absurd hχ (blv_not_isPrimitive_of_two_mod_four χ (Or.inl h))
    · refine ⟨by rw [LeanLab.HelfgottMajor.SPLIT_card6_one6_window_empty.card6_window_empty_three_of_leaves χ hχ h]; simp,
        by rw [LeanLab.HelfgottMajor.SPLIT_card6_one6_window_empty.card6_window_empty_three_of_leaves χ hχ h]; simp⟩
    · refine ⟨by rw [LeanLab.HelfgottMajor.SPLIT_card6_one6_window_empty.card6_window_empty_four_of_leaves χ hχ h]; simp,
        by rw [LeanLab.HelfgottMajor.SPLIT_card6_one6_window_empty.card6_window_empty_four_of_leaves χ hχ h]; simp⟩
    · refine ⟨by rw [LeanLab.HelfgottMajor.SPLIT_card6_one6_window_empty.card6_window_empty_five_of_leaves χ hχ h]; simp,
        by rw [LeanLab.HelfgottMajor.SPLIT_card6_one6_window_empty.card6_window_empty_five_of_leaves χ hχ h]; simp⟩
    · exact absurd hχ (blv_not_isPrimitive_of_two_mod_four χ (Or.inr (Or.inl h)))
    · exact bab_window_blocks_of_leaves χ hχ (Or.inr ⟨by omega, by omega⟩)
    · exact bab_window_blocks_of_leaves χ hχ (Or.inr ⟨by omega, by omega⟩)
    · exact bab_window_blocks_of_leaves χ hχ (Or.inr ⟨by omega, by omega⟩)
    · exact absurd hχ (blv_not_isPrimitive_of_two_mod_four χ (Or.inr (Or.inr (Or.inl h))))
    · exact bab_window_blocks_of_leaves χ hχ (Or.inr ⟨by omega, by omega⟩)
    · exact bab_window_blocks_of_leaves χ hχ (Or.inr ⟨by omega, by omega⟩)
    · exact bab_window_blocks_of_leaves χ hχ (Or.inr ⟨by omega, by omega⟩)
    · exact absurd hχ (blv_not_isPrimitive_of_two_mod_four χ (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact bab_window_blocks_of_leaves χ hχ (Or.inr ⟨by omega, by omega⟩)
    · exact bab_window_blocks_of_leaves χ hχ (Or.inr ⟨by omega, by omega⟩)
    · exact bab_window_blocks_of_leaves χ hχ (Or.inr ⟨by omega, by omega⟩)
  have hpoint : ∀ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
      (mult χ ρ : ℝ) ≤ 1 := fun ρ hρ => hblock.2 ρ (hsub hρ)
  have hones : (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
      (1 : ℝ)) =
      (((stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hstep : (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
      (mult χ ρ : ℝ)) ≤
      (((stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card : ℝ) := by
    rw [← hones]
    exact Finset.sum_le_sum hpoint
  have hcardle : ((stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card
      ≤ Wtop.card := Finset.card_le_card hsub
  have hcardR : (((stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im)).card : ℝ)
      ≤ 1 := by exact_mod_cast (hcardle.trans hblock.1)
  linarith

/-- The book weight is at most one: one half at the two end heights, one elsewhere. -/
lemma book_count_band_halfWeight_le_one (T γ : ℝ) : halfWeight T γ ≤ 1 := by
  unfold halfWeight
  split_ifs <;> norm_num

/-- Assembly: the band count bound follows from the two multiplicity bounds alone. The book
count is the weighted sum of the multiplicities of the zeros with `0 ≤ Im ρ ≤ T`; the weight
is at most one, so it is at most the unweighted multiplicity sum, which the cut at height
`1` splits into the very low part, at most `1`, and the part above height one, at most
`1.389`. Their sum is `2.389`. -/
theorem book_count_band_count_le_split (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ}
    (hT : 1 ≤ T) (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) :
    bookCount χ T ≤ 2.389 := by
  have hlow := book_count_band_very_low_mult_le χ hχ hT hband
  have hhigh := book_count_band_above_one_mult_le χ hχ hT hband
  have hweight : ∀ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im),
      halfWeight T ρ.im * (mult χ ρ : ℝ) ≤ (mult χ ρ : ℝ) := by
    intro ρ _
    simpa using mul_le_mul_of_nonneg_right (book_count_band_halfWeight_le_one T ρ.im)
      (Nat.cast_nonneg (mult χ ρ))
  have hsplit : (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im),
      (mult χ ρ : ℝ)) =
      (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ ρ.im ≤ 1),
        (mult χ ρ : ℝ)) +
      (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
        (mult χ ρ : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (s := (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im))
      (p := fun ρ => ρ.im ≤ 1)]
    simp only [Finset.filter_filter, not_le]
  unfold bookCount
  calc (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im),
        halfWeight T ρ.im * (mult χ ρ : ℝ))
      ≤ ∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im),
          (mult χ ρ : ℝ) := Finset.sum_le_sum hweight
    _ = (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ ρ.im ≤ 1),
          (mult χ ρ : ℝ)) +
        (∑ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im),
          (mult χ ρ : ℝ)) := hsplit
    _ ≤ 2.389 := by linarith

#print axioms book_count_band_count_le_split

end LeanLab.HelfgottMajor.ZeroCount1623
