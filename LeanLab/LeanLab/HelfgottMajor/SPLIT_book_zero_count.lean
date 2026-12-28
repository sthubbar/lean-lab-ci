import LeanLab.HelfgottMajor.ZeroCount1623

/-!
# Split of `book_zero_count` (`HelfgottMajor/ZeroCount1623`)

`book_zero_count` bounds the book count `bookCount χ T` of a primitive `χ` mod `q` against
the main term `bookMain q T = T / (2π) * log (qT / (2πe))` and the error
`bookError q T = 0.15 * log (qT) + 3.389`, on the range `T ≥ 1`. The count is the sum over
the zeros of `L(·,χ)` in the open strip with `0 ≤ Im ρ ≤ T`, with multiplicity, and with
weight one half at the two end heights `0` and `T`.

The estimate is cut into four leaves. The first cut is by the size of the product `q * T`,
which is the quantity the main term depends on:

* `book_zero_count_band`, `q * T ≤ 2πe`. Here `log (qT / (2πe)) ≤ 0`, so the main term is
  nonpositive, and both `q` and `T` are bounded by `2πe ≤ 17.09`. Only the finitely many
  zeros below a fixed height of finitely many `L`-functions are counted, their total
  multiplicity is a small absolute constant, and the constant `3.389` of the error alone
  carries the inequality with room to spare. Nothing analytic is used.
* `book_zero_count_small_height`, `2πe ≤ q * T` and `T ≤ 2`. The height is at most `2`, so
  the count is still a bounded number of zeros of one fixed `L`-function, but `q` may now be
  large and the main term grows like `T / (2π) * log q`. The two sides grow at the same
  rate, and the difference is `O (log q)`, which is what the error `0.15 log (qT) + 3.389`
  of this range is meant to absorb; the zeros with `0 ≤ Im ρ ≤ 2` are the only ones it sees.
* `book_zero_count_large_height_upper` and `book_zero_count_large_height_lower`,
  `2 ≤ T` and `2πe ≤ q * T`. This range carries the asymptotic content, and it is the only
  range cut by the direction of the inequality, because there the two directions come from
  two different estimates of the increment of the argument of the completed `L`-function
  around the rectangle with corners `1 ± iT`, `-iT`: the upper side is a bound on how much
  that increment can exceed its Stirling mean, the lower side a bound on how far it can fall
  below it. On the two bounded ranges above, by contrast, both directions are the one
  crude finite-count argument, so cutting them apart would only duplicate that argument.

The three ranges are disjoint and exhaust `T ≥ 1`, and `book_zero_count_split` selects
among them: `abs_le` on the large-height range, and the two bounded-range leaves give the
whole absolute value statement at once.
-/

namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set Filter Topology
open scoped ComplexConjugate LSeries.notation

variable {q : ℕ} [NeZero q]

/-- AGY task37 helper. The book count is a nonnegative weighted multiplicity sum. -/
lemma bookCount_nonneg_agy37 (χ : DirichletCharacter ℂ q) (T : ℝ) : 0 ≤ bookCount χ T := by
  unfold bookCount
  refine Finset.sum_nonneg fun ρ _ => mul_nonneg ?_ (Nat.cast_nonneg _)
  unfold halfWeight
  split_ifs <;> norm_num

/-- AGY task37 helper. On `1 ≤ q * T` the error is at least `3.389`. -/
lemma bookError_ge_agy37 {T : ℝ} (hT : 1 ≤ T) : (3.389 : ℝ) ≤ bookError q T := by
  unfold bookError
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h1 : (1 : ℝ) ≤ (q : ℝ) * T := by nlinarith
  have := Real.log_nonneg h1
  linarith

/-- AGY task37 helper. In the band `q * T ≤ 2πe` the main term lies in `[-1, 0]`.
Put `x = qT / (2π)`; then `bookMain = x / q * (log x - 1)` and `x * (1 - log x) ≤ 1`
since `log x ≥ 1 - 1 / x`. -/
lemma bookMain_band_agy37 {T : ℝ} (hT : 1 ≤ T)
    (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) :
    -1 ≤ bookMain q T ∧ bookMain q T ≤ 0 := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hpi := Real.pi_pos
  have he := Real.exp_pos 1
  have hqT : 0 < (q : ℝ) * T := by positivity
  set x := (q : ℝ) * T / (2 * Real.pi) with hx
  have hxpos : 0 < x := by positivity
  have hlog : Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) = Real.log x - 1 := by
    rw [hx, show 2 * Real.pi * Real.exp 1 = (2 * Real.pi) * Real.exp 1 by ring,
      ← div_div, Real.log_div (by positivity) he.ne', Real.log_exp]
  have hlogle : Real.log x - 1 ≤ 0 := by
    rw [← hlog]
    apply Real.log_nonpos (by positivity)
    rw [div_le_one (by positivity)]; exact hband
  have hT' : T / (2 * Real.pi) = x / q := by
    rw [hx]; field_simp
  unfold bookMain
  rw [hlog, hT']
  refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos (by positivity) hlogle⟩
  -- `log x ≥ 1 - 1/x`
  have hl : 1 - 1 / x ≤ Real.log x := by
    have := Real.add_one_le_exp (-Real.log x)
    rw [Real.exp_neg, Real.exp_log hxpos] at this
    have : 1 / x = x⁻¹ := one_div x
    linarith
  have h1 : x * (1 - Real.log x) ≤ 1 := by
    have : x * (1 / x) = 1 := by field_simp
    nlinarith
  have h2 : x * (1 - Real.log x) / q ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have h3 : x / q * (Real.log x - 1) = -(x * (1 - Real.log x) / q) := by ring
  rw [h3]; linarith

/-- AGY task37 helper, CONDITIONAL ON a count bound: in the band `q * T ≤ 2πe`, a bound
`bookCount χ T ≤ 2.389` on the zeros below height `T` gives the band leaf. The count bound itself
needs zeros of explicit `L`-functions below height `2πe`, which is not available. -/
lemma book_zero_count_band_of_count_le_agy37 (χ : DirichletCharacter ℂ q) {T : ℝ}
    (hT : 1 ≤ T) (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1)
    (hcount : bookCount χ T ≤ 2.389) :
    |bookCount χ T - bookMain q T| ≤ bookError q T := by
  obtain ⟨h1, h2⟩ := bookMain_band_agy37 (q := q) hT hband
  have h3 := bookError_ge_agy37 (q := q) hT
  have h4 := bookCount_nonneg_agy37 χ T
  rw [abs_le]; constructor <;> linarith

/-- A modulus congruent to `2` mod `4` carries no primitive character. Writing `q = 2m` with
`m` odd, `φ(2m) = φ(m)`, so the surjective reduction of unit groups is injective and every
character mod `q` factors through `m`. -/
lemma not_isPrimitive_of_mod_four_eq_two_t12956 (χ : DirichletCharacter ℂ q)
    (hq : q % 4 = 2) : ¬ χ.IsPrimitive := by
  intro hχ
  obtain ⟨m, rfl⟩ : ∃ m, q = 2 * m := ⟨q / 2, by omega⟩
  have hm : Odd m := Nat.odd_iff.mpr (by omega)
  have hm0 : 0 < m := hm.pos
  have : NeZero m := ⟨hm0.ne'⟩
  have hd : m ∣ 2 * m := dvd_mul_left m 2
  have hinj : Function.Injective (ZMod.unitsMap hd) :=
    ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨ZMod.unitsMap_surjective hd, by
        rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
          Nat.totient_two_mul_of_odd hm]⟩).1
  have hFT : DirichletCharacter.FactorsThrough χ m := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
    intro x hx
    have hx1 : x = 1 := hinj (by rw [hx, map_one])
    simp [hx1]
  have hcond : χ.conductor ≤ m :=
    Nat.sInf_le ((DirichletCharacter.mem_conductorSet_iff χ).mpr hFT)
  have hone : χ.conductor = 2 * m := (DirichletCharacter.isPrimitive_def χ).mp hχ
  omega

/-- The book count is nondecreasing in the height. -/
lemma bookCount_le_of_le_t12956 (χ : DirichletCharacter ℂ q) {T T' : ℝ} (h : T ≤ T') :
    bookCount χ T ≤ bookCount χ T' := by
  classical
  have hwt' : ∀ ρ : ℂ, 0 ≤ halfWeight T' ρ.im * (mult χ ρ : ℝ) :=
    fun ρ => mul_nonneg (by unfold halfWeight; split_ifs <;> norm_num) (Nat.cast_nonneg _)
  unfold bookCount
  have hsub : (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im) ⊆
      (stripZeros_finite χ T').toFinset.filter (fun ρ => 0 ≤ ρ.im) := by
    intro ρ hρ
    have hmem := (stripZeros_finite χ T).mem_toFinset.mp (Finset.mem_filter.mp hρ).1
    exact Finset.mem_filter.mpr
      ⟨(stripZeros_finite χ T').mem_toFinset.mpr
        ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.trans h⟩, (Finset.mem_filter.mp hρ).2⟩
  have hpoint : ∀ ρ ∈ (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im),
      halfWeight T ρ.im * (mult χ ρ : ℝ) ≤ halfWeight T' ρ.im * (mult χ ρ : ℝ) := by
    intro ρ hρ
    have him : 0 ≤ ρ.im := (Finset.mem_filter.mp hρ).2
    have hbt : |ρ.im| ≤ T :=
      ((stripZeros_finite χ T).mem_toFinset.mp (Finset.mem_filter.mp hρ).1).2.2.2
    have hw : halfWeight T ρ.im ≤ halfWeight T' ρ.im := by
      unfold halfWeight
      by_cases h1 : ρ.im = 0 ∨ ρ.im = T
      · rw [ite_eq_left h1]
        by_cases h2 : ρ.im = 0 ∨ ρ.im = T'
        · rw [ite_eq_left h2]
        · rw [ite_eq_right h2]; norm_num
      · rw [ite_eq_right h1]
        by_cases h2 : ρ.im = 0 ∨ ρ.im = T'
        · rcases h2 with h2 | h2
          · exact absurd (Or.inl h2) h1
          · have hT'0 : 0 ≤ T' := by rw [← h2]; exact him
            have hT'T : T' ≤ T := by
              rw [h2] at hbt
              rw [← abs_of_nonneg hT'0]
              exact hbt
            exact absurd (Or.inr (h2.trans (le_antisymm hT'T h))) h1
        · rw [ite_eq_right h2]
    exact mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)
  exact (Finset.sum_le_sum hpoint).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ρ _ _ => hwt' ρ))

omit [NeZero q] in
/-- On the band the modulus is at most `17`. -/
lemma modulus_le_seventeen_t12956 {T : ℝ} (hT : 1 ≤ T)
    (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) : q ≤ 17 := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h1 : (q : ℝ) ≤ (q : ℝ) * T := le_mul_of_one_le_right hq0 hT
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpe : 2 * Real.pi * Real.exp 1 < 18 := by
    have h2 : 2 * Real.pi * Real.exp 1 ≤ 2 * 3.15 * 2.72 := by
      have := Real.pi_pos
      have := Real.exp_pos 1
      nlinarith
    linarith [show (2 : ℝ) * 3.15 * 2.72 < 18 by norm_num]
  have hlt : (q : ℝ) < 18 := by linarith
  have : q < 18 := by exact_mod_cast hlt
  omega

/-- LEAF. Bounded band, `q * T ≤ 2πe`. The band bounds the conductor and the height at once,
`q ≤ 2πe` and `T ≤ 2πe`, since `q ≥ 1` and `T ≥ 1`; only zeros of `L(·,χ)` below the fixed
height `2πe` and inside the open unit strip are counted, so the count is a bounded absolute
constant with a bounded multiplicity. The main term is nonpositive here because
`log (qT / (2πe)) ≤ 0`, so the left side is the count plus the modulus of the main term, at
most `T / (2π) * log (2πe / (qT))`, which is at most `2πe / (2π) * log (2πe) < 4.8`; the
error is at least `3.389`. This is the first range of the cut, and it asserts nothing about
the analytic behaviour of `L`. -/
theorem book_zero_count_band (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ}
    (hT : 1 ≤ T) (hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1) :
    |bookCount χ T - bookMain q T| ≤ bookError q T := by
  obtain ⟨_, hmain0⟩ := bookMain_band_agy37 (q := q) hT hband
  have herr := bookError_ge_agy37 (q := q) hT
  have hcount0 := bookCount_nonneg_agy37 χ T
  refine abs_le.mpr ⟨by linarith, ?_⟩
  have hq17 : q ≤ 17 := modulus_le_seventeen_t12956 hT hband
  have hq4 : q % 4 ≠ 2 := fun h => not_isPrimitive_of_mod_four_eq_two_t12956 χ h hχ
  have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hTtop : T ≤ 2 * Real.pi * Real.exp 1 / q := by
    rw [le_div_iff₀ hqpos, mul_comm]; exact hband
  have hmono := bookCount_le_of_le_t12956 χ hTtop
  -- Upper direction: needs a bound on the zeros of `L(·,χ)` below height `2πe / q`, `q ≤ 17`.
  sorry

omit [NeZero q] in
/-- When `2πe ≤ qT` the main term is nonnegative. -/
lemma bookMain_nonneg_t12956 {T : ℝ} (hT : 1 ≤ T)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) : 0 ≤ bookMain q T := by
  unfold bookMain
  have hc : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hT0 : 0 < T := by linarith
  exact mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hc).mpr hmain))

omit [NeZero q] in
/-- An explicit sufficient condition for the main term to be at most the error. -/
lemma bookMain_le_bookError_of_arith_t12956 {T : ℝ} (hT : 1 ≤ T)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T)
    (harith : T / (2 * Real.pi) * (Real.log ((q : ℝ) * T) - 2.8294) ≤
      0.15 * Real.log ((q : ℝ) * T) + 3.389) :
    bookMain q T ≤ bookError q T := by
  have hc : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hpos : 0 < (q : ℝ) * T := hc.trans_le hmain
  have hT0 : 0 < T := by linarith
  unfold bookMain bookError
  rw [Real.log_div hpos.ne' hc.ne']
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) harith
  linarith [log_two_pi_e_ge]

/-- The lower side of the count estimate holds whenever the main term is at most the error. -/
lemma lower_of_bookMain_le_t12956 (χ : DirichletCharacter ℂ q) {T : ℝ}
    (h : bookMain q T ≤ bookError q T) : bookMain q T - bookCount χ T ≤ bookError q T := by
  linarith [bookCount_nonneg_agy37 χ T]

/-- LEAF. Small height, `2πe ≤ q * T` and `T ≤ 2`. The zeros counted lie with `0 ≤ Im ρ ≤ 2`,
a bounded stretch of the critical strip for the single `L`-function attached to `χ`, so what
is counted is a multiplicity sum over a set that does not grow with `q` (the zeros of an
`L`-function below a fixed height grow only like `log q`, and the height `2` leaves room for
the constant `3.389`). Both sides grow like `T / (2π) * log q`, and the difference is
carried by `0.15 * log (qT)`. This is the second range of the cut: the main term is already
nonnegative here, but the Stirling main term of the gamma factor is not yet available with a
sign, so the range is separated from the large-height one. -/
theorem book_zero_count_small_height (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT : 1 ≤ T) (hT2 : T ≤ 2)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    |bookCount χ T - bookMain q T| ≤ bookError q T := by
  have hq4 : q % 4 ≠ 2 := fun h => not_isPrimitive_of_mod_four_eq_two_t12956 χ h hχ
  have hmain0 := bookMain_nonneg_t12956 hT hmain
  have hrest : bookCount χ T - bookMain q T ≤ bookError q T ∧
      (bookError q T < bookMain q T → bookMain q T - bookCount χ T ≤ bookError q T) := by
    sorry
  refine abs_le.mpr ⟨?_, hrest.1⟩
  by_cases h : bookMain q T ≤ bookError q T
  · linarith [lower_of_bookMain_le_t12956 χ h]
  · linarith [hrest.2 (not_le.mp h)]

/-- CONDITIONAL on the upper side at heights just above `T` that are not ordinates of zeros.
The upper side of the count estimate at `T` follows from it by monotonicity and continuity. -/
lemma upper_of_off_ordinates_t12956 (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 1 ≤ T)
    (hoff : ∀ t, T < t → (∀ ρ ∈ stripZeros χ t, |ρ.im| ≠ t) →
      bookCount χ t - bookMain q t ≤ bookError q t) :
    bookCount χ T - bookMain q T ≤ bookError q T := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  obtain ⟨ε, hε, hgap⟩ := exists_gap χ T
  have hev : ∀ᶠ t in 𝓝[>] T, bookCount χ T - bookMain q t ≤ bookError q t := by
    have hmem : Ioo T (T + ε) ∈ 𝓝[>] T := Ioo_mem_nhdsGT (by linarith)
    filter_upwards [hmem] with t ht
    have he := hgap t ht.1 ht.2
    have hnot : ∀ ρ ∈ stripZeros χ t, |ρ.im| ≠ t := by
      intro ρ hρ h
      rw [he] at hρ
      have := hρ.2.2.2
      linarith [ht.1]
    linarith [hoff t ht.1 hnot, bookCount_le_of_le_t12956 χ ht.1.le]
  have hcont1 : ContinuousAt (fun t ↦ bookMain q t) T := by
    unfold bookMain
    have hne : (q : ℝ) * T / (2 * Real.pi * Real.exp 1) ≠ 0 :=
      div_ne_zero (mul_ne_zero hq0 (by linarith)) (by positivity)
    exact ContinuousAt.mul (by fun_prop) (ContinuousAt.log (by fun_prop) hne)
  have hcont2 : ContinuousAt (fun t ↦ bookError q t) T := by
    unfold bookError
    have hne : (q : ℝ) * T ≠ 0 := mul_ne_zero hq0 (by linarith)
    exact ContinuousAt.add (ContinuousAt.mul (by fun_prop) (ContinuousAt.log (by fun_prop) hne))
      (by fun_prop)
  have hL : Tendsto (fun t ↦ bookCount χ T - bookMain q t) (𝓝[>] T)
      (𝓝 (bookCount χ T - bookMain q T)) :=
    (continuousAt_const.sub hcont1).tendsto.mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun t ↦ bookError q t) (𝓝[>] T) (𝓝 (bookError q T)) :=
    hcont2.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hL hR hev

/-- LEAF. Large height, upper side. For `2 ≤ T` and `2πe ≤ q * T`, the increment of the
argument of the completed `L`-function of `χ` around the rectangle with corners `1 + iT`,
`-iT` is bounded above by its Stirling mean `T / π * log (qT / (2π)) - T / π` plus the
variation on the two horizontal segments and the vertical line, which is at most
`0.15 * log (qT) + 3.389` on this range; halving gives the upper bound for the half-weighted
upper count. The upper direction only needs the bound from above on that increment, so this
leaf is strictly weaker than the two sided statement. -/
theorem book_zero_count_large_height_upper (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT : 1 ≤ T) (hT2 : 2 ≤ T)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookCount χ T - bookMain q T ≤ bookError q T := by
  have hq4 : q % 4 ≠ 2 := fun h => not_isPrimitive_of_mod_four_eq_two_t12956 χ h hχ
  refine upper_of_off_ordinates_t12956 χ hT fun t ht hoff => ?_
  have hmain0 := bookMain_nonneg_t12956 (q := q) (hT.trans ht.le)
    (hmain.trans (mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg q)))
  sorry

/-- LEAF. Large height, lower side. On the same range `2 ≤ T`, `2πe ≤ q * T`, the same
increment of the argument is bounded below by its Stirling mean minus the variation along
the boundary, so the half-weighted upper count cannot fall below the main term by more than
the error `0.15 * log (qT) + 3.389`. This is the direction in which the count could a priori
be too small — a zero could sit exactly at a height at which the half weight of the book
count halves its contribution — and it needs the lower bound on the increment, which is a
different input from the upper bound used by the previous leaf. -/
theorem book_zero_count_large_height_lower (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT : 1 ≤ T) (hT2 : 2 ≤ T)
    (hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T) :
    bookMain q T - bookCount χ T ≤ bookError q T := by
  have hq4 : q % 4 ≠ 2 := fun h => not_isPrimitive_of_mod_four_eq_two_t12956 χ h hχ
  by_cases harith : T / (2 * Real.pi) * (Real.log ((q : ℝ) * T) - 2.8294) ≤
      0.15 * Real.log ((q : ℝ) * T) + 3.389
  · exact lower_of_bookMain_le_t12956 χ (bookMain_le_bookError_of_arith_t12956 hT hmain harith)
  by_cases h : bookMain q T ≤ bookError q T
  · exact lower_of_bookMain_le_t12956 χ h
  sorry

/-- Assembly: the split statement follows from the four leaves, with no appeal to the
target. Either `q * T ≤ 2πe`, which is the band leaf, or `2πe ≤ q * T` and then either
`T ≤ 2`, which is the small height leaf, or `2 ≤ T`, where the two one-sided leaves give the
two halves of `abs_le`. -/
theorem book_zero_count_split (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ}
    (hT : 1 ≤ T) :
    |bookCount χ T - bookMain q T| ≤ bookError q T := by
  by_cases hband : (q : ℝ) * T ≤ 2 * Real.pi * Real.exp 1
  · exact book_zero_count_band χ hχ hT hband
  · have hmain : 2 * Real.pi * Real.exp 1 ≤ (q : ℝ) * T := (not_le.mp hband).le
    by_cases hT2 : T ≤ 2
    · exact book_zero_count_small_height χ hχ hT hT2 hmain
    · have hT2' : 2 ≤ T := (not_le.mp hT2).le
      refine abs_le.mpr ⟨?_, book_zero_count_large_height_upper χ hχ hT hT2' hmain⟩
      linarith [book_zero_count_large_height_lower χ hχ hT hT2' hmain]

#print axioms book_zero_count_split

end LeanLab.HelfgottMajor.ZeroCount1623
