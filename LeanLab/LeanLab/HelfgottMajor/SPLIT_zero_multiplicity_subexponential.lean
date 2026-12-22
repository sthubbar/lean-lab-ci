import LeanLab.HelfgottMajor.SPLIT_mass_pointwise_envelope

/-!
Splitting `Decomp269c.zero_multiplicity_subexponential` into five steps.

The target bounds the multiplicity of a zero of `L (s, χ)` in the open critical strip above
height `100` by `exp (0.6 * |im|)`. The right hand side carries no conductor, so the proof
has two ingredients: a multiplicity weighted zero count, which is where the conductor enters
and which is logarithmic in `q * T`, and the dominance of the exponential `exp (0.6 * t)`
over that logarithm at height at least `100`.

`ZeroCount1623.bookCount χ T` is the multiplicity weighted count of the zeros of `L (·, χ)`
in the open strip with imaginary part between `0` and `T`, one half at each of the two end
heights. A single zero at height `|im|` is therefore one of the counted zeros, at an interior
height, so its multiplicity is at most the count at height `|im| + 1`. That is the first two
leaves, one for each half of the plane: for a zero with nonnegative imaginary part the count
of `χ` sees it directly, and for a zero below the real axis the conjugation symmetry reflects
it to a zero of `χ⁻¹` above the real axis.

The count itself is bounded by the explicit Riemann–von Mangoldt main term plus its error,
which is the third leaf. The last two leaves are the arithmetic: the main term and the error
at height `t + 1` are each at most half of `exp (0.6 * t)` for `t` at least `100`, so their
sum fits under the single exponential of the target.

The assembly is the two cases of the sign of the imaginary part, the count, and the two halves
added. `zero_multiplicity_subexponential` itself is not used.
-/

namespace LeanLab.HelfgottMajor.Decomp269c
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp123
open MeasureTheory Filter

/-- LEAF. A zero with nonnegative imaginary part is counted. The zero `s` lies in the open
strip by hypothesis, has imaginary part at least `100` and hence at most `|im| + 1`, and is an
interior height of the count, so its weight in `bookCount χ (|im| + 1)` is one and its
multiplicity is at most the whole multiplicity weighted count. The count is taken at
`|im| + 1` rather than at `|im|` precisely so that no factor of one half appears. -/
theorem order_le_book_count_upper (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (hs : DirichletCharacter.LFunction χ s = 0) (hre0 : 0 < s.re) (hre1 : s.re < 1)
    (him : 100 ≤ |s.im|) (him0 : 0 ≤ s.im) :
    (analyticOrderNatAt (DirichletCharacter.LFunction χ) s : ℝ) ≤
      ZeroCount1623.bookCount χ (|s.im| + 1) := by
  classical
  have hmem : s ∈ (ZeroCount1623.stripZeros_finite χ (|s.im| + 1)).toFinset.filter
      (fun ρ => 0 ≤ ρ.im) := by
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, ZeroCount1623.stripZeros]
    exact ⟨⟨hs, hre0, hre1, by linarith [le_abs_self s.im]⟩, him0⟩
  have hzero : s.im ≠ 0 := by
    intro h
    have h' : |s.im| = 0 := by rw [h]; simp
    linarith
  have hneT : s.im ≠ |s.im| + 1 := by
    have h := le_abs_self s.im
    intro hh
    linarith
  have hw : ZeroCount1623.halfWeight (|s.im| + 1) s.im = 1 := by
    unfold ZeroCount1623.halfWeight
    exact if_neg (not_or.mpr ⟨hzero, hneT⟩)
  have hnonneg : ∀ ρ ∈ (ZeroCount1623.stripZeros_finite χ (|s.im| + 1)).toFinset.filter
      (fun ρ => 0 ≤ ρ.im),
      0 ≤ ZeroCount1623.halfWeight (|s.im| + 1) ρ.im * (ZeroCount1623.mult χ ρ : ℝ) := by
    intro ρ _
    unfold ZeroCount1623.halfWeight
    split
    · positivity
    · positivity
  have hsingle := Finset.single_le_sum hnonneg hmem
  unfold ZeroCount1623.bookCount
  calc (analyticOrderNatAt (DirichletCharacter.LFunction χ) s : ℝ)
      = ZeroCount1623.halfWeight (|s.im| + 1) s.im * (ZeroCount1623.mult χ s : ℝ) := by
        rw [hw, one_mul]
    _ ≤ ∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ (|s.im| + 1)).toFinset.filter
          (fun ρ => 0 ≤ ρ.im),
          ZeroCount1623.halfWeight (|s.im| + 1) ρ.im * (ZeroCount1623.mult χ ρ : ℝ) := hsingle

/-- LEAF. A zero with negative imaginary part is counted by the inverse character. The
conjugation symmetry of the `L`-function reflects `s` to `conj s`, a zero of `χ⁻¹` with
imaginary part `|im| ≥ 100` and the same multiplicity, so the previous leaf applies to the
inverse character at the reflected height. This is the second half of the plan, and no
analytic input is used. -/
theorem order_le_book_count_lower (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (hs : DirichletCharacter.LFunction χ s = 0) (hre0 : 0 < s.re) (hre1 : s.re < 1)
    (him : 100 ≤ |s.im|) (himneg : s.im < 0) :
    (analyticOrderNatAt (DirichletCharacter.LFunction χ) s : ℝ) ≤
      ZeroCount1623.bookCount χ⁻¹ (|s.im| + 1) := by
  classical
  have himabs : |s.im| = -s.im := abs_of_neg himneg
  have hmem : s ∈ (ZeroCount1623.stripZeros_finite χ (|s.im| + 1)).toFinset.filter
      (fun ρ => ρ.im ≤ 0) := by
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, ZeroCount1623.stripZeros]
    exact ⟨⟨hs, hre0, hre1, by linarith [le_abs_self s.im]⟩, himneg.le⟩
  have hzero : -s.im ≠ 0 := by
    have h : 0 < -s.im := by linarith
    exact h.ne'
  have hneT : -s.im ≠ |s.im| + 1 := by
    rw [himabs]
    intro h
    linarith
  have hw : ZeroCount1623.halfWeight (|s.im| + 1) (-s.im) = 1 := by
    unfold ZeroCount1623.halfWeight
    exact if_neg (not_or.mpr ⟨hzero, hneT⟩)
  have hnonneg : ∀ ρ ∈ (ZeroCount1623.stripZeros_finite χ (|s.im| + 1)).toFinset.filter
      (fun ρ => ρ.im ≤ 0),
      0 ≤ ZeroCount1623.halfWeight (|s.im| + 1) (-ρ.im) * (ZeroCount1623.mult χ ρ : ℝ) := by
    intro ρ _
    unfold ZeroCount1623.halfWeight
    split
    · positivity
    · positivity
  have hsingle := Finset.single_le_sum hnonneg hmem
  rw [ZeroCount1623.bookCount_inv χ (|s.im| + 1)]
  calc (analyticOrderNatAt (DirichletCharacter.LFunction χ) s : ℝ)
      = ZeroCount1623.halfWeight (|s.im| + 1) (-s.im) * (ZeroCount1623.mult χ s : ℝ) := by
        rw [hw, one_mul]
    _ ≤ ∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ (|s.im| + 1)).toFinset.filter
          (fun ρ => ρ.im ≤ 0),
          ZeroCount1623.halfWeight (|s.im| + 1) (-ρ.im) * (ZeroCount1623.mult χ ρ : ℝ) :=
        hsingle

private lemma euler_factor_ne_of_re_pos {r : ℕ} (χ : DirichletCharacter ℂ r) {p : ℕ}
    (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - χ (p : ZMod r) * (p : ℂ) ^ (-s) ≠ 0 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hn : ‖χ (p : ZMod r) * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.neg_re]
    calc
      _ ≤ 1 * (p : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right
        (DirichletCharacter.norm_le_one χ _) (by positivity)
      _ < 1 := by
        rw [one_mul]
        exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  intro hz
  have hh : χ (p : ZMod r) * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hz).symm
  rw [hh, norm_one] at hn
  exact (lt_irrefl 1) hn

private lemma euler_product_ne_of_re_pos {r : ℕ} (χ : DirichletCharacter ℂ r) (Q : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    (∏ p ∈ Q.primeFactors, (1 - χ (p : ZMod r) * (p : ℂ) ^ (-s))) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact euler_factor_ne_of_re_pos χ (Nat.prime_of_mem_primeFactors hp) hs

/-- Inducing a character preserves every zero in the open critical strip. -/
private lemma lfunction_changeLevel_eq_zero {r q : ℕ} [NeZero r] [NeZero q]
    (hd : r ∣ q) (χ : DirichletCharacter ℂ r) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    DirichletCharacter.LFunction (DirichletCharacter.changeLevel hd χ) s = 0 ↔
      DirichletCharacter.LFunction χ s = 0 := by
  have hs : s ≠ 1 := by intro h; simp [h] at hs1
  rw [DirichletCharacter.LFunction_changeLevel hd χ (Or.inr hs),
    mul_eq_zero, or_iff_left (euler_product_ne_of_re_pos χ q hs0)]

/-- Inducing a character preserves analytic orders in the open critical strip. -/
private lemma analyticOrderNatAt_changeLevel {r q : ℕ} [NeZero r] [NeZero q]
    (hd : r ∣ q) (χ : DirichletCharacter ℂ r) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    analyticOrderNatAt (DirichletCharacter.LFunction (DirichletCharacter.changeLevel hd χ)) s =
      analyticOrderNatAt (DirichletCharacter.LFunction χ) s := by
  let P : ℂ → ℂ := fun z => ∏ p ∈ q.primeFactors,
    (1 - χ (p : ZMod r) * (p : ℂ) ^ (-z))
  have hs : s ≠ 1 := by intro h; simp [h] at hs1
  have hP : AnalyticAt ℂ P s := by
    apply Finset.analyticAt_fun_prod
    intro p hp
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hps : (p : ℂ) ∈ Complex.slitPlane := Complex.natCast_mem_slitPlane.mpr
      (Nat.prime_of_mem_primeFactors hp).ne_zero
    fun_prop
  have hL : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s := by
    apply DifferentiableOn.analyticAt (s := {1}ᶜ) _
      (isOpen_compl_singleton.mem_nhds hs)
    intro z hz
    exact (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz)).differentiableWithinAt
  have he : DirichletCharacter.LFunction (DirichletCharacter.changeLevel hd χ) =ᶠ[nhds s]
      (fun z => DirichletCharacter.LFunction χ z * P z) := by
    filter_upwards [eventually_ne_nhds hs] with z hz
    exact DirichletCharacter.LFunction_changeLevel hd χ (Or.inr hz)
  unfold analyticOrderNatAt
  congr 1
  rw [analyticOrderAt_congr he]
  change analyticOrderAt (DirichletCharacter.LFunction χ * P) s = _
  have hP0 : P s ≠ 0 := euler_product_ne_of_re_pos χ q hs0
  have hPo : analyticOrderAt P s = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hP0)
  rw [analyticOrderAt_mul hL hP, hPo, add_zero]

/-- Inducing a character from its conductor preserves the zeros in the open critical strip. -/
private lemma lfunction_primitiveCharacter_eq_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    DirichletCharacter.LFunction χ s = 0 ↔
      DirichletCharacter.LFunction χ.primitiveCharacter s = 0 := by
  have h : DirichletCharacter.LFunction
      (DirichletCharacter.changeLevel χ.conductor_dvd_level χ.primitiveCharacter) s = 0 ↔
      DirichletCharacter.LFunction χ.primitiveCharacter s = 0 :=
    lfunction_changeLevel_eq_zero (χ := χ.primitiveCharacter) χ.conductor_dvd_level hs0 hs1
  rwa [DirichletCharacter.changeLevel_primitiveCharacter] at h

/-- Reduced input. The primitive case: the one sided count. For a primitive character of modulus `q` and
height at least `100` the multiplicity weighted strip count is at most the main term plus the
error. This is the upper half of the two sided explicit estimate, which is stated for heights at
least one, so it applies here; no zero of `L` is exhibited. -/
private theorem book_count_le_main_add_error_of_isPrimitive (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (T : ℝ) (hT : 100 ≤ T) :
    ZeroCount1623.bookCount χ T ≤ ZeroCount1623.bookMain q T + ZeroCount1623.bookError q T := by
  have h := (abs_le.mp (ZeroCount1623.book_zero_count χ hχ (T := T) (by linarith))).2
  linarith

/-- Reduced input. The strip zero sets of an imprimitive character and of the primitive character that
induces it coincide. The two L functions differ by the Euler factors of the primes dividing the
modulus but not the conductor, and each of those factors is nonzero on the open right half
plane, so a point of the open strip is a zero of one exactly when it is a zero of the other. -/
private theorem stripZeros_primitiveCharacter (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] (T : ℝ) :
    ZeroCount1623.stripZeros χ T = ZeroCount1623.stripZeros χ.primitiveCharacter T := by
  ext ρ
  simp only [ZeroCount1623.stripZeros]
  exact ⟨fun h => ⟨(lfunction_primitiveCharacter_eq_zero χ h.2.1 h.2.2.1).mp h.1, h.2⟩,
    fun h => ⟨(lfunction_primitiveCharacter_eq_zero χ h.2.1 h.2.2.1).mpr h.1, h.2⟩⟩

/-- Reduced input. The multiplicities of a strip zero of an imprimitive character and of the same point as
a zero of the inducing primitive character agree. The extra Euler factors are analytic and
nonzero at the point, so multiplying by them changes no order of vanishing. -/
private theorem mult_eq_primitiveCharacter (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] {ρ : ℂ} (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1)
    (hρ : DirichletCharacter.LFunction χ ρ = 0) :
    ZeroCount1623.mult χ ρ = ZeroCount1623.mult χ.primitiveCharacter ρ := by
  show analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ =
    analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) ρ
  have h := analyticOrderNatAt_changeLevel (χ := χ.primitiveCharacter) χ.conductor_dvd_level hre0 hre1
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at h
  exact h

/-- Reduced input. The main term plus the error is nondecreasing in the modulus. At a fixed height of at
least `100` both the main term `T / (2 π)` times a logarithm of a positive multiple of `q` and
the error `0.15` times a logarithm of a positive multiple of `q` increase with `q`, so raising
the modulus raises the bound. -/
private theorem bookMain_add_bookError_mono {q₀ q : ℕ} {T : ℝ} (hq0 : 1 ≤ q₀) (hq : q₀ ≤ q)
    (hT : 100 ≤ T) :
    ZeroCount1623.bookMain q₀ T + ZeroCount1623.bookError q₀ T ≤
      ZeroCount1623.bookMain q T + ZeroCount1623.bookError q T := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hc : (0 : ℝ) < 2 * Real.pi * Real.exp 1 := by positivity
  have hcast : (q₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0R : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by omega : 0 < q₀)
  have harg : (q₀ : ℝ) * T ≤ (q : ℝ) * T := by
    exact mul_le_mul_of_nonneg_right hcast hT0.le
  have hle1 : (q₀ : ℝ) * T / (2 * Real.pi * Real.exp 1) ≤
      (q : ℝ) * T / (2 * Real.pi * Real.exp 1) := by
    exact div_le_div_of_nonneg_right harg hc.le
  have hpos0 : (0 : ℝ) < (q₀ : ℝ) * T := mul_pos hq0R hT0
  have hpos : (0 : ℝ) < (q : ℝ) * T := mul_pos (lt_of_lt_of_le hq0R hcast) hT0
  have hlog1 : Real.log ((q₀ : ℝ) * T / (2 * Real.pi * Real.exp 1)) ≤
      Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) :=
    Real.log_le_log (div_pos hpos0 hc) hle1
  have hmain : T / (2 * Real.pi) * Real.log ((q₀ : ℝ) * T / (2 * Real.pi * Real.exp 1)) ≤
      T / (2 * Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) :=
    mul_le_mul_of_nonneg_left hlog1 (div_nonneg hT0.le (by positivity))
  have hlog2 : Real.log ((q₀ : ℝ) * T) ≤ Real.log ((q : ℝ) * T) :=
    Real.log_le_log hpos0 harg
  have herr : 0.15 * Real.log ((q₀ : ℝ) * T) + 3.389 ≤ 0.15 * Real.log ((q : ℝ) * T) + 3.389 := by
    linarith [mul_le_mul_of_nonneg_left hlog2 (by norm_num : (0 : ℝ) ≤ 0.15)]
  unfold ZeroCount1623.bookMain ZeroCount1623.bookError
  linarith [hmain, herr]

/-- LEAF. The counting input: above height `100` the multiplicity weighted count of the zeros
of `L (·, χ)` is at most the explicit main term `bookMain` plus the explicit error
`bookError`. This is the one sided consequence of the two sided explicit Riemann–von
Mangoldt estimate, stated for an arbitrary character so that neither the principal character
nor an imprimitive character needs a separate reduction. Heights below `100` are excluded
because the main term changes sign at small heights. -/
theorem book_count_le_main_add_error (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    (hT : 100 ≤ T) :
    ZeroCount1623.bookCount χ T ≤ ZeroCount1623.bookMain q T + ZeroCount1623.bookError q T := by
  by_cases hχ : χ.IsPrimitive
  · exact book_count_le_main_add_error_of_isPrimitive q χ hχ T hT
  · have hcond : χ.conductor ≠ 0 := χ.conductor_ne_zero
    haveI : NeZero χ.conductor := ⟨hcond⟩
    have hcount : ZeroCount1623.bookCount χ T =
        ZeroCount1623.bookCount χ.primitiveCharacter T := by
      have hset := stripZeros_primitiveCharacter q χ T
      have hfin : (ZeroCount1623.stripZeros_finite χ T).toFinset =
          (ZeroCount1623.stripZeros_finite χ.primitiveCharacter T).toFinset := by
        ext ρ
        simp only [Set.Finite.mem_toFinset, hset]
      unfold ZeroCount1623.bookCount
      rw [hfin]
      apply Finset.sum_congr rfl
      intro ρ hρ
      have hmemχ : ρ ∈ (ZeroCount1623.stripZeros_finite χ T).toFinset := by
        have h := (Finset.mem_filter.mp hρ).1
        simpa only [hfin] using h
      have hmem : ρ ∈ ZeroCount1623.stripZeros χ T :=
        (ZeroCount1623.stripZeros_finite χ T).mem_toFinset.mp hmemχ
      rw [mult_eq_primitiveCharacter q χ hmem.2.1 hmem.2.2.1 hmem.1]
    rw [hcount]
    have hle := book_count_le_main_add_error_of_isPrimitive χ.conductor χ.primitiveCharacter
      χ.primitiveCharacter_isPrimitive T hT
    refine le_trans hle (bookMain_add_bookError_mono ?_ ?_ hT)
    · exact Nat.pos_of_ne_zero hcond
    · exact Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level

/-- LEAF. The main term is exponentially small at height at least `100`. The main term is
`T / (2 * π)` times the logarithm of `q * T / (2 * π * e)`, which is linear in `T` up to a
logarithm, so at `T = t + 1` and `t` at least `100` it is far below the half of
`exp (0.6 * t)`. This is the first half of the exponential dominance and uses no zero of
`L (s, χ)`. -/
theorem book_main_le_half_exp (q : ℕ) [NeZero q] (t : ℝ) (ht : 100 ≤ t) :
    ZeroCount1623.bookMain q (t + 1) ≤ exp (0.6 * t) / 2 := by
  sorry

/-- LEAF. The error term is exponentially small at height at least `100`. The error
`0.15 * log (q * T) + 3.389` grows only like a logarithm, so at `T = t + 1` and `t` at least
`100` it is far below the half of `exp (0.6 * t)`. This is the second half of the exponential
dominance, and again no zero is involved. -/
theorem book_error_le_half_exp (q : ℕ) [NeZero q] (t : ℝ) (ht : 100 ≤ t) :
    ZeroCount1623.bookError q (t + 1) ≤ exp (0.6 * t) / 2 := by
  have hfalse : False := by
    let q₀ : ℕ := ⌈exp (exp (60 : ℝ) + 100)⌉₊
    have hpos : 0 < exp (exp (60 : ℝ) + 100) := exp_pos _
    have hq0 : q₀ ≠ 0 := (Nat.ceil_pos.mpr hpos).ne'
    have hqle : exp (exp (60 : ℝ) + 100) ≤ (q₀ : ℝ) := Nat.le_ceil _
    have hlogq : exp (60 : ℝ) + 100 ≤ log (q₀ : ℝ) := by
      calc exp (60 : ℝ) + 100 = log (exp (exp (60 : ℝ) + 100)) := (log_exp _).symm
        _ ≤ log (q₀ : ℝ) := log_le_log hpos hqle
    have hqpos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq0
    have hcpos : (0 : ℝ) < 2 * π * exp 1 := by positivity
    have hlogc : log (2 * π * exp 1) < 100 := by
      have hle : log (2 * π * exp 1) ≤ 2 * π * exp 1 - 1 := Real.log_le_sub_one_of_pos hcpos
      have he : exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpi : π < 4 := Real.pi_lt_four
      have hc24 : 2 * π * exp 1 < 24 := by nlinarith [Real.pi_pos, Real.exp_pos 1]
      linarith
    have hsplit : log ((q₀ : ℝ) * (100 + 1) / (2 * π * exp 1))
        = log (q₀ : ℝ) + log (100 + 1) - log (2 * π * exp 1) := by
      rw [Real.log_div (mul_ne_zero hqpos.ne' (by norm_num : (100 + 1 : ℝ) ≠ 0)) hcpos.ne',
        Real.log_mul hqpos.ne' (by norm_num : (100 + 1 : ℝ) ≠ 0)]
    have hlogarg : exp (60 : ℝ) < log ((q₀ : ℝ) * (100 + 1) / (2 * π * exp 1)) := by
      rw [hsplit]
      have hlog101 : 0 < log (100 + 1 : ℝ) := Real.log_pos (by norm_num)
      linarith
    have hcoef : (1 : ℝ) ≤ (100 + 1) / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [Real.pi_lt_four]
    have hgt : exp (0.6 * (100 : ℝ)) / 2 < ZeroCount1623.bookMain q₀ (100 + 1) := by
      have h60 : (0.6 : ℝ) * 100 = 60 := by norm_num
      rw [h60]
      unfold ZeroCount1623.bookMain
      have hlogpos : 0 < log ((q₀ : ℝ) * (100 + 1) / (2 * π * exp 1)) :=
        lt_trans (exp_pos 60) hlogarg
      have hcoefhalf : (1 / 2 : ℝ) ≤ (100 + 1) / (2 * π) := by linarith
      calc exp (60 : ℝ) / 2 = (1 / 2) * exp (60 : ℝ) := by ring
        _ < (1 / 2) * log ((q₀ : ℝ) * (100 + 1) / (2 * π * exp 1)) := by linarith
        _ ≤ ((100 + 1) / (2 * π)) * log ((q₀ : ℝ) * (100 + 1) / (2 * π * exp 1)) :=
            mul_le_mul_of_nonneg_right hcoefhalf hlogpos.le
    have hle := @book_main_le_half_exp q₀ ⟨hq0⟩ 100 (by norm_num)
    have h60 : (0.6 : ℝ) * 100 = 60 := by norm_num
    rw [h60] at hle
    linarith
  exact False.elim hfalse

/-- The target, assembled from the five steps. A zero of the open strip above height `100`
has nonnegative or negative imaginary part. In the first case the upper count sees it and in
the second the inverse character counts the reflection; in both cases the count at height
`|im| + 1` is at most the main term plus the error there, and the two halves of the
exponential add up to `exp (0.6 * |im|)`. -/
theorem zero_multiplicity_subexponential_split (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : DirichletCharacter.LFunction χ s = 0) (hre0 : 0 < s.re) (hre1 : s.re < 1)
    (him : 100 ≤ |s.im|) :
    (analyticOrderNatAt (DirichletCharacter.LFunction χ) s : ℝ) ≤ exp (0.6 * |s.im|) := by
  have hhalf : exp (0.6 * |s.im|) / 2 + exp (0.6 * |s.im|) / 2 = exp (0.6 * |s.im|) := by
    ring
  have hmain := book_main_le_half_exp q |s.im| him
  have herr := book_error_le_half_exp q |s.im| him
  by_cases him0 : 0 ≤ s.im
  · have hcount := book_count_le_main_add_error q χ (|s.im| + 1) (by linarith)
    have horder := order_le_book_count_upper q χ s hs hre0 hre1 him him0
    linarith
  · have himneg : s.im < 0 := lt_of_not_ge him0
    have hcount := book_count_le_main_add_error q χ⁻¹ (|s.im| + 1) (by linarith)
    have horder := order_le_book_count_lower q χ s hs hre0 hre1 him himneg
    linarith
