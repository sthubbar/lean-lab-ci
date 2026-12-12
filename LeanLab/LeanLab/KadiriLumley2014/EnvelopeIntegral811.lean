import LeanLab.KadiriLumley2014.EndpointCauchyAudit772

/-! P0059 pages 5 and 9, weighted derivative bounds for Table 2.
AI wrote this Lean code. -/

namespace LeanLab.KadiriLumley2014.Envelope811
open Real Set intervalIntegral Task64

/-- LEAF P0059 page 5 display 2.21 and page 9 display 2.58. Class EASY.
A signed lower bound for a polynomial controls the loss from integrating its
absolute value against a nonnegative weight bounded by two. -/
theorem signed_piece_bound {p w F : ℝ → ℝ} {a b ε s : ℝ} (hab : a ≤ b)
    (hp : Continuous p) (hw : Continuous w) (hε : 0 ≤ ε) (hs : s = 1 ∨ s = -1)
    (hw2 : ∀ t ∈ Icc a b, 0 ≤ w t ∧ w t ≤ 2)
    (hsg : ∀ t ∈ Icc a b, -ε ≤ s * p t)
    (hF : ∀ t, HasDerivAt F (w t * p t) t) :
    (∫ t in a..b, w t * |p t|) ≤ s * (F b - F a) + 4 * ε * (b - a) := by
  have hc : Continuous (fun t => w t * p t) := hw.mul hp
  have hsc : Continuous (fun t => s * (w t * p t)) := continuous_const.mul hc
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) (fun t _ => hF t) (hc.intervalIntegrable _ _)
  calc
    _ ≤ ∫ t in a..b, s * (w t * p t) + 4 * ε := by
      apply intervalIntegral.integral_mono_on hab ((hw.mul hp.abs).intervalIntegrable _ _)
        (((continuous_const.mul hc).add continuous_const).intervalIntegrable _ _)
      intro t ht
      obtain ⟨hw0, hw'⟩ := hw2 t ht
      have h := hsg t ht
      have ha : |p t| ≤ s * p t + 2 * ε := by
        rw [abs_le]
        rcases hs with rfl | rfl <;> constructor <;> linarith
      change w t * |p t| ≤ s * (w t * p t) + 4 * ε
      nlinarith only [mul_le_mul_of_nonneg_left ha hw0, mul_le_mul_of_nonneg_right hw' hε]
    _ = _ := by
      rw [intervalIntegral.integral_add (hsc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul, hInt,
        intervalIntegral.integral_const]
      simp [smul_eq_mul, mul_comm]

/-- P0059 page 10, Rodrigues formula. Rational monomial coefficient of the
shifted Legendre polynomial with value one at zero. -/
def legendreCoefficient (m k : ℕ) : ℚ :=
  (-1)^k * m.choose k * (m + k).choose m

/-- LEAF P0059 page 10, Rodrigues formula. Class EASY.
The rational coefficient formula evaluates to the shifted polynomial in Mathlib. -/
theorem legendre_coefficient_sum (m : ℕ) (t : ℝ) :
    shiftedLegendreValue m t =
      ∑ k ∈ Finset.range (m + 1), (legendreCoefficient m k : ℝ) * t^k := by
  simp [shiftedLegendreValue, Polynomial.shiftedLegendre, legendreCoefficient,
    Polynomial.map_sum, Polynomial.eval_finsetSum]

/-- P0059 page 10, Rodrigues formula. Multiply a rational coefficient list
in increasing degree order by the factor r minus X. -/
def multiplyRoot (r : ℚ) (cs : List ℚ) : List ℚ :=
  List.ofFn fun i : Fin (cs.length + 1) =>
    r * cs.getD i 0 - if i.val = 0 then 0 else cs.getD (i.val - 1) 0

/-- P0059 page 10. Evaluate an ascending rational coefficient list at a real argument. -/
noncomputable def evaluateCoefficients (cs : List ℚ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range cs.length, (cs.getD i 0 : ℝ) * t^i

/-- LEAF P0059 page 10, Rodrigues formula. Class EASY.
Multiplication by a rational linear factor agrees with real evaluation. -/
theorem evaluate_multiplyRoot (r : ℚ) (cs : List ℚ) (t : ℝ) :
    evaluateCoefficients (multiplyRoot r cs) t =
      (r - t) * evaluateCoefficients cs t := by
  unfold evaluateCoefficients
  have hlen : (multiplyRoot r cs).length = cs.length + 1 := by simp [multiplyRoot]
  rw [hlen]
  have hget (i : ℕ) (hi : i < cs.length + 1) :
      (multiplyRoot r cs).getD i 0 =
        r * cs.getD i 0 - (if i = 0 then 0 else cs.getD (i - 1) 0) := by
    simp only [multiplyRoot, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      dite_eq_left hi, Option.getD_some]
  calc
    _ = ∑ i ∈ Finset.range (cs.length + 1),
          ((r : ℝ) * (cs.getD i 0 : ℝ) * t^i -
            (if i = 0 then 0 else (cs.getD (i - 1) 0 : ℝ)) * t^i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hget i (Finset.mem_range.mp hi)]
      push_cast
      split_ifs <;> push_cast <;> ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.add_one_sub_one, Nat.succ_ne_zero, ite_false, ite_true, zero_mul, add_zero]
      have hz : cs.getD cs.length 0 = 0 := by simp [List.getD_eq_getElem?_getD]
      rw [hz]
      push_cast
      simp only [mul_zero, zero_mul, add_zero, pow_succ]
      simp_rw [mul_assoc (r : ℝ), ← mul_assoc (cs.getD _ 0 : ℝ)]
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      ring

/-- P0059 page 10. Coefficients of scale times the product of a j minus X
over the cut points numbered from one through m. -/
def rootCoefficients (a : ℕ → ℚ) (scale : ℚ) : ℕ → List ℚ
  | 0 => [scale]
  | m + 1 => multiplyRoot (a (m + 1)) (rootCoefficients a scale m)

/-- LEAF P0059 page 10, Rodrigues formula. Class EASY.
The coefficient computation represents the full product at every real point. -/
theorem rootCoefficients_spec (a : ℕ → ℚ) (scale : ℚ) (m : ℕ) (t : ℝ) :
    (rootCoefficients a scale m).length = m + 1 ∧
    evaluateCoefficients (rootCoefficients a scale m) t =
      scale * ∏ j ∈ Finset.range m, ((a (j + 1) : ℝ) - t) := by
  induction m with
  | zero => simp [rootCoefficients, evaluateCoefficients]
  | succ m ih =>
    constructor
    · simp [rootCoefficients, multiplyRoot, ih.1]
    · rw [rootCoefficients, evaluate_multiplyRoot, ih.2, Finset.prod_range_succ]
      ring

/-- LEAF P0059 page 10, Rodrigues formula. Class EASY.
The sum of the absolute rational coefficient errors bounds the error of
the approximate factorization at each point of the unit interval. -/
theorem legendre_approximation {m : ℕ} {a : ℕ → ℚ} {scale ε : ℚ}
    (he : ∑ k ∈ Finset.range (m + 1),
      |legendreCoefficient m k - (rootCoefficients a scale m).getD k 0| ≤ ε)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    |shiftedLegendreValue m t - scale * ∏ k ∈ Finset.range m, ((a (k + 1) : ℝ) - t)| ≤ ε := by
  obtain ⟨hlen, hval⟩ := rootCoefficients_spec a scale m t
  rw [← hval, evaluateCoefficients, hlen, legendre_coefficient_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hreal := (Rat.cast_le (K := ℝ)).mpr he
  push_cast at hreal
  apply le_trans _ hreal
  apply Finset.sum_le_sum
  intro k _
  rw [← sub_mul, abs_mul, abs_of_nonneg (pow_nonneg ht.1 _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)

/-- LEAF P0059 page 10 after Lemma 3.1. Class EASY.
The product of the rational linear factors has sign minus one to the interval
index between two consecutive increasing cut points. -/
theorem product_sign_on_piece {m i : ℕ} (hi : i ≤ m) {a : ℕ → ℚ} (ha : Monotone a)
    {t : ℝ} (ht : (a i : ℝ) ≤ t ∧ t ≤ (a (i + 1) : ℝ)) :
    0 ≤ (-1 : ℝ)^i * ∏ j ∈ Finset.range m, ((a (j + 1) : ℝ) - t) := by
  let f (j : ℕ) := (a (j + 1) : ℝ) - t
  have he : (∏ j ∈ Finset.range m, f j) =
      (∏ j ∈ Finset.range i, f j) * ∏ j ∈ Finset.range (m-i), f (i + j) := by
    simpa [Nat.add_sub_of_le hi] using Finset.prod_range_add f i (m-i)
  change 0 ≤ (-1 : ℝ)^i * ∏ j ∈ Finset.range m, f j
  rw [he, ← mul_assoc]
  apply mul_nonneg
  · rw [show (-1 : ℝ)^i = ∏ _j ∈ Finset.range i, (-1 : ℝ) by simp, ← Finset.prod_mul_distrib]
    apply Finset.prod_nonneg
    intro j hj
    have hj' : j + 1 ≤ i := by simpa using Finset.mem_range.mp hj
    have hle : (a (j + 1) : ℝ) ≤ a i := by exact_mod_cast ha hj'
    dsimp [f]
    linarith [ht.1]
  · apply Finset.prod_nonneg
    intro j _
    have hle : (a (i + 1) : ℝ) ≤ a (i + j + 1) := by exact_mod_cast ha (by omega : i + 1 ≤ i + j + 1)
    exact sub_nonneg.mpr (ht.2.trans hle)

/-- P0059 page 5 display 2.21. The polynomial primitive of the signed
weighted shifted Legendre polynomial, with zero constant term. -/
def weightedPrimitive {K : Type*} [Field K] [CharZero K]
    (m : ℕ) (δ t : K) : K :=
  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 2),
    ((legendreCoefficient m i : K) * (m + 1).choose j * δ^j /
      ((i + j + 1 : ℕ) : K)) * t^(i + j + 1)

/-- LEAF P0059 page 5 display 2.21 and page 10 Rodrigues formula. Class EASY.
Differentiation recovers the exact signed weighted integrand. -/
theorem weightedPrimitive_derivative (m : ℕ) (δ t : ℝ) :
    HasDerivAt (weightedPrimitive m δ)
      ((1 + δ*t)^(m+1) * shiftedLegendreValue m t) t := by
  let C (i j : ℕ) := (legendreCoefficient m i : ℝ) * (m + 1).choose j * δ^j
  have h (i j : ℕ) : HasDerivAt (fun x : ℝ => C i j / (i+j+1 : ℕ) * x^(i+j+1))
      (C i j * t^(i+j)) t := by
    convert (hasDerivAt_pow (i+j+1) t).const_mul (C i j / ((i+j+1 : ℕ) : ℝ)) using 1
    simp only [Nat.add_one_sub_one]
    field_simp
  have hs := HasDerivAt.fun_sum (u := Finset.range (m + 1)) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.range (m + 2)) (fun j _ => h i j))
  convert hs using 1 <;> try rfl
  rw [legendre_coefficient_sum, add_comm 1 _, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [one_pow, mul_one, mul_pow, pow_add, C]
  ring

/-- LEAF P0059 page 5 display 2.21 and page 9 display 2.58. Class MEDIUM.
Rational cut points, a coefficient error bound and a rational signed integral
budget certify a concrete normalized derivative factor. -/
theorem higherFactor_of_rational_cuts (m : ℕ) (δ scale ε cap : ℚ) (a : ℕ → ℚ)
    (hm : Monotone a) (h0 : a 0 = 0) (h1 : a (m + 1) = 1)
    (hδ : 0 ≤ δ) (hs : 0 ≤ scale) (hε : 0 ≤ ε) (hw2 : (1 + δ)^(m+1) ≤ 2)
    (herr : ∑ k ∈ Finset.range (m + 1),
      |legendreCoefficient m k - (rootCoefficients a scale m).getD k 0| ≤ ε)
    (hbudget : ((2*m+1).factorial : ℚ) / m.factorial *
      ∑ i ∈ Finset.range (m+1), ((-1)^i *
        (weightedPrimitive m δ (a (i+1)) - weightedPrimitive m δ (a i)) +
        4 * ε * (a (i+1) - a i)) ≤ cap) :
    higherFactor m δ ≤ cap := by
  let w (t : ℝ) := (1 + (δ : ℝ)*t)^(m+1)
  let A (i : ℕ) : ℝ := a i
  have hA : Monotone A := fun i j h => by dsimp [A]; exact_mod_cast hm h
  have hA0 : A 0 = 0 := by simp [A, h0]
  have hA1 : A (m+1) = 1 := by simp [A, h1]
  have hd : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hp : Continuous (shiftedLegendreValue m) := Polynomial.continuous _
  have hi (i : ℕ) (him : i ≤ m) :
      (∫ t in A i..A (i+1), w t * |shiftedLegendreValue m t|) ≤
        (-1 : ℝ)^i * (weightedPrimitive m (δ : ℝ) (A (i+1)) -
          weightedPrimitive m (δ : ℝ) (A i)) + 4 * ε * (A (i+1) - A i) := by
    have hsign := neg_one_pow_eq_or ℝ i
    apply signed_piece_bound (hA (by omega)) hp hw (by exact_mod_cast hε) hsign _ _
      (weightedPrimitive_derivative m δ)
    · intro t ht
      have ht0 : 0 ≤ t := hA0 ▸ (hA (Nat.zero_le i)).trans ht.1
      have ht1 : t ≤ 1 := hA1 ▸ ht.2.trans (hA (by omega : i+1 ≤ m+1))
      have hn : 0 ≤ 1 + (δ : ℝ)*t := by positivity
      refine ⟨pow_nonneg hn _, (pow_le_pow_left₀ hn (b := 1 + (δ : ℝ)) ?_ _).trans (by exact_mod_cast hw2)⟩
      linarith [mul_le_of_le_one_right hd ht1]
    · intro t ht
      have ht0 : 0 ≤ t := hA0 ▸ (hA (Nat.zero_le i)).trans ht.1
      have ht1 : t ≤ 1 := hA1 ▸ ht.2.trans (hA (by omega : i+1 ≤ m+1))
      have he := abs_le.mp (legendre_approximation herr ⟨ht0, ht1⟩)
      have hprod := product_sign_on_piece him hm ht
      have hmul := mul_nonneg (by exact_mod_cast hs : (0 : ℝ) ≤ scale) hprod
      rcases hsign with h | h <;> rw [h] at hmul ⊢ <;> linarith
  have hsum := Finset.sum_le_sum (s := Finset.range (m+1))
    (fun i hi' => hi i (by simpa using Finset.mem_range.mp hi'))
  have hc : Continuous (fun t => w t * |shiftedLegendreValue m t|) := hw.mul hp.abs
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun i _ =>
    hc.intervalIntegrable (A i) (A (i+1))), hA0, hA1] at hsum
  have hnorm : higherFactor m δ = ((2*m+1).factorial : ℝ)/m.factorial *
      (∫ t in (0 : ℝ)..1, w t * |shiftedLegendreValue m t|) := by
    rw [Task92.higherFactor_eq_shiftedLegendre_integral, weight_mass]
    rw [show (4 : ℝ)^m = 2^(2*m) by rw [pow_mul]; norm_num]
    dsimp only [w]
    field_simp
  have hcast (x : ℚ) : ((weightedPrimitive m δ x : ℚ) : ℝ) =
      weightedPrimitive m (δ : ℝ) (x : ℝ) := by
    unfold weightedPrimitive
    push_cast
    rfl
  have hb := (Rat.cast_le (K := ℝ)).mpr hbudget
  push_cast at hb
  simp_rw [hcast] at hb
  rw [hnorm]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans hb

/-- P0059 page 5 display 2.21. Common denominator of the primitive at a rational
cut with denominator D and a rational smoothing parameter with denominator S. -/
def primitiveDenominator (m S D : ℕ) : ℕ :=
  S^(m+1) * D^(2*m+2) * (2*m+2).factorial

/-- P0059 page 5 display 2.21. Integer numerator of the exact weighted primitive.
The divisions in the summands are exact factorial divisions. -/
def primitiveNumerator (m d S n D : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+2),
    (-1 : ℤ)^i * m.choose i * (m+i).choose m * (m+1).choose j *
    d^j * S^(m+1-j) * n^(i+j+1) * D^(2*m+2-(i+j+1)) *
    (((2*m+2).factorial / (i+j+1) : ℕ) : ℤ)

/-- LEAF P0059 page 5 display 2.21. Class EASY.
Clearing the smoothing and endpoint denominators gives the exact integer
formula for the signed primitive. -/
theorem weightedPrimitive_scaled (m d S n D : ℕ) (hS : 0 < S) (hD : 0 < D) :
    weightedPrimitive m (d / S : ℚ) (n / D : ℚ) =
      (primitiveNumerator m d S n D : ℚ) / primitiveDenominator m S D := by
  have hs : (S : ℚ) ≠ 0 := by exact_mod_cast hS.ne'
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hden : (primitiveDenominator m S D : ℚ) ≠ 0 := by
    unfold primitiveDenominator
    positivity
  rw [eq_div_iff hden]
  unfold weightedPrimitive primitiveNumerator
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_neg, Int.cast_one]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ m+1 := by have := Finset.mem_range.mp hj; omega
  have hij : i+j+1 ≤ 2*m+2 := by have := Finset.mem_range.mp hi; omega
  have hjd := Nat.dvd_factorial (by omega : 0 < i+j+1) hij
  have hsj : (S : ℚ)^(m+1) = S^j * S^(m+1-j) := by
    rw [← pow_add, Nat.add_sub_of_le hj']
  have hdij : (D : ℚ)^(2*m+2) = D^(i+j+1) * D^(2*m+2-(i+j+1)) := by
    rw [← pow_add, Nat.add_sub_of_le hij]
  unfold primitiveDenominator legendreCoefficient
  simp only [Nat.cast_mul, Nat.cast_pow, Rat.cast_id]
  rw [Nat.cast_div hjd (by positivity : ((i+j+1 : ℕ) : ℚ) ≠ 0), div_pow, div_pow, hsj, hdij]
  field_simp

/-- P0059 page 5 display 2.21. Signed sum of the integer primitive differences
over the consecutive cut intervals. -/
def signedNumerator (m d S D : ℕ) (v : ℕ → ℕ) : ℤ :=
  ∑ i ∈ Finset.range (m+1), (-1)^i * (primitiveNumerator m d S (v (i+1)) D -
    primitiveNumerator m d S (v i) D)

/-- LEAF P0059 page 5 display 2.21 and page 9 display 2.58. Class EASY.
A single integer numerator and the total additive coefficient allowance suffice
for the full rational integration budget. -/
theorem signed_budget_scaled (m d S D : ℕ) (v : ℕ → ℕ) (ε : ℚ)
    (hs : 0 < S) (hd : 0 < D) (hv0 : v 0 = 0) (hv1 : v (m+1) = D) :
    ∑ i ∈ Finset.range (m+1), ((-1 : ℚ)^i *
      (weightedPrimitive m (d/S : ℚ) (v (i+1) / D : ℚ) -
       weightedPrimitive m (d/S : ℚ) (v i / D : ℚ)) +
       4 * ε * ((v (i+1) / D : ℚ) - (v i / D : ℚ))) =
    (signedNumerator m d S D v : ℚ) / primitiveDenominator m S D + 4*ε := by
  simp_rw [weightedPrimitive_scaled m d S _ D hs hd]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub (fun i => (v i : ℚ) / D), hv0, hv1]
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [Nat.cast_zero, zero_div, sub_zero, div_self hD, mul_one]
  congr 1
  unfold signedNumerator
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- P0059 page 5 display 2.21. The signed moment of the integer cut points
can be reused for every term of the weighted polynomial of the same degree. -/
def cutMoment (m : ℕ) (v : ℕ → ℕ) (k : ℕ) : ℤ :=
  ∑ q ∈ Finset.range (m+1), (-1 : ℤ)^q * ((v (q+1) : ℤ)^k - (v q : ℤ)^k)

/-- P0059 page 5 display 2.21. Integer form of the signed integral with
the binomial coefficients computed by descending factorial division. -/
def momentNumerator (m d S D : ℕ) (v : ℕ → ℕ) : ℤ :=
      ∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (m+2),
        (-1 : ℤ)^i * Nat.fast_choose m i * Nat.fast_choose (m+i) m * Nat.fast_choose (m+1) j *
        d^j * S^(m+1-j) * D^(2*m+2-(i+j+1)) *
        (((2*m+2).factorial / (i+j+1) : ℕ) : ℤ) * cutMoment m v (i+j+1)

/-- LEAF P0059 page 5 display 2.21. Class EASY.
Grouping the signed endpoint values by monomial degree eliminates repeated
evaluations of the primitive at successive endpoints. -/
theorem signedNumerator_eq_moments (m d S D : ℕ) (v : ℕ → ℕ) :
    signedNumerator m d S D v = momentNumerator m d S D v := by
  unfold signedNumerator primitiveNumerator momentNumerator cutMoment
  rw [← Nat.choose_eq_fast_choose]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- P0059 page 10. Integer numerator of cut i with the final cut repeated
beyond the last subinterval. -/
def cutNumerator (m : ℕ) (ns : List ℕ) (i : ℕ) : ℕ :=
  ns.getD (min i (m+1)) 0

/-- LEAF P0059 page 5 display 2.21 and page 9 display 2.58. Class MEDIUM.
A finite table of integer cuts, an absolute coefficient error and an integer
moment comparison certify the actual normalized derivative integral. -/
theorem higherFactor_integer_certificate (m d S D scale : ℕ) (ε cap : ℚ) (ns : List ℕ)
    (hS : 0 < S) (hD : 0 < D)
    (h0 : cutNumerator m ns 0 = 0) (h1 : cutNumerator m ns (m+1) = D)
    (hmono : ∀ i : Fin (m+1), cutNumerator m ns i ≤ cutNumerator m ns (i+1))
    (hε : 0 ≤ ε) (hw : (1 + (d / S : ℚ))^(m+1) ≤ 2)
    (he : ∑ k ∈ Finset.range (m+1), |legendreCoefficient m k -
      (rootCoefficients (fun i => (cutNumerator m ns i / D : ℚ)) scale m).getD k 0| ≤ ε)
    (hb : ((2*m+1).factorial : ℚ) / m.factorial *
      ((momentNumerator m d S D (cutNumerator m ns) : ℚ) / primitiveDenominator m S D +
        4*ε) ≤ cap) :
    higherFactor m (d/S : ℝ) ≤ cap := by
  let v := cutNumerator m ns
  let a (i : ℕ) : ℚ := v i / D
  have hv : Monotone v := by
    apply monotone_nat_of_le_succ
    intro i
    by_cases hi : i < m+1
    · exact hmono ⟨i, hi⟩
    · simp [v, cutNumerator, min_eq_right (by omega : m+1 ≤ i),
        min_eq_right (by omega : m+1 ≤ i+1)]
  have ha : Monotone a := fun i j h =>
    div_le_div_of_nonneg_right (by exact_mod_cast hv h) (by positivity)
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha0 : a 0 = 0 := by simp [a, v, h0]
  have ha1 : a (m+1) = 1 := by simp [a, v, h1, hD']
  have h := higherFactor_of_rational_cuts m (d/S : ℚ) scale ε cap a ha ha0 ha1
    (by positivity) (by positivity) hε hw he (by
      dsimp only [a]
      rw [signed_budget_scaled m d S D v ε hS hD h0 h1, signedNumerator_eq_moments]
      exact hb)
  simpa only [Rat.cast_div, Rat.cast_natCast] using h

/-- P0059 page 10. Integer coefficients after clearing the common denominator
of each rational cut in the approximate factorization. -/
def integerRootCoefficients (D scale : ℕ) (v : ℕ → ℕ) : ℕ → List ℤ
  | 0 => [scale]
  | m+1 =>
    let cs := integerRootCoefficients D scale v m
    List.ofFn fun k : Fin (m+2) =>
      (v (m+1) : ℤ) * cs.getD k 0 -
        if k.val = 0 then 0 else (D : ℤ) * cs.getD (k.val-1) 0

/-- LEAF P0059 page 10, Rodrigues formula. Class EASY.
Multiplying by the common denominator to the m-th power converts every
approximate rational coefficient into the corresponding integer coefficient. -/
theorem rootCoefficient_scaled (m D scale : ℕ) (v : ℕ → ℕ) (hD : 0 < D) (k : ℕ) :
    (((integerRootCoefficients D scale v m).getD k 0 : ℤ) : ℚ) =
      (rootCoefficients (fun i => (v i / D : ℚ)) scale m).getD k 0 * D^m := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  induction m generalizing k with
  | zero =>
    cases k <;> simp [integerRootCoefficients, rootCoefficients]
  | succ m ih =>
    have hlen := (rootCoefficients_spec (fun i => (v i / D : ℚ)) scale m 0).1
    simp only [integerRootCoefficients, rootCoefficients, multiplyRoot, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hlen]
    by_cases hk : k < m+2
    · simp only [dite_eq_left hk, Option.getD_some, Fin.val_cast, ← List.getD_eq_getElem?_getD]
      split_ifs <;> push_cast <;> rw [ih] <;> try rw [ih]
      all_goals generalize rootCoefficients (fun i => (v i / D : ℚ)) scale m = cs
      all_goals
        field_simp
        ring
    · simp [hk]

/-- P0059 page 10. Sum of the absolute integer coefficient errors after clearing
all cut denominators. -/
def coefficientResidual (m D scale : ℕ) (v : ℕ → ℕ) : ℤ :=
  let cs := integerRootCoefficients D scale v m
  ∑ k ∈ Finset.range (m+1), |(-1 : ℤ)^k * Nat.fast_choose m k *
    Nat.fast_choose (m+k) m * D^m - cs.getD k 0|

/-- LEAF P0059 page 10, Rodrigues formula. Class EASY.
One integer residual comparison bounds the sum of the rational coefficient
errors in the analytic certificate. -/
theorem coefficientResidual_bound {m D scale : ℕ} {v : ℕ → ℕ} {ε : ℚ}
    (hD : 0 < D) (he : (coefficientResidual m D scale v : ℚ) ≤ ε * D^m) :
    ∑ k ∈ Finset.range (m+1), |legendreCoefficient m k -
      (rootCoefficients (fun i => (v i / D : ℚ)) scale m).getD k 0| ≤ ε := by
  apply (le_of_mul_le_mul_right _ (by positivity : 0 < (D : ℚ)^m))
  refine le_trans ?_ he
  rw [Finset.sum_mul]
  unfold coefficientResidual
  push_cast
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [← abs_of_nonneg (by positivity : 0 ≤ (D : ℚ)^m), ← abs_mul,
    rootCoefficient_scaled _ _ _ _ hD, ← Nat.choose_eq_fast_choose]
  unfold legendreCoefficient
  congr 1
  simp only [abs_of_nonneg (pow_nonneg (Nat.cast_nonneg D : 0 ≤ (D : ℚ)) m)]
  generalize rootCoefficients (fun i => (v i / D : ℚ)) scale m = cs
  ring

/-- LEAF P0059 page 5 display 2.21 and page 9 display 2.58. Class MEDIUM.
Exact rational cut points certify the weighted derivative bound used for
Table 2 row 44 on page 13. -/
theorem row44_higher_factor : higherFactor 6 (23300 / 10^12) ≤ 2062644.0897507 := by
  let numerators : List ℕ := [0,
    33765242898423986093849222753003, 169395306766867743169300202490047, 380690406958401545684749139159644,
    619309593041598454315250860840356, 830604693233132256830699797509953, 966234757101576013906150777246997,
    10^33]
  have h := higherFactor_integer_certificate 6 23300 (10^12) (10^33) 924
    (1/10^22) (2062644.0897507) numerators (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by simp only [legendreCoefficient, Nat.choose_eq_fast_choose]; decide +kernel)
    (by dsimp only [momentNumerator]; decide +kernel)
  simpa only [Nat.cast_ofNat, Nat.cast_pow, Rat.cast_ofNat, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_ofScientific] using h

end LeanLab.KadiriLumley2014.Envelope811
