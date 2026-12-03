/-
Split of `prop52_finset`, burst-20261122 session S144.
Helfgott, The ternary Goldbach conjecture is true, arXiv 1312.7748v2, Proposition 5.2,
proof on pages 34 and 35. The proof has two stages:
* display (5.6) together with [Bom74, Thm. 7A] bounds the integral over the major arcs by
  the maximal quotient of `G_q` values times a sum over the Farey arcs of level `Q` and `2Q`;
* the Farey arcs of half width `δ₀Q/2qx` for odd `q ≤ Q` and `δ₀Q/qx` for even `q ≤ 2Q`
  do not overlap, so that sum is at most `∫_{R/Z} |S|² = Σ |a_n|²`.
The glue `prop52_finset_of_leaves` is sorry free.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Ternary.Feed1122Decomp580a

namespace LeanLab.Ternary.Task580
open MeasureTheory

set_option maxHeartbeats 1000000

/-- LEAF: Proposition 5.2 proof, Helfgott 1312.7748v2 pages 34 and 35, display (5.6)
followed by the two bounds from [Bom74, Thm. 7A] on page 35. Class HARD.
The integral of `|S|²` over the arcs `M_{δ₀,Q₀}` is at most the maximal quotient `M` times
`Σ_{q ≤ Q odd} ∫_{|α| ≤ δ₀Q/2qx} Σ_{(b,q)=1} |S(b/q+α)|² dα
 + Σ_{q ≤ 2Q even} ∫_{|α| ≤ δ₀Q/qx} Σ_{(b,q)=1} |S(b/q+α)|² dα`, with `Q = √(x/2δ₀)`. -/
theorem prop52_majorArcs_le_farey (A : Finset ℕ) (a : ℕ → ℂ) (x δ Q₀ : ℝ)
    (hx : 0 < x) (hδ : 1 ≤ δ) (hQ₀ : 1 ≤ Q₀) (hsize : δ * Q₀ ^ 2 ≤ x / 2)
    (hsupport : ∀ n ∈ A, ¬n.Prime ∨ (n : ℝ) ≤ Real.sqrt x → a n = 0)
    (M : ℝ)
    (hM : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ 2 * Q₀ → Even q → ∀ s : ℝ, 1 ≤ s →
      s ≤ 2 * Q₀ / q →
        sieveG q (2 * Q₀ / (s * q)) / sieveG q (2 * Real.sqrt (x / (2 * δ)) / (s * q)) ≤ M) :
    (∫ α in majorArcs x δ Q₀ ∩ Set.Ioc (0 : ℝ) 1,
      ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ ^ 2) ≤
      M * ((∑ q ∈ (Finset.Icc 1 ⌊Real.sqrt (x / (2 * δ))⌋₊).filter (fun q => Odd q),
          ∫ α in (-(δ * Real.sqrt (x / (2 * δ)) / (2 * q * x)))..
            (δ * Real.sqrt (x / (2 * δ)) / (2 * q * x)),
            ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
              ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2) +
        (∑ q ∈ (Finset.Icc 1 ⌊2 * Real.sqrt (x / (2 * δ))⌋₊).filter (fun q => Even q),
          ∫ α in (-(δ * Real.sqrt (x / (2 * δ)) / (q * x)))..
            (δ * Real.sqrt (x / (2 * δ)) / (q * x)),
            ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
              ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2)) := by
  sorry

/-! ### Preliminaries for the Farey arc step, page 35 -/

/-- `δQ² = x/2` for `Q = √(x/2δ)`, Helfgott 1312.7748v2 page 33. -/
private lemma delta_Q_sq580 (x δ : ℝ) (hx : 0 < x) (hδ : 0 < δ) :
    δ * Real.sqrt (x / (2 * δ)) ^ 2 = x / 2 := by
  rw [Real.sq_sqrt (by positivity)]
  field_simp

/-- `e(n) = 1` for a natural number `n`, Helfgott 1312.7748v2 page 10 equation (3.1). -/
private lemma exp_natCast_eq_one (n : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)) = 1 := by
  rw [Complex.exp_eq_one_iff]
  exact ⟨(n : ℤ), by push_cast; ring⟩

/-- `e(s + n) = e(s)` for a natural number `n`. -/
private lemma mmsE_add_natCast (s : ℝ) (n : ℕ) :
    LeanLab.Ternary.MMS.e (s + (n : ℝ)) = LeanLab.Ternary.MMS.e s := by
  unfold LeanLab.Ternary.MMS.e
  rw [show ((s + (n : ℝ) : ℝ) : ℂ) = (s : ℂ) + (n : ℂ) by push_cast; ring,
    mul_add, Complex.exp_add, exp_natCast_eq_one, mul_one]

/-- The exponential sum `S(α) = Σ_{n∈A} a n e(nα)` is `1`-periodic. -/
private lemma expSum_add_one (A : Finset ℕ) (a : ℕ → ℂ) (α : ℝ) :
    (∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * (α + 1))) =
      ∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α) := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [show (n : ℝ) * (α + 1) = (n : ℝ) * α + (n : ℝ) by ring,
    mmsE_add_natCast]

/-- The exponential sum `S` is continuous. -/
private lemma continuous_expSum (A : Finset ℕ) (a : ℕ → ℂ) :
    Continuous fun α : ℝ => ∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α) := by
  refine continuous_finsetSum _ fun n _ => continuous_const.mul ?_
  unfold LeanLab.Ternary.MMS.e
  fun_prop

/-- A finite family of pairwise disjoint subsets of `(0,1]` carries at most the mass of a
nonnegative continuous `f` over `(0,1]`. Helfgott 1312.7748v2 page 35. -/
private lemma sum_setIntegral_le_of_disjoint {ι : Type*} (f : ℝ → ℝ)
    (hfnn : ∀ t, 0 ≤ f t) (hfcont : Continuous f)
    (S : Finset ι) (I : ι → Set ℝ)
    (hmeas : ∀ z ∈ S, MeasurableSet (I z))
    (hdisj : ((S : Set ι)).Pairwise (Function.onFun Disjoint I))
    (hsub : ∀ z ∈ S, I z ⊆ Set.Ioc (0 : ℝ) 1) :
    ∑ z ∈ S, ∫ x in I z, f x ≤ ∫ x in Set.Ioc (0 : ℝ) 1, f x := by
  classical
  have hIcc : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume := hfcont.integrableOn_Icc
  have hInt : ∀ z ∈ S, IntegrableOn f (I z) volume := fun z hz =>
    hIcc.mono_set fun x hx => Set.Ioc_subset_Icc_self (hsub z hz hx)
  have hIntU : IntegrableOn f (⋃ z ∈ S, I z) volume :=
    MeasureTheory.integrableOn_finset_iUnion.2 hInt
  rw [← MeasureTheory.integral_biUnion_finset S hmeas hdisj hInt]
  refine MeasureTheory.setIntegral_mono_set (hIcc.mono_set Set.Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall hfnn) ?_
  refine Filter.Eventually.of_forall fun x hx => ?_
  simp only [Set.mem_iUnion] at hx ⊢
  obtain ⟨z, hzS, hxz⟩ := hx
  exact hsub z hzS hxz

/-- The same bound with two extra subintervals of `(0,1]` disjoint from the family: the mass of
`f` over the family and the two extra sets is at most the mass over `(0,1]`. -/
private lemma sum_setIntegral_add_le {ι : Type*} (f : ℝ → ℝ)
    (hfnn : ∀ t, 0 ≤ f t) (hfcont : Continuous f)
    (S : Finset ι) (I : ι → Set ℝ) (B C : Set ℝ)
    (hmeas : ∀ z ∈ S, MeasurableSet (I z))
    (hdisj : ((S : Set ι)).Pairwise (Function.onFun Disjoint I))
    (hsub : ∀ z ∈ S, I z ⊆ Set.Ioc (0 : ℝ) 1)
    (hBm : MeasurableSet B) (hCm : MeasurableSet C)
    (hBsub : B ⊆ Set.Ioc (0 : ℝ) 1) (hCsub : C ⊆ Set.Ioc (0 : ℝ) 1)
    (hdSB : ∀ z ∈ S, Disjoint (I z) B) (hdSC : ∀ z ∈ S, Disjoint (I z) C)
    (hdBC : Disjoint B C) :
    (∑ z ∈ S, ∫ x in I z, f x) + (∫ x in B, f x) + (∫ x in C, f x) ≤
      ∫ x in Set.Ioc (0 : ℝ) 1, f x := by
  classical
  have hIcc : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume := hfcont.integrableOn_Icc
  set U : Set ℝ := ⋃ z ∈ S, I z with hU
  have hbounded : ∀ T : Set ℝ, T ⊆ Set.Ioc (0 : ℝ) 1 → IntegrableOn f T volume :=
    fun T hT => hIcc.mono_set fun x hx => Set.Ioc_subset_Icc_self (hT hx)
  have hInt : ∀ z ∈ S, IntegrableOn f (I z) volume := fun z hz =>
    hbounded _ fun x hx => hsub z hz hx
  have hIntU : IntegrableOn f U volume := by
    rw [hU]
    exact MeasureTheory.integrableOn_finset_iUnion.2 hInt
  have hB : IntegrableOn f B volume := hbounded B hBsub
  have hC : IntegrableOn f C volume := hbounded C hCsub
  have hdUC : Disjoint U C := by
    rw [hU, Set.disjoint_iUnion_left]
    exact fun z => Set.disjoint_iUnion_left.2 fun hz => hdSC z hz
  have hdUB : Disjoint U B := by
    rw [hU, Set.disjoint_iUnion_left]
    exact fun z => Set.disjoint_iUnion_left.2 fun hz => hdSB z hz
  have hunion : ∫ x in U ∪ B ∪ C, f x =
      (∑ z ∈ S, ∫ x in I z, f x) + (∫ x in B, f x) + (∫ x in C, f x) := by
    have hUC : Disjoint (U ∪ B) C := by
      rw [Set.disjoint_union_left]
      exact ⟨hdUC, hdBC⟩
    rw [MeasureTheory.setIntegral_union hUC hCm (hIntU.union hB) hC,
      MeasureTheory.setIntegral_union hdUB hBm hIntU hB,
      MeasureTheory.integral_biUnion_finset S hmeas hdisj hInt]
  rw [← hunion]
  refine MeasureTheory.setIntegral_mono_set (hIcc.mono_set Set.Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall hfnn) ?_
  refine Filter.Eventually.of_forall fun x hx => ?_
  rcases hx with (⟨hxU | hxB⟩ | hxC)
  · rw [hU] at hxU
    simp only [Set.mem_iUnion] at hxU
    obtain ⟨z, hzS, hxz⟩ := hxU
    exact hsub z hzS hxz
  · exact hBsub hxB
  · exact hCsub hxC

/-- The width of the arcs of Helfgott 1312.7748v2 page 35 in the form `1/(4Qq)`, odd `q`. -/
private lemma width_odd580 {x δ Q : ℝ} (hx : 0 < x) (hQ2 : δ * Q ^ 2 = x / 2) (q : ℕ) :
    δ * Q / (2 * (q : ℝ) * x) = 1 / (4 * Q * (q : ℝ)) := by
  rcases Nat.eq_zero_or_pos q with hq0 | hq
  · subst hq0
    simp only [Nat.cast_zero, mul_zero, zero_mul, div_zero]
  have hx2 : x = 2 * (δ * Q ^ 2) := by linarith
  have hδ : δ ≠ 0 := by
    rintro rfl; rw [zero_mul] at hQ2; linarith
  have hQ : Q ≠ 0 := by
    rintro rfl; simp only [pow_two, mul_zero] at hQ2; linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0' : (q : ℝ) ≠ 0 := hq'.ne'
  rw [hx2]
  field_simp
  norm_num

/-- The width of the arcs of Helfgott 1312.7748v2 page 35 in the form `1/(2Qq)`, even `q`. -/
private lemma width_even580 {x δ Q : ℝ} (hx : 0 < x) (hQ2 : δ * Q ^ 2 = x / 2) (q : ℕ) :
    δ * Q / ((q : ℝ) * x) = 1 / (2 * Q * (q : ℝ)) := by
  rcases Nat.eq_zero_or_pos q with hq0 | hq
  · subst hq0
    simp only [Nat.cast_zero, mul_zero, zero_mul, div_zero]
  have hx2 : x = 2 * (δ * Q ^ 2) := by linarith
  have hδ : δ ≠ 0 := by
    rintro rfl; rw [zero_mul] at hQ2; linarith
  have hQ : Q ≠ 0 := by
    rintro rfl; simp only [pow_two, mul_zero] at hQ2; linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0' : (q : ℝ) ≠ 0 := hq'.ne'
  rw [hx2]
  field_simp

/-- Splitting an integral over an open interval at an interior point. -/
private lemma integral_Ioo_split (f : ℝ → ℝ) (hfcont : Continuous f) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    ∫ x in Set.Ioo a c, f x = (∫ x in Set.Ioo a b, f x) + ∫ x in Set.Ioo b c, f x := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo (x := a) (y := c),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo (x := a) (y := b),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo (x := b) (y := c),
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hbc,
    ← intervalIntegral.integral_of_le (le_trans hab hbc)]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hfcont.intervalIntegrable (μ := volume) a b) (hfcont.intervalIntegrable (μ := volume) b c)).symm

/-- A `1`-periodic function has the same integral over `(1, 1+w)` and over `(0, w)`. -/
private lemma integral_Ioo_one_add (f : ℝ → ℝ) (hf : ∀ t, f (t + 1) = f t) {w : ℝ}
    (hw : 0 ≤ w) :
    ∫ x in Set.Ioo (1 : ℝ) (1 + w), f x = ∫ x in Set.Ioo (0 : ℝ) w, f x := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo (x := (1 : ℝ)) (y := 1 + w),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo (x := (0 : ℝ)) (y := w),
    ← intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ 1 + w),
    ← intervalIntegral.integral_of_le hw]
  have h3 : (∫ x in (1 : ℝ)..(1 + w), f x) = ∫ x in (0 : ℝ) + 1..w + 1, f x := by
    rw [show (0 : ℝ) + 1 = 1 by norm_num, show w + 1 = 1 + w by ring]
  rw [h3, ← intervalIntegral.integral_comp_add_right (f := f) (a := (0 : ℝ)) (b := w) (d := 1)]
  exact intervalIntegral.integral_congr fun x _ => hf x

/-- Separation of distinct fractions, Helfgott 1312.7748v2 page 35: `|u/q − v/q'| ≥ 1/qq'`. -/
private lemma farey_sep580 (u v : ℤ) {q q' : ℕ} (hq : 0 < q) (hq' : 0 < q')
    (hne : u * q' ≠ v * q) :
    1 / ((q : ℝ) * q') ≤ |(u : ℝ) / q - (v : ℝ) / q'| := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqr' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hd : (u : ℝ) / q - (v : ℝ) / q' = ((u * q' - v * q : ℤ) : ℝ) / ((q : ℝ) * q') := by
    push_cast; field_simp
  have hint : (1 : ℝ) ≤ |((u * q' - v * q : ℤ) : ℝ)| := by
    have h0 : u * q' - v * q ≠ 0 := sub_ne_zero.mpr hne
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  rw [hd, abs_div, abs_of_pos (mul_pos hqr hqr')]
  exact div_le_div_of_nonneg_right hint (mul_pos hqr hqr').le

/-- Separation of distinct fractions with even denominators, Helfgott 1312.7748v2 page 35:
`|u/q − v/q'| ≥ 2/qq'` when `q, q'` are even and `uq' ≠ vq`. -/
private lemma farey_sep_even580 (u v : ℤ) {q q' : ℕ} (hq : 0 < q) (hq' : 0 < q')
    (he : Even q) (he' : Even q') (hne : u * q' ≠ v * q) :
    2 / ((q : ℝ) * q') ≤ |(u : ℝ) / q - (v : ℝ) / q'| := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqr' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hd : (u : ℝ) / q - (v : ℝ) / q' = ((u * q' - v * q : ℤ) : ℝ) / ((q : ℝ) * q') := by
    push_cast; field_simp
  have hint : (2 : ℝ) ≤ |((u * q' - v * q : ℤ) : ℝ)| := by
    have h0 : u * q' - v * q ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨r, hr⟩ := he
    obtain ⟨r', hr'⟩ := he'
    have hev : u * q' - v * q = 2 * (u * r' - v * r) := by
      rw [hr, hr']; push_cast; ring
    have h1 : u * r' - v * r ≠ 0 := by
      intro h; apply h0; rw [hev, h]; ring
    rw [← Int.cast_abs, hev, abs_mul]
    have h2 : (2 : ℤ) ≤ |(2 : ℤ)| * |u * r' - v * r| := by
      rw [abs_two]; linarith [Int.one_le_abs h1]
    exact_mod_cast h2
  rw [hd, abs_div, abs_of_pos (mul_pos hqr hqr')]
  exact div_le_div_of_nonneg_right hint (mul_pos hqr hqr').le

/-- Reduced fractions with numerators at most the denominator and coprime data inject into `ℚ`. -/
private lemma frac_pair_eq580 {q b q' b' : ℕ} (hq : 0 < q) (hq' : 0 < q')
    (hcop : Nat.Coprime b q) (hcop' : Nat.Coprime b' q')
    (heq : b * q' = b' * q) : q = q' ∧ b = b' := by
  have h1 : q ∣ q' := by
    have hcop' : Nat.Coprime q b := Nat.Coprime.symm hcop
    have : q ∣ b * q' := ⟨b', by rw [heq, mul_comm (b') (q)]⟩
    exact hcop'.dvd_of_dvd_mul_left this
  have h2 : q' ∣ q := by
    have hcop' : Nat.Coprime q' b' := Nat.Coprime.symm hcop'
    have : q' ∣ b' * q := ⟨b, by rw [← heq, mul_comm (b) (q')]⟩
    exact hcop'.dvd_of_dvd_mul_left this
  have hqq : q = q' := Nat.dvd_antisymm h1 h2
  refine ⟨hqq, ?_⟩
  have h := heq
  rw [hqq] at h
  exact Nat.eq_of_mul_eq_mul_right hq' h

/-- `1/(4Qq) + 1/(4Qq') ≤ 1/(qq')` for `q, q' ≤ Q`. -/
private lemma wsum_odd_odd {Q : ℝ} (hQ : 0 < Q) {q q' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hqQ : (q : ℝ) ≤ Q) (hqQ' : (q' : ℝ) ≤ Q) :
    1 / (4 * Q * (q : ℝ)) + 1 / (4 * Q * (q' : ℝ)) ≤ 1 / ((q : ℝ) * q') := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hqq' : (0 : ℝ) < (q : ℝ) * q' := mul_pos hq0 hq0'
  have hkey : (q : ℝ) + q' ≤ 4 * Q := by linarith
  have step : 1 / (4 * Q * (q : ℝ)) + 1 / (4 * Q * (q' : ℝ)) =
      ((q : ℝ) + q') / (4 * Q * ((q : ℝ) * q')) := by
    field_simp
    ring
  rw [step, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa using mul_le_mul_of_nonneg_right hkey hqq'.le

/-- `1/(4Qq) + 1/(2Qq') ≤ 1/(qq')` for `q ≤ Q`, `q' ≤ 2Q`. -/
private lemma wsum_odd_even {Q : ℝ} (hQ : 0 < Q) {q q' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hqQ : (q : ℝ) ≤ Q) (hqQ' : (q' : ℝ) ≤ 2 * Q) :
    1 / (4 * Q * (q : ℝ)) + 1 / (2 * Q * (q' : ℝ)) ≤ 1 / ((q : ℝ) * q') := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hqq' : (0 : ℝ) < (q : ℝ) * q' := mul_pos hq0 hq0'
  have hkey : (q' : ℝ) + 2 * q ≤ 4 * Q := by linarith
  have step : 1 / (4 * Q * (q : ℝ)) + 1 / (2 * Q * (q' : ℝ)) =
      ((q' : ℝ) + 2 * q) / (4 * Q * ((q : ℝ) * q')) := by
    field_simp
    ring
  rw [step, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa using mul_le_mul_of_nonneg_right hkey hqq'.le

/-- `1/(2Qq) + 1/(4Qq') ≤ 1/(qq')` for `q ≤ 2Q`, `q' ≤ Q`. -/
private lemma wsum_even_odd {Q : ℝ} (hQ : 0 < Q) {q q' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hqQ : (q : ℝ) ≤ 2 * Q) (hqQ' : (q' : ℝ) ≤ Q) :
    1 / (2 * Q * (q : ℝ)) + 1 / (4 * Q * (q' : ℝ)) ≤ 1 / ((q : ℝ) * q') := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hqq' : (0 : ℝ) < (q : ℝ) * q' := mul_pos hq0 hq0'
  have hkey : 2 * (q' : ℝ) + q ≤ 4 * Q := by linarith
  have step : 1 / (2 * Q * (q : ℝ)) + 1 / (4 * Q * (q' : ℝ)) =
      (2 * (q' : ℝ) + q) / (4 * Q * ((q : ℝ) * q')) := by
    field_simp
    ring
  rw [step, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa using mul_le_mul_of_nonneg_right hkey hqq'.le

/-- `1/(2Qq) + 1/(2Qq') ≤ 2/(qq')` for `q, q' ≤ 2Q`. -/
private lemma wsum_even_even {Q : ℝ} (hQ : 0 < Q) {q q' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hqQ : (q : ℝ) ≤ 2 * Q) (hqQ' : (q' : ℝ) ≤ 2 * Q) :
    1 / (2 * Q * (q : ℝ)) + 1 / (2 * Q * (q' : ℝ)) ≤ 2 / ((q : ℝ) * q') := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hqq' : (0 : ℝ) < (q : ℝ) * q' := mul_pos hq0 hq0'
  have hkey : (q : ℝ) + q' ≤ 4 * Q := by linarith
  have step : 1 / (2 * Q * (q : ℝ)) + 1 / (2 * Q * (q' : ℝ)) =
      ((q : ℝ) + q') / (2 * Q * ((q : ℝ) * q')) := by
    field_simp
    ring
  rw [step, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hkey, hqq']

/-- `1/(4Q) + 1/(4Qq) ≤ 1/q` and `1/(4Q) + 1/(2Qq) ≤ 1/q` for `q ≤ 2Q`, `Q ≥ 1`. -/
private lemma wsum_w1 {Q : ℝ} (hQ1 : 1 ≤ Q) {q : ℕ} (hq : 1 ≤ q)
    (hqQ : (q : ℝ) ≤ 2 * Q) :
    1 / (4 * Q) + 1 / (4 * Q * (q : ℝ)) ≤ 1 / (q : ℝ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hkey : (q : ℝ) + 1 ≤ 4 * Q := by linarith
  have step : 1 / (4 * Q) + 1 / (4 * Q * (q : ℝ)) = ((q : ℝ) + 1) / (4 * Q * q) := by
    field_simp
  rw [step, div_le_div_iff₀ (by positivity) hq0]
  nlinarith [hkey, hq0]

/-- `1/(4Q) + 1/(2Qq) ≤ 1/q` for `q ≤ 2Q`, `Q ≥ 1`. -/
private lemma wsum_w1' {Q : ℝ} (hQ1 : 1 ≤ Q) {q : ℕ} (hq : 1 ≤ q)
    (hqQ : (q : ℝ) ≤ 2 * Q) :
    1 / (4 * Q) + 1 / (2 * Q * (q : ℝ)) ≤ 1 / (q : ℝ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hkey : (q : ℝ) + 2 ≤ 4 * Q := by linarith
  have step : 1 / (4 * Q) + 1 / (2 * Q * (q : ℝ)) = ((q : ℝ) + 2) / (4 * Q * q) := by
    field_simp
    ring
  rw [step, div_le_div_iff₀ (by positivity) hq0]
  nlinarith [hkey, hq0]

/-- LEAF: Proposition 5.2 proof, Helfgott 1312.7748v2 page 35, the non overlap of the
intervals `(b/q − δ₀Q/2qx, b/q + δ₀Q/2qx)` for odd `q ≤ Q` and `(b/q − δ₀Q/qx, b/q + δ₀Q/qx)`
for even `q ≤ 2Q`, together with `∫_{R/Z} |S(α)|² dα = Σ |a_n|²`, last display of page 35.
Class MEDIUM. -/
theorem prop52_farey_le_parseval (A : Finset ℕ) (a : ℕ → ℂ) (x δ Q₀ : ℝ)
    (hx : 0 < x) (hδ : 1 ≤ δ) (hQ₀ : 1 ≤ Q₀) (hsize : δ * Q₀ ^ 2 ≤ x / 2) :
    (∑ q ∈ (Finset.Icc 1 ⌊Real.sqrt (x / (2 * δ))⌋₊).filter (fun q => Odd q),
          ∫ α in (-(δ * Real.sqrt (x / (2 * δ)) / (2 * q * x)))..
            (δ * Real.sqrt (x / (2 * δ)) / (2 * q * x)),
            ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
              ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2) +
        (∑ q ∈ (Finset.Icc 1 ⌊2 * Real.sqrt (x / (2 * δ))⌋₊).filter (fun q => Even q),
          ∫ α in (-(δ * Real.sqrt (x / (2 * δ)) / (q * x)))..
            (δ * Real.sqrt (x / (2 * δ)) / (q * x)),
            ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
              ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2) ≤
      ∑ n ∈ A, ‖a n‖ ^ 2 := by
  classical
  have hδ0 : 0 < δ := by linarith
  have hQ₀2 : (1 : ℝ) ≤ Q₀ ^ 2 := by
    have h := mul_le_mul hQ₀ hQ₀ (by norm_num : (0:ℝ) ≤ 1) (by linarith)
    simpa [pow_two] using h
  have h2δ : 2 * δ ≤ x := by nlinarith [hsize, hQ₀2, hδ0]
  set Q : ℝ := Real.sqrt (x / (2 * δ)) with hQ
  have hQ2 : δ * Q ^ 2 = x / 2 := by rw [hQ]; exact delta_Q_sq580 x δ hx hδ0
  have hQpos : 0 < Q := by rw [hQ]; exact Real.sqrt_pos.2 (by positivity)
  have hQ1 : 1 ≤ Q := by
    have h1 : (1 : ℝ) ≤ x / (2 * δ) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    rw [hQ, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h1
  -- the exponential sum and its square
  set f : ℝ → ℝ := fun α => ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ ^ 2 with hf
  have hfnn : ∀ t, 0 ≤ f t := fun t => by rw [hf]; exact sq_nonneg _
  have hfcont : Continuous f := by
    rw [hf]; exact (continuous_expSum A a).norm.pow 2
  have hfper : ∀ t, f (t + 1) = f t := fun t => by
    change ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * (t + 1))‖ ^ 2
      = ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * t)‖ ^ 2
    rw [expSum_add_one]
  -- finite Parseval, Helfgott page 35 last display
  have hpars : (∫ α in Set.Ioc (0 : ℝ) 1, f α) = ∑ n ∈ A, ‖a n‖ ^ 2 := by
    set a' : ℕ → ℂ := fun n => if n ∈ A then a n else 0 with ha'
    have hsupp : ∀ n ∉ A, a' n = 0 := fun n hn => by simp [ha', hn]
    have hsum : Summable fun n => ‖a' n‖ :=
      summable_of_ne_finset_zero (s := A) (fun n hn => by simp [hsupp n hn])
    have hp := charSeries_parseval a' hsum
    have hser : ∀ α : ℝ, LeanLab.Ternary.Task420.charSeries a' α =
        ∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α) := by
      intro α
      unfold LeanLab.Ternary.Task420.charSeries
      rw [tsum_eq_sum (s := A) (fun n hn => by simp [hsupp n hn])]
      exact Finset.sum_congr rfl (fun n hn => by simp [ha', hn])
    have hrhs : ∑' n, ‖a' n‖ ^ 2 = ∑ n ∈ A, ‖a n‖ ^ 2 := by
      rw [tsum_eq_sum (s := A) (fun n hn => by simp [hsupp n hn])]
      exact Finset.sum_congr rfl (fun n hn => by simp [ha', hn])
    have heq : (∫ α in Set.Ioc (0 : ℝ) 1,
          ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ ^ 2)
        = ∫ α in Set.Ioc (0 : ℝ) 1, ‖LeanLab.Ternary.Task420.charSeries a' α‖ ^ 2 := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun α _ => ?_)
      exact congrArg (fun z => ‖z‖ ^ 2) (hser α).symm
    simp only [hf]
    rw [heq, hp, hrhs]
  -- index sets and arcs
  set B : ℕ → Finset ℕ := fun q => (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q) with hB
  set Sodd0 : Finset ℕ := (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => Odd q) with hSodd0
  set Seven : Finset ℕ := (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun q => Even q) with hSeven
  set Sodd : Finset ℕ := Sodd0.erase 1 with hSodd
  set w : ℕ → ℝ := fun q => if Odd q then 1 / (4 * Q * (q : ℝ)) else 1 / (2 * Q * (q : ℝ)) with hw
  set arc : (Σ _ : ℕ, ℕ) → Set ℝ := fun z => Set.Ioo ((z.2 : ℝ) / (z.1 : ℝ) - w z.1)
    ((z.2 : ℝ) / (z.1 : ℝ) + w z.1) with harc
  set F : ℕ → ℝ := fun q => ∑ b ∈ B q, ∫ x in arc ⟨q, b⟩, f x with hFn
  set S : Finset (Σ _ : ℕ, ℕ) := Sodd.sigma B ∪ Seven.sigma B with hS
  have hwpos : ∀ q : ℕ, 0 ≤ w q := by
    intro q
    simp only [hw]
    split_ifs
    · exact div_nonneg zero_le_one
        (mul_nonneg (mul_nonneg (by norm_num) hQpos.le) (Nat.cast_nonneg q))
    · exact div_nonneg zero_le_one
        (mul_nonneg (mul_nonneg (by norm_num) hQpos.le) (Nat.cast_nonneg q))
  -- the shift `α ↦ α + b/q`
  have hpoint : ∀ (q b : ℕ) (α : ℝ),
      ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2
        = f (α + (b : ℝ) / q) := by
    intro q b α
    have hsum : (∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α)))
        = ∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * (α + (b : ℝ) / q)) :=
      Finset.sum_congr rfl fun n _ => by
        rw [show (n : ℝ) * ((b : ℝ) / q + α) = (n : ℝ) * (α + (b : ℝ) / q) by ring]
    rw [hsum, hf]
  have hterm : ∀ (q b : ℕ) (W : ℝ), 0 ≤ W →
      (∫ α in (-W)..W,
          ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2)
        = ∫ x in Set.Ioo ((b : ℝ) / q - W) ((b : ℝ) / q + W), f x := by
    intro q b W hW
    rw [intervalIntegral.integral_congr fun α _ => hpoint q b α]
    rw [intervalIntegral.integral_comp_add_right (f := f) (a := -W) (b := W)
      (d := (b : ℝ) / q)]
    rw [show -W + (b : ℝ) / q = (b : ℝ) / q - W by ring,
      show W + (b : ℝ) / q = (b : ℝ) / q + W by ring]
    rw [intervalIntegral.integral_of_le (by linarith : (b : ℝ) / q - W ≤ (b : ℝ) / q + W),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcont_shift : ∀ (q b : ℕ),
      Continuous fun α : ℝ =>
        ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2 := by
    intro q b
    rw [show (fun α : ℝ =>
        ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2)
        = fun α => f (α + (b : ℝ) / q) from funext fun α => hpoint q b α]
    exact hfcont.comp (by continuity)
  have hodd_term : ∀ q ∈ Sodd0, (∫ α in (-(1 / (4 * Q * (q : ℝ))))..(1 / (4 * Q * (q : ℝ))),
          ∑ b ∈ B q,
            ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2)
        = F q := by
    intro q hq
    have hodd : Odd q := (Finset.mem_filter.1 hq).2
    have hweq : 1 / (4 * Q * (q : ℝ)) = w q := by
      rw [hw]; exact (ite_eq_left hodd).symm
    rw [hweq, hFn]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [hterm q b (w q) (hwpos q)]
    · intro b _
      exact (hcont_shift q b).intervalIntegrable (μ := volume) _ _
  have heven_term : ∀ q ∈ Seven,
        (∫ α in (-(1 / (2 * Q * (q : ℝ))))..(1 / (2 * Q * (q : ℝ))),
          ∑ b ∈ B q,
            ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2)
        = F q := by
    intro q hq
    have heven : Even q := (Finset.mem_filter.1 hq).2
    have hne : ¬ Odd q := Nat.not_odd_iff_even.mpr heven
    have hweq : 1 / (2 * Q * (q : ℝ)) = w q := by
      rw [hw]; exact (ite_eq_right hne).symm
    rw [hweq, hFn]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [hterm q b (w q) (hwpos q)]
    · intro b _
      exact (hcont_shift q b).intervalIntegrable (μ := volume) _ _
  have hgoal_eq : (∑ q ∈ Sodd0, ∫ α in (-(δ * Q / (2 * q * x)))..(δ * Q / (2 * q * x)),
          ∑ b ∈ B q,
            ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2) +
        (∑ q ∈ Seven, ∫ α in (-(δ * Q / (q * x)))..(δ * Q / (q * x)),
          ∑ b ∈ B q,
            ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * ((b : ℝ) / q + α))‖ ^ 2)
        = (∑ q ∈ Sodd0, F q) + (∑ q ∈ Seven, F q) := by
    congr 1
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [width_odd580 hx hQ2]
      exact hodd_term q hq
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [width_even580 hx hQ2]
      exact heven_term q hq
  -- membership facts for an index of the family
  have hmemS : ∀ z ∈ S,
      (1 ≤ z.1 ∧ Odd z.1 ∧ z.1 ≤ ⌊Q⌋₊ ∧ 1 ≤ z.2 ∧ z.2 ≤ z.1 ∧ Nat.Coprime z.2 z.1 ∧
        z.1 ≠ 1)
      ∨ (1 ≤ z.1 ∧ Even z.1 ∧ z.1 ≤ ⌊2 * Q⌋₊ ∧ 1 ≤ z.2 ∧ z.2 ≤ z.1 ∧
          Nat.Coprime z.2 z.1) := by
    intro z hz
    rw [hS] at hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨hq, hb⟩ := Finset.mem_sigma.1 hz
      obtain ⟨hq1, hq2⟩ := Finset.mem_erase.1 hq
      obtain ⟨hq3, hodd⟩ := Finset.mem_filter.1 hq2
      obtain ⟨hq4, hq5⟩ := Finset.mem_Icc.1 hq3
      obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
      obtain ⟨hb3, hb4⟩ := Finset.mem_Icc.1 hb1
      exact Or.inl ⟨hq4, hodd, hq5, hb3, hb4, hb2, hq1⟩
    · obtain ⟨hq, hb⟩ := Finset.mem_sigma.1 hz
      obtain ⟨hq3, hev⟩ := Finset.mem_filter.1 hq
      obtain ⟨hq4, hq5⟩ := Finset.mem_Icc.1 hq3
      obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
      obtain ⟨hb3, hb4⟩ := Finset.mem_Icc.1 hb1
      exact Or.inr ⟨hq4, hev, hq5, hb3, hb4, hb2⟩
  have hfloorQ : ((⌊Q⌋₊ : ℕ) : ℝ) ≤ Q := Nat.floor_le hQpos.le
  have hfloor2Q : ((⌊2 * Q⌋₊ : ℕ) : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
  have hz1 : ∀ z ∈ S, 1 ≤ z.1 := fun z hz => by
    rcases hmemS z hz with h | h
    exacts [h.1, h.1]
  have hz2 : ∀ z ∈ S, 1 ≤ z.2 := fun z hz => by
    rcases hmemS z hz with h | h
    exacts [h.2.2.2.1, h.2.2.2.1]
  have hz2q : ∀ z ∈ S, z.2 ≤ z.1 := fun z hz => by
    rcases hmemS z hz with h | h
    exacts [h.2.2.2.2.1, h.2.2.2.2.1]
  have hzcop : ∀ z ∈ S, Nat.Coprime z.2 z.1 := fun z hz => by
    rcases hmemS z hz with h | h
    exacts [h.2.2.2.2.2.1, h.2.2.2.2.2]
  have hzne : ∀ z ∈ S, z.1 ≠ 1 := by
    intro z hz
    rcases hmemS z hz with h | h
    · exact h.2.2.2.2.2.2
    · intro h1
      have hev : Even z.1 := h.2.1
      rw [h1] at hev
      exact absurd hev (by decide)
  have hzlt : ∀ z ∈ S, z.2 + 1 ≤ z.1 := by
    intro z hz
    have hbq := hz2q z hz
    have hcop := hzcop z hz
    rcases lt_or_eq_of_le hbq with h | h
    · omega
    · exfalso
      have hq_dvd : z.1 ∣ z.2 := h.symm ▸ dvd_rfl
      have hdvd : z.1 ∣ Nat.gcd z.2 z.1 := Nat.dvd_gcd hq_dvd dvd_rfl
      rw [show Nat.gcd z.2 z.1 = 1 from hcop] at hdvd
      exact hzne z hz (Nat.dvd_one.1 hdvd)
  have hz1R : ∀ z ∈ S, (0 : ℝ) < z.1 := by
    intro z hz
    have h : (1 : ℝ) ≤ z.1 := by exact_mod_cast hz1 z hz
    linarith
  -- the width of an arc is at most `1/q`
  have hwle : ∀ q : ℕ, 1 ≤ q → w q ≤ 1 / (q : ℝ) := by
    intro q hq
    have hq0 : (0 : ℝ) < q := by
      have h : (1 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    simp only [hw]
    by_cases hodd : Odd q
    · rw [ite_eq_left hodd, div_le_div_iff₀ (by nlinarith [hQpos, hq0]) hq0]
      have h4 : (1 : ℝ) ≤ 4 * Q := by linarith
      nlinarith [hq0]
    · rw [ite_eq_right hodd, div_le_div_iff₀ (by nlinarith [hQpos, hq0]) hq0]
      have h2 : (1 : ℝ) ≤ 2 * Q := by linarith
      nlinarith [hq0]
  have hw1 : w 1 = 1 / (4 * Q) := by
    simp only [hw, ite_eq_left odd_one]
    norm_num
  have hw1le : w 1 ≤ 1 := by
    rw [hw1, div_le_one (by linarith : (0 : ℝ) < 4 * Q)]
    linarith
  have hw1pos : 0 ≤ w 1 := by
    rw [hw1]
    exact div_nonneg zero_le_one (by linarith)
  -- the arcs lie in `(0,1]`
  have hS_sub : ∀ z ∈ S, arc z ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro z hz
    have hq0 := hz1R z hz
    have hb1 : (1 : ℝ) ≤ (z.2 : ℝ) := by exact_mod_cast hz2 z hz
    have hlt : (z.2 : ℝ) + 1 ≤ (z.1 : ℝ) := by exact_mod_cast hzlt z hz
    have hw := hwle z.1 (hz1 z hz)
    have hcq : (1 : ℝ) / z.1 ≤ (z.2 : ℝ) / z.1 := by
      rw [div_le_div_iff₀ hq0 hq0]
      nlinarith
    have hcq' : (z.2 : ℝ) / z.1 + 1 / (z.1 : ℝ) ≤ 1 := by
      rw [← add_div, div_le_one hq0]
      linarith
    rintro x hx
    simp only [harc] at hx
    obtain ⟨hx1, hx2⟩ := hx
    exact ⟨by linarith, by linarith⟩
  have hS_meas : ∀ z ∈ S, MeasurableSet (arc z) := fun z _ => by
    simp only [harc]
    exact measurableSet_Ioo
  -- the width of an arc in closed form
  have hwval : ∀ z ∈ S,
      (w z.1 = 1 / (4 * Q * (z.1 : ℝ)) ∧ Odd z.1 ∧ (z.1 : ℝ) ≤ Q) ∨
      (w z.1 = 1 / (2 * Q * (z.1 : ℝ)) ∧ Even z.1 ∧ (z.1 : ℝ) ≤ 2 * Q) := by
    intro z hz
    rcases hmemS z hz with h | h
    · refine Or.inl ⟨?_, h.2.1, ?_⟩
      · simp only [hw, ite_eq_left h.2.1]
      · have hle : (z.1 : ℝ) ≤ ((⌊Q⌋₊ : ℕ) : ℝ) := by exact_mod_cast h.2.2.1
        linarith
    · refine Or.inr ⟨?_, h.2.1, ?_⟩
      · simp only [hw, ite_eq_right (Nat.not_odd_iff_even.mpr h.2.1)]
      · have hle : (z.1 : ℝ) ≤ ((⌊2 * Q⌋₊ : ℕ) : ℝ) := by exact_mod_cast h.2.2.1
        linarith
  -- Farey separation beats the sum of the widths
  have hsep : ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' →
      w z.1 + w z'.1 ≤ |(z.2 : ℝ) / z.1 - (z'.2 : ℝ) / z'.1| := by
    intro z hz z' hz' hne
    have hpq : z.2 * z'.1 ≠ z'.2 * z.1 := by
      intro heq
      have h := frac_pair_eq580 (by have := hz1 z hz; omega)
        (by have := hz1 z' hz'; omega) (hzcop z hz) (hzcop z' hz') heq
      obtain ⟨h1, h2⟩ := h
      rcases z with ⟨q, b⟩
      rcases z' with ⟨q', b'⟩
      simp only at h1 h2 hne
      subst h1
      subst h2
      exact hne rfl
    have hneZ : (z.2 : ℤ) * (z'.1 : ℤ) ≠ (z'.2 : ℤ) * (z.1 : ℤ) := by
      intro h
      apply hpq
      have h' : ((z.2 * z'.1 : ℕ) : ℤ) = ((z'.2 * z.1 : ℕ) : ℤ) := by
        push_cast
        exact h
      exact_mod_cast h'
    have hq0 : (0 : ℝ) < z.1 := hz1R z hz
    have hq0' : (0 : ℝ) < z'.1 := hz1R z' hz'
    have hfrac1 : 1 / ((z.1 : ℝ) * z'.1) ≤
        |(z.2 : ℝ) / z.1 - (z'.2 : ℝ) / z'.1| := by
      have h := farey_sep580 (z.2 : ℤ) (z'.2 : ℤ) (by have := hz1 z hz; omega)
        (by have := hz1 z' hz'; omega) hneZ
      simpa using h
    have hfrac2 : Even z.1 → Even z'.1 → 2 / ((z.1 : ℝ) * z'.1) ≤
        |(z.2 : ℝ) / z.1 - (z'.2 : ℝ) / z'.1| := by
      intro he he'
      have h := farey_sep_even580 (z.2 : ℤ) (z'.2 : ℤ) (by have := hz1 z hz; omega)
        (by have := hz1 z' hz'; omega) he he' hneZ
      simpa using h
    rcases hwval z hz with ⟨hwz, hoz, hQz⟩ | ⟨hwz, hez, hQz⟩ <;>
      rcases hwval z' hz' with ⟨hwz', hoz', hQz'⟩ | ⟨hwz', hez', hQz'⟩
    · rw [hwz, hwz']
      exact le_trans (wsum_odd_odd hQpos (hz1 z hz) (hz1 z' hz') hQz hQz') hfrac1
    · rw [hwz, hwz']
      exact le_trans (wsum_odd_even hQpos (hz1 z hz) (hz1 z' hz') hQz hQz') hfrac1
    · rw [hwz, hwz']
      exact le_trans (wsum_even_odd hQpos (hz1 z hz) (hz1 z' hz') hQz hQz') hfrac1
    · rw [hwz, hwz']
      exact le_trans (wsum_even_even hQpos (hz1 z hz) (hz1 z' hz') hQz hQz')
        (hfrac2 hez hez')
  -- the family is pairwise disjoint
  have hS_disj : ((S : Set (Σ _ : ℕ, ℕ))).Pairwise (Function.onFun Disjoint arc) := by
    intro z hz z' hz' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x hx hx'
    simp only [harc] at hx hx'
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hx3, hx4⟩ := hx'
    have hlt : |(z.2 : ℝ) / z.1 - (z'.2 : ℝ) / z'.1| < w z.1 + w z'.1 := by
      rw [abs_lt]
      constructor <;> linarith
    linarith [hsep z hz z' hz' hne]
  have hwq : ∀ z ∈ S, w z.1 + w 1 ≤ 1 / (z.1 : ℝ) := by
    intro z hz
    rcases hwval z hz with ⟨hwz, -, hQz⟩ | ⟨hwz, -, hQz⟩
    · rw [hwz, hw1]
      simpa [add_comm] using wsum_w1 hQ1 (hz1 z hz) (le_trans hQz (by linarith [hQpos]))
    · rw [hwz, hw1]
      simpa [add_comm] using wsum_w1' hQ1 (hz1 z hz) hQz
  have hB_disj : ∀ z ∈ S, Disjoint (arc z) (Set.Ioo (1 - w 1) 1) := by
    intro z hz
    have hq0 := hz1R z hz
    have hltR : (z.2 : ℝ) + 1 ≤ (z.1 : ℝ) := by exact_mod_cast hzlt z hz
    have hcq' : (z.2 : ℝ) / z.1 + 1 / (z.1 : ℝ) ≤ 1 := by
      rw [← add_div, div_le_one hq0]
      linarith
    have hkey : (z.2 : ℝ) / z.1 + w z.1 ≤ 1 - w 1 := by
      have h := hwq z hz
      linarith
    rw [Set.disjoint_left]
    rintro x hx hx'
    simp only [harc] at hx
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hx3, hx4⟩ := hx'
    linarith [hx2, hx3, hkey]
  have hC_disj : ∀ z ∈ S, Disjoint (arc z) (Set.Ioo (0 : ℝ) (w 1)) := by
    intro z hz
    have hq0 := hz1R z hz
    have hb1R : (1 : ℝ) ≤ (z.2 : ℝ) := by exact_mod_cast hz2 z hz
    have hcq : (1 : ℝ) / z.1 ≤ (z.2 : ℝ) / z.1 := by
      rw [div_le_div_iff₀ hq0 hq0]
      nlinarith
    have hkey : w 1 + w z.1 ≤ (z.2 : ℝ) / z.1 := by
      have h := hwq z hz
      linarith
    rw [Set.disjoint_left]
    rintro x hx hx'
    simp only [harc] at hx
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hx3, hx4⟩ := hx'
    linarith [hx1, hx4, hkey]
  have hBC : Disjoint (Set.Ioo (1 - w 1) 1) (Set.Ioo (0 : ℝ) (w 1)) := by
    have h2 : w 1 ≤ 1 / 2 := by
      rw [hw1, div_le_div_iff₀ (by linarith : (0 : ℝ) < 4 * Q) (by norm_num)]
      linarith
    rw [Set.disjoint_left]
    rintro x hx hx'
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hx3, hx4⟩ := hx'
    linarith
  have hBsub : Set.Ioo (1 - w 1) 1 ⊆ Set.Ioc (0 : ℝ) 1 := by
    rintro x ⟨hx1, hx2⟩
    exact ⟨by linarith, le_of_lt hx2⟩
  have hCsub : Set.Ioo (0 : ℝ) (w 1) ⊆ Set.Ioc (0 : ℝ) 1 := by
    rintro x ⟨hx1, hx2⟩
    exact ⟨hx1, by linarith [hw1le]⟩
  have hmain := sum_setIntegral_add_le f hfnn hfcont S arc (Set.Ioo (1 - w 1) 1)
    (Set.Ioo (0 : ℝ) (w 1)) hS_meas hS_disj hS_sub measurableSet_Ioo measurableSet_Ioo
    hBsub hCsub hB_disj hC_disj hBC
  -- the family equals the odd family without `q = 1` plus the even family
  have hdisjS : Disjoint (Sodd.sigma B) (Seven.sigma B) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨hq1, -⟩ := Finset.mem_sigma.1 hz1
    obtain ⟨hq2, -⟩ := Finset.mem_sigma.1 hz2
    have hodd : Odd z.1 := by
      rw [hSodd] at hq1
      exact (Finset.mem_filter.1 (Finset.mem_of_mem_erase hq1)).2
    have hev : Even z.1 := (Finset.mem_filter.1 hq2).2
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨m, hm⟩ := hev
    omega
  have hsumS : (∑ z ∈ S, ∫ x in arc z, f x) = (∑ q ∈ Sodd, F q) + (∑ q ∈ Seven, F q) := by
    rw [hS, Finset.sum_union hdisjS, Finset.sum_sigma, Finset.sum_sigma]
  have h1mem : 1 ∈ Sodd0 := by
    rw [hSodd0]
    refine Finset.mem_filter.2 ⟨?_, odd_one⟩
    rw [Finset.mem_Icc]
    exact ⟨le_rfl, Nat.one_le_floor_iff Q |>.mpr hQ1⟩
  have hsplit : (∑ q ∈ Sodd0, F q) = (∑ b ∈ B 1, ∫ x in arc ⟨1, b⟩, f x) +
      (∑ q ∈ Sodd, F q) := by
    have h := Finset.sum_erase_add Sodd0 (fun q => F q) h1mem
    rw [← hSodd] at h
    rw [← h]
    simp only [hFn]
    ring
  have hB1 : B 1 = {1} := by
    rw [hB]
    ext b
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩
      omega
    · rintro rfl
      exact ⟨⟨le_rfl, le_rfl⟩, by decide⟩
  have hq1term : (∑ b ∈ B 1, ∫ x in arc ⟨1, b⟩, f x) = ∫ x in arc ⟨1, 1⟩, f x := by
    rw [hB1]
    simp
  have harc11 : arc ⟨1, 1⟩ = Set.Ioo (1 - w 1) (1 + w 1) := by
    simp only [harc]
    norm_num
  have hq1split : (∫ x in arc ⟨1, 1⟩, f x) = (∫ x in Set.Ioo (1 - w 1) 1, f x) +
      ∫ x in Set.Ioo (0 : ℝ) (w 1), f x := by
    have h1 : 1 - w 1 ≤ 1 := by linarith [hw1pos]
    have h2 : 1 ≤ 1 + w 1 := by linarith [hw1pos]
    rw [harc11, integral_Ioo_split f hfcont h1 h2, integral_Ioo_one_add f hfper hw1pos]
  have hfinal : (∑ q ∈ Sodd0, F q) + (∑ q ∈ Seven, F q) =
      (∑ z ∈ S, ∫ x in arc z, f x) + (∫ x in Set.Ioo (1 - w 1) 1, f x) +
        (∫ x in Set.Ioo (0 : ℝ) (w 1), f x) := by
    rw [hsumS, hsplit, hq1term, hq1split]
    ring
  rw [hgoal_eq, hfinal]
  calc (∑ z ∈ S, ∫ x in arc z, f x) + (∫ x in Set.Ioo (1 - w 1) 1, f x) +
        (∫ x in Set.Ioo (0 : ℝ) (w 1), f x)
      ≤ ∫ x in Set.Ioc (0 : ℝ) 1, f x := hmain
    _ = ∑ n ∈ A, ‖a n‖ ^ 2 := hpars

/-- `G_q(R) ≥ 0`, immediate from (5.5) since every summand `μ²(r)/φ(r)` is nonnegative. -/
theorem sieveG_nonneg (q : ℕ) (R : ℝ) : 0 ≤ sieveG q R := by
  unfold sieveG
  exact Finset.sum_nonneg fun r _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- Proposition 5.2, Helfgott 1312.7748v2 page 33, for finitely supported coefficients.
This is the statement of `prop52_finset`, copied verbatim.
CONDITIONAL ON `prop52_majorArcs_le_farey` and `prop52_farey_le_parseval`. -/
theorem prop52_finset_of_leaves (A : Finset ℕ) (a : ℕ → ℂ) (x δ Q₀ : ℝ)
    (hx : 0 < x) (hδ : 1 ≤ δ) (hQ₀ : 1 ≤ Q₀) (hsize : δ * Q₀ ^ 2 ≤ x / 2)
    (hsupport : ∀ n ∈ A, ¬n.Prime ∨ (n : ℝ) ≤ Real.sqrt x → a n = 0)
    (M : ℝ)
    (hM : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ 2 * Q₀ → Even q → ∀ s : ℝ, 1 ≤ s →
      s ≤ 2 * Q₀ / q →
        sieveG q (2 * Q₀ / (s * q)) / sieveG q (2 * Real.sqrt (x / (2 * δ)) / (s * q)) ≤ M) :
    (∫ α in majorArcs x δ Q₀ ∩ Set.Ioc (0 : ℝ) 1,
      ‖∑ n ∈ A, a n * LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ ^ 2) ≤
      M * ∑ n ∈ A, ‖a n‖ ^ 2 := by
  have hM0 : 0 ≤ M := by
    have h := hM 2 (by norm_num) (by push_cast; linarith) even_two 1 le_rfl
      (by push_cast; rw [le_div_iff₀ (by norm_num)]; linarith)
    exact le_trans (div_nonneg (sieveG_nonneg _ _) (sieveG_nonneg _ _)) h
  refine le_trans (prop52_majorArcs_le_farey A a x δ Q₀ hx hδ hQ₀ hsize hsupport M hM) ?_
  exact mul_le_mul_of_nonneg_left
    (prop52_farey_le_parseval A a x δ Q₀ hx hδ hQ₀ hsize) hM0

end LeanLab.Ternary.Task580
