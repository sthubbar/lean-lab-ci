/-
P0059 arXiv 1407.7902v1, page 5 display 2.21 and page 10 after Lemma 3.1.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.LegendreIntervals796
import LeanLab.KadiriLumley2014.SPLIT_envelope_F_low
import LeanLab.KadiriLumley2014.PROVE_envelope_B2_numeric_low
import LeanLab.KadiriLumley2014.EndpointLowZeros772
import Mathlib.Analysis.Calculus.MeanValue

namespace LeanLab.KadiriLumley2014.Task807

open Finset MeasureTheory Real Set Task64 Task259 Task796

/-- The increasing list of roots agrees with the order of disjoint sign brackets. -/
private theorem ordered_roots_mem_brackets {m : ℕ} {p : ℝ → ℝ} (hp : Continuous p)
    (s : Finset ℝ) (hcard : s.card = m) (hroot : ∀ x, x ∈ s ↔ p x = 0)
    {a l u : Fin m → ℝ} (ha : StrictMono a) (haRoot : ∀ i, p (a i) = 0)
    (hle : ∀ i, l i ≤ u i) (horder : ∀ i j, i < j → u i < l j)
    (hsign : ∀ i, p (l i) * p (u i) < 0) :
    ∀ i, a i ∈ Icc (l i) (u i) := by
  classical
  have hex (i : Fin m) : ∃ x ∈ Icc (l i) (u i), p x = 0 := by
    rcases mul_neg_iff.mp (hsign i) with ⟨hl, hu⟩ | ⟨hl, hu⟩
    · exact intermediate_value_Icc' (hle i) hp.continuousOn ⟨hu.le, hl.le⟩
    · exact intermediate_value_Icc (hle i) hp.continuousOn ⟨hl.le, hu.le⟩
  choose r hr hrRoot using hex
  have hm : StrictMono r := fun i j hij => (hr i).2.trans_lt ((horder i j hij).trans_le (hr j).1)
  have hsubset : (univ.image r : Finset ℝ) ⊆ s := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact (hroot _).mpr (hrRoot i)
  have heq : (univ.image r : Finset ℝ) = s := by
    apply Finset.eq_of_subset_of_card_le hsubset
    rw [card_image_of_injective _ hm.injective, card_univ, Fintype.card_fin, hcard]
  have hreorder (i : Fin m) : ∃ j, a i = r j := by
    have hi := (hroot _).mpr (haRoot i)
    rw [← heq] at hi
    obtain ⟨j, _, hj⟩ := mem_image.mp hi
    exact ⟨j, hj.symm⟩
  choose f hf using hreorder
  have hmf : StrictMono f := fun i j hij => hm.lt_iff_lt.mp (by rw [← hf, ← hf]; exact ha hij)
  rw [hmf.eq_id] at hf
  intro i
  rw [hf i]
  exact hr i

/-- The alternating integral in the paragraph after Lemma 3.1 admits a rational
upper bound from sign brackets and a derivative bound for the primitive. -/
theorem shifted_legendre_integral_le_of_brackets (m : ℕ) (δ : ℝ)
    (l u : ℕ → ℝ) (hl0 : l 0 = 0) (hu0 : u 0 = 0)
    (hl1 : l (m + 1) = 1) (hu1 : u (m + 1) = 1)
    {e K : ℝ} (hK : 0 ≤ K)
    (hBox : ∀ i ≤ m + 1, 0 ≤ l i ∧ l i ≤ u i ∧ u i ≤ 1 ∧ u i - l i ≤ e)
    (hSep : ∀ i j, 0 < i → i < j → j ≤ m → u i < l j)
    (hSigns : ∀ i, 0 < i → i ≤ m → shiftedLegendreValue m (l i) * shiftedLegendreValue m (u i) < 0)
    (F : ℝ → ℝ)
    (hF : ∀ t, HasDerivAt F ((1 + δ * t) ^ (m + 1) * shiftedLegendreValue m t) t)
    (hBound : ∀ t ∈ Icc (0 : ℝ) 1, |(1 + δ * t) ^ (m + 1) * shiftedLegendreValue m t| ≤ K) :
    (∫ t in (0 : ℝ)..1, (1 + δ * t) ^ (m + 1) * |shiftedLegendreValue m t|) ≤
      (∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (F (l (i + 1)) - F (l i))) +
        (m + 1 : ℝ) * (2 * K * e) := by
  let w (t : ℝ) := (1 + δ * t) ^ (m + 1)
  have hp : Continuous (shiftedLegendreValue m) := Polynomial.continuous _
  have hw : Continuous w := by dsimp [w]; fun_prop
  obtain ⟨a, ha0, ha1, hMono, haRoot, hIntegral⟩ := shiftedLegendre_integral_eq_alternating_sum m hw
  obtain ⟨s, hcard, hroot, _, _⟩ := shiftedLegendre_abs_sign m
  have haMono : StrictMonoOn a (Set.Iic (m + 1)) :=
    strictMonoOn_Iic_of_lt_succ (fun i hi => hMono i (by omega))
  have hinner := ordered_roots_mem_brackets hp s hcard hroot
    (a := fun i : Fin m => a (i.val + 1)) (l := fun i => l (i.val + 1)) (u := fun i => u (i.val + 1))
    (fun i j hij => haMono (Set.mem_Iic.mpr (Nat.succ_le_succ i.isLt.le))
      (Set.mem_Iic.mpr (Nat.succ_le_succ j.isLt.le)) (Nat.succ_lt_succ hij))
    (fun i => haRoot (i.val + 1) (by omega) (by omega))
    (fun i => (hBox (i.val + 1) (by omega)).2.1)
    (fun i j hij => hSep (i.val + 1) (j.val + 1) (by omega) (by omega) (by omega))
    (fun i => hSigns (i.val + 1) (by omega) (by omega))
  have hloc (i : ℕ) (hi : i ≤ m + 1) : a i ∈ Icc (l i) (u i) := by
    rcases i with _ | i
    · simp [ha0, hl0, hu0]
    · by_cases h : i = m
      · subst i
        simp [ha1, hl1, hu1]
      · simpa using hinner ⟨i, by omega⟩
  have hdiff (i : ℕ) (hi : i ≤ m + 1) : |F (a i) - F (l i)| ≤ K * e := by
    obtain ⟨h0, hle, h1, hwidth⟩ := hBox i hi
    obtain ⟨hleft, hright⟩ := hloc i hi
    have hb := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hF t).hasDerivWithinAt) (fun t ht => by simpa [Real.norm_eq_abs] using hBound t ht)
      ⟨h0, hle.trans h1⟩ ⟨h0.trans hleft, hright.trans h1⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hleft)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (by linarith) hK)
  have hi : ∀ i, (∫ t in (a i)..(a (i + 1)), w t * shiftedLegendreValue m t) =
      F (a (i + 1)) - F (a i) := by
    intro i
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
      ((hw.mul hp).intervalIntegrable _ _)
  change _ ≤ _
  rw [hIntegral]
  simp_rw [hi]
  calc
    _ ≤ ∑ i ∈ range (m + 1), ((-1 : ℝ) ^ i * (F (l (i + 1)) - F (l i)) + 2 * K * e) := by
      apply Finset.sum_le_sum
      intro i hi
      have hle := mem_range.mp hi
      let A := F (a (i + 1)) - F (l (i + 1))
      let B := F (a i) - F (l i)
      have h1 : |A| ≤ K * e := hdiff (i + 1) (by omega)
      have h2 : |B| ≤ K * e := hdiff i (by omega)
      have heq : F (a (i + 1)) - F (a i) = F (l (i + 1)) - F (l i) + (A - B) := by
        dsimp [A, B]
        ring
      have hdiffAB : |A - B| ≤ 2 * K * e := by
        calc
          _ ≤ |A| + |B| := by simpa using abs_sub_le A 0 B
          _ ≤ _ := by linarith
      have hb : (-1 : ℝ) ^ i * (A - B) ≤ 2 * K * e := by
        calc
          _ ≤ |(-1 : ℝ) ^ i * (A - B)| := le_abs_self _
          _ = |A - B| := by simp [abs_mul, abs_pow]
          _ ≤ _ := hdiffAB
      rw [heq, mul_add]
      linarith only [hb]
    _ = _ := by simp [Finset.sum_add_distrib]

/-- Coefficients of the shifted Legendre polynomial with value one at zero.
Page 10 after Lemma 3.1 and the Rodrigues identity. -/
private def legendreCoeffQ (m k : ℕ) : ℚ :=
  (-1 : ℚ) ^ k * (Nat.fast_choose m k : ℚ) * (Nat.fast_choose (m + k) m : ℚ)

/-- Evaluation of the rational shifted Legendre polynomial. -/
private def legendreEvalQ (m : ℕ) (x : ℚ) : ℚ :=
  ∑ k ∈ range (m + 1), legendreCoeffQ m k * x ^ k

/-- The binomial coefficient expansion with the sign given by the Rodrigues identity. -/
private theorem shiftedLegendreValue_eq_sum (m : ℕ) (t : ℝ) :
    shiftedLegendreValue m t =
      ∑ k ∈ range (m + 1), (legendreCoeffQ m k : ℝ) * t ^ k := by
  simp [shiftedLegendreValue, Polynomial.shiftedLegendre, legendreCoeffQ,
    Polynomial.map_sum, Polynomial.eval_finsetSum, ← Nat.choose_eq_fast_choose]

/-- Casting the rational polynomial gives the real polynomial used in the integral. -/
private theorem legendreEvalQ_cast (m : ℕ) (x : ℚ) :
    (legendreEvalQ m x : ℝ) = shiftedLegendreValue m x := by
  rw [shiftedLegendreValue_eq_sum]
  unfold legendreEvalQ
  push_cast
  rfl

/-- The weight times the shifted Legendre polynomial has a rational primitive. -/
private def weightedPrimitiveQ (m : ℕ) (δ x : ℚ) : ℚ :=
  ∑ j ∈ range (m + 2), ∑ k ∈ range (m + 1),
    (Nat.fast_choose (m + 1) j : ℚ) * δ ^ j * legendreCoeffQ m k * (x ^ (j + k + 1) / (j + k + 1 : ℕ))

/-- Real primitive of the product appearing in display 2.21. -/
private noncomputable def weightedPrimitive (m : ℕ) (δ x : ℝ) : ℝ :=
  ∑ j ∈ range (m + 2), ∑ k ∈ range (m + 1),
    ((m + 1).choose j : ℝ) * δ ^ j * (legendreCoeffQ m k : ℝ) * (x ^ (j + k + 1) / (j + k + 1 : ℕ))

/-- The rational primitive evaluates to the real primitive at rational arguments. -/
private theorem weightedPrimitiveQ_cast (m : ℕ) (δ x : ℚ) :
    (weightedPrimitiveQ m δ x : ℝ) = weightedPrimitive m δ x := by
  unfold weightedPrimitiveQ weightedPrimitive
  simp only [← Nat.choose_eq_fast_choose]
  push_cast
  rfl

/-- Differentiation gives the integrand whose absolute shifted Legendre part appears in display 2.21. -/
private theorem weightedPrimitive_hasDerivAt (m : ℕ) (δ t : ℝ) :
    HasDerivAt (weightedPrimitive m δ) ((1 + δ * t) ^ (m + 1) * shiftedLegendreValue m t) t := by
  have hd (j k : ℕ) : HasDerivAt
      (fun x : ℝ => ((m + 1).choose j : ℝ) * δ ^ j * (legendreCoeffQ m k : ℝ) *
        (x ^ (j + k + 1) / (j + k + 1 : ℕ)))
      (((m + 1).choose j : ℝ) * δ ^ j * (legendreCoeffQ m k : ℝ) * t ^ (j + k)) t := by
    have h := (((hasDerivAt_pow (j + k + 1) t).div_const ((j + k + 1 : ℕ) : ℝ)).const_mul
      (((m + 1).choose j : ℝ) * δ ^ j * (legendreCoeffQ m k : ℝ)))
    convert h using 1
    have hn : ((j + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    field_simp
  convert (HasDerivAt.fun_sum (u := range (m + 2))
    (fun j _ => HasDerivAt.fun_sum (u := range (m + 1)) (fun k _ => hd j k))) using 1
  · rfl
  · rw [shiftedLegendreValue_eq_sum, add_comm 1 _, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [mul_pow, one_pow, mul_one, pow_add]
    ring

/-- A uniform coefficient bound for the integrand on the unit interval. -/
private theorem weightedLegendre_abs_le (m : ℕ) {δ t : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    |(1 + δ * t) ^ (m + 1) * shiftedLegendreValue m t| ≤ (m + 1 : ℝ) * 2 ^ (4 * m + 1) := by
  have hbase : 1 + δ * t ≤ 2 := by nlinarith [mul_le_mul hδ.2 ht.2 ht.1 zero_le_one]
  have hweight0 : 0 ≤ 1 + δ * t := by positivity [hδ.1, ht.1]
  have hweight : (1 + δ * t) ^ (m + 1) ≤ (2 : ℝ) ^ (m + 1) :=
    pow_le_pow_left₀ hweight0 hbase _
  have hLeg : |shiftedLegendreValue m t| ≤ (m + 1 : ℝ) * 2 ^ (3 * m) := by
    rw [shiftedLegendreValue_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ range (m + 1), (2 : ℝ) ^ (3 * m) := by
        apply Finset.sum_le_sum
        intro k hk
        have hmk : k ≤ m := by have := mem_range.mp hk; omega
        have h1 : (m.choose k : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.choose_le_two_pow m k
        have h2 : ((m + k).choose m : ℝ) ≤ 2 ^ (2 * m) := by
          exact_mod_cast (Nat.choose_le_two_pow (m + k) m).trans (Nat.pow_le_pow_right (by omega) (by omega))
        have h3 : t ^ k ≤ 1 := pow_le_one₀ ht.1 ht.2
        simp only [legendreCoeffQ, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
          Rat.cast_natCast, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m.choose k)),
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((m + k).choose m)), abs_of_nonneg ht.1, ← Nat.choose_eq_fast_choose]
        calc
          _ ≤ ((2 : ℝ) ^ m * 2 ^ (2 * m)) * 1 :=
            mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (pow_nonneg ht.1 _) (by positivity)
          _ = _ := by rw [mul_one, ← pow_add, show m + 2 * m = 3 * m by omega]
      _ = _ := by simp [nsmul_eq_mul, Nat.cast_add]
  rw [abs_mul, abs_of_nonneg (pow_nonneg hweight0 _)]
  calc
    _ ≤ (2 : ℝ) ^ (m + 1) * ((m + 1 : ℝ) * 2 ^ (3 * m)) :=
      mul_le_mul hweight hLeg (abs_nonneg _) (by positivity)
    _ = _ := by rw [← mul_left_comm, ← pow_add, show m + 1 + 3 * m = 4 * m + 1 by omega]


/-- The rational normalized integral bound for a mesh of sign brackets. -/
private def normCertificateQ (m : ℕ) (δ ε : ℚ) (l : ℕ → ℚ) : ℚ :=
  ((2 * m + 1).factorial : ℚ) / (m.factorial : ℚ) *
    ((∑ i ∈ range (m + 1), (-1 : ℚ) ^ i *
      (weightedPrimitiveQ m δ (l (i + 1)) - weightedPrimitiveQ m δ (l i))) +
      (m + 1 : ℚ) * (2 * ((m + 1 : ℚ) * 2 ^ (4 * m + 1)) * ε))

/-- The rational bracket certificate bounds the derivative factor of page 5
display 2.21. The roots and their alternating signs come from page 10. -/
private theorem higherFactor_le_of_rational_brackets (m : ℕ) {δ ε C : ℚ} (l u : ℕ → ℚ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hl0 : l 0 = 0) (hu0 : u 0 = 0) (hl1 : l (m + 1) = 1) (hu1 : u (m + 1) = 1)
    (hBox : ∀ i : Fin (m + 2), 0 ≤ l i ∧ l i ≤ u i ∧ u i ≤ 1 ∧ u i - l i ≤ ε)
    (hSep : ∀ i j : Fin (m + 1), 0 < i.val → i < j → u i < l j)
    (hSigns : ∀ i : Fin (m + 1), 0 < i.val → legendreEvalQ m (l i) * legendreEvalQ m (u i) < 0)
    (hNum : normCertificateQ m δ ε l ≤ C) :
    higherFactor m δ ≤ (C : ℝ) := by
  have hL : ∀ i ≤ m + 1, (0 : ℝ) ≤ (l i : ℝ) ∧ (l i : ℝ) ≤ (u i : ℝ) ∧
      (u i : ℝ) ≤ 1 ∧ (u i : ℝ) - (l i : ℝ) ≤ (ε : ℝ) := by
    intro i hi
    obtain ⟨h0, hle, h1, he⟩ := hBox ⟨i, by omega⟩
    exact ⟨by exact_mod_cast h0, by exact_mod_cast hle, by exact_mod_cast h1, by exact_mod_cast he⟩
  have hS : ∀ i j, 0 < i → i < j → j ≤ m → (u i : ℝ) < l j := by
    intro i j hi hij hj
    have hs := hSep ⟨i, by omega⟩ ⟨j, by omega⟩ hi hij
    exact_mod_cast hs
  have hTest : ∀ i, 0 < i → i ≤ m →
      shiftedLegendreValue m (l i) * shiftedLegendreValue m (u i) < 0 := by
    intro i hi him
    rw [← legendreEvalQ_cast, ← legendreEvalQ_cast]
    have h := hSigns ⟨i, by omega⟩ hi
    exact_mod_cast h
  have hInt := shifted_legendre_integral_le_of_brackets m (δ : ℝ)
    (fun i => l i) (fun i => u i) (by exact_mod_cast hl0) (by exact_mod_cast hu0)
    (by exact_mod_cast hl1) (by exact_mod_cast hu1)
    (e := (ε : ℝ)) (K := (m + 1 : ℝ) * 2 ^ (4 * m + 1))
    (by positivity) hL hS hTest (weightedPrimitive m δ) (weightedPrimitive_hasDerivAt m δ)
    (fun t ht => weightedLegendre_abs_le m ⟨by exact_mod_cast hδ0, by exact_mod_cast hδ1⟩ ht)
  have hArith := (Rat.cast_le (K := ℝ)).mpr hNum
  unfold normCertificateQ at hArith
  push_cast at hArith
  simp_rw [weightedPrimitiveQ_cast] at hArith
  rw [Task92.higherFactor_eq_shiftedLegendre_integral, weight_mass]
  rw [show (4 : ℝ) ^ m = 2 ^ (2 * m) by rw [pow_mul]; norm_num]
  have hscale (x : ℝ) :
      2 ^ (2 * m) * (m.factorial : ℝ) * x / (2 ^ (2 * m) * (m.factorial : ℝ) ^ 2 /
        (2 * m + 1).factorial) = ((2 * m + 1).factorial : ℝ) / (m.factorial : ℝ) * x := by
    have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((2 * m + 1).factorial : ℝ) ≠ 0 := by positivity
    have h3 : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
    field_simp
  rw [hscale]
  exact (mul_le_mul_of_nonneg_left hInt (by positivity)).trans hArith

/-- Endpoints are 0 and 1. Each interior bracket encloses one chosen rational
mesh point. Its width is the shift divided by the scale. -/
private def bracketEndpointQ (D : ℕ) (points : List ℕ) (shift i : ℕ) : ℚ :=
  if i = 0 then 0 else if i ≤ points.length then
    (((points[i - 1]?.getD 0) + shift : ℕ) : ℚ) / (D : ℚ)
  else 1

open Task92 (envelopeFLowS3)

set_option maxHeartbeats 2000000 in
/-- LEAF. P0059 page 5 display 2.21 and page 10 after Lemma 3.1 at
Table 2 row 44. The rational root brackets certify the weighted derivative norm.
Class MEDIUM. -/
theorem envelope_F_row44_certified :
    higherFactor 6 (((⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 44 := by
  let points : List ℕ := [
    337652428984239860938492227530026954325,
    1693953067668677431693002024900473264966,
    3806904069584015456847491391596440322905,
    6193095930415984543152508608403559677092,
    8306046932331322568306997975099526735031,
    9662347571015760139061507772469973045672]
  let D : ℕ := 10 ^ 40
  let l := bracketEndpointQ D points 0
  let u := bracketEndpointQ D points 2
  have h :=
    higherFactor_le_of_rational_brackets 6 (δ := 23300 / 10 ^ 12) (ε := 2 / (10 : ℚ) ^ 40)
      (C := 2062644.0897507) l u (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [PrintedRow.deltaQ, envelopeFLowS3] at h ⊢
  exact h


set_option maxHeartbeats 2000000 in
/-- LEAF. P0059 page 5 display 2.21 and page 10 after Lemma 3.1 at
Table 2 row 45. The rational root brackets certify the weighted derivative norm.
Class MEDIUM. -/
theorem envelope_F_row45_certified :
    higherFactor 7 (((⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 45 := by
  let points : List ℕ := [
    254460438286207377369051579760743687995,
    1292344072003027800680676133596057964628,
    2970774243113014165466967939615192683262,
    4999999999999999999999999999999999999999,
    7029225756886985834533032060384807316735,
    8707655927996972199319323866403942035369,
    9745539561713792622630948420239256312002]
  let D : ℕ := 10 ^ 40
  let l := bracketEndpointQ D points 0
  let u := bracketEndpointQ D points 2
  have h :=
    higherFactor_le_of_rational_brackets 7 (δ := 16280 / 10 ^ 12) (ε := 2 / (10 : ℚ) ^ 40)
      (C := 57611888.1223261) l u (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [PrintedRow.deltaQ, envelopeFLowS3] at h ⊢
  exact h


set_option maxHeartbeats 2000000 in
/-- LEAF. P0059 page 5 display 2.21 and page 10 after Lemma 3.1 at
Table 2 row 46. The rational root brackets certify the weighted derivative norm.
Class MEDIUM. -/
theorem envelope_F_row46_certified :
    higherFactor 8 (((⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 46 := by
  let points : List ℕ := [
    198550717512318841582195657152635047857,
    1016667612931866302042230317620847815813,
    2372337950418355070911304754053768254789,
    4082826787521750975302619288199080096665,
    5917173212478249024697380711800919903332,
    7627662049581644929088695245946231745208,
    8983332387068133697957769682379152184184,
    9801449282487681158417804342847364952140]
  let D : ℕ := 10 ^ 40
  let l := bracketEndpointQ D points 0
  let u := bracketEndpointQ D points 2
  have h :=
    higherFactor_le_of_rational_brackets 8 (δ := 11340 / 10 ^ 12) (ε := 2 / (10 : ℚ) ^ 40)
      (C := 1840130367.9381) l u (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [PrintedRow.deltaQ, envelopeFLowS3] at h ⊢
  exact h


set_option maxHeartbeats 2000000 in
/-- LEAF. P0059 page 5 display 2.21 and page 10 after Lemma 3.1 at
Table 2 row 47. The rational root brackets certify the weighted derivative norm.
Class MEDIUM. -/
theorem envelope_F_row47_certified :
    higherFactor 9 (((⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 47 := by
  let points : List ℕ := [
    159198802461869550822118985481635649751,
    819844463366821028502851059651325617278,
    1933142836497048013456489803292629076070,
    3378732882980955354807309926783316957139,
    4999999999999999999999999999999999999999,
    6621267117019044645192690073216683042858,
    8066857163502951986543510196707370923927,
    9180155536633178971497148940348674382719,
    9840801197538130449177881014518364350246]
  let D : ℕ := 10 ^ 40
  let l := bracketEndpointQ D points 0
  let u := bracketEndpointQ D points 2
  have h :=
    higherFactor_le_of_rational_brackets 9 (δ := 8080 / 10 ^ 12) (ε := 2 / (10 : ℚ) ^ 40)
      (C := 66147205743.9286) l u (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [PrintedRow.deltaQ, envelopeFLowS3] at h ⊢
  exact h


set_option maxHeartbeats 2000000 in
/-- LEAF. P0059 page 5 display 2.21 and page 10 after Lemma 3.1 at
Table 2 row 48. The rational root brackets certify the weighted derivative norm.
Class MEDIUM. -/
theorem envelope_F_row48_certified :
    higherFactor 11 (((⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 48 := by
  let points : List ℕ := [
    108856709269715035980309994385713046141,
    564687001159523504624211153480363666840,
    1349239972129753379532918739844232709750,
    2404519353965940920371371652706952227597,
    3652284220238275138342340072995692376600,
    4999999999999999999999999999999999999999,
    6347715779761724861657659927004307623397,
    7595480646034059079628628347293047772400,
    8650760027870246620467081260155767290247,
    9435312998840476495375788846519636333157,
    9891143290730284964019690005614286953856]
  let D : ℕ := 10 ^ 40
  let l := bracketEndpointQ D points 0
  let u := bracketEndpointQ D points 2
  have h :=
    higherFactor_le_of_rational_brackets 11 (δ := 6000 / 10 ^ 12) (ε := 2 / (10 : ℚ) ^ 40)
      (C := 116166861825001) l u (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [PrintedRow.deltaQ, envelopeFLowS3] at h ⊢
  exact h


/-- Page 5 display 2.21 and page 13 Table 2. The certified derivative bounds
cover the first row and rows 43 through 48. -/
theorem envelope_F_through_row48 {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 48) :
    higherFactor r.m (r.deltaQ : ℝ) ≤ envelopeFLowS3 r.logIndex := by
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Task92.envelope_F_row0_P3
  · exact Task92.envelope_F_row43_P3
  · exact envelope_F_row44_certified
  · exact envelope_F_row45_certified
  · exact envelope_F_row46_certified
  · exact envelope_F_row47_certified
  · exact envelope_F_row48_certified
  all_goals norm_num at hlow

open Task92 (envelopeB2BudgetS1k rowEndpointX zeroSummand row_reals_S10f
  higherFactor_nonneg_S10 smoothingG smoothingG_norm_higher_im
  sum_abs_ordinate_le zeroSummand_conj envelope_B2_numeric_low_S3_proved)

/-- The third-band sum is bounded by the reciprocal-power estimate.
P0059 page 9 displays 2.56 to 2.58. CONDITIONAL ON the verified height and count. -/
private theorem sigma2_smoothing_sum_le_certified_count {m : ℕ} {δ u X T : ℝ}
    (hm : 2 ≤ m) (hδ : 0 < δ) (hu : 0 < u) (hX : 0 ≤ X)
    (hT : 1132491 ≤ T) (hTH : T ≤ 30610000000)
    (hRH : VerifiedHeight 30610000000) (hCount : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => T < |ρ.1.im| ∧ |ρ.1.im| ≤ 30610000000),
        zeroSummand m δ u X ρ ≤
      2 * higherFactor m δ / ((Real.exp (u / 2) - 1) * δ ^ m) * zeroS2 m T *
        X ^ (-(1 / 2) : ℝ) := by
  classical
  let c := higherFactor m δ / ((Real.exp (u / 2) - 1) * δ ^ m) * X ^ (-(1 / 2) : ℝ)
  have he : 0 < Real.exp (u / 2) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hc : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (div_nonneg (higherFactor_nonneg_S10 m hδ.le) (by positivity)) (by positivity)
  have hcount (w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
      (hw : ∀ ρ ∈ w, 0 < (ρ : ℂ).im ∧ T < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ 30610000000) :
      ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤ c * zeroS2 m T := by
    let g : ℂ → ℝ := fun z => if T < z.im ∧ z.im ≤ 30610000000 then 1 / z.im ^ (m + 1) else 0
    let F := fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
      if 0 < (ρ : ℂ).im then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * g ρ else 0
    have hF : Summable F := summable_bounded_positive_zero_family 30610000000 g (by
      intro ρ hρ
      simp [g, not_le_of_gt hρ])
    have hsum : ∑ ρ ∈ w, F ρ ≤ zeroS2 m T :=
      (hF.sum_le_tsum w (fun ρ _ => by
        by_cases hp : 0 < (ρ : ℂ).im
        · dsimp [F, g]
          split_ifs <;> positivity
        · simp [F, hp])).trans (Task399.power_interval_S1k hm hT hTH hCount)
    calc
      _ ≤ ∑ ρ ∈ w, c * F ρ := by
        apply Finset.sum_le_sum
        intro ρ hρ
        obtain ⟨hpos, hlo, hhi⟩ := hw ρ hρ
        have hre := hRH ρ ρ.2.1 ρ.2.2.1.le ρ.2.2.2.le hpos.le hhi
        have hG := smoothingG_norm_higher_im m hδ hu ρ.2.2.1 ρ.2.2.2.le hpos
        rw [hre, show u * (1 / 2) = u / 2 by ring] at hG
        have hprod : Real.exp u - 1 = (Real.exp (u / 2) - 1) * (Real.exp (u / 2) + 1) := by
          have hsq : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
            rw [← Real.exp_add, show u / 2 + u / 2 = u by ring]
          nlinarith only [hsq]
        have hG' : ‖smoothingG m δ u ρ‖ ≤ higherFactor m δ /
            ((Real.exp (u / 2) - 1) * δ ^ m) * (1 / ρ.1.im ^ (m + 1)) := by
          refine hG.trans_eq ?_
          rw [hprod]
          field_simp [he.ne', hδ.ne', hpos.ne']
        have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
        simp only [zeroSummand, F, g, hpos, hlo, hhi, hre, true_and, ite_true, hexp]
        calc
          _ ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
              (higherFactor m δ / ((Real.exp (u / 2) - 1) * δ ^ m) *
                (1 / ρ.1.im ^ (m + 1))) * X ^ (-(1 / 2) : ℝ) := by gcongr
          _ = _ := by dsimp only [c]; ring
      _ = c * ∑ ρ ∈ w, F ρ := by rw [Finset.mul_sum]
      _ ≤ c * zeroS2 m T := mul_le_mul_of_nonneg_left hsum hc
  calc
    _ ≤ 2 * (c * zeroS2 m T) := sum_abs_ordinate_le (fun y => T < y ∧ y ≤ 30610000000) s _
      (zeroSummand_conj hδ.le) hcount
    _ = _ := by dsimp only [c]; ring

/-- Page 9 displays 2.56 to 2.58. The third-band budget follows from the row
norm bound. CONDITIONAL ON the verified height and Rosser's count. -/
theorem envelope_sigma2_of_derivative_bound {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57) (hNorm : higherFactor r.m (r.deltaQ : ℝ) ≤ envelopeFLowS3 r.logIndex)
    (hHeight : VerifiedHeight 30610000000) (hCount : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ (r.height : ℝ) ∧ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ envelopeB2BudgetS1k r.logIndex := by
  classical
  obtain ⟨hm, -, -, -, -, -, hT0, hTH, -⟩ := tableTwo_parameters r hr
  obtain ⟨hδ, hu, -⟩ := row_reals_S10f hr
  have hX : 0 < rowEndpointX r := by
    have hth : 0 < r.threshold := by
      unfold PrintedRow.threshold
      split_ifs
      · norm_num [evenBase]
      · exact Real.exp_pos _
    unfold rowEndpointX
    have := Real.exp_pos (r.uQ : ℝ)
    positivity
  have hT0' : (1132491 : ℝ) ≤ r.height := by exact_mod_cast hT0.le
  have hTH' : (r.height : ℝ) ≤ 30610000000 := by exact_mod_cast hTH.le
  have hfil : s.filter (fun ρ => ¬ |ρ.1.im| ≤ (r.height : ℝ) ∧ |ρ.1.im| ≤ 30610000000) =
      s.filter (fun ρ => (r.height : ℝ) < |ρ.1.im| ∧ |ρ.1.im| ≤ 30610000000) :=
    Finset.filter_congr (fun ρ _ => by rw [not_le])
  rw [hfil]
  have h1 := sigma2_smoothing_sum_le_certified_count hm hδ hu hX.le hT0' hTH' hHeight hCount s
  have hS2 : 0 ≤ zeroS2 r.m (r.height : ℝ) := by
    refine le_trans ?_ (Task399.power_interval_S1k hm hT0' hTH' hCount)
    unfold positiveZeroSum
    refine tsum_nonneg (fun ρ => ?_)
    by_cases hp : 0 < (ρ : ℂ).im
    · rw [ite_eq_left hp]
      refine mul_nonneg (by positivity) ?_
      dsimp only
      split_ifs
      · exact div_nonneg zero_le_one (pow_pos hp _).le
      · exact le_refl 0
    · rw [ite_eq_right hp]
  have he : 0 < Real.exp ((r.uQ : ℝ) / 2) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hD : 0 < (Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m :=
    mul_pos he (pow_pos hδ _)
  have hXh : 0 ≤ rowEndpointX r ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hX.le _
  refine h1.trans (le_trans ?_ (envelope_B2_numeric_low_S3_proved hr hlow))
  have hstep : 2 * higherFactor r.m (r.deltaQ : ℝ) /
      ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) ≤
      2 * envelopeFLowS3 r.logIndex /
      ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) :=
    div_le_div_of_nonneg_right (by linarith only [hNorm]) hD.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep hS2) hXh

/-- Page 9 displays 2.56 to 2.58 and page 13 Table 2. The third-band budget
holds through row 48. CONDITIONAL ON the verified height and Rosser's count. -/
theorem envelope_sigma2_through_row48 {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 48)
    (hHeight : VerifiedHeight 30610000000) (hCount : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ (r.height : ℝ) ∧ |ρ.1.im| ≤ 30610000000),
      zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ envelopeB2BudgetS1k r.logIndex :=
  envelope_sigma2_of_derivative_bound hr (by omega) (envelope_F_through_row48 hr hlow) hHeight hCount s

end LeanLab.KadiriLumley2014.Task807
