/-
Kumchev and Liu, pages 4 to 7, displays 15, 22, 24 and 28.
Split of the one-root band size leaf into smaller pieces. Each LEAF is one
identity or one estimate. The assembly rebuilds the sealed statement from the
leaves. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Recut972_SPLIT_P11_lowH_major

namespace LeanLab.KumchevLiu2007.Task972

open Filter Real Complex MeasureTheory Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

private theorem arcPairs_card_le (P : ℝ) (hP : 1 ≤ P) :
    ((arcPairs P).card : ℝ) ≤ 2 * P ^ (2 : ℕ) := by
  have hsub : arcPairs P ⊆ Finset.Icc 1 ⌊P⌋₊ ×ˢ Finset.range (⌊P⌋₊ + 1) :=
    Finset.filter_subset _ _
  have hcard : (arcPairs P).card ≤ ⌊P⌋₊ * (⌊P⌋₊ + 1) := by
    calc (arcPairs P).card ≤ (Finset.Icc 1 ⌊P⌋₊ ×ˢ Finset.range (⌊P⌋₊ + 1)).card :=
          Finset.card_le_card hsub
      _ = ⌊P⌋₊ * (⌊P⌋₊ + 1) := by
          rw [Finset.card_product, Nat.card_Icc, Finset.card_range, Nat.add_sub_cancel]
  have hf : (⌊P⌋₊ : ℝ) ≤ P := Nat.floor_le (by linarith)
  have hf1 : (⌊P⌋₊ : ℝ) + 1 ≤ P + 1 := by linarith
  have key : ((⌊P⌋₊ * (⌊P⌋₊ + 1) : ℕ) : ℝ) ≤ 2 * P ^ (2 : ℕ) := by
    push_cast
    calc (⌊P⌋₊ : ℝ) * ((⌊P⌋₊ : ℝ) + 1) ≤ P * (P + 1) := by
          exact mul_le_mul hf hf1 (by positivity) (by linarith)
      _ ≤ P * (2 * P) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 2 * P ^ (2 : ℕ) := by ring
  calc ((arcPairs P).card : ℝ) ≤ ((⌊P⌋₊ * (⌊P⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * P ^ (2 : ℕ) := key

private theorem arcPairs_inv_fst_sum_le (P : ℝ) (hP : 1 ≤ P) :
    ∑ v ∈ arcPairs P, (1 / (v.1 : ℝ)) ≤ 2 * P := by
  classical
  have hmaps : ∀ v ∈ arcPairs P, v.1 ∈ Finset.Icc 1 ⌊P⌋₊ := by
    intro v hv
    have h := (Finset.mem_filter.mp hv).1
    exact (Finset.mem_product.mp h).1
  have hsum : ∑ v ∈ arcPairs P, (1 / (v.1 : ℝ)) =
      ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, ∑ v ∈ (arcPairs P).filter (fun v => v.1 = q), (1 / (v.1 : ℝ)) :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  rw [hsum]
  calc ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, ∑ v ∈ (arcPairs P).filter (fun v => v.1 = q), (1 / (v.1 : ℝ))
      ≤ ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro q hq
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp hq).1
        have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
        have hcard : ((arcPairs P).filter (fun v => v.1 = q)).card ≤ q + 1 := by
          calc ((arcPairs P).filter (fun v => v.1 = q)).card
              ≤ ((Finset.range (q + 1)).image (fun a => (q, a))).card := by
                apply Finset.card_le_card
                intro v hv
                have hv' := Finset.mem_filter.mp hv
                have hveq : v.1 = q := hv'.2
                have hav : v.2 ≤ v.1 := (Finset.mem_filter.mp hv'.1).2.1
                have haq : v.2 ≤ q := by omega
                have hveq2 : v = (q, v.2) := by
                  cases v
                  simp_all
                rw [hveq2]
                exact Finset.mem_image.mpr ⟨v.2, Finset.mem_range.mpr (by omega), rfl⟩
            _ ≤ (Finset.range (q + 1)).card := Finset.card_image_le
            _ = q + 1 := Finset.card_range _
        calc ∑ v ∈ (arcPairs P).filter (fun v => v.1 = q), (1 / (v.1 : ℝ))
            = ((arcPairs P).filter (fun v => v.1 = q)).card * (1 / (q : ℝ)) := by
              have hc : ∀ v ∈ (arcPairs P).filter (fun v => v.1 = q),
                  (1 / (v.1 : ℝ)) = (1 / (q : ℝ)) :=
                fun v hv => by rw [(Finset.mem_filter.mp hv).2]
              rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (q + 1 : ℝ) * (1 / (q : ℝ)) := by
              apply mul_le_mul_of_nonneg_right _ (one_div_nonneg.mpr hqpos.le)
              exact_mod_cast hcard
          _ = 1 + 1 / (q : ℝ) := by
              have hq0 : (q : ℝ) ≠ 0 := hqpos.ne'
              field_simp
          _ ≤ 2 := by
              have h1 : 1 / (q : ℝ) ≤ 1 := by
                rw [div_le_one hqpos]
                linarith
              linarith
    _ = 2 * (⌊P⌋₊ : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have h9 : ⌊P⌋₊ + 1 - 1 = ⌊P⌋₊ := by omega
        rw [h9]
        ring
    _ ≤ 2 * P := by
        have hf : (⌊P⌋₊ : ℝ) ≤ P := Nat.floor_le (by linarith)
        linarith

private theorem band_arc_measurable (H K P Y : ℝ) (v : ℕ × ℕ) :
    MeasurableSet (Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
      arc (H / P) v) := by
  refine (measurableSet_Ioc.inter ?_).inter ?_
  · exact ((measurableSet_majorArcs _ _).diff (measurableSet_majorArcs _ _)).diff
      (measurableSet_majorArcs _ _)
  · have hc : Continuous (fun α : ℝ => |(v.1 : ℝ) * α - v.2|) := by fun_prop
    exact (isClosed_le hc continuous_const).measurableSet

private theorem band_arc_inter_subset_Ioc (H K P Y : ℝ) (v : ℕ × ℕ) :
    Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
      arc (H / P) v ⊆ Set.Ioc (0 : ℝ) 1 :=
  fun _ hα => hα.1.1

/-- LEAF: arc split, step one of the one-root band estimate. The added band
integral of the prime sum times the single-root model is rewritten as the
finite sum over the major arc pairs. This is the expansion of the indicator
sum defining the single-root model; no cancellation is used. -/
theorem leaf_root_band_arc_split (X Y H K P : ℝ) (n m : ℕ) :
    rootBandCoefficient X Y H K P n m =
      ∑ v ∈ arcPairs P,
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩
          ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
          arc (H / P) v,
          fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * primeSum X Y α *
            ((U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
              (((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) *
                fourier ((m ^ 2 : ℕ) : ℤ) ((α - v.2 / v.1 : ℝ) : AddCircle (1 : ℝ)))) := by
  sorry

/-- LEAF: prime expansion, step two of the one-root band estimate. On a fixed
arc the prime sum is a finite exponential sum; moving it inside the integral
writes the arc integral as a finite sum of integrals of single characters. -/
theorem leaf_root_band_prime_expansion (X Y H K P : ℝ) (v : ℕ × ℕ) (n m : ℕ) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩
        ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
        arc (H / P) v,
        fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * primeSum X Y α *
          ((U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
            (((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) *
              fourier ((m ^ 2 : ℕ) : ℤ) ((α - v.2 / v.1 : ℝ) : AddCircle (1 : ℝ))))) =
      ∑ p ∈ (primeWindow X Y).filter Nat.Prime,
        (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
          (((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) *
            fourier ((m ^ 2 : ℕ) : ℤ) ((-(v.2 / v.1 : ℝ)) : AddCircle (1 : ℝ))) *
          ∫ α in Set.Ioc (0 : ℝ) 1 ∩
              ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
              arc (H / P) v,
            fourier ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ)) := by
  sorry

/-- LEAF: oscillatory kernel, step three of the one-root band estimate. A
single nonzero-frequency character has integral over any measurable piece of
the period bounded by the reciprocal of pi times the frequency. -/
theorem leaf_arc_kernel_nonzero (E : Set ℝ) (hE : MeasurableSet E)
    (hsub : E ⊆ Set.Ioc (0 : ℝ) 1) (t : ℤ) (ht : t ≠ 0) :
    ‖∫ α in E, fourier t (α : AddCircle (1 : ℝ))‖ ≤ 1 / (Real.pi * ((|t| : ℤ) : ℝ)) := by
  sorry

/-- LEAF: arc measure, step four of the one-root band estimate. The piece of
the added band lying in one major arc has measure at most the width of the
arc, which is two times P over the arc denominator times H. -/
theorem leaf_band_arc_measure_le (X Y H K P : ℝ) (v : ℕ × ℕ) (hv : 1 ≤ v.1)
    (hP : 0 < P) (hH : 0 < H) :
    volume.real (Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
      arc (H / P) v) ≤ 2 * P / (v.1 * H) := by
  sorry

/-- LEAF: added-band harmonic estimate, step five of the one-root band size
bound. The primes in the reciprocal window contribute at most a fixed
multiple of the logarithm of X once the zero-frequency position is removed,
by grouping the positions into dyadic shells. -/
theorem leaf_band_prime_harmonic (B ε : ℝ) (hB : 0 < B) (hεlo : 17 / 30 ≤ ε)
    (hεhi : ε ≤ 5 / 6) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      ∀ H : ℝ, 0 < H → ∀ n ∈ intervalNumbers X H, ∀ m ∈ squareWindow Y,
        ∀ q : ℕ, 1 ≤ q →
          (∑ p ∈ ((primeWindow X Y).filter Nat.Prime).filter
              (fun p : ℕ => (p : ℝ) + (m : ℝ) ^ 2 ≠ (n : ℝ)),
            min (2 * P / (q * H)) (1 / (Real.pi * ((|(p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)| : ℤ) : ℝ))))
            ≤ 8 * Real.log X := by
  sorry

/-- LEAF: Gauss factor bound, step six of the one-root band estimate. The
quadratic Gauss factor is a sum of unit-modulus terms, so its quotient by the
Euler totient has norm at most one. -/
theorem leaf_gauss_totient_norm_le_one (v : ℕ × ℕ) (hv : 1 ≤ v.1) :
    ‖U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)‖ ≤ 1 := by
  sorry

/-- LEAF: weight bound, step seven of the one-root band estimate. On the
square window and for large X the smooth root weight is uniformly bounded by
two in absolute value. -/
theorem leaf_f2_weight_abs_le_two (B ε : ℝ) (hB : 0 < B) (hεlo : 17 / 30 ≤ ε)
    (hεhi : ε ≤ 5 / 6) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      ∀ m ∈ squareWindow Y,
        |f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ)| ≤ 2 := by
  sorry

/-- Assembly of the one-root band size estimate from the leaves above.
The added band integral splits into the finite sum over the arc pairs, each
arc contributes a finite sum of single-character integrals, the zero-frequency
position is at most one prime, and the remaining positions are charged
against the square root of the number of arc pairs and the arc widths. The
constant 36 absorbs every factor. -/
theorem leaf_one_root_band_size_split (B ε : ℝ) (hB : 0 < B)
    (hεlo : 17 / 30 ≤ ε) (hεhi : ε ≤ 5 / 6) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      let K := 4 * Real.sqrt Y * P
      ∀ H : ℝ, 2 * P ^ (2 : ℕ) < H → H < K →
        ∀ n ∈ intervalNumbers X H, ∀ m ∈ squareWindow Y,
          ‖rootBandCoefficient X Y H K P n m‖ ≤ D * P ^ (2 : ℕ) * Real.log X := by
  refine ⟨36, by norm_num, ?_⟩
  filter_upwards [leaf_band_prime_harmonic B ε hB hεlo hεhi,
    leaf_f2_weight_abs_le_two B ε hB hεlo hεhi,
    eventually_ge_atTop (3 : ℝ)] with X hharm hf2 hX3
  intro Y P K H hHlo hHK n hn m hm
  have hXpos : 0 < X := by linarith
  have hlog3 : (Real.log 3 : ℝ) ≤ Real.log X := Real.log_le_log (by norm_num) hX3
  have hlog3pos : (1 : ℝ) ≤ Real.log 3 := by
    have h : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    exact (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)).mpr h
  have hL : (1 : ℝ) ≤ Real.log X := le_trans hlog3pos hlog3
  have hlogpos : 0 < Real.log X := by linarith
  have hP1 : (1 : ℝ) ≤ P := Real.one_le_rpow hL hB.le
  have hPpos : 0 < P := by linarith
  have hP2 : (1 : ℝ) ≤ P ^ (2 : ℕ) := one_le_pow₀ hP1
  have hHpos : 0 < H := by linarith
  have hEIoc (v : ℕ × ℕ) :
      Set.Ioc (0 : ℝ) 1 ∩
        ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
        arc (H / P) v ⊆ Set.Ioc (0 : ℝ) 1 :=
    band_arc_inter_subset_Ioc H K P Y v
  have hfin (v : ℕ × ℕ) :
      volume (Set.Ioc (0 : ℝ) 1 ∩
        ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
        arc (H / P) v) < ⊤ :=
    lt_of_le_of_lt (measure_mono (hEIoc v)) measure_Ioc_lt_top
  have hEmeas (v : ℕ × ℕ) : MeasurableSet (Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
      arc (H / P) v) :=
    band_arc_measurable H K P Y v
  have hv1nat (v : ℕ × ℕ) (hv : v ∈ arcPairs P) : 1 ≤ v.1 := by
    have h := (Finset.mem_filter.mp hv).1
    exact (Finset.mem_Icc.mp (Finset.mem_product.mp h).1).1
  have hf2m : |f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ)| ≤ 2 := hf2 m hm
  have hw (v : ℕ × ℕ) (hv : v ∈ arcPairs P) :
      ‖(U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        (((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) *
          fourier ((m ^ 2 : ℕ) : ℤ) ((-(v.2 / v.1 : ℝ)) : AddCircle (1 : ℝ)))‖ ≤ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, fourier_apply,
      Circle.norm_coe, mul_one]
    exact (mul_le_mul (leaf_gauss_totient_norm_le_one v (hv1nat v hv)) hf2m
      (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul 2))
  have hJvol (v : ℕ × ℕ) :
      ∀ p : ℕ,
        ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩
            ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
            arc (H / P) v,
            fourier ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ))‖
          ≤ volume.real (Set.Ioc (0 : ℝ) 1 ∩
            ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
            arc (H / P) v) := by
    intro p
    calc ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩
            ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
            arc (H / P) v,
            fourier ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ))‖
        ≤ 1 * volume.real (Set.Ioc (0 : ℝ) 1 ∩
            ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
            arc (H / P) v) := by
          apply norm_setIntegral_le_of_norm_le_const (hfin v)
          intro α _
          rw [fourier_apply, Circle.norm_coe]
      _ = volume.real (Set.Ioc (0 : ℝ) 1 ∩
            ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
            arc (H / P) v) := one_mul _
  have hEreal (v : ℕ × ℕ) (hv : v ∈ arcPairs P) :
      volume.real (Set.Ioc (0 : ℝ) 1 ∩
        ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
        arc (H / P) v) ≤ 2 * P / ((v.1 : ℝ) * H) :=
    leaf_band_arc_measure_le X Y H K P v (hv1nat v hv) hPpos hHpos
  have hI (v : ℕ × ℕ) (hv : v ∈ arcPairs P) :
      ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩
          ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
          arc (H / P) v,
          fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * primeSum X Y α *
            ((U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
              (((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) *
                fourier ((m ^ 2 : ℕ) : ℤ) ((α - v.2 / v.1 : ℝ) : AddCircle (1 : ℝ))))‖
        ≤ 4 * P / ((v.1 : ℝ) * H) + 16 * Real.log X := by
    rw [leaf_root_band_prime_expansion]
    calc ‖∑ p ∈ (primeWindow X Y).filter Nat.Prime,
            (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
              (((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) *
                fourier ((m ^ 2 : ℕ) : ℤ) ((-(v.2 / v.1 : ℝ)) : AddCircle (1 : ℝ))) *
              ∫ α in Set.Ioc (0 : ℝ) 1 ∩
                  ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
                  arc (H / P) v,
                fourier ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ))‖
        ≤ ∑ p ∈ (primeWindow X Y).filter Nat.Prime,
            ‖(U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
              (((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) *
                fourier ((m ^ 2 : ℕ) : ℤ) ((-(v.2 / v.1 : ℝ)) : AddCircle (1 : ℝ))) *
              ∫ α in Set.Ioc (0 : ℝ) 1 ∩
                  ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
                  arc (H / P) v,
                fourier ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p ∈ (primeWindow X Y).filter Nat.Prime, 2 *
            ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩
                ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
                arc (H / P) v,
                fourier ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ))‖ := by
          apply Finset.sum_le_sum
          intro p _
          calc ‖(U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
                  (((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) *
                    fourier ((m ^ 2 : ℕ) : ℤ) ((-(v.2 / v.1 : ℝ)) : AddCircle (1 : ℝ))) *
                  ∫ α in Set.Ioc (0 : ℝ) 1 ∩
                      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
                      arc (H / P) v,
                    fourier ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ))‖
              = ‖(U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
                  (((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) *
                    fourier ((m ^ 2 : ℕ) : ℤ) ((-(v.2 / v.1 : ℝ)) : AddCircle (1 : ℝ)))‖ *
                ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩
                      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
                      arc (H / P) v,
                    fourier ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ))‖ :=
                norm_mul _ _
            _ ≤ 2 * ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩
                      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
                      arc (H / P) v,
                    fourier ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ))‖ :=
                mul_le_mul_of_nonneg_right (hw v hv) (norm_nonneg _)
      _ = 2 * ∑ p ∈ (primeWindow X Y).filter Nat.Prime,
            ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩
                ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
                arc (H / P) v,
                fourier ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ))‖ := by
          rw [Finset.mul_sum]
      _ ≤ 2 * ((2 * P / ((v.1 : ℝ) * H)) + 8 * Real.log X) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          rw [← Finset.sum_filter_add_sum_filter_not
            (s := (primeWindow X Y).filter Nat.Prime)
            (p := fun p => (p : ℝ) + (m : ℝ) ^ 2 = (n : ℝ))
            (f := fun p => ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩
                ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
                arc (H / P) v,
                fourier ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ))‖)]
          apply add_le_add
          · have hcard0 : (((primeWindow X Y).filter Nat.Prime).filter
                (fun p : ℕ => (p : ℝ) + (m : ℝ) ^ 2 = (n : ℝ))).card ≤ 1 := by
              apply Finset.card_le_one.mpr
              intro p hp p' hp'
              have h1 : (p : ℝ) = (n : ℝ) - (m : ℝ) ^ 2 := by
                have hh := (Finset.mem_filter.mp hp).2
                linarith
              have h2 : (p' : ℝ) = (n : ℝ) - (m : ℝ) ^ 2 := by
                have hh := (Finset.mem_filter.mp hp').2
                linarith
              have h3 : (p : ℝ) = (p' : ℝ) := by rw [h1, h2]
              exact_mod_cast h3
            calc ∑ p ∈ ((primeWindow X Y).filter Nat.Prime).filter
                    (fun p : ℕ => (p : ℝ) + (m : ℝ) ^ 2 = (n : ℝ)),
                    ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩
                        ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
                        arc (H / P) v,
                        fourier ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ))‖
                ≤ ∑ p ∈ ((primeWindow X Y).filter Nat.Prime).filter
                    (fun p : ℕ => (p : ℝ) + (m : ℝ) ^ 2 = (n : ℝ)),
                    (2 * P / ((v.1 : ℝ) * H)) := by
                  apply Finset.sum_le_sum
                  intro p _
                  exact (hJvol v p).trans (hEreal v hv)
              _ = (((primeWindow X Y).filter Nat.Prime).filter
                    (fun p : ℕ => (p : ℝ) + (m : ℝ) ^ 2 = (n : ℝ))).card * (2 * P / ((v.1 : ℝ) * H)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ 1 * (2 * P / ((v.1 : ℝ) * H)) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcard0)
                    (div_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) hHpos.le))
              _ = 2 * P / ((v.1 : ℝ) * H) := one_mul _
          · apply (Finset.sum_le_sum ?_).trans (hharm H hHpos n hn m hm v.1 (hv1nat v hv))
            intro p hp
            have hpne : (p : ℝ) + (m : ℝ) ^ 2 ≠ (n : ℝ) := (Finset.mem_filter.mp hp).2
            have ht0 : ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) ≠ 0 := by
              intro hz
              have h1 : ((p : ℤ) + ((m ^ 2 : ℕ) : ℤ)) = (n : ℤ) := by omega
              have h2 : ((p : ℝ) + ((m ^ 2 : ℕ) : ℝ)) = (n : ℝ) := by exact_mod_cast h1
              have h3 : ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by push_cast; ring
              rw [h3] at h2
              exact hpne h2
            have hJne := leaf_arc_kernel_nonzero _ (hEmeas v) (hEIoc v) _ ht0
            exact le_min ((hJvol v p).trans (hEreal v hv)) hJne
      _ = 4 * P / ((v.1 : ℝ) * H) + 16 * Real.log X := by ring
  calc ‖rootBandCoefficient X Y H K P n m‖
      ≤ ∑ v ∈ arcPairs P, (4 * P / ((v.1 : ℝ) * H) + 16 * Real.log X) := by
        rw [leaf_root_band_arc_split]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv => hI v hv)
    _ = 4 * P / H * ∑ v ∈ arcPairs P, (1 / (v.1 : ℝ)) +
          16 * Real.log X * (arcPairs P).card := by
        rw [Finset.sum_add_distrib]
        congr 1
        · calc ∑ v ∈ arcPairs P, (4 * P / ((v.1 : ℝ) * H))
              = ∑ v ∈ arcPairs P, (4 * P / H) * (1 / (v.1 : ℝ)) :=
                Finset.sum_congr rfl fun v _ => by ring
            _ = 4 * P / H * ∑ v ∈ arcPairs P, (1 / (v.1 : ℝ)) :=
                (Finset.mul_sum _ _ _).symm
        · rw [Finset.sum_const, nsmul_eq_mul]
          ring
    _ ≤ 4 * P / H * (2 * P) + 16 * Real.log X * (2 * P ^ (2 : ℕ)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (arcPairs_inv_fst_sum_le P hP1)
            (div_nonneg (by linarith) hHpos.le)
        · exact mul_le_mul_of_nonneg_left (arcPairs_card_le P hP1)
            (mul_nonneg (by norm_num) hlogpos.le)
    _ ≤ 4 + 32 * P ^ (2 : ℕ) * Real.log X := by
        have h1 : 4 * P / H * (2 * P) ≤ 4 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hHpos]
          have h3 : 4 * P * (2 * P) = 8 * P ^ (2 : ℕ) := by ring
          rw [h3]
          nlinarith [hHlo]
        have h2 : (16 : ℝ) * Real.log X * (2 * P ^ (2 : ℕ)) =
            32 * P ^ (2 : ℕ) * Real.log X := by ring
        rw [h2]
        linarith
    _ ≤ 36 * P ^ (2 : ℕ) * Real.log X := by
        have hlogP : (1 : ℝ) ≤ P ^ (2 : ℕ) * Real.log X := by
          nlinarith [hP2, hL]
        nlinarith [pow_nonneg hPpos.le (2 : ℕ)]

end LeanLab.KumchevLiu2007.Task972
