/-
Kumchev and Liu, arXiv:0801.0130, pages 4 to 7, displays 15, 22, 24 and 28.
Use the narrow reference length from task923. Expand the added band by
square roots and separate nearby and separated pairs. The separated pair
bound is an open extension of the paper range. AI wrote the Lean code.
Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Decomp556b
import LeanLab.KumchevLiu2007.Eq33RouteC
import LeanLab.KumchevLiu2007.P11TermC923
import LeanLab.KumchevLiu2007.SPLIT_block_outer_model_mean_square

namespace LeanLab.KumchevLiu2007.Task972

open Filter Real Complex MeasureTheory Task556a Task556d BlockSplit628
open scoped BigOperators Topology

open private fourier_shift_memLp_top primeSum_memLp_top measurableSet_arc
  from LeanLab.KumchevLiu2007.BlockMajorModels628

open private f2_integral_bound f2Weight_eq f2Weight_mono norm_sum_mono_weight_le
  sum_e_le_of_mono_steps from LeanLab.KumchevLiu2007.SPLIT_block_outer_model_mean_square

/-- Page 5, model after hypothesis A2.2. This is the contribution of one
weighted root to the square model on the major arcs. -/
noncomputable def oneRootModel (Y H P : ℝ) (m : ℕ) (α : ℝ) : ℂ :=
  ∑ v ∈ arcPairs P, (arc (H / P) v).indicator
    (fun α => U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) *
      (((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) *
        fourier ((m ^ 2 : ℕ) : ℤ) ((α - v.2 / v.1 : ℝ) : AddCircle (1 : ℝ)))) α

/-- Page 7 display 28. The added band Fourier coefficient contributed by
one weighted root of the square model. -/
noncomputable def rootBandCoefficient (X Y H K P : ℝ) (n m : ℕ) : ℂ :=
  ∫ α in Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P), fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
    (primeSum X Y α * oneRootModel Y H P m α)

/-- LEAF: EASY. Page 5 square model and page 7 display 28. Expand the
added band integral as the finite sum over the roots. -/
theorem leaf_expand_root_band (X Y H K P : ℝ) (n : ℕ) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P), fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
      (primeSum X Y α * S2star Y H P α)) =
      ∑ m ∈ squareWindow Y, rootBandCoefficient X Y H K P n m := by
  have hmodel (α : ℝ) :
      S2star Y H P α = ∑ m ∈ squareWindow Y, oneRootModel Y H P m α := by
    unfold S2star oneRootModel
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : α ∈ arc (H / P) v
    · simp only [Set.indicator_of_mem hv, T2, Finset.mul_sum]
    · simp [Set.indicator_of_notMem hv]
  have he : MemLp (fun α : ℝ => fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ))) ⊤ volume := by
    simpa only [sub_zero] using fourier_shift_memLp_top (-(n : ℤ)) 0
  have hm (m : ℕ) : MemLp (oneRootModel Y H P m) ⊤ volume := by
    unfold oneRootModel
    exact memLp_finsetSum _ fun v _ =>
      (((fourier_shift_memLp_top ((m ^ 2 : ℕ) : ℤ) (v.2 / v.1)).const_mul _).const_mul _).indicator
        (measurableSet_arc (H / P) v).nullMeasurableSet
  simp only [hmodel, Finset.mul_sum, rootBandCoefficient]
  apply integral_finsetSum
  intro m _
  let f (α : ℝ) : ℂ := fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
    (primeSum X Y α * oneRootModel Y H P m α)
  have hf : MemLp f ⊤ volume :=
    he.mul (r := ⊤) ((primeSum_memLp_top X Y).mul (r := ⊤) (hm m))
  have hint : IntegrableOn f (Set.Ioc (0 : ℝ) 1) :=
    MemLp.integrable (by simp) (hf.mono_measure Measure.restrict_le_self)
  exact hint.mono_set Set.inter_subset_left

/-- LEAF: EASY. Page 7 display 28, finite coefficient mean square.
Pairs of roots within distance D cost at most the root count times
2D plus 1 times the uniform squared coefficient bound. The remaining
pair terms are kept with their signs. -/
theorem leaf_root_pairs_le (s : Finset ℕ) (D : ℕ) (z : ℕ → ℂ) {U : ℝ}
    (hU : 0 ≤ U) (hz : ∀ m ∈ s, ‖z m‖ ≤ U) :
    ‖∑ m ∈ s, z m‖ ^ 2 ≤
      (s.card : ℝ) * (2 * (D : ℝ) + 1) * U ^ 2 +
      ∑ m ∈ s, ∑ r ∈ s with ¬(m ≤ r + D ∧ r ≤ m + D),
        (z m * (starRingEnd ℂ) (z r)).re := by
  have henergy : ‖∑ m ∈ s, z m‖ ^ 2 =
      ∑ m ∈ s, ∑ r ∈ s, (z m * (starRingEnd ℂ) (z r)).re := by
    have h := congrArg Complex.re (Complex.mul_conj (∑ m ∈ s, z m))
    rw [map_sum, Finset.sum_mul] at h
    simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq, Finset.mul_sum,
      Complex.re_sum] using h.symm
  have hnear (m : ℕ) (hm : m ∈ s) :
      (∑ r ∈ s with m ≤ r + D ∧ r ≤ m + D, (z m * (starRingEnd ℂ) (z r)).re) ≤
        (2 * (D : ℝ) + 1) * U ^ 2 := by
    let S := s.filter (fun r => m ≤ r + D ∧ r ≤ m + D)
    have hsub : S ⊆ Finset.Icc (m - D) (m + D) := by
      intro r hr
      have hh := (Finset.mem_filter.mp hr).2
      exact Finset.mem_Icc.mpr ⟨by omega, hh.2⟩
    have hcard : S.card ≤ 2 * D + 1 := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [Nat.card_Icc]
      omega
    have hcard' : (S.card : ℝ) ≤ 2 * (D : ℝ) + 1 := by exact_mod_cast hcard
    calc
      _ ≤ ∑ _r ∈ S, U ^ 2 := by
        apply Finset.sum_le_sum
        intro r hr
        calc
          _ ≤ ‖z m * (starRingEnd ℂ) (z r)‖ := Complex.re_le_norm _
          _ = ‖z m‖ * ‖z r‖ := by rw [norm_mul, Complex.norm_conj]
          _ ≤ U ^ 2 := by
            rw [pow_two]
            exact mul_le_mul (hz m hm) (hz r (Finset.mem_filter.mp hr).1) (norm_nonneg _) hU
      _ = (S.card : ℝ) * U ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard' (sq_nonneg _)
  rw [henergy]
  calc
    _ = (∑ m ∈ s, ∑ r ∈ s with m ≤ r + D ∧ r ≤ m + D,
        (z m * (starRingEnd ℂ) (z r)).re) +
        ∑ m ∈ s, ∑ r ∈ s with ¬(m ≤ r + D ∧ r ≤ m + D),
          (z m * (starRingEnd ℂ) (z r)).re := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ _ := by
      gcongr
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_assoc] using Finset.sum_le_sum hnear

private theorem arcPairs_card_le_z4n7w (P : ℝ) (hP : 1 ≤ P) :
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

private theorem arcPairs_inv_fst_sum_le_z4n7w (P : ℝ) (hP : 1 ≤ P) :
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

private theorem band_arc_measurable_z4n7w (H K P Y : ℝ) (v : ℕ × ℕ) :
    MeasurableSet (Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
      arc (H / P) v) := by
  refine (measurableSet_Ioc.inter ?_).inter ?_
  · exact ((measurableSet_majorArcs _ _).diff (measurableSet_majorArcs _ _)).diff
      (measurableSet_majorArcs _ _)
  · have hc : Continuous (fun α : ℝ => |(v.1 : ℝ) * α - v.2|) := by fun_prop
    exact (isClosed_le hc continuous_const).measurableSet

private theorem band_arc_inter_subset_Ioc_z4n7w (H K P Y : ℝ) (v : ℕ × ℕ) :
    Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
      arc (H / P) v ⊆ Set.Ioc (0 : ℝ) 1 :=
  fun _ hα => hα.1.1

private theorem fourier_add_arg_z4n7w (k : ℤ) (x y : AddCircle (1 : ℝ)) :
    fourier k (x + y) = fourier k x * fourier k y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

private theorem fourier_coe_sub_z4n7w (k : ℤ) (a b : ℝ) :
    fourier k ((a - b : ℝ) : AddCircle (1 : ℝ)) =
      fourier k (a : AddCircle (1 : ℝ)) *
        fourier k ((-(b : ℝ)) : AddCircle (1 : ℝ)) := by
  rw [show a - b = a + -b by ring, AddCircle.coe_add]
  exact fourier_add_arg_z4n7w k _ _

private theorem norm_fourier_z4n7w (k : ℤ) (α : ℝ) :
    ‖fourier k (α : AddCircle (1 : ℝ))‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

private theorem measurable_fourier_z4n7w (k : ℤ) :
    Measurable (fun α : ℝ => fourier k (α : AddCircle (1 : ℝ))) :=
  ((fourier k).continuous.comp (AddCircle.continuous_mk' 1)).measurable

private theorem primeSum_norm_le_z4n7w (X Y : ℝ) (α : ℝ) :
    ‖primeSum X Y α‖ ≤ ((primeWindow X Y).card : ℝ) := by
  unfold primeSum
  calc ‖∑ m ∈ (primeWindow X Y).filter Nat.Prime, fourier (m : ℤ) (α : AddCircle (1 : ℝ))‖
      ≤ ∑ _m ∈ (primeWindow X Y).filter Nat.Prime,
          ‖fourier ((_m : ℤ)) (α : AddCircle (1 : ℝ))‖ := norm_sum_le _ _
    _ = (((primeWindow X Y).filter Nat.Prime).card : ℝ) := by
        simp only [norm_fourier_z4n7w]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ((primeWindow X Y).card : ℝ) := by
        exact_mod_cast Finset.card_filter_le (primeWindow X Y) Nat.Prime

private theorem integrableOn_fourier_z4n7w (E : Set ℝ) (hEfin : volume E < ⊤) (k : ℤ) :
    IntegrableOn (fun α : ℝ => fourier k (α : AddCircle (1 : ℝ))) E volume := by
  have hae : AEStronglyMeasurable (fun α : ℝ => fourier k (α : AddCircle (1 : ℝ)))
      (volume.restrict E) :=
    (measurable_fourier_z4n7w k).aestronglyMeasurable
  apply IntegrableOn.of_bound hEfin hae 1
  exact Eventually.of_forall fun α => (norm_fourier_z4n7w k α).le

private theorem integrableOn_fourier_mul_z4n7w (E : Set ℝ) (hEfin : volume E < ⊤)
    (k : ℤ) (c : ℂ) :
    IntegrableOn (fun α : ℝ => c * fourier k (α : AddCircle (1 : ℝ))) E volume := by
  have hae : AEStronglyMeasurable (fun α : ℝ => c * fourier k (α : AddCircle (1 : ℝ)))
      (volume.restrict E) :=
    (measurable_const.mul (measurable_fourier_z4n7w k)).aestronglyMeasurable
  apply IntegrableOn.of_bound hEfin hae ‖c‖
  exact Eventually.of_forall fun α => by
    rw [norm_mul, norm_fourier_z4n7w, mul_one]

private theorem integral_fourier_mul_eq_sum_z4n7w (E : Set ℝ) (hEfin : volume E < ⊤)
    (v : ℕ × ℕ) (X Y P : ℝ) (n m : ℕ) :
    (∫ α in E, fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * primeSum X Y α *
      ((U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        (((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) *
          fourier ((m ^ 2 : ℕ) : ℤ) ((α - v.2 / v.1 : ℝ) : AddCircle (1 : ℝ))))) =
    ∑ p ∈ (primeWindow X Y).filter Nat.Prime,
      (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        (((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) *
          fourier ((m ^ 2 : ℕ) : ℤ) ((-(v.2 / v.1 : ℝ)) : AddCircle (1 : ℝ))) *
        ∫ α in E, fourier ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ)) := by
  set C : ℂ := U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) with hC
  set g : ℂ := ((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) with hgdef
  set W := (primeWindow X Y).filter Nat.Prime with hWdef
  have hpoint (α : ℝ) :
      fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * primeSum X Y α *
        (C * (g * fourier ((m ^ 2 : ℕ) : ℤ) ((α - v.2 / v.1 : ℝ) : AddCircle (1 : ℝ)))) =
      (C * (g * fourier ((m ^ 2 : ℕ) : ℤ) ((-(v.2 / v.1 : ℝ)) : AddCircle (1 : ℝ)))) *
        ∑ p ∈ W, fourier ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ)) := by
    rw [fourier_coe_sub_z4n7w]
    have h1 : ∀ p ∈ W,
        fourier ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ)) =
          fourier ((↑(m ^ 2) : ℤ) + (-(n : ℤ) + (p : ℤ))) (α : AddCircle (1 : ℝ)) := by
      intro p _
      congr 1
      ring
    have e1 : fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * primeSum X Y α *
          (C * (g * (fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) *
            fourier ((m ^ 2 : ℕ) : ℤ) ((-(v.2 / v.1 : ℝ)) : AddCircle (1 : ℝ))))) =
        ∑ p ∈ W, (C * (g * fourier ((m ^ 2 : ℕ) : ℤ) ((-(v.2 / v.1 : ℝ)) : AddCircle (1 : ℝ)))) *
          (fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) *
            (fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
              fourier ((p : ℤ)) (α : AddCircle (1 : ℝ)))) := by
      have hsum : primeSum X Y α = ∑ p ∈ W, fourier ((p : ℤ)) (α : AddCircle (1 : ℝ)) := rfl
      simp only [hsum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      ring
    rw [e1, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    congr 1
    rw [← fourier_add, ← fourier_add]
    exact (h1 p hp).symm
  rw [integral_congr_ae (Eventually.of_forall hpoint)]
  rw [integral_const_mul]
  rw [integral_finsetSum _ (fun (p : ℕ) _ =>
    integrableOn_fourier_z4n7w E hEfin ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)))]
  rw [Finset.mul_sum]

private theorem measurable_primeSum_z4n7w (X Y : ℝ) :
    Measurable (fun α : ℝ => primeSum X Y α) := by
  unfold primeSum
  exact Finset.measurable_sum _ (fun m _ => measurable_fourier_z4n7w _)

private theorem measurableSet_arc_z4n7w (R : ℝ) (v : ℕ × ℕ) :
    MeasurableSet (arc R v) := by
  have hc : Continuous (fun α : ℝ => |(v.1 : ℝ) * α - v.2|) := by fun_prop
  exact (isClosed_le hc continuous_const).measurableSet

private theorem measurableSet_band_z4n7w (H K P Y : ℝ) :
    MeasurableSet (Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P)) :=
  measurableSet_Ioc.inter (((measurableSet_majorArcs _ _).diff (measurableSet_majorArcs _ _)).diff
    (measurableSet_majorArcs _ _))

private theorem indicator_congr_fun_z4n7w (u : ℝ → ℂ) (s : Set ℝ) (α : ℝ) (g : ℝ → ℂ) :
    u α * Set.indicator s g α = Set.indicator s (fun β => u β * g β) α := by
  by_cases hα : α ∈ s
  · rw [Set.indicator_of_mem hα, Set.indicator_of_mem hα]
  · rw [Set.indicator_of_notMem hα, Set.indicator_of_notMem hα, mul_zero]

private theorem measurable_one_root_integrand_z4n7w (n m : ℕ) (X Y P : ℝ) (v : ℕ × ℕ) :
    Measurable (fun α : ℝ => fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * primeSum X Y α *
      ((U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        (((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) *
          fourier ((m ^ 2 : ℕ) : ℤ) ((α - v.2 / v.1 : ℝ) : AddCircle (1 : ℝ))))) := by
  apply Measurable.mul
  apply Measurable.mul
  · exact measurable_fourier_z4n7w _
  · exact measurable_primeSum_z4n7w X Y
  · apply Measurable.mul measurable_const
    apply Measurable.mul measurable_const
    exact (measurable_fourier_z4n7w _).comp (measurable_id.sub measurable_const)

private theorem sum_inv_le_harm_z4n7w {A : Finset ℕ} (hA : ∀ x ∈ A, 1 ≤ x) :
    ∑ x ∈ A, (1 / (x : ℝ)) ≤ ∑ j ∈ Finset.Icc 1 A.card, (1 / (j : ℝ)) := by
  rcases Nat.eq_zero_or_pos A.card with h0 | hk
  · have hA0 : A = ∅ := Finset.card_eq_zero.mp h0
    simp [hA0]
  set k := A.card with hkdef
  have hkk : A.card = k := hkdef
  set e := A.orderEmbOfFin hkk
  have hstep : ∀ i : Fin k, i.val + 1 ≤ e i := by
    intro i
    have hmap : A.filter (· ≤ e i) = (Finset.Iic i).image e := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iic]
      constructor
      · rintro ⟨hxA, hxe⟩
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp
          ((Finset.image_orderEmbOfFin_univ A hkk).symm ▸ hxA)
        exact ⟨j, (OrderEmbedding.le_iff_le e).mp hxe, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem A hkk j, e.monotone hj⟩
    have hcard : (A.filter (· ≤ e i)).card = i.val + 1 := by
      rw [hmap, Finset.card_image_of_injective _ e.injective, Fin.card_Iic]
    have hsub : A.filter (· ≤ e i) ⊆ Finset.Icc 1 (e i) := by
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨hA x hx'.1, hx'.2⟩
    have hle := Finset.card_le_card hsub
    rw [hcard, Nat.card_Icc] at hle
    omega
  have hsum : ∑ x ∈ A, (1 / (x : ℝ)) = ∑ i : Fin k, (1 / ((e i : ℕ) : ℝ)) := by
    rw [← Finset.image_orderEmbOfFin_univ A hkk,
      Finset.sum_image (Function.Injective.injOn e.injective)]
  rw [hsum]
  have hmono : ∀ i : Fin k, (1 / ((e i : ℕ) : ℝ)) ≤ (1 / (((i.val + 1 : ℕ)) : ℝ)) := by
    intro i
    apply one_div_le_one_div_of_le
    · exact_mod_cast Nat.succ_pos i.val
    · exact_mod_cast hstep i
  calc ∑ i : Fin k, (1 / ((e i : ℕ) : ℝ))
      ≤ ∑ i : Fin k, (1 / (((i.val + 1 : ℕ)) : ℝ)) := Finset.sum_le_sum fun i _ => hmono i
    _ = ∑ i ∈ Finset.range k, (1 / (((i + 1 : ℕ)) : ℝ)) :=
        Fin.sum_univ_eq_sum_range (fun j : ℕ => (1 / (((j + 1 : ℕ)) : ℝ))) k
    _ = ∑ j ∈ Finset.Icc 1 k, (1 / (j : ℝ)) := by
        have hIcc : Finset.Icc 1 k = (Finset.range k).image (· + 1) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro h
            exact ⟨j - 1, by omega, by omega⟩
          · rintro ⟨i, hi, rfl⟩
            exact ⟨by omega, by omega⟩
        rw [hIcc, Finset.sum_image (by intro a _ b _ h; dsimp only at h; omega)]

private theorem sum_inv_abs_le_z4n7w {S : Finset ℕ} {n : ℕ} {m : ℕ}
    (ht0 : ∀ p ∈ S, ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) ≠ 0) :
    ∑ p ∈ S, (1 / (Real.pi * ((|(p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)| : ℤ) : ℝ))) ≤
      (2 / Real.pi) * ∑ j ∈ Finset.Icc 1 S.card, (1 / (j : ℝ)) := by
  set u : ℕ → ℕ := fun p => (|(p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)| : ℤ).natAbs with hu
  set V := S.image u with hV
  have hpos : ∀ p ∈ S, 1 ≤ u p := by
    intro p hp
    have h1 : (1 : ℤ) ≤ |(p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)| := Int.one_le_abs (ht0 p hp)
    have h2 : ((u p : ℕ) : ℤ) = |(p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)| :=
      Int.natAbs_of_nonneg (abs_nonneg _)
    omega
  have hVpos : ∀ j ∈ V, 1 ≤ j := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    exact hpos p hp
  -- every fiber has at most two elements
  have hfib : ∀ j : ℕ, (S.filter (fun p => u p = j)).card ≤ 2 := by
    intro j
    set T₁ := S.filter (fun p : ℕ => ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) = (j : ℤ)) with hT₁
    set T₂ := S.filter (fun p : ℕ => ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) = -(j : ℤ)) with hT₂
    have hsub : S.filter (fun p => u p = j) ⊆ T₁ ∪ T₂ := by
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).1
      have huj : u p = j := (Finset.mem_filter.mp hp).2
      have h1 : ((j : ℕ) : ℤ) = |(p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)| := by
        have h := huj
        rw [hu] at h
        rw [← h]
        exact Int.natAbs_of_nonneg (abs_nonneg _)
      rcases le_total 0 ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) with hsign | hsign
      · rw [abs_of_nonneg hsign] at h1
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp', by
          have := h1
          omega⟩)
      · rw [abs_of_neg (by have ht := ht0 p hp'; omega)] at h1
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp', by
          have := h1
          omega⟩)
    have hcard1 : T₁.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have : (a : ℤ) = (b : ℤ) := by
        have := ha'.trans hb'.symm
        omega
      exact_mod_cast this
    have hcard2 : T₂.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have : (a : ℤ) = (b : ℤ) := by
        have := ha'.trans hb'.symm
        omega
      exact_mod_cast this
    calc (S.filter (fun p => u p = j)).card ≤ (T₁ ∪ T₂).card := Finset.card_le_card hsub
      _ ≤ T₁.card + T₂.card := Finset.card_union_le _ _
      _ ≤ 2 := by omega
  -- fiber sum identity
  have hmap : ∀ i ∈ S, u i ∈ V := fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have hfiber : ∑ p ∈ S, (1 / ((u p : ℕ) : ℝ)) =
      ∑ j ∈ V, (S.filter (fun p => u p = j)).card * (1 / (j : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun p => (1 / ((u p : ℕ) : ℝ)))]
    apply Finset.sum_congr rfl
    intro j _
    have hterms : ∀ p ∈ S.filter (fun p => u p = j), (1 / ((u p : ℕ) : ℝ)) = (1 / (j : ℝ)) := by
      intro p hp
      have huj : u p = j := (Finset.mem_filter.mp hp).2
      rw [huj]
    rw [Finset.sum_congr rfl hterms, Finset.sum_const, nsmul_eq_mul]
  calc ∑ p ∈ S, (1 / (Real.pi * ((|(p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)| : ℤ) : ℝ)))
      = (1 / Real.pi) * ∑ p ∈ S, (1 / ((u p : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        have h1 : ((u p : ℕ) : ℝ) = ((|(p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)| : ℤ) : ℝ) := by
          have h := Int.natAbs_of_nonneg (abs_nonneg (((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ))))
          have h2 : ((u p : ℕ) : ℤ) = |(p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)| := h
          exact_mod_cast h2
        rw [h1]
        have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
        have hj1 : (1 : ℝ) ≤ ((|(p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)| : ℤ) : ℝ) := by
          have h1 : (1 : ℤ) ≤ |(p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)| := Int.one_le_abs (ht0 p hp)
          exact_mod_cast h1
        field_simp
    _ = (1 / Real.pi) * ∑ j ∈ V, (S.filter (fun p => u p = j)).card * (1 / (j : ℝ)) := by rw [hfiber]
    _ ≤ (1 / Real.pi) * ∑ j ∈ V, (2 : ℝ) * (1 / (j : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hfib j
    _ = (2 / Real.pi) * ∑ j ∈ V, (1 / (j : ℝ)) := by
        rw [Finset.mul_sum V (fun j => (2 : ℝ) * (1 / (j : ℝ))) (1 / Real.pi),
          Finset.mul_sum V (fun j => (1 / (j : ℝ))) (2 / Real.pi)]
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ ≤ (2 / Real.pi) * ∑ j ∈ Finset.Icc 1 S.card, (1 / (j : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hV1 : ∀ j ∈ V, 1 ≤ j := hVpos
        have h1 := sum_inv_le_harm_z4n7w hV1
        have hVcard : V.card ≤ S.card := Finset.card_image_le
        calc ∑ j ∈ V, (1 / (j : ℝ)) ≤ ∑ j ∈ Finset.Icc 1 V.card, (1 / (j : ℝ)) := h1
          _ ≤ ∑ j ∈ Finset.Icc 1 S.card, (1 / (j : ℝ)) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hVcard)
              intro j _ _
              positivity

/-- Helper. arc split, step one of the one-root band estimate. The added band
integral of the prime sum times the single-root model is rewritten as the
finite sum over the major arc pairs. This is the expansion of the indicator
sum defining the single-root model; no cancellation is used. -/
private theorem leaf_root_band_arc_split_z4n7w (X Y H K P : ℝ) (n m : ℕ) :
    rootBandCoefficient X Y H K P n m =
      ∑ v ∈ arcPairs P,
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩
          ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
          arc (H / P) v,
          fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * primeSum X Y α *
            ((U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
              (((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) *
                fourier ((m ^ 2 : ℕ) : ℤ) ((α - v.2 / v.1 : ℝ) : AddCircle (1 : ℝ)))) := by
  classical
  have hBmeas : MeasurableSet (Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P)) :=
    measurableSet_band_z4n7w H K P Y
  have hArcMeas (v : ℕ × ℕ) : MeasurableSet (arc (H / P) v) := measurableSet_arc_z4n7w _ _
  have hBfin : volume (Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P)) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Ioc_lt_top
  have hsum (α : ℝ) : fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
        (primeSum X Y α * oneRootModel Y H P m α) =
      ∑ v ∈ arcPairs P, (arc (H / P) v).indicator
        (fun β => fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * primeSum X Y β *
          ((U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
            (((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) *
              fourier ((m ^ 2 : ℕ) : ℤ) ((β - v.2 / v.1 : ℝ) : AddCircle (1 : ℝ))))) α := by
    have hmodel : oneRootModel Y H P m α =
        ∑ v ∈ arcPairs P, (arc (H / P) v).indicator
          (fun β => U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) *
            (((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) *
              fourier ((m ^ 2 : ℕ) : ℤ) ((β - v.2 / v.1 : ℝ) : AddCircle (1 : ℝ)))) α := rfl
    rw [hmodel, ← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    exact indicator_congr_fun_z4n7w (fun β => fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * primeSum X Y β)
      (arc (H / P) v) α _
  calc rootBandCoefficient X Y H K P n m
      = ∫ α in Set.Ioc (0 : ℝ) 1 ∩
          ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P),
          ∑ v ∈ arcPairs P, (arc (H / P) v).indicator
            (fun β => fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * primeSum X Y β *
              ((U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
                (((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) *
                  fourier ((m ^ 2 : ℕ) : ℤ) ((β - v.2 / v.1 : ℝ) : AddCircle (1 : ℝ))))) α := by
        unfold rootBandCoefficient
        exact integral_congr_ae (Eventually.of_forall hsum)
    _ = ∑ v ∈ arcPairs P, ∫ α in Set.Ioc (0 : ℝ) 1 ∩
          ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P),
          (arc (H / P) v).indicator
            (fun β => fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * primeSum X Y β *
              ((U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
                (((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) *
                  fourier ((m ^ 2 : ℕ) : ℤ) ((β - v.2 / v.1 : ℝ) : AddCircle (1 : ℝ))))) α := by
        rw [integral_finsetSum]
        intro v _
        apply IntegrableOn.of_bound hBfin ?_ (
          ((primeWindow X Y).card : ℝ) *
            (‖U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)‖ *
              (|f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ)| + 1) + 1) + 1)
        · apply Eventually.of_forall
          intro α
          rw [Set.indicator_apply]
          split_ifs with hα
          · have hp := primeSum_norm_le_z4n7w X Y α
            have hf1 : ‖fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ))‖ = 1 := norm_fourier_z4n7w _ _
            have hfm : ‖fourier ((m ^ 2 : ℕ) : ℤ) ((α - v.2 / v.1 : ℝ) : AddCircle (1 : ℝ))‖ = 1 :=
              norm_fourier_z4n7w _ _
            have h1 : (0 : ℝ) ≤ ((primeWindow X Y).card : ℝ) := Nat.cast_nonneg _
            have h2 : (0 : ℝ) ≤ |f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ)| := abs_nonneg _
            have h3 : (0 : ℝ) ≤ ‖U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)‖ := norm_nonneg _
            simp only [norm_mul, hf1, hfm, Complex.norm_real, Real.norm_eq_abs, one_mul,
              mul_one]
            have h4 := mul_le_mul_of_nonneg_right hp (mul_nonneg h3 h2)
            have h5 : ((primeWindow X Y).card : ℝ) *
                (‖U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)‖ *
                  |f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ)|)
                ≤ ((primeWindow X Y).card : ℝ) *
                  (‖U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)‖ *
                    (|f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ)| + 1)) := by
              apply mul_le_mul_of_nonneg_left _ h1
              apply mul_le_mul_of_nonneg_left _ h3
              linarith [h2]
            linarith [h4, h5, mul_nonneg h1 (show (0 : ℝ) ≤ 1 from zero_le_one)]
          · rw [norm_zero]
            positivity
        · exact ((measurable_one_root_integrand_z4n7w n m X Y P v).indicator (hArcMeas v)).aestronglyMeasurable
    _ = ∑ v ∈ arcPairs P, ∫ α in Set.Ioc (0 : ℝ) 1 ∩
          ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
          arc (H / P) v,
          fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * primeSum X Y α *
            ((U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
              (((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) *
                fourier ((m ^ 2 : ℕ) : ℤ) ((α - v.2 / v.1 : ℝ) : AddCircle (1 : ℝ)))) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [integral_indicator (hArcMeas v)]
        rw [MeasureTheory.Measure.restrict_restrict (hArcMeas v)]
        rw [Set.inter_comm (arc (H / P) v) (Set.Ioc (0 : ℝ) 1 ∩
          ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P))]

/-- Helper. prime expansion, step two of the one-root band estimate. On a fixed
arc the prime sum is a finite exponential sum; moving it inside the integral
writes the arc integral as a finite sum of integrals of single characters. -/
private theorem leaf_root_band_prime_expansion_z4n7w (X Y H K P : ℝ) (v : ℕ × ℕ) (n m : ℕ) :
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
  have hEsub : Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
      arc (H / P) v ⊆ Set.Ioc (0 : ℝ) 1 :=
    band_arc_inter_subset_Ioc_z4n7w H K P Y v
  have hEfin : volume (Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
      arc (H / P) v) < ⊤ :=
    lt_of_le_of_lt (measure_mono hEsub) measure_Ioc_lt_top
  exact integral_fourier_mul_eq_sum_z4n7w _ hEfin v X Y P n m

/-- Helper. arc measure, step four of the one-root band estimate. The piece of
the added band lying in one major arc has measure at most the width of the
arc, which is two times P over the arc denominator times H. -/
private theorem leaf_band_arc_measure_le_z4n7w (X Y H K P : ℝ) (v : ℕ × ℕ) (hv : 1 ≤ v.1)
    (hP : 0 < P) (hH : 0 < H) :
    volume.real (Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
      arc (H / P) v) ≤ 2 * P / (v.1 * H) := by
  have hRpos : (0 : ℝ) < H / P := div_pos hH hP
  have hinv : (H / P)⁻¹ = P / H := by rw [inv_div]
  have hv0 : (0 : ℝ) < (v.1 : ℝ) := by exact_mod_cast hv
  have hset : arc (H / P) v =
      Set.Icc (((v.2 : ℝ) - P / H) / (v.1 : ℝ)) (((v.2 : ℝ) + P / H) / (v.1 : ℝ)) := by
    ext α
    simp only [arc, hinv, Set.mem_ofPred_eq, Set.mem_Icc]
    rw [abs_le]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · rw [div_le_iff₀ hv0, mul_comm α (↑v.1 : ℝ)]
        linarith
      · rw [le_div_iff₀ hv0, mul_comm α (↑v.1 : ℝ)]
        linarith
    · rintro ⟨h1, h2⟩
      constructor
      · have h := (div_le_iff₀ hv0).mp h1
        rw [mul_comm α (↑v.1 : ℝ)] at h
        linarith
      · have h := (le_div_iff₀ hv0).mp h2
        rw [mul_comm α (↑v.1 : ℝ)] at h
        linarith
  have hsub : Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
      arc (H / P) v ⊆ arc (H / P) v := fun _ h => h.2
  have hv0' : (v.1 : ℝ) ≠ 0 := ne_of_gt hv0
  have hH' : H ≠ 0 := ne_of_gt hH
  have hbnd :
      ((v.2 : ℝ) + P / H) / (v.1 : ℝ) - ((v.2 : ℝ) - P / H) / (v.1 : ℝ) =
        2 * P / ((v.1 : ℝ) * H) := by
    field_simp [hv0', hH']
    ring
  have hba : ((v.2 : ℝ) - P / H) / (v.1 : ℝ) ≤ ((v.2 : ℝ) + P / H) / (v.1 : ℝ) := by
    have hPH : (0 : ℝ) ≤ P / H := by positivity
    have hPH0 : (0 : ℝ) ≤ P / H / (v.1 : ℝ) := by positivity
    have e1 : ((v.2 : ℝ) - P / H) / (v.1 : ℝ) = (v.2 : ℝ) / (v.1 : ℝ) - P / H / (v.1 : ℝ) := by
      field_simp [hv0']
    have e2 : ((v.2 : ℝ) + P / H) / (v.1 : ℝ) = (v.2 : ℝ) / (v.1 : ℝ) + P / H / (v.1 : ℝ) := by
      field_simp [hv0']
    rw [e1, e2]
    linarith
  have hvol : volume.real (arc (H / P) v) = 2 * P / ((v.1 : ℝ) * H) := by
    rw [hset, measureReal_def, Real.volume_Icc, hbnd,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * P / ((v.1 : ℝ) * H))]
  calc volume.real (Set.Ioc (0 : ℝ) 1 ∩
        ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
        arc (H / P) v) ≤ volume.real (arc (H / P) v) :=
          measureReal_mono hsub (by rw [hset, Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    _ = 2 * P / ((v.1 : ℝ) * H) := hvol

/-- Helper. added-band harmonic estimate, step five of the one-root band size
bound. The primes in the reciprocal window contribute at most a fixed
multiple of the logarithm of X once the zero-frequency position is removed,
by grouping the positions into dyadic shells. -/
private theorem leaf_band_prime_harmonic_z4n7w (B ε : ℝ) (hB : 0 < B) (hεlo : 17 / 30 ≤ ε)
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
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with X hX
  intro Y P H hH n hn m hm q hq
  have hXpos : (0 : ℝ) < X := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log X := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    exact (Real.le_log_iff_exp_le hXpos).mpr (le_trans h1.le hX)
  have hlogXnn : (0 : ℝ) ≤ Real.log X := by linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  set S := ((primeWindow X Y).filter Nat.Prime).filter
      (fun p : ℕ => (p : ℝ) + (m : ℝ) ^ 2 ≠ (n : ℝ)) with hSdef
  have ht0 : ∀ p ∈ S, ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) ≠ 0 := by
    intro p hp
    have hpne := (Finset.mem_filter.mp hp).2
    intro hz
    have h1 : (p : ℤ) + ((m ^ 2 : ℕ) : ℤ) = (n : ℤ) := by omega
    have h2 : ((p : ℝ) + ((m ^ 2 : ℕ) : ℝ)) = (n : ℝ) := by exact_mod_cast h1
    have h3 : ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by push_cast; ring
    rw [h3] at h2
    exact hpne h2
  have hk : (S.card : ℝ) ≤ 2 * X := by
    have h1 : S.card ≤ (primeWindow X Y).card :=
      le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (Finset.card_filter_le _ _)
    have h2 : (primeWindow X Y).card ≤ ⌊X⌋₊ + 1 := by
      rw [primeWindow]
      exact le_trans (Finset.card_filter_le _ _) (Finset.card_range _).le
    have h3 : ((⌊X⌋₊ : ℝ)) ≤ X := Nat.floor_le hXpos.le
    calc (S.card : ℝ) ≤ ((⌊X⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
      _ ≤ 2 * X := by push_cast; linarith
  rcases Nat.eq_zero_or_pos S.card with h0 | hkpos
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
    simp [hS0, hlogXnn]
  have hharm : ∑ j ∈ Finset.Icc 1 S.card, (1 / (j : ℝ)) ≤ 1 + Real.log S.card := by
    have hharm := harmonic_le_one_add_log S.card
    rw [harmonic_eq_sum_Icc] at hharm
    push_cast at hharm
    calc ∑ j ∈ Finset.Icc 1 S.card, (1 / (j : ℝ))
        = ∑ j ∈ Finset.Icc 1 S.card, (j : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun j _ => (one_div _)
      _ ≤ 1 + Real.log S.card := hharm
  calc ∑ p ∈ S, min (2 * P / (q * H))
          (1 / (Real.pi * ((|(p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)| : ℤ) : ℝ)))
      ≤ ∑ p ∈ S, 1 / (Real.pi * ((|(p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)| : ℤ) : ℝ)) := by
        apply Finset.sum_le_sum
        intro p _
        exact min_le_right _ _
    _ ≤ (2 / Real.pi) * ∑ j ∈ Finset.Icc 1 S.card, (1 / (j : ℝ)) :=
        sum_inv_abs_le_z4n7w ht0
    _ ≤ (2 / Real.pi) * (1 + Real.log S.card) := by
        apply mul_le_mul_of_nonneg_left hharm
        positivity
    _ ≤ 8 * Real.log X := by
        have hlogS : Real.log S.card ≤ Real.log (2 * X) := by
          apply Real.log_le_log (by positivity) hk
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)] at hlogS
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hlog12 : Real.log S.card ≤ 1 + Real.log X := by linarith [hlog2]
        have hXNN : (0 : ℝ) ≤ Real.log X := hlogXnn
        have h3 : (3 : ℝ) * Real.log X ≤ Real.pi * Real.log X :=
          mul_le_mul_of_nonneg_right hpi3.le hXNN
        have hstep1 : (2 / Real.pi) * (1 + Real.log S.card) ≤ (2 / Real.pi) * (2 + Real.log X) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [hlog12]
        have hstep2 : (2 / Real.pi) * (2 + Real.log X) ≤ 8 * Real.log X := by
          have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
          rw [div_mul_eq_mul_div, div_le_iff₀ hpi_pos]
          nlinarith [hlog1, h3, hXNN]
        linarith [hstep1, hstep2]

/-- Helper. Gauss factor bound, step six of the one-root band estimate. The
quadratic Gauss factor is a sum of unit-modulus terms, so its quotient by the
Euler totient has norm at most one. -/
private theorem leaf_gauss_totient_norm_le_one_z4n7w (v : ℕ × ℕ) (hv : 1 ≤ v.1) :
    ‖U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)‖ ≤ 1 := by
  have hcard : ((Finset.range v.1).filter (fun x => Nat.Coprime x v.1)).card
      = Nat.totient v.1 := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right fun _ => Nat.coprime_comm
  have hnorm1 : ∀ y : ℝ, ‖U1534.ee y‖ = 1 := by
    intro y
    unfold U1534.ee
    have hI : (2 * Real.pi * Complex.I * (y : ℂ)) = ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hI, Complex.norm_exp_ofReal_mul_I]
  have hgn : ‖U1534.gaussS v.1 v.2‖ ≤ (Nat.totient v.1 : ℝ) := by
    unfold U1534.gaussS
    calc ‖∑ x ∈ (Finset.range v.1).filter (fun x => Nat.Coprime x v.1),
            U1534.ee ((v.2 * x ^ 2 : ℕ) / (v.1 : ℝ))‖
        ≤ ∑ x ∈ (Finset.range v.1).filter (fun x => Nat.Coprime x v.1),
            ‖U1534.ee ((v.2 * x ^ 2 : ℕ) / (v.1 : ℝ))‖ := norm_sum_le _ _
      _ = ∑ _x ∈ (Finset.range v.1).filter (fun x => Nat.Coprime x v.1), (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro x _
          exact hnorm1 _
      _ = (Nat.totient v.1 : ℝ) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
  have htot : 0 < Nat.totient v.1 := Nat.totient_pos.mpr (by omega)
  rw [norm_div, RCLike.norm_natCast]
  rw [div_le_one (by exact_mod_cast htot)]
  exact hgn

/-- Helper. weight bound, step seven of the one-root band estimate. On the
square window and for large X the smooth root weight is uniformly bounded by
two in absolute value. -/
private theorem leaf_f2_weight_abs_le_two_z4n7w (B ε : ℝ) (hB : 0 < B) (hεlo : 17 / 30 ≤ ε)
    (hεhi : ε ≤ 5 / 6) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      ∀ m ∈ squareWindow Y,
        |f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ)| ≤ 2 := by
  filter_upwards [eventually_ge_atTop (Real.exp (100000 * B ^ 2 + 100 + 2 ^ ((4 * B)⁻¹)))] with X hX
  show ∀ m ∈ squareWindow (windowY X ε),
      |f2Weight (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) (m : ℝ)| ≤ 2
  intro m hm
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hLbig : (100000 * B ^ 2 + 100 + 2 ^ ((4 * B)⁻¹) : ℝ) ≤ Real.log X := by
    have h := Real.log_le_log (by positivity) hX
    rw [Real.log_exp] at h
    exact h
  have hLX100 : (100 : ℝ) ≤ Real.log X := by
    have : (0 : ℝ) ≤ 100000 * B ^ 2 + 2 ^ ((4 * B)⁻¹) := by positivity
    linarith [hLbig]
  have hLXB : (2 : ℝ) ^ ((4 * B)⁻¹) ≤ Real.log X := by
    have : (0 : ℝ) ≤ 100000 * B ^ 2 + 100 := by positivity
    linarith [hLbig]
  have hLXB1 : Real.log 2 / (4 * B) ≤ Real.log (Real.log X) := by
    have h2 : (2 : ℝ) ^ ((4 * B)⁻¹) ≤ Real.log X := hLXB
    have h3 : Real.log 2 ≤ 4 * B * Real.log (Real.log X) := by
      have h4 : Real.log 2 = (4 * B) * Real.log ((2 : ℝ) ^ ((4 * B)⁻¹)) := by
        rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
        field_simp
      rw [h4]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.log_le_log (by positivity) h2
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * B)]
    exact mul_comm (4 * B) (Real.log (Real.log X)) ▸ h3
  have hLX1 : (1 : ℝ) ≤ Real.log X := by linarith
  have h2pos : (0 : ℝ) < 7 / 12 + ε / 2 := by linarith [hεlo]
  have hr13 : (13 / 15 : ℝ) ≤ 7 / 12 + ε / 2 := by linarith [hεlo]
  have hYr : windowY X ε = X ^ (7 / 12 + ε / 2) := rfl
  have hsqY : Real.sqrt (windowY X ε) = X ^ ((7 / 12 + ε / 2) / 2) := by
    rw [hYr, Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]
    congr 1
    ring
  have hlogY : Real.log (windowY X ε) = (7 / 12 + ε / 2) * Real.log X := by
    rw [hYr, Real.log_rpow hXpos]
  have hlogsqY : Real.log (Real.sqrt (windowY X ε)) = ((7 / 12 + ε / 2) / 2) * Real.log X := by
    rw [hsqY, Real.log_rpow hXpos]
  have hm_lo : Real.sqrt (windowY X ε) / 2 ≤ (m : ℝ) := (Finset.mem_filter.mp hm).2.1
  have hm_hi : (m : ℝ) < Real.sqrt (windowY X ε) := (Finset.mem_filter.mp hm).2.2
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    have hYpos : (0 : ℝ) < windowY X ε := by rw [hYr]; positivity
    have hs : (0 : ℝ) < Real.sqrt (windowY X ε) / 2 := by positivity
    linarith
  have hLlo : ((7 / 12 + ε / 2) / 2) * Real.log X - Real.log 2 ≤ Real.log (m : ℝ) := by
    have hYpos2 : (0 : ℝ) < windowY X ε := by rw [hYr]; positivity
    have hs : (0 : ℝ) < Real.sqrt (windowY X ε) / 2 := by positivity
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (windowY X ε) := Real.sqrt_pos.mpr hYpos2
    have h1 : Real.log (Real.sqrt (windowY X ε) / 2) =
        Real.log (Real.sqrt (windowY X ε)) - Real.log 2 := by
      rw [Real.log_div hsqrt_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    calc ((7 / 12 + ε / 2) / 2) * Real.log X - Real.log 2
        = Real.log (Real.sqrt (windowY X ε) / 2) := by
          rw [h1, hlogsqY]
      _ ≤ Real.log (m : ℝ) := Real.log_le_log hs hm_lo
  have hPpos : (0 : ℝ) < Real.log X ^ B :=
    Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < Real.log X) B
  have hYpos : (0 : ℝ) < windowY X ε := by rw [hYr]; positivity
  have hz0pos : (0 : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) := by
    positivity
  have hlogt_sq : (0 : ℝ) ≤ Real.sqrt (Real.log X) := Real.sqrt_nonneg _
  have hlogt_sqeq : (Real.sqrt (Real.log X)) ^ 2 = Real.log X :=
    Real.sq_sqrt (by linarith)
  have hlogt_le : Real.log (Real.log X) ≤ 2 * Real.sqrt (Real.log X) := by
    have h := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ Real.log X)
      (by norm_num : (0 : ℝ) < 1 / 2)
    have he : (Real.log X) ^ (1 / 2 : ℝ) = Real.sqrt (Real.log X) := (Real.sqrt_eq_rpow _).symm
    rw [he] at h
    linarith
  have hlogt_ge : (40 : ℝ) * B ≤ Real.sqrt (Real.log X) := by
    have h6 : (40 * B) ^ 2 ≤ Real.log X := by
      have : (0 : ℝ) ≤ 2 ^ ((4 * B)⁻¹) + 100 := by positivity
      nlinarith [hLbig, hB]
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 40 * B)]
    exact Real.sqrt_le_sqrt h6
  have h4Bsq : 4 * B * Real.sqrt (Real.log X) ≤ Real.log X / 10 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
    have h7 := mul_le_mul_of_nonneg_right hlogt_ge hlogt_sq
    rw [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ Real.log X)] at h7
    linarith
  have hlogz : Real.log (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) =
      ((7 / 12 + ε / 2) / 4) * Real.log X - 2 * B * Real.log (Real.log X) := by
    have hx4 : (0 : ℝ) < X ^ (7 / 12 + ε / 2) := by positivity
    have hlogXpos : (0 : ℝ) < Real.log X := by linarith
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [hYr, show (X ^ (7 / 12 + ε / 2)) ^ (1 / 4 : ℝ) = X ^ ((7 / 12 + ε / 2) * (1 / 4)) from by
      rw [← Real.rpow_mul hXpos.le]]
    rw [Real.log_rpow hXpos]
    rw [Real.log_zpow]
    rw [Real.log_rpow hlogXpos B]
    push_cast
    ring
  set z : ℝ := Real.log (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) with hzdef
  have hz1 : (1 : ℝ) ≤ z := by
    have h3 : (1 / 5 : ℝ) * Real.log X ≤ (7 / 12 + ε / 2) / 4 * Real.log X :=
      mul_le_mul_of_nonneg_right (by linarith [hr13]) (by linarith)
    have h2 : 2 * B * Real.log (Real.log X) ≤ Real.log X / 10 := by
      have h20 : (0 : ℝ) ≤ 2 * B := by linarith [hB]
      have h21 : 2 * B * Real.log (Real.log X) ≤ 2 * B * (2 * Real.sqrt (Real.log X)) :=
        mul_le_mul_of_nonneg_left hlogt_le h20
      have h22 : 2 * B * (2 * Real.sqrt (Real.log X)) = 4 * B * Real.sqrt (Real.log X) := by
        ring
      linarith [h4Bsq]
    rw [hlogz]
    linarith [h3, h2, hLX100]
  have h4B_log2 : Real.log 2 ≤ 4 * B * Real.log (Real.log X) := by
    have h5 := (div_le_iff₀ (by linarith [hB] : (0 : ℝ) < 4 * B)).mp hLXB1
    rw [mul_comm] at h5
    exact h5
  have h2z : 2 * z ≤ Real.log (m : ℝ) := by
    have h6 : 2 * z = (7 / 12 + ε / 2) / 2 * Real.log X - 4 * B * Real.log (Real.log X) := by
      rw [hlogz]
      ring
    linarith [hLlo, h4B_log2, h6]
  have hLge1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hr_half : (13 / 30 : ℝ) ≤ (7 / 12 + ε / 2) / 2 := by linarith [hr13]
    have h1 : (13 / 30 : ℝ) * Real.log X ≤ (7 / 12 + ε / 2) / 2 * Real.log X :=
      mul_le_mul_of_nonneg_right hr_half (by linarith)
    have h1c : (13 / 30 : ℝ) * 100 ≤ 13 / 30 * Real.log X :=
      mul_le_mul_of_nonneg_left hLX100 (by norm_num)
    linarith [hLlo, hlog2, h1, h1c]
  have hz0gt1 : (1 : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) := by
    have h2 : Real.exp z = windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) := by
      rw [hzdef, Real.exp_log hz0pos]
    have h1 : (1 : ℝ) < Real.exp z :=
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ < Real.exp z := Real.exp_lt_exp.mpr (by linarith [hz1])
    exact h2 ▸ h1
  have hz0sq : (0 : ℝ) < (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) ^ 2 :=
    pow_pos hz0pos 2
  have hz0u : (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) ^ 2 ≤ (m : ℝ) := by
    have hsq : Real.log ((windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) ^ 2)
        ≤ Real.log (m : ℝ) := by
      rw [Real.log_pow]
      push_cast
      linarith [h2z, hzdef]
    exact (Real.log_le_log_iff hz0sq hmpos).mp hsq
  rw [f2Weight_eq hz0gt1 hz0u, ← hzdef]
  have hLpos : (0 : ℝ) < Real.log (m : ℝ) := by linarith [hLge1]
  have hratio_le : (Real.log (m : ℝ) - z) / z ≤ Real.log (m : ℝ) := by
    rw [div_le_iff₀ (by linarith [hz1] : (0 : ℝ) < z)]
    have h1 : Real.log (m : ℝ) * 1 ≤ Real.log (m : ℝ) * z :=
      mul_le_mul_of_nonneg_left hz1 hLpos.le
    rw [mul_one] at h1
    linarith [h1, hz1]
  have hratio_pos : (0 : ℝ) < (Real.log (m : ℝ) - z) / z :=
    div_pos (by linarith [h2z, hz1]) (by linarith [hz1])
  have hlog_ub : Real.log ((Real.log (m : ℝ) - z) / z) ≤ 2 * Real.log (m : ℝ) - 1 := by
    have h1 : Real.log ((Real.log (m : ℝ) - z) / z) ≤ Real.log (Real.log (m : ℝ)) :=
      Real.log_le_log hratio_pos hratio_le
    have h2 : Real.log (Real.log (m : ℝ)) ≤ Real.log (m : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hLpos
    linarith
  have hlog_lb : -(2 * Real.log (m : ℝ)) - 1 ≤ Real.log ((Real.log (m : ℝ) - z) / z) := by
    have h1 : (1 : ℝ) ≤ (Real.log (m : ℝ) - z) / z := by
      rw [le_div_iff₀ (by linarith [hz1] : (0 : ℝ) < z)]
      linarith [h2z]
    have h2 : (0 : ℝ) ≤ Real.log ((Real.log (m : ℝ) - z) / z) := Real.log_nonneg h1
    linarith [hLge1]
  have hbound : |1 + Real.log ((Real.log (m : ℝ) - z) / z)| ≤ 2 * Real.log (m : ℝ) := by
    rw [abs_le]
    constructor
    · linarith [hlog_lb]
    · linarith [hlog_ub]
  rw [abs_div, abs_of_nonneg (le_of_lt hLpos), div_le_iff₀ hLpos]
  exact hbound

/-- Assembly of the one-root band size estimate from the leaves above.
The added band integral splits into the finite sum over the arc pairs, each
arc contributes a finite sum of single-character integrals, the zero-frequency
position is at most one prime, and the remaining positions are charged
against the square root of the number of arc pairs and the arc widths. The
constant 36 absorbs every factor. -/

private lemma min_two_mul_z4n7w {a b : ℝ} (ha : 0 ≤ a) :
    min a (2 * b) ≤ 2 * min a b := by
  by_cases h : a ≤ b
  · have ha2 : a ≤ 2 * b := by linarith
    rw [min_eq_left ha2, min_eq_left h]; linarith
  · have hb : b ≤ a := le_of_not_ge h
    have hmin : min a b = b := min_eq_right hb
    rw [hmin]
    exact min_le_right _ _

private theorem fourier_Ioc_bound_z4n7w (a b : ℝ) (hab : a ≤ b) (t : ℤ) (ht : t ≠ 0) :
    ‖∫ α in Set.Ioc a b, fourier t (α : AddCircle (1 : ℝ))‖ ≤
      1 / (Real.pi * |(t : ℝ)|) := by
  rw [← intervalIntegral.integral_of_le hab]
  let c : ℂ := ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I
  have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  have hc : c ≠ 0 := by
    dsimp [c]
    apply mul_ne_zero _ Complex.I_ne_zero
    exact_mod_cast (show (2 : ℝ) * Real.pi * (t : ℝ) ≠ 0 by positivity)
  have hfun : (fun α : ℝ => fourier t (α : AddCircle (1 : ℝ))) =
      fun α : ℝ => Complex.exp (c * (α : ℂ)) := by
    funext α
    rw [fourier_coe_apply]
    congr 1
    dsimp [c]
    push_cast
    ring
  rw [hfun, integral_exp_mul_complex hc]
  have hexp1 : ∀ x : ℝ, ‖Complex.exp (c * (x : ℂ))‖ = 1 := by
    intro x
    have hx : c * (x : ℂ) = ((2 * Real.pi * (t : ℝ) * x : ℝ) : ℂ) * Complex.I := by
      dsimp [c]; push_cast; ring
    rw [hx, Complex.norm_exp_ofReal_mul_I]
  have hnum : ‖Complex.exp (c * (b : ℂ)) - Complex.exp (c * (a : ℂ))‖ ≤ 2 := by
    calc _ ≤ ‖Complex.exp (c * (b : ℂ))‖ + ‖Complex.exp (c * (a : ℂ))‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [hexp1 b, hexp1 a]
      _ = 2 := by norm_num
  have hcnorm : ‖c‖ = 2 * Real.pi * |(t : ℝ)| := by
    dsimp [c]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    rw [abs_mul, abs_mul]
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    rw [h2, abs_of_pos Real.pi_pos]
    try ring
  have htabs : (0 : ℝ) < |(t : ℝ)| := abs_pos.mpr htR
  rw [norm_div]
  calc _ ≤ 2 / ‖c‖ := div_le_div_of_nonneg_right hnum (norm_nonneg c)
    _ = 2 / (2 * Real.pi * |(t : ℝ)|) := by rw [hcnorm]
    _ = 1 / (Real.pi * |(t : ℝ)|) := by
        have hpi := Real.pi_ne_zero
        field_simp [hpi, htabs.ne']
        try ring

private theorem fourier_Icc_bound_z4n7w (a b : ℝ) (hab : a ≤ b) (t : ℤ) (ht : t ≠ 0) :
    ‖∫ α in Set.Icc a b, fourier t (α : AddCircle (1 : ℝ))‖ ≤
      1 / (Real.pi * |(t : ℝ)|) := by
  rw [integral_Icc_eq_integral_Ioc]
  exact fourier_Ioc_bound_z4n7w a b hab t ht

private theorem fourier_Ico_bound_z4n7w (a b : ℝ) (hab : a ≤ b) (t : ℤ) (ht : t ≠ 0) :
    ‖∫ α in Set.Ico a b, fourier t (α : AddCircle (1 : ℝ))‖ ≤
      1 / (Real.pi * |(t : ℝ)|) := by
  rw [integral_Ico_eq_integral_Ioc]
  exact fourier_Ioc_bound_z4n7w a b hab t ht

private theorem majorArcs_subset_of_ge_z4n7w {H K P : ℝ} (hH : 0 < H) (hP : 0 < P)
    (hHK : H ≤ K) : majorArcs K P ⊆ majorArcs H P := by
  rintro α ⟨q, hq, hqP, a, hcop, hα⟩
  exact ⟨q, hq, hqP, a, hcop, hα.trans
    (inv_anti₀ (div_pos hH hP) (div_le_div_of_nonneg_right hHK hP.le))⟩

private theorem band_arc_eq_ring_z4n7w (H K P Y : ℝ) (hP1 : 1 ≤ P)
    (hH : 2 * P ^ (2 : ℕ) < H) (hHK : H < K)
    (hYK : K ≤ Y * P ^ (-2 : ℤ)) (v : ℕ × ℕ) (hv : v ∈ arcPairs P) :
    Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
      arc (H / P) v =
    Set.Ioc (0 : ℝ) 1 ∩ (arc (H / P) v \ arc (K / P) v) := by
  rcases v with ⟨q, a⟩
  have hv' : (q, a) ∈ arcPairs P := hv
  simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_range] at hv
  obtain ⟨⟨⟨hq1, hqP⟩, _⟩, haq, hcop⟩ := hv
  have hP0 : 0 < P := by linarith
  have hH0 : 0 < H := lt_of_le_of_lt (by positivity : 0 ≤ 2 * P ^ (2 : ℕ)) hH
  have hK0 : 0 < K := hH0.trans hHK
  have hqP' : (q : ℝ) ≤ P := (Nat.cast_le.mpr hqP).trans (Nat.floor_le hP0.le)
  have hsumH : P * ((H / P)⁻¹ + (H / P)⁻¹) < 1 := by
    rw [inv_div]
    have h1 : P * (P / H + P / H) = 2 * P ^ 2 / H := by field_simp; ring
    rw [h1, div_lt_one hH0]
    nlinarith [hH]
  have hsumHK : P * (P / H + P / K) < 1 := by
    have h1 : P / K ≤ P / H := by
      rw [div_le_div_iff₀ hK0 hH0]
      nlinarith [hP0, hHK]
    have h2 : P * (P / H + P / K) ≤ 2 * P ^ 2 / H := by
      have h3 : P * (P / H + P / K) ≤ P * (P / H + P / H) :=
        mul_le_mul_of_nonneg_left (by linarith) hP0.le
      calc _ ≤ P * (P / H + P / H) := h3
        _ = 2 * P ^ 2 / H := by field_simp; ring
    have h4 : 2 * P ^ 2 / H < 1 := by rw [div_lt_one hH0]; nlinarith [hH]
    linarith
  have hsmallH : (H / P)⁻¹ < 1 := by
    rw [inv_div, div_lt_one hH0]
    nlinarith [hP1, hH]
  have hsmallK : (K / P)⁻¹ < 1 := by
    rw [inv_div, div_lt_one hK0]
    have hHP : H > P := by nlinarith [hP1, hH]
    linarith
  have hsubYK : majorArcs (Y * P ^ (-2 : ℤ)) P ⊆ majorArcs K P :=
    majorArcs_subset_of_ge_z4n7w hK0 hP0 hYK
  have hArcHmem : arc (H / P) (q, a) ⊆ majorArcs H P := by
    intro α hα
    refine ⟨q, hq1, hqP', (a : ℤ), ?_, ?_⟩
    · exact Nat.isCoprime_iff_coprime.mpr hcop
    · simpa [arc] using hα
  have hPKle_local : P / K ≤ P / H := by
    rw [div_le_div_iff₀ hK0 hH0]
    nlinarith [hP0, hHK]
  have hKinter : ∀ α, α ∈ Set.Ioc (0 : ℝ) 1 → α ∈ majorArcs K P →
      (α ∈ arc (K / P) (q, a) ↔ α ∈ arc (H / P) (q, a)) := by
    intro α hI hMK
    constructor
    · intro hαv
      simp only [arc, Set.mem_ofPred_eq] at hαv ⊢
      rw [inv_div] at hαv ⊢
      exact hαv.trans hPKle_local
    · intro hαv
      have hmem := (Set.ext_iff.mp (Ioc_inter_majorArcs_eq (R0 := K) hP1 hsmallK) α).mp ⟨hI, hMK⟩
      simp only [Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨w, hw, -, hαw⟩ := hmem
      simp only [arc, Set.mem_ofPred_eq] at hαv hαw
      rw [inv_div] at hαv hαw
      have hsum : P * (P / K + P / H) < 1 := by
        have h := hsumHK
        linarith
      have hvw : w = (q, a) := arcPairs_unique hw hv' hαw hαv hsum
      subst hvw
      simpa [arc, inv_div] using hαw
  ext α
  constructor
  · intro hα
    rcases hα with ⟨⟨hI, hMem⟩, hArc⟩
    refine ⟨hI, hArc, ?_⟩
    intro hArcK
    have hMK : α ∈ majorArcs K P := by
      refine ⟨q, hq1, hqP', (a : ℤ), ?_, ?_⟩
      · exact Nat.isCoprime_iff_coprime.mpr hcop
      · simpa [arc] using hArcK
    exact hMem.2 hMK
  · intro hα
    rcases hα with ⟨hI, hArcH, hNotArcK⟩
    refine ⟨⟨hI, ?_⟩, hArcH⟩
    refine ⟨⟨hArcHmem hArcH, ?_⟩, ?_⟩
    · intro hMR
      exact hNotArcK ((hKinter α hI (hsubYK hMR)).mpr hArcH)
    · intro hMK
      exact hNotArcK ((hKinter α hI hMK).mpr hArcH)

private theorem arc_eq_Icc_z4n7w {P R : ℝ} {v : ℕ × ℕ} (_hP : 0 < P) (_hR : 0 < R)
    (hvq1 : 1 ≤ v.1) :
    arc (R / P) v = Set.Icc (((v.2 : ℝ) - P / R) / (v.1 : ℝ))
      (((v.2 : ℝ) + P / R) / (v.1 : ℝ)) := by
  have hv0 : (0 : ℝ) < (v.1 : ℝ) := by exact_mod_cast hvq1
  have hinv : (R / P)⁻¹ = P / R := by rw [inv_div]
  ext α
  simp only [arc, Set.mem_ofPred_eq, Set.mem_Icc]
  rw [hinv, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [div_le_iff₀ hv0]; linarith [h1]
    · rw [le_div_iff₀ hv0]; linarith [h2]
  · rintro ⟨h1, h2⟩
    constructor
    · have := (div_le_iff₀ hv0).mp h1; linarith [this]
    · have := (le_div_iff₀ hv0).mp h2; linarith [this]

private theorem band_arc_fourier_le_z4n7w
    (H K P Y : ℝ) (hP1 : 1 ≤ P) (hH : 2 * P ^ (2 : ℕ) < H) (hHK : H < K)
    (hYK : K ≤ Y * P ^ (-2 : ℤ)) (v : ℕ × ℕ) (hv : v ∈ arcPairs P)
    (t : ℤ) (ht : t ≠ 0) :
    ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
      arc (H / P) v,
      fourier t (α : AddCircle (1 : ℝ))‖ ≤ 2 / (Real.pi * |(t : ℝ)|) := by
  rw [band_arc_eq_ring_z4n7w H K P Y hP1 hH hHK hYK v hv]
  rcases v with ⟨q, a⟩
  simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_range] at hv
  obtain ⟨⟨⟨hq1, hqP⟩, _⟩, haq, hcop⟩ := hv
  have hP0 : 0 < P := by linarith
  have hH0 : 0 < H := lt_of_le_of_lt (by positivity : 0 ≤ 2 * P ^ (2 : ℕ)) hH
  have hK0 : 0 < K := hH0.trans hHK
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq1
  have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  have htabs : (0 : ℝ) < |(t : ℝ)| := abs_pos.mpr htR
  have hdenpos : 0 < Real.pi * |(t : ℝ)| := by positivity
  have hPhalf : P / H < 1 / 2 := by
    have hPleP2 : P ≤ P ^ 2 := by
      have h1 : P ^ 2 - P = P * (P - 1) := by ring
      have h2 : 0 ≤ P * (P - 1) := mul_nonneg hP0.le (by linarith)
      linarith
    rw [div_lt_iff₀ hH0]
    nlinarith [hH, hPleP2]
  have hPKlt : P / K < P / H := by
    rw [div_lt_div_iff₀ hK0 hH0]
    nlinarith [hP0, hHK]
  have hPKle : P / K ≤ P / H := hPKlt.le
  have hfinal_le_two : ∀ x : ℝ, x ≤ 1 / (Real.pi * |(t : ℝ)|) →
      x ≤ 2 / (Real.pi * |(t : ℝ)|) := by
    intro x hx
    have h12 : (1 : ℝ) / (Real.pi * |(t : ℝ)|) ≤ 2 / (Real.pi * |(t : ℝ)|) := by
      rw [div_le_div_iff₀ hdenpos hdenpos]
      nlinarith [hdenpos]
    linarith
  by_cases hq : q = 1
  · subst q
    have ha01 : a = 0 ∨ a = 1 := by omega
    rcases ha01 with rfl | rfl
    · have hE : Set.Ioc (0 : ℝ) 1 ∩ (arc (H / P) (1, 0) \ arc (K / P) (1, 0)) =
          Set.Ioc (P / K) (P / H) := by
        ext α
        simp only [Set.mem_inter_iff, Set.mem_sdiff, arc, Set.mem_ofPred_eq, Set.mem_Ioc,
          Nat.cast_one, Nat.cast_zero, one_mul, sub_zero, zero_sub, abs_neg]
        constructor
        · rintro ⟨⟨h0, h1⟩, hHle, hKle⟩
          have hα0 : 0 < α := h0
          rw [abs_of_pos hα0] at hHle hKle
          rw [inv_div] at hHle hKle
          refine ⟨lt_of_not_ge hKle, ?_⟩
          have h1 : P / H < 1 := by linarith [hPhalf]
          linarith
        · rintro ⟨hlo, hhi⟩
          have hα0 : 0 < α := lt_trans (by positivity : 0 < P / K) hlo
          have hα1 : α ≤ 1 := by
            have h1 : P / H < 1 := by linarith [hPhalf]
            linarith
          refine ⟨⟨hα0, hα1⟩, ?_, ?_⟩
          · rw [abs_of_pos hα0, inv_div]
            exact hhi
          · rw [abs_of_pos hα0, inv_div]
            intro hcon
            linarith
      rw [hE]
      exact hfinal_le_two _ (fourier_Ioc_bound_z4n7w (P / K) (P / H) hPKle t ht)
    · have hE : Set.Ioc (0 : ℝ) 1 ∩ (arc (H / P) (1, 1) \ arc (K / P) (1, 1)) =
          Set.Ico (1 - P / H) (1 - P / K) := by
        ext α
        simp only [Set.mem_inter_iff, Set.mem_sdiff, arc, Set.mem_ofPred_eq, Set.mem_Ico,
          Nat.cast_one, one_mul]
        constructor
        · rintro ⟨⟨h0, h1⟩, hHle, hKle⟩
          rw [inv_div] at hHle hKle
          have habs : |α - 1| = 1 - α := by
            rw [abs_of_nonpos (by linarith : α - 1 ≤ 0)]
            ring
          rw [habs] at hHle hKle
          refine ⟨by linarith, ?_⟩
          have hgt : P / K < 1 - α := lt_of_not_ge hKle
          linarith
        · rintro ⟨hlo, hhi⟩
          have hα1 : α < 1 := by
            have h1 : 0 < P / K := by positivity
            linarith
          have hα0 : 0 < α := by
            have hlo2 : 0 < 1 - P / H := by linarith [hPhalf]
            linarith
          refine ⟨⟨hα0, hα1.le⟩, ?_, ?_⟩
          · rw [abs_of_neg (by linarith : α - 1 < 0), inv_div]
            linarith
          · rw [abs_of_neg (by linarith : α - 1 < 0), inv_div]
            intro hcon
            linarith
      rw [hE]
      have hle : 1 - P / H ≤ 1 - P / K := by linarith
      exact hfinal_le_two _ (fourier_Ico_bound_z4n7w (1 - P / H) (1 - P / K) hle t ht)
  · have hq2 : 2 ≤ q := by omega
    -- arc(H/P) v lies inside Ioc 0 1
    have ha_pos : 1 ≤ a := by
      by_contra h
      have ha0 : a = 0 := by omega
      subst a
      have hg : Nat.gcd 0 q = 1 := hcop
      rw [Nat.gcd_zero_left] at hg
      omega
    have ha_lt : a ≤ q - 1 := by
      by_contra h
      have haq' : a = q := by omega
      subst a
      have hg : Nat.gcd q q = 1 := hcop
      rw [Nat.gcd_self] at hg
      omega
    have hArcHsub : arc (H / P) (q, a) ⊆ Set.Ioc (0 : ℝ) 1 := by
      intro α hα
      simp only [arc, Set.mem_ofPred_eq, Set.mem_Ioc] at hα ⊢
      rw [inv_div, abs_le] at hα
      have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
      have hPHnn : (0 : ℝ) ≤ P / H := by positivity
      constructor
      · have hqα : 0 < (q : ℝ) * α := by linarith [hα.1, hPhalf, haR]
        by_contra hcon
        push Not at hcon
        have : (q : ℝ) * α ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq0.le hcon
        linarith
      · have hale : (a : ℝ) ≤ (q : ℝ) - 1 := by
          have hqsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ q)]; norm_num
          rw [← hqsub]; exact_mod_cast ha_lt
        have hqα : (q : ℝ) * α < (q : ℝ) := by linarith [hα.2, hale, hPhalf]
        have hα1 : α < 1 := by
          by_contra hcon
          push Not at hcon
          have : (q : ℝ) ≤ (q : ℝ) * α := by
            calc (q : ℝ) = (q : ℝ) * 1 := by ring
              _ ≤ (q : ℝ) * α := mul_le_mul_of_nonneg_left hcon hq0.le
          linarith
        exact hα1.le
    have hArcKsubH : arc (K / P) (q, a) ⊆ arc (H / P) (q, a) := by
      intro α hα
      simp only [arc, Set.mem_ofPred_eq] at hα ⊢
      rw [inv_div] at hα ⊢
      exact hα.trans hPKle
    have hE : Set.Ioc (0 : ℝ) 1 ∩ (arc (H / P) (q, a) \ arc (K / P) (q, a)) =
        arc (H / P) (q, a) \ arc (K / P) (q, a) := by
      ext α
      constructor
      · intro h; exact h.2
      · intro h
        exact ⟨hArcHsub h.1, h⟩
    rw [hE]
    -- express arcH and arcK as Icc
    have hq1' : 1 ≤ q := hq1
    have hHarc : arc (H / P) (q, a) = Set.Icc (((a : ℝ) - P / H) / (q : ℝ))
        (((a : ℝ) + P / H) / (q : ℝ)) := arc_eq_Icc_z4n7w hP0 hH0 hq1'
    have hKarc : arc (K / P) (q, a) = Set.Icc (((a : ℝ) - P / K) / (q : ℝ))
        (((a : ℝ) + P / K) / (q : ℝ)) := arc_eq_Icc_z4n7w hP0 hK0 hq1'
    have hmeasK : MeasurableSet (arc (K / P) (q, a)) := measurableSet_arc_z4n7w _ _
    have hmeasH : MeasurableSet (arc (H / P) (q, a)) := measurableSet_arc_z4n7w _ _
    -- integrable on arcH
    have hfin : volume (arc (H / P) (q, a)) < ⊤ := by
      rw [hHarc]
      exact lt_of_le_of_lt (measure_mono (show
        Set.Icc (((a : ℝ) - P / H) / (q : ℝ)) (((a : ℝ) + P / H) / (q : ℝ)) ⊆
        Set.Ioc (((a : ℝ) - P / H) / (q : ℝ) - 1) (((a : ℝ) + P / H) / (q : ℝ) + 1) by
          intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩))
        measure_Ioc_lt_top
    have hint : IntegrableOn (fun α : ℝ => fourier t (α : AddCircle (1 : ℝ)))
        (arc (H / P) (q, a)) :=
      integrableOn_fourier_z4n7w _ hfin t
    have hsdiff := setIntegral_sdiff hmeasK hint hArcKsubH
    have hhs : ‖∫ α in arc (H / P) (q, a) \ arc (K / P) (q, a),
        fourier t (α : AddCircle (1 : ℝ))‖ ≤
        ‖∫ α in arc (H / P) (q, a), fourier t (α : AddCircle (1 : ℝ))‖ +
        ‖∫ α in arc (K / P) (q, a), fourier t (α : AddCircle (1 : ℝ))‖ := by
      rw [hsdiff]
      exact norm_sub_le _ _
    have hHle : ‖∫ α in arc (H / P) (q, a), fourier t (α : AddCircle (1 : ℝ))‖ ≤
        1 / (Real.pi * |(t : ℝ)|) := by
      rw [hHarc]
      apply fourier_Icc_bound_z4n7w
      · have hqR : (0 : ℝ) < (q : ℝ) := hq0
        have hPHnn : (0 : ℝ) ≤ P / H := by positivity
        apply div_le_div_of_nonneg_right _ hqR.le
        linarith
      · exact ht
    have hKle : ‖∫ α in arc (K / P) (q, a), fourier t (α : AddCircle (1 : ℝ))‖ ≤
        1 / (Real.pi * |(t : ℝ)|) := by
      rw [hKarc]
      apply fourier_Icc_bound_z4n7w
      · have hqR : (0 : ℝ) < (q : ℝ) := hq0
        have hPKnn : (0 : ℝ) ≤ P / K := by positivity
        apply div_le_div_of_nonneg_right _ hqR.le
        linarith
      · exact ht
    calc ‖∫ α in arc (H / P) (q, a) \ arc (K / P) (q, a),
          fourier t (α : AddCircle (1 : ℝ))‖
        ≤ 1 / (Real.pi * |(t : ℝ)|) + 1 / (Real.pi * |(t : ℝ)|) :=
          hhs.trans (add_le_add hHle hKle)
      _ = 2 / (Real.pi * |(t : ℝ)|) := by ring

private theorem one_root_large_geometry_z4n7w (B ε : ℝ) (hB : 0 < B)
    (hεlo : 17 / 30 ≤ ε) (hεhi : ε ≤ 5 / 6) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      4 * Real.sqrt Y * P ≤ Y * P ^ (-2 : ℤ) := by
  filter_upwards [eventually_ge_atTop (3 : ℝ),
    Eq33RouteC.log_rpow_le_eventually (3 * B) (7 / 24 + ε / 4) (1 / 4)
      (by linarith) (by norm_num)] with X hX hpow
  intro Y P
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hP : 0 < P := Real.rpow_pos_of_pos hL B
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hsq : Real.sqrt Y = X ^ (7 / 24 + ε / 4) := by
    dsimp [Y]; unfold windowY
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]
    congr 1; ring
  have hP3 : P ^ 3 = Real.log X ^ (3 * B) := by
    dsimp [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    push_cast; ring
  have hbound : 4 * P ^ 3 ≤ Real.sqrt Y := by
    rw [hP3, hsq]
    linarith
  have hP2pos : 0 < P ^ 2 := pow_pos hP 2
  rw [show P ^ (-2 : ℤ) = (P ^ 2)⁻¹ by rw [zpow_neg, zpow_ofNat]]
  rw [show Y * (P ^ 2)⁻¹ = Y / P ^ 2 by ring, le_div_iff₀ hP2pos]
  have h4 : 4 * Real.sqrt Y * P * P ^ 2 = 4 * Real.sqrt Y * P ^ 3 := by ring
  rw [h4]
  calc 4 * Real.sqrt Y * P ^ 3 = Real.sqrt Y * (4 * P ^ 3) := by ring
    _ ≤ Real.sqrt Y * Real.sqrt Y := mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg Y)
    _ = Y := Real.mul_self_sqrt hY.le

/-- LEAF: MEDIUM. Pages 4 and 5, major arc intervals and the square model.
The sinc kernel of each interval gives a harmonic sum over the prime
positions for a single root. Sum this bound over the arc pairs. -/
theorem leaf_one_root_band_size (B ε : ℝ) (hB : 0 < B)
    (hεlo : 17 / 30 ≤ ε) (hεhi : ε ≤ 5 / 6) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      let K := 4 * Real.sqrt Y * P
      ∀ H : ℝ, 2 * P ^ (2 : ℕ) < H → H < K →
        ∀ n ∈ intervalNumbers X H, ∀ m ∈ squareWindow Y,
          ‖rootBandCoefficient X Y H K P n m‖ ≤ D * P ^ (2 : ℕ) * Real.log X := by
  refine ⟨68, by norm_num, ?_⟩
  filter_upwards [leaf_band_prime_harmonic_z4n7w B ε hB hεlo hεhi,
    leaf_f2_weight_abs_le_two_z4n7w B ε hB hεlo hεhi,
    one_root_large_geometry_z4n7w B ε hB hεlo hεhi,
    eventually_ge_atTop (3 : ℝ)] with X hharm hf2 hgeom hX3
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
    band_arc_inter_subset_Ioc_z4n7w H K P Y v
  have hfin (v : ℕ × ℕ) :
      volume (Set.Ioc (0 : ℝ) 1 ∩
        ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
        arc (H / P) v) < ⊤ :=
    lt_of_le_of_lt (measure_mono (hEIoc v)) measure_Ioc_lt_top
  have hEmeas (v : ℕ × ℕ) : MeasurableSet (Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
      arc (H / P) v) :=
    band_arc_measurable_z4n7w H K P Y v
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
    exact (mul_le_mul (leaf_gauss_totient_norm_le_one_z4n7w v (hv1nat v hv)) hf2m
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
    leaf_band_arc_measure_le_z4n7w X Y H K P v (hv1nat v hv) hPpos hHpos
  have hgeom' : K ≤ Y * P ^ (-2 : ℤ) := by
    simpa only [K] using hgeom
  have hI (v : ℕ × ℕ) (hv : v ∈ arcPairs P) :
      ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩
          ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
          arc (H / P) v,
          fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * primeSum X Y α *
            ((U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
              (((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) *
                fourier ((m ^ 2 : ℕ) : ℤ) ((α - v.2 / v.1 : ℝ) : AddCircle (1 : ℝ))))‖
        ≤ 4 * P / ((v.1 : ℝ) * H) + 32 * Real.log X := by
    rw [leaf_root_band_prime_expansion_z4n7w]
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
      _ ≤ 2 * ((2 * P / ((v.1 : ℝ) * H)) + 16 * Real.log X) := by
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
          · calc ∑ p ∈ ((primeWindow X Y).filter Nat.Prime).filter
                  (fun p : ℕ => (p : ℝ) + (m : ℝ) ^ 2 ≠ (n : ℝ)),
                  ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩
                      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
                      arc (H / P) v,
                    fourier ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ))‖
                ≤ ∑ p ∈ ((primeWindow X Y).filter Nat.Prime).filter
                    (fun p : ℕ => (p : ℝ) + (m : ℝ) ^ 2 ≠ (n : ℝ)),
                    min (2 * P / ((v.1 : ℝ) * H))
                      (2 / (Real.pi * ((|(p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)| : ℤ) : ℝ))) := by
                  apply Finset.sum_le_sum
                  intro p hp
                  have hpne : (p : ℝ) + (m : ℝ) ^ 2 ≠ (n : ℝ) := (Finset.mem_filter.mp hp).2
                  have ht0 : ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) ≠ 0 := by
                    intro hz
                    have h1 : ((p : ℤ) + ((m ^ 2 : ℕ) : ℤ)) = (n : ℤ) := by omega
                    have h2 : ((p : ℝ) + ((m ^ 2 : ℕ) : ℝ)) = (n : ℝ) := by exact_mod_cast h1
                    have h3 : ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by push_cast; ring
                    rw [h3] at h2
                    exact hpne h2
                  have hJle := band_arc_fourier_le_z4n7w H K P Y hP1 hHlo hHK hgeom' v hv
                    ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)) ht0
                  rw [← Int.cast_abs] at hJle
                  exact le_min ((hJvol v p).trans (hEreal v hv)) hJle
              _ ≤ ∑ p ∈ ((primeWindow X Y).filter Nat.Prime).filter
                    (fun p : ℕ => (p : ℝ) + (m : ℝ) ^ 2 ≠ (n : ℝ)),
                    2 * min (2 * P / ((v.1 : ℝ) * H))
                      (1 / (Real.pi * ((|(p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)| : ℤ) : ℝ))) := by
                  apply Finset.sum_le_sum
                  intro p hp
                  rw [show (2 : ℝ) / (Real.pi * ((|(p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)| : ℤ) : ℝ)) =
                    2 * (1 / (Real.pi * ((|(p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)| : ℤ) : ℝ))) by ring]
                  exact min_two_mul_z4n7w (by positivity)
              _ = 2 * ∑ p ∈ ((primeWindow X Y).filter Nat.Prime).filter
                    (fun p : ℕ => (p : ℝ) + (m : ℝ) ^ 2 ≠ (n : ℝ)),
                    min (2 * P / ((v.1 : ℝ) * H))
                      (1 / (Real.pi * ((|(p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)| : ℤ) : ℝ))) := by
                  rw [Finset.mul_sum]
              _ ≤ 2 * (8 * Real.log X) := by
                  apply mul_le_mul_of_nonneg_left _ (by norm_num)
                  exact hharm H hHpos n hn m hm v.1 (hv1nat v hv)
              _ = 16 * Real.log X := by ring
      _ = 4 * P / ((v.1 : ℝ) * H) + 32 * Real.log X := by ring
  calc ‖rootBandCoefficient X Y H K P n m‖
      ≤ ∑ v ∈ arcPairs P, (4 * P / ((v.1 : ℝ) * H) + 32 * Real.log X) := by
        rw [leaf_root_band_arc_split_z4n7w]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv => hI v hv)
    _ = 4 * P / H * ∑ v ∈ arcPairs P, (1 / (v.1 : ℝ)) +
          32 * Real.log X * (arcPairs P).card := by
        rw [Finset.sum_add_distrib]
        congr 1
        · calc ∑ v ∈ arcPairs P, (4 * P / ((v.1 : ℝ) * H))
              = ∑ v ∈ arcPairs P, (4 * P / H) * (1 / (v.1 : ℝ)) :=
                Finset.sum_congr rfl fun v _ => by ring
            _ = 4 * P / H * ∑ v ∈ arcPairs P, (1 / (v.1 : ℝ)) :=
                (Finset.mul_sum _ _ _).symm
        · rw [Finset.sum_const, nsmul_eq_mul]
          ring
    _ ≤ 4 * P / H * (2 * P) + 32 * Real.log X * (2 * P ^ (2 : ℕ)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (arcPairs_inv_fst_sum_le_z4n7w P hP1)
            (div_nonneg (by linarith) hHpos.le)
        · exact mul_le_mul_of_nonneg_left (arcPairs_card_le_z4n7w P hP1)
            (mul_nonneg (by norm_num) hlogpos.le)
    _ ≤ 4 + 64 * P ^ (2 : ℕ) * Real.log X := by
        have h1 : 4 * P / H * (2 * P) ≤ 4 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hHpos]
          have h3 : 4 * P * (2 * P) = 8 * P ^ (2 : ℕ) := by ring
          rw [h3]
          nlinarith [hHlo]
        have h2 : (32 : ℝ) * Real.log X * (2 * P ^ (2 : ℕ)) =
            64 * P ^ (2 : ℕ) * Real.log X := by ring
        rw [h2]
        linarith
    _ ≤ 68 * P ^ (2 : ℕ) * Real.log X := by
        have hlogP : (1 : ℝ) ≤ P ^ (2 : ℕ) * Real.log X := by
          nlinarith [hP2, hL]
        nlinarith [pow_nonneg hPpos.le (2 : ℕ)]

/-- LEAF: EASY. Pages 2 and 7, display 5 and the coefficient window.
The nearby root pair count and the single-root envelope fit the budget
for all sufficiently large X by power domination of logarithms. -/
theorem leaf_close_root_log_budget (A B ε D : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      ∀ H : ℝ, 1 ≤ H →
        ((intervalNumbers X H).card : ℝ) * ((squareWindow Y).card : ℝ) *
          (2 * (⌊Y ^ (1 / 4 : ℝ)⌋₊ : ℝ) + 1) *
          (D * P ^ (2 : ℕ) * Real.log X) ^ 2 ≤
          (12 * D ^ 2) * H * Y / Real.log X ^ (3 * A) := by
  have hpow := (isLittleO_log_rpow_rpow_atTop (4 * B + 2 + 3 * A)
    (by norm_num : (0 : ℝ) < 7 / 48)).bound one_pos
  filter_upwards [hpow, eventually_ge_atTop (3 : ℝ)] with X hpow hX
  intro Y P H hH
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by linarith : 0 ≤ 7 / 12 + ε / 2)
  have hYpos : 0 < Y := by linarith
  let r := Y ^ (1 / 4 : ℝ)
  have hr1 : 1 ≤ r := Real.one_le_rpow hY1 (by norm_num)
  have hrpos : 0 < r := by linarith
  have hsqrt1 : 1 ≤ Real.sqrt Y := Real.one_le_sqrt.mpr hY1
  have hcN : ((intervalNumbers X H).card : ℝ) ≤ 2 * H := by
    rw [Task556b.intervalNumbers_eq_Ioc hXpos.le]
    exact Task506aTask271a.interval_card_le hXpos.le hH
  have hcS : ((squareWindow Y).card : ℝ) ≤ 2 * Real.sqrt Y := by
    linarith only [Eq33RouteC.squareWindow_card_le Y, hsqrt1]
  have hd : 2 * (⌊r⌋₊ : ℝ) + 1 ≤ 3 * r := by
    linarith [Nat.floor_le hrpos.le]
  have hlog_le : Real.log X ^ (4 * B + 2 + 3 * A) ≤ r := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _), one_mul] at hpow
    apply hpow.trans
    change _ ≤ (X ^ (7 / 12 + ε / 2 : ℝ)) ^ (1 / 4 : ℝ)
    rw [← Real.rpow_mul hXpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hP4 : P ^ (4 : ℕ) = Real.log X ^ (4 * B) := by
    change (Real.log X ^ B) ^ (4 : ℕ) = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    push_cast
    ring_nf
  have hL2 : (Real.log X) ^ (2 : ℕ) = Real.log X ^ (2 : ℝ) :=
    (Real.rpow_natCast _ 2).symm
  have hprod : (D * P ^ (2 : ℕ) * Real.log X) ^ 2 * Real.log X ^ (3 * A) =
      D ^ 2 * Real.log X ^ (4 * B + 2 + 3 * A) := by
    calc
      _ = D ^ 2 * (P ^ (4 : ℕ) * (Real.log X) ^ (2 : ℕ) *
          Real.log X ^ (3 * A)) := by ring
      _ = _ := by rw [hP4, hL2, ← Real.rpow_add hL, ← Real.rpow_add hL]
  have hYsplit : Real.sqrt Y * r * r = Y := by
    rw [Real.sqrt_eq_rpow]
    change Y ^ (1 / 2 : ℝ) * Y ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) = Y
    rw [← Real.rpow_add hYpos, ← Real.rpow_add hYpos]
    norm_num
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).mpr
  calc
    _ ≤ (2 * H) * (2 * Real.sqrt Y) * (3 * r) *
        (D * P ^ (2 : ℕ) * Real.log X) ^ 2 * Real.log X ^ (3 * A) := by gcongr
    _ = 12 * D ^ 2 * H * (Real.sqrt Y * r) * Real.log X ^ (4 * B + 2 + 3 * A) := by
      calc
        _ = ((2 * H) * (2 * Real.sqrt Y) * (3 * r)) *
            ((D * P ^ (2 : ℕ) * Real.log X) ^ 2 * Real.log X ^ (3 * A)) := by ring
        _ = _ := by rw [hprod]; ring
    _ ≤ 12 * D ^ 2 * H * (Real.sqrt Y * r) * r := by gcongr
    _ = 12 * D ^ 2 * H * Y := by
      rw [mul_assoc (12 * D ^ 2 * H), hYsplit]

/-- LEAF: HARD. Pages 6 and 7, displays 24 and 28. New dispersion estimate
for the added band below the reference scale. Only the signed correlation
of roots farther apart than the fourth root of Y remains. The paper
does not give this correlation estimate on the shorter residue. -/
theorem leaf_separated_root_correlation (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      17 / 30 ≤ ε → ε ≤ 5 / 6 → ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
        ∀ᶠ X : ℝ in atTop,
          let Y := windowY X ε
          let P := Real.log X ^ B
          let K := 4 * Real.sqrt Y * P
          let D := ⌊Y ^ (1 / 4 : ℝ)⌋₊
          ∀ H : ℝ, X ^ (1 - ε) < H → H ≤ X → H ≤ Y →
            H < X ^ (7 / 18 + ε) →
            H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
            H < Y ^ (2 / 3 + η) → H < K →
            (∑ n ∈ intervalNumbers X H, ∑ m ∈ squareWindow Y,
              ∑ r ∈ squareWindow Y with ¬(m ≤ r + D ∧ r ≤ m + D),
                (rootBandCoefficient X Y H K P n m *
                  (starRingEnd ℂ) (rootBandCoefficient X Y H K P n r)).re) ≤
              C * H * Y / Real.log X ^ (3 * A) := by
  sorry

set_option maxHeartbeats 5000000 in
/-- LEAF: MEDIUM. P0088 page 6 displays 22 and 24. Narrow reference
estimate in the form used by task923. The proof follows the verified
Task768e calculation and uses the standalone square model helpers.
This keeps the reference independent of the term B character estimates. -/
theorem leaf_narrow_reference (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hεhi : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
      4 * Real.sqrt (windowY X ε) * Real.log X ^ B ≤ H →
      ∀ n : ℕ, ‖termC X (windowY X ε) H (Real.log X ^ B) n‖ ≤
        C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  classical
  have trivial_square_bound :
      ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∃ C X0 : ℝ, 0 < C ∧
        ∀ X : ℝ, X0 ≤ X → ∀ β : ℝ,
          ‖T2 (windowY X ε) (Real.log X ^ B) β‖ ≤ C * Real.sqrt (windowY X ε) := by
    intro B hB ε hε hε'
    set M := max (Real.exp (1 / B)) (max ((55 * B) ^ 2) 100) with hMdef
    have hM100 : 100 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    have hM4 : 4 ≤ M := by linarith
    refine ⟨4, Real.exp M, by norm_num, ?_⟩
    intro X hX β
    have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
    set L := Real.log X with hL
    have hLM : M ≤ L := by rw [← Real.log_exp M]; exact Real.log_le_log (Real.exp_pos _) hX
    have hL4 : 4 ≤ L := le_trans hM4 hLM
    have hLB : (55 * B) ^ 2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLM
    have hLe : Real.exp (1 / B) ≤ L := le_trans (le_max_left _ _) hLM
    have hLpos : 0 < L := by linarith
    set ℓ := Real.log L with hℓ
    have hℓB : 1 / B ≤ ℓ := by
      rw [← Real.log_exp (1 / B)]; exact Real.log_le_log (Real.exp_pos _) hLe
    have hBℓ : 1 ≤ B * ℓ := by
      rw [div_le_iff₀ hB] at hℓB; linarith
    have hℓpos : 0 < ℓ := by
      by_contra h; push Not at h; nlinarith
    have hsqL : 55 * B ≤ Real.sqrt L := by
      have := Real.sqrt_le_sqrt hLB
      rwa [Real.sqrt_sq (by positivity)] at this
    have hℓsq : ℓ ≤ 2 * Real.sqrt L := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hLpos)
      rw [Real.log_sqrt hLpos.le] at h1; linarith
    have hsqsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
    have hkey : 2 * B * ℓ ≤ 7 * L / 96 := by
      have h1 := mul_le_mul_of_nonneg_left hℓsq (by positivity : (0:ℝ) ≤ 2 * B)
      have h2 := mul_le_mul_of_nonneg_right hsqL (Real.sqrt_nonneg L)
      nlinarith
    set e := 7 / 12 + ε / 2 with he
    have he7 : 7 / 12 ≤ e := by linarith
    have hYdef : windowY X ε = X ^ e := rfl
    set Y := windowY X ε with hY
    have hYpos : 0 < Y := by rw [hYdef]; exact Real.rpow_pos_of_pos hXpos _
    have hlogY : Real.log Y = e * L := by rw [hYdef]; exact Real.log_rpow hXpos e
    set P := L ^ B with hP
    have hPpos : 0 < P := Real.rpow_pos_of_pos hLpos _
    have hlogP : Real.log P = B * ℓ := Real.log_rpow hLpos B
    set z0 := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) with hz0
    have hz0pos : 0 < z0 := by positivity
    have hlz : Real.log z0 = e * L / 4 - 2 * (B * ℓ) := by
      rw [hz0, Real.log_mul (by positivity) (by positivity), Real.log_rpow hYpos,
        Real.log_zpow, hlogY, hlogP]
      push_cast; ring
    have hlz8 : e * L / 8 ≤ Real.log z0 := by
      rw [hlz]; nlinarith [mul_le_mul_of_nonneg_right he7 hLpos.le]
    have hlz96 : 7 * L / 96 ≤ Real.log z0 := by
      nlinarith [mul_le_mul_of_nonneg_right he7 hLpos.le]
    have hlzpos : 0 < Real.log z0 := by linarith
    have hz1 : 1 < z0 := (Real.log_pos_iff hz0pos.le).mp hlzpos
    have hu : L ^ (-1 : ℝ) = L⁻¹ := Real.rpow_neg_one L
    have hsY : Real.log (Real.sqrt Y) = e * L / 2 := by
      rw [Real.log_sqrt hYpos.le, hlogY]
    have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
    have hL100 : 100 ≤ L := hM100.trans hLM
    have per : ∀ m ∈ squareWindow Y, |f2Weight z0 (m : ℝ)| ≤ 2 := by
      intro v hv
      obtain ⟨_, hm2lo, hm2hi⟩ := Finset.mem_filter.mp hv
      set m : ℝ := (v : ℝ) with hm
      have hsYpos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hYpos
      have hmpos : 0 < m := by linarith
      have hlmlo : e * L / 2 - Real.log 2 ≤ Real.log m := by
        have := Real.log_le_log (by positivity) hm2lo
        rwa [Real.log_div hsYpos.ne' (by norm_num), hsY] at this
      have hlmhi : Real.log m < e * L / 2 := by
        have := Real.log_lt_log hmpos hm2hi
        rwa [hsY] at this
      have hlm8 : 7 * L / 24 - 1 ≤ Real.log m := by
        nlinarith [mul_le_mul_of_nonneg_right he7 hLpos.le]
      have hlm1 : 1 ≤ Real.log m := by linarith
      have hlmpos : 0 < Real.log m := by linarith
      have hsm : Real.log (Real.sqrt m) = Real.log m / 2 := Real.log_sqrt hmpos.le
      have hsmpos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmpos
      have hzle : z0 ≤ Real.sqrt m := by
        rw [← Real.log_le_log_iff hz0pos hsmpos, hsm, hlz]; linarith
      obtain ⟨hJ0, hJ1⟩ := f2_integral_bound (u := m) hz1 hzle
      have hlz1 : 1 ≤ Real.log z0 := by linarith
      have hsmLog : 0 < Real.log (Real.sqrt m) := by rw [hsm]; positivity
      have hratio : Real.log (Real.sqrt m / z0) ≤ Real.log (Real.sqrt m) := by
        rw [Real.log_div hsmpos.ne' hz0pos.ne']
        linarith
      have hJ2 : (∫ t in z0..Real.sqrt m, 1 / (t * Real.log t * Real.log (m / t))) ≤
          1 / Real.log z0 := by
        refine hJ1.trans ?_
        have hid : (1 / (Real.log z0 * Real.log (Real.sqrt m))) *
            Real.log (Real.sqrt m / z0) =
            Real.log (Real.sqrt m / z0) / (Real.log z0 * Real.log (Real.sqrt m)) := by ring
        rw [hid, div_le_div_iff₀ (mul_pos hlzpos hsmLog) hlzpos]
        nlinarith only [mul_le_mul_of_nonneg_right hratio hlzpos.le]
      have hmInv : 1 / Real.log m ≤ 1 := by
        simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hlm1
      have hzInv : 1 / Real.log z0 ≤ 1 := by
        simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hlz1
      change |1 / Real.log m + ∫ t in z0..Real.sqrt m,
        1 / (t * Real.log t * Real.log (m / t))| ≤ 2
      rw [abs_of_nonneg (add_nonneg (by positivity) hJ0)]
      linarith only [hmInv, hzInv, hJ2]
    have hcard : ((squareWindow Y).card : ℝ) ≤ Real.sqrt Y + 1 := by
      have h : (squareWindow Y).card ≤ ⌊Real.sqrt Y⌋₊ + 1 := by
        unfold squareWindow
        exact (Finset.card_filter_le _ _).trans (by simp)
      have h2 : ((⌊Real.sqrt Y⌋₊ : ℕ) : ℝ) ≤ Real.sqrt Y := Nat.floor_le (Real.sqrt_nonneg _)
      have h3 : ((squareWindow Y).card : ℝ) ≤ ((⌊Real.sqrt Y⌋₊ : ℕ) : ℝ) + 1 := by exact_mod_cast h
      linarith
    have hY1 : 1 ≤ Y := Real.one_le_rpow (by linarith [Real.add_one_le_exp M] : 1 ≤ X) (by linarith : 0 ≤ e)
    have hR1 : 1 ≤ Real.sqrt Y := Real.one_le_sqrt.mpr hY1
    change ‖T2 Y P β‖ ≤ 4 * Real.sqrt Y
    refine (trig_norm_le (squareWindow Y) _ (fun m => ((m ^ 2 : ℕ) : ℤ)) _).trans ?_
    calc
      _ ≤ ∑ _m ∈ squareWindow Y, (2 : ℝ) := Finset.sum_le_sum fun m hm => by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using per m hm
      _ = 2 * ((squareWindow Y).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 4 * Real.sqrt Y := by linarith

  set_option maxHeartbeats 4000000 in
  have narrow_square_decay :
      ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∃ C X0 : ℝ, 0 < C ∧
        ∀ X : ℝ, X0 ≤ X → ∀ β : ℝ, 0 < |β| →
          |β| ≤ 1 / (4 * Real.sqrt (windowY X ε)) →
          ‖T2 (windowY X ε) (Real.log X ^ B) β‖ ≤
            C / (Real.sqrt (windowY X ε) * |β|) := by
    intro B hB ε hε hε'
    refine ⟨32, Real.exp (max ((400 * (B + 1)) ^ 2) (Real.exp (Real.log 2 / B))),
      by norm_num, ?_⟩
    intro X hX β hβ hβd
    set L := Real.log X with hLdef
    have hX1 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
    have hM1 : (400 * (B + 1)) ^ 2 ≤ L := by
      have h1 : Real.log (Real.exp (max ((400 * (B + 1)) ^ 2) (Real.exp (Real.log 2 / B)))) ≤
          Real.log X := Real.log_le_log (Real.exp_pos _) hX
      rw [Real.log_exp, ← hLdef] at h1
      exact le_trans (le_max_left _ _) h1
    have hM2 : Real.exp (Real.log 2 / B) ≤ L := by
      have h1 : Real.log (Real.exp (max ((400 * (B + 1)) ^ 2) (Real.exp (Real.log 2 / B)))) ≤
          Real.log X := Real.log_le_log (Real.exp_pos _) hX
      rw [Real.log_exp, ← hLdef] at h1
      exact le_trans (le_max_right _ _) h1
    have hB1 : (0:ℝ) < B + 1 := by linarith
    have hL1 : 1 ≤ L := by nlinarith
    have hL400 : 400 * (B + 1) ≤ Real.sqrt L := by
      rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ 400 * (B + 1))]
      exact Real.sqrt_le_sqrt hM1
    have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
    set ℓ := Real.log L with hℓdef
    have hℓ0 : 0 ≤ ℓ := by
      rw [hℓdef]
      exact Real.log_nonneg hL1
    have hℓ2 : ℓ ≤ 2 * Real.sqrt L := by
      have h1 := Real.log_le_sub_one_of_pos hsqL
      rw [Real.log_sqrt (by linarith)] at h1
      rw [hℓdef]
      linarith
    have hBℓ : Real.log 2 ≤ B * ℓ := by
      have h := Real.log_le_log (Real.exp_pos _) hM2
      rw [Real.log_exp, div_le_iff₀ hB, ← hℓdef] at h
      simpa only [mul_comm] using h
    set ex := 7 / 12 + ε / 2 with hexdef
    have hex7 : 7 / 12 ≤ ex := by rw [hexdef]; linarith
    have hexpos : 0 < ex := by rw [hexdef]; linarith
    set Y := X ^ ex with hYdef
    have hYdef' : windowY X ε = Y := rfl
    have hYpos : 0 < Y := Real.rpow_pos_of_pos hX1 ex
    have hlogY : Real.log Y = ex * L := by
      rw [hYdef, Real.log_rpow hX1, ← hLdef]
    have hsqY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hYpos
    have hlog2le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      linarith
    have hY2 : 2 ≤ Real.sqrt Y := by
      rw [← Real.log_le_log_iff (by norm_num : (0:ℝ) < 2) hsqY, Real.log_sqrt hYpos.le, hlogY]
      nlinarith [hM1, hex7, hlog2le]
    set P := L ^ B with hPdef
    have hPpos : 0 < P := Real.rpow_pos_of_pos (by linarith) B
    have hlogP : Real.log P = B * ℓ := by
      rw [hPdef, Real.log_rpow (by linarith), ← hℓdef]
    have hP2 : 2 ≤ P := by
      rw [← Real.log_le_log_iff (by norm_num : (0:ℝ) < 2) hPpos, hlogP]
      linarith
    set z0 := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) with hz0def
    have hz0pos : 0 < z0 := by
      rw [hz0def]
      exact mul_pos (Real.rpow_pos_of_pos hYpos _) (zpow_pos hPpos _)
    have hlogz0 : Real.log z0 = ex * L / 4 - 2 * (B * ℓ) := by
      rw [hz0def, Real.log_mul (Real.rpow_pos_of_pos hYpos _).ne' (zpow_pos hPpos _).ne',
        Real.log_rpow hYpos, Real.log_zpow, hlogY, hlogP]
      push_cast
      ring
    have hz0diff : 2 * (B * ℓ) ≤ ex * L / 40 := by
      have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
      have h4 : 160 * B ≤ ex * Real.sqrt L := by nlinarith [hL400, hex7, hB.le]
      have h5 : (160 * B) * Real.sqrt L ≤ ex * L := by
        have h6 : (160 * B) * Real.sqrt L ≤ ex * (Real.sqrt L * Real.sqrt L) := by
          calc (160 * B) * Real.sqrt L ≤ (ex * Real.sqrt L) * Real.sqrt L :=
                mul_le_mul_of_nonneg_right h4 hsqL.le
            _ = ex * (Real.sqrt L * Real.sqrt L) := by ring
        nlinarith [h6, hsq]
      have h6 : 2 * (B * ℓ) ≤ 4 * B * Real.sqrt L := by nlinarith [hℓ2, hB.le]
      have h7 : 4 * B * Real.sqrt L ≤ ex * L / 40 := by nlinarith [h5]
      linarith
    have hlogz0_ge : 1 ≤ Real.log z0 := by
      rw [hlogz0]
      nlinarith [hz0diff, hM1, hex7]
    have hz0gt1 : 1 < z0 := (Real.log_pos_iff hz0pos.le).mp (by linarith)
    have hlogz0pos : 0 < Real.log z0 := Real.log_pos hz0gt1

    set L0 := ⌈Real.sqrt Y / 2⌉₊ with hL0def
    set U0 := ⌈Real.sqrt Y⌉₊ with hU0def
    set N := U0 - L0 with hNdef
    have hL0le : Real.sqrt Y / 2 ≤ (L0 : ℝ) := Nat.le_ceil _
    have hU0le : Real.sqrt Y ≤ (U0 : ℝ) := Nat.le_ceil _
    have hU0ub : (U0 : ℝ) < Real.sqrt Y + 1 := Nat.ceil_lt_add_one (by positivity)
    have hL0U0 : L0 ≤ U0 := Nat.ceil_mono (by linarith)
    have hNL0 : L0 + N = U0 := by
      rw [hNdef]
      exact Nat.add_sub_cancel' hL0U0
    have hNpos : 1 ≤ N := by
      have hlt : L0 < U0 := by
        by_contra hcon
        have hle : U0 ≤ L0 := Nat.le_of_not_lt hcon
        have heq : L0 = U0 := le_antisymm hL0U0 hle
        have h1 : (L0 : ℝ) < Real.sqrt Y / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2 : Real.sqrt Y ≤ (L0 : ℝ) := by rw [heq]; exact hU0le
        linarith
      omega
    have hL0ge1 : (1:ℝ) ≤ (L0 : ℝ) := by linarith
    have hmU : ∀ j < N, ((L0 + j : ℕ) : ℝ) ≤ (U0 : ℝ) - 1 := by
      intro j hj
      have h1 : L0 + j ≤ U0 - 1 := by omega
      have h2 : ((L0 + j : ℕ) : ℝ) ≤ ((U0 - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((U0 - 1 : ℕ) : ℝ) = (U0 : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ U0)]
        norm_num
      linarith
    have hm_ge : ∀ j < N, Real.sqrt Y / 2 ≤ ((L0 + j : ℕ) : ℝ) := by
      intro j hj
      have h2 : (L0 : ℝ) ≤ ((L0 + j : ℕ) : ℝ) := by push_cast; linarith
      linarith
    have hm_cast_pos : ∀ m : ℕ, L0 ≤ m → (0:ℝ) < (m : ℝ) := by
      intro m hm
      have h3 : (L0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    set w : ℕ → ℝ := fun j => f2Weight z0 ((L0 + j : ℕ) : ℝ) with hwdef
    have hmpos : ∀ m : ℕ, L0 ≤ m → 2 * Real.log z0 ≤ Real.log (m : ℝ) := by
      intro m hm
      have h2 : Real.log (Real.sqrt Y / 2) ≤ Real.log (m : ℝ) := by
        apply Real.log_le_log (by positivity)
        have h3 : (L0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have h4 : Real.log (Real.sqrt Y / 2) = ex * L / 2 - Real.log 2 := by
        rw [Real.log_div hsqY.ne' (by norm_num), Real.log_sqrt hYpos.le, hlogY]
      have h5 : 2 * Real.log z0 = ex * L / 2 - 4 * (B * ℓ) := by
        rw [hlogz0]; ring
      have h6 : Real.log 2 ≤ 4 * (B * ℓ) := by
        have h7 : 0 ≤ B * ℓ := mul_nonneg hB.le hℓ0
        linarith
      linarith
    have hz0le : ∀ m : ℕ, L0 ≤ m → z0 ^ 2 ≤ (m : ℝ) := by
      intro m hm
      have h1 : Real.log (z0 ^ 2) = 2 * Real.log z0 := by
        rw [Real.log_pow]; norm_num
      rw [← Real.log_le_log_iff (by positivity : (0:ℝ) < z0 ^ 2) (hm_cast_pos m hm), h1]
      exact hmpos m hm
    have hlogup : ∀ m : ℕ, L0 ≤ m → (m : ℝ) ≤ (U0 : ℝ) →
        Real.log (m : ℝ) ≤ 5 / 2 * Real.log z0 := by
      intro m hm hle
      have h1 : Real.log (m : ℝ) ≤ Real.log (U0 : ℝ) := Real.log_le_log (hm_cast_pos m hm) hle
      have h2 : Real.log (U0 : ℝ) ≤ Real.log (2 * Real.sqrt Y) := by
        apply Real.log_le_log (by positivity)
        have h4 : (U0 : ℝ) < Real.sqrt Y + 1 := Nat.ceil_lt_add_one (by positivity)
        linarith
      have h3 : Real.log (2 * Real.sqrt Y) = Real.log 2 + ex * L / 2 := by
        rw [Real.log_mul (by norm_num) hsqY.ne', Real.log_sqrt hYpos.le, hlogY]
      have h5 : 5 * (B * ℓ) ≤ ex * L / 16 := by nlinarith [hz0diff]
      have h6 : 1 ≤ ex * L / 16 := by nlinarith [hM1, hex7]
      nlinarith [h1, h2, h3, hlog2le, h5, h6]
    have hw_nonneg : ∀ j, 0 ≤ w j := by
      intro j
      simp only [hwdef]
      have hm1 : L0 ≤ L0 + j := Nat.le_add_right L0 j
      rw [f2Weight_eq hz0gt1 (hz0le _ hm1)]
      have hlogm : 0 < Real.log ((L0 + j : ℕ) : ℝ) := by
        have h := hmpos _ hm1
        linarith
      have hnum : 0 < 1 + Real.log ((Real.log ((L0 + j : ℕ) : ℝ) - Real.log z0) / Real.log z0) := by
        have hr : 1 ≤ (Real.log ((L0 + j : ℕ) : ℝ) - Real.log z0) / Real.log z0 := by
          rw [le_div_iff₀ hlogz0pos]
          linarith [hmpos _ hm1]
        have h2 := Real.log_nonneg hr
        linarith
      exact div_nonneg hnum.le hlogm.le
    have hw_mono : ∀ j, j < N → w j ≤ w (j + 1) := by
      intro j hj
      simp only [hwdef]
      have hz0m := hz0le (L0 + j) (Nat.le_add_right L0 j)
      have hle1 : ((L0 + j : ℕ) : ℝ) ≤ ((L0 + (j + 1) : ℕ) : ℝ) := by
        have h2 : L0 + j ≤ L0 + (j + 1) := by omega
        exact_mod_cast h2
      have hle2 : ((L0 + (j + 1) : ℕ) : ℝ) ≤ (U0 : ℝ) := by
        have h2 : L0 + (j + 1) ≤ U0 := by omega
        exact_mod_cast h2
      exact f2Weight_mono hz0gt1 hz0m hle1 (hlogup _ (by omega) hle2)
    have hw_two : w (N - 1) ≤ 2 := by
      simp only [hwdef]
      have hz0m := hz0le (L0 + (N - 1)) (Nat.le_add_right L0 (N - 1))
      have hle2 : ((L0 + (N - 1) : ℕ) : ℝ) ≤ (U0 : ℝ) := by
        have h2 : L0 + (N - 1) ≤ U0 := by omega
        exact_mod_cast h2
      rw [f2Weight_eq hz0gt1 hz0m]
      have hmup := hlogup (L0 + (N - 1)) (Nat.le_add_right L0 (N - 1)) hle2
      have hlogm : 2 ≤ Real.log ((L0 + (N - 1) : ℕ) : ℝ) := by
        have h := hmpos (L0 + (N - 1)) (Nat.le_add_right L0 (N - 1))
        linarith
      have hlogm0 : 0 < Real.log ((L0 + (N - 1) : ℕ) : ℝ) := by linarith
      have hr : Real.log ((L0 + (N - 1) : ℕ) : ℝ) - Real.log z0 ≤ Real.log z0 * (3 / 2) := by
        nlinarith [hmup]
      have hlogr : Real.log ((Real.log ((L0 + (N - 1) : ℕ) : ℝ) - Real.log z0) / Real.log z0) ≤ 1 := by
        have hpos : 0 < (Real.log ((L0 + (N - 1) : ℕ) : ℝ) - Real.log z0) / Real.log z0 := by
          apply div_pos _ hlogz0pos
          linarith [hmpos (L0 + (N - 1)) (Nat.le_add_right L0 (N - 1))]
        have hr2 : (Real.log ((L0 + (N - 1) : ℕ) : ℝ) - Real.log z0) / Real.log z0 ≤ 3 / 2 := by
          rw [div_le_iff₀ hlogz0pos]
          linarith
        have h1 := Real.log_le_sub_one_of_pos hpos
        linarith
      rw [div_le_iff₀ hlogm0]
      linarith

    have hT2 : T2 Y P β = ∑ j ∈ Finset.range N,
        (w j : ℂ) * fourier (((L0 + j) ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ)) := by
      rw [show T2 Y P β = ∑ m ∈ squareWindow Y, ((f2Weight z0 (m : ℝ) : ℝ) : ℂ) *
          fourier (((m ^ 2 : ℕ)) : ℤ) (β : AddCircle (1 : ℝ)) from by
        unfold T2
        rw [← hz0def]]
      rw [sq_window_eq_Ico, Finset.sum_Ico_eq_sum_range]
    have hβY : |β| ≤ 1 / (4 * Real.sqrt Y) := by
      rw [hYdef'] at hβd
      exact hβd

    have hθdiff : ∀ j : ℕ, (((L0 + (j + 1) : ℕ) : ℝ))^2 * |β| -
        (((L0 + j : ℕ) : ℝ))^2 * |β| = (2 * (((L0 + j : ℕ) : ℝ)) + 1) * |β| := by
      intro j
      have h2 : L0 + (j + 1) = L0 + j + 1 := by omega
      rw [h2]
      push_cast
      ring
    have hKL : ∀ k ≤ N, ‖∑ j ∈ Finset.range k,
        LeanLab.PNTPort.LargeSieve.e ((((L0 + j : ℕ) : ℝ))^2 * |β|)‖ ≤
        8 / (Real.sqrt Y * |β|) := by
      intro k hk
      refine sum_e_le_of_mono_steps (θ := fun j => (((L0 + j : ℕ) : ℝ))^2 * |β|)
        (δ := Real.sqrt Y * |β|) (by positivity) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rw [hθdiff j]
        have h1 : (0:ℝ) < 2 * (((L0 + j : ℕ) : ℝ)) + 1 := by positivity
        exact mul_pos h1 hβ
      · intro j hj
        rw [hθdiff j]
        have hjN : j < N := lt_of_lt_of_le hj hk
        have hmU := hmU j hjN
        have h2 : 2 * (((L0 + j : ℕ) : ℝ)) + 1 ≤ 2 * Real.sqrt Y + 1 := by
          nlinarith [hmU, hU0ub]
        have h3 : (2 * Real.sqrt Y + 1) * |β| ≤ 2 / 3 := by
          have h4 : (2 * Real.sqrt Y + 1) * |β| ≤
              (2 * Real.sqrt Y + 1) * (1 / (4 * Real.sqrt Y)) :=
            mul_le_mul_of_nonneg_left hβY (by positivity)
          have h5 : (2 * Real.sqrt Y + 1) * (1 / (4 * Real.sqrt Y)) ≤ 2 / 3 := by
            rw [mul_one_div, div_le_iff₀ (by positivity : (0:ℝ) < 4 * Real.sqrt Y)]
            nlinarith [hY2]
          linarith
        exact (mul_le_mul_of_nonneg_right h2 hβ.le).trans h3
      · intro j hj
        rw [hθdiff j]
        have hjN : j < N := lt_of_lt_of_le hj hk
        have h1 : Real.sqrt Y ≤ 2 * (((L0 + j : ℕ) : ℝ)) + 1 := by
          have h2 := hm_ge j hjN
          linarith
        exact mul_le_mul_of_nonneg_right h1 hβ.le
      · intro j hj
        rw [hθdiff j]
        have hjN : j < N := lt_of_lt_of_le hj hk
        have hmU := hmU j hjN
        have h2 : 2 * (((L0 + j : ℕ) : ℝ)) + 1 ≤ 4 * Real.sqrt Y := by
          nlinarith [hmU, hU0ub, hY2]
        calc (2 * (((L0 + j : ℕ) : ℝ)) + 1) * |β| ≤ (4 * Real.sqrt Y) * |β| :=
              mul_le_mul_of_nonneg_right h2 hβ.le
          _ = 4 * (Real.sqrt Y * |β|) := by ring
      · intro j hj
        rw [hθdiff j, hθdiff (j + 1)]
        have h1 : 2 * (((L0 + j : ℕ) : ℝ)) + 1 ≤ 2 * (((L0 + (j + 1) : ℕ) : ℝ)) + 1 := by
          have hidx : ((L0 + (j + 1) : ℕ) : ℝ) = ((L0 + j : ℕ) : ℝ) + 1 := by
            have h2 : L0 + (j + 1) = L0 + j + 1 := by omega
            rw [h2]
            push_cast
            ring
          rw [hidx]
          linarith
        exact mul_le_mul_of_nonneg_right h1 hβ.le

    have hterm : ∀ j, (w j : ℂ) * fourier (((L0 + j) ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ)) =
        (w j : ℂ) * LeanLab.PNTPort.LargeSieve.e ((((L0 + j : ℕ) : ℝ))^2 * β) := by
      intro j
      rw [Task556d.fourier_nat_eq_e]
      congr 1
      push_cast
      ring
    have hnorm_eq : ‖∑ j ∈ Finset.range N, (w j : ℂ) * LeanLab.PNTPort.LargeSieve.e ((((L0 + j : ℕ) : ℝ))^2 * β)‖
        = ‖∑ j ∈ Finset.range N, (w j : ℂ) * LeanLab.PNTPort.LargeSieve.e ((((L0 + j : ℕ) : ℝ))^2 * |β|)‖ := by
      have hβne : β ≠ 0 := by
        intro h0
        rw [h0] at hβ
        simp at hβ
      rcases lt_or_gt_of_ne hβne with hneg | hpos
      · have hconj : (∑ j ∈ Finset.range N, (w j : ℂ) * LeanLab.PNTPort.LargeSieve.e ((((L0 + j : ℕ) : ℝ))^2 * β))
            = (starRingEnd ℂ) (∑ j ∈ Finset.range N,
              (w j : ℂ) * LeanLab.PNTPort.LargeSieve.e ((((L0 + j : ℕ) : ℝ))^2 * |β|)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have harg : ((((L0 + j : ℕ) : ℝ))^2 * β) = -((((L0 + j : ℕ) : ℝ))^2 * |β|) := by
            rw [abs_of_neg hneg]
            ring
          rw [harg, LeanLab.PNTPort.LargeSieve.e_neg, map_mul, Complex.conj_ofReal]
        rw [hconj, RCLike.norm_conj]
      · rw [abs_of_pos hpos]
    have hAbel := norm_sum_mono_weight_le
      (f := fun j => LeanLab.PNTPort.LargeSieve.e ((((L0 + j : ℕ) : ℝ))^2 * |β|))
      (w := w) (B := 8 / (Real.sqrt Y * |β|)) (N := N) hw_nonneg hw_mono hKL
    rw [hYdef']
    change ‖T2 Y P β‖ ≤ 32 / (Real.sqrt Y * |β|)
    calc ‖T2 Y P β‖
        = ‖∑ j ∈ Finset.range N, (w j : ℂ) * LeanLab.PNTPort.LargeSieve.e ((((L0 + j : ℕ) : ℝ))^2 * β)‖ := by
          rw [hT2, Finset.sum_congr rfl fun j hj => hterm j]
      _ = ‖∑ j ∈ Finset.range N, (w j : ℂ) * LeanLab.PNTPort.LargeSieve.e ((((L0 + j : ℕ) : ℝ))^2 * |β|)‖ := hnorm_eq
      _ ≤ 2 * w (N - 1) * (8 / (Real.sqrt Y * |β|)) := hAbel
      _ ≤ 2 * 2 * (8 / (Real.sqrt Y * |β|)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith [hw_two]
      _ = 32 / (Real.sqrt Y * |β|) := by ring
  have narrow_square_bound : ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ β : ℝ, |β| ≤ 1 / (4 * Real.sqrt (windowY X ε)) →
        ‖T2 (windowY X ε) (Real.log X ^ B) β‖ ≤
          C * Real.sqrt (windowY X ε) / (1 + windowY X ε * |β|) := by
    intro B hB ε hε hε'
    obtain ⟨C1, X1, hC1, k1⟩ := trivial_square_bound B hB ε hε hε'
    obtain ⟨C2, X2, hC2, k2⟩ := narrow_square_decay B hB ε hε hε'
    refine ⟨2 * C1 + 2 * C2, max (max X1 X2) 1, by positivity, fun X hX β hβ => ?_⟩
    have hXa : X1 ≤ X := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hX
    have hXb : X2 ≤ X := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hX
    have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
    have hY1 := windowY_ge_one hX1 hε
    have hY : 0 < windowY X ε := by linarith
    have hs : 0 < Real.sqrt (windowY X ε) := Real.sqrt_pos.mpr hY
    refine split_bound hY hs.le hC1.le hC2.le (fun _ => k1 X hXa β) (fun hc => ?_)
    have hb : 0 < |β| := by
      by_contra h0
      have : |β| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg β)
      rw [this, mul_zero] at hc
      linarith
    refine (k2 X hXb β hb hβ).trans (le_of_eq ?_)
    have hsq : Real.sqrt (windowY X ε) * Real.sqrt (windowY X ε) = windowY X ε :=
      Real.mul_self_sqrt hY.le
    have hb' : 0 < windowY X ε * |β| := by linarith
    rw [div_eq_div_iff (by positivity) hb'.ne']
    linear_combination (-(C2 * |β|)) * hsq
  have narrow_square_energy (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
      (hεmax : ε ≤ 5 / 6) :
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop, ∀ H : ℝ,
        2 * (Real.log X ^ B) ^ (2 : ℕ) < H →
        Real.log X ^ B / H ≤ 1 / (4 * Real.sqrt (windowY X ε)) →
        let Y := windowY X ε
        let P := Real.log X ^ B
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P),
          ‖S2star Y H P α‖ ^ 2) ≤ C * P ^ (-(1 / 2 : ℝ)) := by
    obtain ⟨C, X0, hC, hT⟩ := narrow_square_bound B hB ε hε hεmax
    obtain ⟨Cg, hCg, hG⟩ := b24_gms
    refine ⟨2 * C ^ 2 * (Cg + 1), by positivity, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (3 : ℝ), Filter.eventually_ge_atTop X0]
      with X hX3 hX0
    intro H hH hPH
    let Y := windowY X ε
    let P := Real.log X ^ B
    have hXpos : 0 < X := by linarith
    have hlog1 := (Real.le_log_iff_exp_le hXpos).2 (Real.exp_one_lt_three.le.trans hX3)
    have hP1 : 1 ≤ P := Real.one_le_rpow hlog1 hB.le
    have hP : 0 < P := by linarith
    have hY : 0 < Y := Real.rpow_pos_of_pos hXpos _
    have hRP : 2 * P < H / P := by
      rw [lt_div_iff₀ hP]
      nlinarith
    have hT2 : ∀ β : ℝ, |β| ≤ P / H → ‖T2 Y P β‖ ≤ C * Real.sqrt Y / (1 + Y * |β|) :=
      fun β hβ => hT X hX0 β (hβ.trans hPH)

    set g : ℕ × ℕ → ℝ → ℝ := fun v => Set.indicator
      {x : ℝ | P ^ 3 / ((v.1 : ℝ) * Y) < |x - (v.2 : ℝ) / v.1|}
      (fun x => ‖U1534.gaussS v.1 v.2‖ ^ 2 / (Nat.totient v.1 : ℝ) ^ 2 * (C ^ 2 / Y) /
        (x - (v.2 : ℝ) / v.1) ^ 2) with hgdef
    have hr : ∀ v ∈ arcPairs P, 0 < P ^ 3 / ((v.1 : ℝ) * Y) := fun v hv => by
      have : (1 : ℝ) ≤ v.1 := by exact_mod_cast b24_one_le hv
      positivity
    have hgi : ∀ v ∈ arcPairs P, Integrable (g v) := fun v hv =>
      (b24_tail_int (hr v hv) _).1
    have hGi : Integrable (fun x => ∑ v ∈ arcPairs P, g v x) := integrable_finsetSum _ hgi
    have hg0 : ∀ v x, 0 ≤ g v x := fun v x =>
      Set.indicator_nonneg (fun x _ => by positivity) x
    set S : Set ℝ := Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P)
    have hSm : MeasurableSet S := measurableSet_Ioc.inter
      ((measurableSet_majorArcs H P).diff (measurableSet_majorArcs _ P))
    have hSI : S ⊆ Set.Ioc (0 : ℝ) 1 := Set.inter_subset_left
    have : IsFiniteMeasure (volume.restrict S) :=
      isFiniteMeasure_restrict.mpr ((measure_mono hSI).trans_lt measure_Ioc_lt_top).ne
    obtain ⟨m2, c2, b2⟩ := b24_S2star_props Y H P
    have hfi : IntegrableOn (fun α => ‖S2star Y H P α‖ ^ 2) S := by
      refine (MemLp.of_bound (m2.norm.pow_const 2).aestronglyMeasurable (c2 ^ 2)
        (Filter.Eventually.of_forall fun α => ?_)).integrable le_rfl
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (b2 α) 2

    have step1 : (∫ α in S, ‖S2star Y H P α‖ ^ 2) ≤ ∫ α in S, ∑ v ∈ arcPairs P, g v α :=
      setIntegral_mono_on hfi hGi.integrableOn hSm fun α hα =>
        b24_pw hY hP hC hRP hT2 α hα.2.2

    have step2 : (∫ α in S, ∑ v ∈ arcPairs P, g v α) ≤ ∫ α, ∑ v ∈ arcPairs P, g v α :=
      setIntegral_le_integral hGi
        (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun v _ => hg0 v x)

    have step3 : (∫ α, ∑ v ∈ arcPairs P, g v α) =
        2 * C ^ 2 / P ^ 3 * ∑ v ∈ arcPairs P,
          (v.1 : ℝ) * (‖U1534.gaussS v.1 v.2‖ ^ 2 / (Nat.totient v.1 : ℝ) ^ 2) := by
      rw [integral_finsetSum _ hgi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [(b24_tail_int (hr v hv) _).2]
      have hq : (0 : ℝ) < v.1 := by
        have : (1 : ℝ) ≤ v.1 := by exact_mod_cast b24_one_le hv
        linarith
      field_simp

    have step4 := b24_asb hP1 hCg.le hG
    have hP3 : P ^ (5 / 2 : ℝ) / P ^ 3 = P ^ (-(1 / 2 : ℝ)) := by
      rw [show (P ^ 3 : ℝ) = P ^ (3 : ℝ) by norm_cast, ← Real.rpow_sub hP]
      norm_num
    calc (∫ α in S, ‖S2star Y H P α‖ ^ 2)
        ≤ 2 * C ^ 2 / P ^ 3 * ∑ v ∈ arcPairs P,
          (v.1 : ℝ) * (‖U1534.gaussS v.1 v.2‖ ^ 2 / (Nat.totient v.1 : ℝ) ^ 2) :=
          step1.trans (step2.trans step3.le)
      _ ≤ 2 * C ^ 2 / P ^ 3 * ((Cg + 1) * P ^ (5 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left step4 (by positivity)
      _ = 2 * C ^ 2 * (Cg + 1) * (P ^ (5 / 2 : ℝ) / P ^ 3) := by ring
      _ = 2 * C ^ 2 * (Cg + 1) * P ^ (-(1 / 2 : ℝ)) := by rw [hP3]
  obtain ⟨D, hD, henergy⟩ := narrow_square_energy B ε hB hε hεhi
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
    (henergy.and (logPower_lt_roughCutoff B ε hε))
  refine ⟨Real.sqrt (2 * D), max S 3, Real.sqrt_pos.2 (by positivity), ?_⟩
  intro X H hX hsmall n
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  obtain ⟨henergy, hcut⟩ := hS X ((le_max_left _ _).trans hX)
  let Y := windowY X ε
  let P := Real.log X ^ B
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by positivity)
  have hYX : Y ≤ X := by
    change X ^ (7 / 12 + ε / 2 : ℝ) ≤ X
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : 7 / 12 + ε / 2 ≤ 1)
  have hlog1 : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).mpr
    (Real.exp_one_lt_three.le.trans hX3)
  have hP1 : 1 ≤ P := Real.one_le_rpow hlog1 hB.le
  have hP : 0 < P := by linarith
  have hPinv : P ^ (-2 : ℤ) ≤ 1 := by
    rw [zpow_neg]
    exact inv_le_one_of_one_le₀ (one_le_zpow₀ hP1 (by norm_num))
  have hroot : 0 < Real.sqrt Y := Real.sqrt_pos.mpr (by linarith)
  have hPsmall : P < Real.sqrt Y := calc
    _ < Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) := hcut
    _ ≤ Y ^ (1 / 4 : ℝ) := mul_le_of_le_one_right (by positivity) hPinv
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hHpos : 0 < H :=
    (show 0 < 4 * Real.sqrt Y * P by positivity).trans_le hsmall
  have hH : 2 * P ^ 2 < H := by
    nlinarith [mul_lt_mul_of_pos_right hPsmall hP, mul_pos hroot hP]
  have hwidth : P / H ≤ 1 / (4 * Real.sqrt Y) := by
    rw [div_le_div_iff₀ hHpos (by positivity), one_mul]
    linarith only [hsmall]
  exact prime_pair_integral_le (sub_nonneg.mpr hYX) hY1 Set.inter_subset_left
    (S2star Y H P) (S2star_memLp_top _ _ _) hD.le (henergy H hH hwidth) hP n

/-- Page 6 display 24 on the shorter residue. Exact sealed statement.
CONDITIONAL on leaf_one_root_band_size and leaf_separated_root_correlation. -/
theorem termC_wide_arcs_mean_square_of_root_pairs (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      17 / 30 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (∑ n ∈ intervalNumbers X H,
            ‖termC X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  refine Task923.termC_wide_of_outer_band ?_ leaf_narrow_reference A hA
  intro A hA
  obtain ⟨B0, hB0, hsep⟩ := leaf_separated_root_correlation A hA
  refine ⟨B0, hB0, ?_⟩
  intro B hB ε hεlo hεhi
  have hBp : 0 < B := hB0.trans_le hB
  have hεp : 0 < ε := by linarith
  obtain ⟨η, C, hη, hC, hsep⟩ := hsep B hB ε hεlo hεhi
  obtain ⟨D, hD, hroot⟩ := leaf_one_root_band_size B ε hBp hεlo hεhi
  refine ⟨η, 12 * D ^ 2 + C, hη, by positivity, ?_⟩
  filter_upwards [hsep, hroot, leaf_close_root_log_budget A B ε D hεp,
    Task923.residue_arcs_disjoint_eventually B ε hBp.le hεhi,
    eventually_ge_atTop (3 : ℝ)] with X hsep hroot hclose hgeom hX
  intro Y P K H hHlo hHX hHY h718 hdisc htheta hHK
  let d := ⌊Y ^ (1 / 4 : ℝ)⌋₊
  let u := D * P ^ (2 : ℕ) * Real.log X
  have hu : 0 ≤ u := mul_nonneg (mul_nonneg hD.le (sq_nonneg P)) (Real.log_nonneg (by linarith))
  have hH1 : 1 ≤ H := le_trans
    (Real.one_le_rpow (by linarith : (1 : ℝ) ≤ X) (by linarith : 0 ≤ 1 - ε))
    hHlo.le
  have hs := hsep H hHlo hHX hHY h718 hdisc htheta hHK
  have hnear := hclose H hH1
  have hb := hroot H (hgeom.2.trans_lt hHlo) hHK
  simp only [leaf_expand_root_band]
  calc
    _ ≤ ∑ n ∈ intervalNumbers X H,
        (((squareWindow Y).card : ℝ) * (2 * (d : ℝ) + 1) * u ^ 2 +
          ∑ m ∈ squareWindow Y, ∑ r ∈ squareWindow Y with ¬(m ≤ r + d ∧ r ≤ m + d),
            (rootBandCoefficient X Y H K P n m *
              (starRingEnd ℂ) (rootBandCoefficient X Y H K P n r)).re) := by
      exact Finset.sum_le_sum fun n hn => leaf_root_pairs_le _ d _ hu (hb n hn)
    _ ≤ _ := by
      have hscale : 12 * D ^ 2 * H * Y / Real.log X ^ (3 * A) +
          C * H * Y / Real.log X ^ (3 * A) =
          (12 * D ^ 2 + C) * H * Y / Real.log X ^ (3 * A) := by ring
      simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Y, P, K, d, u, mul_assoc] using
        (add_le_add hnear hs).trans_eq hscale

end LeanLab.KumchevLiu2007.Task972
