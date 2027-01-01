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

open private f2Weight_eq from LeanLab.KumchevLiu2007.SPLIT_block_outer_model_mean_square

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

private theorem fourier_add_arg_j7v2 (k : ℤ) (x y : AddCircle (1 : ℝ)) :
    fourier k (x + y) = fourier k x * fourier k y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

private theorem fourier_coe_sub_j7v2 (k : ℤ) (a b : ℝ) :
    fourier k ((a - b : ℝ) : AddCircle (1 : ℝ)) =
      fourier k (a : AddCircle (1 : ℝ)) *
        fourier k ((-(b : ℝ)) : AddCircle (1 : ℝ)) := by
  rw [show a - b = a + -b by ring, AddCircle.coe_add]
  exact fourier_add_arg_j7v2 k _ _

private theorem norm_fourier_j7v2 (k : ℤ) (α : ℝ) :
    ‖fourier k (α : AddCircle (1 : ℝ))‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

private theorem measurable_fourier_j7v2 (k : ℤ) :
    Measurable (fun α : ℝ => fourier k (α : AddCircle (1 : ℝ))) :=
  ((fourier k).continuous.comp (AddCircle.continuous_mk' 1)).measurable

private theorem primeSum_norm_le_j7v2 (X Y : ℝ) (α : ℝ) :
    ‖primeSum X Y α‖ ≤ ((primeWindow X Y).card : ℝ) := by
  unfold primeSum
  calc ‖∑ m ∈ (primeWindow X Y).filter Nat.Prime, fourier (m : ℤ) (α : AddCircle (1 : ℝ))‖
      ≤ ∑ _m ∈ (primeWindow X Y).filter Nat.Prime,
          ‖fourier ((_m : ℤ)) (α : AddCircle (1 : ℝ))‖ := norm_sum_le _ _
    _ = (((primeWindow X Y).filter Nat.Prime).card : ℝ) := by
        simp only [norm_fourier_j7v2]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ((primeWindow X Y).card : ℝ) := by
        exact_mod_cast Finset.card_filter_le (primeWindow X Y) Nat.Prime

private theorem integrableOn_fourier_j7v2 (E : Set ℝ) (hEfin : volume E < ⊤) (k : ℤ) :
    IntegrableOn (fun α : ℝ => fourier k (α : AddCircle (1 : ℝ))) E volume := by
  have hae : AEStronglyMeasurable (fun α : ℝ => fourier k (α : AddCircle (1 : ℝ)))
      (volume.restrict E) :=
    (measurable_fourier_j7v2 k).aestronglyMeasurable
  apply IntegrableOn.of_bound hEfin hae 1
  exact Eventually.of_forall fun α => (norm_fourier_j7v2 k α).le

private theorem integrableOn_fourier_mul_j7v2 (E : Set ℝ) (hEfin : volume E < ⊤)
    (k : ℤ) (c : ℂ) :
    IntegrableOn (fun α : ℝ => c * fourier k (α : AddCircle (1 : ℝ))) E volume := by
  have hae : AEStronglyMeasurable (fun α : ℝ => c * fourier k (α : AddCircle (1 : ℝ)))
      (volume.restrict E) :=
    (measurable_const.mul (measurable_fourier_j7v2 k)).aestronglyMeasurable
  apply IntegrableOn.of_bound hEfin hae ‖c‖
  exact Eventually.of_forall fun α => by
    rw [norm_mul, norm_fourier_j7v2, mul_one]

private theorem integral_fourier_mul_eq_sum_j7v2 (E : Set ℝ) (hEfin : volume E < ⊤)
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
    rw [fourier_coe_sub_j7v2]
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
    integrableOn_fourier_j7v2 E hEfin ((p : ℤ) - (n : ℤ) + ((m ^ 2 : ℕ) : ℤ)))]
  rw [Finset.mul_sum]

private theorem measurable_primeSum_j7v2 (X Y : ℝ) :
    Measurable (fun α : ℝ => primeSum X Y α) := by
  unfold primeSum
  exact Finset.measurable_sum _ (fun m _ => measurable_fourier_j7v2 _)

private theorem measurableSet_arc_j7v2 (R : ℝ) (v : ℕ × ℕ) :
    MeasurableSet (arc R v) := by
  have hc : Continuous (fun α : ℝ => |(v.1 : ℝ) * α - v.2|) := by fun_prop
  exact (isClosed_le hc continuous_const).measurableSet

private theorem measurableSet_band_j7v2 (H K P Y : ℝ) :
    MeasurableSet (Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P)) :=
  measurableSet_Ioc.inter (((measurableSet_majorArcs _ _).diff (measurableSet_majorArcs _ _)).diff
    (measurableSet_majorArcs _ _))

private theorem indicator_congr_fun_j7v2 (u : ℝ → ℂ) (s : Set ℝ) (α : ℝ) (g : ℝ → ℂ) :
    u α * Set.indicator s g α = Set.indicator s (fun β => u β * g β) α := by
  by_cases hα : α ∈ s
  · rw [Set.indicator_of_mem hα, Set.indicator_of_mem hα]
  · rw [Set.indicator_of_notMem hα, Set.indicator_of_notMem hα, mul_zero]

private theorem measurable_one_root_integrand_j7v2 (n m : ℕ) (X Y P : ℝ) (v : ℕ × ℕ) :
    Measurable (fun α : ℝ => fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * primeSum X Y α *
      ((U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        (((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) *
          fourier ((m ^ 2 : ℕ) : ℤ) ((α - v.2 / v.1 : ℝ) : AddCircle (1 : ℝ))))) := by
  apply Measurable.mul
  apply Measurable.mul
  · exact measurable_fourier_j7v2 _
  · exact measurable_primeSum_j7v2 X Y
  · apply Measurable.mul measurable_const
    apply Measurable.mul measurable_const
    exact (measurable_fourier_j7v2 _).comp (measurable_id.sub measurable_const)

private theorem sum_inv_le_harm_j7v2 {A : Finset ℕ} (hA : ∀ x ∈ A, 1 ≤ x) :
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

private theorem sum_inv_abs_le_j7v2 {S : Finset ℕ} {n : ℕ} {m : ℕ}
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
        have h1 := sum_inv_le_harm_j7v2 hV1
        have hVcard : V.card ≤ S.card := Finset.card_image_le
        calc ∑ j ∈ V, (1 / (j : ℝ)) ≤ ∑ j ∈ Finset.Icc 1 V.card, (1 / (j : ℝ)) := h1
          _ ≤ ∑ j ∈ Finset.Icc 1 S.card, (1 / (j : ℝ)) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hVcard)
              intro j _ _
              positivity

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
  have hBmeas : MeasurableSet (Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P)) :=
    measurableSet_band_j7v2 H K P Y
  have hArcMeas (v : ℕ × ℕ) : MeasurableSet (arc (H / P) v) := measurableSet_arc_j7v2 _ _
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
    exact indicator_congr_fun_j7v2 (fun β => fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * primeSum X Y β)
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
          · have hp := primeSum_norm_le_j7v2 X Y α
            have hf1 : ‖fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ))‖ = 1 := norm_fourier_j7v2 _ _
            have hfm : ‖fourier ((m ^ 2 : ℕ) : ℤ) ((α - v.2 / v.1 : ℝ) : AddCircle (1 : ℝ))‖ = 1 :=
              norm_fourier_j7v2 _ _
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
        · exact ((measurable_one_root_integrand_j7v2 n m X Y P v).indicator (hArcMeas v)).aestronglyMeasurable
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
  have hEsub : Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
      arc (H / P) v ⊆ Set.Ioc (0 : ℝ) 1 :=
    band_arc_inter_subset_Ioc H K P Y v
  have hEfin : volume (Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P) ∩
      arc (H / P) v) < ⊤ :=
    lt_of_le_of_lt (measure_mono hEsub) measure_Ioc_lt_top
  exact integral_fourier_mul_eq_sum_j7v2 _ hEfin v X Y P n m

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
        sum_inv_abs_le_j7v2 ht0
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

/-- LEAF: Gauss factor bound, step six of the one-root band estimate. The
quadratic Gauss factor is a sum of unit-modulus terms, so its quotient by the
Euler totient has norm at most one. -/
theorem leaf_gauss_totient_norm_le_one (v : ℕ × ℕ) (hv : 1 ≤ v.1) :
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
