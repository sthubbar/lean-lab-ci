/-
P0069 page 42. Certified bounds for the discarded depth five integral.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Task795DiscardedC5

namespace LeanLab.BHP1997.Task795

open Classical MeasureTheory Set Filter
open scoped ENNReal BigOperators

private theorem ordered_box_volume (n : ℕ) (a b : ℝ) :
    (n.factorial : ℝ≥0∞) *
      volume {x : Fin n → ℝ | Monotone x ∧ x ∈ Icc (fun _ => a) (fun _ => b)} =
        ENNReal.ofReal (b - a) ^ n := by
  let V := Fin n → ℝ
  let B : Set V := Icc (fun _ => a) (fun _ => b)
  let W : Set V := {x | Monotone x ∧ x ∈ B}
  let U : Set V := {x | StrictMono x ∧ x ∈ B}
  have hinj : ∀ᵐ x : V ∂volume, Function.Injective x := by
    simp only [Function.Injective, ae_all_iff]
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ _ => hij)
    · let L : V →ₗ[ℝ] ℝ := (LinearMap.proj i : V →ₗ[ℝ] ℝ) - (LinearMap.proj j : V →ₗ[ℝ] ℝ)
      have hproper : L.ker ≠ ⊤ := by
        intro ht
        have hx : Pi.single i (1 : ℝ) ∈ L.ker := by rw [ht]; simp
        simp [L, LinearMap.mem_ker, Ne.symm hij] at hx
      rw [ae_iff]
      convert Measure.addHaar_submodule (volume : Measure V) L.ker hproper using 2
      ext x
      change (¬ (x i = x j → i = j)) ↔ x ∈ L.ker
      rw [LinearMap.mem_ker]
      change (¬ (x i = x j → i = j)) ↔ x i - x j = 0
      simp [hij, sub_eq_zero]
  have hEq : volume W = volume U := by
    apply measure_congr
    filter_upwards [hinj] with x hx
    simp only [W, U, Set.mem_ofPred_eq]
    exact propext (and_congr_left' ⟨fun h => h.strictMono_of_injective hx, StrictMono.monotone⟩)
  have hU : MeasurableSet U := by
    change MeasurableSet ({x : V | StrictMono x} ∩ B)
    apply MeasurableSet.inter _ measurableSet_Icc
    change MeasurableSet {x : V | ∀ i j : Fin n, i < j → x i < x j}
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    by_cases hij : i < j
    · simpa only [hij, true_implies] using
        measurableSet_lt (measurable_pi_apply i : Measurable fun x : V => x i)
          (measurable_pi_apply j)
    · simp [hij]
  let E (p : Equiv.Perm (Fin n)) : V ≃ᵐ V :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) p).symm
  let A (p : Equiv.Perm (Fin n)) : Set V := E p ⁻¹' U
  have hp (p : Equiv.Perm (Fin n)) (x : V) (i : Fin n) : E p x i = x (p i) := by rfl
  have hA (p : Equiv.Perm (Fin n)) : MeasurableSet (A p) := (E p).measurable hU
  have hvol (p : Equiv.Perm (Fin n)) : volume (A p) = volume U :=
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) p).symm).measure_preimage hU.nullMeasurableSet
  have hdis : Pairwise fun p q => Disjoint (A p) (A q) := by
    intro p q hpq
    apply disjoint_left.mpr
    intro x hx hy
    have hxp : StrictMono fun i => x (p i) := by
      intro i j hij
      simpa only [hp] using (show StrictMono (E p x) from hx.1) hij
    have hxq : StrictMono fun i => x (q i) := by
      intro i j hij
      simpa only [hp] using (show StrictMono (E q x) from hy.1) hij
    have hs : StrictMono (fun i => q.symm (p i)) := by
      intro i j hij
      apply hxq.lt_iff_lt.mp
      simpa only [q.apply_symm_apply] using hxp hij
    have hid := hs.eq_id
    apply hpq
    apply Equiv.ext
    intro i
    have hi := congrFun hid i
    simpa using congrArg q hi
  have hsub : (⋃ p, A p) ⊆ B := by
    intro x hx
    obtain ⟨p, hp'⟩ := mem_iUnion.mp hx
    have hb : E p x ∈ B := hp'.2
    exact ⟨fun i => by simpa only [hp, p.apply_symm_apply] using hb.1 (p.symm i),
      fun i => by simpa only [hp, p.apply_symm_apply] using hb.2 (p.symm i)⟩
  have hcover : (⋃ p, A p) =ᵐ[volume] B := by
    filter_upwards [hinj] with x hx
    apply propext
    refine ⟨fun h => hsub h, ?_⟩
    intro h
    apply mem_iUnion.mpr
    refine ⟨Tuple.sort x, ?_⟩
    change E (Tuple.sort x) x ∈ U
    have hsort : StrictMono (x ∘ Tuple.sort x) :=
      (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
    exact ⟨hsort, ⟨(fun i => h.1 (Tuple.sort x i)), fun i => h.2 (Tuple.sort x i)⟩⟩
  have hm := measure_congr hcover
  rw [measure_iUnion hdis hA, tsum_fintype] at hm
  simp only [hvol, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at hm
  rw [hEq]
  calc
    _ = volume B := hm
    _ = _ := by
      change volume (Icc (fun _ : Fin n => a) (fun _ => b)) = _
      simp [Real.volume_Icc_pi]


open scoped Matrix

private def c5Matrix : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-1, 1, 0, 0, 0;
    -1, -1, 2, 0, 0;
    -1, -1, -1, 3, 0;
    -1, -1, -1, -1, 4;
    -6, -6, -6, -6, -6]

private theorem c5Matrix_det : c5Matrix.det = -720 := by
  norm_num [c5Matrix, Matrix.det_succ_row_zero, Matrix.det_fin_zero,
    Matrix.submatrix, Fin.sum_univ_succ, Fin.succAbove, Fin.succ, Fin.castSucc]

private def c5Coordinates (α : Fin 5 → ℝ) : Fin 5 → ℝ :=
  Matrix.toLin' c5Matrix α + ![0, 0, 0, 0, 5]

private theorem c5Coordinates_eq (α : Fin 5 → ℝ) :
    c5Coordinates α =
      ![α 1 - α 0, 2 * α 2 - α 1 - α 0, 3 * α 3 - α 2 - α 1 - α 0,
        4 * α 4 - α 3 - α 2 - α 1 - α 0, 5 - 6 * ∑ i, α i] := by
  funext i
  fin_cases i <;>
    simp [c5Coordinates, Matrix.toLin'_apply, dotProduct,
      c5Matrix, Fin.sum_univ_succ] <;> ring

private theorem c5_preimage_volume (s : Set (Fin 5 → ℝ)) :
    volume (c5Coordinates ⁻¹' s) = ENNReal.ofReal ((720 : ℝ)⁻¹) * volume s := by
  let L := Matrix.toLin' c5Matrix
  have hd : LinearMap.det L = -720 := LinearMap.det_toLin' c5Matrix |>.trans c5Matrix_det
  change volume (L ⁻¹' ((fun v => v + (![0, 0, 0, 0, 5] : Fin 5 → ℝ)) ⁻¹' s)) = _
  rw [Measure.addHaar_preimage_linearMap volume (by rw [hd]; norm_num), hd,
    measure_preimage_add_right]
  norm_num

private abbrev orderedBox (a b : ℝ) : Set (Fin 5 → ℝ) :=
  {v | Monotone v ∧ v ∈ Icc (fun _ => a) (fun _ => b)}

private theorem ordered_coordinate_preimage_volume (a b : ℝ) (hab : a ≤ b) :
    volume.real (c5Coordinates ⁻¹' orderedBox a b) = (b - a) ^ 5 / (120 * 720) := by
  have hm := ordered_box_volume 5 a b
  have hr : (120 : ℝ) * (volume (orderedBox a b)).toReal = (b - a) ^ 5 := by
    have h := congrArg ENNReal.toReal hm
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
      Nat.factorial] at h
    exact h
  change (volume (c5Coordinates ⁻¹' orderedBox a b)).toReal = _
  rw [c5_preimage_volume, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  linarith

private abbrev c5Last (α : Fin 5 → ℝ) := 1 - ∑ i, α i
private abbrev c5Region : Set (Fin 5 → ℝ) :=
  {α | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧ α 3 ≤ α 4 ∧ α 4 ≤ c5Last α ∧
    c5Last α < 0.18 ∧ 0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}

private theorem c5_coord_bounds (α : Fin 5 → ℝ) (h : α ∈ c5Region) :
    Monotone (c5Coordinates α) ∧ c5Coordinates α 0 ≥ 0 ∧ c5Coordinates α 4 ≤ 2 / 25 := by
  rcases h with ⟨h01, h12, h23, h34, h45, h5, _, _⟩
  dsimp only [c5Last] at h45 h5
  rw [c5Coordinates_eq]
  refine ⟨Fin.monotone_iff_le_succ.mpr ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_succ] at h45 ⊢ <;> linarith
  · simp
    linarith
  · simp at h5 ⊢
    linarith

private theorem c5_tail_coord (α : Fin 5 → ℝ) (h : α ∈ c5Region) (ha : α 0 < 11 / 100) :
    3 / 50 ≤ c5Coordinates α 0 := by
  rcases h with ⟨_, _, h23, h34, h45, h5, _, _⟩
  rw [c5Coordinates_eq]
  simp [Fin.sum_univ_succ] at h45 h5 ⊢
  linarith

private theorem volume_of_coordinate_bounds (s : Set (Fin 5 → ℝ)) {a b : ℝ}
    (hab : a ≤ b)
    (h : ∀ α ∈ s, Monotone (c5Coordinates α) ∧ a ≤ c5Coordinates α 0 ∧
      c5Coordinates α 4 ≤ b) :
    volume.real s ≤ (b - a) ^ 5 / (120 * 720) := by
  let W : Set (Fin 5 → ℝ) := {v | Monotone v ∧ v ∈ Icc (fun _ => a) (fun _ => b)}
  have hsub : s ⊆ c5Coordinates ⁻¹' W := by
    intro α hα
    obtain ⟨hm, hl, hu⟩ := h α hα
    exact ⟨hm, (fun i => hl.trans (hm (Fin.zero_le i))),
      fun i => (hm (Fin.le_last i)).trans hu⟩
  have hfin : volume (c5Coordinates ⁻¹' W) ≠ ∞ := by
    let T : Set (Fin 5 → ℝ) := Icc (fun _ => a) (fun _ => b)
    have hT : volume T < ∞ := isCompact_Icc.measure_lt_top
    have hW : volume W < ∞ := (measure_mono (fun _ hv => hv.2)).trans_lt hT
    rw [c5_preimage_volume]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW).ne
  exact (ENNReal.toReal_mono hfin (measure_mono hsub)).trans_eq
    (ordered_coordinate_preimage_volume a b hab)

private theorem prod_one_sub_sum_le {n : ℕ} (z : Fin n → ℝ)
    (hz : ∀ i, z i ∈ Icc (0 : ℝ) 1) :
    1 - ∑ i, z i ≤ ∏ i, (1 - z i) := by
  rw [Finset.prod_one_sub_ordered]
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro i _
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (Finset.prod_le_one₀ (fun j _ => sub_nonneg.mpr (hz j).2)
      (fun j _ => sub_le_self _ (hz j).1)) (hz i).1

private abbrev c5Full (α : Fin 5 → ℝ) : Fin 6 → ℝ := Fin.snoc (α := fun _ => ℝ) α (c5Last α)

private theorem c5_full_sum (α : Fin 5 → ℝ) : ∑ i, c5Full α i = 1 := by
  rw [Fin.sum_univ_castSucc]
  change (∑ i, α i) + c5Last α = 1
  dsimp only [c5Last]
  ring

private theorem c5_full_prod (α : Fin 5 → ℝ) :
    ∏ i, c5Full α i = (∏ i, α i) * c5Last α := by
  rw [Fin.prod_univ_castSucc]
  rfl

private theorem c5_full_le (α : Fin 5 → ℝ) (h : α ∈ c5Region) (i : Fin 6) :
    α 0 ≤ c5Full α i ∧ c5Full α i ≤ 9 / 50 := by
  rcases h with ⟨h01, h12, h23, h34, h45, h5, _, _⟩
  have hupper : c5Last α ≤ 9 / 50 := by linarith
  have hm : Monotone (c5Full α) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro j
    fin_cases j
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h45
  exact ⟨hm (Fin.zero_le i), (hm (Fin.le_last i)).trans hupper⟩

private theorem c5_full_lower (α : Fin 5 → ℝ) (h : α ∈ c5Region) :
    1 / 10 ≤ α 0 := by
  have hu (i : Fin 6) := (c5_full_le α h i).2
  have hs := c5_full_sum α
  simp [Fin.sum_univ_succ] at hs
  have hz : c5Full α 0 = α 0 := rfl
  linarith [hu 1, hu 2, hu 3, hu 4, hu 5]

private theorem normalized_prod_lower {n : ℕ} (z : Fin n → ℝ)
    (hz : ∀ i, z i ∈ Icc (0 : ℝ) (9 / 50)) :
    (9 / 50 : ℝ) ^ n * (1 - ((n : ℝ) * (9 / 50) - ∑ i, z i) / (9 / 50)) ≤
      ∏ i, z i := by
  let a : ℝ := 9 / 50
  let v (i : Fin n) := (a - z i) / a
  have ha : 0 < a := by norm_num [a]
  have hv (i : Fin n) : v i ∈ Icc (0 : ℝ) 1 := by
    exact ⟨div_nonneg (sub_nonneg.mpr (hz i).2) ha.le,
      (div_le_one ha).mpr (sub_le_self _ (hz i).1)⟩
  have hp := mul_le_mul_of_nonneg_left (prod_one_sub_sum_le v hv) (pow_nonneg ha.le n)
  have hs : ∑ i, v i = ((n : ℝ) * a - ∑ i, z i) / a := by
    simp [v, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
  have hprod : a ^ n * (∏ i, (1 - v i)) = ∏ i, z i := by
    have hpow : (∏ _ : Fin n, a) = a ^ n := by simp
    rw [← hpow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [v]
    field_simp
    ring
  rwa [hs, hprod] at hp

private theorem c5_global_denominator (α : Fin 5 → ℝ) (h : α ∈ c5Region) :
    (1 / 10 : ℝ) * (9 / 50) ^ 5 ≤ (∏ i, α i) * c5Last α := by
  have hp := normalized_prod_lower (c5Full α) fun i =>
    ⟨(by norm_num : (0 : ℝ) ≤ 1 / 10).trans ((c5_full_lower α h).trans (c5_full_le α h i).1),
      (c5_full_le α h i).2⟩
  rw [c5_full_sum, c5_full_prod] at hp
  norm_num at hp ⊢
  exact hp

private theorem c5_core_denominator (α : Fin 5 → ℝ) (h : α ∈ c5Region)
    (ha : 11 / 100 ≤ α 0) :
    (9 / 50 : ℝ) ^ 4 * (9 / 500 + (2 / 25) / 6 * (1 / 100)) ≤
      (∏ i, α i) * c5Last α := by
  let z (i : Fin 5) := c5Full α i.succ
  have hs : ∑ i, z i = 1 - α 0 := by
    have ht := c5_full_sum α
    rw [Fin.sum_univ_succ] at ht
    change α 0 + ∑ i, z i = 1 at ht
    linarith
  have hp := normalized_prod_lower z fun i =>
    ⟨(by norm_num : (0 : ℝ) ≤ 11 / 100).trans (ha.trans (c5_full_le α h i.succ).1),
      (c5_full_le α h i.succ).2⟩
  rw [hs] at hp
  have htail : (9 / 50 : ℝ) ^ 4 * (1 / 5 - α 0 + 2 / 25) ≤ ∏ i, z i := by
    convert hp using 1
    ring
  have hm : 6 * α 0 ≤ 1 := by
    have hsum := Finset.sum_le_sum (fun (i : Fin 6) (_ : i ∈ Finset.univ) => (c5_full_le α h i).1)
    rw [c5_full_sum] at hsum
    simpa using hsum
  have hm' :
      9 / 500 + (2 / 25 : ℝ) / 6 * (1 / 100) ≤ α 0 * (1 / 5 - α 0 + 2 / 25) := by
    have h1 : (2 / 25 : ℝ) / 6 ≤ 9 / 50 - α 0 := by linarith
    have h2 : (1 / 100 : ℝ) ≤ α 0 - 1 / 10 := by linarith
    have h3 := mul_le_mul h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 100)
      (h1.trans' (by norm_num))
    nlinarith
  rw [← c5_full_prod, Fin.prod_univ_succ]
  change _ ≤ α 0 * ∏ i, z i
  have hpos : 0 ≤ α 0 := by linarith
  calc
    _ ≤ (9 / 50 : ℝ) ^ 4 * (α 0 * (1 / 5 - α 0 + 2 / 25)) :=
      mul_le_mul_of_nonneg_left hm' (by norm_num)
    _ = α 0 * ((9 / 50 : ℝ) ^ 4 * (1 / 5 - α 0 + 2 / 25)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htail hpos

private abbrev c5Denominator (α : Fin 5 → ℝ) := (∏ i, α i) * c5Last α
private noncomputable abbrev c5Integrand (α : Fin 5 → ℝ) := 1 / c5Denominator α

private theorem c5_integrand_measurable : Measurable c5Integrand := by
  unfold c5Integrand c5Denominator c5Last
  fun_prop

private theorem c5_region_measurable : MeasurableSet c5Region := by
  unfold c5Region c5Last
  measurability

private theorem c5_region_finite : volume c5Region < ∞ := by
  let B : Set (Fin 5 → ℝ) := Icc (fun _ => 1 / 10) (fun _ => 9 / 50)
  have hB : volume B < ∞ := isCompact_Icc.measure_lt_top
  apply lt_of_le_of_lt (measure_mono (t := B) ?_) hB
  intro α hα
  have hcoord (i : Fin 5) : α 0 ≤ α i ∧ α i ≤ 9 / 50 := by
    simpa only [c5Full, Fin.snoc_castSucc] using c5_full_le α hα i.castSucc
  exact ⟨fun i => (c5_full_lower α hα).trans (hcoord i).1, fun i => (hcoord i).2⟩

private theorem c5_integrand_norm_le {α : Fin 5 → ℝ} {d : ℝ} (hd : 0 < d)
    (hα : d ≤ c5Denominator α) : ‖c5Integrand α‖ ≤ 1 / d := by
  rw [Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr (hd.le.trans hα))]
  exact one_div_le_one_div_of_le hd hα

private theorem c5_integrable_on_region : IntegrableOn c5Integrand c5Region := by
  refine IntegrableOn.of_bound c5_region_finite c5_integrand_measurable.aestronglyMeasurable
    (1 / ((1 / 10 : ℝ) * (9 / 50) ^ 5)) ?_
  rw [ae_restrict_iff' c5_region_measurable]
  exact Eventually.of_forall fun α hα =>
    c5_integrand_norm_le (by norm_num) (c5_global_denominator α hα)

private theorem c5_integral_le {s : Set (Fin 5 → ℝ)} {d : ℝ} (hd : 0 < d)
    (hsub : s ⊆ c5Region) (h : ∀ α ∈ s, d ≤ c5Denominator α) :
    (∫ α in s, c5Integrand α) ≤ volume.real s / d := by
  have hf : volume s < ∞ := (measure_mono hsub).trans_lt c5_region_finite
  have hn := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := c5Integrand) hf
    (fun α hα => c5_integrand_norm_le hd (h α hα))
  have ha := le_abs_self (∫ α in s, c5Integrand α)
  rw [Real.norm_eq_abs, mul_comm (1 / d), mul_one_div] at hn
  exact ha.trans hn

/-- P0069 page 42. The displayed discarded depth five integral is below two
millionths. This is the exact twin of the corrected bound in the lab. -/
theorem discarded_c5_integral_lt_two_millionths :
    type_of% @T131DiscardedSplit1208.leaf_page42_integral_bound := by
  change (∫ α in c5Region, c5Integrand α) < 2 / 10 ^ 6
  let S : Set (Fin 5 → ℝ) := c5Region ∩ {α | 11 / 100 ≤ α 0}
  let T : Set (Fin 5 → ℝ) := c5Region ∩ {α | α 0 < 11 / 100}
  have hT : MeasurableSet T :=
    c5_region_measurable.inter (measurableSet_lt (measurable_pi_apply (0 : Fin 5)) measurable_const)
  have hd : Disjoint S T := by
    apply disjoint_left.mpr
    intro α hα hα'
    exact (not_lt_of_ge (show (11 / 100 : ℝ) ≤ α 0 from hα.2)) hα'.2
  have hu : S ∪ T = c5Region := by
    ext α
    exact ⟨fun h => h.elim (·.1) (·.1), fun h =>
      (le_or_gt (11 / 100 : ℝ) (α 0)).imp (fun hh => ⟨h, hh⟩) (fun hh => ⟨h, hh⟩)⟩
  have hVS : volume.real S ≤ (2 / 25 : ℝ) ^ 5 / (120 * 720) := by
    simpa using volume_of_coordinate_bounds (a := 0) (b := 2 / 25) S (by norm_num)
      (fun α hα => c5_coord_bounds α hα.1)
  have hVT : volume.real T ≤ (1 / 50 : ℝ) ^ 5 / (120 * 720) := by
    have h := volume_of_coordinate_bounds (a := 3 / 50) (b := 2 / 25) T (by norm_num)
      (fun α hα =>
        ⟨(c5_coord_bounds α hα.1).1, c5_tail_coord α hα.1 hα.2, (c5_coord_bounds α hα.1).2.2⟩)
    convert h using 1
    ring
  have hIS := c5_integral_le (s := S)
    (d := (9 / 50 : ℝ) ^ 4 * (9 / 500 + (2 / 25) / 6 * (1 / 100))) (by norm_num)
    inter_subset_left (fun α hα => c5_core_denominator α hα.1 hα.2)
  have hIT := c5_integral_le (s := T) (d := (1 / 10 : ℝ) * (9 / 50) ^ 5) (by norm_num)
    inter_subset_left (fun α hα => c5_global_denominator α hα.1)
  rw [← hu, setIntegral_union hd hT (c5_integrable_on_region.mono_set inter_subset_left)
    (c5_integrable_on_region.mono_set inter_subset_left)]
  refine (add_le_add (hIS.trans (div_le_div_of_nonneg_right hVS (by norm_num)))
    (hIT.trans (div_le_div_of_nonneg_right hVT (by norm_num)))).trans_lt
      discarded_c5_arithmetic_budgets.2

private theorem c5_inner_box_subset :
    c5Coordinates ⁻¹' orderedBox 0 (79 / 1000) ⊆ c5Region := by
  intro α hα
  obtain ⟨hm, hl, hu⟩ := hα
  have h0 := hl (0 : Fin 5)
  have h4 := hu (4 : Fin 5)
  have h01 := hm (show (0 : Fin 5) ≤ 1 by decide)
  have h12 := hm (show (1 : Fin 5) ≤ 2 by decide)
  have h23 := hm (show (2 : Fin 5) ≤ 3 by decide)
  have h34 := hm (show (3 : Fin 5) ≤ 4 by decide)
  simp only [c5Coordinates_eq, Fin.sum_univ_succ] at h0 h4 h01 h12 h23 h34
  simp at h0 h4 h01 h12 h23 h34
  have hlast : c5Last α < 0.18 := by
    simp [c5Last, Fin.sum_univ_succ]
    linarith
  have h45 : α 4 ≤ c5Last α := by
    simp [c5Last, Fin.sum_univ_succ]
    linarith
  have h01' : α 0 ≤ α 1 := by linarith
  have h12' : α 1 ≤ α 2 := by linarith
  have h23' : α 2 ≤ α 3 := by linarith
  have h34' : α 3 ≤ α 4 := by linarith
  refine ⟨h01', h12', h23', h34', h45, hlast, ?_, ?_⟩
  · dsimp only [c5Last] at h45 hlast
    simp [Fin.sum_univ_succ] at h45 hlast
    linarith
  · dsimp only [c5Last] at h45
    simp [Fin.sum_univ_succ] at h45
    linarith

/-- P0069 page 42. The full region displayed in the paper has integral above
one millionth. The affine image of the ordered box with width 79/1000 gives
a rational lower estimate. -/
theorem discarded_c5_integral_gt_one_millionth :
    1 / 10 ^ 6 < ∫ α in {α : Fin 5 → ℝ | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧
      α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧
      0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5},
      1 / ((∏ i, α i) * (1 - ∑ i, α i)) := by
  change 1 / 10 ^ 6 < ∫ α in c5Region, c5Integrand α
  have hvol : (79 / 1000 : ℝ) ^ 5 / (120 * 720) ≤ volume.real c5Region := by
    calc
      _ = volume.real (c5Coordinates ⁻¹' orderedBox 0 (79 / 1000)) := by
        simpa using (ordered_coordinate_preimage_volume 0 (79 / 1000) (by norm_num)).symm
      _ ≤ _ := ENNReal.toReal_mono c5_region_finite.ne (measure_mono c5_inner_box_subset)
  have hi : ∀ α ∈ c5Region, 1 / (9 / 50 : ℝ) ^ 6 ≤ c5Integrand α := by
    intro α hα
    have hpos : 0 < c5Denominator α := lt_of_lt_of_le (by norm_num) (c5_global_denominator α hα)
    have hprod : (∏ i, c5Full α i) ≤ ∏ _ : Fin 6, (9 / 50 : ℝ) := by
      apply Finset.prod_le_prod₀
      · exact fun i _ => (by norm_num : (0 : ℝ) ≤ 1 / 10).trans
          ((c5_full_lower α hα).trans (c5_full_le α hα i).1)
      · exact fun i _ => (c5_full_le α hα i).2
    rw [c5_full_prod] at hprod
    exact one_div_le_one_div_of_le hpos (by simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hprod)
  have hint := setIntegral_ge_of_const_le_real c5_region_measurable c5_region_finite.ne hi
    c5_integrable_on_region
  have hscale : 0 ≤ 1 / (9 / 50 : ℝ) ^ 6 := by positivity
  refine lt_of_lt_of_le ?_ ((mul_le_mul_of_nonneg_left hvol hscale).trans hint)
  norm_num

end LeanLab.BHP1997.Task795
