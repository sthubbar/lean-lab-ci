/-
P0069, Baker Harman Pintz 1997, pages 41 and 42. ROUTE BURST S3 burst-20261208, unit S3-01.

Split of the HARD LEAF `Decomp312bFeed1122.t131_leaf_upper_discarded_excess` of
Decomp312bFeed1122T131Leaves.lean. The declaration `t131_leaf_upper_discarded_excess_of_leaves`
below has the exact statement of that leaf and is proved from four new LEAF pieces with no
other gap. The excess D is written out as the paper's c1 minus the prime indicator:
- E2, the rough part rho of k, psi of k and x to the power 1/2 on page 41, minus the prime
  indicator. It vanishes on I1 for large x, so its I1 density is 0. PROVED here.
- E5, the discarded C5 regions of Lemma 28 and page 42, at most a dozen of them, each with
  sign minus one in display 4.25, so minus the Buchstab sum is nonnegative. PROVED.
- E7, the discarded C7 regions of page 41, for which display 4.2 is unavailable, also with
  sign minus one. PROVED nonnegative.
The generic signed sum 4.25 is `MinorantDefs1208.buchstabSum`, reused, no new definition.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.MinorantDefs1208
import LeanLab.BHP1997.Decomp312aSupplyAdd

namespace LeanLab.BHP1997.T131DiscardedSplit1208
open Classical Complex DecompC165b Decomp312a Decomp312c Decomp132
open LeanLab.BHP1997.Task308 LeanLab.BHP1997.MinorantDefs1208
open scoped BigOperators
open Filter MeasureTheory

set_option quotPrecheck false

/-- P0069 page 42, the region of the displayed integral for the discarded C5:
alpha1 at most alpha2 up to alpha5 at most 1 minus the sum, which is below 0.18, and
0.46 at most alpha1 plus alpha2 plus alpha3 at most 0.5. Index i is the paper's i plus 1. -/
local notation "Region42" => {α : Fin 5 → ℝ | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧
  α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧
  0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}

/-- P0069 pages 41 and 42, display 4.25 with j equal to 5: n1 to n5 carry psi of n i and
n i, so each is a prime or 1, and the last variable n6 carries psi of n6 and n5, so all its
prime factors are at least n5, as in the ordering n1 at most n6 of Lemma 28. -/
local notation "c5Cut" => (fun (n : Fin 6 → ℕ) (i : Fin 6) =>
  if i = Fin.last 5 then ((n 4 : ℕ) : ℝ) else ((n i : ℕ) : ℝ))

/-- Every coordinate of a Region42 point is at least 1/10. From 0.46 <= a0+a1+a2 <= 0.5,
1 - sum < 0.18 and a4 <= 1 - sum: a3 + 2*a4 <= 0.54, so a3 <= 0.18, so a2, a1, a0 <= 0.18,
and a_i >= 0.46 - 2*0.18 = 0.1. -/
private theorem region42_alpha_ge (α : Fin 5 → ℝ) (h : α ∈ Region42) (i : Fin 5) :
    (1 / 10 : ℝ) ≤ α i := by
  rw [Set.mem_ofPred_eq, Fin.sum_univ_five] at h
  obtain ⟨h01, h12, h23, h34, h41, h18, hA, hA2⟩ := h
  have H0 : (1 / 10 : ℝ) ≤ α 0 := by linarith
  have H1 : (1 / 10 : ℝ) ≤ α 1 := by linarith
  have H2 : (1 / 10 : ℝ) ≤ α 2 := by linarith
  have H3 : (1 / 10 : ℝ) ≤ α 3 := by linarith
  have H4 : (1 / 10 : ℝ) ≤ α 4 := by linarith
  match i with
  | 0 => exact H0
  | 1 => exact H1
  | 2 => exact H2
  | 3 => exact H3
  | 4 => exact H4

/-- Sorted prime tuples of equal length and equal product are equal: both are
permutations of the prime factorization of the common product, and a sorted list is
determined by a sorted permutation class. -/
private theorem prime_mono_prod_eq_fin {j : ℕ} {u v : Fin j → ℕ}
    (hu : ∀ i, (u i).Prime) (hv : ∀ i, (v i).Prime)
    (hum : Monotone u) (hvm : Monotone v)
    (hprod : ∏ i, u i = ∏ i, v i) : u = v := by
  have hp : (List.ofFn u).prod = (List.ofFn v).prod := by
    rw [Fin.prod_ofFn, Fin.prod_ofFn]
    exact hprod
  have hpu : List.Perm (List.ofFn u) (Nat.primeFactorsList ((List.ofFn v).prod)) :=
    Nat.primeFactorsList_unique hp (fun p hpmem => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hpmem
      exact hu i)
  have hpv : List.Perm (List.ofFn v) (Nat.primeFactorsList ((List.ofFn v).prod)) :=
    Nat.primeFactorsList_unique rfl (fun p hpmem => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hpmem
      exact hv i)
  have hp1 : List.Perm (List.ofFn u) (List.ofFn v) := hpu.trans hpv.symm
  exact List.ofFn_inj.mp (List.Perm.eq_of_sortedLE hum.sortedLE_ofFn hvm.sortedLE_ofFn hp1)

/-! ### The volume of the five dimensional simplex (transplant of `Decomp529a`) -/

private theorem t131_abs_map_volume : Measure.map (fun x : ℝ => |x|) volume =
    (2 : ENNReal) • (volume.restrict (Set.Ici (0 : ℝ))) := by
  have hp : Measure.map (fun x : ℝ => |x|) (volume.restrict (Set.Ici 0)) =
      volume.restrict (Set.Ici 0) := by
    calc
      _ = Measure.map id (volume.restrict (Set.Ici (0 : ℝ))) := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
        exact abs_of_nonneg hx
      _ = _ := Measure.map_id
  have hn : Measure.map (fun x : ℝ => |x|) (volume.restrict (Set.Iio 0)) =
      volume.restrict (Set.Ici 0) := by
    calc
      _ = Measure.map (fun x : ℝ => -x) (volume.restrict (Set.Iio 0)) := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
        exact abs_of_neg hx
      _ = (Measure.map (fun x : ℝ => -x) volume).restrict (Set.Ioi 0) := by
        rw [Measure.restrict_map measurable_neg measurableSet_Ioi]
        congr 1
        ext x
        simp
      _ = _ := by rw [Measure.map_neg_eq_self, restrict_Ioi_eq_restrict_Ici]
  calc
    _ = Measure.map (fun x : ℝ => |x|)
        (volume.restrict (Set.Ici 0) + volume.restrict (Set.Iio 0)) := by
      rw [← Set.compl_Ici, Measure.restrict_add_restrict_compl measurableSet_Ici]
    _ = volume.restrict (Set.Ici 0) + volume.restrict (Set.Ici 0) := by
      rw [Measure.map_add _ _ measurable_abs, hp, hn]
    _ = _ := by norm_num [← two_smul ENNReal (volume.restrict (Set.Ici (0 : ℝ)))]

private theorem t131_pi_two_smul {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : (i : ι) → Measure (α i)) [∀ i, SigmaFinite (μ i)] :
    Measure.pi (fun i => (2 : ENNReal) • μ i) =
      (2 : ENNReal) ^ Fintype.card ι • Measure.pi μ := by
  have (i : ι) : SigmaFinite ((2 : ENNReal) • μ i) := by
    change SigmaFinite ((2 : NNReal) • μ i)
    infer_instance
  refine (Measure.pi_eq (μ := fun i => (2 : ENNReal) • μ i) (fun s hs => ?_))
  rw [Measure.smul_apply, Measure.pi_pi]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]

private theorem t131_abs_pi5_map_volume :
    Measure.map (fun x : Fin 5 → ℝ => fun i => |x i|) volume =
      (32 : ENNReal) • volume.restrict (Set.pi Set.univ (fun _ : Fin 5 => Set.Ici (0 : ℝ))) := by
  have : SigmaFinite (Measure.map (fun x : ℝ => |x|) volume) := by
    rw [t131_abs_map_volume]
    change SigmaFinite ((2 : NNReal) • (volume.restrict (Set.Ici (0 : ℝ))))
    infer_instance
  have hp := Measure.pi_map_pi (μ := fun _ : Fin 5 => (volume : Measure ℝ))
    (f := fun _ : Fin 5 => fun x : ℝ => |x|) (fun _ => measurable_abs.aemeasurable)
  change Measure.map (fun x : Fin 5 → ℝ => fun i => |x i|) (Measure.pi fun _ => volume) = _
  rw [hp]
  simp_rw [t131_abs_map_volume]
  rw [t131_pi_two_smul, ← Measure.restrict_pi_pi]
  norm_num
  rfl

private theorem t131_simplex_five_volume (r : ℝ) (hr : 0 ≤ r) :
    volume {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ r} =
      ENNReal.ofReal (r ^ 5 / 120) := by
  have hm : Measurable (fun x : Fin 5 → ℝ => fun i => |x i|) := by fun_prop
  have hS : MeasurableSet {g : Fin 5 → ℝ | (∑ i, g i) ≤ r} := by
    apply measurableSet_le <;> fun_prop
  have he : volume {g : Fin 5 → ℝ | (∑ i, |g i|) ≤ r} =
      (32 : ENNReal) * volume {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ r} := by
    calc
      _ = (Measure.map (fun x : Fin 5 → ℝ => fun i => |x i|) volume)
          {g : Fin 5 → ℝ | (∑ i, g i) ≤ r} := by
        rw [Measure.map_apply hm hS]
        rfl
      _ = _ := by
        rw [t131_abs_pi5_map_volume, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS]
        congr 1
        congr 1
        ext g
        simp [Pi.le_def, and_comm]
  have hg2 : Real.Gamma (2 : ℝ) = 1 := by
    simpa using Real.Gamma_nat_eq_factorial 1
  have hg6 : Real.Gamma (6 : ℝ) = 120 := by
    convert Real.Gamma_nat_eq_factorial 5 using 1 <;> norm_num
  have hb := MeasureTheory.volume_sum_rpow_le (Fin 5) (p := 1) (by norm_num) r
  simp only [Real.rpow_one, Fintype.card_fin, div_one] at hb
  norm_num only [mul_one] at hb
  rw [hg2, hg6] at hb
  calc
    _ = (1 / 32 : ENNReal) * ((32 : ENNReal) *
        volume {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ r}) := by
      rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = (1 / 32 : ENNReal) * volume {g : Fin 5 → ℝ | (∑ i, |g i|) ≤ r} := by rw [he]
    _ = _ := by
      rw [hb, ← ENNReal.ofReal_pow hr]
      rw [show (1 / 32 : ENNReal) = ENNReal.ofReal (1 / 32 : ℝ) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-! ### The page 42 gap map and the region volume -/

private theorem t131_region42_volume :
    volume Region42 ≤ ENNReal.ofReal ((0.08 : ℝ) ^ 5 / 86400) := by
  let G : (Fin 5 → ℝ) → Fin 5 → ℝ := fun a =>
    ![6 * ((∑ i, a i) - 0.82), 5 * (1 - (∑ i, a i) - a 4), 4 * (a 4 - a 3),
      3 * (a 3 - a 2), 2 * (a 2 - a 1)]
  let M : Matrix (Fin 5) (Fin 5) ℝ :=
    !![6, 6, 6, 6, 6; -5, -5, -5, -5, -10; 0, 0, 0, -4, 4; 0, 0, -3, 3, 0; 0, -2, 2, 0, 0]
  let v : Fin 5 → ℝ := ![-4.92, 5, 0, 0, 0]
  have hG : ∀ a : Fin 5 → ℝ, G a = M.mulVec a + v := by
    intro a
    ext i
    fin_cases i <;> simp [G, M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring
  have hdet : M.det = 720 := by
    norm_num [M, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  have hmeas : Measurable G := by
    have he : G = (fun x : Fin 5 → ℝ => x + v) ∘ (Matrix.toLin' M) := by
      ext a i
      exact congrFun (hG a) i
    rw [he]
    exact (measurable_id.add measurable_const).comp (LinearMap.continuous_on_pi _).measurable
  have hsum_meas : Measurable fun g : Fin 5 → ℝ => ∑ i, g i :=
    Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have hS : MeasurableSet {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08} := by
    measurability
  have hmap : Measure.map G volume = ENNReal.ofReal (1 / 720 : ℝ) • volume := by
    have hlin : Measurable (Matrix.toLin' M) := (LinearMap.continuous_on_pi _).measurable
    have he : G = (fun x : Fin 5 → ℝ => x + v) ∘ (Matrix.toLin' M) := by
      ext a i
      exact congrFun (hG a) i
    rw [he, ← Measure.map_map (by fun_prop) hlin,
      Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hdet]; norm_num),
      Measure.map_smul _ (by fun_prop), map_add_right_eq_self]
    norm_num [hdet]
  have hsub : Region42 ⊆ G ⁻¹' {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08} := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Fin.sum_univ_five] at ha ⊢
    obtain ⟨h01, h12, h23, h34, h4t, ht, -, -⟩ := ha
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> simp [G, Fin.sum_univ_five] <;> linarith
    · simp [G, Fin.sum_univ_five]
      linarith
  calc volume Region42
      ≤ volume (G ⁻¹' {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08}) :=
        measure_mono hsub
    _ = ENNReal.ofReal (1 / 720 : ℝ) *
        volume {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08} := by
        rw [← Measure.map_apply hmeas hS, hmap, Measure.smul_apply, smul_eq_mul]
    _ = ENNReal.ofReal (1 / 720 : ℝ) * ENNReal.ofReal ((0.08 : ℝ) ^ 5 / 120) := by
        rw [t131_simplex_five_volume 0.08 (by norm_num)]
    _ = ENNReal.ofReal ((0.08 : ℝ) ^ 5 / 86400) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

/-! ### Pointwise product bounds on Region42 -/

private theorem t131_one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, (1 - f i) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h0s : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h1s : ∀ i ∈ s, f i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hp := Finset.prod_le_one₀ h0s h1s
    have hpa := mul_nonneg (sub_nonneg.mpr (h1 a (Finset.mem_insert_self _ _)))
      (sub_nonneg.mpr hp)
    have hi := ih h0s h1s
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith

/-- Every coordinate of a Region42 point is at least 1/10 (transplant of the private
`region42_alpha_ge` of the divisor bound below). -/
private theorem t131_region42_alpha_ge (α : Fin 5 → ℝ) (h : α ∈ Region42) (i : Fin 5) :
    (1 / 10 : ℝ) ≤ α i := by
  rw [Set.mem_ofPred_eq, Fin.sum_univ_five] at h
  obtain ⟨h01, h12, h23, h34, h41, h18, hA, hA2⟩ := h
  have H0 : (1 / 10 : ℝ) ≤ α 0 := by linarith
  have H1 : (1 / 10 : ℝ) ≤ α 1 := by linarith
  have H2 : (1 / 10 : ℝ) ≤ α 2 := by linarith
  have H3 : (1 / 10 : ℝ) ≤ α 3 := by linarith
  have H4 : (1 / 10 : ℝ) ≤ α 4 := by linarith
  match i with
  | 0 => exact H0
  | 1 => exact H1
  | 2 => exact H2
  | 3 => exact H3
  | 4 => exact H4

private theorem t131_region42_bounds {a : Fin 5 → ℝ} (h : a ∈ Region42) :
    (∀ i, 0 ≤ a i) ∧ (∀ i, a i ≤ 9 / 50) ∧ (1 / 10 : ℝ) ≤ 1 - ∑ i, a i := by
  have hge : ∀ i, (1 / 10 : ℝ) ≤ a i := fun i => t131_region42_alpha_ge a h i
  have hreg := h
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_five] at hreg
  obtain ⟨h01, h12, h23, h34, h4t, hlt, -, -⟩ := hreg
  have hmono : Monotone a := by
    rw [Fin.monotone_iff_le_succ]
    intro j
    match j with
    | 0 => exact h01
    | 1 => exact h12
    | 2 => exact h23
    | 3 => exact h34
  have hle4 : a 4 ≤ 9 / 50 := by linarith
  refine ⟨fun i => le_trans (by norm_num) (hge i), fun i => (hmono (Fin.le_last i)).trans hle4, ?_⟩
  have h := hge 4
  simp only [Fin.sum_univ_five] at h4t ⊢
  linarith

private theorem t131_denom_glob {a : Fin 5 → ℝ} (h : a ∈ Region42) :
    (1 / 10 : ℝ) * (9 / 50) ^ 5 ≤ (∏ i, a i) * (1 - ∑ i, a i) := by
  obtain ⟨h0, h1, ht⟩ := t131_region42_bounds h
  set b : Fin 6 → ℝ := Fin.snoc (α := fun _ => ℝ) a (1 - ∑ i, a i) with hb
  have hlt : 1 - ∑ i, a i < 9 / 50 := by
    have hreg := h
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_five] at hreg ⊢
    linarith [hreg.2.2.2.2.2.1]
  have hb0 : ∀ i, 0 ≤ b i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [b, Fin.snoc_last] using (show (0 : ℝ) ≤ 1 - ∑ i, a i by linarith)
    · simpa only [b, Fin.snoc_castSucc, Fin.snoc_last] using h0 j
  have hb1 : ∀ i, b i ≤ 9 / 50 := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [b, Fin.snoc_last] using hlt.le
    · simpa only [b, Fin.snoc_castSucc, Fin.snoc_last] using h1 j
  have hbsum : ∑ i, b i = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [b, Fin.snoc_castSucc, Fin.snoc_last]
    ring
  have hkey := t131_one_sub_sum_le_prod Finset.univ (fun i => b i / (9 / 50))
    (fun i _ => div_nonneg (hb0 i) (by norm_num))
    (fun i _ => (div_le_one (by norm_num)).mpr (hb1 i))
  have hsum : (∑ i : Fin 6, (1 - b i / (9 / 50))) = 6 - 1 / (9 / 50) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hbsum]
    norm_num
  rw [hsum, Finset.prod_div_distrib] at hkey
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hkey
  have hpos : (0 : ℝ) < (9 / 50) ^ 6 := by norm_num
  have hmul := mul_le_mul_of_nonneg_right hkey hpos.le
  rw [div_mul_cancel₀ _ hpos.ne'] at hmul
  have hbprod : (∏ i, b i) = (∏ i, a i) * (1 - ∑ i, a i) := by
    rw [Fin.prod_univ_castSucc]
    simp only [b, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hbprod] at hmul
  calc (1 / 10 : ℝ) * (9 / 50) ^ 5 = (1 - (6 - 1 / (9 / 50))) * (9 / 50) ^ 6 := by norm_num
    _ ≤ _ := hmul

private theorem t131_denom_core {a : Fin 5 → ℝ} (h : a ∈ Region42)
    (ha0 : (13 : ℝ) / 120 ≤ a 0) (ha0' : a 0 ≤ 1 / 6) :
    ((9 : ℝ) / 50) ^ 4 * (1339 / 72000) ≤ (∏ i, a i) * (1 - ∑ i, a i) := by
  obtain ⟨h0, h1, ht⟩ := t131_region42_bounds h
  set b : Fin 6 → ℝ := Fin.snoc (α := fun _ => ℝ) a (1 - ∑ i, a i) with hb
  have hlt : 1 - ∑ i, a i < 9 / 50 := by
    have hreg := h
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_five] at hreg ⊢
    linarith [hreg.2.2.2.2.2.1]
  have hb0 : ∀ i, 0 ≤ b i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [b, Fin.snoc_last] using (show (0 : ℝ) ≤ 1 - ∑ i, a i by linarith)
    · simpa only [b, Fin.snoc_castSucc, Fin.snoc_last] using h0 j
  have hb1 : ∀ i, b i ≤ 9 / 50 := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [b, Fin.snoc_last] using hlt.le
    · simpa only [b, Fin.snoc_castSucc, Fin.snoc_last] using h1 j
  have hbsum : ∑ i, b i = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [b, Fin.snoc_castSucc, Fin.snoc_last]
    ring
  have hb0eq : b 0 = a 0 := by
    change b (Fin.castSucc (0 : Fin 5)) = a 0
    simp only [b, Fin.snoc_castSucc]
  have hsum_s : (∑ i ∈ (Finset.univ : Finset (Fin 6)).erase (0 : Fin 6), b i) = 1 - b 0 := by
    have := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 6))) (f := b)
      (Finset.mem_univ (0 : Fin 6))
    linarith [hbsum, this]
  have hkey := t131_one_sub_sum_le_prod ((Finset.univ : Finset (Fin 6)).erase (0 : Fin 6))
    (fun i => b i / (9 / 50))
    (fun i _ => div_nonneg (hb0 i) (by norm_num))
    (fun i _ => (div_le_one (by norm_num)).mpr (hb1 i))
  have hsum2 : (∑ i ∈ (Finset.univ : Finset (Fin 6)).erase (0 : Fin 6), (1 - b i / (9 / 50)))
      = 5 - (1 - b 0) / (9 / 50) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum_s]
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hsum2, Finset.prod_div_distrib] at hkey
  simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin] at hkey
  have hpos : (0 : ℝ) < (9 / 50) ^ 5 := by norm_num
  have hstep : (1 - (5 - (1 - b 0) / (9 / 50))) * (9 / 50) ^ 5 ≤
      ∏ i ∈ (Finset.univ : Finset (Fin 6)).erase (0 : Fin 6), b i := by
    have := mul_le_mul_of_nonneg_right hkey hpos.le
    rwa [div_mul_cancel₀ _ hpos.ne'] at this
  have hbfact : (∏ i, b i) = b 0 * ∏ i ∈ (Finset.univ : Finset (Fin 6)).erase (0 : Fin 6), b i := by
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin 6)) b (Finset.mem_univ 0)]
  have hstep2 : (1 - (5 - (1 - a 0) / (9 / 50))) * (9 / 50) ^ 5 =
      (9 / 50) ^ 4 * (14 / 50 - a 0) := by
    field_simp
    ring
  have hquad : (1339 : ℝ) / 72000 ≤ a 0 * (14 / 50 - a 0) := by nlinarith
  have ha0nn : (0 : ℝ) ≤ a 0 := by linarith
  have hpow : (0 : ℝ) ≤ (9 / 50) ^ 4 := by norm_num
  have hbprod : (∏ i, b i) = (∏ i, a i) * (1 - ∑ i, a i) := by
    rw [Fin.prod_univ_castSucc]
    simp only [b, Fin.snoc_castSucc, Fin.snoc_last]
  calc ((9 : ℝ) / 50) ^ 4 * (1339 / 72000)
      ≤ (9 / 50) ^ 4 * (a 0 * (14 / 50 - a 0)) := mul_le_mul_of_nonneg_left hquad hpow
    _ = a 0 * ((1 - (5 - (1 - a 0) / (9 / 50))) * (9 / 50) ^ 5) := by rw [hstep2]; ring
    _ ≤ a 0 * (∏ i ∈ (Finset.univ : Finset (Fin 6)).erase (0 : Fin 6), b i) :=
        mul_le_mul_of_nonneg_left hstep ha0nn
    _ = ∏ i, b i := by rw [hbfact, hb0eq]
    _ = _ := hbprod


/-! ### The page 42 integral estimate -/


/-! ### Leaf 2 helpers: the discarded C5 sum is minus the six prime count on I1

Transplants of `T131C5SixPrimeEq1208` (0 sorry) and of
`Decomp312bFeed1122.referenceDensity_of_eventually_eq` (whose file carries two unrelated
sorries, neither used here), plus the reduction of `leaf_discarded_c5_density` to the six
prime density, which is the missing analytic input. -/

/-- For large `x` the left end of I1 is at least 3x/4. Private copy: the base file states
this after the LEAF section, and the leaves precede it. -/
private theorem t131_eventually_left_end_I1 :
    ∀ᶠ x : ℝ in atTop, 3 / 4 * x ≤ x - referenceWidth x := by
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hL3 : 1 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have he : Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ Real.exp (-3) :=
    Real.exp_le_exp.mpr (by linarith)
  have h3 : (4 : ℝ) ≤ Real.exp 3 := by
    have := Real.add_one_le_exp (3 : ℝ); linarith
  have hm3 : Real.exp (-3) ≤ 1 / 4 := by
    rw [Real.exp_neg]
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h3
  have hw : referenceWidth x ≤ x * (1 / 4) := by
    unfold referenceWidth
    exact mul_le_mul_of_nonneg_left (he.trans hm3) hx0.le
  linarith

/-- A prime passes psi at itself. PROVED, transplant of
`T131C5SixPrimeEq1208.roughIndicator_prime_self`. -/
private theorem t131_roughIndicator_prime_self {p : ℕ} (hp : p.Prime) :
    roughIndicator p p = 1 := by
  unfold roughIndicator
  rw [if_pos (Or.inr (by rw [hp.minFac_eq]))]

/-- A term with nonzero psi product has n1 to n5 prime and ordered. PROVED, transplant of
`T131C5SixPrimeEq1208.c5_term_facts`. -/
private theorem t131_c5_term_facts (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) (x : ℝ)
    (k : ℕ) (hk : k ≠ 0) (n : Fin 6 → ℕ) (hn : ∀ i, n i ∈ k.divisors)
    (hR : D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x))
    (hne : ∏ i, roughIndicator (n i) ⌈c5Cut n i⌉₊ ≠ 0) :
    (∀ j : Fin 5, (n j.castSucc).Prime) ∧ Monotone (fun j : Fin 5 => n j.castSucc) := by
  have hreg := hD _ hR
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_five] at hreg
  obtain ⟨h01, h12, h23, h34, h4s, hs, hlo, hhi⟩ := hreg
  set a : Fin 5 → ℝ := fun i => Real.log (n i.castSucc : ℝ) / Real.log x with ha
  have p0 : 0 < a 0 := by simp only [ha]; linarith
  have hpos : ∀ j : Fin 5, 0 < a j := by
    intro j
    match j with
    | 0 => exact p0
    | 1 => exact lt_of_lt_of_le p0 h01
    | 2 => exact lt_of_lt_of_le p0 (h01.trans h12)
    | 3 => exact lt_of_lt_of_le p0 (h01.trans (h12.trans h23))
    | 4 => exact lt_of_lt_of_le p0 (h01.trans (h12.trans (h23.trans h34)))
  have hn1 : ∀ i, 1 ≤ n i := fun i => Nat.pos_of_mem_divisors (hn i)
  have hlogn : ∀ i, 0 ≤ Real.log (n i : ℝ) := fun i =>
    Real.log_nonneg (by exact_mod_cast hn1 i)
  have hlogx : 0 < Real.log x := by
    by_contra hle
    push_neg at hle
    have h0 := hpos 0
    have : a 0 ≤ 0 := by
      simp only [ha]
      exact div_nonpos_of_nonneg_of_nonpos (hlogn _) hle
    linarith
  have hge2 : ∀ j : Fin 5, 2 ≤ n j.castSucc := by
    intro j
    by_contra hlt
    have h1 : n j.castSucc = 1 := by have := hn1 j.castSucc; omega
    have := hpos j
    simp only [ha, h1, Nat.cast_one, Real.log_one, zero_div] at this
    exact lt_irrefl 0 this
  have hprod := Finset.prod_ne_zero_iff.mp hne
  refine ⟨fun j => ?_, ?_⟩
  · have hj := hprod j.castSucc (Finset.mem_univ _)
    have hcut : (if j.castSucc = Fin.last 5 then ((n 4 : ℕ) : ℝ)
        else ((n j.castSucc : ℕ) : ℝ)) = ((n j.castSucc : ℕ) : ℝ) :=
      if_neg (Fin.castSucc_ne_last j)
    simp only [hcut, Nat.ceil_natCast] at hj
    unfold roughIndicator at hj
    have hor : n j.castSucc = 1 ∨ n j.castSucc ≤ (n j.castSucc).minFac := by
      by_contra hc
      exact hj (if_neg hc)
    have h2 := hge2 j
    rcases hor with h | h
    · omega
    · rw [Nat.prime_def_minFac]
      exact ⟨h2, le_antisymm (Nat.minFac_le (by omega)) h⟩
  · rw [Fin.monotone_iff_le_succ]
    intro i
    have hle : a i.castSucc ≤ a i.succ := by
      match i with
      | 0 => exact h01
      | 1 => exact h12
      | 2 => exact h23
      | 3 => exact h34
    simp only [ha] at hle
    have hl := (div_le_div_iff_of_pos_right hlogx).mp hle
    have hp0 : (0 : ℝ) < (n (Fin.castSucc i.castSucc) : ℝ) := by
      exact_mod_cast hn1 _
    have := (Real.log_le_log_iff hp0 (by exact_mod_cast hn1 _)).mp hl
    exact_mod_cast this

/-- The last variable of a nonzero term is prime and at least n5. PROVED, transplant of
`T131C5SixPrimeEq1208.c5_last_prime`. -/
private theorem t131_c5_last_prime (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) (x : ℝ)
    (hx0 : 0 < x) (hL3 : 3 ≤ Real.log x) (k : ℕ) (hkx : (k : ℝ) ≤ x)
    (hk34 : 3 / 4 * x ≤ (k : ℝ))
    (n : Fin 6 → ℕ) (hn : ∀ i, n i ∈ k.divisors) (hprod : ∏ i, n i = k)
    (hR : D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x))
    (hlast : n 5 = 1 ∨ n 4 ≤ (n 5).minFac) :
    (n 5).Prime ∧ n 4 ≤ n 5 := by
  have hreg := hD _ hR
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_five] at hreg
  obtain ⟨h01, h12, h23, h34, h4s, hs, hlo, _⟩ := hreg
  set L := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  have hkpos : (0 : ℝ) < k := by linarith
  have hk0 : k ≠ 0 := by
    intro h; rw [h] at hkpos; simp at hkpos
  have hn1 : ∀ i, 1 ≤ n i := fun i => Nat.pos_of_mem_divisors (hn i)
  have hnpos : ∀ i, (0 : ℝ) < (n i : ℝ) := fun i => by exact_mod_cast hn1 i
  set l : Fin 6 → ℝ := fun i => Real.log (n i : ℝ) with hl
  have hsplit : ∀ j : Fin 5, Real.log (n j.castSucc : ℝ) / L * L = l j.castSucc := by
    intro j; simp only [hl]; field_simp
  have hlogk : Real.log (k : ℝ) = ∑ i, l i := by
    have hc : ((k : ℕ) : ℝ) = ∏ i, ((n i : ℕ) : ℝ) := by rw [← hprod]; push_cast; rfl
    rw [hc, Real.log_prod (fun i _ => (hnpos i).ne')]
  rw [Fin.sum_univ_six] at hlogk
  have e0 := hsplit 0
  have e1 := hsplit 1
  have e2 := hsplit 2
  have e3 := hsplit 3
  have e4 := hsplit 4
  set a0 := Real.log (n (Fin.castSucc 0) : ℝ) / L
  set a1 := Real.log (n (Fin.castSucc 1) : ℝ) / L
  set a2 := Real.log (n (Fin.castSucc 2) : ℝ) / L
  set a3 := Real.log (n (Fin.castSucc 3) : ℝ) / L
  set a4 := Real.log (n (Fin.castSucc 4) : ℝ) / L
  have hsL : (1 - (a0 + a1 + a2 + a3 + a4)) * L < 0.18 * L :=
    mul_lt_mul_of_pos_right hs hLpos
  have h4L : (a4 - (1 - (a0 + a1 + a2 + a3 + a4))) * L ≤ 0 * L :=
    mul_le_mul_of_nonneg_right (by linarith) hLpos.le
  have hloL : (0.46 - (a0 + a1 + a2)) * L ≤ 0 * L :=
    mul_le_mul_of_nonneg_right (by linarith) hLpos.le
  have h24L : (a2 - a4) * L ≤ 0 * L :=
    mul_le_mul_of_nonneg_right (by linarith) hLpos.le
  have h12L : (a1 - a2) * L ≤ 0 * L :=
    mul_le_mul_of_nonneg_right (by linarith) hLpos.le
  have h01L : (a0 - a2) * L ≤ 0 * L :=
    mul_le_mul_of_nonneg_right (by linarith) hLpos.le
  have hc0 : (Fin.castSucc (0 : Fin 5) : Fin 6) = 0 := rfl
  have hc1 : (Fin.castSucc (1 : Fin 5) : Fin 6) = 1 := rfl
  have hc2 : (Fin.castSucc (2 : Fin 5) : Fin 6) = 2 := rfl
  have hc3 : (Fin.castSucc (3 : Fin 5) : Fin 6) = 3 := rfl
  have hc4 : (Fin.castSucc (4 : Fin 5) : Fin 6) = 4 := rfl
  simp only [hl, hc0, hc1, hc2, hc3, hc4] at e0 e1 e2 e3 e4 hlogk
  have hkup : Real.log (k : ℝ) ≤ L := Real.log_le_log hkpos hkx
  have hklo : L - 1 / 3 ≤ Real.log (k : ℝ) := by
    have h1 : Real.log (3 / 4 * x) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by positivity) hk34
    rw [Real.log_mul (by norm_num) hx0.ne'] at h1
    have h2 : Real.log (4 / 3 : ℝ) ≤ 4 / 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h3 : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
      rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.log_inv]
    linarith
  have hl5lo : 0 < Real.log (n 5 : ℝ) := by
    simp only [sub_mul, add_mul, zero_mul] at hsL h4L hloL h24L h12L h01L
    linarith
  have hl5up : Real.log (n 5 : ℝ) < 2 * Real.log (n 4 : ℝ) := by
    simp only [sub_mul, add_mul, zero_mul] at hsL h4L hloL h24L h12L h01L
    linarith
  have hn5ge2 : 2 ≤ n 5 := by
    by_contra h
    have h1 : n 5 = 1 := by have := hn1 5; omega
    rw [h1] at hl5lo
    simp at hl5lo
  have hsq : n 5 < n 4 ^ 2 := by
    have h := (Real.log_lt_log_iff (hnpos 5) (pow_pos (hnpos 4) 2)).mp
      (by rw [Real.log_pow]; push_cast; linarith)
    exact_mod_cast h
  have hmin : n 4 ≤ (n 5).minFac := by
    rcases hlast with h | h
    · omega
    · exact h
  have hprime : (n 5).Prime := by
    by_contra hnp
    have h1 := Nat.minFac_sq_le_self (by omega) hnp
    have h2 : n 4 ^ 2 ≤ (n 5).minFac ^ 2 := Nat.pow_le_pow_left hmin 2
    omega
  exact ⟨hprime, hmin.trans (Nat.minFac_le (by omega))⟩

/-- On I1 a discarded C5 sum of display 4.25 is minus the count of ordered six prime
tuples. PROVED, transplant of `T131C5SixPrimeEq1208.c5_sum_eq_sixPrime_on_I1` with the
six prime count written out (no new definition is allowed here). -/
private theorem t131_c5_sum_eq_sixPrime_on_I1 (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) :
    ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      -buchstabSum 5 D c5Cut x k =
        ∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
          (fun n => ∏ i, n i = k ∧
            D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
            (∀ i, (n i).Prime) ∧ n 4 ≤ n 5), (1 : ℝ) := by
  filter_upwards [t131_eventually_left_end_I1, eventually_ge_atTop (Real.exp 3)] with x hI1 hx3
  intro k hk
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 3) hx3
  have hL3 : 3 ≤ Real.log x := by
    rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos 3) hx3
  have hk' := Finset.mem_Ioc.mp hk
  have hkx : (k : ℝ) ≤ x := by
    have := Nat.floor_le hx0.le
    have hk3 : (k : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hk'.2
    linarith
  have hk34 : 3 / 4 * x ≤ (k : ℝ) := by
    have h1 : x - referenceWidth x < ((⌊x - referenceWidth x⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have h2 : ((⌊x - referenceWidth x⌋₊ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'.1
    linarith
  unfold buchstabSum
  simp only []
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hdiv := Fintype.mem_piFinset.mp hn
  by_cases hA : ∏ i, n i = k ∧
      D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x)
  swap
  · rw [if_neg hA, if_neg (fun h => hA ⟨h.1, h.2.1⟩)]
    norm_num
  rw [if_pos hA]
  have hprod := hA.1
  have hR := hA.2
  have hk0 : k ≠ 0 := by
    intro h; rw [h] at hk34; push_cast at hk34; linarith
  have hP1 : ((∀ i, (n i).Prime) ∧ n 4 ≤ n 5) →
      ∏ i, roughIndicator (n i) ⌈c5Cut n i⌉₊ = 1 := by
    rintro ⟨hp, h45⟩
    apply Finset.prod_eq_one
    intro i _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hcut : (if Fin.last 5 = Fin.last 5 then ((n 4 : ℕ) : ℝ)
          else ((n (Fin.last 5) : ℕ) : ℝ)) = ((n 4 : ℕ) : ℝ) := if_pos rfl
      have hl5 : (Fin.last 5 : Fin 6) = 5 := rfl
      simp only [↓reduceIte, Nat.ceil_natCast, hl5]
      unfold roughIndicator
      rw [if_pos (Or.inr (by rw [(hp 5).minFac_eq]; exact h45))]
    · have hcut : (if j.castSucc = Fin.last 5 then ((n 4 : ℕ) : ℝ)
          else ((n j.castSucc : ℕ) : ℝ)) = ((n j.castSucc : ℕ) : ℝ) :=
        if_neg (Fin.castSucc_ne_last j)
      simp only [hcut, Nat.ceil_natCast]
      exact t131_roughIndicator_prime_self (hp _)
  by_cases hQ : (∀ i, (n i).Prime) ∧ n 4 ≤ n 5
  · rw [if_pos ⟨hprod, hR, hQ⟩, hP1 hQ]
    norm_num
  · rw [if_neg (fun h => hQ h.2.2)]
    by_cases hne : ∏ i, roughIndicator (n i) ⌈c5Cut n i⌉₊ = 0
    · simp only [] at hne
      rw [hne]
      norm_num
    · exfalso
      apply hQ
      obtain ⟨hp5, hmono⟩ := t131_c5_term_facts D hD x k hk0 n hdiv hR hne
      have hl := (Finset.prod_ne_zero_iff.mp hne) (Fin.last 5) (Finset.mem_univ _)
      have hcut : (if Fin.last 5 = Fin.last 5 then ((n 4 : ℕ) : ℝ)
          else ((n (Fin.last 5) : ℕ) : ℝ)) = ((n 4 : ℕ) : ℝ) := if_pos rfl
      have hl5 : (Fin.last 5 : Fin 6) = 5 := rfl
      simp only [↓reduceIte, Nat.ceil_natCast, hl5] at hl
      unfold roughIndicator at hl
      have hlast : n 5 = 1 ∨ n 4 ≤ (n 5).minFac := by
        by_contra hc
        exact hl (if_neg hc)
      obtain ⟨h5p, h45⟩ := t131_c5_last_prime D hD x hx0 hL3 k hkx hk34 n hdiv hprod hR hlast
      refine ⟨fun i => ?_, h45⟩
      refine Fin.lastCases ?_ (fun j => hp5 j) i
      exact h5p

/-- Agreement on I1 for all large `x` transfers the reference density. PROVED, transplant
of `Decomp312bFeed1122.referenceDensity_of_eventually_eq`. -/
private theorem t131_referenceDensity_of_eventually_eq {u : ℝ} {a b : ℝ → ℕ → ℝ}
    (h : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      b x k = a x k)
    (ha : ReferenceDensity u a) : ReferenceDensity u b := by
  intro A hA
  obtain ⟨X, hX⟩ := eventually_atTop.mp h
  obtain ⟨C, X', hC⟩ := ha A hA
  refine ⟨C, max X X', fun x hx q hq hqA χ => ?_⟩
  have heq : referenceAverage b x χ = referenceAverage a x χ := by
    unfold referenceAverage
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [hX x (le_trans (le_max_left _ _) hx) k hk]
  rw [heq]
  exact hC x (le_trans (le_max_right _ _) hx) q hq hqA χ

/-- The reduction of `leaf_discarded_c5_density` to the six prime density: if the *sifted*
six prime count of the region has I1 density `v` below the page 42 integral, then so does
the discarded C5 sum, because the two sifted families agree on I1 for all large `x` (the
sieve weight is the same on both sides). The sifted six prime density is the missing
analytic input; this lemma names it exactly. -/
private theorem t131_c5_density_of_sixPrime (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (h6 : ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ReferenceDensity v (section4SiftedFamily (fun x k =>
        ∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
          (fun n => ∏ i, n i = k ∧
            D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
            (∀ i, (n i).Prime) ∧ n 4 ≤ n 5), (1 : ℝ)))) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ReferenceDensity v (section4SiftedFamily (fun x k => -buchstabSum 5 D c5Cut x k)) := by
  obtain ⟨v, hv0, hvI, hv⟩ := h6
  refine ⟨v, hv0, hvI, ?_⟩
  refine t131_referenceDensity_of_eventually_eq ?_ hv
  filter_upwards [t131_c5_sum_eq_sixPrime_on_I1 D hD] with x hx
  intro k hk
  simp only [section4SiftedFamily]
  rw [hx k hk]


/-- For `0 < p < 1` and `c > 0`, `exp (log x ^ p)` is eventually below `x ^ c`. -/
private theorem t131_eventually_exp_log_rpow_le {p c : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.exp (Real.log x ^ p) ≤ x ^ c := by
  have hδ : 0 < 1 - p := by linarith
  have h0 : Tendsto (fun L : ℝ => L ^ (-(1 - p))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop hδ
  have h1 : ∀ᶠ L : ℝ in atTop, L ^ (-(1 - p)) ≤ c := h0.eventually (ge_mem_nhds hc)
  have h2 : ∀ᶠ L : ℝ in atTop, L ^ p ≤ c * L := by
    filter_upwards [h1, eventually_gt_atTop (0 : ℝ)] with L hL hpos
    have e : L ^ p = L ^ (-(1 - p)) * L := by
      rw [← Real.rpow_add_one hpos.ne', show -(1 - p) + 1 = p by ring]
    rw [e]
    exact mul_le_mul_of_nonneg_right hL hpos.le
  have h3 := Real.tendsto_log_atTop.eventually h2
  filter_upwards [h3, eventually_gt_atTop (0 : ℝ)] with x hx hxpos
  rw [Real.rpow_def_of_pos hxpos]
  exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact hx)

/-- The Section 4 sieve cutoff `exp (log x ^ (9/10))`, rounded up, is eventually at most
`x ^ c` for every `c > 0`. -/
private theorem t131_eventually_cut_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ : ℝ) ≤ x ^ c := by
  have hsmall := t131_eventually_exp_log_rpow_le (p := 9 / 10) (c := c / 2)
    (by norm_num) (by norm_num) (by linarith)
  have hpow : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ (c / 2) :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < c / 2)).eventually (eventually_ge_atTop 2)
  filter_upwards [hsmall, hpow, eventually_ge_atTop (1 : ℝ)] with x hx hx2 hx1
  have hx0 : 0 < x := by linarith
  have hceil : (⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ : ℝ)
      ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ)) + 1 :=
    (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have hsq : x ^ (c / 2) * x ^ (c / 2) = x ^ c := by
    rw [← Real.rpow_add hx0]
    ring_nf
  calc (⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ : ℝ)
      ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ)) + 1 := hceil
    _ ≤ x ^ (c / 2) + 1 := by linarith
    _ ≤ x ^ (c / 2) + x ^ (c / 2) := by linarith
    _ = 2 * x ^ (c / 2) := by ring
    _ ≤ x ^ (c / 2) * x ^ (c / 2) := by nlinarith
    _ = x ^ c := hsq

/-- Every entry of a six prime tuple of the page 42 region is at least `x ^ (1/10)`: the
region bounds the exponent of each of the first five entries from below by 1/10, and the
sixth entry dominates the fifth. -/
private theorem t131_six_tuple_entry_ge {D : (Fin 5 → ℝ) → Prop}
    (hD : ∀ α, D α → α ∈ Region42) {x : ℝ} (hx : 0 < x) {n : Fin 6 → ℕ}
    (hR : D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x))
    (hp : ∀ i, (n i).Prime) (h45 : n 4 ≤ n 5) (i : Fin 6) :
    x ^ (1 / 10 : ℝ) ≤ (n i : ℝ) := by
  have hn1 : ∀ i, 1 ≤ n i := fun i => (hp i).one_le
  have hlogx : 0 < Real.log x := by
    by_contra hle
    push_neg at hle
    have hge := t131_region42_alpha_ge _ (hD _ hR) 0
    have hnn : 0 ≤ Real.log (n (Fin.castSucc 0) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hn1 _)
    have hle0 : Real.log (n (Fin.castSucc 0) : ℝ) / Real.log x ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hnn hle
    linarith
  have key : ∀ j : Fin 5, x ^ (1 / 10 : ℝ) ≤ (n j.castSucc : ℝ) := by
    intro j
    have hα := t131_region42_alpha_ge _ (hD _ hR) j
    have hlog : (1 / 10 : ℝ) * Real.log x ≤ Real.log (n j.castSucc : ℝ) :=
      (le_div_iff₀ hlogx).mp hα
    have he : x ^ (1 / 10 : ℝ) = Real.exp ((1 / 10 : ℝ) * Real.log x) := by
      rw [Real.rpow_def_of_pos hx, mul_comm]
    have hpos : (0 : ℝ) < (n j.castSucc : ℝ) := by
      exact_mod_cast (show 0 < n j.castSucc from hn1 _)
    rw [he]
    calc Real.exp ((1 / 10 : ℝ) * Real.log x) ≤ Real.exp (Real.log (n j.castSucc : ℝ)) :=
          Real.exp_le_exp.mpr hlog
      _ = (n j.castSucc : ℝ) := Real.exp_log hpos
  refine Fin.lastCases ?_ (fun j => key j) i
  have hle : (n (Fin.castSucc 4) : ℝ) ≤ (n 5 : ℝ) := by
    have : n (Fin.castSucc 4) ≤ n 5 := by
      simpa using h45
    exact_mod_cast this
  exact (key 4).trans hle

/-- On I1 the sieve weight of a nonzero six prime count is 1: every prime factor of `k` is one
of the six entries, hence at least `x ^ (1/10)`, hence above the cutoff. -/
private theorem t131_siftedWeight_sixPrime {D : (Fin 5 → ℝ) → Prop}
    (hD : ∀ α, D α → α ∈ Region42) {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hne : (∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
        (fun n => ∏ i, n i = k ∧
          D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
          (∀ i, (n i).Prime) ∧ n 4 ≤ n 5), (1 : ℝ)) ≠ 0)
    (hz : (⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ : ℝ) ≤ x ^ (1 / 10 : ℝ)) :
    siftedWeight k ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ = 1 := by
  set F := (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
    (fun n => ∏ i, n i = k ∧
      D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
      (∀ i, (n i).Prime) ∧ n 4 ≤ n 5) with hF
  have hex : ∃ n ∈ F, (1 : ℝ) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (Finset.sum_eq_zero (fun n hn => by simpa using h n hn))
  obtain ⟨n, hn, -⟩ := hex
  simp only [hF, Finset.mem_filter, Fintype.mem_piFinset] at hn
  obtain ⟨-, hprod, hR, hp, h45⟩ := hn
  rw [sifted_weight_support]
  intro p hpp hpz hpk
  have hdvd : p ∣ ∏ i, n i := by
    rw [hprod]
    exact hpk
  have hdvd' : ∃ i, p ∣ n i := by
    have key : ∀ s : Finset (Fin 6), p ∣ s.prod n → ∃ i ∈ s, p ∣ n i := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro h
          simp only [Finset.prod_empty] at h
          exact absurd h hpp.not_dvd_one
      | insert a s ha ih =>
          intro h
          rw [Finset.prod_insert ha] at h
          rcases hpp.dvd_mul.mp h with h1 | h2
          · exact ⟨a, Finset.mem_insert_self _ _, h1⟩
          · obtain ⟨i, hi, hi2⟩ := ih h2
            exact ⟨i, Finset.mem_insert_of_mem hi, hi2⟩
    obtain ⟨i, -, hi⟩ := key Finset.univ (by simpa using hdvd)
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hdvd'
  have hpeq : p = n i := by
    rcases (Nat.dvd_prime (hp i)).mp hi with h1 | h1
    · exact absurd h1 hpp.ne_one
    · exact h1
  have hge : x ^ (1 / 10 : ℝ) ≤ (p : ℝ) := by
    rw [hpeq]
    exact t131_six_tuple_entry_ge hD hx hR hp h45 i
  have hle : ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ p := by
    exact_mod_cast le_trans hz hge
  exact absurd hpz (not_lt.mpr hle)

/-- The sifted six prime count equals the unsifted one on I1, for all large `x`. -/
private theorem t131_sixPrime_sifted_eq (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) :
    ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      section4SiftedFamily (fun x k =>
        ∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
          (fun n => ∏ i, n i = k ∧
            D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
            (∀ i, (n i).Prime) ∧ n 4 ≤ n 5), (1 : ℝ)) x k =
      (∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
        (fun n => ∏ i, n i = k ∧
          D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
          (∀ i, (n i).Prime) ∧ n 4 ≤ n 5), (1 : ℝ)) := by
  filter_upwards [t131_eventually_cut_le (c := 1 / 10) (by norm_num),
    eventually_gt_atTop (0 : ℝ)] with x hz hx
  intro k hk
  have hkx : (k : ℝ) ≤ x := by
    have h1 := Finset.mem_Ioc.mp hk
    have := Nat.floor_le (show (0 : ℝ) ≤ x by linarith)
    have hk2 : (k : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1.2
    linarith
  simp only [section4SiftedFamily]
  by_cases h0 : (∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
      (fun n => ∏ i, n i = k ∧
        D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
        (∀ i, (n i).Prime) ∧ n 4 ≤ n 5), (1 : ℝ)) = 0
  · rw [h0, zero_mul]
  · rw [t131_siftedWeight_sixPrime hD hx h0 hz, mul_one]

/-- The reduction of `leaf_discarded_c5_density` to the *unsifted* six prime density, which is
the statement `T131SixPrimeChar1208.sixPrime_density_of_char_leaves` provides. -/
private theorem t131_c5_density_of_sixPrime_unsifted (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (h6 : ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ReferenceDensity v (fun x k =>
        ∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
          (fun n => ∏ i, n i = k ∧
            D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
            (∀ i, (n i).Prime) ∧ n 4 ≤ n 5), (1 : ℝ))) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ReferenceDensity v (section4SiftedFamily (fun x k => -buchstabSum 5 D c5Cut x k)) := by
  obtain ⟨v, hv0, hvI, hv⟩ := h6
  refine ⟨v, hv0, hvI, ?_⟩
  have hs : ReferenceDensity v (section4SiftedFamily (fun x k =>
      ∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
        (fun n => ∏ i, n i = k ∧
          D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
          (∀ i, (n i).Prime) ∧ n 4 ≤ n 5), (1 : ℝ))) :=
    t131_referenceDensity_of_eventually_eq (t131_sixPrime_sifted_eq D hD) hv
  refine t131_referenceDensity_of_eventually_eq ?_ hs
  filter_upwards [t131_c5_sum_eq_sixPrime_on_I1 D hD] with x hx
  intro k hk
  simp only [section4SiftedFamily]
  rw [hx k hk]

/-! ### Leaf 4 helper: the discarded C5 and C7 data may be taken empty

`leaf_upper_kept_construction` asks for the discarded C5 regions, the discarded C7 sum and
display 4.1 for the kept family. The discarded data is existentially quantified, and the
kept family it induces contains only the page 41 excess `E2`. Taking the discarded regions
empty (a polyhedral false predicate, and `fun _ => False`) kills both discarded sums, so the
leaf is equivalent to display 4.1 for the tapered sifted family of `primeWeight + E2`.
That `MeanValue41` is the missing input of the unit (Theorem 4 with Lemmas 10 to 17). -/

/-- The zero I1 density. Private copy: the base file states this after the LEAF section. -/
private theorem t131_referenceDensity_zero : ReferenceDensity 0 (fun _ _ => 0) := by
  intro A _
  refine ⟨0, 0, fun x _ q _ _ χ => ?_⟩
  simp [referenceAverage]

/-- `leaf_upper_kept_construction` from display 4.1 for the tapered sifted family of
`primeWeight + E2`: the discarded C5 and C7 data are taken empty, so their sums vanish and
only the page 41 excess remains inside the kept family. -/
private theorem t131_kept_construction_of_prime_meanValue (h4 : Thm4.Theorem4Paper) (ε : ℝ)
    (hε : 0 < ε) (hε10 : ε ≤ 1 / 10)
    (hmv : MeanValue41 ε (fun x k =>
      (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) *
      section4SiftedFamily (fun x k => primeWeight k +
        (if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k)) x k)) :
    ∃ (D5 : Fin 12 → (Fin 5 → ℝ) → Prop) (D7 : (Fin 7 → ℝ) → Prop)
      (z7 : (Fin 8 → ℕ) → Fin 8 → ℝ),
      (∀ r, (∀ α, D5 r α → α ∈ Region42) ∧
        ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
          ∀ α, D5 r α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) ∧
      (∃ C : ℝ, ∀ x k, |buchstabSum 7 D7 z7 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ)) ∧
      (∃ v7 : ℝ, 0 ≤ v7 ∧ v7 < 7 / 10 ^ 5 ∧
        ReferenceDensity v7 (section4SiftedFamily (fun x k => -buchstabSum 7 D7 z7 x k))) ∧
      MeanValue41 ε (fun x k =>
        (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) *
        section4SiftedFamily (fun x k => primeWeight k +
          ((if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k) +
            ((∑ r, -buchstabSum 5 (D5 r) c5Cut x k) + -buchstabSum 7 D7 z7 x k))) x k) := by
  let D5 : Fin 12 → (Fin 5 → ℝ) → Prop := fun _ α =>
    ∀ l : Fin 1, ∑ i, (fun _ _ => (0 : ℝ)) l i * α i ≤ (fun _ => (-1 : ℝ)) l
  let D7 : (Fin 7 → ℝ) → Prop := fun _ => False
  let z7 : (Fin 8 → ℕ) → Fin 8 → ℝ := fun _ _ => 0
  have h5zero : ∀ (r : Fin 12) (x : ℝ) (k : ℕ), buchstabSum 5 (D5 r) c5Cut x k = 0 := by
    intro r x k
    unfold buchstabSum
    rw [Finset.sum_filter]
    apply Finset.sum_eq_zero
    intro n _
    rw [if_neg]
    intro h
    exact absurd (h.2 0) (by norm_num)
  have h7zero : ∀ (x : ℝ) (k : ℕ), buchstabSum 7 D7 z7 x k = 0 := by
    intro x k
    unfold buchstabSum
    rw [Finset.sum_filter]
    apply Finset.sum_eq_zero
    intro n _
    rw [if_neg]
    intro h
    exact h.2
  refine ⟨D5, D7, z7, ?_, ?_, ?_, ?_⟩
  · intro r
    refine ⟨?_, ⟨1, fun _ _ => (0 : ℝ), fun _ => (-1 : ℝ), fun α => Iff.rfl⟩⟩
    intro α hα
    exact absurd (hα 0) (by norm_num)
  · refine ⟨1, fun x k => ?_⟩
    rw [h7zero x k, abs_zero]
    have hnn : (0 : ℝ) ≤ ((k.divisors.card : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · refine ⟨0, le_rfl, by norm_num, ?_⟩
    have hfam : section4SiftedFamily (fun x k => -buchstabSum 7 D7 z7 x k) = fun _ _ => 0 := by
      funext x k
      simp only [section4SiftedFamily]
      rw [h7zero x k]
      ring
    rw [hfam]
    exact t131_referenceDensity_zero
  · have hsum0 : (fun x k => primeWeight k +
        ((if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k) +
          ((∑ r, -buchstabSum 5 (D5 r) c5Cut x k) + -buchstabSum 7 D7 z7 x k))) =
        (fun x k => primeWeight k +
          (if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k)) := by
      funext x k
      have h1 : (∑ r : Fin 12, -buchstabSum 5 (D5 r) c5Cut x k) = 0 := by
        apply Finset.sum_eq_zero
        intro r _
        rw [h5zero r x k]
        ring
      rw [h1, h7zero x k]
      ring
    simp only [hsum0]
    exact hmv

/-! ### The four LEAF pieces -/

set_option maxHeartbeats 1200000 in
/-- LEAF: P0069 page 42, the integral display for the discarded C5 regions. Class MEDIUM,
a numerical integral over a compact polytope on which the integrand is bounded. The paper
states the bound 10 to the minus 6. Two independent numerical computations in this burst
give about 1.79 times 10 to the minus 6, so this leaf asks for 2 times 10 to the minus 6,
which is enough for the page 42 conclusion u1 below 1.0001; see the QUESTION in
notes/burst-20261208/BHP1997-S3-01.md. -/
theorem leaf_page42_integral_bound :
    ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) < 2 / 10 ^ 6 := by
  let G : (Fin 5 → ℝ) → Fin 5 → ℝ := fun a =>
    ![6 * ((∑ i, a i) - 0.82), 5 * (1 - (∑ i, a i) - a 4), 4 * (a 4 - a 3),
      3 * (a 3 - a 2), 2 * (a 2 - a 1)]
  let M : Matrix (Fin 5) (Fin 5) ℝ :=
    !![6, 6, 6, 6, 6; -5, -5, -5, -5, -10; 0, 0, 0, -4, 4; 0, 0, -3, 3, 0; 0, -2, 2, 0, 0]
  let v : Fin 5 → ℝ := ![-4.92, 5, 0, 0, 0]
  let sm : Fin 5 → ℝ := fun i => if i = 0 then -(1 : ℝ) / 100 else 0
  set f : (Fin 5 → ℝ) → ℝ := fun a => 1 / ((∏ i, a i) * (1 - ∑ i, a i)) with hf
  have hG : ∀ a : Fin 5 → ℝ, G a = M.mulVec a + v := by
    intro a
    ext i
    fin_cases i <;> simp [G, M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring
  have hdet : M.det = 720 := by
    norm_num [M, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  have hlin : Measurable (Matrix.toLin' M) := (LinearMap.continuous_on_pi _).measurable
  have hmeas : Measurable G := by
    have he : G = (fun x : Fin 5 → ℝ => x + v) ∘ (Matrix.toLin' M) := by
      ext a i
      exact congrFun (hG a) i
    rw [he]
    exact (measurable_id.add measurable_const).comp hlin
  have hmap : Measure.map G volume = ENNReal.ofReal (1 / 720 : ℝ) • volume := by
    have he : G = (fun x : Fin 5 → ℝ => x + v) ∘ (Matrix.toLin' M) := by
      ext a i
      exact congrFun (hG a) i
    rw [he, ← Measure.map_map (by fun_prop) hlin,
      Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hdet]; norm_num),
      Measure.map_smul _ (by fun_prop), map_add_right_eq_self]
    norm_num [hdet]
  have hS8m : MeasurableSet {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08} := by
    measurability
  have hS7m : MeasurableSet {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.07} := by
    measurability
  have hTm : MeasurableSet {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08 ∧
      (1 : ℝ) / 100 ≤ g 0} := by measurability
  have hAm : MeasurableSet {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08 ∧
      g 0 < (1 : ℝ) / 100} := by measurability
  have hV8 : volume {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08} =
      ENNReal.ofReal ((0.08 : ℝ) ^ 5 / 120) := t131_simplex_five_volume 0.08 (by norm_num)
  have hV7 : volume {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.07} =
      ENNReal.ofReal ((0.07 : ℝ) ^ 5 / 120) := t131_simplex_five_volume 0.07 (by norm_num)
  have hshsum : ∀ g : Fin 5 → ℝ, (∑ i, (g i + sm i)) = (∑ i, g i) - 1 / 100 := by
    intro g
    have hsingle : (∑ i : Fin 5, (if i = 0 then -(1 : ℝ) / 100 else 0)) = -(1 / 100) := by
      simp only [Fin.sum_univ_five]
      norm_num
    rw [Finset.sum_add_distrib, hsingle]
    ring
  have hsh0 : sm 0 = -(1 : ℝ) / 100 := by simp [sm]
  have hshi : ∀ i : Fin 5, i ≠ 0 → sm i = 0 := by
    intro i hi
    simp [sm, hi]
  have hshift : (fun g : Fin 5 → ℝ => g + sm) ⁻¹'
      {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.07}
      = {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08 ∧ (1 : ℝ) / 100 ≤ g 0} := by
    ext g
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Pi.add_apply]
    constructor
    · rintro ⟨h0, hsum⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i
        by_cases hi : i = 0
        · subst hi
          have h := h0 0
          rw [hsh0] at h
          linarith
        · have h := h0 i
          rw [hshi i hi] at h
          simpa using h
      · rw [hshsum] at hsum
        linarith
      · have h := h0 0
        rw [hsh0] at h
        linarith
    · rintro ⟨h0, hsum, hg0⟩
      refine ⟨?_, ?_⟩
      · intro i
        by_cases hi : i = 0
        · subst hi
          rw [hsh0]
          linarith
        · rw [hshi i hi]
          simpa using h0 i
      · rw [hshsum]
        linarith
  have hVT : volume {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08 ∧
      (1 : ℝ) / 100 ≤ g 0} = ENNReal.ofReal ((0.07 : ℝ) ^ 5 / 120) := by
    calc volume {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08 ∧ (1 : ℝ) / 100 ≤ g 0}
        = volume ((fun g : Fin 5 → ℝ => g + sm) ⁻¹'
            {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.07}) := by rw [hshift]
      _ = _ := by
          rw [← Measure.map_apply (f := fun g : Fin 5 → ℝ => g + sm)
            (measurable_id.add measurable_const) hS7m,
            map_add_right_eq_self, hV7]
  have hVAvol : volume {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08 ∧
      g 0 < (1 : ℝ) / 100} = ENNReal.ofReal (((0.08 : ℝ) ^ 5 - (0.07 : ℝ) ^ 5) / 120) := by
    have hsubT : {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08 ∧ (1 : ℝ) / 100 ≤ g 0}
        ⊆ {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08} := by
      intro g hg
      exact ⟨hg.1, hg.2.1⟩
    have heq : {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08 ∧ g 0 < (1 : ℝ) / 100}
        = {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08} \
          {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08 ∧ (1 : ℝ) / 100 ≤ g 0} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · rintro ⟨h0, hsum, hlt⟩
        exact ⟨⟨h0, hsum⟩, fun h => absurd h.2.2 (not_le.mpr hlt)⟩
      · rintro ⟨⟨h0, hsum⟩, hnot⟩
        exact ⟨h0, hsum, not_le.mp (fun hle => hnot ⟨h0, hsum, hle⟩)⟩
    have hsplit : (((0.08 : ℝ) ^ 5 - (0.07 : ℝ) ^ 5)) / 120 =
        (0.08 : ℝ) ^ 5 / 120 - (0.07 : ℝ) ^ 5 / 120 := by ring
    rw [heq, measure_diff hsubT hTm.nullMeasurableSet (by rw [hVT]; exact ENNReal.ofReal_ne_top),
      hV8, hVT, hsplit, ← ENNReal.ofReal_sub ((0.08 : ℝ) ^ 5 / 120) (by positivity)]
  have hsub8 : Region42 ⊆ G ⁻¹' {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08} := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Fin.sum_univ_five] at ha ⊢
    obtain ⟨h01, h12, h23, h34, h4t, ht, -, -⟩ := ha
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> simp [G, Fin.sum_univ_five] <;> linarith
    · simp [G, Fin.sum_univ_five]
      linarith
  have hcons : ∀ a ∈ Region42, (1 : ℝ) / 100 ≤ G a 0 →
      (13 : ℝ) / 120 ≤ a 0 ∧ a 0 ≤ 1 / 6 := by
    intro a ha hga
    have h1 := hsub8 ha
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at h1
    obtain ⟨hg0, hgsum⟩ := h1
    have hg0' : (1 : ℝ) / 100 ≤ 6 * ((∑ i, a i) - 0.82) := by
      simpa [G, Fin.sum_univ_five] using hga
    have hg1' : 0 ≤ 5 * (1 - (∑ i, a i) - a 4) := by
      simpa [G, Fin.sum_univ_five] using hg0 1
    have hg2' : 0 ≤ 4 * (a 4 - a 3) := by
      simpa [G, Fin.sum_univ_five] using hg0 2
    have hg3' : 0 ≤ 3 * (a 3 - a 2) := by
      simpa [G, Fin.sum_univ_five] using hg0 3
    have hg4' : 0 ≤ 2 * (a 2 - a 1) := by
      simpa [G, Fin.sum_univ_five] using hg0 4
    have hgs' : 6 * ((∑ i, a i) - 0.82) + 5 * (1 - (∑ i, a i) - a 4) + 4 * (a 4 - a 3) +
        3 * (a 3 - a 2) + 2 * (a 2 - a 1) ≤ 0.08 := by
      simpa [G, Fin.sum_univ_five] using hgsum
    have hreg := ha
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_five] at hreg
    obtain ⟨h01, h12, h23, h34, h4t, ht, -, -⟩ := hreg
    simp only [Fin.sum_univ_five] at hg0' hgs' h4t ⊢
    constructor
    · linarith
    · nlinarith
  have hRm : MeasurableSet Region42 := by measurability
  have hAm' : MeasurableSet {a : Fin 5 → ℝ | G a 0 < (1 : ℝ) / 100} := by
    have he : {a : Fin 5 → ℝ | G a 0 < (1 : ℝ) / 100}
        = G ⁻¹' {g : Fin 5 → ℝ | g 0 < (1 : ℝ) / 100} := rfl
    rw [he]
    exact hmeas (measurableSet_lt (measurable_pi_apply (0 : Fin 5)) measurable_const)
  have hBm' : MeasurableSet {a : Fin 5 → ℝ | (1 : ℝ) / 100 ≤ G a 0} := by
    have he : {a : Fin 5 → ℝ | (1 : ℝ) / 100 ≤ G a 0}
        = G ⁻¹' {g : Fin 5 → ℝ | (1 : ℝ) / 100 ≤ g 0} := rfl
    rw [he]
    exact hmeas (measurableSet_le measurable_const (measurable_pi_apply (0 : Fin 5)))
  -- the two pieces, as named local sets
  set A : Set (Fin 5 → ℝ) := Region42 ∩ {a : Fin 5 → ℝ | G a 0 < (1 : ℝ) / 100} with hAdef
  set B : Set (Fin 5 → ℝ) := Region42 ∩ {a : Fin 5 → ℝ | (1 : ℝ) / 100 ≤ G a 0} with hBdef
  have hAmA : MeasurableSet A := hRm.inter hAm'
  have hBmB : MeasurableSet B := hRm.inter hBm'
  have hVB : volume.real B ≤ (0.07 : ℝ) ^ 5 / (120 * 720) := by
    have hsub : B ⊆ G ⁻¹' {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08 ∧
        (1 : ℝ) / 100 ≤ g 0} := by
      intro a ha
      have h1 := hsub8 ha.1
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at h1 ⊢
      exact ⟨h1.1, h1.2, ha.2⟩
    have hfin : volume (G ⁻¹' {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08 ∧
        (1 : ℝ) / 100 ≤ g 0}) ≠ ⊤ := by
      rw [← Measure.map_apply hmeas hTm, hmap, Measure.smul_apply, hVT]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    calc volume.real B
        ≤ volume.real (G ⁻¹' {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08 ∧
            (1 : ℝ) / 100 ≤ g 0}) := ENNReal.toReal_mono hfin (measure_mono hsub)
      _ = (0.07 : ℝ) ^ 5 / (120 * 720) := by
          rw [Measure.real_def, ← Measure.map_apply hmeas hTm, hmap, Measure.smul_apply,
            smul_eq_mul, hVT, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
            ENNReal.toReal_ofReal (by positivity)]
          ring
  have hVA : volume.real A ≤ ((0.08 : ℝ) ^ 5 - (0.07 : ℝ) ^ 5) / (120 * 720) := by
    have hsub : A ⊆ G ⁻¹' {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08 ∧
        g 0 < (1 : ℝ) / 100} := by
      intro a ha
      have h1 := hsub8 ha.1
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at h1 ⊢
      exact ⟨h1.1, h1.2, ha.2⟩
    have hfin : volume (G ⁻¹' {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08 ∧
        g 0 < (1 : ℝ) / 100}) ≠ ⊤ := by
      rw [← Measure.map_apply hmeas hAm, hmap, Measure.smul_apply, hVAvol]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    calc volume.real A
        ≤ volume.real (G ⁻¹' {g : Fin 5 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ 0.08 ∧
            g 0 < (1 : ℝ) / 100}) := ENNReal.toReal_mono hfin (measure_mono hsub)
      _ = ((0.08 : ℝ) ^ 5 - (0.07 : ℝ) ^ 5) / (120 * 720) := by
          rw [Measure.real_def, ← Measure.map_apply hmeas hAm, hmap, Measure.smul_apply,
            smul_eq_mul, hVAvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
            ENNReal.toReal_ofReal (by positivity)]
          ring
  have hfm : Measurable f := by
    rw [hf]
    fun_prop
  have hpos_den : ∀ a ∈ Region42, 0 < (∏ i, a i) * (1 - ∑ i, a i) := by
    intro a ha
    obtain ⟨h0, h1, ht⟩ := t131_region42_bounds ha
    have hprod : 0 < ∏ i, a i :=
      Finset.prod_pos (fun i _ => lt_of_lt_of_le (by norm_num)
        (t131_region42_alpha_ge a ha i))
    have hlast : 0 < 1 - ∑ i, a i := by linarith
    exact mul_pos hprod hlast
  have hglob : ∀ a ∈ Region42, ‖f a‖ ≤ 1 / ((1 / 10) * (9 / 50) ^ 5) := by
    intro a ha
    have hd := t131_denom_glob ha
    have hp := hpos_den a ha
    rw [hf]
    simp only []
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hp)]
    exact one_div_le_one_div_of_le (by norm_num) hd
  have hcore : ∀ a ∈ Region42, (1 : ℝ) / 100 ≤ G a 0 →
      ‖f a‖ ≤ 1 / ((9 / 50) ^ 4 * (1339 / 72000)) := by
    intro a ha hga
    obtain ⟨hlo, hhi⟩ := hcons a ha hga
    have hd := t131_denom_core ha hlo hhi
    have hp := hpos_den a ha
    rw [hf]
    simp only []
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hp)]
    exact one_div_le_one_div_of_le (by norm_num) hd
  have hvolfin : volume Region42 < ⊤ :=
    lt_of_le_of_lt t131_region42_volume ENNReal.ofReal_lt_top
  have hInt : IntegrableOn f Region42 :=
    IntegrableOn.of_bound (μ := volume) (f := f) hvolfin
      hfm.aestronglyMeasurable.restrict (1 / ((1 / 10) * (9 / 50) ^ 5))
      (by
        rw [ae_restrict_iff' hRm]
        exact Eventually.of_forall fun a ha => hglob a ha)
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro a ha hb
    exact absurd (show G a 0 < (1 : ℝ) / 100 from ha.2)
      (not_lt.mpr (show (1 : ℝ) / 100 ≤ G a 0 from hb.2))
  have hunion : A ∪ B = Region42 := by
    ext a
    constructor
    · rintro (⟨ha, -⟩ | ⟨ha, -⟩) <;> exact ha
    · intro ha
      rcases le_or_gt ((1 : ℝ) / 100) (G a 0) with h | h
      · exact Or.inr ⟨ha, h⟩
      · exact Or.inl ⟨ha, h⟩
  have hIA : ∫ a in A, f a ≤
      (1 / ((1 / 10) * (9 / 50) ^ 5)) * (((0.08 : ℝ) ^ 5 - (0.07 : ℝ) ^ 5) / (120 * 720)) := by
    have hfin : volume A < ⊤ := lt_of_le_of_lt (measure_mono (Set.inter_subset_left)) hvolfin
    have hb : ‖∫ a in A, f a‖ ≤ (1 / ((1 / 10) * (9 / 50) ^ 5)) * volume.real A :=
      norm_setIntegral_le_of_norm_le_const hfin (fun a ha => hglob a ha.1)
    calc ∫ a in A, f a ≤ ‖∫ a in A, f a‖ := le_abs_self _
      _ ≤ (1 / ((1 / 10) * (9 / 50) ^ 5)) * volume.real A := hb
      _ ≤ (1 / ((1 / 10) * (9 / 50) ^ 5)) *
          (((0.08 : ℝ) ^ 5 - (0.07 : ℝ) ^ 5) / (120 * 720)) :=
          mul_le_mul_of_nonneg_left hVA (by norm_num)
  have hIB : ∫ a in B, f a ≤
      (1 / ((9 / 50) ^ 4 * (1339 / 72000))) * ((0.07 : ℝ) ^ 5 / (120 * 720)) := by
    have hfin : volume B < ⊤ := lt_of_le_of_lt (measure_mono (Set.inter_subset_left)) hvolfin
    have hb : ‖∫ a in B, f a‖ ≤ (1 / ((9 / 50) ^ 4 * (1339 / 72000))) * volume.real B :=
      norm_setIntegral_le_of_norm_le_const hfin (fun a ha => hcore a ha.1 ha.2)
    calc ∫ a in B, f a ≤ ‖∫ a in B, f a‖ := le_abs_self _
      _ ≤ (1 / ((9 / 50) ^ 4 * (1339 / 72000))) * volume.real B := hb
      _ ≤ (1 / ((9 / 50) ^ 4 * (1339 / 72000))) * ((0.07 : ℝ) ^ 5 / (120 * 720)) :=
          mul_le_mul_of_nonneg_left hVB (by norm_num)
  have hsplit : ∫ a in Region42, f a = (∫ a in A, f a) + (∫ a in B, f a) := by
    have h := setIntegral_union (f := f) hdisj hBmB
      (hInt.mono_set (fun x hx => hx.1)) (hInt.mono_set (fun x hx => hx.1))
    rw [hunion] at h
    exact h
  have hnum : (1 / ((1 / 10) * (9 / 50) ^ 5)) * (((0.08 : ℝ) ^ 5 - (0.07 : ℝ) ^ 5) / (120 * 720)) +
      (1 / ((9 / 50) ^ 4 * (1339 / 72000))) * ((0.07 : ℝ) ^ 5 / (120 * 720)) < 2 / 10 ^ 6 := by
    norm_num
  have hmain : ∫ a in Region42, f a < 2 / 10 ^ 6 := by
    rw [hsplit]
    exact lt_of_le_of_lt (add_le_add hIA hIB) hnum
  exact hmain

/-- LEAF: P0069 page 42, the density of one discarded C5 region, Lemma 28 and the sentence
before the integral display. Class HARD. On I1 the variables of a region inside Region42 are
six primes n1 at most n6 with n6 below x to the power 0.18, at most n5 squared, so the
I1 density is the integral of 1 over alpha1 to alpha5 times 1 minus their sum over the
region, by the prime number theorem with the Siegel Walfisz error in n6, at most the
integral over Region42. The region is a closed polytope, as the paper's regions are. -/
theorem leaf_discarded_c5_density (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ReferenceDensity v (section4SiftedFamily (fun x k => -buchstabSum 5 D c5Cut x k)) := by
  sorry

/-- LEAF: P0069 page 42, the divisor bound for one discarded C5 sum. Class MEDIUM. A nonzero
term has n1 to n5 prime, since Region42 forces every alpha i to be at least 0.10, and
ordered, so the term is fixed by the divisor of k that is the product of n1 to n5, by unique factorization. Each
term has absolute value at most 1, so the sum is at most the number of divisors of k. -/
theorem leaf_discarded_c5_divisor_bound (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) (x : ℝ) (k : ℕ) :
    |buchstabSum 5 D c5Cut x k| ≤ ((k.divisors.card : ℕ) : ℝ) := by
  classical
  unfold buchstabSum
  change |∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
      (fun n => ∏ i, n i = k ∧ D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x)),
      (-1 : ℝ) ^ 5 * ∏ i, roughIndicator (n i) ⌈c5Cut n i⌉₊| ≤ ((k.divisors.card : ℕ) : ℝ)
  by_cases hk : k = 0
  · subst hk
    rw [Nat.divisors_zero]
    simp
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    by_cases hL : Real.log x ≤ 0
    · have hF : (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
          (fun n => ∏ i, n i = k ∧ D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n hn hn2
        obtain ⟨hprod, hD'⟩ := hn2
        have hdiv := Fintype.mem_piFinset.mp hn
        have hpos : ∀ i, 1 ≤ n i := fun i =>
          Nat.one_le_iff_ne_zero.mpr fun h => by
            have hmem := (Nat.mem_divisors.mp (hdiv i)).1
            rw [h, Nat.zero_dvd] at hmem
            exact hk hmem
        have hreg := hD _ hD'
        simp only [Set.mem_ofPred_eq, Fin.sum_univ_five] at hreg
        obtain ⟨h01, h12, h23, h34, h41, h18, hA, hA2⟩ := hreg
        rcases eq_or_lt_of_le hL with hL0 | hLneg
        · have hα : ∀ (i : Fin 5), Real.log (n i.castSucc : ℝ) / Real.log x = 0 := fun i => by
            rw [hL0]; simp
          rw [hα 0, hα 1, hα 2] at hA
          linarith
        · have hα : ∀ (i : Fin 5), Real.log (n i.castSucc : ℝ) / Real.log x ≤ 0 := fun i =>
            div_nonpos_of_nonneg_of_nonpos
              (Real.log_nonneg (by exact_mod_cast hpos (Fin.castSucc i))) hLneg.le
          linarith [hα 0, hα 1, hα 2, hA]
      rw [hF, Finset.sum_empty, abs_zero]
      exact Nat.cast_nonneg _
    · push_neg at hL
      set F := (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
          fun n => ∏ i, n i = k ∧ D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x)
        with hFdef
      set G := F.filter (fun n => ∏ i : Fin 6, roughIndicator (n i) ⌈c5Cut n i⌉₊ ≠ 0) with hGdef
      have hbound1 : ∀ n ∈ F,
          |(-1 : ℝ) ^ 5 * ∏ i : Fin 6, roughIndicator (n i) ⌈c5Cut n i⌉₊| ≤ 1 := by
        intro n _
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod]
        exact Finset.prod_le_one₀
          (fun i _ => abs_nonneg _)
          (fun i _ => ((abs_of_nonneg (roughIndicator_mem _ _).1).le).trans
            (roughIndicator_mem _ _).2)
      have hb : |∑ n ∈ F, (-1 : ℝ) ^ 5 * ∏ i : Fin 6, roughIndicator (n i) ⌈c5Cut n i⌉₊|
          ≤ (G.card : ℝ) := by
        have hGsub : G ⊆ F := by
          intro n hn
          exact (Finset.mem_filter.mp (hGdef ▸ hn)).1
        calc |∑ n ∈ F, (-1 : ℝ) ^ 5 * ∏ i : Fin 6, roughIndicator (n i) ⌈c5Cut n i⌉₊|
            ≤ ∑ n ∈ F, |(-1 : ℝ) ^ 5 * ∏ i : Fin 6, roughIndicator (n i) ⌈c5Cut n i⌉₊| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ n ∈ G, |(-1 : ℝ) ^ 5 * ∏ i : Fin 6, roughIndicator (n i) ⌈c5Cut n i⌉₊| := by
              refine (Finset.sum_subset hGsub ?_).symm
              intro n hnF hnG
              have hq0 : ∏ i : Fin 6, roughIndicator (n i) ⌈c5Cut n i⌉₊ = 0 := by
                by_contra h
                exact hnG (Finset.mem_filter.mpr ⟨hnF, h⟩)
              rw [hq0]; simp
          _ ≤ ∑ n ∈ G, 1 :=
              Finset.sum_le_sum fun n hn => hbound1 n (hGsub hn)
          _ = (G.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      -- the map n ↦ product of the first five entries lands in k.divisors
      have hGdiv : ∀ n ∈ G, (∏ i : Fin 5, n i.castSucc) ∈ k.divisors := by
        intro n hn
        obtain ⟨hnF, -⟩ := Finset.mem_filter.mp (hGdef ▸ hn)
        rw [hFdef, Finset.mem_filter, Fintype.mem_piFinset] at hnF
        obtain ⟨hnF, hprod, -⟩ := hnF
        have hd : (∏ i : Fin 5, n i.castSucc) * n (Fin.last 5) = k := by
          rw [← hprod]; exact (Fin.prod_univ_castSucc n).symm
        exact Nat.mem_divisors.mpr ⟨⟨n (Fin.last 5), hd.symm⟩, hk⟩
      -- and it is injective on the nonzero terms
      have hinj : Set.InjOn (fun n => ∏ i : Fin 5, n i.castSucc) (G : Set (Fin 6 → ℕ)) := by
        intro n hn m hm h
        rw [Finset.mem_coe, hGdef, Finset.mem_filter] at hn hm
        obtain ⟨hnF, hq_n⟩ := hn
        obtain ⟨hmF, hq_m⟩ := hm
        rw [hFdef, Finset.mem_filter, Fintype.mem_piFinset] at hnF hmF
        obtain ⟨hnF, hprod_n, hD_n⟩ := hnF
        obtain ⟨hmF, hprod_m, hD_m⟩ := hmF
        have hpos : ∀ i, 1 ≤ n i := fun i => Nat.one_le_iff_ne_zero.mpr fun h0 => by
          have hd0 := (Nat.mem_divisors.mp (hnF i)).1
          rw [h0, Nat.zero_dvd] at hd0
          exact hk hd0
        have hposm : ∀ i, 1 ≤ m i := fun i => Nat.one_le_iff_ne_zero.mpr fun h0 => by
          have hd0 := (Nat.mem_divisors.mp (hmF i)).1
          rw [h0, Nat.zero_dvd] at hd0
          exact hk hd0
        have hprime_n : ∀ i : Fin 5, Nat.Prime (n i.castSucc) := by
          intro i
          have hfac : roughIndicator (n i.castSucc) ⌈c5Cut n i.castSucc⌉₊ ≠ 0 :=
            Finset.prod_ne_zero_iff.mp hq_n i.castSucc (Finset.mem_univ _)
          have hc : ⌈c5Cut n i.castSucc⌉₊ = n i.castSucc := by
            show ⌈if i.castSucc = Fin.last 5 then ((n 4 : ℕ) : ℝ) else
              ((n i.castSucc : ℕ) : ℝ)⌉₊ = n i.castSucc
            rw [if_neg (Fin.castSucc_ne_last i)]
            exact Nat.ceil_natCast _
          rw [hc] at hfac
          have hr1 : roughIndicator (n i.castSucc) (n i.castSucc) = 1 := by
            unfold roughIndicator at hfac ⊢
            by_cases hcond : n i.castSucc = 1 ∨ n i.castSucc ≤ (n i.castSucc).minFac
            · simp [hcond]
            · simp [hcond] at hfac
          have hge : (1 / 10 : ℝ) ≤ Real.log (n i.castSucc : ℝ) / Real.log x :=
            region42_alpha_ge _ (hD _ hD_n) i
          have hlog : 0 < Real.log (n i.castSucc : ℝ) := by
            have h1 : (1 / 10 : ℝ) * Real.log x ≤ Real.log (n i.castSucc : ℝ) :=
              (le_div_iff₀ hL).mp hge
            have h2 : (0 : ℝ) < (1 / 10) * Real.log x := by positivity
            linarith
          have hu1r : 1 < (n i.castSucc : ℝ) := (Real.log_pos_iff (by positivity)).mp hlog
          have hu1 : 1 < n i.castSucc := by exact_mod_cast hu1r
          have une1 : n i.castSucc ≠ 1 := ne_of_gt hu1
          have hcond' : n i.castSucc = 1 ∨ n i.castSucc ≤ (n i.castSucc).minFac := by
            unfold roughIndicator at hr1
            by_cases hcond : n i.castSucc = 1 ∨ n i.castSucc ≤ (n i.castSucc).minFac
            · exact hcond
            · simp [hcond] at hr1
          rcases hcond' with hone | hle
          · exact absurd hone une1
          · exact Nat.prime_def_minFac.mpr ⟨by omega,
              le_antisymm (Nat.minFac_le (by omega)) hle⟩
        have hprime_m : ∀ i : Fin 5, Nat.Prime (m i.castSucc) := by
          intro i
          have hfac : roughIndicator (m i.castSucc) ⌈c5Cut m i.castSucc⌉₊ ≠ 0 :=
            Finset.prod_ne_zero_iff.mp hq_m i.castSucc (Finset.mem_univ _)
          have hc : ⌈c5Cut m i.castSucc⌉₊ = m i.castSucc := by
            show ⌈if i.castSucc = Fin.last 5 then ((m 4 : ℕ) : ℝ) else
              ((m i.castSucc : ℕ) : ℝ)⌉₊ = m i.castSucc
            rw [if_neg (Fin.castSucc_ne_last i)]
            exact Nat.ceil_natCast _
          rw [hc] at hfac
          have hr1 : roughIndicator (m i.castSucc) (m i.castSucc) = 1 := by
            unfold roughIndicator at hfac ⊢
            by_cases hcond : m i.castSucc = 1 ∨ m i.castSucc ≤ (m i.castSucc).minFac
            · simp [hcond]
            · simp [hcond] at hfac
          have hge : (1 / 10 : ℝ) ≤ Real.log (m i.castSucc : ℝ) / Real.log x :=
            region42_alpha_ge _ (hD _ hD_m) i
          have hlog : 0 < Real.log (m i.castSucc : ℝ) := by
            have h1 : (1 / 10 : ℝ) * Real.log x ≤ Real.log (m i.castSucc : ℝ) :=
              (le_div_iff₀ hL).mp hge
            have h2 : (0 : ℝ) < (1 / 10) * Real.log x := by positivity
            linarith
          have hu1r : 1 < (m i.castSucc : ℝ) := (Real.log_pos_iff (by positivity)).mp hlog
          have hu1 : 1 < m i.castSucc := by exact_mod_cast hu1r
          have une1 : m i.castSucc ≠ 1 := ne_of_gt hu1
          have hcond' : m i.castSucc = 1 ∨ m i.castSucc ≤ (m i.castSucc).minFac := by
            unfold roughIndicator at hr1
            by_cases hcond : m i.castSucc = 1 ∨ m i.castSucc ≤ (m i.castSucc).minFac
            · exact hcond
            · simp [hcond] at hr1
          rcases hcond' with hone | hle
          · exact absurd hone une1
          · exact Nat.prime_def_minFac.mpr ⟨by omega,
              le_antisymm (Nat.minFac_le (by omega)) hle⟩
        have hreg_n := hD _ hD_n
        have hreg_m := hD _ hD_m
        simp only [Set.mem_ofPred_eq, Fin.sum_univ_five] at hreg_n hreg_m
        obtain ⟨h01n, h12n, h23n, h34n, -, -, -, -⟩ := hreg_n
        obtain ⟨h01m, h12m, h23m, h34m, -, -, -, -⟩ := hreg_m
        have hαle_n : ∀ i j : Fin 5, i ≤ j →
            Real.log (n i.castSucc : ℝ) / Real.log x ≤
              Real.log (n j.castSucc : ℝ) / Real.log x := by
          intro i j hij
          fin_cases i <;> fin_cases j <;>
            first
              | exact absurd hij (by decide)
              | exact le_refl _
              | exact h01n
              | exact h12n
              | exact h23n
              | exact h34n
              | exact le_trans h01n h12n
              | exact le_trans h01n (le_trans h12n h23n)
              | exact le_trans h01n (le_trans h12n (le_trans h23n h34n))
              | exact le_trans h12n h23n
              | exact le_trans h12n (le_trans h23n h34n)
              | exact le_trans h23n h34n
        have hαle_m : ∀ i j : Fin 5, i ≤ j →
            Real.log (m i.castSucc : ℝ) / Real.log x ≤
              Real.log (m j.castSucc : ℝ) / Real.log x := by
          intro i j hij
          fin_cases i <;> fin_cases j <;>
            first
              | exact absurd hij (by decide)
              | exact le_refl _
              | exact h01m
              | exact h12m
              | exact h23m
              | exact h34m
              | exact le_trans h01m h12m
              | exact le_trans h01m (le_trans h12m h23m)
              | exact le_trans h01m (le_trans h12m (le_trans h23m h34m))
              | exact le_trans h12m h23m
              | exact le_trans h12m (le_trans h23m h34m)
              | exact le_trans h23m h34m
        have hum_n : Monotone (fun i : Fin 5 => n i.castSucc) := by
          intro i j hij
          have h1 := hαle_n i j hij
          rw [div_le_div_iff_of_pos_right hL] at h1
          exact_mod_cast (Real.log_le_log_iff
            (by exact_mod_cast hpos (Fin.castSucc i))
            (by exact_mod_cast hpos (Fin.castSucc j))).mp h1
        have hvm : Monotone (fun i : Fin 5 => m i.castSucc) := by
          intro i j hij
          have h1 := hαle_m i j hij
          rw [div_le_div_iff_of_pos_right hL] at h1
          exact_mod_cast (Real.log_le_log_iff
            (by exact_mod_cast hposm (Fin.castSucc i))
            (by exact_mod_cast hposm (Fin.castSucc j))).mp h1
        have huv := prime_mono_prod_eq_fin hprime_n hprime_m hum_n hvm h
        have hd_n : (∏ i : Fin 5, n i.castSucc) * n (Fin.last 5) = k := by
          rw [← hprod_n]; exact (Fin.prod_univ_castSucc n).symm
        have hd_m : (∏ i : Fin 5, m i.castSucc) * m (Fin.last 5) = k := by
          rw [← hprod_m]; exact (Fin.prod_univ_castSucc m).symm
        have hd0 : (∏ i : Fin 5, n i.castSucc) ≠ 0 := by
          intro h0
          rw [h0, Nat.zero_mul] at hd_n
          exact hk hd_n.symm
        have h' : (∏ i : Fin 5, n i.castSucc) = (∏ i : Fin 5, m i.castSucc) := h
        rw [← h'] at hd_m
        have hlast : n (Fin.last 5) = m (Fin.last 5) :=
          Nat.mul_left_cancel (Nat.pos_of_ne_zero hd0) (hd_n.trans hd_m.symm)
        funext i
        fin_cases i
        · exact congrFun huv ⟨0, by omega⟩
        · exact congrFun huv ⟨1, by omega⟩
        · exact congrFun huv ⟨2, by omega⟩
        · exact congrFun huv ⟨3, by omega⟩
        · exact congrFun huv ⟨4, by omega⟩
        · exact hlast
      have hIm : G.image (fun n => ∏ i : Fin 5, n i.castSucc) ⊆ k.divisors := by
        intro d hd
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hd
        exact hGdiv n hn
      have hcard : G.card ≤ k.divisors.card := by
        have h1 := Finset.card_image_of_injOn hinj
        rw [← h1]
        exact Finset.card_le_card hIm
      calc |∑ n ∈ F, (-1 : ℝ) ^ 5 * ∏ i : Fin 6, roughIndicator (n i) ⌈c5Cut n i⌉₊|
          ≤ (G.card : ℝ) := hb
        _ ≤ ((k.divisors.card : ℕ) : ℝ) := by exact_mod_cast hcard

/-- LEAF: P0069 pages 41 and 42, the construction of c1: the final identity for rho of k on
page 41, Lemma 17 c to reach C5, Lemma 28 for the discarded C5, at most a dozen of them in
Region42, the discarded C7 where 4.2 is unavailable, and display 4.1 of page 24 for the
tapered kept family by Theorem 4 and Lemmas 10, 12 to 17. Class HARD. The budget 7 times
10 to the minus 5 for the seven dimensional integrals is the part of 0.0001 left after the
dozen C5 integrals of leaf_page42_integral_bound; the paper says only that they are so
small, see the QUESTION in the notes. -/
theorem leaf_upper_kept_construction (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε)
    (hε10 : ε ≤ 1 / 10) :
    ∃ (D5 : Fin 12 → (Fin 5 → ℝ) → Prop) (D7 : (Fin 7 → ℝ) → Prop)
      (z7 : (Fin 8 → ℕ) → Fin 8 → ℝ),
      (∀ r, (∀ α, D5 r α → α ∈ Region42) ∧
        ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
          ∀ α, D5 r α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) ∧
      (∃ C : ℝ, ∀ x k, |buchstabSum 7 D7 z7 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ)) ∧
      (∃ v7 : ℝ, 0 ≤ v7 ∧ v7 < 7 / 10 ^ 5 ∧
        ReferenceDensity v7 (section4SiftedFamily (fun x k => -buchstabSum 7 D7 z7 x k))) ∧
      MeanValue41 ε (fun x k =>
        (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) *
        section4SiftedFamily (fun x k => primeWeight k +
          ((if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k) +
            ((∑ r, -buchstabSum 5 (D5 r) c5Cut x k) + -buchstabSum 7 D7 z7 x k))) x k) := by
  sorry

/-! ### PROVED glue -/

/-- Display 4.25, a sum of odd depth is minus a sum of products of psi values, so it is at
most 0 and may be discarded in an upper bound. PROVED. -/
theorem buchstabSum_nonpos_of_odd {j : ℕ} (hj : Odd j) (R : (Fin j → ℝ) → Prop)
    (z : (Fin (j + 1) → ℕ) → Fin (j + 1) → ℝ) (x : ℝ) (k : ℕ) :
    buchstabSum j R z x k ≤ 0 := by
  unfold buchstabSum
  apply Finset.sum_nonpos
  intro n _
  rw [hj.neg_one_pow, neg_one_mul, neg_nonpos]
  exact Finset.prod_nonneg (fun i _ => (roughIndicator_mem _ _).1)

/-- The zero family has I1 density 0. PROVED. -/
theorem referenceDensity_zero : ReferenceDensity 0 (fun _ _ => 0) := by
  intro A _
  refine ⟨0, 0, fun x _ q _ _ χ => ?_⟩
  simp [referenceAverage]

/-- Reference densities add over a finite family. PROVED from
`Decomp312aSupplyAdd.referenceDensity_add`. -/
theorem referenceDensity_finset_sum {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (a : ι → ℝ → ℕ → ℝ) (h : ∀ i ∈ s, ReferenceDensity (u i) (a i)) :
    ReferenceDensity (∑ i ∈ s, u i) (fun x k => ∑ i ∈ s, a i x k) := by
  induction s using Finset.induction_on with
  | empty =>
      simpa using referenceDensity_zero
  | insert i s hi ih =>
      have h1 := h i (Finset.mem_insert_self i s)
      have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      have h3 := Decomp312aSupplyAdd.referenceDensity_add h1 h2
      rw [Finset.sum_insert hi]
      have e : (fun x k => ∑ j ∈ insert i s, a j x k) =
          (fun x k => a i x k + ∑ j ∈ s, a j x k) := by
        funext x k
        rw [Finset.sum_insert hi]
      rw [e]
      exact h3

/-- For large `x` the left end of I1 is at least 3x/4. PROVED, verbatim transplant of
`Decomp312bFeed1122.t131_eventually_left_end_I1`, whose file is not imported. -/
theorem eventually_left_end_I1 :
    ∀ᶠ x : ℝ in atTop, 3 / 4 * x ≤ x - referenceWidth x := by
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hL3 : 1 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have he : Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ Real.exp (-3) :=
    Real.exp_le_exp.mpr (by linarith)
  have h3 : (4 : ℝ) ≤ Real.exp 3 := by
    have := Real.add_one_le_exp (3 : ℝ); linarith
  have hm3 : Real.exp (-3) ≤ 1 / 4 := by
    rw [Real.exp_neg]
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h3
  have hw : referenceWidth x ≤ x * (1 / 4) := by
    unfold referenceWidth
    exact mul_le_mul_of_nonneg_left (he.trans hm3) hx0.le
  linarith

/-- P0069 page 41, rho of k is the prime indicator on 2 at most k at most x, so the excess
E2 vanishes there. PROVED from `MinorantDefs1208.lowerRho_le_primeWeight`. -/
theorem e2_eq_zero {x : ℝ} {k : ℕ} (hk2 : 2 ≤ k) (hkx : (k : ℝ) ≤ x) :
    (if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k) = 0 := by
  rw [if_neg (by omega)]
  by_cases hp : k.Prime
  · have : primeWeight k = 1 := by unfold primeWeight; simp [hp]
    rw [this, sub_self, zero_mul]
  · have h0 : primeWeight k = 0 := by unfold primeWeight; simp [hp]
    have hle := lowerRho_le_primeWeight hk2 hkx
    have hge := (roughIndicator_mem k (topCut x)).1
    have : lowerRho x k = 0 := by
      rw [h0] at hle
      unfold lowerRho at *
      linarith
    rw [this, mul_zero]

/-- P0069 page 41, the excess E2 of rho over the prime indicator has I1 density 0, since I1
lies in 2 at most k at most x for large x. PROVED. -/
theorem e2_density_zero :
    ReferenceDensity 0 (section4SiftedFamily
      (fun x k => if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k)) := by
  intro A _
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (eventually_left_end_I1.and (eventually_ge_atTop (4 : ℝ)))
  refine ⟨0, X, fun x hx q _ _ χ => ?_⟩
  obtain ⟨hI1, hx4⟩ := hX x hx
  have hzero : referenceAverage (section4SiftedFamily
      (fun x k => if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k)) x χ = 0 := by
    unfold referenceAverage
    rw [Finset.sum_eq_zero, zero_div]
    intro k hk
    have hk' := Finset.mem_Ioc.mp hk
    have h3 : 3 ≤ ⌊x - referenceWidth x⌋₊ := by
      apply Nat.le_floor
      push_cast
      linarith
    have hk2 : 2 ≤ k := by omega
    have hkx : (k : ℝ) ≤ x := by
      have := Nat.floor_le (show (0 : ℝ) ≤ x by linarith)
      have hk3 : (k : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hk'.2
      linarith
    unfold section4SiftedFamily
    simp only []
    rw [e2_eq_zero hk2 hkx]
    simp
  rw [hzero]
  simp

/-- The page 41 excess E2 is nonnegative and at most the number of divisors. PROVED. -/
theorem e2_bounds (x : ℝ) (k : ℕ) :
    0 ≤ (if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k) ∧
      |(if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k)| ≤
        ((k.divisors.card : ℕ) : ℝ) := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [if_neg hk]
    have hpw : 0 ≤ primeWeight k ∧ primeWeight k ≤ 1 := by
      unfold primeWeight; split_ifs <;> norm_num
    have hr := roughIndicator_mem k (topCut x)
    have hnn : 0 ≤ (1 - primeWeight k) * lowerRho x k :=
      mul_nonneg (by linarith) (by unfold lowerRho; exact hr.1)
    refine ⟨hnn, ?_⟩
    rw [abs_of_nonneg hnn]
    have hle1 : (1 - primeWeight k) * lowerRho x k ≤ 1 := by
      have : lowerRho x k ≤ 1 := by unfold lowerRho; exact hr.2
      have h0 : 0 ≤ lowerRho x k := by unfold lowerRho; exact hr.1
      nlinarith
    have hd : 1 ≤ k.divisors.card :=
      Finset.card_pos.mpr ⟨k, Nat.mem_divisors_self k hk⟩
    have hd' : (1 : ℝ) ≤ ((k.divisors.card : ℕ) : ℝ) := by exact_mod_cast hd
    linarith

/-! ### Assembly -/

/-- The exact statement of `Decomp312bFeed1122.t131_leaf_upper_discarded_excess`, PROVED from
the four LEAF pieces above, with D equal to E2 plus the dozen discarded C5 sums plus the
discarded C7 sum, v equal to the sum of their densities, below
0 plus 12 times 2 times 10 to the minus 6 plus 7 times 10 to the minus 5. -/
theorem t131_leaf_upper_discarded_excess_of_leaves (h4 : Thm4.Theorem4Paper) (ε : ℝ)
    (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    ∃ (v : ℝ) (D : ℝ → ℕ → ℝ),
      0 ≤ v ∧ v < 0.0001 ∧
      (∀ x k, 0 ≤ D x k) ∧
      (∃ C : ℝ, ∀ x k, |D x k| ≤ C * ((k.divisors.card : ℕ) : ℝ)) ∧
      ReferenceDensity v (section4SiftedFamily D) ∧
      MeanValue41 ε (fun x k =>
        (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) *
        section4SiftedFamily (fun x k => primeWeight k + D x k) x k) := by
  obtain ⟨D5, D7, z7, hD5, ⟨C7, hC7⟩, ⟨v7, hv70, hv7, hd7⟩, hmv⟩ :=
    leaf_upper_kept_construction h4 ε hε hε10
  have hB := fun r => leaf_discarded_c5_density (D5 r) (hD5 r).1 (hD5 r).2
  choose v5 hv50 hv5I hv5d using hB
  set I5 := ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) with hI5
  have hI := leaf_page42_integral_bound
  rw [← hI5] at hI
  have hsum5 : ∑ r, v5 r ≤ 12 * I5 := by
    calc ∑ r, v5 r ≤ ∑ _r : Fin 12, I5 := Finset.sum_le_sum (fun r _ => hv5I r)
      _ = 12 * I5 := by simp
  have hsum50 : 0 ≤ ∑ r, v5 r := Finset.sum_nonneg (fun r _ => hv50 r)
  refine ⟨0 + ((∑ r, v5 r) + v7),
    fun x k => (if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k) +
      ((∑ r, -buchstabSum 5 (D5 r) c5Cut x k) + -buchstabSum 7 D7 z7 x k),
    by linarith, by norm_num; linarith, ?_, ?_, ?_, hmv⟩
  · intro x k
    have h2 := (e2_bounds x k).1
    have h5 : 0 ≤ ∑ r, -buchstabSum 5 (D5 r) c5Cut x k := Finset.sum_nonneg (fun r _ =>
      neg_nonneg.mpr (buchstabSum_nonpos_of_odd ⟨2, rfl⟩ _ _ x k))
    have h7 : 0 ≤ -buchstabSum 7 D7 z7 x k :=
      neg_nonneg.mpr (buchstabSum_nonpos_of_odd ⟨3, rfl⟩ _ _ x k)
    linarith
  · refine ⟨1 + 12 + C7, fun x k => ?_⟩
    have h2 := (e2_bounds x k).2
    have h5 : |∑ r, -buchstabSum 5 (D5 r) c5Cut x k| ≤
        12 * ((k.divisors.card : ℕ) : ℝ) := by
      calc |∑ r, -buchstabSum 5 (D5 r) c5Cut x k|
          ≤ ∑ r, |-buchstabSum 5 (D5 r) c5Cut x k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : Fin 12, ((k.divisors.card : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro r _
            rw [abs_neg]
            exact leaf_discarded_c5_divisor_bound (D5 r) (hD5 r).1 x k
        _ = 12 * ((k.divisors.card : ℕ) : ℝ) := by simp
    have h7 := hC7 x k
    rw [← abs_neg] at h7
    have t1 := abs_add_le (if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k)
      ((∑ r, -buchstabSum 5 (D5 r) c5Cut x k) + -buchstabSum 7 D7 z7 x k)
    have t2 := abs_add_le (∑ r, -buchstabSum 5 (D5 r) c5Cut x k) (-buchstabSum 7 D7 z7 x k)
    show |(if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k) +
          ((∑ r, -buchstabSum 5 (D5 r) c5Cut x k) + -buchstabSum 7 D7 z7 x k)| ≤
        (1 + 12 + C7) * ((k.divisors.card : ℕ) : ℝ)
    rw [add_mul, add_mul, one_mul]
    linarith
  · have hd5 := referenceDensity_finset_sum Finset.univ v5
      (fun r => section4SiftedFamily (fun x k => -buchstabSum 5 (D5 r) c5Cut x k))
      (fun r _ => hv5d r)
    have hall := Decomp312aSupplyAdd.referenceDensity_add e2_density_zero
      (Decomp312aSupplyAdd.referenceDensity_add hd5 hd7)
    have e : section4SiftedFamily
        (fun x k => (if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k) +
          ((∑ r, -buchstabSum 5 (D5 r) c5Cut x k) + -buchstabSum 7 D7 z7 x k)) =
        (fun x k => section4SiftedFamily
            (fun x k => if k = 0 then 0 else (1 - primeWeight k) * lowerRho x k) x k +
          ((∑ r, section4SiftedFamily
              (fun x k => -buchstabSum 5 (D5 r) c5Cut x k) x k) +
            section4SiftedFamily (fun x k => -buchstabSum 7 D7 z7 x k) x k)) := by
      funext x k
      simp only [section4SiftedFamily]
      rw [← Finset.sum_mul]
      ring
    rw [e]
    exact hall

end LeanLab.BHP1997.T131DiscardedSplit1208

#print axioms LeanLab.BHP1997.T131DiscardedSplit1208.buchstabSum_nonpos_of_odd
#print axioms LeanLab.BHP1997.T131DiscardedSplit1208.referenceDensity_zero
#print axioms LeanLab.BHP1997.T131DiscardedSplit1208.referenceDensity_finset_sum
#print axioms LeanLab.BHP1997.T131DiscardedSplit1208.eventually_left_end_I1
#print axioms LeanLab.BHP1997.T131DiscardedSplit1208.e2_eq_zero
#print axioms LeanLab.BHP1997.T131DiscardedSplit1208.e2_density_zero
#print axioms LeanLab.BHP1997.T131DiscardedSplit1208.e2_bounds
#print axioms LeanLab.BHP1997.T131DiscardedSplit1208.t131_leaf_upper_discarded_excess_of_leaves
