import LeanLab.ChenDoubleSieve.Decomp587i
import LeanLab.ChenDoubleSieve.Task587CapChain1122

/-!
Split of `r2j16_short` from `LeanLab.ChenDoubleSieve.Decomp587i`.
Wu 2004 Lemma 5.2 page 26, D2,16, Table 1 row 3 page 30. Source: https://arxiv.org/abs/0705.1652.
The window two to seven halves for phi is cut at 421 / 200 and 221 / 100.
Above 221 / 100 the kernel argument is at least 13 / 10 on the whole box, so a uniform cap
78 / 100 on Buchstab's function and the exact reciprocal polynomial moment close it;
that glue is proved here. The cap and the two low windows are the LEAFs.
AI wrote the Lean code. Binary Goldbach is open.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
open Real Set Finset MeasureTheory
namespace LeanLab.ChenDoubleSieve.Task587.SplitR2J16
open Wu04Functional

/-- Buchstab function cap, Wu 2004 Lemma 2.10 page 9 with the numerical values of
omega used for Lemma 5.2 page 26, D2,16, Table 1 row 3 page 30. For u at least 13 / 10 one has omega u at most
78 / 100; numerically the last crossing of this level is below 13 / 10 and omega tends to
exp of minus gamma, about 0.5615. PROVED in Task587CapChain1122. -/
theorem omega_cap {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : (13 / 10 : ℝ) ≤ u) :
    ω u ≤ (78 / 100 : ℝ) :=
  CapChain.cap_78 hω hu

/-- The low-window kernel argument lies between `4 / 5` and `40827 / 20000`. -/
private theorem low_argument_range {φ : ℝ} (hφ : 2 ≤ φ) (hφtop : φ ≤ (421 / 200 : ℝ))
    {x : Fin 4 → ℝ}
    (hx : x ∈ domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ))) :
    (φ - ∑ j, x j) / x 2 ∈ Icc (4 / 5 : ℝ) (40827 / 20000) := by
  have hl (j : Fin 4) : (0 : ℝ) < r2j16_lo j := by
    fin_cases j <;> norm_num [r2j16_lo]
  constructor
  · apply Task562.argument_ge_of_box (2 : Fin 4) (a := 4 / 5) (P := 2)
      (lo := fun j => (r2j16_lo j : ℝ)) (hi := fun j => (r2j16_hi j : ℝ))
      (by norm_num) ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩
      ((hl 2).trans_le (hx.2 2).1) hφ
    norm_num [r2j16_hi, Fin.sum_univ_four]
  · apply Task562.argument_le_of_box (2 : Fin 4) (b := 40827 / 20000) (P := 421 / 200)
      (lo := fun j => (r2j16_lo j : ℝ)) (hi := fun j => (r2j16_hi j : ℝ))
      (by norm_num) ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩
      ((hl 2).trans_le (hx.2 2).1) hφtop
    norm_num [r2j16_lo, Fin.sum_univ_four]

/-- A rational cap on the short part of the explicit two-to-three branch. -/
private theorem low_omega_cap {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (hu : u ∈ Icc (2 : ℝ) (40827 / 20000)) : ω u ≤ (20827 / 40827 : ℝ) := by
  have hlog := Real.log_le_sub_one_of_pos (show 0 < u - 1 by linarith [hu.1])
  have hb : 1 + (u - 2) ≤ (20827 / 40827 : ℝ) * u := by
    nlinarith [hu.2]
  rw [Wu04Buchstab.formula_two_three hω ⟨hu.1, by linarith [hu.2]⟩,
    div_le_iff₀ (by linarith [hu.1] : 0 < u)]
  linarith

/-- The elementary partial-fraction antiderivative used after integrating out the last
coordinate. -/
private theorem low_partial_fraction {v S a b : ℝ} (hS : 0 < S) (ha : 0 < a)
    (hb : a ≤ b) (hbS : b < S) :
    (∫ w in a..b, v / (w * (S - w))) =
      (v / S) * ((Real.log b - Real.log (S - b)) - (Real.log a - Real.log (S - a))) := by
  let F : ℝ → ℝ := fun w => (v / S) * (Real.log w - Real.log (S - w))
  have hderiv : ∀ w ∈ Set.Ioo a b,
      HasDerivAt F (v / (w * (S - w))) w := by
    intro w hw
    have hw0 : 0 < w := lt_of_lt_of_le ha hw.1.le
    have hwS : 0 < S - w := by linarith [hw.2, hbS]
    have h1 := (hasDerivAt_id w).log hw0.ne'
    have h2 := ((hasDerivAt_const w S).sub (hasDerivAt_id w)).log hwS.ne'
    dsimp [F]
    convert (h1.sub h2).const_mul (v / S) using 1
    · ext y
      simp only [Pi.sub_apply, id_eq]
    · simp only [Pi.sub_apply, id_eq]
      field_simp [hw0.ne', hwS.ne', hS.ne']
      ring
  have hcont : ContinuousOn F (Set.Icc a b) := by
    apply ContinuousOn.const_mul
    apply ContinuousOn.sub
    · exact continuousOn_id.log (fun w hw => (lt_of_lt_of_le ha hw.1).ne')
    · exact (continuousOn_const.sub continuousOn_id).log (fun w hw => by
        change S - w ≠ 0
        linarith [hw.2, hbS])
  have hcont' : ContinuousOn (fun w => v / (w * (S - w))) (Set.uIcc a b) := by
    apply ContinuousOn.div continuousOn_const
    · fun_prop
    · intro w hw
      rw [Set.uIcc_of_le hb] at hw
      have hw0 : 0 < w := lt_of_lt_of_le ha hw.1
      have hwS : 0 < S - w := by linarith [hw.2, hbS]
      exact mul_ne_zero hw0.ne' hwS.ne'
  simpa only [F, mul_sub] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hcont hderiv
      hcont'.intervalIntegrable)

/-! ### Elementary volume facts (copies of the standard Mathlib arguments) -/

private theorem abs_map_volume_R : Measure.map (fun x : ℝ => |x|) volume =
    (2 : ENNReal) • (volume.restrict (Ici (0 : ℝ))) := by
  have hp : Measure.map (fun x : ℝ => |x|) (volume.restrict (Ici 0)) = volume.restrict (Ici 0) := by
    calc
      _ = Measure.map id (volume.restrict (Ici (0 : ℝ))) := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
        exact abs_of_nonneg hx
      _ = _ := Measure.map_id
  have hn : Measure.map (fun x : ℝ => |x|) (volume.restrict (Iio 0)) = volume.restrict (Ici 0) := by
    calc
      _ = Measure.map (fun x : ℝ => -x) (volume.restrict (Iio 0)) := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
        exact abs_of_neg hx
      _ = (Measure.map (fun x : ℝ => -x) volume).restrict (Ioi 0) := by
        rw [Measure.restrict_map measurable_neg measurableSet_Ioi]
        congr 1
        ext x
        simp
      _ = _ := by rw [Measure.map_neg_eq_self, restrict_Ioi_eq_restrict_Ici]
  calc
    _ = Measure.map (fun x : ℝ => |x|) (volume.restrict (Ici 0) + volume.restrict (Iio 0)) := by
      rw [← compl_Ici, Measure.restrict_add_restrict_compl measurableSet_Ici]
    _ = volume.restrict (Ici 0) + volume.restrict (Ici 0) := by
      rw [Measure.map_add _ _ measurable_abs, hp, hn]
    _ = _ := by norm_num [← two_smul ENNReal (volume.restrict (Ici (0 : ℝ)))]

private theorem pi_two_smul_R {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : (i : ι) → Measure (α i)) [∀ i, SigmaFinite (μ i)] :
    Measure.pi (fun i => (2 : ENNReal) • μ i) =
      (2 : ENNReal) ^ Fintype.card ι • Measure.pi μ := by
  have (i : ι) : SigmaFinite ((2 : ENNReal) • μ i) := by
    change SigmaFinite ((2 : NNReal) • μ i)
    infer_instance
  refine (Measure.pi_eq (μ := fun i => (2 : ENNReal) • μ i) (fun s hs => ?_))
  rw [Measure.smul_apply, Measure.pi_pi]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]

private theorem abs_pi_map_volume_R (ι : Type*) [Fintype ι] :
    Measure.map (fun x : ι → ℝ => fun i => |x i|) volume =
      (2 : ENNReal) ^ Fintype.card ι • volume.restrict (Set.pi Set.univ (fun _ : ι => Ici (0 : ℝ))) := by
  have : SigmaFinite (Measure.map (fun x : ℝ => |x|) volume) := by
    rw [abs_map_volume_R]
    change SigmaFinite ((2 : NNReal) • (volume.restrict (Ici (0 : ℝ))))
    infer_instance
  have hp := Measure.pi_map_pi (μ := fun _ : ι => (volume : Measure ℝ))
    (f := fun _ : ι => fun x : ℝ => |x|) (fun _ => measurable_abs.aemeasurable)
  change Measure.map (fun x : ι → ℝ => fun i => |x i|) (Measure.pi fun _ => volume) = _
  rw [hp]
  simp_rw [abs_map_volume_R]
  rw [pi_two_smul_R, ← Measure.restrict_pi_pi]
  rfl

private theorem simplex_vol_le (ι : Type*) [Fintype ι] [Nonempty ι]
    (r : ℝ) (hr : 0 ≤ r) :
    volume {g : ι → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ r} =
      ENNReal.ofReal (r ^ Fintype.card ι / (Fintype.card ι).factorial) := by
  let n := Fintype.card ι
  have hm : Measurable (fun x : ι → ℝ => fun i => |x i|) := by fun_prop
  have hS : MeasurableSet {g : ι → ℝ | (∑ i, g i) ≤ r} := by
    apply measurableSet_le <;> fun_prop
  have he : volume {g : ι → ℝ | (∑ i, |g i|) ≤ r} =
      (2 : ENNReal) ^ n * volume {g : ι → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ r} := by
    calc
      _ = (Measure.map (fun x : ι → ℝ => fun i => |x i|) volume)
          {g : ι → ℝ | (∑ i, g i) ≤ r} := by
        rw [Measure.map_apply hm hS]
        rfl
      _ = _ := by
        rw [abs_pi_map_volume_R, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS]
        congr 1
        congr 1
        ext g
        simp [Pi.le_def, and_comm]
  have hg2 : Real.Gamma (2 : ℝ) = 1 := by simpa using Real.Gamma_nat_eq_factorial 1
  have hb := MeasureTheory.volume_sum_rpow_le (ι := ι) (p := 1) (by norm_num) r
  simp only [Real.rpow_one, div_one] at hb
  norm_num only [one_div_one] at hb
  rw [hg2, Real.Gamma_nat_eq_factorial] at hb
  simp only [mul_one] at hb
  have hc0 : (2 : ENNReal) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hct : (2 : ENNReal) ^ n ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  calc
    _ = ((2 : ENNReal) ^ n)⁻¹ * ((2 : ENNReal) ^ n *
        volume {g : ι → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ r}) := by
      rw [ENNReal.inv_mul_cancel_left hc0 hct]
    _ = ((2 : ENNReal) ^ n)⁻¹ * volume {g : ι → ℝ | (∑ i, |g i|) ≤ r} := by rw [he]
    _ = _ := by
      rw [hb]
      change ((2 : ENNReal) ^ n)⁻¹ * (ENNReal.ofReal r ^ n *
        ENNReal.ofReal ((2 : ℝ) ^ n / (n.factorial : ℝ))) = _
      have hc : (2 : ENNReal) ^ n = ENNReal.ofReal ((2 : ℝ) ^ n) := by
        rw [ENNReal.ofReal_pow (by norm_num)]
        norm_num
      rw [hc, ← ENNReal.ofReal_inv_of_pos (show 0 < (2 : ℝ) ^ n by positivity),
        ← ENNReal.ofReal_pow hr]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      calc
        _ = r ^ n * (((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n) / (n.factorial : ℝ) := by ring
        _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), mul_one]

/-! ### Affine maps with unit determinant -/

private theorem measurable_mulVec_add (M : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) :
    Measurable (fun x : Fin 4 → ℝ => M.mulVec x + c) := by
  have h : (fun x : Fin 4 → ℝ => M.mulVec x + c) =
      (fun y : Fin 4 → ℝ => y + c) ∘ Matrix.toLin' M := by
    funext x; simp [Matrix.toLin'_apply]
  rw [h]
  exact (measurable_add_const c).comp
    (LinearMap.continuous_of_finiteDimensional _).measurable

private theorem map_affine_det1 (M : Matrix (Fin 4) (Fin 4) ℝ) (hdet : M.det = 1) (c : Fin 4 → ℝ) :
    Measure.map (fun x : Fin 4 → ℝ => M.mulVec x + c) volume = volume := by
  have hne : M.det ≠ 0 := by rw [hdet]; norm_num
  have he : (fun x : Fin 4 → ℝ => M.mulVec x + c) =
      (fun y : Fin 4 → ℝ => y + c) ∘ Matrix.toLin' M := by
    funext x; simp [Matrix.toLin'_apply]
  have hm : Measurable (Matrix.toLin' M) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  rw [he, ← Measure.map_map (by fun_prop) hm, Real.map_matrix_volume_pi_eq_smul_volume_pi hne, hdet]
  rw [Measure.map_smul _ (by fun_prop), map_add_right_eq_self]
  simp

private theorem volume_preimage_affine_det1 (M : Matrix (Fin 4) (Fin 4) ℝ) (hdet : M.det = 1)
    (c : Fin 4 → ℝ) (s : Set (Fin 4 → ℝ)) (hs : MeasurableSet s) :
    volume ((fun x : Fin 4 → ℝ => M.mulVec x + c) ⁻¹' s) = volume s := by
  rw [← Measure.map_apply (measurable_mulVec_add M c) hs, map_affine_det1 M hdet c]

/-! ### Null linear hyperplanes in Fin 4 -/

private theorem lin_eq_null4_aux (c : Fin 4 → ℝ) (hc : c 3 ≠ 0) (r : ℝ) :
    volume {g : Fin 4 → ℝ | c 0 * g 0 + c 1 * g 1 + c 2 * g 2 + c 3 * g 3 = r} = 0 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := !![1,0,0,0; 0,1,0,0; 0,0,1,0; c 0, c 1, c 2, c 3]
  have hdet : M.det = c 3 := by
    rw [Matrix.det_of_isLowerTriangular _ (by
      intro i j hij
      have hlt : i < j := hij
      fin_cases i <;> fin_cases j <;> norm_num [M] at *)]
    norm_num [M, Fin.prod_univ_succ]
  have hlin : ∀ g : Fin 4 → ℝ, M.mulVec g = ![g 0, g 1, g 2,
      c 0 * g 0 + c 1 * g 1 + c 2 * g 2 + c 3 * g 3] := by
    intro g; ext i; fin_cases i <;>
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ];
      ring
  have hpre : {g : Fin 4 → ℝ | c 0 * g 0 + c 1 * g 1 + c 2 * g 2 + c 3 * g 3 = r} =
      (fun g : Fin 4 → ℝ => M.mulVec g) ⁻¹' {y : Fin 4 → ℝ | y 3 = r} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [hlin g]
    simp
  have hS : MeasurableSet {y : Fin 4 → ℝ | y 3 = r} := by
    have : {y : Fin 4 → ℝ | y 3 = r} = (fun y : Fin 4 → ℝ => y 3) ⁻¹' ({r} : Set ℝ) := rfl
    rw [this]
    exact (measurable_pi_apply 3) (measurableSet_singleton r)
  have hmap : Measure.map (fun g : Fin 4 → ℝ => M.mulVec g) volume =
      ENNReal.ofReal |(M.det)⁻¹| • volume := by
    have h := Real.map_matrix_volume_pi_eq_smul_volume_pi (ι := Fin 4) (M := M) (by
      rw [hdet]; exact hc)
    have hfun : (fun g : Fin 4 → ℝ => M.mulVec g) = Matrix.toLin' M := by
      funext g; rw [Matrix.toLin'_apply]
    rw [hfun]
    exact h
  have hmeasM : Measurable (fun g : Fin 4 → ℝ => M.mulVec g) := by
    have h := measurable_mulVec_add M 0
    have heq : (fun g : Fin 4 → ℝ => M.mulVec g) = (fun g : Fin 4 → ℝ => M.mulVec g + 0) := by
      funext g; simp
    rw [heq]; exact h
  rw [hpre, ← Measure.map_apply hmeasM hS, hmap, Measure.smul_apply, smul_eq_mul]
  have hnull : volume {y : Fin 4 → ℝ | y 3 = r} = 0 := by
    have : {y : Fin 4 → ℝ | y 3 = r} = (fun y : Fin 4 → ℝ => y 3) ⁻¹' ({r} : Set ℝ) := rfl
    rw [this]
    exact Measure.pi_eval_preimage_null (fun _ : Fin 4 => (volume : Measure ℝ)) (by simp)
  rw [hnull, mul_zero]

private theorem lin_eq_null4 (c : Fin 4 → ℝ) (hc : c ≠ 0) (r : ℝ) :
    volume {g : Fin 4 → ℝ | ∑ i, c i * g i = r} = 0 := by
  have hex : ∃ k, c k ≠ 0 := by
    by_contra h
    push_neg at h
    exact hc (funext h)
  obtain ⟨k, hk⟩ := hex
  let p : Equiv.Perm (Fin 4) := Equiv.swap 3 k
  have hp3 : p 3 = k := Equiv.swap_apply_left 3 k
  have hinv : ∀ i, p (p i) = i := fun i => Equiv.swap_apply_self 3 k i
  have hc3 : (c ∘ p) 3 ≠ 0 := by
    simp only [Function.comp_apply, hp3]; exact hk
  have hnull := lin_eq_null4_aux (c ∘ p) hc3 r
  let e : (Fin 4 → ℝ) ≃ᵐ (Fin 4 → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) p
  have hmp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ) (p : Fin 4 ≃ Fin 4)
  have he : ∀ x : Fin 4 → ℝ, e x = fun i => x (p i) := by
    intro x
    funext j
    have h1 := MeasurableEquiv.piCongrLeft_apply_apply (e := p) (β := fun _ : Fin 4 => ℝ) x (p j)
    have h2 : p (p j) = j := hinv j
    simpa [e, h2] using h1
  have hpre : {g : Fin 4 → ℝ | ∑ i, c i * g i = r} =
      e ⁻¹' {h : Fin 4 → ℝ | ∑ i, (c ∘ p) i * h i = r} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, he]
    constructor
    · intro hg
      have hsum : (∑ i, (c ∘ p) i * g (p i)) = ∑ i, c i * g i := by
        have := Equiv.sum_comp p (fun i => c i * g i)
        simpa [Function.comp_apply, ← this]
      rw [hsum]; exact hg
    · intro hg
      have hsum : (∑ i, (c ∘ p) i * g (p i)) = ∑ i, c i * g i := by
        have := Equiv.sum_comp p (fun i => c i * g i)
        simpa [Function.comp_apply, ← this]
      rw [← hsum]; exact hg
  have hmeasS : MeasurableSet {h : Fin 4 → ℝ | ∑ i, (c ∘ p) i * h i = r} := by
    have hmeas : Measurable (fun h : Fin 4 → ℝ => ∑ i, (c ∘ p) i * h i) :=
      Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
    exact measurableSet_eq_fun hmeas measurable_const
  have hnull' : volume {h : Fin 4 → ℝ | ∑ i, (c ∘ p) i * h i = r} = 0 := by
    have hset : {h : Fin 4 → ℝ | ∑ i, (c ∘ p) i * h i = r} =
        {g : Fin 4 → ℝ | (c ∘ p) 0 * g 0 + (c ∘ p) 1 * g 1 + (c ∘ p) 2 * g 2 +
          (c ∘ p) 3 * g 3 = r} := by
      ext h; simp [Fin.sum_univ_four]
    rw [hset]; exact hnull
  rw [hpre, ← Measure.map_apply e.measurable hmeasS, hmp.map_eq]
  exact hnull'

/-! ### Weighted simplex volumes -/

private theorem ws_vol_le (c : Fin 4 → ℝ) (hc : ∀ i, 0 < c i) (ε : ℝ) (hε : 0 ≤ ε) :
    volume {z : Fin 4 → ℝ | (∀ i, 0 ≤ z i) ∧ (∑ i, c i * z i) ≤ ε} =
      ENNReal.ofReal (ε ^ 4 / (24 * ∏ i, c i)) := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal c
  have hdet : M.det = ∏ i, c i := Matrix.det_diagonal
  have hpos : 0 < ∏ i, c i := Finset.prod_pos fun i _ => hc i
  have hne : M.det ≠ 0 := by rw [hdet]; exact hpos.ne'
  have hmap : Measure.map (Matrix.toLin' M) volume =
      ENNReal.ofReal ((∏ i, c i)⁻¹) • volume := by
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hne, hdet]
    rw [abs_of_pos (inv_pos.mpr hpos)]
  have hlin : ∀ z : Fin 4 → ℝ, Matrix.toLin' M z = fun i => c i * z i := by
    intro z
    rw [Matrix.toLin'_apply]
    ext i
    simp [M, Matrix.mulVec, dotProduct, Matrix.diagonal]
  have hSmeas : MeasurableSet {g : Fin 4 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ ε} := by
    have h1 : MeasurableSet {g : Fin 4 → ℝ | ∀ i, 0 ≤ g i} := by
      have : {g : Fin 4 → ℝ | ∀ i, 0 ≤ g i} = ⋂ i, {g : Fin 4 → ℝ | 0 ≤ g i} := by
        ext g; simp
      rw [this]
      exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
    have hsum : Measurable (fun g : Fin 4 → ℝ => ∑ i, g i) :=
      Finset.measurable_sum _ fun i _ => measurable_pi_apply i
    exact h1.inter (measurableSet_le hsum measurable_const)
  have hpre : {z : Fin 4 → ℝ | (∀ i, 0 ≤ z i) ∧ (∑ i, c i * z i) ≤ ε} =
      (Matrix.toLin' M) ⁻¹' {g : Fin 4 → ℝ | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ ε} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hlin]
    constructor
    · intro h; exact ⟨fun i => mul_nonneg (hc i).le (h.1 i), h.2⟩
    · intro h; exact ⟨fun i => by have := h.1 i; have := hc i; nlinarith, h.2⟩
  have hmeasM : Measurable (Matrix.toLin' M) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  rw [hpre, ← Measure.map_apply hmeasM hSmeas, hmap, Measure.smul_apply, smul_eq_mul,
    simplex_vol_le (Fin 4) ε hε, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
  congr 1
  simp only [Fintype.card_fin]
  rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num]
  ring

private theorem ws_vol_5421 (ε : ℝ) (hε : 0 ≤ ε) :
    volume {z : Fin 4 → ℝ | (∀ i, 0 ≤ z i) ∧ 5 * z 0 + 4 * z 1 + 2 * z 2 + z 3 ≤ ε} =
      ENNReal.ofReal (ε ^ 4 / 960) := by
  have h := ws_vol_le (![5, 4, 2, 1]) (by intro i; fin_cases i <;> norm_num) ε hε
  have hprod : (∏ i : Fin 4, (![5, 4, 2, 1] : Fin 4 → ℝ) i) = 40 := by
    simp [Fin.prod_univ_four]; norm_num
  rw [hprod] at h
  have hset : {z : Fin 4 → ℝ | (∀ i, 0 ≤ z i) ∧ 5 * z 0 + 4 * z 1 + 2 * z 2 + z 3 ≤ ε} =
      {z : Fin 4 → ℝ | (∀ i, 0 ≤ z i) ∧ (∑ i, (![5, 4, 2, 1] : Fin 4 → ℝ) i * z i) ≤ ε} := by
    ext z
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_four]
    simp
  rw [hset, h]
  norm_num

private theorem ws_vol_4311 (ε : ℝ) (hε : 0 ≤ ε) :
    volume {z : Fin 4 → ℝ | (∀ i, 0 ≤ z i) ∧ 4 * z 0 + 3 * z 1 + z 2 + z 3 ≤ ε} =
      ENNReal.ofReal (ε ^ 4 / 288) := by
  have h := ws_vol_le (![4, 3, 1, 1]) (by intro i; fin_cases i <;> norm_num) ε hε
  have hprod : (∏ i : Fin 4, (![4, 3, 1, 1] : Fin 4 → ℝ) i) = 12 := by
    simp [Fin.prod_univ_four]; norm_num
  rw [hprod] at h
  have hset : {z : Fin 4 → ℝ | (∀ i, 0 ≤ z i) ∧ 4 * z 0 + 3 * z 1 + z 2 + z 3 ≤ ε} =
      {z : Fin 4 → ℝ | (∀ i, 0 ≤ z i) ∧ (∑ i, (![4, 3, 1, 1] : Fin 4 → ℝ) i * z i) ≤ ε} := by
    ext z
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_four]
    simp
  rw [hset, h]
  norm_num

/-! ### Gap coordinates for the chamber -/

private theorem gapVec_affine (x : Fin 4 → ℝ) :
    (![(5/12 : ℝ) - x 3, x 3 - x 2, x 2 - x 1, x 1 - x 0] : Fin 4 → ℝ) =
      (!![0,0,0,-1; 0,0,-1,1; 0,-1,1,0; -1,1,0,0] : Matrix (Fin 4) (Fin 4) ℝ).mulVec x
        + ![(5/12 : ℝ), 0, 0, 0] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

private theorem gapVec_map :
    Measure.map (fun x : Fin 4 → ℝ => ![(5/12 : ℝ) - x 3, x 3 - x 2, x 2 - x 1, x 1 - x 0]) volume
      = volume := by
  have hdet : (!![0,0,0,-1; 0,0,-1,1; 0,-1,1,0; -1,1,0,0] : Matrix (Fin 4) (Fin 4) ℝ).det = 1 := by
    norm_num [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  have he : (fun x : Fin 4 → ℝ => ![(5/12 : ℝ) - x 3, x 3 - x 2, x 2 - x 1, x 1 - x 0]) =
      (fun x : Fin 4 → ℝ =>
        (!![0,0,0,-1; 0,0,-1,1; 0,-1,1,0; -1,1,0,0] : Matrix (Fin 4) (Fin 4) ℝ).mulVec x
          + ![(5/12 : ℝ), 0, 0, 0]) := by
    funext x
    exact gapVec_affine x
  rw [he]
  exact map_affine_det1 _ hdet _

private theorem gapInv_affine (z : Fin 4 → ℝ) :
    (![(5/12 : ℝ) - z 0 - z 1 - z 2 - z 3,
        (5/12 : ℝ) - z 0 - z 1 - z 2, (5/12 : ℝ) - z 0 - z 1, (5/12 : ℝ) - z 0])
      = (!![-1,-1,-1,-1; -1,-1,-1,0; -1,-1,0,0; -1,0,0,0] : Matrix (Fin 4) (Fin 4) ℝ).mulVec z
        + ![(5/12 : ℝ), (5/12 : ℝ), (5/12 : ℝ), (5/12 : ℝ)] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

private theorem gapInv_map :
    Measure.map (fun z : Fin 4 → ℝ => ![(5/12 : ℝ) - z 0 - z 1 - z 2 - z 3,
        (5/12 : ℝ) - z 0 - z 1 - z 2, (5/12 : ℝ) - z 0 - z 1, (5/12 : ℝ) - z 0]) volume
      = volume := by
  have hdet : (!![-1,-1,-1,-1; -1,-1,-1,0; -1,-1,0,0; -1,0,0,0] :
      Matrix (Fin 4) (Fin 4) ℝ).det = 1 := by
    norm_num [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  have he : (fun z : Fin 4 → ℝ => ![(5/12 : ℝ) - z 0 - z 1 - z 2 - z 3,
        (5/12 : ℝ) - z 0 - z 1 - z 2, (5/12 : ℝ) - z 0 - z 1, (5/12 : ℝ) - z 0]) =
      (fun z : Fin 4 → ℝ =>
        (!![-1,-1,-1,-1; -1,-1,-1,0; -1,-1,0,0; -1,0,0,0] : Matrix (Fin 4) (Fin 4) ℝ).mulVec z
          + ![(5/12 : ℝ), (5/12 : ℝ), (5/12 : ℝ), (5/12 : ℝ)]) := by
    funext z
    exact gapInv_affine z
  rw [he]
  exact map_affine_det1 _ hdet _
/-! ### Symmetrization over the permutation chambers -/

private theorem integral_chamber_eq_box (F : (Fin 4 → ℝ) → ℝ)
    (hF : Continuous F)
    (hsym : ∀ (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ), F (fun i => x (σ i)) = F x)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ x in domain (fun _ : Fin 4 => a) (fun _ => b), F x) =
      (1 / 24 : ℝ) * ∫ x in Set.Icc (fun _ : Fin 4 => a) (fun _ => b), F x := by
  classical
  let box : Set (Fin 4 → ℝ) := Set.Icc (fun _ : Fin 4 => a) (fun _ => b)
  let ch : Set (Fin 4 → ℝ) := domain (fun _ : Fin 4 => a) (fun _ => b)
  let C : Equiv.Perm (Fin 4) → Set (Fin 4 → ℝ) := fun σ => {x | Monotone (fun i => x (σ i))}
  let A : Equiv.Perm (Fin 4) → Set (Fin 4 → ℝ) := fun σ => box ∩ C σ
  let N : Set (Fin 4 → ℝ) := {x | ∃ i j, i ≠ j ∧ x i = x j}
  change (∫ x in ch, F x) = (1 / 24 : ℝ) * ∫ x in box, F x
  have hboxmem : ∀ x : Fin 4 → ℝ, x ∈ box ↔ ∀ j, a ≤ x j ∧ x j ≤ b := by
    intro x
    simp only [box, Set.mem_Icc, Pi.le_def]
    constructor
    · rintro ⟨h1, h2⟩ j; exact ⟨h1 j, h2 j⟩
    · intro h; exact ⟨fun j => (h j).1, fun j => (h j).2⟩
  have hchmem : ∀ x : Fin 4 → ℝ, x ∈ ch ↔ Monotone x ∧ ∀ j, a ≤ x j ∧ x j ≤ b := by
    intro x; rfl
  have hmono_iff : ∀ g : Fin 4 → ℝ, Monotone g ↔ g 0 ≤ g 1 ∧ g 1 ≤ g 2 ∧ g 2 ≤ g 3 := by
    intro g
    constructor
    · intro h
      exact ⟨h (by decide), h (by decide), h (by decide)⟩
    · rintro ⟨h01, h12, h23⟩ i j hij
      fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  have hCclosed (σ : Equiv.Perm (Fin 4)) : IsClosed (C σ) := by
    have hset : C σ = {x : Fin 4 → ℝ | x (σ 0) ≤ x (σ 1)} ∩ {x | x (σ 1) ≤ x (σ 2)} ∩
        {x | x (σ 2) ≤ x (σ 3)} := by
      ext x
      simp only [C, Set.mem_ofPred_eq, Set.mem_inter_iff]
      rw [and_assoc]
      exact hmono_iff (fun i => x (σ i))
    rw [hset]
    exact ((isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))).inter (isClosed_le (by fun_prop) (by fun_prop))
  have hboxcompact : IsCompact box := by
    have hboxeq : box = Set.pi Set.univ (fun _ : Fin 4 => Set.Icc a b) :=
      (pi_univ_Icc (fun _ : Fin 4 => a) (fun _ => b)).symm
    rw [hboxeq]
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have hAcompact (σ : Equiv.Perm (Fin 4)) : IsCompact (A σ) :=
    hboxcompact.inter_right (hCclosed σ)
  have hAmeas (σ : Equiv.Perm (Fin 4)) : MeasurableSet (A σ) :=
    (hAcompact σ).isClosed.measurableSet
  have hchmeas : MeasurableSet ch := by
    have h1 : ch = A 1 := by
      ext x
      rw [hchmem x]
      show (Monotone x ∧ ∀ j, a ≤ x j ∧ x j ≤ b) ↔ x ∈ box ∩ C 1
      rw [Set.mem_inter_iff, hboxmem x]
      simp only [C, Set.mem_ofPred_eq, Equiv.Perm.coe_one, id_eq]
      tauto
    rw [h1]; exact hAmeas 1
  have hcover : ∀ x ∈ box, x ∈ A (Tuple.sort x) := by
    intro x hx
    exact ⟨hx, Tuple.monotone_sort x⟩
  have hdisj : ∀ σ τ : Equiv.Perm (Fin 4), σ ≠ τ → ∀ x, x ∉ N → x ∈ A σ → x ∈ A τ → False := by
    intro σ τ hne x hxN hxσ hxτ
    have hinj : Function.Injective x := by
      intro i j hij
      by_contra hne'
      exact hxN ⟨i, j, hne', hij⟩
    have hσ : σ = Tuple.sort x := Tuple.eq_sort_iff.2 ⟨hxσ.2, fun i j hij he => by
      have h1 : σ i = σ j := hinj he
      exact absurd (σ.injective h1) (ne_of_lt hij)⟩
    have hτ : τ = Tuple.sort x := Tuple.eq_sort_iff.2 ⟨hxτ.2, fun i j hij he => by
      have h1 : τ i = τ j := hinj he
      exact absurd (τ.injective h1) (ne_of_lt hij)⟩
    exact hne (hσ.trans hτ.symm)
  have hNnull : volume N = 0 := by
    have hsub : N ⊆ ⋃ i : Fin 4, ⋃ j : Fin 4,
        (if i = j then (∅ : Set (Fin 4 → ℝ)) else {x : Fin 4 → ℝ | x i = x j}) := by
      rintro x ⟨i, j, hij, he⟩
      refine Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, ?_⟩⟩
      rw [if_neg hij]
      exact he
    refine measure_mono_null hsub ?_
    refine measure_iUnion_null fun i => measure_iUnion_null fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · rw [if_neg hij]
      let c : Fin 4 → ℝ := fun k => (if k = i then (1:ℝ) else 0) - (if k = j then (1:ℝ) else 0)
      have hcne : c ≠ 0 := by
        intro h
        have := congrFun h i
        simp [c, hij] at this
      have hsum : ∀ x : Fin 4 → ℝ, (∑ k, c k * x k) = x i - x j := by
        intro x
        simp only [c, sub_mul]
        rw [Finset.sum_sub_distrib]
        simp
      have hset : {x : Fin 4 → ℝ | x i = x j} = {x : Fin 4 → ℝ | ∑ k, c k * x k = 0} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        rw [hsum x]
        simp [sub_eq_zero]
      rw [hset]
      exact lin_eq_null4 c hcne 0
  have he_apply : ∀ (τ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ) (j : Fin 4),
      MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) τ x j = x (τ.symm j) := by
    intro τ x j
    have h1 := MeasurableEquiv.piCongrLeft_apply_apply (e := τ)
      (β := fun _ : Fin 4 => ℝ) x (τ.symm j)
    simpa using h1
  have hAimg (σ : Equiv.Perm (Fin 4)) :
      A σ = (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) σ) '' ch := by
    ext y
    constructor
    · intro hy
      refine ⟨fun i => y (σ i), ⟨hy.2, ?_⟩, ?_⟩
      · intro j
        exact (hboxmem y).mp hy.1 (σ j)
      · funext j
        rw [he_apply]
        simp
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hboxmem]
        intro j
        rw [he_apply]
        exact ((hchmem x).mp hx).2 (σ.symm j)
      · intro i j hij
        simp only [C, Set.mem_ofPred_eq]
        rw [he_apply, he_apply]
        simpa using ((hchmem x).mp hx).1 hij
  have hchange (σ : Equiv.Perm (Fin 4)) : (∫ x in A σ, F x) = ∫ x in ch, F x := by
    rw [hAimg σ]
    have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ) (σ : Fin 4 ≃ Fin 4)
    rw [hmp.setIntegral_image_emb (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) σ).measurableEmbedding F ch]
    apply setIntegral_congr_fun hchmeas
    intro x hx
    have hx' : (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) σ) x = fun i => x (σ.symm i) := by
      funext j; exact he_apply σ x j
    change F ((MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) σ) x) = F x
    rw [hx']
    exact hsym σ.symm x
  have hintbox : Integrable (box.indicator F) volume := by
    rw [integrable_indicator_iff hboxcompact.isClosed.measurableSet]
    exact hF.continuousOn.integrableOn_compact hboxcompact
  have hintA (σ : Equiv.Perm (Fin 4)) : Integrable (fun x => (A σ).indicator F x) volume := by
    rw [integrable_indicator_iff (hAmeas σ)]
    exact (hF.continuousOn.mono Set.inter_subset_left).integrableOn_compact (hAcompact σ)
  have hae : box.indicator F =ᵐ[volume] fun x => ∑ σ : Equiv.Perm (Fin 4), (A σ).indicator F x := by
    have hNae : ∀ᵐ x : Fin 4 → ℝ, x ∉ N := by
      apply ae_iff.mpr
      simpa [N] using hNnull
    filter_upwards [hNae] with x hxN
    by_cases hx : x ∈ box
    · rw [indicator_of_mem hx]
      have huniq : ∀ σ, x ∈ A σ ↔ σ = Tuple.sort x := by
        intro σ
        constructor
        · intro hσ
          by_contra hne
          exact hdisj σ (Tuple.sort x) hne x hxN hσ (hcover x hx)
        · rintro rfl
          exact hcover x hx
      rw [Finset.sum_eq_single (Tuple.sort x)]
      · rw [indicator_of_mem (hcover x hx)]
      · intro σ _ hne
        rw [indicator_of_notMem]
        intro hmem
        exact hne ((huniq σ).mp hmem)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [indicator_of_notMem hx]
      symm
      apply Finset.sum_eq_zero
      intro σ _
      rw [indicator_of_notMem]
      intro hmem
      exact hx hmem.1
  have hmain : ∫ x in box, F x = ∑ σ : Equiv.Perm (Fin 4), ∫ x in A σ, F x := by
    calc ∫ x in box, F x = ∫ x, box.indicator F x := (integral_indicator hboxcompact.isClosed.measurableSet).symm
      _ = ∫ x, ∑ σ : Equiv.Perm (Fin 4), (A σ).indicator F x := integral_congr_ae hae
      _ = ∑ σ : Equiv.Perm (Fin 4), ∫ x, (A σ).indicator F x := integral_finsetSum _ (fun σ _ => hintA σ)
      _ = ∑ σ : Equiv.Perm (Fin 4), ∫ x in A σ, F x := by
            apply Finset.sum_congr rfl; intro σ _; rw [integral_indicator (hAmeas σ)]
  have hsum : ∑ σ : Equiv.Perm (Fin 4), ∫ x in A σ, F x = 24 * ∫ x in ch, F x := by
    rw [Finset.sum_congr rfl (fun σ _ => hchange σ)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hmain, hsum]
  ring
/-! ### Fubini on a box and the moment recurrence -/

private theorem box_mem_iff (m : ℕ) {a b : ℝ} (x : Fin m → ℝ) :
    x ∈ Set.Icc (fun _ : Fin m => a) (fun _ => b) ↔ ∀ j, a ≤ x j ∧ x j ≤ b := by
  simp only [Set.mem_Icc, Pi.le_def]
  constructor
  · rintro ⟨h1, h2⟩ j; exact ⟨h1 j, h2 j⟩
  · intro h; exact ⟨fun j => (h j).1, fun j => (h j).2⟩

private theorem measurableSet_box (m : ℕ) (a b : ℝ) :
    MeasurableSet (Set.Icc (fun _ : Fin m => a) (fun _ => b)) := by
  have h : Set.Icc (fun _ : Fin m => a) (fun _ => b) =
      Set.pi Set.univ (fun _ : Fin m => Set.Icc a b) :=
    (pi_univ_Icc (fun _ : Fin m => a) (fun _ => b)).symm
  rw [h]
  exact MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Icc)

private theorem isCompact_box (m : ℕ) (a b : ℝ) :
    IsCompact (Set.Icc (fun _ : Fin m => a) (fun _ => b)) := by
  have h : Set.Icc (fun _ : Fin m => a) (fun _ => b) =
      Set.pi Set.univ (fun _ : Fin m => Set.Icc a b) :=
    (pi_univ_Icc (fun _ : Fin m => a) (fun _ => b)).symm
  rw [h]
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

private theorem integral_box_step (m : ℕ) (f : (Fin m → ℝ) → ℝ) (hf : Continuous f)
    (g : ℝ → ℝ) (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Set.Icc (fun _ : Fin (m + 1) => a) (fun _ => b),
        f (fun i => x i.castSucc) * g (x (Fin.last m)))
      = (∫ y in Set.Icc (fun _ : Fin m => a) (fun _ => b), f y) *
        (∫ t in Set.Icc a b, g t) := by
  let box : Set (Fin (m + 1) → ℝ) := Set.Icc (fun _ : Fin (m + 1) => a) (fun _ => b)
  let boxm : Set (Fin m → ℝ) := Set.Icc (fun _ : Fin m => a) (fun _ => b)
  let F : (Fin (m + 1) → ℝ) → ℝ := fun x => f (fun i => x i.castSucc) * g (x (Fin.last m))
  have hF : Continuous F := by
    apply Continuous.mul
    · exact hf.comp (continuous_pi fun i => continuous_apply i.castSucc)
    · exact hg.comp (continuous_apply (Fin.last m))
  have hboxmeas : MeasurableSet box := measurableSet_box (m+1) a b
  have hboxmmeas : MeasurableSet boxm := measurableSet_box m a b
  have hint : Integrable (box.indicator F) volume := by
    rw [integrable_indicator_iff hboxmeas]
    exact hF.continuousOn.integrableOn_compact (isCompact_box (m+1) a b)
  have hm := Task562.integral_last (box.indicator F) hint
  rw [integral_indicator hboxmeas] at hm
  have hinner (u : ℝ) :
      (∫ x : Fin m → ℝ, box.indicator F (Fin.snoc x u)) =
        (Set.Icc a b).indicator (fun u => (∫ y in boxm, f y) * g u) u := by
    by_cases hu : u ∈ Set.Icc a b
    · have hslice : (fun x : Fin m → ℝ => box.indicator F (Fin.snoc x u)) =
          boxm.indicator (fun x => f x * g u) := by
        funext x
        by_cases hx : x ∈ boxm
        · rw [indicator_of_mem hx]
          have hmem : Fin.snoc x u ∈ box := by
            rw [box_mem_iff (m+1)]
            intro i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simpa [Fin.snoc_last] using hu
            · simpa using (box_mem_iff m x).mp hx j
          rw [indicator_of_mem hmem]
          simp only [F]
          congr 1
          · congr 1
            funext j
            simp
          · simp
        · rw [indicator_of_notMem hx]
          apply indicator_of_notMem
          intro hmem
          apply hx
          rw [box_mem_iff m x]
          intro j
          have h2 := (box_mem_iff (m+1) (Fin.snoc x u)).mp hmem j.castSucc
          simpa using h2
      rw [hslice, integral_indicator hboxmmeas,
        show (∫ y in boxm, f y * g u) = (∫ y in boxm, f y) * g u from integral_mul_const _ _,
        indicator_of_mem hu]
    · have hz : ∀ x : Fin m → ℝ, box.indicator F (Fin.snoc x u) = 0 := by
        intro x
        apply indicator_of_notMem
        intro hmem
        apply hu
        have h2 := (box_mem_iff (m+1) (Fin.snoc x u)).mp hmem (Fin.last m)
        simpa [Fin.snoc_last] using h2
      simp only [hz, integral_zero]
      rw [indicator_of_notMem hu]
  simp_rw [hinner] at hm
  rw [MeasureTheory.integral_indicator measurableSet_Icc] at hm
  rw [hm, integral_const_mul]

private theorem box_zero_integral (Q : ℝ → ℝ) (a b : ℝ) (r : ℕ) :
    (∫ x in Set.Icc (fun _ : Fin 0 => a) (fun _ => b), (∑ i, x i) ^ r * ∏ i, Q (x i))
      = if r = 0 then 1 else 0 := by
  have hfun : (fun x : Fin 0 → ℝ => (∑ i, x i) ^ r * ∏ i, Q (x i)) =
      fun _ => if r = 0 then (1 : ℝ) else 0 := by
    funext x
    have hsum : (∑ i : Fin 0, x i) = 0 := by simp
    have hprod : (∏ i : Fin 0, Q (x i)) = 1 := by simp
    rw [hsum, hprod, mul_one]
    by_cases hr : r = 0
    · subst hr; simp
    · rw [if_neg hr]
      exact zero_pow hr
  rw [hfun]
  have hvol : volume (Set.Icc (fun _ : Fin 0 => a) (fun _ => b)) = 1 := by
    have h : Set.Icc (fun _ : Fin 0 => a) (fun _ => b) = Set.univ := by
      ext x; simp
    rw [h]
    change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
    have hp := Measure.pi_pi (fun _ : Fin 0 => (volume : Measure ℝ)) (fun _ => Set.univ)
    simpa using hp
  rw [setIntegral_const]
  have hreal : volume.real (Set.Icc (fun _ : Fin 0 => a) (fun _ => b)) = (1 : ℝ) := by
    rw [Measure.real, hvol]; simp
  rw [hreal, one_smul]

private theorem box_sum_pow_succ (m : ℕ) (Q : ℝ → ℝ) (hQ : Continuous Q) {a b : ℝ} (hab : a ≤ b)
    (l : ℕ) :
    (∫ x in Set.Icc (fun _ : Fin (m + 1) => a) (fun _ => b), (∑ i, x i) ^ l * ∏ i, Q (x i))
      = ∑ k ∈ Finset.range (l + 1), (Nat.choose l k : ℝ) *
          (∫ y in Set.Icc (fun _ : Fin m => a) (fun _ => b), (∑ i, y i) ^ (l - k) * ∏ i, Q (y i))
          * (∫ t in Set.Icc a b, t ^ k * Q t) := by
  have hcont_f : ∀ r : ℕ, Continuous (fun y : Fin m → ℝ => (∑ i, y i) ^ r * ∏ i, Q (y i)) := by
    intro r
    apply Continuous.mul
    · exact (continuous_finset_sum _ fun i _ => continuous_apply i).pow r
    · exact continuous_finset_prod _ fun i _ => hQ.comp (continuous_apply i)
  have hcont_g : ∀ k : ℕ, Continuous (fun t : ℝ => t ^ k * Q t) := by
    intro k
    exact (continuous_id.pow k).mul hQ
  have hpoint : ∀ x : Fin (m + 1) → ℝ,
      (∑ i, x i) ^ l * ∏ i, Q (x i) =
        ∑ k ∈ Finset.range (l + 1), (Nat.choose l k : ℝ) *
          (((∑ i : Fin m, x i.castSucc) ^ (l - k) * ∏ i : Fin m, Q (x i.castSucc)) *
            ((x (Fin.last m)) ^ k * Q (x (Fin.last m)))) := by
    intro x
    have hsum : (∑ i : Fin (m + 1), x i) = (∑ i : Fin m, x i.castSucc) + x (Fin.last m) := by
      rw [Fin.sum_univ_castSucc]
    rw [hsum, add_comm (∑ i : Fin m, x i.castSucc) (x (Fin.last m)), add_pow,
      Fin.prod_univ_castSucc, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [show (fun x : Fin (m + 1) → ℝ => (∑ i, x i) ^ l * ∏ i, Q (x i)) =
      (fun x : Fin (m + 1) → ℝ => ∑ k ∈ Finset.range (l + 1), (Nat.choose l k : ℝ) *
        (((∑ i : Fin m, x i.castSucc) ^ (l - k) * ∏ i : Fin m, Q (x i.castSucc)) *
          ((x (Fin.last m)) ^ k * Q (x (Fin.last m))))) from funext hpoint]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [integral_const_mul]
    rw [integral_box_step m (fun y => (∑ i, y i) ^ (l - k) * ∏ i, Q (y i)) (hcont_f (l-k))
      (fun t => t ^ k * Q t) (hcont_g k) hab]
    ring
  · intro k hk
    have hcont : Continuous (fun x : Fin (m + 1) → ℝ => (Nat.choose l k : ℝ) *
        (((∑ i : Fin m, x i.castSucc) ^ (l - k) * ∏ i : Fin m, Q (x i.castSucc)) *
          ((x (Fin.last m)) ^ k * Q (x (Fin.last m))))) := by
      apply Continuous.const_mul
      apply Continuous.mul
      · apply Continuous.mul
        · exact ((continuous_finset_sum _ fun i _ => continuous_apply i.castSucc).pow (l-k))
        · exact continuous_finset_prod _ fun i _ => hQ.comp (continuous_apply i.castSucc)
      · exact (((continuous_apply (Fin.last m)).pow k).mul (hQ.comp (continuous_apply (Fin.last m))))
    exact hcont.continuousOn.integrableOn_compact (isCompact_box (m+1) a b)

/-! ### The univariate reciprocal certificates -/

private theorem Q_poly (x : ℝ) :
    reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) x =
      (53129549979377809 / 4064930045140700 : ℝ) +
      (-94889088 / 1388645 : ℝ) * x +
      (653596038144 / 3659079575 : ℝ) * x ^ 2 +
      (-2250984755367936 / 9641674680125 : ℝ) * x ^ 3 +
      (15504782994974343168 / 127029063910646875 : ℝ) * x ^ 4 := by
  norm_num [reciprocalUpper, Finset.sum_range_succ]
  ring

private theorem R0A_poly (t : ℝ) :
    reciprocalUpper 8 (1 / 2 : ℝ) (1 / 3 : ℝ) t =
      (34993 / 2187 : ℝ) + (-112 : ℝ) * t + (448 : ℝ) * t ^ 2 + (-1120 : ℝ) * t ^ 3 +
      (1792 : ℝ) * t ^ 4 + (-1792 : ℝ) * t ^ 5 + (1024 : ℝ) * t ^ 6 + (-256 : ℝ) * t ^ 7 := by
  norm_num [reciprocalUpper, Finset.sum_range_succ]
  ring

private theorem integral_Icc_pow (n : ℕ) :
    (∫ x in Set.Icc (100/287 : ℝ) (5/12 : ℝ), x ^ n)
      = (((5/12 : ℝ) ^ (n + 1) - (100/287 : ℝ) ^ (n + 1)) / (n + 1)) := by
  have hab : (100/287 : ℝ) ≤ 5/12 := by norm_num
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  simpa using integral_pow (a := (100/287 : ℝ)) (b := (5/12 : ℝ)) n

private theorem integral_poly4 (t : ℕ) (p0 p1 p2 p3 p4 : ℝ) :
    (∫ x in Set.Icc (100/287 : ℝ) (5/12 : ℝ),
        x ^ t * (p0 + p1 * x + p2 * x ^ 2 + p3 * x ^ 3 + p4 * x ^ 4))
      = p0 * (((5/12 : ℝ) ^ (t + 1) - (100/287 : ℝ) ^ (t + 1)) / (t + 1))
        + p1 * (((5/12 : ℝ) ^ (t + 2) - (100/287 : ℝ) ^ (t + 2)) / (t + 2))
        + p2 * (((5/12 : ℝ) ^ (t + 3) - (100/287 : ℝ) ^ (t + 3)) / (t + 3))
        + p3 * (((5/12 : ℝ) ^ (t + 4) - (100/287 : ℝ) ^ (t + 4)) / (t + 4))
        + p4 * (((5/12 : ℝ) ^ (t + 5) - (100/287 : ℝ) ^ (t + 5)) / (t + 5)) := by
  have hab : (100/287 : ℝ) ≤ 5/12 := by norm_num
  let c : ℕ → ℝ := fun i => match i with
    | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | _ => p4
  have hfun : (fun x : ℝ => x ^ t * (p0 + p1 * x + p2 * x ^ 2 + p3 * x ^ 3 + p4 * x ^ 4))
      = fun x : ℝ => ∑ i ∈ Finset.range 5, c i * x ^ (t + i) := by
    funext x
    simp only [Finset.sum_range_succ, c, Finset.sum_range_zero]
    ring_nf
  rw [hfun, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [c, zero_add]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    rw [integral_pow, integral_pow,
      integral_pow, integral_pow, integral_pow]
    push_cast
    ring
  · intro i hi
    exact ((continuous_id.pow (t + i)).const_mul (c i)).intervalIntegrable _ _

private theorem M_eq (t : ℕ) :
    (∫ x in Set.Icc (100/287 : ℝ) (5/12 : ℝ),
        x ^ t * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) x)
      = (53129549979377809 / 4064930045140700 : ℝ) *
          (((5/12 : ℝ) ^ (t + 1) - (100/287 : ℝ) ^ (t + 1)) / (t + 1))
        + (-94889088 / 1388645 : ℝ) *
          (((5/12 : ℝ) ^ (t + 2) - (100/287 : ℝ) ^ (t + 2)) / (t + 2))
        + (653596038144 / 3659079575 : ℝ) *
          (((5/12 : ℝ) ^ (t + 3) - (100/287 : ℝ) ^ (t + 3)) / (t + 3))
        + (-2250984755367936 / 9641674680125 : ℝ) *
          (((5/12 : ℝ) ^ (t + 4) - (100/287 : ℝ) ^ (t + 4)) / (t + 4))
        + (15504782994974343168 / 127029063910646875 : ℝ) *
          (((5/12 : ℝ) ^ (t + 5) - (100/287 : ℝ) ^ (t + 5)) / (t + 5)) := by
  rw [show (fun x : ℝ => x ^ t * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) x) =
      (fun x : ℝ => x ^ t * ((53129549979377809 / 4064930045140700 : ℝ) +
        (-94889088 / 1388645 : ℝ) * x +
        (653596038144 / 3659079575 : ℝ) * x ^ 2 +
        (-2250984755367936 / 9641674680125 : ℝ) * x ^ 3 +
        (15504782994974343168 / 127029063910646875 : ℝ) * x ^ 4)) from by
    funext x; rw [Q_poly x]]
  exact integral_poly4 t _ _ _ _ _

private theorem M_vals (t : Fin 8) :
    (∫ x in Set.Icc (100/287 : ℝ) (5/12 : ℝ),
        x ^ (t : ℕ) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) x)
      = (![581591929293227 / 3251944036112560,
          1740140225484289 / 25502152395533184,
          12686295493212935240435 / 486004056006671816898816,
          42399771162888799384175 / 4234782969986028431118336,
          22196105058815222117443385725 / 5764560204846751327603954814976,
          37285893018946854702595428125 / 25114668368744100660680607694848,
          431639545513377383954353720698603125 / 752116558268626943203801684181136900096,
          1249333251682680676615298624675515625 / 5617325945626784911670139333846214115328] : Fin 8 → ℝ) t := by
  fin_cases t <;>
    (rw [M_eq]; norm_num [Fin.sum_univ_succ])


/-! ### Symmetrization over the permutation chambers -/

private theorem integral_chamber_eq_box_on (F : (Fin 4 → ℝ) → ℝ) {a b : ℝ}
    (hsym : ∀ (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ), F (fun i => x (σ i)) = F x)
    (hF : ContinuousOn F (Set.Icc (fun _ : Fin 4 => a) (fun _ => b)))
    (hab : a ≤ b) :
    (∫ x in domain (fun _ : Fin 4 => a) (fun _ => b), F x) =
      (1 / 24 : ℝ) * ∫ x in Set.Icc (fun _ : Fin 4 => a) (fun _ => b), F x := by
  classical
  let box : Set (Fin 4 → ℝ) := Set.Icc (fun _ : Fin 4 => a) (fun _ => b)
  let ch : Set (Fin 4 → ℝ) := domain (fun _ : Fin 4 => a) (fun _ => b)
  let C : Equiv.Perm (Fin 4) → Set (Fin 4 → ℝ) := fun σ => {x | Monotone (fun i => x (σ i))}
  let A : Equiv.Perm (Fin 4) → Set (Fin 4 → ℝ) := fun σ => box ∩ C σ
  let N : Set (Fin 4 → ℝ) := {x | ∃ i j, i ≠ j ∧ x i = x j}
  change (∫ x in ch, F x) = (1 / 24 : ℝ) * ∫ x in box, F x
  have hboxmem : ∀ x : Fin 4 → ℝ, x ∈ box ↔ ∀ j, a ≤ x j ∧ x j ≤ b := by
    intro x
    simp only [box, Set.mem_Icc, Pi.le_def]
    constructor
    · rintro ⟨h1, h2⟩ j; exact ⟨h1 j, h2 j⟩
    · intro h; exact ⟨fun j => (h j).1, fun j => (h j).2⟩
  have hchmem : ∀ x : Fin 4 → ℝ, x ∈ ch ↔ Monotone x ∧ ∀ j, a ≤ x j ∧ x j ≤ b := by
    intro x; rfl
  have hmono_iff : ∀ g : Fin 4 → ℝ, Monotone g ↔ g 0 ≤ g 1 ∧ g 1 ≤ g 2 ∧ g 2 ≤ g 3 := by
    intro g
    constructor
    · intro h
      exact ⟨h (by decide), h (by decide), h (by decide)⟩
    · rintro ⟨h01, h12, h23⟩ i j hij
      fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  have hCclosed (σ : Equiv.Perm (Fin 4)) : IsClosed (C σ) := by
    have hset : C σ = {x : Fin 4 → ℝ | x (σ 0) ≤ x (σ 1)} ∩ {x | x (σ 1) ≤ x (σ 2)} ∩
        {x | x (σ 2) ≤ x (σ 3)} := by
      ext x
      simp only [C, Set.mem_ofPred_eq, Set.mem_inter_iff]
      rw [and_assoc]
      exact hmono_iff (fun i => x (σ i))
    rw [hset]
    exact ((isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))).inter (isClosed_le (by fun_prop) (by fun_prop))
  have hboxcompact : IsCompact box := by
    have hboxeq : box = Set.pi Set.univ (fun _ : Fin 4 => Set.Icc a b) :=
      (pi_univ_Icc (fun _ : Fin 4 => a) (fun _ => b)).symm
    rw [hboxeq]
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have hAcompact (σ : Equiv.Perm (Fin 4)) : IsCompact (A σ) :=
    hboxcompact.inter_right (hCclosed σ)
  have hAmeas (σ : Equiv.Perm (Fin 4)) : MeasurableSet (A σ) :=
    (hAcompact σ).isClosed.measurableSet
  have hchmeas : MeasurableSet ch := by
    have h1 : ch = A 1 := by
      ext x
      rw [hchmem x]
      show (Monotone x ∧ ∀ j, a ≤ x j ∧ x j ≤ b) ↔ x ∈ box ∩ C 1
      rw [Set.mem_inter_iff, hboxmem x]
      simp only [C, Set.mem_ofPred_eq, Equiv.Perm.coe_one, id_eq]
      tauto
    rw [h1]; exact hAmeas 1
  have hcover : ∀ x ∈ box, x ∈ A (Tuple.sort x) := by
    intro x hx
    exact ⟨hx, Tuple.monotone_sort x⟩
  have hdisj : ∀ σ τ : Equiv.Perm (Fin 4), σ ≠ τ → ∀ x, x ∉ N → x ∈ A σ → x ∈ A τ → False := by
    intro σ τ hne x hxN hxσ hxτ
    have hinj : Function.Injective x := by
      intro i j hij
      by_contra hne'
      exact hxN ⟨i, j, hne', hij⟩
    have hσ : σ = Tuple.sort x := Tuple.eq_sort_iff.2 ⟨hxσ.2, fun i j hij he => by
      have h1 : σ i = σ j := hinj he
      exact absurd (σ.injective h1) (ne_of_lt hij)⟩
    have hτ : τ = Tuple.sort x := Tuple.eq_sort_iff.2 ⟨hxτ.2, fun i j hij he => by
      have h1 : τ i = τ j := hinj he
      exact absurd (τ.injective h1) (ne_of_lt hij)⟩
    exact hne (hσ.trans hτ.symm)
  have hNnull : volume N = 0 := by
    have hsub : N ⊆ ⋃ i : Fin 4, ⋃ j : Fin 4,
        (if i = j then (∅ : Set (Fin 4 → ℝ)) else {x : Fin 4 → ℝ | x i = x j}) := by
      rintro x ⟨i, j, hij, he⟩
      refine Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, ?_⟩⟩
      rw [if_neg hij]
      exact he
    refine measure_mono_null hsub ?_
    refine measure_iUnion_null fun i => measure_iUnion_null fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · rw [if_neg hij]
      let c : Fin 4 → ℝ := fun k => (if k = i then (1:ℝ) else 0) - (if k = j then (1:ℝ) else 0)
      have hcne : c ≠ 0 := by
        intro h
        have := congrFun h i
        simp [c, hij] at this
      have hsum : ∀ x : Fin 4 → ℝ, (∑ k, c k * x k) = x i - x j := by
        intro x
        simp only [c, sub_mul]
        rw [Finset.sum_sub_distrib]
        simp
      have hset : {x : Fin 4 → ℝ | x i = x j} = {x : Fin 4 → ℝ | ∑ k, c k * x k = 0} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        rw [hsum x]
        simp [sub_eq_zero]
      rw [hset]
      exact lin_eq_null4 c hcne 0
  have he_apply : ∀ (τ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ) (j : Fin 4),
      MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) τ x j = x (τ.symm j) := by
    intro τ x j
    have h1 := MeasurableEquiv.piCongrLeft_apply_apply (e := τ)
      (β := fun _ : Fin 4 => ℝ) x (τ.symm j)
    simpa using h1
  have hAimg (σ : Equiv.Perm (Fin 4)) :
      A σ = (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) σ) '' ch := by
    ext y
    constructor
    · intro hy
      refine ⟨fun i => y (σ i), ⟨hy.2, ?_⟩, ?_⟩
      · intro j
        exact (hboxmem y).mp hy.1 (σ j)
      · funext j
        rw [he_apply]
        simp
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hboxmem]
        intro j
        rw [he_apply]
        exact ((hchmem x).mp hx).2 (σ.symm j)
      · intro i j hij
        simp only [C, Set.mem_ofPred_eq]
        rw [he_apply, he_apply]
        simpa using ((hchmem x).mp hx).1 hij
  have hchange (σ : Equiv.Perm (Fin 4)) : (∫ x in A σ, F x) = ∫ x in ch, F x := by
    rw [hAimg σ]
    have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ) (σ : Fin 4 ≃ Fin 4)
    rw [hmp.setIntegral_image_emb (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) σ).measurableEmbedding F ch]
    apply setIntegral_congr_fun hchmeas
    intro x hx
    have hx' : (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) σ) x = fun i => x (σ.symm i) := by
      funext j; exact he_apply σ x j
    change F ((MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) σ) x) = F x
    rw [hx']
    exact hsym σ.symm x
  have hintbox : Integrable (box.indicator F) volume := by
    rw [integrable_indicator_iff hboxcompact.isClosed.measurableSet]
    exact hF.integrableOn_compact hboxcompact
  have hintA (σ : Equiv.Perm (Fin 4)) : Integrable (fun x => (A σ).indicator F x) volume := by
    rw [integrable_indicator_iff (hAmeas σ)]
    exact (hF.mono Set.inter_subset_left).integrableOn_compact (hAcompact σ)
  have hae : box.indicator F =ᵐ[volume] fun x => ∑ σ : Equiv.Perm (Fin 4), (A σ).indicator F x := by
    have hNae : ∀ᵐ x : Fin 4 → ℝ, x ∉ N := by
      apply ae_iff.mpr
      simpa [N] using hNnull
    filter_upwards [hNae] with x hxN
    by_cases hx : x ∈ box
    · rw [indicator_of_mem hx]
      have huniq : ∀ σ, x ∈ A σ ↔ σ = Tuple.sort x := by
        intro σ
        constructor
        · intro hσ
          by_contra hne
          exact hdisj σ (Tuple.sort x) hne x hxN hσ (hcover x hx)
        · rintro rfl
          exact hcover x hx
      rw [Finset.sum_eq_single (Tuple.sort x)]
      · rw [indicator_of_mem (hcover x hx)]
      · intro σ _ hne
        rw [indicator_of_notMem]
        intro hmem
        exact hne ((huniq σ).mp hmem)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [indicator_of_notMem hx]
      symm
      apply Finset.sum_eq_zero
      intro σ _
      rw [indicator_of_notMem]
      intro hmem
      exact hx hmem.1
  have hmain : ∫ x in box, F x = ∑ σ : Equiv.Perm (Fin 4), ∫ x in A σ, F x := by
    calc ∫ x in box, F x = ∫ x, box.indicator F x := (integral_indicator hboxcompact.isClosed.measurableSet).symm
      _ = ∫ x, ∑ σ : Equiv.Perm (Fin 4), (A σ).indicator F x := integral_congr_ae hae
      _ = ∑ σ : Equiv.Perm (Fin 4), ∫ x, (A σ).indicator F x := integral_finsetSum _ (fun σ _ => hintA σ)
      _ = ∑ σ : Equiv.Perm (Fin 4), ∫ x in A σ, F x := by
            apply Finset.sum_congr rfl; intro σ _; rw [integral_indicator (hAmeas σ)]
  have hsum : ∑ σ : Equiv.Perm (Fin 4), ∫ x in A σ, F x = 24 * ∫ x in ch, F x := by
    rw [Finset.sum_congr rfl (fun σ _ => hchange σ)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hmain, hsum]
  ring

/-! ### The box moments G_k -/

private theorem Q_cont : Continuous (fun t : ℝ => reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) t) := by
  unfold reciprocalUpper; fun_prop

private theorem G1_val (r : ℕ) :
    (∫ x in Set.Icc (fun _ : Fin 1 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        (∑ i, x i) ^ r * ∏ i, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x i))
      = (∫ t in Set.Icc (100/287 : ℝ) (5/12 : ℝ),
          t ^ r * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) t) := by
  have h := box_sum_pow_succ 0 (fun t : ℝ => reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) t)
    Q_cont (by norm_num : (100/287 : ℝ) ≤ 5/12) r
  change (∫ x in Set.Icc (fun _ : Fin 1 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        (∑ i, x i) ^ r * ∏ i, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x i)) = _
  rw [h]
  rw [Finset.sum_eq_single r]
  · rw [Nat.sub_self, box_zero_integral (fun t : ℝ => reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) t)
      (100/287 : ℝ) (5/12 : ℝ) 0]
    simp
  · intro k hk hkr
    have hne : r - k ≠ 0 := by
      have := Finset.mem_range.mp hk
      omega
    have hz : (∫ y in Set.Icc (fun _ : Fin 0 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        (∑ i, y i) ^ (r - k) * ∏ i, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (y i)) = 0 := by
      rw [box_zero_integral (fun t : ℝ => reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) t)
        (100/287 : ℝ) (5/12 : ℝ) (r - k)]
      rw [if_neg hne]
    rw [hz, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

private theorem G2_formula (l : ℕ) :
    (∫ x in Set.Icc (fun _ : Fin 2 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        (∑ i, x i) ^ l * ∏ i, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x i))
      = ∑ k ∈ Finset.range (l + 1), (Nat.choose l k : ℝ) *
          (∫ t in Set.Icc (100/287 : ℝ) (5/12 : ℝ),
            t ^ (l - k) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) t) *
          (∫ t in Set.Icc (100/287 : ℝ) (5/12 : ℝ),
            t ^ k * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) t) := by
  have h := box_sum_pow_succ 1 (fun t : ℝ => reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) t)
    Q_cont (by norm_num : (100/287 : ℝ) ≤ 5/12) l
  rw [h]
  apply Finset.sum_congr rfl
  intro k hk
  rw [G1_val (l - k)]

private theorem G3_formula (l : ℕ) :
    (∫ x in Set.Icc (fun _ : Fin 3 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        (∑ i, x i) ^ l * ∏ i, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x i))
      = ∑ k ∈ Finset.range (l + 1), (Nat.choose l k : ℝ) *
          (∫ x in Set.Icc (fun _ : Fin 2 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
            (∑ i, x i) ^ (l - k) * ∏ i, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x i)) *
          (∫ t in Set.Icc (100/287 : ℝ) (5/12 : ℝ),
            t ^ k * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) t) := by
  exact box_sum_pow_succ 2 (fun t : ℝ => reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) t)
    Q_cont (by norm_num : (100/287 : ℝ) ≤ 5/12) l

private theorem G4_formula (l : ℕ) :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        (∑ i, x i) ^ l * ∏ i, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x i))
      = ∑ k ∈ Finset.range (l + 1), (Nat.choose l k : ℝ) *
          (∫ x in Set.Icc (fun _ : Fin 3 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
            (∑ i, x i) ^ (l - k) * ∏ i, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x i)) *
          (∫ t in Set.Icc (100/287 : ℝ) (5/12 : ℝ),
            t ^ k * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) t) := by
  exact box_sum_pow_succ 3 (fun t : ℝ => reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) t)
    Q_cont (by norm_num : (100/287 : ℝ) ≤ 5/12) l

private theorem M_val_0 :
    (∫ t in Set.Icc (100/287 : ℝ) (5/12 : ℝ), reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) t) = (581591929293227 / 3251944036112560 : ℝ) := by
  simpa using M_vals (⟨0, by norm_num⟩ : Fin 8)

private theorem M_val_1 :
    (∫ t in Set.Icc (100/287 : ℝ) (5/12 : ℝ), t * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) t) = (1740140225484289 / 25502152395533184 : ℝ) := by
  simpa using M_vals (⟨1, by norm_num⟩ : Fin 8)

private theorem M_val_2 :
    (∫ t in Set.Icc (100/287 : ℝ) (5/12 : ℝ), t ^ 2 * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) t) = (12686295493212935240435 / 486004056006671816898816 : ℝ) := by
  simpa using M_vals (⟨2, by norm_num⟩ : Fin 8)

private theorem M_val_3 :
    (∫ t in Set.Icc (100/287 : ℝ) (5/12 : ℝ), t ^ 3 * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) t) = (42399771162888799384175 / 4234782969986028431118336 : ℝ) := by
  simpa using M_vals (⟨3, by norm_num⟩ : Fin 8)

private theorem M_val_4 :
    (∫ t in Set.Icc (100/287 : ℝ) (5/12 : ℝ), t ^ 4 * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) t) = (22196105058815222117443385725 / 5764560204846751327603954814976 : ℝ) := by
  simpa using M_vals (⟨4, by norm_num⟩ : Fin 8)

private theorem M_val_5 :
    (∫ t in Set.Icc (100/287 : ℝ) (5/12 : ℝ), t ^ 5 * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) t) = (37285893018946854702595428125 / 25114668368744100660680607694848 : ℝ) := by
  simpa using M_vals (⟨5, by norm_num⟩ : Fin 8)

private theorem M_val_6 :
    (∫ t in Set.Icc (100/287 : ℝ) (5/12 : ℝ), t ^ 6 * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) t) = (431639545513377383954353720698603125 / 752116558268626943203801684181136900096 : ℝ) := by
  simpa using M_vals (⟨6, by norm_num⟩ : Fin 8)

private theorem M_val_7 :
    (∫ t in Set.Icc (100/287 : ℝ) (5/12 : ℝ), t ^ 7 * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) t) = (1249333251682680676615298624675515625 / 5617325945626784911670139333846214115328 : ℝ) := by
  simpa using M_vals (⟨7, by norm_num⟩ : Fin 8)


private theorem G2_fin (l : Fin 8) :
    (∫ x in Set.Icc (fun _ : Fin 2 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        (∑ i, x i) ^ (l : ℕ) * ∏ i, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x i))
      = (![(338249172219017954215748073529 / 10575140014008046937396989753600 : ℝ), (1012051510980158696601562610603 / 41465786195343886511265919595520 : ℝ), (3929837543567766989997783808427836553 / 210727732194321467695666624849534230528 : ℝ), (58947485027569249567697224965419141065 / 4131383167043129799301001077695232770048 : ℝ), (27762490453989322371626724918930249027908405 / 2539784327472432216639487616517455126318088192 : ℝ), (139179518109734739545344187131913711631260875 / 16597755642912820785780636340201357599695437824 : ℝ), (264665739836656318272969961689967076166405181144635625 / 41090128062869190709475068504527276539440815788437536768 : ℝ), (9049695177166082573544246277665349427277614017540625 / 1826722960778136968380024731564779981693763564462931968 : ℝ)] : Fin 8 → ℝ) l := by
  fin_cases l <;>
    (rw [G2_formula]
     norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose, Fin.prod_univ_two, Fin.sum_univ_two, Fin.prod_univ_three, Fin.sum_univ_three, Fin.prod_univ_four, Fin.sum_univ_four, M_val_0, M_val_1, M_val_2, M_val_3, M_val_4, M_val_5, M_val_6, M_val_7, M_val_0, M_val_1, M_val_2, M_val_3, M_val_4, M_val_5, M_val_6, M_val_7])

private theorem G2_0 :
    (∫ x in Set.Icc (fun _ : Fin 2 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1))) = (338249172219017954215748073529 / 10575140014008046937396989753600 : ℝ) := by
  simpa [Fin.prod_univ_two, Fin.sum_univ_two] using G2_fin (⟨0, by norm_num⟩ : Fin 8)

private theorem G2_1 :
    (∫ x in Set.Icc (fun _ : Fin 2 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (x 0 + x 1) * (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1))) = (1012051510980158696601562610603 / 41465786195343886511265919595520 : ℝ) := by
  simpa [Fin.prod_univ_two, Fin.sum_univ_two] using G2_fin (⟨1, by norm_num⟩ : Fin 8)

private theorem G2_2 :
    (∫ x in Set.Icc (fun _ : Fin 2 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (x 0 + x 1) ^ 2 * (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1))) = (3929837543567766989997783808427836553 / 210727732194321467695666624849534230528 : ℝ) := by
  simpa [Fin.prod_univ_two, Fin.sum_univ_two] using G2_fin (⟨2, by norm_num⟩ : Fin 8)

private theorem G2_3 :
    (∫ x in Set.Icc (fun _ : Fin 2 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (x 0 + x 1) ^ 3 * (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1))) = (58947485027569249567697224965419141065 / 4131383167043129799301001077695232770048 : ℝ) := by
  simpa [Fin.prod_univ_two, Fin.sum_univ_two] using G2_fin (⟨3, by norm_num⟩ : Fin 8)

private theorem G2_4 :
    (∫ x in Set.Icc (fun _ : Fin 2 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (x 0 + x 1) ^ 4 * (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1))) = (27762490453989322371626724918930249027908405 / 2539784327472432216639487616517455126318088192 : ℝ) := by
  simpa [Fin.prod_univ_two, Fin.sum_univ_two] using G2_fin (⟨4, by norm_num⟩ : Fin 8)

private theorem G2_5 :
    (∫ x in Set.Icc (fun _ : Fin 2 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (x 0 + x 1) ^ 5 * (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1))) = (139179518109734739545344187131913711631260875 / 16597755642912820785780636340201357599695437824 : ℝ) := by
  simpa [Fin.prod_univ_two, Fin.sum_univ_two] using G2_fin (⟨5, by norm_num⟩ : Fin 8)

private theorem G2_6 :
    (∫ x in Set.Icc (fun _ : Fin 2 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (x 0 + x 1) ^ 6 * (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1))) = (264665739836656318272969961689967076166405181144635625 / 41090128062869190709475068504527276539440815788437536768 : ℝ) := by
  simpa [Fin.prod_univ_two, Fin.sum_univ_two] using G2_fin (⟨6, by norm_num⟩ : Fin 8)

private theorem G2_7 :
    (∫ x in Set.Icc (fun _ : Fin 2 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (x 0 + x 1) ^ 7 * (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1))) = (9049695177166082573544246277665349427277614017540625 / 1826722960778136968380024731564779981693763564462931968 : ℝ) := by
  simpa [Fin.prod_univ_two, Fin.sum_univ_two] using G2_fin (⟨7, by norm_num⟩ : Fin 8)


private theorem G3_fin (l : Fin 8) :
    (∫ x in Set.Icc (fun _ : Fin 3 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        (∑ i, x i) ^ (l : ℕ) * ∏ i, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x i))
      = (![(196722988652695652500236581922586107797688083 / 34389763499608762454052951956846034696265216000 : ℝ), (588600990815076005492807537243261022806285881 / 89896277413778047735679974602943258818927820800 : ℝ), (5140233816675547477862552627975817235770635628201547 / 685274791952848403475482568127516473636442303996231680 : ℝ), (23110553951550627082479222569793775469568847517810213 / 2687005370192345238978628422729981102698945686864920576 : ℝ), (168484509388605651330774769539961103891955560436419201352841 / 17069088759921325052111699952998450295688739120090559632375808 : ℝ), (15176960583980460854296362468894163994047719421589452069357325 / 1338579317400433627616076538249563479734770797637765936407642112 : ℝ), (7315496759213911392916526898492832906806118693829334718203416701249375 / 561215746968024970880438578045039204541032853686946883440774348103745536 : ℝ), (873192830730325143023824490930300807947350960440490835143332882279375 / 58215928211736935625801345224153339370480321318570075195627446609117184 : ℝ)] : Fin 8 → ℝ) l := by
  fin_cases l <;>
    (rw [G3_formula]
     norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose, Fin.prod_univ_two, Fin.sum_univ_two, Fin.prod_univ_three, Fin.sum_univ_three, Fin.prod_univ_four, Fin.sum_univ_four, G2_0, G2_1, G2_2, G2_3, G2_4, G2_5, G2_6, G2_7, M_val_0, M_val_1, M_val_2, M_val_3, M_val_4, M_val_5, M_val_6, M_val_7])

private theorem G3_0 :
    (∫ x in Set.Icc (fun _ : Fin 3 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 2))) = (196722988652695652500236581922586107797688083 / 34389763499608762454052951956846034696265216000 : ℝ) := by
  simpa [Fin.prod_univ_three, Fin.sum_univ_three] using G3_fin (⟨0, by norm_num⟩ : Fin 8)

private theorem G3_1 :
    (∫ x in Set.Icc (fun _ : Fin 3 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (x 0 + x 1 + x 2) * (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 2))) = (588600990815076005492807537243261022806285881 / 89896277413778047735679974602943258818927820800 : ℝ) := by
  simpa [Fin.prod_univ_three, Fin.sum_univ_three] using G3_fin (⟨1, by norm_num⟩ : Fin 8)

private theorem G3_2 :
    (∫ x in Set.Icc (fun _ : Fin 3 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (x 0 + x 1 + x 2) ^ 2 * (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 2))) = (5140233816675547477862552627975817235770635628201547 / 685274791952848403475482568127516473636442303996231680 : ℝ) := by
  simpa [Fin.prod_univ_three, Fin.sum_univ_three] using G3_fin (⟨2, by norm_num⟩ : Fin 8)

private theorem G3_3 :
    (∫ x in Set.Icc (fun _ : Fin 3 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (x 0 + x 1 + x 2) ^ 3 * (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 2))) = (23110553951550627082479222569793775469568847517810213 / 2687005370192345238978628422729981102698945686864920576 : ℝ) := by
  simpa [Fin.prod_univ_three, Fin.sum_univ_three] using G3_fin (⟨3, by norm_num⟩ : Fin 8)

private theorem G3_4 :
    (∫ x in Set.Icc (fun _ : Fin 3 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (x 0 + x 1 + x 2) ^ 4 * (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 2))) = (168484509388605651330774769539961103891955560436419201352841 / 17069088759921325052111699952998450295688739120090559632375808 : ℝ) := by
  simpa [Fin.prod_univ_three, Fin.sum_univ_three] using G3_fin (⟨4, by norm_num⟩ : Fin 8)

private theorem G3_5 :
    (∫ x in Set.Icc (fun _ : Fin 3 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (x 0 + x 1 + x 2) ^ 5 * (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 2))) = (15176960583980460854296362468894163994047719421589452069357325 / 1338579317400433627616076538249563479734770797637765936407642112 : ℝ) := by
  simpa [Fin.prod_univ_three, Fin.sum_univ_three] using G3_fin (⟨5, by norm_num⟩ : Fin 8)

private theorem G3_6 :
    (∫ x in Set.Icc (fun _ : Fin 3 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (x 0 + x 1 + x 2) ^ 6 * (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 2))) = (7315496759213911392916526898492832906806118693829334718203416701249375 / 561215746968024970880438578045039204541032853686946883440774348103745536 : ℝ) := by
  simpa [Fin.prod_univ_three, Fin.sum_univ_three] using G3_fin (⟨6, by norm_num⟩ : Fin 8)

private theorem G3_7 :
    (∫ x in Set.Icc (fun _ : Fin 3 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (x 0 + x 1 + x 2) ^ 7 * (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 2))) = (873192830730325143023824490930300807947350960440490835143332882279375 / 58215928211736935625801345224153339370480321318570075195627446609117184 : ℝ) := by
  simpa [Fin.prod_univ_three, Fin.sum_univ_three] using G3_fin (⟨7, by norm_num⟩ : Fin 8)


private theorem G4_fin (l : Fin 8) :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        (∑ i, x i) ^ (l : ℕ) * ∏ i, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x i))
      = (![(114412502506850867381190254732410255310073510563474790513841 / 111833586315874115175314183446088192173031330310863388712960000 : ℝ), (342325585832045039049908823073686996227650498790673239027987 / 219253247403341813660596991150850702377943017983271448231936000 : ℝ), (1594056224326685839245908599543466858590110767844820299575631674413 / 668542581836802206842928947781832360540663911103348757196422895370240 : ℝ), (7959690837308296062755681644609065371748708155662020250816667494027 / 2184497772149854649304598952714070825144256650702023832812600049008640 : ℝ), (1855699581288938504895122218193612390170465277011733811903265309233303328961 / 333046328368212512779492657295042902218101623555326645910585528371007853690880 : ℝ), (5567084496501618119753975156915911666446341105073304804077170857760073694895 / 652947754212594247065980670810698911900839843372606243937034094711433234219008 : ℝ), (2382627078966318618528486765001761696323820310050166923717239315780969490287365684325 / 182504220132512433123243679366018794693814551869046618666501604173785676567938089353216 : ℝ), (730338865485598545089468604685172840506441037151378754533813715472651250805534941125 / 36510738535590722592831074917896955945794290940459854859278445074614754488245679030272 : ℝ)] : Fin 8 → ℝ) l := by
  fin_cases l <;>
    (rw [G4_formula]
     norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose, Fin.prod_univ_two, Fin.sum_univ_two, Fin.prod_univ_three, Fin.sum_univ_three, Fin.prod_univ_four, Fin.sum_univ_four, G3_0, G3_1, G3_2, G3_3, G3_4, G3_5, G3_6, G3_7, M_val_0, M_val_1, M_val_2, M_val_3, M_val_4, M_val_5, M_val_6, M_val_7])

private theorem G4_0 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 2) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 3))) = (114412502506850867381190254732410255310073510563474790513841 / 111833586315874115175314183446088192173031330310863388712960000 : ℝ) := by
  simpa [Fin.prod_univ_four, Fin.sum_univ_four] using G4_fin (⟨0, by norm_num⟩ : Fin 8)

private theorem G4_1 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (x 0 + x 1 + x 2 + x 3) * (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 2) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 3))) = (342325585832045039049908823073686996227650498790673239027987 / 219253247403341813660596991150850702377943017983271448231936000 : ℝ) := by
  simpa [Fin.prod_univ_four, Fin.sum_univ_four] using G4_fin (⟨1, by norm_num⟩ : Fin 8)

private theorem G4_2 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (x 0 + x 1 + x 2 + x 3) ^ 2 * (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 2) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 3))) = (1594056224326685839245908599543466858590110767844820299575631674413 / 668542581836802206842928947781832360540663911103348757196422895370240 : ℝ) := by
  simpa [Fin.prod_univ_four, Fin.sum_univ_four] using G4_fin (⟨2, by norm_num⟩ : Fin 8)

private theorem G4_3 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (x 0 + x 1 + x 2 + x 3) ^ 3 * (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 2) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 3))) = (7959690837308296062755681644609065371748708155662020250816667494027 / 2184497772149854649304598952714070825144256650702023832812600049008640 : ℝ) := by
  simpa [Fin.prod_univ_four, Fin.sum_univ_four] using G4_fin (⟨3, by norm_num⟩ : Fin 8)

private theorem G4_4 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (x 0 + x 1 + x 2 + x 3) ^ 4 * (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 2) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 3))) = (1855699581288938504895122218193612390170465277011733811903265309233303328961 / 333046328368212512779492657295042902218101623555326645910585528371007853690880 : ℝ) := by
  simpa [Fin.prod_univ_four, Fin.sum_univ_four] using G4_fin (⟨4, by norm_num⟩ : Fin 8)

private theorem G4_5 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (x 0 + x 1 + x 2 + x 3) ^ 5 * (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 2) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 3))) = (5567084496501618119753975156915911666446341105073304804077170857760073694895 / 652947754212594247065980670810698911900839843372606243937034094711433234219008 : ℝ) := by
  simpa [Fin.prod_univ_four, Fin.sum_univ_four] using G4_fin (⟨5, by norm_num⟩ : Fin 8)

private theorem G4_6 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (x 0 + x 1 + x 2 + x 3) ^ 6 * (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 2) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 3))) = (2382627078966318618528486765001761696323820310050166923717239315780969490287365684325 / 182504220132512433123243679366018794693814551869046618666501604173785676567938089353216 : ℝ) := by
  simpa [Fin.prod_univ_four, Fin.sum_univ_four] using G4_fin (⟨6, by norm_num⟩ : Fin 8)

private theorem G4_7 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)), (x 0 + x 1 + x 2 + x 3) ^ 7 * (reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 2) * reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 3))) = (730338865485598545089468604685172840506441037151378754533813715472651250805534941125 / 36510738535590722592831074917896955945794290940459854859278445074614754488245679030272 : ℝ) := by
  simpa [Fin.prod_univ_four, Fin.sum_univ_four] using G4_fin (⟨7, by norm_num⟩ : Fin 8)


/-! ### The reciprocal majorant integral -/

private theorem integral_sub_sum_pow (i : ℕ) (φ : ℝ) :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        (φ - ∑ j, x j) ^ i * ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      = ∑ m ∈ Finset.range (i + 1), (-1) ^ (m + i) * φ ^ m *
          (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
            (∑ j, x j) ^ (i - m) * ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
          * (Nat.choose i m : ℝ) := by
  have hcont : Continuous (fun x : Fin 4 → ℝ =>
      ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j)) :=
    continuous_finsetProd _ (fun j _ => Q_cont.comp (continuous_apply j))
  have hint : ∀ r : ℕ, IntegrableOn (fun x : Fin 4 → ℝ => (∑ j, x j) ^ r *
      ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      (Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ))) volume := by
    intro r
    apply ContinuousOn.integrableOn_compact (isCompact_box 4 _ _)
    exact (((continuous_finsetSum _ (fun j _ => continuous_apply j)).pow r).mul hcont).continuousOn
  have hfun : (fun x : Fin 4 → ℝ => (φ - ∑ j, x j) ^ i *
        ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      = fun x => ∑ m ∈ Finset.range (i + 1),
          ((-1) ^ (m + i) * φ ^ m * (Nat.choose i m : ℝ)) *
          ((∑ j, x j) ^ (i - m) * ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j)) := by
    funext x
    rw [sub_pow φ (∑ j, x j) i, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  rw [hfun]
  rw [MeasureTheory.integral_finsetSum _ (fun m hm => (hint (i - m)).const_mul _)]
  apply Finset.sum_congr rfl
  intro m hm
  rw [integral_const_mul]
  ring

private theorem integrate_R0A (φ : ℝ) :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) (φ - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      = ∑ i : Fin 8,
          (![(34993 / 2187 : ℝ), (-112 : ℝ), (448 : ℝ), (-1120 : ℝ), (1792 : ℝ),
             (-1792 : ℝ), (1024 : ℝ), (-256 : ℝ)] : Fin 8 → ℝ) i *
          (∑ m ∈ Finset.range ((i : ℕ) + 1), (-1) ^ (m + (i : ℕ)) * φ ^ m *
            (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
              (∑ j, x j) ^ ((i : ℕ) - m) * ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
            * (Nat.choose (i : ℕ) m : ℝ)) := by
  let aV : Fin 8 → ℝ := ![(34993 / 2187 : ℝ), (-112 : ℝ), (448 : ℝ), (-1120 : ℝ), (1792 : ℝ),
    (-1792 : ℝ), (1024 : ℝ), (-256 : ℝ)]
  have hpoly : ∀ x : Fin 4 → ℝ,
      reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) (φ - ∑ j, x j)
        = ∑ i : Fin 8, aV i * (φ - ∑ j, x j) ^ (i : ℕ) := by
    intro x
    rw [R0A_poly (φ - ∑ j, x j)]
    simp [Fin.sum_univ_eight, aV]
  have hcont : Continuous (fun x : Fin 4 → ℝ =>
      ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j)) :=
    continuous_finsetProd _ (fun j _ => Q_cont.comp (continuous_apply j))
  have hfun : (fun x : Fin 4 → ℝ => reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) (φ - ∑ j, x j) *
        ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      = fun x => ∑ i : Fin 8, aV i *
          ((φ - ∑ j, x j) ^ (i : ℕ) * ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j)) := by
    funext x
    rw [hpoly x, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hfun]
  rw [MeasureTheory.integral_finsetSum _ (fun i hi => ?_)]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_const_mul, integral_sub_sum_pow (i : ℕ) φ]
  · have hc : Continuous (fun x : Fin 4 → ℝ => (φ - ∑ j, x j) ^ (i : ℕ) *
        ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j)) := by
      apply Continuous.mul
      · exact (continuous_const.sub (continuous_finsetSum _ (fun j _ => continuous_apply j))).pow (i : ℕ)
      · exact hcont
    exact (hc.const_mul _).continuousOn.integrableOn_compact (isCompact_box 4 _ _)

private theorem J_ub_at_2_le :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) (2 - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (90612 / 1000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose, Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight, G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem J_ub_at_203_100_le :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((203/100 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (85148 / 1000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose, Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight, G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem J_ub_at_206_100_le :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((206/100 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (80400 / 1000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose, Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight, G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]


/-! ### Gap coordinates and the corner volume -/

private theorem measurable_gapVec :
    Measurable (fun x : Fin 4 → ℝ => ![(5/12 : ℝ) - x 3, x 3 - x 2, x 2 - x 1, x 1 - x 0]) := by
  have he : (fun x : Fin 4 → ℝ => ![(5/12 : ℝ) - x 3, x 3 - x 2, x 2 - x 1, x 1 - x 0])
      = fun x : Fin 4 → ℝ =>
          (!![0,0,0,-1; 0,0,-1,1; 0,-1,1,0; -1,1,0,0] : Matrix (Fin 4) (Fin 4) ℝ).mulVec x
            + ![(5/12 : ℝ), 0, 0, 0] := by
    funext x; exact gapVec_affine x
  rw [he]
  exact measurable_mulVec_add _ _

private theorem measurable_capInv :
    Measurable (fun z : Fin 4 → ℝ => ![z 0, z 1, z 2, z 0 + z 1 + z 2 + z 3 - 235/3444]) := by
  have he : (fun z : Fin 4 → ℝ => ![z 0, z 1, z 2, z 0 + z 1 + z 2 + z 3 - 235/3444])
      = fun z : Fin 4 → ℝ =>
          (!![1,0,0,0; 0,1,0,0; 0,0,1,0; 1,1,1,1] : Matrix (Fin 4) (Fin 4) ℝ).mulVec z
            + ![0, 0, 0, -(235/3444 : ℝ)] := by
    funext z
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  rw [he]
  exact measurable_mulVec_add _ _

private theorem capInv_map :
    Measure.map (fun z : Fin 4 → ℝ => ![z 0, z 1, z 2, z 0 + z 1 + z 2 + z 3 - 235/3444]) volume = volume := by
  have hdet : (!![1,0,0,0; 0,1,0,0; 0,0,1,0; 1,1,1,1] : Matrix (Fin 4) (Fin 4) ℝ).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ (by
      intro i j hij
      have hlt : i < j := hij
      fin_cases i <;> fin_cases j <;> norm_num at *)]
    norm_num [Fin.prod_univ_succ]
  have he : (fun z : Fin 4 → ℝ => ![z 0, z 1, z 2, z 0 + z 1 + z 2 + z 3 - 235/3444])
      = fun z : Fin 4 → ℝ =>
          (!![1,0,0,0; 0,1,0,0; 0,0,1,0; 1,1,1,1] : Matrix (Fin 4) (Fin 4) ℝ).mulVec z
            + ![0, 0, 0, -(235/3444 : ℝ)] := by
    funext z
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  rw [he]
  exact map_affine_det1 _ hdet _

private theorem gapVec_mem_domain_iff (x z : Fin 4 → ℝ)
    (hz : z = ![(5/12 : ℝ) - x 3, x 3 - x 2, x 2 - x 1, x 1 - x 0]) :
    x ∈ domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)) ↔
      (∀ i, 0 ≤ z i) ∧ (∑ i, z i) ≤ 235/3444 := by
  subst hz
  constructor
  · intro hx
    have h01 : x 0 ≤ x 1 := hx.1 (by decide)
    have h12 : x 1 ≤ x 2 := hx.1 (by decide)
    have h23 : x 2 ≤ x 3 := hx.1 (by decide)
    have h0a : (100/287 : ℝ) ≤ x 0 := (hx.2 0).1
    have h3b : x 3 ≤ (5/12 : ℝ) := (hx.2 3).2
    constructor
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]; linarith
  · intro hz
    have h0 : (0:ℝ) ≤ (5/12 : ℝ) - x 3 := by simpa using hz.1 0
    have h1 : (0:ℝ) ≤ x 3 - x 2 := by simpa using hz.1 1
    have h2 : (0:ℝ) ≤ x 2 - x 1 := by simpa using hz.1 2
    have h3 : (0:ℝ) ≤ x 1 - x 0 := by simpa using hz.1 3
    have hs : (5/12 : ℝ) - x 3 + (x 3 - x 2) + (x 2 - x 1) + (x 1 - x 0) ≤ 235/3444 := by
      simpa [Fin.sum_univ_four] using hz.2
    have hx0 : (100/287 : ℝ) ≤ x 0 := by linarith
    have hx3 : x 3 ≤ (5/12 : ℝ) := by linarith
    have h01 : x 0 ≤ x 1 := by linarith
    have h12 : x 1 ≤ x 2 := by linarith
    have h23 : x 2 ≤ x 3 := by linarith
    have e0 : x 0 ≤ 5/12 := by linarith
    have e1 : (100/287 : ℝ) ≤ x 1 := by linarith
    have e2 : (100/287 : ℝ) ≤ x 2 := by linarith
    have e3 : (100/287 : ℝ) ≤ x 3 := by linarith
    have f1 : x 1 ≤ 5/12 := by linarith
    have f2 : x 2 ≤ 5/12 := by linarith
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all <;> linarith [h01, h12, h23]
    · intro j
      fin_cases j
      · exact ⟨by simpa using hx0, by simpa using e0⟩
      · exact ⟨by simpa using e1, by simpa using f1⟩
      · exact ⟨by simpa using e2, by simpa using f2⟩
      · exact ⟨by simpa using e3, by simpa using hx3⟩

private theorem gapVec_corner_iff (φ : ℝ) (x z : Fin 4 → ℝ)
    (hz : z = ![(5/12 : ℝ) - x 3, x 3 - x 2, x 2 - x 1, x 1 - x 0]) :
    (x ∈ domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)) ∧
      (∑ i, x i) + x 2 ≥ φ) ↔
      ((∀ i, 0 ≤ z i) ∧ (∑ i, z i) ≤ 235/3444 ∧
        5 * z 0 + 4 * z 1 + 2 * z 2 + z 3 ≤ 25/12 - φ) := by
  subst hz
  have hdom := gapVec_mem_domain_iff x
    ![(5/12 : ℝ) - x 3, x 3 - x 2, x 2 - x 1, x 1 - x 0] rfl
  have hlin : 5 * (![(5/12 : ℝ) - x 3, x 3 - x 2, x 2 - x 1, x 1 - x 0] : Fin 4 → ℝ) 0
      + 4 * (![(5/12 : ℝ) - x 3, x 3 - x 2, x 2 - x 1, x 1 - x 0] : Fin 4 → ℝ) 1
      + 2 * (![(5/12 : ℝ) - x 3, x 3 - x 2, x 2 - x 1, x 1 - x 0] : Fin 4 → ℝ) 2
      + (![(5/12 : ℝ) - x 3, x 3 - x 2, x 2 - x 1, x 1 - x 0] : Fin 4 → ℝ) 3
      = 25/12 - ((∑ i, x i) + x 2) := by
    simp [Fin.sum_univ_four]; ring
  constructor
  · rintro ⟨hx, hc⟩
    refine ⟨(hdom.mp hx).1, (hdom.mp hx).2, ?_⟩
    rw [hlin]; linarith
  · rintro ⟨h1, h2, h3⟩
    exact ⟨hdom.mpr ⟨h1, h2⟩, by rw [hlin] at h3; linarith⟩

private theorem measurableSet_zcorner (ε : ℝ) :
    MeasurableSet {z : Fin 4 → ℝ | (∀ i, 0 ≤ z i) ∧ (∑ i, z i) ≤ 235/3444 ∧
      5 * z 0 + 4 * z 1 + 2 * z 2 + z 3 ≤ ε} := by
  have h1 : MeasurableSet {z : Fin 4 → ℝ | ∀ i, 0 ≤ z i} := by
    have hset : {z : Fin 4 → ℝ | ∀ i, 0 ≤ z i} = ⋂ i, {z : Fin 4 → ℝ | 0 ≤ z i} := by
      ext z; simp
    rw [hset]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  have hsum : Measurable (fun z : Fin 4 → ℝ => ∑ i, z i) :=
    Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have hlin : Measurable (fun z : Fin 4 → ℝ => 5 * z 0 + 4 * z 1 + 2 * z 2 + z 3) := by
    have h : (fun z : Fin 4 → ℝ => 5 * z 0 + 4 * z 1 + 2 * z 2 + z 3)
        = fun z => 5 * z 0 + 4 * z 1 + 2 * z 2 + 1 * z 3 := by funext z; ring
    rw [h]
    fun_prop
  exact h1.inter ((measurableSet_le hsum measurable_const).inter
    (measurableSet_le hlin measurable_const))

private theorem z_corner_vol_cap (ε : ℝ) (hεd : 235/3444 ≤ ε) (hε12 : ε ≤ 1/12) :
    volume {z : Fin 4 → ℝ | (∀ i, 0 ≤ z i) ∧ (∑ i, z i) ≤ 235/3444 ∧
      5 * z 0 + 4 * z 1 + 2 * z 2 + z 3 ≤ ε} =
      ENNReal.ofReal (ε ^ 4 / 960 - (ε - 235/3444) ^ 4 / 288) := by
  have hε0 : (0:ℝ) ≤ ε := by linarith
  have hnum1 : ε - 235/3444 ≤ 13/861 := by linarith
  have hnum2 : (13/861 : ℝ) ≤ 235/3444 := by norm_num
  let capInv := fun z : Fin 4 → ℝ => ![z 0, z 1, z 2, z 0 + z 1 + z 2 + z 3 - 235/3444]
  let A : Set (Fin 4 → ℝ) := {z | (∀ i, 0 ≤ z i) ∧ 5 * z 0 + 4 * z 1 + 2 * z 2 + z 3 ≤ ε}
  let S : Set (Fin 4 → ℝ) := {z | (∀ i, 0 ≤ z i) ∧ (∑ i, z i) ≤ 235/3444 ∧
    5 * z 0 + 4 * z 1 + 2 * z 2 + z 3 ≤ ε}
  let B' : Set (Fin 4 → ℝ) := {z | (∀ i, 0 ≤ z i) ∧ 235/3444 ≤ (∑ i, z i) ∧
    5 * z 0 + 4 * z 1 + 2 * z 2 + z 3 ≤ ε}
  let Ws : Set (Fin 4 → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ 4 * w 0 + 3 * w 1 + w 2 + w 3 ≤ ε - 235/3444}
  have hSmeas : MeasurableSet S := measurableSet_zcorner ε
  have hB'meas : MeasurableSet B' := by
    have h1 : MeasurableSet {z : Fin 4 → ℝ | ∀ i, 0 ≤ z i} := by
      have hset : {z : Fin 4 → ℝ | ∀ i, 0 ≤ z i} = ⋂ i, {z : Fin 4 → ℝ | 0 ≤ z i} := by
        ext z; simp
      rw [hset]
      exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
    have hsum : Measurable (fun z : Fin 4 → ℝ => ∑ i, z i) :=
      Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
    have hlin : Measurable (fun z : Fin 4 → ℝ => 5 * z 0 + 4 * z 1 + 2 * z 2 + z 3) := by
      have h : (fun z : Fin 4 → ℝ => 5 * z 0 + 4 * z 1 + 2 * z 2 + z 3)
          = fun z => 5 * z 0 + 4 * z 1 + 2 * z 2 + 1 * z 3 := by funext z; ring
      rw [h]; fun_prop
    exact h1.inter ((measurableSet_le measurable_const hsum).inter
      (measurableSet_le hlin measurable_const))
  have hWsmeas : MeasurableSet Ws := by
    have h1 : MeasurableSet {w : Fin 4 → ℝ | ∀ i, 0 ≤ w i} := by
      have hset : {w : Fin 4 → ℝ | ∀ i, 0 ≤ w i} = ⋂ i, {w : Fin 4 → ℝ | 0 ≤ w i} := by
        ext w; simp
      rw [hset]
      exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
    have hlin : Measurable (fun w : Fin 4 → ℝ => 4 * w 0 + 3 * w 1 + w 2 + w 3) := by
      have h : (fun w : Fin 4 → ℝ => 4 * w 0 + 3 * w 1 + w 2 + w 3)
          = fun w => 4 * w 0 + 3 * w 1 + 1 * w 2 + 1 * w 3 := by funext w; ring
      rw [h]; fun_prop
    exact h1.inter (measurableSet_le hlin measurable_const)
  have hB'Ws : B' = capInv ⁻¹' Ws := by
    ext z
    simp only [B', Ws, capInv, Set.mem_ofPred_eq, Set.mem_preimage, Fin.sum_univ_four]
    have e0 : (![z 0, z 1, z 2, z 0 + z 1 + z 2 + z 3 - 235/3444] : Fin 4 → ℝ) 0 = z 0 := by simp
    have e1 : (![z 0, z 1, z 2, z 0 + z 1 + z 2 + z 3 - 235/3444] : Fin 4 → ℝ) 1 = z 1 := by simp
    have e2 : (![z 0, z 1, z 2, z 0 + z 1 + z 2 + z 3 - 235/3444] : Fin 4 → ℝ) 2 = z 2 := by simp
    have e3 : (![z 0, z 1, z 2, z 0 + z 1 + z 2 + z 3 - 235/3444] : Fin 4 → ℝ) 3
        = z 0 + z 1 + z 2 + z 3 - 235/3444 := by simp
    simp only [e0, e1, e2, e3]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> simp <;> linarith [h1 0, h1 1, h1 2, h1 3, h2]
      · linarith [h1 0, h1 1, h1 2, h1 3, h3]
    · rintro ⟨hw, hW⟩
      have h0 := hw 0; have h1 := hw 1; have h2 := hw 2; have h3 := hw 3
      simp only [e0, e1, e2, e3] at h0 h1 h2 h3
      refine ⟨fun i => ?_, ?_, ?_⟩
      · fin_cases i <;> simp <;> linarith [h0, h1, h2, h3, hW, hnum1, hnum2]
      · linarith
      · linarith
  have hB'vol : volume B' = ENNReal.ofReal ((ε - 235/3444) ^ 4 / 288) := by
    rw [hB'Ws, ← Measure.map_apply measurable_capInv hWsmeas, capInv_map]
    exact ws_vol_4311 (ε - 235/3444) (by linarith)
  -- inclusion-exclusion: A = S ∪ B', S ∩ B' null
  have hAunion : A = S ∪ B' := by
    ext z
    simp only [A, S, B', Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨h1, h3⟩
      rcases le_total (∑ i, z i) (235/3444) with h | h
      · exact Or.inl ⟨h1, h, h3⟩
      · exact Or.inr ⟨h1, h, h3⟩
    · rintro (⟨h1, _, h3⟩ | ⟨h1, _, h3⟩)
      · exact ⟨h1, h3⟩
      · exact ⟨h1, h3⟩
  have hnull : volume (S ∩ B') = 0 := by
    refine measure_mono_null ?_ (lin_eq_null4 (fun _ : Fin 4 => (1:ℝ))
      (by intro hcon; have := congrFun hcon 0; norm_num at this) (235/3444))
    intro z hz
    rcases hz with ⟨hS, hB⟩
    simp only [S, B', Set.mem_ofPred_eq, Fin.sum_univ_four] at hS hB
    simp only [Set.mem_ofPred_eq, one_mul, Fin.sum_univ_four]
    linarith [hS.2.1, hB.2.1]
  have hB'sub : B' ⊆ A := fun z hz => ⟨hz.1, hz.2.2⟩
  have hAvol : volume A = ENNReal.ofReal (ε ^ 4 / 960) := ws_vol_5421 ε hε0
  have hAne : volume A ≠ ⊤ := by rw [hAvol]; exact ENNReal.ofReal_ne_top
  have hsum_eq : volume A = volume S + volume B' := by
    rw [hAunion]
    have h := measure_union_add_inter (μ := volume) S hB'meas
    rw [hnull, add_zero] at h
    exact h
  have hSvol : volume S = volume A - volume B' :=
    (ENNReal.sub_eq_of_eq_add (by rw [hB'vol]; exact ENNReal.ofReal_ne_top) hsum_eq).symm
  rw [hSvol, hAvol, hB'vol, ← ENNReal.ofReal_sub _ (by positivity)]


private theorem chamber_corner_vol (φ : ℝ) (hφ : (2 : ℝ) ≤ φ) (hφtop : φ ≤ (1735/861 : ℝ)) :
    volume {x : Fin 4 → ℝ | x ∈ domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)) ∧
      (∑ i, x i) + x 2 ≥ φ} =
      ENNReal.ofReal ((25/12 - φ) ^ 4 / 960 - (25/12 - φ - 235/3444) ^ 4 / 288) := by
  have hd1 : (25/12 - 1735/861 : ℝ) = 235/3444 := by norm_num
  have hεd : 235/3444 ≤ 25/12 - φ := by linarith
  have hε12 : 25/12 - φ ≤ 1/12 := by linarith
  have hset : {x : Fin 4 → ℝ | x ∈ domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)) ∧
      (∑ i, x i) + x 2 ≥ φ} =
      (fun x : Fin 4 → ℝ => ![(5/12 : ℝ) - x 3, x 3 - x 2, x 2 - x 1, x 1 - x 0]) ⁻¹'
        {z : Fin 4 → ℝ | (∀ i, 0 ≤ z i) ∧ (∑ i, z i) ≤ 235/3444 ∧
          5 * z 0 + 4 * z 1 + 2 * z 2 + z 3 ≤ 25/12 - φ} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact gapVec_corner_iff φ x _ rfl
  rw [hset, ← Measure.map_apply measurable_gapVec (measurableSet_zcorner _), gapVec_map]
  exact z_corner_vol_cap (25/12 - φ) hεd hε12

/-! ### Chamber basics and integrability -/

private theorem ch_compact :
    IsCompact (domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ))) :=
  Wu04I1.domain_isCompact _ _

private theorem ch_measurable :
    MeasurableSet (domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ))) :=
  ch_compact.measurableSet

private theorem ch_pos {x : Fin 4 → ℝ}
    (hx : x ∈ domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ))) (j : Fin 4) :
    (0:ℝ) < x j := by
  have h := (hx.2 j).1
  linarith

private theorem ch_le_hi {x : Fin 4 → ℝ}
    (hx : x ∈ domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ))) (j : Fin 4) :
    x j ≤ 5/12 := (hx.2 j).2

private theorem ch_sum_ge {x : Fin 4 → ℝ}
    (hx : x ∈ domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ))) :
    (400/287 : ℝ) ≤ ∑ j, x j := by
  have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => (hx.2 j).1)
  have h4 : (∑ j : Fin 4, (100/287 : ℝ)) = 400/287 := by
    simp [Finset.sum_const, Finset.card_univ]; norm_num
  linarith

private theorem ch_sum_le {x : Fin 4 → ℝ}
    (hx : x ∈ domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ))) :
    ∑ j, x j ≤ 5/3 := by
  have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => (hx.2 j).2)
  have h4 : (∑ j : Fin 4, (5/12 : ℝ)) = 5/3 := by
    simp [Finset.sum_const, Finset.card_univ]; norm_num
  linarith

private theorem ch_prod_pos {x : Fin 4 → ℝ}
    (hx : x ∈ domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ))) :
    0 < ∏ j, x j :=
  Finset.prod_pos fun j _ => ch_pos hx j

private theorem integrable_inv_chamber {φ : ℝ} (hφ : 2 ≤ φ) :
    IntegrableOn (fun x : Fin 4 → ℝ => 1 / ((φ - ∑ j, x j) * ∏ j, x j))
      (domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ))) volume := by
  apply ContinuousOn.integrableOn_compact ch_compact
  have hsumc : Continuous (fun x : Fin 4 → ℝ => ∑ j, x j) :=
    continuous_finsetSum _ (fun j _ => continuous_apply j)
  have hprodc : Continuous (fun x : Fin 4 → ℝ => ∏ j, x j) :=
    continuous_finsetProd _ (fun j _ => continuous_apply j)
  apply ContinuousOn.div continuousOn_const
  · exact continuousOn_const.sub hsumc.continuousOn |>.mul hprodc.continuousOn
  · intro x hx
    have hS := ch_sum_le hx
    have hp := ch_prod_pos hx
    have h1 : 0 < φ - ∑ j, x j := by linarith
    exact (mul_pos h1 hp).ne'

private theorem integrable_kernel_ch {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    (φ : ℝ) :
    IntegrableOn (fun x : Fin 4 → ℝ => ω ((φ - ∑ j, x j) / x 2) / ((∏ j, x j) * x 2))
      (domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ))) volume := by
  let Ch : Set (Fin 4 → ℝ) := domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ))
  let K : (Fin 4 → ℝ) → ℝ := fun x => ω ((φ - ∑ j, x j) / x 2) / ((∏ j, x j) * x 2)
  let C1 : Set (Fin 4 → ℝ) := {x | x ∈ Ch ∧ (∑ j, x j) + x 2 ≤ φ}
  have hC1compact : IsCompact C1 := by
    have hlin : Continuous (fun x : Fin 4 → ℝ => (∑ j, x j) + x 2) :=
      (continuous_finsetSum _ (fun j _ => continuous_apply j)).add (continuous_apply 2)
    exact ch_compact.inter_right (isClosed_le hlin continuous_const)
  have hC1meas : MeasurableSet C1 := hC1compact.isClosed.measurableSet
  have hargcont : ContinuousOn (fun x : Fin 4 → ℝ => (φ - ∑ j, x j) / x 2) C1 := by
    apply ContinuousOn.div
    · exact continuousOn_const.sub
        (continuous_finsetSum _ (fun j _ => continuous_apply j)).continuousOn
    · exact (continuous_apply 2).continuousOn
    · intro x hx; exact (ch_pos hx.1 2).ne'
  have hmaps : Set.MapsTo (fun x : Fin 4 → ℝ => (φ - ∑ j, x j) / x 2) C1 (Set.Ici (1:ℝ)) := by
    intro x hx
    show 1 ≤ (φ - ∑ j, x j) / x 2
    rw [le_div_iff₀ (ch_pos hx.1 2)]
    have := hx.2
    linarith
  have hcomp : ContinuousOn (fun x : Fin 4 → ℝ => ω ((φ - ∑ j, x j) / x 2)) C1 :=
    hω.1.comp' hargcont hmaps
  have hcont : ContinuousOn K C1 := by
    apply ContinuousOn.div hcomp
    · exact ((continuous_finsetProd _ (fun j _ => continuous_apply j)).continuousOn).mul
        (continuous_apply 2).continuousOn
    · intro x hx
      exact (mul_pos (ch_prod_pos hx.1) (ch_pos hx.1 2)).ne'
  have hint1 : IntegrableOn K C1 volume := hcont.integrableOn_compact hC1compact
  have hind : Ch.indicator K = C1.indicator K := by
    funext x
    by_cases hx : x ∈ Ch
    · rw [indicator_of_mem hx]
      by_cases hx1 : x ∈ C1
      · rw [indicator_of_mem hx1]
      · rw [indicator_of_notMem hx1]
        have hx2 : 0 < x 2 := ch_pos hx 2
        have hsum : φ < (∑ j, x j) + x 2 := by
          by_contra hle
          exact hx1 ⟨hx, le_of_not_gt hle⟩
        have hu : (φ - ∑ j, x j) / x 2 < 1 := by
          rw [div_lt_one hx2]; linarith
        show ω ((φ - ∑ j, x j) / x 2) / ((∏ j, x j) * x 2) = 0
        rw [hz _ hu]
        simp
    · rw [indicator_of_notMem hx]
      symm
      apply indicator_of_notMem
      intro hmem
      exact hx hmem.1
  have h1 : Integrable (C1.indicator K) volume := hint1.integrable_indicator hC1meas
  have h2 : Integrable (Ch.indicator K) volume := by rwa [← hind] at h1
  exact (integrable_indicator_iff ch_measurable).mp h2

private theorem kernel_le_inv_of_le {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} {x : Fin 4 → ℝ} (hp : ∀ j, 0 < x j) (hT : 0 < φ - ∑ j, x j)
    (hu2 : (φ - ∑ j, x j) / x 2 ≤ 2) :
    ω ((φ - ∑ j, x j) / x 2) / ((∏ j, x j) * x 2)
      ≤ 1 / ((φ - ∑ j, x j) * ∏ j, x j) := by
  set u := (φ - ∑ j, x j) / x 2 with hu
  have hx2 : 0 < x 2 := hp 2
  have hprod : 0 < ∏ j, x j := Finset.prod_pos fun j _ => hp j
  by_cases h1 : 1 ≤ u
  · have hωu : ω u = 1 / u := hω.2.1 u h1 hu2
    rw [hωu]
    have he : (1 / u) / ((∏ j, x j) * x 2) = 1 / ((φ - ∑ j, x j) * ∏ j, x j) := by
      rw [hu]
      have hx20 : x 2 ≠ 0 := hx2.ne'
      have hT0 : φ - ∑ j, x j ≠ 0 := hT.ne'
      have hp0 : (∏ j, x j) ≠ 0 := hprod.ne'
      field_simp
    rw [he]
  · push_neg at h1
    have h0 : ω u = 0 := hz u h1
    rw [h0]
    simp only [zero_div]
    exact div_nonneg zero_le_one (mul_pos hT hprod).le

/-! ### The integral comparison J <= J_ub and monotonicity -/

private theorem R0A_cont : Continuous (fun t : ℝ => reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) t) := by
  unfold reciprocalUpper; fun_prop

private theorem J_le_Jub (φ : ℝ) (hφ1 : 2 ≤ φ) (hφ2 : φ ≤ 206/100) :
    (∫ x in domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        1 / ((φ - ∑ j, x j) * ∏ j, x j))
      ≤ (1/24 : ℝ) * ∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
          reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) (φ - ∑ j, x j) *
            ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j) := by
  let Ch : Set (Fin 4 → ℝ) := domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ))
  let bx : Set (Fin 4 → ℝ) := Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ))
  let F1 : (Fin 4 → ℝ) → ℝ := fun x => 1 / ((φ - ∑ j, x j) * ∏ j, x j)
  let F2 : (Fin 4 → ℝ) → ℝ := fun x => reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) (φ - ∑ j, x j) *
    ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j)
  change (∫ x in Ch, F1 x) ≤ (1/24 : ℝ) * ∫ x in bx, F2 x
  have hsumc : Continuous (fun x : Fin 4 → ℝ => ∑ j, x j) :=
    continuous_finsetSum _ (fun j _ => continuous_apply j)
  have hprodc : Continuous (fun x : Fin 4 → ℝ => ∏ j, x j) :=
    continuous_finsetProd _ (fun j _ => continuous_apply j)
  have hQc : Continuous (fun x : Fin 4 → ℝ => ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j)) :=
    continuous_finsetProd _ (fun j _ => Q_cont.comp (continuous_apply j))
  have hsym1 : ∀ (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ), F1 (fun i => x (σ i)) = F1 x := by
    intro σ x
    simp only [F1]
    have hsum : (∑ j, x (σ j)) = ∑ j, x j := Equiv.sum_comp σ (fun j => x j)
    have hprod : (∏ j, x (σ j)) = ∏ j, x j := Equiv.prod_comp σ (fun j => x j)
    rw [hsum, hprod]
  have hsym2 : ∀ (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ), F2 (fun i => x (σ i)) = F2 x := by
    intro σ x
    simp only [F2]
    have hsum : (∑ j, x (σ j)) = ∑ j, x j := Equiv.sum_comp σ (fun j => x j)
    have hprod : (∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x (σ j)))
        = ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j) :=
      Equiv.prod_comp σ (fun j => reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
    rw [hsum, hprod]
  have hcont1 : ContinuousOn F1 bx := by
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_const.sub hsumc.continuousOn |>.mul hprodc.continuousOn
    · intro x hx
      have hb := (box_mem_iff 4 x).mp hx
      have hSle : ∑ j, x j ≤ 5/3 := by
        have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => (hb j).2)
        have h4 : (∑ j : Fin 4, (5/12:ℝ)) = 5/3 := by
          simp [Finset.sum_const, Finset.card_univ]; norm_num
        linarith
      have hp : 0 < ∏ j, x j := Finset.prod_pos fun j _ => by linarith [(hb j).1]
      have h1 : 0 < φ - ∑ j, x j := by linarith
      exact (mul_pos h1 hp).ne'
  have hcont2 : ContinuousOn F2 bx := by
    apply ContinuousOn.mul
    · exact R0A_cont.comp_continuousOn (continuousOn_const.sub hsumc.continuousOn)
    · exact hQc.continuousOn
  have hle : ∀ x ∈ bx, F1 x ≤ F2 x := by
    intro x hx
    have hb := (box_mem_iff 4 x).mp hx
    have hSlo : (400/287 : ℝ) ≤ ∑ j, x j := by
      have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => (hb j).1)
      have h4 : (∑ j : Fin 4, (100/287:ℝ)) = 400/287 := by
        simp [Finset.sum_const, Finset.card_univ]; norm_num
      linarith
    have hShi : ∑ j, x j ≤ 5/3 := by
      have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => (hb j).2)
      have h4 : (∑ j : Fin 4, (5/12:ℝ)) = 5/3 := by
        simp [Finset.sum_const, Finset.card_univ]; norm_num
      linarith
    have hTlo : (1/3 : ℝ) ≤ φ - ∑ j, x j := by linarith
    have hThi : φ - ∑ j, x j ≤ 2/3 := by
      have hnum : (206/100 - 400/287 : ℝ) ≤ 2/3 := by norm_num
      linarith
    have hR0 : 1 / (φ - ∑ j, x j) ≤ reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) (φ - ∑ j, x j) := by
      have h := reciprocal_cell_upper 8 (a := (1/3 : ℝ)) (b := (2/3 : ℝ))
        (by norm_num) (by norm_num) (show φ - ∑ j, x j ∈ Set.Icc (1/3 : ℝ) (2/3) from ⟨hTlo, hThi⟩)
      convert h using 2 <;> norm_num
    have hQle : ∀ j : Fin 4, 1 / x j ≤ reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j) := by
      intro j
      have h := reciprocal_cell_upper 5 (a := (100/287 : ℝ)) (b := (5/12 : ℝ))
        (by norm_num) (by norm_num) (hb j)
      convert h using 2 <;> norm_num
    have hTpos : 0 < φ - ∑ j, x j := by linarith
    have hpQ : ∏ j, (1 / x j) ≤ ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j) := by
      exact Finset.prod_le_prod₀ (fun j _ => div_nonneg zero_le_one (by linarith [(hb j).1]))
        (fun j _ => hQle j)
    have hF1eq : F1 x = (1 / (φ - ∑ j, x j)) * ∏ j, (1 / x j) := by
      simp only [F1]
      rw [show (∏ j, (1 / x j)) = 1 / ∏ j, x j from by rw [Finset.prod_div_distrib]; simp]
      rw [div_mul_div_comm, mul_one]
    have hleft_nonneg : (0:ℝ) ≤ ∏ j, (1 / x j) :=
      Finset.prod_nonneg fun j _ => div_nonneg zero_le_one (by linarith [(hb j).1])
    have hR0nonneg : (0:ℝ) ≤ reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) (φ - ∑ j, x j) :=
      le_trans (by positivity) hR0
    rw [hF1eq]
    calc (1 / (φ - ∑ j, x j)) * ∏ j, (1 / x j)
        ≤ reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) (φ - ∑ j, x j) * ∏ j, (1 / x j) :=
          mul_le_mul_of_nonneg_right hR0 hleft_nonneg
      _ ≤ reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) (φ - ∑ j, x j) *
            ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j) :=
          mul_le_mul_of_nonneg_left hpQ hR0nonneg
  have hint1 : IntegrableOn F1 bx := hcont1.integrableOn_compact (isCompact_box 4 _ _)
  have hint2 : IntegrableOn F2 bx := hcont2.integrableOn_compact (isCompact_box 4 _ _)
  have hmono : (∫ x in bx, F1 x) ≤ ∫ x in bx, F2 x :=
    setIntegral_mono_on hint1 hint2 (measurableSet_box 4 _ _) hle
  have hsymA := integral_chamber_eq_box_on F1 hsym1 hcont1 (by norm_num : (100/287 : ℝ) ≤ 5/12)
  have hsymB := integral_chamber_eq_box_on F2 hsym2 hcont2 (by norm_num : (100/287 : ℝ) ≤ 5/12)
  change (∫ x in Ch, F1 x) ≤ (1/24 : ℝ) * ∫ x in bx, F2 x
  rw [show (∫ x in Ch, F1 x) = (1/24 : ℝ) * ∫ x in bx, F1 x from hsymA]
  exact mul_le_mul_of_nonneg_left hmono (by norm_num)

private theorem J_antitone {φ1 φ2 : ℝ} (h1 : 2 ≤ φ1) (h12 : φ1 ≤ φ2) :
    (∫ x in domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        1 / ((φ2 - ∑ j, x j) * ∏ j, x j))
      ≤ ∫ x in domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        1 / ((φ1 - ∑ j, x j) * ∏ j, x j) := by
  apply setIntegral_mono_on (integrable_inv_chamber (le_trans h1 h12)) (integrable_inv_chamber h1)
    ch_measurable
  intro x hx
  have hSle := ch_sum_le hx
  have hp := ch_prod_pos hx
  have hT1 : 0 < φ1 - ∑ j, x j := by linarith
  have hT2 : 0 < φ2 - ∑ j, x j := by linarith
  have hrec : 1 / (φ2 - ∑ j, x j) ≤ 1 / (φ1 - ∑ j, x j) :=
    one_div_le_one_div_of_le hT1 (by linarith)
  calc 1 / ((φ2 - ∑ j, x j) * ∏ j, x j)
      = (1 / (φ2 - ∑ j, x j)) * (1 / ∏ j, x j) := by rw [div_mul_div_comm, one_mul]
    _ ≤ (1 / (φ1 - ∑ j, x j)) * (1 / ∏ j, x j) :=
        mul_le_mul_of_nonneg_right hrec (by positivity)
    _ = 1 / ((φ1 - ∑ j, x j) * ∏ j, x j) := by rw [div_mul_div_comm, one_mul]

/-! ### Decomposition of the Buchstab integral into J - R -/

private theorem buchstabIntegral_eq_J_sub_R {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ1 : 2 ≤ φ) (hφ2 : φ ≤ 206/100) :
    buchstabIntegral ω 2 (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)) φ
      = (∫ x in domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
          1 / ((φ - ∑ j, x j) * ∏ j, x j))
        - ∫ x in {x : Fin 4 → ℝ | x ∈ domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)) ∧
            φ < (∑ j, x j) + x 2},
            1 / ((φ - ∑ j, x j) * ∏ j, x j) := by
  let Ch : Set (Fin 4 → ℝ) := domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ))
  let C1 : Set (Fin 4 → ℝ) := {x | x ∈ Ch ∧ (∑ j, x j) + x 2 ≤ φ}
  let C2 : Set (Fin 4 → ℝ) := {x | x ∈ Ch ∧ φ < (∑ j, x j) + x 2}
  let f : (Fin 4 → ℝ) → ℝ := fun x => 1 / ((φ - ∑ j, x j) * ∏ j, x j)
  let K : (Fin 4 → ℝ) → ℝ := fun x => ω ((φ - ∑ j, x j) / x 2) / ((∏ j, x j) * x 2)
  have hlin : Continuous (fun x : Fin 4 → ℝ => (∑ j, x j) + x 2) :=
    (continuous_finsetSum _ (fun j _ => continuous_apply j)).add (continuous_apply 2)
  have hC2meas : MeasurableSet C2 :=
    ch_compact.isClosed.measurableSet.inter (isOpen_lt continuous_const hlin).measurableSet
  have hC1_eq : ∀ x ∈ C1, K x = f x := by
    intro x hx
    have hx2 : 0 < x 2 := ch_pos hx.1 2
    have hT : 0 < φ - ∑ j, x j := by
      have := ch_sum_le hx.1; linarith
    have hu1 : 1 ≤ (φ - ∑ j, x j) / x 2 := by
      rw [le_div_iff₀ hx2]; have := hx.2; linarith
    have hu2 : (φ - ∑ j, x j) / x 2 ≤ 2 := by
      rw [div_le_iff₀ hx2]
      have hSge := ch_sum_ge hx.1
      have hx2ge : (100/287 : ℝ) ≤ x 2 := (hx.1.2 2).1
      have hnum : (206/100 - 400/287 : ℝ) ≤ 2 * (100/287) := by norm_num
      linarith
    have hωu : ω ((φ - ∑ j, x j) / x 2) = 1 / ((φ - ∑ j, x j) / x 2) :=
      hω.2.1 _ hu1 hu2
    simp only [K, f]
    rw [hωu]
    have hx20 : x 2 ≠ 0 := hx2.ne'
    have hT0 : φ - ∑ j, x j ≠ 0 := hT.ne'
    have hp0 : (∏ j, x j) ≠ 0 := (ch_prod_pos hx.1).ne'
    field_simp
  have hC2_eq : ∀ x ∈ C2, K x = 0 := by
    intro x hx
    have hx2 : 0 < x 2 := ch_pos hx.1 2
    have hu : (φ - ∑ j, x j) / x 2 < 1 := by
      rw [div_lt_one hx2]; have := hx.2; linarith
    simp only [K]
    rw [hz _ hu]; simp
  have hfun : ∀ x ∈ Ch, f x = K x + C2.indicator f x := by
    intro x hx
    by_cases h2 : x ∈ C2
    · rw [indicator_of_mem h2, hC2_eq x h2, zero_add]
    · rw [indicator_of_notMem h2, add_zero]
      exact (hC1_eq x ⟨hx, by
        by_contra hgt
        exact h2 ⟨hx, lt_of_not_ge hgt⟩⟩).symm
  have hint_f : IntegrableOn f Ch volume := integrable_inv_chamber hφ1
  have hint_K : IntegrableOn K Ch volume := integrable_kernel_ch hω hz φ
  have hint_ind : IntegrableOn (C2.indicator f) Ch volume := by
    have hC2sub : C2 ⊆ Ch := fun x hx => hx.1
    have h1 : IntegrableOn f C2 volume := hint_f.mono_set hC2sub
    exact (h1.integrable_indicator hC2meas).integrableOn
  have hInt : (∫ x in Ch, f x) = ∫ x in Ch, (K x + C2.indicator f x) :=
    setIntegral_congr_fun ch_measurable hfun
  have hsum := integral_add hint_K hint_ind
  rw [hInt, hsum]
  have hind2 : (∫ x in Ch, C2.indicator f x) = ∫ x in C2, f x := by
    rw [setIntegral_indicator hC2meas, Set.inter_eq_right.mpr (fun x (hx : x ∈ C2) => hx.1)]
  rw [hind2]
  have hKint : (∫ x in Ch, K x) =
      buchstabIntegral ω 2 (fun j => (100/287 : ℝ)) (fun j => (5/12 : ℝ)) φ := rfl
  rw [hKint]
  ring

/-! ### Volumes in the gap coordinates: the no-cap regime and the lower bound -/

private theorem z_corner_vol_nocap (ε : ℝ) (hε0 : 0 ≤ ε) (hεd : ε ≤ 235/3444) :
    volume {z : Fin 4 → ℝ | (∀ i, 0 ≤ z i) ∧ (∑ i, z i) ≤ 235/3444 ∧
      5 * z 0 + 4 * z 1 + 2 * z 2 + z 3 ≤ ε} =
      ENNReal.ofReal (ε ^ 4 / 960) := by
  have hset : {z : Fin 4 → ℝ | (∀ i, 0 ≤ z i) ∧ (∑ i, z i) ≤ 235/3444 ∧
      5 * z 0 + 4 * z 1 + 2 * z 2 + z 3 ≤ ε} =
      {z : Fin 4 → ℝ | (∀ i, 0 ≤ z i) ∧ 5 * z 0 + 4 * z 1 + 2 * z 2 + z 3 ≤ ε} := by
    ext z
    constructor
    · intro h; exact ⟨h.1, h.2.2⟩
    · intro h
      refine ⟨h.1, ?_, h.2⟩
      have h0 := h.1 0; have h1 := h.1 1; have h2 := h.1 2; have h3 := h.1 3
      have hYle : z 0 + z 1 + z 2 + z 3 ≤ 5 * z 0 + 4 * z 1 + 2 * z 2 + z 3 := by linarith
      calc (∑ i, z i) = z 0 + z 1 + z 2 + z 3 := by simp [Fin.sum_univ_four]
        _ ≤ 5 * z 0 + 4 * z 1 + 2 * z 2 + z 3 := hYle
        _ ≤ ε := h.2
        _ ≤ 235/3444 := hεd
  rw [hset]
  exact ws_vol_5421 ε hε0

private theorem chamber_corner_vol_nocap (φ : ℝ) (hφ : (1735/861 : ℝ) ≤ φ) (hφtop : φ ≤ (203/100 : ℝ)) :
    volume {x : Fin 4 → ℝ | x ∈ domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)) ∧
      (∑ i, x i) + x 2 ≥ φ} =
      ENNReal.ofReal ((25/12 - φ) ^ 4 / 960) := by
  have hd1 : (25/12 - 1735/861 : ℝ) = 235/3444 := by norm_num
  have hε0 : (0:ℝ) ≤ 25/12 - φ := by linarith
  have hεd : 25/12 - φ ≤ 235/3444 := by linarith
  have hset : {x : Fin 4 → ℝ | x ∈ domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)) ∧
      (∑ i, x i) + x 2 ≥ φ} =
      (fun x : Fin 4 → ℝ => ![(5/12 : ℝ) - x 3, x 3 - x 2, x 2 - x 1, x 1 - x 0]) ⁻¹'
        {z : Fin 4 → ℝ | (∀ i, 0 ≤ z i) ∧ (∑ i, z i) ≤ 235/3444 ∧
          5 * z 0 + 4 * z 1 + 2 * z 2 + z 3 ≤ 25/12 - φ} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact gapVec_corner_iff φ x _ rfl
  rw [hset, ← Measure.map_apply measurable_gapVec (measurableSet_zcorner _), gapVec_map]
  exact z_corner_vol_nocap (25/12 - φ) hε0 hεd

private theorem chamber_corner_vol_ge (φ : ℝ) (hφ1 : 2 ≤ φ) (hφ2 : φ ≤ 203/100) :
    ENNReal.ofReal ((25/12 - φ) ^ 4 / 960 - (25/12 - φ - 235/3444) ^ 4 / 288)
      ≤ volume {x : Fin 4 → ℝ | x ∈ domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)) ∧
          (∑ i, x i) + x 2 ≥ φ} := by
  rcases le_total φ (1735/861) with h | h
  · rw [chamber_corner_vol φ hφ1 h]
  · rw [chamber_corner_vol_nocap φ h hφ2]
    apply ENNReal.ofReal_le_ofReal
    have hpos : (0:ℝ) ≤ (25/12 - φ - 235/3444) ^ 4 / 288 := by positivity
    linarith

private theorem volume_real_C2_ge {φ c : ℝ} (hc : φ < c) :
    volume.real {x : Fin 4 → ℝ | x ∈ domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)) ∧
        c ≤ (∑ i, x i) + x 2}
      ≤ volume.real {x : Fin 4 → ℝ | x ∈ domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)) ∧
          φ < (∑ i, x i) + x 2} := by
  apply measureReal_mono
  rintro x ⟨hx, hle⟩
  exact ⟨hx, lt_of_lt_of_le hc hle⟩
  · exact ne_of_lt (lt_of_le_of_lt (measure_mono (fun x (hx : x ∈ _) => hx.1))
      ch_compact.measure_lt_top)


private theorem corner_W_nonneg (c : ℝ) (hc1 : 2 ≤ c) (hc2 : c ≤ 203/100) :
    0 ≤ (25/12 - c) ^ 4 / 960 - (25/12 - c - 235/3444) ^ 4 / 288 := by
  set ε := 25/12 - c with hε
  have hεlo : (4/75 : ℝ) ≤ ε := by linarith
  have hεhi : ε ≤ 1/12 := by linarith
  have hεpos : (0:ℝ) ≤ ε := by linarith
  rcases le_total ε (235/3444) with h | h
  · have h1 : 235/3444 - ε ≤ ε / 2 := by linarith
    have habs : ε - 235/3444 = -(235/3444 - ε) := by ring
    rw [habs]
    have h2 : (-(235/3444 - ε)) ^ 4 = (235/3444 - ε) ^ 4 := by ring
    rw [h2]
    have h3 : (235/3444 - ε) ^ 4 ≤ (ε / 2) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
    have h4 : (ε / 2) ^ 4 / 288 ≤ ε ^ 4 / 960 := by
      have he : (ε / 2) ^ 4 = ε ^ 4 / 16 := by ring
      rw [he]
      have hε4 : 0 ≤ ε ^ 4 := by positivity
      nlinarith
    linarith
  · have h1 : ε - 235/3444 ≤ ε / 2 := by linarith
    have h3 : (ε - 235/3444) ^ 4 ≤ (ε / 2) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
    have h4 : (ε / 2) ^ 4 / 288 ≤ ε ^ 4 / 960 := by
      have he : (ε / 2) ^ 4 = ε ^ 4 / 16 := by ring
      rw [he]
      have hε4 : 0 ≤ ε ^ 4 := by positivity
      nlinarith
    linarith

private theorem R_lower_bound {φ c : ℝ} (hφ1 : 2 ≤ φ) (hφc : φ < c)
    (hc1 : 2 ≤ c) (hc2 : c ≤ 203/100) (Rlb : ℝ)
    (hRlb : Rlb ≤ 3125 / c ^ 5 * ((25/12 - c) ^ 4 / 960 - (25/12 - c - 235/3444) ^ 4 / 288)) :
    Rlb ≤ ∫ x in {x : Fin 4 → ℝ | x ∈ domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)) ∧
        φ < (∑ i, x i) + x 2}, 1 / ((φ - ∑ j, x j) * ∏ j, x j) := by
  let Ch : Set (Fin 4 → ℝ) := domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ))
  let C2 : Set (Fin 4 → ℝ) := {x | x ∈ Ch ∧ φ < (∑ i, x i) + x 2}
  let f : (Fin 4 → ℝ) → ℝ := fun x => 1 / ((φ - ∑ j, x j) * ∏ j, x j)
  have hC2meas : MeasurableSet C2 := by
    have hlin : Continuous (fun x : Fin 4 → ℝ => (∑ j, x j) + x 2) :=
      (continuous_finsetSum _ (fun j _ => continuous_apply j)).add (continuous_apply 2)
    exact ch_compact.isClosed.measurableSet.inter (isOpen_lt continuous_const hlin).measurableSet
  have hsub : C2 ⊆ Ch := fun x hx => hx.1
  have hintf : IntegrableOn f C2 volume := (integrable_inv_chamber hφ1).mono_set hsub
  have hpoint : ∀ x ∈ C2, 3125 / φ ^ 5 ≤ f x := by
    intro x hx
    have hp : ∀ j, 0 < x j := fun j => ch_pos hx.1 j
    have hT : 0 < φ - ∑ j, x j := by
      have := ch_sum_le hx.1; linarith
    have hprod : 0 < ∏ j, x j := ch_prod_pos hx.1
    let z5 : Fin 5 → ℝ := Fin.cons (φ - ∑ j, x j) x
    have hz5nn : ∀ i ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ z5 i := by
      intro i _
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [z5] using hT.le
      · simpa [z5] using (hp j).le
    have hsum5 : (∑ i : Fin 5, (1/5 : ℝ) * z5 i) = φ / 5 := by
      rw [Fin.sum_univ_succ]
      simp only [z5, Fin.cons_zero, Fin.cons_succ]
      rw [show (∑ i : Fin 4, (1/5 : ℝ) * x i) = (1/5) * ∑ i : Fin 4, x i by rw [Finset.mul_sum]]
      ring
    have hamgm := Real.geom_mean_le_arith_mean_weighted (s := (Finset.univ : Finset (Fin 5)))
      (w := fun _ : Fin 5 => (1/5 : ℝ)) (z := z5) (fun i _ => by norm_num) (by norm_num) hz5nn
    rw [hsum5] at hamgm
    have hpow := pow_le_pow_left₀ (Finset.prod_nonneg (fun i hi => Real.rpow_nonneg (hz5nn i hi) _)) hamgm 5
    have hlhs : (∏ i : Fin 5, z5 i ^ (1/5 : ℝ)) ^ 5 = (φ - ∑ j, x j) * ∏ j, x j := by
      rw [← Finset.prod_pow]
      have h1 : (∏ i : Fin 5, (z5 i ^ (1/5 : ℝ)) ^ 5) = ∏ i : Fin 5, z5 i := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hz5nn i hi)]
        norm_num
      rw [h1]
      simp [z5, Fin.prod_univ_succ]
    rw [hlhs] at hpow
    have hpos5 : 0 < (φ / 5) ^ 5 := by positivity
    have h1 : 1 / (φ / 5) ^ 5 ≤ 1 / ((φ - ∑ j, x j) * ∏ j, x j) := by
      apply one_div_le_one_div_of_le (mul_pos hT hprod)
      exact hpow
    have h2 : (3125 : ℝ) / φ ^ 5 = 1 / (φ / 5) ^ 5 := by
      field_simp
      ring
    rw [h2]
    exact h1
  have hconst : IntegrableOn (fun _ : Fin 4 → ℝ => 3125 / φ ^ 5) C2 volume := by
    have hfin : volume C2 ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono hsub) ch_compact.measure_lt_top)
    exact integrableOn_const hfin
  have hmono : (∫ x in C2, 3125 / φ ^ 5) ≤ ∫ x in C2, f x :=
    setIntegral_mono_on hconst hintf hC2meas hpoint
  have hvol : volume.real {x : Fin 4 → ℝ | x ∈ Ch ∧ c ≤ (∑ i, x i) + x 2} ≤ volume.real C2 :=
    volume_real_C2_ge hφc
  have hDmeas : MeasurableSet {x : Fin 4 → ℝ | x ∈ Ch ∧ c ≤ (∑ i, x i) + x 2} := by
    have hlin : Continuous (fun x : Fin 4 → ℝ => (∑ j, x j) + x 2) :=
      (continuous_finsetSum _ (fun j _ => continuous_apply j)).add (continuous_apply 2)
    exact (ch_compact.inter_right (isClosed_le continuous_const hlin)).isClosed.measurableSet
  have hDne : volume {x : Fin 4 → ℝ | x ∈ Ch ∧ c ≤ (∑ i, x i) + x 2} ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono (fun x hx => hx.1)) ch_compact.measure_lt_top)
  have hVc : ((25/12 - c) ^ 4 / 960 - (25/12 - c - 235/3444) ^ 4 / 288)
      ≤ volume.real {x : Fin 4 → ℝ | x ∈ Ch ∧ c ≤ (∑ i, x i) + x 2} := by
    have h := chamber_corner_vol_ge c hc1 hc2
    have h2 := ENNReal.toReal_mono hDne h
    rwa [ENNReal.toReal_ofReal (corner_W_nonneg c hc1 hc2)] at h2
  have hnonnegcoef : (0:ℝ) ≤ 3125 / φ ^ 5 := by positivity
  have hWnn : 0 ≤ (25/12 - c) ^ 4 / 960 - (25/12 - c - 235/3444) ^ 4 / 288 :=
    corner_W_nonneg c hc1 hc2
  have hstep1 : (3125 / φ ^ 5) * ((25/12 - c) ^ 4 / 960 - (25/12 - c - 235/3444) ^ 4 / 288)
      ≤ (3125 / φ ^ 5) * volume.real C2 :=
    mul_le_mul_of_nonneg_left (le_trans hVc hvol) hnonnegcoef
  have hcoef : (3125 / c ^ 5) ≤ 3125 / φ ^ 5 := by
    apply div_le_div_of_nonneg_left (by norm_num)
    · positivity
    · exact pow_le_pow_left₀ (by linarith) (le_of_lt hφc) 5
  calc Rlb ≤ 3125 / c ^ 5 * ((25/12 - c) ^ 4 / 960 - (25/12 - c - 235/3444) ^ 4 / 288) := hRlb
    _ ≤ 3125 / φ ^ 5 * ((25/12 - c) ^ 4 / 960 - (25/12 - c - 235/3444) ^ 4 / 288) :=
        mul_le_mul_of_nonneg_right hcoef hWnn
    _ ≤ (3125 / φ ^ 5) * volume.real C2 := hstep1
    _ = ∫ x in C2, 3125 / φ ^ 5 := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in C2, f x := hmono
/-! ### The three phi regimes -/

private theorem u_le_two_of_phi_le {φ : ℝ} (hφ : φ ≤ 600/287) {x : Fin 4 → ℝ}
    (hx : x ∈ domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ))) :
    (φ - ∑ j, x j) / x 2 ≤ 2 := by
  have hx2 : 0 < x 2 := ch_pos hx 2
  rw [div_le_iff₀ hx2]
  have hS := ch_sum_ge hx
  have hx2ge : (100/287 : ℝ) ≤ x 2 := (hx.2 2).1
  linarith

private theorem caseB1_bound {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ1 : 203/100 ≤ φ) (hφ2 : φ ≤ 206/100) :
    buchstabIntegral ω 2 (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)) φ
      ≤ (85148 / 1000000000 : ℝ) := by
  have h2 : (2 : ℝ) ≤ φ := by linarith
  rw [buchstabIntegral_eq_J_sub_R hω hz h2 hφ2]
  let Ch : Set (Fin 4 → ℝ) := domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ))
  let C2 : Set (Fin 4 → ℝ) := {x | x ∈ Ch ∧ φ < (∑ i, x i) + x 2}
  have hC2meas : MeasurableSet C2 := by
    have hlin : Continuous (fun x : Fin 4 → ℝ => (∑ j, x j) + x 2) :=
      (continuous_finsetSum _ (fun j _ => continuous_apply j)).add (continuous_apply 2)
    exact ch_compact.isClosed.measurableSet.inter (isOpen_lt continuous_const hlin).measurableSet
  have hRnn : 0 ≤ ∫ x in C2, 1 / ((φ - ∑ j, x j) * ∏ j, x j) := by
    apply setIntegral_nonneg hC2meas
    intro x hx
    have hT : 0 < φ - ∑ j, x j := by
      have := ch_sum_le hx.1; linarith
    exact div_nonneg zero_le_one (mul_pos hT (ch_prod_pos hx.1)).le
  have hJ1 : (∫ x in Ch, 1 / ((φ - ∑ j, x j) * ∏ j, x j))
      ≤ ∫ x in Ch, 1 / ((203/100 - ∑ j, x j) * ∏ j, x j) :=
    J_antitone (by norm_num) hφ1
  have hJ2 := J_le_Jub (203/100) (by norm_num) (by norm_num)
  have hJ3 : (1/24 : ℝ) * (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
      reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) (203/100 - ∑ j, x j) *
        ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ (85148 / 1000000000 : ℝ) := by
    have h := J_ub_at_203_100_le
    linarith
  linarith

private theorem kernel_split_le {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ1 : 206/100 ≤ φ) (hφ2 : φ ≤ 421/200) {x : Fin 4 → ℝ}
    (hx : x ∈ domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ))) :
    ω ((φ - ∑ j, x j) / x 2) / ((∏ j, x j) * x 2)
      ≤ 1 / ((φ - ∑ j, x j) * ∏ j, x j) +
        (if 2 < (φ - ∑ j, x j) / x 2 then
          (((421/200 : ℝ) - 4*(100/287 : ℝ)) / (100/287 : ℝ) - 2) / (2 * (100/287 : ℝ) ^ 5) else 0) := by
  set u := (φ - ∑ j, x j) / x 2 with hu
  have hp : ∀ j, 0 < x j := fun j => ch_pos hx j
  have hx2 : 0 < x 2 := hp 2
  have hprod : 0 < ∏ j, x j := ch_prod_pos hx
  have hT : 0 < φ - ∑ j, x j := by
    have := ch_sum_le hx; linarith
  have hux : u * x 2 = φ - ∑ j, x j := by
    rw [hu]; field_simp
  by_cases hle2 : u ≤ 2
  · rw [if_neg (not_lt.mpr hle2), add_zero]
    exact kernel_le_inv_of_le hω hz hp hT hle2
  · push_neg at hle2
    rw [if_pos hle2]
    have hub : u ≤ ((421/200 : ℝ) - 4*(100/287 : ℝ)) / (100/287 : ℝ) := by
      have hS := ch_sum_ge hx
      have hx2ge : (100/287 : ℝ) ≤ x 2 := (hx.2 2).1
      rw [hu, div_le_div_iff₀ hx2 (by norm_num)]
      nlinarith [hS, hx2ge, hφ2]
    have hub3 : ((421/200 : ℝ) - 4*(100/287 : ℝ)) / (100/287 : ℝ) ≤ 3 := by norm_num
    have hu3 : u ≤ 3 := le_trans hub hub3
    have hform := Wu04Buchstab.formula_two_three hω ⟨le_of_lt hle2, hu3⟩
    have hlog : Real.log (u - 1) ≤ u - 2 := by
      have := Real.log_le_sub_one_of_pos (show 0 < u - 1 by linarith)
      linarith
    have hK : ω u / ((∏ j, x j) * x 2) = (1 + Real.log (u - 1)) / ((φ - ∑ j, x j) * ∏ j, x j) := by
      rw [hform]
      have hx20 : x 2 ≠ 0 := hx2.ne'
      have hT0 : φ - ∑ j, x j ≠ 0 := hT.ne'
      have hp0 : (∏ j, x j) ≠ 0 := hprod.ne'
      rw [hu]
      field_simp
    rw [hK]
    have h1 : (1 + Real.log (u - 1)) / ((φ - ∑ j, x j) * ∏ j, x j)
        = 1 / ((φ - ∑ j, x j) * ∏ j, x j)
          + Real.log (u - 1) / ((φ - ∑ j, x j) * ∏ j, x j) := by ring
    rw [h1]
    have hlogbound : Real.log (u - 1) / ((φ - ∑ j, x j) * ∏ j, x j)
        ≤ (((421/200 : ℝ) - 4*(100/287 : ℝ)) / (100/287 : ℝ) - 2) / (2 * (100/287 : ℝ) ^ 5) := by
      have hden : (2 * (100/287 : ℝ)) * ((100/287) ^ 4) ≤ (φ - ∑ j, x j) * ∏ j, x j := by
        have h1 : 2 * (100/287 : ℝ) ≤ φ - ∑ j, x j := by
          have hx2ge : (100/287 : ℝ) ≤ x 2 := (hx.2 2).1
          nlinarith [hux, hle2, hx2]
        have h2 : (100/287 : ℝ) ^ 4 ≤ ∏ j, x j := by
          have h := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin 4 => (100/287 : ℝ)) (g := fun j => x j)
            (fun j _ => by norm_num) (fun j _ => (hx.2 j).1)
          simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
        nlinarith [h1, h2, hprod, hx2]
      have hlognn : 0 ≤ Real.log (u - 1) := Real.log_nonneg (by linarith)
      have hnumle : Real.log (u - 1) ≤ ((421/200 : ℝ) - 4*(100/287 : ℝ)) / (100/287 : ℝ) - 2 := by linarith
      have hcpos : 0 < (2 * (100/287 : ℝ)) * ((100/287) ^ 4) := by positivity
      calc Real.log (u - 1) / ((φ - ∑ j, x j) * ∏ j, x j)
          ≤ (((421/200 : ℝ) - 4*(100/287 : ℝ)) / (100/287 : ℝ) - 2) / ((2 * (100/287 : ℝ)) * ((100/287) ^ 4)) :=
            div_le_div₀ (by norm_num : (0:ℝ) ≤ ((421/200 : ℝ) - 4*(100/287 : ℝ)) / (100/287 : ℝ) - 2)
              hnumle hcpos hden
        _ = (((421/200 : ℝ) - 4*(100/287 : ℝ)) / (100/287 : ℝ) - 2) / (2 * (100/287 : ℝ) ^ 5) := by ring
    linarith [hlogbound]

private theorem caseB2_bound {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ1 : 206/100 ≤ φ) (hφ2 : φ ≤ 421/200) :
    buchstabIntegral ω 2 (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)) φ
      ≤ (80400 / 1000000000 : ℝ) + 4 / 1000000 := by
  classical
  let Ch : Set (Fin 4 → ℝ) := domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ))
  let K : (Fin 4 → ℝ) → ℝ := fun x => ω ((φ - ∑ j, x j) / x 2) / ((∏ j, x j) * x 2)
  let f : (Fin 4 → ℝ) → ℝ := fun x => 1 / ((φ - ∑ j, x j) * ∏ j, x j)
  let Cu : Set (Fin 4 → ℝ) := {x | x ∈ Ch ∧ (∑ j, x j) + 2 * x 2 < φ}
  let c : ℝ := (((421/200 : ℝ) - 4*(100/287 : ℝ)) / (100/287 : ℝ) - 2) / (2 * (100/287 : ℝ) ^ 5)
  have hc : 0 ≤ c := by unfold c; norm_num
  have hlin : Continuous (fun x : Fin 4 → ℝ => (∑ j, x j) + 2 * x 2) :=
    (continuous_finsetSum _ (fun j _ => continuous_apply j)).add (continuous_const.mul (continuous_apply 2))
  have hCumeas : MeasurableSet Cu :=
    ch_compact.isClosed.measurableSet.inter (isOpen_lt hlin continuous_const).measurableSet
  have hpoint : ∀ x ∈ Ch, K x ≤ f x + c * (if x ∈ Cu then (1:ℝ) else 0) := by
    intro x hx
    have hx2 : 0 < x 2 := ch_pos hx 2
    have hx2ge : (100/287 : ℝ) ≤ x 2 := (hx.2 2).1
    have hS := ch_sum_ge hx
    have hiff : (2 < (φ - ∑ j, x j) / x 2) ↔ x ∈ Cu := by
      constructor
      · intro h2
        refine ⟨hx, ?_⟩
        rw [lt_div_iff₀ hx2] at h2
        linarith
      · intro hmem
        rw [lt_div_iff₀ hx2]
        have := hmem.2
        linarith
    have hsplit := kernel_split_le hω hz hφ1 hφ2 hx
    by_cases hmem : x ∈ Cu
    · rw [if_pos hmem]
      rw [if_pos (hiff.mpr hmem)] at hsplit
      simpa [K, f, c] using hsplit
    · rw [if_neg hmem]
      rw [if_neg (fun h => hmem (hiff.mp h))] at hsplit
      simpa [K, f, c] using hsplit
  have hintK : IntegrableOn K Ch volume := integrable_kernel_ch hω hz φ
  have hintf : IntegrableOn f Ch volume := integrable_inv_chamber (by linarith : 2 ≤ φ)
  have hintind : IntegrableOn (fun x : Fin 4 → ℝ => c * (if x ∈ Cu then (1:ℝ) else 0)) Ch volume := by
    have heq : (fun x : Fin 4 → ℝ => c * (if x ∈ Cu then (1:ℝ) else 0))
        = Cu.indicator (fun _ : Fin 4 → ℝ => c) := by
      funext x
      by_cases hx : x ∈ Cu <;> simp [Set.indicator, hx]
    rw [heq]
    have hinf : volume Cu ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (measure_mono (fun x (hx : x ∈ Cu) => hx.1)) ch_compact.measure_lt_top)
    have h1 : IntegrableOn (fun _ : Fin 4 → ℝ => c) Cu volume := integrableOn_const hinf
    exact (h1.integrable_indicator hCumeas).integrableOn
  have hineq := setIntegral_mono_on hintK (hintf.add hintind) ch_measurable hpoint
  have hRHS : (∫ x in Ch, f x + c * (if x ∈ Cu then (1:ℝ) else 0))
      = (∫ x in Ch, f x) + c * volume.real Cu := by
    rw [integral_add hintf hintind]
    congr 1
    have heq : (fun x : Fin 4 → ℝ => c * (if x ∈ Cu then (1:ℝ) else 0))
        = fun x => c * Cu.indicator (fun _ : Fin 4 → ℝ => (1:ℝ)) x := by
      funext x
      by_cases hx : x ∈ Cu <;> simp [Set.indicator, hx]
    rw [heq, integral_const_mul]
    congr 1
    rw [setIntegral_indicator hCumeas, setIntegral_const, smul_eq_mul, mul_one,
      Set.inter_eq_right.mpr (fun x (hx : x ∈ Cu) => hx.1)]
  have hineq' : (∫ x in Ch, K x) ≤ (∫ x in Ch, f x) + c * volume.real Cu := by
    rw [← hRHS]
    simpa only [Pi.add_apply] using hineq
  have hvolCh : volume.real Ch = (235/3444 : ℝ) ^ 4 / 24 := by
    have h := Task562.ordered_volume 4 (a := (100/287 : ℝ)) (b := (5/12 : ℝ)) (by norm_num)
    have hb : (5/12 : ℝ) - 100/287 = 235/3444 := by norm_num
    rw [hb] at h
    simpa [Ch, Nat.factorial] using h
  have hvolCu : volume.real Cu ≤ (235/3444 : ℝ) ^ 4 / 24 := by
    rw [← hvolCh]
    apply measureReal_mono
    · exact fun x hx => hx.1
    · have hlt : volume Ch < ⊤ := ch_compact.measure_lt_top
      exact ne_of_lt hlt
  have hcvol : c * volume.real Cu ≤ 4 / 1000000 := by
    have hcvol2 : c * ((235/3444 : ℝ) ^ 4 / 24) ≤ 4 / 1000000 := by
      unfold c
      norm_num
    have := mul_le_mul_of_nonneg_left hvolCu hc
    linarith
  have hJ1 : (∫ x in Ch, f x) ≤ ∫ x in Ch, 1 / ((206/100 - ∑ j, x j) * ∏ j, x j) :=
    J_antitone (by norm_num) hφ1
  have hJ2 : (∫ x in Ch, 1 / ((206/100 - ∑ j, x j) * ∏ j, x j))
      ≤ 1 / 24 * (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
          reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) (206/100 - ∑ j, x j) *
            ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j)) :=
    J_le_Jub (206/100) (by norm_num) (by norm_num)
  have hJ3 : (1/24 : ℝ) * (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
      reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) (206/100 - ∑ j, x j) *
        ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ (80400 / 1000000000 : ℝ) := by
    have h := J_ub_at_206_100_le
    linarith
  have hIK : (∫ x in Ch, K x) = buchstabIntegral ω 2 (fun _ : Fin 4 => (100/287 : ℝ))
      (fun _ : Fin 4 => (5/12 : ℝ)) φ := rfl
  rw [← hIK]
  calc (∫ x in Ch, K x) ≤ (∫ x in Ch, f x) + c * volume.real Cu := hineq'
    _ ≤ (∫ x in Ch, 1 / ((206/100 - ∑ j, x j) * ∏ j, x j)) + 4 / 1000000 :=
        add_le_add hJ1 hcvol
    _ ≤ (1/24 * (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) (206/100 - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))) + 4 / 1000000 :=
        add_le_add_left hJ2 _
    _ ≤ 80400 / 1000000000 + 4 / 1000000 := add_le_add_left hJ3 _

private theorem caseA_piece {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ a b B Rlb : ℝ} (ha : 2 ≤ a) (hφ1 : a ≤ φ) (hφ2 : φ < b) (hb : b ≤ 203/100)
    (hB : (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) (a - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j)) ≤ 24 * B)
    (hRlb : Rlb ≤ 3125 / b ^ 5 * ((25/12 - b) ^ 4 / 960 - (25/12 - b - 235/3444) ^ 4 / 288))
    (hfin : B - Rlb ≤ (42971 / 500000000 : ℝ)) :
    buchstabIntegral ω 2 (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)) φ
      ≤ (42971 / 500000000 : ℝ) := by
  have hφ1' : 2 ≤ φ := le_trans ha hφ1
  have hφ2' : φ ≤ 206/100 := by linarith
  rw [buchstabIntegral_eq_J_sub_R hω hz hφ1' hφ2']
  have hJ1 : (∫ x in domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        1 / ((φ - ∑ j, x j) * ∏ j, x j))
      ≤ ∫ x in domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        1 / ((a - ∑ j, x j) * ∏ j, x j) := J_antitone ha hφ1
  have hJ2 := J_le_Jub a ha (by linarith)
  have hJ3 : (1/24 : ℝ) * (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) (a - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j)) ≤ B := by
    linarith
  have hJ : (∫ x in domain (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        1 / ((φ - ∑ j, x j) * ∏ j, x j)) ≤ B := le_trans hJ1 (le_trans hJ2 hJ3)
  have hR := R_lower_bound hφ1' hφ2 (by linarith) hb Rlb hRlb
  linarith

/-! ### The grid lemmas -/

private theorem Jub_grid_0 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((2 / 1 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (18122199 / 200000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_1 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((4001 / 2000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (45257073 / 500000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_2 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((2001 / 1000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (18083501 / 200000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_3 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((4003 / 2000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (90321071 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_4 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((1001 / 500 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (18044969 / 200000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_5 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((801 / 400 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (3605153 / 40000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_6 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((2003 / 1000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (9003301 / 100000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_7 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((8013 / 4000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (4499259 / 50000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_8 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((4007 / 2000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (449687 / 5000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_9 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((1603 / 800 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (11236209 / 125000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_10 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((501 / 250 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (17968399 / 200000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_11 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((8017 / 4000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (89794369 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_12 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((4009 / 2000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (89746793 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_13 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((8019 / 4000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (89699269 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_14 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((401 / 200 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (17930359 / 200000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_15 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((8021 / 4000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (89604371 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_16 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((4011 / 2000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (44778499 / 500000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_17 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((8023 / 4000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (22377419 / 250000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_18 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((1003 / 500 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (22365601 / 250000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_19 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((321 / 160 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (44707591 / 500000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_20 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((4013 / 2000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (8936801 / 100000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_21 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((8027 / 4000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (89320889 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_22 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((2007 / 1000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (89273817 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_23 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((8029 / 4000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (22306699 / 250000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_24 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((803 / 400 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (5573739 / 62500000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_25 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((8031 / 4000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (44566451 / 500000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_26 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((251 / 125 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (8908603 / 100000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_27 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((8033 / 4000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (89039207 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_28 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((4017 / 2000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (44496217 / 500000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_29 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((1607 / 800 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (8894571 / 100000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_30 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((2009 / 1000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (22224759 / 250000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_31 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((8037 / 4000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (88852411 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_32 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((4019 / 2000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (17761167 / 200000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_33 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((201 / 100 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (88712831 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_34 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((4021 / 2000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (88620023 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_35 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((2011 / 1000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (88527411 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_36 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((4023 / 2000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (88434993 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_37 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((503 / 250 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (88342769 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_38 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((2013 / 1000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (88158901 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_39 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((1007 / 500 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (87975803 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_40 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((403 / 200 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (21948367 / 250000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_41 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((252 / 125 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (87611893 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_42 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((2017 / 1000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (87431073 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_43 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((1009 / 500 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (87251003 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_44 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((2019 / 1000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (43535839 / 500000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_45 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((101 / 50 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (43446547 / 500000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_46 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((2021 / 1000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (43357623 / 500000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_47 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((1011 / 500 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (86538129 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_48 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((2023 / 1000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (86361739 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_49 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((253 / 125 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (10773259 / 125000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_50 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((81 / 40 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (86011123 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_51 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((1013 / 500 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (85836887 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_52 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((2027 / 1000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (133849 / 1562500000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_53 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((507 / 250 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (85490539 / 1000000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]

private theorem Jub_grid_54 :
    (∫ x in Set.Icc (fun _ : Fin 4 => (100/287 : ℝ)) (fun _ => (5/12 : ℝ)),
        reciprocalUpper 8 (1/2 : ℝ) (1/3 : ℝ) ((2029 / 1000 : ℝ) - ∑ j, x j) *
          ∏ j, reciprocalUpper 5 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j))
      ≤ 24 * (42659209 / 500000000000 : ℝ) := by
  rw [integrate_R0A]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    Fin.prod_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight,
    G4_0, G4_1, G4_2, G4_3, G4_4, G4_5, G4_6, G4_7]


/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,16, Table 1 row 3 page 30, numerical maximisation of the Buchstab
integral, low window phi between 2 and 421 / 200. Class HARD. -/
theorem window_low {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : 2 ≤ φ) (hφtop : φ ≤ (421 / 200 : ℝ)) :
    buchstabIntegral ω 2 (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)) φ ≤ ((42971 / 500000000) : ℝ) := by
  have hlo : (fun j : Fin 4 => (r2j16_lo j : ℝ)) = fun _ => (100/287 : ℝ) := by
    funext j; fin_cases j <;> norm_num [r2j16_lo]
  have hhi : (fun j : Fin 4 => (r2j16_hi j : ℝ)) = fun _ => (5/12 : ℝ) := by
    funext j; fin_cases j <;> norm_num [r2j16_hi]
  rw [hlo, hhi]
  rcases le_total φ (203/100 : ℝ) with hA | hA
  · rcases lt_or_ge φ (203/100 : ℝ) with hlt | hge
    · rcases lt_or_ge φ (4001 / 2000 : ℝ) with h1 | h1
      · exact caseA_piece (a := (2 / 1 : ℝ)) (b := (4001 / 2000 : ℝ)) (B := (18122199 / 200000000000 : ℝ)) (Rlb := (953537 / 200000000000 : ℝ)) hω hz (by norm_num) (by linarith) h1 (by norm_num) (Jub_grid_0) (by norm_num) (by norm_num)
      · rcases lt_or_ge φ (2001 / 1000 : ℝ) with h2 | h2
        · exact caseA_piece (a := (4001 / 2000 : ℝ)) (b := (2001 / 1000 : ℝ)) (B := (45257073 / 500000000000 : ℝ)) (Rlb := (1162357 / 250000000000 : ℝ)) hω hz (by norm_num) h1 h2 (by norm_num) (Jub_grid_1) (by norm_num) (by norm_num)
        · rcases lt_or_ge φ (4003 / 2000 : ℝ) with h3 | h3
          · exact caseA_piece (a := (2001 / 1000 : ℝ)) (b := (4003 / 2000 : ℝ)) (B := (18083501 / 200000000000 : ℝ)) (Rlb := (113333 / 25000000000 : ℝ)) hω hz (by norm_num) h2 h3 (by norm_num) (Jub_grid_2) (by norm_num) (by norm_num)
          · rcases lt_or_ge φ (1001 / 500 : ℝ) with h4 | h4
            · exact caseA_piece (a := (4003 / 2000 : ℝ)) (b := (1001 / 500 : ℝ)) (B := (90321071 / 1000000000000 : ℝ)) (Rlb := (4419343 / 1000000000000 : ℝ)) hω hz (by norm_num) h3 h4 (by norm_num) (Jub_grid_3) (by norm_num) (by norm_num)
            · rcases lt_or_ge φ (801 / 400 : ℝ) with h5 | h5
              · exact caseA_piece (a := (1001 / 500 : ℝ)) (b := (801 / 400 : ℝ)) (B := (18044969 / 200000000000 : ℝ)) (Rlb := (4307477 / 1000000000000 : ℝ)) hω hz (by norm_num) h4 h5 (by norm_num) (Jub_grid_4) (by norm_num) (by norm_num)
              · rcases lt_or_ge φ (2003 / 1000 : ℝ) with h6 | h6
                · exact caseA_piece (a := (801 / 400 : ℝ)) (b := (2003 / 1000 : ℝ)) (B := (3605153 / 40000000000 : ℝ)) (Rlb := (4197703 / 1000000000000 : ℝ)) hω hz (by norm_num) h5 h6 (by norm_num) (Jub_grid_5) (by norm_num) (by norm_num)
                · rcases lt_or_ge φ (8013 / 4000 : ℝ) with h7 | h7
                  · exact caseA_piece (a := (2003 / 1000 : ℝ)) (b := (8013 / 4000 : ℝ)) (B := (9003301 / 100000000000 : ℝ)) (Rlb := (828719 / 200000000000 : ℝ)) hω hz (by norm_num) h6 h7 (by norm_num) (Jub_grid_6) (by norm_num) (by norm_num)
                  · rcases lt_or_ge φ (4007 / 2000 : ℝ) with h8 | h8
                    · exact caseA_piece (a := (8013 / 4000 : ℝ)) (b := (4007 / 2000 : ℝ)) (B := (4499259 / 50000000000 : ℝ)) (Rlb := (2045001 / 500000000000 : ℝ)) hω hz (by norm_num) h7 h8 (by norm_num) (Jub_grid_7) (by norm_num) (by norm_num)
                    · rcases lt_or_ge φ (1603 / 800 : ℝ) with h9 | h9
                      · exact caseA_piece (a := (4007 / 2000 : ℝ)) (b := (1603 / 800 : ℝ)) (B := (449687 / 5000000000 : ℝ)) (Rlb := (4036923 / 1000000000000 : ℝ)) hω hz (by norm_num) h8 h9 (by norm_num) (Jub_grid_8) (by norm_num) (by norm_num)
                      · rcases lt_or_ge φ (501 / 250 : ℝ) with h10 | h10
                        · exact caseA_piece (a := (1603 / 800 : ℝ)) (b := (501 / 250 : ℝ)) (B := (11236209 / 125000000000 : ℝ)) (Rlb := (796871 / 200000000000 : ℝ)) hω hz (by norm_num) h9 h10 (by norm_num) (Jub_grid_9) (by norm_num) (by norm_num)
                        · rcases lt_or_ge φ (8017 / 4000 : ℝ) with h11 | h11
                          · exact caseA_piece (a := (501 / 250 : ℝ)) (b := (8017 / 4000 : ℝ)) (B := (17968399 / 200000000000 : ℝ)) (Rlb := (491537 / 125000000000 : ℝ)) hω hz (by norm_num) h10 h11 (by norm_num) (Jub_grid_10) (by norm_num) (by norm_num)
                          · rcases lt_or_ge φ (4009 / 2000 : ℝ) with h12 | h12
                            · exact caseA_piece (a := (8017 / 4000 : ℝ)) (b := (4009 / 2000 : ℝ)) (B := (89794369 / 1000000000000 : ℝ)) (Rlb := (1940371 / 500000000000 : ℝ)) hω hz (by norm_num) h11 h12 (by norm_num) (Jub_grid_11) (by norm_num) (by norm_num)
                            · rcases lt_or_ge φ (8019 / 4000 : ℝ) with h13 | h13
                              · exact caseA_piece (a := (4009 / 2000 : ℝ)) (b := (8019 / 4000 : ℝ)) (B := (89746793 / 1000000000000 : ℝ)) (Rlb := (3829691 / 1000000000000 : ℝ)) hω hz (by norm_num) h12 h13 (by norm_num) (Jub_grid_12) (by norm_num) (by norm_num)
                              · rcases lt_or_ge φ (401 / 200 : ℝ) with h14 | h14
                                · exact caseA_piece (a := (8019 / 4000 : ℝ)) (b := (401 / 200 : ℝ)) (B := (89699269 / 1000000000000 : ℝ)) (Rlb := (1889571 / 500000000000 : ℝ)) hω hz (by norm_num) h13 h14 (by norm_num) (Jub_grid_13) (by norm_num) (by norm_num)
                                · rcases lt_or_ge φ (8021 / 4000 : ℝ) with h15 | h15
                                  · exact caseA_piece (a := (401 / 200 : ℝ)) (b := (8021 / 4000 : ℝ)) (B := (17930359 / 200000000000 : ℝ)) (Rlb := (3729091 / 1000000000000 : ℝ)) hω hz (by norm_num) h14 h15 (by norm_num) (Jub_grid_14) (by norm_num) (by norm_num)
                                  · rcases lt_or_ge φ (4011 / 2000 : ℝ) with h16 | h16
                                    · exact caseA_piece (a := (8021 / 4000 : ℝ)) (b := (4011 / 2000 : ℝ)) (B := (89604371 / 1000000000000 : ℝ)) (Rlb := (735907 / 200000000000 : ℝ)) hω hz (by norm_num) h15 h16 (by norm_num) (Jub_grid_15) (by norm_num) (by norm_num)
                                    · rcases lt_or_ge φ (8023 / 4000 : ℝ) with h17 | h17
                                      · exact caseA_piece (a := (4011 / 2000 : ℝ)) (b := (8023 / 4000 : ℝ)) (B := (44778499 / 500000000000 : ℝ)) (Rlb := (453809 / 125000000000 : ℝ)) hω hz (by norm_num) h16 h17 (by norm_num) (Jub_grid_16) (by norm_num) (by norm_num)
                                      · rcases lt_or_ge φ (1003 / 500 : ℝ) with h18 | h18
                                        · exact caseA_piece (a := (8023 / 4000 : ℝ)) (b := (1003 / 500 : ℝ)) (B := (22377419 / 250000000000 : ℝ)) (Rlb := (35819 / 10000000000 : ℝ)) hω hz (by norm_num) h17 h18 (by norm_num) (Jub_grid_17) (by norm_num) (by norm_num)
                                        · rcases lt_or_ge φ (321 / 160 : ℝ) with h19 | h19
                                          · exact caseA_piece (a := (1003 / 500 : ℝ)) (b := (321 / 160 : ℝ)) (B := (22365601 / 250000000000 : ℝ)) (Rlb := (441727 / 125000000000 : ℝ)) hω hz (by norm_num) h18 h19 (by norm_num) (Jub_grid_18) (by norm_num) (by norm_num)
                                          · rcases lt_or_ge φ (4013 / 2000 : ℝ) with h20 | h20
                                            · exact caseA_piece (a := (321 / 160 : ℝ)) (b := (4013 / 2000 : ℝ)) (B := (44707591 / 500000000000 : ℝ)) (Rlb := (3486217 / 1000000000000 : ℝ)) hω hz (by norm_num) h19 h20 (by norm_num) (Jub_grid_19) (by norm_num) (by norm_num)
                                            · rcases lt_or_ge φ (8027 / 4000 : ℝ) with h21 | h21
                                              · exact caseA_piece (a := (4013 / 2000 : ℝ)) (b := (8027 / 4000 : ℝ)) (B := (8936801 / 100000000000 : ℝ)) (Rlb := (3439101 / 1000000000000 : ℝ)) hω hz (by norm_num) h20 h21 (by norm_num) (Jub_grid_20) (by norm_num) (by norm_num)
                                              · rcases lt_or_ge φ (2007 / 1000 : ℝ) with h22 | h22
                                                · exact caseA_piece (a := (8027 / 4000 : ℝ)) (b := (2007 / 1000 : ℝ)) (B := (89320889 / 1000000000000 : ℝ)) (Rlb := (212029 / 62500000000 : ℝ)) hω hz (by norm_num) h21 h22 (by norm_num) (Jub_grid_21) (by norm_num) (by norm_num)
                                                · rcases lt_or_ge φ (8029 / 4000 : ℝ) with h23 | h23
                                                  · exact caseA_piece (a := (2007 / 1000 : ℝ)) (b := (8029 / 4000 : ℝ)) (B := (89273817 / 1000000000000 : ℝ)) (Rlb := (669261 / 200000000000 : ℝ)) hω hz (by norm_num) h22 h23 (by norm_num) (Jub_grid_22) (by norm_num) (by norm_num)
                                                  · rcases lt_or_ge φ (803 / 400 : ℝ) with h24 | h24
                                                    · exact caseA_piece (a := (8029 / 4000 : ℝ)) (b := (803 / 400 : ℝ)) (B := (22306699 / 250000000000 : ℝ)) (Rlb := (165031 / 50000000000 : ℝ)) hω hz (by norm_num) h23 h24 (by norm_num) (Jub_grid_23) (by norm_num) (by norm_num)
                                                    · rcases lt_or_ge φ (8031 / 4000 : ℝ) with h25 | h25
                                                      · exact caseA_piece (a := (803 / 400 : ℝ)) (b := (8031 / 4000 : ℝ)) (B := (5573739 / 62500000000 : ℝ)) (Rlb := (3255407 / 1000000000000 : ℝ)) hω hz (by norm_num) h24 h25 (by norm_num) (Jub_grid_24) (by norm_num) (by norm_num)
                                                      · rcases lt_or_ge φ (251 / 125 : ℝ) with h26 | h26
                                                        · exact caseA_piece (a := (8031 / 4000 : ℝ)) (b := (251 / 125 : ℝ)) (B := (44566451 / 500000000000 : ℝ)) (Rlb := (3210663 / 1000000000000 : ℝ)) hω hz (by norm_num) h25 h26 (by norm_num) (Jub_grid_25) (by norm_num) (by norm_num)
                                                        · rcases lt_or_ge φ (8033 / 4000 : ℝ) with h27 | h27
                                                          · exact caseA_piece (a := (251 / 125 : ℝ)) (b := (8033 / 4000 : ℝ)) (B := (8908603 / 100000000000 : ℝ)) (Rlb := (1583193 / 500000000000 : ℝ)) hω hz (by norm_num) h26 h27 (by norm_num) (Jub_grid_26) (by norm_num) (by norm_num)
                                                          · rcases lt_or_ge φ (4017 / 2000 : ℝ) with h28 | h28
                                                            · exact caseA_piece (a := (8033 / 4000 : ℝ)) (b := (4017 / 2000 : ℝ)) (B := (89039207 / 1000000000000 : ℝ)) (Rlb := (3122571 / 1000000000000 : ℝ)) hω hz (by norm_num) h27 h28 (by norm_num) (Jub_grid_27) (by norm_num) (by norm_num)
                                                            · rcases lt_or_ge φ (1607 / 800 : ℝ) with h29 | h29
                                                              · exact caseA_piece (a := (4017 / 2000 : ℝ)) (b := (1607 / 800 : ℝ)) (B := (44496217 / 500000000000 : ℝ)) (Rlb := (1539609 / 500000000000 : ℝ)) hω hz (by norm_num) h28 h29 (by norm_num) (Jub_grid_28) (by norm_num) (by norm_num)
                                                              · rcases lt_or_ge φ (2009 / 1000 : ℝ) with h30 | h30
                                                                · exact caseA_piece (a := (1607 / 800 : ℝ)) (b := (2009 / 1000 : ℝ)) (B := (8894571 / 100000000000 : ℝ)) (Rlb := (1518161 / 500000000000 : ℝ)) hω hz (by norm_num) h29 h30 (by norm_num) (Jub_grid_29) (by norm_num) (by norm_num)
                                                                · rcases lt_or_ge φ (8037 / 4000 : ℝ) with h31 | h31
                                                                  · exact caseA_piece (a := (2009 / 1000 : ℝ)) (b := (8037 / 4000 : ℝ)) (B := (22224759 / 250000000000 : ℝ)) (Rlb := (1496941 / 500000000000 : ℝ)) hω hz (by norm_num) h30 h31 (by norm_num) (Jub_grid_30) (by norm_num) (by norm_num)
                                                                  · rcases lt_or_ge φ (4019 / 2000 : ℝ) with h32 | h32
                                                                    · exact caseA_piece (a := (8037 / 4000 : ℝ)) (b := (4019 / 2000 : ℝ)) (B := (88852411 / 1000000000000 : ℝ)) (Rlb := (1475947 / 500000000000 : ℝ)) hω hz (by norm_num) h31 h32 (by norm_num) (Jub_grid_31) (by norm_num) (by norm_num)
                                                                    · rcases lt_or_ge φ (201 / 100 : ℝ) with h33 | h33
                                                                      · exact caseA_piece (a := (4019 / 2000 : ℝ)) (b := (201 / 100 : ℝ)) (B := (17761167 / 200000000000 : ℝ)) (Rlb := (2869263 / 1000000000000 : ℝ)) hω hz (by norm_num) h32 h33 (by norm_num) (Jub_grid_32) (by norm_num) (by norm_num)
                                                                      · rcases lt_or_ge φ (4021 / 2000 : ℝ) with h34 | h34
                                                                        · exact caseA_piece (a := (201 / 100 : ℝ)) (b := (4021 / 2000 : ℝ)) (B := (88712831 / 1000000000000 : ℝ)) (Rlb := (1394203 / 500000000000 : ℝ)) hω hz (by norm_num) h33 h34 (by norm_num) (Jub_grid_33) (by norm_num) (by norm_num)
                                                                        · rcases lt_or_ge φ (2011 / 1000 : ℝ) with h35 | h35
                                                                          · exact caseA_piece (a := (4021 / 2000 : ℝ)) (b := (2011 / 1000 : ℝ)) (B := (88620023 / 1000000000000 : ℝ)) (Rlb := (1354651 / 500000000000 : ℝ)) hω hz (by norm_num) h34 h35 (by norm_num) (Jub_grid_34) (by norm_num) (by norm_num)
                                                                          · rcases lt_or_ge φ (4023 / 2000 : ℝ) with h36 | h36
                                                                            · exact caseA_piece (a := (2011 / 1000 : ℝ)) (b := (4023 / 2000 : ℝ)) (B := (88527411 / 1000000000000 : ℝ)) (Rlb := (105277 / 40000000000 : ℝ)) hω hz (by norm_num) h35 h36 (by norm_num) (Jub_grid_35) (by norm_num) (by norm_num)
                                                                            · rcases lt_or_ge φ (503 / 250 : ℝ) with h37 | h37
                                                                              · exact caseA_piece (a := (4023 / 2000 : ℝ)) (b := (503 / 250 : ℝ)) (B := (88434993 / 1000000000000 : ℝ)) (Rlb := (639063 / 250000000000 : ℝ)) hω hz (by norm_num) h36 h37 (by norm_num) (Jub_grid_36) (by norm_num) (by norm_num)
                                                                              · rcases lt_or_ge φ (2013 / 1000 : ℝ) with h38 | h38
                                                                                · exact caseA_piece (a := (503 / 250 : ℝ)) (b := (2013 / 1000 : ℝ)) (B := (88342769 / 1000000000000 : ℝ)) (Rlb := (96397 / 40000000000 : ℝ)) hω hz (by norm_num) h37 h38 (by norm_num) (Jub_grid_37) (by norm_num) (by norm_num)
                                                                                · rcases lt_or_ge φ (1007 / 500 : ℝ) with h39 | h39
                                                                                  · exact caseA_piece (a := (2013 / 1000 : ℝ)) (b := (1007 / 500 : ℝ)) (B := (88158901 / 1000000000000 : ℝ)) (Rlb := (567531 / 250000000000 : ℝ)) hω hz (by norm_num) h38 h39 (by norm_num) (Jub_grid_38) (by norm_num) (by norm_num)
                                                                                  · rcases lt_or_ge φ (403 / 200 : ℝ) with h40 | h40
                                                                                    · exact caseA_piece (a := (1007 / 500 : ℝ)) (b := (403 / 200 : ℝ)) (B := (87975803 / 1000000000000 : ℝ)) (Rlb := (534163 / 250000000000 : ℝ)) hω hz (by norm_num) h39 h40 (by norm_num) (Jub_grid_39) (by norm_num) (by norm_num)
                                                                                    · rcases lt_or_ge φ (252 / 125 : ℝ) with h41 | h41
                                                                                      · exact caseA_piece (a := (403 / 200 : ℝ)) (b := (252 / 125 : ℝ)) (B := (21948367 / 250000000000 : ℝ)) (Rlb := (502327 / 250000000000 : ℝ)) hω hz (by norm_num) h40 h41 (by norm_num) (Jub_grid_40) (by norm_num) (by norm_num)
                                                                                      · rcases lt_or_ge φ (2017 / 1000 : ℝ) with h42 | h42
                                                                                        · exact caseA_piece (a := (252 / 125 : ℝ)) (b := (2017 / 1000 : ℝ)) (B := (87611893 / 1000000000000 : ℝ)) (Rlb := (377577 / 200000000000 : ℝ)) hω hz (by norm_num) h41 h42 (by norm_num) (Jub_grid_41) (by norm_num) (by norm_num)
                                                                                        · rcases lt_or_ge φ (1009 / 500 : ℝ) with h43 | h43
                                                                                          · exact caseA_piece (a := (2017 / 1000 : ℝ)) (b := (1009 / 500 : ℝ)) (B := (87431073 / 1000000000000 : ℝ)) (Rlb := (70887 / 40000000000 : ℝ)) hω hz (by norm_num) h42 h43 (by norm_num) (Jub_grid_42) (by norm_num) (by norm_num)
                                                                                          · rcases lt_or_ge φ (2019 / 1000 : ℝ) with h44 | h44
                                                                                            · exact caseA_piece (a := (1009 / 500 : ℝ)) (b := (2019 / 1000 : ℝ)) (B := (87251003 / 1000000000000 : ℝ)) (Rlb := (415491 / 250000000000 : ℝ)) hω hz (by norm_num) h43 h44 (by norm_num) (Jub_grid_43) (by norm_num) (by norm_num)
                                                                                            · rcases lt_or_ge φ (101 / 50 : ℝ) with h45 | h45
                                                                                              · exact caseA_piece (a := (2019 / 1000 : ℝ)) (b := (101 / 50 : ℝ)) (B := (43535839 / 500000000000 : ℝ)) (Rlb := (778519 / 500000000000 : ℝ)) hω hz (by norm_num) h44 h45 (by norm_num) (Jub_grid_44) (by norm_num) (by norm_num)
                                                                                              · rcases lt_or_ge φ (2021 / 1000 : ℝ) with h46 | h46
                                                                                                · exact caseA_piece (a := (101 / 50 : ℝ)) (b := (2021 / 1000 : ℝ)) (B := (43446547 / 500000000000 : ℝ)) (Rlb := (1457177 / 1000000000000 : ℝ)) hω hz (by norm_num) h45 h46 (by norm_num) (Jub_grid_45) (by norm_num) (by norm_num)
                                                                                                · rcases lt_or_ge φ (1011 / 500 : ℝ) with h47 | h47
                                                                                                  · exact caseA_piece (a := (2021 / 1000 : ℝ)) (b := (1011 / 500 : ℝ)) (B := (43357623 / 500000000000 : ℝ)) (Rlb := (1362157 / 1000000000000 : ℝ)) hω hz (by norm_num) h46 h47 (by norm_num) (Jub_grid_46) (by norm_num) (by norm_num)
                                                                                                  · rcases lt_or_ge φ (2023 / 1000 : ℝ) with h48 | h48
                                                                                                    · exact caseA_piece (a := (1011 / 500 : ℝ)) (b := (2023 / 1000 : ℝ)) (B := (86538129 / 1000000000000 : ℝ)) (Rlb := (158969 / 125000000000 : ℝ)) hω hz (by norm_num) h47 h48 (by norm_num) (Jub_grid_47) (by norm_num) (by norm_num)
                                                                                                    · rcases lt_or_ge φ (253 / 125 : ℝ) with h49 | h49
                                                                                                      · exact caseA_piece (a := (2023 / 1000 : ℝ)) (b := (253 / 125 : ℝ)) (B := (86361739 / 1000000000000 : ℝ)) (Rlb := (592867 / 500000000000 : ℝ)) hω hz (by norm_num) h48 h49 (by norm_num) (Jub_grid_48) (by norm_num) (by norm_num)
                                                                                                      · rcases lt_or_ge φ (81 / 40 : ℝ) with h50 | h50
                                                                                                        · exact caseA_piece (a := (253 / 125 : ℝ)) (b := (81 / 40 : ℝ)) (B := (10773259 / 125000000000 : ℝ)) (Rlb := (1103869 / 1000000000000 : ℝ)) hω hz (by norm_num) h49 h50 (by norm_num) (Jub_grid_49) (by norm_num) (by norm_num)
                                                                                                        · rcases lt_or_ge φ (1013 / 500 : ℝ) with h51 | h51
                                                                                                          · exact caseA_piece (a := (81 / 40 : ℝ)) (b := (1013 / 500 : ℝ)) (B := (86011123 / 1000000000000 : ℝ)) (Rlb := (1025921 / 1000000000000 : ℝ)) hω hz (by norm_num) h50 h51 (by norm_num) (Jub_grid_50) (by norm_num) (by norm_num)
                                                                                                          · rcases lt_or_ge φ (2027 / 1000 : ℝ) with h52 | h52
                                                                                                            · exact caseA_piece (a := (1013 / 500 : ℝ)) (b := (2027 / 1000 : ℝ)) (B := (85836887 / 1000000000000 : ℝ)) (Rlb := (237913 / 250000000000 : ℝ)) hω hz (by norm_num) h51 h52 (by norm_num) (Jub_grid_51) (by norm_num) (by norm_num)
                                                                                                            · rcases lt_or_ge φ (507 / 250 : ℝ) with h53 | h53
                                                                                                              · exact caseA_piece (a := (2027 / 1000 : ℝ)) (b := (507 / 250 : ℝ)) (B := (133849 / 1562500000 : ℝ)) (Rlb := (880819 / 1000000000000 : ℝ)) hω hz (by norm_num) h52 h53 (by norm_num) (Jub_grid_52) (by norm_num) (by norm_num)
                                                                                                              · rcases lt_or_ge φ (2029 / 1000 : ℝ) with h54 | h54
                                                                                                                · exact caseA_piece (a := (507 / 250 : ℝ)) (b := (2029 / 1000 : ℝ)) (B := (85490539 / 1000000000000 : ℝ)) (Rlb := (406589 / 500000000000 : ℝ)) hω hz (by norm_num) h53 h54 (by norm_num) (Jub_grid_53) (by norm_num) (by norm_num)
                                                                                                                · rcases lt_or_ge φ (203 / 100 : ℝ) with h55 | h55
                                                                                                                  · exact caseA_piece (a := (2029 / 1000 : ℝ)) (b := (203 / 100 : ℝ)) (B := (42659209 / 500000000000 : ℝ)) (Rlb := (2339 / 3125000000 : ℝ)) hω hz (by norm_num) h54 h55 (by norm_num) (Jub_grid_54) (by norm_num) (by norm_num)
                                                                                                                  · exfalso; linarith
    · exact le_trans (caseB1_bound hω hz hge (by linarith)) (by norm_num)
  · rcases le_total φ (206/100 : ℝ) with hB1 | hB2
    · exact le_trans (caseB1_bound hω hz hA (by linarith)) (by norm_num)
    · exact le_trans (caseB2_bound hω hz hB2 hφtop) (by norm_num)

/-! ### Reduction tools for `window_mid`

The middle window is closed by an exact split of the kernel at `u = 2`.  On the box the
argument `u = (phi - sum x) / x 2` lies in `[1, 23427 / 10000]`, and there
`omega u <= 1 / u + 137 / 1000 * (u - 1) ^ 3`: below two Buchstab's function is exactly
`1 / u`, above two it is at most `563 / 1000`.  Multiplying by the positive weight turns the
Buchstab integral into the reciprocal integral `1 / ((phi - sum x) * prod x)` plus
`137 / 1000` times the cubic corner integral.  The first is majorised by the four term
reciprocal Jensen bound and a degree five per coordinate polynomial certificate, the second
by the fixed cube `(221 / 100 - sum x - x 2) ^ 3` times a degree two certificate.  Both
certificates are exact ordered chamber moments.
-/

/-- The lower endpoints are the constant `100 / 287`. -/
theorem r2j16_lo_eq_const : (fun j => (r2j16_lo j : ℝ)) = fun _ : Fin 4 => (100 / 287 : ℝ) := by
  funext j; fin_cases j <;> norm_num [r2j16_lo]

/-- The upper endpoints are the constant `5 / 12`. -/
theorem r2j16_hi_eq_const : (fun j => (r2j16_hi j : ℝ)) = fun _ : Fin 4 => (5 / 12 : ℝ) := by
  funext j; fin_cases j <;> norm_num [r2j16_hi]

/-- Membership in the box gives the six numerical bounds used by the middle window. -/
theorem box_mem_bounds {x : Fin 4 → ℝ}
    (hx : x ∈ domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ))) :
    (∀ j, (0 : ℝ) < x j) ∧ (∀ j, (100 / 287 : ℝ) ≤ x j) ∧ (∀ j, x j ≤ (5 / 12 : ℝ)) ∧
      (∑ j : Fin 4, x j ≤ 5 / 3) ∧ ((400 / 287 : ℝ) ≤ ∑ j : Fin 4, x j) ∧
      (∑ j : Fin 4, x j + x 2 ≤ 25 / 12) := by
  rw [r2j16_lo_eq_const, r2j16_hi_eq_const] at hx
  have hlo : ∀ j, (100 / 287 : ℝ) ≤ x j := fun j => (hx.2 j).1
  have hhi : ∀ j, x j ≤ (5 / 12 : ℝ) := fun j => (hx.2 j).2
  have hp : ∀ j, (0 : ℝ) < x j := fun j =>
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 100 / 287) (hlo j)
  have hS : ∑ j : Fin 4, x j ≤ 5 / 3 := by
    have h := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => hhi j)
    have h4 : (∑ j : Fin 4, (5 / 12 : ℝ)) = 5 / 3 := by
      simp [Finset.sum_const, Finset.card_univ]
      norm_num
    linarith [h]
  have hSlow : (400 / 287 : ℝ) ≤ ∑ j : Fin 4, x j := by
    have h := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => hlo j)
    have h4 : (∑ j : Fin 4, (100 / 287 : ℝ)) = 400 / 287 := by
      simp [Finset.sum_const, Finset.card_univ]
      ring
    linarith [h]
  exact ⟨hp, hlo, hhi, hS, hSlow, by linarith [hS, hhi 2]⟩

/-- A two term reciprocal majorant for one box coordinate. -/
theorem rU_two {x : ℝ} (hlo : (100 / 287 : ℝ) ≤ x) (hhi : x ≤ (5 / 12 : ℝ)) :
    1 / x ≤ reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) x := by
  have h := reciprocal_cell_upper 2 (a := (100 / 287 : ℝ)) (b := (5 / 12 : ℝ))
    (by norm_num) (by norm_num) (show x ∈ Set.Icc (100 / 287 : ℝ) (5 / 12) from ⟨hlo, hhi⟩)
  convert h using 2 <;> norm_num

/-- A three term reciprocal majorant for one box coordinate. -/
theorem rU_three {x : ℝ} (hlo : (100 / 287 : ℝ) ≤ x) (hhi : x ≤ (5 / 12 : ℝ)) :
    1 / x ≤ reciprocalUpper 3 (2635 / 6888 : ℝ) (47 / 527 : ℝ) x := by
  have h := reciprocal_cell_upper 3 (a := (100 / 287 : ℝ)) (b := (5 / 12 : ℝ))
    (by norm_num) (by norm_num) (show x ∈ Set.Icc (100 / 287 : ℝ) (5 / 12) from ⟨hlo, hhi⟩)
  convert h using 2 <;> norm_num

/-- A four term reciprocal majorant for one shifted coordinate. -/
theorem rU_y {x : ℝ} (hlo : (100 / 287 : ℝ) ≤ x) (hhi : x ≤ (5 / 12 : ℝ)) :
    1 / ((2105 / 4000 : ℝ) - x) ≤
      reciprocalUpper 4 (98981 / 688800 : ℝ) (23500 / 98981 : ℝ) ((2105 / 4000 : ℝ) - x) := by
  have h := reciprocal_cell_upper 4 (a := ((2105 / 4000 : ℝ) - 5 / 12))
    (b := ((2105 / 4000 : ℝ) - 100 / 287)) (by norm_num) (by norm_num)
    (x := ((2105 / 4000 : ℝ) - x))
    (show ((2105 / 4000 : ℝ) - x) ∈
        Set.Icc ((2105 / 4000 : ℝ) - 5 / 12) ((2105 / 4000 : ℝ) - 100 / 287)
      from ⟨by linarith, by linarith⟩)
  convert h using 2 <;> norm_num

/-- Four term reciprocal Jensen (AM-HM in Cauchy-Schwarz form). -/
theorem one_div_sum_four {y0 y1 y2 y3 : ℝ} (h0 : 0 < y0) (h1 : 0 < y1)
    (h2 : 0 < y2) (h3 : 0 < y3) :
    1 / (y0 + y1 + y2 + y3) ≤
      (1 / 16 : ℝ) * (1 / y0 + 1 / y1 + 1 / y2 + 1 / y3) := by
  have hS : 0 < y0 + y1 + y2 + y3 := by linarith
  have hp : 0 < y0 * y1 * y2 * y3 := by positivity
  have hid : (y0 + y1 + y2 + y3) *
        (y1 * y2 * y3 + y0 * y2 * y3 + y0 * y1 * y3 + y0 * y1 * y2) - 16 * (y0 * y1 * y2 * y3) =
      (y0 - y1) ^ 2 * (y2 * y3) + (y0 - y2) ^ 2 * (y1 * y3) +
        (y0 - y3) ^ 2 * (y1 * y2) + (y1 - y2) ^ 2 * (y0 * y3) +
        (y1 - y3) ^ 2 * (y0 * y2) + (y2 - y3) ^ 2 * (y0 * y1) := by ring
  have hle : 16 * (y0 * y1 * y2 * y3) ≤
      (y0 + y1 + y2 + y3) * (y1 * y2 * y3 + y0 * y2 * y3 + y0 * y1 * y3 + y0 * y1 * y2) := by
    have t1 : 0 ≤ (y0 - y1) ^ 2 * (y2 * y3) := by positivity
    have t2 : 0 ≤ (y0 - y2) ^ 2 * (y1 * y3) := by positivity
    have t3 : 0 ≤ (y0 - y3) ^ 2 * (y1 * y2) := by positivity
    have t4 : 0 ≤ (y1 - y2) ^ 2 * (y0 * y3) := by positivity
    have t5 : 0 ≤ (y1 - y3) ^ 2 * (y0 * y2) := by positivity
    have t6 : 0 ≤ (y2 - y3) ^ 2 * (y0 * y1) := by positivity
    linarith
  have heq : (y0 + y1 + y2 + y3) * (y1 * y2 * y3 + y0 * y2 * y3 + y0 * y1 * y3 + y0 * y1 * y2) =
      ((y0 + y1 + y2 + y3) * (1 / y0 + 1 / y1 + 1 / y2 + 1 / y3)) * (y0 * y1 * y2 * y3) := by
    field_simp
    try ring
  rw [heq] at hle
  have hkey : 16 ≤ (y0 + y1 + y2 + y3) * (1 / y0 + 1 / y1 + 1 / y2 + 1 / y3) :=
    le_of_mul_le_mul_right hle hp
  have h16 : (16 : ℝ) ≤ (1 / y0 + 1 / y1 + 1 / y2 + 1 / y3) * (y0 + y1 + y2 + y3) := by
    linarith [hkey]
  rw [div_le_iff₀ hS]
  nlinarith [h16]

/-- Four term reciprocal Jensen, summed form. -/
theorem one_div_sum_four_fin {y : Fin 4 → ℝ} (hy : ∀ j, 0 < y j) :
    1 / (∑ j, y j) ≤ (1 / 16 : ℝ) * ∑ j, 1 / y j := by
  have h := one_div_sum_four (hy 0) (hy 1) (hy 2) (hy 3)
  simpa [Fin.sum_univ_four] using h

/-- The kernel reciprocal is bounded by the Jensen sum of its four shifted pieces. -/
theorem kernel_le_jensen {φ : ℝ} (hφ : (2105 / 1000 : ℝ) ≤ φ) {x : Fin 4 → ℝ}
    (hhi : ∀ j, x j ≤ (5 / 12 : ℝ)) :
    1 / (φ - ∑ j, x j) ≤ (1 / 16 : ℝ) * ∑ j, 1 / ((2105 / 4000 : ℝ) - x j) := by
  have hpos (j : Fin 4) : 0 < (2105 / 4000 : ℝ) - x j := by
    have := hhi j; linarith
  have hc : (∑ j : Fin 4, (2105 / 4000 : ℝ)) = 2105 / 1000 := by
    simp [Finset.sum_const, Finset.card_univ]
    try norm_num
  have hsum : (∑ j : Fin 4, ((2105 / 4000 : ℝ) - x j)) = (2105 / 1000 : ℝ) - ∑ j, x j := by
    rw [Finset.sum_sub_distrib, hc]
  have hSle : ∑ j : Fin 4, x j ≤ 4 * (5 / 12 : ℝ) := by
    have h := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => hhi j)
    have h4 : (∑ j : Fin 4, (5 / 12 : ℝ)) = 4 * (5 / 12) := by
      simp [Finset.sum_const, Finset.card_univ]
      try ring
    linarith
  have hp1 : 0 < (2105 / 1000 : ℝ) - ∑ j, x j := by linarith
  have hmono : (2105 / 1000 : ℝ) - ∑ j, x j ≤ φ - ∑ j, x j := by linarith
  have h2 : (2105 / 1000 : ℝ) - ∑ j, x j = ∑ j, ((2105 / 4000 : ℝ) - x j) := hsum.symm
  have h1 : 1 / (φ - ∑ j, x j) ≤ 1 / ((2105 / 1000 : ℝ) - ∑ j, x j) :=
    one_div_le_one_div_of_le hp1 hmono
  rw [h2] at h1
  exact h1.trans (one_div_sum_four_fin hpos)

/-- The Buchstab function is at most `1 / u` plus a cubic on the box range of the middle
window. -/
theorem omega_le_inv_add_cubic {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ}
    (h1 : 1 ≤ u) (hu : u ≤ (23427 / 10000 : ℝ)) :
    ω u ≤ 1 / u + (137 / 1000 : ℝ) * (u - 1) ^ 3 := by
  rcases le_total u 2 with h2 | h2
  · rw [hω.2.1 u h1 h2]
    have h3 : (0 : ℝ) ≤ (u - 1) ^ 3 := by
      have h0 : (0 : ℝ) ≤ u - 1 := by linarith
      positivity
    nlinarith
  · have hcap := Task587.buchstab_two_five_halves_le hω (u := u) ⟨h2, by linarith⟩
    have hinv : (10000 / 23427 : ℝ) ≤ 1 / u := by
      have h := one_div_le_one_div_of_le (a := u) (b := (23427 / 10000 : ℝ)) (by linarith) hu
      simpa using h
    have hcube : (1 : ℝ) ≤ (u - 1) ^ 3 := by
      have h0 : (1 : ℝ) ≤ u - 1 := by linarith
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h0 3
      simpa using h
    have hkey : (563 / 1000 : ℝ) ≤ 10000 / 23427 + 137 / 1000 := by norm_num
    nlinarith [hcap, hinv, hcube, hkey]

/-- The pointwise kernel split at `u = 2`. -/
theorem kernel_split {ω : ℝ → ℝ} (hω : IsBuchstab ω) {φ : ℝ}
    (hφ : (2105 / 1000 : ℝ) ≤ φ) (hφtop : φ ≤ (221 / 100 : ℝ)) {x : Fin 4 → ℝ}
    (hx : x ∈ domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ))) :
    ω ((φ - ∑ j, x j) / x 2) / ((∏ j, x j) * x 2) ≤
      1 / ((φ - ∑ j, x j) * ∏ j, x j) +
        (137 / 1000 : ℝ) * ((φ - ∑ j, x j - x 2) ^ 3 / ((∏ j, x j) * (x 2) ^ 4)) := by
  obtain ⟨hp, hlo, hhi, hS, hSlow, hSx⟩ := box_mem_bounds hx
  have hP : (0 : ℝ) < φ - ∑ j, x j := by linarith
  have h1 : (1 : ℝ) ≤ (φ - ∑ j, x j) / x 2 := by
    rw [le_div_iff₀ (hp 2)]
    nlinarith [hSx, hφ]
  have hu : (φ - ∑ j, x j) / x 2 ≤ (23427 / 10000 : ℝ) := by
    rw [div_le_iff₀ (hp 2)]
    have h2 : (23427 / 10000 : ℝ) * (100 / 287) ≤ (23427 / 10000 : ℝ) * x 2 :=
      mul_le_mul_of_nonneg_left (hlo 2) (by norm_num)
    linarith
  have hw := omega_le_inv_add_cubic hω h1 hu
  have hd : (0 : ℝ) < (∏ j, x j) * x 2 := mul_pos (prod_pos fun j _ => hp j) (hp 2)
  refine (div_le_div_of_nonneg_right hw hd.le).trans (le_of_eq ?_)
  have h1' : φ - ∑ j, x j ≠ 0 := hP.ne'
  have h2' : x 2 ≠ 0 := (hp 2).ne'
  have h3' : (∏ j, x j) ≠ 0 := (prod_pos fun j _ => hp j).ne'
  field_simp
  try ring

/-- The reciprocal integral is at most the Jensen majorant. -/
theorem main_chamber_le {φ : ℝ} (hφ : (2105 / 1000 : ℝ) ≤ φ) :
    (∫ x in domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)),
        1 / ((φ - ∑ j, x j) * ∏ j, x j)) ≤
      (1 / 16 : ℝ) * (∫ x in domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)),
        (∑ j : Fin 4, reciprocalUpper 4 (98981 / 688800 : ℝ) (23500 / 98981 : ℝ)
            ((2105 / 4000 : ℝ) - x j)) *
          ∏ i : Fin 4, reciprocalUpper 3 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x i)) := by
  have hf : IntegrableOn (fun x : Fin 4 → ℝ => 1 / ((φ - ∑ j, x j) * ∏ j, x j))
      (domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ))) volume := by
    apply ContinuousOn.integrableOn_compact (Wu04I1.domain_isCompact _ _)
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    obtain ⟨hp, hlo, hhi, hS, hSlow, hSx⟩ := box_mem_bounds hx
    have h1 : (0 : ℝ) < φ - ∑ j, x j := by linarith
    exact (mul_pos h1 (prod_pos fun j _ => hp j)).ne'
  have hg : IntegrableOn (fun x : Fin 4 → ℝ => (1 / 16 : ℝ) *
      ((∑ j : Fin 4, reciprocalUpper 4 (98981 / 688800 : ℝ) (23500 / 98981 : ℝ)
          ((2105 / 4000 : ℝ) - x j)) *
        ∏ i : Fin 4, reciprocalUpper 3 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x i)))
      (domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ))) volume := by
    apply ContinuousOn.integrableOn_compact (Wu04I1.domain_isCompact _ _)
    unfold reciprocalUpper
    fun_prop
  have hm := setIntegral_mono_on hf hg (Wu04I1.domain_isCompact _ _).measurableSet
    (fun x hx => by
      obtain ⟨hp, hlo, hhi, hS, hSlow, hSx⟩ := box_mem_bounds hx
      have hprod : (0 : ℝ) < ∏ j, x j := prod_pos fun j _ => hp j
      have hB : (0 : ℝ) ≤ (1 / 16 : ℝ) * ∑ j : Fin 4, 1 / ((2105 / 4000 : ℝ) - x j) := by
        have h0 : (0 : ℝ) ≤ ∑ j : Fin 4, 1 / ((2105 / 4000 : ℝ) - x j) :=
          Finset.sum_nonneg (fun j _ => le_of_lt (one_div_pos.mpr (by linarith [hhi j])))
        nlinarith
      have hC : 1 / (∏ j, x j) ≤ ∏ i : Fin 4, reciprocalUpper 3 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x i) := by
        have e : (∏ i : Fin 4, (1 / x i)) = 1 / (∏ j, x j) := by
          rw [Finset.prod_div_distrib]
          simp
        rw [← e]
        exact Finset.prod_le_prod₀ (fun i _ => le_of_lt (one_div_pos.mpr (hp i)))
          (fun i _ => rU_three (hlo i) (hhi i))
      have hE : (∑ j : Fin 4, 1 / ((2105 / 4000 : ℝ) - x j)) ≤
          ∑ j : Fin 4, reciprocalUpper 4 (98981 / 688800 : ℝ) (23500 / 98981 : ℝ)
            ((2105 / 4000 : ℝ) - x j) :=
        Finset.sum_le_sum (fun j _ => rU_y (hlo j) (hhi j))
      have hF : (0 : ℝ) ≤ ∏ i : Fin 4, reciprocalUpper 3 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x i) :=
        Finset.prod_nonneg (fun i _ => le_trans (le_of_lt (one_div_pos.mpr (hp i)))
          (rU_three (hlo i) (hhi i)))
      have hJ := kernel_le_jensen hφ hhi
      calc 1 / ((φ - ∑ j, x j) * ∏ j, x j)
          = (1 / (φ - ∑ j, x j)) * (1 / (∏ j, x j)) := by
            rw [div_mul_div_comm, one_mul]
        _ ≤ ((1 / 16 : ℝ) * ∑ j : Fin 4, 1 / ((2105 / 4000 : ℝ) - x j)) *
              (∏ i : Fin 4, reciprocalUpper 3 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x i)) :=
            mul_le_mul hJ hC (le_of_lt (one_div_pos.mpr hprod)) hB
        _ ≤ ((1 / 16 : ℝ) * ∑ j : Fin 4, reciprocalUpper 4 (98981 / 688800 : ℝ) (23500 / 98981 : ℝ)
              ((2105 / 4000 : ℝ) - x j)) *
              (∏ i : Fin 4, reciprocalUpper 3 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x i)) := by
            apply mul_le_mul_of_nonneg_right _ hF
            exact mul_le_mul_of_nonneg_left hE (by norm_num)
        _ = (1 / 16 : ℝ) * ((∑ j : Fin 4, reciprocalUpper 4 (98981 / 688800 : ℝ) (23500 / 98981 : ℝ)
              ((2105 / 4000 : ℝ) - x j)) *
              ∏ i : Fin 4, reciprocalUpper 3 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x i)) := by
            ring)
  rwa [integral_const_mul] at hm

/-- The cubic corner integral is at most its fixed cube majorant. -/
theorem corner_chamber_le {φ : ℝ} (hφ : (2105 / 1000 : ℝ) ≤ φ) (hφtop : φ ≤ (221 / 100 : ℝ)) :
    (∫ x in domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)),
        (φ - ∑ j, x j - x 2) ^ 3 / ((∏ j, x j) * (x 2) ^ 4)) ≤
      (∫ x in domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)),
        ((221 / 100 : ℝ) - ∑ j, x j - x 2) ^ 3 *
          (reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) *
            reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1) *
            reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 2) ^ 5 *
            reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 3))) := by
  have hf : IntegrableOn (fun x : Fin 4 → ℝ =>
      (φ - ∑ j, x j - x 2) ^ 3 / ((∏ j, x j) * (x 2) ^ 4))
      (domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ))) volume := by
    apply ContinuousOn.integrableOn_compact (Wu04I1.domain_isCompact _ _)
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    obtain ⟨hp, hlo, hhi, hS, hSlow, hSx⟩ := box_mem_bounds hx
    exact (mul_pos (prod_pos fun j _ => hp j) (pow_pos (hp 2) 4)).ne'
  have hg : IntegrableOn (fun x : Fin 4 → ℝ =>
      ((221 / 100 : ℝ) - ∑ j, x j - x 2) ^ 3 *
        (reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) *
          reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1) *
          reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 2) ^ 5 *
          reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 3)))
      (domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ))) volume := by
    apply ContinuousOn.integrableOn_compact (Wu04I1.domain_isCompact _ _)
    unfold reciprocalUpper
    fun_prop
  refine setIntegral_mono_on hf hg (Wu04I1.domain_isCompact _ _).measurableSet (fun x hx => ?_)
  obtain ⟨hp, hlo, hhi, hS, hSlow, hSx⟩ := box_mem_bounds hx
  have hφS : (0 : ℝ) ≤ φ - ∑ j, x j - x 2 := by linarith
  have hmono : φ - ∑ j, x j - x 2 ≤ (221 / 100 : ℝ) - ∑ j, x j - x 2 := by linarith
  have hcube : (φ - ∑ j, x j - x 2) ^ 3 ≤ ((221 / 100 : ℝ) - ∑ j, x j - x 2) ^ 3 :=
    pow_le_pow_left₀ hφS hmono 3
  have hden : (0 : ℝ) < (∏ j, x j) * (x 2) ^ 4 :=
    mul_pos (prod_pos fun j _ => hp j) (pow_pos (hp 2) 4)
  have hnn : (0 : ℝ) ≤ ((221 / 100 : ℝ) - ∑ j, x j - x 2) ^ 3 :=
    pow_nonneg (by linarith) 3
  have hrec : 1 / ((∏ j, x j) * (x 2) ^ 4) ≤
      reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) *
        reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1) *
        reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 2) ^ 5 *
        reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 3) := by
    have e : 1 / ((∏ j, x j) * (x 2) ^ 4) =
        (1 / x 0) * (1 / x 1) * (1 / x 2) ^ 5 * (1 / x 3) := by
      rw [Fin.prod_univ_four]
      field_simp
      try ring
    rw [e]
    have hq (j : Fin 4) : (0 : ℝ) ≤ 1 / x j := le_of_lt (one_div_pos.mpr (hp j))
    have hrU (j : Fin 4) : (0 : ℝ) ≤ reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x j) :=
      le_trans (hq j) (rU_two (hlo j) (hhi j))
    have hA : (1 / x 0) * (1 / x 1) ≤
        reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) *
          reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1) :=
      mul_le_mul (rU_two (hlo 0) (hhi 0)) (rU_two (hlo 1) (hhi 1)) (hq 1) (hrU 0)
    have hB : (1 / x 2) ^ 5 ≤ (reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 2)) ^ 5 :=
      pow_le_pow_left₀ (hq 2) (rU_two (hlo 2) (hhi 2)) 5
    exact mul_le_mul (mul_le_mul hA hB (pow_nonneg (hq 2) 5) (mul_nonneg (hrU 0) (hrU 1)))
      (rU_two (hlo 3) (hhi 3)) (hq 3)
      (mul_nonneg (mul_nonneg (hrU 0) (hrU 1)) (pow_nonneg (hrU 2) 5))
  calc (φ - ∑ j, x j - x 2) ^ 3 / ((∏ j, x j) * (x 2) ^ 4)
      ≤ ((221 / 100 : ℝ) - ∑ j, x j - x 2) ^ 3 / ((∏ j, x j) * (x 2) ^ 4) :=
        div_le_div_of_nonneg_right hcube hden.le
    _ = ((221 / 100 : ℝ) - ∑ j, x j - x 2) ^ 3 * (1 / ((∏ j, x j) * (x 2) ^ 4)) := by
        rw [mul_one_div]
    _ ≤ ((221 / 100 : ℝ) - ∑ j, x j - x 2) ^ 3 *
          (reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) *
            reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1) *
            reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 2) ^ 5 *
            reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 3)) :=
        mul_le_mul_of_nonneg_left hrec hnn

/-- The certificate list is the majorant evaluated after the shift. -/
theorem main_eval (x : Fin 4 → ℝ) :
    listEvalN [
  ((1206378230275821198920710268043 / 788883947159116910700718750), ![0, 0, 0, 0]),
  ((-116001252726339809251672923466168175772 / 57731782761906079259641978318890625), ![0, 0, 0, 1]),
  ((2799065473715171939325870058954775922816 / 288658913809530396298209891594453125), ![0, 0, 0, 2]),
  ((6798185149031195556556605986568769536 / 43902496396886752288701124196875), ![0, 0, 0, 3]),
  ((-712004747094907747413622220987301888 / 1756099855875470091548044967875), ![0, 0, 0, 4]),
  ((69559692048971517013889558620667904 / 70243994235018803661921798715), ![0, 0, 0, 5]),
  ((-116001252726339809251672923466168175772 / 57731782761906079259641978318890625), ![0, 0, 1, 0]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![0, 0, 1, 1]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 0, 1, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 0, 1, 3]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 0, 1, 4]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 0, 1, 5]),
  ((2799065473715171939325870058954775922816 / 288658913809530396298209891594453125), ![0, 0, 2, 0]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 0, 2, 1]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![0, 0, 2, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 0, 2, 3]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 0, 2, 4]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 0, 2, 5]),
  ((6798185149031195556556605986568769536 / 43902496396886752288701124196875), ![0, 0, 3, 0]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 0, 3, 1]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 0, 3, 2]),
  ((-712004747094907747413622220987301888 / 1756099855875470091548044967875), ![0, 0, 4, 0]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 0, 4, 1]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 0, 4, 2]),
  ((69559692048971517013889558620667904 / 70243994235018803661921798715), ![0, 0, 5, 0]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 0, 5, 1]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 0, 5, 2]),
  ((-116001252726339809251672923466168175772 / 57731782761906079259641978318890625), ![0, 1, 0, 0]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![0, 1, 0, 1]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 1, 0, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 1, 0, 3]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 1, 0, 4]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 1, 0, 5]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![0, 1, 1, 0]),
  ((24850936710158139514563422883708403904425995092739489792 / 1236740719285309974945374053937796349028795109390625), ![0, 1, 1, 1]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![0, 1, 1, 2]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![0, 1, 1, 3]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![0, 1, 1, 4]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![0, 1, 1, 5]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 1, 2, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![0, 1, 2, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![0, 1, 2, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 1, 2, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 1, 2, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 1, 2, 5]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 1, 3, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![0, 1, 3, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 1, 3, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 1, 4, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![0, 1, 4, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 1, 4, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 1, 5, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![0, 1, 5, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 1, 5, 2]),
  ((2799065473715171939325870058954775922816 / 288658913809530396298209891594453125), ![0, 2, 0, 0]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 2, 0, 1]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![0, 2, 0, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 2, 0, 3]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 2, 0, 4]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 2, 0, 5]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 2, 1, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![0, 2, 1, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![0, 2, 1, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 2, 1, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 2, 1, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 2, 1, 5]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![0, 2, 2, 0]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![0, 2, 2, 1]),
  ((60213290691375662673709805015933408408961732702751860719616 / 154592589910663746868171756742224543628599388673828125), ![0, 2, 2, 2]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![0, 2, 2, 3]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![0, 2, 2, 4]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![0, 2, 2, 5]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 2, 3, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 2, 3, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![0, 2, 3, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 2, 4, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 2, 4, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![0, 2, 4, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 2, 5, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 2, 5, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![0, 2, 5, 2]),
  ((6798185149031195556556605986568769536 / 43902496396886752288701124196875), ![0, 3, 0, 0]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 3, 0, 1]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 3, 0, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 3, 1, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![0, 3, 1, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 3, 1, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 3, 2, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 3, 2, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![0, 3, 2, 2]),
  ((-712004747094907747413622220987301888 / 1756099855875470091548044967875), ![0, 4, 0, 0]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 4, 0, 1]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 4, 0, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 4, 1, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![0, 4, 1, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 4, 1, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 4, 2, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 4, 2, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![0, 4, 2, 2]),
  ((69559692048971517013889558620667904 / 70243994235018803661921798715), ![0, 5, 0, 0]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 5, 0, 1]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 5, 0, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 5, 1, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![0, 5, 1, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 5, 1, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 5, 2, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 5, 2, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![0, 5, 2, 2]),
  ((-116001252726339809251672923466168175772 / 57731782761906079259641978318890625), ![1, 0, 0, 0]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![1, 0, 0, 1]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![1, 0, 0, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![1, 0, 0, 3]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![1, 0, 0, 4]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![1, 0, 0, 5]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![1, 0, 1, 0]),
  ((24850936710158139514563422883708403904425995092739489792 / 1236740719285309974945374053937796349028795109390625), ![1, 0, 1, 1]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 0, 1, 2]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 0, 1, 3]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 0, 1, 4]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 0, 1, 5]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![1, 0, 2, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 0, 2, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![1, 0, 2, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 0, 2, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 0, 2, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 0, 2, 5]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![1, 0, 3, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 0, 3, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 0, 3, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![1, 0, 4, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 0, 4, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 0, 4, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![1, 0, 5, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 0, 5, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 0, 5, 2]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![1, 1, 0, 0]),
  ((24850936710158139514563422883708403904425995092739489792 / 1236740719285309974945374053937796349028795109390625), ![1, 1, 0, 1]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 1, 0, 2]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 1, 0, 3]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 1, 0, 4]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 1, 0, 5]),
  ((24850936710158139514563422883708403904425995092739489792 / 1236740719285309974945374053937796349028795109390625), ![1, 1, 1, 0]),
  ((-19323060647287753558008552238468498688530769367656294445414875136 / 181013308220307453074655197659949557649633410865245065359375), ![1, 1, 1, 1]),
  ((109605794476010873602655927390716712896921865848246408908172689408 / 905066541101537265373275988299747788248167054326225326796875), ![1, 1, 1, 2]),
  ((-470718105811821037916619250471932229841344755329995865359122432 / 137652705870956238079585701642547192128998791532505753125), ![1, 1, 1, 3]),
  ((49300441005097095525555651831727498858443861404090946243526656 / 5506108234838249523183428065701887685159951661300230125), ![1, 1, 1, 4]),
  ((-4816433469278435764682909021263659712813127021248617117646848 / 220244329393529980927337122628075507406398066452009205), ![1, 1, 1, 5]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 1, 2, 0]),
  ((109605794476010873602655927390716712896921865848246408908172689408 / 905066541101537265373275988299747788248167054326225326796875), ![1, 1, 2, 1]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![1, 1, 2, 2]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 1, 2, 3]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 1, 2, 4]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 1, 2, 5]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 1, 3, 0]),
  ((-470718105811821037916619250471932229841344755329995865359122432 / 137652705870956238079585701642547192128998791532505753125), ![1, 1, 3, 1]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 1, 3, 2]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 1, 4, 0]),
  ((49300441005097095525555651831727498858443861404090946243526656 / 5506108234838249523183428065701887685159951661300230125), ![1, 1, 4, 1]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 1, 4, 2]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 1, 5, 0]),
  ((-4816433469278435764682909021263659712813127021248617117646848 / 220244329393529980927337122628075507406398066452009205), ![1, 1, 5, 1]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 1, 5, 2]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![1, 2, 0, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 2, 0, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![1, 2, 0, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 2, 0, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 2, 0, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 2, 0, 5]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 2, 1, 0]),
  ((109605794476010873602655927390716712896921865848246408908172689408 / 905066541101537265373275988299747788248167054326225326796875), ![1, 2, 1, 1]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![1, 2, 1, 2]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 2, 1, 3]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 2, 1, 4]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 2, 1, 5]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![1, 2, 2, 0]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![1, 2, 2, 1]),
  ((-12282743400951743067499566608571321483631652313761747605542118883328 / 22626663527538431634331899707493694706204176358155633169921875), ![1, 2, 2, 2]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![1, 2, 2, 3]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![1, 2, 2, 4]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![1, 2, 2, 5]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 2, 3, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 2, 3, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![1, 2, 3, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 2, 4, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 2, 4, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![1, 2, 4, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 2, 5, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 2, 5, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![1, 2, 5, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![1, 3, 0, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 3, 0, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 3, 0, 2]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 3, 1, 0]),
  ((-470718105811821037916619250471932229841344755329995865359122432 / 137652705870956238079585701642547192128998791532505753125), ![1, 3, 1, 1]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 3, 1, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 3, 2, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 3, 2, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![1, 3, 2, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![1, 4, 0, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 4, 0, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 4, 0, 2]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 4, 1, 0]),
  ((49300441005097095525555651831727498858443861404090946243526656 / 5506108234838249523183428065701887685159951661300230125), ![1, 4, 1, 1]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 4, 1, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 4, 2, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 4, 2, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![1, 4, 2, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![1, 5, 0, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 5, 0, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 5, 0, 2]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 5, 1, 0]),
  ((-4816433469278435764682909021263659712813127021248617117646848 / 220244329393529980927337122628075507406398066452009205), ![1, 5, 1, 1]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 5, 1, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 5, 2, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 5, 2, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![1, 5, 2, 2]),
  ((2799065473715171939325870058954775922816 / 288658913809530396298209891594453125), ![2, 0, 0, 0]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![2, 0, 0, 1]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![2, 0, 0, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![2, 0, 0, 3]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![2, 0, 0, 4]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![2, 0, 0, 5]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![2, 0, 1, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![2, 0, 1, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 0, 1, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 0, 1, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 0, 1, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 0, 1, 5]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![2, 0, 2, 0]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 0, 2, 1]),
  ((60213290691375662673709805015933408408961732702751860719616 / 154592589910663746868171756742224543628599388673828125), ![2, 0, 2, 2]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 0, 2, 3]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 0, 2, 4]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 0, 2, 5]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![2, 0, 3, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 0, 3, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 0, 3, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![2, 0, 4, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 0, 4, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 0, 4, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![2, 0, 5, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 0, 5, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 0, 5, 2]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![2, 1, 0, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![2, 1, 0, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 1, 0, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 1, 0, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 1, 0, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 1, 0, 5]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![2, 1, 1, 0]),
  ((109605794476010873602655927390716712896921865848246408908172689408 / 905066541101537265373275988299747788248167054326225326796875), ![2, 1, 1, 1]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![2, 1, 1, 2]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![2, 1, 1, 3]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![2, 1, 1, 4]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![2, 1, 1, 5]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 1, 2, 0]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![2, 1, 2, 1]),
  ((-12282743400951743067499566608571321483631652313761747605542118883328 / 22626663527538431634331899707493694706204176358155633169921875), ![2, 1, 2, 2]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 1, 2, 3]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 1, 2, 4]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 1, 2, 5]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 1, 3, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![2, 1, 3, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 1, 3, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 1, 4, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![2, 1, 4, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 1, 4, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 1, 5, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![2, 1, 5, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 1, 5, 2]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![2, 2, 0, 0]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 2, 0, 1]),
  ((60213290691375662673709805015933408408961732702751860719616 / 154592589910663746868171756742224543628599388673828125), ![2, 2, 0, 2]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 2, 0, 3]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 2, 0, 4]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 2, 0, 5]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 2, 1, 0]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![2, 2, 1, 1]),
  ((-12282743400951743067499566608571321483631652313761747605542118883328 / 22626663527538431634331899707493694706204176358155633169921875), ![2, 2, 1, 2]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 2, 1, 3]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 2, 1, 4]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 2, 1, 5]),
  ((60213290691375662673709805015933408408961732702751860719616 / 154592589910663746868171756742224543628599388673828125), ![2, 2, 2, 0]),
  ((-12282743400951743067499566608571321483631652313761747605542118883328 / 22626663527538431634331899707493694706204176358155633169921875), ![2, 2, 2, 1]),
  ((279140272523697045459133936580507726361974398097557687495587721641984 / 113133317637692158171659498537468473531020881790778165849609375), ![2, 2, 2, 2]),
  ((642340814746088474258002627423777808854644925748878591715142795264 / 17206588233869529759948212705318399016124848941563219140625), ![2, 2, 2, 3]),
  ((-67275265284176952593621399263400407708370636065051121713007296512 / 688263529354781190397928508212735960644993957662528765625), ![2, 2, 2, 4]),
  ((6572493729534688789973217380762317550168704111653074812111159296 / 27530541174191247615917140328509438425799758306501150625), ![2, 2, 2, 5]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 2, 3, 0]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 2, 3, 1]),
  ((642340814746088474258002627423777808854644925748878591715142795264 / 17206588233869529759948212705318399016124848941563219140625), ![2, 2, 3, 2]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 2, 4, 0]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 2, 4, 1]),
  ((-67275265284176952593621399263400407708370636065051121713007296512 / 688263529354781190397928508212735960644993957662528765625), ![2, 2, 4, 2]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 2, 5, 0]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 2, 5, 1]),
  ((6572493729534688789973217380762317550168704111653074812111159296 / 27530541174191247615917140328509438425799758306501150625), ![2, 2, 5, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![2, 3, 0, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 3, 0, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 3, 0, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 3, 1, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![2, 3, 1, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 3, 1, 2]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 3, 2, 0]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 3, 2, 1]),
  ((642340814746088474258002627423777808854644925748878591715142795264 / 17206588233869529759948212705318399016124848941563219140625), ![2, 3, 2, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![2, 4, 0, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 4, 0, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 4, 0, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 4, 1, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![2, 4, 1, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 4, 1, 2]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 4, 2, 0]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 4, 2, 1]),
  ((-67275265284176952593621399263400407708370636065051121713007296512 / 688263529354781190397928508212735960644993957662528765625), ![2, 4, 2, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![2, 5, 0, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 5, 0, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 5, 0, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 5, 1, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![2, 5, 1, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 5, 1, 2]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 5, 2, 0]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 5, 2, 1]),
  ((6572493729534688789973217380762317550168704111653074812111159296 / 27530541174191247615917140328509438425799758306501150625), ![2, 5, 2, 2]),
  ((6798185149031195556556605986568769536 / 43902496396886752288701124196875), ![3, 0, 0, 0]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![3, 0, 0, 1]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![3, 0, 0, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![3, 0, 1, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![3, 0, 1, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 0, 1, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![3, 0, 2, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 0, 2, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![3, 0, 2, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![3, 1, 0, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![3, 1, 0, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 1, 0, 2]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![3, 1, 1, 0]),
  ((-470718105811821037916619250471932229841344755329995865359122432 / 137652705870956238079585701642547192128998791532505753125), ![3, 1, 1, 1]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![3, 1, 1, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 1, 2, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![3, 1, 2, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![3, 1, 2, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![3, 2, 0, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 2, 0, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![3, 2, 0, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 2, 1, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![3, 2, 1, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![3, 2, 1, 2]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![3, 2, 2, 0]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![3, 2, 2, 1]),
  ((642340814746088474258002627423777808854644925748878591715142795264 / 17206588233869529759948212705318399016124848941563219140625), ![3, 2, 2, 2]),
  ((-712004747094907747413622220987301888 / 1756099855875470091548044967875), ![4, 0, 0, 0]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![4, 0, 0, 1]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![4, 0, 0, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![4, 0, 1, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![4, 0, 1, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 0, 1, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![4, 0, 2, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 0, 2, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![4, 0, 2, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![4, 1, 0, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![4, 1, 0, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 1, 0, 2]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![4, 1, 1, 0]),
  ((49300441005097095525555651831727498858443861404090946243526656 / 5506108234838249523183428065701887685159951661300230125), ![4, 1, 1, 1]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![4, 1, 1, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 1, 2, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![4, 1, 2, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![4, 1, 2, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![4, 2, 0, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 2, 0, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![4, 2, 0, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 2, 1, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![4, 2, 1, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![4, 2, 1, 2]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![4, 2, 2, 0]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![4, 2, 2, 1]),
  ((-67275265284176952593621399263400407708370636065051121713007296512 / 688263529354781190397928508212735960644993957662528765625), ![4, 2, 2, 2]),
  ((69559692048971517013889558620667904 / 70243994235018803661921798715), ![5, 0, 0, 0]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![5, 0, 0, 1]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![5, 0, 0, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![5, 0, 1, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![5, 0, 1, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 0, 1, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![5, 0, 2, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 0, 2, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![5, 0, 2, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![5, 1, 0, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![5, 1, 0, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 1, 0, 2]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![5, 1, 1, 0]),
  ((-4816433469278435764682909021263659712813127021248617117646848 / 220244329393529980927337122628075507406398066452009205), ![5, 1, 1, 1]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![5, 1, 1, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 1, 2, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![5, 1, 2, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![5, 1, 2, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![5, 2, 0, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 2, 0, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![5, 2, 0, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 2, 1, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![5, 2, 1, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![5, 2, 1, 2]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![5, 2, 2, 0]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![5, 2, 2, 1]),
  ((6572493729534688789973217380762317550168704111653074812111159296 / 27530541174191247615917140328509438425799758306501150625), ![5, 2, 2, 2])] (fun j => x j - (100 / 287 : ℝ)) = (∑ j : Fin 4, reciprocalUpper 4 (98981 / 688800 : ℝ) (23500 / 98981 : ℝ) ((2105 / 4000 : ℝ) - x j)) *
        ∏ i : Fin 4, reciprocalUpper 3 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x i) := by
  norm_num [listEvalN, reciprocalUpper, sum_range_succ, Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

/-- Exact ordered chamber moment of the main certificate list. -/
theorem main_moment_value :
    ((listMomentN [
  ((1206378230275821198920710268043 / 788883947159116910700718750), ![0, 0, 0, 0]),
  ((-116001252726339809251672923466168175772 / 57731782761906079259641978318890625), ![0, 0, 0, 1]),
  ((2799065473715171939325870058954775922816 / 288658913809530396298209891594453125), ![0, 0, 0, 2]),
  ((6798185149031195556556605986568769536 / 43902496396886752288701124196875), ![0, 0, 0, 3]),
  ((-712004747094907747413622220987301888 / 1756099855875470091548044967875), ![0, 0, 0, 4]),
  ((69559692048971517013889558620667904 / 70243994235018803661921798715), ![0, 0, 0, 5]),
  ((-116001252726339809251672923466168175772 / 57731782761906079259641978318890625), ![0, 0, 1, 0]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![0, 0, 1, 1]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 0, 1, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 0, 1, 3]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 0, 1, 4]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 0, 1, 5]),
  ((2799065473715171939325870058954775922816 / 288658913809530396298209891594453125), ![0, 0, 2, 0]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 0, 2, 1]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![0, 0, 2, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 0, 2, 3]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 0, 2, 4]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 0, 2, 5]),
  ((6798185149031195556556605986568769536 / 43902496396886752288701124196875), ![0, 0, 3, 0]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 0, 3, 1]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 0, 3, 2]),
  ((-712004747094907747413622220987301888 / 1756099855875470091548044967875), ![0, 0, 4, 0]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 0, 4, 1]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 0, 4, 2]),
  ((69559692048971517013889558620667904 / 70243994235018803661921798715), ![0, 0, 5, 0]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 0, 5, 1]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 0, 5, 2]),
  ((-116001252726339809251672923466168175772 / 57731782761906079259641978318890625), ![0, 1, 0, 0]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![0, 1, 0, 1]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 1, 0, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 1, 0, 3]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 1, 0, 4]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 1, 0, 5]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![0, 1, 1, 0]),
  ((24850936710158139514563422883708403904425995092739489792 / 1236740719285309974945374053937796349028795109390625), ![0, 1, 1, 1]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![0, 1, 1, 2]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![0, 1, 1, 3]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![0, 1, 1, 4]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![0, 1, 1, 5]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 1, 2, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![0, 1, 2, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![0, 1, 2, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 1, 2, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 1, 2, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 1, 2, 5]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 1, 3, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![0, 1, 3, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 1, 3, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 1, 4, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![0, 1, 4, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 1, 4, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 1, 5, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![0, 1, 5, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 1, 5, 2]),
  ((2799065473715171939325870058954775922816 / 288658913809530396298209891594453125), ![0, 2, 0, 0]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 2, 0, 1]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![0, 2, 0, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 2, 0, 3]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 2, 0, 4]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 2, 0, 5]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 2, 1, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![0, 2, 1, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![0, 2, 1, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 2, 1, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 2, 1, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 2, 1, 5]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![0, 2, 2, 0]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![0, 2, 2, 1]),
  ((60213290691375662673709805015933408408961732702751860719616 / 154592589910663746868171756742224543628599388673828125), ![0, 2, 2, 2]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![0, 2, 2, 3]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![0, 2, 2, 4]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![0, 2, 2, 5]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 2, 3, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 2, 3, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![0, 2, 3, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 2, 4, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 2, 4, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![0, 2, 4, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 2, 5, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 2, 5, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![0, 2, 5, 2]),
  ((6798185149031195556556605986568769536 / 43902496396886752288701124196875), ![0, 3, 0, 0]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 3, 0, 1]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 3, 0, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 3, 1, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![0, 3, 1, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 3, 1, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 3, 2, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 3, 2, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![0, 3, 2, 2]),
  ((-712004747094907747413622220987301888 / 1756099855875470091548044967875), ![0, 4, 0, 0]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 4, 0, 1]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 4, 0, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 4, 1, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![0, 4, 1, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 4, 1, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 4, 2, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 4, 2, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![0, 4, 2, 2]),
  ((69559692048971517013889558620667904 / 70243994235018803661921798715), ![0, 5, 0, 0]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 5, 0, 1]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 5, 0, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 5, 1, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![0, 5, 1, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 5, 1, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 5, 2, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 5, 2, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![0, 5, 2, 2]),
  ((-116001252726339809251672923466168175772 / 57731782761906079259641978318890625), ![1, 0, 0, 0]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![1, 0, 0, 1]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![1, 0, 0, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![1, 0, 0, 3]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![1, 0, 0, 4]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![1, 0, 0, 5]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![1, 0, 1, 0]),
  ((24850936710158139514563422883708403904425995092739489792 / 1236740719285309974945374053937796349028795109390625), ![1, 0, 1, 1]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 0, 1, 2]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 0, 1, 3]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 0, 1, 4]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 0, 1, 5]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![1, 0, 2, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 0, 2, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![1, 0, 2, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 0, 2, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 0, 2, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 0, 2, 5]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![1, 0, 3, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 0, 3, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 0, 3, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![1, 0, 4, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 0, 4, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 0, 4, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![1, 0, 5, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 0, 5, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 0, 5, 2]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![1, 1, 0, 0]),
  ((24850936710158139514563422883708403904425995092739489792 / 1236740719285309974945374053937796349028795109390625), ![1, 1, 0, 1]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 1, 0, 2]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 1, 0, 3]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 1, 0, 4]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 1, 0, 5]),
  ((24850936710158139514563422883708403904425995092739489792 / 1236740719285309974945374053937796349028795109390625), ![1, 1, 1, 0]),
  ((-19323060647287753558008552238468498688530769367656294445414875136 / 181013308220307453074655197659949557649633410865245065359375), ![1, 1, 1, 1]),
  ((109605794476010873602655927390716712896921865848246408908172689408 / 905066541101537265373275988299747788248167054326225326796875), ![1, 1, 1, 2]),
  ((-470718105811821037916619250471932229841344755329995865359122432 / 137652705870956238079585701642547192128998791532505753125), ![1, 1, 1, 3]),
  ((49300441005097095525555651831727498858443861404090946243526656 / 5506108234838249523183428065701887685159951661300230125), ![1, 1, 1, 4]),
  ((-4816433469278435764682909021263659712813127021248617117646848 / 220244329393529980927337122628075507406398066452009205), ![1, 1, 1, 5]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 1, 2, 0]),
  ((109605794476010873602655927390716712896921865848246408908172689408 / 905066541101537265373275988299747788248167054326225326796875), ![1, 1, 2, 1]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![1, 1, 2, 2]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 1, 2, 3]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 1, 2, 4]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 1, 2, 5]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 1, 3, 0]),
  ((-470718105811821037916619250471932229841344755329995865359122432 / 137652705870956238079585701642547192128998791532505753125), ![1, 1, 3, 1]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 1, 3, 2]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 1, 4, 0]),
  ((49300441005097095525555651831727498858443861404090946243526656 / 5506108234838249523183428065701887685159951661300230125), ![1, 1, 4, 1]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 1, 4, 2]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 1, 5, 0]),
  ((-4816433469278435764682909021263659712813127021248617117646848 / 220244329393529980927337122628075507406398066452009205), ![1, 1, 5, 1]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 1, 5, 2]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![1, 2, 0, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 2, 0, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![1, 2, 0, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 2, 0, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 2, 0, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 2, 0, 5]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 2, 1, 0]),
  ((109605794476010873602655927390716712896921865848246408908172689408 / 905066541101537265373275988299747788248167054326225326796875), ![1, 2, 1, 1]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![1, 2, 1, 2]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 2, 1, 3]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 2, 1, 4]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 2, 1, 5]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![1, 2, 2, 0]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![1, 2, 2, 1]),
  ((-12282743400951743067499566608571321483631652313761747605542118883328 / 22626663527538431634331899707493694706204176358155633169921875), ![1, 2, 2, 2]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![1, 2, 2, 3]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![1, 2, 2, 4]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![1, 2, 2, 5]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 2, 3, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 2, 3, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![1, 2, 3, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 2, 4, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 2, 4, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![1, 2, 4, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 2, 5, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 2, 5, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![1, 2, 5, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![1, 3, 0, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 3, 0, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 3, 0, 2]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 3, 1, 0]),
  ((-470718105811821037916619250471932229841344755329995865359122432 / 137652705870956238079585701642547192128998791532505753125), ![1, 3, 1, 1]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 3, 1, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 3, 2, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 3, 2, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![1, 3, 2, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![1, 4, 0, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 4, 0, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 4, 0, 2]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 4, 1, 0]),
  ((49300441005097095525555651831727498858443861404090946243526656 / 5506108234838249523183428065701887685159951661300230125), ![1, 4, 1, 1]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 4, 1, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 4, 2, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 4, 2, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![1, 4, 2, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![1, 5, 0, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 5, 0, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 5, 0, 2]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 5, 1, 0]),
  ((-4816433469278435764682909021263659712813127021248617117646848 / 220244329393529980927337122628075507406398066452009205), ![1, 5, 1, 1]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 5, 1, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 5, 2, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 5, 2, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![1, 5, 2, 2]),
  ((2799065473715171939325870058954775922816 / 288658913809530396298209891594453125), ![2, 0, 0, 0]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![2, 0, 0, 1]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![2, 0, 0, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![2, 0, 0, 3]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![2, 0, 0, 4]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![2, 0, 0, 5]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![2, 0, 1, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![2, 0, 1, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 0, 1, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 0, 1, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 0, 1, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 0, 1, 5]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![2, 0, 2, 0]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 0, 2, 1]),
  ((60213290691375662673709805015933408408961732702751860719616 / 154592589910663746868171756742224543628599388673828125), ![2, 0, 2, 2]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 0, 2, 3]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 0, 2, 4]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 0, 2, 5]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![2, 0, 3, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 0, 3, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 0, 3, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![2, 0, 4, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 0, 4, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 0, 4, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![2, 0, 5, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 0, 5, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 0, 5, 2]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![2, 1, 0, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![2, 1, 0, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 1, 0, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 1, 0, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 1, 0, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 1, 0, 5]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![2, 1, 1, 0]),
  ((109605794476010873602655927390716712896921865848246408908172689408 / 905066541101537265373275988299747788248167054326225326796875), ![2, 1, 1, 1]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![2, 1, 1, 2]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![2, 1, 1, 3]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![2, 1, 1, 4]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![2, 1, 1, 5]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 1, 2, 0]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![2, 1, 2, 1]),
  ((-12282743400951743067499566608571321483631652313761747605542118883328 / 22626663527538431634331899707493694706204176358155633169921875), ![2, 1, 2, 2]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 1, 2, 3]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 1, 2, 4]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 1, 2, 5]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 1, 3, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![2, 1, 3, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 1, 3, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 1, 4, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![2, 1, 4, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 1, 4, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 1, 5, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![2, 1, 5, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 1, 5, 2]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![2, 2, 0, 0]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 2, 0, 1]),
  ((60213290691375662673709805015933408408961732702751860719616 / 154592589910663746868171756742224543628599388673828125), ![2, 2, 0, 2]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 2, 0, 3]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 2, 0, 4]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 2, 0, 5]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 2, 1, 0]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![2, 2, 1, 1]),
  ((-12282743400951743067499566608571321483631652313761747605542118883328 / 22626663527538431634331899707493694706204176358155633169921875), ![2, 2, 1, 2]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 2, 1, 3]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 2, 1, 4]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 2, 1, 5]),
  ((60213290691375662673709805015933408408961732702751860719616 / 154592589910663746868171756742224543628599388673828125), ![2, 2, 2, 0]),
  ((-12282743400951743067499566608571321483631652313761747605542118883328 / 22626663527538431634331899707493694706204176358155633169921875), ![2, 2, 2, 1]),
  ((279140272523697045459133936580507726361974398097557687495587721641984 / 113133317637692158171659498537468473531020881790778165849609375), ![2, 2, 2, 2]),
  ((642340814746088474258002627423777808854644925748878591715142795264 / 17206588233869529759948212705318399016124848941563219140625), ![2, 2, 2, 3]),
  ((-67275265284176952593621399263400407708370636065051121713007296512 / 688263529354781190397928508212735960644993957662528765625), ![2, 2, 2, 4]),
  ((6572493729534688789973217380762317550168704111653074812111159296 / 27530541174191247615917140328509438425799758306501150625), ![2, 2, 2, 5]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 2, 3, 0]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 2, 3, 1]),
  ((642340814746088474258002627423777808854644925748878591715142795264 / 17206588233869529759948212705318399016124848941563219140625), ![2, 2, 3, 2]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 2, 4, 0]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 2, 4, 1]),
  ((-67275265284176952593621399263400407708370636065051121713007296512 / 688263529354781190397928508212735960644993957662528765625), ![2, 2, 4, 2]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 2, 5, 0]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 2, 5, 1]),
  ((6572493729534688789973217380762317550168704111653074812111159296 / 27530541174191247615917140328509438425799758306501150625), ![2, 2, 5, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![2, 3, 0, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 3, 0, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 3, 0, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 3, 1, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![2, 3, 1, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 3, 1, 2]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 3, 2, 0]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 3, 2, 1]),
  ((642340814746088474258002627423777808854644925748878591715142795264 / 17206588233869529759948212705318399016124848941563219140625), ![2, 3, 2, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![2, 4, 0, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 4, 0, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 4, 0, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 4, 1, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![2, 4, 1, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 4, 1, 2]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 4, 2, 0]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 4, 2, 1]),
  ((-67275265284176952593621399263400407708370636065051121713007296512 / 688263529354781190397928508212735960644993957662528765625), ![2, 4, 2, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![2, 5, 0, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 5, 0, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 5, 0, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 5, 1, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![2, 5, 1, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 5, 1, 2]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 5, 2, 0]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 5, 2, 1]),
  ((6572493729534688789973217380762317550168704111653074812111159296 / 27530541174191247615917140328509438425799758306501150625), ![2, 5, 2, 2]),
  ((6798185149031195556556605986568769536 / 43902496396886752288701124196875), ![3, 0, 0, 0]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![3, 0, 0, 1]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![3, 0, 0, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![3, 0, 1, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![3, 0, 1, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 0, 1, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![3, 0, 2, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 0, 2, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![3, 0, 2, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![3, 1, 0, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![3, 1, 0, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 1, 0, 2]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![3, 1, 1, 0]),
  ((-470718105811821037916619250471932229841344755329995865359122432 / 137652705870956238079585701642547192128998791532505753125), ![3, 1, 1, 1]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![3, 1, 1, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 1, 2, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![3, 1, 2, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![3, 1, 2, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![3, 2, 0, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 2, 0, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![3, 2, 0, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 2, 1, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![3, 2, 1, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![3, 2, 1, 2]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![3, 2, 2, 0]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![3, 2, 2, 1]),
  ((642340814746088474258002627423777808854644925748878591715142795264 / 17206588233869529759948212705318399016124848941563219140625), ![3, 2, 2, 2]),
  ((-712004747094907747413622220987301888 / 1756099855875470091548044967875), ![4, 0, 0, 0]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![4, 0, 0, 1]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![4, 0, 0, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![4, 0, 1, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![4, 0, 1, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 0, 1, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![4, 0, 2, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 0, 2, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![4, 0, 2, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![4, 1, 0, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![4, 1, 0, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 1, 0, 2]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![4, 1, 1, 0]),
  ((49300441005097095525555651831727498858443861404090946243526656 / 5506108234838249523183428065701887685159951661300230125), ![4, 1, 1, 1]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![4, 1, 1, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 1, 2, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![4, 1, 2, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![4, 1, 2, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![4, 2, 0, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 2, 0, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![4, 2, 0, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 2, 1, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![4, 2, 1, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![4, 2, 1, 2]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![4, 2, 2, 0]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![4, 2, 2, 1]),
  ((-67275265284176952593621399263400407708370636065051121713007296512 / 688263529354781190397928508212735960644993957662528765625), ![4, 2, 2, 2]),
  ((69559692048971517013889558620667904 / 70243994235018803661921798715), ![5, 0, 0, 0]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![5, 0, 0, 1]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![5, 0, 0, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![5, 0, 1, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![5, 0, 1, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 0, 1, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![5, 0, 2, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 0, 2, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![5, 0, 2, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![5, 1, 0, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![5, 1, 0, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 1, 0, 2]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![5, 1, 1, 0]),
  ((-4816433469278435764682909021263659712813127021248617117646848 / 220244329393529980927337122628075507406398066452009205), ![5, 1, 1, 1]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![5, 1, 1, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 1, 2, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![5, 1, 2, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![5, 1, 2, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![5, 2, 0, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 2, 0, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![5, 2, 0, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 2, 1, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![5, 2, 1, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![5, 2, 1, 2]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![5, 2, 2, 0]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![5, 2, 2, 1]),
  ((6572493729534688789973217380762317550168704111653074812111159296 / 27530541174191247615917140328509438425799758306501150625), ![5, 2, 2, 2])] (100 / 287) (5 / 12) : ℚ) : ℝ) =
      (12906724562476412534712361339910091597641700900662340693469 /
        10676599350773462320230542730458208789113737693018230543052800 : ℝ) := by
  have h : listMomentN [
  ((1206378230275821198920710268043 / 788883947159116910700718750), ![0, 0, 0, 0]),
  ((-116001252726339809251672923466168175772 / 57731782761906079259641978318890625), ![0, 0, 0, 1]),
  ((2799065473715171939325870058954775922816 / 288658913809530396298209891594453125), ![0, 0, 0, 2]),
  ((6798185149031195556556605986568769536 / 43902496396886752288701124196875), ![0, 0, 0, 3]),
  ((-712004747094907747413622220987301888 / 1756099855875470091548044967875), ![0, 0, 0, 4]),
  ((69559692048971517013889558620667904 / 70243994235018803661921798715), ![0, 0, 0, 5]),
  ((-116001252726339809251672923466168175772 / 57731782761906079259641978318890625), ![0, 0, 1, 0]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![0, 0, 1, 1]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 0, 1, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 0, 1, 3]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 0, 1, 4]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 0, 1, 5]),
  ((2799065473715171939325870058954775922816 / 288658913809530396298209891594453125), ![0, 0, 2, 0]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 0, 2, 1]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![0, 0, 2, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 0, 2, 3]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 0, 2, 4]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 0, 2, 5]),
  ((6798185149031195556556605986568769536 / 43902496396886752288701124196875), ![0, 0, 3, 0]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 0, 3, 1]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 0, 3, 2]),
  ((-712004747094907747413622220987301888 / 1756099855875470091548044967875), ![0, 0, 4, 0]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 0, 4, 1]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 0, 4, 2]),
  ((69559692048971517013889558620667904 / 70243994235018803661921798715), ![0, 0, 5, 0]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 0, 5, 1]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 0, 5, 2]),
  ((-116001252726339809251672923466168175772 / 57731782761906079259641978318890625), ![0, 1, 0, 0]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![0, 1, 0, 1]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 1, 0, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 1, 0, 3]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 1, 0, 4]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 1, 0, 5]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![0, 1, 1, 0]),
  ((24850936710158139514563422883708403904425995092739489792 / 1236740719285309974945374053937796349028795109390625), ![0, 1, 1, 1]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![0, 1, 1, 2]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![0, 1, 1, 3]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![0, 1, 1, 4]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![0, 1, 1, 5]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 1, 2, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![0, 1, 2, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![0, 1, 2, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 1, 2, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 1, 2, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 1, 2, 5]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 1, 3, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![0, 1, 3, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 1, 3, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 1, 4, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![0, 1, 4, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 1, 4, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 1, 5, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![0, 1, 5, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 1, 5, 2]),
  ((2799065473715171939325870058954775922816 / 288658913809530396298209891594453125), ![0, 2, 0, 0]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 2, 0, 1]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![0, 2, 0, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 2, 0, 3]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 2, 0, 4]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 2, 0, 5]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 2, 1, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![0, 2, 1, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![0, 2, 1, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 2, 1, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 2, 1, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 2, 1, 5]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![0, 2, 2, 0]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![0, 2, 2, 1]),
  ((60213290691375662673709805015933408408961732702751860719616 / 154592589910663746868171756742224543628599388673828125), ![0, 2, 2, 2]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![0, 2, 2, 3]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![0, 2, 2, 4]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![0, 2, 2, 5]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 2, 3, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 2, 3, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![0, 2, 3, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 2, 4, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 2, 4, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![0, 2, 4, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 2, 5, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 2, 5, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![0, 2, 5, 2]),
  ((6798185149031195556556605986568769536 / 43902496396886752288701124196875), ![0, 3, 0, 0]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 3, 0, 1]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 3, 0, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 3, 1, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![0, 3, 1, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 3, 1, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 3, 2, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 3, 2, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![0, 3, 2, 2]),
  ((-712004747094907747413622220987301888 / 1756099855875470091548044967875), ![0, 4, 0, 0]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 4, 0, 1]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 4, 0, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 4, 1, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![0, 4, 1, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 4, 1, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 4, 2, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 4, 2, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![0, 4, 2, 2]),
  ((69559692048971517013889558620667904 / 70243994235018803661921798715), ![0, 5, 0, 0]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 5, 0, 1]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 5, 0, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 5, 1, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![0, 5, 1, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 5, 1, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 5, 2, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 5, 2, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![0, 5, 2, 2]),
  ((-116001252726339809251672923466168175772 / 57731782761906079259641978318890625), ![1, 0, 0, 0]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![1, 0, 0, 1]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![1, 0, 0, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![1, 0, 0, 3]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![1, 0, 0, 4]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![1, 0, 0, 5]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![1, 0, 1, 0]),
  ((24850936710158139514563422883708403904425995092739489792 / 1236740719285309974945374053937796349028795109390625), ![1, 0, 1, 1]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 0, 1, 2]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 0, 1, 3]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 0, 1, 4]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 0, 1, 5]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![1, 0, 2, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 0, 2, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![1, 0, 2, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 0, 2, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 0, 2, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 0, 2, 5]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![1, 0, 3, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 0, 3, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 0, 3, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![1, 0, 4, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 0, 4, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 0, 4, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![1, 0, 5, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 0, 5, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 0, 5, 2]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![1, 1, 0, 0]),
  ((24850936710158139514563422883708403904425995092739489792 / 1236740719285309974945374053937796349028795109390625), ![1, 1, 0, 1]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 1, 0, 2]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 1, 0, 3]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 1, 0, 4]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 1, 0, 5]),
  ((24850936710158139514563422883708403904425995092739489792 / 1236740719285309974945374053937796349028795109390625), ![1, 1, 1, 0]),
  ((-19323060647287753558008552238468498688530769367656294445414875136 / 181013308220307453074655197659949557649633410865245065359375), ![1, 1, 1, 1]),
  ((109605794476010873602655927390716712896921865848246408908172689408 / 905066541101537265373275988299747788248167054326225326796875), ![1, 1, 1, 2]),
  ((-470718105811821037916619250471932229841344755329995865359122432 / 137652705870956238079585701642547192128998791532505753125), ![1, 1, 1, 3]),
  ((49300441005097095525555651831727498858443861404090946243526656 / 5506108234838249523183428065701887685159951661300230125), ![1, 1, 1, 4]),
  ((-4816433469278435764682909021263659712813127021248617117646848 / 220244329393529980927337122628075507406398066452009205), ![1, 1, 1, 5]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 1, 2, 0]),
  ((109605794476010873602655927390716712896921865848246408908172689408 / 905066541101537265373275988299747788248167054326225326796875), ![1, 1, 2, 1]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![1, 1, 2, 2]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 1, 2, 3]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 1, 2, 4]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 1, 2, 5]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 1, 3, 0]),
  ((-470718105811821037916619250471932229841344755329995865359122432 / 137652705870956238079585701642547192128998791532505753125), ![1, 1, 3, 1]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 1, 3, 2]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 1, 4, 0]),
  ((49300441005097095525555651831727498858443861404090946243526656 / 5506108234838249523183428065701887685159951661300230125), ![1, 1, 4, 1]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 1, 4, 2]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 1, 5, 0]),
  ((-4816433469278435764682909021263659712813127021248617117646848 / 220244329393529980927337122628075507406398066452009205), ![1, 1, 5, 1]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 1, 5, 2]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![1, 2, 0, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 2, 0, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![1, 2, 0, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 2, 0, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 2, 0, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 2, 0, 5]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 2, 1, 0]),
  ((109605794476010873602655927390716712896921865848246408908172689408 / 905066541101537265373275988299747788248167054326225326796875), ![1, 2, 1, 1]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![1, 2, 1, 2]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 2, 1, 3]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 2, 1, 4]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 2, 1, 5]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![1, 2, 2, 0]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![1, 2, 2, 1]),
  ((-12282743400951743067499566608571321483631652313761747605542118883328 / 22626663527538431634331899707493694706204176358155633169921875), ![1, 2, 2, 2]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![1, 2, 2, 3]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![1, 2, 2, 4]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![1, 2, 2, 5]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 2, 3, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 2, 3, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![1, 2, 3, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 2, 4, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 2, 4, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![1, 2, 4, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 2, 5, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 2, 5, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![1, 2, 5, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![1, 3, 0, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 3, 0, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 3, 0, 2]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 3, 1, 0]),
  ((-470718105811821037916619250471932229841344755329995865359122432 / 137652705870956238079585701642547192128998791532505753125), ![1, 3, 1, 1]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 3, 1, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 3, 2, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 3, 2, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![1, 3, 2, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![1, 4, 0, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 4, 0, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 4, 0, 2]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 4, 1, 0]),
  ((49300441005097095525555651831727498858443861404090946243526656 / 5506108234838249523183428065701887685159951661300230125), ![1, 4, 1, 1]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 4, 1, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 4, 2, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 4, 2, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![1, 4, 2, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![1, 5, 0, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 5, 0, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 5, 0, 2]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 5, 1, 0]),
  ((-4816433469278435764682909021263659712813127021248617117646848 / 220244329393529980927337122628075507406398066452009205), ![1, 5, 1, 1]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 5, 1, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 5, 2, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 5, 2, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![1, 5, 2, 2]),
  ((2799065473715171939325870058954775922816 / 288658913809530396298209891594453125), ![2, 0, 0, 0]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![2, 0, 0, 1]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![2, 0, 0, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![2, 0, 0, 3]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![2, 0, 0, 4]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![2, 0, 0, 5]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![2, 0, 1, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![2, 0, 1, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 0, 1, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 0, 1, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 0, 1, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 0, 1, 5]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![2, 0, 2, 0]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 0, 2, 1]),
  ((60213290691375662673709805015933408408961732702751860719616 / 154592589910663746868171756742224543628599388673828125), ![2, 0, 2, 2]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 0, 2, 3]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 0, 2, 4]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 0, 2, 5]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![2, 0, 3, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 0, 3, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 0, 3, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![2, 0, 4, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 0, 4, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 0, 4, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![2, 0, 5, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 0, 5, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 0, 5, 2]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![2, 1, 0, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![2, 1, 0, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 1, 0, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 1, 0, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 1, 0, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 1, 0, 5]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![2, 1, 1, 0]),
  ((109605794476010873602655927390716712896921865848246408908172689408 / 905066541101537265373275988299747788248167054326225326796875), ![2, 1, 1, 1]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![2, 1, 1, 2]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![2, 1, 1, 3]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![2, 1, 1, 4]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![2, 1, 1, 5]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 1, 2, 0]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![2, 1, 2, 1]),
  ((-12282743400951743067499566608571321483631652313761747605542118883328 / 22626663527538431634331899707493694706204176358155633169921875), ![2, 1, 2, 2]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 1, 2, 3]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 1, 2, 4]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 1, 2, 5]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 1, 3, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![2, 1, 3, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 1, 3, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 1, 4, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![2, 1, 4, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 1, 4, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 1, 5, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![2, 1, 5, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 1, 5, 2]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![2, 2, 0, 0]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 2, 0, 1]),
  ((60213290691375662673709805015933408408961732702751860719616 / 154592589910663746868171756742224543628599388673828125), ![2, 2, 0, 2]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 2, 0, 3]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 2, 0, 4]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 2, 0, 5]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 2, 1, 0]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![2, 2, 1, 1]),
  ((-12282743400951743067499566608571321483631652313761747605542118883328 / 22626663527538431634331899707493694706204176358155633169921875), ![2, 2, 1, 2]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 2, 1, 3]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 2, 1, 4]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 2, 1, 5]),
  ((60213290691375662673709805015933408408961732702751860719616 / 154592589910663746868171756742224543628599388673828125), ![2, 2, 2, 0]),
  ((-12282743400951743067499566608571321483631652313761747605542118883328 / 22626663527538431634331899707493694706204176358155633169921875), ![2, 2, 2, 1]),
  ((279140272523697045459133936580507726361974398097557687495587721641984 / 113133317637692158171659498537468473531020881790778165849609375), ![2, 2, 2, 2]),
  ((642340814746088474258002627423777808854644925748878591715142795264 / 17206588233869529759948212705318399016124848941563219140625), ![2, 2, 2, 3]),
  ((-67275265284176952593621399263400407708370636065051121713007296512 / 688263529354781190397928508212735960644993957662528765625), ![2, 2, 2, 4]),
  ((6572493729534688789973217380762317550168704111653074812111159296 / 27530541174191247615917140328509438425799758306501150625), ![2, 2, 2, 5]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 2, 3, 0]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 2, 3, 1]),
  ((642340814746088474258002627423777808854644925748878591715142795264 / 17206588233869529759948212705318399016124848941563219140625), ![2, 2, 3, 2]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 2, 4, 0]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 2, 4, 1]),
  ((-67275265284176952593621399263400407708370636065051121713007296512 / 688263529354781190397928508212735960644993957662528765625), ![2, 2, 4, 2]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 2, 5, 0]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 2, 5, 1]),
  ((6572493729534688789973217380762317550168704111653074812111159296 / 27530541174191247615917140328509438425799758306501150625), ![2, 2, 5, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![2, 3, 0, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 3, 0, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 3, 0, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 3, 1, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![2, 3, 1, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 3, 1, 2]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 3, 2, 0]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 3, 2, 1]),
  ((642340814746088474258002627423777808854644925748878591715142795264 / 17206588233869529759948212705318399016124848941563219140625), ![2, 3, 2, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![2, 4, 0, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 4, 0, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 4, 0, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 4, 1, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![2, 4, 1, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 4, 1, 2]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 4, 2, 0]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 4, 2, 1]),
  ((-67275265284176952593621399263400407708370636065051121713007296512 / 688263529354781190397928508212735960644993957662528765625), ![2, 4, 2, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![2, 5, 0, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 5, 0, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 5, 0, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 5, 1, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![2, 5, 1, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 5, 1, 2]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 5, 2, 0]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 5, 2, 1]),
  ((6572493729534688789973217380762317550168704111653074812111159296 / 27530541174191247615917140328509438425799758306501150625), ![2, 5, 2, 2]),
  ((6798185149031195556556605986568769536 / 43902496396886752288701124196875), ![3, 0, 0, 0]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![3, 0, 0, 1]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![3, 0, 0, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![3, 0, 1, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![3, 0, 1, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 0, 1, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![3, 0, 2, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 0, 2, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![3, 0, 2, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![3, 1, 0, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![3, 1, 0, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 1, 0, 2]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![3, 1, 1, 0]),
  ((-470718105811821037916619250471932229841344755329995865359122432 / 137652705870956238079585701642547192128998791532505753125), ![3, 1, 1, 1]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![3, 1, 1, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 1, 2, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![3, 1, 2, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![3, 1, 2, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![3, 2, 0, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 2, 0, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![3, 2, 0, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 2, 1, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![3, 2, 1, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![3, 2, 1, 2]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![3, 2, 2, 0]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![3, 2, 2, 1]),
  ((642340814746088474258002627423777808854644925748878591715142795264 / 17206588233869529759948212705318399016124848941563219140625), ![3, 2, 2, 2]),
  ((-712004747094907747413622220987301888 / 1756099855875470091548044967875), ![4, 0, 0, 0]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![4, 0, 0, 1]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![4, 0, 0, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![4, 0, 1, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![4, 0, 1, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 0, 1, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![4, 0, 2, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 0, 2, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![4, 0, 2, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![4, 1, 0, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![4, 1, 0, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 1, 0, 2]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![4, 1, 1, 0]),
  ((49300441005097095525555651831727498858443861404090946243526656 / 5506108234838249523183428065701887685159951661300230125), ![4, 1, 1, 1]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![4, 1, 1, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 1, 2, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![4, 1, 2, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![4, 1, 2, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![4, 2, 0, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 2, 0, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![4, 2, 0, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 2, 1, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![4, 2, 1, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![4, 2, 1, 2]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![4, 2, 2, 0]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![4, 2, 2, 1]),
  ((-67275265284176952593621399263400407708370636065051121713007296512 / 688263529354781190397928508212735960644993957662528765625), ![4, 2, 2, 2]),
  ((69559692048971517013889558620667904 / 70243994235018803661921798715), ![5, 0, 0, 0]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![5, 0, 0, 1]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![5, 0, 0, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![5, 0, 1, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![5, 0, 1, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 0, 1, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![5, 0, 2, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 0, 2, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![5, 0, 2, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![5, 1, 0, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![5, 1, 0, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 1, 0, 2]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![5, 1, 1, 0]),
  ((-4816433469278435764682909021263659712813127021248617117646848 / 220244329393529980927337122628075507406398066452009205), ![5, 1, 1, 1]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![5, 1, 1, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 1, 2, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![5, 1, 2, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![5, 1, 2, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![5, 2, 0, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 2, 0, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![5, 2, 0, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 2, 1, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![5, 2, 1, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![5, 2, 1, 2]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![5, 2, 2, 0]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![5, 2, 2, 1]),
  ((6572493729534688789973217380762317550168704111653074812111159296 / 27530541174191247615917140328509438425799758306501150625), ![5, 2, 2, 2])] (100 / 287) (5 / 12) =
      (12906724562476412534712361339910091597641700900662340693469 /
        10676599350773462320230542730458208789113737693018230543052800 : ℚ) := by
    decide +kernel
  rw [h]
  norm_num

/-- The degree five Jensen majorant has this exact ordered chamber moment. -/
theorem main_chamber_integral :
    (∫ x in domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)),
        (∑ j : Fin 4, reciprocalUpper 4 (98981 / 688800 : ℝ) (23500 / 98981 : ℝ)
            ((2105 / 4000 : ℝ) - x j)) *
          ∏ i : Fin 4, reciprocalUpper 3 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x i)) =
      (12906724562476412534712361339910091597641700900662340693469 /
        10676599350773462320230542730458208789113737693018230543052800 : ℝ) := by
  have h := integral_listEvalN (d := 4) [
  ((1206378230275821198920710268043 / 788883947159116910700718750), ![0, 0, 0, 0]),
  ((-116001252726339809251672923466168175772 / 57731782761906079259641978318890625), ![0, 0, 0, 1]),
  ((2799065473715171939325870058954775922816 / 288658913809530396298209891594453125), ![0, 0, 0, 2]),
  ((6798185149031195556556605986568769536 / 43902496396886752288701124196875), ![0, 0, 0, 3]),
  ((-712004747094907747413622220987301888 / 1756099855875470091548044967875), ![0, 0, 0, 4]),
  ((69559692048971517013889558620667904 / 70243994235018803661921798715), ![0, 0, 0, 5]),
  ((-116001252726339809251672923466168175772 / 57731782761906079259641978318890625), ![0, 0, 1, 0]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![0, 0, 1, 1]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 0, 1, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 0, 1, 3]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 0, 1, 4]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 0, 1, 5]),
  ((2799065473715171939325870058954775922816 / 288658913809530396298209891594453125), ![0, 0, 2, 0]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 0, 2, 1]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![0, 0, 2, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 0, 2, 3]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 0, 2, 4]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 0, 2, 5]),
  ((6798185149031195556556605986568769536 / 43902496396886752288701124196875), ![0, 0, 3, 0]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 0, 3, 1]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 0, 3, 2]),
  ((-712004747094907747413622220987301888 / 1756099855875470091548044967875), ![0, 0, 4, 0]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 0, 4, 1]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 0, 4, 2]),
  ((69559692048971517013889558620667904 / 70243994235018803661921798715), ![0, 0, 5, 0]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 0, 5, 1]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 0, 5, 2]),
  ((-116001252726339809251672923466168175772 / 57731782761906079259641978318890625), ![0, 1, 0, 0]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![0, 1, 0, 1]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 1, 0, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 1, 0, 3]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 1, 0, 4]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 1, 0, 5]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![0, 1, 1, 0]),
  ((24850936710158139514563422883708403904425995092739489792 / 1236740719285309974945374053937796349028795109390625), ![0, 1, 1, 1]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![0, 1, 1, 2]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![0, 1, 1, 3]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![0, 1, 1, 4]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![0, 1, 1, 5]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 1, 2, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![0, 1, 2, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![0, 1, 2, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 1, 2, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 1, 2, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 1, 2, 5]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 1, 3, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![0, 1, 3, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 1, 3, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 1, 4, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![0, 1, 4, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 1, 4, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 1, 5, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![0, 1, 5, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 1, 5, 2]),
  ((2799065473715171939325870058954775922816 / 288658913809530396298209891594453125), ![0, 2, 0, 0]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 2, 0, 1]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![0, 2, 0, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 2, 0, 3]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 2, 0, 4]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 2, 0, 5]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![0, 2, 1, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![0, 2, 1, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![0, 2, 1, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 2, 1, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 2, 1, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 2, 1, 5]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![0, 2, 2, 0]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![0, 2, 2, 1]),
  ((60213290691375662673709805015933408408961732702751860719616 / 154592589910663746868171756742224543628599388673828125), ![0, 2, 2, 2]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![0, 2, 2, 3]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![0, 2, 2, 4]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![0, 2, 2, 5]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 2, 3, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 2, 3, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![0, 2, 3, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 2, 4, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 2, 4, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![0, 2, 4, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 2, 5, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 2, 5, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![0, 2, 5, 2]),
  ((6798185149031195556556605986568769536 / 43902496396886752288701124196875), ![0, 3, 0, 0]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 3, 0, 1]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 3, 0, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![0, 3, 1, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![0, 3, 1, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 3, 1, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![0, 3, 2, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![0, 3, 2, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![0, 3, 2, 2]),
  ((-712004747094907747413622220987301888 / 1756099855875470091548044967875), ![0, 4, 0, 0]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 4, 0, 1]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 4, 0, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![0, 4, 1, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![0, 4, 1, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 4, 1, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![0, 4, 2, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![0, 4, 2, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![0, 4, 2, 2]),
  ((69559692048971517013889558620667904 / 70243994235018803661921798715), ![0, 5, 0, 0]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 5, 0, 1]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 5, 0, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![0, 5, 1, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![0, 5, 1, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 5, 1, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![0, 5, 2, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![0, 5, 2, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![0, 5, 2, 2]),
  ((-116001252726339809251672923466168175772 / 57731782761906079259641978318890625), ![1, 0, 0, 0]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![1, 0, 0, 1]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![1, 0, 0, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![1, 0, 0, 3]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![1, 0, 0, 4]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![1, 0, 0, 5]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![1, 0, 1, 0]),
  ((24850936710158139514563422883708403904425995092739489792 / 1236740719285309974945374053937796349028795109390625), ![1, 0, 1, 1]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 0, 1, 2]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 0, 1, 3]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 0, 1, 4]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 0, 1, 5]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![1, 0, 2, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 0, 2, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![1, 0, 2, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 0, 2, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 0, 2, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 0, 2, 5]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![1, 0, 3, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 0, 3, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 0, 3, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![1, 0, 4, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 0, 4, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 0, 4, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![1, 0, 5, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 0, 5, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 0, 5, 2]),
  ((-6442067328333929855465875443896600499803265024 / 8449807485297104907491483387169820903859375), ![1, 1, 0, 0]),
  ((24850936710158139514563422883708403904425995092739489792 / 1236740719285309974945374053937796349028795109390625), ![1, 1, 0, 1]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 1, 0, 2]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 1, 0, 3]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 1, 0, 4]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 1, 0, 5]),
  ((24850936710158139514563422883708403904425995092739489792 / 1236740719285309974945374053937796349028795109390625), ![1, 1, 1, 0]),
  ((-19323060647287753558008552238468498688530769367656294445414875136 / 181013308220307453074655197659949557649633410865245065359375), ![1, 1, 1, 1]),
  ((109605794476010873602655927390716712896921865848246408908172689408 / 905066541101537265373275988299747788248167054326225326796875), ![1, 1, 1, 2]),
  ((-470718105811821037916619250471932229841344755329995865359122432 / 137652705870956238079585701642547192128998791532505753125), ![1, 1, 1, 3]),
  ((49300441005097095525555651831727498858443861404090946243526656 / 5506108234838249523183428065701887685159951661300230125), ![1, 1, 1, 4]),
  ((-4816433469278435764682909021263659712813127021248617117646848 / 220244329393529980927337122628075507406398066452009205), ![1, 1, 1, 5]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 1, 2, 0]),
  ((109605794476010873602655927390716712896921865848246408908172689408 / 905066541101537265373275988299747788248167054326225326796875), ![1, 1, 2, 1]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![1, 1, 2, 2]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 1, 2, 3]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 1, 2, 4]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 1, 2, 5]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 1, 3, 0]),
  ((-470718105811821037916619250471932229841344755329995865359122432 / 137652705870956238079585701642547192128998791532505753125), ![1, 1, 3, 1]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 1, 3, 2]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 1, 4, 0]),
  ((49300441005097095525555651831727498858443861404090946243526656 / 5506108234838249523183428065701887685159951661300230125), ![1, 1, 4, 1]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 1, 4, 2]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 1, 5, 0]),
  ((-4816433469278435764682909021263659712813127021248617117646848 / 220244329393529980927337122628075507406398066452009205), ![1, 1, 5, 1]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 1, 5, 2]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![1, 2, 0, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 2, 0, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![1, 2, 0, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 2, 0, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 2, 0, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 2, 0, 5]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![1, 2, 1, 0]),
  ((109605794476010873602655927390716712896921865848246408908172689408 / 905066541101537265373275988299747788248167054326225326796875), ![1, 2, 1, 1]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![1, 2, 1, 2]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 2, 1, 3]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 2, 1, 4]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 2, 1, 5]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![1, 2, 2, 0]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![1, 2, 2, 1]),
  ((-12282743400951743067499566608571321483631652313761747605542118883328 / 22626663527538431634331899707493694706204176358155633169921875), ![1, 2, 2, 2]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![1, 2, 2, 3]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![1, 2, 2, 4]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![1, 2, 2, 5]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 2, 3, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 2, 3, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![1, 2, 3, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 2, 4, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 2, 4, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![1, 2, 4, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 2, 5, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 2, 5, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![1, 2, 5, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![1, 3, 0, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 3, 0, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 3, 0, 2]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![1, 3, 1, 0]),
  ((-470718105811821037916619250471932229841344755329995865359122432 / 137652705870956238079585701642547192128998791532505753125), ![1, 3, 1, 1]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 3, 1, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![1, 3, 2, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![1, 3, 2, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![1, 3, 2, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![1, 4, 0, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 4, 0, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 4, 0, 2]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![1, 4, 1, 0]),
  ((49300441005097095525555651831727498858443861404090946243526656 / 5506108234838249523183428065701887685159951661300230125), ![1, 4, 1, 1]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 4, 1, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![1, 4, 2, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![1, 4, 2, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![1, 4, 2, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![1, 5, 0, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 5, 0, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 5, 0, 2]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![1, 5, 1, 0]),
  ((-4816433469278435764682909021263659712813127021248617117646848 / 220244329393529980927337122628075507406398066452009205), ![1, 5, 1, 1]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 5, 1, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![1, 5, 2, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![1, 5, 2, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![1, 5, 2, 2]),
  ((2799065473715171939325870058954775922816 / 288658913809530396298209891594453125), ![2, 0, 0, 0]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![2, 0, 0, 1]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![2, 0, 0, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![2, 0, 0, 3]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![2, 0, 0, 4]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![2, 0, 0, 5]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![2, 0, 1, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![2, 0, 1, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 0, 1, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 0, 1, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 0, 1, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 0, 1, 5]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![2, 0, 2, 0]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 0, 2, 1]),
  ((60213290691375662673709805015933408408961732702751860719616 / 154592589910663746868171756742224543628599388673828125), ![2, 0, 2, 2]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 0, 2, 3]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 0, 2, 4]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 0, 2, 5]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![2, 0, 3, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 0, 3, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 0, 3, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![2, 0, 4, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 0, 4, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 0, 4, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![2, 0, 5, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 0, 5, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 0, 5, 2]),
  ((-549592083967119359842827796007286469793592188928 / 42249037426485524537457416935849104519296875), ![2, 1, 0, 0]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![2, 1, 0, 1]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 1, 0, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 1, 0, 3]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 1, 0, 4]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 1, 0, 5]),
  ((-20618026974018263622326417264063754721928745137656037376 / 6183703596426549874726870269688981745143975546953125), ![2, 1, 1, 0]),
  ((109605794476010873602655927390716712896921865848246408908172689408 / 905066541101537265373275988299747788248167054326225326796875), ![2, 1, 1, 1]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![2, 1, 1, 2]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![2, 1, 1, 3]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![2, 1, 1, 4]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![2, 1, 1, 5]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 1, 2, 0]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![2, 1, 2, 1]),
  ((-12282743400951743067499566608571321483631652313761747605542118883328 / 22626663527538431634331899707493694706204176358155633169921875), ![2, 1, 2, 2]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 1, 2, 3]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 1, 2, 4]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 1, 2, 5]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 1, 3, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![2, 1, 3, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 1, 3, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 1, 4, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![2, 1, 4, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 1, 4, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 1, 5, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![2, 1, 5, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 1, 5, 2]),
  ((12984470187485446632392646292142232763514928758784 / 211245187132427622687287084679245522596484375), ![2, 2, 0, 0]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 2, 0, 1]),
  ((60213290691375662673709805015933408408961732702751860719616 / 154592589910663746868171756742224543628599388673828125), ![2, 2, 0, 2]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 2, 0, 3]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 2, 0, 4]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 2, 0, 5]),
  ((-2599973248950169068556655490598873805424479204384673103872 / 30918517982132749373634351348444908725719877734765625), ![2, 2, 1, 0]),
  ((-54175701351088743665153532837057433346259603724911438074398900224 / 4525332705507686326866379941498738941240835271631126633984375), ![2, 2, 1, 1]),
  ((-12282743400951743067499566608571321483631652313761747605542118883328 / 22626663527538431634331899707493694706204176358155633169921875), ![2, 2, 1, 2]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 2, 1, 3]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 2, 1, 4]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 2, 1, 5]),
  ((60213290691375662673709805015933408408961732702751860719616 / 154592589910663746868171756742224543628599388673828125), ![2, 2, 2, 0]),
  ((-12282743400951743067499566608571321483631652313761747605542118883328 / 22626663527538431634331899707493694706204176358155633169921875), ![2, 2, 2, 1]),
  ((279140272523697045459133936580507726361974398097557687495587721641984 / 113133317637692158171659498537468473531020881790778165849609375), ![2, 2, 2, 2]),
  ((642340814746088474258002627423777808854644925748878591715142795264 / 17206588233869529759948212705318399016124848941563219140625), ![2, 2, 2, 3]),
  ((-67275265284176952593621399263400407708370636065051121713007296512 / 688263529354781190397928508212735960644993957662528765625), ![2, 2, 2, 4]),
  ((6572493729534688789973217380762317550168704111653074812111159296 / 27530541174191247615917140328509438425799758306501150625), ![2, 2, 2, 5]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 2, 3, 0]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 2, 3, 1]),
  ((642340814746088474258002627423777808854644925748878591715142795264 / 17206588233869529759948212705318399016124848941563219140625), ![2, 2, 3, 2]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 2, 4, 0]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 2, 4, 1]),
  ((-67275265284176952593621399263400407708370636065051121713007296512 / 688263529354781190397928508212735960644993957662528765625), ![2, 2, 4, 2]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 2, 5, 0]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 2, 5, 1]),
  ((6572493729534688789973217380762317550168704111653074812111159296 / 27530541174191247615917140328509438425799758306501150625), ![2, 2, 5, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![2, 3, 0, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 3, 0, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 3, 0, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![2, 3, 1, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![2, 3, 1, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 3, 1, 2]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![2, 3, 2, 0]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![2, 3, 2, 1]),
  ((642340814746088474258002627423777808854644925748878591715142795264 / 17206588233869529759948212705318399016124848941563219140625), ![2, 3, 2, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![2, 4, 0, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 4, 0, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 4, 0, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![2, 4, 1, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![2, 4, 1, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 4, 1, 2]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![2, 4, 2, 0]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![2, 4, 2, 1]),
  ((-67275265284176952593621399263400407708370636065051121713007296512 / 688263529354781190397928508212735960644993957662528765625), ![2, 4, 2, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![2, 5, 0, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 5, 0, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 5, 0, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![2, 5, 1, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![2, 5, 1, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 5, 1, 2]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![2, 5, 2, 0]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![2, 5, 2, 1]),
  ((6572493729534688789973217380762317550168704111653074812111159296 / 27530541174191247615917140328509438425799758306501150625), ![2, 5, 2, 2]),
  ((6798185149031195556556605986568769536 / 43902496396886752288701124196875), ![3, 0, 0, 0]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![3, 0, 0, 1]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![3, 0, 0, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![3, 0, 1, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![3, 0, 1, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 0, 1, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![3, 0, 2, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 0, 2, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![3, 0, 2, 2]),
  ((-2791572813057906179616186351747514570965516288 / 6425709114294376355506831473132943653125), ![3, 1, 0, 0]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![3, 1, 0, 1]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 1, 0, 2]),
  ((1146317524422615808529942119479331459828541348647010304 / 940487239000235722391919432652316615231022896875), ![3, 1, 1, 0]),
  ((-470718105811821037916619250471932229841344755329995865359122432 / 137652705870956238079585701642547192128998791532505753125), ![3, 1, 1, 1]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![3, 1, 1, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 1, 2, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![3, 1, 2, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![3, 1, 2, 2]),
  ((30963532264642283035742820597160837946554712064 / 32128545571471881777534157365664718265625), ![3, 2, 0, 0]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 2, 0, 1]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![3, 2, 0, 2]),
  ((-12714710319199642011520517421857705467470197760838336512 / 4702436195001178611959597163261583076155114484375), ![3, 2, 1, 0]),
  ((5221105173642227550997863763688678259496268397283432400311812096 / 688263529354781190397928508212735960644993957662528765625), ![3, 2, 1, 1]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![3, 2, 1, 2]),
  ((141028864216823082407976367152585950499089729753066766336 / 23512180975005893059797985816307915380775572421875), ![3, 2, 2, 0]),
  ((-57911388785906060179184034789513069003881315169868409618917490688 / 3441317646773905951989642541063679803224969788312643828125), ![3, 2, 2, 1]),
  ((642340814746088474258002627423777808854644925748878591715142795264 / 17206588233869529759948212705318399016124848941563219140625), ![3, 2, 2, 2]),
  ((-712004747094907747413622220987301888 / 1756099855875470091548044967875), ![4, 0, 0, 0]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![4, 0, 0, 1]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![4, 0, 0, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![4, 0, 1, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![4, 0, 1, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 0, 1, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![4, 0, 2, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 0, 2, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![4, 0, 2, 2]),
  ((292374075019355419618454740024098478677295104 / 257028364571775054220273258925317746125), ![4, 1, 0, 0]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![4, 1, 0, 1]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 1, 0, 2]),
  ((-120059030634565612889867519117433598984438904449400832 / 37619489560009428895676777306092664609240915875), ![4, 1, 1, 0]),
  ((49300441005097095525555651831727498858443861404090946243526656 / 5506108234838249523183428065701887685159951661300230125), ![4, 1, 1, 1]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![4, 1, 1, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 1, 2, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![4, 1, 2, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![4, 1, 2, 2]),
  ((-3242951092968309388618222623648937715183910912 / 1285141822858875271101366294626588730625), ![4, 2, 0, 0]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 2, 0, 1]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![4, 2, 0, 2]),
  ((1331669248004650469541718956007862527866046978820407296 / 188097447800047144478383886530463323046204579375), ![4, 2, 1, 0]),
  ((-546830012307743629597467519834040277193174424076293780556218368 / 27530541174191247615917140328509438425799758306501150625), ![4, 2, 1, 1]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![4, 2, 1, 2]),
  ((-14770592238737572357815394797072716734205042818220556288 / 940487239000235722391919432652316615231022896875), ![4, 2, 2, 0]),
  ((6065322262118740935052103505019113412732021631300340677087330304 / 137652705870956238079585701642547192128998791532505753125), ![4, 2, 2, 1]),
  ((-67275265284176952593621399263400407708370636065051121713007296512 / 688263529354781190397928508212735960644993957662528765625), ![4, 2, 2, 2]),
  ((69559692048971517013889558620667904 / 70243994235018803661921798715), ![5, 0, 0, 0]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![5, 0, 0, 1]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![5, 0, 0, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![5, 0, 1, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![5, 0, 1, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 0, 1, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![5, 0, 2, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 0, 2, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![5, 0, 2, 2]),
  ((-28563644701006955280770675015314433724383232 / 10281134582871002168810930357012709845), ![5, 1, 0, 0]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![5, 1, 0, 1]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 1, 0, 2]),
  ((11729232470307148689774908381079042614927578267385856 / 1504779582400377155827071092243706584369636635), ![5, 1, 1, 0]),
  ((-4816433469278435764682909021263659712813127021248617117646848 / 220244329393529980927337122628075507406398066452009205), ![5, 1, 1, 1]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![5, 1, 1, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 1, 2, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![5, 1, 2, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![5, 1, 2, 2]),
  ((316821875524212412196374250411410337348714496 / 51405672914355010844054651785063549225), ![5, 2, 0, 0]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 2, 0, 1]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![5, 2, 0, 2]),
  ((-130098153390459968075957437888683487168472075854675968 / 7523897912001885779135355461218532921848183175), ![5, 2, 1, 0]),
  ((53422856258276756114550527115079046862893428216361472957087744 / 1101221646967649904636685613140377537031990332260046025), ![5, 2, 1, 1]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![5, 2, 1, 2]),
  ((1443021063693217810156513417354672881830009111895343104 / 37619489560009428895676777306092664609240915875), ![5, 2, 2, 0]),
  ((-592554966033833005019362368387543437667648846303217110673784832 / 5506108234838249523183428065701887685159951661300230125), ![5, 2, 2, 1]),
  ((6572493729534688789973217380762317550168704111653074812111159296 / 27530541174191247615917140328509438425799758306501150625), ![5, 2, 2, 2])] (a := (100 / 287 : ℚ)) (b := (5 / 12 : ℚ))
    (by norm_num)
  have hL : (fun _ : Fin 4 => ((100 / 287 : ℚ) : ℝ)) = (fun j => (r2j16_lo j : ℝ)) := by
    funext j; fin_cases j <;> norm_num [r2j16_lo]
  have hH : (fun _ : Fin 4 => ((5 / 12 : ℚ) : ℝ)) = (fun j => (r2j16_hi j : ℝ)) := by
    funext j; fin_cases j <;> norm_num [r2j16_hi]
  rw [hL, hH] at h
  calc (∫ x in domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)), _)
      = (∫ x in domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)),
          listEvalN _ (fun j => x j - ((100 / 287 : ℚ) : ℝ))) := by
        apply setIntegral_congr_fun (Wu04I1.domain_isCompact _ _).measurableSet
        intro x _
        rw [show ((100 / 287 : ℚ) : ℝ) = (100 / 287 : ℝ) by norm_num]
        exact (main_eval x).symm
    _ = ((listMomentN _ (100 / 287) (5 / 12) : ℚ) : ℝ) := h
    _ = _ := main_moment_value

/-- The certificate list is the majorant evaluated after the shift. -/
theorem corner_eval (x : Fin 4 → ℝ) :
    listEvalN [
  ((4713531897800356998004981 / 10000000000000000000000), ![0, 0, 0, 0]),
  ((-2877813936371015535600216291747 / 694322500000000000000000000), ![0, 0, 0, 1]),
  ((94823515512003168267846320271 / 6943225000000000000000000), ![0, 0, 0, 2]),
  ((-1387623445141895189988108601 / 69432250000000000000000), ![0, 0, 0, 3]),
  ((118899377274903168305943 / 10848789062500000000), ![0, 0, 0, 4]),
  ((-809323802800954891936303084071 / 69432250000000000000000000), ![0, 0, 1, 0]),
  ((215917944315156567982990078192477851 / 2410418670031250000000000000000), ![0, 0, 1, 1]),
  ((-12135386011841869865361627131311191 / 48208373400625000000000000000), ![0, 0, 1, 2]),
  ((4574885513336962736652521819793 / 15065116687695312500000000), ![0, 0, 1, 3]),
  ((-307117091501074883734250769 / 2353924482452392578125), ![0, 0, 1, 4]),
  ((300159687932147496366676702972232907 / 2410418670031250000000000000000), ![0, 0, 2, 0]),
  ((-139027446969602147320878176151500531128959 / 167360791702277257812500000000000000), ![0, 0, 2, 1]),
  ((102872255906819254100131006357822984791 / 52300247406961643066406250000000), ![0, 0, 2, 2]),
  ((-31310437605393931872163603585174728 / 16343827314675513458251953125), ![0, 0, 2, 3]),
  ((406161125041805529439011704999424 / 653753092587020538330078125), ![0, 0, 2, 4]),
  ((-62824216566514857264856651526700047436917 / 83680395851138628906250000000000000), ![0, 0, 3, 0]),
  ((783996769272503233013344984323536807833872147 / 181566192651100627089874267578125000000), ![0, 0, 3, 1]),
  ((-960306654130131738856038844152453920533656 / 113478870406937891931171417236328125), ![0, 0, 3, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![0, 0, 3, 3]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![0, 0, 3, 4]),
  ((253734052276219552847611404152848341332572143 / 90783096325550313544937133789062500000), ![0, 0, 4, 0]),
  ((-10841110941673845129238595119675345427357171710752 / 787909329981211344703807663440704345703125), ![0, 0, 4, 1]),
  ((683326460222036985557589181451231383575041670144 / 31516373199248453788152306537628173828125), ![0, 0, 4, 2]),
  ((-15236667167022915876147434210340466994421497856 / 1260654927969938151526092261505126953125), ![0, 0, 4, 3]),
  ((88796756128368127246444736199291764471758848 / 50426197118797526061043690460205078125), ![0, 0, 4, 4]),
  ((-25933071476258924313070434061632625281795691084752 / 3939546649906056723519038317203521728515625), ![0, 0, 5, 0]),
  ((30101273322897957436409189267392972639255283798021584896 / 1094126351531759227766218992798616886138916015625), ![0, 0, 5, 1]),
  ((-1449450504524053716897157291086929880675689669456166912 / 43765054061270369110648759711944675445556640625), ![0, 0, 5, 2]),
  ((21172861118108567302683271139671109223866927507570688 / 1750602162450814764425950388477787017822265625), ![0, 0, 5, 3]),
  ((-58716677396371167405457088922309280673421594722304 / 70024086498032590577038015539111480712890625), ![0, 0, 5, 4]),
  ((1510405202593865521327140065708583473841251954688 / 157581865996242268940761532688140869140625), ![0, 0, 6, 0]),
  ((-1473708767507585798438191916742496681960643454768513024 / 43765054061270369110648759711944675445556640625), ![0, 0, 6, 1]),
  ((48932364762409719373292701855839438335750896040804352 / 1750602162450814764425950388477787017822265625), ![0, 0, 6, 2]),
  ((-352300064378227004432742533533855684040529568333824 / 70024086498032590577038015539111480712890625), ![0, 0, 6, 3]),
  ((-49758082411751129418122397746244860838922420224 / 6303274639849690757630461307525634765625), ![0, 0, 7, 0]),
  ((40300862763438276309082954306876852476508906457137152 / 1750602162450814764425950388477787017822265625), ![0, 0, 7, 1]),
  ((-704600128756454008865485067067711368081059136667648 / 70024086498032590577038015539111480712890625), ![0, 0, 7, 2]),
  ((710374049026945017971557889594334115774070784 / 252130985593987630305218452301025390625), ![0, 0, 8, 0]),
  ((-469733419170969339243656711378474245387372757778432 / 70024086498032590577038015539111480712890625), ![0, 0, 8, 1]),
  ((-2877813936371015535600216291747 / 694322500000000000000000000), ![0, 1, 0, 0]),
  ((722786838488758849749093174246429207 / 24104186700312500000000000000000), ![0, 1, 0, 1]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![0, 1, 0, 2]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![0, 1, 0, 3]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![0, 1, 0, 4]),
  ((215917944315156567982990078192477851 / 2410418670031250000000000000000), ![0, 1, 1, 0]),
  ((-95317339188475088448321790477226314614687 / 167360791702277257812500000000000000), ![0, 1, 1, 1]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![0, 1, 1, 2]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![0, 1, 1, 3]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![0, 1, 1, 4]),
  ((-139027446969602147320878176151500531128959 / 167360791702277257812500000000000000), ![0, 1, 2, 0]),
  ((842433674708732483702109803330264807985175647 / 181566192651100627089874267578125000000), ![0, 1, 2, 1]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![0, 1, 2, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![0, 1, 2, 3]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![0, 1, 2, 4]),
  ((783996769272503233013344984323536807833872147 / 181566192651100627089874267578125000000), ![0, 1, 3, 0]),
  ((-16688499932795353841213178046563429767145345170904 / 787909329981211344703807663440704345703125), ![0, 1, 3, 1]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![0, 1, 3, 2]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![0, 1, 3, 3]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![0, 1, 3, 4]),
  ((-10841110941673845129238595119675345427357171710752 / 787909329981211344703807663440704345703125), ![0, 1, 4, 0]),
  ((12956008088915316331972965761822151652881545849831632896 / 218825270306351845553243798559723377227783203125), ![0, 1, 4, 1]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![0, 1, 4, 2]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![0, 1, 4, 3]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![0, 1, 4, 4]),
  ((30101273322897957436409189267392972639255283798021584896 / 1094126351531759227766218992798616886138916015625), ![0, 1, 5, 0]),
  ((-31466929389096119628516043956770372864903759694518984535441408 / 303870617484563958568284234650967069170475006103515625), ![0, 1, 5, 1]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![0, 1, 5, 2]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![0, 1, 5, 3]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![0, 1, 5, 4]),
  ((-1473708767507585798438191916742496681960643454768513024 / 43765054061270369110648759711944675445556640625), ![0, 1, 6, 0]),
  ((1339919876481541959742501058873287123135799348253279651889152 / 12154824699382558342731369386038682766819000244140625), ![0, 1, 6, 1]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![0, 1, 6, 2]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![0, 1, 6, 3]),
  ((40300862763438276309082954306876852476508906457137152 / 1750602162450814764425950388477787017822265625), ![0, 1, 7, 0]),
  ((-31541062129583063718533542924304915210031173201158257770496 / 486192987975302333709254775441547310672760009765625), ![0, 1, 7, 1]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![0, 1, 7, 2]),
  ((-469733419170969339243656711378474245387372757778432 / 70024086498032590577038015539111480712890625), ![0, 1, 8, 0]),
  ((310610283959965133636189513085593337813909461335472603136 / 19447719519012093348370191017661892426910400390625), ![0, 1, 8, 1]),
  ((94823515512003168267846320271 / 6943225000000000000000000), ![0, 2, 0, 0]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![0, 2, 0, 1]),
  ((5235321616360594377261346688733 / 37662791719238281250000000), ![0, 2, 0, 2]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![0, 2, 0, 3]),
  ((-12135386011841869865361627131311191 / 48208373400625000000000000000), ![0, 2, 1, 0]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![0, 2, 1, 1]),
  ((-32163390832448952136009900903410738 / 16343827314675513458251953125), ![0, 2, 1, 2]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![0, 2, 1, 3]),
  ((102872255906819254100131006357822984791 / 52300247406961643066406250000000), ![0, 2, 2, 0]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![0, 2, 2, 1]),
  ((52688200801056614113765605268757739890688 / 4539154816277515677246856689453125), ![0, 2, 2, 2]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![0, 2, 2, 3]),
  ((-960306654130131738856038844152453920533656 / 113478870406937891931171417236328125), ![0, 2, 3, 0]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![0, 2, 3, 1]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![0, 2, 3, 2]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![0, 2, 3, 3]),
  ((683326460222036985557589181451231383575041670144 / 31516373199248453788152306537628173828125), ![0, 2, 4, 0]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![0, 2, 4, 1]),
  ((22616574809996693315744262167427736483752164538187776 / 350120432490162952885190077695557403564453125), ![0, 2, 4, 2]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![0, 2, 4, 3]),
  ((-1449450504524053716897157291086929880675689669456166912 / 43765054061270369110648759711944675445556640625), ![0, 2, 5, 0]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![0, 2, 5, 1]),
  ((-29631756546915784618764434534060886685341986769115281358848 / 486192987975302333709254775441547310672760009765625), ![0, 2, 5, 2]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![0, 2, 5, 3]),
  ((48932364762409719373292701855839438335750896040804352 / 1750602162450814764425950388477787017822265625), ![0, 2, 6, 0]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![0, 2, 6, 1]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![0, 2, 6, 2]),
  ((-704600128756454008865485067067711368081059136667648 / 70024086498032590577038015539111480712890625), ![0, 2, 7, 0]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![0, 2, 7, 1]),
  ((-1387623445141895189988108601 / 69432250000000000000000), ![0, 3, 0, 0]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![0, 3, 0, 1]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![0, 3, 0, 2]),
  ((4574885513336962736652521819793 / 15065116687695312500000000), ![0, 3, 1, 0]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![0, 3, 1, 1]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![0, 3, 1, 2]),
  ((-31310437605393931872163603585174728 / 16343827314675513458251953125), ![0, 3, 2, 0]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![0, 3, 2, 1]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![0, 3, 2, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![0, 3, 3, 0]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![0, 3, 3, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![0, 3, 3, 2]),
  ((-15236667167022915876147434210340466994421497856 / 1260654927969938151526092261505126953125), ![0, 3, 4, 0]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![0, 3, 4, 1]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![0, 3, 4, 2]),
  ((21172861118108567302683271139671109223866927507570688 / 1750602162450814764425950388477787017822265625), ![0, 3, 5, 0]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![0, 3, 5, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![0, 3, 5, 2]),
  ((-352300064378227004432742533533855684040529568333824 / 70024086498032590577038015539111480712890625), ![0, 3, 6, 0]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![0, 3, 6, 1]),
  ((118899377274903168305943 / 10848789062500000000), ![0, 4, 0, 0]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![0, 4, 0, 1]),
  ((-307117091501074883734250769 / 2353924482452392578125), ![0, 4, 1, 0]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![0, 4, 1, 1]),
  ((406161125041805529439011704999424 / 653753092587020538330078125), ![0, 4, 2, 0]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![0, 4, 2, 1]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![0, 4, 3, 0]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![0, 4, 3, 1]),
  ((88796756128368127246444736199291764471758848 / 50426197118797526061043690460205078125), ![0, 4, 4, 0]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![0, 4, 4, 1]),
  ((-58716677396371167405457088922309280673421594722304 / 70024086498032590577038015539111480712890625), ![0, 4, 5, 0]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![0, 4, 5, 1]),
  ((-2877813936371015535600216291747 / 694322500000000000000000000), ![1, 0, 0, 0]),
  ((722786838488758849749093174246429207 / 24104186700312500000000000000000), ![1, 0, 0, 1]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![1, 0, 0, 2]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![1, 0, 0, 3]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![1, 0, 0, 4]),
  ((215917944315156567982990078192477851 / 2410418670031250000000000000000), ![1, 0, 1, 0]),
  ((-95317339188475088448321790477226314614687 / 167360791702277257812500000000000000), ![1, 0, 1, 1]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![1, 0, 1, 2]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![1, 0, 1, 3]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![1, 0, 1, 4]),
  ((-139027446969602147320878176151500531128959 / 167360791702277257812500000000000000), ![1, 0, 2, 0]),
  ((842433674708732483702109803330264807985175647 / 181566192651100627089874267578125000000), ![1, 0, 2, 1]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![1, 0, 2, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![1, 0, 2, 3]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![1, 0, 2, 4]),
  ((783996769272503233013344984323536807833872147 / 181566192651100627089874267578125000000), ![1, 0, 3, 0]),
  ((-16688499932795353841213178046563429767145345170904 / 787909329981211344703807663440704345703125), ![1, 0, 3, 1]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![1, 0, 3, 2]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![1, 0, 3, 3]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![1, 0, 3, 4]),
  ((-10841110941673845129238595119675345427357171710752 / 787909329981211344703807663440704345703125), ![1, 0, 4, 0]),
  ((12956008088915316331972965761822151652881545849831632896 / 218825270306351845553243798559723377227783203125), ![1, 0, 4, 1]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![1, 0, 4, 2]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![1, 0, 4, 3]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![1, 0, 4, 4]),
  ((30101273322897957436409189267392972639255283798021584896 / 1094126351531759227766218992798616886138916015625), ![1, 0, 5, 0]),
  ((-31466929389096119628516043956770372864903759694518984535441408 / 303870617484563958568284234650967069170475006103515625), ![1, 0, 5, 1]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![1, 0, 5, 2]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![1, 0, 5, 3]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![1, 0, 5, 4]),
  ((-1473708767507585798438191916742496681960643454768513024 / 43765054061270369110648759711944675445556640625), ![1, 0, 6, 0]),
  ((1339919876481541959742501058873287123135799348253279651889152 / 12154824699382558342731369386038682766819000244140625), ![1, 0, 6, 1]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![1, 0, 6, 2]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![1, 0, 6, 3]),
  ((40300862763438276309082954306876852476508906457137152 / 1750602162450814764425950388477787017822265625), ![1, 0, 7, 0]),
  ((-31541062129583063718533542924304915210031173201158257770496 / 486192987975302333709254775441547310672760009765625), ![1, 0, 7, 1]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![1, 0, 7, 2]),
  ((-469733419170969339243656711378474245387372757778432 / 70024086498032590577038015539111480712890625), ![1, 0, 8, 0]),
  ((310610283959965133636189513085593337813909461335472603136 / 19447719519012093348370191017661892426910400390625), ![1, 0, 8, 1]),
  ((722786838488758849749093174246429207 / 24104186700312500000000000000000), ![1, 1, 0, 0]),
  ((-297358689175994887787025816154593015472059 / 1673607917022772578125000000000000000), ![1, 1, 0, 1]),
  ((46472447451129100796362700549383174629 / 130750618517404107666015625000000), ![1, 1, 0, 2]),
  ((-22052368005609617914929031679357439 / 81719136573377567291259765625), ![1, 1, 0, 3]),
  ((203080562520902764719505852499712 / 3268765462935102691650390625), ![1, 1, 0, 4]),
  ((-95317339188475088448321790477226314614687 / 167360791702277257812500000000000000), ![1, 1, 1, 0]),
  ((1100568601871825164403570132547857602115926467 / 363132385302201254179748535156250000000), ![1, 1, 1, 1]),
  ((-608567215511584033977370130559161424319698 / 113478870406937891931171417236328125), ![1, 1, 1, 2]),
  ((16274125085424382745294501567178523245312 / 4539154816277515677246856689453125), ![1, 1, 1, 3]),
  ((-134286615805821911365243805953729560576 / 181566192651100627089874267578125), ![1, 1, 1, 4]),
  ((842433674708732483702109803330264807985175647 / 181566192651100627089874267578125000000), ![1, 1, 2, 0]),
  ((-17538986965741293429275365410480008276088801970404 / 787909329981211344703807663440704345703125), ![1, 1, 2, 1]),
  ((1083064429579857531146561296741717806026255359488 / 31516373199248453788152306537628173828125), ![1, 1, 2, 2]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![1, 1, 2, 3]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![1, 1, 2, 4]),
  ((-16688499932795353841213178046563429767145345170904 / 787909329981211344703807663440704345703125), ![1, 1, 3, 0]),
  ((20069915067447354819466155226493728504046930870119636992 / 218825270306351845553243798559723377227783203125), ![1, 1, 3, 1]),
  ((-1059066253957163034816993843089915263634541701888999424 / 8753010812254073822129751942388935089111328125), ![1, 1, 3, 2]),
  ((20150431381719138154541477153438426238254453228568576 / 350120432490162952885190077695557403564453125), ![1, 1, 3, 3]),
  ((-117433354792742334810914177844618561346843189444608 / 14004817299606518115407603107822296142578125), ![1, 1, 3, 4]),
  ((12956008088915316331972965761822151652881545849831632896 / 218825270306351845553243798559723377227783203125), ![1, 1, 4, 0]),
  ((-14042869244798514097369006002172825487647996078519564217745408 / 60774123496912791713656846930193413834095001220703125), ![1, 1, 4, 1]),
  ((612847690304204369315324060816369249530819421073473877835776 / 2430964939876511668546273877207736553363800048828125), ![1, 1, 4, 2]),
  ((-9108314839642023526059650119774031368418946256336872013824 / 97238597595060466741850955088309462134552001953125), ![1, 1, 4, 3]),
  ((38826285494995641704523689135699167226738682666934075392 / 3889543903802418669674038203532378485382080078125), ![1, 1, 4, 4]),
  ((-31466929389096119628516043956770372864903759694518984535441408 / 303870617484563958568284234650967069170475006103515625), ![1, 1, 5, 0]),
  ((30613446226165503421535611292935002436447153451049524441940737654784 / 84393682723370463649211012205378433153646852970123291015625), ![1, 1, 5, 1]),
  ((-1045250569779687839762471081158090917799864428228325453474717237248 / 3375747308934818545968440488215137326145874118804931640625), ![1, 1, 5, 2]),
  ((10875288420991448831289938369386206000925999793392464166442237952 / 135029892357392741838737619528605493045834964752197265625), ![1, 1, 5, 3]),
  ((-25673803630994878085832880393602802930346500436144823484809216 / 5401195694295709673549504781144219721833398590087890625), ![1, 1, 5, 4]),
  ((1339919876481541959742501058873287123135799348253279651889152 / 12154824699382558342731369386038682766819000244140625), ![1, 1, 6, 0]),
  ((-1161628739763707004715902729149892359979792839871740488301250871296 / 3375747308934818545968440488215137326145874118804931640625), ![1, 1, 6, 1]),
  ((27865534789818310691474046970590362682367383155882702620179038208 / 135029892357392741838737619528605493045834964752197265625), ![1, 1, 6, 2]),
  ((-154042821785969268514997282361616817582079002616868940908855296 / 5401195694295709673549504781144219721833398590087890625), ![1, 1, 6, 3]),
  ((-31541062129583063718533542924304915210031173201158257770496 / 486192987975302333709254775441547310672760009765625), ![1, 1, 7, 0]),
  ((24091419884334435090239566089601354777217165496440975781588369408 / 135029892357392741838737619528605493045834964752197265625), ![1, 1, 7, 1]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![1, 1, 7, 2]),
  ((310610283959965133636189513085593337813909461335472603136 / 19447719519012093348370191017661892426910400390625), ![1, 1, 8, 0]),
  ((-205390429047959024686663043148822423442772003489158587878473728 / 5401195694295709673549504781144219721833398590087890625), ![1, 1, 8, 1]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![1, 2, 0, 0]),
  ((46472447451129100796362700549383174629 / 130750618517404107666015625000000), ![1, 2, 0, 1]),
  ((-39839969875944134510626576767534828 / 81719136573377567291259765625), ![1, 2, 0, 2]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![1, 2, 0, 3]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![1, 2, 1, 0]),
  ((-608567215511584033977370130559161424319698 / 113478870406937891931171417236328125), ![1, 2, 1, 1]),
  ((29728182093430375293449821088912420788224 / 4539154816277515677246856689453125), ![1, 2, 1, 2]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![1, 2, 1, 3]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![1, 2, 2, 0]),
  ((1083064429579857531146561296741717806026255359488 / 31516373199248453788152306537628173828125), ![1, 2, 2, 1]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![1, 2, 2, 2]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![1, 2, 2, 3]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![1, 2, 3, 0]),
  ((-1059066253957163034816993843089915263634541701888999424 / 8753010812254073822129751942388935089111328125), ![1, 2, 3, 1]),
  ((37834719335160721147880169292887542231011195147517952 / 350120432490162952885190077695557403564453125), ![1, 2, 3, 2]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![1, 2, 3, 3]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![1, 2, 4, 0]),
  ((612847690304204369315324060816369249530819421073473877835776 / 2430964939876511668546273877207736553363800048828125), ![1, 2, 4, 1]),
  ((-17401263474453208654501790647082861026230457208642205646848 / 97238597595060466741850955088309462134552001953125), ![1, 2, 4, 2]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![1, 2, 4, 3]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![1, 2, 5, 0]),
  ((-1045250569779687839762471081158090917799864428228325453474717237248 / 3375747308934818545968440488215137326145874118804931640625), ![1, 2, 5, 1]),
  ((21211417569770915433832093755773982301116254206864681641657237504 / 135029892357392741838737619528605493045834964752197265625), ![1, 2, 5, 2]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![1, 2, 5, 3]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![1, 2, 6, 0]),
  ((27865534789818310691474046970590362682367383155882702620179038208 / 135029892357392741838737619528605493045834964752197265625), ![1, 2, 6, 1]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![1, 2, 6, 2]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![1, 2, 7, 0]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![1, 2, 7, 1]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![1, 3, 0, 0]),
  ((-22052368005609617914929031679357439 / 81719136573377567291259765625), ![1, 3, 0, 1]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![1, 3, 0, 2]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![1, 3, 1, 0]),
  ((16274125085424382745294501567178523245312 / 4539154816277515677246856689453125), ![1, 3, 1, 1]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![1, 3, 1, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![1, 3, 2, 0]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![1, 3, 2, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![1, 3, 2, 2]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![1, 3, 3, 0]),
  ((20150431381719138154541477153438426238254453228568576 / 350120432490162952885190077695557403564453125), ![1, 3, 3, 1]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![1, 3, 3, 2]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![1, 3, 4, 0]),
  ((-9108314839642023526059650119774031368418946256336872013824 / 97238597595060466741850955088309462134552001953125), ![1, 3, 4, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![1, 3, 4, 2]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![1, 3, 5, 0]),
  ((10875288420991448831289938369386206000925999793392464166442237952 / 135029892357392741838737619528605493045834964752197265625), ![1, 3, 5, 1]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![1, 3, 5, 2]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![1, 3, 6, 0]),
  ((-154042821785969268514997282361616817582079002616868940908855296 / 5401195694295709673549504781144219721833398590087890625), ![1, 3, 6, 1]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![1, 4, 0, 0]),
  ((203080562520902764719505852499712 / 3268765462935102691650390625), ![1, 4, 0, 1]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![1, 4, 1, 0]),
  ((-134286615805821911365243805953729560576 / 181566192651100627089874267578125), ![1, 4, 1, 1]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![1, 4, 2, 0]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![1, 4, 2, 1]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![1, 4, 3, 0]),
  ((-117433354792742334810914177844618561346843189444608 / 14004817299606518115407603107822296142578125), ![1, 4, 3, 1]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![1, 4, 4, 0]),
  ((38826285494995641704523689135699167226738682666934075392 / 3889543903802418669674038203532378485382080078125), ![1, 4, 4, 1]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![1, 4, 5, 0]),
  ((-25673803630994878085832880393602802930346500436144823484809216 / 5401195694295709673549504781144219721833398590087890625), ![1, 4, 5, 1]),
  ((94823515512003168267846320271 / 6943225000000000000000000), ![2, 0, 0, 0]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![2, 0, 0, 1]),
  ((5235321616360594377261346688733 / 37662791719238281250000000), ![2, 0, 0, 2]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![2, 0, 0, 3]),
  ((-12135386011841869865361627131311191 / 48208373400625000000000000000), ![2, 0, 1, 0]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![2, 0, 1, 1]),
  ((-32163390832448952136009900903410738 / 16343827314675513458251953125), ![2, 0, 1, 2]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![2, 0, 1, 3]),
  ((102872255906819254100131006357822984791 / 52300247406961643066406250000000), ![2, 0, 2, 0]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![2, 0, 2, 1]),
  ((52688200801056614113765605268757739890688 / 4539154816277515677246856689453125), ![2, 0, 2, 2]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![2, 0, 2, 3]),
  ((-960306654130131738856038844152453920533656 / 113478870406937891931171417236328125), ![2, 0, 3, 0]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![2, 0, 3, 1]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![2, 0, 3, 2]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![2, 0, 3, 3]),
  ((683326460222036985557589181451231383575041670144 / 31516373199248453788152306537628173828125), ![2, 0, 4, 0]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![2, 0, 4, 1]),
  ((22616574809996693315744262167427736483752164538187776 / 350120432490162952885190077695557403564453125), ![2, 0, 4, 2]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![2, 0, 4, 3]),
  ((-1449450504524053716897157291086929880675689669456166912 / 43765054061270369110648759711944675445556640625), ![2, 0, 5, 0]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![2, 0, 5, 1]),
  ((-29631756546915784618764434534060886685341986769115281358848 / 486192987975302333709254775441547310672760009765625), ![2, 0, 5, 2]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![2, 0, 5, 3]),
  ((48932364762409719373292701855839438335750896040804352 / 1750602162450814764425950388477787017822265625), ![2, 0, 6, 0]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![2, 0, 6, 1]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![2, 0, 6, 2]),
  ((-704600128756454008865485067067711368081059136667648 / 70024086498032590577038015539111480712890625), ![2, 0, 7, 0]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![2, 0, 7, 1]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![2, 1, 0, 0]),
  ((46472447451129100796362700549383174629 / 130750618517404107666015625000000), ![2, 1, 0, 1]),
  ((-39839969875944134510626576767534828 / 81719136573377567291259765625), ![2, 1, 0, 2]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![2, 1, 0, 3]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![2, 1, 1, 0]),
  ((-608567215511584033977370130559161424319698 / 113478870406937891931171417236328125), ![2, 1, 1, 1]),
  ((29728182093430375293449821088912420788224 / 4539154816277515677246856689453125), ![2, 1, 1, 2]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![2, 1, 1, 3]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![2, 1, 2, 0]),
  ((1083064429579857531146561296741717806026255359488 / 31516373199248453788152306537628173828125), ![2, 1, 2, 1]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![2, 1, 2, 2]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![2, 1, 2, 3]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![2, 1, 3, 0]),
  ((-1059066253957163034816993843089915263634541701888999424 / 8753010812254073822129751942388935089111328125), ![2, 1, 3, 1]),
  ((37834719335160721147880169292887542231011195147517952 / 350120432490162952885190077695557403564453125), ![2, 1, 3, 2]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![2, 1, 3, 3]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![2, 1, 4, 0]),
  ((612847690304204369315324060816369249530819421073473877835776 / 2430964939876511668546273877207736553363800048828125), ![2, 1, 4, 1]),
  ((-17401263474453208654501790647082861026230457208642205646848 / 97238597595060466741850955088309462134552001953125), ![2, 1, 4, 2]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![2, 1, 4, 3]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![2, 1, 5, 0]),
  ((-1045250569779687839762471081158090917799864428228325453474717237248 / 3375747308934818545968440488215137326145874118804931640625), ![2, 1, 5, 1]),
  ((21211417569770915433832093755773982301116254206864681641657237504 / 135029892357392741838737619528605493045834964752197265625), ![2, 1, 5, 2]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![2, 1, 5, 3]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![2, 1, 6, 0]),
  ((27865534789818310691474046970590362682367383155882702620179038208 / 135029892357392741838737619528605493045834964752197265625), ![2, 1, 6, 1]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![2, 1, 6, 2]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![2, 1, 7, 0]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![2, 1, 7, 1]),
  ((5235321616360594377261346688733 / 37662791719238281250000000), ![2, 2, 0, 0]),
  ((-39839969875944134510626576767534828 / 81719136573377567291259765625), ![2, 2, 0, 1]),
  ((1218483375125416588317035114998272 / 3268765462935102691650390625), ![2, 2, 0, 2]),
  ((-32163390832448952136009900903410738 / 16343827314675513458251953125), ![2, 2, 1, 0]),
  ((29728182093430375293449821088912420788224 / 4539154816277515677246856689453125), ![2, 2, 1, 1]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![2, 2, 1, 2]),
  ((52688200801056614113765605268757739890688 / 4539154816277515677246856689453125), ![2, 2, 2, 0]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![2, 2, 2, 1]),
  ((1065561073540417526957336834391501173661106176 / 50426197118797526061043690460205078125), ![2, 2, 2, 2]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![2, 2, 3, 0]),
  ((37834719335160721147880169292887542231011195147517952 / 350120432490162952885190077695557403564453125), ![2, 2, 3, 1]),
  ((-704600128756454008865485067067711368081059136667648 / 14004817299606518115407603107822296142578125), ![2, 2, 3, 2]),
  ((22616574809996693315744262167427736483752164538187776 / 350120432490162952885190077695557403564453125), ![2, 2, 4, 0]),
  ((-17401263474453208654501790647082861026230457208642205646848 / 97238597595060466741850955088309462134552001953125), ![2, 2, 4, 1]),
  ((232957712969973850227142134814195003360432096001604452352 / 3889543903802418669674038203532378485382080078125), ![2, 2, 4, 2]),
  ((-29631756546915784618764434534060886685341986769115281358848 / 486192987975302333709254775441547310672760009765625), ![2, 2, 5, 0]),
  ((21211417569770915433832093755773982301116254206864681641657237504 / 135029892357392741838737619528605493045834964752197265625), ![2, 2, 5, 1]),
  ((-154042821785969268514997282361616817582079002616868940908855296 / 5401195694295709673549504781144219721833398590087890625), ![2, 2, 5, 2]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![2, 2, 6, 0]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![2, 2, 6, 1]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![2, 3, 0, 0]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![2, 3, 0, 1]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![2, 3, 1, 0]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![2, 3, 1, 1]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![2, 3, 2, 0]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![2, 3, 2, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![2, 3, 3, 0]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![2, 3, 3, 1]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![2, 3, 4, 0]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![2, 3, 4, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![2, 3, 5, 0]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![2, 3, 5, 1]),
  ((-1387623445141895189988108601 / 69432250000000000000000), ![3, 0, 0, 0]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![3, 0, 0, 1]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![3, 0, 0, 2]),
  ((4574885513336962736652521819793 / 15065116687695312500000000), ![3, 0, 1, 0]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![3, 0, 1, 1]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![3, 0, 1, 2]),
  ((-31310437605393931872163603585174728 / 16343827314675513458251953125), ![3, 0, 2, 0]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![3, 0, 2, 1]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![3, 0, 2, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![3, 0, 3, 0]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![3, 0, 3, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![3, 0, 3, 2]),
  ((-15236667167022915876147434210340466994421497856 / 1260654927969938151526092261505126953125), ![3, 0, 4, 0]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![3, 0, 4, 1]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![3, 0, 4, 2]),
  ((21172861118108567302683271139671109223866927507570688 / 1750602162450814764425950388477787017822265625), ![3, 0, 5, 0]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![3, 0, 5, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![3, 0, 5, 2]),
  ((-352300064378227004432742533533855684040529568333824 / 70024086498032590577038015539111480712890625), ![3, 0, 6, 0]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![3, 0, 6, 1]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![3, 1, 0, 0]),
  ((-22052368005609617914929031679357439 / 81719136573377567291259765625), ![3, 1, 0, 1]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![3, 1, 0, 2]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![3, 1, 1, 0]),
  ((16274125085424382745294501567178523245312 / 4539154816277515677246856689453125), ![3, 1, 1, 1]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![3, 1, 1, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![3, 1, 2, 0]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![3, 1, 2, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![3, 1, 2, 2]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![3, 1, 3, 0]),
  ((20150431381719138154541477153438426238254453228568576 / 350120432490162952885190077695557403564453125), ![3, 1, 3, 1]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![3, 1, 3, 2]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![3, 1, 4, 0]),
  ((-9108314839642023526059650119774031368418946256336872013824 / 97238597595060466741850955088309462134552001953125), ![3, 1, 4, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![3, 1, 4, 2]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![3, 1, 5, 0]),
  ((10875288420991448831289938369386206000925999793392464166442237952 / 135029892357392741838737619528605493045834964752197265625), ![3, 1, 5, 1]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![3, 1, 5, 2]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![3, 1, 6, 0]),
  ((-154042821785969268514997282361616817582079002616868940908855296 / 5401195694295709673549504781144219721833398590087890625), ![3, 1, 6, 1]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![3, 2, 0, 0]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![3, 2, 0, 1]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![3, 2, 1, 0]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![3, 2, 1, 1]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![3, 2, 2, 0]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![3, 2, 2, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![3, 2, 3, 0]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![3, 2, 3, 1]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![3, 2, 4, 0]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![3, 2, 4, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![3, 2, 5, 0]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![3, 2, 5, 1]),
  ((118899377274903168305943 / 10848789062500000000), ![4, 0, 0, 0]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![4, 0, 0, 1]),
  ((-307117091501074883734250769 / 2353924482452392578125), ![4, 0, 1, 0]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![4, 0, 1, 1]),
  ((406161125041805529439011704999424 / 653753092587020538330078125), ![4, 0, 2, 0]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![4, 0, 2, 1]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![4, 0, 3, 0]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![4, 0, 3, 1]),
  ((88796756128368127246444736199291764471758848 / 50426197118797526061043690460205078125), ![4, 0, 4, 0]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![4, 0, 4, 1]),
  ((-58716677396371167405457088922309280673421594722304 / 70024086498032590577038015539111480712890625), ![4, 0, 5, 0]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![4, 0, 5, 1]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![4, 1, 0, 0]),
  ((203080562520902764719505852499712 / 3268765462935102691650390625), ![4, 1, 0, 1]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![4, 1, 1, 0]),
  ((-134286615805821911365243805953729560576 / 181566192651100627089874267578125), ![4, 1, 1, 1]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![4, 1, 2, 0]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![4, 1, 2, 1]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![4, 1, 3, 0]),
  ((-117433354792742334810914177844618561346843189444608 / 14004817299606518115407603107822296142578125), ![4, 1, 3, 1]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![4, 1, 4, 0]),
  ((38826285494995641704523689135699167226738682666934075392 / 3889543903802418669674038203532378485382080078125), ![4, 1, 4, 1]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![4, 1, 5, 0]),
  ((-25673803630994878085832880393602802930346500436144823484809216 / 5401195694295709673549504781144219721833398590087890625), ![4, 1, 5, 1])] (fun j => x j - (100 / 287 : ℝ)) = ((221 / 100 : ℝ) - ∑ j, x j - x 2) ^ 3 *
        (reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) * reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1) * reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 2) ^ 5 * reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 3)) := by
  norm_num [listEvalN, reciprocalUpper, sum_range_succ, Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

/-- Exact ordered chamber moment of the corner certificate list. -/
theorem corner_moment_value :
    ((listMomentN [
  ((4713531897800356998004981 / 10000000000000000000000), ![0, 0, 0, 0]),
  ((-2877813936371015535600216291747 / 694322500000000000000000000), ![0, 0, 0, 1]),
  ((94823515512003168267846320271 / 6943225000000000000000000), ![0, 0, 0, 2]),
  ((-1387623445141895189988108601 / 69432250000000000000000), ![0, 0, 0, 3]),
  ((118899377274903168305943 / 10848789062500000000), ![0, 0, 0, 4]),
  ((-809323802800954891936303084071 / 69432250000000000000000000), ![0, 0, 1, 0]),
  ((215917944315156567982990078192477851 / 2410418670031250000000000000000), ![0, 0, 1, 1]),
  ((-12135386011841869865361627131311191 / 48208373400625000000000000000), ![0, 0, 1, 2]),
  ((4574885513336962736652521819793 / 15065116687695312500000000), ![0, 0, 1, 3]),
  ((-307117091501074883734250769 / 2353924482452392578125), ![0, 0, 1, 4]),
  ((300159687932147496366676702972232907 / 2410418670031250000000000000000), ![0, 0, 2, 0]),
  ((-139027446969602147320878176151500531128959 / 167360791702277257812500000000000000), ![0, 0, 2, 1]),
  ((102872255906819254100131006357822984791 / 52300247406961643066406250000000), ![0, 0, 2, 2]),
  ((-31310437605393931872163603585174728 / 16343827314675513458251953125), ![0, 0, 2, 3]),
  ((406161125041805529439011704999424 / 653753092587020538330078125), ![0, 0, 2, 4]),
  ((-62824216566514857264856651526700047436917 / 83680395851138628906250000000000000), ![0, 0, 3, 0]),
  ((783996769272503233013344984323536807833872147 / 181566192651100627089874267578125000000), ![0, 0, 3, 1]),
  ((-960306654130131738856038844152453920533656 / 113478870406937891931171417236328125), ![0, 0, 3, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![0, 0, 3, 3]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![0, 0, 3, 4]),
  ((253734052276219552847611404152848341332572143 / 90783096325550313544937133789062500000), ![0, 0, 4, 0]),
  ((-10841110941673845129238595119675345427357171710752 / 787909329981211344703807663440704345703125), ![0, 0, 4, 1]),
  ((683326460222036985557589181451231383575041670144 / 31516373199248453788152306537628173828125), ![0, 0, 4, 2]),
  ((-15236667167022915876147434210340466994421497856 / 1260654927969938151526092261505126953125), ![0, 0, 4, 3]),
  ((88796756128368127246444736199291764471758848 / 50426197118797526061043690460205078125), ![0, 0, 4, 4]),
  ((-25933071476258924313070434061632625281795691084752 / 3939546649906056723519038317203521728515625), ![0, 0, 5, 0]),
  ((30101273322897957436409189267392972639255283798021584896 / 1094126351531759227766218992798616886138916015625), ![0, 0, 5, 1]),
  ((-1449450504524053716897157291086929880675689669456166912 / 43765054061270369110648759711944675445556640625), ![0, 0, 5, 2]),
  ((21172861118108567302683271139671109223866927507570688 / 1750602162450814764425950388477787017822265625), ![0, 0, 5, 3]),
  ((-58716677396371167405457088922309280673421594722304 / 70024086498032590577038015539111480712890625), ![0, 0, 5, 4]),
  ((1510405202593865521327140065708583473841251954688 / 157581865996242268940761532688140869140625), ![0, 0, 6, 0]),
  ((-1473708767507585798438191916742496681960643454768513024 / 43765054061270369110648759711944675445556640625), ![0, 0, 6, 1]),
  ((48932364762409719373292701855839438335750896040804352 / 1750602162450814764425950388477787017822265625), ![0, 0, 6, 2]),
  ((-352300064378227004432742533533855684040529568333824 / 70024086498032590577038015539111480712890625), ![0, 0, 6, 3]),
  ((-49758082411751129418122397746244860838922420224 / 6303274639849690757630461307525634765625), ![0, 0, 7, 0]),
  ((40300862763438276309082954306876852476508906457137152 / 1750602162450814764425950388477787017822265625), ![0, 0, 7, 1]),
  ((-704600128756454008865485067067711368081059136667648 / 70024086498032590577038015539111480712890625), ![0, 0, 7, 2]),
  ((710374049026945017971557889594334115774070784 / 252130985593987630305218452301025390625), ![0, 0, 8, 0]),
  ((-469733419170969339243656711378474245387372757778432 / 70024086498032590577038015539111480712890625), ![0, 0, 8, 1]),
  ((-2877813936371015535600216291747 / 694322500000000000000000000), ![0, 1, 0, 0]),
  ((722786838488758849749093174246429207 / 24104186700312500000000000000000), ![0, 1, 0, 1]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![0, 1, 0, 2]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![0, 1, 0, 3]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![0, 1, 0, 4]),
  ((215917944315156567982990078192477851 / 2410418670031250000000000000000), ![0, 1, 1, 0]),
  ((-95317339188475088448321790477226314614687 / 167360791702277257812500000000000000), ![0, 1, 1, 1]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![0, 1, 1, 2]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![0, 1, 1, 3]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![0, 1, 1, 4]),
  ((-139027446969602147320878176151500531128959 / 167360791702277257812500000000000000), ![0, 1, 2, 0]),
  ((842433674708732483702109803330264807985175647 / 181566192651100627089874267578125000000), ![0, 1, 2, 1]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![0, 1, 2, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![0, 1, 2, 3]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![0, 1, 2, 4]),
  ((783996769272503233013344984323536807833872147 / 181566192651100627089874267578125000000), ![0, 1, 3, 0]),
  ((-16688499932795353841213178046563429767145345170904 / 787909329981211344703807663440704345703125), ![0, 1, 3, 1]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![0, 1, 3, 2]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![0, 1, 3, 3]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![0, 1, 3, 4]),
  ((-10841110941673845129238595119675345427357171710752 / 787909329981211344703807663440704345703125), ![0, 1, 4, 0]),
  ((12956008088915316331972965761822151652881545849831632896 / 218825270306351845553243798559723377227783203125), ![0, 1, 4, 1]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![0, 1, 4, 2]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![0, 1, 4, 3]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![0, 1, 4, 4]),
  ((30101273322897957436409189267392972639255283798021584896 / 1094126351531759227766218992798616886138916015625), ![0, 1, 5, 0]),
  ((-31466929389096119628516043956770372864903759694518984535441408 / 303870617484563958568284234650967069170475006103515625), ![0, 1, 5, 1]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![0, 1, 5, 2]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![0, 1, 5, 3]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![0, 1, 5, 4]),
  ((-1473708767507585798438191916742496681960643454768513024 / 43765054061270369110648759711944675445556640625), ![0, 1, 6, 0]),
  ((1339919876481541959742501058873287123135799348253279651889152 / 12154824699382558342731369386038682766819000244140625), ![0, 1, 6, 1]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![0, 1, 6, 2]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![0, 1, 6, 3]),
  ((40300862763438276309082954306876852476508906457137152 / 1750602162450814764425950388477787017822265625), ![0, 1, 7, 0]),
  ((-31541062129583063718533542924304915210031173201158257770496 / 486192987975302333709254775441547310672760009765625), ![0, 1, 7, 1]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![0, 1, 7, 2]),
  ((-469733419170969339243656711378474245387372757778432 / 70024086498032590577038015539111480712890625), ![0, 1, 8, 0]),
  ((310610283959965133636189513085593337813909461335472603136 / 19447719519012093348370191017661892426910400390625), ![0, 1, 8, 1]),
  ((94823515512003168267846320271 / 6943225000000000000000000), ![0, 2, 0, 0]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![0, 2, 0, 1]),
  ((5235321616360594377261346688733 / 37662791719238281250000000), ![0, 2, 0, 2]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![0, 2, 0, 3]),
  ((-12135386011841869865361627131311191 / 48208373400625000000000000000), ![0, 2, 1, 0]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![0, 2, 1, 1]),
  ((-32163390832448952136009900903410738 / 16343827314675513458251953125), ![0, 2, 1, 2]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![0, 2, 1, 3]),
  ((102872255906819254100131006357822984791 / 52300247406961643066406250000000), ![0, 2, 2, 0]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![0, 2, 2, 1]),
  ((52688200801056614113765605268757739890688 / 4539154816277515677246856689453125), ![0, 2, 2, 2]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![0, 2, 2, 3]),
  ((-960306654130131738856038844152453920533656 / 113478870406937891931171417236328125), ![0, 2, 3, 0]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![0, 2, 3, 1]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![0, 2, 3, 2]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![0, 2, 3, 3]),
  ((683326460222036985557589181451231383575041670144 / 31516373199248453788152306537628173828125), ![0, 2, 4, 0]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![0, 2, 4, 1]),
  ((22616574809996693315744262167427736483752164538187776 / 350120432490162952885190077695557403564453125), ![0, 2, 4, 2]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![0, 2, 4, 3]),
  ((-1449450504524053716897157291086929880675689669456166912 / 43765054061270369110648759711944675445556640625), ![0, 2, 5, 0]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![0, 2, 5, 1]),
  ((-29631756546915784618764434534060886685341986769115281358848 / 486192987975302333709254775441547310672760009765625), ![0, 2, 5, 2]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![0, 2, 5, 3]),
  ((48932364762409719373292701855839438335750896040804352 / 1750602162450814764425950388477787017822265625), ![0, 2, 6, 0]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![0, 2, 6, 1]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![0, 2, 6, 2]),
  ((-704600128756454008865485067067711368081059136667648 / 70024086498032590577038015539111480712890625), ![0, 2, 7, 0]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![0, 2, 7, 1]),
  ((-1387623445141895189988108601 / 69432250000000000000000), ![0, 3, 0, 0]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![0, 3, 0, 1]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![0, 3, 0, 2]),
  ((4574885513336962736652521819793 / 15065116687695312500000000), ![0, 3, 1, 0]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![0, 3, 1, 1]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![0, 3, 1, 2]),
  ((-31310437605393931872163603585174728 / 16343827314675513458251953125), ![0, 3, 2, 0]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![0, 3, 2, 1]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![0, 3, 2, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![0, 3, 3, 0]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![0, 3, 3, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![0, 3, 3, 2]),
  ((-15236667167022915876147434210340466994421497856 / 1260654927969938151526092261505126953125), ![0, 3, 4, 0]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![0, 3, 4, 1]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![0, 3, 4, 2]),
  ((21172861118108567302683271139671109223866927507570688 / 1750602162450814764425950388477787017822265625), ![0, 3, 5, 0]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![0, 3, 5, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![0, 3, 5, 2]),
  ((-352300064378227004432742533533855684040529568333824 / 70024086498032590577038015539111480712890625), ![0, 3, 6, 0]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![0, 3, 6, 1]),
  ((118899377274903168305943 / 10848789062500000000), ![0, 4, 0, 0]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![0, 4, 0, 1]),
  ((-307117091501074883734250769 / 2353924482452392578125), ![0, 4, 1, 0]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![0, 4, 1, 1]),
  ((406161125041805529439011704999424 / 653753092587020538330078125), ![0, 4, 2, 0]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![0, 4, 2, 1]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![0, 4, 3, 0]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![0, 4, 3, 1]),
  ((88796756128368127246444736199291764471758848 / 50426197118797526061043690460205078125), ![0, 4, 4, 0]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![0, 4, 4, 1]),
  ((-58716677396371167405457088922309280673421594722304 / 70024086498032590577038015539111480712890625), ![0, 4, 5, 0]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![0, 4, 5, 1]),
  ((-2877813936371015535600216291747 / 694322500000000000000000000), ![1, 0, 0, 0]),
  ((722786838488758849749093174246429207 / 24104186700312500000000000000000), ![1, 0, 0, 1]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![1, 0, 0, 2]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![1, 0, 0, 3]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![1, 0, 0, 4]),
  ((215917944315156567982990078192477851 / 2410418670031250000000000000000), ![1, 0, 1, 0]),
  ((-95317339188475088448321790477226314614687 / 167360791702277257812500000000000000), ![1, 0, 1, 1]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![1, 0, 1, 2]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![1, 0, 1, 3]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![1, 0, 1, 4]),
  ((-139027446969602147320878176151500531128959 / 167360791702277257812500000000000000), ![1, 0, 2, 0]),
  ((842433674708732483702109803330264807985175647 / 181566192651100627089874267578125000000), ![1, 0, 2, 1]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![1, 0, 2, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![1, 0, 2, 3]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![1, 0, 2, 4]),
  ((783996769272503233013344984323536807833872147 / 181566192651100627089874267578125000000), ![1, 0, 3, 0]),
  ((-16688499932795353841213178046563429767145345170904 / 787909329981211344703807663440704345703125), ![1, 0, 3, 1]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![1, 0, 3, 2]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![1, 0, 3, 3]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![1, 0, 3, 4]),
  ((-10841110941673845129238595119675345427357171710752 / 787909329981211344703807663440704345703125), ![1, 0, 4, 0]),
  ((12956008088915316331972965761822151652881545849831632896 / 218825270306351845553243798559723377227783203125), ![1, 0, 4, 1]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![1, 0, 4, 2]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![1, 0, 4, 3]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![1, 0, 4, 4]),
  ((30101273322897957436409189267392972639255283798021584896 / 1094126351531759227766218992798616886138916015625), ![1, 0, 5, 0]),
  ((-31466929389096119628516043956770372864903759694518984535441408 / 303870617484563958568284234650967069170475006103515625), ![1, 0, 5, 1]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![1, 0, 5, 2]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![1, 0, 5, 3]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![1, 0, 5, 4]),
  ((-1473708767507585798438191916742496681960643454768513024 / 43765054061270369110648759711944675445556640625), ![1, 0, 6, 0]),
  ((1339919876481541959742501058873287123135799348253279651889152 / 12154824699382558342731369386038682766819000244140625), ![1, 0, 6, 1]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![1, 0, 6, 2]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![1, 0, 6, 3]),
  ((40300862763438276309082954306876852476508906457137152 / 1750602162450814764425950388477787017822265625), ![1, 0, 7, 0]),
  ((-31541062129583063718533542924304915210031173201158257770496 / 486192987975302333709254775441547310672760009765625), ![1, 0, 7, 1]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![1, 0, 7, 2]),
  ((-469733419170969339243656711378474245387372757778432 / 70024086498032590577038015539111480712890625), ![1, 0, 8, 0]),
  ((310610283959965133636189513085593337813909461335472603136 / 19447719519012093348370191017661892426910400390625), ![1, 0, 8, 1]),
  ((722786838488758849749093174246429207 / 24104186700312500000000000000000), ![1, 1, 0, 0]),
  ((-297358689175994887787025816154593015472059 / 1673607917022772578125000000000000000), ![1, 1, 0, 1]),
  ((46472447451129100796362700549383174629 / 130750618517404107666015625000000), ![1, 1, 0, 2]),
  ((-22052368005609617914929031679357439 / 81719136573377567291259765625), ![1, 1, 0, 3]),
  ((203080562520902764719505852499712 / 3268765462935102691650390625), ![1, 1, 0, 4]),
  ((-95317339188475088448321790477226314614687 / 167360791702277257812500000000000000), ![1, 1, 1, 0]),
  ((1100568601871825164403570132547857602115926467 / 363132385302201254179748535156250000000), ![1, 1, 1, 1]),
  ((-608567215511584033977370130559161424319698 / 113478870406937891931171417236328125), ![1, 1, 1, 2]),
  ((16274125085424382745294501567178523245312 / 4539154816277515677246856689453125), ![1, 1, 1, 3]),
  ((-134286615805821911365243805953729560576 / 181566192651100627089874267578125), ![1, 1, 1, 4]),
  ((842433674708732483702109803330264807985175647 / 181566192651100627089874267578125000000), ![1, 1, 2, 0]),
  ((-17538986965741293429275365410480008276088801970404 / 787909329981211344703807663440704345703125), ![1, 1, 2, 1]),
  ((1083064429579857531146561296741717806026255359488 / 31516373199248453788152306537628173828125), ![1, 1, 2, 2]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![1, 1, 2, 3]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![1, 1, 2, 4]),
  ((-16688499932795353841213178046563429767145345170904 / 787909329981211344703807663440704345703125), ![1, 1, 3, 0]),
  ((20069915067447354819466155226493728504046930870119636992 / 218825270306351845553243798559723377227783203125), ![1, 1, 3, 1]),
  ((-1059066253957163034816993843089915263634541701888999424 / 8753010812254073822129751942388935089111328125), ![1, 1, 3, 2]),
  ((20150431381719138154541477153438426238254453228568576 / 350120432490162952885190077695557403564453125), ![1, 1, 3, 3]),
  ((-117433354792742334810914177844618561346843189444608 / 14004817299606518115407603107822296142578125), ![1, 1, 3, 4]),
  ((12956008088915316331972965761822151652881545849831632896 / 218825270306351845553243798559723377227783203125), ![1, 1, 4, 0]),
  ((-14042869244798514097369006002172825487647996078519564217745408 / 60774123496912791713656846930193413834095001220703125), ![1, 1, 4, 1]),
  ((612847690304204369315324060816369249530819421073473877835776 / 2430964939876511668546273877207736553363800048828125), ![1, 1, 4, 2]),
  ((-9108314839642023526059650119774031368418946256336872013824 / 97238597595060466741850955088309462134552001953125), ![1, 1, 4, 3]),
  ((38826285494995641704523689135699167226738682666934075392 / 3889543903802418669674038203532378485382080078125), ![1, 1, 4, 4]),
  ((-31466929389096119628516043956770372864903759694518984535441408 / 303870617484563958568284234650967069170475006103515625), ![1, 1, 5, 0]),
  ((30613446226165503421535611292935002436447153451049524441940737654784 / 84393682723370463649211012205378433153646852970123291015625), ![1, 1, 5, 1]),
  ((-1045250569779687839762471081158090917799864428228325453474717237248 / 3375747308934818545968440488215137326145874118804931640625), ![1, 1, 5, 2]),
  ((10875288420991448831289938369386206000925999793392464166442237952 / 135029892357392741838737619528605493045834964752197265625), ![1, 1, 5, 3]),
  ((-25673803630994878085832880393602802930346500436144823484809216 / 5401195694295709673549504781144219721833398590087890625), ![1, 1, 5, 4]),
  ((1339919876481541959742501058873287123135799348253279651889152 / 12154824699382558342731369386038682766819000244140625), ![1, 1, 6, 0]),
  ((-1161628739763707004715902729149892359979792839871740488301250871296 / 3375747308934818545968440488215137326145874118804931640625), ![1, 1, 6, 1]),
  ((27865534789818310691474046970590362682367383155882702620179038208 / 135029892357392741838737619528605493045834964752197265625), ![1, 1, 6, 2]),
  ((-154042821785969268514997282361616817582079002616868940908855296 / 5401195694295709673549504781144219721833398590087890625), ![1, 1, 6, 3]),
  ((-31541062129583063718533542924304915210031173201158257770496 / 486192987975302333709254775441547310672760009765625), ![1, 1, 7, 0]),
  ((24091419884334435090239566089601354777217165496440975781588369408 / 135029892357392741838737619528605493045834964752197265625), ![1, 1, 7, 1]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![1, 1, 7, 2]),
  ((310610283959965133636189513085593337813909461335472603136 / 19447719519012093348370191017661892426910400390625), ![1, 1, 8, 0]),
  ((-205390429047959024686663043148822423442772003489158587878473728 / 5401195694295709673549504781144219721833398590087890625), ![1, 1, 8, 1]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![1, 2, 0, 0]),
  ((46472447451129100796362700549383174629 / 130750618517404107666015625000000), ![1, 2, 0, 1]),
  ((-39839969875944134510626576767534828 / 81719136573377567291259765625), ![1, 2, 0, 2]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![1, 2, 0, 3]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![1, 2, 1, 0]),
  ((-608567215511584033977370130559161424319698 / 113478870406937891931171417236328125), ![1, 2, 1, 1]),
  ((29728182093430375293449821088912420788224 / 4539154816277515677246856689453125), ![1, 2, 1, 2]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![1, 2, 1, 3]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![1, 2, 2, 0]),
  ((1083064429579857531146561296741717806026255359488 / 31516373199248453788152306537628173828125), ![1, 2, 2, 1]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![1, 2, 2, 2]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![1, 2, 2, 3]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![1, 2, 3, 0]),
  ((-1059066253957163034816993843089915263634541701888999424 / 8753010812254073822129751942388935089111328125), ![1, 2, 3, 1]),
  ((37834719335160721147880169292887542231011195147517952 / 350120432490162952885190077695557403564453125), ![1, 2, 3, 2]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![1, 2, 3, 3]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![1, 2, 4, 0]),
  ((612847690304204369315324060816369249530819421073473877835776 / 2430964939876511668546273877207736553363800048828125), ![1, 2, 4, 1]),
  ((-17401263474453208654501790647082861026230457208642205646848 / 97238597595060466741850955088309462134552001953125), ![1, 2, 4, 2]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![1, 2, 4, 3]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![1, 2, 5, 0]),
  ((-1045250569779687839762471081158090917799864428228325453474717237248 / 3375747308934818545968440488215137326145874118804931640625), ![1, 2, 5, 1]),
  ((21211417569770915433832093755773982301116254206864681641657237504 / 135029892357392741838737619528605493045834964752197265625), ![1, 2, 5, 2]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![1, 2, 5, 3]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![1, 2, 6, 0]),
  ((27865534789818310691474046970590362682367383155882702620179038208 / 135029892357392741838737619528605493045834964752197265625), ![1, 2, 6, 1]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![1, 2, 6, 2]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![1, 2, 7, 0]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![1, 2, 7, 1]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![1, 3, 0, 0]),
  ((-22052368005609617914929031679357439 / 81719136573377567291259765625), ![1, 3, 0, 1]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![1, 3, 0, 2]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![1, 3, 1, 0]),
  ((16274125085424382745294501567178523245312 / 4539154816277515677246856689453125), ![1, 3, 1, 1]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![1, 3, 1, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![1, 3, 2, 0]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![1, 3, 2, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![1, 3, 2, 2]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![1, 3, 3, 0]),
  ((20150431381719138154541477153438426238254453228568576 / 350120432490162952885190077695557403564453125), ![1, 3, 3, 1]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![1, 3, 3, 2]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![1, 3, 4, 0]),
  ((-9108314839642023526059650119774031368418946256336872013824 / 97238597595060466741850955088309462134552001953125), ![1, 3, 4, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![1, 3, 4, 2]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![1, 3, 5, 0]),
  ((10875288420991448831289938369386206000925999793392464166442237952 / 135029892357392741838737619528605493045834964752197265625), ![1, 3, 5, 1]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![1, 3, 5, 2]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![1, 3, 6, 0]),
  ((-154042821785969268514997282361616817582079002616868940908855296 / 5401195694295709673549504781144219721833398590087890625), ![1, 3, 6, 1]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![1, 4, 0, 0]),
  ((203080562520902764719505852499712 / 3268765462935102691650390625), ![1, 4, 0, 1]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![1, 4, 1, 0]),
  ((-134286615805821911365243805953729560576 / 181566192651100627089874267578125), ![1, 4, 1, 1]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![1, 4, 2, 0]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![1, 4, 2, 1]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![1, 4, 3, 0]),
  ((-117433354792742334810914177844618561346843189444608 / 14004817299606518115407603107822296142578125), ![1, 4, 3, 1]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![1, 4, 4, 0]),
  ((38826285494995641704523689135699167226738682666934075392 / 3889543903802418669674038203532378485382080078125), ![1, 4, 4, 1]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![1, 4, 5, 0]),
  ((-25673803630994878085832880393602802930346500436144823484809216 / 5401195694295709673549504781144219721833398590087890625), ![1, 4, 5, 1]),
  ((94823515512003168267846320271 / 6943225000000000000000000), ![2, 0, 0, 0]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![2, 0, 0, 1]),
  ((5235321616360594377261346688733 / 37662791719238281250000000), ![2, 0, 0, 2]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![2, 0, 0, 3]),
  ((-12135386011841869865361627131311191 / 48208373400625000000000000000), ![2, 0, 1, 0]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![2, 0, 1, 1]),
  ((-32163390832448952136009900903410738 / 16343827314675513458251953125), ![2, 0, 1, 2]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![2, 0, 1, 3]),
  ((102872255906819254100131006357822984791 / 52300247406961643066406250000000), ![2, 0, 2, 0]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![2, 0, 2, 1]),
  ((52688200801056614113765605268757739890688 / 4539154816277515677246856689453125), ![2, 0, 2, 2]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![2, 0, 2, 3]),
  ((-960306654130131738856038844152453920533656 / 113478870406937891931171417236328125), ![2, 0, 3, 0]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![2, 0, 3, 1]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![2, 0, 3, 2]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![2, 0, 3, 3]),
  ((683326460222036985557589181451231383575041670144 / 31516373199248453788152306537628173828125), ![2, 0, 4, 0]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![2, 0, 4, 1]),
  ((22616574809996693315744262167427736483752164538187776 / 350120432490162952885190077695557403564453125), ![2, 0, 4, 2]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![2, 0, 4, 3]),
  ((-1449450504524053716897157291086929880675689669456166912 / 43765054061270369110648759711944675445556640625), ![2, 0, 5, 0]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![2, 0, 5, 1]),
  ((-29631756546915784618764434534060886685341986769115281358848 / 486192987975302333709254775441547310672760009765625), ![2, 0, 5, 2]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![2, 0, 5, 3]),
  ((48932364762409719373292701855839438335750896040804352 / 1750602162450814764425950388477787017822265625), ![2, 0, 6, 0]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![2, 0, 6, 1]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![2, 0, 6, 2]),
  ((-704600128756454008865485067067711368081059136667648 / 70024086498032590577038015539111480712890625), ![2, 0, 7, 0]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![2, 0, 7, 1]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![2, 1, 0, 0]),
  ((46472447451129100796362700549383174629 / 130750618517404107666015625000000), ![2, 1, 0, 1]),
  ((-39839969875944134510626576767534828 / 81719136573377567291259765625), ![2, 1, 0, 2]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![2, 1, 0, 3]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![2, 1, 1, 0]),
  ((-608567215511584033977370130559161424319698 / 113478870406937891931171417236328125), ![2, 1, 1, 1]),
  ((29728182093430375293449821088912420788224 / 4539154816277515677246856689453125), ![2, 1, 1, 2]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![2, 1, 1, 3]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![2, 1, 2, 0]),
  ((1083064429579857531146561296741717806026255359488 / 31516373199248453788152306537628173828125), ![2, 1, 2, 1]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![2, 1, 2, 2]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![2, 1, 2, 3]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![2, 1, 3, 0]),
  ((-1059066253957163034816993843089915263634541701888999424 / 8753010812254073822129751942388935089111328125), ![2, 1, 3, 1]),
  ((37834719335160721147880169292887542231011195147517952 / 350120432490162952885190077695557403564453125), ![2, 1, 3, 2]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![2, 1, 3, 3]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![2, 1, 4, 0]),
  ((612847690304204369315324060816369249530819421073473877835776 / 2430964939876511668546273877207736553363800048828125), ![2, 1, 4, 1]),
  ((-17401263474453208654501790647082861026230457208642205646848 / 97238597595060466741850955088309462134552001953125), ![2, 1, 4, 2]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![2, 1, 4, 3]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![2, 1, 5, 0]),
  ((-1045250569779687839762471081158090917799864428228325453474717237248 / 3375747308934818545968440488215137326145874118804931640625), ![2, 1, 5, 1]),
  ((21211417569770915433832093755773982301116254206864681641657237504 / 135029892357392741838737619528605493045834964752197265625), ![2, 1, 5, 2]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![2, 1, 5, 3]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![2, 1, 6, 0]),
  ((27865534789818310691474046970590362682367383155882702620179038208 / 135029892357392741838737619528605493045834964752197265625), ![2, 1, 6, 1]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![2, 1, 6, 2]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![2, 1, 7, 0]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![2, 1, 7, 1]),
  ((5235321616360594377261346688733 / 37662791719238281250000000), ![2, 2, 0, 0]),
  ((-39839969875944134510626576767534828 / 81719136573377567291259765625), ![2, 2, 0, 1]),
  ((1218483375125416588317035114998272 / 3268765462935102691650390625), ![2, 2, 0, 2]),
  ((-32163390832448952136009900903410738 / 16343827314675513458251953125), ![2, 2, 1, 0]),
  ((29728182093430375293449821088912420788224 / 4539154816277515677246856689453125), ![2, 2, 1, 1]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![2, 2, 1, 2]),
  ((52688200801056614113765605268757739890688 / 4539154816277515677246856689453125), ![2, 2, 2, 0]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![2, 2, 2, 1]),
  ((1065561073540417526957336834391501173661106176 / 50426197118797526061043690460205078125), ![2, 2, 2, 2]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![2, 2, 3, 0]),
  ((37834719335160721147880169292887542231011195147517952 / 350120432490162952885190077695557403564453125), ![2, 2, 3, 1]),
  ((-704600128756454008865485067067711368081059136667648 / 14004817299606518115407603107822296142578125), ![2, 2, 3, 2]),
  ((22616574809996693315744262167427736483752164538187776 / 350120432490162952885190077695557403564453125), ![2, 2, 4, 0]),
  ((-17401263474453208654501790647082861026230457208642205646848 / 97238597595060466741850955088309462134552001953125), ![2, 2, 4, 1]),
  ((232957712969973850227142134814195003360432096001604452352 / 3889543903802418669674038203532378485382080078125), ![2, 2, 4, 2]),
  ((-29631756546915784618764434534060886685341986769115281358848 / 486192987975302333709254775441547310672760009765625), ![2, 2, 5, 0]),
  ((21211417569770915433832093755773982301116254206864681641657237504 / 135029892357392741838737619528605493045834964752197265625), ![2, 2, 5, 1]),
  ((-154042821785969268514997282361616817582079002616868940908855296 / 5401195694295709673549504781144219721833398590087890625), ![2, 2, 5, 2]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![2, 2, 6, 0]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![2, 2, 6, 1]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![2, 3, 0, 0]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![2, 3, 0, 1]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![2, 3, 1, 0]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![2, 3, 1, 1]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![2, 3, 2, 0]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![2, 3, 2, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![2, 3, 3, 0]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![2, 3, 3, 1]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![2, 3, 4, 0]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![2, 3, 4, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![2, 3, 5, 0]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![2, 3, 5, 1]),
  ((-1387623445141895189988108601 / 69432250000000000000000), ![3, 0, 0, 0]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![3, 0, 0, 1]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![3, 0, 0, 2]),
  ((4574885513336962736652521819793 / 15065116687695312500000000), ![3, 0, 1, 0]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![3, 0, 1, 1]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![3, 0, 1, 2]),
  ((-31310437605393931872163603585174728 / 16343827314675513458251953125), ![3, 0, 2, 0]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![3, 0, 2, 1]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![3, 0, 2, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![3, 0, 3, 0]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![3, 0, 3, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![3, 0, 3, 2]),
  ((-15236667167022915876147434210340466994421497856 / 1260654927969938151526092261505126953125), ![3, 0, 4, 0]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![3, 0, 4, 1]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![3, 0, 4, 2]),
  ((21172861118108567302683271139671109223866927507570688 / 1750602162450814764425950388477787017822265625), ![3, 0, 5, 0]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![3, 0, 5, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![3, 0, 5, 2]),
  ((-352300064378227004432742533533855684040529568333824 / 70024086498032590577038015539111480712890625), ![3, 0, 6, 0]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![3, 0, 6, 1]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![3, 1, 0, 0]),
  ((-22052368005609617914929031679357439 / 81719136573377567291259765625), ![3, 1, 0, 1]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![3, 1, 0, 2]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![3, 1, 1, 0]),
  ((16274125085424382745294501567178523245312 / 4539154816277515677246856689453125), ![3, 1, 1, 1]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![3, 1, 1, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![3, 1, 2, 0]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![3, 1, 2, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![3, 1, 2, 2]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![3, 1, 3, 0]),
  ((20150431381719138154541477153438426238254453228568576 / 350120432490162952885190077695557403564453125), ![3, 1, 3, 1]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![3, 1, 3, 2]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![3, 1, 4, 0]),
  ((-9108314839642023526059650119774031368418946256336872013824 / 97238597595060466741850955088309462134552001953125), ![3, 1, 4, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![3, 1, 4, 2]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![3, 1, 5, 0]),
  ((10875288420991448831289938369386206000925999793392464166442237952 / 135029892357392741838737619528605493045834964752197265625), ![3, 1, 5, 1]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![3, 1, 5, 2]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![3, 1, 6, 0]),
  ((-154042821785969268514997282361616817582079002616868940908855296 / 5401195694295709673549504781144219721833398590087890625), ![3, 1, 6, 1]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![3, 2, 0, 0]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![3, 2, 0, 1]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![3, 2, 1, 0]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![3, 2, 1, 1]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![3, 2, 2, 0]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![3, 2, 2, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![3, 2, 3, 0]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![3, 2, 3, 1]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![3, 2, 4, 0]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![3, 2, 4, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![3, 2, 5, 0]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![3, 2, 5, 1]),
  ((118899377274903168305943 / 10848789062500000000), ![4, 0, 0, 0]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![4, 0, 0, 1]),
  ((-307117091501074883734250769 / 2353924482452392578125), ![4, 0, 1, 0]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![4, 0, 1, 1]),
  ((406161125041805529439011704999424 / 653753092587020538330078125), ![4, 0, 2, 0]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![4, 0, 2, 1]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![4, 0, 3, 0]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![4, 0, 3, 1]),
  ((88796756128368127246444736199291764471758848 / 50426197118797526061043690460205078125), ![4, 0, 4, 0]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![4, 0, 4, 1]),
  ((-58716677396371167405457088922309280673421594722304 / 70024086498032590577038015539111480712890625), ![4, 0, 5, 0]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![4, 0, 5, 1]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![4, 1, 0, 0]),
  ((203080562520902764719505852499712 / 3268765462935102691650390625), ![4, 1, 0, 1]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![4, 1, 1, 0]),
  ((-134286615805821911365243805953729560576 / 181566192651100627089874267578125), ![4, 1, 1, 1]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![4, 1, 2, 0]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![4, 1, 2, 1]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![4, 1, 3, 0]),
  ((-117433354792742334810914177844618561346843189444608 / 14004817299606518115407603107822296142578125), ![4, 1, 3, 1]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![4, 1, 4, 0]),
  ((38826285494995641704523689135699167226738682666934075392 / 3889543903802418669674038203532378485382080078125), ![4, 1, 4, 1]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![4, 1, 5, 0]),
  ((-25673803630994878085832880393602802930346500436144823484809216 / 5401195694295709673549504781144219721833398590087890625), ![4, 1, 5, 1])] (100 / 287) (5 / 12) : ℚ) : ℝ) =
      (16487662677647245150386269410491254939741116999396880332210228083791 /
        272060732017661418083752676575788695201752623181848576000000000000000000 : ℝ) := by
  have h : listMomentN [
  ((4713531897800356998004981 / 10000000000000000000000), ![0, 0, 0, 0]),
  ((-2877813936371015535600216291747 / 694322500000000000000000000), ![0, 0, 0, 1]),
  ((94823515512003168267846320271 / 6943225000000000000000000), ![0, 0, 0, 2]),
  ((-1387623445141895189988108601 / 69432250000000000000000), ![0, 0, 0, 3]),
  ((118899377274903168305943 / 10848789062500000000), ![0, 0, 0, 4]),
  ((-809323802800954891936303084071 / 69432250000000000000000000), ![0, 0, 1, 0]),
  ((215917944315156567982990078192477851 / 2410418670031250000000000000000), ![0, 0, 1, 1]),
  ((-12135386011841869865361627131311191 / 48208373400625000000000000000), ![0, 0, 1, 2]),
  ((4574885513336962736652521819793 / 15065116687695312500000000), ![0, 0, 1, 3]),
  ((-307117091501074883734250769 / 2353924482452392578125), ![0, 0, 1, 4]),
  ((300159687932147496366676702972232907 / 2410418670031250000000000000000), ![0, 0, 2, 0]),
  ((-139027446969602147320878176151500531128959 / 167360791702277257812500000000000000), ![0, 0, 2, 1]),
  ((102872255906819254100131006357822984791 / 52300247406961643066406250000000), ![0, 0, 2, 2]),
  ((-31310437605393931872163603585174728 / 16343827314675513458251953125), ![0, 0, 2, 3]),
  ((406161125041805529439011704999424 / 653753092587020538330078125), ![0, 0, 2, 4]),
  ((-62824216566514857264856651526700047436917 / 83680395851138628906250000000000000), ![0, 0, 3, 0]),
  ((783996769272503233013344984323536807833872147 / 181566192651100627089874267578125000000), ![0, 0, 3, 1]),
  ((-960306654130131738856038844152453920533656 / 113478870406937891931171417236328125), ![0, 0, 3, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![0, 0, 3, 3]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![0, 0, 3, 4]),
  ((253734052276219552847611404152848341332572143 / 90783096325550313544937133789062500000), ![0, 0, 4, 0]),
  ((-10841110941673845129238595119675345427357171710752 / 787909329981211344703807663440704345703125), ![0, 0, 4, 1]),
  ((683326460222036985557589181451231383575041670144 / 31516373199248453788152306537628173828125), ![0, 0, 4, 2]),
  ((-15236667167022915876147434210340466994421497856 / 1260654927969938151526092261505126953125), ![0, 0, 4, 3]),
  ((88796756128368127246444736199291764471758848 / 50426197118797526061043690460205078125), ![0, 0, 4, 4]),
  ((-25933071476258924313070434061632625281795691084752 / 3939546649906056723519038317203521728515625), ![0, 0, 5, 0]),
  ((30101273322897957436409189267392972639255283798021584896 / 1094126351531759227766218992798616886138916015625), ![0, 0, 5, 1]),
  ((-1449450504524053716897157291086929880675689669456166912 / 43765054061270369110648759711944675445556640625), ![0, 0, 5, 2]),
  ((21172861118108567302683271139671109223866927507570688 / 1750602162450814764425950388477787017822265625), ![0, 0, 5, 3]),
  ((-58716677396371167405457088922309280673421594722304 / 70024086498032590577038015539111480712890625), ![0, 0, 5, 4]),
  ((1510405202593865521327140065708583473841251954688 / 157581865996242268940761532688140869140625), ![0, 0, 6, 0]),
  ((-1473708767507585798438191916742496681960643454768513024 / 43765054061270369110648759711944675445556640625), ![0, 0, 6, 1]),
  ((48932364762409719373292701855839438335750896040804352 / 1750602162450814764425950388477787017822265625), ![0, 0, 6, 2]),
  ((-352300064378227004432742533533855684040529568333824 / 70024086498032590577038015539111480712890625), ![0, 0, 6, 3]),
  ((-49758082411751129418122397746244860838922420224 / 6303274639849690757630461307525634765625), ![0, 0, 7, 0]),
  ((40300862763438276309082954306876852476508906457137152 / 1750602162450814764425950388477787017822265625), ![0, 0, 7, 1]),
  ((-704600128756454008865485067067711368081059136667648 / 70024086498032590577038015539111480712890625), ![0, 0, 7, 2]),
  ((710374049026945017971557889594334115774070784 / 252130985593987630305218452301025390625), ![0, 0, 8, 0]),
  ((-469733419170969339243656711378474245387372757778432 / 70024086498032590577038015539111480712890625), ![0, 0, 8, 1]),
  ((-2877813936371015535600216291747 / 694322500000000000000000000), ![0, 1, 0, 0]),
  ((722786838488758849749093174246429207 / 24104186700312500000000000000000), ![0, 1, 0, 1]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![0, 1, 0, 2]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![0, 1, 0, 3]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![0, 1, 0, 4]),
  ((215917944315156567982990078192477851 / 2410418670031250000000000000000), ![0, 1, 1, 0]),
  ((-95317339188475088448321790477226314614687 / 167360791702277257812500000000000000), ![0, 1, 1, 1]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![0, 1, 1, 2]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![0, 1, 1, 3]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![0, 1, 1, 4]),
  ((-139027446969602147320878176151500531128959 / 167360791702277257812500000000000000), ![0, 1, 2, 0]),
  ((842433674708732483702109803330264807985175647 / 181566192651100627089874267578125000000), ![0, 1, 2, 1]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![0, 1, 2, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![0, 1, 2, 3]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![0, 1, 2, 4]),
  ((783996769272503233013344984323536807833872147 / 181566192651100627089874267578125000000), ![0, 1, 3, 0]),
  ((-16688499932795353841213178046563429767145345170904 / 787909329981211344703807663440704345703125), ![0, 1, 3, 1]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![0, 1, 3, 2]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![0, 1, 3, 3]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![0, 1, 3, 4]),
  ((-10841110941673845129238595119675345427357171710752 / 787909329981211344703807663440704345703125), ![0, 1, 4, 0]),
  ((12956008088915316331972965761822151652881545849831632896 / 218825270306351845553243798559723377227783203125), ![0, 1, 4, 1]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![0, 1, 4, 2]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![0, 1, 4, 3]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![0, 1, 4, 4]),
  ((30101273322897957436409189267392972639255283798021584896 / 1094126351531759227766218992798616886138916015625), ![0, 1, 5, 0]),
  ((-31466929389096119628516043956770372864903759694518984535441408 / 303870617484563958568284234650967069170475006103515625), ![0, 1, 5, 1]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![0, 1, 5, 2]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![0, 1, 5, 3]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![0, 1, 5, 4]),
  ((-1473708767507585798438191916742496681960643454768513024 / 43765054061270369110648759711944675445556640625), ![0, 1, 6, 0]),
  ((1339919876481541959742501058873287123135799348253279651889152 / 12154824699382558342731369386038682766819000244140625), ![0, 1, 6, 1]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![0, 1, 6, 2]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![0, 1, 6, 3]),
  ((40300862763438276309082954306876852476508906457137152 / 1750602162450814764425950388477787017822265625), ![0, 1, 7, 0]),
  ((-31541062129583063718533542924304915210031173201158257770496 / 486192987975302333709254775441547310672760009765625), ![0, 1, 7, 1]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![0, 1, 7, 2]),
  ((-469733419170969339243656711378474245387372757778432 / 70024086498032590577038015539111480712890625), ![0, 1, 8, 0]),
  ((310610283959965133636189513085593337813909461335472603136 / 19447719519012093348370191017661892426910400390625), ![0, 1, 8, 1]),
  ((94823515512003168267846320271 / 6943225000000000000000000), ![0, 2, 0, 0]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![0, 2, 0, 1]),
  ((5235321616360594377261346688733 / 37662791719238281250000000), ![0, 2, 0, 2]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![0, 2, 0, 3]),
  ((-12135386011841869865361627131311191 / 48208373400625000000000000000), ![0, 2, 1, 0]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![0, 2, 1, 1]),
  ((-32163390832448952136009900903410738 / 16343827314675513458251953125), ![0, 2, 1, 2]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![0, 2, 1, 3]),
  ((102872255906819254100131006357822984791 / 52300247406961643066406250000000), ![0, 2, 2, 0]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![0, 2, 2, 1]),
  ((52688200801056614113765605268757739890688 / 4539154816277515677246856689453125), ![0, 2, 2, 2]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![0, 2, 2, 3]),
  ((-960306654130131738856038844152453920533656 / 113478870406937891931171417236328125), ![0, 2, 3, 0]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![0, 2, 3, 1]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![0, 2, 3, 2]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![0, 2, 3, 3]),
  ((683326460222036985557589181451231383575041670144 / 31516373199248453788152306537628173828125), ![0, 2, 4, 0]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![0, 2, 4, 1]),
  ((22616574809996693315744262167427736483752164538187776 / 350120432490162952885190077695557403564453125), ![0, 2, 4, 2]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![0, 2, 4, 3]),
  ((-1449450504524053716897157291086929880675689669456166912 / 43765054061270369110648759711944675445556640625), ![0, 2, 5, 0]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![0, 2, 5, 1]),
  ((-29631756546915784618764434534060886685341986769115281358848 / 486192987975302333709254775441547310672760009765625), ![0, 2, 5, 2]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![0, 2, 5, 3]),
  ((48932364762409719373292701855839438335750896040804352 / 1750602162450814764425950388477787017822265625), ![0, 2, 6, 0]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![0, 2, 6, 1]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![0, 2, 6, 2]),
  ((-704600128756454008865485067067711368081059136667648 / 70024086498032590577038015539111480712890625), ![0, 2, 7, 0]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![0, 2, 7, 1]),
  ((-1387623445141895189988108601 / 69432250000000000000000), ![0, 3, 0, 0]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![0, 3, 0, 1]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![0, 3, 0, 2]),
  ((4574885513336962736652521819793 / 15065116687695312500000000), ![0, 3, 1, 0]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![0, 3, 1, 1]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![0, 3, 1, 2]),
  ((-31310437605393931872163603585174728 / 16343827314675513458251953125), ![0, 3, 2, 0]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![0, 3, 2, 1]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![0, 3, 2, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![0, 3, 3, 0]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![0, 3, 3, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![0, 3, 3, 2]),
  ((-15236667167022915876147434210340466994421497856 / 1260654927969938151526092261505126953125), ![0, 3, 4, 0]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![0, 3, 4, 1]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![0, 3, 4, 2]),
  ((21172861118108567302683271139671109223866927507570688 / 1750602162450814764425950388477787017822265625), ![0, 3, 5, 0]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![0, 3, 5, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![0, 3, 5, 2]),
  ((-352300064378227004432742533533855684040529568333824 / 70024086498032590577038015539111480712890625), ![0, 3, 6, 0]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![0, 3, 6, 1]),
  ((118899377274903168305943 / 10848789062500000000), ![0, 4, 0, 0]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![0, 4, 0, 1]),
  ((-307117091501074883734250769 / 2353924482452392578125), ![0, 4, 1, 0]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![0, 4, 1, 1]),
  ((406161125041805529439011704999424 / 653753092587020538330078125), ![0, 4, 2, 0]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![0, 4, 2, 1]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![0, 4, 3, 0]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![0, 4, 3, 1]),
  ((88796756128368127246444736199291764471758848 / 50426197118797526061043690460205078125), ![0, 4, 4, 0]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![0, 4, 4, 1]),
  ((-58716677396371167405457088922309280673421594722304 / 70024086498032590577038015539111480712890625), ![0, 4, 5, 0]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![0, 4, 5, 1]),
  ((-2877813936371015535600216291747 / 694322500000000000000000000), ![1, 0, 0, 0]),
  ((722786838488758849749093174246429207 / 24104186700312500000000000000000), ![1, 0, 0, 1]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![1, 0, 0, 2]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![1, 0, 0, 3]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![1, 0, 0, 4]),
  ((215917944315156567982990078192477851 / 2410418670031250000000000000000), ![1, 0, 1, 0]),
  ((-95317339188475088448321790477226314614687 / 167360791702277257812500000000000000), ![1, 0, 1, 1]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![1, 0, 1, 2]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![1, 0, 1, 3]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![1, 0, 1, 4]),
  ((-139027446969602147320878176151500531128959 / 167360791702277257812500000000000000), ![1, 0, 2, 0]),
  ((842433674708732483702109803330264807985175647 / 181566192651100627089874267578125000000), ![1, 0, 2, 1]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![1, 0, 2, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![1, 0, 2, 3]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![1, 0, 2, 4]),
  ((783996769272503233013344984323536807833872147 / 181566192651100627089874267578125000000), ![1, 0, 3, 0]),
  ((-16688499932795353841213178046563429767145345170904 / 787909329981211344703807663440704345703125), ![1, 0, 3, 1]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![1, 0, 3, 2]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![1, 0, 3, 3]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![1, 0, 3, 4]),
  ((-10841110941673845129238595119675345427357171710752 / 787909329981211344703807663440704345703125), ![1, 0, 4, 0]),
  ((12956008088915316331972965761822151652881545849831632896 / 218825270306351845553243798559723377227783203125), ![1, 0, 4, 1]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![1, 0, 4, 2]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![1, 0, 4, 3]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![1, 0, 4, 4]),
  ((30101273322897957436409189267392972639255283798021584896 / 1094126351531759227766218992798616886138916015625), ![1, 0, 5, 0]),
  ((-31466929389096119628516043956770372864903759694518984535441408 / 303870617484563958568284234650967069170475006103515625), ![1, 0, 5, 1]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![1, 0, 5, 2]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![1, 0, 5, 3]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![1, 0, 5, 4]),
  ((-1473708767507585798438191916742496681960643454768513024 / 43765054061270369110648759711944675445556640625), ![1, 0, 6, 0]),
  ((1339919876481541959742501058873287123135799348253279651889152 / 12154824699382558342731369386038682766819000244140625), ![1, 0, 6, 1]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![1, 0, 6, 2]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![1, 0, 6, 3]),
  ((40300862763438276309082954306876852476508906457137152 / 1750602162450814764425950388477787017822265625), ![1, 0, 7, 0]),
  ((-31541062129583063718533542924304915210031173201158257770496 / 486192987975302333709254775441547310672760009765625), ![1, 0, 7, 1]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![1, 0, 7, 2]),
  ((-469733419170969339243656711378474245387372757778432 / 70024086498032590577038015539111480712890625), ![1, 0, 8, 0]),
  ((310610283959965133636189513085593337813909461335472603136 / 19447719519012093348370191017661892426910400390625), ![1, 0, 8, 1]),
  ((722786838488758849749093174246429207 / 24104186700312500000000000000000), ![1, 1, 0, 0]),
  ((-297358689175994887787025816154593015472059 / 1673607917022772578125000000000000000), ![1, 1, 0, 1]),
  ((46472447451129100796362700549383174629 / 130750618517404107666015625000000), ![1, 1, 0, 2]),
  ((-22052368005609617914929031679357439 / 81719136573377567291259765625), ![1, 1, 0, 3]),
  ((203080562520902764719505852499712 / 3268765462935102691650390625), ![1, 1, 0, 4]),
  ((-95317339188475088448321790477226314614687 / 167360791702277257812500000000000000), ![1, 1, 1, 0]),
  ((1100568601871825164403570132547857602115926467 / 363132385302201254179748535156250000000), ![1, 1, 1, 1]),
  ((-608567215511584033977370130559161424319698 / 113478870406937891931171417236328125), ![1, 1, 1, 2]),
  ((16274125085424382745294501567178523245312 / 4539154816277515677246856689453125), ![1, 1, 1, 3]),
  ((-134286615805821911365243805953729560576 / 181566192651100627089874267578125), ![1, 1, 1, 4]),
  ((842433674708732483702109803330264807985175647 / 181566192651100627089874267578125000000), ![1, 1, 2, 0]),
  ((-17538986965741293429275365410480008276088801970404 / 787909329981211344703807663440704345703125), ![1, 1, 2, 1]),
  ((1083064429579857531146561296741717806026255359488 / 31516373199248453788152306537628173828125), ![1, 1, 2, 2]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![1, 1, 2, 3]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![1, 1, 2, 4]),
  ((-16688499932795353841213178046563429767145345170904 / 787909329981211344703807663440704345703125), ![1, 1, 3, 0]),
  ((20069915067447354819466155226493728504046930870119636992 / 218825270306351845553243798559723377227783203125), ![1, 1, 3, 1]),
  ((-1059066253957163034816993843089915263634541701888999424 / 8753010812254073822129751942388935089111328125), ![1, 1, 3, 2]),
  ((20150431381719138154541477153438426238254453228568576 / 350120432490162952885190077695557403564453125), ![1, 1, 3, 3]),
  ((-117433354792742334810914177844618561346843189444608 / 14004817299606518115407603107822296142578125), ![1, 1, 3, 4]),
  ((12956008088915316331972965761822151652881545849831632896 / 218825270306351845553243798559723377227783203125), ![1, 1, 4, 0]),
  ((-14042869244798514097369006002172825487647996078519564217745408 / 60774123496912791713656846930193413834095001220703125), ![1, 1, 4, 1]),
  ((612847690304204369315324060816369249530819421073473877835776 / 2430964939876511668546273877207736553363800048828125), ![1, 1, 4, 2]),
  ((-9108314839642023526059650119774031368418946256336872013824 / 97238597595060466741850955088309462134552001953125), ![1, 1, 4, 3]),
  ((38826285494995641704523689135699167226738682666934075392 / 3889543903802418669674038203532378485382080078125), ![1, 1, 4, 4]),
  ((-31466929389096119628516043956770372864903759694518984535441408 / 303870617484563958568284234650967069170475006103515625), ![1, 1, 5, 0]),
  ((30613446226165503421535611292935002436447153451049524441940737654784 / 84393682723370463649211012205378433153646852970123291015625), ![1, 1, 5, 1]),
  ((-1045250569779687839762471081158090917799864428228325453474717237248 / 3375747308934818545968440488215137326145874118804931640625), ![1, 1, 5, 2]),
  ((10875288420991448831289938369386206000925999793392464166442237952 / 135029892357392741838737619528605493045834964752197265625), ![1, 1, 5, 3]),
  ((-25673803630994878085832880393602802930346500436144823484809216 / 5401195694295709673549504781144219721833398590087890625), ![1, 1, 5, 4]),
  ((1339919876481541959742501058873287123135799348253279651889152 / 12154824699382558342731369386038682766819000244140625), ![1, 1, 6, 0]),
  ((-1161628739763707004715902729149892359979792839871740488301250871296 / 3375747308934818545968440488215137326145874118804931640625), ![1, 1, 6, 1]),
  ((27865534789818310691474046970590362682367383155882702620179038208 / 135029892357392741838737619528605493045834964752197265625), ![1, 1, 6, 2]),
  ((-154042821785969268514997282361616817582079002616868940908855296 / 5401195694295709673549504781144219721833398590087890625), ![1, 1, 6, 3]),
  ((-31541062129583063718533542924304915210031173201158257770496 / 486192987975302333709254775441547310672760009765625), ![1, 1, 7, 0]),
  ((24091419884334435090239566089601354777217165496440975781588369408 / 135029892357392741838737619528605493045834964752197265625), ![1, 1, 7, 1]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![1, 1, 7, 2]),
  ((310610283959965133636189513085593337813909461335472603136 / 19447719519012093348370191017661892426910400390625), ![1, 1, 8, 0]),
  ((-205390429047959024686663043148822423442772003489158587878473728 / 5401195694295709673549504781144219721833398590087890625), ![1, 1, 8, 1]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![1, 2, 0, 0]),
  ((46472447451129100796362700549383174629 / 130750618517404107666015625000000), ![1, 2, 0, 1]),
  ((-39839969875944134510626576767534828 / 81719136573377567291259765625), ![1, 2, 0, 2]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![1, 2, 0, 3]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![1, 2, 1, 0]),
  ((-608567215511584033977370130559161424319698 / 113478870406937891931171417236328125), ![1, 2, 1, 1]),
  ((29728182093430375293449821088912420788224 / 4539154816277515677246856689453125), ![1, 2, 1, 2]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![1, 2, 1, 3]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![1, 2, 2, 0]),
  ((1083064429579857531146561296741717806026255359488 / 31516373199248453788152306537628173828125), ![1, 2, 2, 1]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![1, 2, 2, 2]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![1, 2, 2, 3]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![1, 2, 3, 0]),
  ((-1059066253957163034816993843089915263634541701888999424 / 8753010812254073822129751942388935089111328125), ![1, 2, 3, 1]),
  ((37834719335160721147880169292887542231011195147517952 / 350120432490162952885190077695557403564453125), ![1, 2, 3, 2]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![1, 2, 3, 3]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![1, 2, 4, 0]),
  ((612847690304204369315324060816369249530819421073473877835776 / 2430964939876511668546273877207736553363800048828125), ![1, 2, 4, 1]),
  ((-17401263474453208654501790647082861026230457208642205646848 / 97238597595060466741850955088309462134552001953125), ![1, 2, 4, 2]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![1, 2, 4, 3]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![1, 2, 5, 0]),
  ((-1045250569779687839762471081158090917799864428228325453474717237248 / 3375747308934818545968440488215137326145874118804931640625), ![1, 2, 5, 1]),
  ((21211417569770915433832093755773982301116254206864681641657237504 / 135029892357392741838737619528605493045834964752197265625), ![1, 2, 5, 2]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![1, 2, 5, 3]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![1, 2, 6, 0]),
  ((27865534789818310691474046970590362682367383155882702620179038208 / 135029892357392741838737619528605493045834964752197265625), ![1, 2, 6, 1]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![1, 2, 6, 2]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![1, 2, 7, 0]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![1, 2, 7, 1]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![1, 3, 0, 0]),
  ((-22052368005609617914929031679357439 / 81719136573377567291259765625), ![1, 3, 0, 1]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![1, 3, 0, 2]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![1, 3, 1, 0]),
  ((16274125085424382745294501567178523245312 / 4539154816277515677246856689453125), ![1, 3, 1, 1]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![1, 3, 1, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![1, 3, 2, 0]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![1, 3, 2, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![1, 3, 2, 2]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![1, 3, 3, 0]),
  ((20150431381719138154541477153438426238254453228568576 / 350120432490162952885190077695557403564453125), ![1, 3, 3, 1]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![1, 3, 3, 2]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![1, 3, 4, 0]),
  ((-9108314839642023526059650119774031368418946256336872013824 / 97238597595060466741850955088309462134552001953125), ![1, 3, 4, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![1, 3, 4, 2]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![1, 3, 5, 0]),
  ((10875288420991448831289938369386206000925999793392464166442237952 / 135029892357392741838737619528605493045834964752197265625), ![1, 3, 5, 1]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![1, 3, 5, 2]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![1, 3, 6, 0]),
  ((-154042821785969268514997282361616817582079002616868940908855296 / 5401195694295709673549504781144219721833398590087890625), ![1, 3, 6, 1]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![1, 4, 0, 0]),
  ((203080562520902764719505852499712 / 3268765462935102691650390625), ![1, 4, 0, 1]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![1, 4, 1, 0]),
  ((-134286615805821911365243805953729560576 / 181566192651100627089874267578125), ![1, 4, 1, 1]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![1, 4, 2, 0]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![1, 4, 2, 1]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![1, 4, 3, 0]),
  ((-117433354792742334810914177844618561346843189444608 / 14004817299606518115407603107822296142578125), ![1, 4, 3, 1]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![1, 4, 4, 0]),
  ((38826285494995641704523689135699167226738682666934075392 / 3889543903802418669674038203532378485382080078125), ![1, 4, 4, 1]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![1, 4, 5, 0]),
  ((-25673803630994878085832880393602802930346500436144823484809216 / 5401195694295709673549504781144219721833398590087890625), ![1, 4, 5, 1]),
  ((94823515512003168267846320271 / 6943225000000000000000000), ![2, 0, 0, 0]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![2, 0, 0, 1]),
  ((5235321616360594377261346688733 / 37662791719238281250000000), ![2, 0, 0, 2]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![2, 0, 0, 3]),
  ((-12135386011841869865361627131311191 / 48208373400625000000000000000), ![2, 0, 1, 0]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![2, 0, 1, 1]),
  ((-32163390832448952136009900903410738 / 16343827314675513458251953125), ![2, 0, 1, 2]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![2, 0, 1, 3]),
  ((102872255906819254100131006357822984791 / 52300247406961643066406250000000), ![2, 0, 2, 0]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![2, 0, 2, 1]),
  ((52688200801056614113765605268757739890688 / 4539154816277515677246856689453125), ![2, 0, 2, 2]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![2, 0, 2, 3]),
  ((-960306654130131738856038844152453920533656 / 113478870406937891931171417236328125), ![2, 0, 3, 0]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![2, 0, 3, 1]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![2, 0, 3, 2]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![2, 0, 3, 3]),
  ((683326460222036985557589181451231383575041670144 / 31516373199248453788152306537628173828125), ![2, 0, 4, 0]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![2, 0, 4, 1]),
  ((22616574809996693315744262167427736483752164538187776 / 350120432490162952885190077695557403564453125), ![2, 0, 4, 2]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![2, 0, 4, 3]),
  ((-1449450504524053716897157291086929880675689669456166912 / 43765054061270369110648759711944675445556640625), ![2, 0, 5, 0]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![2, 0, 5, 1]),
  ((-29631756546915784618764434534060886685341986769115281358848 / 486192987975302333709254775441547310672760009765625), ![2, 0, 5, 2]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![2, 0, 5, 3]),
  ((48932364762409719373292701855839438335750896040804352 / 1750602162450814764425950388477787017822265625), ![2, 0, 6, 0]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![2, 0, 6, 1]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![2, 0, 6, 2]),
  ((-704600128756454008865485067067711368081059136667648 / 70024086498032590577038015539111480712890625), ![2, 0, 7, 0]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![2, 0, 7, 1]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![2, 1, 0, 0]),
  ((46472447451129100796362700549383174629 / 130750618517404107666015625000000), ![2, 1, 0, 1]),
  ((-39839969875944134510626576767534828 / 81719136573377567291259765625), ![2, 1, 0, 2]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![2, 1, 0, 3]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![2, 1, 1, 0]),
  ((-608567215511584033977370130559161424319698 / 113478870406937891931171417236328125), ![2, 1, 1, 1]),
  ((29728182093430375293449821088912420788224 / 4539154816277515677246856689453125), ![2, 1, 1, 2]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![2, 1, 1, 3]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![2, 1, 2, 0]),
  ((1083064429579857531146561296741717806026255359488 / 31516373199248453788152306537628173828125), ![2, 1, 2, 1]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![2, 1, 2, 2]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![2, 1, 2, 3]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![2, 1, 3, 0]),
  ((-1059066253957163034816993843089915263634541701888999424 / 8753010812254073822129751942388935089111328125), ![2, 1, 3, 1]),
  ((37834719335160721147880169292887542231011195147517952 / 350120432490162952885190077695557403564453125), ![2, 1, 3, 2]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![2, 1, 3, 3]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![2, 1, 4, 0]),
  ((612847690304204369315324060816369249530819421073473877835776 / 2430964939876511668546273877207736553363800048828125), ![2, 1, 4, 1]),
  ((-17401263474453208654501790647082861026230457208642205646848 / 97238597595060466741850955088309462134552001953125), ![2, 1, 4, 2]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![2, 1, 4, 3]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![2, 1, 5, 0]),
  ((-1045250569779687839762471081158090917799864428228325453474717237248 / 3375747308934818545968440488215137326145874118804931640625), ![2, 1, 5, 1]),
  ((21211417569770915433832093755773982301116254206864681641657237504 / 135029892357392741838737619528605493045834964752197265625), ![2, 1, 5, 2]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![2, 1, 5, 3]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![2, 1, 6, 0]),
  ((27865534789818310691474046970590362682367383155882702620179038208 / 135029892357392741838737619528605493045834964752197265625), ![2, 1, 6, 1]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![2, 1, 6, 2]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![2, 1, 7, 0]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![2, 1, 7, 1]),
  ((5235321616360594377261346688733 / 37662791719238281250000000), ![2, 2, 0, 0]),
  ((-39839969875944134510626576767534828 / 81719136573377567291259765625), ![2, 2, 0, 1]),
  ((1218483375125416588317035114998272 / 3268765462935102691650390625), ![2, 2, 0, 2]),
  ((-32163390832448952136009900903410738 / 16343827314675513458251953125), ![2, 2, 1, 0]),
  ((29728182093430375293449821088912420788224 / 4539154816277515677246856689453125), ![2, 2, 1, 1]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![2, 2, 1, 2]),
  ((52688200801056614113765605268757739890688 / 4539154816277515677246856689453125), ![2, 2, 2, 0]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![2, 2, 2, 1]),
  ((1065561073540417526957336834391501173661106176 / 50426197118797526061043690460205078125), ![2, 2, 2, 2]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![2, 2, 3, 0]),
  ((37834719335160721147880169292887542231011195147517952 / 350120432490162952885190077695557403564453125), ![2, 2, 3, 1]),
  ((-704600128756454008865485067067711368081059136667648 / 14004817299606518115407603107822296142578125), ![2, 2, 3, 2]),
  ((22616574809996693315744262167427736483752164538187776 / 350120432490162952885190077695557403564453125), ![2, 2, 4, 0]),
  ((-17401263474453208654501790647082861026230457208642205646848 / 97238597595060466741850955088309462134552001953125), ![2, 2, 4, 1]),
  ((232957712969973850227142134814195003360432096001604452352 / 3889543903802418669674038203532378485382080078125), ![2, 2, 4, 2]),
  ((-29631756546915784618764434534060886685341986769115281358848 / 486192987975302333709254775441547310672760009765625), ![2, 2, 5, 0]),
  ((21211417569770915433832093755773982301116254206864681641657237504 / 135029892357392741838737619528605493045834964752197265625), ![2, 2, 5, 1]),
  ((-154042821785969268514997282361616817582079002616868940908855296 / 5401195694295709673549504781144219721833398590087890625), ![2, 2, 5, 2]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![2, 2, 6, 0]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![2, 2, 6, 1]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![2, 3, 0, 0]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![2, 3, 0, 1]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![2, 3, 1, 0]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![2, 3, 1, 1]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![2, 3, 2, 0]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![2, 3, 2, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![2, 3, 3, 0]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![2, 3, 3, 1]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![2, 3, 4, 0]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![2, 3, 4, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![2, 3, 5, 0]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![2, 3, 5, 1]),
  ((-1387623445141895189988108601 / 69432250000000000000000), ![3, 0, 0, 0]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![3, 0, 0, 1]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![3, 0, 0, 2]),
  ((4574885513336962736652521819793 / 15065116687695312500000000), ![3, 0, 1, 0]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![3, 0, 1, 1]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![3, 0, 1, 2]),
  ((-31310437605393931872163603585174728 / 16343827314675513458251953125), ![3, 0, 2, 0]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![3, 0, 2, 1]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![3, 0, 2, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![3, 0, 3, 0]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![3, 0, 3, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![3, 0, 3, 2]),
  ((-15236667167022915876147434210340466994421497856 / 1260654927969938151526092261505126953125), ![3, 0, 4, 0]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![3, 0, 4, 1]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![3, 0, 4, 2]),
  ((21172861118108567302683271139671109223866927507570688 / 1750602162450814764425950388477787017822265625), ![3, 0, 5, 0]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![3, 0, 5, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![3, 0, 5, 2]),
  ((-352300064378227004432742533533855684040529568333824 / 70024086498032590577038015539111480712890625), ![3, 0, 6, 0]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![3, 0, 6, 1]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![3, 1, 0, 0]),
  ((-22052368005609617914929031679357439 / 81719136573377567291259765625), ![3, 1, 0, 1]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![3, 1, 0, 2]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![3, 1, 1, 0]),
  ((16274125085424382745294501567178523245312 / 4539154816277515677246856689453125), ![3, 1, 1, 1]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![3, 1, 1, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![3, 1, 2, 0]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![3, 1, 2, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![3, 1, 2, 2]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![3, 1, 3, 0]),
  ((20150431381719138154541477153438426238254453228568576 / 350120432490162952885190077695557403564453125), ![3, 1, 3, 1]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![3, 1, 3, 2]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![3, 1, 4, 0]),
  ((-9108314839642023526059650119774031368418946256336872013824 / 97238597595060466741850955088309462134552001953125), ![3, 1, 4, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![3, 1, 4, 2]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![3, 1, 5, 0]),
  ((10875288420991448831289938369386206000925999793392464166442237952 / 135029892357392741838737619528605493045834964752197265625), ![3, 1, 5, 1]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![3, 1, 5, 2]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![3, 1, 6, 0]),
  ((-154042821785969268514997282361616817582079002616868940908855296 / 5401195694295709673549504781144219721833398590087890625), ![3, 1, 6, 1]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![3, 2, 0, 0]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![3, 2, 0, 1]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![3, 2, 1, 0]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![3, 2, 1, 1]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![3, 2, 2, 0]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![3, 2, 2, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![3, 2, 3, 0]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![3, 2, 3, 1]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![3, 2, 4, 0]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![3, 2, 4, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![3, 2, 5, 0]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![3, 2, 5, 1]),
  ((118899377274903168305943 / 10848789062500000000), ![4, 0, 0, 0]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![4, 0, 0, 1]),
  ((-307117091501074883734250769 / 2353924482452392578125), ![4, 0, 1, 0]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![4, 0, 1, 1]),
  ((406161125041805529439011704999424 / 653753092587020538330078125), ![4, 0, 2, 0]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![4, 0, 2, 1]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![4, 0, 3, 0]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![4, 0, 3, 1]),
  ((88796756128368127246444736199291764471758848 / 50426197118797526061043690460205078125), ![4, 0, 4, 0]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![4, 0, 4, 1]),
  ((-58716677396371167405457088922309280673421594722304 / 70024086498032590577038015539111480712890625), ![4, 0, 5, 0]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![4, 0, 5, 1]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![4, 1, 0, 0]),
  ((203080562520902764719505852499712 / 3268765462935102691650390625), ![4, 1, 0, 1]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![4, 1, 1, 0]),
  ((-134286615805821911365243805953729560576 / 181566192651100627089874267578125), ![4, 1, 1, 1]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![4, 1, 2, 0]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![4, 1, 2, 1]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![4, 1, 3, 0]),
  ((-117433354792742334810914177844618561346843189444608 / 14004817299606518115407603107822296142578125), ![4, 1, 3, 1]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![4, 1, 4, 0]),
  ((38826285494995641704523689135699167226738682666934075392 / 3889543903802418669674038203532378485382080078125), ![4, 1, 4, 1]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![4, 1, 5, 0]),
  ((-25673803630994878085832880393602802930346500436144823484809216 / 5401195694295709673549504781144219721833398590087890625), ![4, 1, 5, 1])] (100 / 287) (5 / 12) =
      (16487662677647245150386269410491254939741116999396880332210228083791 /
        272060732017661418083752676575788695201752623181848576000000000000000000 : ℚ) := by
    decide +kernel
  rw [h]
  norm_num

/-- The degree two corner majorant has this exact ordered chamber moment. -/
theorem corner_chamber_integral :
    (∫ x in domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)),
        ((221 / 100 : ℝ) - ∑ j, x j - x 2) ^ 3 *
          (reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 0) *
            reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 1) *
            reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 2) ^ 5 *
            reciprocalUpper 2 (2635 / 6888 : ℝ) (47 / 527 : ℝ) (x 3))) =
      (16487662677647245150386269410491254939741116999396880332210228083791 /
        272060732017661418083752676575788695201752623181848576000000000000000000 : ℝ) := by
  have h := integral_listEvalN (d := 4) [
  ((4713531897800356998004981 / 10000000000000000000000), ![0, 0, 0, 0]),
  ((-2877813936371015535600216291747 / 694322500000000000000000000), ![0, 0, 0, 1]),
  ((94823515512003168267846320271 / 6943225000000000000000000), ![0, 0, 0, 2]),
  ((-1387623445141895189988108601 / 69432250000000000000000), ![0, 0, 0, 3]),
  ((118899377274903168305943 / 10848789062500000000), ![0, 0, 0, 4]),
  ((-809323802800954891936303084071 / 69432250000000000000000000), ![0, 0, 1, 0]),
  ((215917944315156567982990078192477851 / 2410418670031250000000000000000), ![0, 0, 1, 1]),
  ((-12135386011841869865361627131311191 / 48208373400625000000000000000), ![0, 0, 1, 2]),
  ((4574885513336962736652521819793 / 15065116687695312500000000), ![0, 0, 1, 3]),
  ((-307117091501074883734250769 / 2353924482452392578125), ![0, 0, 1, 4]),
  ((300159687932147496366676702972232907 / 2410418670031250000000000000000), ![0, 0, 2, 0]),
  ((-139027446969602147320878176151500531128959 / 167360791702277257812500000000000000), ![0, 0, 2, 1]),
  ((102872255906819254100131006357822984791 / 52300247406961643066406250000000), ![0, 0, 2, 2]),
  ((-31310437605393931872163603585174728 / 16343827314675513458251953125), ![0, 0, 2, 3]),
  ((406161125041805529439011704999424 / 653753092587020538330078125), ![0, 0, 2, 4]),
  ((-62824216566514857264856651526700047436917 / 83680395851138628906250000000000000), ![0, 0, 3, 0]),
  ((783996769272503233013344984323536807833872147 / 181566192651100627089874267578125000000), ![0, 0, 3, 1]),
  ((-960306654130131738856038844152453920533656 / 113478870406937891931171417236328125), ![0, 0, 3, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![0, 0, 3, 3]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![0, 0, 3, 4]),
  ((253734052276219552847611404152848341332572143 / 90783096325550313544937133789062500000), ![0, 0, 4, 0]),
  ((-10841110941673845129238595119675345427357171710752 / 787909329981211344703807663440704345703125), ![0, 0, 4, 1]),
  ((683326460222036985557589181451231383575041670144 / 31516373199248453788152306537628173828125), ![0, 0, 4, 2]),
  ((-15236667167022915876147434210340466994421497856 / 1260654927969938151526092261505126953125), ![0, 0, 4, 3]),
  ((88796756128368127246444736199291764471758848 / 50426197118797526061043690460205078125), ![0, 0, 4, 4]),
  ((-25933071476258924313070434061632625281795691084752 / 3939546649906056723519038317203521728515625), ![0, 0, 5, 0]),
  ((30101273322897957436409189267392972639255283798021584896 / 1094126351531759227766218992798616886138916015625), ![0, 0, 5, 1]),
  ((-1449450504524053716897157291086929880675689669456166912 / 43765054061270369110648759711944675445556640625), ![0, 0, 5, 2]),
  ((21172861118108567302683271139671109223866927507570688 / 1750602162450814764425950388477787017822265625), ![0, 0, 5, 3]),
  ((-58716677396371167405457088922309280673421594722304 / 70024086498032590577038015539111480712890625), ![0, 0, 5, 4]),
  ((1510405202593865521327140065708583473841251954688 / 157581865996242268940761532688140869140625), ![0, 0, 6, 0]),
  ((-1473708767507585798438191916742496681960643454768513024 / 43765054061270369110648759711944675445556640625), ![0, 0, 6, 1]),
  ((48932364762409719373292701855839438335750896040804352 / 1750602162450814764425950388477787017822265625), ![0, 0, 6, 2]),
  ((-352300064378227004432742533533855684040529568333824 / 70024086498032590577038015539111480712890625), ![0, 0, 6, 3]),
  ((-49758082411751129418122397746244860838922420224 / 6303274639849690757630461307525634765625), ![0, 0, 7, 0]),
  ((40300862763438276309082954306876852476508906457137152 / 1750602162450814764425950388477787017822265625), ![0, 0, 7, 1]),
  ((-704600128756454008865485067067711368081059136667648 / 70024086498032590577038015539111480712890625), ![0, 0, 7, 2]),
  ((710374049026945017971557889594334115774070784 / 252130985593987630305218452301025390625), ![0, 0, 8, 0]),
  ((-469733419170969339243656711378474245387372757778432 / 70024086498032590577038015539111480712890625), ![0, 0, 8, 1]),
  ((-2877813936371015535600216291747 / 694322500000000000000000000), ![0, 1, 0, 0]),
  ((722786838488758849749093174246429207 / 24104186700312500000000000000000), ![0, 1, 0, 1]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![0, 1, 0, 2]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![0, 1, 0, 3]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![0, 1, 0, 4]),
  ((215917944315156567982990078192477851 / 2410418670031250000000000000000), ![0, 1, 1, 0]),
  ((-95317339188475088448321790477226314614687 / 167360791702277257812500000000000000), ![0, 1, 1, 1]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![0, 1, 1, 2]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![0, 1, 1, 3]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![0, 1, 1, 4]),
  ((-139027446969602147320878176151500531128959 / 167360791702277257812500000000000000), ![0, 1, 2, 0]),
  ((842433674708732483702109803330264807985175647 / 181566192651100627089874267578125000000), ![0, 1, 2, 1]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![0, 1, 2, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![0, 1, 2, 3]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![0, 1, 2, 4]),
  ((783996769272503233013344984323536807833872147 / 181566192651100627089874267578125000000), ![0, 1, 3, 0]),
  ((-16688499932795353841213178046563429767145345170904 / 787909329981211344703807663440704345703125), ![0, 1, 3, 1]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![0, 1, 3, 2]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![0, 1, 3, 3]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![0, 1, 3, 4]),
  ((-10841110941673845129238595119675345427357171710752 / 787909329981211344703807663440704345703125), ![0, 1, 4, 0]),
  ((12956008088915316331972965761822151652881545849831632896 / 218825270306351845553243798559723377227783203125), ![0, 1, 4, 1]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![0, 1, 4, 2]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![0, 1, 4, 3]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![0, 1, 4, 4]),
  ((30101273322897957436409189267392972639255283798021584896 / 1094126351531759227766218992798616886138916015625), ![0, 1, 5, 0]),
  ((-31466929389096119628516043956770372864903759694518984535441408 / 303870617484563958568284234650967069170475006103515625), ![0, 1, 5, 1]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![0, 1, 5, 2]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![0, 1, 5, 3]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![0, 1, 5, 4]),
  ((-1473708767507585798438191916742496681960643454768513024 / 43765054061270369110648759711944675445556640625), ![0, 1, 6, 0]),
  ((1339919876481541959742501058873287123135799348253279651889152 / 12154824699382558342731369386038682766819000244140625), ![0, 1, 6, 1]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![0, 1, 6, 2]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![0, 1, 6, 3]),
  ((40300862763438276309082954306876852476508906457137152 / 1750602162450814764425950388477787017822265625), ![0, 1, 7, 0]),
  ((-31541062129583063718533542924304915210031173201158257770496 / 486192987975302333709254775441547310672760009765625), ![0, 1, 7, 1]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![0, 1, 7, 2]),
  ((-469733419170969339243656711378474245387372757778432 / 70024086498032590577038015539111480712890625), ![0, 1, 8, 0]),
  ((310610283959965133636189513085593337813909461335472603136 / 19447719519012093348370191017661892426910400390625), ![0, 1, 8, 1]),
  ((94823515512003168267846320271 / 6943225000000000000000000), ![0, 2, 0, 0]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![0, 2, 0, 1]),
  ((5235321616360594377261346688733 / 37662791719238281250000000), ![0, 2, 0, 2]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![0, 2, 0, 3]),
  ((-12135386011841869865361627131311191 / 48208373400625000000000000000), ![0, 2, 1, 0]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![0, 2, 1, 1]),
  ((-32163390832448952136009900903410738 / 16343827314675513458251953125), ![0, 2, 1, 2]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![0, 2, 1, 3]),
  ((102872255906819254100131006357822984791 / 52300247406961643066406250000000), ![0, 2, 2, 0]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![0, 2, 2, 1]),
  ((52688200801056614113765605268757739890688 / 4539154816277515677246856689453125), ![0, 2, 2, 2]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![0, 2, 2, 3]),
  ((-960306654130131738856038844152453920533656 / 113478870406937891931171417236328125), ![0, 2, 3, 0]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![0, 2, 3, 1]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![0, 2, 3, 2]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![0, 2, 3, 3]),
  ((683326460222036985557589181451231383575041670144 / 31516373199248453788152306537628173828125), ![0, 2, 4, 0]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![0, 2, 4, 1]),
  ((22616574809996693315744262167427736483752164538187776 / 350120432490162952885190077695557403564453125), ![0, 2, 4, 2]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![0, 2, 4, 3]),
  ((-1449450504524053716897157291086929880675689669456166912 / 43765054061270369110648759711944675445556640625), ![0, 2, 5, 0]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![0, 2, 5, 1]),
  ((-29631756546915784618764434534060886685341986769115281358848 / 486192987975302333709254775441547310672760009765625), ![0, 2, 5, 2]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![0, 2, 5, 3]),
  ((48932364762409719373292701855839438335750896040804352 / 1750602162450814764425950388477787017822265625), ![0, 2, 6, 0]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![0, 2, 6, 1]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![0, 2, 6, 2]),
  ((-704600128756454008865485067067711368081059136667648 / 70024086498032590577038015539111480712890625), ![0, 2, 7, 0]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![0, 2, 7, 1]),
  ((-1387623445141895189988108601 / 69432250000000000000000), ![0, 3, 0, 0]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![0, 3, 0, 1]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![0, 3, 0, 2]),
  ((4574885513336962736652521819793 / 15065116687695312500000000), ![0, 3, 1, 0]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![0, 3, 1, 1]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![0, 3, 1, 2]),
  ((-31310437605393931872163603585174728 / 16343827314675513458251953125), ![0, 3, 2, 0]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![0, 3, 2, 1]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![0, 3, 2, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![0, 3, 3, 0]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![0, 3, 3, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![0, 3, 3, 2]),
  ((-15236667167022915876147434210340466994421497856 / 1260654927969938151526092261505126953125), ![0, 3, 4, 0]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![0, 3, 4, 1]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![0, 3, 4, 2]),
  ((21172861118108567302683271139671109223866927507570688 / 1750602162450814764425950388477787017822265625), ![0, 3, 5, 0]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![0, 3, 5, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![0, 3, 5, 2]),
  ((-352300064378227004432742533533855684040529568333824 / 70024086498032590577038015539111480712890625), ![0, 3, 6, 0]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![0, 3, 6, 1]),
  ((118899377274903168305943 / 10848789062500000000), ![0, 4, 0, 0]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![0, 4, 0, 1]),
  ((-307117091501074883734250769 / 2353924482452392578125), ![0, 4, 1, 0]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![0, 4, 1, 1]),
  ((406161125041805529439011704999424 / 653753092587020538330078125), ![0, 4, 2, 0]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![0, 4, 2, 1]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![0, 4, 3, 0]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![0, 4, 3, 1]),
  ((88796756128368127246444736199291764471758848 / 50426197118797526061043690460205078125), ![0, 4, 4, 0]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![0, 4, 4, 1]),
  ((-58716677396371167405457088922309280673421594722304 / 70024086498032590577038015539111480712890625), ![0, 4, 5, 0]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![0, 4, 5, 1]),
  ((-2877813936371015535600216291747 / 694322500000000000000000000), ![1, 0, 0, 0]),
  ((722786838488758849749093174246429207 / 24104186700312500000000000000000), ![1, 0, 0, 1]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![1, 0, 0, 2]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![1, 0, 0, 3]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![1, 0, 0, 4]),
  ((215917944315156567982990078192477851 / 2410418670031250000000000000000), ![1, 0, 1, 0]),
  ((-95317339188475088448321790477226314614687 / 167360791702277257812500000000000000), ![1, 0, 1, 1]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![1, 0, 1, 2]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![1, 0, 1, 3]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![1, 0, 1, 4]),
  ((-139027446969602147320878176151500531128959 / 167360791702277257812500000000000000), ![1, 0, 2, 0]),
  ((842433674708732483702109803330264807985175647 / 181566192651100627089874267578125000000), ![1, 0, 2, 1]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![1, 0, 2, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![1, 0, 2, 3]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![1, 0, 2, 4]),
  ((783996769272503233013344984323536807833872147 / 181566192651100627089874267578125000000), ![1, 0, 3, 0]),
  ((-16688499932795353841213178046563429767145345170904 / 787909329981211344703807663440704345703125), ![1, 0, 3, 1]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![1, 0, 3, 2]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![1, 0, 3, 3]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![1, 0, 3, 4]),
  ((-10841110941673845129238595119675345427357171710752 / 787909329981211344703807663440704345703125), ![1, 0, 4, 0]),
  ((12956008088915316331972965761822151652881545849831632896 / 218825270306351845553243798559723377227783203125), ![1, 0, 4, 1]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![1, 0, 4, 2]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![1, 0, 4, 3]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![1, 0, 4, 4]),
  ((30101273322897957436409189267392972639255283798021584896 / 1094126351531759227766218992798616886138916015625), ![1, 0, 5, 0]),
  ((-31466929389096119628516043956770372864903759694518984535441408 / 303870617484563958568284234650967069170475006103515625), ![1, 0, 5, 1]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![1, 0, 5, 2]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![1, 0, 5, 3]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![1, 0, 5, 4]),
  ((-1473708767507585798438191916742496681960643454768513024 / 43765054061270369110648759711944675445556640625), ![1, 0, 6, 0]),
  ((1339919876481541959742501058873287123135799348253279651889152 / 12154824699382558342731369386038682766819000244140625), ![1, 0, 6, 1]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![1, 0, 6, 2]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![1, 0, 6, 3]),
  ((40300862763438276309082954306876852476508906457137152 / 1750602162450814764425950388477787017822265625), ![1, 0, 7, 0]),
  ((-31541062129583063718533542924304915210031173201158257770496 / 486192987975302333709254775441547310672760009765625), ![1, 0, 7, 1]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![1, 0, 7, 2]),
  ((-469733419170969339243656711378474245387372757778432 / 70024086498032590577038015539111480712890625), ![1, 0, 8, 0]),
  ((310610283959965133636189513085593337813909461335472603136 / 19447719519012093348370191017661892426910400390625), ![1, 0, 8, 1]),
  ((722786838488758849749093174246429207 / 24104186700312500000000000000000), ![1, 1, 0, 0]),
  ((-297358689175994887787025816154593015472059 / 1673607917022772578125000000000000000), ![1, 1, 0, 1]),
  ((46472447451129100796362700549383174629 / 130750618517404107666015625000000), ![1, 1, 0, 2]),
  ((-22052368005609617914929031679357439 / 81719136573377567291259765625), ![1, 1, 0, 3]),
  ((203080562520902764719505852499712 / 3268765462935102691650390625), ![1, 1, 0, 4]),
  ((-95317339188475088448321790477226314614687 / 167360791702277257812500000000000000), ![1, 1, 1, 0]),
  ((1100568601871825164403570132547857602115926467 / 363132385302201254179748535156250000000), ![1, 1, 1, 1]),
  ((-608567215511584033977370130559161424319698 / 113478870406937891931171417236328125), ![1, 1, 1, 2]),
  ((16274125085424382745294501567178523245312 / 4539154816277515677246856689453125), ![1, 1, 1, 3]),
  ((-134286615805821911365243805953729560576 / 181566192651100627089874267578125), ![1, 1, 1, 4]),
  ((842433674708732483702109803330264807985175647 / 181566192651100627089874267578125000000), ![1, 1, 2, 0]),
  ((-17538986965741293429275365410480008276088801970404 / 787909329981211344703807663440704345703125), ![1, 1, 2, 1]),
  ((1083064429579857531146561296741717806026255359488 / 31516373199248453788152306537628173828125), ![1, 1, 2, 2]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![1, 1, 2, 3]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![1, 1, 2, 4]),
  ((-16688499932795353841213178046563429767145345170904 / 787909329981211344703807663440704345703125), ![1, 1, 3, 0]),
  ((20069915067447354819466155226493728504046930870119636992 / 218825270306351845553243798559723377227783203125), ![1, 1, 3, 1]),
  ((-1059066253957163034816993843089915263634541701888999424 / 8753010812254073822129751942388935089111328125), ![1, 1, 3, 2]),
  ((20150431381719138154541477153438426238254453228568576 / 350120432490162952885190077695557403564453125), ![1, 1, 3, 3]),
  ((-117433354792742334810914177844618561346843189444608 / 14004817299606518115407603107822296142578125), ![1, 1, 3, 4]),
  ((12956008088915316331972965761822151652881545849831632896 / 218825270306351845553243798559723377227783203125), ![1, 1, 4, 0]),
  ((-14042869244798514097369006002172825487647996078519564217745408 / 60774123496912791713656846930193413834095001220703125), ![1, 1, 4, 1]),
  ((612847690304204369315324060816369249530819421073473877835776 / 2430964939876511668546273877207736553363800048828125), ![1, 1, 4, 2]),
  ((-9108314839642023526059650119774031368418946256336872013824 / 97238597595060466741850955088309462134552001953125), ![1, 1, 4, 3]),
  ((38826285494995641704523689135699167226738682666934075392 / 3889543903802418669674038203532378485382080078125), ![1, 1, 4, 4]),
  ((-31466929389096119628516043956770372864903759694518984535441408 / 303870617484563958568284234650967069170475006103515625), ![1, 1, 5, 0]),
  ((30613446226165503421535611292935002436447153451049524441940737654784 / 84393682723370463649211012205378433153646852970123291015625), ![1, 1, 5, 1]),
  ((-1045250569779687839762471081158090917799864428228325453474717237248 / 3375747308934818545968440488215137326145874118804931640625), ![1, 1, 5, 2]),
  ((10875288420991448831289938369386206000925999793392464166442237952 / 135029892357392741838737619528605493045834964752197265625), ![1, 1, 5, 3]),
  ((-25673803630994878085832880393602802930346500436144823484809216 / 5401195694295709673549504781144219721833398590087890625), ![1, 1, 5, 4]),
  ((1339919876481541959742501058873287123135799348253279651889152 / 12154824699382558342731369386038682766819000244140625), ![1, 1, 6, 0]),
  ((-1161628739763707004715902729149892359979792839871740488301250871296 / 3375747308934818545968440488215137326145874118804931640625), ![1, 1, 6, 1]),
  ((27865534789818310691474046970590362682367383155882702620179038208 / 135029892357392741838737619528605493045834964752197265625), ![1, 1, 6, 2]),
  ((-154042821785969268514997282361616817582079002616868940908855296 / 5401195694295709673549504781144219721833398590087890625), ![1, 1, 6, 3]),
  ((-31541062129583063718533542924304915210031173201158257770496 / 486192987975302333709254775441547310672760009765625), ![1, 1, 7, 0]),
  ((24091419884334435090239566089601354777217165496440975781588369408 / 135029892357392741838737619528605493045834964752197265625), ![1, 1, 7, 1]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![1, 1, 7, 2]),
  ((310610283959965133636189513085593337813909461335472603136 / 19447719519012093348370191017661892426910400390625), ![1, 1, 8, 0]),
  ((-205390429047959024686663043148822423442772003489158587878473728 / 5401195694295709673549504781144219721833398590087890625), ![1, 1, 8, 1]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![1, 2, 0, 0]),
  ((46472447451129100796362700549383174629 / 130750618517404107666015625000000), ![1, 2, 0, 1]),
  ((-39839969875944134510626576767534828 / 81719136573377567291259765625), ![1, 2, 0, 2]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![1, 2, 0, 3]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![1, 2, 1, 0]),
  ((-608567215511584033977370130559161424319698 / 113478870406937891931171417236328125), ![1, 2, 1, 1]),
  ((29728182093430375293449821088912420788224 / 4539154816277515677246856689453125), ![1, 2, 1, 2]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![1, 2, 1, 3]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![1, 2, 2, 0]),
  ((1083064429579857531146561296741717806026255359488 / 31516373199248453788152306537628173828125), ![1, 2, 2, 1]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![1, 2, 2, 2]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![1, 2, 2, 3]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![1, 2, 3, 0]),
  ((-1059066253957163034816993843089915263634541701888999424 / 8753010812254073822129751942388935089111328125), ![1, 2, 3, 1]),
  ((37834719335160721147880169292887542231011195147517952 / 350120432490162952885190077695557403564453125), ![1, 2, 3, 2]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![1, 2, 3, 3]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![1, 2, 4, 0]),
  ((612847690304204369315324060816369249530819421073473877835776 / 2430964939876511668546273877207736553363800048828125), ![1, 2, 4, 1]),
  ((-17401263474453208654501790647082861026230457208642205646848 / 97238597595060466741850955088309462134552001953125), ![1, 2, 4, 2]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![1, 2, 4, 3]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![1, 2, 5, 0]),
  ((-1045250569779687839762471081158090917799864428228325453474717237248 / 3375747308934818545968440488215137326145874118804931640625), ![1, 2, 5, 1]),
  ((21211417569770915433832093755773982301116254206864681641657237504 / 135029892357392741838737619528605493045834964752197265625), ![1, 2, 5, 2]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![1, 2, 5, 3]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![1, 2, 6, 0]),
  ((27865534789818310691474046970590362682367383155882702620179038208 / 135029892357392741838737619528605493045834964752197265625), ![1, 2, 6, 1]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![1, 2, 6, 2]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![1, 2, 7, 0]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![1, 2, 7, 1]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![1, 3, 0, 0]),
  ((-22052368005609617914929031679357439 / 81719136573377567291259765625), ![1, 3, 0, 1]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![1, 3, 0, 2]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![1, 3, 1, 0]),
  ((16274125085424382745294501567178523245312 / 4539154816277515677246856689453125), ![1, 3, 1, 1]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![1, 3, 1, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![1, 3, 2, 0]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![1, 3, 2, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![1, 3, 2, 2]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![1, 3, 3, 0]),
  ((20150431381719138154541477153438426238254453228568576 / 350120432490162952885190077695557403564453125), ![1, 3, 3, 1]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![1, 3, 3, 2]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![1, 3, 4, 0]),
  ((-9108314839642023526059650119774031368418946256336872013824 / 97238597595060466741850955088309462134552001953125), ![1, 3, 4, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![1, 3, 4, 2]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![1, 3, 5, 0]),
  ((10875288420991448831289938369386206000925999793392464166442237952 / 135029892357392741838737619528605493045834964752197265625), ![1, 3, 5, 1]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![1, 3, 5, 2]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![1, 3, 6, 0]),
  ((-154042821785969268514997282361616817582079002616868940908855296 / 5401195694295709673549504781144219721833398590087890625), ![1, 3, 6, 1]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![1, 4, 0, 0]),
  ((203080562520902764719505852499712 / 3268765462935102691650390625), ![1, 4, 0, 1]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![1, 4, 1, 0]),
  ((-134286615805821911365243805953729560576 / 181566192651100627089874267578125), ![1, 4, 1, 1]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![1, 4, 2, 0]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![1, 4, 2, 1]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![1, 4, 3, 0]),
  ((-117433354792742334810914177844618561346843189444608 / 14004817299606518115407603107822296142578125), ![1, 4, 3, 1]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![1, 4, 4, 0]),
  ((38826285494995641704523689135699167226738682666934075392 / 3889543903802418669674038203532378485382080078125), ![1, 4, 4, 1]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![1, 4, 5, 0]),
  ((-25673803630994878085832880393602802930346500436144823484809216 / 5401195694295709673549504781144219721833398590087890625), ![1, 4, 5, 1]),
  ((94823515512003168267846320271 / 6943225000000000000000000), ![2, 0, 0, 0]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![2, 0, 0, 1]),
  ((5235321616360594377261346688733 / 37662791719238281250000000), ![2, 0, 0, 2]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![2, 0, 0, 3]),
  ((-12135386011841869865361627131311191 / 48208373400625000000000000000), ![2, 0, 1, 0]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![2, 0, 1, 1]),
  ((-32163390832448952136009900903410738 / 16343827314675513458251953125), ![2, 0, 1, 2]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![2, 0, 1, 3]),
  ((102872255906819254100131006357822984791 / 52300247406961643066406250000000), ![2, 0, 2, 0]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![2, 0, 2, 1]),
  ((52688200801056614113765605268757739890688 / 4539154816277515677246856689453125), ![2, 0, 2, 2]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![2, 0, 2, 3]),
  ((-960306654130131738856038844152453920533656 / 113478870406937891931171417236328125), ![2, 0, 3, 0]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![2, 0, 3, 1]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![2, 0, 3, 2]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![2, 0, 3, 3]),
  ((683326460222036985557589181451231383575041670144 / 31516373199248453788152306537628173828125), ![2, 0, 4, 0]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![2, 0, 4, 1]),
  ((22616574809996693315744262167427736483752164538187776 / 350120432490162952885190077695557403564453125), ![2, 0, 4, 2]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![2, 0, 4, 3]),
  ((-1449450504524053716897157291086929880675689669456166912 / 43765054061270369110648759711944675445556640625), ![2, 0, 5, 0]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![2, 0, 5, 1]),
  ((-29631756546915784618764434534060886685341986769115281358848 / 486192987975302333709254775441547310672760009765625), ![2, 0, 5, 2]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![2, 0, 5, 3]),
  ((48932364762409719373292701855839438335750896040804352 / 1750602162450814764425950388477787017822265625), ![2, 0, 6, 0]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![2, 0, 6, 1]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![2, 0, 6, 2]),
  ((-704600128756454008865485067067711368081059136667648 / 70024086498032590577038015539111480712890625), ![2, 0, 7, 0]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![2, 0, 7, 1]),
  ((-37163732564728947697766819311596627 / 482083734006250000000000000000), ![2, 1, 0, 0]),
  ((46472447451129100796362700549383174629 / 130750618517404107666015625000000), ![2, 1, 0, 1]),
  ((-39839969875944134510626576767534828 / 81719136573377567291259765625), ![2, 1, 0, 2]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![2, 1, 0, 3]),
  ((131952268650623484416179337448125531931 / 104600494813923286132812500000000), ![2, 1, 1, 0]),
  ((-608567215511584033977370130559161424319698 / 113478870406937891931171417236328125), ![2, 1, 1, 1]),
  ((29728182093430375293449821088912420788224 / 4539154816277515677246856689453125), ![2, 1, 1, 2]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![2, 1, 1, 3]),
  ((-995840131149646297284704090336909243727156 / 113478870406937891931171417236328125), ![2, 1, 2, 0]),
  ((1083064429579857531146561296741717806026255359488 / 31516373199248453788152306537628173828125), ![2, 1, 2, 1]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![2, 1, 2, 2]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![2, 1, 2, 3]),
  ((1059567988967657568414723260032739092475199871488 / 31516373199248453788152306537628173828125), ![2, 1, 3, 0]),
  ((-1059066253957163034816993843089915263634541701888999424 / 8753010812254073822129751942388935089111328125), ![2, 1, 3, 1]),
  ((37834719335160721147880169292887542231011195147517952 / 350120432490162952885190077695557403564453125), ![2, 1, 3, 2]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![2, 1, 3, 3]),
  ((-669905211267880216526188284720504042978500371255590912 / 8753010812254073822129751942388935089111328125), ![2, 1, 4, 0]),
  ((612847690304204369315324060816369249530819421073473877835776 / 2430964939876511668546273877207736553363800048828125), ![2, 1, 4, 1]),
  ((-17401263474453208654501790647082861026230457208642205646848 / 97238597595060466741850955088309462134552001953125), ![2, 1, 4, 2]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![2, 1, 4, 3]),
  ((1256742871665280793594693126678825066576129299687989131083776 / 12154824699382558342731369386038682766819000244140625), ![2, 1, 5, 0]),
  ((-1045250569779687839762471081158090917799864428228325453474717237248 / 3375747308934818545968440488215137326145874118804931640625), ![2, 1, 5, 1]),
  ((21211417569770915433832093755773982301116254206864681641657237504 / 135029892357392741838737619528605493045834964752197265625), ![2, 1, 5, 2]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![2, 1, 5, 3]),
  ((-37248625563398932501856110071561327184283220329379026436096 / 486192987975302333709254775441547310672760009765625), ![2, 1, 6, 0]),
  ((27865534789818310691474046970590362682367383155882702620179038208 / 135029892357392741838737619528605493045834964752197265625), ![2, 1, 6, 1]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![2, 1, 6, 2]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![2, 1, 7, 0]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![2, 1, 7, 1]),
  ((5235321616360594377261346688733 / 37662791719238281250000000), ![2, 2, 0, 0]),
  ((-39839969875944134510626576767534828 / 81719136573377567291259765625), ![2, 2, 0, 1]),
  ((1218483375125416588317035114998272 / 3268765462935102691650390625), ![2, 2, 0, 2]),
  ((-32163390832448952136009900903410738 / 16343827314675513458251953125), ![2, 2, 1, 0]),
  ((29728182093430375293449821088912420788224 / 4539154816277515677246856689453125), ![2, 2, 1, 1]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![2, 2, 1, 2]),
  ((52688200801056614113765605268757739890688 / 4539154816277515677246856689453125), ![2, 2, 2, 0]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![2, 2, 2, 1]),
  ((1065561073540417526957336834391501173661106176 / 50426197118797526061043690460205078125), ![2, 2, 2, 2]),
  ((-46028553659637618055966618047872525126001229824 / 1260654927969938151526092261505126953125), ![2, 2, 3, 0]),
  ((37834719335160721147880169292887542231011195147517952 / 350120432490162952885190077695557403564453125), ![2, 2, 3, 1]),
  ((-704600128756454008865485067067711368081059136667648 / 14004817299606518115407603107822296142578125), ![2, 2, 3, 2]),
  ((22616574809996693315744262167427736483752164538187776 / 350120432490162952885190077695557403564453125), ![2, 2, 4, 0]),
  ((-17401263474453208654501790647082861026230457208642205646848 / 97238597595060466741850955088309462134552001953125), ![2, 2, 4, 1]),
  ((232957712969973850227142134814195003360432096001604452352 / 3889543903802418669674038203532378485382080078125), ![2, 2, 4, 2]),
  ((-29631756546915784618764434534060886685341986769115281358848 / 486192987975302333709254775441547310672760009765625), ![2, 2, 5, 0]),
  ((21211417569770915433832093755773982301116254206864681641657237504 / 135029892357392741838737619528605493045834964752197265625), ![2, 2, 5, 1]),
  ((-154042821785969268514997282361616817582079002616868940908855296 / 5401195694295709673549504781144219721833398590087890625), ![2, 2, 5, 2]),
  ((465915425939947700454284269628390006720864192003208904704 / 19447719519012093348370191017661892426910400390625), ![2, 2, 6, 0]),
  ((-308085643571938537029994564723233635164158005233737881817710592 / 5401195694295709673549504781144219721833398590087890625), ![2, 2, 6, 1]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![2, 3, 0, 0]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![2, 3, 0, 1]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![2, 3, 1, 0]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![2, 3, 1, 1]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![2, 3, 2, 0]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![2, 3, 2, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![2, 3, 3, 0]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![2, 3, 3, 1]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![2, 3, 4, 0]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![2, 3, 4, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![2, 3, 5, 0]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![2, 3, 5, 1]),
  ((-1387623445141895189988108601 / 69432250000000000000000), ![3, 0, 0, 0]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![3, 0, 0, 1]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![3, 0, 0, 2]),
  ((4574885513336962736652521819793 / 15065116687695312500000000), ![3, 0, 1, 0]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![3, 0, 1, 1]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![3, 0, 1, 2]),
  ((-31310437605393931872163603585174728 / 16343827314675513458251953125), ![3, 0, 2, 0]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![3, 0, 2, 1]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![3, 0, 2, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![3, 0, 3, 0]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![3, 0, 3, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![3, 0, 3, 2]),
  ((-15236667167022915876147434210340466994421497856 / 1260654927969938151526092261505126953125), ![3, 0, 4, 0]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![3, 0, 4, 1]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![3, 0, 4, 2]),
  ((21172861118108567302683271139671109223866927507570688 / 1750602162450814764425950388477787017822265625), ![3, 0, 5, 0]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![3, 0, 5, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![3, 0, 5, 2]),
  ((-352300064378227004432742533533855684040529568333824 / 70024086498032590577038015539111480712890625), ![3, 0, 6, 0]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![3, 0, 6, 1]),
  ((1515216686285033482005594443727 / 18831395859619140625000000), ![3, 1, 0, 0]),
  ((-22052368005609617914929031679357439 / 81719136573377567291259765625), ![3, 1, 0, 1]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![3, 1, 0, 2]),
  ((-18214078483862026727620693747295394 / 16343827314675513458251953125), ![3, 1, 1, 0]),
  ((16274125085424382745294501567178523245312 / 4539154816277515677246856689453125), ![3, 1, 1, 1]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![3, 1, 1, 2]),
  ((29164168477946697254021984679823495647744 / 4539154816277515677246856689453125), ![3, 1, 2, 0]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![3, 1, 2, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![3, 1, 2, 2]),
  ((-24879041205875564709061198873122430419461210112 / 1260654927969938151526092261505126953125), ![3, 1, 3, 0]),
  ((20150431381719138154541477153438426238254453228568576 / 350120432490162952885190077695557403564453125), ![3, 1, 3, 1]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![3, 1, 3, 2]),
  ((11924823262067735448172827337211195803250510096498688 / 350120432490162952885190077695557403564453125), ![3, 1, 4, 0]),
  ((-9108314839642023526059650119774031368418946256336872013824 / 97238597595060466741850955088309462134552001953125), ![3, 1, 4, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![3, 1, 4, 2]),
  ((-15223561375873311508190972063263044197974711036573409869824 / 486192987975302333709254775441547310672760009765625), ![3, 1, 5, 0]),
  ((10875288420991448831289938369386206000925999793392464166442237952 / 135029892357392741838737619528605493045834964752197265625), ![3, 1, 5, 1]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![3, 1, 5, 2]),
  ((232957712969973850227142134814195003360432096001604452352 / 19447719519012093348370191017661892426910400390625), ![3, 1, 6, 0]),
  ((-154042821785969268514997282361616817582079002616868940908855296 / 5401195694295709673549504781144219721833398590087890625), ![3, 1, 6, 1]),
  ((-921351274503224651202752307 / 11769622412261962890625), ![3, 2, 0, 0]),
  ((609241687562708294158517557499136 / 3268765462935102691650390625), ![3, 2, 0, 1]),
  ((609241687562708294158517557499136 / 653753092587020538330078125), ![3, 2, 1, 0]),
  ((-402859847417465734095731417861188681728 / 181566192651100627089874267578125), ![3, 2, 1, 1]),
  ((-805719694834931468191462835722377363456 / 181566192651100627089874267578125), ![3, 2, 2, 0]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![3, 2, 2, 1]),
  ((532780536770208763478668417195750586830553088 / 50426197118797526061043690460205078125), ![3, 2, 3, 0]),
  ((-352300064378227004432742533533855684040529568333824 / 14004817299606518115407603107822296142578125), ![3, 2, 3, 1]),
  ((-176150032189113502216371266766927842020264784166912 / 14004817299606518115407603107822296142578125), ![3, 2, 4, 0]),
  ((116478856484986925113571067407097501680216048000802226176 / 3889543903802418669674038203532378485382080078125), ![3, 2, 4, 1]),
  ((116478856484986925113571067407097501680216048000802226176 / 19447719519012093348370191017661892426910400390625), ![3, 2, 5, 0]),
  ((-77021410892984634257498641180808408791039501308434470454427648 / 5401195694295709673549504781144219721833398590087890625), ![3, 2, 5, 1]),
  ((118899377274903168305943 / 10848789062500000000), ![4, 0, 0, 0]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![4, 0, 0, 1]),
  ((-307117091501074883734250769 / 2353924482452392578125), ![4, 0, 1, 0]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![4, 0, 1, 1]),
  ((406161125041805529439011704999424 / 653753092587020538330078125), ![4, 0, 2, 0]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![4, 0, 2, 1]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![4, 0, 3, 0]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![4, 0, 3, 1]),
  ((88796756128368127246444736199291764471758848 / 50426197118797526061043690460205078125), ![4, 0, 4, 0]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![4, 0, 4, 1]),
  ((-58716677396371167405457088922309280673421594722304 / 70024086498032590577038015539111480712890625), ![4, 0, 5, 0]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![4, 0, 5, 1]),
  ((-307117091501074883734250769 / 11769622412261962890625), ![4, 1, 0, 0]),
  ((203080562520902764719505852499712 / 3268765462935102691650390625), ![4, 1, 0, 1]),
  ((203080562520902764719505852499712 / 653753092587020538330078125), ![4, 1, 1, 0]),
  ((-134286615805821911365243805953729560576 / 181566192651100627089874267578125), ![4, 1, 1, 1]),
  ((-268573231611643822730487611907459121152 / 181566192651100627089874267578125), ![4, 1, 2, 0]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![4, 1, 2, 1]),
  ((177593512256736254492889472398583528943517696 / 50426197118797526061043690460205078125), ![4, 1, 3, 0]),
  ((-117433354792742334810914177844618561346843189444608 / 14004817299606518115407603107822296142578125), ![4, 1, 3, 1]),
  ((-58716677396371167405457088922309280673421594722304 / 14004817299606518115407603107822296142578125), ![4, 1, 4, 0]),
  ((38826285494995641704523689135699167226738682666934075392 / 3889543903802418669674038203532378485382080078125), ![4, 1, 4, 1]),
  ((38826285494995641704523689135699167226738682666934075392 / 19447719519012093348370191017661892426910400390625), ![4, 1, 5, 0]),
  ((-25673803630994878085832880393602802930346500436144823484809216 / 5401195694295709673549504781144219721833398590087890625), ![4, 1, 5, 1])] (a := (100 / 287 : ℚ)) (b := (5 / 12 : ℚ))
    (by norm_num)
  have hL : (fun _ : Fin 4 => ((100 / 287 : ℚ) : ℝ)) = (fun j => (r2j16_lo j : ℝ)) := by
    funext j; fin_cases j <;> norm_num [r2j16_lo]
  have hH : (fun _ : Fin 4 => ((5 / 12 : ℚ) : ℝ)) = (fun j => (r2j16_hi j : ℝ)) := by
    funext j; fin_cases j <;> norm_num [r2j16_hi]
  rw [hL, hH] at h
  calc (∫ x in domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)), _)
      = (∫ x in domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)),
          listEvalN _ (fun j => x j - ((100 / 287 : ℚ) : ℝ))) := by
        apply setIntegral_congr_fun (Wu04I1.domain_isCompact _ _).measurableSet
        intro x _
        rw [show ((100 / 287 : ℚ) : ℝ) = (100 / 287 : ℝ) by norm_num]
        exact (corner_eval x).symm
    _ = ((listMomentN _ (100 / 287) (5 / 12) : ℚ) : ℝ) := h
    _ = _ := corner_moment_value

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,16, Table 1 row 3 page 30, numerical maximisation of the Buchstab
integral, middle window phi between 421 / 200 and 221 / 100. Class HARD. -/
theorem window_mid {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (421 / 200 : ℝ) ≤ φ) (hφtop : φ ≤ (221 / 100 : ℝ)) :
    buchstabIntegral ω 2 (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)) φ ≤ ((42971 / 500000000) : ℝ) := by
  have hφ' : (2105 / 1000 : ℝ) ≤ φ := by linarith
  have harg : ∀ x ∈ domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)),
      1 ≤ (φ - ∑ j, x j) / x ⟨2, by omega⟩ := by
    intro x hx
    obtain ⟨hp, hhi, hS, hSlow, hSx⟩ := box_mem_bounds hx
    change (1 : ℝ) ≤ (φ - ∑ j, x j) / x 2
    rw [le_div_iff₀ (hp 2)]
    linarith
  have hf : IntegrableOn (fun x : Fin 4 → ℝ => ω ((φ - ∑ j, x j) / x 2) / ((∏ j, x j) * x 2))
      (domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ))) volume :=
    kernel_integrable_above_one hω (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)) φ
      (fun j => by
        have h : (0 : ℚ) < r2j16_lo j := by fin_cases j <;> norm_num [r2j16_lo]
        exact_mod_cast h) harg
  have hf1 : IntegrableOn (fun x : Fin 4 → ℝ => 1 / ((φ - ∑ j, x j) * ∏ j, x j))
      (domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ))) volume := by
    apply ContinuousOn.integrableOn_compact (Wu04I1.domain_isCompact _ _)
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    obtain ⟨hp, hhi, hS, hSlow, hSx⟩ := box_mem_bounds hx
    have h1 : (0 : ℝ) < φ - ∑ j, x j := by linarith
    exact (mul_pos h1 (prod_pos fun j _ => hp j)).ne'
  have hf2 : IntegrableOn (fun x : Fin 4 → ℝ =>
      (φ - ∑ j, x j - x 2) ^ 3 / ((∏ j, x j) * (x 2) ^ 4))
      (domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ))) volume := by
    apply ContinuousOn.integrableOn_compact (Wu04I1.domain_isCompact _ _)
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    obtain ⟨hp, hhi, hS, hSlow, hSx⟩ := box_mem_bounds hx
    exact (mul_pos (prod_pos fun j _ => hp j) (pow_pos (hp 2) 4)).ne'
  have hsum : IntegrableOn (fun x : Fin 4 → ℝ => 1 / ((φ - ∑ j, x j) * ∏ j, x j) +
      (137 / 1000 : ℝ) * ((φ - ∑ j, x j - x 2) ^ 3 / ((∏ j, x j) * (x 2) ^ 4)))
      (domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ))) volume :=
    hf1.add (hf2.const_mul _)
  have hstep : (∫ x in domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)),
        ω ((φ - ∑ j, x j) / x 2) / ((∏ j, x j) * x 2))
      ≤ ∫ x in domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)),
          1 / ((φ - ∑ j, x j) * ∏ j, x j) +
            (137 / 1000 : ℝ) * ((φ - ∑ j, x j - x 2) ^ 3 / ((∏ j, x j) * (x 2) ^ 4)) :=
    setIntegral_mono_on hf hsum (Wu04I1.domain_isCompact _ _).measurableSet
      (fun x hx => kernel_split hω hφ' hφtop hx)
  calc buchstabIntegral ω 2 (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)) φ
      = (∫ x in domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)),
          ω ((φ - ∑ j, x j) / x 2) / ((∏ j, x j) * x 2)) := rfl
    _ ≤ (∫ x in domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)),
          1 / ((φ - ∑ j, x j) * ∏ j, x j) +
            (137 / 1000 : ℝ) * ((φ - ∑ j, x j - x 2) ^ 3 / ((∏ j, x j) * (x 2) ^ 4))) := hstep
    _ = (∫ x in domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)),
          1 / ((φ - ∑ j, x j) * ∏ j, x j)) +
        (137 / 1000 : ℝ) * (∫ x in domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)),
          (φ - ∑ j, x j - x 2) ^ 3 / ((∏ j, x j) * (x 2) ^ 4)) := by
        rw [integral_add hf1 (hf2.const_mul _), integral_const_mul]
    _ ≤ (1 / 16 : ℝ) *
          (12906724562476412534712361339910091597641700900662340693469 /
            10676599350773462320230542730458208789113737693018230543052800 : ℝ) +
        (137 / 1000 : ℝ) *
          (16487662677647245150386269410491254939741116999396880332210228083791 /
            272060732017661418083752676575788695201752623181848576000000000000000000 : ℝ) := by
        apply add_le_add
        · rw [← main_chamber_integral]
          exact main_chamber_le hφ'
        · apply mul_le_mul_of_nonneg_left _ (by norm_num)
          rw [← corner_chamber_integral]
          exact corner_chamber_le hφ' hφtop
    _ ≤ (42971 / 500000000 : ℝ) := by norm_num

/-- A corner bound puts the kernel argument above `A` on the whole box.
Wu 2004 page 26, derived corner arithmetic. -/
theorem argument_ge {d : ℕ} (k : Fin d) {lo hi : Fin d → ℚ} {φ P A : ℝ}
    (hA : 0 ≤ A) (hlo : ∀ j, 0 < lo j) (hφ : P ≤ φ)
    (hcorner : A * (hi k : ℝ) + ∑ j, (hi j : ℝ) ≤ P)
    {x : Fin d → ℝ} (hx : x ∈ domain (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ))) :
    A ≤ (φ - ∑ j, x j) / x k := by
  have hxk : (0 : ℝ) < x k := by
    have h : (0 : ℝ) < (lo k : ℝ) := by exact_mod_cast hlo k
    exact h.trans_le (hx.2 k).1
  exact Task562.argument_ge_of_box (k := k) (a := A) (P := P)
    (lo := fun j => (lo j : ℝ)) (hi := fun j => (hi j : ℝ))
    hA ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩ hxk hφ hcorner

/-- The reciprocal certificate with an arbitrary cap `C` valid from `A ≥ 1` on.
Wu 2004 pages 9 and 26, derived uniform polynomial reduction. -/
theorem cell_integral_cap {ω : ℝ → ℝ} (hω : IsBuchstab ω) {n : ℕ}
    (N : ℕ) (lo hi : Fin (n + 2) → ℚ) {φ A C : ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hcap : ∀ u : ℝ, A ≤ u → ω u ≤ C)
    (hlo : ∀ j, 0 < lo j) (hle : ∀ j, lo j ≤ hi j)
    (harg : ∀ x ∈ domain (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ)),
      A ≤ (φ - ∑ j, x j) / x ⟨n, by omega⟩) :
    buchstabIntegral ω n (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ)) φ ≤
      C * ∫ x in domain (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ)),
        cellPoly N ⟨n, by omega⟩ lo hi x := by
  have hl (j : Fin (n + 2)) : (0 : ℝ) < lo j := by exact_mod_cast hlo j
  have hf := kernel_integrable_above_one hω (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ)) φ hl
    (fun x hx => hA.trans (harg x hx))
  have hm := setIntegral_mono_on hf
    ((cellPoly_integrable N ⟨n, by omega⟩ lo hi).const_mul C)
    (Wu04I1.domain_isCompact _ _).measurableSet (fun x hx => by
      have hp (j : Fin (n + 2)) : 0 < x j := (hl j).trans_le (hx.2 j).1
      have hd : 0 < (∏ j, x j) * x ⟨n, by omega⟩ := mul_pos (prod_pos fun j _ => hp j) (hp _)
      have hw := div_le_div_of_nonneg_right (hcap _ (harg x hx)) hd.le
      calc
        _ ≤ C / ((∏ j, x j) * x ⟨n, by omega⟩) := hw
        _ = C * (1 / ((∏ j, x j) * x ⟨n, by omega⟩)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_le_cellPoly N _ lo hi hlo hle hx) hC)
  simpa only [buchstabIntegral, MeasureTheory.integral_const_mul] using hm

/-- The window phi at least 221 / 100, CONDITIONAL ON the LEAF `omega_cap`.
Wu 2004 Lemma 5.2 page 26, D2,16, Table 1 row 3 page 30. -/
theorem window_high {ω : ℝ → ℝ} (hω : IsBuchstab ω) {φ : ℝ} (hφ : (221 / 100 : ℝ) ≤ φ) :
    buchstabIntegral ω 2 (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)) φ ≤ ((42971 / 500000000) : ℝ) := by
  have h := cell_integral_cap hω (n := 2) 4 r2j16_lo r2j16_hi (A := (13 / 10 : ℝ)) (C := (78 / 100 : ℝ))
    (by norm_num) (by norm_num) (fun u hu => omega_cap hω hu)
    (by intro j; fin_cases j <;> norm_num [r2j16_lo])
    (by intro j; fin_cases j <;> norm_num [r2j16_lo, r2j16_hi])
    (fun x hx => argument_ge (d := 4) (2 : Fin 4) (lo := r2j16_lo) (hi := r2j16_hi)
      (A := (13 / 10 : ℝ)) (P := (221 / 100 : ℝ)) (by norm_num)
      (by intro j; fin_cases j <;> norm_num [r2j16_lo]) hφ
      (by norm_num [r2j16_hi, Fin.sum_univ_four]) hx)
  change buchstabIntegral ω 2 (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)) φ ≤
    (78 / 100 : ℝ) * (∫ x in domain (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)),
      cellPoly 4 (2 : Fin 4) r2j16_lo r2j16_hi x) at h
  rw [r2j16_integral] at h
  exact h.trans (by norm_num)

/-- Exactly the parent statement `r2j16_short`, PROVED from the LEAFs
`omega_cap`, `window_low` and `window_mid`. CONDITIONAL ON those LEAFs.
Wu 2004 Lemma 5.2 page 26, D2,16, Table 1 row 3 page 30. -/
theorem r2j16_short_of_leaves {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : 2 ≤ φ) (hφtop : φ ≤ (7 / 2 : ℝ)) :
    buchstabIntegral ω 2 (fun j => (r2j16_lo j : ℝ)) (fun j => (r2j16_hi j : ℝ)) φ ≤ ((42971 / 500000000) : ℝ) := by
  rcases le_total φ (421 / 200 : ℝ) with h1 | h1
  · exact window_low hω hz hφ h1
  rcases le_total φ (221 / 100 : ℝ) with h2 | h2
  · exact window_mid hω hz h1 h2
  · exact window_high hω h2

end LeanLab.ChenDoubleSieve.Task587.SplitR2J16
