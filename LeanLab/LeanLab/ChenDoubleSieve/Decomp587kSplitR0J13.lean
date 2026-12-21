import LeanLab.ChenDoubleSieve.Decomp587k
import LeanLab.ChenDoubleSieve.Task587CapChain562
import LeanLab.ChenDoubleSieve.P2M_Decomp587k_r0j13_short

/-!
Split of `r0j13_short` from `LeanLab.ChenDoubleSieve.Decomp587k`.
Wu 2004 Lemma 5.2 page 26, D2,13, Table 1 row 1 page 30. Source: https://arxiv.org/abs/0705.1652.
The window two to seven halves for phi is cut at 419 / 200 and 219 / 100.
Above 219 / 100 the kernel argument is at least 16 / 5 on the whole box, so a uniform cap
562 / 1000 on Buchstab's function and the exact reciprocal polynomial moment close it;
that glue is proved here. The cap and the two low windows are the LEAFs.
AI wrote the Lean code. Binary Goldbach is open.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
open Real Set Finset MeasureTheory
namespace LeanLab.ChenDoubleSieve.Task587.SplitR0J13
open Wu04Functional

/-- Buchstab function cap, Wu 2004 Lemma 2.10 page 9 with the numerical values of
omega used for Lemma 5.2 page 26, D2,13, Table 1 row 1 page 30. For u at least 16 / 5 one has omega u at most
562 / 1000; numerically the last crossing of this level is below 16 / 5 and omega tends to
exp of minus gamma, about 0.5615. PROVED in Task587CapChain562. -/
theorem omega_cap {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : (16 / 5 : ℝ) ≤ u) :
    ω u ≤ (562 / 1000 : ℝ) :=
  CapChain562.cap_562 hω hu

/-- `log` is at most its tangent at `b - 1`, and the affine majorant of `omega` on `[a, b]`
is checked at the two endpoints. -/
private theorem tan_cap {ω : ℝ → ℝ} (hω : IsBuchstab ω) {a b c L s : ℝ}
    (ha : 2 ≤ a) (hb : b ≤ 3) (hs : s = 1 / (b - 1)) (hL : Real.log (b - 1) ≤ L)
    (h1 : 1 + L + s * (a - b) ≤ c * a) (h2 : 1 + L ≤ c * b)
    {u : ℝ} (hu : u ∈ Set.Icc a b) : ω u ≤ c := by
  have hu2 : 2 ≤ u := ha.trans hu.1
  have hb1 : 0 < b - 1 := by linarith [hu.2]
  have hu1 : 0 < u := by linarith
  rw [Wu04Buchstab.formula_two_three hω ⟨hu2, hu.2.trans hb⟩, div_le_iff₀ hu1]
  have hpos : 0 < (u - 1) / (b - 1) := div_pos (by linarith) hb1
  have hlog := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div (by linarith) hb1.ne'] at hlog
  have heq : (u - 1) / (b - 1) - 1 = s * (u - b) := by
    rw [hs]; field_simp; ring
  have hgoal : Real.log (u - 1) ≤ L + s * (u - b) := by linarith
  have key : 1 + L - s * b ≤ (c - s) * u := by
    rcases le_total 0 (c - s) with hcs | hcs
    · nlinarith [h1, mul_le_mul_of_nonneg_left hu.1 hcs]
    · nlinarith [h2, mul_le_mul_of_nonpos_left hu.2 hcs]
  linarith

/-! ## The band machinery for the two low windows of `r0j13`

The cell `r0j13` is split along `x 1` into forty bands uniform in `1 / x 1`, the kernel
argument `(φ - ∑ x) / x 1` is bounded below on each band by a rational threshold, and
Buchstab's function is capped on each threshold by the delay chain of
`Task587CapChain562`. Wu 2004 Lemma 5.2 page 26, D2,13. -/

/-- `∫ y in a..b, (y * y)⁻¹ = a⁻¹ - b⁻¹` for `0 < a ≤ b`. -/
private theorem inv_sq_interval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ y in a..b, (y * y)⁻¹) = a⁻¹ - b⁻¹ := by
  have hy0 : ∀ y ∈ Set.uIcc a b, y ≠ 0 := by
    intro y hy
    rcases Set.mem_uIcc.mp hy with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (lt_of_lt_of_le ha h1).ne'
    · exact (lt_of_lt_of_le (ha.trans_le hab) h1).ne'
  have hderiv : ∀ y ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ => -y⁻¹) ((y * y)⁻¹) y := by
    intro y hy
    have h := (hasDerivAt_inv (hy0 y hy)).neg
    have he : (y * y)⁻¹ = -(-((y ^ 2)⁻¹)) := by rw [pow_two, neg_neg]
    rw [he]
    exact h
  have hcont : ContinuousOn (fun y : ℝ => (y * y)⁻¹) (Set.uIcc a b) := by
    have hm : ContinuousOn (fun y : ℝ => y * y) (Set.uIcc a b) := by fun_prop
    exact hm.inv₀ (fun y hy => mul_ne_zero (hy0 y hy) (hy0 y hy))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have h' : (∫ y in a..b, (y * y)⁻¹) = -(b⁻¹) - -(a⁻¹) := by simpa using h
  rw [h']
  ring

/-- The exact reciprocal mass of a slab in the second coordinate of a positive box. -/
private theorem band_mass3 (lo hi : Fin 3 → ℝ) (hlo : ∀ j, 0 < lo j) (hle : ∀ j, lo j ≤ hi j)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hla : lo 1 ≤ a) (hbh : b ≤ hi 1) :
    (∫ x in Set.univ.pi (fun j : Fin 3 => Set.Icc (lo j) (hi j)),
      {y : Fin 3 → ℝ | y 1 ∈ Set.Icc a b}.indicator
        (fun x : Fin 3 → ℝ => ((∏ j, x j) * x 1)⁻¹) x)
      = Real.log (hi 0 / lo 0) * (a⁻¹ - b⁻¹) * Real.log (hi 2 / lo 2) := by
  classical
  have hboxm : MeasurableSet (Set.univ.pi (fun j : Fin 3 => Set.Icc (lo j) (hi j))) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hSm : MeasurableSet {y : Fin 3 → ℝ | y 1 ∈ Set.Icc a b} :=
    measurableSet_Icc.preimage (measurable_pi_apply 1)
  set g : (j : Fin 3) → ℝ → ℝ := fun j y =>
    (Set.Icc (if j = 1 then a else lo j) (if j = 1 then b else hi j)).indicator
      (fun y => if j = 1 then (y * y)⁻¹ else y⁻¹) y with hg
  have hfac : ∀ x : Fin 3 → ℝ, (∏ j, g j (x j)) =
      ((Set.univ.pi (fun j : Fin 3 => Set.Icc (lo j) (hi j))) ∩
        {y : Fin 3 → ℝ | y 1 ∈ Set.Icc a b}).indicator
        (fun x : Fin 3 → ℝ => ((∏ j, x j) * x 1)⁻¹) x := by
    intro x
    by_cases hx : x ∈ (Set.univ.pi (fun j : Fin 3 => Set.Icc (lo j) (hi j))) ∩
        {y : Fin 3 → ℝ | y 1 ∈ Set.Icc a b}
    · rw [Set.indicator_of_mem hx]
      obtain ⟨hxb, hxs⟩ := hx
      have hxj : ∀ j : Fin 3, x j ∈ Set.Icc (lo j) (hi j) := fun j => hxb j (Set.mem_univ j)
      have hgx : ∀ j : Fin 3, g j (x j) = if j = 1 then (x j * x j)⁻¹ else (x j)⁻¹ := by
        intro j
        by_cases hj : j = 1
        · subst hj
          have h' := Set.indicator_of_mem (s := Set.Icc a b)
            (f := fun y : ℝ => (y * y)⁻¹) hxs (a := x 1)
          simpa [hg] using h'
        · have h' := Set.indicator_of_mem (s := Set.Icc (lo j) (hi j))
            (f := fun y : ℝ => y⁻¹) (hxj j) (a := x j)
          simpa [hg, hj] using h'
      rw [Finset.prod_congr rfl (fun j _ => hgx j), Fin.prod_univ_three]
      simp only [show ((0 : Fin 3) = 1) = False by decide,
        show ((1 : Fin 3) = 1) = True by decide,
        show ((2 : Fin 3) = 1) = False by decide, if_true, if_false]
      have h0 : x 0 ≠ 0 := (hlo 0).trans_le (hxj 0).1 |>.ne'
      have h1 : x 1 ≠ 0 := (ha.trans_le hxs.1).ne'
      have h2 : x 2 ≠ 0 := (hlo 2).trans_le (hxj 2).1 |>.ne'
      rw [Fin.prod_univ_three (f := fun j : Fin 3 => x j)]
      field_simp
      try ring
    · rw [Set.indicator_of_notMem hx]
      by_cases hxb : x ∈ Set.univ.pi (fun j : Fin 3 => Set.Icc (lo j) (hi j))
      · refine Finset.prod_eq_zero (Finset.mem_univ 1) ?_
        have h' := Set.indicator_of_notMem (s := Set.Icc a b)
          (f := fun y : ℝ => (y * y)⁻¹) (fun hc => hx ⟨hxb, hc⟩) (a := x 1)
        simpa [hg] using h'
      · rw [Set.mem_univ_pi] at hxb
        obtain ⟨j, hj⟩ := not_forall.mp hxb
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        by_cases hj1 : j = 1
        · subst hj1
          have h' := Set.indicator_of_notMem (s := Set.Icc a b)
            (f := fun y : ℝ => (y * y)⁻¹)
            (fun hc => hj ⟨hla.trans hc.1, hc.2.trans hbh⟩) (a := x 1)
          simpa [hg] using h'
        · have h' := Set.indicator_of_notMem (s := Set.Icc (lo j) (hi j))
            (f := fun y : ℝ => y⁻¹) hj (a := x j)
          simpa [hg, hj1] using h'
  have e0 : (∫ y : ℝ, g 0 y) = Real.log (hi 0 / lo 0) := by
    rw [hg]
    simp only [show ((0 : Fin 3) = 1) = False by decide, if_false]
    rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (hle 0),
      integral_inv_of_pos (hlo 0) ((hlo 0).trans_le (hle 0))]
  have e1 : (∫ y : ℝ, g 1 y) = a⁻¹ - b⁻¹ := by
    rw [hg]
    simp only [show ((1 : Fin 3) = 1) = True by decide, if_true]
    rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab]
    exact inv_sq_interval ha hab
  have e2 : (∫ y : ℝ, g 2 y) = Real.log (hi 2 / lo 2) := by
    rw [hg]
    simp only [show ((2 : Fin 3) = 1) = False by decide, if_false]
    rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (hle 2),
      integral_inv_of_pos (hlo 2) ((hlo 2).trans_le (hle 2))]
  have hmass : (∫ x in (Set.univ.pi (fun j : Fin 3 => Set.Icc (lo j) (hi j))) ∩
        {y : Fin 3 → ℝ | y 1 ∈ Set.Icc a b},
        ((∏ j, x j) * x 1)⁻¹) = Real.log (hi 0 / lo 0) * (a⁻¹ - b⁻¹) * Real.log (hi 2 / lo 2) := by
    have hstep : (∫ x in (Set.univ.pi (fun j : Fin 3 => Set.Icc (lo j) (hi j))) ∩
          {y : Fin 3 → ℝ | y 1 ∈ Set.Icc a b}, ((∏ j, x j) * x 1)⁻¹)
        = ∫ x : Fin 3 → ℝ, ∏ j, g j (x j) := by
      rw [← MeasureTheory.integral_indicator (hboxm.inter hSm)]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with x
      exact (hfac x).symm
    rw [hstep, MeasureTheory.volume_pi, MeasureTheory.integral_fintype_prod_eq_prod g,
      Fin.prod_univ_three, e0, e1, e2]
  have hfin : (∫ x in Set.univ.pi (fun j : Fin 3 => Set.Icc (lo j) (hi j)),
      {y : Fin 3 → ℝ | y 1 ∈ Set.Icc a b}.indicator
        (fun x : Fin 3 → ℝ => ((∏ j, x j) * x 1)⁻¹) x)
      = ∫ x in (Set.univ.pi (fun j : Fin 3 => Set.Icc (lo j) (hi j))) ∩
          {y : Fin 3 → ℝ | y 1 ∈ Set.Icc a b}, ((∏ j, x j) * x 1)⁻¹ := by
    rw [MeasureTheory.integral_indicator hSm,
      MeasureTheory.Measure.restrict_restrict hSm, Set.inter_comm]
  rw [hfin, hmass]

/-- `omega` is at most `5618 / 10000` from `161 / 50` on, the tail of the cap chain. -/
private theorem capT {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : ((161) / 50 : ℝ) ≤ u) :
    ω u ≤ (5618 / 10000 : ℝ) := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50⟩ := CapChain562.node_bounds hω
  by_cases h : u ≤ (7 / 2 : ℝ)
  · rcases le_total u (((323) / 100 : ℝ)) with h1 | h1
    · exact CapChain562.cap_on_step hω (a := ((161) / 50 : ℝ)) (b := ((323) / 100 : ℝ)) (L := (51753543 / 250000000 : ℝ)) (P := (904422699 / 500000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_22 n22 (by norm_num) (by norm_num) ⟨hu, h1⟩
    rcases le_total u (((81) / 25 : ℝ)) with h2 | h2
    · exact CapChain562.cap_on_step hω (a := ((323) / 100 : ℝ)) (b := ((81) / 25 : ℝ)) (L := (215111383 / 1000000000 : ℝ)) (P := (1814282399 / 1000000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_23 n23 (by norm_num) (by norm_num) ⟨h1, h2⟩
    rcases le_total u (((13) / 4 : ℝ)) with h3 | h3
    · exact CapChain562.cap_on_step hω (a := ((81) / 25 : ℝ)) (b := ((13) / 4 : ℝ)) (L := (55785889 / 250000000 : ℝ)) (P := (1819731329 / 1000000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_24 n24 (by norm_num) (by norm_num) ⟨h2, h3⟩
    rcases le_total u (((163) / 50 : ℝ)) with h4 | h4
    · exact CapChain562.cap_on_step hω (a := ((13) / 4 : ℝ)) (b := ((163) / 50 : ℝ)) (L := (14444483 / 62500000 : ℝ)) (P := (114074487 / 62500000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_25 n25 (by norm_num) (by norm_num) ⟨h3, h4⟩
    rcases le_total u (((327) / 100 : ℝ)) with h5 | h5
    · exact CapChain562.cap_on_step hω (a := ((163) / 50 : ℝ)) (b := ((327) / 100 : ℝ)) (L := (23901691 / 100000000 : ℝ)) (P := (9153317 / 5000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_26 n26 (by norm_num) (by norm_num) ⟨h4, h5⟩
    rcases le_total u (((82) / 25 : ℝ)) with h6 | h6
    · exact CapChain562.cap_on_step hω (a := ((327) / 100 : ℝ)) (b := ((82) / 25 : ℝ)) (L := (24686009 / 100000000 : ℝ)) (P := (114759111 / 62500000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_27 n27 (by norm_num) (by norm_num) ⟨h5, h6⟩
    rcases le_total u (((329) / 100 : ℝ)) with h7 | h7
    · exact CapChain562.cap_on_step hω (a := ((82) / 25 : ℝ)) (b := ((329) / 100 : ℝ)) (L := (127321117 / 500000000 : ℝ)) (P := (230204819 / 125000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_28 n28 (by norm_num) (by norm_num) ⟨h6, h7⟩
    rcases le_total u (((33) / 10 : ℝ)) with h8 | h8
    · exact CapChain562.cap_on_step hω (a := ((329) / 100 : ℝ)) (b := ((33) / 10 : ℝ)) (L := (52472857 / 200000000 : ℝ)) (P := (1847141369 / 1000000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_29 n29 (by norm_num) (by norm_num) ⟨h7, h8⟩
    rcases le_total u (((331) / 100 : ℝ)) with h9 | h9
    · exact CapChain562.cap_on_step hω (a := ((33) / 10 : ℝ)) (b := ((331) / 100 : ℝ)) (L := (270027163 / 1000000000 : ℝ)) (P := (1852653877 / 1000000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_30 n30 (by norm_num) (by norm_num) ⟨h8, h9⟩
    rcases le_total u (((83) / 25 : ℝ)) with h10 | h10
    · exact CapChain562.cap_on_step hω (a := ((331) / 100 : ℝ)) (b := ((83) / 25 : ℝ)) (L := (27763177 / 100000000 : ℝ)) (P := (371635147 / 200000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_31 n31 (by norm_num) (by norm_num) ⟨h9, h10⟩
    rcases le_total u (((333) / 100 : ℝ)) with h11 | h11
    · exact CapChain562.cap_on_step hω (a := ((83) / 25 : ℝ)) (b := ((333) / 100 : ℝ)) (L := (35647373 / 125000000 : ℝ)) (P := (1863706609 / 1000000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_32 n32 (by norm_num) (by norm_num) ⟨h10, h11⟩
    rcases le_total u (((167) / 50 : ℝ)) with h12 | h12
    · exact CapChain562.cap_on_step hω (a := ((333) / 100 : ℝ)) (b := ((167) / 50 : ℝ)) (L := (292669667 / 1000000000 : ℝ)) (P := (934623087 / 500000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_33 n33 (by norm_num) (by norm_num) ⟨h11, h12⟩
    rcases le_total u (((67) / 20 : ℝ)) with h13 | h13
    · exact CapChain562.cap_on_step hω (a := ((167) / 50 : ℝ)) (b := ((67) / 20 : ℝ)) (L := (300104659 / 1000000000 : ℝ)) (P := (1874794113 / 1000000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_34 n34 (by norm_num) (by norm_num) ⟨h12, h13⟩
    rcases le_total u (((84) / 25 : ℝ)) with h14 | h14
    · exact CapChain562.cap_on_step hω (a := ((67) / 20 : ℝ)) (b := ((84) / 25 : ℝ)) (L := (153742391 / 500000000 : ℝ)) (P := (470087529 / 250000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_35 n35 (by norm_num) (by norm_num) ⟨h13, h14⟩
    rcases le_total u (((337) / 100 : ℝ)) with h15 | h15
    · exact CapChain562.cap_on_step hω (a := ((84) / 25 : ℝ)) (b := ((337) / 100 : ℝ)) (L := (314810841 / 1000000000 : ℝ)) (P := (942956941 / 500000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_36 n36 (by norm_num) (by norm_num) ⟨h14, h15⟩
    rcases le_total u (((169) / 50 : ℝ)) with h16 | h16
    · exact CapChain562.cap_on_step hω (a := ((337) / 100 : ℝ)) (b := ((169) / 50 : ℝ)) (L := (322083623 / 1000000000 : ℝ)) (P := (378297023 / 200000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_37 n37 (by norm_num) (by norm_num) ⟨h15, h16⟩
    rcases le_total u (((339) / 100 : ℝ)) with h17 | h17
    · exact CapChain562.cap_on_step hω (a := ((169) / 50 : ℝ)) (b := ((339) / 100 : ℝ)) (L := (164651949 / 500000000 : ℝ)) (P := (1897063527 / 1000000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_38 n38 (by norm_num) (by norm_num) ⟨h16, h17⟩
    rcases le_total u (((17) / 5 : ℝ)) with h18 | h18
    · exact CapChain562.cap_on_step hω (a := ((339) / 100 : ℝ)) (b := ((17) / 5 : ℝ)) (L := (336472419 / 1000000000 : ℝ)) (P := (951324419 / 500000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_39 n39 (by norm_num) (by norm_num) ⟨h17, h18⟩
    rcases le_total u (((341) / 100 : ℝ)) with h19 | h19
    · exact CapChain562.cap_on_step hω (a := ((17) / 5 : ℝ)) (b := ((341) / 100 : ℝ)) (L := (85897481 / 250000000 : ℝ)) (P := (1908240773 / 1000000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_40 n40 (by norm_num) (by norm_num) ⟨h18, h19⟩
    rcases le_total u (((171) / 50 : ℝ)) with h20 | h20
    · exact CapChain562.cap_on_step hω (a := ((341) / 100 : ℝ)) (b := ((171) / 50 : ℝ)) (L := (175328567 / 500000000 : ℝ)) (P := (382767813 / 200000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_41 n41 (by norm_num) (by norm_num) ⟨h19, h20⟩
    rcases le_total u (((343) / 100 : ℝ)) with h21 | h21
    · exact CapChain562.cap_on_step hω (a := ((171) / 50 : ℝ)) (b := ((343) / 100 : ℝ)) (L := (357674757 / 1000000000 : ℝ)) (P := (479860863 / 250000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_42 n42 (by norm_num) (by norm_num) ⟨h20, h21⟩
    rcases le_total u (((86) / 25 : ℝ)) with h22 | h22
    · exact CapChain562.cap_on_step hω (a := ((343) / 100 : ℝ)) (b := ((86) / 25 : ℝ)) (L := (72928697 / 200000000 : ℝ)) (P := (1925053679 / 1000000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_43 n43 (by norm_num) (by norm_num) ⟨h21, h22⟩
    rcases le_total u (((69) / 20 : ℝ)) with h23 | h23
    · exact CapChain562.cap_on_step hω (a := ((86) / 25 : ℝ)) (b := ((69) / 20 : ℝ)) (L := (74312799 / 200000000 : ℝ)) (P := (241333687 / 125000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_44 n44 (by norm_num) (by norm_num) ⟨h22, h23⟩
    rcases le_total u (((173) / 50 : ℝ)) with h24 | h24
    · exact CapChain562.cap_on_step hω (a := ((69) / 20 : ℝ)) (b := ((173) / 50 : ℝ)) (L := (47304619 / 125000000 : ℝ)) (P := (96814533 / 50000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_45 n45 (by norm_num) (by norm_num) ⟨h23, h24⟩
    rcases le_total u (((347) / 100 : ℝ)) with h25 | h25
    · exact CapChain562.cap_on_step hω (a := ((173) / 50 : ℝ)) (b := ((347) / 100 : ℝ)) (L := (77052601 / 200000000 : ℝ)) (P := (970958467 / 500000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_46 n46 (by norm_num) (by norm_num) ⟨h24, h25⟩
    rcases le_total u (((87) / 25 : ℝ)) with h26 | h26
    · exact CapChain562.cap_on_step hω (a := ((347) / 100 : ℝ)) (b := ((87) / 25 : ℝ)) (L := (392042793 / 1000000000 : ℝ)) (P := (389509617 / 200000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_47 n47 (by norm_num) (by norm_num) ⟨h25, h26⟩
    rcases le_total u (((349) / 100 : ℝ)) with h27 | h27
    · exact CapChain562.cap_on_step hω (a := ((87) / 25 : ℝ)) (b := ((349) / 100 : ℝ)) (L := (19938847 / 50000000 : ℝ)) (P := (976591943 / 500000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_48 n48 (by norm_num) (by norm_num) ⟨h26, h27⟩
    rcases le_total u (((7) / 2 : ℝ)) with h28 | h28
    · exact CapChain562.cap_on_step hω (a := ((349) / 100 : ℝ)) (b := ((7) / 2 : ℝ)) (L := (202733029 / 500000000 : ℝ)) (P := (489706029 / 250000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_49 n49 (by norm_num) (by norm_num) ⟨h27, h28⟩
    · exact buchstab_le_5618 hω h28
  · exact buchstab_le_5618 hω (le_of_not_ge h)

/-- `omega` is at most `899004411/1600000000` from `16/5` on. -/
private theorem capM_17 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : ((16) / 5 : ℝ) ≤ u) :
    ω u ≤ (899004411 / 1600000000 : ℝ) := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50⟩ := CapChain562.node_bounds hω
  by_cases h : u ≤ ((161) / 50 : ℝ)
  · exact CapChain562.cap_on_step hω (a := ((16) / 5 : ℝ)) (b := ((161) / 50 : ℝ)) (L := (198850861 / 1000000000 : ℝ)) (P := (899004411 / 500000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_21 n20 (by norm_num) (by norm_num) ⟨hu, h⟩
  · exact (capT hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `11240408717/20000000000` from `159/50` on. -/
private theorem capM_16 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : ((159) / 50 : ℝ) ≤ u) :
    ω u ≤ (11240408717 / 20000000000 : ℝ) := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50⟩ := CapChain562.node_bounds hω
  by_cases h : u ≤ ((16) / 5 : ℝ)
  · exact CapChain562.cap_on_step hω (a := ((159) / 50 : ℝ)) (b := ((16) / 5 : ℝ)) (L := (91160779 / 500000000 : ℝ)) (P := (893612493 / 500000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_19 n18 (by norm_num) (by norm_num) ⟨hu, h⟩
  · exact (capM_17 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `22487309519/40000000000` from `79/25` on. -/
private theorem capM_15 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : ((79) / 25 : ℝ) ≤ u) :
    ω u ≤ (22487309519 / 40000000000 : ℝ) := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50⟩ := CapChain562.node_bounds hω
  by_cases h : u ≤ ((159) / 50 : ℝ)
  · exact CapChain562.cap_on_step hω (a := ((79) / 25 : ℝ)) (b := ((159) / 50 : ℝ)) (L := (165514439 / 1000000000 : ℝ)) (P := (444124363 / 250000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_17 n16 (by norm_num) (by norm_num) ⟨hu, h⟩
  · exact (capM_16 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `281183116561/500000000000` from `157/50` on. -/
private theorem capM_14 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : ((157) / 50 : ℝ) ≤ u) :
    ω u ≤ (281183116561 / 500000000000 : ℝ) := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50⟩ := CapChain562.node_bounds hω
  by_cases h : u ≤ ((79) / 25 : ℝ)
  · exact CapChain562.cap_on_step hω (a := ((157) / 50 : ℝ)) (b := ((79) / 25 : ℝ)) (L := (74210003 / 500000000 : ℝ)) (P := (441457493 / 250000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_15 n14 (by norm_num) (by norm_num) ⟨hu, h⟩
  · exact (capM_15 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `281286298077/500000000000` from `78/25` on. -/
private theorem capM_13 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : ((78) / 25 : ℝ) ≤ u) :
    ω u ≤ (281286298077 / 500000000000 : ℝ) := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50⟩ := CapChain562.node_bounds hω
  by_cases h : u ≤ ((157) / 50 : ℝ)
  · exact CapChain562.cap_on_step hω (a := ((78) / 25 : ℝ)) (b := ((157) / 50 : ℝ)) (L := (131028263 / 1000000000 : ℝ)) (P := (3510453 / 2000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_13 n12 (by norm_num) (by norm_num) ⟨hu, h⟩
  · exact (capM_14 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `562803613549/1000000000000` from `31/10` on. -/
private theorem capM_12 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : ((31) / 10 : ℝ) ≤ u) :
    ω u ≤ (562803613549 / 1000000000000 : ℝ) := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50⟩ := CapChain562.node_bounds hω
  by_cases h : u ≤ ((78) / 25 : ℝ)
  · exact CapChain562.cap_on_step hω (a := ((31) / 10 : ℝ)) (b := ((78) / 25 : ℝ)) (L := (56664343 / 500000000 : ℝ)) (P := (872345601 / 500000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_11 n10 (by norm_num) (by norm_num) ⟨hu, h⟩
  · exact (capM_13 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `281530596429/500000000000` from `77/25` on. -/
private theorem capM_11 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : ((77) / 25 : ℝ) ≤ u) :
    ω u ≤ (281530596429 / 500000000000 : ℝ) := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50⟩ := CapChain562.node_bounds hω
  by_cases h : u ≤ ((31) / 10 : ℝ)
  · exact CapChain562.cap_on_step hω (a := ((77) / 25 : ℝ)) (b := ((31) / 10 : ℝ)) (L := (4765509 / 50000000 : ℝ)) (P := (867114237 / 500000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_9 n8 (by norm_num) (by norm_num) ⟨hu, h⟩
  · exact (capM_12 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `563347370589/1000000000000` from `153/50` on. -/
private theorem capM_10 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : ((153) / 50 : ℝ) ≤ u) :
    ω u ≤ (563347370589 / 1000000000000 : ℝ) := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50⟩ := CapChain562.node_bounds hω
  by_cases h : u ≤ ((77) / 25 : ℝ)
  · exact CapChain562.cap_on_step hω (a := ((153) / 50 : ℝ)) (b := ((77) / 25 : ℝ)) (L := (38480521 / 500000000 : ℝ)) (P := (861921477 / 500000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_7 n6 (by norm_num) (by norm_num) ⟨hu, h⟩
  · exact (capM_11 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `281832160691/500000000000` from `76/25` on. -/
private theorem capM_9 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : ((76) / 25 : ℝ) ≤ u) :
    ω u ≤ (281832160691 / 500000000000 : ℝ) := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50⟩ := CapChain562.node_bounds hω
  by_cases h : u ≤ ((153) / 50 : ℝ)
  · exact CapChain562.cap_on_step hω (a := ((76) / 25 : ℝ)) (b := ((153) / 50 : ℝ)) (L := (58268909 / 1000000000 : ℝ)) (P := (1713539537 / 1000000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_5 n4 (by norm_num) (by norm_num) ⟨hu, h⟩
  · exact (capM_10 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `141003592467/250000000000` from `151/50` on. -/
private theorem capM_8 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : ((151) / 50 : ℝ) ≤ u) :
    ω u ≤ (141003592467 / 250000000000 : ℝ) := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50⟩ := CapChain562.node_bounds hω
  by_cases h : u ≤ ((76) / 25 : ℝ)
  · exact CapChain562.cap_on_step hω (a := ((151) / 50 : ℝ)) (b := ((76) / 25 : ℝ)) (L := (19610357 / 500000000 : ℝ)) (P := (1703323397 / 1000000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_3 n2 (by norm_num) (by norm_num) ⟨hu, h⟩
  · exact (capM_9 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `564400000001/1000000000000` from `3` on. -/
private theorem capM_7 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : ((3) / 1 : ℝ) ≤ u) :
    ω u ≤ (564400000001 / 1000000000000 : ℝ) := by
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50⟩ := CapChain562.node_bounds hω
  by_cases h : u ≤ ((151) / 50 : ℝ)
  · exact CapChain562.cap_on_step hω (a := ((3) / 1 : ℝ)) (b := ((151) / 50 : ℝ)) (L := (4950657 / 250000000 : ℝ)) (P := (4233 / 2500 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) CapChain562.log_cert_1 n0 (by norm_num) (by norm_num) ⟨hu, h⟩
  · exact (capM_8 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `3527955651/6250000000` from `23265293/7766000` on, by the tangent form on `2` to `3`. -/
private theorem capM_6 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : (23265293 / 7766000 : ℝ) ≤ u) :
    ω u ≤ (3527955651 / 6250000000 : ℝ) := by
  by_cases h : u ≤ (3 / 1 : ℝ)
  · refine tan_cap hω (a := (23265293 / 7766000 : ℝ)) (b := (3 / 1 : ℝ)) (c := (3527955651 / 6250000000 : ℝ)) (L := (138629436153 / 200000000000 : ℝ)) (s := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num) (Set.mem_Icc.mpr ⟨hu, h⟩)
    have hl := (Wu04Integral.log_bounds 10 (y := ((3 / 1 : ℝ) - 1)) (by norm_num)).2
    exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ])
  · exact (capM_7 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `564684559353/1000000000000` from `23187633/7766000` on, by the tangent form on `2` to `3`. -/
private theorem capM_5 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : (23187633 / 7766000 : ℝ) ≤ u) :
    ω u ≤ (564684559353 / 1000000000000 : ℝ) := by
  by_cases h : u ≤ (23265293 / 7766000 : ℝ)
  · refine tan_cap hω (a := (23187633 / 7766000 : ℝ)) (b := (23265293 / 7766000 : ℝ)) (c := (564684559353 / 1000000000000 : ℝ)) (L := (345519589433 / 500000000000 : ℝ)) (s := (7766000 / 15499293 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num) (Set.mem_Icc.mpr ⟨hu, h⟩)
    have hl := (Wu04Integral.log_bounds 10 (y := ((23265293 / 7766000 : ℝ) - 1)) (by norm_num)).2
    exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ])
  · exact (capM_6 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `564885671597/1000000000000` from `23109973/7766000` on, by the tangent form on `2` to `3`. -/
private theorem capM_4 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : (23109973 / 7766000 : ℝ) ≤ u) :
    ω u ≤ (564885671597 / 1000000000000 : ℝ) := by
  by_cases h : u ≤ (23187633 / 7766000 : ℝ)
  · refine tan_cap hω (a := (23109973 / 7766000 : ℝ)) (b := (23187633 / 7766000 : ℝ)) (c := (564885671597 / 1000000000000 : ℝ)) (L := (686016032813 / 1000000000000 : ℝ)) (s := (7766000 / 15421633 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num) (Set.mem_Icc.mpr ⟨hu, h⟩)
    have hl := (Wu04Integral.log_bounds 10 (y := ((23187633 / 7766000 : ℝ) - 1)) (by norm_num)).2
    exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ])
  · exact (capM_5 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `565079503283/1000000000000` from `23032313/7766000` on, by the tangent form on `2` to `3`. -/
private theorem capM_3 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : (23032313 / 7766000 : ℝ) ≤ u) :
    ω u ≤ (565079503283 / 1000000000000 : ℝ) := by
  by_cases h : u ≤ (23109973 / 7766000 : ℝ)
  · refine tan_cap hω (a := (23032313 / 7766000 : ℝ)) (b := (23109973 / 7766000 : ℝ)) (c := (565079503283 / 1000000000000 : ℝ)) (L := (68096752733 / 100000000000 : ℝ)) (s := (7766000 / 15343973 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num) (Set.mem_Icc.mpr ⟨hu, h⟩)
    have hl := (Wu04Integral.log_bounds 10 (y := ((23109973 / 7766000 : ℝ) - 1)) (by norm_num)).2
    exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ])
  · exact (capM_4 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `565265892127/1000000000000` from `22954653/7766000` on, by the tangent form on `2` to `3`. -/
private theorem capM_2 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : (22954653 / 7766000 : ℝ) ≤ u) :
    ω u ≤ (565265892127 / 1000000000000 : ℝ) := by
  by_cases h : u ≤ (23032313 / 7766000 : ℝ)
  · refine tan_cap hω (a := (22954653 / 7766000 : ℝ)) (b := (23032313 / 7766000 : ℝ)) (c := (565265892127 / 1000000000000 : ℝ)) (L := (675893405061 / 1000000000000 : ℝ)) (s := (7766000 / 15266313 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num) (Set.mem_Icc.mpr ⟨hu, h⟩)
    have hl := (Wu04Integral.log_bounds 10 (y := ((23032313 / 7766000 : ℝ) - 1)) (by norm_num)).2
    exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ])
  · exact (capM_3 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `282722336141/500000000000` from `22876993/7766000` on, by the tangent form on `2` to `3`. -/
private theorem capM_1 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : (22876993 / 7766000 : ℝ) ≤ u) :
    ω u ≤ (282722336141 / 500000000000 : ℝ) := by
  by_cases h : u ≤ (22954653 / 7766000 : ℝ)
  · refine tan_cap hω (a := (22876993 / 7766000 : ℝ)) (b := (22954653 / 7766000 : ℝ)) (c := (282722336141 / 500000000000 : ℝ)) (L := (670793404713 / 1000000000000 : ℝ)) (s := (7766000 / 15188653 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num) (Set.mem_Icc.mpr ⟨hu, h⟩)
    have hl := (Wu04Integral.log_bounds 10 (y := ((22954653 / 7766000 : ℝ) - 1)) (by norm_num)).2
    exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ])
  · exact (capM_2 hω (le_of_not_ge h)).trans (by norm_num)

/-- `omega` is at most `565615674243/1000000000000` from `22799333/7766000` on, by the tangent form on `2` to `3`. -/
private theorem capM_0 {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : (22799333 / 7766000 : ℝ) ≤ u) :
    ω u ≤ (565615674243 / 1000000000000 : ℝ) := by
  by_cases h : u ≤ (22876993 / 7766000 : ℝ)
  · refine tan_cap hω (a := (22799333 / 7766000 : ℝ)) (b := (22876993 / 7766000 : ℝ)) (c := (565615674243 / 1000000000000 : ℝ)) (L := (41604203811 / 62500000000 : ℝ)) (s := (7766000 / 15110993 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num) (Set.mem_Icc.mpr ⟨hu, h⟩)
    have hl := (Wu04Integral.log_bounds 10 (y := ((22876993 / 7766000 : ℝ) - 1)) (by norm_num)).2
    exact hl.trans (by norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ])
  · exact (capM_1 hω (le_of_not_ge h)).trans (by norm_num)

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,13, Table 1 row 1 page 30, numerical maximisation of the Buchstab
integral, low window phi between 2 and 419 / 200. Class HARD. -/
theorem window_low {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : 2 ≤ φ) (hφtop : φ ≤ (419 / 200 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) φ ≤ ((24633499 / 1000000000) : ℝ) := by
  exact LeanLab.P2M.Decomp587k_r0j13.solution hω hz hφ (hφtop.trans (by norm_num))

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,13, Table 1 row 1 page 30, numerical maximisation of the Buchstab
integral, middle window phi between 419 / 200 and 219 / 100. PROVED by the forty band split of
`x 1` against the delay chain caps of `Task587CapChain562`. -/
theorem window_mid {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (419 / 200 : ℝ) ≤ φ) (hφtop : φ ≤ (219 / 100 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) φ ≤ ((24633499 / 1000000000) : ℝ) := by
  classical
  have hlo : ∀ j : Fin 3, (0 : ℝ) < (r0j13_lo j : ℝ) := by
    intro j; fin_cases j <;> norm_num [r0j13_lo]
  have hle : ∀ j : Fin 3, ((r0j13_lo j : ℝ)) ≤ ((r0j13_hi j : ℝ)) := by
    intro j; fin_cases j <;> norm_num [r0j13_lo, r0j13_hi]
  have hsep : ∀ i j : Fin 3, i < j → ((r0j13_hi i : ℝ)) ≤ ((r0j13_lo j : ℝ)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [r0j13_lo, r0j13_hi] <;> norm_num
  have hbox : domain (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) =
      Set.univ.pi (fun j : Fin 3 => Set.Icc ((r0j13_lo j : ℝ)) ((r0j13_hi j : ℝ))) := by
    rw [domain_eq_box_of_separated _ _ hsep]
    ext x
    exact ⟨fun h j _ => ⟨h.1 j, h.2 j⟩,
      fun h => ⟨fun j => (h j (Set.mem_univ j)).1, fun j => (h j (Set.mem_univ j)).2⟩⟩
  set box : Set (Fin 3 → ℝ) :=
    Set.univ.pi (fun j : Fin 3 => Set.Icc ((r0j13_lo j : ℝ)) ((r0j13_hi j : ℝ))) with hbox'
  set K : (Fin 3 → ℝ) → ℝ := fun x => ((∏ j, x j) * x 1)⁻¹ with hK
  set ff : (Fin 3 → ℝ) → ℝ :=
    fun x => ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) with hff
  set bb : Fin 41 → ℝ := ![(100 : ℝ) / 353, (4000 : ℝ) / 14057, (2000 : ℝ) / 6997, (4000 : ℝ) / 13931, (1000 : ℝ) / 3467, (800 : ℝ) / 2761, (2000 : ℝ) / 6871, (4000 : ℝ) / 13679, (250 : ℝ) / 851, (4000 : ℝ) / 13553, (400 : ℝ) / 1349, (4000 : ℝ) / 13427, (1000 : ℝ) / 3341, (4000 : ℝ) / 13301, (2000 : ℝ) / 6619, (160 : ℝ) / 527, (500 : ℝ) / 1639, (4000 : ℝ) / 13049, (2000 : ℝ) / 6493, (4000 : ℝ) / 12923, (200 : ℝ) / 643, (4000 : ℝ) / 12797, (2000 : ℝ) / 6367, (4000 : ℝ) / 12671, (125 : ℝ) / 394, (800 : ℝ) / 2509, (2000 : ℝ) / 6241, (4000 : ℝ) / 12419, (1000 : ℝ) / 3089, (4000 : ℝ) / 12293, (400 : ℝ) / 1223, (4000 : ℝ) / 12167, (500 : ℝ) / 1513, (4000 : ℝ) / 12041, (2000 : ℝ) / 5989, (800 : ℝ) / 2383, (1000 : ℝ) / 2963, (4000 : ℝ) / 11789, (2000 : ℝ) / 5863, (4000 : ℝ) / 11663, (10 : ℝ) / 29] with hbb
  set Aa : Fin 40 → ℝ := ![(161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (161 / 50 : ℝ), (16 / 5 : ℝ), (159 / 50 : ℝ), (79 / 25 : ℝ), (157 / 50 : ℝ), (78 / 25 : ℝ), (31 / 10 : ℝ), (77 / 25 : ℝ), (153 / 50 : ℝ), (76 / 25 : ℝ), (151 / 50 : ℝ), (23265293 / 7766000 : ℝ), (23109973 / 7766000 : ℝ), (22954653 / 7766000 : ℝ), (22799333 / 7766000 : ℝ)] with hAa
  set Cc : Fin 40 → ℝ := ![(5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (5618 / 10000 : ℝ), (899004411 / 1600000000 : ℝ), (11240408717 / 20000000000 : ℝ), (22487309519 / 40000000000 : ℝ), (281183116561 / 500000000000 : ℝ), (281286298077 / 500000000000 : ℝ), (562803613549 / 1000000000000 : ℝ), (281530596429 / 500000000000 : ℝ), (563347370589 / 1000000000000 : ℝ), (281832160691 / 500000000000 : ℝ), (141003592467 / 250000000000 : ℝ), (3527955651 / 6250000000 : ℝ), (564885671597 / 1000000000000 : ℝ), (565265892127 / 1000000000000 : ℝ), (565615674243 / 1000000000000 : ℝ)] with hCc
  set Ss : Fin 40 → Set (Fin 3 → ℝ) :=
    fun j => {y : Fin 3 → ℝ | y 1 ∈ Set.Icc (bb j.castSucc) (bb j.succ)} with hSs
  have hbb0 : bb 0 = (100 / 353 : ℝ) := by rw [hbb]; norm_num
  have hbbM : bb (⟨40, by norm_num⟩ : Fin 41) = (10 / 29 : ℝ) := by rw [hbb]; norm_num
  have hbbpos : ∀ j : Fin 41, (0 : ℝ) < bb j := by intro j; rw [hbb]; fin_cases j <;> norm_num
  have hbbstep : ∀ j : Fin 40, bb j.castSucc ≤ bb j.succ := by
    intro j; rw [hbb]; fin_cases j <;> norm_num [Fin.castSucc, Fin.succ]
  have hCcpos : ∀ j : Fin 40, (0 : ℝ) < Cc j := by intro j; rw [hCc]; fin_cases j <;> norm_num

  have hcapk : ∀ k : Fin 40, ∀ u : ℝ, Aa k ≤ u → ω u ≤ Cc k := by
    intro k
    fin_cases k
    · intro u hu
      rw [show Aa ⟨0, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨0, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨1, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨1, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨2, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨2, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨3, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨3, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨4, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨4, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨5, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨5, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨6, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨6, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨7, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨7, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨8, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨8, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨9, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨9, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨10, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨10, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨11, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨11, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨12, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨12, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨13, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨13, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨14, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨14, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨15, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨15, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨16, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨16, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨17, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨17, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨18, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨18, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨19, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨19, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨20, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨20, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨21, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨21, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨22, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨22, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨23, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨23, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨24, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨24, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨25, by norm_num⟩ = (161 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨25, by norm_num⟩ = (5618 / 10000 : ℝ) from by rw [hCc]; norm_num]
      exact capT hω hu
    · intro u hu
      rw [show Aa ⟨26, by norm_num⟩ = (16 / 5 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨26, by norm_num⟩ = (899004411 / 1600000000 : ℝ) from by rw [hCc]; norm_num]
      exact capM_17 hω hu
    · intro u hu
      rw [show Aa ⟨27, by norm_num⟩ = (159 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨27, by norm_num⟩ = (11240408717 / 20000000000 : ℝ) from by rw [hCc]; norm_num]
      exact capM_16 hω hu
    · intro u hu
      rw [show Aa ⟨28, by norm_num⟩ = (79 / 25 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨28, by norm_num⟩ = (22487309519 / 40000000000 : ℝ) from by rw [hCc]; norm_num]
      exact capM_15 hω hu
    · intro u hu
      rw [show Aa ⟨29, by norm_num⟩ = (157 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨29, by norm_num⟩ = (281183116561 / 500000000000 : ℝ) from by rw [hCc]; norm_num]
      exact capM_14 hω hu
    · intro u hu
      rw [show Aa ⟨30, by norm_num⟩ = (78 / 25 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨30, by norm_num⟩ = (281286298077 / 500000000000 : ℝ) from by rw [hCc]; norm_num]
      exact capM_13 hω hu
    · intro u hu
      rw [show Aa ⟨31, by norm_num⟩ = (31 / 10 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨31, by norm_num⟩ = (562803613549 / 1000000000000 : ℝ) from by rw [hCc]; norm_num]
      exact capM_12 hω hu
    · intro u hu
      rw [show Aa ⟨32, by norm_num⟩ = (77 / 25 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨32, by norm_num⟩ = (281530596429 / 500000000000 : ℝ) from by rw [hCc]; norm_num]
      exact capM_11 hω hu
    · intro u hu
      rw [show Aa ⟨33, by norm_num⟩ = (153 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨33, by norm_num⟩ = (563347370589 / 1000000000000 : ℝ) from by rw [hCc]; norm_num]
      exact capM_10 hω hu
    · intro u hu
      rw [show Aa ⟨34, by norm_num⟩ = (76 / 25 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨34, by norm_num⟩ = (281832160691 / 500000000000 : ℝ) from by rw [hCc]; norm_num]
      exact capM_9 hω hu
    · intro u hu
      rw [show Aa ⟨35, by norm_num⟩ = (151 / 50 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨35, by norm_num⟩ = (141003592467 / 250000000000 : ℝ) from by rw [hCc]; norm_num]
      exact capM_8 hω hu
    · intro u hu
      rw [show Aa ⟨36, by norm_num⟩ = (23265293 / 7766000 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨36, by norm_num⟩ = (3527955651 / 6250000000 : ℝ) from by rw [hCc]; norm_num]
      exact capM_6 hω hu
    · intro u hu
      rw [show Aa ⟨37, by norm_num⟩ = (23109973 / 7766000 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨37, by norm_num⟩ = (564885671597 / 1000000000000 : ℝ) from by rw [hCc]; norm_num]
      exact capM_4 hω hu
    · intro u hu
      rw [show Aa ⟨38, by norm_num⟩ = (22954653 / 7766000 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨38, by norm_num⟩ = (565265892127 / 1000000000000 : ℝ) from by rw [hCc]; norm_num]
      exact capM_2 hω hu
    · intro u hu
      rw [show Aa ⟨39, by norm_num⟩ = (22799333 / 7766000 : ℝ) from by rw [hAa]; norm_num] at hu
      rw [show Cc ⟨39, by norm_num⟩ = (565615674243 / 1000000000000 : ℝ) from by rw [hCc]; norm_num]
      exact capM_0 hω hu
  have hAb : ∀ j : Fin 40, Aa j ≤ (1053977 / 776600 : ℝ) * (bb j.succ)⁻¹ - 1 := by
    intro j; rw [hAa, hbb]; fin_cases j <;> norm_num [Fin.succ]

  have hcover : ∀ y : ℝ, bb 0 ≤ y → y ≤ bb (⟨40, by norm_num⟩ : Fin 41) →
      ∃ j : Fin 40, y ∈ Set.Icc (bb j.castSucc) (bb j.succ) := by
    intro y h0 hy
    rcases le_total y (bb ⟨1, by norm_num⟩) with h1 | h1
    · exact ⟨⟨0, by norm_num⟩, h0, h1⟩
    rcases le_total y (bb ⟨2, by norm_num⟩) with h2 | h2
    · exact ⟨⟨1, by norm_num⟩, h1, h2⟩
    rcases le_total y (bb ⟨3, by norm_num⟩) with h3 | h3
    · exact ⟨⟨2, by norm_num⟩, h2, h3⟩
    rcases le_total y (bb ⟨4, by norm_num⟩) with h4 | h4
    · exact ⟨⟨3, by norm_num⟩, h3, h4⟩
    rcases le_total y (bb ⟨5, by norm_num⟩) with h5 | h5
    · exact ⟨⟨4, by norm_num⟩, h4, h5⟩
    rcases le_total y (bb ⟨6, by norm_num⟩) with h6 | h6
    · exact ⟨⟨5, by norm_num⟩, h5, h6⟩
    rcases le_total y (bb ⟨7, by norm_num⟩) with h7 | h7
    · exact ⟨⟨6, by norm_num⟩, h6, h7⟩
    rcases le_total y (bb ⟨8, by norm_num⟩) with h8 | h8
    · exact ⟨⟨7, by norm_num⟩, h7, h8⟩
    rcases le_total y (bb ⟨9, by norm_num⟩) with h9 | h9
    · exact ⟨⟨8, by norm_num⟩, h8, h9⟩
    rcases le_total y (bb ⟨10, by norm_num⟩) with h10 | h10
    · exact ⟨⟨9, by norm_num⟩, h9, h10⟩
    rcases le_total y (bb ⟨11, by norm_num⟩) with h11 | h11
    · exact ⟨⟨10, by norm_num⟩, h10, h11⟩
    rcases le_total y (bb ⟨12, by norm_num⟩) with h12 | h12
    · exact ⟨⟨11, by norm_num⟩, h11, h12⟩
    rcases le_total y (bb ⟨13, by norm_num⟩) with h13 | h13
    · exact ⟨⟨12, by norm_num⟩, h12, h13⟩
    rcases le_total y (bb ⟨14, by norm_num⟩) with h14 | h14
    · exact ⟨⟨13, by norm_num⟩, h13, h14⟩
    rcases le_total y (bb ⟨15, by norm_num⟩) with h15 | h15
    · exact ⟨⟨14, by norm_num⟩, h14, h15⟩
    rcases le_total y (bb ⟨16, by norm_num⟩) with h16 | h16
    · exact ⟨⟨15, by norm_num⟩, h15, h16⟩
    rcases le_total y (bb ⟨17, by norm_num⟩) with h17 | h17
    · exact ⟨⟨16, by norm_num⟩, h16, h17⟩
    rcases le_total y (bb ⟨18, by norm_num⟩) with h18 | h18
    · exact ⟨⟨17, by norm_num⟩, h17, h18⟩
    rcases le_total y (bb ⟨19, by norm_num⟩) with h19 | h19
    · exact ⟨⟨18, by norm_num⟩, h18, h19⟩
    rcases le_total y (bb ⟨20, by norm_num⟩) with h20 | h20
    · exact ⟨⟨19, by norm_num⟩, h19, h20⟩
    rcases le_total y (bb ⟨21, by norm_num⟩) with h21 | h21
    · exact ⟨⟨20, by norm_num⟩, h20, h21⟩
    rcases le_total y (bb ⟨22, by norm_num⟩) with h22 | h22
    · exact ⟨⟨21, by norm_num⟩, h21, h22⟩
    rcases le_total y (bb ⟨23, by norm_num⟩) with h23 | h23
    · exact ⟨⟨22, by norm_num⟩, h22, h23⟩
    rcases le_total y (bb ⟨24, by norm_num⟩) with h24 | h24
    · exact ⟨⟨23, by norm_num⟩, h23, h24⟩
    rcases le_total y (bb ⟨25, by norm_num⟩) with h25 | h25
    · exact ⟨⟨24, by norm_num⟩, h24, h25⟩
    rcases le_total y (bb ⟨26, by norm_num⟩) with h26 | h26
    · exact ⟨⟨25, by norm_num⟩, h25, h26⟩
    rcases le_total y (bb ⟨27, by norm_num⟩) with h27 | h27
    · exact ⟨⟨26, by norm_num⟩, h26, h27⟩
    rcases le_total y (bb ⟨28, by norm_num⟩) with h28 | h28
    · exact ⟨⟨27, by norm_num⟩, h27, h28⟩
    rcases le_total y (bb ⟨29, by norm_num⟩) with h29 | h29
    · exact ⟨⟨28, by norm_num⟩, h28, h29⟩
    rcases le_total y (bb ⟨30, by norm_num⟩) with h30 | h30
    · exact ⟨⟨29, by norm_num⟩, h29, h30⟩
    rcases le_total y (bb ⟨31, by norm_num⟩) with h31 | h31
    · exact ⟨⟨30, by norm_num⟩, h30, h31⟩
    rcases le_total y (bb ⟨32, by norm_num⟩) with h32 | h32
    · exact ⟨⟨31, by norm_num⟩, h31, h32⟩
    rcases le_total y (bb ⟨33, by norm_num⟩) with h33 | h33
    · exact ⟨⟨32, by norm_num⟩, h32, h33⟩
    rcases le_total y (bb ⟨34, by norm_num⟩) with h34 | h34
    · exact ⟨⟨33, by norm_num⟩, h33, h34⟩
    rcases le_total y (bb ⟨35, by norm_num⟩) with h35 | h35
    · exact ⟨⟨34, by norm_num⟩, h34, h35⟩
    rcases le_total y (bb ⟨36, by norm_num⟩) with h36 | h36
    · exact ⟨⟨35, by norm_num⟩, h35, h36⟩
    rcases le_total y (bb ⟨37, by norm_num⟩) with h37 | h37
    · exact ⟨⟨36, by norm_num⟩, h36, h37⟩
    rcases le_total y (bb ⟨38, by norm_num⟩) with h38 | h38
    · exact ⟨⟨37, by norm_num⟩, h37, h38⟩
    rcases le_total y (bb ⟨39, by norm_num⟩) with h39 | h39
    · exact ⟨⟨38, by norm_num⟩, h38, h39⟩
    rcases le_total y (bb ⟨40, by norm_num⟩) with h40 | h40
    · exact ⟨⟨39, by norm_num⟩, h39, h40⟩
    · exact ⟨⟨39, by norm_num⟩, h39, hy⟩

  have harg : ∀ (j : Fin 40) (x : Fin 3 → ℝ), x ∈ box → x ∈ Ss j →
      Aa j ≤ (φ - ∑ i, x i) / x 1 := by
    intro j x hxbox hx
    have hmem : ∀ i : Fin 3, ((r0j13_lo i : ℝ)) ≤ x i ∧ x i ≤ ((r0j13_hi i : ℝ)) :=
      fun i => ⟨(hxbox i (Set.mem_univ i)).1, (hxbox i (Set.mem_univ i)).2⟩
    have hx1pos : 0 < x 1 := (hlo 1).trans_le (hmem 1).1
    have hnum : (1053977 / 776600 : ℝ) ≤ φ - x 0 - x 2 := by
      have htp : (1053977 / 776600 : ℝ) = 419 / 200 - (r0j13_hi 0 : ℝ) - (r0j13_hi 2 : ℝ) := by
        norm_num [r0j13_hi]
      rw [htp]
      linarith [hφ, (hmem 0).2, (hmem 2).2]
    have hinv : ((bb j.succ))⁻¹ ≤ (x 1)⁻¹ := inv_anti₀ hx1pos hx.2
    have hstep1 : (1053977 / 776600 : ℝ) * ((bb j.succ))⁻¹ ≤
        (1053977 / 776600 : ℝ) * (x 1)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv (by norm_num)
    have hstep2 : (1053977 / 776600 : ℝ) * (x 1)⁻¹ ≤ (φ - x 0 - x 2) * (x 1)⁻¹ :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    have hfin : (φ - x 0 - x 2) * (x 1)⁻¹ = (φ - ∑ i, x i) / x 1 + 1 := by
      rw [Fin.sum_univ_three, div_eq_mul_inv]
      field_simp
      ring
    have hAbj := hAb j
    linarith [hstep1, hstep2, hfin, hAbj]
  have hpt : ∀ x ∈ box, ff x ≤ ∑ j : Fin 40, Cc j * (Ss j).indicator K x := by
    intro x hxbox
    have hmem : ∀ i : Fin 3, ((r0j13_lo i : ℝ)) ≤ x i ∧ x i ≤ ((r0j13_hi i : ℝ)) :=
      fun i => ⟨(hxbox i (Set.mem_univ i)).1, (hxbox i (Set.mem_univ i)).2⟩
    have hx1pos : 0 < x 1 := (hlo 1).trans_le (hmem 1).1
    have hKpos : 0 < K x := by
      rw [hK]
      exact inv_pos.mpr (mul_pos (prod_pos fun i _ => (hlo i).trans_le (hmem i).1) hx1pos)
    have hlow1 : bb 0 ≤ x 1 := by rw [hbb0]; simpa [r0j13_lo] using (hmem 1).1
    have hhigh1 : x 1 ≤ bb (⟨40, by norm_num⟩ : Fin 41) := by
      rw [hbbM]; simpa [r0j13_hi] using (hmem 1).2
    obtain ⟨j0, hj0⟩ := hcover (x 1) hlow1 hhigh1
    have hmemj : x ∈ Ss j0 := hj0
    have hcap := hcapk j0 ((φ - ∑ i, x i) / x 1) (harg j0 x hxbox hmemj)
    have hffeq : ff x = ω ((φ - ∑ i, x i) / x 1) * K x := by
      rw [hff, hK]
      rfl
    rw [hffeq]
    refine le_trans (mul_le_mul_of_nonneg_right hcap hKpos.le) ?_
    have hsingle : Cc j0 * K x ≤ ∑ j : Fin 40, Cc j * (Ss j).indicator K x := by
      have hle := Finset.single_le_sum
        (f := fun j : Fin 40 => Cc j * (Ss j).indicator K x) (fun i _ => by
          have hik : 0 ≤ (Ss i).indicator K x := by
            by_cases hi : x ∈ Ss i
            · rw [Set.indicator_of_mem hi]; exact hKpos.le
            · rw [Set.indicator_of_notMem hi]
          exact mul_nonneg (le_of_lt (hCcpos i)) hik) (Finset.mem_univ j0)
      rwa [Set.indicator_of_mem hmemj] at hle
    exact hsingle
  have hboxm : MeasurableSet box := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hmeas : ∀ j : Fin 40, MeasurableSet (Ss j) := by
    intro j
    rw [hSs]
    exact measurableSet_Icc.preimage (measurable_pi_apply 1)
  have hKint : IntegrableOn K box volume := by
    refine ContinuousOn.integrableOn_compact (isCompact_univ_pi (fun _ => isCompact_Icc)) ?_
    rw [hK]
    refine ContinuousOn.inv₀ (by fun_prop) ?_
    intro x hx
    have hp : ∀ i : Fin 3, 0 < x i := fun i => (hlo i).trans_le (hx i (Set.mem_univ i)).1
    exact (mul_pos (prod_pos fun i _ => hp i) (hp 1)).ne'
  have hSint : ∀ j : Fin 40, IntegrableOn ((Ss j).indicator K) box volume :=
    fun j => hKint.indicator (hmeas j)
  have hsumint : IntegrableOn (fun x => ∑ j : Fin 40, Cc j * (Ss j).indicator K x) box volume := by
    have h : ∀ j ∈ (Finset.univ : Finset (Fin 40)),
        Integrable (fun x => Cc j * (Ss j).indicator K x) (volume.restrict box) :=
      fun j _ => (hSint j).const_mul _
    exact integrable_finset_sum _ h
  have hfint : IntegrableOn ff box volume := by
    rw [hff]
    have hinner : ContinuousOn (fun x : Fin 3 → ℝ => (φ - ∑ j, x j) / x 1) box := by
      have h1 : ContinuousOn (fun x : Fin 3 → ℝ => (φ - ∑ j, x j)) box := by fun_prop
      have h2 : ContinuousOn (fun x : Fin 3 → ℝ => x 1) box := by fun_prop
      exact h1.div h2 (fun x hx => ((hlo 1).trans_le (hx 1 (Set.mem_univ 1)).1).ne')
    have hbig : ∀ x ∈ box, (1 : ℝ) ≤ (φ - ∑ j, x j) / x 1 := by
      intro x hx
      have hmem : ∀ i : Fin 3, ((r0j13_lo i : ℝ)) ≤ x i ∧ x i ≤ ((r0j13_hi i : ℝ)) :=
        fun i => ⟨(hx i (Set.mem_univ i)).1, (hx i (Set.mem_univ i)).2⟩
      have hx1pos : 0 < x 1 := (hlo 1).trans_le (hmem 1).1
      have h0v : x 0 ≤ (100 / 353 : ℝ) := by simpa [r0j13_hi] using (hmem 0).2
      have h1v : x 1 ≤ (10 / 29 : ℝ) := by simpa [r0j13_hi] using (hmem 1).2
      have h2v : x 2 ≤ (5 / 11 : ℝ) := by simpa [r0j13_hi] using (hmem 2).2
      rw [le_div_iff₀ hx1pos, Fin.sum_univ_three]
      linarith
    have hden : ContinuousOn (fun x : Fin 3 → ℝ => (∏ j, x j) * x 1) box := by fun_prop
    have hcont : ContinuousOn
        (fun x : Fin 3 → ℝ => ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1)) box :=
      ContinuousOn.div (hω.1.comp hinner (fun x hx => Set.mem_Ici.mpr (hbig x hx))) hden
        (fun x hx => by
          have hp : ∀ i : Fin 3, 0 < x i := fun i => (hlo i).trans_le (hx i (Set.mem_univ i)).1
          exact (mul_pos (prod_pos fun i _ => hp i) (hp 1)).ne')
    exact hcont.integrableOn_compact (isCompact_univ_pi (fun _ => isCompact_Icc))
  have hband : ∀ j : Fin 40, (∫ x in box, (Ss j).indicator K x) =
      Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) * ((bb j.castSucc)⁻¹ - (bb j.succ)⁻¹) *
        Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) := by
    intro j
    have hla : ((r0j13_lo 1 : ℝ)) ≤ bb j.castSucc := by
      rw [hbb]; fin_cases j <;> norm_num [Fin.castSucc, r0j13_lo]
    have hbh : bb j.succ ≤ ((r0j13_hi 1 : ℝ)) := by
      rw [hbb]; fin_cases j <;> norm_num [Fin.succ, r0j13_hi]
    have hres := band_mass3 (fun i => (r0j13_lo i : ℝ)) (fun i => (r0j13_hi i : ℝ)) hlo hle
      (a := bb j.castSucc) (b := bb j.succ) (hbbpos j.castSucc) (hbbstep j) hla hbh
    simpa [hSs, hbox', hK] using hres
  have hfirst : buchstabIntegral ω 1 (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) φ
      = ∫ x in box, ff x := by
    rw [buchstabIntegral, hbox]
    rfl
  rw [hfirst]
  refine le_trans (setIntegral_mono_on hfint hsumint hboxm hpt) ?_
  have hsum_eval : (∫ x in box, (∑ j : Fin 40, Cc j * (Ss j).indicator K x))
      = ∑ j : Fin 40, Cc j * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) *
          ((bb j.castSucc)⁻¹ - (bb j.succ)⁻¹) *
            Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ))) := by
    rw [integral_finsetSum _ (fun j _ => (hSint j).const_mul (Cc j))]
    exact Finset.sum_congr rfl (fun j _ => by rw [integral_const_mul, hband j])
  rw [hsum_eval]
  have hl0 : Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) ≤ (251629142 / 1000000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 10 (y := ((454 : ℝ) / 353)) (by norm_num)).2
    have he : ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) = (454 : ℝ) / 353 := by
      norm_num [r0j13_lo, r0j13_hi]
    rw [he]
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hl2 : Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) ≤ (276253378 / 1000000000 : ℝ) := by
    have h := (Wu04Integral.log_bounds 10 (y := ((29 : ℝ) / 22)) (by norm_num)).2
    have he : ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) = (29 : ℝ) / 22 := by
      norm_num [r0j13_lo, r0j13_hi]
    rw [he]
    refine h.trans ?_
    norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
  have hD : ∀ j : Fin 40, (bb j.castSucc)⁻¹ - (bb j.succ)⁻¹ = (63 / 4000 : ℝ) := by
    intro j; rw [hbb]; fin_cases j <;> norm_num [Fin.castSucc, Fin.succ]
  have hlog0 : 0 ≤ Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) :=
    Real.log_nonneg (by norm_num [r0j13_lo, r0j13_hi])
  have hlog2 : 0 ≤ Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) :=
    Real.log_nonneg (by norm_num [r0j13_lo, r0j13_hi])
  have hQ : (∑ j : Fin 40, Cc j) ≤ (22495 / 1000 : ℝ) := by
    rw [hCc]; norm_num [Fin.sum_univ_succ]
  have hQ0 : 0 ≤ (∑ j : Fin 40, Cc j) := Finset.sum_nonneg (fun j _ => (hCcpos j).le)
  have hfac : (∑ j : Fin 40, Cc j * (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) *
          ((bb j.castSucc)⁻¹ - (bb j.succ)⁻¹) *
            Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ))))
      = (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) * (63 / 4000 : ℝ) *
          Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ))) * (∑ j : Fin 40, Cc j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hD j]
    ring
  rw [hfac]
  have hprod : Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) * (63 / 4000 : ℝ) *
        Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) ≤
      (251629142 / 1000000000 : ℝ) * (63 / 4000 : ℝ) * (276253378 / 1000000000 : ℝ) := by
    have h1 : Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) *
        Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) ≤
        (251629142 / 1000000000 : ℝ) * (276253378 / 1000000000 : ℝ) :=
      mul_le_mul hl0 hl2 hlog2 (by norm_num)
    nlinarith [h1, hlog0, hlog2]
  have hprod0 : 0 ≤ Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) * (63 / 4000 : ℝ) *
        Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ)) := by positivity
  calc (Real.log ((r0j13_hi 0 : ℝ) / (r0j13_lo 0 : ℝ)) * (63 / 4000 : ℝ) *
          Real.log ((r0j13_hi 2 : ℝ) / (r0j13_lo 2 : ℝ))) * (∑ j : Fin 40, Cc j)
      ≤ ((251629142 / 1000000000 : ℝ) * (63 / 4000 : ℝ) * (276253378 / 1000000000 : ℝ)) *
          (22495 / 1000 : ℝ) := mul_le_mul hprod hQ hQ0 (by norm_num)
    _ ≤ (24633499 / 1000000000 : ℝ) := by norm_num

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

/-- The window phi at least 219 / 100, CONDITIONAL ON the LEAF `omega_cap`.
Wu 2004 Lemma 5.2 page 26, D2,13, Table 1 row 1 page 30. -/
theorem window_high {ω : ℝ → ℝ} (hω : IsBuchstab ω) {φ : ℝ} (hφ : (219 / 100 : ℝ) ≤ φ) :
    buchstabIntegral ω 1 (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) φ ≤ ((24633499 / 1000000000) : ℝ) := by
  have h := cell_integral_cap hω (n := 1) 4 r0j13_lo r0j13_hi (A := (16 / 5 : ℝ)) (C := (562 / 1000 : ℝ))
    (by norm_num) (by norm_num) (fun u hu => omega_cap hω hu)
    (by intro j; fin_cases j <;> norm_num [r0j13_lo])
    (by intro j; fin_cases j <;> norm_num [r0j13_lo, r0j13_hi])
    (fun x hx => argument_ge (d := 3) (1 : Fin 3) (lo := r0j13_lo) (hi := r0j13_hi)
      (A := (16 / 5 : ℝ)) (P := (219 / 100 : ℝ)) (by norm_num)
      (by intro j; fin_cases j <;> norm_num [r0j13_lo]) hφ
      (by norm_num [r0j13_hi, Fin.sum_univ_three]) hx)
  change buchstabIntegral ω 1 (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) φ ≤
    (562 / 1000 : ℝ) * (∫ x in domain (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)),
      cellPoly 4 (1 : Fin 3) r0j13_lo r0j13_hi x) at h
  rw [r0j13_integral] at h
  exact h.trans (by norm_num)

/-- Exactly the parent statement `r0j13_short`, PROVED from the LEAFs
`omega_cap`, `window_low` and `window_mid`. CONDITIONAL ON those LEAFs.
Wu 2004 Lemma 5.2 page 26, D2,13, Table 1 row 1 page 30. -/
theorem r0j13_short_of_leaves {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : 2 ≤ φ) (hφtop : φ ≤ (7 / 2 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j13_lo j : ℝ)) (fun j => (r0j13_hi j : ℝ)) φ ≤ ((24633499 / 1000000000) : ℝ) := by
  rcases le_total φ (419 / 200 : ℝ) with h1 | h1
  · exact window_low hω hz hφ h1
  rcases le_total φ (219 / 100 : ℝ) with h2 | h2
  · exact window_mid hω hz h1 h2
  · exact window_high hω h2

end LeanLab.ChenDoubleSieve.Task587.SplitR0J13
