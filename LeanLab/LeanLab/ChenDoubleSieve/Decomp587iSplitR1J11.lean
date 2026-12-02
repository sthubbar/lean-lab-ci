import LeanLab.ChenDoubleSieve.Decomp587i
import LeanLab.ChenDoubleSieve.Task587CapChain1122

/-!
Split of `r1j11_short` from `LeanLab.ChenDoubleSieve.Decomp587i`.
Wu 2004 Lemma 5.2 page 26, D2,11, Table 1 row 2 page 30. Source: https://arxiv.org/abs/0705.1652.
The window two to seven halves for phi is cut at 441 / 200 and 241 / 100.
Above 241 / 100 the kernel argument is at least 3 on the whole box, so a uniform cap
5655 / 10000 on Buchstab's function and the exact reciprocal polynomial moment close it;
that glue is proved here. The cap and the two low windows are the LEAFs.
The low window is reduced to one explicit polynomial integral using a cubic
Buchstab majorant and a reciprocal fifth-power certificate.
AI wrote the Lean code. Binary Goldbach is open.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
open Real Set Finset MeasureTheory
namespace LeanLab.ChenDoubleSieve.Task587.SplitR1J11
open Wu04Functional

/-- Buchstab function cap, Wu 2004 Lemma 2.10 page 9 with the numerical values of
omega used for Lemma 5.2 page 26, D2,11, Table 1 row 2 page 30. For u at least 3 one has omega u at most
5655 / 10000; numerically the last crossing of this level is below 3 and omega tends to
exp of minus gamma, about 0.5615. PROVED in Task587CapChain1122. -/
theorem omega_cap {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : (3 : ℝ) ≤ u) :
    ω u ≤ (5655 / 10000 : ℝ) :=
  CapChain.cap_5655 hω hu

lemma log_le_cubic {y : ℝ} (hy : 0 < y) :
    log y ≤ (y - 1) - (y - 1) ^ 2 / 2 + (y - 1) ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t => (t - 1) - (t - 1) ^ 2 / 2 + (t - 1) ^ 3 / 3 - log t
  have hd {t : ℝ} (ht : 0 < t) : HasDerivAt f ((t - 1) ^ 3 / t) t := by
    convert ((((hasDerivAt_id t).sub_const 1).sub
      ((((hasDerivAt_id t).sub_const 1).pow 2).div_const 2)).add
      ((((hasDerivAt_id t).sub_const 1).pow 3).div_const 3)).sub
      ((hasDerivAt_id t).log ht.ne') using 1 <;>
      first
      | (ext x; simp [f, div_eq_mul_inv])
      | (simp only [id_eq]; field_simp; ring)
  have hc {a b : ℝ} (ha : 0 < a) : ContinuousOn f (Icc a b) := by
    apply ContinuousOn.sub (by fun_prop)
    exact continuousOn_id.log (fun t ht => ne_of_gt (ha.trans_le ht.1))
  have hf1 : f 1 = 0 := by norm_num [f]
  by_cases h : y ≤ 1
  · have hm := antitoneOn_of_deriv_nonpos (convex_Icc y 1) (hc hy)
      (fun t ht => (hd (hy.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hd (hy.trans_le (interior_subset ht).1)).deriv]
        exact div_nonpos_of_nonpos_of_nonneg
          (show (t - 1) ^ 3 ≤ 0 by
            simpa only [pow_succ] using mul_nonpos_of_nonneg_of_nonpos
              (sq_nonneg (t - 1)) (show t - 1 ≤ 0 by linarith [(interior_subset ht).2]))
          (hy.trans_le (interior_subset ht).1).le)
    have hh := hm (show y ∈ Icc y 1 from ⟨le_rfl, h⟩)
      (show 1 ∈ Icc y 1 from ⟨h, le_rfl⟩) h
    rw [hf1] at hh
    dsimp [f] at hh
    linarith
  · have h' : 1 ≤ y := (lt_of_not_ge h).le
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc 1 y) (hc (by norm_num))
      (fun t ht => (hd (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hd (by linarith [(interior_subset ht).1])).deriv]
        exact div_nonneg (pow_nonneg (by linarith [(interior_subset ht).1]) _)
          (by linarith [(interior_subset ht).1]))
    have hh := hm (show 1 ∈ Icc 1 y from ⟨le_rfl, h'⟩)
      (show y ∈ Icc 1 y from ⟨h', le_rfl⟩) h'
    rw [hf1] at hh
    dsimp [f] at hh
    linarith

lemma omega_cubic {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : 2 ≤ u) :
    ω u ≤ 56716 / 100000 + (68 / 100000) * (u - 11 / 4) -
      (5324 / 100000) * (u - 11 / 4) ^ 2 +
      (7052 / 100000) * (u - 11 / 4) ^ 3 := by
  by_cases h3 : u ≤ 3
  · have hl : log (7 / 4 : ℝ) ≤ 559616 / 1000000 := by
      apply ((Wu04Integral.log_bounds 8 (y := (7 / 4 : ℝ)) (by norm_num)).2).trans
      norm_num [Wu04Integral.logUpper, Wu04Integral.logLower, Finset.sum_range_succ]
    have ht := log_le_cubic (y := (u - 1) / (7 / 4))
      (div_pos (by linarith) (by norm_num))
    rw [log_div (by linarith : u - 1 ≠ 0) (by norm_num : (7 / 4 : ℝ) ≠ 0)] at ht
    let v := u - 11 / 4
    have hq : (0 : ℝ) ≤ (1763 / 25000) * v ^ 4 +
        (8077001 / 102900000) * v ^ 3 + (85923 / 4900000) * v ^ 2 -
        (1679 / 700000) * v + 37 / 500000 := by
      nlinarith only [
        sq_nonneg (v ^ 2 + (8077001 / 14513016 : ℝ) * v - 31 / 1000),
        sq_nonneg (v + (3574031 / 102900000000 : ℝ) /
          (2 * (24380852007859 / 373347336600000000 : ℝ)))]
    rw [Wu04Buchstab.formula_two_three hω ⟨hu, h3⟩,
      div_le_iff₀ (by linarith : 0 < u)]
    dsimp [v] at hq
    nlinarith
  · have h3' : 3 ≤ u := (lt_of_not_ge h3).le
    let v := u - 11 / 4
    by_cases h305 : u ≤ 61 / 20
    · have hw := buchstab_le_5644 hω h3'
      have hv : 1 / 4 ≤ v ∧ v ≤ 3 / 10 := by dsimp [v]; constructor <;> linarith
      have h1 := mul_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr hv.2)
      have h2 := mul_nonneg (show 0 ≤ v + 3 / 5 by linarith) (sq_nonneg (v - 3 / 10))
      change ω u ≤ 56716 / 100000 + (68 / 100000) * v -
        (5324 / 100000) * v ^ 2 + (7052 / 100000) * v ^ 3
      nlinarith
    · have h305' : 61 / 20 ≤ u := (lt_of_not_ge h305).le
      by_cases h31 : u ≤ 31 / 10
      · have hb := CapChain.cap_step hω (a := 3) (b := 61 / 20)
          (by norm_num) (by norm_num) (by norm_num) (CapChain.three_omega_three hω)
        have hbase : ω (61 / 20) ≤ (5636 / 10000 : ℝ) := by norm_num at hb; linarith
        have hd := delay_affine_upper hω (a := 61 / 20) (u := u) (B := 5636 / 10000)
          (C := 563 / 1000) (by norm_num) h305' hbase
          (fun t ht => buchstab_two_five_halves_le hω
            ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        have hw : ω u ≤ (5636 / 10000 : ℝ) := by
          apply (mul_le_mul_iff_right₀ (by linarith : 0 < u)).mp
          nlinarith
        have hv : 3 / 10 ≤ v ∧ v ≤ 7 / 20 := by dsimp [v]; constructor <;> linarith
        have h1 := mul_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr hv.2)
        have h2 := mul_nonneg (show 0 ≤ v + 7 / 10 by linarith) (sq_nonneg (v - 7 / 20))
        change ω u ≤ 56716 / 100000 + (68 / 100000) * v -
          (5324 / 100000) * v ^ 2 + (7052 / 100000) * v ^ 3
        nlinarith
      · have hw := CapChain.cap_563 hω (show 31 / 10 ≤ u by linarith)
        let t := v - 1 / 2
        have ht : 0 ≤ t + 3 / 20 := by dsimp [t, v]; linarith
        have h1 := mul_nonneg ht (sq_nonneg t)
        have h2 := sq_nonneg (t + 33 / 8000)
        have h3 := sq_nonneg t
        dsimp [t, v] at *
        nlinarith

lemma integral_param_first (ts : List (ℚ × (Fin 4 → ℕ))) (φ : ℝ) :
    (∫ x in domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)),
      listEvalN ts (Fin.cons φ (fun j => x j - (r1j11_lo j : ℝ)))) =
    (ts.map fun t => φ ^ (t.2 0) *
      ((listMomentFirst [(t.1, Fin.tail t.2)] (50 / 177) (25 / 72) (25 / 72)
        (100 / 243) : ℚ) : ℝ)).sum := by
  have hmono (t : ℚ × (Fin 4 → ℕ)) :
      (∫ x in domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)),
        (t.1 : ℝ) * ∏ j, (x j - (r1j11_lo j : ℝ)) ^ (Fin.tail t.2) j) =
      ((listMomentFirst [(t.1, Fin.tail t.2)] (50 / 177) (25 / 72) (25 / 72)
        (100 / 243) : ℚ) : ℝ) := by
    have h := integral_listEvalFirst [(t.1, Fin.tail t.2)]
      (a := 50 / 177) (b := 25 / 72) (c := 25 / 72) (d := 100 / 243)
      (by norm_num) (by norm_num) (by norm_num)
    have hlo : (Fin.cons (50 / 177 : ℝ) (fun _ : Fin 2 => (25 / 72 : ℝ))) =
        (fun j => (r1j11_lo j : ℝ)) := by
      funext j
      refine Fin.cases (by norm_num [r1j11_lo]) (fun k => ?_) j
      simp only [Fin.cons_succ]
      fin_cases k <;> norm_num [r1j11_lo]
    have hhi : (Fin.cons (25 / 72 : ℝ) (fun _ : Fin 2 => (100 / 243 : ℝ))) =
        (fun j => (r1j11_hi j : ℝ)) := by
      funext j
      refine Fin.cases (by norm_num [r1j11_hi]) (fun k => ?_) j
      simp only [Fin.cons_succ]
      fin_cases k <;> norm_num [r1j11_hi]
    push_cast at h
    rw [hlo, hhi] at h
    simpa only [listEvalN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero] using h
  induction ts with
  | nil => simp [listEvalN]
  | cons t ts ih =>
    have hi : IntegrableOn
        (fun x : Fin 3 → ℝ => (t.1 : ℝ) *
          ∏ j, (Fin.cons φ (fun j => x j - (r1j11_lo j : ℝ)) j) ^ t.2 j)
        (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) := by
      apply ContinuousOn.integrableOn_compact (Wu04I1.domain_isCompact _ _)
      fun_prop
    have hs : IntegrableOn
        (fun x : Fin 3 → ℝ => listEvalN ts (Fin.cons φ (fun j => x j - (r1j11_lo j : ℝ))))
        (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) := by
      apply ContinuousOn.integrableOn_compact (Wu04I1.domain_isCompact _ _)
      exact ((listEvalN_continuous ts).comp (by fun_prop)).continuousOn
    change (∫ x in domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)),
      (t.1 : ℝ) * (∏ j, (Fin.cons φ (fun j => x j - (r1j11_lo j : ℝ)) j) ^ t.2 j) +
        listEvalN ts (Fin.cons φ (fun j => x j - (r1j11_lo j : ℝ)))) =
      φ ^ t.2 0 * ((listMomentFirst [(t.1, Fin.tail t.2)] (50 / 177) (25 / 72)
        (25 / 72) (100 / 243) : ℚ) : ℝ) + _
    rw [MeasureTheory.integral_add hi hs, ih]
    congr 1
    have he (x : Fin 3 → ℝ) :
      (t.1 : ℝ) * (∏ j, (Fin.cons φ (fun j => x j - (r1j11_lo j : ℝ)) j) ^ t.2 j) =
      φ ^ t.2 0 * ((t.1 : ℝ) * ∏ j, (x j - (r1j11_lo j : ℝ)) ^ (Fin.tail t.2) j) := by
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
        ring
    simp_rw [he]
    rw [MeasureTheory.integral_const_mul, hmono]

lemma reciprocal_fifth_geometric {z : ℝ} (hz : |z| ≤ 1 / 10) :
    1 / (1 - z) ^ 5 ≤ 1 + 5 * z + 15 * z ^ 2 + 35 * z ^ 3 +
      70 * z ^ 4 + 126 * z ^ 5 + 210 * z ^ 6 + 330 * z ^ 7 + 1 / 80000 := by
  have hp (n : ℕ) : |z ^ n| ≤ (1 / 10 : ℝ) ^ n := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg z) hz n
  have h1 := abs_le.mp (hp 1)
  have h2 := abs_le.mp (hp 2)
  have h3 := abs_le.mp (hp 3)
  have h4 := abs_le.mp (hp 4)
  have h8 := (abs_le.mp (hp 8)).2
  norm_num only [pow_one] at h1
  have hQ : 495 - 1760 * z + 2376 * z ^ 2 - 1440 * z ^ 3 + 330 * z ^ 4 ≤ (700 : ℝ) := by
    nlinarith only [h1.1, h2.2, h3.1, h4.2]
  have h8pos : 0 ≤ z ^ 8 := by positivity
  have hR : z ^ 8 * (495 - 1760 * z + 2376 * z ^ 2 - 1440 * z ^ 3 + 330 * z ^ 4) ≤
      700 / 100000000 := by
    have := mul_le_mul_of_nonneg_left hQ h8pos
    norm_num at h8
    nlinarith
  have hden : (9 / 10 : ℝ) ^ 5 ≤ (1 - z) ^ 5 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [h1.2]) 5
  rw [div_le_iff₀ (pow_pos (by linarith [h1.2] : 0 < 1 - z) 5)]
  nlinarith only [hR, hden]

def low_recip_fifth (x : ℝ) : ℝ :=
  let z := 1 - x / (3 / 8)
  (1 + 5 * z + 15 * z ^ 2 + 35 * z ^ 3 + 70 * z ^ 4 + 126 * z ^ 5 +
    210 * z ^ 6 + 330 * z ^ 7 + 1 / 80000) / (3 / 8) ^ 5

lemma low_recip_fifth_upper {x : ℝ}
    (hx : x ∈ Icc (25 / 72 : ℝ) (100 / 243)) : 1 / x ^ 5 ≤ low_recip_fifth x := by
  have h := reciprocal_fifth_geometric (z := 1 - x / (3 / 8)) (by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2])
  have he : (1 / (1 - (1 - x / (3 / 8))) ^ 5) / (3 / 8 : ℝ) ^ 5 = 1 / x ^ 5 := by
    field_simp
    <;> ring
  exact he ▸ div_le_div_of_nonneg_right h (by norm_num)

def low_poly (φ : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  let t := φ - x 0 - (15 / 4) * x 1 - x 2
  reciprocalUpper 4 (((50 / 177 : ℝ) + 25 / 72) / 2)
    (((25 / 72 : ℝ) - 50 / 177) / (25 / 72 + 50 / 177)) (x 0) *
  low_recip_fifth (x 1) *
  reciprocalUpper 4 (((25 / 72 : ℝ) + 100 / 243) / 2)
    (((100 / 243 : ℝ) - 25 / 72) / (100 / 243 + 25 / 72)) (x 2) *
  ((56716 / 100000) * x 1 ^ 3 + (68 / 100000) * t * x 1 ^ 2 -
    (5324 / 100000) * t ^ 2 * x 1 + (7052 / 100000) * t ^ 3)

lemma low_argument_range {φ : ℝ} (hφ : 2 ≤ φ) (hφtop : φ ≤ (441 / 200 : ℝ))
    {x : Fin 3 → ℝ}
    (hx : x ∈ domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) :
    (φ - ∑ j, x j) / x 1 ∈ Icc (2 : ℝ) (18 / 5) := by
  have hl (j : Fin 3) : (0 : ℝ) < r1j11_lo j := by
    fin_cases j <;> norm_num [r1j11_lo]
  constructor
  · apply Task562.argument_ge_of_box (1 : Fin 3) (a := 2) (P := 2)
      (lo := fun j => (r1j11_lo j : ℝ)) (hi := fun j => (r1j11_hi j : ℝ))
      (by norm_num) ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩
      ((hl 1).trans_le (hx.2 1).1) hφ
    norm_num [r1j11_hi, Fin.sum_univ_three]
  · apply Task562.argument_le_of_box (1 : Fin 3) (b := 18 / 5) (P := 441 / 200)
      (lo := fun j => (r1j11_lo j : ℝ)) (hi := fun j => (r1j11_hi j : ℝ))
      (by norm_num) ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩
      ((hl 1).trans_le (hx.2 1).1) hφtop
    norm_num [r1j11_lo, Fin.sum_univ_three]

lemma low_kernel_upper {ω : ℝ → ℝ} (hω : IsBuchstab ω) {φ : ℝ}
    (hφ : 2 ≤ φ) (hφtop : φ ≤ (441 / 200 : ℝ)) {x : Fin 3 → ℝ}
    (hx : x ∈ domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) :
    ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) ≤ low_poly φ x := by
  have hp (j : Fin 3) : 0 < x j := by
    have h : (0 : ℝ) < r1j11_lo j := by fin_cases j <;> norm_num [r1j11_lo]
    exact h.trans_le (hx.2 j).1
  let u := (φ - ∑ j, x j) / x 1
  let v := u - 11 / 4
  let P := 56716 / 100000 + (68 / 100000) * v - (5324 / 100000) * v ^ 2 +
    (7052 / 100000) * v ^ 3
  let t := φ - x 0 - (15 / 4) * x 1 - x 2
  let N := (56716 / 100000) * x 1 ^ 3 + (68 / 100000) * t * x 1 ^ 2 -
    (5324 / 100000) * t ^ 2 * x 1 + (7052 / 100000) * t ^ 3
  have hu := low_argument_range hφ hφtop hx
  have hv : |v| ≤ 1 := by
    rw [abs_le]
    dsimp [v, u]
    constructor <;> linarith [hu.1, hu.2]
  have hv1 := (abs_le.mp hv).1
  have hv2 : v ^ 2 ≤ 1 := by
    have ha := abs_le.mp hv
    nlinarith only [mul_nonneg (show 0 ≤ 1 - v by linarith [ha.2])
      (show 0 ≤ 1 + v by linarith [ha.1])]
  have hv3 : -1 ≤ v ^ 3 := by
    have h := pow_le_pow_left₀ (abs_nonneg v) hv 3
    have ha : |v ^ 3| ≤ 1 := by simpa [abs_pow] using h
    exact (abs_le.mp ha).1
  have hP : 0 ≤ P := by dsimp [P]; nlinarith only [hv1, hv2, hv3]
  have hN : N = P * x 1 ^ 3 := by
    dsimp [N, P, v, u, t]
    simp only [Fin.sum_univ_three]
    field_simp [(hp 1).ne']
    <;> ring
  have hN0 : 0 ≤ N := hN ▸ mul_nonneg hP (pow_nonneg (hp 1).le _)
  have hw : ω u * x 1 ^ 3 ≤ N := by
    rw [hN]
    exact mul_le_mul_of_nonneg_right (omega_cubic hω hu.1) (pow_nonneg (hp 1).le _)
  have hr0 := reciprocal_cell_upper 4 (a := (50 / 177 : ℝ)) (b := 25 / 72)
    (by norm_num) (by norm_num) (show x 0 ∈ Icc (50 / 177 : ℝ) (25 / 72) by
      simpa [r1j11_lo, r1j11_hi] using hx.2 0)
  have hr1 := low_recip_fifth_upper (show x 1 ∈ Icc (25 / 72 : ℝ) (100 / 243) by
    simpa [r1j11_lo, r1j11_hi] using hx.2 1)
  have hr2 := reciprocal_cell_upper 4 (a := (25 / 72 : ℝ)) (b := 100 / 243)
    (by norm_num) (by norm_num) (show x 2 ∈ Icc (25 / 72 : ℝ) (100 / 243) by
      simpa [r1j11_lo, r1j11_hi] using hx.2 2)
  have h0 : 0 ≤ 1 / x 0 := one_div_nonneg.mpr (hp 0).le
  have h1 : 0 ≤ 1 / x 1 ^ 5 := one_div_nonneg.mpr (pow_nonneg (hp 1).le _)
  have h2 : 0 ≤ 1 / x 2 := one_div_nonneg.mpr (hp 2).le
  have hr01 := mul_le_mul hr0 hr1 h1 (h0.trans hr0)
  have hr := mul_le_mul hr01 hr2 h2
    (mul_nonneg (h0.trans hr0) (h1.trans hr1))
  calc
    _ = (ω u * x 1 ^ 3) * ((1 / x 0) * (1 / x 1 ^ 5) * (1 / x 2)) := by
      dsimp [u]
      simp only [Fin.prod_univ_three]
      field_simp [(hp 0).ne', (hp 1).ne', (hp 2).ne']
      <;> ring
    _ ≤ N * ((1 / x 0) * (1 / x 1 ^ 5) * (1 / x 2)) :=
      mul_le_mul_of_nonneg_right hw (mul_nonneg (mul_nonneg h0 h1) h2)
    _ ≤ _ := mul_le_mul_of_nonneg_left hr hN0
    _ = low_poly φ x := by dsimp [low_poly, N, t]; ring

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,11, Table 1 row 2 page 30, numerical maximisation of the Buchstab
integral, low window phi between 2 and 441 / 200. Class HARD. -/
theorem window_low {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : 2 ≤ φ) (hφtop : φ ≤ (441 / 200 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)) φ ≤ ((2294543 / 500000000) : ℝ) := by
  have hl (j : Fin 3) : (0 : ℝ) < r1j11_lo j := by
    fin_cases j <;> norm_num [r1j11_lo]
  have hf := kernel_integrable_above_one hω
    (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)) φ hl
    (fun x hx => (by norm_num : (1 : ℝ) ≤ 2).trans (low_argument_range hφ hφtop hx).1)
  have hg : IntegrableOn (low_poly φ)
      (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) := by
    apply ContinuousOn.integrableOn_compact (Wu04I1.domain_isCompact _ _)
    unfold low_poly low_recip_fifth reciprocalUpper
    fun_prop
  exact (setIntegral_mono_on hf hg (Wu04I1.domain_isCompact _ _).measurableSet
    (fun x hx => low_kernel_upper hω hφ hφtop hx)).trans (by sorry)

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,11, Table 1 row 2 page 30, numerical maximisation of the Buchstab
integral, middle window phi between 441 / 200 and 241 / 100. Class HARD. -/
theorem window_mid {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (441 / 200 : ℝ) ≤ φ) (hφtop : φ ≤ (241 / 100 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)) φ ≤ ((2294543 / 500000000) : ℝ) := by
  sorry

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

/-- The window phi at least 241 / 100, CONDITIONAL ON the LEAF `omega_cap`.
Wu 2004 Lemma 5.2 page 26, D2,11, Table 1 row 2 page 30. -/
theorem window_high {ω : ℝ → ℝ} (hω : IsBuchstab ω) {φ : ℝ} (hφ : (241 / 100 : ℝ) ≤ φ) :
    buchstabIntegral ω 1 (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)) φ ≤ ((2294543 / 500000000) : ℝ) := by
  have h := cell_integral_cap hω (n := 1) 4 r1j11_lo r1j11_hi (A := (3 : ℝ)) (C := (5655 / 10000 : ℝ))
    (by norm_num) (by norm_num) (fun u hu => omega_cap hω hu)
    (by intro j; fin_cases j <;> norm_num [r1j11_lo])
    (by intro j; fin_cases j <;> norm_num [r1j11_lo, r1j11_hi])
    (fun x hx => argument_ge (d := 3) (1 : Fin 3) (lo := r1j11_lo) (hi := r1j11_hi)
      (A := (3 : ℝ)) (P := (241 / 100 : ℝ)) (by norm_num)
      (by intro j; fin_cases j <;> norm_num [r1j11_lo]) hφ
      (by norm_num [r1j11_hi, Fin.sum_univ_three]) hx)
  change buchstabIntegral ω 1 (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)) φ ≤
    (5655 / 10000 : ℝ) * (∫ x in domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)),
      cellPoly 4 (1 : Fin 3) r1j11_lo r1j11_hi x) at h
  rw [r1j11_integral] at h
  exact h.trans (by norm_num)

/-- Exactly the parent statement `r1j11_short`, PROVED from the LEAFs
`omega_cap`, `window_low` and `window_mid`. CONDITIONAL ON those LEAFs.
Wu 2004 Lemma 5.2 page 26, D2,11, Table 1 row 2 page 30. -/
theorem r1j11_short_of_leaves {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : 2 ≤ φ) (hφtop : φ ≤ (7 / 2 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)) φ ≤ ((2294543 / 500000000) : ℝ) := by
  rcases le_total φ (441 / 200 : ℝ) with h1 | h1
  · exact window_low hω hz hφ h1
  rcases le_total φ (241 / 100 : ℝ) with h2 | h2
  · exact window_mid hω hz h1 h2
  · exact window_high hω h2

#print axioms log_le_cubic
#print axioms omega_cubic
#print axioms integral_param_first
#print axioms reciprocal_fifth_geometric
#print axioms low_recip_fifth_upper
#print axioms low_argument_range
#print axioms low_kernel_upper

end LeanLab.ChenDoubleSieve.Task587.SplitR1J11
