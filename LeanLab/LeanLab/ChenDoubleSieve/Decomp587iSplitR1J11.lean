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

/-- Coordinate values of a three vector. -/
private theorem vec0 (x y z : ℝ) : (![x, y, z] : Fin 3 → ℝ) 0 = x := by simp
private theorem vec1 (x y z : ℝ) : (![x, y, z] : Fin 3 → ℝ) 1 = y := by simp
private theorem vec2 (x y z : ℝ) : (![x, y, z] : Fin 3 → ℝ) 2 = z := by simp

/-- The volume of a rational half open box in three variables. -/
private theorem box_volume_toReal (a b : Fin 3 → ℝ) (h : ∀ i, a i ≤ b i) :
    (volume (Set.pi Set.univ (fun i : Fin 3 => Set.Ioc (a i) (b i)))).toReal
      = (b 0 - a 0) * (b 1 - a 1) * (b 2 - a 2) := by
  rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi, Fin.prod_univ_three]
  rw [Real.volume_Ioc, Real.volume_Ioc, Real.volume_Ioc]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith [h 0]), ENNReal.toReal_ofReal (by linarith [h 1]),
    ENNReal.toReal_ofReal (by linarith [h 2])]

/-- On a half open box of positive numbers the reciprocal weight is at least its corner value
times the volume of the box: the crude rational cell certificate of the grid plan. -/
private theorem box_weight_ge (a0 a1 a2 b0 b1 b2 : ℝ)
    (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hc0 : a0 ≤ b0) (hc1 : a1 ≤ b1) (hc2 : a2 ≤ b2) :
    (b0 - a0) / b0 * ((b1 - a1) / b1 ^ 2) * ((b2 - a2) / b2)
      ≤ ∫ x in Set.pi Set.univ (fun i : Fin 3 => Set.Ioc (![a0, a1, a2] i) (![b0, b1, b2] i)),
          1 / ((∏ j, x j) * x 1) := by
  have hb0 : 0 < b0 := lt_of_lt_of_le ha0 hc0
  have hb1 : 0 < b1 := lt_of_lt_of_le ha1 hc1
  have hb2 : 0 < b2 := lt_of_lt_of_le ha2 hc2
  set B : Set (Fin 3 → ℝ) :=
    Set.pi Set.univ (fun i : Fin 3 => Set.Ioc (![a0, a1, a2] i) (![b0, b1, b2] i)) with hB
  have hBm : MeasurableSet B := MeasurableSet.pi Set.countable_univ (fun k _ => measurableSet_Ioc)
  have hKcc : IsCompact (Set.pi Set.univ (fun i : Fin 3 => Set.Icc (![a0, a1, a2] i) (![b0, b1, b2] i))) :=
    isCompact_univ_pi (fun i => isCompact_Icc)
  have hsub : B ⊆ Set.pi Set.univ (fun i : Fin 3 => Set.Icc (![a0, a1, a2] i) (![b0, b1, b2] i)) := by
    intro x hx
    have h0 := (Set.mem_pi).mp hx 0 (Set.mem_univ 0)
    have h1 := (Set.mem_pi).mp hx 1 (Set.mem_univ 1)
    have h2 := (Set.mem_pi).mp hx 2 (Set.mem_univ 2)
    have g0 : ![a0, a1, a2] 0 < x 0 ∧ x 0 ≤ ![b0, b1, b2] 0 := by simpa using h0
    have g1 : ![a0, a1, a2] 1 < x 1 ∧ x 1 ≤ ![b0, b1, b2] 1 := by simpa using h1
    have g2 : ![a0, a1, a2] 2 < x 2 ∧ x 2 ≤ ![b0, b1, b2] 2 := by simpa using h2
    refine (Set.mem_pi).mpr (fun i _ => ?_)
    fin_cases i
    · exact ⟨g0.1.le, g0.2⟩
    · exact ⟨g1.1.le, g1.2⟩
    · exact ⟨g2.1.le, g2.2⟩
  have hcont : ContinuousOn (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1))
      (Set.pi Set.univ (fun i : Fin 3 => Set.Icc (![a0, a1, a2] i) (![b0, b1, b2] i))) := by
    apply ContinuousOn.div continuousOn_const
    · fun_prop
    · intro x hx
      have g0 : a0 ≤ x 0 := by
        have h := (Set.mem_pi).mp hx 0 (Set.mem_univ 0); simpa using h.1
      have g1 : a1 ≤ x 1 := by
        have h := (Set.mem_pi).mp hx 1 (Set.mem_univ 1); simpa using h.1
      have g2 : a2 ≤ x 2 := by
        have h := (Set.mem_pi).mp hx 2 (Set.mem_univ 2); simpa using h.1
      have h0 : 0 < x 0 := lt_of_lt_of_le ha0 g0
      have h1 : 0 < x 1 := lt_of_lt_of_le ha1 g1
      have h2 : 0 < x 2 := lt_of_lt_of_le ha2 g2
      have hp : 0 < ∏ j, x j := by
        rw [Fin.prod_univ_three]; positivity
      exact ne_of_gt (mul_pos hp h1)
  have hintc : IntegrableOn (fun _ => (1 / (b0 * b1 ^ 2 * b2) : ℝ)) B volume :=
    (continuousOn_const.integrableOn_compact hKcc).mono_set hsub
  have hintw : IntegrableOn (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) B volume :=
    (hcont.integrableOn_compact hKcc).mono_set hsub
  have hkey : (∫ x in B, (1 / (b0 * b1 ^ 2 * b2) : ℝ))
      = (b0 - a0) / b0 * ((b1 - a1) / b1 ^ 2) * ((b2 - a2) / b2) := by
    have hv := box_volume_toReal (fun i : Fin 3 => ![a0, a1, a2] i) (fun i : Fin 3 => ![b0, b1, b2] i)
      (by
        intro i
        fin_cases i
        · simpa using hc0
        · simpa using hc1
        · simpa using hc2)
    rw [hB, MeasureTheory.setIntegral_const, MeasureTheory.Measure.real_def, hv]
    simp only [vec0, vec1, vec2, Fin.prod_univ_three, smul_eq_mul, div_eq_mul_inv]
    field_simp
  rw [← hkey]
  apply MeasureTheory.setIntegral_mono_on hintc hintw hBm
  intro x hx
  have h0 : x 0 ≤ b0 := by
    have h := (Set.mem_pi).mp hx 0 (Set.mem_univ 0); simpa using h.2
  have h1 : x 1 ≤ b1 := by
    have h := (Set.mem_pi).mp hx 1 (Set.mem_univ 1); simpa using h.2
  have h2 : x 2 ≤ b2 := by
    have h := (Set.mem_pi).mp hx 2 (Set.mem_univ 2); simpa using h.2
  have f0 : a0 < x 0 := by
    have h := (Set.mem_pi).mp hx 0 (Set.mem_univ 0); simpa using h.1
  have f1 : a1 < x 1 := by
    have h := (Set.mem_pi).mp hx 1 (Set.mem_univ 1); simpa using h.1
  have f2 : a2 < x 2 := by
    have h := (Set.mem_pi).mp hx 2 (Set.mem_univ 2); simpa using h.1
  have hx0 : 0 < x 0 := lt_trans ha0 f0
  have hx1 : 0 < x 1 := lt_trans ha1 f1
  have hx2 : 0 < x 2 := lt_trans ha2 f2
  have hprod : (∏ j, x j) * x 1 ≤ b0 * b1 ^ 2 * b2 := by
    rw [Fin.prod_univ_three]
    have hp1 : x 0 * x 1 * x 2 ≤ b0 * b1 * b2 :=
      mul_le_mul (mul_le_mul h0 h1 hx1.le hb0.le) h2 hx2.le (by positivity)
    calc x 0 * x 1 * x 2 * x 1 ≤ (b0 * b1 * b2) * b1 := mul_le_mul hp1 h1 hx1.le (by positivity)
      _ = b0 * b1 ^ 2 * b2 := by ring
  exact one_div_le_one_div_of_le (by rw [Fin.prod_univ_three]; positivity) hprod

/-- Half open boxes that differ at a shared face are disjoint. -/
private theorem pi_Ioc_disjoint {a0 a1 a2 b0 b1 b2 a0' a1' a2' b0' b1' b2' : ℝ}
    (h : b1 ≤ a1' ∨ b1' ≤ a1) :
    Disjoint (Set.pi Set.univ (fun i : Fin 3 => Set.Ioc (![a0, a1, a2] i) (![b0, b1, b2] i)))
      (Set.pi Set.univ (fun i : Fin 3 => Set.Ioc (![a0', a1', a2'] i) (![b0', b1', b2'] i))) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have h1 : x 1 ≤ b1 := by
    have := (Set.mem_pi).mp hx 1 (Set.mem_univ 1); simpa using this.2
  have h2 : a1' < x 1 := by
    have := (Set.mem_pi).mp hy 1 (Set.mem_univ 1); simpa using this.1
  have h3 : a1 < x 1 := by
    have := (Set.mem_pi).mp hx 1 (Set.mem_univ 1); simpa using this.1
  have h4 : x 1 ≤ b1' := by
    have := (Set.mem_pi).mp hy 1 (Set.mem_univ 1); simpa using this.2
  rcases h with h | h
  · linarith
  · linarith

/-- A box of the grid lies in the ordered domain. -/
private theorem box_subset_domain {a0 a1 a2 b0 b1 b2 : ℝ}
    (hl0 : (r1j11_lo 0 : ℝ) ≤ a0) (hl1 : (r1j11_lo 1 : ℝ) ≤ a1) (hl2 : (r1j11_lo 2 : ℝ) ≤ a2)
    (hh0 : b0 ≤ (r1j11_hi 0 : ℝ)) (hh1 : b1 ≤ (r1j11_hi 1 : ℝ)) (hh2 : b2 ≤ (r1j11_hi 2 : ℝ))
    (h01 : b0 ≤ a1) (h12 : b1 ≤ a2) :
    Set.pi Set.univ (fun i : Fin 3 => Set.Ioc (![a0, a1, a2] i) (![b0, b1, b2] i)) ⊆
      domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)) := by
  intro x hx
  have e0 : a0 < x 0 ∧ x 0 ≤ b0 := by
    have := (Set.mem_pi).mp hx 0 (Set.mem_univ 0); simpa using this
  have e1 : a1 < x 1 ∧ x 1 ≤ b1 := by
    have := (Set.mem_pi).mp hx 1 (Set.mem_univ 1); simpa using this
  have e2 : a2 < x 2 ∧ x 2 ≤ b2 := by
    have := (Set.mem_pi).mp hx 2 (Set.mem_univ 2); simpa using this
  refine ⟨?_, fun j => ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith [e0.1.le, e0.2, e1.1.le, e1.2, e2.1.le, e2.2]
  · fin_cases j
    · exact ⟨le_trans hl0 e0.1.le, le_trans e0.2 hh0⟩
    · exact ⟨le_trans hl1 e1.1.le, le_trans e1.2 hh1⟩
    · exact ⟨le_trans hl2 e2.1.le, le_trans e2.2 hh2⟩

/-- A box whose corner satisfies the linear constraint lies in the region where the
Buchstab argument is at least `A`. -/
private theorem box_subset_region {a0 a1 a2 b0 b1 b2 φ A : ℝ}
    (hA : 0 ≤ A) (ha1 : 0 < a1) (hφ : A * b1 + (b0 + b1 + b2) ≤ φ) :
    Set.pi Set.univ (fun i : Fin 3 => Set.Ioc (![a0, a1, a2] i) (![b0, b1, b2] i)) ⊆
      {x | A ≤ (φ - ∑ j, x j) / x 1} := by
  intro x hx
  have e0 : a0 < x 0 ∧ x 0 ≤ b0 := by
    have := (Set.mem_pi).mp hx 0 (Set.mem_univ 0); simpa using this
  have e1 : a1 < x 1 ∧ x 1 ≤ b1 := by
    have := (Set.mem_pi).mp hx 1 (Set.mem_univ 1); simpa using this
  have e2 : a2 < x 2 ∧ x 2 ≤ b2 := by
    have := (Set.mem_pi).mp hx 2 (Set.mem_univ 2); simpa using this
  have hx1 : 0 < x 1 := lt_trans ha1 e1.1
  have hsum : ∑ j, x j ≤ b0 + b1 + b2 := by
    rw [Fin.sum_univ_three]; linarith [e0.2, e1.2, e2.2]
  change A ≤ (φ - ∑ j, x j) / x 1
  rw [le_div_iff₀ hx1]
  nlinarith [e1.2, hsum, hφ, hA]

/-- The reciprocal weight is integrable on the ordered domain of the D2,11 box. -/
private theorem domain_integrable :
    IntegrableOn (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1))
      (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) volume := by
  apply ContinuousOn.integrableOn_compact (Wu04I1.domain_isCompact _ _)
  apply ContinuousOn.div continuousOn_const
  · fun_prop
  · intro x hx
    have h0 : 0 < x 0 := lt_of_lt_of_le (by norm_num [r1j11_lo]) (hx.2 0).1
    have h1 : 0 < x 1 := lt_of_lt_of_le (by norm_num [r1j11_lo]) (hx.2 1).1
    have h2 : 0 < x 2 := lt_of_lt_of_le (by norm_num [r1j11_lo]) (hx.2 2).1
    have hp : 0 < ∏ j, x j := by
      rw [Fin.prod_univ_three]
      positivity
    exact ne_of_gt (mul_pos hp h1)

/-- The pointwise split cap for the middle window: the global bound `567144 / 1000000`,
improved to `5644 / 10000` from argument `3` on and to `563 / 1000` from argument `31 / 10` on.
The two corrections are exactly what the grid boxes below pay for. -/
private theorem window_mid_cap {ω : ℝ → ℝ} (hω : IsBuchstab ω) {v : ℝ} (hv : 2 ≤ v) :
    ω v ≤ (567144 / 1000000 : ℝ) - ((567144 / 1000000 : ℝ) - 5644 / 10000) *
        (if (3 : ℝ) ≤ v then (1 : ℝ) else 0) -
      ((5644 / 10000 : ℝ) - 563 / 1000) * (if (31 / 10 : ℝ) ≤ v then (1 : ℝ) else 0) := by
  by_cases h3 : (3 : ℝ) ≤ v
  · by_cases h31 : (31 / 10 : ℝ) ≤ v
    · rw [if_pos h3, if_pos h31]
      have := CapChain.cap_563 hω h31
      linarith
    · rw [if_pos h3, if_neg h31]
      have := buchstab_le_5644 hω h3
      linarith
  · rw [if_neg h3, if_neg (fun h => h3 (le_trans (by norm_num) h))]
    have := Wu04Buchstab.buchstab_le_567144 hω hv
    linarith

private theorem region3_lb (φ : ℝ) (hφ : (441 / 200 : ℝ) ≤ φ) :
    (450397952307126502919888865890857348831228903275880903468639072441605472843990069453685543930262916940179798107 / 111793589499586532227823448530320386313130139681191036380948164232488993505354835791079258991145919755679353434160 : ℝ) ≤
      ∫ x in domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)) ∩ {x | (3 : ℝ) ≤ (φ - ∑ j, x j) / x 1}, 1 / ((∏ j, x j) * x 1) := by
  let PA0 : Fin 13 → ℝ := ![(50 / 177 : ℝ), (50 / 177 : ℝ), (50 / 177 : ℝ), (50 / 177 : ℝ), (50 / 177 : ℝ), (50 / 177 : ℝ), (50 / 177 : ℝ), (50 / 177 : ℝ), (50 / 177 : ℝ), (50 / 177 : ℝ), (50 / 177 : ℝ), (50 / 177 : ℝ), (50 / 177 : ℝ)]
  let PB0 : Fin 13 → ℝ := ![(25 / 72 : ℝ), (25 / 72 : ℝ), (25 / 72 : ℝ), (25 / 72 : ℝ), (25 / 72 : ℝ), (965 / 2832 : ℝ), (11195 / 33984 : ℝ), (455 / 1416 : ℝ), (2675 / 8496 : ℝ), (655 / 2124 : ℝ), (285 / 944 : ℝ), (1255 / 4248 : ℝ), (2455 / 8496 : ℝ)]
  let PA1 : Fin 13 → ℝ := ![(25 / 72 : ℝ), (16325 / 46656 : ℝ), (8225 / 23328 : ℝ), (5525 / 15552 : ℝ), (4175 / 11664 : ℝ), (16825 / 46656 : ℝ), (2825 / 7776 : ℝ), (17075 / 46656 : ℝ), (1075 / 2916 : ℝ), (1925 / 5184 : ℝ), (8725 / 23328 : ℝ), (17575 / 46656 : ℝ), (1475 / 3888 : ℝ)]
  let PB1 : Fin 13 → ℝ := ![(16325 / 46656 : ℝ), (8225 / 23328 : ℝ), (5525 / 15552 : ℝ), (4175 / 11664 : ℝ), (16825 / 46656 : ℝ), (2825 / 7776 : ℝ), (17075 / 46656 : ℝ), (1075 / 2916 : ℝ), (1925 / 5184 : ℝ), (8725 / 23328 : ℝ), (17575 / 46656 : ℝ), (1475 / 3888 : ℝ), (17825 / 46656 : ℝ)]
  let PA2 : Fin 13 → ℝ := ![(16325 / 46656 : ℝ), (8225 / 23328 : ℝ), (5525 / 15552 : ℝ), (4175 / 11664 : ℝ), (16825 / 46656 : ℝ), (2825 / 7776 : ℝ), (17075 / 46656 : ℝ), (1075 / 2916 : ℝ), (1925 / 5184 : ℝ), (8725 / 23328 : ℝ), (17575 / 46656 : ℝ), (1475 / 3888 : ℝ), (17825 / 46656 : ℝ)]
  let PB2 : Fin 13 → ℝ := ![(100 / 243 : ℝ), (100 / 243 : ℝ), (100 / 243 : ℝ), (100 / 243 : ℝ), (100 / 243 : ℝ), (2357359 / 5734800 : ℝ), (100 / 243 : ℝ), (1759363 / 4301100 : ℝ), (193457 / 477900 : ℝ), (1722863 / 4301100 : ℝ), (1704613 / 4301100 : ℝ), (562121 / 1433700 : ℝ), (1668113 / 4301100 : ℝ)]
  let PW : Fin 13 → ℝ := ![((25 / 72 : ℝ) - (50 / 177 : ℝ)) / (25 / 72 : ℝ) * (((16325 / 46656 : ℝ) - (25 / 72 : ℝ)) / (16325 / 46656 : ℝ) ^ 2) * (((100 / 243 : ℝ) - (16325 / 46656 : ℝ)) / (100 / 243 : ℝ)), ((25 / 72 : ℝ) - (50 / 177 : ℝ)) / (25 / 72 : ℝ) * (((8225 / 23328 : ℝ) - (16325 / 46656 : ℝ)) / (8225 / 23328 : ℝ) ^ 2) * (((100 / 243 : ℝ) - (8225 / 23328 : ℝ)) / (100 / 243 : ℝ)), ((25 / 72 : ℝ) - (50 / 177 : ℝ)) / (25 / 72 : ℝ) * (((5525 / 15552 : ℝ) - (8225 / 23328 : ℝ)) / (5525 / 15552 : ℝ) ^ 2) * (((100 / 243 : ℝ) - (5525 / 15552 : ℝ)) / (100 / 243 : ℝ)), ((25 / 72 : ℝ) - (50 / 177 : ℝ)) / (25 / 72 : ℝ) * (((4175 / 11664 : ℝ) - (5525 / 15552 : ℝ)) / (4175 / 11664 : ℝ) ^ 2) * (((100 / 243 : ℝ) - (4175 / 11664 : ℝ)) / (100 / 243 : ℝ)), ((25 / 72 : ℝ) - (50 / 177 : ℝ)) / (25 / 72 : ℝ) * (((16825 / 46656 : ℝ) - (4175 / 11664 : ℝ)) / (16825 / 46656 : ℝ) ^ 2) * (((100 / 243 : ℝ) - (16825 / 46656 : ℝ)) / (100 / 243 : ℝ)), ((965 / 2832 : ℝ) - (50 / 177 : ℝ)) / (965 / 2832 : ℝ) * (((2825 / 7776 : ℝ) - (16825 / 46656 : ℝ)) / (2825 / 7776 : ℝ) ^ 2) * (((2357359 / 5734800 : ℝ) - (2825 / 7776 : ℝ)) / (2357359 / 5734800 : ℝ)), ((11195 / 33984 : ℝ) - (50 / 177 : ℝ)) / (11195 / 33984 : ℝ) * (((17075 / 46656 : ℝ) - (2825 / 7776 : ℝ)) / (17075 / 46656 : ℝ) ^ 2) * (((100 / 243 : ℝ) - (17075 / 46656 : ℝ)) / (100 / 243 : ℝ)), ((455 / 1416 : ℝ) - (50 / 177 : ℝ)) / (455 / 1416 : ℝ) * (((1075 / 2916 : ℝ) - (17075 / 46656 : ℝ)) / (1075 / 2916 : ℝ) ^ 2) * (((1759363 / 4301100 : ℝ) - (1075 / 2916 : ℝ)) / (1759363 / 4301100 : ℝ)), ((2675 / 8496 : ℝ) - (50 / 177 : ℝ)) / (2675 / 8496 : ℝ) * (((1925 / 5184 : ℝ) - (1075 / 2916 : ℝ)) / (1925 / 5184 : ℝ) ^ 2) * (((193457 / 477900 : ℝ) - (1925 / 5184 : ℝ)) / (193457 / 477900 : ℝ)), ((655 / 2124 : ℝ) - (50 / 177 : ℝ)) / (655 / 2124 : ℝ) * (((8725 / 23328 : ℝ) - (1925 / 5184 : ℝ)) / (8725 / 23328 : ℝ) ^ 2) * (((1722863 / 4301100 : ℝ) - (8725 / 23328 : ℝ)) / (1722863 / 4301100 : ℝ)), ((285 / 944 : ℝ) - (50 / 177 : ℝ)) / (285 / 944 : ℝ) * (((17575 / 46656 : ℝ) - (8725 / 23328 : ℝ)) / (17575 / 46656 : ℝ) ^ 2) * (((1704613 / 4301100 : ℝ) - (17575 / 46656 : ℝ)) / (1704613 / 4301100 : ℝ)), ((1255 / 4248 : ℝ) - (50 / 177 : ℝ)) / (1255 / 4248 : ℝ) * (((1475 / 3888 : ℝ) - (17575 / 46656 : ℝ)) / (1475 / 3888 : ℝ) ^ 2) * (((562121 / 1433700 : ℝ) - (1475 / 3888 : ℝ)) / (562121 / 1433700 : ℝ)), ((2455 / 8496 : ℝ) - (50 / 177 : ℝ)) / (2455 / 8496 : ℝ) * (((17825 / 46656 : ℝ) - (1475 / 3888 : ℝ)) / (17825 / 46656 : ℝ) ^ 2) * (((1668113 / 4301100 : ℝ) - (17825 / 46656 : ℝ)) / (1668113 / 4301100 : ℝ))]
  let B : Fin 13 → Set (Fin 3 → ℝ) := fun i => Set.pi Set.univ (fun k => Set.Ioc (![PA0 i, PA1 i, PA2 i] k) (![PB0 i, PB1 i, PB2 i] k))
  have hmeas : ∀ i, MeasurableSet (B i) := fun i => MeasurableSet.pi Set.countable_univ (fun k _ => measurableSet_Ioc)
  have hbd : ∀ i, B i ⊆ domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)) := by
    intro i
    fin_cases i
    · exact box_subset_domain (a0 := PA0 0) (a1 := PA1 0) (a2 := PA2 0)
        (b0 := PB0 0) (b1 := PB1 0) (b2 := PB2 0)
        (by norm_num [PA0, r1j11_lo]) (by norm_num [PA1, r1j11_lo]) (by norm_num [PA2, r1j11_lo])
        (by norm_num [PB0, r1j11_hi]) (by norm_num [PB1, r1j11_hi]) (by norm_num [PB2, r1j11_hi])
        (by norm_num [PB0, PA1]) (by norm_num [PB1, PA2])
    · exact box_subset_domain (a0 := PA0 1) (a1 := PA1 1) (a2 := PA2 1)
        (b0 := PB0 1) (b1 := PB1 1) (b2 := PB2 1)
        (by norm_num [PA0, r1j11_lo]) (by norm_num [PA1, r1j11_lo]) (by norm_num [PA2, r1j11_lo])
        (by norm_num [PB0, r1j11_hi]) (by norm_num [PB1, r1j11_hi]) (by norm_num [PB2, r1j11_hi])
        (by norm_num [PB0, PA1]) (by norm_num [PB1, PA2])
    · exact box_subset_domain (a0 := PA0 2) (a1 := PA1 2) (a2 := PA2 2)
        (b0 := PB0 2) (b1 := PB1 2) (b2 := PB2 2)
        (by norm_num [PA0, r1j11_lo]) (by norm_num [PA1, r1j11_lo]) (by norm_num [PA2, r1j11_lo])
        (by norm_num [PB0, r1j11_hi]) (by norm_num [PB1, r1j11_hi]) (by norm_num [PB2, r1j11_hi])
        (by norm_num [PB0, PA1]) (by norm_num [PB1, PA2])
    · exact box_subset_domain (a0 := PA0 3) (a1 := PA1 3) (a2 := PA2 3)
        (b0 := PB0 3) (b1 := PB1 3) (b2 := PB2 3)
        (by norm_num [PA0, r1j11_lo]) (by norm_num [PA1, r1j11_lo]) (by norm_num [PA2, r1j11_lo])
        (by norm_num [PB0, r1j11_hi]) (by norm_num [PB1, r1j11_hi]) (by norm_num [PB2, r1j11_hi])
        (by norm_num [PB0, PA1]) (by norm_num [PB1, PA2])
    · exact box_subset_domain (a0 := PA0 4) (a1 := PA1 4) (a2 := PA2 4)
        (b0 := PB0 4) (b1 := PB1 4) (b2 := PB2 4)
        (by norm_num [PA0, r1j11_lo]) (by norm_num [PA1, r1j11_lo]) (by norm_num [PA2, r1j11_lo])
        (by norm_num [PB0, r1j11_hi]) (by norm_num [PB1, r1j11_hi]) (by norm_num [PB2, r1j11_hi])
        (by norm_num [PB0, PA1]) (by norm_num [PB1, PA2])
    · exact box_subset_domain (a0 := PA0 5) (a1 := PA1 5) (a2 := PA2 5)
        (b0 := PB0 5) (b1 := PB1 5) (b2 := PB2 5)
        (by norm_num [PA0, r1j11_lo]) (by norm_num [PA1, r1j11_lo]) (by norm_num [PA2, r1j11_lo])
        (by norm_num [PB0, r1j11_hi]) (by norm_num [PB1, r1j11_hi]) (by norm_num [PB2, r1j11_hi])
        (by norm_num [PB0, PA1]) (by norm_num [PB1, PA2])
    · exact box_subset_domain (a0 := PA0 6) (a1 := PA1 6) (a2 := PA2 6)
        (b0 := PB0 6) (b1 := PB1 6) (b2 := PB2 6)
        (by norm_num [PA0, r1j11_lo]) (by norm_num [PA1, r1j11_lo]) (by norm_num [PA2, r1j11_lo])
        (by norm_num [PB0, r1j11_hi]) (by norm_num [PB1, r1j11_hi]) (by norm_num [PB2, r1j11_hi])
        (by norm_num [PB0, PA1]) (by norm_num [PB1, PA2])
    · exact box_subset_domain (a0 := PA0 7) (a1 := PA1 7) (a2 := PA2 7)
        (b0 := PB0 7) (b1 := PB1 7) (b2 := PB2 7)
        (by norm_num [PA0, r1j11_lo]) (by norm_num [PA1, r1j11_lo]) (by norm_num [PA2, r1j11_lo])
        (by norm_num [PB0, r1j11_hi]) (by norm_num [PB1, r1j11_hi]) (by norm_num [PB2, r1j11_hi])
        (by norm_num [PB0, PA1]) (by norm_num [PB1, PA2])
    · exact box_subset_domain (a0 := PA0 8) (a1 := PA1 8) (a2 := PA2 8)
        (b0 := PB0 8) (b1 := PB1 8) (b2 := PB2 8)
        (by norm_num [PA0, r1j11_lo]) (by norm_num [PA1, r1j11_lo]) (by norm_num [PA2, r1j11_lo])
        (by norm_num [PB0, r1j11_hi]) (by norm_num [PB1, r1j11_hi]) (by norm_num [PB2, r1j11_hi])
        (by norm_num [PB0, PA1]) (by norm_num [PB1, PA2])
    · exact box_subset_domain (a0 := PA0 9) (a1 := PA1 9) (a2 := PA2 9)
        (b0 := PB0 9) (b1 := PB1 9) (b2 := PB2 9)
        (by norm_num [PA0, r1j11_lo]) (by norm_num [PA1, r1j11_lo]) (by norm_num [PA2, r1j11_lo])
        (by norm_num [PB0, r1j11_hi]) (by norm_num [PB1, r1j11_hi]) (by norm_num [PB2, r1j11_hi])
        (by norm_num [PB0, PA1]) (by norm_num [PB1, PA2])
    · exact box_subset_domain (a0 := PA0 10) (a1 := PA1 10) (a2 := PA2 10)
        (b0 := PB0 10) (b1 := PB1 10) (b2 := PB2 10)
        (by norm_num [PA0, r1j11_lo]) (by norm_num [PA1, r1j11_lo]) (by norm_num [PA2, r1j11_lo])
        (by norm_num [PB0, r1j11_hi]) (by norm_num [PB1, r1j11_hi]) (by norm_num [PB2, r1j11_hi])
        (by norm_num [PB0, PA1]) (by norm_num [PB1, PA2])
    · exact box_subset_domain (a0 := PA0 11) (a1 := PA1 11) (a2 := PA2 11)
        (b0 := PB0 11) (b1 := PB1 11) (b2 := PB2 11)
        (by norm_num [PA0, r1j11_lo]) (by norm_num [PA1, r1j11_lo]) (by norm_num [PA2, r1j11_lo])
        (by norm_num [PB0, r1j11_hi]) (by norm_num [PB1, r1j11_hi]) (by norm_num [PB2, r1j11_hi])
        (by norm_num [PB0, PA1]) (by norm_num [PB1, PA2])
    · exact box_subset_domain (a0 := PA0 12) (a1 := PA1 12) (a2 := PA2 12)
        (b0 := PB0 12) (b1 := PB1 12) (b2 := PB2 12)
        (by norm_num [PA0, r1j11_lo]) (by norm_num [PA1, r1j11_lo]) (by norm_num [PA2, r1j11_lo])
        (by norm_num [PB0, r1j11_hi]) (by norm_num [PB1, r1j11_hi]) (by norm_num [PB2, r1j11_hi])
        (by norm_num [PB0, PA1]) (by norm_num [PB1, PA2])
  have hrg : ∀ i, B i ⊆ {x | (3 : ℝ) ≤ (φ - ∑ j, x j) / x 1} := by
    intro i
    fin_cases i
    · exact box_subset_region (a0 := PA0 0) (a1 := PA1 0) (a2 := PA2 0)
        (b0 := PB0 0) (b1 := PB1 0) (b2 := PB2 0) (φ := φ) (A := 3)
        (by norm_num) (by norm_num [PA1]) (by norm_num [PB0, PB1, PB2]; linarith [hφ])
    · exact box_subset_region (a0 := PA0 1) (a1 := PA1 1) (a2 := PA2 1)
        (b0 := PB0 1) (b1 := PB1 1) (b2 := PB2 1) (φ := φ) (A := 3)
        (by norm_num) (by norm_num [PA1]) (by norm_num [PB0, PB1, PB2]; linarith [hφ])
    · exact box_subset_region (a0 := PA0 2) (a1 := PA1 2) (a2 := PA2 2)
        (b0 := PB0 2) (b1 := PB1 2) (b2 := PB2 2) (φ := φ) (A := 3)
        (by norm_num) (by norm_num [PA1]) (by norm_num [PB0, PB1, PB2]; linarith [hφ])
    · exact box_subset_region (a0 := PA0 3) (a1 := PA1 3) (a2 := PA2 3)
        (b0 := PB0 3) (b1 := PB1 3) (b2 := PB2 3) (φ := φ) (A := 3)
        (by norm_num) (by norm_num [PA1]) (by norm_num [PB0, PB1, PB2]; linarith [hφ])
    · exact box_subset_region (a0 := PA0 4) (a1 := PA1 4) (a2 := PA2 4)
        (b0 := PB0 4) (b1 := PB1 4) (b2 := PB2 4) (φ := φ) (A := 3)
        (by norm_num) (by norm_num [PA1]) (by norm_num [PB0, PB1, PB2]; linarith [hφ])
    · exact box_subset_region (a0 := PA0 5) (a1 := PA1 5) (a2 := PA2 5)
        (b0 := PB0 5) (b1 := PB1 5) (b2 := PB2 5) (φ := φ) (A := 3)
        (by norm_num) (by norm_num [PA1]) (by norm_num [PB0, PB1, PB2]; linarith [hφ])
    · exact box_subset_region (a0 := PA0 6) (a1 := PA1 6) (a2 := PA2 6)
        (b0 := PB0 6) (b1 := PB1 6) (b2 := PB2 6) (φ := φ) (A := 3)
        (by norm_num) (by norm_num [PA1]) (by norm_num [PB0, PB1, PB2]; linarith [hφ])
    · exact box_subset_region (a0 := PA0 7) (a1 := PA1 7) (a2 := PA2 7)
        (b0 := PB0 7) (b1 := PB1 7) (b2 := PB2 7) (φ := φ) (A := 3)
        (by norm_num) (by norm_num [PA1]) (by norm_num [PB0, PB1, PB2]; linarith [hφ])
    · exact box_subset_region (a0 := PA0 8) (a1 := PA1 8) (a2 := PA2 8)
        (b0 := PB0 8) (b1 := PB1 8) (b2 := PB2 8) (φ := φ) (A := 3)
        (by norm_num) (by norm_num [PA1]) (by norm_num [PB0, PB1, PB2]; linarith [hφ])
    · exact box_subset_region (a0 := PA0 9) (a1 := PA1 9) (a2 := PA2 9)
        (b0 := PB0 9) (b1 := PB1 9) (b2 := PB2 9) (φ := φ) (A := 3)
        (by norm_num) (by norm_num [PA1]) (by norm_num [PB0, PB1, PB2]; linarith [hφ])
    · exact box_subset_region (a0 := PA0 10) (a1 := PA1 10) (a2 := PA2 10)
        (b0 := PB0 10) (b1 := PB1 10) (b2 := PB2 10) (φ := φ) (A := 3)
        (by norm_num) (by norm_num [PA1]) (by norm_num [PB0, PB1, PB2]; linarith [hφ])
    · exact box_subset_region (a0 := PA0 11) (a1 := PA1 11) (a2 := PA2 11)
        (b0 := PB0 11) (b1 := PB1 11) (b2 := PB2 11) (φ := φ) (A := 3)
        (by norm_num) (by norm_num [PA1]) (by norm_num [PB0, PB1, PB2]; linarith [hφ])
    · exact box_subset_region (a0 := PA0 12) (a1 := PA1 12) (a2 := PA2 12)
        (b0 := PB0 12) (b1 := PB1 12) (b2 := PB2 12) (φ := φ) (A := 3)
        (by norm_num) (by norm_num [PA1]) (by norm_num [PB0, PB1, PB2]; linarith [hφ])
  have hint : ∀ i, IntegrableOn (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) (B i) volume :=
    fun i => MeasureTheory.IntegrableOn.mono_set domain_integrable (hbd i)
  have hdisj : (↑(Finset.univ : Finset (Fin 13)) : Set (Fin 13)).Pairwise (Function.onFun Disjoint B) := by
    unfold Set.Pairwise
    intro i _ j _ hij
    simp only [B]
    refine pi_Ioc_disjoint ?_
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | (norm_num [PA1, PB1])
  have hunion := integral_biUnion_finset (f := fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1))
    (μ := volume) (Finset.univ : Finset (Fin 13)) (fun i _ => hmeas i) hdisj (fun i _ => hint i)
  have hsubU : (⋃ i, B i) ⊆ domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))
      ∩ {x | (3 : ℝ) ≤ (φ - ∑ j, x j) / x 1} := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨hbd i hi, hrg i hi⟩
  have hbox : ∀ i : Fin 13, PW i ≤ ∫ x in B i, 1 / ((∏ j, x j) * x 1) := by
    intro i
    fin_cases i
    · exact box_weight_ge (PA0 0) (PA1 0) (PA2 0) (PB0 0) (PB1 0) (PB2 0)
        (by norm_num [PA0]) (by norm_num [PA1]) (by norm_num [PA2])
        (by norm_num [PA0, PB0]) (by norm_num [PA1, PB1]) (by norm_num [PA2, PB2])
    · exact box_weight_ge (PA0 1) (PA1 1) (PA2 1) (PB0 1) (PB1 1) (PB2 1)
        (by norm_num [PA0]) (by norm_num [PA1]) (by norm_num [PA2])
        (by norm_num [PA0, PB0]) (by norm_num [PA1, PB1]) (by norm_num [PA2, PB2])
    · exact box_weight_ge (PA0 2) (PA1 2) (PA2 2) (PB0 2) (PB1 2) (PB2 2)
        (by norm_num [PA0]) (by norm_num [PA1]) (by norm_num [PA2])
        (by norm_num [PA0, PB0]) (by norm_num [PA1, PB1]) (by norm_num [PA2, PB2])
    · exact box_weight_ge (PA0 3) (PA1 3) (PA2 3) (PB0 3) (PB1 3) (PB2 3)
        (by norm_num [PA0]) (by norm_num [PA1]) (by norm_num [PA2])
        (by norm_num [PA0, PB0]) (by norm_num [PA1, PB1]) (by norm_num [PA2, PB2])
    · exact box_weight_ge (PA0 4) (PA1 4) (PA2 4) (PB0 4) (PB1 4) (PB2 4)
        (by norm_num [PA0]) (by norm_num [PA1]) (by norm_num [PA2])
        (by norm_num [PA0, PB0]) (by norm_num [PA1, PB1]) (by norm_num [PA2, PB2])
    · exact box_weight_ge (PA0 5) (PA1 5) (PA2 5) (PB0 5) (PB1 5) (PB2 5)
        (by norm_num [PA0]) (by norm_num [PA1]) (by norm_num [PA2])
        (by norm_num [PA0, PB0]) (by norm_num [PA1, PB1]) (by norm_num [PA2, PB2])
    · exact box_weight_ge (PA0 6) (PA1 6) (PA2 6) (PB0 6) (PB1 6) (PB2 6)
        (by norm_num [PA0]) (by norm_num [PA1]) (by norm_num [PA2])
        (by norm_num [PA0, PB0]) (by norm_num [PA1, PB1]) (by norm_num [PA2, PB2])
    · exact box_weight_ge (PA0 7) (PA1 7) (PA2 7) (PB0 7) (PB1 7) (PB2 7)
        (by norm_num [PA0]) (by norm_num [PA1]) (by norm_num [PA2])
        (by norm_num [PA0, PB0]) (by norm_num [PA1, PB1]) (by norm_num [PA2, PB2])
    · exact box_weight_ge (PA0 8) (PA1 8) (PA2 8) (PB0 8) (PB1 8) (PB2 8)
        (by norm_num [PA0]) (by norm_num [PA1]) (by norm_num [PA2])
        (by norm_num [PA0, PB0]) (by norm_num [PA1, PB1]) (by norm_num [PA2, PB2])
    · exact box_weight_ge (PA0 9) (PA1 9) (PA2 9) (PB0 9) (PB1 9) (PB2 9)
        (by norm_num [PA0]) (by norm_num [PA1]) (by norm_num [PA2])
        (by norm_num [PA0, PB0]) (by norm_num [PA1, PB1]) (by norm_num [PA2, PB2])
    · exact box_weight_ge (PA0 10) (PA1 10) (PA2 10) (PB0 10) (PB1 10) (PB2 10)
        (by norm_num [PA0]) (by norm_num [PA1]) (by norm_num [PA2])
        (by norm_num [PA0, PB0]) (by norm_num [PA1, PB1]) (by norm_num [PA2, PB2])
    · exact box_weight_ge (PA0 11) (PA1 11) (PA2 11) (PB0 11) (PB1 11) (PB2 11)
        (by norm_num [PA0]) (by norm_num [PA1]) (by norm_num [PA2])
        (by norm_num [PA0, PB0]) (by norm_num [PA1, PB1]) (by norm_num [PA2, PB2])
    · exact box_weight_ge (PA0 12) (PA1 12) (PA2 12) (PB0 12) (PB1 12) (PB2 12)
        (by norm_num [PA0]) (by norm_num [PA1]) (by norm_num [PA2])
        (by norm_num [PA0, PB0]) (by norm_num [PA1, PB1]) (by norm_num [PA2, PB2])
  have hsumid : (450397952307126502919888865890857348831228903275880903468639072441605472843990069453685543930262916940179798107 / 111793589499586532227823448530320386313130139681191036380948164232488993505354835791079258991145919755679353434160 : ℝ) = ∑ i : Fin 13, PW i := by
    simp only [Fin.sum_univ_succ, PW]
    norm_num
  have hfinal : IntegrableOn (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1))
      (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))
        ∩ {x | (3 : ℝ) ≤ (φ - ∑ j, x j) / x 1}) volume :=
    domain_integrable.mono_set Set.inter_subset_left
  calc (450397952307126502919888865890857348831228903275880903468639072441605472843990069453685543930262916940179798107 / 111793589499586532227823448530320386313130139681191036380948164232488993505354835791079258991145919755679353434160 : ℝ)
      = ∑ i : Fin 13, PW i := hsumid
    _ ≤ ∑ i : Fin 13, ∫ x in B i, (1 / ((∏ j, x j) * x 1)) := Finset.sum_le_sum (fun i _ => hbox i)
    _ = ∫ x in ⋃ i, B i, (1 / ((∏ j, x j) * x 1)) := by simpa using hunion.symm
    _ ≤ ∫ x in (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)))
        ∩ {x | (3 : ℝ) ≤ (φ - ∑ j, x j) / x 1}, (1 / ((∏ j, x j) * x 1)) := by
      have hSm : MeasurableSet ((domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)))
          ∩ {x : Fin 3 → ℝ | (3 : ℝ) ≤ (φ - ∑ j, x j) / x 1}) :=
        (Wu04I1.domain_isCompact _ _).measurableSet.inter
          (measurableSet_le measurable_const (by fun_prop))
      have hf0 : 0 ≤ᵐ[volume.restrict ((domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)))
          ∩ {x : Fin 3 → ℝ | (3 : ℝ) ≤ (φ - ∑ j, x j) / x 1})]
          (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) := by
        filter_upwards [MeasureTheory.ae_restrict_mem hSm] with y hy
        have hy0 : 0 < y 0 := lt_of_lt_of_le (by norm_num [r1j11_lo]) (hy.1.2 0).1
        have hy1 : 0 < y 1 := lt_of_lt_of_le (by norm_num [r1j11_lo]) (hy.1.2 1).1
        have hy2 : 0 < y 2 := lt_of_lt_of_le (by norm_num [r1j11_lo]) (hy.1.2 2).1
        have hp : 0 < ∏ j, y j := by rw [Fin.prod_univ_three]; positivity
        exact div_nonneg zero_le_one (le_of_lt (mul_pos hp hy1))
      exact MeasureTheory.setIntegral_mono_set hfinal hf0 (MeasureTheory.ae_of_all volume hsubU)

private theorem region31_lb (φ : ℝ) (hφ : (441 / 200 : ℝ) ≤ φ) :
    (2785875455366597832626188012788485502654316538494000674972208995197230961823223448873555444041000851376947 / 1017354310997617363919688120287933980309867957614361932039018372238934726315171540404668134079921882000323000 : ℝ) ≤
      ∫ x in domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)) ∩ {x | (31 / 10 : ℝ) ≤ (φ - ∑ j, x j) / x 1}, 1 / ((∏ j, x j) * x 1) := by
  let QA0 : Fin 10 → ℝ := ![(50 / 177 : ℝ), (50 / 177 : ℝ), (50 / 177 : ℝ), (50 / 177 : ℝ), (50 / 177 : ℝ), (50 / 177 : ℝ), (50 / 177 : ℝ), (50 / 177 : ℝ), (50 / 177 : ℝ), (50 / 177 : ℝ)]
  let QB0 : Fin 10 → ℝ := ![(25 / 72 : ℝ), (25 / 72 : ℝ), (5735 / 16992 : ℝ), (625 / 1888 : ℝ), (10975 / 33984 : ℝ), (1195 / 3776 : ℝ), (10535 / 33984 : ℝ), (10315 / 33984 : ℝ), (3365 / 11328 : ℝ), (9875 / 33984 : ℝ)]
  let QA1 : Fin 10 → ℝ := ![(25 / 72 : ℝ), (16325 / 46656 : ℝ), (8225 / 23328 : ℝ), (5525 / 15552 : ℝ), (4175 / 11664 : ℝ), (16825 / 46656 : ℝ), (2825 / 7776 : ℝ), (17075 / 46656 : ℝ), (1075 / 2916 : ℝ), (1925 / 5184 : ℝ)]
  let QB1 : Fin 10 → ℝ := ![(16325 / 46656 : ℝ), (8225 / 23328 : ℝ), (5525 / 15552 : ℝ), (4175 / 11664 : ℝ), (16825 / 46656 : ℝ), (2825 / 7776 : ℝ), (17075 / 46656 : ℝ), (1075 / 2916 : ℝ), (1925 / 5184 : ℝ), (8725 / 23328 : ℝ)]
  let QA2 : Fin 10 → ℝ := ![(16325 / 46656 : ℝ), (8225 / 23328 : ℝ), (5525 / 15552 : ℝ), (4175 / 11664 : ℝ), (16825 / 46656 : ℝ), (2825 / 7776 : ℝ), (17075 / 46656 : ℝ), (1075 / 2916 : ℝ), (1925 / 5184 : ℝ), (8725 / 23328 : ℝ)]
  let QB2 : Fin 10 → ℝ := ![(100 / 243 : ℝ), (100 / 243 : ℝ), (18852497 / 45878400 : ℝ), (6992077 / 17204400 : ℝ), (55538491 / 137635200 : ℝ), (1144117 / 2867400 : ℝ), (54296741 / 137635200 : ℝ), (26837933 / 68817600 : ℝ), (5894999 / 15292800 : ℝ), (13108529 / 34408800 : ℝ)]
  let QW : Fin 10 → ℝ := ![((25 / 72 : ℝ) - (50 / 177 : ℝ)) / (25 / 72 : ℝ) * (((16325 / 46656 : ℝ) - (25 / 72 : ℝ)) / (16325 / 46656 : ℝ) ^ 2) * (((100 / 243 : ℝ) - (16325 / 46656 : ℝ)) / (100 / 243 : ℝ)), ((25 / 72 : ℝ) - (50 / 177 : ℝ)) / (25 / 72 : ℝ) * (((8225 / 23328 : ℝ) - (16325 / 46656 : ℝ)) / (8225 / 23328 : ℝ) ^ 2) * (((100 / 243 : ℝ) - (8225 / 23328 : ℝ)) / (100 / 243 : ℝ)), ((5735 / 16992 : ℝ) - (50 / 177 : ℝ)) / (5735 / 16992 : ℝ) * (((5525 / 15552 : ℝ) - (8225 / 23328 : ℝ)) / (5525 / 15552 : ℝ) ^ 2) * (((18852497 / 45878400 : ℝ) - (5525 / 15552 : ℝ)) / (18852497 / 45878400 : ℝ)), ((625 / 1888 : ℝ) - (50 / 177 : ℝ)) / (625 / 1888 : ℝ) * (((4175 / 11664 : ℝ) - (5525 / 15552 : ℝ)) / (4175 / 11664 : ℝ) ^ 2) * (((6992077 / 17204400 : ℝ) - (4175 / 11664 : ℝ)) / (6992077 / 17204400 : ℝ)), ((10975 / 33984 : ℝ) - (50 / 177 : ℝ)) / (10975 / 33984 : ℝ) * (((16825 / 46656 : ℝ) - (4175 / 11664 : ℝ)) / (16825 / 46656 : ℝ) ^ 2) * (((55538491 / 137635200 : ℝ) - (16825 / 46656 : ℝ)) / (55538491 / 137635200 : ℝ)), ((1195 / 3776 : ℝ) - (50 / 177 : ℝ)) / (1195 / 3776 : ℝ) * (((2825 / 7776 : ℝ) - (16825 / 46656 : ℝ)) / (2825 / 7776 : ℝ) ^ 2) * (((1144117 / 2867400 : ℝ) - (2825 / 7776 : ℝ)) / (1144117 / 2867400 : ℝ)), ((10535 / 33984 : ℝ) - (50 / 177 : ℝ)) / (10535 / 33984 : ℝ) * (((17075 / 46656 : ℝ) - (2825 / 7776 : ℝ)) / (17075 / 46656 : ℝ) ^ 2) * (((54296741 / 137635200 : ℝ) - (17075 / 46656 : ℝ)) / (54296741 / 137635200 : ℝ)), ((10315 / 33984 : ℝ) - (50 / 177 : ℝ)) / (10315 / 33984 : ℝ) * (((1075 / 2916 : ℝ) - (17075 / 46656 : ℝ)) / (1075 / 2916 : ℝ) ^ 2) * (((26837933 / 68817600 : ℝ) - (1075 / 2916 : ℝ)) / (26837933 / 68817600 : ℝ)), ((3365 / 11328 : ℝ) - (50 / 177 : ℝ)) / (3365 / 11328 : ℝ) * (((1925 / 5184 : ℝ) - (1075 / 2916 : ℝ)) / (1925 / 5184 : ℝ) ^ 2) * (((5894999 / 15292800 : ℝ) - (1925 / 5184 : ℝ)) / (5894999 / 15292800 : ℝ)), ((9875 / 33984 : ℝ) - (50 / 177 : ℝ)) / (9875 / 33984 : ℝ) * (((8725 / 23328 : ℝ) - (1925 / 5184 : ℝ)) / (8725 / 23328 : ℝ) ^ 2) * (((13108529 / 34408800 : ℝ) - (8725 / 23328 : ℝ)) / (13108529 / 34408800 : ℝ))]
  let B : Fin 10 → Set (Fin 3 → ℝ) := fun i => Set.pi Set.univ (fun k => Set.Ioc (![QA0 i, QA1 i, QA2 i] k) (![QB0 i, QB1 i, QB2 i] k))
  have hmeas : ∀ i, MeasurableSet (B i) := fun i => MeasurableSet.pi Set.countable_univ (fun k _ => measurableSet_Ioc)
  have hbd : ∀ i, B i ⊆ domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)) := by
    intro i
    fin_cases i
    · exact box_subset_domain (a0 := QA0 0) (a1 := QA1 0) (a2 := QA2 0)
        (b0 := QB0 0) (b1 := QB1 0) (b2 := QB2 0)
        (by norm_num [QA0, r1j11_lo]) (by norm_num [QA1, r1j11_lo]) (by norm_num [QA2, r1j11_lo])
        (by norm_num [QB0, r1j11_hi]) (by norm_num [QB1, r1j11_hi]) (by norm_num [QB2, r1j11_hi])
        (by norm_num [QB0, QA1]) (by norm_num [QB1, QA2])
    · exact box_subset_domain (a0 := QA0 1) (a1 := QA1 1) (a2 := QA2 1)
        (b0 := QB0 1) (b1 := QB1 1) (b2 := QB2 1)
        (by norm_num [QA0, r1j11_lo]) (by norm_num [QA1, r1j11_lo]) (by norm_num [QA2, r1j11_lo])
        (by norm_num [QB0, r1j11_hi]) (by norm_num [QB1, r1j11_hi]) (by norm_num [QB2, r1j11_hi])
        (by norm_num [QB0, QA1]) (by norm_num [QB1, QA2])
    · exact box_subset_domain (a0 := QA0 2) (a1 := QA1 2) (a2 := QA2 2)
        (b0 := QB0 2) (b1 := QB1 2) (b2 := QB2 2)
        (by norm_num [QA0, r1j11_lo]) (by norm_num [QA1, r1j11_lo]) (by norm_num [QA2, r1j11_lo])
        (by norm_num [QB0, r1j11_hi]) (by norm_num [QB1, r1j11_hi]) (by norm_num [QB2, r1j11_hi])
        (by norm_num [QB0, QA1]) (by norm_num [QB1, QA2])
    · exact box_subset_domain (a0 := QA0 3) (a1 := QA1 3) (a2 := QA2 3)
        (b0 := QB0 3) (b1 := QB1 3) (b2 := QB2 3)
        (by norm_num [QA0, r1j11_lo]) (by norm_num [QA1, r1j11_lo]) (by norm_num [QA2, r1j11_lo])
        (by norm_num [QB0, r1j11_hi]) (by norm_num [QB1, r1j11_hi]) (by norm_num [QB2, r1j11_hi])
        (by norm_num [QB0, QA1]) (by norm_num [QB1, QA2])
    · exact box_subset_domain (a0 := QA0 4) (a1 := QA1 4) (a2 := QA2 4)
        (b0 := QB0 4) (b1 := QB1 4) (b2 := QB2 4)
        (by norm_num [QA0, r1j11_lo]) (by norm_num [QA1, r1j11_lo]) (by norm_num [QA2, r1j11_lo])
        (by norm_num [QB0, r1j11_hi]) (by norm_num [QB1, r1j11_hi]) (by norm_num [QB2, r1j11_hi])
        (by norm_num [QB0, QA1]) (by norm_num [QB1, QA2])
    · exact box_subset_domain (a0 := QA0 5) (a1 := QA1 5) (a2 := QA2 5)
        (b0 := QB0 5) (b1 := QB1 5) (b2 := QB2 5)
        (by norm_num [QA0, r1j11_lo]) (by norm_num [QA1, r1j11_lo]) (by norm_num [QA2, r1j11_lo])
        (by norm_num [QB0, r1j11_hi]) (by norm_num [QB1, r1j11_hi]) (by norm_num [QB2, r1j11_hi])
        (by norm_num [QB0, QA1]) (by norm_num [QB1, QA2])
    · exact box_subset_domain (a0 := QA0 6) (a1 := QA1 6) (a2 := QA2 6)
        (b0 := QB0 6) (b1 := QB1 6) (b2 := QB2 6)
        (by norm_num [QA0, r1j11_lo]) (by norm_num [QA1, r1j11_lo]) (by norm_num [QA2, r1j11_lo])
        (by norm_num [QB0, r1j11_hi]) (by norm_num [QB1, r1j11_hi]) (by norm_num [QB2, r1j11_hi])
        (by norm_num [QB0, QA1]) (by norm_num [QB1, QA2])
    · exact box_subset_domain (a0 := QA0 7) (a1 := QA1 7) (a2 := QA2 7)
        (b0 := QB0 7) (b1 := QB1 7) (b2 := QB2 7)
        (by norm_num [QA0, r1j11_lo]) (by norm_num [QA1, r1j11_lo]) (by norm_num [QA2, r1j11_lo])
        (by norm_num [QB0, r1j11_hi]) (by norm_num [QB1, r1j11_hi]) (by norm_num [QB2, r1j11_hi])
        (by norm_num [QB0, QA1]) (by norm_num [QB1, QA2])
    · exact box_subset_domain (a0 := QA0 8) (a1 := QA1 8) (a2 := QA2 8)
        (b0 := QB0 8) (b1 := QB1 8) (b2 := QB2 8)
        (by norm_num [QA0, r1j11_lo]) (by norm_num [QA1, r1j11_lo]) (by norm_num [QA2, r1j11_lo])
        (by norm_num [QB0, r1j11_hi]) (by norm_num [QB1, r1j11_hi]) (by norm_num [QB2, r1j11_hi])
        (by norm_num [QB0, QA1]) (by norm_num [QB1, QA2])
    · exact box_subset_domain (a0 := QA0 9) (a1 := QA1 9) (a2 := QA2 9)
        (b0 := QB0 9) (b1 := QB1 9) (b2 := QB2 9)
        (by norm_num [QA0, r1j11_lo]) (by norm_num [QA1, r1j11_lo]) (by norm_num [QA2, r1j11_lo])
        (by norm_num [QB0, r1j11_hi]) (by norm_num [QB1, r1j11_hi]) (by norm_num [QB2, r1j11_hi])
        (by norm_num [QB0, QA1]) (by norm_num [QB1, QA2])
  have hrg : ∀ i, B i ⊆ {x | (31 / 10 : ℝ) ≤ (φ - ∑ j, x j) / x 1} := by
    intro i
    fin_cases i
    · exact box_subset_region (a0 := QA0 0) (a1 := QA1 0) (a2 := QA2 0)
        (b0 := QB0 0) (b1 := QB1 0) (b2 := QB2 0) (φ := φ) (A := 31 / 10)
        (by norm_num) (by norm_num [QA1]) (by norm_num [QB0, QB1, QB2]; linarith [hφ])
    · exact box_subset_region (a0 := QA0 1) (a1 := QA1 1) (a2 := QA2 1)
        (b0 := QB0 1) (b1 := QB1 1) (b2 := QB2 1) (φ := φ) (A := 31 / 10)
        (by norm_num) (by norm_num [QA1]) (by norm_num [QB0, QB1, QB2]; linarith [hφ])
    · exact box_subset_region (a0 := QA0 2) (a1 := QA1 2) (a2 := QA2 2)
        (b0 := QB0 2) (b1 := QB1 2) (b2 := QB2 2) (φ := φ) (A := 31 / 10)
        (by norm_num) (by norm_num [QA1]) (by norm_num [QB0, QB1, QB2]; linarith [hφ])
    · exact box_subset_region (a0 := QA0 3) (a1 := QA1 3) (a2 := QA2 3)
        (b0 := QB0 3) (b1 := QB1 3) (b2 := QB2 3) (φ := φ) (A := 31 / 10)
        (by norm_num) (by norm_num [QA1]) (by norm_num [QB0, QB1, QB2]; linarith [hφ])
    · exact box_subset_region (a0 := QA0 4) (a1 := QA1 4) (a2 := QA2 4)
        (b0 := QB0 4) (b1 := QB1 4) (b2 := QB2 4) (φ := φ) (A := 31 / 10)
        (by norm_num) (by norm_num [QA1]) (by norm_num [QB0, QB1, QB2]; linarith [hφ])
    · exact box_subset_region (a0 := QA0 5) (a1 := QA1 5) (a2 := QA2 5)
        (b0 := QB0 5) (b1 := QB1 5) (b2 := QB2 5) (φ := φ) (A := 31 / 10)
        (by norm_num) (by norm_num [QA1]) (by norm_num [QB0, QB1, QB2]; linarith [hφ])
    · exact box_subset_region (a0 := QA0 6) (a1 := QA1 6) (a2 := QA2 6)
        (b0 := QB0 6) (b1 := QB1 6) (b2 := QB2 6) (φ := φ) (A := 31 / 10)
        (by norm_num) (by norm_num [QA1]) (by norm_num [QB0, QB1, QB2]; linarith [hφ])
    · exact box_subset_region (a0 := QA0 7) (a1 := QA1 7) (a2 := QA2 7)
        (b0 := QB0 7) (b1 := QB1 7) (b2 := QB2 7) (φ := φ) (A := 31 / 10)
        (by norm_num) (by norm_num [QA1]) (by norm_num [QB0, QB1, QB2]; linarith [hφ])
    · exact box_subset_region (a0 := QA0 8) (a1 := QA1 8) (a2 := QA2 8)
        (b0 := QB0 8) (b1 := QB1 8) (b2 := QB2 8) (φ := φ) (A := 31 / 10)
        (by norm_num) (by norm_num [QA1]) (by norm_num [QB0, QB1, QB2]; linarith [hφ])
    · exact box_subset_region (a0 := QA0 9) (a1 := QA1 9) (a2 := QA2 9)
        (b0 := QB0 9) (b1 := QB1 9) (b2 := QB2 9) (φ := φ) (A := 31 / 10)
        (by norm_num) (by norm_num [QA1]) (by norm_num [QB0, QB1, QB2]; linarith [hφ])
  have hint : ∀ i, IntegrableOn (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) (B i) volume :=
    fun i => MeasureTheory.IntegrableOn.mono_set domain_integrable (hbd i)
  have hdisj : (↑(Finset.univ : Finset (Fin 10)) : Set (Fin 10)).Pairwise (Function.onFun Disjoint B) := by
    unfold Set.Pairwise
    intro i _ j _ hij
    simp only [B]
    refine pi_Ioc_disjoint ?_
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | (norm_num [QA1, QB1])
  have hunion := integral_biUnion_finset (f := fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1))
    (μ := volume) (Finset.univ : Finset (Fin 10)) (fun i _ => hmeas i) hdisj (fun i _ => hint i)
  have hsubU : (⋃ i, B i) ⊆ domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))
      ∩ {x | (31 / 10 : ℝ) ≤ (φ - ∑ j, x j) / x 1} := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨hbd i hi, hrg i hi⟩
  have hbox : ∀ i : Fin 10, QW i ≤ ∫ x in B i, 1 / ((∏ j, x j) * x 1) := by
    intro i
    fin_cases i
    · exact box_weight_ge (QA0 0) (QA1 0) (QA2 0) (QB0 0) (QB1 0) (QB2 0)
        (by norm_num [QA0]) (by norm_num [QA1]) (by norm_num [QA2])
        (by norm_num [QA0, QB0]) (by norm_num [QA1, QB1]) (by norm_num [QA2, QB2])
    · exact box_weight_ge (QA0 1) (QA1 1) (QA2 1) (QB0 1) (QB1 1) (QB2 1)
        (by norm_num [QA0]) (by norm_num [QA1]) (by norm_num [QA2])
        (by norm_num [QA0, QB0]) (by norm_num [QA1, QB1]) (by norm_num [QA2, QB2])
    · exact box_weight_ge (QA0 2) (QA1 2) (QA2 2) (QB0 2) (QB1 2) (QB2 2)
        (by norm_num [QA0]) (by norm_num [QA1]) (by norm_num [QA2])
        (by norm_num [QA0, QB0]) (by norm_num [QA1, QB1]) (by norm_num [QA2, QB2])
    · exact box_weight_ge (QA0 3) (QA1 3) (QA2 3) (QB0 3) (QB1 3) (QB2 3)
        (by norm_num [QA0]) (by norm_num [QA1]) (by norm_num [QA2])
        (by norm_num [QA0, QB0]) (by norm_num [QA1, QB1]) (by norm_num [QA2, QB2])
    · exact box_weight_ge (QA0 4) (QA1 4) (QA2 4) (QB0 4) (QB1 4) (QB2 4)
        (by norm_num [QA0]) (by norm_num [QA1]) (by norm_num [QA2])
        (by norm_num [QA0, QB0]) (by norm_num [QA1, QB1]) (by norm_num [QA2, QB2])
    · exact box_weight_ge (QA0 5) (QA1 5) (QA2 5) (QB0 5) (QB1 5) (QB2 5)
        (by norm_num [QA0]) (by norm_num [QA1]) (by norm_num [QA2])
        (by norm_num [QA0, QB0]) (by norm_num [QA1, QB1]) (by norm_num [QA2, QB2])
    · exact box_weight_ge (QA0 6) (QA1 6) (QA2 6) (QB0 6) (QB1 6) (QB2 6)
        (by norm_num [QA0]) (by norm_num [QA1]) (by norm_num [QA2])
        (by norm_num [QA0, QB0]) (by norm_num [QA1, QB1]) (by norm_num [QA2, QB2])
    · exact box_weight_ge (QA0 7) (QA1 7) (QA2 7) (QB0 7) (QB1 7) (QB2 7)
        (by norm_num [QA0]) (by norm_num [QA1]) (by norm_num [QA2])
        (by norm_num [QA0, QB0]) (by norm_num [QA1, QB1]) (by norm_num [QA2, QB2])
    · exact box_weight_ge (QA0 8) (QA1 8) (QA2 8) (QB0 8) (QB1 8) (QB2 8)
        (by norm_num [QA0]) (by norm_num [QA1]) (by norm_num [QA2])
        (by norm_num [QA0, QB0]) (by norm_num [QA1, QB1]) (by norm_num [QA2, QB2])
    · exact box_weight_ge (QA0 9) (QA1 9) (QA2 9) (QB0 9) (QB1 9) (QB2 9)
        (by norm_num [QA0]) (by norm_num [QA1]) (by norm_num [QA2])
        (by norm_num [QA0, QB0]) (by norm_num [QA1, QB1]) (by norm_num [QA2, QB2])
  have hsumid : (2785875455366597832626188012788485502654316538494000674972208995197230961823223448873555444041000851376947 / 1017354310997617363919688120287933980309867957614361932039018372238934726315171540404668134079921882000323000 : ℝ) = ∑ i : Fin 10, QW i := by
    simp only [Fin.sum_univ_succ, QW]
    norm_num
  have hfinal : IntegrableOn (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1))
      (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))
        ∩ {x | (31 / 10 : ℝ) ≤ (φ - ∑ j, x j) / x 1}) volume :=
    domain_integrable.mono_set Set.inter_subset_left
  calc (2785875455366597832626188012788485502654316538494000674972208995197230961823223448873555444041000851376947 / 1017354310997617363919688120287933980309867957614361932039018372238934726315171540404668134079921882000323000 : ℝ)
      = ∑ i : Fin 10, QW i := hsumid
    _ ≤ ∑ i : Fin 10, ∫ x in B i, (1 / ((∏ j, x j) * x 1)) := Finset.sum_le_sum (fun i _ => hbox i)
    _ = ∫ x in ⋃ i, B i, (1 / ((∏ j, x j) * x 1)) := by simpa using hunion.symm
    _ ≤ ∫ x in (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)))
        ∩ {x | (31 / 10 : ℝ) ≤ (φ - ∑ j, x j) / x 1}, (1 / ((∏ j, x j) * x 1)) := by
      have hSm : MeasurableSet ((domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)))
          ∩ {x : Fin 3 → ℝ | (31 / 10 : ℝ) ≤ (φ - ∑ j, x j) / x 1}) :=
        (Wu04I1.domain_isCompact _ _).measurableSet.inter
          (measurableSet_le measurable_const (by fun_prop))
      have hf0 : 0 ≤ᵐ[volume.restrict ((domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)))
          ∩ {x : Fin 3 → ℝ | (31 / 10 : ℝ) ≤ (φ - ∑ j, x j) / x 1})]
          (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1)) := by
        filter_upwards [MeasureTheory.ae_restrict_mem hSm] with y hy
        have hy0 : 0 < y 0 := lt_of_lt_of_le (by norm_num [r1j11_lo]) (hy.1.2 0).1
        have hy1 : 0 < y 1 := lt_of_lt_of_le (by norm_num [r1j11_lo]) (hy.1.2 1).1
        have hy2 : 0 < y 2 := lt_of_lt_of_le (by norm_num [r1j11_lo]) (hy.1.2 2).1
        have hp : 0 < ∏ j, y j := by rw [Fin.prod_univ_three]; positivity
        exact div_nonneg zero_le_one (le_of_lt (mul_pos hp hy1))
      exact MeasureTheory.setIntegral_mono_set hfinal hf0 (MeasureTheory.ae_of_all volume hsubU)

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,11, Table 1 row 2 page 30, numerical maximisation of the Buchstab
integral, middle window phi between 441 / 200 and 241 / 100. Class HARD. -/
theorem window_mid {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (441 / 200 : ℝ) ≤ φ) (hφtop : φ ≤ (241 / 100 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)) φ ≤ ((2294543 / 500000000) : ℝ) := by
  change (∫ x in domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)),
      ω ((φ - ∑ j, x j) / x 1) * ((∏ j, x j) * x 1)⁻¹) ≤ ((2294543 / 500000000) : ℝ)
  have hge : ∀ x ∈ domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)),
      (2 : ℝ) ≤ (φ - ∑ j, x j) / x 1 := by
    intro x hx
    have hx1 : (0 : ℝ) < x 1 := lt_of_lt_of_le (by norm_num [r1j11_lo]) (hx.2 1).1
    exact Task562.argument_ge_of_box (k := (1 : Fin 3)) (a := (2 : ℝ)) (P := (441 / 200 : ℝ))
      (lo := fun j => (r1j11_lo j : ℝ)) (hi := fun j => (r1j11_hi j : ℝ)) (x := x)
      (by norm_num) ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩ hx1 hφ
      (by norm_num [r1j11_hi, Fin.sum_univ_three])
  have hlin : IntegrableOn
      (fun x : Fin 3 → ℝ => ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1))
      (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) volume := by
    have hp (x : Fin 3 → ℝ)
        (hx : x ∈ domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)))
        (j : Fin 3) : 0 < x j :=
      (by fin_cases j <;> norm_num [r1j11_lo] : (0 : ℝ) < (r1j11_lo j : ℝ)).trans_le (hx.2 j).1
    apply ContinuousOn.integrableOn_compact (Wu04I1.domain_isCompact _ _)
    have ha : ContinuousOn (fun x : Fin 3 → ℝ => (φ - ∑ j, x j) / x 1)
        (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx => (hp x hx 1).ne')
    have hcont : ContinuousOn (fun x : Fin 3 → ℝ => ω ((φ - ∑ j, x j) / x 1))
        (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) :=
      hω.1.comp ha (fun x hx => le_trans (by norm_num : (1:ℝ) ≤ 2) (hge x hx))
    exact hcont.div (by fun_prop)
      (fun x hx => (mul_pos (prod_pos fun j _ => hp x hx j) (hp x hx 1)).ne')
  have hS3m : MeasurableSet {x : Fin 3 → ℝ | (3 : ℝ) ≤ (φ - ∑ j, x j) / x 1} :=
    measurableSet_le measurable_const (by fun_prop)
  have hS31m : MeasurableSet {x : Fin 3 → ℝ | (31 / 10 : ℝ) ≤ (φ - ∑ j, x j) / x 1} :=
    measurableSet_le measurable_const (by fun_prop)
  have hpt : ∀ x ∈ domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)),
      ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) ≤
        (567144 / 1000000 : ℝ) * (((∏ j, x j) * x 1)⁻¹) -
        ((567144 / 1000000 : ℝ) - 5644 / 10000) *
          ({x : Fin 3 → ℝ | (3 : ℝ) ≤ (φ - ∑ j, x j) / x 1}.indicator
            (fun x => ((∏ j, x j) * x 1)⁻¹) x) -
        ((5644 / 10000 : ℝ) - 563 / 1000) *
          ({x : Fin 3 → ℝ | (31 / 10 : ℝ) ≤ (φ - ∑ j, x j) / x 1}.indicator
            (fun x => ((∏ j, x j) * x 1)⁻¹) x) := by
    intro x hx
    have hx1 : 0 < x 1 := lt_of_lt_of_le (by norm_num [r1j11_lo]) (hx.2 1).1
    have hw : 0 ≤ ((∏ j, x j) * x 1)⁻¹ := by
      have h0 : 0 < x 0 := lt_of_lt_of_le (by norm_num [r1j11_lo]) (hx.2 0).1
      have h2 : 0 < x 2 := lt_of_lt_of_le (by norm_num [r1j11_lo]) (hx.2 2).1
      have hp : 0 < ∏ j, x j := by rw [Fin.prod_univ_three]; positivity
      positivity
    have hcap := window_mid_cap hω (hge x hx)
    have e3 : {y : Fin 3 → ℝ | (3 : ℝ) ≤ (φ - ∑ j, y j) / y 1}.indicator
        (fun y => ((∏ j, y j) * y 1)⁻¹) x
        = (if (3 : ℝ) ≤ (φ - ∑ j, x j) / x 1 then (1 : ℝ) else 0) *
          ((∏ j, x j) * x 1)⁻¹ := by
      rw [Set.indicator_apply]
      by_cases h : (3 : ℝ) ≤ (φ - ∑ j, x j) / x 1
      · rw [if_pos (show x ∈ {y : Fin 3 → ℝ | (3 : ℝ) ≤ (φ - ∑ j, y j) / y 1} from h),
          if_pos h, one_mul]
      · rw [if_neg (show ¬ (x ∈ {y : Fin 3 → ℝ | (3 : ℝ) ≤ (φ - ∑ j, y j) / y 1}) from h),
          if_neg h, zero_mul]
    have e31 : {y : Fin 3 → ℝ | (31 / 10 : ℝ) ≤ (φ - ∑ j, y j) / y 1}.indicator
        (fun y => ((∏ j, y j) * y 1)⁻¹) x
        = (if (31 / 10 : ℝ) ≤ (φ - ∑ j, x j) / x 1 then (1 : ℝ) else 0) *
          ((∏ j, x j) * x 1)⁻¹ := by
      rw [Set.indicator_apply]
      by_cases h : (31 / 10 : ℝ) ≤ (φ - ∑ j, x j) / x 1
      · rw [if_pos (show x ∈ {y : Fin 3 → ℝ | (31 / 10 : ℝ) ≤ (φ - ∑ j, y j) / y 1} from h),
          if_pos h, one_mul]
      · rw [if_neg (show ¬ (x ∈ {y : Fin 3 → ℝ | (31 / 10 : ℝ) ≤ (φ - ∑ j, y j) / y 1}) from h),
          if_neg h, zero_mul]
    rw [e3, e31]
    calc ω ((φ - ∑ j, x j) / x 1) * ((∏ j, x j) * x 1)⁻¹
        ≤ (567144 / 1000000 - ((567144 / 1000000 : ℝ) - 5644 / 10000) *
              (if (3 : ℝ) ≤ (φ - ∑ j, x j) / x 1 then (1 : ℝ) else 0) -
              ((5644 / 10000 : ℝ) - 563 / 1000) *
                (if (31 / 10 : ℝ) ≤ (φ - ∑ j, x j) / x 1 then (1 : ℝ) else 0)) *
            ((∏ j, x j) * x 1)⁻¹ := mul_le_mul_of_nonneg_right hcap hw
      _ = (567144 / 1000000 : ℝ) * ((∏ j, x j) * x 1)⁻¹
            - ((567144 / 1000000 : ℝ) - 5644 / 10000) *
                ((if (3 : ℝ) ≤ (φ - ∑ j, x j) / x 1 then (1 : ℝ) else 0) *
                  ((∏ j, x j) * x 1)⁻¹)
            - ((5644 / 10000 : ℝ) - 563 / 1000) *
                ((if (31 / 10 : ℝ) ≤ (φ - ∑ j, x j) / x 1 then (1 : ℝ) else 0) *
                  ((∏ j, x j) * x 1)⁻¹) := by ring
  have hDm : MeasurableSet (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) :=
    (Wu04I1.domain_isCompact _ _).measurableSet
  have hwint : IntegrableOn (fun x : Fin 3 → ℝ => ((∏ j, x j) * x 1)⁻¹)
      (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) volume := by
    simpa only [div_eq_mul_inv, one_mul] using domain_integrable
  have hind3 : IntegrableOn (fun x : Fin 3 → ℝ =>
      {y : Fin 3 → ℝ | (3 : ℝ) ≤ (φ - ∑ j, y j) / y 1}.indicator
        (fun y => ((∏ j, y j) * y 1)⁻¹) x)
      (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) volume :=
    hwint.indicator hS3m
  have hind31 : IntegrableOn (fun x : Fin 3 → ℝ =>
      {y : Fin 3 → ℝ | (31 / 10 : ℝ) ≤ (φ - ∑ j, y j) / y 1}.indicator
        (fun y => ((∏ j, y j) * y 1)⁻¹) x)
      (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) volume :=
    hwint.indicator hS31m
  have hGint : IntegrableOn (fun x : Fin 3 → ℝ =>
        (567144 / 1000000 : ℝ) * (((∏ j, x j) * x 1)⁻¹) -
        ((567144 / 1000000 : ℝ) - 5644 / 10000) *
          ({y : Fin 3 → ℝ | (3 : ℝ) ≤ (φ - ∑ j, y j) / y 1}.indicator
            (fun y => ((∏ j, y j) * y 1)⁻¹) x) -
        ((5644 / 10000 : ℝ) - 563 / 1000) *
          ({y : Fin 3 → ℝ | (31 / 10 : ℝ) ≤ (φ - ∑ j, y j) / y 1}.indicator
            (fun y => ((∏ j, y j) * y 1)⁻¹) x))
      (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) volume :=
    ((hwint.const_mul _).sub (hind3.const_mul _)).sub (hind31.const_mul _)
  have hmono := MeasureTheory.setIntegral_mono_on hlin hGint hDm hpt
  have hI1 : IntegrableOn (fun x : Fin 3 → ℝ =>
      (567144 / 1000000 : ℝ) * (((∏ j, x j) * x 1)⁻¹))
      (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) volume := hwint.const_mul _
  have hI2 : IntegrableOn (fun x : Fin 3 → ℝ =>
      ((567144 / 1000000 : ℝ) - 5644 / 10000) *
        ({y : Fin 3 → ℝ | (3 : ℝ) ≤ (φ - ∑ j, y j) / y 1}.indicator
          (fun y => ((∏ j, y j) * y 1)⁻¹) x))
      (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) volume := hind3.const_mul _
  have hI3 : IntegrableOn (fun x : Fin 3 → ℝ =>
      ((5644 / 10000 : ℝ) - 563 / 1000) *
        ({y : Fin 3 → ℝ | (31 / 10 : ℝ) ≤ (φ - ∑ j, y j) / y 1}.indicator
          (fun y => ((∏ j, y j) * y 1)⁻¹) x))
      (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) volume := hind31.const_mul _
  have hAB : IntegrableOn (fun x : Fin 3 → ℝ =>
      (567144 / 1000000 : ℝ) * (((∏ j, x j) * x 1)⁻¹) -
        ((567144 / 1000000 : ℝ) - 5644 / 10000) *
          ({y : Fin 3 → ℝ | (3 : ℝ) ≤ (φ - ∑ j, y j) / y 1}.indicator
            (fun y => ((∏ j, y j) * y 1)⁻¹) x))
      (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) volume := hI1.sub hI2
  have hval : (∫ x in domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)),
        ((567144 / 1000000 : ℝ) * (((∏ j, x j) * x 1)⁻¹) -
        ((567144 / 1000000 : ℝ) - 5644 / 10000) *
          ({y : Fin 3 → ℝ | (3 : ℝ) ≤ (φ - ∑ j, y j) / y 1}.indicator
            (fun y => ((∏ j, y j) * y 1)⁻¹) x) -
        ((5644 / 10000 : ℝ) - 563 / 1000) *
          ({y : Fin 3 → ℝ | (31 / 10 : ℝ) ≤ (φ - ∑ j, y j) / y 1}.indicator
            (fun y => ((∏ j, y j) * y 1)⁻¹) x)))
      = (567144 / 1000000 : ℝ) * (∫ x in domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)), ((∏ j, x j) * x 1)⁻¹)
        - ((567144 / 1000000 : ℝ) - 5644 / 10000) *
            (∫ x in (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)))
              ∩ {y : Fin 3 → ℝ | (3 : ℝ) ≤ (φ - ∑ j, y j) / y 1}, ((∏ j, x j) * x 1)⁻¹)
        - ((5644 / 10000 : ℝ) - 563 / 1000) *
            (∫ x in (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)))
              ∩ {y : Fin 3 → ℝ | (31 / 10 : ℝ) ≤ (φ - ∑ j, y j) / y 1}, ((∏ j, x j) * x 1)⁻¹) := by
    simp only [MeasureTheory.integral_sub hAB hI3, MeasureTheory.integral_sub hI1 hI2,
      MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_indicator hS3m,
      MeasureTheory.setIntegral_indicator hS31m]
    try ring
  have hcell : (∫ x in domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)), ((∏ j, x j) * x 1)⁻¹)
      ≤ (12873499195081589004557889318181 / 1586804982195595154779231452248724 : ℝ) := by
    have h := MeasureTheory.setIntegral_mono_on domain_integrable
      (cellPoly_integrable 4 (1 : Fin 3) r1j11_lo r1j11_hi)
      (Wu04I1.domain_isCompact _ _).measurableSet
      (fun x hx => reciprocal_le_cellPoly 4 (1 : Fin 3) r1j11_lo r1j11_hi
        (by intro j; fin_cases j <;> norm_num [r1j11_lo])
        (by intro j; fin_cases j <;> norm_num [r1j11_lo, r1j11_hi]) hx)
    rw [r1j11_integral] at h
    simpa only [div_eq_mul_inv, one_mul] using h
  have hr3 : (450397952307126502919888865890857348831228903275880903468639072441605472843990069453685543930262916940179798107 / 111793589499586532227823448530320386313130139681191036380948164232488993505354835791079258991145919755679353434160 : ℝ) ≤
      ∫ x in (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) ∩ {x | (3 : ℝ) ≤ (φ - ∑ j, x j) / x 1}, ((∏ j, x j) * x 1)⁻¹ := by
    simpa only [div_eq_mul_inv, one_mul] using region3_lb φ hφ
  have hr31 : (2785875455366597832626188012788485502654316538494000674972208995197230961823223448873555444041000851376947 / 1017354310997617363919688120287933980309867957614361932039018372238934726315171540404668134079921882000323000 : ℝ) ≤
      ∫ x in (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) ∩ {x | (31 / 10 : ℝ) ≤ (φ - ∑ j, x j) / x 1}, ((∏ j, x j) * x 1)⁻¹ := by
    simpa only [div_eq_mul_inv, one_mul] using region31_lb φ hφ
  have hmain : buchstabIntegral ω 1 (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)) φ
      ≤ (567144 / 1000000 : ℝ) * (12873499195081589004557889318181 / 1586804982195595154779231452248724 : ℝ)
        - ((567144 / 1000000 : ℝ) - 5644 / 10000) * (450397952307126502919888865890857348831228903275880903468639072441605472843990069453685543930262916940179798107 / 111793589499586532227823448530320386313130139681191036380948164232488993505354835791079258991145919755679353434160 : ℝ)
        - ((5644 / 10000 : ℝ) - 563 / 1000) * (2785875455366597832626188012788485502654316538494000674972208995197230961823223448873555444041000851376947 / 1017354310997617363919688120287933980309867957614361932039018372238934726315171540404668134079921882000323000 : ℝ) := by
    refine hmono.trans ?_
    rw [hval]
    have h1 := mul_le_mul_of_nonneg_left hcell (by norm_num : (0:ℝ) ≤ 567144 / 1000000)
    have h2 := mul_le_mul_of_nonneg_left hr3 (by norm_num : (0:ℝ) ≤ 567144 / 1000000 - 5644 / 10000)
    have h3 := mul_le_mul_of_nonneg_left hr31 (by norm_num : (0:ℝ) ≤ 5644 / 10000 - 563 / 1000)
    linarith
  have hnum : (567144 / 1000000 : ℝ) * (12873499195081589004557889318181 / 1586804982195595154779231452248724 : ℝ)
        - ((567144 / 1000000 : ℝ) - 5644 / 10000) * (450397952307126502919888865890857348831228903275880903468639072441605472843990069453685543930262916940179798107 / 111793589499586532227823448530320386313130139681191036380948164232488993505354835791079258991145919755679353434160 : ℝ)
        - ((5644 / 10000 : ℝ) - 563 / 1000) * (2785875455366597832626188012788485502654316538494000674972208995197230961823223448873555444041000851376947 / 1017354310997617363919688120287933980309867957614361932039018372238934726315171540404668134079921882000323000 : ℝ)
      ≤ ((2294543 / 500000000) : ℝ) := by
    norm_num
  exact hmain.trans hnum

/-! ### Exact polynomial quadrature for the low window

`low_poly` is a polynomial in `(φ, x 0 - 50/177, x 1 - 25/72, x 2 - 25/72)`.  On the
ordered domain of `Wu04Functional` every monomial has the rational moment of
`Task587.listMomentFirst`, so the integral of `low_poly` is an explicit cubic in `φ`.
Wu 2004 Lemma 5.2 page 26, derived finite certificate. -/

/-- The first reciprocal cell of the low window, expanded in the shifted variable. -/
private theorem low_cell_A (y : ℝ) :
    reciprocalUpper 4 (((50 / 177 : ℝ) + 25 / 72) / 2)
      (((25 / 72 : ℝ) - 50 / 177) / (25 / 72 + 50 / 177)) (y + 50 / 177) =
      (-5210243433824256/51202969140625 : ℝ) * y ^ 3 + (17171235422208/409623753125 : ℝ) * y ^ 2 + (-1022530438656/81924750625 : ℝ) * y + (177/50 : ℝ) := by
  norm_num [reciprocalUpper, Finset.sum_range_succ]
  ring

/-- The reciprocal fifth power cell of the low window, expanded in the shifted variable. -/
private theorem low_cell_B (y : ℝ) :
    low_recip_fifth (y + 25 / 72) = (-7559142440960/177147 : ℝ) * y ^ 7 + (29463475650560/1594323 : ℝ) * y ^ 6 + (-22383222063104/4782969 : ℝ) * y ^ 5 + (122091156275200/129140163 : ℝ) * y ^ 4 + (-192317646438400/1162261467 : ℝ) * y ^ 3 + (85944675860480/3486784401 : ℝ) * y ^ 2 + (-268602948976640/94143178827 : ℝ) * y + (104924611620966656/529555380901875 : ℝ) := by
  norm_num [low_recip_fifth]
  ring

/-- The last reciprocal cell of the low window, expanded in the shifted variable. -/
private theorem low_cell_C (y : ℝ) :
    reciprocalUpper 4 (((25 / 72 : ℝ) + 100 / 243) / 2)
      (((100 / 243 : ℝ) - 25 / 72) / (100 / 243 + 25 / 72)) (y + 25 / 72) =
      (-228509902503936/4733344140625 : ℝ) * y ^ 3 + (4349211107328/189333765625 : ℝ) * y ^ 2 + (-62673191424/7573350625 : ℝ) * y + (72/25 : ℝ) := by
  norm_num [reciprocalUpper, Finset.sum_range_succ]
  ring

/-- The three coordinates of an exponent vector. -/
private theorem lowVec0 (a b c : ℕ) : (![a, b, c] : Fin 3 → ℕ) 0 = a := by simp

private theorem lowVec1 (a b c : ℕ) : (![a, b, c] : Fin 3 → ℕ) 1 = b := by simp

private theorem lowVec2 (a b c : ℕ) : (![a, b, c] : Fin 3 → ℕ) 2 = c := by simp

/-- The shifted monomial expansion of `low_poly`, split by the power of `φ`. -/
private theorem low_poly_expansion (φ : ℝ) (x : Fin 3 → ℝ) :
    low_poly φ x =
      listEvalN [
      ((184793223597233367808649384165376/12500724887847900390625), ![6, 7, 3]),
      ((-3517154975873268831748985192448/500028995513916015625), ![6, 7, 2]),
      ((50683059900075674898618384384/20001159820556640625), ![6, 7, 1]),
      ((-2116619603996594301374038016/2400139178466796875), ![6, 7, 0]),
      ((-80030398603347279240362043899904/12500724887847900390625), ![6, 6, 3]),
      ((1523212319096630314759977172992/500028995513916015625), ![6, 6, 2]),
      ((-21949860537532773346245083136/20001159820556640625), ![6, 6, 1]),
      ((8250005956486725515582898176/21601252606201171875), ![6, 6, 0]),
      ((101331006394884437745662485856256/62503624439239501953125), ![6, 5, 3]),
      ((-1928625121713335492072794226688/2500144977569580078125), ![6, 5, 2]),
      ((27791957772437329517482082304/100005799102783203125), ![6, 5, 1]),
      ((-31337395074512077277303406592/324018789093017578125), ![6, 5, 0]),
      ((-818842143684254451474320326656/2500144977569580078125), ![6, 4, 3]),
      ((15584958496048052831558565888/100005799102783203125), ![6, 4, 2]),
      ((-224583048064089183070715904/4000231964111328125), ![6, 4, 1]),
      ((6837297666106186101721923584/349940292220458984375), ![6, 4, 0]),
      ((143315316087784081844839907328/2500144977569580078125), ![6, 3, 3]),
      ((-2727709205374491269680594944/100005799102783203125), ![6, 3, 2]),
      ((39306954056426707277053952/4000231964111328125), ![6, 3, 1]),
      ((-10770092079236088597082800128/3149462629984130859375), ![6, 3, 0]),
      ((-106743440822282829744870260736/12500724887847900390625), ![6, 2, 3]),
      ((2031639562975547685473353728/500028995513916015625), ![6, 2, 2]),
      ((-87829262888895361027407872/60003479461669921875), ![6, 2, 1]),
      ((24065188241422032850814763008/47241939449761962890625), ![6, 2, 0]),
      ((12355753409675900122640154624/12500724887847900390625), ![6, 1, 3]),
      ((-235166088558646247190167552/500028995513916015625), ![6, 1, 2]),
      ((274492849989906345960144896/1620093945465087890625), ![6, 1, 1]),
      ((-75210947794105950393224658944/1275532365143572998046875), ![6, 1, 0]),
      ((-2681410594944374539954497257472/39064765274524688720703125), ![6, 0, 3]),
      ((459315703763619712862575919104/14063315498828887939453125), ![6, 0, 2]),
      ((-536126944764630441871689121792/45565142216205596923828125), ![6, 0, 1]),
      ((146898601020714704589109369765888/35874347769662990570068359375), ![6, 0, 0]),
      ((2218435836148352195875276264046592/12500724887847900390625), ![5, 8, 3]),
      ((-42223315811465551053181698441216/500028995513916015625), ![5, 8, 2]),
      ((608448265468024186222650851328/20001159820556640625), ![5, 8, 1]),
      ((-25409940308387362019288809472/2400139178466796875), ![5, 8, 0]),
      ((554379670791700103425948152496128/12500724887847900390625), ![5, 7, 4]),
      ((-10696002076103047657332169362112512/737542768383026123046875), ![5, 7, 3]),
      ((131631530999687651469178360037376/29501710735321044921875), ![5, 7, 2]),
      ((-1787034410156327068324864196608/1180068429412841796875), ![5, 7, 1]),
      ((-2834809171071830073892929536/7200417535400390625), ![5, 7, 0]),
      ((-240091195810041837721086131699712/12500724887847900390625), ![5, 6, 4]),
      ((-27812644251163143325254657540882432/3687713841915130615234375), ![5, 6, 3]),
      ((685145097959718714022356672577536/147508553676605224609375), ![5, 6, 2]),
      ((-90997978177830114993906481364992/53103079323577880859375), ![5, 6, 1]),
      ((967301249802323980178170052608/972056367279052734375), ![5, 6, 0]),
      ((303993019184653313236987457568768/62503624439239501953125), ![5, 5, 4]),
      ((428738162905687473231772042395648/147508553676605224609375), ![5, 5, 3]),
      ((-9738168098564122843698004230144/5900342147064208984375), ![5, 5, 2]),
      ((3853923158723889550036622639104/6372369518829345703125), ![5, 5, 1]),
      ((-108988863776650561891235528704/349940292220458984375), ![5, 5, 0]),
      ((-2456526431052763354422960979968/2500144977569580078125), ![5, 4, 4]),
      ((-102273665617997142640602975830016/147508553676605224609375), ![5, 4, 3]),
      ((2265362480233772508713129607168/5900342147064208984375), ![5, 4, 2]),
      ((-24152497780294230681207990910976/172053977008392333984375), ![5, 4, 1]),
      ((24234282782435247263565479936/349940292220458984375), ![5, 4, 0]),
      ((429945948263352245534519721984/2500144977569580078125), ![5, 3, 4]),
      ((102726727548859255729607506132992/737542768383026123046875), ![5, 3, 3]),
      ((-2234171021932364336905548988416/29501710735321044921875), ![5, 3, 2]),
      ((214024763517141616581571256516608/7742428965377655029296875), ![5, 3, 1]),
      ((-1869436870529215783488603553792/141725818349285888671875), ![5, 3, 0]),
      ((-320230322466848489234610782208/12500724887847900390625), ![5, 2, 4]),
      ((-17813439862073770833549698531328/737542768383026123046875), ![5, 2, 3]),
      ((380599708815474540861869522944/29501710735321044921875), ![5, 2, 2]),
      ((-109200569573701200101005869449216/23227286896132965087890625), ![5, 2, 1]),
      ((25844411989624497103003713536/11920863225640869140625), ![5, 2, 0]),
      ((37067260229027700367920463872/12500724887847900390625), ![5, 1, 4]),
      ((7709965522400758158586274836905984/2304821151196956634521484375), ![5, 1, 3]),
      ((-4367943531491374977339595857854464/2489206843292713165283203125), ![5, 1, 2]),
      ((1251102961485273019510780914351210496/1959802331861218929290771484375), ![5, 1, 1]),
      ((-3392858774348967600646408286240768/11958115923220996856689453125), ![5, 1, 0]),
      ((-8044231784833123619863491772416/39064765274524688720703125), ![5, 0, 4]),
      ((-80077787806557897576967806386176/276578538143634796142578125), ![5, 0, 3]),
      ((133600357348829472409854177968128/896114463585376739501953125), ![5, 0, 2]),
      ((-38198818925611520423380891406958592/705528839470038814544677734375), ![5, 0, 1]),
      ((298556724411294123995391803785216/12914765197078676605224609375), ![5, 0, 0]),
      ((8844086547825659369998915756621824/12500724887847900390625), ![4, 9, 3]),
      ((-168328807751825821342571956273152/500028995513916015625), ![4, 9, 2]),
      ((2425659120714707260337779900416/20001159820556640625), ![4, 9, 1]),
      ((-101300072600988026409460957184/2400139178466796875), ![4, 9, 0]),
      ((4436871672296704391750552528093184/12500724887847900390625), ![4, 8, 4]),
      ((122742844770405822426520174184103936/737542768383026123046875), ![4, 8, 3]),
      ((-2911950136070193016505334736355328/29501710735321044921875), ![4, 8, 2]),
      ((128522214551706060622349071286272/3540205288238525390625), ![4, 8, 1]),
      ((-16003334352622312835292069888/800046392822265625), ![4, 8, 0]),
      ((554379670791700103425948152496128/12500724887847900390625), ![4, 7, 5]),
      ((-10320095346399636201746418446106624/737542768383026123046875), ![4, 7, 4]),
      ((-11028755635894355449402619121616551936/217575116672992706298828125), ![4, 7, 3]),
      ((214962976571064505628255755937251328/8703004666919708251953125), ![4, 7, 2]),
      ((-92455283886551741711446054900072448/9399245040273284912109375), ![4, 7, 1]),
      ((1061370773557390908008999944192/324018789093017578125), ![4, 7, 0]),
      ((-240091195810041837721086131699712/12500724887847900390625), ![4, 6, 5]),
      ((-79600444565404667179113144976932864/3687713841915130615234375), ![4, 6, 4]),
      ((26568383270682846377225572470226944/8703004666919708251953125), ![4, 6, 3]),
      ((-576065258179301668300099659235328/3133081680091094970703125), ![4, 6, 2]),
      ((1402697610478187490235260545794048/3383728214498382568359375), ![4, 6, 1]),
      ((179368493207376066512945152/363385557861328125), ![4, 6, 0]),
      ((303993019184653313236987457568768/62503624439239501953125), ![4, 5, 5]),
      ((1100326716137386569641034579443712/147508553676605224609375), ![4, 5, 4]),
      ((5713077926680643790459451245330432/8703004666919708251953125), ![4, 5, 3]),
      ((-6985943299167721792226162976489472/9399245040273284912109375), ![4, 5, 2]),
      ((5595528530458286021949619915718656/30453553930485443115234375), ![4, 5, 1]),
      ((-93384141048047174766357905408/349940292220458984375), ![4, 5, 0]),
      ((-2456526431052763354422960979968/2500144977569580078125), ![4, 4, 5]),
      ((-253608359366459067809740653330432/147508553676605224609375), ![4, 4, 4]),
      ((-11744401502164766742438721496285184/43515023334598541259765625), ![4, 4, 3]),
      ((288225044360519649092675231367036928/1268898080436893463134765625), ![4, 4, 2]),
      ((-89491300855928762995261644942082048/1370409926871844940185546875), ![4, 4, 1]),
      ((3218457022150152219344966254592/47241939449761962890625), ![4, 4, 0]),
      ((429945948263352245534519721984/2500144977569580078125), ![4, 3, 5]),
      ((248387229380960926410032214441984/737542768383026123046875), ![4, 3, 4]),
      ((3080569964525094121028446328979456/43515023334598541259765625), ![4, 3, 3]),
      ((-604536220934317172032555337088237568/11420082723932041168212890625), ![4, 3, 2]),
      ((200460330858932395996657136370188288/12333689341846604461669921875), ![4, 3, 1]),
      ((-6100048610750943906265355517952/425177455047857666015625), ![4, 3, 0]),
      ((-320230322466848489234610782208/12500724887847900390625), ![4, 2, 5]),
      ((-42022426159217188063464501805056/737542768383026123046875), ![4, 2, 4]),
      ((-2155984191990650162805258767321530368/135984447920620441436767578125), ![4, 2, 3]),
      ((1154799230283876999245843436408628314112/107063275536862885951995849609375), ![4, 2, 2]),
      ((-1207281450674212388218690927982098251776/346885012739435750484466552734375), ![4, 2, 1]),
      ((10551757278588832526094871552851968/3986038641073665618896484375), ![4, 2, 0]),
      ((37067260229027700367920463872/12500724887847900390625), ![4, 1, 5]),
      ((17733357578996475915270080553811968/2304821151196956634521484375), ![4, 1, 4]),
      ((428675904450089903604494693834948608/146863203754270076751708984375), ![4, 1, 3]),
      ((-210973387157977472279989249088224755712/115628337579811916828155517578125), ![4, 1, 2]),
      ((76512411206118808658476883364536123392/124878604586196870174407958984375), ![4, 1, 1]),
      ((-346337428784117068500512777961472/860984346471911773681640625), ![4, 1, 0]),
      ((-8044231784833123619863491772416/39064765274524688720703125), ![4, 0, 5]),
      ((-179434421233248265804626974998528/276578538143634796142578125), ![4, 0, 4]),
      ((-18777941400611128427871797008924672/52870753351537227630615234375), ![4, 0, 3]),
      ((8556196673071539977069592540734291968/41626201528732290058135986328125), ![4, 0, 2]),
      ((-640099938266761739988617356795445248/8991259530206174652557373046875), ![4, 0, 1]),
      ((187270343670084823329350679937024/4649315470948323577880859375), ![4, 0, 0]),
      ((10227318659097062473880765812703232/12500724887847900390625), ![3, 10, 3]),
      ((-194655756371703349554314987175936/500028995513916015625), ![3, 10, 2]),
      ((2805036862963943413038698201088/20001159820556640625), ![3, 10, 1]),
      ((-117143598389443851101470195712/2400139178466796875), ![3, 10, 0]),
      ((8844086547825659369998915756621824/12500724887847900390625), ![3, 9, 4]),
      ((232564842722027048269656094301749248/737542768383026123046875), ![3, 9, 3]),
      ((-5574130093124250713711723207983104/29501710735321044921875), ![3, 9, 2]),
      ((246229059058394059356391337885696/3540205288238525390625), ![3, 9, 1]),
      ((-31116660173158544529617321984/800046392822265625), ![3, 9, 0]),
      ((2218435836148352195875276264046592/12500724887847900390625), ![3, 8, 5]),
      ((131101920130378394357994659078209536/737542768383026123046875), ![3, 8, 4]),
      ((-8149471193444026607004042430091624448/217575116672992706298828125), ![3, 8, 3]),
      ((190395201018998948496586670040154112/26109014000759124755859375), ![3, 8, 2]),
      ((-55370309363492641932532869301796864/9399245040273284912109375), ![3, 8, 1]),
      ((-1099527222947207534118220857344/324018789093017578125), ![3, 8, 0]),
      ((184793223597233367808649384165376/12500724887847900390625), ![3, 7, 6]),
      ((-9303398822142415538815341441318912/737542768383026123046875), ![3, 7, 5]),
      ((-11166086342910401849020356712187559936/217575116672992706298828125), ![3, 7, 4]),
      ((-1549282883653164836846974467177447424/308086365208957672119140625), ![3, 7, 3]),
      ((109987342147555257960694381394526208/22182218295044952392578125), ![3, 7, 2]),
      ((-2850736177297858809981688510152704/1597119717243236572265625), ![3, 7, 1]),
      ((1883795225754418458126205321216/1049820876661376953125), ![3, 7, 0]),
      ((-80030398603347279240362043899904/12500724887847900390625), ![3, 6, 6]),
      ((-30828192963969310097042990727954432/3687713841915130615234375), ![3, 6, 5]),
      ((4252922784956916408776888521064448/1740600933383941650390625), ![3, 6, 4]),
      ((24766574416432029931093212867086778368/13863886434403095245361328125), ![3, 6, 3]),
      ((-4064876106121843316904244741224267776/4990999116385114288330078125), ![3, 6, 2]),
      ((960512476079287638972191875763535872/1796759681898641143798828125), ![3, 6, 1]),
      ((-1387758512714229122573258457088/9448387889952392578125), ![3, 6, 0]),
      ((101331006394884437745662485856256/62503624439239501953125), ![3, 5, 6]),
      ((459283414833363543457573594202112/147508553676605224609375), ![3, 5, 5]),
      ((7610118535451815929272412753887232/8703004666919708251953125), ![3, 5, 4]),
      ((-76415309660507482512770943240160411648/207958296516046428680419921875), ![3, 5, 3]),
      ((17851861606390613126419686259014238208/224594960237330142974853515625), ![3, 5, 2]),
      ((-8651331595320322325961998471241138176/80854185685438851470947265625), ![3, 5, 1]),
      ((-1916984068962185941335704338432/141725818349285888671875), ![3, 5, 0]),
      ((-818842143684254451474320326656/2500144977569580078125), ![3, 4, 6]),
      ((-108444466752243195991476840431616/147508553676605224609375), ![3, 4, 5]),
      ((-13955638877172451516320030532829184/43515023334598541259765625), ![3, 4, 4]),
      ((414585286510680340702985106996083032064/5614874005933253574371337890625), ![3, 4, 3]),
      ((-15150749482612815727979603102739202048/2021354642135971286773681640625), ![3, 4, 2]),
      ((14848313016271396279045724806007750656/727687671168949663238525390625), ![3, 4, 1]),
      ((27527052853656961537249195851776/3826597095430718994140625), ![3, 4, 0]),
      ((143315316087784081844839907328/2500144977569580078125), ![3, 3, 6]),
      ((108126854556796593175664359636992/737542768383026123046875), ![3, 3, 5]),
      ((3517420824717233514262822761005056/43515023334598541259765625), ![3, 3, 4]),
      ((-2150904830295298008947047031035967913852928/157918331416872756779193878173828125), ![3, 3, 3]),
      ((11880844612096115323185995404039155613696/56850599310074192440509796142578125), ![3, 3, 2]),
      ((-71419658123620094297198736775286213312512/20466215751626709278583526611328125), ![3, 3, 1]),
      ((-212817728695707640743762945987837952/107623043308988971710205078125), ![3, 3, 0]),
      ((-106743440822282829744870260736/12500724887847900390625), ![3, 2, 6]),
      ((-18617859310657332281987121020928/737542768383026123046875), ![3, 2, 5]),
      ((-7166726817553230865363418506124591104/407953343761861324310302734375), ![3, 2, 4]),
      ((35998808527347470132348056320482408923136/18950199770024730813503265380859375), ![3, 2, 3]),
      ((7138053305766378365144786989048360075264/20466215751626709278583526611328125), ![3, 2, 2]),
      ((3250226341496385440182965868676164616192/7367837670585615340290069580078125), ![3, 2, 1]),
      ((6074060665112387308229794982494208/12914765197078676605224609375), ![3, 2, 0]),
      ((12355753409675900122640154624/12500724887847900390625), ![3, 1, 6]),
      ((8000943832990637172212622356905984/2304821151196956634521484375), ![3, 1, 5]),
      ((1388843602233762099002853985418739712/440589611262810230255126953125), ![3, 1, 4]),
      ((-1548414668140340032048095710102807379968/20466215751626709278583526611328125), ![3, 1, 3]),
      ((-1273595828615553823511442417737315385344/7367837670585615340290069580078125), ![3, 1, 2]),
      ((-32480551125459771998520069922589507584/2652421561410821522504425048828125), ![3, 1, 1]),
      ((-1347429373274185851844515230511104/13947946412844970733642578125), ![3, 1, 0]),
      ((-2681410594944374539954497257472/39064765274524688720703125), ![3, 0, 6]),
      ((-49501586210450852879896735121408/165947122886180877685546875), ![3, 0, 5]),
      ((-11896785591277303592378928648421376/31722452010922336578369140625), ![3, 0, 4]),
      ((-69627942285384681104390038194914066432/1473567534117123068058013916015625), ![3, 0, 3]),
      ((121523252346392887080812837206640164864/2652421561410821522504425048828125), ![3, 0, 2]),
      ((-2002429007829198866892160017270317056/190974352421579149620318603515625), ![3, 0, 1]),
      ((14521748051671241493007552137088/1004252141724837892822265625), ![3, 0, 0]),
      ((-1988645294824428814365704463581184/5900342147064208984375), ![2, 10, 3]),
      ((37849730405608984635561247506432/236013685882568359375), ![2, 10, 2]),
      ((-545423834465211219201969094656/9440547435302734375), ![2, 10, 1]),
      ((3474598257314012532670726144/172810020849609375), ![2, 10, 0]),
      ((-1719683495410544877499789174898688/5900342147064208984375), ![2, 9, 4]),
      ((-56809185829457765417926500450041856/348120186676788330078125), ![2, 9, 3]),
      ((1304416774792345989755176891711488/13924807467071533203125), ![2, 9, 2]),
      ((-516714861568099234424957601579008/15038792064437255859375), ![2, 9, 1]),
      ((28008253665417920722235293696/1555290187646484375), ![2, 9, 0]),
      ((-431362523695512926975748162453504/5900342147064208984375), ![2, 8, 5]),
      ((-31305591497973917070567948379226112/348120186676788330078125), ![2, 8, 4]),
      ((714111132916217712189322138144997376/102695455069652557373046875), ![2, 8, 3]),
      ((216004191504375359638917239384571904/110911091475224761962890625), ![2, 8, 2]),
      ((24272548594362299343280494516109312/39927992931080914306640625), ![2, 8, 1]),
      ((499223934597924957649740234752/209964175332275390625), ![2, 8, 0]),
      ((-35932015699462043740570713587712/5900342147064208984375), ![2, 7, 6]),
      ((1082600713515997667940800799965184/348120186676788330078125), ![2, 7, 5]),
      ((2222209025163912974654254797482360832/102695455069652557373046875), ![2, 7, 4]),
      ((142677310842127450533631310928038330368/32718771985191304779052734375), ![2, 7, 3]),
      ((-37106371127409903591637152145841586176/11778757914668869720458984375), ![2, 7, 2]),
      ((4995783709334881219180603023999107072/4240352849280793099365234375), ![2, 7, 1]),
      ((-333730012159459876363506286592/377935515598095703125), ![2, 7, 0]),
      ((15561466395095304296737064091648/5900342147064208984375), ![2, 6, 6]),
      ((7567306278043906344795856944758784/1740600933383941650390625), ![2, 6, 5]),
      ((1622449862659295079241208159010816/20539091013930511474609375), ![2, 6, 4]),
      ((-46390013375795342843027050066098520064/58893789573344348602294921875), ![2, 6, 3]),
      ((6288551978287718924749527953595957248/21201764246403965496826171875), ![2, 6, 2]),
      ((-565955793838806284907574499792125952/2544211709568475859619140625), ![2, 6, 1]),
      ((20283786332698587276158959616/680283928076572265625), ![2, 6, 0]),
      ((-19703251243449751783878816694272/29501710735321044921875), ![2, 5, 6]),
      ((-526188836289063230142480396582912/348120186676788330078125), ![2, 5, 5]),
      ((-2994240558519681350176047139651584/4107818202786102294921875), ![2, 5, 4]),
      ((82682013352292834478014376639761219584/883406843600165229034423828125), ![2, 5, 3]),
      ((15262803063878888219607996625045159936/954079391088178447357177734375), ![2, 5, 2]),
      ((10453712295439393305645571163929182208/343468580791744241048583984375), ![2, 5, 1]),
      ((619459726932841029176972541952/30612776763445751953125), ![2, 5, 0]),
      ((159219305716382810008895619072/1180068429412841796875), ![2, 4, 6]),
      ((24305165561185770957624733335552/69624037335357666015625), ![2, 4, 5]),
      ((4448581163705935096534155246174208/20539091013930511474609375), ![2, 4, 4]),
      ((-283814908546319899484192890439988150272/23851984777204461183929443359375), ![2, 4, 3]),
      ((-90725150049875406420711319399401783296/8586714519793606026214599609375), ![2, 4, 2]),
      ((-13160302669439883081140106582229516288/3091217227125698169437255859375), ![2, 4, 1]),
      ((-1823275418825075146311726006272/275514990871011767578125), ![2, 4, 0]),
      ((-27866867017069127025385537536/1180068429412841796875), ![2, 3, 6]),
      ((-23841417565807304506179745480704/348120186676788330078125), ![2, 3, 5]),
      ((-9200367178416514563202744915591168/184851819125374603271484375), ![2, 3, 4]),
      ((802447646099500647140095896389305577242624/670837071858875470798015594482421875), ![2, 3, 3]),
      ((713592263620755289372221064586620181676032/241501345869195169487285614013671875), ![2, 3, 2]),
      ((13717287922838712765083775711296861765632/28980161504303420338474273681640625), ![2, 3, 1]),
      ((12182047038938088554147907712385024/7748859118247205963134765625), ![2, 3, 0]),
      ((20755669048777216894835884032/5900342147064208984375), ![2, 2, 6]),
      ((4039731221161006810063486058496/348120186676788330078125), ![2, 2, 5]),
      ((17349231935372924826739233762870034432/1732985804300386905670166015625), ![2, 2, 4]),
      ((55249403181188439275402779126352033349632/402502243115325282478809356689453125), ![2, 2, 3]),
      ((-321261935902973188642803112160342910697472/434702422564551305077114105224609375), ![2, 2, 2]),
      ((2170818366328260883438254571881447030784/156492872123238469827761077880859375), ![2, 2, 1]),
      ((-4621304141404985840022389309210624/13947946412844970733642578125), ![2, 2, 0]),
      ((-2402507607436980579402252288/5900342147064208984375), ![2, 1, 6]),
      ((-15367642186822540044585520932585472/9790880250284671783447265625), ![2, 1, 5]),
      ((-15641199080163312614912895337153691648/9358123343222089290618896484375), ![2, 1, 4]),
      ((-55770218978218415241217185958207081938944/434702422564551305077114105224609375), ![2, 1, 3]),
      ((26319176891181255828645579860653352255488/156492872123238469827761077880859375), ![2, 1, 2]),
      ((-1566895623663471460649804686769470253056/56337433964365849137993988037109375), ![2, 1, 1]),
      ((303033474054326306595934240895968/5021260708624189464111328125), ![2, 1, 0]),
      ((521385393461406160546707800064/18438569209575653076171875), ![2, 0, 6]),
      ((2336445785452471664082740811137024/17623584450512409210205078125), ![2, 0, 5]),
      ((625847697455885249647399113350709248/3368924403559952144622802734375), ![2, 0, 4]),
      ((5934451092242837237420231241812991377408/156492872123238469827761077880859375), ![2, 0, 3]),
      ((-1657283809574362709744307743930887172096/56337433964365849137993988037109375), ![2, 0, 2]),
      ((32388319984384366606587553380081867904/4056295245434341137935567138671875), ![2, 0, 1]),
      ((-14420726498267847436008346515764/1807653855104708207080078125), ![2, 0, 0]),
      ((6986892174226899450472363450171392/69624037335357666015625), ![1, 10, 3]),
      ((-132980972451849423697262061551616/2784961493414306640625), ![1, 10, 2]),
      ((1916288204125541203178346774528/111398459736572265625), ![1, 10, 1]),
      ((-206908960994713064710340608/34562004169921875), ![1, 10, 0]),
      ((6041923709321869725858634288594944/69624037335357666015625), ![1, 9, 4]),
      ((204626999898711870019279812808409088/4107818202786102294921875), ![1, 9, 3]),
      ((-4678740539611459304566586735591424/164312728111444091796875), ![1, 9, 2]),
      ((1852700493328813784572876118032384/177457746360359619140625), ![1, 9, 1]),
      ((-45646331750501313164213223424/8398567013291015625), ![1, 9, 0]),
      ((1515546009590931578258543767191552/69624037335357666015625), ![1, 8, 5]),
      ((112514287904456748647025764588322816/4107818202786102294921875), ![1, 8, 4]),
      ((-4233736829870680884547604534356082688/1211806369821900177001953125), ![1, 8, 3]),
      ((83194801923556749277525564664578048/1308750879407652191162109375), ![1, 8, 2]),
      ((-5234903926494154044716699679522291712/12721058547842379298095703125), ![1, 8, 1]),
      ((-242059816344281366421020082176/377935515598095703125), ![1, 8, 0]),
      ((126243287301234948320665855328256/69624037335357666015625), ![1, 7, 6]),
      ((-3488051330433060113984289371062272/4107818202786102294921875), ![1, 7, 5]),
      ((-8355176468703791441644469749196783616/1211806369821900177001953125), ![1, 7, 4]),
      ((-101013612995672018096544592937774743552/77216301885051479278564453125), ![1, 7, 3]),
      ((241968095065160344980566765562742439936/250180818107566792862548828125), ![1, 7, 2]),
      ((-98304783232365902956188975846366642176/270195283556172136291552734375), ![1, 7, 1]),
      ((2216202195996835853917975740416/8027350351303552734375), ![1, 7, 0]),
      ((-54673544879196448578268167143424/69624037335357666015625), ![1, 6, 6]),
      ((-27270213684088791144460626104942592/20539091013930511474609375), ![1, 6, 5]),
      ((6026457621151860156455639083646976/48472254792876007080078125), ![1, 6, 4]),
      ((235833700665616610779420304752689283072/694946716965463313507080078125), ![1, 6, 3]),
      ((-329140751067993727839934671234831220736/2251627362968101135762939453125), ![1, 6, 2]),
      ((214168791830111556243789013170547326976/2431757552005549226623974609375), ![1, 6, 1]),
      ((-1388486538043623047683429629952/72246153161731974609375), ![1, 6, 0]),
      ((69225262181227476133538521153536/348120186676788330078125), ![1, 5, 6]),
      ((75332575053714291221725527932928/164312728111444091796875), ![1, 5, 5]),
      ((8872519314422619351526243137748992/48472254792876007080078125), ![1, 5, 4]),
      ((-641593874569434856607513682545047764992/10424200754481949702606201171875), ![1, 5, 3]),
      ((442316281174931057101320271235116957696/33774410444521517036444091796875), ![1, 5, 2]),
      ((-1722411994680054485919988425279152324608/109429089840249715198078857421875), ![1, 5, 1]),
      ((-10008669445563069384483611869184/3251076892277938857421875), ![1, 5, 0]),
      ((-559399971423184247665182375936/13924807467071533203125), ![1, 4, 6]),
      ((-86791838287003131465655067344896/821563640557220458984375), ![1, 4, 5]),
      ((-14054668853741087460863598976303104/242361273964380035400390625), ![1, 4, 4]),
      ((3133499224468525607805286103756786630656/281453420371012641970367431640625), ![1, 4, 3]),
      ((-744010274714272129197359958282551164928/911909082002080959983990478515625), ![1, 4, 2]),
      ((2701837185607999827597526711741655810048/984861808562247436782709716796875), ![1, 4, 1]),
      ((39169831543328610470980159995904/29259692030501449716796875), ![1, 4, 0]),
      ((97907251528720548968653651968/13924807467071533203125), ![1, 3, 6]),
      ((84987882169441188088164963581952/4107818202786102294921875), ![1, 3, 5]),
      ((93393034696770388316576592953344/6795175905543365478515625), ![1, 3, 4]),
      ((-14381549580567234682485022093116251530330112/7915877447934730555416584014892578125), ![1, 3, 3]),
      ((-3255143059502600657957479013542064757407744/25647442931308526999549732208251953125), ![1, 3, 2]),
      ((-11648000478720079814043070239984876813418496/27699238365813209159513710784912109375), ![1, 3, 1]),
      ((-289183404100255075988348940023031808/822928838357853273284912109375), ![1, 3, 0]),
      ((-72922819381194954001052860416/69624037335357666015625), ![1, 2, 6]),
      ((-14375436400429805546014683168768/4107818202786102294921875), ![1, 2, 5]),
      ((-19306837966457747174661862844763471872/6816410830248188495635986328125), ![1, 2, 4]),
      ((190313719924657150520623342511359532793856/949905293752167666649990081787109375), ![1, 2, 3]),
      ((299450110075167442579166018969210743693312/3077693151757023239945967864990234375), ![1, 2, 2]),
      ((411944388765941348212168297496886061249024/9971725811692755297424935882568359375), ![1, 2, 1]),
      ((4751563418323952024086867249520344/59250876361765435676513671875), ![1, 2, 0]),
      ((8440953067200463017810591744/69624037335357666015625), ![1, 1, 6]),
      ((54585959856080857369351865432539136/115532386953359127044677734375), ![1, 1, 5]),
      ((710231244687433526388061487461040128/1472344739333608715057373046875), ![1, 1, 4]),
      ((7032861225323941067651594202804430880768/1025897717252341079981989288330078125), ![1, 1, 3]),
      ((-114153367028336942402276875984127272105984/3323908603897585099141645294189453125), ![1, 1, 2]),
      ((8889204400029568330077012277474862753728/3589821292209391907072976917724609375), ![1, 1, 1]),
      ((-1672557769385192833093691010880618/106651577451177784217724609375), ![1, 1, 0]),
      ((-1831831717205922537277942136832/217575116672992706298828125), ![1, 0, 6]),
      ((-1656605499941125437906056832352256/41591659303209285736083984375), ![1, 0, 5]),
      ((-28860942280351756867820054765043712/530044106160099137420654296875), ![1, 0, 4]),
      ((-3259808570727473503909388345685198500864/369323178210842788793516143798828125), ![1, 0, 3]),
      ((9022689382666911650255244686457659746816/1196607097403130635690992305908203125), ![1, 0, 2]),
      ((-2493291092995602659798998011885674182256/1292335665195381086546271690380859375), ![1, 0, 1]),
      ((225755942457993616452826583755829/102385514353130672849015625000), ![1, 0, 0]),
      ((-35678211727053594650738688/1253533935546875), ![0, 10, 3]),
      ((679060614146596194484224/50141357421875), ![0, 10, 2]),
      ((-9785428853338713096192/2005654296875), ![0, 10, 1]),
      ((4351636384067354624/2562890625), ![0, 10, 0]),
      ((-30852778025552252938223616/1253533935546875), ![0, 9, 4]),
      ((-1561201152787019419858501632/73958502197265625), ![0, 9, 3]),
      ((33718139765430912219611136/2958340087890625), ![0, 9, 2]),
      ((-3227997105487885516530515968/776386772666015625), ![0, 9, 1]),
      ((45161893732271783936/23066015625), ![0, 9, 0]),
      ((-7739059092930616967036928/1253533935546875), ![0, 8, 5]),
      ((-833556009280415832289050624/73958502197265625), ![0, 8, 4]),
      ((-29945212382322000889085165568/21817758148193359375), ![0, 8, 3]),
      ((7438557451606917224997589090304/5725852448411865234375), ![0, 8, 2]),
      ((-752672302129364288160019775488/2061306881428271484375), ![0, 8, 1]),
      ((25846859362066629656576/61240271484375), ![0, 8, 0]),
      ((-644654965489158989021184/1253533935546875), ![0, 7, 6]),
      ((-14550992881645306817544192/73958502197265625), ![0, 7, 5]),
      ((41744574604375499828807860224/21817758148193359375), ![0, 7, 4]),
      ((12476134811779725349593454477312/13513011778252001953125), ![0, 7, 3]),
      ((-12961847908244488451517627498496/24323421200853603515625), ![0, 7, 2]),
      ((1797040055003393097431747919872/8756431632307297265625), ![0, 7, 1]),
      ((-15697667706793100312576/144527040703125), ![0, 7, 0]),
      ((279187693387350420750336/1253533935546875), ![0, 6, 6]),
      ((209331965801073328665919488/369792510986328125), ![0, 6, 5]),
      ((26787394163935476992442368/104725239111328125), ![0, 6, 4]),
      ((-281975722192017693448339606994944/3040427650106700439453125), ![0, 6, 3]),
      ((25152626830820252738927573598208/1094553954038412158203125), ![0, 6, 2]),
      ((-8509091848743472270110648958976/394039423453828376953125), ![0, 6, 1]),
      ((-42631593756621164904448/11706690296953125), ![0, 6, 0]),
      ((-353495302256602701103104/6267669677734375), ![0, 5, 6]),
      ((-2633247614399996995043328/14791700439453125), ![0, 5, 5]),
      ((-1141136169937198700394708992/7854392933349609375), ![0, 5, 4]),
      ((-72403520083735735926178359279616/45606414751600506591796875), ![0, 5, 3]),
      ((526336168536874546263534533083136/49254927931728547119140625), ![0, 5, 2]),
      ((1133827524094475520195711991808/17731774055422276962890625), ![0, 5, 1]),
      ((2537649730228532645494784/526801063362890625), ![0, 5, 0]),
      ((2856547678546720456704/250706787109375), ![0, 4, 6]),
      ((1759802070229264768172032/44375101318359375), ![0, 4, 5]),
      ((39662520205935314327734059008/1060343046002197265625), ![0, 4, 4]),
      ((3048487294847316219700592286629888/1231373198293213677978515625), ![0, 4, 3]),
      ((-1614832395431741469647273948348416/443294351385556924072265625), ![0, 4, 2]),
      ((73875522213694524703719463780352/159585966498800492666015625), ![0, 4, 1]),
      ((-2121625873875830800365568/1580403190088671875), ![0, 4, 0]),
      ((-499958431094881124352/250706787109375), ![0, 3, 6]),
      ((-15105940285557990024544256/1996879559326171875), ![0, 3, 5]),
      ((-75582156013297413374867406848/9543087414019775390625), ![0, 3, 4]),
      ((-26874359325241956103302001503377637376/34632371201996634693145751953125), ![0, 3, 3]),
      ((10956631227007144849436859209937836032/12467653632718788489532470703125), ![0, 3, 2]),
      ((-709269244422838161626047696652223104/4488355307778763856231689453125), ![0, 3, 1]),
      ((39528319823742149379631241258/133346519163731689453125), ![0, 3, 0]),
      ((372376691200883687424/1253533935546875), ![0, 2, 6]),
      ((7460201462342661714214912/5990638677978515625), ![0, 2, 5]),
      ((131483907435573758636065170194432/89466444506435394287109375), ![0, 2, 4]),
      ((838454007690270467338958608600143872/4155884544239596163177490234375), ![0, 2, 3]),
      ((-845370526695935235749064457731030272/4488355307778763856231689453125), ![0, 2, 2]),
      ((68531580579378518898479438793196984/1615807910800354988243408203125), ![0, 2, 1]),
      ((-11120464548821770071842232269/192018987595773632812500), ![0, 2, 0]),
      ((-387929701618332729344/11281805419921875), ![0, 1, 6]),
      ((-82522449000975408849331945472/505460138454437255859375), ![0, 1, 5]),
      ((-21719475426778688064765756686336/96623760066950225830078125), ![0, 1, 4]),
      ((-40216436050732074193897929799580416/897671061555752771246337890625), ![0, 1, 3]),
      ((11341215175529761655939393457874304/323161582160070997648681640625), ![0, 1, 2]),
      ((-5480266467498698110640246620170524/581690847888127795767626953125), ![0, 1, 1]),
      ((5307628705810247975758974871/553014684275828062500000), ![0, 1, 0]),
      ((757686641818682222706688/317300777435302734375), ![0, 0, 6]),
      ((485069212600012353627455488/36393129968719482421875), ![0, 0, 5]),
      ((788971500178898944194969893888/34784553624102081298828125), ![0, 0, 4]),
      ((11660535175863004738993694296799456/1615807910800354988243408203125), ![0, 0, 3]),
      ((-2785072944474543031234772792851424/581690847888127795767626953125), ![0, 0, 2]),
      ((823769564928597084819109132573009/558423213972602683936921875000), ![0, 0, 1]),
      ((-1781699101931900239887678407/1592682290714384820000000), ![0, 0, 0])] (fun j => x j - (r1j11_lo j : ℝ)) +
      φ * listEvalN [
      ((-554379670791700103425948152496128/12500724887847900390625), ![5, 7, 3]),
      ((10551464927619806495246955577344/500028995513916015625), ![5, 7, 2]),
      ((-152049179700227024695855153152/20001159820556640625), ![5, 7, 1]),
      ((2116619603996594301374038016/800046392822265625), ![5, 7, 0]),
      ((240091195810041837721086131699712/12500724887847900390625), ![5, 6, 3]),
      ((-4569636957289890944279931518976/500028995513916015625), ![5, 6, 2]),
      ((65849581612598320038735249408/20001159820556640625), ![5, 6, 1]),
      ((-8250005956486725515582898176/7200417535400390625), ![5, 6, 0]),
      ((-303993019184653313236987457568768/62503624439239501953125), ![5, 5, 3]),
      ((5785875365140006476218382680064/2500144977569580078125), ![5, 5, 2]),
      ((-83375873317311988552446246912/100005799102783203125), ![5, 5, 1]),
      ((31337395074512077277303406592/108006263031005859375), ![5, 5, 0]),
      ((2456526431052763354422960979968/2500144977569580078125), ![5, 4, 3]),
      ((-46754875488144158494675697664/100005799102783203125), ![5, 4, 2]),
      ((673749144192267549212147712/4000231964111328125), ![5, 4, 1]),
      ((-6837297666106186101721923584/116646764073486328125), ![5, 4, 0]),
      ((-429945948263352245534519721984/2500144977569580078125), ![5, 3, 3]),
      ((8183127616123473809041784832/100005799102783203125), ![5, 3, 2]),
      ((-117920862169280121831161856/4000231964111328125), ![5, 3, 1]),
      ((10770092079236088597082800128/1049820876661376953125), ![5, 3, 0]),
      ((320230322466848489234610782208/12500724887847900390625), ![5, 2, 3]),
      ((-6094918688926643056420061184/500028995513916015625), ![5, 2, 2]),
      ((87829262888895361027407872/20001159820556640625), ![5, 2, 1]),
      ((-24065188241422032850814763008/15747313149920654296875), ![5, 2, 0]),
      ((-37067260229027700367920463872/12500724887847900390625), ![5, 1, 3]),
      ((705498265675938741570502656/500028995513916015625), ![5, 1, 2]),
      ((-274492849989906345960144896/540031315155029296875), ![5, 1, 1]),
      ((75210947794105950393224658944/425177455047857666015625), ![5, 1, 0]),
      ((8044231784833123619863491772416/39064765274524688720703125), ![5, 0, 3]),
      ((-459315703763619712862575919104/4687771832942962646484375), ![5, 0, 2]),
      ((536126944764630441871689121792/15188380738735198974609375), ![5, 0, 1]),
      ((-146898601020714704589109369765888/11958115923220996856689453125), ![5, 0, 0]),
      ((-4436871672296704391750552528093184/12500724887847900390625), ![4, 8, 3]),
      ((84446631622931102106363396882432/500028995513916015625), ![4, 8, 2]),
      ((-1216896530936048372445301702656/20001159820556640625), ![4, 8, 1]),
      ((50819880616774724038577618944/2400139178466796875), ![4, 8, 0]),
      ((-1108759341583400206851896304992256/12500724887847900390625), ![4, 7, 4]),
      ((25883506114638850782235677922689024/737542768383026123046875), ![4, 7, 3]),
      ((-348749467662961698154477887946752/29501710735321044921875), ![4, 7, 2]),
      ((4805948748439493457102258569216/1180068429412841796875), ![4, 7, 1]),
      ((9161218782799539707330953216/21601252606201171875), ![4, 7, 0]),
      ((480182391620083675442172263399424/12500724887847900390625), ![4, 6, 4]),
      ((45899372005391721465048650024484864/3687713841915130615234375), ![4, 6, 3]),
      ((-1185177587695888605070410563715072/147508553676605224609375), ![4, 6, 2]),
      ((157988296392733759140357403049984/53103079323577880859375), ![4, 6, 1]),
      ((-1781662770538421586921275785216/972056367279052734375), ![4, 6, 0]),
      ((-607986038369306626473974915137536/62503624439239501953125), ![4, 5, 4]),
      ((-758960069594126187544150001319936/147508553676605224609375), ![4, 5, 3]),
      ((17601283995462502847880791851008/5900342147064208984375), ![4, 5, 2]),
      ((-6978307425921299200239340617728/6372369518829345703125), ![4, 5, 1]),
      ((204035242456590241942992846848/349940292220458984375), ![4, 5, 0]),
      ((4913052862105526708845921959936/2500144977569580078125), ![4, 4, 4]),
      ((184644918021446434030093999276032/147508553676605224609375), ![4, 4, 3]),
      ((-4151923885910821511103655182336/5900342147064208984375), ![4, 4, 2]),
      ((44325664677702881149881734397952/172053977008392333984375), ![4, 4, 1]),
      ((-410866939838737362443302862848/3149462629984130859375), ![4, 4, 0]),
      ((-859891896526704491069039443968/2500144977569580078125), ![4, 3, 4]),
      ((-188036663212050307068349051305984/737542768383026123046875), ![4, 3, 3]),
      ((4136849605711578693120747896832/29501710735321044921875), ![4, 3, 2]),
      ((-396708372885854250782704025993216/7742428965377655029296875), ![4, 3, 1]),
      ((3539216313742084585569422147584/141725818349285888671875), ![4, 3, 0]),
      ((640460644933696978469221564416/12500724887847900390625), ![4, 2, 4]),
      ((33032421093050389555244911558656/737542768383026123046875), ![4, 2, 3]),
      ((-711819289364182297701817253888/29501710735321044921875), ![4, 2, 2]),
      ((204395116381088868098172289810432/23227286896132965087890625), ![4, 2, 1]),
      ((-5263029932162130362104706760704/1275532365143572998046875), ![4, 2, 0]),
      ((-74134520458055400735840927744/12500724887847900390625), ![4, 1, 4]),
      ((-14481451510646445778343544873811968/2304821151196956634521484375), ![4, 1, 3]),
      ((8253612857930838705558730915708928/2489206843292713165283203125), ![4, 1, 2]),
      ((-2365415198996083921498649777502420992/1959802331861218929290771484375), ![4, 1, 1]),
      ((19485733428405210442410340917444608/35874347769662990570068359375), ![4, 1, 0]),
      ((16088463569666247239726983544832/39064765274524688720703125), ![4, 0, 4]),
      ((152334794711194702745734995771392/276578538143634796142578125), ![4, 0, 3]),
      ((-255143677473863927357065738059776/896114463585376739501953125), ![4, 0, 2]),
      ((72977818102305654415672745828286464/705528839470038814544677734375), ![4, 0, 1]),
      ((-575327639349177168920364845105152/12914765197078676605224609375), ![4, 0, 0]),
      ((-8844086547825659369998915756621824/12500724887847900390625), ![3, 9, 3]),
      ((168328807751825821342571956273152/500028995513916015625), ![3, 9, 2]),
      ((-2425659120714707260337779900416/20001159820556640625), ![3, 9, 1]),
      ((101300072600988026409460957184/2400139178466796875), ![3, 9, 0]),
      ((-4436871672296704391750552528093184/12500724887847900390625), ![3, 8, 4]),
      ((-68822529308466706554551653877415936/737542768383026123046875), ![3, 8, 3]),
      ((1885688987874849761740501788131328/29501710735321044921875), ![3, 8, 2]),
      ((-84156195194662630376947446710272/3540205288238525390625), ![3, 8, 1]),
      ((337879443750298456015268478976/21601252606201171875), ![3, 8, 0]),
      ((-554379670791700103425948152496128/12500724887847900390625), ![3, 7, 5]),
      ((23794601233697902604460436041498624/737542768383026123046875), ![3, 7, 4]),
      ((9485715979225316791003912193427111936/217575116672992706298828125), ![3, 7, 3]),
      ((-194337695681628032588678214428131328/8703004666919708251953125), ![3, 7, 2]),
      ((84790777752935518806531071906152448/9399245040273284912109375), ![3, 7, 1]),
      ((-3276955483864169042729632792576/972056367279052734375), ![3, 7, 0]),
      ((240091195810041837721086131699712/12500724887847900390625), ![3, 6, 5]),
      ((50422695074600971622731149805092864/3687713841915130615234375), ![3, 6, 4]),
      ((-49395820000423173062520649877028864/8703004666919708251953125), ![3, 6, 3]),
      ((5849476251483970629294108094496768/3133081680091094970703125), ![3, 6, 2]),
      ((-3510633528544075406003901288153088/3383728214498382568359375), ![3, 6, 1]),
      ((-39381111516820121493119696896/349940292220458984375), ![3, 6, 0]),
      ((-303993019184653313236987457568768/62503624439239501953125), ![3, 5, 5]),
      ((-804777947485640292882852329029632/147508553676605224609375), ![3, 5, 4]),
      ((3640870540162682489871132700704768/8703004666919708251953125), ![3, 5, 3]),
      ((1143472130409522866048684913590272/9399245040273284912109375), ![3, 5, 2]),
      ((1352005429269516592540484259282944/30453553930485443115234375), ![3, 5, 1]),
      ((459397200168299347252946665472/3149462629984130859375), ![3, 5, 0]),
      ((2456526431052763354422960979968/2500144977569580078125), ![3, 4, 5]),
      ((193901119722815514056404796178432/147508553676605224609375), ![3, 4, 4]),
      ((392863965437880838227977708765184/43515023334598541259765625), ![3, 4, 3]),
      ((-102479145700153401737818238435196928/1268898080436893463134765625), ![3, 4, 2]),
      ((16058024200056547325201225296642048/1370409926871844940185546875), ![3, 4, 1]),
      ((-5821410364572628795737585483776/141725818349285888671875), ![3, 4, 0]),
      ((-429945948263352245534519721984/2500144977569580078125), ![3, 3, 5]),
      ((-196136853723956313237434331561984/737542768383026123046875), ![3, 3, 4]),
      ((-772335300323721785265468217491456/43515023334598541259765625), ![3, 3, 3]),
      ((271806626250361426651313212456173568/11420082723932041168212890625), ![3, 3, 2]),
      ((-69169669913221665722567590871564288/12333689341846604461669921875), ![3, 3, 1]),
      ((11698762280677792464346185465856/1275532365143572998046875), ![3, 3, 0]),
      ((320230322466848489234610782208/12500724887847900390625), ![3, 2, 5]),
      ((34239050265925731727901045293056/737542768383026123046875), ![3, 2, 4]),
      ((890759859579991773292994677721530368/135984447920620441436767578125), ![3, 2, 3]),
      ((-618684691468952579622778580242228314112/107063275536862885951995849609375), ![3, 2, 2]),
      ((573831563828444955293157280314898251776/346885012739435750484466552734375), ![3, 2, 1]),
      ((-64307209569957693268425837575667712/35874347769662990570068359375), ![3, 2, 0]),
      ((-37067260229027700367920463872/12500724887847900390625), ![3, 1, 5]),
      ((-14917918976531264298783066153811968/2304821151196956634521484375), ![3, 1, 4]),
      ((-237264492467751353653732037286166528/146863203754270076751708984375), ![3, 1, 3]),
      ((131498905677613399255030006926637268992/115628337579811916828155517578125), ![3, 1, 2]),
      ((-45270677130181735481421654047296847872/124878604586196870174407958984375), ![3, 1, 1]),
      ((748620544035670694048648985837568/2582953039415735321044921875), ![3, 1, 0]),
      ((8044231784833123619863491772416/39064765274524688720703125), ![3, 0, 5]),
      ((155972078527484988580025123995648/276578538143634796142578125), ![3, 0, 4]),
      ((12746199329380486319656863545688064/52870753351537227630615234375), ![3, 0, 3]),
      ((-6102377835311473185783511780736106496/41626201528732290058135986328125), ![3, 0, 2]),
      ((2237774265135899081217199283149733888/44956297651030873262786865234375), ![3, 0, 1]),
      ((-28886456581868751457839290466304/929863094189664715576171875), ![3, 0, 0]),
      ((1719683495410544877499789174898688/5900342147064208984375), ![2, 9, 3]),
      ((-32730601507299465261055658164224/236013685882568359375), ![2, 9, 2]),
      ((471655940138970856176790536192/9440547435302734375), ![2, 9, 1]),
      ((-3004663170368288918924689408/172810020849609375), ![2, 9, 0]),
      ((862725047391025853951496324907008/5900342147064208984375), ![2, 8, 4]),
      ((179399158404381931442457192431616/3253459688568115234375), ![2, 8, 3]),
      ((-477310618263234581576369439768576/13924807467071533203125), ![2, 8, 2]),
      ((190324225373904960294213822447616/15038792064437255859375), ![2, 8, 1]),
      ((-11571304058601221408992264192/1555290187646484375), ![2, 8, 0]),
      ((107796047098386131221712140763136/5900342147064208984375), ![2, 7, 5]),
      ((-3173941013862314799431831380819968/348120186676788330078125), ![2, 7, 4]),
      ((-1997432599936628751411448161692024832/102695455069652557373046875), ![2, 7, 3]),
      ((357813118772469350711846181351194624/36970363825074920654296875), ![2, 7, 2]),
      ((-154929508035868769738193413901123584/39927992931080914306640625), ![2, 7, 1]),
      ((95126932947818339901334618112/69988058444091796875), ![2, 7, 0]),
      ((-46684399185285912890211192274944/5900342147064208984375), ![2, 6, 5]),
      ((-12950283779049936578494941068525568/1740600933383941650390625), ![2, 6, 4]),
      ((34558913118435628818614328307482624/20539091013930511474609375), ![2, 6, 3]),
      ((-23810943678580993045425291381440512/66546654885134857177734375), ![2, 6, 2]),
      ((19795699483555709593693538842836992/71870387275945645751953125), ![2, 6, 1]),
      ((5743452940156384550204735488/41992835066455078125), ![2, 6, 0]),
      ((59109753730349255351636450082816/29501710735321044921875), ![2, 5, 5]),
      ((941749592679847632753563013218304/348120186676788330078125), ![2, 5, 4]),
      ((359261790220200148036814439972864/4107818202786102294921875), ![2, 5, 3]),
      ((-7941800517039433430973848586551296/39927992931080914306640625), ![2, 5, 2]),
      ((4692413308046165904687865903710208/129366697096702162353515625), ![2, 5, 1]),
      ((-20086656024925841437736566784/226761309358857421875), ![2, 5, 0]),
      ((-477657917149148430026686857216/1180068429412841796875), ![2, 4, 5]),
      ((-44140478442602204540642739093504/69624037335357666015625), ![2, 4, 4]),
      ((-1359567277188103534370181724766208/20539091013930511474609375), ![2, 4, 3]),
      ((366981343329811722315290901924020224/5390279045695923431396484375), ![2, 4, 2]),
      ((-102238372537356484747692888958173184/5821501369351597305908203125), ![2, 4, 1]),
      ((237482133565106966592237862912/10204258921148583984375), ![2, 4, 0]),
      ((83600601051207381076156612608/1180068429412841796875), ![2, 3, 5]),
      ((43771224361407439240213360017408/348120186676788330078125), ![2, 3, 4]),
      ((1228260454558406935009875466387456/61617273041791534423828125), ![2, 3, 3]),
      ((-810189286244188108191173693044424704/48512511411263310882568359375), ![2, 3, 2]),
      ((252982833877998904217673398289956864/52393512324164375753173828125), ![2, 3, 1]),
      ((-152778694883244742016378077184/30612776763445751953125), ![2, 3, 0]),
      ((-62267007146331650684507652096/5900342147064208984375), ![2, 2, 5]),
      ((-7496776928774165568668294971392/348120186676788330078125), ![2, 2, 4]),
      ((-314446634826011095580928434310742016/64184659418532848358154296875), ![2, 2, 3]),
      ((1619205914851869653951382349683355549696/454804794480593539524078369140625), ![2, 2, 2]),
      ((-1637886350027299140214666096832159940608/1473567534117123068058013916015625), ![2, 2, 1]),
      ((2423246674823881759218895945990144/2582953039415735321044921875), ![2, 2, 0]),
      ((7207522822310941738206756864/5900342147064208984375), ![2, 1, 5]),
      ((9612779722369187503099076461723648/3263626750094890594482421875), ![2, 1, 4]),
      ((3031923133753572200947732311940530176/3119374447740696430206298828125), ![2, 1, 3]),
      ((-1546387765619484733353374914877308534784/2455945890195205113430023193359375), ![2, 1, 2]),
      ((551657107215519623087421464342266118144/2652421561410821522504425048828125), ![2, 1, 1]),
      ((-676937019890904828063080047050752/4649315470948323577880859375), ![2, 1, 0]),
      ((-1564156180384218481640123400192/18438569209575653076171875), ![2, 0, 5]),
      ((-1478589946278991550466725601345536/5874528150170803070068359375), ![2, 0, 4]),
      ((-28294653233274749239143172337041408/224594960237330142974853515625), ![2, 0, 3]),
      ((524445542088180942433944566471458816/7073124163762190726678466796875), ![2, 0, 2]),
      ((-4870095173226090464927873724720275456/190974352421579149620318603515625), ![2, 0, 1]),
      ((25003172736273086832964403296384/1673753569541396488037109375), ![2, 0, 0]),
      ((-6041923709321869725858634288594944/69624037335357666015625), ![1, 9, 3]),
      ((114995461545735174823441084710912/2784961493414306640625), ![1, 9, 2]),
      ((-1657112611113259213442563178496/111398459736572265625), ![1, 9, 1]),
      ((178924781710036575302189056/34562004169921875), ![1, 9, 0]),
      ((-3031092019181863156517087534383104/69624037335357666015625), ![1, 8, 4]),
      ((-69967516570390343871583364333961216/4107818202786102294921875), ![1, 8, 3]),
      ((1725046339701069679900272799776768/164312728111444091796875), ![1, 8, 2]),
      ((-687385371038560717169686885695488/177457746360359619140625), ![1, 8, 1]),
      ((18912644846006273928926855168/8398567013291015625), ![1, 8, 0]),
      ((-378729861903704844961997565984768/69624037335357666015625), ![1, 7, 5]),
      ((10520201119953001557495502124089344/4107818202786102294921875), ![1, 7, 4]),
      ((7609741680431071844669273500198895616/1211806369821900177001953125), ![1, 7, 3]),
      ((-1354855845642909473369485663862259712/436250293135884063720703125), ![1, 7, 2]),
      ((5239764447575512884133419353771081728/4240352849280793099365234375), ![1, 7, 1]),
      ((-162313146591496836950333063168/377935515598095703125), ![1, 7, 0]),
      ((164020634637589345734804501430272/69624037335357666015625), ![1, 6, 5]),
      ((46866022245281115773594644128989184/20539091013930511474609375), ![1, 6, 4]),
      ((-6443525141995103752869993454239744/9694450958575201416015625), ![1, 6, 3]),
      ((5677626400398735733610282083155968/31410021105783652587890625), ![1, 6, 2]),
      ((-33159024302422323022485327982886912/305305405148217103154296875), ![1, 6, 1]),
      ((-4469133667205270537529982976/136056785615314453125), ![1, 6, 0]),
      ((-207675786543682428400615563460608/348120186676788330078125), ![1, 5, 5]),
      ((-675589769394334486085817732169728/821563640557220458984375), ![1, 5, 4]),
      ((579500547651292857055454227857408/48472254792876007080078125), ![1, 5, 3]),
      ((19821199760306405528904230909247488/471150316586754788818359375), ![1, 5, 2]),
      ((-21321996728827004064809158046646272/4579581077223256547314453125), ![1, 5, 1]),
      ((30105893660722202170775044096/1224511070537830078125), ![1, 5, 0]),
      ((1678199914269552742995547127808/13924807467071533203125), ![1, 4, 5]),
      ((157879328096423814208919533780992/821563640557220458984375), ![1, 4, 4]),
      ((3005481207910073562452671651119104/242361273964380035400390625), ![1, 4, 3]),
      ((-1080074835549559354121347879625818112/63605292739211896490478515625), ![1, 4, 2]),
      ((2504432383440807764837462015976931328/618243445425139633887451171875), ![1, 4, 1]),
      ((-363129946757874767511597088768/55102998174202353515625), ![1, 4, 0]),
      ((-293721754586161646905960955904/13924807467071533203125), ![1, 3, 5]),
      ((-156232738998913435950084368891904/4107818202786102294921875), ![1, 3, 4]),
      ((-10291583024716021433180155516289024/2181251465679420318603515625), ![1, 3, 3]),
      ((2533785725557319983706964965690703872/572447634652907068414306640625), ![1, 3, 2]),
      ((-6911333515360665751339628254900256768/5564191008826256704987060546875), ![1, 3, 1]),
      ((709306244561880984715167531008/495926983567821181640625), ![1, 3, 0]),
      ((218768458143584862003158581248/69624037335357666015625), ![1, 2, 5]),
      ((26703669679599984232663389044736/4107818202786102294921875), ![1, 2, 4]),
      ((26363006841891659477294559378450415616/20449232490744565486907958984375), ![1, 2, 3]),
      ((-5282291036457865134766932153507195650048/5366696574871003766384124755859375), ![1, 2, 2]),
      ((15849487036109670915747298815763676659712/52164290707746156609253692626953125), ![1, 2, 1]),
      ((-3790261829326501946365097519292416/13947946412844970733642578125), ![1, 2, 0]),
      ((-25322859201601389053431775232/69624037335357666015625), ![1, 1, 5]),
      ((-11389689552569046510966738736119808/12836931883706569671630859375), ![1, 1, 4]),
      ((-6000161222484105159211967921227563008/22085171090004130725860595703125), ![1, 1, 3]),
      ((1041031336518853420570548592493639696384/5796032300860684067694854736328125), ![1, 1, 2]),
      ((-3330338211740358895521863651581079760896/56337433964365849137993988037109375), ![1, 1, 1]),
      ((213836696873688637850426858158144/5021260708624189464111328125), ![1, 1, 0]),
      ((5495495151617767611833826410496/217575116672992706298828125), ![1, 0, 5]),
      ((349621182215340241299134167908352/4621295478134365081787109375), ![1, 0, 4]),
      ((290025688749079482824974589028663296/7950661592401487061309814453125), ![1, 0, 3]),
      ((-45121831624241037463054294572930326528/2086571628309846264370147705078125), ![1, 0, 2]),
      ((150724162380406588493585415763781698304/20281476227171705689677835693359375), ![1, 0, 1]),
      ((-7965456131809836663560922752024/1807653855104708207080078125), ![1, 0, 0]),
      ((30852778025552252938223616/1253533935546875), ![0, 9, 3]),
      ((-587218511803206460243968/50141357421875), ![0, 9, 2]),
      ((8461961787954947948544/2005654296875), ![0, 9, 1]),
      ((-3763082982764576768/2562890625), ![0, 9, 0]),
      ((15478118185861233934073856/1253533935546875), ![0, 8, 4]),
      ((616293072039320965531828224/73958502197265625), ![0, 8, 3]),
      ((-13738531154587344124772352/2958340087890625), ![0, 8, 2]),
      ((1319032546300884177152638976/776386772666015625), ![0, 8, 1]),
      ((-19550952169303703552/23066015625), ![0, 8, 0]),
      ((1933964896467476967063552/1253533935546875), ![0, 7, 5]),
      ((11004226122564866811101184/73958502197265625), ![0, 7, 4]),
      ((-42480709526808676854581428224/21817758148193359375), ![0, 7, 3]),
      ((1740109056735759356897813069824/1908617482803955078125), ![0, 7, 2]),
      ((-741564462855831005098393206784/2061306881428271484375), ![0, 7, 1]),
      ((6544758844634712506368/61240271484375), ![0, 7, 0]),
      ((-837563080162051262251008/1253533935546875), ![0, 6, 5]),
      ((-379474969753857950509694976/369792510986328125), ![0, 6, 4]),
      ((-10790854347054704790339584/872710325927734375), ![0, 6, 3]),
      ((44769422172735811512430493696/687102293809423828125), ![0, 6, 2]),
      ((-8855585854737752203498356736/742070477314177734375), ![0, 6, 1]),
      ((706778582103158161408/22046497734375), ![0, 6, 0]),
      ((1060485906769808103309312/6267669677734375), ![0, 5, 5]),
      ((4869540370350321306697728/14791700439453125), ![0, 5, 4]),
      ((175796926867896154313457664/2618130977783203125), ![0, 5, 3]),
      ((-104658254963376967869714661376/2061306881428271484375), ![0, 5, 2]),
      ((103615882614421041537559298048/6678634295827599609375), ![0, 5, 1]),
      ((-2759116737371579088896/198418479609375), ![0, 5, 0]),
      ((-8569643035640161370112/250706787109375), ![0, 4, 5]),
      ((-1093007918446728328511488/14791700439453125), ![0, 4, 4]),
      ((-7020191319667421530434830336/353447682000732421875), ![0, 4, 3]),
      ((3801164063696388442505948954624/278276428992816650390625), ![0, 4, 2]),
      ((-1315015568423418030379010883584/300538543312241982421875), ![0, 4, 1]),
      ((30309334819718005587968/8928831582421875), ![0, 4, 0]),
      ((1499875293284643373056/250706787109375), ![0, 3, 5]),
      ((9439024278867291095957504/665626519775390625), ![0, 3, 4]),
      ((14482535781234024486080086016/3181029138006591796875), ![0, 3, 3]),
      ((-7442265249073417475816626847744/2504487860935349853515625), ![0, 3, 2]),
      ((2644472908522057448716059541504/2704846889810177841796875), ![0, 3, 1]),
      ((-55749926991236375953408/80359484241796875), ![0, 3, 0]),
      ((-1117130073602651062272/1253533935546875), ![0, 2, 5]),
      ((-4691211281529993542238208/1996879559326171875), ![0, 2, 4]),
      ((-3020931588071361072837684822016/3313572018756866455078125), ![0, 2, 3]),
      ((13307728782136238904349885488029696/23479573696268904876708984375), ![0, 2, 2]),
      ((-14518822084564513099484708094980608/76073818775911251800537109375), ![0, 2, 1]),
      ((280246986829370732500543816/2260110494300537109375), ![0, 2, 0]),
      ((387929701618332729344/3760601806640625), ![0, 1, 5]),
      ((52258291070204893828727963648/168486712818145751953125), ![0, 1, 4]),
      ((4866733183353839341991055048704/32207920022316741943359375), ![0, 1, 3]),
      ((-2266831340626699366134773252704256/25357939591970417266845703125), ![0, 1, 2]),
      ((841898978162737799992154832428096/27386574759328050648193359375), ![0, 1, 1]),
      ((-2954631981901119553281502/162727955589638671875), ![0, 1, 0]),
      ((-757686641818682222706688/105766925811767578125), ![0, 0, 5]),
      ((-1547979461204616874917822464/60655216614532470703125), ![0, 0, 4]),
      ((-192678974755270459843790210048/11594851208034027099609375), ![0, 0, 3]),
      ((85272020342992905196181612590592/9128858253109350216064453125), ![0, 0, 2]),
      ((-32257896705901759428184115177488/9859166913358098233349609375), ![0, 0, 1]),
      ((1358539756231659297766363/781094186830265625000), ![0, 0, 0])] (fun j => x j - (r1j11_lo j : ℝ)) +
      φ ^ 2 * listEvalN [
      ((554379670791700103425948152496128/12500724887847900390625), ![4, 7, 3]),
      ((-10551464927619806495246955577344/500028995513916015625), ![4, 7, 2]),
      ((152049179700227024695855153152/20001159820556640625), ![4, 7, 1]),
      ((-2116619603996594301374038016/800046392822265625), ![4, 7, 0]),
      ((-240091195810041837721086131699712/12500724887847900390625), ![4, 6, 3]),
      ((4569636957289890944279931518976/500028995513916015625), ![4, 6, 2]),
      ((-65849581612598320038735249408/20001159820556640625), ![4, 6, 1]),
      ((8250005956486725515582898176/7200417535400390625), ![4, 6, 0]),
      ((303993019184653313236987457568768/62503624439239501953125), ![4, 5, 3]),
      ((-5785875365140006476218382680064/2500144977569580078125), ![4, 5, 2]),
      ((83375873317311988552446246912/100005799102783203125), ![4, 5, 1]),
      ((-31337395074512077277303406592/108006263031005859375), ![4, 5, 0]),
      ((-2456526431052763354422960979968/2500144977569580078125), ![4, 4, 3]),
      ((46754875488144158494675697664/100005799102783203125), ![4, 4, 2]),
      ((-673749144192267549212147712/4000231964111328125), ![4, 4, 1]),
      ((6837297666106186101721923584/116646764073486328125), ![4, 4, 0]),
      ((429945948263352245534519721984/2500144977569580078125), ![4, 3, 3]),
      ((-8183127616123473809041784832/100005799102783203125), ![4, 3, 2]),
      ((117920862169280121831161856/4000231964111328125), ![4, 3, 1]),
      ((-10770092079236088597082800128/1049820876661376953125), ![4, 3, 0]),
      ((-320230322466848489234610782208/12500724887847900390625), ![4, 2, 3]),
      ((6094918688926643056420061184/500028995513916015625), ![4, 2, 2]),
      ((-87829262888895361027407872/20001159820556640625), ![4, 2, 1]),
      ((24065188241422032850814763008/15747313149920654296875), ![4, 2, 0]),
      ((37067260229027700367920463872/12500724887847900390625), ![4, 1, 3]),
      ((-705498265675938741570502656/500028995513916015625), ![4, 1, 2]),
      ((274492849989906345960144896/540031315155029296875), ![4, 1, 1]),
      ((-75210947794105950393224658944/425177455047857666015625), ![4, 1, 0]),
      ((-8044231784833123619863491772416/39064765274524688720703125), ![4, 0, 3]),
      ((459315703763619712862575919104/4687771832942962646484375), ![4, 0, 2]),
      ((-536126944764630441871689121792/15188380738735198974609375), ![4, 0, 1]),
      ((146898601020714704589109369765888/11958115923220996856689453125), ![4, 0, 0]),
      ((2218435836148352195875276264046592/12500724887847900390625), ![3, 8, 3]),
      ((-42223315811465551053181698441216/500028995513916015625), ![3, 8, 2]),
      ((608448265468024186222650851328/20001159820556640625), ![3, 8, 1]),
      ((-25409940308387362019288809472/2400139178466796875), ![3, 8, 0]),
      ((554379670791700103425948152496128/12500724887847900390625), ![3, 7, 4]),
      ((-19679006000968558592474847759040512/737542768383026123046875), ![3, 7, 3]),
      ((302604342326860441901420695781376/29501710735321044921875), ![3, 7, 2]),
      ((-4250794266410005709229924548608/1180068429412841796875), ![3, 7, 1]),
      ((7190844974047391250374459392/21601252606201171875), ![3, 7, 0]),
      ((-240091195810041837721086131699712/12500724887847900390625), ![3, 6, 4]),
      ((-8360811257294012954333327426322432/3687713841915130615234375), ![3, 6, 3]),
      ((314919881512621068073751109697536/147508553676605224609375), ![3, 6, 2]),
      ((-42982658251977173298995362004992/53103079323577880859375), ![3, 6, 1]),
      ((661421791669871233308041412608/972056367279052734375), ![3, 6, 0]),
      ((303993019184653313236987457568768/62503624439239501953125), ![3, 5, 4]),
      ((231705650471189955392983875452928/147508553676605224609375), ![3, 5, 3]),
      ((-5988063695232637164667571011584/5900342147064208984375), ![3, 5, 2]),
      ((2394845375670929750368813318144/6372369518829345703125), ![3, 5, 1]),
      ((-81103893583228798212279107584/349940292220458984375), ![3, 5, 0]),
      ((-2456526431052763354422960979968/2500144977569580078125), ![3, 4, 4]),
      ((-62468839188901440138379071062016/147508553676605224609375), ![3, 4, 3]),
      ((1507760331120325496067921543168/5900342147064208984375), ![3, 4, 2]),
      ((-16193836014523070256139496062976/172053977008392333984375), ![3, 4, 1]),
      ((167408244551723048770337767424/3149462629984130859375), ![3, 4, 0]),
      ((429945948263352245534519721984/2500144977569580078125), ![3, 3, 4]),
      ((67893143777522846947875584212992/737542768383026123046875), ![3, 3, 3]),
      ((-1571186145626064375524848828416/29501710735321044921875), ![3, 3, 2]),
      ((151342455220283651820694282436608/7742428965377655029296875), ![3, 3, 1]),
      ((-13739458092490858137131155456/1324540358404541015625), ![3, 3, 0]),
      ((-320230322466848489234610782208/12500724887847900390625), ![3, 2, 4]),
      ((-12624522599879466609840727523328/737542768383026123046875), ![3, 2, 3]),
      ((281839452281940972818025938944/29501710735321044921875), ![3, 2, 2]),
      ((-81188524041074135893326971273216/23227286896132965087890625), ![3, 2, 1]),
      ((2230003615654797154145221476352/1275532365143572998046875), ![3, 2, 0]),
      ((37067260229027700367920463872/12500724887847900390625), ![3, 1, 4]),
      ((5833006454090617080928265236905984/2304821151196956634521484375), ![3, 1, 3]),
      ((-3403395121387552479098674257854464/2489206843292713165283203125), ![3, 1, 2]),
      ((977521513536348784464956811951210496/1959802331861218929290771484375), ![3, 1, 1]),
      ((-8435737887669712479003007258722304/35874347769662990570068359375), ![3, 1, 0]),
      ((-8044231784833123619863491772416/39064765274524688720703125), ![3, 0, 4]),
      ((-64436226002715712760566572384256/276578538143634796142578125), ![3, 0, 3]),
      ((109486282901239437484568942215168/896114463585376739501953125), ![3, 0, 2]),
      ((-31359179427776747561202817435697152/705528839470038814544677734375), ![3, 0, 1]),
      ((254985105464471965854554278854656/12914765197078676605224609375), ![3, 0, 0]),
      ((-431362523695512926975748162453504/5900342147064208984375), ![2, 8, 3]),
      ((8210089185562746038118663585792/236013685882568359375), ![2, 8, 2]),
      ((-118309384952115813987737665536/9440547435302734375), ![2, 8, 1]),
      ((753684670164031924300939264/172810020849609375), ![2, 8, 0]),
      ((-107796047098386131221712140763136/5900342147064208984375), ![2, 7, 4]),
      ((3100079887176636595041260361744384/348120186676788330078125), ![2, 7, 3]),
      ((-45014342504748802048161094828032/13924807467071533203125), ![2, 7, 2]),
      ((5645844735117176544543694127104/5012930688145751953125), ![2, 7, 1]),
      ((-19685828461938743384735744/1555290187646484375), ![2, 7, 0]),
      ((46684399185285912890211192274944/5900342147064208984375), ![2, 6, 4]),
      ((3198648723968154122602311302774784/1740600933383941650390625), ![2, 6, 3]),
      ((-91171978342337954825125056479232/69624037335357666015625), ![2, 6, 2]),
      ((110163658433426778965672288321536/225581880966558837890625), ![2, 6, 1]),
      ((-23391480901887255618305130496/69988058444091796875), ![2, 6, 0]),
      ((-59109753730349255351636450082816/29501710735321044921875), ![2, 5, 4]),
      ((-304932676492505575079684836687872/348120186676788330078125), ![2, 5, 3]),
      ((7337953840184257351054635565056/13924807467071533203125), ![2, 5, 2]),
      ((-26264246595006651086750470897664/135349128579935302734375), ![2, 5, 1]),
      ((13747932099560118346760323072/125978505199365234375), ![2, 5, 0]),
      ((477657917149148430026686857216/1180068429412841796875), ![2, 4, 4]),
      ((15365460201647096208411278180352/69624037335357666015625), ![2, 4, 3]),
      ((-354437674676409586537721757696/2784961493414306640625), ![2, 4, 2]),
      ((34131271244415438004023877173248/730885294331650634765625), ![2, 4, 1]),
      ((-5590889440843438997245001728/226761309358857421875), ![2, 4, 0]),
      ((-83600601051207381076156612608/1180068429412841796875), ![2, 3, 4]),
      ((-16018196025392964961887483592704/348120186676788330078125), ![2, 3, 3]),
      ((1077358279197723593616104882176/41774422401214599609375), ![2, 3, 2]),
      ((-310467465825468647004599656382464/32889838244924278564453125), ![2, 3, 1]),
      ((48530882100004413099426709504/10204258921148583984375), ![2, 3, 0]),
      ((62267007146331650684507652096/5900342147064208984375), ![2, 2, 4]),
      ((2874360194065310707146131767296/348120186676788330078125), ![2, 2, 3]),
      ((-565093581761685283960596201472/125323267203643798828125), ![2, 2, 2]),
      ((162466183423347880702321369284608/98669514734772835693359375), ![2, 2, 1]),
      ((-679885273914183673396068352/858302152246142578125), ![2, 2, 0]),
      ((-7207522822310941738206756864/5900342147064208984375), ![2, 1, 4]),
      ((-3857917257915834961612631990861824/3263626750094890594482421875), ![2, 1, 3]),
      ((6657908791960025515490693519245312/10574150670307445526123046875), ![2, 1, 2]),
      ((-1909766432816439072801041586866618368/8325240305746458011627197265625), ![2, 1, 1]),
      ((271710560964112958399987972046848/2582953039415735321044921875), ![2, 1, 0]),
      ((1564156180384218481640123400192/18438569209575653076171875), ![2, 0, 4]),
      ((620734107105511436850710391554048/5874528150170803070068359375), ![2, 0, 3]),
      ((-1045752216824374709541763939303424/19033471206553401947021484375), ![2, 0, 2]),
      ((299281168897890841874637813696167936/14985432550343624420928955078125), ![2, 0, 1]),
      ((-40502877823389814934588608741376/4649315470948323577880859375), ![2, 0, 0]),
      ((1515546009590931578258543767191552/69624037335357666015625), ![1, 8, 3]),
      ((-28845268701061969339282983223296/2784961493414306640625), ![1, 8, 2]),
      ((415667348023728328608703315968/111398459736572265625), ![1, 8, 1]),
      ((-44881192147328474911080448/34562004169921875), ![1, 8, 0]),
      ((378729861903704844961997565984768/69624037335357666015625), ![1, 7, 4]),
      ((-10576248248606822773038136134991872/4107818202786102294921875), ![1, 7, 3]),
      ((152147225550600270410495249350656/164312728111444091796875), ![1, 7, 2]),
      ((-19057159506841744221125457477632/59152582120119873046875), ![1, 7, 1]),
      ((-2278671047550790845595648/2799522337763671875), ![1, 7, 0]),
      ((-164020634637589345734804501430272/69624037335357666015625), ![1, 6, 4]),
      ((-11921403438295858113807409943150592/20539091013930511474609375), ![1, 6, 3]),
      ((333328056071575118268833218953216/821563640557220458984375), ![1, 6, 2]),
      ((-402228125026806478901805546733568/2661866195405394287109375), ![1, 6, 1]),
      ((12786482331949498935120232448/125978505199365234375), ![1, 6, 0]),
      ((207675786543682428400615563460608/348120186676788330078125), ![1, 5, 4]),
      ((221190912982954603845752545345536/821563640557220458984375), ![1, 5, 3]),
      ((-5287954636075189880588146311168/32862545622288818359375), ![1, 5, 2]),
      ((18916606797374916725145224609792/319423943448647314453125), ![1, 5, 1]),
      ((-498803233303613241288556544/15117420623923828125), ![1, 5, 0]),
      ((-1678199914269552742995547127808/13924807467071533203125), ![1, 4, 4]),
      ((-55383141331838234020873865527296/821563640557220458984375), ![1, 4, 3]),
      ((1271891448249291443876667588608/32862545622288818359375), ![1, 4, 2]),
      ((-122432674126446602774337242005504/8624446473113477490234375), ![1, 4, 1]),
      ((3037830252494930932865695744/408170356845943359375), ![1, 4, 0]),
      ((293721754586161646905960955904/13924807467071533203125), ![1, 3, 4]),
      ((57501831489503307635673847037952/4107818202786102294921875), ![1, 3, 3]),
      ((-11565149535253884638252933054464/1478814553002996826171875), ![1, 3, 2]),
      ((1110611020137586197400232847736832/388100091290106487060546875), ![1, 3, 1]),
      ((-26336098194513154525418749952/18367666058067451171875), ![1, 3, 0]),
      ((-218768458143584862003158581248/69624037335357666015625), ![1, 2, 4]),
      ((-10281030157910551827282728583168/4107818202786102294921875), ![1, 2, 3]),
      ((6049855630494002719131988656128/4436443659008990478515625), ![1, 2, 2]),
      ((-579663461289358194101681876107264/1164300273870319461181640625), ![1, 2, 1]),
      ((13142031952306810328741576704/55102998174202353515625), ![1, 2, 0]),
      ((25322859201601389053431775232/69624037335357666015625), ![1, 1, 4]),
      ((13752177459333421696448566984179712/38510795651119709014892578125), ![1, 1, 3]),
      ((-71090365743440380976314571101831168/374324933728883571624755859375), ![1, 1, 2]),
      ((6796251783482496964415924513521270784/98237835607808204537200927734375), ![1, 1, 1]),
      ((-147045481042974774456866126004224/4649315470948323577880859375), ![1, 1, 0]),
      ((-5495495151617767611833826410496/217575116672992706298828125), ![1, 0, 4]),
      ((-441121593350916009888748175097856/13863886434403095245361328125), ![1, 0, 3]),
      ((2227353820874482302897179215396864/134756976142398085784912109375), ![1, 0, 2]),
      ((-212460797864730156793689656728543232/35365620818810953633392333984375), ![1, 0, 1]),
      ((175081910373101455695852565376/66950142781655859521484375), ![1, 0, 0]),
      ((-7739059092930616967036928/1253533935546875), ![0, 8, 3]),
      ((147296906604132113055744/50141357421875), ![0, 8, 2]),
      ((-2122584302290942820352/2005654296875), ![0, 8, 1]),
      ((943925423866118144/2562890625), ![0, 8, 0]),
      ((-1933964896467476967063552/1253533935546875), ![0, 7, 4]),
      ((21644526399806186830430208/73958502197265625), ![0, 7, 3]),
      ((-160978219882531661021184/2958340087890625), ![0, 7, 2]),
      ((4235492569194700224856064/258795590888671875), ![0, 7, 1]),
      ((607444508937814016/23066015625), ![0, 7, 0]),
      ((837563080162051262251008/1253533935546875), ![0, 6, 4]),
      ((130954042104495915021631488/369792510986328125), ![0, 6, 3]),
      ((-3035911926992588320538624/14791700439453125), ![0, 6, 2]),
      ((877423386694004713755508736/11645801589990234375), ![0, 6, 1]),
      ((-41614577916251734016/1037970703125), ![0, 6, 0]),
      ((-1060485906769808103309312/6267669677734375), ![0, 5, 4]),
      ((-1839337897500651628265472/14791700439453125), ![0, 5, 3]),
      ((40512958138443173462016/591668017578125), ![0, 5, 2]),
      ((-34969040300372081374134272/1397496190798828125), ![0, 5, 1]),
      ((4566639046901628928/373669453125), ![0, 5, 0]),
      ((8569643035640161370112/250706787109375), ![0, 4, 4]),
      ((426213766664191888850944/14791700439453125), ![0, 4, 3]),
      ((-747161739431450742095872/47925109423828125), ![0, 4, 2]),
      ((214628819756926047468126208/37732397151568359375), ![0, 4, 1]),
      ((-9043974497918517248/3363025078125), ![0, 4, 0]),
      ((-1499875293284643373056/250706787109375), ![0, 3, 4]),
      ((-3772108272176592167370752/665626519775390625), ![0, 3, 3]),
      ((6524819590468125197336576/2156629924072265625), ![0, 3, 2]),
      ((-1871993390392842094131544064/1697957871820576171875), ![0, 3, 1]),
      ((76862467538665078784/151336128515625), ![0, 3, 0]),
      ((1117130073602651062272/1253533935546875), ![0, 2, 4]),
      ((1922221100717325370261504/1996879559326171875), ![0, 2, 3]),
      ((-3280485817583017920561152/6469889772216796875), ![0, 2, 2]),
      ((939991701812856538428080128/5093873615461728515625), ![0, 2, 1]),
      ((-112670498893744635904/1362025156640625), ![0, 2, 0]),
      ((-387929701618332729344/3760601806640625), ![0, 1, 4]),
      ((-21994133139434378808123981824/168486712818145751953125), ![0, 1, 3]),
      ((37004224674555101215057805312/545896949530792236328125), ![0, 1, 2]),
      ((-10588788493802910896558326458368/429795586304583343505859375), ![0, 1, 1]),
      ((410483912906501126039008/38306957530517578125), ![0, 1, 0]),
      ((757686641818682222706688/105766925811767578125), ![0, 0, 4]),
      ((670612859409171981698367488/60655216614532470703125), ![0, 0, 3]),
      ((-1111277729588504713993048064/196522901831085205078125), ![0, 0, 2]),
      ((317525014301520590625533511296/154726411069650003662109375), ![0, 0, 1]),
      ((-11900046139803668799092/13790504710986328125), ![0, 0, 0])] (fun j => x j - (r1j11_lo j : ℝ)) +
      φ ^ 3 * listEvalN [
      ((-184793223597233367808649384165376/12500724887847900390625), ![3, 7, 3]),
      ((3517154975873268831748985192448/500028995513916015625), ![3, 7, 2]),
      ((-50683059900075674898618384384/20001159820556640625), ![3, 7, 1]),
      ((2116619603996594301374038016/2400139178466796875), ![3, 7, 0]),
      ((80030398603347279240362043899904/12500724887847900390625), ![3, 6, 3]),
      ((-1523212319096630314759977172992/500028995513916015625), ![3, 6, 2]),
      ((21949860537532773346245083136/20001159820556640625), ![3, 6, 1]),
      ((-8250005956486725515582898176/21601252606201171875), ![3, 6, 0]),
      ((-101331006394884437745662485856256/62503624439239501953125), ![3, 5, 3]),
      ((1928625121713335492072794226688/2500144977569580078125), ![3, 5, 2]),
      ((-27791957772437329517482082304/100005799102783203125), ![3, 5, 1]),
      ((31337395074512077277303406592/324018789093017578125), ![3, 5, 0]),
      ((818842143684254451474320326656/2500144977569580078125), ![3, 4, 3]),
      ((-15584958496048052831558565888/100005799102783203125), ![3, 4, 2]),
      ((224583048064089183070715904/4000231964111328125), ![3, 4, 1]),
      ((-6837297666106186101721923584/349940292220458984375), ![3, 4, 0]),
      ((-143315316087784081844839907328/2500144977569580078125), ![3, 3, 3]),
      ((2727709205374491269680594944/100005799102783203125), ![3, 3, 2]),
      ((-39306954056426707277053952/4000231964111328125), ![3, 3, 1]),
      ((10770092079236088597082800128/3149462629984130859375), ![3, 3, 0]),
      ((106743440822282829744870260736/12500724887847900390625), ![3, 2, 3]),
      ((-2031639562975547685473353728/500028995513916015625), ![3, 2, 2]),
      ((87829262888895361027407872/60003479461669921875), ![3, 2, 1]),
      ((-24065188241422032850814763008/47241939449761962890625), ![3, 2, 0]),
      ((-12355753409675900122640154624/12500724887847900390625), ![3, 1, 3]),
      ((235166088558646247190167552/500028995513916015625), ![3, 1, 2]),
      ((-274492849989906345960144896/1620093945465087890625), ![3, 1, 1]),
      ((75210947794105950393224658944/1275532365143572998046875), ![3, 1, 0]),
      ((2681410594944374539954497257472/39064765274524688720703125), ![3, 0, 3]),
      ((-459315703763619712862575919104/14063315498828887939453125), ![3, 0, 2]),
      ((536126944764630441871689121792/45565142216205596923828125), ![3, 0, 1]),
      ((-146898601020714704589109369765888/35874347769662990570068359375), ![3, 0, 0]),
      ((35932015699462043740570713587712/5900342147064208984375), ![2, 7, 3]),
      ((-683891245308691161728969342976/236013685882568359375), ![2, 7, 2]),
      ((9855039425014714563620241408/9440547435302734375), ![2, 7, 1]),
      ((-62781089949051525888212992/172810020849609375), ![2, 7, 0]),
      ((-15561466395095304296737064091648/5900342147064208984375), ![2, 6, 3]),
      ((296180173157678116758884450304/236013685882568359375), ![2, 6, 2]),
      ((-4268028437853594817325432832/9440547435302734375), ![2, 6, 1]),
      ((244703566505962197496102912/1555290187646484375), ![2, 6, 0]),
      ((19703251243449751783878816694272/29501710735321044921875), ![2, 5, 3]),
      ((-375010440333148567903043321856/1180068429412841796875), ![2, 5, 2]),
      ((5403991789085036295065960448/47202737176513671875), ![2, 5, 1]),
      ((-929499006447392122631880704/23329352814697265625), ![2, 5, 0]),
      ((-159219305716382810008895619072/1180068429412841796875), ![2, 4, 3]),
      ((3030408596453788050580832256/47202737176513671875), ![2, 4, 2]),
      ((-43668926012461785597083648/1888109487060546875), ![2, 4, 1]),
      ((202801201960776706407006208/25195701039873046875), ![2, 4, 0]),
      ((27866867017069127025385537536/1180068429412841796875), ![2, 3, 3]),
      ((-530387901045039969104560128/47202737176513671875), ![2, 3, 2]),
      ((68787169598746737734844416/16992985383544921875), ![2, 3, 1]),
      ((-319451883706155170252455936/226761309358857421875), ![2, 3, 0]),
      ((-20755669048777216894835884032/5900342147064208984375), ![2, 2, 3]),
      ((395041026134134272175374336/236013685882568359375), ![2, 2, 2]),
      ((-153701210055566881797963776/254894780753173828125), ![2, 2, 1]),
      ((713797956313365381168234496/3401419640382861328125), ![2, 2, 0]),
      ((2402507607436980579402252288/5900342147064208984375), ![2, 1, 3]),
      ((-411540654977630932582793216/2124123172943115234375), ![2, 1, 2]),
      ((480362487482336105430253568/6882159080335693359375), ![2, 1, 1]),
      ((-2230833197282803613358358528/91838330290337255859375), ![2, 1, 0]),
      ((-521385393461406160546707800064/18438569209575653076171875), ![2, 0, 3]),
      ((803802481586334497509507858432/59740964239025115966796875), ![2, 0, 2]),
      ((-938222153338103273275455963136/193560724134441375732421875), ![2, 0, 1]),
      ((4357161894682215814083752493056/2582953039415735321044921875), ![2, 0, 0]),
      ((-126243287301234948320665855328256/69624037335357666015625), ![1, 7, 3]),
      ((2402778616330089036967405682688/2784961493414306640625), ![1, 7, 2]),
      ((-34624625122707948042719330304/111398459736572265625), ![1, 7, 1]),
      ((3738553101536285629087744/34562004169921875), ![1, 7, 0]),
      ((54673544879196448578268167143424/69624037335357666015625), ![1, 6, 3]),
      ((-1040597304799520883434116349952/2784961493414306640625), ![1, 6, 2]),
      ((14995260627637406791228194816/111398459736572265625), ![1, 6, 1]),
      ((-14571860384397113304285184/311058037529296875), ![1, 6, 0]),
      ((-69225262181227476133538521153536/348120186676788330078125), ![1, 5, 3]),
      ((1317559002420481798837924528128/13924807467071533203125), ![1, 5, 2]),
      ((-18986346151830015911682637824/556992298682861328125), ![1, 5, 1]),
      ((55350765592773728852246528/4665870562939453125), ![1, 5, 0]),
      ((559399971423184247665182375936/13924807467071533203125), ![1, 4, 3]),
      ((-10647015917005049981281763328/556992298682861328125), ![1, 4, 2]),
      ((153426092731283148504039424/22279691947314453125), ![1, 4, 1]),
      ((-12076615159135235165126656/5039140207974609375), ![1, 4, 0]),
      ((-97907251528720548968653651968/13924807467071533203125), ![1, 3, 3]),
      ((1863461063046635962880753664/556992298682861328125), ![1, 3, 2]),
      ((-241676350331311083023761408/200517227525830078125), ![1, 3, 1]),
      ((19023050278204004160765952/45352261871771484375), ![1, 3, 0]),
      ((72922819381194954001052860416/69624037335357666015625), ![1, 2, 3]),
      ((-1387934319498052108044730368/2784961493414306640625), ![1, 2, 2]),
      ((540012733543442571316953088/3007758412887451171875), ![1, 2, 1]),
      ((-42505976968721137634639872/680283928076572265625), ![1, 2, 0]),
      ((-8440953067200463017810591744/69624037335357666015625), ![1, 1, 3]),
      ((1445903997622301535458295808/25064653440728759765625), ![1, 1, 2]),
      ((-1687702132359814798989328384/81209477147961181640625), ![1, 1, 1]),
      ((132843956284924821709520896/18367666058067451171875), ![1, 1, 0]),
      ((1831831717205922537277942136832/217575116672992706298828125), ![1, 0, 3]),
      ((-2824073897359130578303494127616/704943378020496368408203125), ![1, 0, 2]),
      ((3296343011951282482445463584768/2284016544786408233642578125), ![1, 0, 1]),
      ((-259464770816805678396179873792/516590607883147064208984375), ![1, 0, 0]),
      ((644654965489158989021184/1253533935546875), ![0, 7, 3]),
      ((-12269667553034404626432/50141357421875), ![0, 7, 2]),
      ((176808898046938054656/2005654296875), ![0, 7, 1]),
      ((-78627931928133632/2562890625), ![0, 7, 0]),
      ((-279187693387350420750336/1253533935546875), ![0, 6, 3]),
      ((5313757538751011094528/50141357421875), ![0, 6, 2]),
      ((-229717621326135427072/6016962890625), ![0, 6, 1]),
      ((306470234674429952/23066015625), ![0, 6, 0]),
      ((353495302256602701103104/6267669677734375), ![0, 5, 3]),
      ((-6728048448299537006592/250706787109375), ![0, 5, 2]),
      ((872575352435244007424/90254443359375), ![0, 5, 1]),
      ((-1164117804668944384/345990234375), ![0, 5, 0]),
      ((-2856547678546720456704/250706787109375), ![0, 4, 3]),
      ((163105345842945458176/30084814453125), ![0, 4, 2]),
      ((-190381408745735323648/97474798828125), ![0, 4, 1]),
      ((253991116045549568/373669453125), ![0, 4, 0]),
      ((499958431094881124352/250706787109375), ![0, 3, 3]),
      ((-256923082645980577792/270763330078125), ![0, 3, 2]),
      ((299888260318196924416/877273189453125), ![0, 3, 1]),
      ((-400086092591661056/3363025078125), ![0, 3, 0]),
      ((-372376691200883687424/1253533935546875), ![0, 2, 3]),
      ((574080732268029018112/4061449951171875), ![0, 2, 2]),
      ((-670084097968256843776/13159097841796875), ![0, 2, 1]),
      ((893970734897954816/50445376171875), ![0, 2, 0]),
      ((387929701618332729344/11281805419921875), ![0, 1, 3]),
      ((-1794174869984788873216/109659148681640625), ![0, 1, 2]),
      ((2094214248580218093568/355295641728515625), ![0, 1, 1]),
      ((-2793927294370316288/1362025156640625), ![0, 1, 0]),
      ((-757686641818682222706688/317300777435302734375), ![0, 0, 3]),
      ((3504300718411405280018432/3084163556671142578125), ![0, 0, 2]),
      ((-4090323980443042311643136/9992689923614501953125), ![0, 0, 1]),
      ((5456971663489044328576/38306957530517578125), ![0, 0, 0])] (fun j => x j - (r1j11_lo j : ℝ)) := by
  set y0 : ℝ := x 0 - 50 / 177 with hy0
  set y1 : ℝ := x 1 - 25 / 72 with hy1
  set y2 : ℝ := x 2 - 25 / 72 with hy2
  have e0 : x 0 = y0 + 50 / 177 := by linarith
  have e1 : x 1 = y1 + 25 / 72 := by linarith
  have e2 : x 2 = y2 + 25 / 72 := by linarith
  have h0 : ((r1j11_lo 0 : ℚ) : ℝ) = 50 / 177 := by norm_num [r1j11_lo]
  have h1 : ((r1j11_lo 1 : ℚ) : ℝ) = 25 / 72 := by norm_num [r1j11_lo]
  have h2 : ((r1j11_lo 2 : ℚ) : ℝ) = 25 / 72 := by norm_num [r1j11_lo]
  simp only [low_poly, listEvalN, Fin.prod_univ_three, e0, e1, e2, h0, h1, h2,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val', lowVec0, lowVec1, lowVec2]
  rw [low_cell_A y0, low_cell_B y1, low_cell_C y2]
  ring_nf

/-- The exact ordered-simplex moments of the shifted expansion give the integral. -/
private theorem low_integral_general (φ : ℝ) (ts0 ts1 ts2 ts3 : List (ℚ × (Fin 3 → ℕ)))
    (A0 A1 A2 A3 : ℚ)
    (e0 : listMomentFirst ts0 (50 / 177) (25 / 72) (25 / 72) (100 / 243) = A0)
    (e1 : listMomentFirst ts1 (50 / 177) (25 / 72) (25 / 72) (100 / 243) = A1)
    (e2 : listMomentFirst ts2 (50 / 177) (25 / 72) (25 / 72) (100 / 243) = A2)
    (e3 : listMomentFirst ts3 (50 / 177) (25 / 72) (25 / 72) (100 / 243) = A3) :
    (∫ x in domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)),
        (listEvalN ts0 (fun j => x j - (r1j11_lo j : ℝ)) +
          φ * listEvalN ts1 (fun j => x j - (r1j11_lo j : ℝ)) +
          φ ^ 2 * listEvalN ts2 (fun j => x j - (r1j11_lo j : ℝ)) +
          φ ^ 3 * listEvalN ts3 (fun j => x j - (r1j11_lo j : ℝ)))) =
      (A0 : ℝ) + (A1 : ℝ) * φ + (A2 : ℝ) * φ ^ 2 + (A3 : ℝ) * φ ^ 3 := by
  have hI (ts : List (ℚ × (Fin 3 → ℕ))) :
      IntegrableOn (fun x : Fin 3 → ℝ => listEvalN ts (fun j => x j - (r1j11_lo j : ℝ)))
        (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) volume := by
    apply ContinuousOn.integrableOn_compact (Wu04I1.domain_isCompact _ _)
    exact ((listEvalN_continuous ts).comp (by fun_prop)).continuousOn
  have hv (ts : List (ℚ × (Fin 3 → ℕ))) :
      (∫ x in domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)),
          listEvalN ts (fun j => x j - (r1j11_lo j : ℝ)))
        = (listMomentFirst ts (50 / 177) (25 / 72) (25 / 72) (100 / 243) : ℝ) := by
    have h := integral_listEvalFirst ts (a := (50 / 177)) (b := (25 / 72)) (c := (25 / 72))
      (d := (100 / 243)) (by norm_num) (by norm_num) (by norm_num)
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
    have hsL : ((Fin.cons ((50 / 177) : ℝ) (fun _ : Fin 2 => ((25 / 72) : ℝ))) : Fin 3 → ℝ) =
        (![(50 / 177), (25 / 72), (25 / 72)] : Fin 3 → ℝ) := by
      ext j; fin_cases j <;> rfl
    have hsH : ((Fin.cons ((25 / 72) : ℝ) (fun _ : Fin 2 => ((100 / 243) : ℝ))) : Fin 3 → ℝ) =
        (![(25 / 72), (100 / 243), (100 / 243)] : Fin 3 → ℝ) := by
      ext j; fin_cases j <;> rfl
    have hL : (![(50 / 177), (25 / 72), (25 / 72)] : Fin 3 → ℝ) = (fun j => (r1j11_lo j : ℝ)) := by
      ext j; fin_cases j <;> norm_num [r1j11_lo]
    have hH : (![(25 / 72), (100 / 243), (100 / 243)] : Fin 3 → ℝ) = (fun j => (r1j11_hi j : ℝ)) := by
      ext j; fin_cases j <;> norm_num [r1j11_hi]
    rw [hsL, hsH, hL, hH] at h
    exact h
  have ha := hI ts0
  have hb : IntegrableOn (fun x : Fin 3 → ℝ =>
      φ * listEvalN ts1 (fun j => x j - (r1j11_lo j : ℝ)))
      (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) volume := (hI ts1).const_mul φ
  have hc : IntegrableOn (fun x : Fin 3 → ℝ =>
      φ ^ 2 * listEvalN ts2 (fun j => x j - (r1j11_lo j : ℝ)))
      (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) volume := (hI ts2).const_mul (φ ^ 2)
  have hd3 : IntegrableOn (fun x : Fin 3 → ℝ =>
      φ ^ 3 * listEvalN ts3 (fun j => x j - (r1j11_lo j : ℝ)))
      (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) volume := (hI ts3).const_mul (φ ^ 3)
  have hab : IntegrableOn (fun x : Fin 3 → ℝ =>
      listEvalN ts0 (fun j => x j - (r1j11_lo j : ℝ)) +
        φ * listEvalN ts1 (fun j => x j - (r1j11_lo j : ℝ)))
      (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) volume := ha.add hb
  have habc : IntegrableOn (fun x : Fin 3 → ℝ =>
      listEvalN ts0 (fun j => x j - (r1j11_lo j : ℝ)) +
        φ * listEvalN ts1 (fun j => x j - (r1j11_lo j : ℝ)) +
        φ ^ 2 * listEvalN ts2 (fun j => x j - (r1j11_lo j : ℝ)))
      (domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ))) volume := hab.add hc
  have hi1 := MeasureTheory.integral_add habc hd3
  have hi2 := MeasureTheory.integral_add hab hc
  have hi3 := MeasureTheory.integral_add ha hb
  rw [hi1, hi2, hi3, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, hv ts0, hv ts1, hv ts2, hv ts3, e0, e1, e2, e3]
  push_cast
  ring

/-- The cubic majorant integral is below the target throughout the low window. -/
private theorem low_cubic_bound {φ : ℝ} (hlo : (2 : ℝ) ≤ φ) (hhi : φ ≤ (441 / 200 : ℝ)) :
    (((-208772234036393860975727772792914946827266489368504618650716969/1840772617727498808461602810749997875502617116159319793895866368) : ℚ) : ℝ) + (((3129655308567989884009273092314668814048650241358340003723/19106123783611613562120350553492107869235041162220542771200) : ℚ) : ℝ) * φ + (((-19713963995881295434822370741134538938029827254798699/260282123281484499815277322137052892391014087814480000) : ℚ) : ℝ) * φ ^ 2 + (((5090825238300214742810333623174502038362194021/436408021877036319111251485762116465048432525000) : ℚ) : ℝ) * φ ^ 3 ≤
      ((2294543 / 500000000) : ℝ) := by
  let P : ℝ → ℝ := fun t => (((-208772234036393860975727772792914946827266489368504618650716969/1840772617727498808461602810749997875502617116159319793895866368) : ℚ) : ℝ) + (((3129655308567989884009273092314668814048650241358340003723/19106123783611613562120350553492107869235041162220542771200) : ℚ) : ℝ) * t + (((-19713963995881295434822370741134538938029827254798699/260282123281484499815277322137052892391014087814480000) : ℚ) : ℝ) * t ^ 2 + (((5090825238300214742810333623174502038362194021/436408021877036319111251485762116465048432525000) : ℚ) : ℝ) * t ^ 3
  let W : ℝ → ℝ := fun t => (((3129655308567989884009273092314668814048650241358340003723/19106123783611613562120350553492107869235041162220542771200) : ℚ) : ℝ) + (((-19713963995881295434822370741134538938029827254798699/260282123281484499815277322137052892391014087814480000) : ℚ) : ℝ) * (t + 211 / 100) +
    (((5090825238300214742810333623174502038362194021/436408021877036319111251485762116465048432525000) : ℚ) : ℝ) * (t ^ 2 + t * (211 / 100) + (211 / 100) ^ 2)
  let B : ℝ → ℝ := fun t => (((-19713963995881295434822370741134538938029827254798699/260282123281484499815277322137052892391014087814480000) : ℚ) : ℝ) + (((5090825238300214742810333623174502038362194021/436408021877036319111251485762116465048432525000) : ℚ) : ℝ) * (t + 211 / 50)
  let a : ℝ := W (211 / 100)
  have hdiv : ∀ t : ℝ, P t - P (211 / 100) = (t - 211 / 100) * W t := by
    intro t; dsimp [P, W]; ring
  have hfac : ∀ t : ℝ, W t = a + (t - 211 / 100) * B t := by
    intro t; dsimp [a, W, B]; ring
  have hB : ∀ t : ℝ, 2 ≤ t → t ≤ (441 / 200 : ℝ) → B t ≤ -(1 / 2000 : ℝ) := by
    intro t ht1 ht2; dsimp [B]; nlinarith [ht2]
  have hkey : ∀ t : ℝ, 2 ≤ t → t ≤ (441 / 200 : ℝ) → P t - P (211 / 100) ≤ 500 * a * a := by
    intro t ht1 ht2
    have hE : P t - P (211 / 100) =
        (t - 211 / 100) * a + (t - 211 / 100) ^ 2 * B t := by
      have hd := hdiv t
      rw [hd, hfac t]; ring
    have hsq : 0 ≤ (t - 211 / 100) ^ 2 := sq_nonneg _
    have hprod : (t - 211 / 100) ^ 2 * B t ≤ (t - 211 / 100) ^ 2 * (-(1 / 2000 : ℝ)) := by
      nlinarith [hB t ht1 ht2, hsq]
    have hquad : (t - 211 / 100) * a - (t - 211 / 100) ^ 2 / 2000 ≤ 500 * a * a := by
      nlinarith [sq_nonneg ((t - 211 / 100) - 1000 * a)]
    linarith [hE, hprod, hquad]
  have hstep := hkey φ hlo hhi
  have hnum : P (211 / 100) + 500 * a * a ≤ ((2294543 / 500000000) : ℝ) := by
    dsimp [P, a, W]; norm_num
  have hgoal : P φ = (((-208772234036393860975727772792914946827266489368504618650716969/1840772617727498808461602810749997875502617116159319793895866368) : ℚ) : ℝ) + (((3129655308567989884009273092314668814048650241358340003723/19106123783611613562120350553492107869235041162220542771200) : ℚ) : ℝ) * φ + (((-19713963995881295434822370741134538938029827254798699/260282123281484499815277322137052892391014087814480000) : ℚ) : ℝ) * φ ^ 2 + (((5090825238300214742810333623174502038362194021/436408021877036319111251485762116465048432525000) : ℚ) : ℝ) * φ ^ 3 := rfl
  linarith [hstep, hnum, hgoal]

/-- The low window integral of the explicit majorant is at most the target value. -/
private theorem low_integral_bound {φ : ℝ} (hlo : (2 : ℝ) ≤ φ) (hhi : φ ≤ (441 / 200 : ℝ)) :
    (∫ x in domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)), low_poly φ x) ≤
      ((2294543 / 500000000) : ℝ) := by
  have hmain : (∫ x in domain (fun j => (r1j11_lo j : ℝ)) (fun j => (r1j11_hi j : ℝ)),
      low_poly φ x) =
      (((-208772234036393860975727772792914946827266489368504618650716969/1840772617727498808461602810749997875502617116159319793895866368) : ℚ) : ℝ) + (((3129655308567989884009273092314668814048650241358340003723/19106123783611613562120350553492107869235041162220542771200) : ℚ) : ℝ) * φ + (((-19713963995881295434822370741134538938029827254798699/260282123281484499815277322137052892391014087814480000) : ℚ) : ℝ) * φ ^ 2 + (((5090825238300214742810333623174502038362194021/436408021877036319111251485762116465048432525000) : ℚ) : ℝ) * φ ^ 3 := by
    simp only [low_poly_expansion]
    exact low_integral_general φ ([
      ((184793223597233367808649384165376/12500724887847900390625), ![6, 7, 3]),
      ((-3517154975873268831748985192448/500028995513916015625), ![6, 7, 2]),
      ((50683059900075674898618384384/20001159820556640625), ![6, 7, 1]),
      ((-2116619603996594301374038016/2400139178466796875), ![6, 7, 0]),
      ((-80030398603347279240362043899904/12500724887847900390625), ![6, 6, 3]),
      ((1523212319096630314759977172992/500028995513916015625), ![6, 6, 2]),
      ((-21949860537532773346245083136/20001159820556640625), ![6, 6, 1]),
      ((8250005956486725515582898176/21601252606201171875), ![6, 6, 0]),
      ((101331006394884437745662485856256/62503624439239501953125), ![6, 5, 3]),
      ((-1928625121713335492072794226688/2500144977569580078125), ![6, 5, 2]),
      ((27791957772437329517482082304/100005799102783203125), ![6, 5, 1]),
      ((-31337395074512077277303406592/324018789093017578125), ![6, 5, 0]),
      ((-818842143684254451474320326656/2500144977569580078125), ![6, 4, 3]),
      ((15584958496048052831558565888/100005799102783203125), ![6, 4, 2]),
      ((-224583048064089183070715904/4000231964111328125), ![6, 4, 1]),
      ((6837297666106186101721923584/349940292220458984375), ![6, 4, 0]),
      ((143315316087784081844839907328/2500144977569580078125), ![6, 3, 3]),
      ((-2727709205374491269680594944/100005799102783203125), ![6, 3, 2]),
      ((39306954056426707277053952/4000231964111328125), ![6, 3, 1]),
      ((-10770092079236088597082800128/3149462629984130859375), ![6, 3, 0]),
      ((-106743440822282829744870260736/12500724887847900390625), ![6, 2, 3]),
      ((2031639562975547685473353728/500028995513916015625), ![6, 2, 2]),
      ((-87829262888895361027407872/60003479461669921875), ![6, 2, 1]),
      ((24065188241422032850814763008/47241939449761962890625), ![6, 2, 0]),
      ((12355753409675900122640154624/12500724887847900390625), ![6, 1, 3]),
      ((-235166088558646247190167552/500028995513916015625), ![6, 1, 2]),
      ((274492849989906345960144896/1620093945465087890625), ![6, 1, 1]),
      ((-75210947794105950393224658944/1275532365143572998046875), ![6, 1, 0]),
      ((-2681410594944374539954497257472/39064765274524688720703125), ![6, 0, 3]),
      ((459315703763619712862575919104/14063315498828887939453125), ![6, 0, 2]),
      ((-536126944764630441871689121792/45565142216205596923828125), ![6, 0, 1]),
      ((146898601020714704589109369765888/35874347769662990570068359375), ![6, 0, 0]),
      ((2218435836148352195875276264046592/12500724887847900390625), ![5, 8, 3]),
      ((-42223315811465551053181698441216/500028995513916015625), ![5, 8, 2]),
      ((608448265468024186222650851328/20001159820556640625), ![5, 8, 1]),
      ((-25409940308387362019288809472/2400139178466796875), ![5, 8, 0]),
      ((554379670791700103425948152496128/12500724887847900390625), ![5, 7, 4]),
      ((-10696002076103047657332169362112512/737542768383026123046875), ![5, 7, 3]),
      ((131631530999687651469178360037376/29501710735321044921875), ![5, 7, 2]),
      ((-1787034410156327068324864196608/1180068429412841796875), ![5, 7, 1]),
      ((-2834809171071830073892929536/7200417535400390625), ![5, 7, 0]),
      ((-240091195810041837721086131699712/12500724887847900390625), ![5, 6, 4]),
      ((-27812644251163143325254657540882432/3687713841915130615234375), ![5, 6, 3]),
      ((685145097959718714022356672577536/147508553676605224609375), ![5, 6, 2]),
      ((-90997978177830114993906481364992/53103079323577880859375), ![5, 6, 1]),
      ((967301249802323980178170052608/972056367279052734375), ![5, 6, 0]),
      ((303993019184653313236987457568768/62503624439239501953125), ![5, 5, 4]),
      ((428738162905687473231772042395648/147508553676605224609375), ![5, 5, 3]),
      ((-9738168098564122843698004230144/5900342147064208984375), ![5, 5, 2]),
      ((3853923158723889550036622639104/6372369518829345703125), ![5, 5, 1]),
      ((-108988863776650561891235528704/349940292220458984375), ![5, 5, 0]),
      ((-2456526431052763354422960979968/2500144977569580078125), ![5, 4, 4]),
      ((-102273665617997142640602975830016/147508553676605224609375), ![5, 4, 3]),
      ((2265362480233772508713129607168/5900342147064208984375), ![5, 4, 2]),
      ((-24152497780294230681207990910976/172053977008392333984375), ![5, 4, 1]),
      ((24234282782435247263565479936/349940292220458984375), ![5, 4, 0]),
      ((429945948263352245534519721984/2500144977569580078125), ![5, 3, 4]),
      ((102726727548859255729607506132992/737542768383026123046875), ![5, 3, 3]),
      ((-2234171021932364336905548988416/29501710735321044921875), ![5, 3, 2]),
      ((214024763517141616581571256516608/7742428965377655029296875), ![5, 3, 1]),
      ((-1869436870529215783488603553792/141725818349285888671875), ![5, 3, 0]),
      ((-320230322466848489234610782208/12500724887847900390625), ![5, 2, 4]),
      ((-17813439862073770833549698531328/737542768383026123046875), ![5, 2, 3]),
      ((380599708815474540861869522944/29501710735321044921875), ![5, 2, 2]),
      ((-109200569573701200101005869449216/23227286896132965087890625), ![5, 2, 1]),
      ((25844411989624497103003713536/11920863225640869140625), ![5, 2, 0]),
      ((37067260229027700367920463872/12500724887847900390625), ![5, 1, 4]),
      ((7709965522400758158586274836905984/2304821151196956634521484375), ![5, 1, 3]),
      ((-4367943531491374977339595857854464/2489206843292713165283203125), ![5, 1, 2]),
      ((1251102961485273019510780914351210496/1959802331861218929290771484375), ![5, 1, 1]),
      ((-3392858774348967600646408286240768/11958115923220996856689453125), ![5, 1, 0]),
      ((-8044231784833123619863491772416/39064765274524688720703125), ![5, 0, 4]),
      ((-80077787806557897576967806386176/276578538143634796142578125), ![5, 0, 3]),
      ((133600357348829472409854177968128/896114463585376739501953125), ![5, 0, 2]),
      ((-38198818925611520423380891406958592/705528839470038814544677734375), ![5, 0, 1]),
      ((298556724411294123995391803785216/12914765197078676605224609375), ![5, 0, 0]),
      ((8844086547825659369998915756621824/12500724887847900390625), ![4, 9, 3]),
      ((-168328807751825821342571956273152/500028995513916015625), ![4, 9, 2]),
      ((2425659120714707260337779900416/20001159820556640625), ![4, 9, 1]),
      ((-101300072600988026409460957184/2400139178466796875), ![4, 9, 0]),
      ((4436871672296704391750552528093184/12500724887847900390625), ![4, 8, 4]),
      ((122742844770405822426520174184103936/737542768383026123046875), ![4, 8, 3]),
      ((-2911950136070193016505334736355328/29501710735321044921875), ![4, 8, 2]),
      ((128522214551706060622349071286272/3540205288238525390625), ![4, 8, 1]),
      ((-16003334352622312835292069888/800046392822265625), ![4, 8, 0]),
      ((554379670791700103425948152496128/12500724887847900390625), ![4, 7, 5]),
      ((-10320095346399636201746418446106624/737542768383026123046875), ![4, 7, 4]),
      ((-11028755635894355449402619121616551936/217575116672992706298828125), ![4, 7, 3]),
      ((214962976571064505628255755937251328/8703004666919708251953125), ![4, 7, 2]),
      ((-92455283886551741711446054900072448/9399245040273284912109375), ![4, 7, 1]),
      ((1061370773557390908008999944192/324018789093017578125), ![4, 7, 0]),
      ((-240091195810041837721086131699712/12500724887847900390625), ![4, 6, 5]),
      ((-79600444565404667179113144976932864/3687713841915130615234375), ![4, 6, 4]),
      ((26568383270682846377225572470226944/8703004666919708251953125), ![4, 6, 3]),
      ((-576065258179301668300099659235328/3133081680091094970703125), ![4, 6, 2]),
      ((1402697610478187490235260545794048/3383728214498382568359375), ![4, 6, 1]),
      ((179368493207376066512945152/363385557861328125), ![4, 6, 0]),
      ((303993019184653313236987457568768/62503624439239501953125), ![4, 5, 5]),
      ((1100326716137386569641034579443712/147508553676605224609375), ![4, 5, 4]),
      ((5713077926680643790459451245330432/8703004666919708251953125), ![4, 5, 3]),
      ((-6985943299167721792226162976489472/9399245040273284912109375), ![4, 5, 2]),
      ((5595528530458286021949619915718656/30453553930485443115234375), ![4, 5, 1]),
      ((-93384141048047174766357905408/349940292220458984375), ![4, 5, 0]),
      ((-2456526431052763354422960979968/2500144977569580078125), ![4, 4, 5]),
      ((-253608359366459067809740653330432/147508553676605224609375), ![4, 4, 4]),
      ((-11744401502164766742438721496285184/43515023334598541259765625), ![4, 4, 3]),
      ((288225044360519649092675231367036928/1268898080436893463134765625), ![4, 4, 2]),
      ((-89491300855928762995261644942082048/1370409926871844940185546875), ![4, 4, 1]),
      ((3218457022150152219344966254592/47241939449761962890625), ![4, 4, 0]),
      ((429945948263352245534519721984/2500144977569580078125), ![4, 3, 5]),
      ((248387229380960926410032214441984/737542768383026123046875), ![4, 3, 4]),
      ((3080569964525094121028446328979456/43515023334598541259765625), ![4, 3, 3]),
      ((-604536220934317172032555337088237568/11420082723932041168212890625), ![4, 3, 2]),
      ((200460330858932395996657136370188288/12333689341846604461669921875), ![4, 3, 1]),
      ((-6100048610750943906265355517952/425177455047857666015625), ![4, 3, 0]),
      ((-320230322466848489234610782208/12500724887847900390625), ![4, 2, 5]),
      ((-42022426159217188063464501805056/737542768383026123046875), ![4, 2, 4]),
      ((-2155984191990650162805258767321530368/135984447920620441436767578125), ![4, 2, 3]),
      ((1154799230283876999245843436408628314112/107063275536862885951995849609375), ![4, 2, 2]),
      ((-1207281450674212388218690927982098251776/346885012739435750484466552734375), ![4, 2, 1]),
      ((10551757278588832526094871552851968/3986038641073665618896484375), ![4, 2, 0]),
      ((37067260229027700367920463872/12500724887847900390625), ![4, 1, 5]),
      ((17733357578996475915270080553811968/2304821151196956634521484375), ![4, 1, 4]),
      ((428675904450089903604494693834948608/146863203754270076751708984375), ![4, 1, 3]),
      ((-210973387157977472279989249088224755712/115628337579811916828155517578125), ![4, 1, 2]),
      ((76512411206118808658476883364536123392/124878604586196870174407958984375), ![4, 1, 1]),
      ((-346337428784117068500512777961472/860984346471911773681640625), ![4, 1, 0]),
      ((-8044231784833123619863491772416/39064765274524688720703125), ![4, 0, 5]),
      ((-179434421233248265804626974998528/276578538143634796142578125), ![4, 0, 4]),
      ((-18777941400611128427871797008924672/52870753351537227630615234375), ![4, 0, 3]),
      ((8556196673071539977069592540734291968/41626201528732290058135986328125), ![4, 0, 2]),
      ((-640099938266761739988617356795445248/8991259530206174652557373046875), ![4, 0, 1]),
      ((187270343670084823329350679937024/4649315470948323577880859375), ![4, 0, 0]),
      ((10227318659097062473880765812703232/12500724887847900390625), ![3, 10, 3]),
      ((-194655756371703349554314987175936/500028995513916015625), ![3, 10, 2]),
      ((2805036862963943413038698201088/20001159820556640625), ![3, 10, 1]),
      ((-117143598389443851101470195712/2400139178466796875), ![3, 10, 0]),
      ((8844086547825659369998915756621824/12500724887847900390625), ![3, 9, 4]),
      ((232564842722027048269656094301749248/737542768383026123046875), ![3, 9, 3]),
      ((-5574130093124250713711723207983104/29501710735321044921875), ![3, 9, 2]),
      ((246229059058394059356391337885696/3540205288238525390625), ![3, 9, 1]),
      ((-31116660173158544529617321984/800046392822265625), ![3, 9, 0]),
      ((2218435836148352195875276264046592/12500724887847900390625), ![3, 8, 5]),
      ((131101920130378394357994659078209536/737542768383026123046875), ![3, 8, 4]),
      ((-8149471193444026607004042430091624448/217575116672992706298828125), ![3, 8, 3]),
      ((190395201018998948496586670040154112/26109014000759124755859375), ![3, 8, 2]),
      ((-55370309363492641932532869301796864/9399245040273284912109375), ![3, 8, 1]),
      ((-1099527222947207534118220857344/324018789093017578125), ![3, 8, 0]),
      ((184793223597233367808649384165376/12500724887847900390625), ![3, 7, 6]),
      ((-9303398822142415538815341441318912/737542768383026123046875), ![3, 7, 5]),
      ((-11166086342910401849020356712187559936/217575116672992706298828125), ![3, 7, 4]),
      ((-1549282883653164836846974467177447424/308086365208957672119140625), ![3, 7, 3]),
      ((109987342147555257960694381394526208/22182218295044952392578125), ![3, 7, 2]),
      ((-2850736177297858809981688510152704/1597119717243236572265625), ![3, 7, 1]),
      ((1883795225754418458126205321216/1049820876661376953125), ![3, 7, 0]),
      ((-80030398603347279240362043899904/12500724887847900390625), ![3, 6, 6]),
      ((-30828192963969310097042990727954432/3687713841915130615234375), ![3, 6, 5]),
      ((4252922784956916408776888521064448/1740600933383941650390625), ![3, 6, 4]),
      ((24766574416432029931093212867086778368/13863886434403095245361328125), ![3, 6, 3]),
      ((-4064876106121843316904244741224267776/4990999116385114288330078125), ![3, 6, 2]),
      ((960512476079287638972191875763535872/1796759681898641143798828125), ![3, 6, 1]),
      ((-1387758512714229122573258457088/9448387889952392578125), ![3, 6, 0]),
      ((101331006394884437745662485856256/62503624439239501953125), ![3, 5, 6]),
      ((459283414833363543457573594202112/147508553676605224609375), ![3, 5, 5]),
      ((7610118535451815929272412753887232/8703004666919708251953125), ![3, 5, 4]),
      ((-76415309660507482512770943240160411648/207958296516046428680419921875), ![3, 5, 3]),
      ((17851861606390613126419686259014238208/224594960237330142974853515625), ![3, 5, 2]),
      ((-8651331595320322325961998471241138176/80854185685438851470947265625), ![3, 5, 1]),
      ((-1916984068962185941335704338432/141725818349285888671875), ![3, 5, 0]),
      ((-818842143684254451474320326656/2500144977569580078125), ![3, 4, 6]),
      ((-108444466752243195991476840431616/147508553676605224609375), ![3, 4, 5]),
      ((-13955638877172451516320030532829184/43515023334598541259765625), ![3, 4, 4]),
      ((414585286510680340702985106996083032064/5614874005933253574371337890625), ![3, 4, 3]),
      ((-15150749482612815727979603102739202048/2021354642135971286773681640625), ![3, 4, 2]),
      ((14848313016271396279045724806007750656/727687671168949663238525390625), ![3, 4, 1]),
      ((27527052853656961537249195851776/3826597095430718994140625), ![3, 4, 0]),
      ((143315316087784081844839907328/2500144977569580078125), ![3, 3, 6]),
      ((108126854556796593175664359636992/737542768383026123046875), ![3, 3, 5]),
      ((3517420824717233514262822761005056/43515023334598541259765625), ![3, 3, 4]),
      ((-2150904830295298008947047031035967913852928/157918331416872756779193878173828125), ![3, 3, 3]),
      ((11880844612096115323185995404039155613696/56850599310074192440509796142578125), ![3, 3, 2]),
      ((-71419658123620094297198736775286213312512/20466215751626709278583526611328125), ![3, 3, 1]),
      ((-212817728695707640743762945987837952/107623043308988971710205078125), ![3, 3, 0]),
      ((-106743440822282829744870260736/12500724887847900390625), ![3, 2, 6]),
      ((-18617859310657332281987121020928/737542768383026123046875), ![3, 2, 5]),
      ((-7166726817553230865363418506124591104/407953343761861324310302734375), ![3, 2, 4]),
      ((35998808527347470132348056320482408923136/18950199770024730813503265380859375), ![3, 2, 3]),
      ((7138053305766378365144786989048360075264/20466215751626709278583526611328125), ![3, 2, 2]),
      ((3250226341496385440182965868676164616192/7367837670585615340290069580078125), ![3, 2, 1]),
      ((6074060665112387308229794982494208/12914765197078676605224609375), ![3, 2, 0]),
      ((12355753409675900122640154624/12500724887847900390625), ![3, 1, 6]),
      ((8000943832990637172212622356905984/2304821151196956634521484375), ![3, 1, 5]),
      ((1388843602233762099002853985418739712/440589611262810230255126953125), ![3, 1, 4]),
      ((-1548414668140340032048095710102807379968/20466215751626709278583526611328125), ![3, 1, 3]),
      ((-1273595828615553823511442417737315385344/7367837670585615340290069580078125), ![3, 1, 2]),
      ((-32480551125459771998520069922589507584/2652421561410821522504425048828125), ![3, 1, 1]),
      ((-1347429373274185851844515230511104/13947946412844970733642578125), ![3, 1, 0]),
      ((-2681410594944374539954497257472/39064765274524688720703125), ![3, 0, 6]),
      ((-49501586210450852879896735121408/165947122886180877685546875), ![3, 0, 5]),
      ((-11896785591277303592378928648421376/31722452010922336578369140625), ![3, 0, 4]),
      ((-69627942285384681104390038194914066432/1473567534117123068058013916015625), ![3, 0, 3]),
      ((121523252346392887080812837206640164864/2652421561410821522504425048828125), ![3, 0, 2]),
      ((-2002429007829198866892160017270317056/190974352421579149620318603515625), ![3, 0, 1]),
      ((14521748051671241493007552137088/1004252141724837892822265625), ![3, 0, 0]),
      ((-1988645294824428814365704463581184/5900342147064208984375), ![2, 10, 3]),
      ((37849730405608984635561247506432/236013685882568359375), ![2, 10, 2]),
      ((-545423834465211219201969094656/9440547435302734375), ![2, 10, 1]),
      ((3474598257314012532670726144/172810020849609375), ![2, 10, 0]),
      ((-1719683495410544877499789174898688/5900342147064208984375), ![2, 9, 4]),
      ((-56809185829457765417926500450041856/348120186676788330078125), ![2, 9, 3]),
      ((1304416774792345989755176891711488/13924807467071533203125), ![2, 9, 2]),
      ((-516714861568099234424957601579008/15038792064437255859375), ![2, 9, 1]),
      ((28008253665417920722235293696/1555290187646484375), ![2, 9, 0]),
      ((-431362523695512926975748162453504/5900342147064208984375), ![2, 8, 5]),
      ((-31305591497973917070567948379226112/348120186676788330078125), ![2, 8, 4]),
      ((714111132916217712189322138144997376/102695455069652557373046875), ![2, 8, 3]),
      ((216004191504375359638917239384571904/110911091475224761962890625), ![2, 8, 2]),
      ((24272548594362299343280494516109312/39927992931080914306640625), ![2, 8, 1]),
      ((499223934597924957649740234752/209964175332275390625), ![2, 8, 0]),
      ((-35932015699462043740570713587712/5900342147064208984375), ![2, 7, 6]),
      ((1082600713515997667940800799965184/348120186676788330078125), ![2, 7, 5]),
      ((2222209025163912974654254797482360832/102695455069652557373046875), ![2, 7, 4]),
      ((142677310842127450533631310928038330368/32718771985191304779052734375), ![2, 7, 3]),
      ((-37106371127409903591637152145841586176/11778757914668869720458984375), ![2, 7, 2]),
      ((4995783709334881219180603023999107072/4240352849280793099365234375), ![2, 7, 1]),
      ((-333730012159459876363506286592/377935515598095703125), ![2, 7, 0]),
      ((15561466395095304296737064091648/5900342147064208984375), ![2, 6, 6]),
      ((7567306278043906344795856944758784/1740600933383941650390625), ![2, 6, 5]),
      ((1622449862659295079241208159010816/20539091013930511474609375), ![2, 6, 4]),
      ((-46390013375795342843027050066098520064/58893789573344348602294921875), ![2, 6, 3]),
      ((6288551978287718924749527953595957248/21201764246403965496826171875), ![2, 6, 2]),
      ((-565955793838806284907574499792125952/2544211709568475859619140625), ![2, 6, 1]),
      ((20283786332698587276158959616/680283928076572265625), ![2, 6, 0]),
      ((-19703251243449751783878816694272/29501710735321044921875), ![2, 5, 6]),
      ((-526188836289063230142480396582912/348120186676788330078125), ![2, 5, 5]),
      ((-2994240558519681350176047139651584/4107818202786102294921875), ![2, 5, 4]),
      ((82682013352292834478014376639761219584/883406843600165229034423828125), ![2, 5, 3]),
      ((15262803063878888219607996625045159936/954079391088178447357177734375), ![2, 5, 2]),
      ((10453712295439393305645571163929182208/343468580791744241048583984375), ![2, 5, 1]),
      ((619459726932841029176972541952/30612776763445751953125), ![2, 5, 0]),
      ((159219305716382810008895619072/1180068429412841796875), ![2, 4, 6]),
      ((24305165561185770957624733335552/69624037335357666015625), ![2, 4, 5]),
      ((4448581163705935096534155246174208/20539091013930511474609375), ![2, 4, 4]),
      ((-283814908546319899484192890439988150272/23851984777204461183929443359375), ![2, 4, 3]),
      ((-90725150049875406420711319399401783296/8586714519793606026214599609375), ![2, 4, 2]),
      ((-13160302669439883081140106582229516288/3091217227125698169437255859375), ![2, 4, 1]),
      ((-1823275418825075146311726006272/275514990871011767578125), ![2, 4, 0]),
      ((-27866867017069127025385537536/1180068429412841796875), ![2, 3, 6]),
      ((-23841417565807304506179745480704/348120186676788330078125), ![2, 3, 5]),
      ((-9200367178416514563202744915591168/184851819125374603271484375), ![2, 3, 4]),
      ((802447646099500647140095896389305577242624/670837071858875470798015594482421875), ![2, 3, 3]),
      ((713592263620755289372221064586620181676032/241501345869195169487285614013671875), ![2, 3, 2]),
      ((13717287922838712765083775711296861765632/28980161504303420338474273681640625), ![2, 3, 1]),
      ((12182047038938088554147907712385024/7748859118247205963134765625), ![2, 3, 0]),
      ((20755669048777216894835884032/5900342147064208984375), ![2, 2, 6]),
      ((4039731221161006810063486058496/348120186676788330078125), ![2, 2, 5]),
      ((17349231935372924826739233762870034432/1732985804300386905670166015625), ![2, 2, 4]),
      ((55249403181188439275402779126352033349632/402502243115325282478809356689453125), ![2, 2, 3]),
      ((-321261935902973188642803112160342910697472/434702422564551305077114105224609375), ![2, 2, 2]),
      ((2170818366328260883438254571881447030784/156492872123238469827761077880859375), ![2, 2, 1]),
      ((-4621304141404985840022389309210624/13947946412844970733642578125), ![2, 2, 0]),
      ((-2402507607436980579402252288/5900342147064208984375), ![2, 1, 6]),
      ((-15367642186822540044585520932585472/9790880250284671783447265625), ![2, 1, 5]),
      ((-15641199080163312614912895337153691648/9358123343222089290618896484375), ![2, 1, 4]),
      ((-55770218978218415241217185958207081938944/434702422564551305077114105224609375), ![2, 1, 3]),
      ((26319176891181255828645579860653352255488/156492872123238469827761077880859375), ![2, 1, 2]),
      ((-1566895623663471460649804686769470253056/56337433964365849137993988037109375), ![2, 1, 1]),
      ((303033474054326306595934240895968/5021260708624189464111328125), ![2, 1, 0]),
      ((521385393461406160546707800064/18438569209575653076171875), ![2, 0, 6]),
      ((2336445785452471664082740811137024/17623584450512409210205078125), ![2, 0, 5]),
      ((625847697455885249647399113350709248/3368924403559952144622802734375), ![2, 0, 4]),
      ((5934451092242837237420231241812991377408/156492872123238469827761077880859375), ![2, 0, 3]),
      ((-1657283809574362709744307743930887172096/56337433964365849137993988037109375), ![2, 0, 2]),
      ((32388319984384366606587553380081867904/4056295245434341137935567138671875), ![2, 0, 1]),
      ((-14420726498267847436008346515764/1807653855104708207080078125), ![2, 0, 0]),
      ((6986892174226899450472363450171392/69624037335357666015625), ![1, 10, 3]),
      ((-132980972451849423697262061551616/2784961493414306640625), ![1, 10, 2]),
      ((1916288204125541203178346774528/111398459736572265625), ![1, 10, 1]),
      ((-206908960994713064710340608/34562004169921875), ![1, 10, 0]),
      ((6041923709321869725858634288594944/69624037335357666015625), ![1, 9, 4]),
      ((204626999898711870019279812808409088/4107818202786102294921875), ![1, 9, 3]),
      ((-4678740539611459304566586735591424/164312728111444091796875), ![1, 9, 2]),
      ((1852700493328813784572876118032384/177457746360359619140625), ![1, 9, 1]),
      ((-45646331750501313164213223424/8398567013291015625), ![1, 9, 0]),
      ((1515546009590931578258543767191552/69624037335357666015625), ![1, 8, 5]),
      ((112514287904456748647025764588322816/4107818202786102294921875), ![1, 8, 4]),
      ((-4233736829870680884547604534356082688/1211806369821900177001953125), ![1, 8, 3]),
      ((83194801923556749277525564664578048/1308750879407652191162109375), ![1, 8, 2]),
      ((-5234903926494154044716699679522291712/12721058547842379298095703125), ![1, 8, 1]),
      ((-242059816344281366421020082176/377935515598095703125), ![1, 8, 0]),
      ((126243287301234948320665855328256/69624037335357666015625), ![1, 7, 6]),
      ((-3488051330433060113984289371062272/4107818202786102294921875), ![1, 7, 5]),
      ((-8355176468703791441644469749196783616/1211806369821900177001953125), ![1, 7, 4]),
      ((-101013612995672018096544592937774743552/77216301885051479278564453125), ![1, 7, 3]),
      ((241968095065160344980566765562742439936/250180818107566792862548828125), ![1, 7, 2]),
      ((-98304783232365902956188975846366642176/270195283556172136291552734375), ![1, 7, 1]),
      ((2216202195996835853917975740416/8027350351303552734375), ![1, 7, 0]),
      ((-54673544879196448578268167143424/69624037335357666015625), ![1, 6, 6]),
      ((-27270213684088791144460626104942592/20539091013930511474609375), ![1, 6, 5]),
      ((6026457621151860156455639083646976/48472254792876007080078125), ![1, 6, 4]),
      ((235833700665616610779420304752689283072/694946716965463313507080078125), ![1, 6, 3]),
      ((-329140751067993727839934671234831220736/2251627362968101135762939453125), ![1, 6, 2]),
      ((214168791830111556243789013170547326976/2431757552005549226623974609375), ![1, 6, 1]),
      ((-1388486538043623047683429629952/72246153161731974609375), ![1, 6, 0]),
      ((69225262181227476133538521153536/348120186676788330078125), ![1, 5, 6]),
      ((75332575053714291221725527932928/164312728111444091796875), ![1, 5, 5]),
      ((8872519314422619351526243137748992/48472254792876007080078125), ![1, 5, 4]),
      ((-641593874569434856607513682545047764992/10424200754481949702606201171875), ![1, 5, 3]),
      ((442316281174931057101320271235116957696/33774410444521517036444091796875), ![1, 5, 2]),
      ((-1722411994680054485919988425279152324608/109429089840249715198078857421875), ![1, 5, 1]),
      ((-10008669445563069384483611869184/3251076892277938857421875), ![1, 5, 0]),
      ((-559399971423184247665182375936/13924807467071533203125), ![1, 4, 6]),
      ((-86791838287003131465655067344896/821563640557220458984375), ![1, 4, 5]),
      ((-14054668853741087460863598976303104/242361273964380035400390625), ![1, 4, 4]),
      ((3133499224468525607805286103756786630656/281453420371012641970367431640625), ![1, 4, 3]),
      ((-744010274714272129197359958282551164928/911909082002080959983990478515625), ![1, 4, 2]),
      ((2701837185607999827597526711741655810048/984861808562247436782709716796875), ![1, 4, 1]),
      ((39169831543328610470980159995904/29259692030501449716796875), ![1, 4, 0]),
      ((97907251528720548968653651968/13924807467071533203125), ![1, 3, 6]),
      ((84987882169441188088164963581952/4107818202786102294921875), ![1, 3, 5]),
      ((93393034696770388316576592953344/6795175905543365478515625), ![1, 3, 4]),
      ((-14381549580567234682485022093116251530330112/7915877447934730555416584014892578125), ![1, 3, 3]),
      ((-3255143059502600657957479013542064757407744/25647442931308526999549732208251953125), ![1, 3, 2]),
      ((-11648000478720079814043070239984876813418496/27699238365813209159513710784912109375), ![1, 3, 1]),
      ((-289183404100255075988348940023031808/822928838357853273284912109375), ![1, 3, 0]),
      ((-72922819381194954001052860416/69624037335357666015625), ![1, 2, 6]),
      ((-14375436400429805546014683168768/4107818202786102294921875), ![1, 2, 5]),
      ((-19306837966457747174661862844763471872/6816410830248188495635986328125), ![1, 2, 4]),
      ((190313719924657150520623342511359532793856/949905293752167666649990081787109375), ![1, 2, 3]),
      ((299450110075167442579166018969210743693312/3077693151757023239945967864990234375), ![1, 2, 2]),
      ((411944388765941348212168297496886061249024/9971725811692755297424935882568359375), ![1, 2, 1]),
      ((4751563418323952024086867249520344/59250876361765435676513671875), ![1, 2, 0]),
      ((8440953067200463017810591744/69624037335357666015625), ![1, 1, 6]),
      ((54585959856080857369351865432539136/115532386953359127044677734375), ![1, 1, 5]),
      ((710231244687433526388061487461040128/1472344739333608715057373046875), ![1, 1, 4]),
      ((7032861225323941067651594202804430880768/1025897717252341079981989288330078125), ![1, 1, 3]),
      ((-114153367028336942402276875984127272105984/3323908603897585099141645294189453125), ![1, 1, 2]),
      ((8889204400029568330077012277474862753728/3589821292209391907072976917724609375), ![1, 1, 1]),
      ((-1672557769385192833093691010880618/106651577451177784217724609375), ![1, 1, 0]),
      ((-1831831717205922537277942136832/217575116672992706298828125), ![1, 0, 6]),
      ((-1656605499941125437906056832352256/41591659303209285736083984375), ![1, 0, 5]),
      ((-28860942280351756867820054765043712/530044106160099137420654296875), ![1, 0, 4]),
      ((-3259808570727473503909388345685198500864/369323178210842788793516143798828125), ![1, 0, 3]),
      ((9022689382666911650255244686457659746816/1196607097403130635690992305908203125), ![1, 0, 2]),
      ((-2493291092995602659798998011885674182256/1292335665195381086546271690380859375), ![1, 0, 1]),
      ((225755942457993616452826583755829/102385514353130672849015625000), ![1, 0, 0]),
      ((-35678211727053594650738688/1253533935546875), ![0, 10, 3]),
      ((679060614146596194484224/50141357421875), ![0, 10, 2]),
      ((-9785428853338713096192/2005654296875), ![0, 10, 1]),
      ((4351636384067354624/2562890625), ![0, 10, 0]),
      ((-30852778025552252938223616/1253533935546875), ![0, 9, 4]),
      ((-1561201152787019419858501632/73958502197265625), ![0, 9, 3]),
      ((33718139765430912219611136/2958340087890625), ![0, 9, 2]),
      ((-3227997105487885516530515968/776386772666015625), ![0, 9, 1]),
      ((45161893732271783936/23066015625), ![0, 9, 0]),
      ((-7739059092930616967036928/1253533935546875), ![0, 8, 5]),
      ((-833556009280415832289050624/73958502197265625), ![0, 8, 4]),
      ((-29945212382322000889085165568/21817758148193359375), ![0, 8, 3]),
      ((7438557451606917224997589090304/5725852448411865234375), ![0, 8, 2]),
      ((-752672302129364288160019775488/2061306881428271484375), ![0, 8, 1]),
      ((25846859362066629656576/61240271484375), ![0, 8, 0]),
      ((-644654965489158989021184/1253533935546875), ![0, 7, 6]),
      ((-14550992881645306817544192/73958502197265625), ![0, 7, 5]),
      ((41744574604375499828807860224/21817758148193359375), ![0, 7, 4]),
      ((12476134811779725349593454477312/13513011778252001953125), ![0, 7, 3]),
      ((-12961847908244488451517627498496/24323421200853603515625), ![0, 7, 2]),
      ((1797040055003393097431747919872/8756431632307297265625), ![0, 7, 1]),
      ((-15697667706793100312576/144527040703125), ![0, 7, 0]),
      ((279187693387350420750336/1253533935546875), ![0, 6, 6]),
      ((209331965801073328665919488/369792510986328125), ![0, 6, 5]),
      ((26787394163935476992442368/104725239111328125), ![0, 6, 4]),
      ((-281975722192017693448339606994944/3040427650106700439453125), ![0, 6, 3]),
      ((25152626830820252738927573598208/1094553954038412158203125), ![0, 6, 2]),
      ((-8509091848743472270110648958976/394039423453828376953125), ![0, 6, 1]),
      ((-42631593756621164904448/11706690296953125), ![0, 6, 0]),
      ((-353495302256602701103104/6267669677734375), ![0, 5, 6]),
      ((-2633247614399996995043328/14791700439453125), ![0, 5, 5]),
      ((-1141136169937198700394708992/7854392933349609375), ![0, 5, 4]),
      ((-72403520083735735926178359279616/45606414751600506591796875), ![0, 5, 3]),
      ((526336168536874546263534533083136/49254927931728547119140625), ![0, 5, 2]),
      ((1133827524094475520195711991808/17731774055422276962890625), ![0, 5, 1]),
      ((2537649730228532645494784/526801063362890625), ![0, 5, 0]),
      ((2856547678546720456704/250706787109375), ![0, 4, 6]),
      ((1759802070229264768172032/44375101318359375), ![0, 4, 5]),
      ((39662520205935314327734059008/1060343046002197265625), ![0, 4, 4]),
      ((3048487294847316219700592286629888/1231373198293213677978515625), ![0, 4, 3]),
      ((-1614832395431741469647273948348416/443294351385556924072265625), ![0, 4, 2]),
      ((73875522213694524703719463780352/159585966498800492666015625), ![0, 4, 1]),
      ((-2121625873875830800365568/1580403190088671875), ![0, 4, 0]),
      ((-499958431094881124352/250706787109375), ![0, 3, 6]),
      ((-15105940285557990024544256/1996879559326171875), ![0, 3, 5]),
      ((-75582156013297413374867406848/9543087414019775390625), ![0, 3, 4]),
      ((-26874359325241956103302001503377637376/34632371201996634693145751953125), ![0, 3, 3]),
      ((10956631227007144849436859209937836032/12467653632718788489532470703125), ![0, 3, 2]),
      ((-709269244422838161626047696652223104/4488355307778763856231689453125), ![0, 3, 1]),
      ((39528319823742149379631241258/133346519163731689453125), ![0, 3, 0]),
      ((372376691200883687424/1253533935546875), ![0, 2, 6]),
      ((7460201462342661714214912/5990638677978515625), ![0, 2, 5]),
      ((131483907435573758636065170194432/89466444506435394287109375), ![0, 2, 4]),
      ((838454007690270467338958608600143872/4155884544239596163177490234375), ![0, 2, 3]),
      ((-845370526695935235749064457731030272/4488355307778763856231689453125), ![0, 2, 2]),
      ((68531580579378518898479438793196984/1615807910800354988243408203125), ![0, 2, 1]),
      ((-11120464548821770071842232269/192018987595773632812500), ![0, 2, 0]),
      ((-387929701618332729344/11281805419921875), ![0, 1, 6]),
      ((-82522449000975408849331945472/505460138454437255859375), ![0, 1, 5]),
      ((-21719475426778688064765756686336/96623760066950225830078125), ![0, 1, 4]),
      ((-40216436050732074193897929799580416/897671061555752771246337890625), ![0, 1, 3]),
      ((11341215175529761655939393457874304/323161582160070997648681640625), ![0, 1, 2]),
      ((-5480266467498698110640246620170524/581690847888127795767626953125), ![0, 1, 1]),
      ((5307628705810247975758974871/553014684275828062500000), ![0, 1, 0]),
      ((757686641818682222706688/317300777435302734375), ![0, 0, 6]),
      ((485069212600012353627455488/36393129968719482421875), ![0, 0, 5]),
      ((788971500178898944194969893888/34784553624102081298828125), ![0, 0, 4]),
      ((11660535175863004738993694296799456/1615807910800354988243408203125), ![0, 0, 3]),
      ((-2785072944474543031234772792851424/581690847888127795767626953125), ![0, 0, 2]),
      ((823769564928597084819109132573009/558423213972602683936921875000), ![0, 0, 1]),
      ((-1781699101931900239887678407/1592682290714384820000000), ![0, 0, 0])]) ([
      ((-554379670791700103425948152496128/12500724887847900390625), ![5, 7, 3]),
      ((10551464927619806495246955577344/500028995513916015625), ![5, 7, 2]),
      ((-152049179700227024695855153152/20001159820556640625), ![5, 7, 1]),
      ((2116619603996594301374038016/800046392822265625), ![5, 7, 0]),
      ((240091195810041837721086131699712/12500724887847900390625), ![5, 6, 3]),
      ((-4569636957289890944279931518976/500028995513916015625), ![5, 6, 2]),
      ((65849581612598320038735249408/20001159820556640625), ![5, 6, 1]),
      ((-8250005956486725515582898176/7200417535400390625), ![5, 6, 0]),
      ((-303993019184653313236987457568768/62503624439239501953125), ![5, 5, 3]),
      ((5785875365140006476218382680064/2500144977569580078125), ![5, 5, 2]),
      ((-83375873317311988552446246912/100005799102783203125), ![5, 5, 1]),
      ((31337395074512077277303406592/108006263031005859375), ![5, 5, 0]),
      ((2456526431052763354422960979968/2500144977569580078125), ![5, 4, 3]),
      ((-46754875488144158494675697664/100005799102783203125), ![5, 4, 2]),
      ((673749144192267549212147712/4000231964111328125), ![5, 4, 1]),
      ((-6837297666106186101721923584/116646764073486328125), ![5, 4, 0]),
      ((-429945948263352245534519721984/2500144977569580078125), ![5, 3, 3]),
      ((8183127616123473809041784832/100005799102783203125), ![5, 3, 2]),
      ((-117920862169280121831161856/4000231964111328125), ![5, 3, 1]),
      ((10770092079236088597082800128/1049820876661376953125), ![5, 3, 0]),
      ((320230322466848489234610782208/12500724887847900390625), ![5, 2, 3]),
      ((-6094918688926643056420061184/500028995513916015625), ![5, 2, 2]),
      ((87829262888895361027407872/20001159820556640625), ![5, 2, 1]),
      ((-24065188241422032850814763008/15747313149920654296875), ![5, 2, 0]),
      ((-37067260229027700367920463872/12500724887847900390625), ![5, 1, 3]),
      ((705498265675938741570502656/500028995513916015625), ![5, 1, 2]),
      ((-274492849989906345960144896/540031315155029296875), ![5, 1, 1]),
      ((75210947794105950393224658944/425177455047857666015625), ![5, 1, 0]),
      ((8044231784833123619863491772416/39064765274524688720703125), ![5, 0, 3]),
      ((-459315703763619712862575919104/4687771832942962646484375), ![5, 0, 2]),
      ((536126944764630441871689121792/15188380738735198974609375), ![5, 0, 1]),
      ((-146898601020714704589109369765888/11958115923220996856689453125), ![5, 0, 0]),
      ((-4436871672296704391750552528093184/12500724887847900390625), ![4, 8, 3]),
      ((84446631622931102106363396882432/500028995513916015625), ![4, 8, 2]),
      ((-1216896530936048372445301702656/20001159820556640625), ![4, 8, 1]),
      ((50819880616774724038577618944/2400139178466796875), ![4, 8, 0]),
      ((-1108759341583400206851896304992256/12500724887847900390625), ![4, 7, 4]),
      ((25883506114638850782235677922689024/737542768383026123046875), ![4, 7, 3]),
      ((-348749467662961698154477887946752/29501710735321044921875), ![4, 7, 2]),
      ((4805948748439493457102258569216/1180068429412841796875), ![4, 7, 1]),
      ((9161218782799539707330953216/21601252606201171875), ![4, 7, 0]),
      ((480182391620083675442172263399424/12500724887847900390625), ![4, 6, 4]),
      ((45899372005391721465048650024484864/3687713841915130615234375), ![4, 6, 3]),
      ((-1185177587695888605070410563715072/147508553676605224609375), ![4, 6, 2]),
      ((157988296392733759140357403049984/53103079323577880859375), ![4, 6, 1]),
      ((-1781662770538421586921275785216/972056367279052734375), ![4, 6, 0]),
      ((-607986038369306626473974915137536/62503624439239501953125), ![4, 5, 4]),
      ((-758960069594126187544150001319936/147508553676605224609375), ![4, 5, 3]),
      ((17601283995462502847880791851008/5900342147064208984375), ![4, 5, 2]),
      ((-6978307425921299200239340617728/6372369518829345703125), ![4, 5, 1]),
      ((204035242456590241942992846848/349940292220458984375), ![4, 5, 0]),
      ((4913052862105526708845921959936/2500144977569580078125), ![4, 4, 4]),
      ((184644918021446434030093999276032/147508553676605224609375), ![4, 4, 3]),
      ((-4151923885910821511103655182336/5900342147064208984375), ![4, 4, 2]),
      ((44325664677702881149881734397952/172053977008392333984375), ![4, 4, 1]),
      ((-410866939838737362443302862848/3149462629984130859375), ![4, 4, 0]),
      ((-859891896526704491069039443968/2500144977569580078125), ![4, 3, 4]),
      ((-188036663212050307068349051305984/737542768383026123046875), ![4, 3, 3]),
      ((4136849605711578693120747896832/29501710735321044921875), ![4, 3, 2]),
      ((-396708372885854250782704025993216/7742428965377655029296875), ![4, 3, 1]),
      ((3539216313742084585569422147584/141725818349285888671875), ![4, 3, 0]),
      ((640460644933696978469221564416/12500724887847900390625), ![4, 2, 4]),
      ((33032421093050389555244911558656/737542768383026123046875), ![4, 2, 3]),
      ((-711819289364182297701817253888/29501710735321044921875), ![4, 2, 2]),
      ((204395116381088868098172289810432/23227286896132965087890625), ![4, 2, 1]),
      ((-5263029932162130362104706760704/1275532365143572998046875), ![4, 2, 0]),
      ((-74134520458055400735840927744/12500724887847900390625), ![4, 1, 4]),
      ((-14481451510646445778343544873811968/2304821151196956634521484375), ![4, 1, 3]),
      ((8253612857930838705558730915708928/2489206843292713165283203125), ![4, 1, 2]),
      ((-2365415198996083921498649777502420992/1959802331861218929290771484375), ![4, 1, 1]),
      ((19485733428405210442410340917444608/35874347769662990570068359375), ![4, 1, 0]),
      ((16088463569666247239726983544832/39064765274524688720703125), ![4, 0, 4]),
      ((152334794711194702745734995771392/276578538143634796142578125), ![4, 0, 3]),
      ((-255143677473863927357065738059776/896114463585376739501953125), ![4, 0, 2]),
      ((72977818102305654415672745828286464/705528839470038814544677734375), ![4, 0, 1]),
      ((-575327639349177168920364845105152/12914765197078676605224609375), ![4, 0, 0]),
      ((-8844086547825659369998915756621824/12500724887847900390625), ![3, 9, 3]),
      ((168328807751825821342571956273152/500028995513916015625), ![3, 9, 2]),
      ((-2425659120714707260337779900416/20001159820556640625), ![3, 9, 1]),
      ((101300072600988026409460957184/2400139178466796875), ![3, 9, 0]),
      ((-4436871672296704391750552528093184/12500724887847900390625), ![3, 8, 4]),
      ((-68822529308466706554551653877415936/737542768383026123046875), ![3, 8, 3]),
      ((1885688987874849761740501788131328/29501710735321044921875), ![3, 8, 2]),
      ((-84156195194662630376947446710272/3540205288238525390625), ![3, 8, 1]),
      ((337879443750298456015268478976/21601252606201171875), ![3, 8, 0]),
      ((-554379670791700103425948152496128/12500724887847900390625), ![3, 7, 5]),
      ((23794601233697902604460436041498624/737542768383026123046875), ![3, 7, 4]),
      ((9485715979225316791003912193427111936/217575116672992706298828125), ![3, 7, 3]),
      ((-194337695681628032588678214428131328/8703004666919708251953125), ![3, 7, 2]),
      ((84790777752935518806531071906152448/9399245040273284912109375), ![3, 7, 1]),
      ((-3276955483864169042729632792576/972056367279052734375), ![3, 7, 0]),
      ((240091195810041837721086131699712/12500724887847900390625), ![3, 6, 5]),
      ((50422695074600971622731149805092864/3687713841915130615234375), ![3, 6, 4]),
      ((-49395820000423173062520649877028864/8703004666919708251953125), ![3, 6, 3]),
      ((5849476251483970629294108094496768/3133081680091094970703125), ![3, 6, 2]),
      ((-3510633528544075406003901288153088/3383728214498382568359375), ![3, 6, 1]),
      ((-39381111516820121493119696896/349940292220458984375), ![3, 6, 0]),
      ((-303993019184653313236987457568768/62503624439239501953125), ![3, 5, 5]),
      ((-804777947485640292882852329029632/147508553676605224609375), ![3, 5, 4]),
      ((3640870540162682489871132700704768/8703004666919708251953125), ![3, 5, 3]),
      ((1143472130409522866048684913590272/9399245040273284912109375), ![3, 5, 2]),
      ((1352005429269516592540484259282944/30453553930485443115234375), ![3, 5, 1]),
      ((459397200168299347252946665472/3149462629984130859375), ![3, 5, 0]),
      ((2456526431052763354422960979968/2500144977569580078125), ![3, 4, 5]),
      ((193901119722815514056404796178432/147508553676605224609375), ![3, 4, 4]),
      ((392863965437880838227977708765184/43515023334598541259765625), ![3, 4, 3]),
      ((-102479145700153401737818238435196928/1268898080436893463134765625), ![3, 4, 2]),
      ((16058024200056547325201225296642048/1370409926871844940185546875), ![3, 4, 1]),
      ((-5821410364572628795737585483776/141725818349285888671875), ![3, 4, 0]),
      ((-429945948263352245534519721984/2500144977569580078125), ![3, 3, 5]),
      ((-196136853723956313237434331561984/737542768383026123046875), ![3, 3, 4]),
      ((-772335300323721785265468217491456/43515023334598541259765625), ![3, 3, 3]),
      ((271806626250361426651313212456173568/11420082723932041168212890625), ![3, 3, 2]),
      ((-69169669913221665722567590871564288/12333689341846604461669921875), ![3, 3, 1]),
      ((11698762280677792464346185465856/1275532365143572998046875), ![3, 3, 0]),
      ((320230322466848489234610782208/12500724887847900390625), ![3, 2, 5]),
      ((34239050265925731727901045293056/737542768383026123046875), ![3, 2, 4]),
      ((890759859579991773292994677721530368/135984447920620441436767578125), ![3, 2, 3]),
      ((-618684691468952579622778580242228314112/107063275536862885951995849609375), ![3, 2, 2]),
      ((573831563828444955293157280314898251776/346885012739435750484466552734375), ![3, 2, 1]),
      ((-64307209569957693268425837575667712/35874347769662990570068359375), ![3, 2, 0]),
      ((-37067260229027700367920463872/12500724887847900390625), ![3, 1, 5]),
      ((-14917918976531264298783066153811968/2304821151196956634521484375), ![3, 1, 4]),
      ((-237264492467751353653732037286166528/146863203754270076751708984375), ![3, 1, 3]),
      ((131498905677613399255030006926637268992/115628337579811916828155517578125), ![3, 1, 2]),
      ((-45270677130181735481421654047296847872/124878604586196870174407958984375), ![3, 1, 1]),
      ((748620544035670694048648985837568/2582953039415735321044921875), ![3, 1, 0]),
      ((8044231784833123619863491772416/39064765274524688720703125), ![3, 0, 5]),
      ((155972078527484988580025123995648/276578538143634796142578125), ![3, 0, 4]),
      ((12746199329380486319656863545688064/52870753351537227630615234375), ![3, 0, 3]),
      ((-6102377835311473185783511780736106496/41626201528732290058135986328125), ![3, 0, 2]),
      ((2237774265135899081217199283149733888/44956297651030873262786865234375), ![3, 0, 1]),
      ((-28886456581868751457839290466304/929863094189664715576171875), ![3, 0, 0]),
      ((1719683495410544877499789174898688/5900342147064208984375), ![2, 9, 3]),
      ((-32730601507299465261055658164224/236013685882568359375), ![2, 9, 2]),
      ((471655940138970856176790536192/9440547435302734375), ![2, 9, 1]),
      ((-3004663170368288918924689408/172810020849609375), ![2, 9, 0]),
      ((862725047391025853951496324907008/5900342147064208984375), ![2, 8, 4]),
      ((179399158404381931442457192431616/3253459688568115234375), ![2, 8, 3]),
      ((-477310618263234581576369439768576/13924807467071533203125), ![2, 8, 2]),
      ((190324225373904960294213822447616/15038792064437255859375), ![2, 8, 1]),
      ((-11571304058601221408992264192/1555290187646484375), ![2, 8, 0]),
      ((107796047098386131221712140763136/5900342147064208984375), ![2, 7, 5]),
      ((-3173941013862314799431831380819968/348120186676788330078125), ![2, 7, 4]),
      ((-1997432599936628751411448161692024832/102695455069652557373046875), ![2, 7, 3]),
      ((357813118772469350711846181351194624/36970363825074920654296875), ![2, 7, 2]),
      ((-154929508035868769738193413901123584/39927992931080914306640625), ![2, 7, 1]),
      ((95126932947818339901334618112/69988058444091796875), ![2, 7, 0]),
      ((-46684399185285912890211192274944/5900342147064208984375), ![2, 6, 5]),
      ((-12950283779049936578494941068525568/1740600933383941650390625), ![2, 6, 4]),
      ((34558913118435628818614328307482624/20539091013930511474609375), ![2, 6, 3]),
      ((-23810943678580993045425291381440512/66546654885134857177734375), ![2, 6, 2]),
      ((19795699483555709593693538842836992/71870387275945645751953125), ![2, 6, 1]),
      ((5743452940156384550204735488/41992835066455078125), ![2, 6, 0]),
      ((59109753730349255351636450082816/29501710735321044921875), ![2, 5, 5]),
      ((941749592679847632753563013218304/348120186676788330078125), ![2, 5, 4]),
      ((359261790220200148036814439972864/4107818202786102294921875), ![2, 5, 3]),
      ((-7941800517039433430973848586551296/39927992931080914306640625), ![2, 5, 2]),
      ((4692413308046165904687865903710208/129366697096702162353515625), ![2, 5, 1]),
      ((-20086656024925841437736566784/226761309358857421875), ![2, 5, 0]),
      ((-477657917149148430026686857216/1180068429412841796875), ![2, 4, 5]),
      ((-44140478442602204540642739093504/69624037335357666015625), ![2, 4, 4]),
      ((-1359567277188103534370181724766208/20539091013930511474609375), ![2, 4, 3]),
      ((366981343329811722315290901924020224/5390279045695923431396484375), ![2, 4, 2]),
      ((-102238372537356484747692888958173184/5821501369351597305908203125), ![2, 4, 1]),
      ((237482133565106966592237862912/10204258921148583984375), ![2, 4, 0]),
      ((83600601051207381076156612608/1180068429412841796875), ![2, 3, 5]),
      ((43771224361407439240213360017408/348120186676788330078125), ![2, 3, 4]),
      ((1228260454558406935009875466387456/61617273041791534423828125), ![2, 3, 3]),
      ((-810189286244188108191173693044424704/48512511411263310882568359375), ![2, 3, 2]),
      ((252982833877998904217673398289956864/52393512324164375753173828125), ![2, 3, 1]),
      ((-152778694883244742016378077184/30612776763445751953125), ![2, 3, 0]),
      ((-62267007146331650684507652096/5900342147064208984375), ![2, 2, 5]),
      ((-7496776928774165568668294971392/348120186676788330078125), ![2, 2, 4]),
      ((-314446634826011095580928434310742016/64184659418532848358154296875), ![2, 2, 3]),
      ((1619205914851869653951382349683355549696/454804794480593539524078369140625), ![2, 2, 2]),
      ((-1637886350027299140214666096832159940608/1473567534117123068058013916015625), ![2, 2, 1]),
      ((2423246674823881759218895945990144/2582953039415735321044921875), ![2, 2, 0]),
      ((7207522822310941738206756864/5900342147064208984375), ![2, 1, 5]),
      ((9612779722369187503099076461723648/3263626750094890594482421875), ![2, 1, 4]),
      ((3031923133753572200947732311940530176/3119374447740696430206298828125), ![2, 1, 3]),
      ((-1546387765619484733353374914877308534784/2455945890195205113430023193359375), ![2, 1, 2]),
      ((551657107215519623087421464342266118144/2652421561410821522504425048828125), ![2, 1, 1]),
      ((-676937019890904828063080047050752/4649315470948323577880859375), ![2, 1, 0]),
      ((-1564156180384218481640123400192/18438569209575653076171875), ![2, 0, 5]),
      ((-1478589946278991550466725601345536/5874528150170803070068359375), ![2, 0, 4]),
      ((-28294653233274749239143172337041408/224594960237330142974853515625), ![2, 0, 3]),
      ((524445542088180942433944566471458816/7073124163762190726678466796875), ![2, 0, 2]),
      ((-4870095173226090464927873724720275456/190974352421579149620318603515625), ![2, 0, 1]),
      ((25003172736273086832964403296384/1673753569541396488037109375), ![2, 0, 0]),
      ((-6041923709321869725858634288594944/69624037335357666015625), ![1, 9, 3]),
      ((114995461545735174823441084710912/2784961493414306640625), ![1, 9, 2]),
      ((-1657112611113259213442563178496/111398459736572265625), ![1, 9, 1]),
      ((178924781710036575302189056/34562004169921875), ![1, 9, 0]),
      ((-3031092019181863156517087534383104/69624037335357666015625), ![1, 8, 4]),
      ((-69967516570390343871583364333961216/4107818202786102294921875), ![1, 8, 3]),
      ((1725046339701069679900272799776768/164312728111444091796875), ![1, 8, 2]),
      ((-687385371038560717169686885695488/177457746360359619140625), ![1, 8, 1]),
      ((18912644846006273928926855168/8398567013291015625), ![1, 8, 0]),
      ((-378729861903704844961997565984768/69624037335357666015625), ![1, 7, 5]),
      ((10520201119953001557495502124089344/4107818202786102294921875), ![1, 7, 4]),
      ((7609741680431071844669273500198895616/1211806369821900177001953125), ![1, 7, 3]),
      ((-1354855845642909473369485663862259712/436250293135884063720703125), ![1, 7, 2]),
      ((5239764447575512884133419353771081728/4240352849280793099365234375), ![1, 7, 1]),
      ((-162313146591496836950333063168/377935515598095703125), ![1, 7, 0]),
      ((164020634637589345734804501430272/69624037335357666015625), ![1, 6, 5]),
      ((46866022245281115773594644128989184/20539091013930511474609375), ![1, 6, 4]),
      ((-6443525141995103752869993454239744/9694450958575201416015625), ![1, 6, 3]),
      ((5677626400398735733610282083155968/31410021105783652587890625), ![1, 6, 2]),
      ((-33159024302422323022485327982886912/305305405148217103154296875), ![1, 6, 1]),
      ((-4469133667205270537529982976/136056785615314453125), ![1, 6, 0]),
      ((-207675786543682428400615563460608/348120186676788330078125), ![1, 5, 5]),
      ((-675589769394334486085817732169728/821563640557220458984375), ![1, 5, 4]),
      ((579500547651292857055454227857408/48472254792876007080078125), ![1, 5, 3]),
      ((19821199760306405528904230909247488/471150316586754788818359375), ![1, 5, 2]),
      ((-21321996728827004064809158046646272/4579581077223256547314453125), ![1, 5, 1]),
      ((30105893660722202170775044096/1224511070537830078125), ![1, 5, 0]),
      ((1678199914269552742995547127808/13924807467071533203125), ![1, 4, 5]),
      ((157879328096423814208919533780992/821563640557220458984375), ![1, 4, 4]),
      ((3005481207910073562452671651119104/242361273964380035400390625), ![1, 4, 3]),
      ((-1080074835549559354121347879625818112/63605292739211896490478515625), ![1, 4, 2]),
      ((2504432383440807764837462015976931328/618243445425139633887451171875), ![1, 4, 1]),
      ((-363129946757874767511597088768/55102998174202353515625), ![1, 4, 0]),
      ((-293721754586161646905960955904/13924807467071533203125), ![1, 3, 5]),
      ((-156232738998913435950084368891904/4107818202786102294921875), ![1, 3, 4]),
      ((-10291583024716021433180155516289024/2181251465679420318603515625), ![1, 3, 3]),
      ((2533785725557319983706964965690703872/572447634652907068414306640625), ![1, 3, 2]),
      ((-6911333515360665751339628254900256768/5564191008826256704987060546875), ![1, 3, 1]),
      ((709306244561880984715167531008/495926983567821181640625), ![1, 3, 0]),
      ((218768458143584862003158581248/69624037335357666015625), ![1, 2, 5]),
      ((26703669679599984232663389044736/4107818202786102294921875), ![1, 2, 4]),
      ((26363006841891659477294559378450415616/20449232490744565486907958984375), ![1, 2, 3]),
      ((-5282291036457865134766932153507195650048/5366696574871003766384124755859375), ![1, 2, 2]),
      ((15849487036109670915747298815763676659712/52164290707746156609253692626953125), ![1, 2, 1]),
      ((-3790261829326501946365097519292416/13947946412844970733642578125), ![1, 2, 0]),
      ((-25322859201601389053431775232/69624037335357666015625), ![1, 1, 5]),
      ((-11389689552569046510966738736119808/12836931883706569671630859375), ![1, 1, 4]),
      ((-6000161222484105159211967921227563008/22085171090004130725860595703125), ![1, 1, 3]),
      ((1041031336518853420570548592493639696384/5796032300860684067694854736328125), ![1, 1, 2]),
      ((-3330338211740358895521863651581079760896/56337433964365849137993988037109375), ![1, 1, 1]),
      ((213836696873688637850426858158144/5021260708624189464111328125), ![1, 1, 0]),
      ((5495495151617767611833826410496/217575116672992706298828125), ![1, 0, 5]),
      ((349621182215340241299134167908352/4621295478134365081787109375), ![1, 0, 4]),
      ((290025688749079482824974589028663296/7950661592401487061309814453125), ![1, 0, 3]),
      ((-45121831624241037463054294572930326528/2086571628309846264370147705078125), ![1, 0, 2]),
      ((150724162380406588493585415763781698304/20281476227171705689677835693359375), ![1, 0, 1]),
      ((-7965456131809836663560922752024/1807653855104708207080078125), ![1, 0, 0]),
      ((30852778025552252938223616/1253533935546875), ![0, 9, 3]),
      ((-587218511803206460243968/50141357421875), ![0, 9, 2]),
      ((8461961787954947948544/2005654296875), ![0, 9, 1]),
      ((-3763082982764576768/2562890625), ![0, 9, 0]),
      ((15478118185861233934073856/1253533935546875), ![0, 8, 4]),
      ((616293072039320965531828224/73958502197265625), ![0, 8, 3]),
      ((-13738531154587344124772352/2958340087890625), ![0, 8, 2]),
      ((1319032546300884177152638976/776386772666015625), ![0, 8, 1]),
      ((-19550952169303703552/23066015625), ![0, 8, 0]),
      ((1933964896467476967063552/1253533935546875), ![0, 7, 5]),
      ((11004226122564866811101184/73958502197265625), ![0, 7, 4]),
      ((-42480709526808676854581428224/21817758148193359375), ![0, 7, 3]),
      ((1740109056735759356897813069824/1908617482803955078125), ![0, 7, 2]),
      ((-741564462855831005098393206784/2061306881428271484375), ![0, 7, 1]),
      ((6544758844634712506368/61240271484375), ![0, 7, 0]),
      ((-837563080162051262251008/1253533935546875), ![0, 6, 5]),
      ((-379474969753857950509694976/369792510986328125), ![0, 6, 4]),
      ((-10790854347054704790339584/872710325927734375), ![0, 6, 3]),
      ((44769422172735811512430493696/687102293809423828125), ![0, 6, 2]),
      ((-8855585854737752203498356736/742070477314177734375), ![0, 6, 1]),
      ((706778582103158161408/22046497734375), ![0, 6, 0]),
      ((1060485906769808103309312/6267669677734375), ![0, 5, 5]),
      ((4869540370350321306697728/14791700439453125), ![0, 5, 4]),
      ((175796926867896154313457664/2618130977783203125), ![0, 5, 3]),
      ((-104658254963376967869714661376/2061306881428271484375), ![0, 5, 2]),
      ((103615882614421041537559298048/6678634295827599609375), ![0, 5, 1]),
      ((-2759116737371579088896/198418479609375), ![0, 5, 0]),
      ((-8569643035640161370112/250706787109375), ![0, 4, 5]),
      ((-1093007918446728328511488/14791700439453125), ![0, 4, 4]),
      ((-7020191319667421530434830336/353447682000732421875), ![0, 4, 3]),
      ((3801164063696388442505948954624/278276428992816650390625), ![0, 4, 2]),
      ((-1315015568423418030379010883584/300538543312241982421875), ![0, 4, 1]),
      ((30309334819718005587968/8928831582421875), ![0, 4, 0]),
      ((1499875293284643373056/250706787109375), ![0, 3, 5]),
      ((9439024278867291095957504/665626519775390625), ![0, 3, 4]),
      ((14482535781234024486080086016/3181029138006591796875), ![0, 3, 3]),
      ((-7442265249073417475816626847744/2504487860935349853515625), ![0, 3, 2]),
      ((2644472908522057448716059541504/2704846889810177841796875), ![0, 3, 1]),
      ((-55749926991236375953408/80359484241796875), ![0, 3, 0]),
      ((-1117130073602651062272/1253533935546875), ![0, 2, 5]),
      ((-4691211281529993542238208/1996879559326171875), ![0, 2, 4]),
      ((-3020931588071361072837684822016/3313572018756866455078125), ![0, 2, 3]),
      ((13307728782136238904349885488029696/23479573696268904876708984375), ![0, 2, 2]),
      ((-14518822084564513099484708094980608/76073818775911251800537109375), ![0, 2, 1]),
      ((280246986829370732500543816/2260110494300537109375), ![0, 2, 0]),
      ((387929701618332729344/3760601806640625), ![0, 1, 5]),
      ((52258291070204893828727963648/168486712818145751953125), ![0, 1, 4]),
      ((4866733183353839341991055048704/32207920022316741943359375), ![0, 1, 3]),
      ((-2266831340626699366134773252704256/25357939591970417266845703125), ![0, 1, 2]),
      ((841898978162737799992154832428096/27386574759328050648193359375), ![0, 1, 1]),
      ((-2954631981901119553281502/162727955589638671875), ![0, 1, 0]),
      ((-757686641818682222706688/105766925811767578125), ![0, 0, 5]),
      ((-1547979461204616874917822464/60655216614532470703125), ![0, 0, 4]),
      ((-192678974755270459843790210048/11594851208034027099609375), ![0, 0, 3]),
      ((85272020342992905196181612590592/9128858253109350216064453125), ![0, 0, 2]),
      ((-32257896705901759428184115177488/9859166913358098233349609375), ![0, 0, 1]),
      ((1358539756231659297766363/781094186830265625000), ![0, 0, 0])]) ([
      ((554379670791700103425948152496128/12500724887847900390625), ![4, 7, 3]),
      ((-10551464927619806495246955577344/500028995513916015625), ![4, 7, 2]),
      ((152049179700227024695855153152/20001159820556640625), ![4, 7, 1]),
      ((-2116619603996594301374038016/800046392822265625), ![4, 7, 0]),
      ((-240091195810041837721086131699712/12500724887847900390625), ![4, 6, 3]),
      ((4569636957289890944279931518976/500028995513916015625), ![4, 6, 2]),
      ((-65849581612598320038735249408/20001159820556640625), ![4, 6, 1]),
      ((8250005956486725515582898176/7200417535400390625), ![4, 6, 0]),
      ((303993019184653313236987457568768/62503624439239501953125), ![4, 5, 3]),
      ((-5785875365140006476218382680064/2500144977569580078125), ![4, 5, 2]),
      ((83375873317311988552446246912/100005799102783203125), ![4, 5, 1]),
      ((-31337395074512077277303406592/108006263031005859375), ![4, 5, 0]),
      ((-2456526431052763354422960979968/2500144977569580078125), ![4, 4, 3]),
      ((46754875488144158494675697664/100005799102783203125), ![4, 4, 2]),
      ((-673749144192267549212147712/4000231964111328125), ![4, 4, 1]),
      ((6837297666106186101721923584/116646764073486328125), ![4, 4, 0]),
      ((429945948263352245534519721984/2500144977569580078125), ![4, 3, 3]),
      ((-8183127616123473809041784832/100005799102783203125), ![4, 3, 2]),
      ((117920862169280121831161856/4000231964111328125), ![4, 3, 1]),
      ((-10770092079236088597082800128/1049820876661376953125), ![4, 3, 0]),
      ((-320230322466848489234610782208/12500724887847900390625), ![4, 2, 3]),
      ((6094918688926643056420061184/500028995513916015625), ![4, 2, 2]),
      ((-87829262888895361027407872/20001159820556640625), ![4, 2, 1]),
      ((24065188241422032850814763008/15747313149920654296875), ![4, 2, 0]),
      ((37067260229027700367920463872/12500724887847900390625), ![4, 1, 3]),
      ((-705498265675938741570502656/500028995513916015625), ![4, 1, 2]),
      ((274492849989906345960144896/540031315155029296875), ![4, 1, 1]),
      ((-75210947794105950393224658944/425177455047857666015625), ![4, 1, 0]),
      ((-8044231784833123619863491772416/39064765274524688720703125), ![4, 0, 3]),
      ((459315703763619712862575919104/4687771832942962646484375), ![4, 0, 2]),
      ((-536126944764630441871689121792/15188380738735198974609375), ![4, 0, 1]),
      ((146898601020714704589109369765888/11958115923220996856689453125), ![4, 0, 0]),
      ((2218435836148352195875276264046592/12500724887847900390625), ![3, 8, 3]),
      ((-42223315811465551053181698441216/500028995513916015625), ![3, 8, 2]),
      ((608448265468024186222650851328/20001159820556640625), ![3, 8, 1]),
      ((-25409940308387362019288809472/2400139178466796875), ![3, 8, 0]),
      ((554379670791700103425948152496128/12500724887847900390625), ![3, 7, 4]),
      ((-19679006000968558592474847759040512/737542768383026123046875), ![3, 7, 3]),
      ((302604342326860441901420695781376/29501710735321044921875), ![3, 7, 2]),
      ((-4250794266410005709229924548608/1180068429412841796875), ![3, 7, 1]),
      ((7190844974047391250374459392/21601252606201171875), ![3, 7, 0]),
      ((-240091195810041837721086131699712/12500724887847900390625), ![3, 6, 4]),
      ((-8360811257294012954333327426322432/3687713841915130615234375), ![3, 6, 3]),
      ((314919881512621068073751109697536/147508553676605224609375), ![3, 6, 2]),
      ((-42982658251977173298995362004992/53103079323577880859375), ![3, 6, 1]),
      ((661421791669871233308041412608/972056367279052734375), ![3, 6, 0]),
      ((303993019184653313236987457568768/62503624439239501953125), ![3, 5, 4]),
      ((231705650471189955392983875452928/147508553676605224609375), ![3, 5, 3]),
      ((-5988063695232637164667571011584/5900342147064208984375), ![3, 5, 2]),
      ((2394845375670929750368813318144/6372369518829345703125), ![3, 5, 1]),
      ((-81103893583228798212279107584/349940292220458984375), ![3, 5, 0]),
      ((-2456526431052763354422960979968/2500144977569580078125), ![3, 4, 4]),
      ((-62468839188901440138379071062016/147508553676605224609375), ![3, 4, 3]),
      ((1507760331120325496067921543168/5900342147064208984375), ![3, 4, 2]),
      ((-16193836014523070256139496062976/172053977008392333984375), ![3, 4, 1]),
      ((167408244551723048770337767424/3149462629984130859375), ![3, 4, 0]),
      ((429945948263352245534519721984/2500144977569580078125), ![3, 3, 4]),
      ((67893143777522846947875584212992/737542768383026123046875), ![3, 3, 3]),
      ((-1571186145626064375524848828416/29501710735321044921875), ![3, 3, 2]),
      ((151342455220283651820694282436608/7742428965377655029296875), ![3, 3, 1]),
      ((-13739458092490858137131155456/1324540358404541015625), ![3, 3, 0]),
      ((-320230322466848489234610782208/12500724887847900390625), ![3, 2, 4]),
      ((-12624522599879466609840727523328/737542768383026123046875), ![3, 2, 3]),
      ((281839452281940972818025938944/29501710735321044921875), ![3, 2, 2]),
      ((-81188524041074135893326971273216/23227286896132965087890625), ![3, 2, 1]),
      ((2230003615654797154145221476352/1275532365143572998046875), ![3, 2, 0]),
      ((37067260229027700367920463872/12500724887847900390625), ![3, 1, 4]),
      ((5833006454090617080928265236905984/2304821151196956634521484375), ![3, 1, 3]),
      ((-3403395121387552479098674257854464/2489206843292713165283203125), ![3, 1, 2]),
      ((977521513536348784464956811951210496/1959802331861218929290771484375), ![3, 1, 1]),
      ((-8435737887669712479003007258722304/35874347769662990570068359375), ![3, 1, 0]),
      ((-8044231784833123619863491772416/39064765274524688720703125), ![3, 0, 4]),
      ((-64436226002715712760566572384256/276578538143634796142578125), ![3, 0, 3]),
      ((109486282901239437484568942215168/896114463585376739501953125), ![3, 0, 2]),
      ((-31359179427776747561202817435697152/705528839470038814544677734375), ![3, 0, 1]),
      ((254985105464471965854554278854656/12914765197078676605224609375), ![3, 0, 0]),
      ((-431362523695512926975748162453504/5900342147064208984375), ![2, 8, 3]),
      ((8210089185562746038118663585792/236013685882568359375), ![2, 8, 2]),
      ((-118309384952115813987737665536/9440547435302734375), ![2, 8, 1]),
      ((753684670164031924300939264/172810020849609375), ![2, 8, 0]),
      ((-107796047098386131221712140763136/5900342147064208984375), ![2, 7, 4]),
      ((3100079887176636595041260361744384/348120186676788330078125), ![2, 7, 3]),
      ((-45014342504748802048161094828032/13924807467071533203125), ![2, 7, 2]),
      ((5645844735117176544543694127104/5012930688145751953125), ![2, 7, 1]),
      ((-19685828461938743384735744/1555290187646484375), ![2, 7, 0]),
      ((46684399185285912890211192274944/5900342147064208984375), ![2, 6, 4]),
      ((3198648723968154122602311302774784/1740600933383941650390625), ![2, 6, 3]),
      ((-91171978342337954825125056479232/69624037335357666015625), ![2, 6, 2]),
      ((110163658433426778965672288321536/225581880966558837890625), ![2, 6, 1]),
      ((-23391480901887255618305130496/69988058444091796875), ![2, 6, 0]),
      ((-59109753730349255351636450082816/29501710735321044921875), ![2, 5, 4]),
      ((-304932676492505575079684836687872/348120186676788330078125), ![2, 5, 3]),
      ((7337953840184257351054635565056/13924807467071533203125), ![2, 5, 2]),
      ((-26264246595006651086750470897664/135349128579935302734375), ![2, 5, 1]),
      ((13747932099560118346760323072/125978505199365234375), ![2, 5, 0]),
      ((477657917149148430026686857216/1180068429412841796875), ![2, 4, 4]),
      ((15365460201647096208411278180352/69624037335357666015625), ![2, 4, 3]),
      ((-354437674676409586537721757696/2784961493414306640625), ![2, 4, 2]),
      ((34131271244415438004023877173248/730885294331650634765625), ![2, 4, 1]),
      ((-5590889440843438997245001728/226761309358857421875), ![2, 4, 0]),
      ((-83600601051207381076156612608/1180068429412841796875), ![2, 3, 4]),
      ((-16018196025392964961887483592704/348120186676788330078125), ![2, 3, 3]),
      ((1077358279197723593616104882176/41774422401214599609375), ![2, 3, 2]),
      ((-310467465825468647004599656382464/32889838244924278564453125), ![2, 3, 1]),
      ((48530882100004413099426709504/10204258921148583984375), ![2, 3, 0]),
      ((62267007146331650684507652096/5900342147064208984375), ![2, 2, 4]),
      ((2874360194065310707146131767296/348120186676788330078125), ![2, 2, 3]),
      ((-565093581761685283960596201472/125323267203643798828125), ![2, 2, 2]),
      ((162466183423347880702321369284608/98669514734772835693359375), ![2, 2, 1]),
      ((-679885273914183673396068352/858302152246142578125), ![2, 2, 0]),
      ((-7207522822310941738206756864/5900342147064208984375), ![2, 1, 4]),
      ((-3857917257915834961612631990861824/3263626750094890594482421875), ![2, 1, 3]),
      ((6657908791960025515490693519245312/10574150670307445526123046875), ![2, 1, 2]),
      ((-1909766432816439072801041586866618368/8325240305746458011627197265625), ![2, 1, 1]),
      ((271710560964112958399987972046848/2582953039415735321044921875), ![2, 1, 0]),
      ((1564156180384218481640123400192/18438569209575653076171875), ![2, 0, 4]),
      ((620734107105511436850710391554048/5874528150170803070068359375), ![2, 0, 3]),
      ((-1045752216824374709541763939303424/19033471206553401947021484375), ![2, 0, 2]),
      ((299281168897890841874637813696167936/14985432550343624420928955078125), ![2, 0, 1]),
      ((-40502877823389814934588608741376/4649315470948323577880859375), ![2, 0, 0]),
      ((1515546009590931578258543767191552/69624037335357666015625), ![1, 8, 3]),
      ((-28845268701061969339282983223296/2784961493414306640625), ![1, 8, 2]),
      ((415667348023728328608703315968/111398459736572265625), ![1, 8, 1]),
      ((-44881192147328474911080448/34562004169921875), ![1, 8, 0]),
      ((378729861903704844961997565984768/69624037335357666015625), ![1, 7, 4]),
      ((-10576248248606822773038136134991872/4107818202786102294921875), ![1, 7, 3]),
      ((152147225550600270410495249350656/164312728111444091796875), ![1, 7, 2]),
      ((-19057159506841744221125457477632/59152582120119873046875), ![1, 7, 1]),
      ((-2278671047550790845595648/2799522337763671875), ![1, 7, 0]),
      ((-164020634637589345734804501430272/69624037335357666015625), ![1, 6, 4]),
      ((-11921403438295858113807409943150592/20539091013930511474609375), ![1, 6, 3]),
      ((333328056071575118268833218953216/821563640557220458984375), ![1, 6, 2]),
      ((-402228125026806478901805546733568/2661866195405394287109375), ![1, 6, 1]),
      ((12786482331949498935120232448/125978505199365234375), ![1, 6, 0]),
      ((207675786543682428400615563460608/348120186676788330078125), ![1, 5, 4]),
      ((221190912982954603845752545345536/821563640557220458984375), ![1, 5, 3]),
      ((-5287954636075189880588146311168/32862545622288818359375), ![1, 5, 2]),
      ((18916606797374916725145224609792/319423943448647314453125), ![1, 5, 1]),
      ((-498803233303613241288556544/15117420623923828125), ![1, 5, 0]),
      ((-1678199914269552742995547127808/13924807467071533203125), ![1, 4, 4]),
      ((-55383141331838234020873865527296/821563640557220458984375), ![1, 4, 3]),
      ((1271891448249291443876667588608/32862545622288818359375), ![1, 4, 2]),
      ((-122432674126446602774337242005504/8624446473113477490234375), ![1, 4, 1]),
      ((3037830252494930932865695744/408170356845943359375), ![1, 4, 0]),
      ((293721754586161646905960955904/13924807467071533203125), ![1, 3, 4]),
      ((57501831489503307635673847037952/4107818202786102294921875), ![1, 3, 3]),
      ((-11565149535253884638252933054464/1478814553002996826171875), ![1, 3, 2]),
      ((1110611020137586197400232847736832/388100091290106487060546875), ![1, 3, 1]),
      ((-26336098194513154525418749952/18367666058067451171875), ![1, 3, 0]),
      ((-218768458143584862003158581248/69624037335357666015625), ![1, 2, 4]),
      ((-10281030157910551827282728583168/4107818202786102294921875), ![1, 2, 3]),
      ((6049855630494002719131988656128/4436443659008990478515625), ![1, 2, 2]),
      ((-579663461289358194101681876107264/1164300273870319461181640625), ![1, 2, 1]),
      ((13142031952306810328741576704/55102998174202353515625), ![1, 2, 0]),
      ((25322859201601389053431775232/69624037335357666015625), ![1, 1, 4]),
      ((13752177459333421696448566984179712/38510795651119709014892578125), ![1, 1, 3]),
      ((-71090365743440380976314571101831168/374324933728883571624755859375), ![1, 1, 2]),
      ((6796251783482496964415924513521270784/98237835607808204537200927734375), ![1, 1, 1]),
      ((-147045481042974774456866126004224/4649315470948323577880859375), ![1, 1, 0]),
      ((-5495495151617767611833826410496/217575116672992706298828125), ![1, 0, 4]),
      ((-441121593350916009888748175097856/13863886434403095245361328125), ![1, 0, 3]),
      ((2227353820874482302897179215396864/134756976142398085784912109375), ![1, 0, 2]),
      ((-212460797864730156793689656728543232/35365620818810953633392333984375), ![1, 0, 1]),
      ((175081910373101455695852565376/66950142781655859521484375), ![1, 0, 0]),
      ((-7739059092930616967036928/1253533935546875), ![0, 8, 3]),
      ((147296906604132113055744/50141357421875), ![0, 8, 2]),
      ((-2122584302290942820352/2005654296875), ![0, 8, 1]),
      ((943925423866118144/2562890625), ![0, 8, 0]),
      ((-1933964896467476967063552/1253533935546875), ![0, 7, 4]),
      ((21644526399806186830430208/73958502197265625), ![0, 7, 3]),
      ((-160978219882531661021184/2958340087890625), ![0, 7, 2]),
      ((4235492569194700224856064/258795590888671875), ![0, 7, 1]),
      ((607444508937814016/23066015625), ![0, 7, 0]),
      ((837563080162051262251008/1253533935546875), ![0, 6, 4]),
      ((130954042104495915021631488/369792510986328125), ![0, 6, 3]),
      ((-3035911926992588320538624/14791700439453125), ![0, 6, 2]),
      ((877423386694004713755508736/11645801589990234375), ![0, 6, 1]),
      ((-41614577916251734016/1037970703125), ![0, 6, 0]),
      ((-1060485906769808103309312/6267669677734375), ![0, 5, 4]),
      ((-1839337897500651628265472/14791700439453125), ![0, 5, 3]),
      ((40512958138443173462016/591668017578125), ![0, 5, 2]),
      ((-34969040300372081374134272/1397496190798828125), ![0, 5, 1]),
      ((4566639046901628928/373669453125), ![0, 5, 0]),
      ((8569643035640161370112/250706787109375), ![0, 4, 4]),
      ((426213766664191888850944/14791700439453125), ![0, 4, 3]),
      ((-747161739431450742095872/47925109423828125), ![0, 4, 2]),
      ((214628819756926047468126208/37732397151568359375), ![0, 4, 1]),
      ((-9043974497918517248/3363025078125), ![0, 4, 0]),
      ((-1499875293284643373056/250706787109375), ![0, 3, 4]),
      ((-3772108272176592167370752/665626519775390625), ![0, 3, 3]),
      ((6524819590468125197336576/2156629924072265625), ![0, 3, 2]),
      ((-1871993390392842094131544064/1697957871820576171875), ![0, 3, 1]),
      ((76862467538665078784/151336128515625), ![0, 3, 0]),
      ((1117130073602651062272/1253533935546875), ![0, 2, 4]),
      ((1922221100717325370261504/1996879559326171875), ![0, 2, 3]),
      ((-3280485817583017920561152/6469889772216796875), ![0, 2, 2]),
      ((939991701812856538428080128/5093873615461728515625), ![0, 2, 1]),
      ((-112670498893744635904/1362025156640625), ![0, 2, 0]),
      ((-387929701618332729344/3760601806640625), ![0, 1, 4]),
      ((-21994133139434378808123981824/168486712818145751953125), ![0, 1, 3]),
      ((37004224674555101215057805312/545896949530792236328125), ![0, 1, 2]),
      ((-10588788493802910896558326458368/429795586304583343505859375), ![0, 1, 1]),
      ((410483912906501126039008/38306957530517578125), ![0, 1, 0]),
      ((757686641818682222706688/105766925811767578125), ![0, 0, 4]),
      ((670612859409171981698367488/60655216614532470703125), ![0, 0, 3]),
      ((-1111277729588504713993048064/196522901831085205078125), ![0, 0, 2]),
      ((317525014301520590625533511296/154726411069650003662109375), ![0, 0, 1]),
      ((-11900046139803668799092/13790504710986328125), ![0, 0, 0])]) ([
      ((-184793223597233367808649384165376/12500724887847900390625), ![3, 7, 3]),
      ((3517154975873268831748985192448/500028995513916015625), ![3, 7, 2]),
      ((-50683059900075674898618384384/20001159820556640625), ![3, 7, 1]),
      ((2116619603996594301374038016/2400139178466796875), ![3, 7, 0]),
      ((80030398603347279240362043899904/12500724887847900390625), ![3, 6, 3]),
      ((-1523212319096630314759977172992/500028995513916015625), ![3, 6, 2]),
      ((21949860537532773346245083136/20001159820556640625), ![3, 6, 1]),
      ((-8250005956486725515582898176/21601252606201171875), ![3, 6, 0]),
      ((-101331006394884437745662485856256/62503624439239501953125), ![3, 5, 3]),
      ((1928625121713335492072794226688/2500144977569580078125), ![3, 5, 2]),
      ((-27791957772437329517482082304/100005799102783203125), ![3, 5, 1]),
      ((31337395074512077277303406592/324018789093017578125), ![3, 5, 0]),
      ((818842143684254451474320326656/2500144977569580078125), ![3, 4, 3]),
      ((-15584958496048052831558565888/100005799102783203125), ![3, 4, 2]),
      ((224583048064089183070715904/4000231964111328125), ![3, 4, 1]),
      ((-6837297666106186101721923584/349940292220458984375), ![3, 4, 0]),
      ((-143315316087784081844839907328/2500144977569580078125), ![3, 3, 3]),
      ((2727709205374491269680594944/100005799102783203125), ![3, 3, 2]),
      ((-39306954056426707277053952/4000231964111328125), ![3, 3, 1]),
      ((10770092079236088597082800128/3149462629984130859375), ![3, 3, 0]),
      ((106743440822282829744870260736/12500724887847900390625), ![3, 2, 3]),
      ((-2031639562975547685473353728/500028995513916015625), ![3, 2, 2]),
      ((87829262888895361027407872/60003479461669921875), ![3, 2, 1]),
      ((-24065188241422032850814763008/47241939449761962890625), ![3, 2, 0]),
      ((-12355753409675900122640154624/12500724887847900390625), ![3, 1, 3]),
      ((235166088558646247190167552/500028995513916015625), ![3, 1, 2]),
      ((-274492849989906345960144896/1620093945465087890625), ![3, 1, 1]),
      ((75210947794105950393224658944/1275532365143572998046875), ![3, 1, 0]),
      ((2681410594944374539954497257472/39064765274524688720703125), ![3, 0, 3]),
      ((-459315703763619712862575919104/14063315498828887939453125), ![3, 0, 2]),
      ((536126944764630441871689121792/45565142216205596923828125), ![3, 0, 1]),
      ((-146898601020714704589109369765888/35874347769662990570068359375), ![3, 0, 0]),
      ((35932015699462043740570713587712/5900342147064208984375), ![2, 7, 3]),
      ((-683891245308691161728969342976/236013685882568359375), ![2, 7, 2]),
      ((9855039425014714563620241408/9440547435302734375), ![2, 7, 1]),
      ((-62781089949051525888212992/172810020849609375), ![2, 7, 0]),
      ((-15561466395095304296737064091648/5900342147064208984375), ![2, 6, 3]),
      ((296180173157678116758884450304/236013685882568359375), ![2, 6, 2]),
      ((-4268028437853594817325432832/9440547435302734375), ![2, 6, 1]),
      ((244703566505962197496102912/1555290187646484375), ![2, 6, 0]),
      ((19703251243449751783878816694272/29501710735321044921875), ![2, 5, 3]),
      ((-375010440333148567903043321856/1180068429412841796875), ![2, 5, 2]),
      ((5403991789085036295065960448/47202737176513671875), ![2, 5, 1]),
      ((-929499006447392122631880704/23329352814697265625), ![2, 5, 0]),
      ((-159219305716382810008895619072/1180068429412841796875), ![2, 4, 3]),
      ((3030408596453788050580832256/47202737176513671875), ![2, 4, 2]),
      ((-43668926012461785597083648/1888109487060546875), ![2, 4, 1]),
      ((202801201960776706407006208/25195701039873046875), ![2, 4, 0]),
      ((27866867017069127025385537536/1180068429412841796875), ![2, 3, 3]),
      ((-530387901045039969104560128/47202737176513671875), ![2, 3, 2]),
      ((68787169598746737734844416/16992985383544921875), ![2, 3, 1]),
      ((-319451883706155170252455936/226761309358857421875), ![2, 3, 0]),
      ((-20755669048777216894835884032/5900342147064208984375), ![2, 2, 3]),
      ((395041026134134272175374336/236013685882568359375), ![2, 2, 2]),
      ((-153701210055566881797963776/254894780753173828125), ![2, 2, 1]),
      ((713797956313365381168234496/3401419640382861328125), ![2, 2, 0]),
      ((2402507607436980579402252288/5900342147064208984375), ![2, 1, 3]),
      ((-411540654977630932582793216/2124123172943115234375), ![2, 1, 2]),
      ((480362487482336105430253568/6882159080335693359375), ![2, 1, 1]),
      ((-2230833197282803613358358528/91838330290337255859375), ![2, 1, 0]),
      ((-521385393461406160546707800064/18438569209575653076171875), ![2, 0, 3]),
      ((803802481586334497509507858432/59740964239025115966796875), ![2, 0, 2]),
      ((-938222153338103273275455963136/193560724134441375732421875), ![2, 0, 1]),
      ((4357161894682215814083752493056/2582953039415735321044921875), ![2, 0, 0]),
      ((-126243287301234948320665855328256/69624037335357666015625), ![1, 7, 3]),
      ((2402778616330089036967405682688/2784961493414306640625), ![1, 7, 2]),
      ((-34624625122707948042719330304/111398459736572265625), ![1, 7, 1]),
      ((3738553101536285629087744/34562004169921875), ![1, 7, 0]),
      ((54673544879196448578268167143424/69624037335357666015625), ![1, 6, 3]),
      ((-1040597304799520883434116349952/2784961493414306640625), ![1, 6, 2]),
      ((14995260627637406791228194816/111398459736572265625), ![1, 6, 1]),
      ((-14571860384397113304285184/311058037529296875), ![1, 6, 0]),
      ((-69225262181227476133538521153536/348120186676788330078125), ![1, 5, 3]),
      ((1317559002420481798837924528128/13924807467071533203125), ![1, 5, 2]),
      ((-18986346151830015911682637824/556992298682861328125), ![1, 5, 1]),
      ((55350765592773728852246528/4665870562939453125), ![1, 5, 0]),
      ((559399971423184247665182375936/13924807467071533203125), ![1, 4, 3]),
      ((-10647015917005049981281763328/556992298682861328125), ![1, 4, 2]),
      ((153426092731283148504039424/22279691947314453125), ![1, 4, 1]),
      ((-12076615159135235165126656/5039140207974609375), ![1, 4, 0]),
      ((-97907251528720548968653651968/13924807467071533203125), ![1, 3, 3]),
      ((1863461063046635962880753664/556992298682861328125), ![1, 3, 2]),
      ((-241676350331311083023761408/200517227525830078125), ![1, 3, 1]),
      ((19023050278204004160765952/45352261871771484375), ![1, 3, 0]),
      ((72922819381194954001052860416/69624037335357666015625), ![1, 2, 3]),
      ((-1387934319498052108044730368/2784961493414306640625), ![1, 2, 2]),
      ((540012733543442571316953088/3007758412887451171875), ![1, 2, 1]),
      ((-42505976968721137634639872/680283928076572265625), ![1, 2, 0]),
      ((-8440953067200463017810591744/69624037335357666015625), ![1, 1, 3]),
      ((1445903997622301535458295808/25064653440728759765625), ![1, 1, 2]),
      ((-1687702132359814798989328384/81209477147961181640625), ![1, 1, 1]),
      ((132843956284924821709520896/18367666058067451171875), ![1, 1, 0]),
      ((1831831717205922537277942136832/217575116672992706298828125), ![1, 0, 3]),
      ((-2824073897359130578303494127616/704943378020496368408203125), ![1, 0, 2]),
      ((3296343011951282482445463584768/2284016544786408233642578125), ![1, 0, 1]),
      ((-259464770816805678396179873792/516590607883147064208984375), ![1, 0, 0]),
      ((644654965489158989021184/1253533935546875), ![0, 7, 3]),
      ((-12269667553034404626432/50141357421875), ![0, 7, 2]),
      ((176808898046938054656/2005654296875), ![0, 7, 1]),
      ((-78627931928133632/2562890625), ![0, 7, 0]),
      ((-279187693387350420750336/1253533935546875), ![0, 6, 3]),
      ((5313757538751011094528/50141357421875), ![0, 6, 2]),
      ((-229717621326135427072/6016962890625), ![0, 6, 1]),
      ((306470234674429952/23066015625), ![0, 6, 0]),
      ((353495302256602701103104/6267669677734375), ![0, 5, 3]),
      ((-6728048448299537006592/250706787109375), ![0, 5, 2]),
      ((872575352435244007424/90254443359375), ![0, 5, 1]),
      ((-1164117804668944384/345990234375), ![0, 5, 0]),
      ((-2856547678546720456704/250706787109375), ![0, 4, 3]),
      ((163105345842945458176/30084814453125), ![0, 4, 2]),
      ((-190381408745735323648/97474798828125), ![0, 4, 1]),
      ((253991116045549568/373669453125), ![0, 4, 0]),
      ((499958431094881124352/250706787109375), ![0, 3, 3]),
      ((-256923082645980577792/270763330078125), ![0, 3, 2]),
      ((299888260318196924416/877273189453125), ![0, 3, 1]),
      ((-400086092591661056/3363025078125), ![0, 3, 0]),
      ((-372376691200883687424/1253533935546875), ![0, 2, 3]),
      ((574080732268029018112/4061449951171875), ![0, 2, 2]),
      ((-670084097968256843776/13159097841796875), ![0, 2, 1]),
      ((893970734897954816/50445376171875), ![0, 2, 0]),
      ((387929701618332729344/11281805419921875), ![0, 1, 3]),
      ((-1794174869984788873216/109659148681640625), ![0, 1, 2]),
      ((2094214248580218093568/355295641728515625), ![0, 1, 1]),
      ((-2793927294370316288/1362025156640625), ![0, 1, 0]),
      ((-757686641818682222706688/317300777435302734375), ![0, 0, 3]),
      ((3504300718411405280018432/3084163556671142578125), ![0, 0, 2]),
      ((-4090323980443042311643136/9992689923614501953125), ![0, 0, 1]),
      ((5456971663489044328576/38306957530517578125), ![0, 0, 0])]) ((-208772234036393860975727772792914946827266489368504618650716969/1840772617727498808461602810749997875502617116159319793895866368)) ((3129655308567989884009273092314668814048650241358340003723/19106123783611613562120350553492107869235041162220542771200)) ((-19713963995881295434822370741134538938029827254798699/260282123281484499815277322137052892391014087814480000)) ((5090825238300214742810333623174502038362194021/436408021877036319111251485762116465048432525000))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [hmain]
  exact low_cubic_bound hlo hhi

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
    (fun x hx => low_kernel_upper hω hφ hφtop hx)).trans (low_integral_bound hφ hφtop)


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
