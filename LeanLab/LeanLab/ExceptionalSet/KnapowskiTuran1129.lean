import LeanLab.ExceptionalSet.KnapowskiSplit1129
import LeanLab.ExceptionalSet.SPLIT_SPLIT_knapowski_sections3to6_1129_824

/-!
Knapowski 1962, sections 2 to 6, the LEAF `leaf_knapowski_display64_1129`,
split. PARTIAL and COARSE split, said plainly: the integral `J_r`, lemma (i),
lemma (iii) and displays (3.6), (4.2), (5.1), (6.1), (6.2) are NOT formalized
one by one. They stay inside one coarse LEAF,
`leaf_knapowski_sections3to6_1129`, and no Lean definition of `J_r` is given.

Source read on the rendered page images, pages 169, 170 and 175:
S. Knapowski, On Linnik's theorem concerning exceptional L-zeros,
Publ. Math. Debrecen 9 (1962) 168 to 178.

Contents.
* `leaf_turan_second_main1129`, LEAF HARD: Turan's second main theorem in the
  improved form of Sos and Turan, displays (1.5), (1.6) page 169, as printed,
  constant 23. The lab has only the special case `g = M` with constant `1/50`,
  `LeanLab.Linnik.Decomp1532b.turan_power_sum_lower_bound`. Not used by the
  assembly below, because the objects it is applied to in (6.1) are not yet
  defined in Lean.
* `turan_display61_1129`, PROVED, CONDITIONAL ON the Turan statement taken as
  a hypothesis: the parameter choice `g = c₁₂ λ'`, `M = c₉ λ'` of display
  (6.1) page 175, with the base `c₉ / (23 c₁₃)`, `c₁₃ = c₁₂ + c₉`.
* `Display63_1129`, a statement: display (6.3) page 175 in the primed
  variables of lemma (i) page 170.
* `primePowSum_mono1129`, `display64_of_display63_1129`, PROVED: the step from
  (6.3) to (6.4) on page 175, with `c₃₁ = c₂₇ / 2`, `c₃₂ = 2 c₂₈`,
  `c₃₃ = 2 c₂₉`.
* `log_compare1129`, PROVED: the remark `log kU' ≤ 2 log kU`,
  `log kU ≤ 2 log kU'` after (6.3), for `k ≥ (1 + 2 e^(5α))^2`.
* `leaf_knapowski_lemma_i_1129`, LEAF MEDIUM: lemma (i) page 170.
* `leaf_knapowski_lemma_iii_1129`, LEAF HARD: lemma (iii) page 171, display
  (2.5), the zero count. Not used by the assembly, like the Turan LEAF.
* `leaf_knapowski_sections3to6_1129`, LEAF HARD, coarse: lemma (iii) and
  displays (3.6), (4.2), (5.1), (6.1), (6.2), (6.3) for a zero as in lemma (i).
* `display63_of_pieces1129`, `knapowski_display64_of_pieces1129`,
  `knapowski_display64_of_lemma_i_and_sections1129`, PROVED: the last has
  conclusion `type_of%` of the parent LEAF and takes the two LEAFs above as
  hypotheses.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open Polynomial Metric Complex

/-- Radius choice on a short interval: for every `δ > 0` the product gap is at
least `(δ/2)^n / 2^(n-1)` somewhere in `[ρ, ρ+δ]`. Chebyshev step of Vaughan
Vol.3 p.351 applied on the interval `[ρ, ρ+δ]` instead of `[1/2, 1]`. -/
private theorem exists_radius_gap_short {n : ℕ} (a : Fin n → ℝ) {ρ δ : ℝ} (hδ : 0 < δ) :
    ∃ r ∈ Set.Icc ρ (ρ + δ), (δ / 2) ^ n / 2 ^ (n - 1) ≤ ∏ i, |r - a i| := by
  classical
  let p : ℝ[X] := ∏ i, (X - C (a i))
  let l : ℝ[X] := C (δ / 2) * X + C (ρ + δ / 2)
  let q : ℝ[X] := p.comp l
  have hp : p.Monic := monic_prod_X_sub_C a univ
  have hpn : p.natDegree = n := by
    dsimp [p]
    rw [natDegree_prod _ _ (fun i _ => (monic_X_sub_C (a i)).ne_zero)]
    simp
  have hcδ : (δ / 2) ≠ 0 := by positivity
  have hln : l.natDegree = 1 := natDegree_linear hcδ
  have hqn : q.natDegree = n := by simp only [q, natDegree_comp, hpn, hln, mul_one]
  have hqc : q.coeff n = (δ / 2) ^ n := by
    calc q.coeff n = q.leadingCoeff := by rw [leadingCoeff, hqn]
      _ = (δ / 2) ^ n := by
        dsimp [q]
        rw [leadingCoeff_comp (by rw [hln]; omega), hp.leadingCoeff, one_mul, hpn]
        rw [show l.leadingCoeff = (δ / 2 : ℝ) from leadingCoeff_linear hcδ]
  obtain ⟨x, hx, hval⟩ := LeanLab.Linnik.Decomp1532b2.exists_large_polynomial_value q n
    (degree_le_of_natDegree_le (by omega)) (by rw [hqc]; positivity)
  refine ⟨δ / 2 * x + (ρ + δ / 2), ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩, ?_⟩
  have he : |q.eval x| = ∏ i, |δ / 2 * x + (ρ + δ / 2) - a i| := by
    simp only [q, p, l, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_prod,
      eval_sub, abs_prod]
  rw [hqc, he] at hval
  exact hval

/-- Vaughan Vol.3 p.352 denominator estimate, with the radius only assumed in
`[0, 1]` instead of `[1/2, 1]`. -/
private theorem prefix_circle_norm_ge_short (z : ℕ → ℂ) (n k : ℕ) {r D : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hz : ∀ j < n, ‖z j‖ ≤ 1)
    (hgap : D ≤ ∏ j ∈ range n, |r - ‖z j‖|) (hk : k ≤ n)
    (u : ℂ) (hu : ‖u‖ = r) :
    D ≤ ‖(LeanLab.Linnik.Decomp1532b2.rootPrefix z k).eval u‖ := by
  simp only [LeanLab.Linnik.Decomp1532b2.rootPrefix, eval_prod, eval_sub, eval_X, eval_C,
    norm_prod]
  calc D ≤ ∏ j ∈ range k, |r - ‖z j‖| := by
        apply hgap.trans
        exact prod_le_prod_of_subset_of_le_one₀ (range_mono hk) (fun j _ => abs_nonneg _)
          (fun j hj _ => abs_le.mpr
            ⟨by linarith [hz j (mem_range.mp hj), hr.1],
             by linarith [norm_nonneg (z j), hr.2]⟩)
    _ ≤ _ := prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => by
        rw [← hu]; exact abs_norm_sub_norm_le u (z j))

/-- Vaughan Vol.3 p.352 coefficient estimate with the radius kept: `(1/r)^M / D`
instead of `2^M / D`. -/
private theorem circleNewtonCoeff_norm_le_short (z : ℕ → ℂ) (M k : ℕ) {r D : ℝ}
    (hr : 0 < r) (hD : 0 < D)
    (hgap : ∀ u : ℂ, ‖u‖ = r →
      D ≤ ‖(LeanLab.Linnik.Decomp1532b2.rootPrefix z (k + 1)).eval u‖) :
    ‖LeanLab.Linnik.Decomp1532b2.circleNewtonCoefficient z M r k‖ ≤ (1 / r) ^ M / D := by
  have hb : ∀ u ∈ sphere (0 : ℂ) r,
      ‖(u ^ (M + 1) * (LeanLab.Linnik.Decomp1532b2.rootPrefix z (k + 1)).eval u)⁻¹‖ ≤
        1 / (r ^ (M + 1) * D) := by
    intro u hu
    have hun : ‖u‖ = r := by simpa using hu
    rw [norm_inv, norm_mul, norm_pow, hun]
    rw [one_div]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (hgap u hun) (by positivity))
  have hc := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hb
  have he : ‖LeanLab.Linnik.Decomp1532b2.circleNewtonCoefficient z M r k‖ ≤
      r * (1 / (r ^ (M + 1) * D)) := by
    simpa only [LeanLab.Linnik.Decomp1532b2.circleNewtonCoefficient, neg_mul, norm_neg,
      smul_eq_mul] using hc
  refine he.trans (le_of_eq ?_)
  rw [pow_succ, div_pow, one_pow]
  field_simp

/-- Sos-Turan form of Turan's second main theorem, interpolant stage: for `n`
points in the unit disc, one of unit norm, a shift `M + 1` and a radius
interval `[ρ, ρ + δ]`, the power sums at the `n` consecutive exponents
`M + 1 + j` are bounded below by `ρ^M δ^n / 2^(3n-1)` at the best `j`.
Radius choice and coefficient bound of Vaughan Vol.3 pp.351 to 353, with the
radius kept as a free parameter. -/
private theorem turan_shift_core {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) (hunit : ∃ i, ‖z i‖ = 1)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hρδ : ρ + δ ≤ 1) (M : ℕ) :
    ∃ j : Fin n, ρ ^ M * δ ^ n / 2 ^ (3 * n - 1) ≤ ‖∑ i, z i ^ (M + 1 + j.val)‖ := by
  classical
  obtain ⟨r, hr, hgap⟩ := exists_radius_gap_short (fun i => ‖z i‖) (ρ := ρ) (δ := δ) hδ
  have hr0 : 0 < r := lt_of_lt_of_le hρ hr.1
  have hr1 : r ≤ 1 := le_trans hr.2 hρδ
  have hDpos : 0 < (δ / 2) ^ n / 2 ^ (n - 1) := by
    have h1 : (0 : ℝ) < (δ / 2) ^ n := by positivity
    have h2 : (0 : ℝ) < 2 ^ (n - 1) := by positivity
    exact div_pos h1 h2
  let w : ℕ → ℂ := fun j => if hj : j < n then z ⟨j, hj⟩ else 0
  have hw (j : ℕ) (hj : j < n) : w j = z ⟨j, hj⟩ := dite_eq_left hj
  have hwz : ∀ j < n, ‖w j‖ ≤ 1 := fun j hj => by rw [hw j hj]; exact hz _
  have hgap' : (δ / 2) ^ n / 2 ^ (n - 1) ≤ ∏ j ∈ range n, |r - ‖w j‖| := by
    rw [prod_range]
    simpa only [w, Fin.isLt, dite_true] using hgap
  have hwcircle : ∀ j < n, ‖w j‖ ≠ r := by
    intro j hj he
    have he0 : (∏ i ∈ range n, |r - ‖w i‖|) = 0 :=
      prod_eq_zero (mem_range.mpr hj) (by rw [he]; simp)
    rw [he0] at hgap'
    exact (not_le_of_gt hDpos) hgap'
  let c : ℕ → ℂ := LeanLab.Linnik.Decomp1532b2.circleNewtonCoefficient w M r
  let P : ℂ[X] := ∑ k ∈ range n, C (c k) * LeanLab.Linnik.Decomp1532b2.rootPrefix w k
  have hPn : P.natDegree < n := LeanLab.Linnik.Decomp1532b2.newton_sum_natDegree_lt w c hn
  have hcp : ∀ k < n, ‖c k‖ ≤ (1 / ρ) ^ M / ((δ / 2) ^ n / 2 ^ (n - 1)) := by
    intro k hk
    have hgapk : ∀ u : ℂ, ‖u‖ = r →
        (δ / 2) ^ n / 2 ^ (n - 1) ≤
          ‖(LeanLab.Linnik.Decomp1532b2.rootPrefix w (k + 1)).eval u‖ :=
      fun u hu => prefix_circle_norm_ge_short w n (k + 1) ⟨hr0.le, hr1⟩ hwz hgap' (by omega) u hu
    refine (circleNewtonCoeff_norm_le_short w M k hr0 hDpos hgapk).trans ?_
    gcongr
    exact hr.1
  let J : Finset (Fin n) := univ.filter (fun i => r < ‖z i‖)
  have hJne : J.Nonempty :=
    LeanLab.Linnik.Decomp1532b2.radius_outer_nonempty z hunit hr1 hDpos hgap
  have hident : ∀ i : Fin n, z i ^ (M + 1) * (∑ j : Fin n, P.coeff j.val * z i ^ j.val) =
      if i ∈ J then 1 else 0 := by
    intro i
    have hp : (∑ j : Fin n, P.coeff j.val * z i ^ j.val) = P.eval (z i) := by
      rw [← sum_range (fun j : ℕ => P.coeff j * z i ^ j)]
      exact (eval_eq_sum_range' hPn (z i)).symm
    rw [hp]
    have hi := LeanLab.Linnik.Decomp1532b2.circle_newton_interpolates w M n hr0 hwcircle i.val i.isLt
    rw [hw i.val i.isLt] at hi
    simpa only [J, mem_filter, mem_univ, true_and, P, eval_finsetSum, eval_mul, eval_C, c]
      using hi
  have hB : 0 < 2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n) := by
    have h1 : (0 : ℝ) < ρ ^ M := by positivity
    have h2 : (0 : ℝ) < δ ^ n := by positivity
    positivity
  have hcoeff : (∑ j : Fin n, ‖P.coeff j.val‖) ≤ 2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n) := by
    have hb := LeanLab.Linnik.Decomp1532b2.newton_sum_coeff_norm w c n (by positivity :
      (0 : ℝ) ≤ (1 / ρ) ^ M / ((δ / 2) ^ n / 2 ^ (n - 1))) hwz hcp
    have h2 : (∑ j : Fin n, ‖P.coeff j.val‖) ≤
        (1 / ρ) ^ M / ((δ / 2) ^ n / 2 ^ (n - 1)) * 2 ^ n := by
      rw [← sum_range (fun j : ℕ => ‖P.coeff j‖)]
      exact hb
    refine h2.trans (le_of_eq ?_)
    have h3 : (2 : ℝ) ^ (3 * n - 1) = 2 ^ (2 * n - 1) * 2 ^ n := by
      rw [← pow_add]
      congr 1
      omega
    have hd : (δ / 2) ^ n = δ ^ n / 2 ^ n := by rw [div_pow]
    have hρ : (1 / ρ) ^ M = 1 / ρ ^ M := by rw [div_pow, one_pow]
    rw [hd, hρ, h3]
    field_simp
    rw [← pow_add]
    congr 1
    omega
  have hJeq : ‖∑ i : Fin n, (1 : ℂ) * z i ^ (M + 1) * ∑ j : Fin n, P.coeff j.val * z i ^ j.val‖
      = (J.card : ℝ) := by
    have h1 : (∑ i : Fin n, (1 : ℂ) * z i ^ (M + 1) * ∑ j : Fin n, P.coeff j.val * z i ^ j.val)
        = (J.card : ℂ) := by
      simp_rw [one_mul, hident]
      simp only [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
      simp [univ_inter]
    rw [h1, Complex.norm_natCast]
  have hcard : (1 : ℝ) ≤ (J.card : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr hJne.card_pos
  obtain ⟨j, hj⟩ := LeanLab.Linnik.Decomp1532b.power_sum_lower_bound_of_interpolant hn z
    (fun _ => 1) (fun j => P.coeff j.val) M hB hcoeff (le_of_eq hJeq.symm)
  have hj' : (J.card : ℝ) / (2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n)) ≤
      ‖∑ i, z i ^ (M + 1 + j.val)‖ := by
    simpa using hj
  have hBpos : 0 < 2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n) := hB
  have h2 : (1 : ℝ) / (2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n)) ≤
      (J.card : ℝ) / (2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n)) := by
    gcongr
  have h3 : (1 : ℝ) / (2 ^ (3 * n - 1) / (ρ ^ M * δ ^ n)) = ρ ^ M * δ ^ n / 2 ^ (3 * n - 1) := by
    field_simp
  refine ⟨j, ?_⟩
  rw [← h3]
  exact h2.trans hj'

/-- The Turan allowance `x log (23 (c + x) / x)` is monotone in `x > 0`: the
extra factor `M / N` in the leaf's exponent is what pays for the window. -/
private theorem arith_allow_mono {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hab : a ≤ b) :
    a * Real.log (23 * (c + a) / a) ≤ b * Real.log (23 * (c + b) / b) := by
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt (fun y : ℝ => y * Real.log (23 * (c + y) / y))
      (Real.log (23 * (c + x) / x) - c / (c + x)) x := by
    intro x hx
    have hx' : x ≠ 0 := hx.ne'
    have hnum : HasDerivAt (fun y : ℝ => 23 * (c + y)) 23 x := by
      have h2 : HasDerivAt (fun y : ℝ => c + y) 1 x := by
        simpa using (hasDerivAt_id x).const_add c
      simpa using h2.const_mul (23 : ℝ)
    have hq : HasDerivAt (fun y : ℝ => 23 * (c + y) / y) (23 / x - 23 * (c + x) / x ^ 2) x := by
      have h3 := hnum.div (hasDerivAt_id x) hx'
      simp only [id] at h3
      have hfun : ((fun y : ℝ => 23 * (c + y)) / id) = fun y => 23 * (c + y) / y := by
        funext y; rfl
      rw [hfun] at h3
      convert h3 using 1
      field_simp
    have h4 := hq.log (by positivity : 23 * (c + x) / x ≠ 0)
    have hval : (23 / x - 23 * (c + x) / x ^ 2) / (23 * (c + x) / x)
        = 1 / (c + x) - 1 / x := by
      have h1 : (0:ℝ) < 23 * (c + x) / x := by positivity
      field_simp
    rw [hval] at h4
    have h5 := (hasDerivAt_id x).mul h4
    have hfun : id * (fun y : ℝ => Real.log (23 * (c + y) / y))
        = fun y => y * Real.log (23 * (c + y) / y) := by
      funext y; rfl
    rw [hfun] at h5
    have hval2 : 1 * Real.log (23 * (c + x) / x) + id x * (1 / (c + x) - 1 / x)
        = Real.log (23 * (c + x) / x) - c / (c + x) := by
      simp only [id]
      field_simp
      ring
    rw [hval2] at h5
    exact h5
  have hcont : ContinuousOn (fun y : ℝ => y * Real.log (23 * (c + y) / y)) (Set.Ioi 0) := by
    apply ContinuousOn.mul continuousOn_id
    refine ContinuousOn.log ?_ (fun x hx => ?_)
    · exact (continuousOn_const.mul (continuousOn_const.add continuousOn_id)).div continuousOn_id
        (fun x hx => hx.ne')
    · have hx0 : (0:ℝ) < x := hx
      positivity
  have hmono : MonotoneOn (fun y : ℝ => y * Real.log (23 * (c + y) / y)) (Set.Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0) hcont
      (f' := fun x => Real.log (23 * (c + x) / x) - c / (c + x)) ?_ ?_
    · intro x hx
      exact (hderiv x (by simpa using hx)).hasDerivWithinAt
    · intro x hx
      have hx0 : 0 < x := by simpa using hx
      have hlog : (1:ℝ) ≤ Real.log (23 * (c + x) / x) := by
        rw [Real.le_log_iff_exp_le (by positivity)]
        have h2 : (3:ℝ) ≤ 23 * (c + x) / x := by
          rw [le_div_iff₀ hx0]
          nlinarith [mul_nonneg hc hx0.le]
        linarith [Real.exp_one_lt_three]
      have hc1 : c / (c + x) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith
  exact hmono (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr (lt_of_lt_of_le ha hab)) hab

/-- The exponent comparison at natural arguments: the cost of the `N` power
sums at the shift `s` and the `N`-point radius gap is below the allowance
`N log (23 (s + N - 1) / N)` with the constant 23. Split at `s + N = 19`. -/
private theorem log_arith_core {s N : ℕ} (hs : 0 < s) (hN : 0 < N) :
    ((s : ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s : ℝ))
      + (N : ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N : ℝ))
      + (3 * (N : ℝ) - 1) * Real.log 2
      ≤ (N : ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N : ℝ)) := by
  have hs1 : (1:ℝ) ≤ (s:ℝ) := by exact_mod_cast hs
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hsR : (0:ℝ) < (s:ℝ) := by linarith
  have hNR : (0:ℝ) < (N:ℝ) := by linarith
  have hWs : ((s + N : ℕ) : ℝ) = (s:ℝ) + (N:ℝ) := by push_cast; ring
  have hWs1 : ((s + N - 1 : ℕ) : ℝ) = (s:ℝ) + (N:ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s + N)]; push_cast; ring
  by_cases h19 : 19 ≤ s + N
  · have hlog1 : Real.log (((s + N : ℕ) : ℝ) / (s:ℝ)) ≤ (N:ℝ) / (s:ℝ) := by
      have h := Real.log_le_sub_one_of_pos (x := ((s + N : ℕ) : ℝ) / (s:ℝ)) (by positivity)
      rw [hWs] at h ⊢
      have he : ((s:ℝ) + N) / (s:ℝ) - 1 = (N:ℝ) / (s:ℝ) := by
        field_simp
        ring
      linarith
    have hstep1 : ((s:ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s:ℝ))
        ≤ (N:ℝ) - (N:ℝ) / (s:ℝ) := by
      have h0 : (0:ℝ) ≤ (s:ℝ) - 1 := by linarith
      calc ((s:ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s:ℝ))
          ≤ ((s:ℝ) - 1) * ((N:ℝ) / (s:ℝ)) := mul_le_mul_of_nonneg_left hlog1 h0
        _ = (N:ℝ) - (N:ℝ) / (s:ℝ) := by field_simp
    have h8e : Real.log (((s + N : ℕ) : ℝ) / (N:ℝ)) + 1 + 3 * Real.log 2
        = Real.log (8 * Real.exp 1 * (((s + N : ℕ) : ℝ) / (N:ℝ))) := by
      have hW : (0:ℝ) < ((s + N : ℕ) : ℝ) / (N:ℝ) := by positivity
      rw [show (8 * Real.exp 1 * (((s + N : ℕ) : ℝ) / (N:ℝ)))
            = 8 * (Real.exp 1 * (((s + N : ℕ) : ℝ) / (N:ℝ))) by ring]
      rw [Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (Real.exp_pos 1).ne' hW.ne', Real.log_exp 1]
      have h3 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      linarith
    have hmul : (N:ℝ) * (Real.log (((s + N : ℕ) : ℝ) / (N:ℝ)) + 1 + 3 * Real.log 2)
        ≤ (N:ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N:ℝ)) := by
      rw [h8e]
      apply mul_le_mul_of_nonneg_left _ hNR.le
      apply Real.log_le_log (by positivity)
      rw [hWs, hWs1]
      have hW19 : (19:ℝ) ≤ (s:ℝ) + (N:ℝ) := by exact_mod_cast h19
      have hmain : (8:ℝ) * Real.exp 1 * ((s:ℝ) + N) ≤ 23 * ((s:ℝ) + N - 1) := by
        nlinarith [Real.exp_one_lt_d9, hW19]
      have h2 : (8:ℝ) * Real.exp 1 * ((s:ℝ) + N) / (N:ℝ)
          ≤ 23 * ((s:ℝ) + N - 1) / (N:ℝ) := by
        gcongr
      simpa only [mul_div_assoc] using h2
    have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    calc ((s:ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s:ℝ))
          + (N:ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N:ℝ)) + (3 * (N:ℝ) - 1) * Real.log 2
        ≤ ((N:ℝ) - (N:ℝ) / (s:ℝ)) + (N:ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N:ℝ))
            + (3 * (N:ℝ) - 1) * Real.log 2 := by linarith
      _ ≤ (N:ℝ) * (Real.log (((s + N : ℕ) : ℝ) / (N:ℝ)) + 1 + 3 * Real.log 2)
            - (N:ℝ) / (s:ℝ) := by nlinarith [hlog2]
      _ ≤ (N:ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N:ℝ)) - (N:ℝ) / (s:ℝ) := by
          linarith [hmul]
      _ ≤ (N:ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N:ℝ)) := by
          have h0 : (0:ℝ) ≤ (N:ℝ) / (s:ℝ) := by positivity
          linarith
  · have h18 : s + N ≤ 18 := by omega
    have hs17 : s ≤ 17 := by omega
    have hN17 : N ≤ 17 := by omega
    have hpos1 : (0:ℝ) < (s:ℝ) + (N:ℝ) - 1 := by linarith
    have e1 : ((s : ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s : ℝ))
        = Real.log ((((s + N : ℕ) : ℝ) / (s : ℝ)) ^ (s - 1)) := by
      rw [Real.log_pow, Nat.cast_sub hs]; ring
    have e2 : (N : ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N : ℝ))
        = Real.log ((((s + N : ℕ) : ℝ) / (N : ℝ)) ^ N) := by
      rw [Real.log_pow]
    have e3 : (3 * (N : ℝ) - 1) * Real.log 2 = Real.log (2 ^ (3 * N - 1)) := by
      rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ 3 * N)]
      push_cast
      ring
    have e4 : Real.log ((23 * ((s + N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ N)
        = (N : ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N : ℝ)) := by
      rw [Real.log_pow]
    have hAB : (((s + N : ℕ) : ℝ) / (s : ℝ)) ^ (s - 1)
          * ((((s + N : ℕ) : ℝ) / (N : ℝ)) ^ N) * 2 ^ (3 * N - 1)
        ≤ (23 * ((s + N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ N := by
      rw [hWs, hWs1]
      interval_cases s <;> interval_cases N <;> norm_num
    have hL : ((s : ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s : ℝ))
        + (N : ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N : ℝ))
        + (3 * (N : ℝ) - 1) * Real.log 2
        = Real.log ((((s + N : ℕ) : ℝ) / (s : ℝ)) ^ (s - 1)
            * ((((s + N : ℕ) : ℝ) / (N : ℝ)) ^ N) * 2 ^ (3 * N - 1)) := by
      rw [e1, e2, e3, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      try ring
    rw [hL]
    exact (Real.log_le_log (by positivity) hAB).trans (le_of_eq e4)

/-- The exponent comparison in the form the leaf needs: at `s = ⌈g⌉` and a real
window length `M ≥ N` the leaf's bound is below the interpolation output. -/
private theorem arith_main {N : ℕ} (hN : 0 < N) {g M : ℝ} (hg : 0 < g) (hNM : (N : ℝ) ≤ M) :
    (M / (23 * (g + M))) ^ M ≤
      ((Nat.ceil g : ℝ) / ((Nat.ceil g : ℝ) + (N : ℝ))) ^ (Nat.ceil g - 1)
        * (((N : ℝ) / ((Nat.ceil g : ℝ) + (N : ℝ))) ^ N / 2 ^ (3 * N - 1)) := by
  set s : ℕ := Nat.ceil g with hsdef
  have hs : 0 < s := Nat.ceil_pos.mpr hg
  have hsR : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs
  have hNR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hM1 : (0:ℝ) < M := lt_of_lt_of_le hNR hNM
  have hgs : (s:ℝ) - 1 ≤ g := by
    have h := Nat.ceil_lt_add_one (a := g) hg.le
    have h3 : (s:ℝ) < g + 1 := by
      rw [hsdef]
      exact_mod_cast h
    linarith
  have hmono1 : (N:ℝ) * Real.log (23 * (g + N) / (N:ℝ)) ≤ M * Real.log (23 * (g + M) / M) := by
    have h := arith_allow_mono (c := g) (a := (N:ℝ)) (b := M) hg.le hNR hNM
    simpa only using h
  have hmono2 : (N:ℝ) * Real.log (23 * ((s + N - 1 : ℕ) : ℝ) / (N:ℝ))
      ≤ (N:ℝ) * Real.log (23 * (g + N) / (N:ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hNR.le
    have hc : ((s + N - 1 : ℕ) : ℝ) = (s:ℝ) + N - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ s + N)]; push_cast; ring
    rw [hc]
    have hpos1 : (0:ℝ) < (s:ℝ) + (N:ℝ) - 1 := by
      have h2 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
      have h3 : (1:ℝ) ≤ (s:ℝ) := by exact_mod_cast hs
      linarith
    apply Real.log_le_log (by positivity)
    gcongr
    linarith
  have hcore := log_arith_core hs hN
  have hkey : ((s:ℝ) - 1) * Real.log (((s + N : ℕ) : ℝ) / (s:ℝ))
      + (N:ℝ) * Real.log (((s + N : ℕ) : ℝ) / (N:ℝ))
      + (3 * (N:ℝ) - 1) * Real.log 2 ≤ M * Real.log (23 * (g + M) / M) := by
    linarith
  have hLpos : (0:ℝ) < M / (23 * (g + M)) := by positivity
  have hRpos : (0:ℝ) < ((s:ℝ) / ((s:ℝ) + (N:ℝ))) ^ (s - 1)
      * (((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N / 2 ^ (3 * N - 1)) := by positivity
  have hlogL : Real.log (M / (23 * (g + M))) = - Real.log (23 * (g + M) / M) := by
    rw [Real.log_div hM1.ne' (by positivity), Real.log_div (by positivity) hM1.ne']
    ring
  have hlogR : Real.log (((s:ℝ) / ((s:ℝ) + (N:ℝ))) ^ (s - 1)
        * (((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N / 2 ^ (3 * N - 1)))
      = - (((s:ℝ) - 1) * Real.log (((s:ℝ) + (N:ℝ)) / (s:ℝ))
          + (N:ℝ) * Real.log (((s:ℝ) + (N:ℝ)) / (N:ℝ))
          + (3 * (N:ℝ) - 1) * Real.log 2) := by
    have hP : (0:ℝ) < (s:ℝ) / ((s:ℝ) + (N:ℝ)) := by positivity
    have hQ : (0:ℝ) < (N:ℝ) / ((s:ℝ) + (N:ℝ)) := by positivity
    have hZ : (0:ℝ) < 2 ^ (3 * N - 1) := by positivity
    have hSN : (0:ℝ) < (s:ℝ) + (N:ℝ) := by positivity
    have hQN : (0:ℝ) < ((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N / 2 ^ (3 * N - 1) := by positivity
    rw [Real.log_mul (pow_ne_zero _ hP.ne') hQN.ne']
    rw [Real.log_div (pow_ne_zero _ hQ.ne') hZ.ne']
    rw [Real.log_pow, Real.log_pow, Real.log_pow]
    rw [Real.log_div hsR.ne' hSN.ne', Real.log_div hNR.ne' hSN.ne',
      Real.log_div hSN.ne' hsR.ne', Real.log_div hSN.ne' hNR.ne']
    rw [Nat.cast_sub hs]
    have hN31 : ((3 * N - 1 : ℕ) : ℝ) = 3 * (N:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 3 * N)]
      push_cast
      ring
    rw [hN31]
    ring
  have hsN : ((s + N : ℕ) : ℝ) = (s:ℝ) + (N:ℝ) := by push_cast; ring
  rw [hsN] at hkey
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hLpos M) hRpos, Real.log_rpow hLpos]
  rw [hlogL, hlogR]
  linarith

/-- LEAF: Knapowski 1962 page 169, displays (1.5) and (1.6), Turan's second
main theorem in the improved form cited there to Sos and Turan, reference [6],
original form theorem X of Turan's book, reference [7]. Class HARD. As printed:
if `|z₁| ≥ |z₂| ≥ ... ≥ |z_N|` are arbitrary complex, `g > 0` arbitrary and
`N ≤ M`, then there is an integer `κ` with `g ≤ κ ≤ g + M` and
`|z₁^κ + ... + z_N^κ| ≥ (M / (23 (g + M)))^M |z₁|^κ`.
Here `g` and `M` are real, as in the use at display (6.1) where
`M = c₉ λ'`, and `N ≥ 1` so that `z₁` exists.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_turan_second_main1129 {N : ℕ} (hN : 0 < N) (z : Fin N → ℂ)
    (hz : Antitone fun i => ‖z i‖) (g M : ℝ) (hg : 0 < g) (hNM : (N : ℝ) ≤ M) :
    ∃ κ : ℕ, g ≤ κ ∧ (κ : ℝ) ≤ g + M ∧
      (M / (23 * (g + M))) ^ M * ‖z ⟨0, hN⟩‖ ^ κ ≤ ‖∑ i, z i ^ κ‖ := by
  classical
  have hNe : NeZero N := ⟨hN.ne'⟩
  haveI := hNe
  by_cases hR : ‖z ⟨0, hN⟩‖ = 0
  · have hzero : ∀ i : Fin N, z i = 0 := by
      intro i
      have h1 : ‖z i‖ ≤ ‖z ⟨0, hN⟩‖ := hz (Fin.zero_le i)
      rw [hR] at h1
      exact norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _))
    have hκ : 0 < Nat.ceil g := Nat.ceil_pos.mpr hg
    refine ⟨Nat.ceil g, Nat.le_ceil g, ?_, ?_⟩
    · have h2 : ((Nat.ceil g : ℕ) : ℝ) < g + 1 := Nat.ceil_lt_add_one hg.le
      have h3 : (1:ℝ) ≤ M := le_trans (by exact_mod_cast hN) hNM
      linarith
    · have hsum : (∑ i, z i ^ Nat.ceil g) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [hzero i]
        exact zero_pow hκ.ne'
      rw [hsum, norm_zero, hR, zero_pow hκ.ne', mul_zero]
  · have hRpos : 0 < ‖z ⟨0, hN⟩‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hR)
    have hNR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
    set s : ℕ := Nat.ceil g with hsdef
    have hs : 0 < s := Nat.ceil_pos.mpr hg
    have hsR : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs
    set w : Fin N → ℂ := fun i => z i / ((‖z ⟨0, hN⟩‖ : ℝ) : ℂ) with hwdef
    have hwz : ∀ i, ‖w i‖ ≤ 1 := by
      intro i
      have h1 : ‖z i‖ ≤ ‖z ⟨0, hN⟩‖ := hz (Fin.zero_le i)
      rw [hwdef]
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
      rw [div_le_one hRpos]
      exact h1
    have hw1 : ∃ i, ‖w i‖ = 1 := by
      refine ⟨⟨0, hN⟩, ?_⟩
      rw [hwdef]
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
      exact div_self hRpos.ne'
    have hρ : 0 < (s:ℝ) / ((s:ℝ) + (N:ℝ)) := by positivity
    have hδ : 0 < (N:ℝ) / ((s:ℝ) + (N:ℝ)) := by positivity
    have hρδ : (s:ℝ) / ((s:ℝ) + (N:ℝ)) + (N:ℝ) / ((s:ℝ) + (N:ℝ)) ≤ 1 := by
      rw [← add_div, div_le_one (by positivity)]
    obtain ⟨j, hj⟩ := turan_shift_core hN w hwz hw1 hρ hδ hρδ (s - 1)
    have hexp : s - 1 + 1 + j.val = s + j.val := by omega
    rw [hexp] at hj
    refine ⟨s + j.val, ?_, ?_, ?_⟩
    · have h1 := Nat.le_ceil g
      have h2 : ((s:ℕ):ℝ) ≤ ((s + j.val : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_right s j.val
      linarith
    · have h2g : (s:ℝ) - 1 ≤ g := by
        have h := Nat.ceil_lt_add_one (a := g) hg.le
        have h3 : (s:ℝ) < g + 1 := by rw [hsdef]; exact_mod_cast h
        linarith
      have h3j : ((j.val : ℕ) : ℝ) ≤ (N:ℝ) - 1 := by
        have h4 : j.val < N := j.isLt
        have h5 : (j.val : ℝ) + 1 ≤ (N:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h4
        linarith
      have h4 : ((s + j.val : ℕ) : ℝ) = (s:ℝ) + (j.val : ℝ) := by push_cast; try ring
      rw [h4]
      linarith
    · have hsum : (∑ i, w i ^ (s + j.val))
          = (∑ i, z i ^ (s + j.val)) / ((‖z ⟨0, hN⟩‖ : ℝ) : ℂ) ^ (s + j.val) := by
        rw [hwdef]
        simp only [div_pow]
        rw [Finset.sum_div]
      have hnorm : ‖∑ i, w i ^ (s + j.val)‖
          = ‖∑ i, z i ^ (s + j.val)‖ / ‖z ⟨0, hN⟩‖ ^ (s + j.val) := by
        rw [hsum, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
      rw [hnorm] at hj
      have hRk : 0 < ‖z ⟨0, hN⟩‖ ^ (s + j.val) := pow_pos hRpos _
      have harith := arith_main hN hg hNM
      have harith' : (M / (23 * (g + M))) ^ M
          ≤ ((s:ℝ) / ((s:ℝ) + (N:ℝ))) ^ (s - 1)
              * (((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N) / 2 ^ (3 * N - 1) := by
        refine harith.trans (le_of_eq ?_)
        ring
      have h2 : ((s:ℝ) / ((s:ℝ) + (N:ℝ))) ^ (s - 1)
          * (((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N) / 2 ^ (3 * N - 1) * ‖z ⟨0, hN⟩‖ ^ (s + j.val)
          ≤ ‖∑ i, z i ^ (s + j.val)‖ := by
        have h5 := (le_div_iff₀ hRk).mp hj
        linarith
      calc (M / (23 * (g + M))) ^ M * ‖z ⟨0, hN⟩‖ ^ (s + j.val)
          ≤ ((s:ℝ) / ((s:ℝ) + (N:ℝ))) ^ (s - 1)
              * (((N:ℝ) / ((s:ℝ) + (N:ℝ))) ^ N) / 2 ^ (3 * N - 1) * ‖z ⟨0, hN⟩‖ ^ (s + j.val) := by
            apply mul_le_mul_of_nonneg_right harith' (by positivity)
        _ ≤ ‖∑ i, z i ^ (s + j.val)‖ := h2


/-- Knapowski 1962 page 175, display (6.1): the parameter choice
`g = c₁₂ λ'`, `M = c₉ λ'` in (1.6) gives the base `c₉ / (23 c₁₃)` with
`c₁₃ = c₁₂ + c₉` and exponent `c₉ λ'`. CONDITIONAL ON the Turan statement,
taken as a hypothesis.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem turan_display61_1129 (hT : type_of% @leaf_turan_second_main1129)
    {N : ℕ} (hN : 0 < N) (z : Fin N → ℂ) (hz : Antitone fun i => ‖z i‖)
    (c₉ c₁₂ lam : ℝ) (h9 : 0 < c₉) (h12 : 0 < c₁₂) (hlam : 0 < lam)
    (hNM : (N : ℝ) ≤ c₉ * lam) :
    ∃ κ : ℕ, c₁₂ * lam ≤ κ ∧ (κ : ℝ) ≤ (c₁₂ + c₉) * lam ∧
      (c₉ / (23 * (c₁₂ + c₉))) ^ (c₉ * lam) * ‖z ⟨0, hN⟩‖ ^ κ ≤ ‖∑ i, z i ^ κ‖ := by
  obtain ⟨κ, h1, h2, h3⟩ := hT hN z hz (c₁₂ * lam) (c₉ * lam) (by positivity) hNM
  refine ⟨κ, h1, by linarith, ?_⟩
  have e : c₉ * lam / (23 * (c₁₂ * lam + c₉ * lam)) = c₉ / (23 * (c₁₂ + c₉)) := by
    field_simp
  rwa [e] at h3

/-- Knapowski 1962 display (6.3) page 175, as a statement, in the primed
variables of lemma (i) page 170 display (2.3). Same standing hypotheses as the
parent LEAF. There is a zero `ρ' = β' + i γ'` of
`f(s) = L(s, χ) L(s + δ₁, χ χ₁)` with `β₀ ≤ β' ≤ 1`, and with `X' = k U'`,
`U' = 1 + |γ'|`, `λ' = (1 - β') log X'`, the prime power sum over
`X'^c₂₇ ≤ p^m ≤ X'^c₂₈`, `c₂₇ ≥ 12`, exceeds `exp (- c₂₉ λ')`. The two
logarithm comparisons are the printed remark after (6.3). A definition only so
that the two assembly steps can name it; it is PROVED from the pieces in
`display63_of_pieces1129`.
AI wrote the Lean code. Binary Goldbach is open. -/
def Display63_1129 : Prop := ∃ c₀ a b c K : ℝ,
    0 < c₀ ∧ 12 ≤ a ∧ a ≤ b ∧ 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          ∃ ρ' : ℂ,
            χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 ∧
            ρ₀.re ≤ ρ'.re ∧ ρ'.re ≤ 1 ∧
            Real.log (m * (1 + |ρ'.im|)) ≤ 2 * Real.log (m * (1 + |ρ₀.im|)) ∧
            Real.log (m * (1 + |ρ₀.im|)) ≤ 2 * Real.log (m * (1 + |ρ'.im|)) ∧
            Real.exp (-(c * ((1 - ρ'.re) * Real.log (m * (1 + |ρ'.im|))))) <
              primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ'.im|))

/-- Knapowski 1962 page 175, between (6.3) and (6.4): the summands
`(1 + χ₁(n) n^(-δ₁)) / n` are nonnegative, so the sum over
`X'^a ≤ n ≤ X'^b` is at most the sum over `X^(a/2) ≤ n ≤ X^(2b)` when
`log X ≤ 2 log X'` and `log X' ≤ 2 log X`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem primePowSum_mono1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m) {δ a b X X' : ℝ}
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : 0 < X) (hX' : 0 < X')
    (h1 : Real.log X' ≤ 2 * Real.log X) (h2 : Real.log X ≤ 2 * Real.log X') :
    primePowSum1129 χ₁ δ a b X' ≤ primePowSum1129 χ₁ δ (a / 2) (2 * b) X := by
  unfold primePowSum1129
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    refine ⟨⟨le_trans (Nat.ceil_mono ?_) hn.1.1, le_trans hn.1.2 (Nat.floor_mono ?_)⟩, hn.2⟩
    · rw [Real.rpow_def_of_pos hX, Real.rpow_def_of_pos hX']
      apply Real.exp_le_exp.2
      nlinarith
    · rw [Real.rpow_def_of_pos hX, Real.rpow_def_of_pos hX']
      apply Real.exp_le_exp.2
      nlinarith
  · intro n hn _
    rw [Finset.mem_filter] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.2.one_lt.le
    have hn0 : (0 : ℝ) < n := by linarith
    have hpow : (n : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hpow0 : 0 ≤ (n : ℝ) ^ (-δ) := Real.rpow_nonneg hn0.le _
    have hre : |(χ₁ ((n : ℕ) : ZMod m)).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ₁ _)
    have hlow : -1 ≤ (χ₁ ((n : ℕ) : ZMod m)).re * (n : ℝ) ^ (-δ) := by
      have := (abs_le.1 hre).1
      nlinarith
    exact div_nonneg (by linarith) hn0.le

/-- Knapowski 1962 page 175: display (6.3) gives display (6.4), with
`c₃₁ = c₂₇ / 2 ≥ 6`, `c₃₂ = 2 c₂₈` and `c₃₃ = 2 c₂₉`, from `δ' ≤ δ`,
`log kU' ≤ 2 log kU` and `log kU ≤ 2 log kU'`. PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem display64_of_display63_1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m)
    {δ₁ a b c β₀ β' γ₀ γ' : ℝ} (hδ : 0 ≤ δ₁) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hβ : β₀ ≤ β') (hβ1 : β' ≤ 1)
    (h1 : Real.log (m * (1 + |γ'|)) ≤ 2 * Real.log (m * (1 + |γ₀|)))
    (h2 : Real.log (m * (1 + |γ₀|)) ≤ 2 * Real.log (m * (1 + |γ'|)))
    (h63 : Real.exp (-(c * ((1 - β') * Real.log (m * (1 + |γ'|))))) <
      primePowSum1129 χ₁ δ₁ a b (m * (1 + |γ'|))) :
    Real.exp (-(2 * c * ((1 - β₀) * Real.log (m * (1 + |γ₀|))))) <
      primePowSum1129 χ₁ δ₁ (a / 2) (2 * b) (m * (1 + |γ₀|)) := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hX : (1 : ℝ) ≤ m * (1 + |γ₀|) := by nlinarith [abs_nonneg γ₀]
  have hX' : (1 : ℝ) ≤ m * (1 + |γ'|) := by nlinarith [abs_nonneg γ']
  have hL : 0 ≤ Real.log (m * (1 + |γ₀|)) := Real.log_nonneg hX
  have hL' : 0 ≤ Real.log (m * (1 + |γ'|)) := Real.log_nonneg hX'
  have hmono := primePowSum_mono1129 χ₁ hδ ha hb (by linarith : (0:ℝ) < m * (1 + |γ₀|))
    (by linarith : (0:ℝ) < m * (1 + |γ'|)) h1 h2
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le h63 hmono)
  apply Real.exp_le_exp.2
  have e1 : (1 - β') * Real.log (m * (1 + |γ'|)) ≤ (1 - β₀) * Real.log (m * (1 + |γ'|)) :=
    mul_le_mul_of_nonneg_right (by linarith) hL'
  have e2 : (1 - β₀) * Real.log (m * (1 + |γ'|)) ≤
      (1 - β₀) * (2 * Real.log (m * (1 + |γ₀|))) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  nlinarith

/-- Knapowski 1962 page 175, the remark after (6.3): owing to
`|U' - U| ≤ c₃₀ λ ≤ c₃₀ log kU` one has `log kU' ≤ 2 log kU` and
`log kU ≤ 2 log kU'`, for `k` large. Here `λ ≤ (1/2) log kU` and the
threshold is `k ≥ (1 + 2 E)^2`. PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem log_compare1129 {E m U U' : ℝ} (hE : 0 ≤ E) (hm : (1 + 2 * E) ^ 2 ≤ m)
    (hU : 1 ≤ U) (hU' : 1 ≤ U') (h : |U' - U| ≤ E * (1 / 2 * Real.log (m * U))) :
    Real.log (m * U') ≤ 2 * Real.log (m * U) ∧ Real.log (m * U) ≤ 2 * Real.log (m * U') := by
  have hm1 : (1 : ℝ) ≤ m := by nlinarith
  have hX : (1 : ℝ) ≤ m * U := by nlinarith
  have hX' : (1 : ℝ) ≤ m * U' := by nlinarith
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor
  · have hs0 : 0 ≤ Real.sqrt (m * U) := Real.sqrt_nonneg _
    have hss : Real.sqrt (m * U) ^ 2 = m * U := Real.sq_sqrt (by linarith)
    have hs : 1 + 2 * E ≤ Real.sqrt (m * U) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    have hlog : Real.log (m * U) ≤ 2 * (Real.sqrt (m * U) - 1) := by
      have h3 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : (0:ℝ) < m * U))
      rw [Real.log_sqrt (by linarith)] at h3
      linarith
    have hU'le : U' ≤ U + E * (Real.sqrt (m * U) - 1) := by nlinarith
    have key : m * U' ≤ (m * U) ^ 2 := by
      have a1 : m * U' ≤ m * U + m * (E * (Real.sqrt (m * U) - 1)) := by nlinarith
      have a2 : m * (E * (Real.sqrt (m * U) - 1)) ≤ (m * U) * (E * Real.sqrt (m * U)) := by
        have b1 : E * (Real.sqrt (m * U) - 1) ≤ E * Real.sqrt (m * U) := by nlinarith
        have b2 : 0 ≤ E * Real.sqrt (m * U) := by positivity
        have b3 : m ≤ m * U := by nlinarith
        have b4 : 0 ≤ E * (Real.sqrt (m * U) - 1) := by nlinarith
        nlinarith
      have a3 : 1 + E * Real.sqrt (m * U) ≤ m * U := by nlinarith
      nlinarith
    have := Real.log_le_log (by linarith : (0:ℝ) < m * U') key
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  · have key : m * U ≤ (m * U') ^ 2 := by
      by_contra hcon
      rw [not_le] at hcon
      have hUgt : m * U' ^ 2 < U := by
        have : m * (m * U' ^ 2) < m * U := by nlinarith
        exact lt_of_mul_lt_mul_left this (by linarith)
      have hmU : m < U := by nlinarith
      set u := Real.sqrt U with hu
      have hu0 : 0 ≤ u := Real.sqrt_nonneg _
      have huu : u ^ 2 = U := Real.sq_sqrt (by linarith)
      have hupos : 0 < u := Real.sqrt_pos.2 (by linarith)
      have hlogu : Real.log U ≤ 2 * (u - 1) := by
        have h3 := Real.log_le_sub_one_of_pos hupos
        rw [hu, Real.log_sqrt (by linarith)] at h3
        rw [hu]
        linarith
      have hL : Real.log (m * U) ≤ 2 * Real.log U := by
        have := Real.log_le_log (by linarith : (0:ℝ) < m * U)
          (by nlinarith : m * U ≤ U ^ 2)
        rwa [Real.log_pow, Nat.cast_ofNat] at this
      have hU'u : U' < u := by
        by_contra h'
        rw [not_lt] at h'
        nlinarith
      have hUle : U ≤ U' + E * (2 * (u - 1)) := by nlinarith
      have hu1 : 1 + 2 * E < u := by
        by_contra h'
        rw [not_lt] at h'
        nlinarith
      nlinarith
    have := Real.log_le_log (by linarith : (0:ℝ) < m * U) key
    rwa [Real.log_pow, Nat.cast_ofNat] at this

/-- Knapowski 1962 page 170: zeros of `f(s) = L(s, χ) L(s + δ₁, χ χ₁)` with
`χ ≠ 1` and `β₁ < 1` have real part below 1. PROVED from Mathlib.
AI wrote the Lean code. Binary Goldbach is open. -/
private theorem f_re_lt_one1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m)
    (β₁ : ℝ) (hβ1 : β₁ < 1) (hχ : χ ≠ 1) (s : ℂ)
    (hf : χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) = 0) :
    s.re < 1 := by
  by_contra h
  push_neg at h
  have h1 : χ.LFunction s ≠ 0 := LFunction_ne_zero_of_one_le_re χ (.inl hχ) h
  have hre : 1 ≤ (s + ((1 - β₁ : ℝ) : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]; linarith
  have hne1 : s + ((1 - β₁ : ℝ) : ℂ) ≠ 1 := by
    intro he
    have := congrArg Complex.re he
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at this
    linarith
  have h2 := LFunction_ne_zero_of_one_le_re (χ * χ₁) (.inr hne1) hre
  exact mul_ne_zero h1 h2 hf

/-- LEAF: Knapowski 1962 page 170, lemma (i), displays (2.3) and (2.4).
Class MEDIUM. For `α > 1` there is a zero `ρ' = β' + i γ'` of
`f(s) = L(s, χ) L(s + δ₁, χ χ₁)` with `β' ≥ β₀`, `|γ' - γ₀| ≤ e^(5α) λ`, and
`f(s) ≠ 0` for `β' + 1 / (α log kU) ≤ σ ≤ 2`, `|t - γ'| ≤ e^(4α)`.
Lean detail, not in the print: the point `s = β₁` is excluded from the zeros
throughout, because for `χ = χ₁` the Lean product vanishes there, the pole of
the second factor having a finite value in Mathlib, while the printed `f` does
not. The printed proof is a finite iteration over rectangles.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_knapowski_lemma_i_1129 (α : ℝ) (hα : 1 < α) (m : ℕ) [NeZero m]
    (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) (hβ1 : β₁ < 1) (hχ₁ : χ₁ ≠ 1)
    (hquad : χ₁ * χ₁ = 1) (hz : χ₁.LFunction (β₁ : ℂ) = 0) (hχ : χ ≠ 1)
    (ρ₀ : ℂ) (hre : 1 / 2 ≤ ρ₀.re) (hne : ρ₀ ≠ (β₁ : ℂ))
    (hf : χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0) :
    ∃ ρ' : ℂ, ρ' ≠ (β₁ : ℂ) ∧
      χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 ∧
      ρ₀.re ≤ ρ'.re ∧
      |ρ'.im - ρ₀.im| ≤
        Real.exp (5 * α) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) ∧
      ∀ s : ℂ, ρ'.re + 1 / (α * Real.log (m * (1 + |ρ₀.im|))) ≤ s.re → s.re ≤ 2 →
        |s.im - ρ'.im| ≤ Real.exp (4 * α) → s ≠ (β₁ : ℂ) →
        χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) ≠ 0 := by
  set L := Real.log (m * (1 + |ρ₀.im|)) with hLdef
  set f : ℂ → ℂ := fun s =>
    χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) with hfdef
  have hm2 : (2 : ℝ) ≤ m := by
    have hm1 : m ≠ 1 := by
      rintro rfl
      exact hχ₁ (DirichletCharacter.level_one χ₁)
    have : 2 ≤ m := by
      have := NeZero.ne m
      omega
    exact_mod_cast this
  have hLpos : 0 < L := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ 1 + |ρ₀.im| := by linarith [abs_nonneg ρ₀.im]
    nlinarith
  have hαpos : 0 < α := by linarith
  set δ := 1 / (α * L) with hδdef
  have hδpos : 0 < δ := by positivity
  set E := Real.exp (4 * α) with hEdef
  have hEpos : 0 < E := Real.exp_pos _
  have hβ0 : ρ₀.re < 1 := f_re_lt_one1129 χ₁ χ β₁ hβ1 hχ ρ₀ hf
  set X := (1 - ρ₀.re) * α * L with hXdef
  have hXnn : 0 ≤ X := by
    have : 0 < 1 - ρ₀.re := by linarith
    positivity
  have hαE : α ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
  have h5 : Real.exp (5 * α) = Real.exp α * E := by
    rw [hEdef, ← Real.exp_add]; ring_nf
  by_contra H
  push_neg at H
  have step : ∀ n : ℕ, (n : ℝ) < X + 1 → ∃ ρ : ℂ, ρ ≠ (β₁ : ℂ) ∧
      χ.LFunction ρ * (χ * χ₁).LFunction (ρ + ((1 - β₁ : ℝ) : ℂ)) = 0 ∧
      ρ₀.re + n * δ ≤ ρ.re ∧ |ρ.im - ρ₀.im| ≤ n * E := by
    intro n
    induction n with
    | zero => intro _; exact ⟨ρ₀, hne, hf, by simp, by simp⟩
    | succ n ih =>
      intro hn
      push_cast at hn
      obtain ⟨ρ, hρne, hρf, hρre, hρim⟩ := ih (by linarith)
      have hnX : (n : ℝ) < X := by linarith
      have hshift : |ρ.im - ρ₀.im| ≤
          Real.exp (5 * α) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) := by
        refine hρim.trans ?_
        rw [h5, ← hLdef]
        have : (n : ℝ) * E ≤ X * E := by nlinarith
        refine this.trans ?_
        rw [hXdef]
        have h1 : 0 ≤ (1 - ρ₀.re) * L := by
          have : 0 < 1 - ρ₀.re := by linarith
          positivity
        have : (1 - ρ₀.re) * α * L * E = α * E * ((1 - ρ₀.re) * L) := by ring
        rw [this]
        have : Real.exp α * E * ((1 - ρ₀.re) * L) =
            (Real.exp α * E) * ((1 - ρ₀.re) * L) := by ring
        rw [this]
        apply mul_le_mul_of_nonneg_right _ h1
        exact mul_le_mul_of_nonneg_right hαE hEpos.le
      have hn0 : (0 : ℝ) ≤ n * δ := by positivity
      obtain ⟨s, hs1, _hs2, hs3, hs4, hs5⟩ :=
        H ρ hρne hρf (by linarith) hshift
      refine ⟨s, hs4, hs5, ?_, ?_⟩
      · have h' : ρ.re + δ ≤ s.re := hs1
        have : ρ₀.re + ((n : ℝ) + 1) * δ = ρ₀.re + n * δ + δ := by ring
        push_cast
        linarith
      · have h' : |s.im - ρ.im| ≤ E := hs3
        have := abs_sub_le s.im ρ.im ρ₀.im
        have : ((n : ℝ) + 1) * E = n * E + E := by ring
        push_cast
        linarith
  obtain ⟨ρ, _, hρf, hρre, _⟩ := step ⌈X⌉₊ (Nat.ceil_lt_add_one hXnn)
  have hc : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have hXδ : X * δ = 1 - ρ₀.re := by
    rw [hXdef, hδdef]; field_simp
  have : 1 ≤ ρ.re := by
    have : X * δ ≤ (⌈X⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right hc hδpos.le
    linarith
  have := f_re_lt_one1129 χ₁ χ β₁ hβ1 hχ ρ hρf
  linarith


/-! ## Re-land of the in-tree split

The coarse LEAFs of this file, `leaf_knapowski_lemma_iii_1129` and
`leaf_knapowski_sections3to6_1129`, are already proved in the tree, in
`LeanLab.ExceptionalSet.SPLIT_knapowski_sections3to6_1129`, but that module
imports this file, so its theorems cannot be used here. The micro-split it
rests on, `LeanLab.ExceptionalSet.SPLIT_SPLIT_knapowski_sections3to6_1129_824`,
does not import this file. The block below restates the four display LEAFs of
the split, together with its elementary steps, over the micro-split, and
discharges the two coarse LEAFs of this file. Nothing is weakened: the four
display statements and the assembly are copied verbatim from
`SPLIT_knapowski_sections3to6_1129`, only the names carry the suffix
`_glue1129` and the two conclusions are written out instead of `type_of%`. -/

section KnapowskiSec36Glue1129

open LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

/-- LEAF: Knapowski 1962 page 172, displays (3.3), (3.4), (3.5), (3.6). Class MEDIUM.
Term by term integration of the Dirichlet series of `f'/f`, the vanishing of
`R_r(n, A, B)` outside `e^((A-B)r) ≤ n ≤ e^((A+B)r)`, the bound
`|R_r| ≤ 2/(Bπ) < δ'/α`, and then `log p ≤ 3αc₁₃ log kU'`, `λ' ≤ e^λ'`:
`|J_r(ρ')| ≤ 3c₁₃ e^((3αc₁₃+1)λ') Σ_{(kU')^h₁ ≤ p^m ≤ (kU')^h₂} (1 + χ₁(p^m) p^(-mδ₁)) / p^m`
with `h₁ = αc₁₂`, `h₂ = 3αc₁₃`, for every integer `r` in the range (3.1),
`c₁₂ λ' ≤ r ≤ c₁₃ λ'`. The printed `r ≥ 12` of (3.2) is weakened to `r ≥ 2`,
all that (3.5) needs. Here `χ₁` is real, `χ₁ * χ₁ = 1`.
AI wrote the Lean code. Binary Goldbach is open. -/
private theorem d36_glue1129 : ∀ c₁₂ c₁₃ α : ℝ, 0 < c₁₂ → c₁₂ ≤ c₁₃ → 1 < α →
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      β₁ < 1 → χ₁ * χ₁ = 1 → χ ≠ 1 →
      ∀ ρ : ℂ, 1 / 2 ≤ ρ.re → ρ.re < 1 →
      ∀ r : ℕ, 2 ≤ r → c₁₂ * lamKnap1129 m ρ ≤ r → (r : ℝ) ≤ c₁₃ * lamKnap1129 m ρ →
        ‖JrKnap1129 χ₁ χ (1 - β₁) α ρ r‖ ≤
          3 * c₁₃ * Real.exp ((3 * α * c₁₃ + 1) * lamKnap1129 m ρ) *
            primePowSum1129 χ₁ (1 - β₁) (α * c₁₂) (3 * α * c₁₃) (m * (1 + |ρ.im|)) := by
  intro c₁₂ c₁₃ α h12 h13 hα m hm χ₁ χ β₁ hβ hχ₁ _ ρ hρ hρ' r hr hr₁ hr₂
  let Xa : ℝ := m * (1 + |ρ.im|)
  let gap := 1 - ρ.re
  let B := α / gap
  have hmpos : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hX : 1 ≤ Xa := by
    dsimp [Xa]
    nlinarith [mul_nonneg (zero_le_one.trans hmpos) (abs_nonneg ρ.im)]
  have hδ : 0 < gap := sub_pos.mpr hρ'
  have hB : 0 < B := div_pos (by linarith) hδ
  let W := (Finset.Icc ⌈Xa ^ (α * c₁₂)⌉₊ ⌊Xa ^ (3 * α * c₁₃)⌋₊).filter IsPrimePow
  let b := charFactor824 χ₁ χ (1 - β₁)
  let lambdaValue := lamKnap1129 m ρ
  let C := 3 * c₁₃ * Real.exp ((3 * α * c₁₃ + 1) * lambdaValue)
  let a := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * b n / (n : ℂ) ^ ρ
  have hsum : JrKnap1129 χ₁ χ (1 - β₁) α ρ r = ∑ n ∈ W, a n * lineWeight824 B r n := by
    rw [leaf_knapowski_integrate_series_824 χ₁ χ (sub_pos.mpr hβ) (by linarith) hρ hρ' hr]
    apply tsum_eq_sum
    intro n hn
    by_cases hp : IsPrimePow n
    · have hn0 := hp.one_lt.trans' Nat.zero_lt_one
      rw [leaf_knapowski_weight_line_shift_824 hB hr hn0]
      apply mul_eq_zero_of_right
      apply leaf_knapowski_weight_support_824 hB hr
      by_contra! hu
      exact hn (Finset.mem_filter.mpr
        ⟨leaf_knapowski_window_indices_824 (zero_lt_one.trans_le hX) (by linarith) hδ hn0
          hr₁ hr₂ hu, hp⟩)
    · simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]
  rw [hsum]
  change _ ≤ C * ∑ n ∈ W, (1 + (χ₁ (n : ZMod m)).re * (n : ℝ) ^ (-(1 - β₁))) / n
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro n hn
  obtain ⟨hnW, hp⟩ := Finset.mem_filter.mp hn
  have hn1 := hp.one_lt.le
  have hn0 := Nat.zero_lt_one.trans_le hn1
  let v := 1 + (χ₁ (n : ZMod m)).re * (n : ℝ) ^ (-(1 - β₁))
  have hb : ‖b n‖ ≤ v := leaf_knapowski_coefficient_norm_824 χ₁ χ hχ₁ (by linarith) hn1
  have hv : 0 ≤ v := (norm_nonneg _).trans hb
  have hnX := (Nat.le_floor_iff (Real.rpow_nonneg (zero_le_one.trans hX) _)).mp
    (Finset.mem_Icc.mp hnW).2
  have hw := leaf_knapowski_window_weight_824 hX (by exact_mod_cast hn1 : (1:ℝ) ≤ n)
    (show 0 < α by linarith) (show 0 ≤ c₁₃ by linarith) hδ hnX
  have hR : ‖lineWeight824 B r n‖ ≤ gap / α := by
    rw [leaf_knapowski_weight_line_shift_824 hB hr hn0]
    have h := leaf_knapowski_display35_824 (u := 2 * B * r - Real.log n) hB hr
    change ‖fourierWeight824 B _ r‖ ≤ _ at h
    refine h.trans ?_
    calc
      2 / (B * Real.pi) ≤ 1 / B := by
        rw [div_le_div_iff₀ (by positivity) hB]
        nlinarith [mul_le_mul_of_nonneg_left Real.pi_gt_three.le hB.le]
      _ = _ := by dsimp [B]; field_simp
  have hΛ : ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ Real.log n := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      using (ArithmeticFunction.vonMangoldt_le_log (n := n))
  dsimp only [a]
  rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hn0]
  calc
    _ ≤ (Real.log n * v / (n : ℝ) ^ ρ.re) * (gap / α) := by gcongr
    _ = (gap / α * Real.log n / (n : ℝ) ^ (1 - gap)) * v := by dsimp [gap]; ring_nf
    _ ≤ (C / n) * v := mul_le_mul_of_nonneg_right hw hv
    _ = _ := by dsimp [v]; ring

/-- LEAF: Knapowski 1962 pages 172 to 173, displays (4.1) and (4.2). Class HARD.
The theorem of residues moves the line of `J_r` to `Re w = -1/2 - β'`; the
residue at `w = ρ - ρ'` is `a_ρ^r` times the multiplicity, and with
`|f'/f(ρ' + w)| ≤ c₁₄ log k(|t| + |γ'| + 1)` on the new line, Prachar page 227,
and `r ≥ c₁₂ λ'`, `c₁₂ ≥ 12`, the new integral is below `1/α^r` for
`k ≥ c₁₆`. So `|J_r(ρ')| ≥ |Σ_ρ a_ρ^r| - 1/α^r`. The conclusion also states
the absolute convergence of `Σ_ρ |a_ρ|^r`, which (4.1) uses silently.
The constant `c₀` of the range (1.2) and the threshold `K` may depend on `α`.
AI wrote the Lean code. Binary Goldbach is open. -/
private theorem d4142_glue1129 : ∀ c₁₂ α : ℝ, 12 ≤ c₁₂ → 1 < α →
    ∃ c₀ K : ℝ, 0 < c₀ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
      ∀ ρ : ℂ, ρ ≠ (β₁ : ℂ) → fKnap1129 χ₁ χ (1 - β₁) ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 →
      ∀ r : ℕ, 12 ≤ r → c₁₂ * lamKnap1129 m ρ ≤ r →
        Summable (fun z : ℂ => (zerosKnap1129 χ₁ χ β₁).indicator
          (fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℝ) *
            ‖aKnap1129 α ρ z‖ ^ r) z) ∧
        ‖zeroSumKnap1129 χ₁ χ β₁ α ρ (zerosKnap1129 χ₁ χ β₁) r‖ - 1 / α ^ r ≤
          ‖JrKnap1129 χ₁ χ (1 - β₁) α ρ r‖ := by
  intro c α hc hα
  obtain ⟨b,hb,hregular⟩ := leaf_knapowski_exceptional_order_824
  obtain ⟨K,hsmall⟩ := leaf_knapowski_left_small_824
  refine ⟨min b 1,max K (Real.exp 4),lt_min hb one_pos,?_⟩
  intro q hq χ₁ χ β hK hβ hβ' hχ₁ hquad hz hχ ρ _ _ hρ hρ' r hr hrc
  have he := (le_max_right K (Real.exp 4)).trans hK
  have hqpos : (0:ℝ) < q := (Real.exp_pos _).trans_le he
  have hlog : 4 ≤ Real.log q := (Real.le_log_iff_exp_le hqpos).mpr he
  have hq2 : 2 ≤ q := by
    have H := Real.add_one_le_exp 4
    exact_mod_cast (by linarith : (2:ℝ) ≤ q)
  have hden : 0 < Real.log q := by linarith
  have h1 := div_le_div_of_nonneg_right (min_le_left b 1) hden.le
  have h2 := div_le_div_of_nonneg_right (min_le_right b 1) hden.le
  have hrec : 1/Real.log q ≤ 1/4 := by apply one_div_le_one_div_of_le <;> linarith
  have hb' : 3/4 ≤ β := by linarith
  have hX : (1:ℝ) ≤ q*(1+|ρ.im|) := by
    apply one_le_mul_of_one_le_of_one_le
    · exact_mod_cast (by omega : 1 ≤ q)
    · linarith [abs_nonneg ρ.im]
  have hl : 0 ≤ lamKnap1129 q ρ := mul_nonneg (sub_nonneg.mpr hρ'.le) (Real.log_nonneg hX)
  obtain ⟨hint,hnorm⟩ := hsmall q χ₁ χ β α ρ r ((le_max_left _ _).trans hK) hb' hβ' hα hρ hρ' hr
    ((mul_le_mul_of_nonneg_right hc hl).trans hrc)
  have H := leaf_knapowski_shift_identity_824 χ₁ χ hq2 hχ hb' hβ' hα hρ hρ' hr
    (hregular q χ₁ χ β hq2 (by linarith) hβ' hχ₁ hquad hz hχ) hint
  refine ⟨leaf_knapowski_residue_summable_824 χ₁ χ hq2 hχ hβ' hα hρ hρ' hr,?_⟩
  let S := zeroSumKnap1129 χ₁ χ β α ρ (zerosKnap1129 χ₁ χ β) r
  let J := JrKnap1129 χ₁ χ (1-β) α ρ r
  let Ileft := leftIntegral824 χ₁ χ β α ρ r
  change J = -S-Ileft at H
  change ‖S‖-1/α^r ≤ ‖J‖
  have hh : -S = J+Ileft := by rw [H]; ring
  have hh' := norm_add_le J Ileft
  rw [← hh,norm_neg] at hh'
  linarith

/-- LEAF: Knapowski 1962 pages 173 to 175, section 5 up to the bound
`I < c₂₃ λ'/α^r` before (5.1). Class HARD. The zeros outside `Q(γ', δ')`
are covered by the squares `K_μν`, `K_μ`, the domains `D₁`, `D₂` and their
mirror images; lemma (iii) counts them, lemma (i), here the hypotheses
(2.3), (2.4), empties the rest, and `12 ≤ r ≤ c₁₃ λ'` with
`3r/(δ' log kU) < 7c₁₃` sums the geometric series. The constant `c₂₃`
depends on `c₁₂`, `c₁₃` and lemma (iii) only, not on `α`; the threshold
`k₀(α)` does. Hypotheses as in the coarse LEAF.
AI wrote the Lean code. Binary Goldbach is open. -/
private theorem d51far_glue1129 : ∀ c₁₂ c₁₃ : ℝ, 12 ≤ c₁₂ → c₁₂ ≤ c₁₃ →
    ∃ c₂₃ : ℝ, 0 < c₂₃ ∧ ∀ α : ℝ, 1 < α → ∃ c₀ K : ℝ, 0 < c₀ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          ∀ ρ' : ℂ, ρ' ≠ (β₁ : ℂ) →
            χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 →
            ρ₀.re ≤ ρ'.re → ρ'.re < 1 →
            |ρ'.im - ρ₀.im| ≤
              Real.exp (5 * α) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) →
            (∀ s : ℂ, ρ'.re + 1 / (α * Real.log (m * (1 + |ρ₀.im|))) ≤ s.re → s.re ≤ 2 →
              |s.im - ρ'.im| ≤ Real.exp (4 * α) → s ≠ (β₁ : ℂ) →
              χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) ≠ 0) →
            ∀ r : ℕ, 12 ≤ r → c₁₂ * lamKnap1129 m ρ' ≤ r → (r : ℝ) ≤ c₁₃ * lamKnap1129 m ρ' →
              absZeroSumKnap1129 χ₁ χ β₁ α ρ'
                  (zerosKnap1129 χ₁ χ β₁ \ nearQKnap1129 ρ') r ≤
                c₂₃ * lamKnap1129 m ρ' / α ^ r := by
  classical
  intro c₁₂ c₁₃ hc₁₂ hc₁₃
  obtain ⟨C, hC, hmass⟩ := leaf_knapowski_box_mass_824
  obtain ⟨c₀, c₈, hc₀, hc₈, hgap⟩ := lemma_ii_of_principal1129
    LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129.principal_zero_free1129
  let G := ∑' p : Bool × ℕ × ℕ, ((p.2.1 : ℝ)+2) * Real.exp (-(p.2.1 : ℝ)) *
    (((p.2.2 : ℝ)+2) / max 1 (p.2.2 : ℝ)^3)
  have hG : 0 ≤ G := tsum_nonneg fun _ => by positivity
  refine ⟨(C+1) * (1+1/c₈) * Real.exp (7*c₁₃) * (G+1), by positivity, ?_⟩
  intro α hα
  let E := Real.exp (5*α)
  refine ⟨c₀, max 2 ((1+2*E)^2), hc₀, ?_⟩
  intro m hm χ₁ χ β hK hβ hβ1 hχ₁ hquad hzero hχ ρ₀ hlo hne0 hz0 ρ hne hz hle hhi hheight hfree r hr _ hrupper
  have hm2 : (2 : ℝ) ≤ m := (le_max_left _ _).trans hK
  have hρ := hlo.trans hle
  let U := 1 + |ρ₀.im|
  let V := 1 + |ρ.im|
  let δ := 1 - ρ.re
  let Xa : ℝ := m * U
  let Y : ℝ := m * V
  let v := lamKnap1129 m ρ
  have hU : 1 ≤ U := by dsimp [U]; linarith [abs_nonneg ρ₀.im]
  have hV : 1 ≤ V := by dsimp [V]; linarith [abs_nonneg ρ.im]
  have hX : 1 < Xa := by dsimp [Xa]; nlinarith [mul_nonneg (show (0 : ℝ) ≤ m by positivity) (sub_nonneg.mpr hU)]
  have hx := Real.log_pos hX
  have hδ : 0 < δ := sub_pos.mpr hhi
  have hv : c₈ ≤ v := hgap m hm χ₁ χ β hβ hβ1 hχ₁ hquad hzero hχ ρ hρ hne hz
  have hvpos := hc₈.trans_le hv
  have hcmp : Real.log Y ≤ 2 * Real.log Xa := by
    apply (log_compare1129 (E := E) (Real.exp_pos _).le ((le_max_right _ _).trans hK) hU hV ?_).1
    have habs : |V-U| ≤ |ρ.im-ρ₀.im| := by simpa [V,U] using abs_abs_sub_abs_le_abs_sub ρ.im ρ₀.im
    apply habs.trans (hheight.trans ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hx.le) (Real.exp_pos _).le
  let Z := zerosKnap1129 χ₁ χ β \ nearQKnap1129 ρ
  let M := fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1-β)) z : ℝ)
  let K := fun z => ‖aKnap1129 α ρ z‖ ^ r
  let P := Real.exp (7*c₁₃)
  let A := C * (1+v)
  let B := P / α^r
  have ha : 0 < α := by linarith
  have hP : 0 < P := Real.exp_pos _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsum := leaf_knapowski_sum_boxes_824 (Z := Z) (farBoxIndex824 ρ) M K
    (fun _ => Nat.cast_nonneg _) (fun _ => by dsimp [K]; positivity) hA hB (by
      intro s i j T hT
      have H := hmass m χ₁ χ β ρ (by exact_mod_cast hm2) hχ hβ1 hρ hhi s i j T
        (fun z h => ⟨(hT z h).1.1,(hT z h).2⟩)
      dsimp only [A,v,M]
      nlinarith only [H]) (by
      intro z hzZ
      have hz' := leaf_knapowski_zero_re_824 χ₁ χ hβ1 hχ hzZ.1
      apply leaf_knapowski_far_coefficient_824 hα (by linarith : 0 ≤ 7*c₁₃) hρ hhi hz'.le hzZ.2 hr
      intro hright hheight'
      have hh : z.re < ρ.re + 1 / (α * Real.log Xa) := by
        by_contra! hh
        exact hfree z hh (by linarith) hheight' hzZ.1.1 hzZ.1.2.2
      exact leaf_knapowski_height_exponent_824 ha hδ hx (by linarith : 0 ≤ c₁₃) (Nat.cast_nonneg r)
        (by linarith) hcmp hrupper)
  refine hsum.2.trans ?_
  change C*(1+v)*(P/α^r)*G ≤ (C+1)*(1+1/c₈)*P*(G+1)*v/α^r
  rw [le_div_iff₀ (pow_pos ha _)]
  have hcancel : C*(1+v)*(P/α^r)*G*α^r = C*(1+v)*P*G := by field_simp
  rw [hcancel]
  have h1 : 1 ≤ (1/c₈)*v := by rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc₈]; linarith
  have hbound : 1+v ≤ (1+1/c₈)*v := by nlinarith
  calc
    _ ≤ (C+1)*((1+1/c₈)*v)*P*(G+1) := by gcongr <;> linarith
    _ = _ := by ring

/-- LEAF: Knapowski 1962 page 175, the use of lemma (iii), display (2.5) page
171, in (6.1): `N ≤ M`. Class HARD. With `ω = δ' ≤ 1/2`, `t₀ = γ'`, the
zeros of `f` in `Q(γ', δ')` are finitely many, and counted with multiplicity
they number at most `c₉ δ' log k(|γ'| + 1) = c₉ λ'`. Also `ρ'` itself is
counted, with multiplicity at least 1, so `N ≥ 1`, which the print uses
silently. DECISION: counted with multiplicity, unlike the existing
`leaf_knapowski_lemma_iii_1129`, because Turan (1.6) takes the list
`a_ρ` with repetitions.
AI wrote the Lean code. Binary Goldbach is open. -/
private theorem diii_near_glue1129 : ∃ c₉ c₀ K : ℝ, 0 < c₉ ∧ 0 < c₀ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
      ∀ ρ : ℂ, ρ ≠ (β₁ : ℂ) → fKnap1129 χ₁ χ (1 - β₁) ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 →
        (zerosKnap1129 χ₁ χ β₁ ∩ nearQKnap1129 ρ).Finite ∧
        1 ≤ analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) ρ ∧
        ∑ᶠ z ∈ zerosKnap1129 χ₁ χ β₁ ∩ nearQKnap1129 ρ,
            (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℝ) ≤
          c₉ * lamKnap1129 m ρ := by
  classical
  obtain ⟨C, hC, hcount⟩ := leaf_knapowski_product_square_824
  obtain ⟨c₀, c₈, hc₀, hc₈, hgap⟩ := lemma_ii_of_principal1129
    LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129.principal_zero_free1129
  refine ⟨(C + 1) * (1 + 1 / c₈), c₀, 2, by positivity, hc₀, ?_⟩
  intro m hm χ₁ χ β hm2 hβ hβ1 hχ₁ hquad hzero hχ ρ hne hz hlo hup
  have hfin := leaf_knapowski_near_finite_824 χ₁ χ hχ hβ1 ρ
  refine ⟨hfin, leaf_knapowski_zero_order_824 χ₁ χ hχ hβ1 hne hz, ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hbound := hcount m χ₁ χ β ρ.im (1 - ρ.re) (by exact_mod_cast hm2) hχ hβ1
    (sub_pos.mpr hup) hfin.toFinset (by
      intro z h
      obtain ⟨⟨hb, hre, _⟩, hi, hr, _⟩ := (Set.Finite.mem_toFinset hfin).mp h
      exact ⟨hb, max_le hre.le hr, le_min hi (by linarith)⟩)
  let v := lamKnap1129 m ρ
  have hv : c₈ ≤ v := hgap m hm χ₁ χ β hβ hβ1 hχ₁ hquad hzero hχ ρ hlo hne hz
  change _ ≤ (C + 1) * (1 + 1 / c₈) * v
  refine hbound.trans ?_
  change C * (1 + v) ≤ _
  have hone : 1 ≤ (1 / c₈) * v := by rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc₈]; linarith
  have hvpos : 0 < v := hc₈.trans_le hv
  nlinarith [mul_nonneg hC (sub_nonneg.mpr hone)]

/-- Knapowski 1962 page 175, (5.1) from (4.2) and the bound on `I`: the sum
over all zeros splits into the sum over `Q(γ', δ')` and the rest, and the
rest is at most `I` in norm. PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
private theorem display51_split_glue1129 (S Q : Set ℂ) (g : ℂ → ℂ)
    (hs : Summable fun z => S.indicator (fun z => ‖g z‖) z) :
    ‖∑' z, (S ∩ Q).indicator g z‖ - ∑' z, (S \ Q).indicator (fun z => ‖g z‖) z ≤
      ‖∑' z, S.indicator g z‖ := by
  have hb : ∀ (T : Set ℂ), T ⊆ S → ∀ z, ‖T.indicator g z‖ ≤ S.indicator (fun z => ‖g z‖) z := by
    intro T hT z
    rw [norm_indicator_eq_indicator_norm]
    by_cases h : z ∈ T
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hT h)]
    · rw [Set.indicator_of_notMem h]
      exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) z
  have h1 : Summable ((S ∩ Q).indicator g) :=
    Summable.of_norm_bounded hs (hb _ Set.inter_subset_left)
  have h2 : Summable ((S \ Q).indicator g) :=
    Summable.of_norm_bounded hs (hb _ Set.sdiff_subset)
  have h2n : Summable fun z => ‖(S \ Q).indicator g z‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hb _ Set.sdiff_subset) hs
  have hsplit : ∀ z, S.indicator g z = (S ∩ Q).indicator g z + (S \ Q).indicator g z := by
    intro z
    by_cases hS : z ∈ S <;> by_cases hQ : z ∈ Q <;> simp [Set.indicator, hS, hQ]
  rw [tsum_congr hsplit, h1.tsum_add h2]
  have hn : ‖∑' z, (S \ Q).indicator g z‖ ≤ ∑' z, (S \ Q).indicator (fun z => ‖g z‖) z := by
    refine (norm_tsum_le_tsum_norm h2n).trans (le_of_eq ?_)
    exact tsum_congr (fun z => norm_indicator_eq_indicator_norm g z)
  have h3 := norm_add_le (∑' z, (S ∩ Q).indicator g z + ∑' z, (S \ Q).indicator g z)
    (-∑' z, (S \ Q).indicator g z)
  rw [add_neg_cancel_right, norm_neg] at h3
  linarith

/-- Turan's theorem (1.6), the LEAF `leaf_turan_second_main1129`, applied to
a finite family `a(z)`, `z ∈ F`, each repeated `w(z)` times, with one member
of norm at least 1 and positive weight: the form used in (6.1), where the
family is `a_ρ`, `ρ ∈ Q(γ', δ')`, with multiplicities and `a_ρ' = 1`.
PROVED, CONDITIONAL ON the Turan LEAF.
AI wrote the Lean code. Binary Goldbach is open. -/
private theorem turan_weighted_glue1129 (hT : type_of% @leaf_turan_second_main1129)
    (F : Finset ℂ) (w : ℂ → ℕ) (a : ℂ → ℂ) {z₀ : ℂ} (hz₀ : z₀ ∈ F) (hw : 1 ≤ w z₀)
    (ha : 1 ≤ ‖a z₀‖) (g M : ℝ) (hg : 0 < g)
    (hN : ((∑ z ∈ F, w z : ℕ) : ℝ) ≤ M) :
    ∃ κ : ℕ, g ≤ κ ∧ (κ : ℝ) ≤ g + M ∧
      (M / (23 * (g + M))) ^ M ≤ ‖∑ z ∈ F, (w z : ℂ) * a z ^ κ‖ := by
  set s : Multiset ℂ := F.val.bind (fun z => Multiset.replicate (w z) (a z)) with hs
  set l : List ℂ := s.toList with hl
  have hsum : ∀ κ : ℕ, ∑ z ∈ F, (w z : ℂ) * a z ^ κ = (l.map (· ^ κ)).sum := by
    intro κ
    have e1 : (l.map (· ^ κ)).sum = (s.map (· ^ κ)).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, hl, Multiset.coe_toList]
    rw [e1, hs, Multiset.map_bind, Multiset.sum_bind, Finset.sum_eq_multiset_sum]
    congr 1
    apply Multiset.map_congr rfl
    intro z _
    simp [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
  have hlen : l.length = ∑ z ∈ F, w z := by
    rw [hl, Multiset.length_toList, hs, Multiset.card_bind, Finset.sum_eq_multiset_sum]
    congr 1
    apply Multiset.map_congr rfl
    intro z _
    simp
  have hmem : a z₀ ∈ l := by
    rw [hl, Multiset.mem_toList, hs, Multiset.mem_bind]
    exact ⟨z₀, hz₀, Multiset.mem_replicate.2 ⟨by omega, rfl⟩⟩
  have hNpos : 0 < l.length := List.length_pos_of_mem hmem
  obtain ⟨j, hj⟩ := List.mem_iff_get.1 hmem
  let z' : Fin l.length → ℂ := fun i => l.get i
  let f : Fin l.length → ℝᵒᵈ := fun i => OrderDual.toDual ‖z' i‖
  let σ := Tuple.sort f
  have hmono := Tuple.monotone_sort f
  have hanti : Antitone fun i => ‖z' (σ i)‖ := fun i i' hii' =>
    OrderDual.toDual_le_toDual.1 (hmono hii')
  have hNM : (l.length : ℝ) ≤ M := by rw [hlen]; exact hN
  obtain ⟨κ, h1, h2, h3⟩ := hT hNpos (fun i => z' (σ i)) hanti g M hg hNM
  refine ⟨κ, h1, h2, ?_⟩
  have hperm : ∑ i, z' (σ i) ^ κ = ∑ z ∈ F, (w z : ℂ) * a z ^ κ := by
    rw [Equiv.sum_comp σ (fun i => z' i ^ κ), hsum]
    exact Fin.sum_univ_fun_getElem l (· ^ κ)
  have hmax : 1 ≤ ‖z' (σ ⟨0, hNpos⟩)‖ := by
    have h0 : (⟨0, hNpos⟩ : Fin l.length) ≤ σ.symm j := Fin.mk_le_of_le_val (Nat.zero_le _)
    have := hanti h0
    simp only [Equiv.apply_symm_apply] at this
    have hz : z' j = a z₀ := hj
    rw [hz] at this
    linarith
  have hM : 0 < M := lt_of_lt_of_le (by exact_mod_cast hNpos) hNM
  have hbase : 0 ≤ (M / (23 * (g + M))) ^ M :=
    Real.rpow_nonneg (div_nonneg hM.le (by positivity)) _
  calc (M / (23 * (g + M))) ^ M
      ≤ (M / (23 * (g + M))) ^ M * ‖z' (σ ⟨0, hNpos⟩)‖ ^ κ :=
        le_mul_of_one_le_right hbase (one_le_pow₀ hmax)
    _ ≤ ‖∑ i, z' (σ i) ^ κ‖ := h3
    _ = ‖∑ z ∈ F, (w z : ℂ) * a z ^ κ‖ := by rw [hperm]

/-- Knapowski 1962 page 175, display (6.1): with `g = c₁₂ λ'`, `M = c₉ λ'`
in (1.6), `N ≤ M` from lemma (iii), there is an integer `r` in the range
(3.1), `c₁₂ λ' ≤ r ≤ c₁₃ λ'`, `c₁₃ = c₁₂ + c₉`, with
`S_r = |Σ_{ρ ∈ Q(γ',δ')} a_ρ^r| ≥ (c₉ / (23 c₁₃))^(c₉ λ')`. Printed with `>`,
here with `≥`, which is what (1.6) gives. PROVED, CONDITIONAL ON the Turan
LEAF and the lemma (iii) LEAF `diii_near_glue1129`.
AI wrote the Lean code. Binary Goldbach is open. -/
private theorem display61_glue1129 (hT : type_of% @leaf_turan_second_main1129)
    (hiii : type_of% @diii_near_glue1129) :
    ∃ c₉ c₀ K : ℝ, 0 < c₉ ∧ 0 < c₀ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
      ∀ ρ : ℂ, ρ ≠ (β₁ : ℂ) → fKnap1129 χ₁ χ (1 - β₁) ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 →
      0 < lamKnap1129 m ρ → ∀ α c₁₂ : ℝ, 0 < c₁₂ →
        ∃ r : ℕ, c₁₂ * lamKnap1129 m ρ ≤ r ∧ (r : ℝ) ≤ (c₁₂ + c₉) * lamKnap1129 m ρ ∧
          (c₉ / (23 * (c₁₂ + c₉))) ^ (c₉ * lamKnap1129 m ρ) ≤
            ‖zeroSumKnap1129 χ₁ χ β₁ α ρ (zerosKnap1129 χ₁ χ β₁ ∩ nearQKnap1129 ρ) r‖ := by
  obtain ⟨c₉, c₀, K, h9, h0, h⟩ := hiii
  refine ⟨c₉, c₀, K, h9, h0, ?_⟩
  intro m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hquad hz hχ ρ hne hf hre hre1 hlam α c₁₂ h12
  obtain ⟨hfin, hord, hcount⟩ := h m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hquad hz hχ ρ hne hf hre hre1
  set S := zerosKnap1129 χ₁ χ β₁ ∩ nearQKnap1129 ρ with hS
  set F := hfin.toFinset with hF
  set w : ℂ → ℕ := fun z => analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z with hw
  have hρS : ρ ∈ S := by
    refine ⟨⟨hne, by linarith, hf⟩, ?_, by linarith, by linarith⟩
    simp only [sub_self, abs_zero]
    linarith
  have hρF : ρ ∈ F := by rw [hF, Set.Finite.mem_toFinset]; exact hρS
  have haρ : aKnap1129 α ρ ρ = 1 := by simp [aKnap1129]
  have hsumF : ∀ r : ℕ, zeroSumKnap1129 χ₁ χ β₁ α ρ S r =
      ∑ z ∈ F, (w z : ℂ) * aKnap1129 α ρ z ^ r := by
    intro r
    unfold zeroSumKnap1129
    rw [tsum_eq_sum (s := F)]
    · apply Finset.sum_congr rfl
      intro z hz
      rw [hF, Set.Finite.mem_toFinset] at hz
      rw [Set.indicator_of_mem hz]
    · intro z hz
      rw [hF, Set.Finite.mem_toFinset] at hz
      exact Set.indicator_of_notMem hz _
  have hN : ((∑ z ∈ F, w z : ℕ) : ℝ) ≤ c₉ * lamKnap1129 m ρ := by
    rw [Nat.cast_sum]
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hcount
    exact hcount
  obtain ⟨κ, h1, h2, h3⟩ := turan_weighted_glue1129 hT F w (aKnap1129 α ρ) hρF hord
    (by rw [haρ, norm_one]) (c₁₂ * lamKnap1129 m ρ) (c₉ * lamKnap1129 m ρ)
    (by positivity) hN
  refine ⟨κ, h1, by linarith, ?_⟩
  have e : c₉ * lamKnap1129 m ρ / (23 * (c₁₂ * lamKnap1129 m ρ + c₉ * lamKnap1129 m ρ)) =
      c₉ / (23 * (c₁₂ + c₉)) := by
    field_simp
  rw [e] at h3
  rw [hsumF]
  exact h3

/-- Knapowski 1962 page 175, between (6.1) and (6.2): "fixing now `α`
numerically". Given `c₂₄`, `c₂₅` independent of `α`, there is `α > 1` with
`c₂₄ λ'/α^r < e^(-c₂₅ λ')/2` for all `λ' ≥ c₈` and `r ≥ c₁₂ λ'`. The print
asks `e^(-c₂₅λ') - c₂₄ e^(-λ'(c₁₂ log α - 1)) > e^(-2c₂₅λ')`; the factor
`1/2` here serves the same purpose and is absorbed in `c₂₉`. PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
private theorem alpha_choice_glue1129 {c₈ c₁₂ c₂₄ c₂₅ : ℝ} (h8 : 0 < c₈) (h12 : 0 < c₁₂)
    (h24 : 0 ≤ c₂₄) (h25 : 0 < c₂₅) :
    ∃ α : ℝ, 1 < α ∧ ∀ x : ℝ, c₈ ≤ x → ∀ r : ℕ, c₁₂ * x ≤ r →
      c₂₄ * x / α ^ r < Real.exp (-(c₂₅ * x)) / 2 := by
  set D := |Real.log (2 * c₂₄ + 1)| / c₈ with hD
  set L := (c₂₅ + 1 + D) / c₁₂ with hL
  have hD0 : 0 ≤ D := div_nonneg (abs_nonneg _) h8.le
  have hL0 : 0 < L := div_pos (by linarith) h12
  refine ⟨Real.exp L, by simpa using Real.exp_lt_exp.2 hL0, ?_⟩
  intro x hx r hr
  have hx0 : 0 < x := lt_of_lt_of_le h8 hx
  have hαr : Real.exp L ^ r = Real.exp (r * L) := (Real.exp_nat_mul L r).symm
  have hpos : 0 < Real.exp L ^ r := by positivity
  rw [div_lt_iff₀ hpos, hαr]
  have hrL : (c₂₅ + 1 + D) * x ≤ r * L := by
    have : (c₂₅ + 1 + D) * x = (c₁₂ * x) * L := by
      rw [hL]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right hr hL0.le
  have hDx : Real.log (2 * c₂₄ + 1) ≤ D * x := by
    have h1 : D * c₈ = |Real.log (2 * c₂₄ + 1)| := by rw [hD]; field_simp
    have h2 : D * c₈ ≤ D * x := mul_le_mul_of_nonneg_left hx hD0
    linarith [le_abs_self (Real.log (2 * c₂₄ + 1))]
  have hE1 : 2 * c₂₄ + 1 ≤ Real.exp (D * x) := by
    have := Real.exp_le_exp.2 hDx
    rwa [Real.exp_log (by linarith)] at this
  have hE2 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have hE3 : Real.exp ((c₂₅ + 1 + D) * x) ≤ Real.exp (r * L) := Real.exp_le_exp.2 hrL
  have hsplit : Real.exp ((c₂₅ + 1 + D) * x) =
      Real.exp (c₂₅ * x) * (Real.exp x * Real.exp (D * x)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hcancel : Real.exp (-(c₂₅ * x)) * Real.exp (c₂₅ * x) = 1 := by
    rw [← Real.exp_add]; simp
  have hprod : 2 * c₂₄ * x < Real.exp x * Real.exp (D * x) := by
    have hex : 0 ≤ Real.exp x := (Real.exp_pos _).le
    nlinarith
  have hfin : Real.exp (-(c₂₅ * x)) / 2 * Real.exp ((c₂₅ + 1 + D) * x) =
      Real.exp x * Real.exp (D * x) / 2 := by
    rw [hsplit]
    have : Real.exp (-(c₂₅ * x)) / 2 * (Real.exp (c₂₅ * x) * (Real.exp x * Real.exp (D * x))) =
        (Real.exp (-(c₂₅ * x)) * Real.exp (c₂₅ * x)) * (Real.exp x * Real.exp (D * x)) / 2 := by
      ring
    rw [this, hcancel, one_mul]
  have hmono : Real.exp (-(c₂₅ * x)) / 2 * Real.exp ((c₂₅ + 1 + D) * x) ≤
      Real.exp (-(c₂₅ * x)) / 2 * Real.exp (r * L) :=
    mul_le_mul_of_nonneg_left hE3 (by positivity)
  linarith

/-- The range (1.2) with a smaller constant implies it with a larger one,
once `log m > 0`.
AI wrote the Lean code. Binary Goldbach is open. -/
private theorem range_mono_glue1129 {c c' L β : ℝ} (hc : c' ≤ c) (hL : 0 < L) (h : 1 - c' / L < β) :
    1 - c / L < β := by
  have : c' / L ≤ c / L := div_le_div_of_nonneg_right hc hL.le
  linarith

/-- Assembly: the coarse LEAF `leaf_knapowski_sections3to6_1129` from lemma (ii)
through `leaf_principal_zero_free1129`, Turan, the four LEAFs of this file,
and the elementary steps (5.1), (6.1), (6.2), (6.3) proved here. PROVED,
CONDITIONAL ON those LEAFs.
AI wrote the Lean code. Binary Goldbach is open. -/
private theorem sections3to6_of_split_glue1129
    (hprin : type_of% @leaf_principal_zero_free1129)
    (hT : type_of% @leaf_turan_second_main1129)
    (h36 : type_of% @d36_glue1129)
    (h42 : type_of% @d4142_glue1129)
    (hfar : type_of% @d51far_glue1129)
    (hiii : type_of% @diii_near_glue1129) :
    ∃ α c₀ a b c K : ℝ,
    1 < α ∧ 0 < c₀ ∧ 12 ≤ a ∧ a ≤ b ∧ 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          ∀ ρ' : ℂ, ρ' ≠ (β₁ : ℂ) →
            χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 →
            ρ₀.re ≤ ρ'.re →
            |ρ'.im - ρ₀.im| ≤
              Real.exp (5 * α) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) →
            (∀ s : ℂ, ρ'.re + 1 / (α * Real.log (m * (1 + |ρ₀.im|))) ≤ s.re → s.re ≤ 2 →
              |s.im - ρ'.im| ≤ Real.exp (4 * α) → s ≠ (β₁ : ℂ) →
              χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) ≠ 0) →
            ρ'.re ≤ 1 ∧
            Real.exp (-(c * ((1 - ρ'.re) * Real.log (m * (1 + |ρ'.im|))))) <
              primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ'.im|)) := by
  obtain ⟨c₀₂, c₈, hc₀₂, hc₈, hII⟩ := lemma_ii_of_principal1129 hprin
  obtain ⟨c₉, c₀₃, K₃, hc₉, hc₀₃, h61⟩ := display61_glue1129 hT hiii
  set c₈' := min c₈ (1 / 2) with hc₈'
  have hc₈'0 : 0 < c₈' := lt_min hc₈ (by norm_num)
  have hc₈'1 : c₈' ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hc₈'8 : c₈' ≤ c₈ := min_le_left _ _
  set c₁₂ := 12 / c₈' with hc₁₂
  have h12 : 12 ≤ c₁₂ := by rw [hc₁₂, le_div_iff₀ hc₈'0]; nlinarith
  set c₁₃ := c₁₂ + c₉ with hc₁₃
  have h1213 : c₁₂ ≤ c₁₃ := by linarith
  obtain ⟨c₂₃, hc₂₃, hfar'⟩ := hfar c₁₂ c₁₃ h12 h1213
  set c₂₄ := c₂₃ + 1 / c₈ with hc₂₄
  have h24 : 0 ≤ c₂₄ := by positivity
  set base := c₉ / (23 * c₁₃) with hbase
  have hbase0 : 0 < base := by positivity
  have hbase1 : base < 1 := by
    rw [hbase, div_lt_one (by positivity)]; linarith
  set c₂₅ := -(c₉ * Real.log base) with hc₂₅
  have h25 : 0 < c₂₅ := by
    have := Real.log_neg hbase0 hbase1
    rw [hc₂₅]; nlinarith
  obtain ⟨α, hα, hαc⟩ := alpha_choice_glue1129 hc₈ (by linarith : (0:ℝ) < c₁₂) h24 h25
  obtain ⟨c₀₄, K₄, hc₀₄, h42'⟩ := h42 c₁₂ α h12 hα
  obtain ⟨c₀₅, K₅, hc₀₅, hfar''⟩ := hfar' α hα
  have h6 : 0 < 6 * c₁₃ := by linarith
  have hlog6 : 0 ≤ Real.log (6 * c₁₃) := Real.log_nonneg (by linarith)
  refine ⟨α, min (min c₀₂ c₀₃) (min c₀₄ c₀₅), α * c₁₂, 3 * α * c₁₃,
    c₂₅ + (3 * α * c₁₃ + 1) + Real.log (6 * c₁₃) / c₈,
    max (max K₃ K₄) (max K₅ 3), hα, ?_, by nlinarith, by nlinarith, by positivity, ?_⟩
  · exact lt_min (lt_min hc₀₂ hc₀₃) (lt_min hc₀₄ hc₀₅)
  intro m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hquad hz hχ ρ₀ hre hne hf ρ' hne' hf' hβ' hγ hfree
  have hm3 : (3 : ℝ) ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK
  have hlogm : 0 < Real.log m := Real.log_pos (by linarith)
  have hmin1 := min_le_left (min c₀₂ c₀₃) (min c₀₄ c₀₅)
  have hmin2 := min_le_right (min c₀₂ c₀₃) (min c₀₄ c₀₅)
  have hβ2 : 1 - c₀₂ / Real.log m < β₁ :=
    range_mono_glue1129 (hmin1.trans (min_le_left _ _)) hlogm hβ
  have hβ3 : 1 - c₀₃ / Real.log m < β₁ :=
    range_mono_glue1129 (hmin1.trans (min_le_right _ _)) hlogm hβ
  have hβ4 : 1 - c₀₄ / Real.log m < β₁ :=
    range_mono_glue1129 (hmin2.trans (min_le_left _ _)) hlogm hβ
  have hβ5 : 1 - c₀₅ / Real.log m < β₁ :=
    range_mono_glue1129 (hmin2.trans (min_le_right _ _)) hlogm hβ
  have hK3 : K₃ ≤ (m : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have hK4 : K₄ ≤ (m : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hK5 : K₅ ≤ (m : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hre' : 1 / 2 ≤ ρ'.re := hre.trans hβ'
  -- lemma (ii) at ρ'
  have hlam := hII m hm0 χ₁ χ β₁ hβ2 hβ1 hχ₁ hquad hz hχ ρ' hre' hne' hf'
  set lam := lamKnap1129 m ρ' with hlamdef
  have hlam' : c₈ ≤ lam := hlam
  have hX : (1 : ℝ) ≤ m * (1 + |ρ'.im|) := by nlinarith [abs_nonneg ρ'.im]
  have hLX : 0 ≤ Real.log (m * (1 + |ρ'.im|)) := Real.log_nonneg hX
  have hre1 : ρ'.re < 1 := by
    by_contra hcon
    rw [not_lt] at hcon
    have : (1 - ρ'.re) * Real.log (m * (1 + |ρ'.im|)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hLX
    have : lam ≤ 0 := this
    linarith
  have hlam0 : 0 < lam := lt_of_lt_of_le hc₈ hlam'
  refine ⟨hre1.le, ?_⟩
  -- (6.1)
  obtain ⟨r, hr1, hr2, hS⟩ := h61 m hm0 χ₁ χ β₁ hK3 hβ3 hβ1 hχ₁ hquad hz hχ ρ' hne' hf'
    hre' hre1 hlam0 α c₁₂ (by linarith)
  have hr12 : (12 : ℝ) ≤ r := by
    have : 12 ≤ c₁₂ * lam := by
      have e : c₁₂ * c₈' = 12 := by rw [hc₁₂]; field_simp
      have : c₁₂ * c₈' ≤ c₁₂ * lam :=
        mul_le_mul_of_nonneg_left (hc₈'8.trans hlam') (by linarith)
      linarith
    linarith
  have hr12n : 12 ≤ r := by exact_mod_cast hr12
  have hbexp : base ^ (c₉ * lam) = Real.exp (-(c₂₅ * lam)) := by
    rw [Real.rpow_def_of_pos hbase0, hc₂₅]; ring_nf
  have hS' : Real.exp (-(c₂₅ * lam)) ≤
      ‖zeroSumKnap1129 χ₁ χ β₁ α ρ' (zerosKnap1129 χ₁ χ β₁ ∩ nearQKnap1129 ρ') r‖ := by
    rw [← hbexp]; exact hS
  -- (4.2) and the far zeros give (5.1)
  obtain ⟨hsum, h42i⟩ := h42' m hm0 χ₁ χ β₁ hK4 hβ4 hβ1 hχ₁ hquad hz hχ ρ' hne' hf' hre' hre1
    r hr12n hr1
  have hfari := hfar'' m hm0 χ₁ χ β₁ hK5 hβ5 hβ1 hχ₁ hquad hz hχ ρ₀ hre hne hf ρ' hne' hf'
    hβ' hre1 hγ hfree r hr12n hr1 hr2
  set g : ℂ → ℂ := fun z =>
    (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℂ) * aKnap1129 α ρ' z ^ r with hgdef
  have hg : (fun z => ‖g z‖) = fun z =>
      (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℝ) * ‖aKnap1129 α ρ' z‖ ^ r := by
    funext z; simp [g, norm_pow]
  have hsplit := display51_split_glue1129 (zerosKnap1129 χ₁ χ β₁) (nearQKnap1129 ρ') g
    (by rw [hg]; exact hsum)
  rw [hg] at hsplit
  have hJ1 : ‖zeroSumKnap1129 χ₁ χ β₁ α ρ' (zerosKnap1129 χ₁ χ β₁ ∩ nearQKnap1129 ρ') r‖ -
      absZeroSumKnap1129 χ₁ χ β₁ α ρ' (zerosKnap1129 χ₁ χ β₁ \ nearQKnap1129 ρ') r ≤
      ‖zeroSumKnap1129 χ₁ χ β₁ α ρ' (zerosKnap1129 χ₁ χ β₁) r‖ := hsplit
  have hP : 0 < α ^ r := by positivity
  have hone : 1 / α ^ r ≤ (lam / c₈) / α ^ r :=
    div_le_div_of_nonneg_right (by rw [le_div_iff₀ hc₈]; linarith) hP.le
  have hc24e : c₂₄ * lam / α ^ r = c₂₃ * lam / α ^ r + (lam / c₈) / α ^ r := by
    rw [hc₂₄]; field_simp
  have hαi := hαc lam hlam' r hr1
  have hJlow : Real.exp (-(c₂₅ * lam)) / 2 < ‖JrKnap1129 χ₁ χ (1 - β₁) α ρ' r‖ := by
    linarith
  -- (3.6)
  have hJup := h36 c₁₂ c₁₃ α (by linarith) h1213 hα m hm0 χ₁ χ β₁ hβ1 hquad hχ ρ' hre' hre1
    r (by omega) hr1 hr2
  -- (6.2) and (3.6) give (6.3)
  set Sp := primePowSum1129 χ₁ (1 - β₁) (α * c₁₂) (3 * α * c₁₃) (m * (1 + |ρ'.im|))
  set E1 := Real.exp (-(c₂₅ * lam))
  set E2 := Real.exp ((3 * α * c₁₃ + 1) * lam)
  set E3 := Real.exp (Real.log (6 * c₁₃) / c₈ * lam)
  have hE1 : 0 < E1 := Real.exp_pos _
  have hE2 : 0 < E2 := Real.exp_pos _
  have hE3 : 6 * c₁₃ ≤ E3 := by
    have h1 : Real.log (6 * c₁₃) ≤ Real.log (6 * c₁₃) / c₈ * lam := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₈]
      exact mul_le_mul_of_nonneg_left hlam' hlog6
    have := Real.exp_le_exp.2 h1
    rwa [Real.exp_log h6] at this
  have hkey : Real.exp (-((c₂₅ + (3 * α * c₁₃ + 1) + Real.log (6 * c₁₃) / c₈) * lam)) *
      (E2 * E3) = E1 := by
    simp only [E1, E2, E3]
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hSp : 0 < Sp := by
    by_contra hcon
    rw [not_lt] at hcon
    have : 3 * c₁₃ * E2 * Sp ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hE2.le) hcon
    linarith
  have hlt : E1 < E3 * E2 * Sp := by
    have h0 : 0 ≤ E2 * Sp := mul_nonneg hE2.le hSp.le
    have h1 : 6 * c₁₃ * (E2 * Sp) ≤ E3 * (E2 * Sp) := mul_le_mul_of_nonneg_right hE3 h0
    have h2 : 2 * (3 * c₁₃ * E2 * Sp) = 6 * c₁₃ * (E2 * Sp) := by ring
    have h3 : E3 * (E2 * Sp) = E3 * E2 * Sp := by ring
    linarith
  have hfinal : Real.exp (-((c₂₅ + (3 * α * c₁₃ + 1) + Real.log (6 * c₁₃) / c₈) * lam)) *
      (E2 * E3) < Sp * (E2 * E3) := by
    rw [hkey]; linarith
  have hE23 : 0 < E2 * E3 := by positivity
  have := lt_of_mul_lt_mul_right hfinal hE23.le
  exact this

/-- Knapowski pages 171 to 175 through display 6.3. Discharge all six inputs of the sealed assembly. -/

private theorem lemma_iii_glue1129 : ∃ c₀ c₉ K : ℝ, 0 < c₀ ∧ 0 < c₉ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ (ω t₀ : ℝ), 0 < ω → ω ≤ 1 → ∀ S : Finset ℂ,
          (∀ s ∈ S, s ≠ (β₁ : ℂ) ∧
            χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) = 0 ∧
            |s.im - t₀| ≤ ω ∧ 1 - 2 * ω ≤ s.re ∧ s.re ≤ 1) →
          (S.card : ℝ) ≤ c₉ * ω * Real.log (m * (|t₀| + 1)) := by
  classical
  obtain ⟨C,hC,hcount⟩ := leaf_knapowski_distinct_square_824
  obtain ⟨b,c,hb,hc,hgap⟩ := lemma_ii_of_principal1129
    LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129.principal_zero_free1129
  let D := 4+4/c
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨min b 1,(C+1)*(D+1),Real.exp 4,lt_min hb one_pos,by positivity,?_⟩
  intro q hq χ₁ χ β hK hβ hβ' hχ₁ hquad hzero hχ ω t hω hω' S hS
  have hqpos := (Real.exp_pos _).trans_le hK
  have hlog : 4 ≤ Real.log q := (Real.le_log_iff_exp_le hqpos).mpr hK
  have hq2 : 2 ≤ q := by
    have h := Real.add_one_le_exp 4
    exact_mod_cast (by linarith : (2:ℝ) ≤ q)
  have hβh : 3/4 ≤ β := by
    have h1 := div_le_div_of_nonneg_right (min_le_right b 1) (by linarith : 0 ≤ Real.log q)
    have h2 : 1 / Real.log q ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hlog
    linarith
  have hb' : 1-b/Real.log q < β := by
    have := div_le_div_of_nonneg_right (min_le_left b 1) (by linarith : 0 ≤ Real.log q)
    linarith
  let Xa : ℝ := q*(1+|t|)
  have hqx : (q:ℝ) ≤ Xa := le_mul_of_one_le_right hqpos.le (by linarith [abs_nonneg t])
  have hX : 4 ≤ Real.log Xa := hlog.trans (Real.log_le_log hqpos hqx)
  let v := ω*Real.log Xa
  have hv : 0 ≤ v := mul_nonneg hω.le (by linarith)
  rw [add_comm (abs t) 1,mul_assoc ((C+1)*(D+1))]
  change (S.card:ℝ) ≤ (C+1)*(D+1)*v
  obtain hSe | hSe := S.eq_empty_or_nonempty
  · subst S; simp; positivity
  obtain ⟨z,hz⟩ := hSe
  obtain ⟨hne,hz0,hyt,hzlo,hzhi⟩ := hS z hz
  have hlow : 1 ≤ D*v := by
    by_cases hw : 1/4 ≤ ω
    · have h1 : 1 ≤ v := by dsimp [v]; nlinarith [mul_le_mul_of_nonneg_left hX hω.le]
      have hD1 : 1 ≤ D := by dsimp [D]; linarith [div_pos (by norm_num : (0:ℝ)<4) hc]
      exact one_le_mul_of_one_le_of_one_le hD1 h1
    · have hgap' := hgap q hq χ₁ χ β hb' hβ' hχ₁ hquad hzero hχ z (by linarith : 1/2 ≤ z.re) hne hz0
      have hcomp := leaf_knapowski_adjacent_log_824 hq2 (hyt.trans hω')
      change _ ≤ 2*Real.log Xa at hcomp
      change c ≤ (1-z.re)*Real.log (q*(1+|z.im|)) at hgap'
      have hcv : c ≤ 4*v := by
        refine hgap'.trans ?_
        calc
          _ ≤ (1-z.re)*(2*Real.log Xa) := mul_le_mul_of_nonneg_left hcomp (by linarith)
          _ ≤ 4*v := by dsimp [v]; nlinarith [mul_le_mul_of_nonneg_right hzlo (by linarith : 0 ≤ Real.log Xa)]
      have h1 : 1 ≤ 4/c*v := by rw [div_mul_eq_mul_div,le_div_iff₀ hc]; linarith
      dsimp only [D]; nlinarith
  have H := hcount q χ₁ χ β t ω hq2 hχ hβh hβ' hω hω' S (by
    intro u hu
    obtain ⟨a,b,c,d,_⟩ := hS u hu
    exact ⟨a,b,c,d⟩)
  change (S.card:ℝ) ≤ C*(1+v) at H
  nlinarith [mul_le_mul_of_nonneg_left hlow hC, mul_nonneg hD.le hv]


end KnapowskiSec36Glue1129

/-- LEAF: Knapowski 1962 page 171, lemma (iii), display (2.5). Class HARD.
For the square `Q(t₀, ω)`: `t₀ - ω ≤ t ≤ t₀ + ω`, `1 - 2ω ≤ σ ≤ 1`,
`0 < ω ≤ 1`, the number of zeros of `f(s)` in `Q` is below
`c₉ ω log k(|t₀| + 1)`. The print cites Prachar Satz 6.9 for small `ω` and
the approximate formula for `f'/f`, Prachar page 350. Stated for `k` large, as
the print allows on page 170, with `≤`, for any finite set of distinct zeros,
so without multiplicity, and with the point `β₁` excluded as in lemma (i).
Not used by the assembly of this file: it is an input of the coarse LEAF
`leaf_knapowski_sections3to6_1129`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_knapowski_lemma_iii_1129 : ∃ c₀ c₉ K : ℝ, 0 < c₀ ∧ 0 < c₉ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ (ω t₀ : ℝ), 0 < ω → ω ≤ 1 → ∀ S : Finset ℂ,
          (∀ s ∈ S, s ≠ (β₁ : ℂ) ∧
            χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) = 0 ∧
            |s.im - t₀| ≤ ω ∧ 1 - 2 * ω ≤ s.re ∧ s.re ≤ 1) →
          (S.card : ℝ) ≤ c₉ * ω * Real.log (m * (|t₀| + 1)) := by
  exact lemma_iii_glue1129

/-- LEAF: Knapowski 1962 pages 171 to 175, lemma (iii) display (2.5), the
integral `J_r` of section 3 with (3.6), the residue evaluation (4.1), (4.2),
the far zeros (5.1), Turan (1.6) in (6.1), then (6.2) and (6.3). Class HARD.
Coarse: these displays are not split further here. For a suitable fixed
`α > 1` and every zero `ρ'` with the properties (2.3), (2.4) of lemma (i),
display (6.3) holds in the primed variables with `c₂₇ ≥ 12`. The conclusion
`β' ≤ 1` is the silent `δ' ≥ 0` of the print. The point `β₁` is excluded as
in lemma (i).
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_knapowski_sections3to6_1129 : ∃ α c₀ a b c K : ℝ,
    1 < α ∧ 0 < c₀ ∧ 12 ≤ a ∧ a ≤ b ∧ 0 < c ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          ∀ ρ' : ℂ, ρ' ≠ (β₁ : ℂ) →
            χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 →
            ρ₀.re ≤ ρ'.re →
            |ρ'.im - ρ₀.im| ≤
              Real.exp (5 * α) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) →
            (∀ s : ℂ, ρ'.re + 1 / (α * Real.log (m * (1 + |ρ₀.im|))) ≤ s.re → s.re ≤ 2 →
              |s.im - ρ'.im| ≤ Real.exp (4 * α) → s ≠ (β₁ : ℂ) →
              χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) ≠ 0) →
            ρ'.re ≤ 1 ∧
            Real.exp (-(c * ((1 - ρ'.re) * Real.log (m * (1 + |ρ'.im|))))) <
              primePowSum1129 χ₁ (1 - β₁) a b (m * (1 + |ρ'.im|)) := by
  exact sections3to6_of_split_glue1129
    LeanLab.ExceptionalSet.UpJ200.PrincipalZeroFree1129.principal_zero_free1129
    leaf_turan_second_main1129 d36_glue1129 d4142_glue1129 d51far_glue1129 diii_near_glue1129

/-- Display (6.3) in the form `Display63_1129` from lemma (i)
and the coarse sections 3 to 6 LEAF, both taken as hypotheses. PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem display63_of_pieces1129
    (hi : type_of% @leaf_knapowski_lemma_i_1129)
    (h36 : type_of% @leaf_knapowski_sections3to6_1129) :
    Display63_1129 := by
  obtain ⟨α, c₀, a, b, c, K, hα, hc₀, ha, hab, hc, h⟩ := h36
  refine ⟨c₀, a, b, c, max K ((1 + 2 * Real.exp (5 * α)) ^ 2), hc₀, ha, hab, hc, ?_⟩
  intro m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hquad hz hχ ρ₀ hre hne hf
  obtain ⟨ρ', hne', hf', hβ', hγ, hfree⟩ :=
    hi α hα m χ₁ χ β₁ hβ1 hχ₁ hquad hz hχ ρ₀ hre hne hf
  obtain ⟨hle1, hS⟩ := h m hm0 χ₁ χ β₁ ((le_max_left _ _).trans hK) hβ hβ1 hχ₁ hquad hz hχ
    ρ₀ hre hne hf ρ' hne' hf' hβ' hγ hfree
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hL : 0 ≤ Real.log (m * (1 + |ρ₀.im|)) :=
    Real.log_nonneg (by nlinarith [abs_nonneg ρ₀.im])
  have hE : 0 ≤ Real.exp (5 * α) := (Real.exp_pos _).le
  have hcmp : |(1 + |ρ'.im|) - (1 + |ρ₀.im|)| ≤
      Real.exp (5 * α) * (1 / 2 * Real.log (m * (1 + |ρ₀.im|))) := by
    have e1 : |(1 + |ρ'.im|) - (1 + |ρ₀.im|)| ≤ |ρ'.im - ρ₀.im| := by
      have := abs_abs_sub_abs_le_abs_sub ρ'.im ρ₀.im
      simpa using this
    have e2 : (1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|)) ≤
        1 / 2 * Real.log (m * (1 + |ρ₀.im|)) :=
      mul_le_mul_of_nonneg_right (by linarith) hL
    exact e1.trans (hγ.trans (mul_le_mul_of_nonneg_left e2 hE))
  obtain ⟨h1, h2⟩ := log_compare1129 hE ((le_max_right _ _).trans hK)
    (by linarith [abs_nonneg ρ₀.im]) (by linarith [abs_nonneg ρ'.im]) hcmp
  exact ⟨ρ', hf', hβ', hle1, h1, h2, hS⟩

/-- Assembly: the parent LEAF `leaf_knapowski_display64_1129` from display
(6.3), `Display63_1129`, taken as a hypothesis. PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_display64_of_pieces1129
    (h63 : Display63_1129) :
    type_of% @leaf_knapowski_display64_1129 := by
  obtain ⟨c₀, a, b, c, K, hc₀, ha, hab, hc, h⟩ := h63
  refine ⟨c₀, a / 2, 2 * b, 2 * c, K, hc₀, by linarith, by linarith, by linarith, ?_⟩
  intro m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hquad hz hχ ρ₀ hre hne hf
  obtain ⟨ρ', -, hβ', hβ'1, h1, h2, hS⟩ := h m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hquad hz hχ ρ₀ hre hne hf
  exact display64_of_display63_1129 χ₁ (by linarith) (by linarith) (by linarith) hc
    hβ' hβ'1 h1 h2 hS

/-- Full assembly of this file: the parent LEAF from lemma (i) and the coarse
sections 3 to 6 LEAF. PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_display64_of_lemma_i_and_sections1129
    (hi : type_of% @leaf_knapowski_lemma_i_1129)
    (h36 : type_of% @leaf_knapowski_sections3to6_1129) :
    type_of% @leaf_knapowski_display64_1129 :=
  knapowski_display64_of_pieces1129 (display63_of_pieces1129 hi h36)

end LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129
