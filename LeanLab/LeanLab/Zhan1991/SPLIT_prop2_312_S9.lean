/-
P0068 Zhan 1991, Proposition 2 for (3.12), page 269 last paragraph with page 267, displays
(3.14) and (3.15), split into two new cited LEAFs plus the mean value LEAF of
SPLIT_prop3_312_S9.lean. Burst 20261124, session S9, unit S9-07. Source: papers/P0068.pdf,
journal pages 267 and 269, pdf pages 9 and 11. AI-written Lean code, Claude. Checked only by
the Lean kernel. Binary Goldbach is OPEN.

Page 267: by Lemma 3 and Hölder, (3.14) and (3.15) bound the fourth moments of `f_{j₁}` and
`f_{j₂}`; again by Hölder, with Lemma 6 and (3.13) for `G = Π_{j ≠ j₁, j₂} f_j`, (3.11) follows.
Page 269: for (3.12) the usual fourth power moment of `L(s, χ)` over `[T₂, 2T₂]` replaces
Lemma 3, so `Σ_χ ∫_{T₂}^{2T₂} |f_{j_i}|⁴ ≪ q|T₂| L^c` with no factor `N^ε`. Then
`Σ_χ ∫ |F| ≪ (q|T₂|)^{1/2} (q|T₂| + N N_{j₁}⁻¹ N_{j₂}⁻¹)^{1/2} L^c`, and
`N N_{j₁}⁻¹ N_{j₂}⁻¹ ≤ N (N A⁻¹)^{-4/3} = A (A N⁻¹)^{1/3} ≤ A N^{-1/9} ≤ A L^{-E}` for large `N`,
so the chain of Proposition 1 for (3.12) closes. The analytic steps are LEAFs; the rest is
PROVED. For (3.12) the `N^ε` obstruction noted for (3.11) in the sibling note
Zhan1991-S9-04-prop2-question.md does not arise.
-/
import LeanLab.Zhan1991.SPLIT_prop1_312_S9
import LeanLab.BHP1997.DecompC165a

namespace LeanLab.Zhan1991
open Finset Real Filter

noncomputable section


/-! ### Private helpers for the Hölder step of Proposition 2

Transplanted verbatim (renamed) from `LeanLab/Zhan1991/Cauchy312Proof_S9.lean` and
`LeanLab/Zhan1991/Holder312Proof_S9.lean` on main, where the same two steps are PROVED; kept
here so that this file needs no extra import. -/

/-- `Π_{j ∈ J} f_j(1/2 + it, χ)` is continuous in `t`. -/
theorem prodFJ_cont_312_pS9 {q : ℕ} (Nv : Fin 20 → ℝ) (J : Finset (Fin 20))
    (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => ∏ j ∈ J, fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)) := by
  unfold fj
  apply continuous_finsetProd
  intro j _
  apply continuous_finsetSum
  intro n hn
  have hn1 : 1 ≤ n := by
    simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at hn
    exact hn.1.1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn0))

/- Cauchy's inequality for integrals over `(a, b]` of continuous nonnegative functions. -/
open MeasureTheory in
theorem integral_cauchy_Ioc_312_pS9 (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t) (a b : ℝ) :
    ∫ t in Set.Ioc a b, f t * g t ≤
      Real.sqrt (∫ t in Set.Ioc a b, f t ^ 2) * Real.sqrt (∫ t in Set.Ioc a b, g t ^ 2) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hfm : MemLp f (ENNReal.ofReal 2) (volume.restrict (Set.Ioc a b)) := by
    rw [h2]
    exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
      ((hf.pow 2).integrableOn_Ioc)
  have hgm : MemLp g (ENNReal.ofReal 2) (volume.restrict (Set.Ioc a b)) := by
    rw [h2]
    exact (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2
      ((hg.pow 2).integrableOn_Ioc)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Set.Ioc a b)) hpq
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0) hfm hgm
  simp only [Real.rpow_two] at h
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact h

/-- `x^{1/4} = √√x` for `x ≥ 0`. -/
theorem rpow_quarter_312_pS9 {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt x) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; norm_num

/-- Hölder with exponents `4, 4, 2` for finite sums of nonnegative reals, as two Cauchy steps. -/
theorem sum_holder442_312_pS9 {ι : Type*} (s : Finset ι) (a b c : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) :
    ∑ i ∈ s, Real.sqrt (Real.sqrt (a i) * Real.sqrt (b i)) * Real.sqrt (c i)
      ≤ Real.sqrt (Real.sqrt (∑ i ∈ s, a i)) * Real.sqrt (Real.sqrt (∑ i ∈ s, b i)) *
        Real.sqrt (∑ i ∈ s, c i) := by
  calc _ ≤ Real.sqrt (∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i)) *
        Real.sqrt (∑ i ∈ s, c i) :=
        Real.sum_sqrt_mul_sqrt_le s (fun i => by positivity) hc
    _ ≤ Real.sqrt (Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i)) *
        Real.sqrt (∑ i ∈ s, c i) := by
        gcongr
        exact Real.sum_sqrt_mul_sqrt_le s ha hb
    _ = _ := by rw [Real.sqrt_mul (Real.sqrt_nonneg _)]

/-- LEAF: page 267, the two applications of Hölder's inequality in the proof of Proposition 2,
run over `[T₂, 2T₂]` as page 269 says: for `j₁ ≠ j₂`, with `G = Π_{j ≠ j₁, j₂} f_j`,
`Σ_χ ∫ |F| ≤ (Σ_χ ∫ |f_{j₁}|⁴)^{1/4} (Σ_χ ∫ |f_{j₂}|⁴)^{1/4} (Σ_χ ∫ |G|²)^{1/2}`.
Class EASY. -/
theorem holder_312_leaf_S9 (Nv : Fin 20 → ℝ) (q : ℕ) [NeZero q] (i j : Fin 20) (hij : i ≠ j)
    (T2 : ℝ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.uIoc T2 (2 * T2), ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
      ≤ (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.uIoc T2 (2 * T2),
            ‖fj (i.val + 1) (Nv i) χ (1 / 2 + t * Complex.I)‖ ^ 4) ^ (1 / 4 : ℝ) *
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.uIoc T2 (2 * T2),
            ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 4) ^ (1 / 4 : ℝ) *
        Real.sqrt (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.uIoc T2 (2 * T2),
            ‖∏ k ∈ ({i, j} : Finset (Fin 20))ᶜ, fj (k.val + 1) (Nv k) χ
              (1 / 2 + t * Complex.I)‖ ^ 2) := by
  -- continuity of the single factors
  have hcont : ∀ (k : Fin 20) (χ : DirichletCharacter ℂ q),
      Continuous (fun t : ℝ => ‖fj (k.val + 1) (Nv k) χ (1 / 2 + t * Complex.I)‖) := by
    intro k χ
    have h := prodFJ_cont_312_pS9 Nv {k} χ
    simp only [Finset.prod_singleton] at h
    exact h.norm
  have hG : ∀ χ : DirichletCharacter ℂ q,
      Continuous (fun t : ℝ => ‖∏ k ∈ ({i, j} : Finset (Fin 20))ᶜ, fj (k.val + 1) (Nv k) χ
        (1 / 2 + t * Complex.I)‖) := fun χ => (prodFJ_cont_312_pS9 Nv _ χ).norm
  set fi := fun (χ : DirichletCharacter ℂ q) (t : ℝ) =>
    ‖fj (i.val + 1) (Nv i) χ (1 / 2 + t * Complex.I)‖ with hfi
  set fjj := fun (χ : DirichletCharacter ℂ q) (t : ℝ) =>
    ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ with hfjj
  set g := fun (χ : DirichletCharacter ℂ q) (t : ℝ) =>
    ‖∏ k ∈ ({i, j} : Finset (Fin 20))ᶜ, fj (k.val + 1) (Nv k) χ (1 / 2 + t * Complex.I)‖
    with hg
  have hsplit : ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
      ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖ = fi χ t * fjj χ t * g χ t := by
    intro χ t
    simp only [hfi, hfjj, hg]
    rw [← norm_mul, ← norm_mul]
    unfold Fprod
    rw [← Finset.prod_mul_prod_compl ({i, j} : Finset (Fin 20)), Finset.prod_pair hij]
  -- the pointwise step for each character
  have hpt : ∀ χ : DirichletCharacter ℂ q,
      ∫ t in Set.uIoc T2 (2 * T2), fi χ t * fjj χ t * g χ t ≤
        Real.sqrt (Real.sqrt (∫ t in Set.uIoc T2 (2 * T2), fi χ t ^ 4) *
          Real.sqrt (∫ t in Set.uIoc T2 (2 * T2), fjj χ t ^ 4)) *
        Real.sqrt (∫ t in Set.uIoc T2 (2 * T2), g χ t ^ 2) := by
    intro χ
    have c1 : ∫ t in Set.uIoc T2 (2 * T2), fi χ t * fjj χ t * g χ t ≤
        Real.sqrt (∫ t in Set.uIoc T2 (2 * T2), (fi χ t * fjj χ t) ^ 2) *
          Real.sqrt (∫ t in Set.uIoc T2 (2 * T2), g χ t ^ 2) :=
      integral_cauchy_Ioc_312_pS9 (fun t => fi χ t * fjj χ t) (g χ)
        ((hcont i χ).mul (hcont j χ)) (hG χ) (fun t => by positivity) (fun t => by positivity)
        _ _
    have c2 : ∫ t in Set.uIoc T2 (2 * T2), fi χ t ^ 2 * fjj χ t ^ 2 ≤
        Real.sqrt (∫ t in Set.uIoc T2 (2 * T2), (fi χ t ^ 2) ^ 2) *
          Real.sqrt (∫ t in Set.uIoc T2 (2 * T2), (fjj χ t ^ 2) ^ 2) :=
      integral_cauchy_Ioc_312_pS9 (fun t => fi χ t ^ 2) (fun t => fjj χ t ^ 2)
        ((hcont i χ).pow 2) ((hcont j χ).pow 2) (fun t => by positivity)
        (fun t => by positivity) _ _
    have e1 : ∀ t, (fi χ t * fjj χ t) ^ 2 = fi χ t ^ 2 * fjj χ t ^ 2 := fun t => by ring
    have e2 : ∀ t, (fi χ t ^ 2) ^ 2 = fi χ t ^ 4 := fun t => by ring
    have e3 : ∀ t, (fjj χ t ^ 2) ^ 2 = fjj χ t ^ 4 := fun t => by ring
    simp only [e1] at c1
    simp only [e2, e3] at c2
    calc ∫ t in Set.uIoc T2 (2 * T2), fi χ t * fjj χ t * g χ t ≤ _ := c1
      _ ≤ _ := by gcongr
  have hnn2 : ∀ (h : DirichletCharacter ℂ q → ℝ → ℝ) (n : ℕ) (χ : DirichletCharacter ℂ q),
      (∀ t, 0 ≤ h χ t) → 0 ≤ ∫ t in Set.uIoc T2 (2 * T2), h χ t ^ n :=
    fun h n χ hh => MeasureTheory.integral_nonneg (fun t => pow_nonneg (hh t) n)
  rw [rpow_quarter_312_pS9 (Finset.sum_nonneg (fun χ _ => hnn2 fi 4 χ (fun t => by positivity))),
    rpow_quarter_312_pS9 (Finset.sum_nonneg (fun χ _ => hnn2 fjj 4 χ (fun t => by positivity)))]
  calc _ = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.uIoc T2 (2 * T2), fi χ t * fjj χ t * g χ t := by
        simp only [hsplit]
    _ ≤ _ := Finset.sum_le_sum (fun χ _ => hpt χ)
    _ ≤ _ := sum_holder442_312_pS9 _ _ _ _
          (fun χ => hnn2 fi 4 χ (fun t => by positivity))
          (fun χ => hnn2 fjj 4 χ (fun t => by positivity))
          (fun χ => hnn2 g 2 χ (fun t => by positivity))

/-- LEAF: Proposition 2 for (3.12), page 269 last paragraph with page 267, displays (3.14) and
(3.15): Perron's formula for `f_j`, the line shift with Lemma 7 and the usual fourth power
moment `Σ_χ ∫_{T₂}^{2T₂} |L'(1/2+it, χ)|⁴ dt ≪ q|T₂| L^c` in place of Lemma 3 give, when all
`N_k ≤ N A⁻¹ L^{c₅}` and `T₀ ≤ |T₂| ≤ 2T`,
`Σ_{χ≠χ₀} ∫_{T₂}^{2T₂} |f_j(1/2+it, χ)|⁴ dt ≪ q|T₂| L^{c₈}`. For `j > 10` in the paper's
numbering, `N_j ≤ N^{1/10}` and the mean value theorem for `f_j²` gives the same bound.
Class HARD. -/
/- Private helpers for the fourth-moment leaf of Zhan (1991) Proposition 2 for (3.12). -/
private theorem sum_inv_sqrt_succ_le_pS9 (N : ℕ) :
    (1 : ℝ) / Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ 2 * (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) := by
  set A : ℝ := Real.sqrt ((N + 1 : ℕ) : ℝ) with hAdef
  set B : ℝ := Real.sqrt (N : ℝ) with hBdef
  have hApos : 0 < A := by rw [hAdef]; exact Real.sqrt_pos.mpr (by positivity)
  have hA2 : A ^ 2 = (N : ℝ) + 1 := by
    rw [hAdef, Real.sq_sqrt (by positivity)]
    norm_num
  have hB2 : B ^ 2 = (N : ℝ) := by rw [hBdef, Real.sq_sqrt (by positivity)]
  have hAB_nonneg : 0 ≤ A * B := mul_nonneg (le_of_lt hApos) (Real.sqrt_nonneg _)
  have hAB_sq : (A * B) ^ 2 ≤ ((N : ℝ) + 1 / 2) ^ 2 := by
    rw [mul_pow, hA2, hB2]
    nlinarith
  have hAB : A * B ≤ (N : ℝ) + 1 / 2 := le_of_sq_le_sq hAB_sq (by positivity)
  have hkey : (1 : ℝ) ≤ 2 * A * (A - B) := by
    have : 2 * A * (A - B) = 2 * A ^ 2 - 2 * (A * B) := by ring
    rw [this, hA2]
    linarith
  rw [hAdef, hBdef]
  rw [div_le_iff₀ hApos]
  nlinarith
private theorem sum_inv_sqrt_range_le_pS9 (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep := sum_inv_sqrt_succ_le_pS9 N
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by norm_num
    rw [hcast] at hstep ⊢
    linarith
private theorem sum_inv_sqrt_le_pS9 (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  have hset : Finset.Icc 1 N = (Finset.range N).image (fun k : ℕ => k + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨n - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [hset, Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj h)]
  simpa using sum_inv_sqrt_range_le_pS9 N
private theorem sum_log_inv_sqrt_le_pS9 (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  calc ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) / Real.sqrt (n : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 N, Real.log (N : ℝ) * (1 / Real.sqrt (n : ℝ)) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
        have hlog : Real.log (n : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hnN)
        have hnon : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := by positivity
        rw [div_eq_mul_inv, one_div]
        exact mul_le_mul_of_nonneg_right hlog hnon
    _ = Real.log (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (n : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ Real.log (N : ℝ) * (2 * Real.sqrt (N : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (sum_inv_sqrt_le_pS9 N) hlog0
    _ = 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by ring
private theorem exp_neg_half_log_eq_inv_sqrt_pS9 {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(Real.log (n : ℝ) / 2)) = 1 / Real.sqrt (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : Real.exp (-(Real.log (n : ℝ) / 2)) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_def_of_pos hnpos]
    congr 1
    ring
  have h2 : (n : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hnpos), Real.sqrt_eq_rpow]
  rw [h1, h2, one_div]
private theorem norm_exp_imag_sub_le_pS9 (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ 2 * |x - y| := by
  have hsplit : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)
      = Complex.exp ((y : ℂ) * Complex.I) * (Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsplit, norm_mul]
  have hy : ‖Complex.exp ((y : ℂ) * Complex.I)‖ = 1 := by
    simpa using (Complex.norm_exp_ofReal_mul_I y)
  rw [hy, one_mul]
  have hz_norm : ‖(((x - y : ℝ) : ℂ) * Complex.I)‖ = |x - y| := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  by_cases hle : ‖(((x - y : ℝ) : ℂ) * Complex.I)‖ ≤ 1
  · have h := Complex.norm_exp_sub_one_le hle
    rw [hz_norm] at h
    exact le_trans h (by linarith [abs_nonneg (x - y)])
  · push_neg at hle
    have hz : ‖Complex.exp (((x - y : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      simpa using (Complex.norm_exp_ofReal_mul_I (x - y))
    have h2 : ‖Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1‖ ≤ 2 := by
      calc ‖Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1‖
          ≤ ‖Complex.exp (((x - y : ℝ) : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [hz, norm_one]; norm_num
    rw [hz_norm] at hle
    linarith
private theorem norm_cpow_neg_half_sub_le_pS9 (n : ℕ) (hn : 1 ≤ n) (t s : ℝ) :
    ‖(n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t)) - (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half s))‖ ≤ 2 * Real.log (n : ℝ) * |t - s| / Real.sqrt (n : ℝ) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    have := Complex.ofReal_log (x := (n : ℝ)) (by positivity)
    simpa using this
  set L : ℝ := Real.log (n : ℝ) with hLdef
  have hcpow (x : ℝ) : (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half x))
      = Complex.exp ((-(L / 2) : ℝ) : ℂ) * Complex.exp (-(((L * x : ℝ) : ℂ)) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hn0, hlog, hLdef]
    have hexp : (((Real.log (n : ℝ) : ℝ) : ℂ) * -(1 / 2 + (x : ℂ) * Complex.I))
        = ((-(Real.log (n : ℝ) / 2) : ℝ) : ℂ) + (-(((Real.log (n : ℝ) * x : ℝ) : ℂ)) * Complex.I) := by
      push_cast
      ring
    unfold LeanLab.BHP1997.Thm4.half
    rw [hexp, Complex.exp_add]
  rw [hcpow t, hcpow s, ← mul_sub, norm_mul, Complex.norm_exp_ofReal, exp_neg_half_log_eq_inv_sqrt_pS9 hn]
  have hLnon : 0 ≤ L := by
    rw [hLdef]
    exact Real.log_nonneg (by exact_mod_cast hn)
  have hdiff := norm_exp_imag_sub_le_pS9 (-(L * t)) (-(L * s))
  have hdiff' : ‖Complex.exp (-(((L * t : ℝ) : ℂ)) * Complex.I) - Complex.exp (-(((L * s : ℝ) : ℂ)) * Complex.I)‖ ≤ 2 * (L * |t - s|) := by
    have heq : |-(L * t) - (-(L * s))| = L * |t - s| := by
      rw [show -(L * t) - (-(L * s)) = -(L * (t - s)) by ring]
      rw [abs_neg, abs_mul, abs_of_nonneg hLnon]
    rw [heq] at hdiff
    simpa only [Complex.ofReal_neg] using hdiff
  have hnormsq : 0 ≤ 1 / Real.sqrt (n : ℝ) := by positivity
  calc (1 / Real.sqrt (n : ℝ)) * ‖Complex.exp (-(((L * t : ℝ) : ℂ)) * Complex.I) - Complex.exp (-(((L * s : ℝ) : ℂ)) * Complex.I)‖
      ≤ (1 / Real.sqrt (n : ℝ)) * (2 * (L * |t - s|)) := mul_le_mul_of_nonneg_left hdiff' hnormsq
    _ = 2 * L * |t - s| / Real.sqrt (n : ℝ) := by
        field_simp
private theorem partialSum_norm_le_pS9 (U : ℝ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) (hU0 : 0 ≤ U) :
    ‖LeanLab.BHP1997.MeanValue132.partialSum U χ t‖ ≤ 2 * Real.sqrt U := by
  unfold LeanLab.BHP1997.MeanValue132.partialSum
  set N : ℕ := ⌊U⌋₊
  have hNle : (N : ℝ) ≤ U := Nat.floor_le hU0
  have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      ‖χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t)‖ = ‖χ (n : ZMod q)‖ / Real.sqrt (n : ℝ) := by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnpos : 0 < n := by omega
    rw [norm_div, Complex.norm_natCast_cpow_of_pos hnpos]
    have hre : (LeanLab.BHP1997.Thm4.half t).re = (1 / 2 : ℝ) := by
      simp [LeanLab.BHP1997.Thm4.half]
    rw [hre, ← Real.sqrt_eq_rpow]
  calc ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t)‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t)‖ := norm_sum_le _ _
    _ = ∑ n ∈ Finset.Icc 1 N, ‖χ (n : ZMod q)‖ / Real.sqrt (n : ℝ) := by
        apply Finset.sum_congr rfl
        intro n hn; exact hterm n hn
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (n : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        exact div_le_div_of_nonneg_right (DirichletCharacter.norm_le_one χ (n : ZMod q)) (by positivity)
    _ ≤ 2 * Real.sqrt (N : ℝ) := sum_inv_sqrt_le_pS9 N
    _ ≤ 2 * Real.sqrt U := by
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNle) (by norm_num)
private theorem partialSum_sub_norm_le_pS9 (U : ℝ) (hU1 : 1 ≤ U) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (t s : ℝ) :
    ‖LeanLab.BHP1997.MeanValue132.partialSum U χ t - LeanLab.BHP1997.MeanValue132.partialSum U χ s‖ ≤ 4 * Real.sqrt U * Real.log (2 * U) * |t - s| := by
  unfold LeanLab.BHP1997.MeanValue132.partialSum
  set N : ℕ := ⌊U⌋₊
  have hNpos : 1 ≤ N := Nat.le_floor (by exact_mod_cast hU1)
  have hNle : (N : ℝ) ≤ U := Nat.floor_le (by positivity)
  have hlogU0 : 0 ≤ Real.log (2 * U) := Real.log_nonneg (by linarith)
  have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      ‖χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t) - χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half s)‖ ≤ 2 * Real.log (n : ℝ) * |t - s| / Real.sqrt (n : ℝ) := by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnpos : 0 < n := by omega
    have hdiv : χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t) - χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half s)
        = χ (n : ZMod q) * ((n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t)) - (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half s))) := by
      rw [mul_sub]
      have ht : χ (n : ZMod q) * (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t))
          = χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t) := by
        rw [div_eq_mul_inv, Complex.cpow_neg]
      have hs : χ (n : ZMod q) * (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half s))
          = χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half s) := by
        rw [div_eq_mul_inv, Complex.cpow_neg]
      rw [← ht, ← hs]
    rw [hdiv, norm_mul]
    calc ‖χ (n : ZMod q)‖ * ‖(n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t)) - (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half s))‖
        ≤ 1 * (2 * Real.log (n : ℝ) * |t - s| / Real.sqrt (n : ℝ)) := by
          apply mul_le_mul (DirichletCharacter.norm_le_one χ _)
            (norm_cpow_neg_half_sub_le_pS9 n hn1 t s) (norm_nonneg _) (by norm_num)
        _ = _ := by ring
  calc ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t) - ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half s)‖
      = ‖∑ n ∈ Finset.Icc 1 N, (χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t) - χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half s))‖ := by
          rw [Finset.sum_sub_distrib]
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t) - χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, 2 * Real.log (n : ℝ) * |t - s| / Real.sqrt (n : ℝ) := Finset.sum_le_sum hterm
    _ = 2 * |t - s| * ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n hn; ring
    _ ≤ 2 * |t - s| * (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
          apply mul_le_mul_of_nonneg_left
          · exact sum_log_inv_sqrt_le_pS9 N hNpos
          · positivity
    _ ≤ 4 * Real.sqrt U * Real.log (2 * U) * |t - s| := by
          have hlogN : Real.log (N : ℝ) ≤ Real.log (2 * U) := Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) (by linarith)
          have hsqrtN : Real.sqrt (N : ℝ) ≤ Real.sqrt U := Real.sqrt_le_sqrt hNle
          have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hNpos)
          have hprod : Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ Real.sqrt U * Real.log (2 * U) := mul_le_mul hsqrtN hlogN hlogN0 (Real.sqrt_nonneg U)
          have hm := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2 * |t - s|)
          nlinarith
private theorem partialSum_continuous_pS9 (U : ℝ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => LeanLab.BHP1997.MeanValue132.partialSum U χ t) := by
  unfold LeanLab.BHP1997.MeanValue132.partialSum
  apply continuous_finsetSum
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hhalf : Continuous (fun t : ℝ => LeanLab.BHP1997.Thm4.half t) := by
    unfold LeanLab.BHP1997.Thm4.half
    fun_prop
  have hc : Continuous (fun t : ℝ => (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t)) := hhalf.const_cpow (Or.inl hn0)
  exact continuous_const.div hc (fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl hn0))
private theorem integral_uIoc_le_symm_pS9 (T2 : ℝ) (F : ℝ → ℝ)
    (hF : Continuous F) (hF0 : ∀ t, 0 ≤ F t) :
    ∫ t in Set.uIoc T2 (2 * T2), F t ≤ ∫ t in (-(2 * |T2|))..(2 * |T2|), F t := by
  set T : ℝ := 2 * |T2| with hTdef
  have hTnon : 0 ≤ T := by positivity
  have hsub : Set.uIoc T2 (2 * T2) ⊆ Set.Ioc (-T) T := by
    intro x hx
    rw [Set.uIoc] at hx
    obtain ⟨h1, h2⟩ := hx
    constructor
    · by_cases hsign : 0 ≤ T2
      · have habs : |T2| = T2 := abs_of_nonneg hsign
        have hmin : min T2 (2 * T2) = T2 := min_eq_left (by linarith)
        rw [hmin] at h1
        rw [hTdef, habs]
        linarith
      · have hneg : T2 ≤ 0 := le_of_not_ge hsign
        have habs : |T2| = -T2 := abs_of_nonpos hneg
        have hmin : min T2 (2 * T2) = 2 * T2 := min_eq_right (by linarith)
        rw [hmin] at h1
        rw [hTdef, habs]
        linarith
    · by_cases hsign : 0 ≤ T2
      · have habs : |T2| = T2 := abs_of_nonneg hsign
        have hmax : max T2 (2 * T2) = 2 * T2 := max_eq_right (by linarith)
        rw [hmax] at h2
        rw [hTdef, habs]
        linarith
      · have hneg : T2 ≤ 0 := le_of_not_ge hsign
        have habs : |T2| = -T2 := abs_of_nonpos hneg
        have hmax : max T2 (2 * T2) = T2 := max_eq_left (by linarith)
        rw [hmax] at h2
        rw [hTdef, habs]
        linarith
  have hle : ∫ t in Set.uIoc T2 (2 * T2), F t ≤ ∫ t in Set.Ioc (-T) T, F t := MeasureTheory.setIntegral_mono_set (hF.integrableOn_Ioc (a := -T) (b := T))
      (Filter.Eventually.of_forall hF0) hsub.eventuallySubset
  calc ∫ t in Set.uIoc T2 (2 * T2), F t
      ≤ ∫ t in Set.Ioc (-T) T, F t := hle
    _ = ∫ t in (-T)..T, F t := by
        rw [intervalIntegral.integral_of_le (by linarith)]
private theorem sum_grid_eq_pS9 (T : ℝ) (M0 L : ℕ) (hL : (L : ℝ) ≠ 0) (F : ℝ → ℝ) :
    ∑ i ∈ Finset.range (M0 * L), F (-T + (i : ℝ) / (L : ℝ)) = ∑ m ∈ Finset.range M0, ∑ k ∈ Finset.range L, F (-T + (m : ℝ) + (k : ℝ) / (L : ℝ)) := by
  induction M0 with
  | zero => simp
  | succ M0 ih =>
    have hmul : (M0 + 1) * L = M0 * L + L := by ring
    rw [hmul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    push_cast
    field_simp
    ring
private theorem add_four_le_eight_pS9 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have h1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  have h2 : (x ^ 2 + y ^ 2) ^ 2 ≤ 2 * (x ^ 4 + y ^ 4) := by
    nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
  calc (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = 4 * (x ^ 2 + y ^ 2) ^ 2 := by ring
    _ ≤ 8 * (x ^ 4 + y ^ 4) := by linarith
private theorem card_filter_char_le_pS9 (q : ℕ) [NeZero q] :
    ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)).card ≤ q := by
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  calc ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)).card
      ≤ (Finset.univ : Finset (DirichletCharacter ℂ q)).card := Finset.card_filter_le _ _
    _ = Fintype.card (DirichletCharacter ℂ q) := by rw [Finset.card_univ]
    _ = q.totient := hcard
    _ ≤ q := Nat.totient_le q
private theorem one_le_abs_nat_sub_pS9 {a b : ℕ} (h : a ≠ b) :
    (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hb : (b : ℝ) ≥ (a : ℝ) + 1 := by
      have : b ≥ a + 1 := by omega
      exact_mod_cast this
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have ha : (a : ℝ) ≥ (b : ℝ) + 1 := by
      have : a ≥ b + 1 := by omega
      exact_mod_cast this
    rw [abs_of_nonneg (by linarith)]
    linarith
private theorem norm_fourth_sub_le_pS9 (U : ℝ) (hU : 1 ≤ U) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (t s : ℝ) :
    |‖LeanLab.BHP1997.MeanValue132.partialSum U χ t‖ ^ 4 - ‖LeanLab.BHP1997.MeanValue132.partialSum U χ s‖ ^ 4| ≤ 128 * U ^ 2 * Real.log (2 * U) * |t - s| := by
  set a : ℝ := ‖LeanLab.BHP1997.MeanValue132.partialSum U χ t‖ with hadef
  set b : ℝ := ‖LeanLab.BHP1997.MeanValue132.partialSum U χ s‖ with hbdef
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hU0 : 0 ≤ U := by linarith
  have hM : Real.sqrt U ≤ U := by
    rw [Real.sqrt_le_iff]
    exact ⟨hU0, by nlinarith⟩
  have haU : a ≤ 2 * Real.sqrt U := partialSum_norm_le_pS9 U q χ t hU0
  have hbU : b ≤ 2 * Real.sqrt U := partialSum_norm_le_pS9 U q χ s hU0
  have hdiff : |a - b| ≤ 4 * Real.sqrt U * Real.log (2 * U) * |t - s| := by
    have h1 : |a - b| ≤ ‖LeanLab.BHP1997.MeanValue132.partialSum U χ t - LeanLab.BHP1997.MeanValue132.partialSum U χ s‖ := by
      simpa [a, b] using abs_norm_sub_norm_le
        (LeanLab.BHP1997.MeanValue132.partialSum U χ t)
        (LeanLab.BHP1997.MeanValue132.partialSum U χ s)
    exact h1.trans (partialSum_sub_norm_le_pS9 U hU q χ t s)
  have hsum1 : a + b ≤ 4 * Real.sqrt U := by linarith
  have hsum2 : a ^ 2 + b ^ 2 ≤ 8 * U := by
    have hsq : (2 * Real.sqrt U) ^ 2 = 4 * U := by
      rw [mul_pow, Real.sq_sqrt hU0]; norm_num
    have ha2 : a ^ 2 ≤ (2 * Real.sqrt U) ^ 2 := pow_le_pow_left₀ ha0 haU 2
    have hb2 : b ^ 2 ≤ (2 * Real.sqrt U) ^ 2 := pow_le_pow_left₀ hb0 hbU 2
    linarith
  have hfactor : a ^ 4 - b ^ 4 = (a - b) * (a + b) * (a ^ 2 + b ^ 2) := by ring
  have hnon : 0 ≤ Real.log (2 * U) := Real.log_nonneg (by linarith)
  have habs0 : 0 ≤ |t - s| := abs_nonneg _
  have hb1 : 0 ≤ 4 * Real.sqrt U * Real.log (2 * U) * |t - s| := by positivity
  have hprod := mul_le_mul hdiff hsum1 (by positivity) hb1
  have hprod2 := mul_le_mul hprod hsum2 (by positivity) (by positivity)
  calc |a ^ 4 - b ^ 4| = |(a - b) * (a + b) * (a ^ 2 + b ^ 2)| := by rw [hfactor]
    _ = |a - b| * |a + b| * |a ^ 2 + b ^ 2| := by rw [abs_mul, abs_mul]
    _ = |a - b| * (a + b) * (a ^ 2 + b ^ 2) := by
        rw [abs_of_nonneg (by linarith : 0 ≤ a + b), abs_of_nonneg (by positivity : 0 ≤ a ^ 2 + b ^ 2)]
    _ ≤ (4 * Real.sqrt U * Real.log (2 * U) * |t - s|) * (4 * Real.sqrt U) * (8 * U) := hprod2
    _ = 128 * U * (Real.sqrt U * Real.sqrt U) * Real.log (2 * U) * |t - s| := by ring
    _ = 128 * U ^ 2 * Real.log (2 * U) * |t - s| := by
        have hsq : Real.sqrt U * Real.sqrt U = U := Real.mul_self_sqrt hU0
        rw [hsq]; ring
private theorem partialSum_fourth_sum_lipschitz_pS9 (U : ℝ) (hU : 1 ≤ U) (q : ℕ) [NeZero q]
    (t s : ℝ) :
    |(∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum U χ t‖ ^ 4) - (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum U χ s‖ ^ 4)| ≤ ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U))) * |t - s| := by
  set fullχ : Finset (DirichletCharacter ℂ q) := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1) with hfull
  have hrewrite : (∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum U χ t‖ ^ 4) - (∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum U χ s‖ ^ 4)
      = ∑ χ ∈ fullχ, (‖LeanLab.BHP1997.MeanValue132.partialSum U χ t‖ ^ 4 - ‖LeanLab.BHP1997.MeanValue132.partialSum U χ s‖ ^ 4) := by
    rw [Finset.sum_sub_distrib]
  rw [hrewrite]
  calc |∑ χ ∈ fullχ, (‖LeanLab.BHP1997.MeanValue132.partialSum U χ t‖ ^ 4 - ‖LeanLab.BHP1997.MeanValue132.partialSum U χ s‖ ^ 4)|
      ≤ ∑ χ ∈ fullχ, |‖LeanLab.BHP1997.MeanValue132.partialSum U χ t‖ ^ 4 - ‖LeanLab.BHP1997.MeanValue132.partialSum U χ s‖ ^ 4| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _χ ∈ fullχ, (128 * U ^ 2 * Real.log (2 * U) * |t - s|) := by
        apply Finset.sum_le_sum
        intro χ hχ
        exact norm_fourth_sub_le_pS9 U hU q χ t s
    _ = (fullχ.card : ℝ) * (128 * U ^ 2 * Real.log (2 * U) * |t - s|) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ) * (128 * U ^ 2 * Real.log (2 * U)) * |t - s| := by
        have hcard : (fullχ.card : ℝ) ≤ q := by exact_mod_cast card_filter_char_le_pS9 q
        have hnon : 0 ≤ 128 * U ^ 2 * Real.log (2 * U) * |t - s| := by
          have hlog : 0 ≤ Real.log (2 * U) := Real.log_nonneg (by linarith)
          positivity
        calc (fullχ.card : ℝ) * (128 * U ^ 2 * Real.log (2 * U) * |t - s|)
            ≤ (q : ℝ) * (128 * U ^ 2 * Real.log (2 * U) * |t - s|) := mul_le_mul_of_nonneg_right hcard hnon
          _ = (q : ℝ) * (128 * U ^ 2 * Real.log (2 * U)) * |t - s| := by ring
private theorem integral_le_grid_sum_pS9 (T : ℝ) (hT : 1 ≤ T) (L : ℕ) (hL : 0 < L)
    (g : ℝ → ℝ) (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) (Cg : ℝ)
    (hlip : ∀ i ∈ Finset.range ((⌊2 * T⌋₊ + 1) * L), ∀ t ∈ Set.Icc (-T + (i : ℝ) / (L : ℝ)) (-T + (i : ℝ) / (L : ℝ) + 1 / (L : ℝ)), g t ≤ g (-T + (i : ℝ) / (L : ℝ)) + Cg / (L : ℝ)) :
    ∫ t in (-T)..T, g t ≤ (1 / (L : ℝ)) * (∑ i ∈ Finset.range ((⌊2 * T⌋₊ + 1) * L), g (-T + (i : ℝ) / (L : ℝ))) + ((⌊2 * T⌋₊ + 1 : ℕ) : ℝ) * Cg / (L : ℝ) := by
  classical
  set M0 : ℕ := ⌊2 * T⌋₊ + 1 with hM0def
  set Lr : ℝ := (L : ℝ) with hLrdef
  have hLr0 : 0 < Lr := by rw [hLrdef]; exact_mod_cast hL
  set a : ℕ → ℝ := fun i => -T + (i : ℝ) / Lr with hadef
  have hM0ge : 2 * T ≤ (M0 : ℝ) := by
    have hlt : 2 * T < (⌊2 * T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * T)
    rw [hM0def]
    push_cast
    linarith
  have ha0 : a 0 = -T := by simp [a]
  have haN : a (M0 * L) = -T + (M0 : ℝ) := by
    simp only [a, hLrdef]
    rw [Nat.cast_mul]
    field_simp [hLr0.ne']
  have haNge : T ≤ a (M0 * L) := by rw [haN]; linarith
  have hmono : ∫ t in (-T)..T, g t ≤ ∫ t in (-T)..a (M0 * L), g t := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), intervalIntegral.integral_of_le (by linarith : -T ≤ a (M0 * L))]
    apply MeasureTheory.setIntegral_mono_set
    · exact hg.integrableOn_Ioc
    · exact Filter.Eventually.of_forall hg0
    · exact (Set.Ioc_subset_Ioc (le_rfl : -T ≤ -T) haNge).eventuallySubset
  have hsplit : ∫ t in (-T)..a (M0 * L), g t = ∑ i ∈ Finset.range (M0 * L), ∫ t in a i..a (i + 1), g t := by
    rw [← ha0]
    exact (intervalIntegral.sum_integral_adjacent_intervals (f := g) (a := a)
      (fun i _ => hg.intervalIntegrable _ _)).symm
  have hcell : ∀ i ∈ Finset.range (M0 * L), ∫ t in a i..a (i + 1), g t ≤ (1 / Lr) * (g (a i) + Cg / Lr) := by
    intro i hi
    have hai_le : a i ≤ a (i + 1) := by
      simp only [a]
      have hle : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hdiv : (i : ℝ) / Lr ≤ ((i + 1 : ℕ) : ℝ) / Lr := div_le_div_of_nonneg_right hle hLr0.le
      linarith
    have hnext : a (i + 1) = a i + 1 / Lr := by
      simp only [a]
      push_cast
      field_simp [hLr0.ne']
      ring
    have hbound := hlip i hi
    have hgi : IntervalIntegrable g MeasureTheory.volume (a i) (a (i + 1)) := hg.intervalIntegrable _ _
    have hci : IntervalIntegrable (fun _ : ℝ => g (a i) + Cg / Lr)
        MeasureTheory.volume (a i) (a (i + 1)) := intervalIntegrable_const
    calc ∫ t in a i..a (i + 1), g t
        ≤ ∫ _t in a i..a (i + 1), (g (a i) + Cg / Lr) := by
          apply intervalIntegral.integral_mono_on hai_le hgi hci
          intro t ht
          have ht' : t ∈ Set.Icc (a i) (a i + 1 / Lr) := by
            rw [hnext] at ht
            exact ht
          exact hbound t ht'
      _ = (1 / Lr) * (g (a i) + Cg / Lr) := by
          rw [intervalIntegral.integral_const, hnext]
          ring
  calc ∫ t in (-T)..T, g t
      ≤ ∫ t in (-T)..a (M0 * L), g t := hmono
    _ = ∑ i ∈ Finset.range (M0 * L), ∫ t in a i..a (i + 1), g t := hsplit
    _ ≤ ∑ i ∈ Finset.range (M0 * L), (1 / Lr) * (g (a i) + Cg / Lr) := Finset.sum_le_sum hcell
    _ = (1 / Lr) * (∑ i ∈ Finset.range (M0 * L), g (a i)) + ((M0 * L : ℕ) : ℝ) * ((1 / Lr) * (Cg / Lr)) := by
        rw [Finset.sum_congr rfl (fun i _ => by rw [mul_add]), Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    _ = (1 / Lr) * (∑ i ∈ Finset.range (M0 * L), g (a i)) + (M0 : ℝ) * Cg / Lr := by
        congr 1
        rw [Nat.cast_mul]
        field_simp [hLr0.ne']
        ring
set_option maxHeartbeats 2000000 in
private theorem partialSum_integral_bound_pS9
    {B9 C9 : ℝ} (hB9 : 0 ≤ B9) (hC9 : 0 < C9)
    (hL9 : ∀ (x N T : ℝ) (q : ℕ) (S : Finset (ℝ × DirichletCharacter ℂ q)), 2 ≤ x → 2 ≤ N → N ≤ x → 2 ≤ T → T ≤ x → 1 ≤ q → (q : ℝ) ≤ x → LeanLab.BHP1997.Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ T) → ∑ p ∈ S, ‖LeanLab.BHP1997.MeanValue132.partialSum N p.2 p.1‖ ^ 4 ≤ C9 * ((q : ℝ) * T * Real.log x ^ B9 + LeanLab.BHP1997.MeanValue132.remainder x N T S))
    (q : ℕ) [NeZero q] (U T X d : ℝ)
    (hq1 : 1 ≤ q) (hU : 3 ≤ U) (hT : 2 ≤ T) (hX2 : 2 ≤ X)
    (hUX : 2 * U ≤ X) (hTX : 2 * T ≤ X) (hqX : (q : ℝ) ≤ X)
    (hqT : (q : ℝ) ≤ T) (hd : 0 ≤ d)
    (hUXlog : U ≤ T * Real.log X ^ d)
    (hlogX : 1 ≤ Real.log X) :
    ∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum U χ t‖ ^ 4 ≤ (10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 4 + 2 * d) := by
  classical
  set Lx : ℝ := Real.log X with hLxdef
  have hLx0 : 0 ≤ Lx := by linarith
  set M0 : ℕ := ⌊2 * T⌋₊ + 1 with hM0def
  set Lgrid : ℕ := ⌊U ^ 2 * Lx ^ 2⌋₊ + 1 with hLgriddef
  set T9 : ℝ := 2 * T with hT9def
  set fullχ : Finset (DirichletCharacter ℂ q) := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1) with hfulldef
  let g : ℝ → ℝ := fun t => ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum U χ t‖ ^ 4
  have hLgrid_gt : U ^ 2 * Lx ^ 2 < (Lgrid : ℝ) := by
    rw [hLgriddef]
    push_cast
    exact Nat.lt_floor_add_one _
  have hLgrid_pos : 0 < Lgrid := by
    have hnon : 0 ≤ U ^ 2 * Lx ^ 2 := by positivity
    have : (0 : ℝ) < (Lgrid : ℝ) := lt_of_le_of_lt hnon hLgrid_gt
    exact_mod_cast this
  have hLgrid_ne : (Lgrid : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hLgrid_pos)
  have hLgrid_ge : U ^ 2 * Lx ^ 2 ≤ (Lgrid : ℝ) := le_of_lt hLgrid_gt
  have hM0le : (M0 : ℝ) ≤ 2 * T + 1 := by
    have hfloor : (⌊2 * T⌋₊ : ℝ) ≤ 2 * T := Nat.floor_le (by positivity)
    rw [hM0def]
    push_cast
    linarith
  have hM0le3 : (M0 : ℝ) ≤ 3 * T := by linarith
  have hM0pos : 0 < M0 := by
    rw [hM0def]; omega
  have hU0 : 0 ≤ U := by linarith
  have hlog2U_le : Real.log (2 * U) ≤ Lx := by
    rw [hLxdef]
    apply Real.log_le_log (by positivity)
    linarith
  have hlog2U0 : 0 ≤ Real.log (2 * U) := Real.log_nonneg (by linarith)
  have hScard (k : ℕ) : ((fullχ.card : ℕ) ≤ q) := by
    rw [hfulldef]
    exact card_filter_char_le_pS9 q
  have hSsum (k : ℕ) (f : (ℝ × DirichletCharacter ℂ q) → ℝ) :
      ∑ p ∈ ((Finset.range M0) ×ˢ  fullχ).image
          (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2)), f p = ∑ m ∈ Finset.range M0, ∑ χ ∈ fullχ, f (-T + (m : ℝ) + (k : ℝ) / (Lgrid : ℝ), χ) := by
    have hinj : Set.InjOn (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2))
        ↑((Finset.range M0) ×ˢ  fullχ) := by
      intro a ha b hb hEq
      simp only [Finset.mem_coe, Finset.mem_product] at ha hb
      have hEq' := Prod.mk.injEq _ _ _ _ |>.mp hEq
      have hmul : (a.1 : ℝ) = (b.1 : ℝ) := by linarith [hEq'.1]
      have hmn : a.1 = b.1 := by exact_mod_cast hmul
      exact Prod.ext hmn hEq'.2
    rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    change (∑ x ∈ (Finset.range M0) ×ˢ  fullχ, (fun p : ℕ × DirichletCharacter ℂ q => f (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2)) x) = _
    rw [Finset.sum_product]
  have hspace (k : ℕ) :
      LeanLab.BHP1997.Thm4.WellSpaced
        (((Finset.range M0) ×ˢ  fullχ).image
          (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2))) := by
    intro p hp p' hp' hne hchi
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range] at hp hp'
    rcases hp with ⟨a, ha, rfl⟩
    rcases hp' with ⟨b, hb, rfl⟩
    have hmn : a.1 ≠ b.1 := by
      intro h
      apply hne
      have hχ : a.2 = b.2 := hchi
      cases a with
      | mk ma χa =>
        cases b with
        | mk mb χb =>
          simp only at h hχ
          subst h
          subst hχ
          rfl
    have hdiff : (-T + (a.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ)) - (-T + (b.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ)) = (a.1 : ℝ) - (b.1 : ℝ) := by ring
    rw [hdiff]
    exact one_le_abs_nat_sub_pS9 hmn
  have hSbound (k : ℕ) (hk : k < Lgrid) :
      ∀ p ∈ ((Finset.range M0) ×ˢ  fullχ).image
          (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2)), |p.1| ≤ T9 := by
    intro p hp
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range] at hp
    rcases hp with ⟨a, ha, rfl⟩
    have hmle : (a.1 : ℝ) ≤ 2 * T := by
      have hfloor : (⌊2 * T⌋₊ : ℝ) ≤ 2 * T := Nat.floor_le (by positivity)
      have hm : a.1 ≤ ⌊2 * T⌋₊ := by
        have := ha.1
        rw [hM0def] at this
        omega
      exact (by exact_mod_cast hm : (a.1 : ℝ) ≤ (⌊2 * T⌋₊ : ℝ)).trans hfloor
    have hklt : (k : ℝ) < Lgrid := by exact_mod_cast hk
    have hkdiv : (k : ℝ) / (Lgrid : ℝ) < 1 := by
      rw [div_lt_one (by exact_mod_cast hLgrid_pos)]
      exact hklt
    have hkdiv0 : 0 ≤ (k : ℝ) / (Lgrid : ℝ) := by positivity
    have htime_low : -T ≤ -T + (a.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ) := by
      have : 0 ≤ (a.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ) := by positivity
      linarith
    have htime_high : -T + (a.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ) ≤ T + 1 := by
      have : (k : ℝ) / (Lgrid : ℝ) < 1 := hkdiv
      linarith
    have hT1 : T + 1 ≤ 2 * T := by linarith
    rw [abs_le]
    constructor
    · linarith
    · have := htime_high.trans hT1
      rw [hT9def]; linarith
  have hScard_le (k : ℕ) :
      ((((Finset.range M0) ×ˢ  fullχ).image
        (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2))).card : ℝ) ≤ 3 * T * q := by
    have h1 : ((((Finset.range M0) ×ˢ  fullχ).image
        (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2))).card : ℕ) ≤ M0 * q := by
      calc (((Finset.range M0) ×ˢ  fullχ).image _).card
          ≤ ((Finset.range M0) ×ˢ  fullχ).card := Finset.card_image_le
        _ = M0 * fullχ.card := by simp only [Finset.card_product, Finset.card_range]
        _ ≤ M0 * q := Nat.mul_le_mul_left M0 (hScard k)
    have h1R : ((((Finset.range M0) ×ˢ  fullχ).image
        (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2))).card : ℝ) ≤ (M0 : ℝ) * q := by
      exact_mod_cast h1
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    calc ((((Finset.range M0) ×ˢ  fullχ).image _).card : ℝ)
        ≤ (M0 : ℝ) * q := h1R
      _ ≤ (3 * T) * q := by gcongr
  have hSk_nonprincipal (k : ℕ) :
      ∀ p ∈ ((Finset.range M0) ×ˢ  fullχ).image
          (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2)), p.2 ≠ 1 := by
    intro p hp
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range] at hp
    rcases hp with ⟨a, ha, rfl⟩
    have hχ : a.2 ∈ fullχ := ha.2
    rw [hfulldef] at hχ
    simpa using (Finset.mem_filter.mp hχ).2
  have hL9app (k : ℕ) (hk : k < Lgrid) :
      ∑ p ∈ ((Finset.range M0) ×ˢ  fullχ).image
          (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2)), ‖LeanLab.BHP1997.MeanValue132.partialSum U p.2 p.1‖ ^ 4 ≤ C9 * ((q : ℝ) * T9 * Lx ^ B9 + LeanLab.BHP1997.MeanValue132.remainder X U T9
            (((Finset.range M0) ×ˢ  fullχ).image
              (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2)))) := by
    apply hL9 X U T9 q _
    · exact hX2
    · linarith
    · linarith
    · rw [hT9def]; linarith
    · rw [hT9def]; linarith
    · exact hq1
    · exact hqX
    · exact hspace k
    · exact hSbound k hk
  have hrem_bound (k : ℕ) :
      C9 * ((q : ℝ) * T9 * Lx ^ B9 + LeanLab.BHP1997.MeanValue132.remainder X U T9
            (((Finset.range M0) ×ˢ  fullχ).image
              (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2))))
        ≤ 10 * C9 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := by
    set S : Finset (ℝ × DirichletCharacter ℂ q) := ((Finset.range M0) ×ˢ  fullχ).image
        (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2)) with hSdef
    have hrem_eq : LeanLab.BHP1997.MeanValue132.remainder X U T9 S = Lx ^ 4 * (S.card : ℝ) * ((q : ℝ) ^ 2 / T9 ^ 2 + U ^ 2 / T9 ^ 4) := by
      unfold LeanLab.BHP1997.MeanValue132.remainder
      rw [← hLxdef]
      have hzero : ∑ p ∈ S, (if p.2 = 1 then (1 : ℝ) / (1 + |p.1|) ^ 4 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        have hpne := hSk_nonprincipal k p hp
        simp [hpne]
      rw [Finset.sum_eq_zero]
      · simp [mul_zero, add_zero]
      · intro p hp
        exact if_neg (hSk_nonprincipal k p hp)
    have hrem_nonneg : 0 ≤ LeanLab.BHP1997.MeanValue132.remainder X U T9 S := by
      rw [hrem_eq]
      have hcard0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      have hbr0 : 0 ≤ (q : ℝ) ^ 2 / T9 ^ 2 + U ^ 2 / T9 ^ 4 := by positivity
      positivity
    have hrem_le : LeanLab.BHP1997.MeanValue132.remainder X U T9 S ≤ 8 * (q : ℝ) * T * Lx ^ (4 + 2 * d) := by
      rw [hrem_eq]
      have hcardS : (S.card : ℝ) ≤ 3 * T * q := hScard_le k
      have hqT0 : (0 : ℝ) < T := by linarith
      have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      have hbr : (q : ℝ) ^ 2 / T9 ^ 2 + U ^ 2 / T9 ^ 4 ≤ 2 * Lx ^ (2 * d) := by
        have hT9eq : T9 = 2 * T := hT9def
        have hfirst : (q : ℝ) ^ 2 / T9 ^ 2 ≤ 1 := by
          rw [hT9eq, div_le_one (by positivity)]
          have hqs : (q : ℝ) ≤ T := hqT
          nlinarith [hqs, hT]
        have hsecond : U ^ 2 / T9 ^ 4 ≤ Lx ^ (2 * d) := by
          have hUsq : U ^ 2 ≤ T ^ 2 * (Real.log X ^ d) ^ 2 := by
            have hU0' : 0 ≤ U := by linarith
            have hTX := hUXlog
            nlinarith [sq_nonneg (T * Real.log X ^ d - U), Real.log X ^ d]
          have hlogsq : (Real.log X ^ d) ^ 2 = Lx ^ (2 * d) := by
            rw [← hLxdef, ← Real.rpow_natCast (Lx ^ d) 2, ← Real.rpow_mul hLx0]
            norm_num
            rw [mul_comm]
          have hT9pow : T9 ^ 4 = 16 * T ^ 4 := by
            rw [hT9eq]; ring
          rw [hT9pow]
          calc U ^ 2 / (16 * T ^ 4) ≤ (T ^ 2 * Lx ^ (2 * d)) / (16 * T ^ 4) := by
                apply div_le_div_of_nonneg_right _ (by positivity)
                simpa [hlogsq] using hUsq
            _ = Lx ^ (2 * d) / (16 * T ^ 2) := by field_simp
            _ ≤ Lx ^ (2 * d) := by
                have hden : 1 ≤ 16 * T ^ 2 := by nlinarith
                have hnum : 0 ≤ Lx ^ (2 * d) := by positivity
                rw [div_le_iff₀ (by positivity)]
                nlinarith
        have hLx2d1 : 1 ≤ Lx ^ (2 * d) := by
          have h2d : 0 ≤ 2 * d := by linarith
          calc (1 : ℝ) = (1 : ℝ) ^ (2 * d) := by simp
            _ ≤ Lx ^ (2 * d) := Real.rpow_le_rpow (by norm_num) hlogX h2d
        linarith
      have hLx4 : 0 ≤ Lx ^ 4 := by positivity
      have hprod : (S.card : ℝ) * ((q : ℝ) ^ 2 / T9 ^ 2 + U ^ 2 / T9 ^ 4)
          ≤ (3 * T * q) * (2 * Lx ^ (2 * d)) := by
        apply mul_le_mul hcardS hbr (by positivity) (by positivity)
      calc Lx ^ 4 * (S.card : ℝ) * ((q : ℝ) ^ 2 / T9 ^ 2 + U ^ 2 / T9 ^ 4)
          = Lx ^ 4 * ((S.card : ℝ) * ((q : ℝ) ^ 2 / T9 ^ 2 + U ^ 2 / T9 ^ 4)) := by ring
        _ ≤ Lx ^ 4 * ((3 * T * q) * (2 * Lx ^ (2 * d))) := by
            exact mul_le_mul_of_nonneg_left hprod hLx4
        _ = 6 * (q : ℝ) * T * (Lx ^ 4 * Lx ^ (2 * d)) := by ring
        _ = 6 * (q : ℝ) * T * Lx ^ (4 + 2 * d) := by
            rw [← Real.rpow_natCast Lx 4, ← Real.rpow_add (by linarith : (0 : ℝ) < Lx)]
            norm_num
        _ ≤ 8 * (q : ℝ) * T * Lx ^ (4 + 2 * d) := by
            have hmain : 0 ≤ (q : ℝ) * T * Lx ^ (4 + 2 * d) := by positivity
            nlinarith
    have hc9exp : B9 + 4 + 2 * d = (B9 + 4 + 2 * d) := rfl
    have hLxpow_le1 : Lx ^ B9 ≤ Lx ^ (B9 + 4 + 2 * d) := by
      apply Real.rpow_le_rpow_of_exponent_le hlogX
      linarith
    have hLxpow_le2 : Lx ^ (4 + 2 * d) ≤ Lx ^ (B9 + 4 + 2 * d) := by
      apply Real.rpow_le_rpow_of_exponent_le hlogX
      linarith
    have hqT0 : (0 : ℝ) ≤ (q : ℝ) * T := by positivity
    have hrem_le2 : LeanLab.BHP1997.MeanValue132.remainder X U T9 S ≤ 8 * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d) := by
      calc _ ≤ 8 * (q : ℝ) * T * Lx ^ (4 + 2 * d) := hrem_le
        _ ≤ 8 * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d) := by
            apply mul_le_mul_of_nonneg_left hLxpow_le2 (by positivity)
    have hmain_le : (q : ℝ) * T9 * Lx ^ B9 ≤ 2 * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d) := by
      rw [hT9def]
      have h := mul_le_mul_of_nonneg_left hLxpow_le1 (by positivity : 0 ≤ 2 * (q : ℝ) * T)
      nlinarith
    have hinside : (q : ℝ) * T9 * Lx ^ B9 + LeanLab.BHP1997.MeanValue132.remainder X U T9 S ≤ 10 * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d) := by
      have h10 : 2 + 8 = 10 := by norm_num
      linarith
    calc C9 * ((q : ℝ) * T9 * Lx ^ B9 + LeanLab.BHP1997.MeanValue132.remainder X U T9 S)
        ≤ C9 * (10 * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := mul_le_mul_of_nonneg_left hinside hC9.le
      _ = 10 * C9 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := by ring
  have hgrid_sum_le :
      ∑ i ∈ Finset.range (M0 * Lgrid), g (-T + (i : ℝ) / (Lgrid : ℝ)) ≤ (Lgrid : ℝ) * ((10 * C9) * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d))) := by
    rw [sum_grid_eq_pS9 T M0 Lgrid hLgrid_ne g]
    calc ∑ m ∈ Finset.range M0, ∑ k ∈ Finset.range Lgrid, g (-T + (m : ℝ) + (k : ℝ) / (Lgrid : ℝ))
        = ∑ k ∈ Finset.range Lgrid, ∑ m ∈ Finset.range M0, g (-T + (m : ℝ) + (k : ℝ) / (Lgrid : ℝ)) := Finset.sum_comm
      _ = ∑ k ∈ Finset.range Lgrid, ∑ p ∈ ((Finset.range M0) ×ˢ  fullχ).image
              (fun p : ℕ × DirichletCharacter ℂ q => (-T + (p.1 : ℝ) + (k : ℝ) / (Lgrid : ℝ), p.2)), ‖LeanLab.BHP1997.MeanValue132.partialSum U p.2 p.1‖ ^ 4 := by
            apply Finset.sum_congr rfl
            intro k hk
            dsimp [g]
            rw [← hSsum k (fun p => ‖LeanLab.BHP1997.MeanValue132.partialSum U p.2 p.1‖ ^ 4)]
      _ ≤ ∑ k ∈ Finset.range Lgrid, 10 * C9 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := by
            apply Finset.sum_le_sum
            intro k hk
            have hk' : k < Lgrid := Finset.mem_range.mp hk
            exact (hL9app k hk').trans (hrem_bound k)
      _ = (Lgrid : ℝ) * (10 * C9 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hgcont : Continuous g := by
    dsimp [g]
    apply continuous_finsetSum
    intro χ hχ
    have hc := partialSum_continuous_pS9 U q χ
    exact (hc.norm.pow 4)
  have hg0 : ∀ t, 0 ≤ g t := by
    intro t; dsimp [g]; apply Finset.sum_nonneg; intro χ hχ; positivity
  have hCg_nonneg : 0 ≤ (q : ℝ) * (128 * U ^ 2 * Real.log (2 * U)) := by
    have : 0 ≤ Real.log (2 * U) := hlog2U0
    positivity
  have hlip_cell : ∀ i ∈ Finset.range (M0 * Lgrid), ∀ t ∈ Set.Icc (-T + (i : ℝ) / (Lgrid : ℝ))
        (-T + (i : ℝ) / (Lgrid : ℝ) + 1 / (Lgrid : ℝ)), g t ≤ g (-T + (i : ℝ) / (Lgrid : ℝ)) + ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U))) / (Lgrid : ℝ) := by
    intro i hi t ht
    have hU1 : 1 ≤ U := by linarith
    have hlip := partialSum_fourth_sum_lipschitz_pS9 U hU1 q t
      (-T + (i : ℝ) / (Lgrid : ℝ))
    have hdist : |t - (-T + (i : ℝ) / (Lgrid : ℝ))| ≤ 1 / (Lgrid : ℝ) := by
      have ht' := ht
      rw [abs_le]
      constructor
      · linarith [ht'.1, show (0 : ℝ) ≤ 1 / (Lgrid : ℝ) by positivity]
      · linarith [ht'.2]
    have hle : |g t - g (-T + (i : ℝ) / (Lgrid : ℝ))| ≤ ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U))) * (1 / (Lgrid : ℝ)) := by
      exact hlip.trans (mul_le_mul_of_nonneg_left hdist hCg_nonneg)
    calc g t = g (-T + (i : ℝ) / (Lgrid : ℝ)) + (g t - g (-T + (i : ℝ) / (Lgrid : ℝ))) := by ring
      _ ≤ g (-T + (i : ℝ) / (Lgrid : ℝ)) +
          |g t - g (-T + (i : ℝ) / (Lgrid : ℝ))| := by
            have := le_abs_self (g t - g (-T + (i : ℝ) / (Lgrid : ℝ)))
            linarith
      _ ≤ g (-T + (i : ℝ) / (Lgrid : ℝ)) + ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U))) * (1 / (Lgrid : ℝ)) := by
            linarith
      _ = g (-T + (i : ℝ) / (Lgrid : ℝ)) + ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U))) / (Lgrid : ℝ) := by ring
  have hgrid_ineq := integral_le_grid_sum_pS9 T (by linarith) Lgrid hLgrid_pos g
    hgcont hg0 ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U))) hlip_cell
  have hterm_main : (1 / (Lgrid : ℝ)) * (∑ i ∈ Finset.range (M0 * Lgrid), g (-T + (i : ℝ) / (Lgrid : ℝ))) ≤ 10 * C9 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := by
    have h := mul_le_mul_of_nonneg_left hgrid_sum_le (by positivity : 0 ≤ 1 / (Lgrid : ℝ))
    calc (1 / (Lgrid : ℝ)) * (∑ i ∈ Finset.range (M0 * Lgrid), g (-T + (i : ℝ) / (Lgrid : ℝ)))
        ≤ (1 / (Lgrid : ℝ)) * ((Lgrid : ℝ) * (10 * C9 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)))) := h
      _ = 10 * C9 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := by
            field_simp
  have hterm_err : (M0 : ℝ) * ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U))) / (Lgrid : ℝ) ≤ 384 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := by
    have hlogU_le : U ^ 2 * Real.log (2 * U) ≤ U ^ 2 * Lx := by
      have hU2 : 0 ≤ U ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left hlog2U_le hU2
    have hnum_le : (M0 : ℝ) * ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U))) ≤ (3 * T) * ((q : ℝ) * (128 * (U ^ 2 * Lx))) := by
      have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
      have hU2 : 0 ≤ U ^ 2 := by positivity
      have h1 : (M0 : ℝ) * ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U)))
          = 128 * (q : ℝ) * (M0 : ℝ) * (U ^ 2 * Real.log (2 * U)) := by ring
      have h2 : (3 * T) * ((q : ℝ) * (128 * (U ^ 2 * Lx)))
          = 128 * (q : ℝ) * (3 * T) * (U ^ 2 * Lx) := by ring
      rw [h1, h2]
      have h3 : (M0 : ℝ) ≤ 3 * T := hM0le3
      have h4 : U ^ 2 * Real.log (2 * U) ≤ U ^ 2 * Lx := hlogU_le
      have h5 : 0 ≤ 128 * (q : ℝ) := by positivity
      nlinarith [mul_le_mul h3 h4 (by positivity) (by positivity : 0 ≤ 3 * T), mul_nonneg h5 (mul_nonneg (by positivity : 0 ≤ 3 * T) (by positivity : 0 ≤ U ^ 2 * Lx))]
    have hden : (Lgrid : ℝ) ≥ U ^ 2 * Lx ^ 2 := hLgrid_ge
    have hdenpos : 0 < Lgrid := by exact_mod_cast hLgrid_pos
    have hLxpos : 0 < Lx := by linarith
    have hU2pos : 0 < U ^ 2 := by positivity
    have hratio : ((3 * T) * ((q : ℝ) * (128 * (U ^ 2 * Lx)))) / (Lgrid : ℝ) ≤ 384 * ((q : ℝ) * T) := by
      have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
      apply div_le_iff₀ (by positivity : (0 : ℝ) < Lgrid) |>.mpr
      calc (3 * T) * ((q : ℝ) * (128 * (U ^ 2 * Lx)))
          = 384 * ((q : ℝ) * T) * (U ^ 2 * Lx) := by ring
        _ ≤ 384 * ((q : ℝ) * T) * Lgrid := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            -- need U^2 * Lx ≤ Lgrid
            calc U ^ 2 * Lx ≤ U ^ 2 * Lx ^ 2 := by
                  apply mul_le_mul_of_nonneg_left _ hU2pos.le
                  have : 1 ≤ Lx := hlogX
                  nlinarith
              _ ≤ (Lgrid : ℝ) := hden
    have hratio2 : (M0 : ℝ) * ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U))) / (Lgrid : ℝ) ≤ (3 * T) * ((q : ℝ) * (128 * (U ^ 2 * Lx))) / (Lgrid : ℝ) := by
      exact div_le_div_of_nonneg_right hnum_le (by exact_mod_cast hLgrid_pos.le)
    have hLx1 : 1 ≤ Lx ^ (B9 + 4 + 2 * d) := by
      calc (1 : ℝ) = (1 : ℝ) ^ (B9 + 4 + 2 * d) := by simp
        _ ≤ Lx ^ (B9 + 4 + 2 * d) := Real.rpow_le_rpow (by norm_num) hlogX (by linarith)
    calc (M0 : ℝ) * ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U))) / (Lgrid : ℝ)
        ≤ (3 * T) * ((q : ℝ) * (128 * (U ^ 2 * Lx))) / (Lgrid : ℝ) := hratio2
      _ ≤ 384 * ((q : ℝ) * T) := hratio
      _ ≤ 384 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := by
            have hqT : 0 ≤ (q : ℝ) * T := by positivity
            calc 384 * ((q : ℝ) * T) = 384 * ((q : ℝ) * T * 1) := by ring
              _ ≤ 384 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := by
                    apply mul_le_mul_of_nonneg_left _ (by norm_num)
                    exact mul_le_mul_of_nonneg_left hLx1 hqT
  calc ∫ t in (-T)..T, g t
      ≤ (1 / (Lgrid : ℝ)) * (∑ i ∈ Finset.range (M0 * Lgrid), g (-T + (i : ℝ) / (Lgrid : ℝ))) + (M0 : ℝ) * ((q : ℝ) * (128 * U ^ 2 * Real.log (2 * U))) / (Lgrid : ℝ) := hgrid_ineq
    _ ≤ 10 * C9 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) + 384 * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := add_le_add hterm_main hterm_err
    _ = (10 * C9 + 384) * ((q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := by ring
    _ = (10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 4 + 2 * d) := by
          rw [hLxdef]
          ring
private theorem sum_Icc_one_eq_sum_range_pS9 (N : ℕ) (G : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 N, G n = ∑ k ∈ Finset.range N, G (k + 1) := by
  have hset : Finset.Icc 1 N = (Finset.range N).image (fun k : ℕ => k + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h; exact ⟨n - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; omega
  rw [hset, Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj h)]
private theorem sum_Icc_floor_eq_range_pS9 (L M : ℕ) (hLM : L ≤ M) (G : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc (L + 1) M, G n = ∑ j ∈ Finset.range (M - L), G (L + j + 1) := by
  have hset : Finset.Icc (L + 1) M = (Finset.range (M - L)).image (fun j : ℕ => L + j + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h; exact ⟨n - L - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [hset, Finset.sum_image (by intro a _ b _ h; exact Nat.add_left_cancel (Nat.succ.inj h))]
private theorem dyad_eq_Icc_floor_pS9 {x : ℝ} (hx : 0 ≤ x) :
    dyad x = Finset.Icc (⌊x⌋₊ + 1) ⌊2 * x⌋₊ := by
  ext n
  simp only [dyad, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, h2⟩
    by_contra h
    push_neg at h
    have hle : n ≤ ⌊x⌋₊ := by omega
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp hle
    linarith
  · rintro ⟨h1, h2⟩
    have hxlt : x < (n : ℝ) := by
      by_contra hle
      push_neg at hle
      have : n ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx).mpr hle
      omega
    exact ⟨⟨by omega, h2⟩, hxlt⟩
private theorem dyad_eq_Icc_sdiff_pS9 {x : ℝ} (hx : 0 ≤ x) :
    dyad x = Finset.Icc 1 ⌊2 * x⌋₊ \ Finset.Icc 1 ⌊x⌋₊ := by
  ext n
  simp only [dyad, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
  have hx' : n ≤ ⌊x⌋₊ ↔ (n : ℝ) ≤ x := Nat.le_floor_iff hx
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    intro hle
    have hnx : (n : ℝ) ≤ x := hx'.mp hle.2
    linarith
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    have hnot : ¬ (n : ℝ) ≤ x := by
      intro hle
      exact h3 ⟨h1, hx'.mpr hle⟩
    linarith [not_le.mp hnot]
private theorem partialSum_nat_succ_sub_pS9 (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) (k : ℕ) :
    LeanLab.BHP1997.MeanValue132.partialSum ((k + 1 : ℕ) : ℝ) χ t - LeanLab.BHP1997.MeanValue132.partialSum (k : ℝ) χ t = χ (((k + 1 : ℕ) : ZMod q)) * (((k + 1 : ℕ) : ℂ) ^
          (-(LeanLab.BHP1997.Thm4.half t))) := by
  unfold LeanLab.BHP1997.MeanValue132.partialSum
  have h1 : ⌊((k + 1 : ℕ) : ℝ)⌋₊ = k + 1 := Nat.floor_natCast (k + 1)
  have h0 : ⌊(k : ℝ)⌋₊ = k := Nat.floor_natCast k
  rw [h1, h0, sum_Icc_one_eq_sum_range_pS9 (k + 1)
    (fun n : ℕ => χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t)), sum_Icc_one_eq_sum_range_pS9 k
    (fun n : ℕ => χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t)), Finset.sum_range_succ]
  have hcancel :
      (∑ x ∈ Finset.range k, χ ((x + 1 : ℕ) : ZMod q) / (((x + 1 : ℕ) : ℂ) ^ (LeanLab.BHP1997.Thm4.half t))) + χ (((k + 1 : ℕ) : ZMod q)) / (((k + 1 : ℕ) : ℂ) ^ (LeanLab.BHP1997.Thm4.half t)) - (∑ x ∈ Finset.range k, χ (((x + 1 : ℕ) : ZMod q)) / (((x + 1 : ℕ) : ℂ) ^ (LeanLab.BHP1997.Thm4.half t))) = χ (((k + 1 : ℕ) : ZMod q)) / (((k + 1 : ℕ) : ℂ) ^ (LeanLab.BHP1997.Thm4.half t)) := by
    ring
  rw [hcancel, div_eq_mul_inv, Complex.cpow_neg]
private theorem fj_const_eq_partialSum_sub_pS9 {q : ℕ} [NeZero q] (j : ℕ)
    (hj : 2 ≤ j) (hj2 : j ≤ 10) (x : ℝ) (hx : 0 ≤ x)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    fj j x χ (LeanLab.BHP1997.Thm4.half t) = LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t := by
  have hset := dyad_eq_Icc_sdiff_pS9 hx
  have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊2 * x⌋₊ := by
    intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    have hfloor : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_mono (by linarith)
    exact ⟨hn.1, le_trans hn.2 hfloor⟩
  unfold fj
  calc ∑ n ∈ dyad x, aj j n * χ n * (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t))
      = ∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊ \ Finset.Icc 1 ⌊x⌋₊, χ (n : ZMod q) / (n : ℂ) ^ (LeanLab.BHP1997.Thm4.half t) := by
        rw [hset]
        apply Finset.sum_congr rfl
        intro n hn
        have hnI : n ∈ Finset.Icc 1 ⌊2 * x⌋₊ := (Finset.mem_sdiff.mp hn).1
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
        have haj : aj j n = 1 := by
          unfold aj
          have h1 : ¬ j = 1 := by omega
          have h2 : j ≤ 10 := hj2
          simp [h1, h2]
        rw [haj, one_mul, div_eq_mul_inv, Complex.cpow_neg]
    _ = LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t := by
        unfold LeanLab.BHP1997.MeanValue132.partialSum
        rw [eq_sub_iff_add_eq]
        exact Finset.sum_sdiff hsub
private theorem fj_continuous_pS9 (j : ℕ) (x : ℝ) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => fj j x χ (LeanLab.BHP1997.Thm4.half t)) := by
  unfold fj
  apply continuous_finsetSum
  intro n hn
  have hn1 : 1 ≤ n := by
    simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at hn
    exact hn.1.1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hcp : Continuous (fun t : ℝ => (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t))) := by
    have hhalf : Continuous (fun t : ℝ => -(LeanLab.BHP1997.Thm4.half t)) := by
      unfold LeanLab.BHP1997.Thm4.half
      fun_prop
    exact hhalf.const_cpow (Or.inl hn0)
  exact continuous_const.mul hcp
private theorem partialSum_integral_le_pS9 {B9 C9 : ℝ} (hB9 : 0 ≤ B9) (hC9 : 0 < C9)
    (hL9 : ∀ (x N T : ℝ) (q : ℕ) (S : Finset (ℝ × DirichletCharacter ℂ q)), 2 ≤ x → 2 ≤ N → N ≤ x → 2 ≤ T → T ≤ x → 1 ≤ q → (q : ℝ) ≤ x → LeanLab.BHP1997.Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ T) → ∑ p ∈ S, ‖LeanLab.BHP1997.MeanValue132.partialSum N p.2 p.1‖ ^ 4 ≤ C9 * ((q : ℝ) * T * Real.log x ^ B9 + LeanLab.BHP1997.MeanValue132.remainder x N T S))
    (q : ℕ) [NeZero q] (U T X d : ℝ)
    (hq1 : 1 ≤ q) (hU : 3 ≤ U) (hT : 2 ≤ T) (hX2 : 2 ≤ X)
    (hUX : 2 * U ≤ X) (hTX : 2 * T ≤ X) (hqX : (q : ℝ) ≤ X)
    (hqT : (q : ℝ) ≤ T) (hd : 0 ≤ d)
    (hUXlog : U ≤ T * Real.log X ^ d)
    (hlogX : 1 ≤ Real.log X) :
    ∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum U χ t‖ ^ 4 ≤ (10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 4 + 2 * d) := by
  exact partialSum_integral_bound_pS9 hB9 hC9 hL9 q U T X d hq1 hU hT hX2 hUX hTX hqX hqT hd hUXlog hlogX
private theorem fj_const_integral_bound_pS9
    {B9 C9 : ℝ} (hB9 : 0 ≤ B9) (hC9 : 0 < C9)
    (hL9 : ∀ (x N T : ℝ) (q : ℕ) (S : Finset (ℝ × DirichletCharacter ℂ q)), 2 ≤ x → 2 ≤ N → N ≤ x → 2 ≤ T → T ≤ x → 1 ≤ q → (q : ℝ) ≤ x → LeanLab.BHP1997.Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ T) → ∑ p ∈ S, ‖LeanLab.BHP1997.MeanValue132.partialSum N p.2 p.1‖ ^ 4 ≤ C9 * ((q : ℝ) * T * Real.log x ^ B9 + LeanLab.BHP1997.MeanValue132.remainder x N T S))
    (q : ℕ) [NeZero q] (x T X d : ℝ) (j : ℕ)
    (hj : 2 ≤ j) (hj2 : j ≤ 10)
    (hq1 : 1 ≤ q) (hx : 3 ≤ x) (hT : 2 ≤ T) (hX2 : 2 ≤ X)
    (h4xX : 4 * x ≤ X) (hTX : 2 * T ≤ X) (hqX : (q : ℝ) ≤ X)
    (hqT : (q : ℝ) ≤ T) (hd : 0 ≤ d)
    (hxT : 2 * x ≤ T * Real.log X ^ d)
    (hlogX : 1 ≤ Real.log X) :
    ∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj j x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 ≤ 16 * (10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 4 + 2 * d) := by
  have hbound2x := partialSum_integral_bound_pS9 hB9 hC9 hL9 q (2 * x) T X d
    hq1 (by linarith) hT hX2 (by linarith) hTX hqX hqT hd hxT hlogX
  have hboundx := partialSum_integral_bound_pS9 hB9 hC9 hL9 q x T X d
    hq1 hx hT hX2 (by linarith) hTX hqX hqT hd (by linarith) hlogX
  have hnorm2x := partialSum_continuous_pS9 (2 * x) q
  have hpt : ∀ t : ℝ, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj j x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 ≤ 8 * ((∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t‖ ^ 4) + (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) := by
    intro t
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro χ hχ
    have hid := fj_const_eq_partialSum_sub_pS9 j hj hj2 x (by linarith) χ t
    have htri := norm_sub_le
      (LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t)
      (LeanLab.BHP1997.MeanValue132.partialSum x χ t)
    calc ‖fj j x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4
        = ‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4 := by rw [hid]
      _ ≤ (‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t‖ + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖) ^ 4 := by
            gcongr
      _ ≤ 8 * (‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4) := add_four_le_eight_pS9 (norm_nonneg _) (norm_nonneg _)
      _ = 8 * ‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t‖ ^ 4 + 8 * ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4 := by ring
  have hint_left : IntervalIntegrable (fun t : ℝ => ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj j x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4) MeasureTheory.volume (-T) T := by
    apply Continuous.intervalIntegrable
    apply continuous_finsetSum
    intro χ hχ
    exact ((fj_continuous_pS9 j x q χ).norm).pow 4
  have hint_2x : IntervalIntegrable (fun t : ℝ => ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t‖ ^ 4)
      MeasureTheory.volume (-T) T := by
    apply Continuous.intervalIntegrable
    apply continuous_finsetSum
    intro χ hχ
    exact ((partialSum_continuous_pS9 (2 * x) q χ).norm).pow 4
  have hint_x : IntervalIntegrable (fun t : ℝ => ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)
      MeasureTheory.volume (-T) T := by
    apply Continuous.intervalIntegrable
    apply continuous_finsetSum
    intro χ hχ
    exact ((partialSum_continuous_pS9 x q χ).norm).pow 4
  have hint_rhs : IntervalIntegrable (fun t : ℝ => 8 * ((∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t‖ ^ 4) + (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)))
      MeasureTheory.volume (-T) T := by
    exact (hint_2x.add hint_x).const_mul 8
  have hint_le : ∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj j x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 ≤ 8 * ((∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t‖ ^ 4) + (∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) := by
    calc ∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj j x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4
        ≤ ∫ t in (-T)..T, 8 * ((∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t‖ ^ 4) + (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) := by
            apply intervalIntegral.integral_mono_on (by linarith) hint_left hint_rhs
            intro t ht; exact hpt t
      _ = 8 * ((∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t‖ ^ 4) + (∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_2x hint_x]
  -- combine bounds
  have hnon2x : 0 ≤ (10 * C9 + 384) := by positivity
  calc ∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj j x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4
      ≤ 8 * ((∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t‖ ^ 4) + (∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) := hint_le
    _ ≤ 8 * (((10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 4 + 2 * d)) + ((10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 4 + 2 * d))) := by
          gcongr
    _ = 16 * (10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 4 + 2 * d) := by ring
private theorem sum_weighted_fourth_le_pS9 {ι : Type*} (s : Finset ι) (w V : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hV : ∀ i, 0 ≤ V i) :
    (∑ i ∈ s, w i * V i) ^ 4 ≤ (∑ i ∈ s, w i) ^ 3 * ∑ i ∈ s, w i * V i ^ 4 := by
  have h := Real.inner_le_weight_mul_Lp_of_nonneg s (p := 4) (by norm_num) w V hw hV
  simp only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  have hsum0 : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg (fun i _ => hw i)
  have hR0 : 0 ≤ ∑ i ∈ s, w i * V i ^ 4 := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (pow_nonneg (hV i) 4))
  have hLHS0 : 0 ≤ ∑ i ∈ s, w i * V i := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hV i))
  have hpow := pow_le_pow_left₀ hLHS0 h 4
  have h1 : ((∑ i ∈ s, w i) ^ (1 - (4 : ℝ)⁻¹)) ^ 4 = (∑ i ∈ s, w i) ^ 3 := by
    rw [← Real.rpow_natCast ((∑ i ∈ s, w i) ^ (1 - (4 : ℝ)⁻¹)) 4, ← Real.rpow_mul hsum0]
    norm_num
  have h2 : ((∑ i ∈ s, w i * V i ^ 4) ^ (4 : ℝ)⁻¹) ^ 4 = ∑ i ∈ s, w i * V i ^ 4 := by
    rw [← Real.rpow_natCast ((∑ i ∈ s, w i * V i ^ 4) ^ (4 : ℝ)⁻¹) 4, ← Real.rpow_mul hR0]
    norm_num
  calc (∑ i ∈ s, w i * V i) ^ 4
      ≤ ((∑ i ∈ s, w i) ^ (1 - (4 : ℝ)⁻¹) * (∑ i ∈ s, w i * V i ^ 4) ^ (4 : ℝ)⁻¹) ^ 4 := hpow
    _ = ((∑ i ∈ s, w i) ^ (1 - (4 : ℝ)⁻¹)) ^ 4 * ((∑ i ∈ s, w i * V i ^ 4) ^ (4 : ℝ)⁻¹) ^ 4 := by rw [mul_pow]
    _ = (∑ i ∈ s, w i) ^ 3 * ∑ i ∈ s, w i * V i ^ 4 := by rw [h1, h2]
private theorem sum_range_sub_mul_by_parts_pS9 (L N : ℕ) (A f : ℕ → ℂ) (hAL : A L = 0) :
    ∑ j ∈ Finset.range N, f (L + j + 1) * (A (L + j + 1) - A (L + j)) = f (L + N) * A (L + N) - ∑ j ∈ Finset.range N, (f (L + j + 1) - f (L + j)) * A (L + j) := by
  induction N with
  | zero => simp [hAL]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hA : L + (N + 1) = L + N + 1 := by omega
    rw [hA]
    ring
private theorem fj_one_identity_pS9 {q : ℕ} [NeZero q] (x : ℝ) (hx : 0 ≤ x)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    fj 1 x χ (LeanLab.BHP1997.Thm4.half t) = ((Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ) : ℝ) : ℂ) * (LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t) - ∑ j ∈ Finset.range (⌊2 * x⌋₊ - ⌊x⌋₊), (((Real.log (((⌊x⌋₊ + j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) - ((Real.log (((⌊x⌋₊ + j : ℕ) : ℝ)) : ℝ) : ℂ)) * (LeanLab.BHP1997.MeanValue132.partialSum
              (((⌊x⌋₊ + j : ℕ) : ℝ)) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t) := by
  set L : ℕ := ⌊x⌋₊ with hLdef
  set M : ℕ := ⌊2 * x⌋₊ with hMdef
  set N : ℕ := M - L with hNdef
  have hLM : L ≤ M := by
    rw [hLdef, hMdef]
    exact Nat.floor_mono (by linarith : x ≤ 2 * x)
  have hLN : L + N = M := by
    rw [hNdef]; exact Nat.add_sub_of_le hLM
  let A : ℕ → ℂ := fun k => LeanLab.BHP1997.MeanValue132.partialSum ((k : ℕ) : ℝ) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t
  let f : ℕ → ℂ := fun n => ((Real.log ((n : ℕ) : ℝ)) : ℂ)
  have hAL : A L = 0 := by
    simp only [A]
    have hfl : LeanLab.BHP1997.MeanValue132.partialSum ((L : ℕ) : ℝ) χ t = LeanLab.BHP1997.MeanValue132.partialSum x χ t := by
      unfold LeanLab.BHP1997.MeanValue132.partialSum
      rw [Nat.floor_natCast, hLdef]
    rw [hfl, sub_self]
  have hfj_eq : fj 1 x χ (LeanLab.BHP1997.Thm4.half t) = ∑ j ∈ Finset.range N, f (L + j + 1) * (A (L + j + 1) - A (L + j)) := by
    unfold fj
    rw [dyad_eq_Icc_floor_pS9 hx, ← hLdef, ← hMdef]
    have hre := sum_Icc_floor_eq_range_pS9 L M hLM
      (fun n : ℕ => aj 1 n * χ n * (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t)))
    have hML : M - L = N := hNdef.symm
    rw [hML] at hre
    rw [hre]
    apply Finset.sum_congr rfl
    intro j hj
    have hdiff := partialSum_nat_succ_sub_pS9 q χ t (L + j)
    have hAsub : A (L + j + 1) - A (L + j) = LeanLab.BHP1997.MeanValue132.partialSum (((L + j + 1 : ℕ)) : ℝ) χ t - LeanLab.BHP1997.MeanValue132.partialSum (((L + j : ℕ)) : ℝ) χ t := by
      simp only [A]; ring
    have hstep : L + j + 1 = (L + j) + 1 := by omega
    rw [hAsub, hstep, hdiff]
    have haj : aj 1 (L + j + 1) = ((Real.log (((L + j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      unfold aj; simp
    rw [haj]
    ring
  rw [hfj_eq]
  have hprime := sum_range_sub_mul_by_parts_pS9 L N A f hAL
  rw [hprime]
  have hA_M : A (L + N) = LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t := by
    simp only [A]
    rw [hLN]
    have hfloorM : ⌊(M : ℝ)⌋₊ = ⌊2 * x⌋₊ := by rw [Nat.floor_natCast, hMdef]
    unfold LeanLab.BHP1997.MeanValue132.partialSum
    rw [hfloorM]
  have hf_M : f (L + N) = ((Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ) : ℝ) : ℂ) := by
    simp only [f, hLN]
    rw [hMdef]
  rw [hA_M, hf_M]
private theorem fj_one_integral_bound_pS9
    {B9 C9 : ℝ} (hB9 : 0 ≤ B9) (hC9 : 0 < C9)
    (hL9 : ∀ (x N T : ℝ) (q : ℕ) (S : Finset (ℝ × DirichletCharacter ℂ q)), 2 ≤ x → 2 ≤ N → N ≤ x → 2 ≤ T → T ≤ x → 1 ≤ q → (q : ℝ) ≤ x → LeanLab.BHP1997.Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ T) → ∑ p ∈ S, ‖LeanLab.BHP1997.MeanValue132.partialSum N p.2 p.1‖ ^ 4 ≤ C9 * ((q : ℝ) * T * Real.log x ^ B9 + LeanLab.BHP1997.MeanValue132.remainder x N T S))
    (q : ℕ) [NeZero q] (x T X d : ℝ)
    (hq1 : 1 ≤ q) (hx : 3 ≤ x) (hT : 2 ≤ T) (hX2 : 2 ≤ X)
    (h4xX : 4 * x ≤ X) (hTX : 2 * T ≤ X) (hqX : (q : ℝ) ≤ X)
    (hqT : (q : ℝ) ≤ T) (hd : 0 ≤ d)
    (hxT : 2 * x ≤ T * Real.log X ^ d)
    (hlogX : 1 ≤ Real.log X) :
    ∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj 1 x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 ≤ 256 * (10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 8 + 2 * d) := by
  classical
  set Lx : ℝ := Real.log X with hLxdef
  have hLx0 : 0 ≤ Lx := by linarith
  set L : ℕ := ⌊x⌋₊ with hLdef
  set M : ℕ := ⌊2 * x⌋₊ with hMdef
  set N : ℕ := M - L with hNdef
  have hLM : L ≤ M := by
    rw [hLdef, hMdef]
    exact Nat.floor_mono (by linarith : x ≤ 2 * x)
  have hLN : L + N = M := by
    rw [hNdef]; exact Nat.add_sub_of_le hLM
  have hL3 : 3 ≤ L := by
    rw [hLdef]
    exact Nat.le_floor (by exact_mod_cast hx)
  have hMpos : 0 < M := by
    have : L ≤ M := hLM
    omega
  have hNpos : 1 ≤ N := by
    have hM2L : 2 * L ≤ M := by
      rw [hMdef, hLdef]
      apply Nat.le_floor
      have hLle : (L : ℝ) ≤ x := by
        rw [hLdef]; exact Nat.floor_le (by linarith)
      push_cast
      linarith
    omega
  have hlogM_le : Real.log (M : ℝ) ≤ Lx := by
    rw [hLxdef]
    apply Real.log_le_log (by exact_mod_cast hMpos)
    have hMle : (M : ℝ) ≤ 2 * x := by
      rw [hMdef]
      exact Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * x)
    linarith
  have hlogM0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  let W : ℕ → ℝ := fun k =>
    if k = 0 then Real.log (M : ℝ)
    else Real.log (((L + (k - 1) + 1 : ℕ) : ℝ)) - Real.log (((L + (k - 1) : ℕ) : ℝ))
  let U : ℕ → ℝ := fun k =>
    if k = 0 then 2 * x else (((L + (k - 1) : ℕ) : ℝ))
  have hW_nonneg : ∀ k, 0 ≤ W k := by
    intro k
    dsimp [W]
    by_cases hk : k = 0
    · simp [hk, hlogM0]
    · rw [if_neg hk]
      have h1 : 1 ≤ L + (k - 1) := by omega
      have h2 : L + (k - 1) ≤ L + (k - 1) + 1 := by omega
      exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast (show 0 < L + (k - 1) by omega))
        (by exact_mod_cast h2))
  have hWsum_le : ∑ k ∈ Finset.range (N + 1), W k ≤ 2 * Lx := by
    have hWsum' : ∑ k ∈ Finset.range (N + 1), W k = Real.log (M : ℝ) + ∑ k ∈ Finset.range N, (Real.log (((L + k + 1 : ℕ) : ℝ)) - Real.log (((L + k : ℕ) : ℝ))) := by
      rw [Finset.sum_range_succ']
      have hW0 : W 0 = Real.log (M : ℝ) := by simp [W]
      rw [hW0, add_comm]
      congr 1
    have htel : ∑ k ∈ Finset.range N, (Real.log (((L + k + 1 : ℕ) : ℝ)) - Real.log (((L + k : ℕ) : ℝ))) = Real.log (M : ℝ) - Real.log (L : ℝ) := by
      have h := Finset.sum_range_sub (fun k : ℕ => Real.log (((L + k : ℕ) : ℝ))) N
      simp only [Nat.add_assoc]
      rw [h]
      have hLN' : L + N = M := hLN
      simp only [Nat.add_zero, hLN']
    rw [hWsum', htel]
    have hlogL0 : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
    have hlogMle := hlogM_le
    linarith
  have hU_ge3 : ∀ k ∈ Finset.range (N + 1), 3 ≤ U k := by
    intro k hk
    dsimp [U]
    by_cases hk0 : k = 0
    · simp [hk0]; linarith
    · simp only [hk0, if_false]
      have : 1 ≤ k := by omega
      have hLle : L ≤ L + (k - 1) := by omega
      have : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL3
      have : (L : ℝ) ≤ ((L + (k - 1) : ℕ) : ℝ) := by exact_mod_cast hLle
      linarith
  have hU_2leX : ∀ k ∈ Finset.range (N + 1), 2 * U k ≤ X := by
    intro k hk
    dsimp [U]
    by_cases hk0 : k = 0
    · simp [hk0]; linarith
    · simp only [hk0, if_false]
      have hklt : k < N + 1 := Finset.mem_range.mp hk
      have hk_le : k ≤ N := by omega
      have hUle : (L + (k - 1) : ℕ) ≤ M := by
        have : L + (k - 1) ≤ L + N := by omega
        simpa [hLN] using this
      have hUleR : ((L + (k - 1) : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hUle
      have hMle : (M : ℝ) ≤ 2 * x := by
        rw [hMdef]; exact Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * x)
      linarith
  have hU_leT : ∀ k ∈ Finset.range (N + 1), U k ≤ T * Lx ^ d := by
    intro k hk
    dsimp [U]
    by_cases hk0 : k = 0
    · simp [hk0]; rw [hLxdef]; exact hxT
    · simp only [hk0, if_false]
      have hklt : k < N + 1 := Finset.mem_range.mp hk
      have hk_le : k ≤ N := by omega
      have hUle : ((L + (k - 1) : ℕ) : ℝ) ≤ 2 * x := by
        have hUle_nat : L + (k - 1) ≤ M := by
          have : L + (k - 1) ≤ L + N := by omega
          simpa [hLN] using this
        have hMle : (M : ℝ) ≤ 2 * x := by
          rw [hMdef]; exact Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * x)
        exact (by exact_mod_cast hUle_nat : ((L + (k - 1) : ℕ) : ℝ) ≤ (M : ℝ)).trans hMle
      rw [hLxdef] at hxT
      linarith
  have hU_integral_bound : ∀ k ∈ Finset.range (N + 1), ∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 ≤ (10 * C9 + 384) * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d) := by
    intro k hk
    have hU3 := hU_ge3 k hk
    have hU2X := hU_2leX k hk
    have hUT := hU_leT k hk
    have hlogX' : 1 ≤ Real.log X := hlogX
    have hUT' : U k ≤ T * Real.log X ^ d := by rwa [hLxdef] at hUT
    have := partialSum_integral_bound_pS9 hB9 hC9 hL9 q (U k) T X d
      hq1 hU3 hT hX2 hU2X hTX hqX hqT hd hUT' hlogX'
    simpa [hLxdef] using this
  have hPSx_integral_bound :
      ∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4 ≤ (10 * C9 + 384) * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d) := by
    have hxT' : x ≤ T * Real.log X ^ d := by
      have h := hxT
      rw [hLxdef] at h
      linarith
    have h := partialSum_integral_bound_pS9 hB9 hC9 hL9 q x T X d
      hq1 hx hT hX2 (by linarith) hTX hqX hqT hd hxT' hlogX
    simpa [hLxdef] using h
  have hpoint (t : ℝ) (χ : DirichletCharacter ℂ q) :
      ‖fj 1 x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 ≤ 8 * (2 * Lx) ^ 3 * ∑ k ∈ Finset.range (N + 1), W k * (‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4) := by
    have hid := fj_one_identity_pS9 x (by linarith) χ t
    let V : ℕ → ℝ := fun k =>
      if k = 0 then
        ‖LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t‖ + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖
      else
        ‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖
    have hV_nonneg : ∀ k, 0 ≤ V k := by
      intro k; dsimp [V]; split_ifs <;> positivity
    have hfj_le : ‖fj 1 x χ (LeanLab.BHP1997.Thm4.half t)‖ ≤ ∑ k ∈ Finset.range (N + 1), W k * V k := by
      let T1 : ℂ := ((Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ) : ℝ) : ℂ) * (LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t)
      let T2 : ℂ := ∑ j ∈ Finset.range (⌊2 * x⌋₊ - ⌊x⌋₊), (((Real.log (((⌊x⌋₊ + j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) - ((Real.log (((⌊x⌋₊ + j : ℕ) : ℝ)) : ℝ) : ℂ)) * (LeanLab.BHP1997.MeanValue132.partialSum
              (((⌊x⌋₊ + j : ℕ) : ℝ)) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t)
      have htri : ‖T1 - T2‖ ≤ ‖T1‖ + ‖T2‖ := norm_sub_le _ _
      have hT1 : ‖T1‖ ≤ W 0 * V 0 := by
        dsimp [T1, W, V]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogM0]
        have h := norm_sub_le
          (LeanLab.BHP1997.MeanValue132.partialSum (2 * x) χ t)
          (LeanLab.BHP1997.MeanValue132.partialSum x χ t)
        have hsimp : (Real.log ((⌊2 * x⌋₊ : ℕ) : ℝ)) = Real.log (M : ℝ) := by rw [hMdef]
        rw [hsimp]
        exact mul_le_mul_of_nonneg_left h hlogM0
      have hT2 : ‖T2‖ ≤ ∑ j ∈ Finset.range N, W (j + 1) * V (j + 1) := by
        have hNsub : ⌊2 * x⌋₊ - ⌊x⌋₊ = N := by
          rw [hNdef, hMdef, hLdef]
        dsimp only [T2]
        rw [hNsub]
        calc ‖∑ j ∈ Finset.range N, (((Real.log (((⌊x⌋₊ + j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) - ((Real.log (((⌊x⌋₊ + j : ℕ) : ℝ)) : ℝ) : ℂ)) * (LeanLab.BHP1997.MeanValue132.partialSum (((⌊x⌋₊ + j : ℕ) : ℝ)) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t)‖
            ≤ ∑ j ∈ Finset.range N, ‖(((Real.log (((⌊x⌋₊ + j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) - ((Real.log (((⌊x⌋₊ + j : ℕ) : ℝ)) : ℝ) : ℂ)) * (LeanLab.BHP1997.MeanValue132.partialSum (((⌊x⌋₊ + j : ℕ) : ℝ)) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t)‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range N, W (j + 1) * V (j + 1) := by
              apply Finset.sum_le_sum
              intro j hj
              rw [norm_mul]
              have hcoef : ‖(((Real.log (((⌊x⌋₊ + j + 1 : ℕ) : ℝ)) : ℝ) : ℂ) - ((Real.log (((⌊x⌋₊ + j : ℕ) : ℝ)) : ℝ) : ℂ))‖ = W (j + 1) := by
                rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
                have hle : Real.log (((⌊x⌋₊ + j : ℕ) : ℝ)) ≤ Real.log (((⌊x⌋₊ + j + 1 : ℕ) : ℝ)) := by
                  apply Real.log_le_log (by exact_mod_cast (show 0 < ⌊x⌋₊ + j by omega))
                  exact_mod_cast (show ⌊x⌋₊ + j ≤ ⌊x⌋₊ + j + 1 by omega)
                rw [abs_of_nonneg (sub_nonneg.mpr hle)]
                dsimp [W]
              have hval : ‖LeanLab.BHP1997.MeanValue132.partialSum (((⌊x⌋₊ + j : ℕ) : ℝ)) χ t - LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ≤ V (j + 1) := by
                have hk : j + 1 ≠ 0 := by omega
                have hsub : j + 1 - 1 = j := by omega
                have hU : U (j + 1) = (((⌊x⌋₊ + j : ℕ)) : ℝ) := by
                  dsimp [U]
                have hVeq : V (j + 1) = ‖LeanLab.BHP1997.MeanValue132.partialSum (U (j + 1)) χ t‖ + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ := by
                  simp [V, hk]
                rw [hVeq, ← hU]
                exact norm_sub_le _ _
              rw [hcoef]
              exact mul_le_mul_of_nonneg_left hval (hW_nonneg (j + 1))
      calc ‖fj 1 x χ (LeanLab.BHP1997.Thm4.half t)‖
          = ‖T1 - T2‖ := by rw [hid]
        _ ≤ ‖T1‖ + ‖T2‖ := htri
        _ ≤ W 0 * V 0 + ∑ j ∈ Finset.range N, W (j + 1) * V (j + 1) := add_le_add hT1 hT2
        _ = ∑ k ∈ Finset.range (N + 1), W k * V k := by
            rw [Finset.sum_range_succ']
            ring
    have hholder := sum_weighted_fourth_le_pS9 (Finset.range (N + 1)) W V hW_nonneg hV_nonneg
    have hpow_le : ‖fj 1 x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 ≤ (∑ k ∈ Finset.range (N + 1), W k * V k) ^ 4 := by
      exact pow_le_pow_left₀ (norm_nonneg _) hfj_le 4
    have hV4 : ∀ k, V k ^ 4 ≤ 8 * (‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4) := by
      intro k
      dsimp [V]
      split_ifs with hk
      · have hU0 : U k = 2 * x := by rw [hk]; dsimp [U]
        rw [hU0]
        exact add_four_le_eight_pS9 (norm_nonneg _) (norm_nonneg _)
      · exact add_four_le_eight_pS9 (norm_nonneg _) (norm_nonneg _)
    calc ‖fj 1 x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4
        ≤ (∑ k ∈ Finset.range (N + 1), W k * V k) ^ 4 := hpow_le
      _ ≤ (∑ k ∈ Finset.range (N + 1), W k) ^ 3 * ∑ k ∈ Finset.range (N + 1), W k * V k ^ 4 := hholder
      _ ≤ (2 * Lx) ^ 3 * ∑ k ∈ Finset.range (N + 1), W k * V k ^ 4 := by
            have hW3 : (∑ k ∈ Finset.range (N + 1), W k) ^ 3 ≤ (2 * Lx) ^ 3 := pow_le_pow_left₀ (Finset.sum_nonneg (fun (k : ℕ) (_ : k ∈ Finset.range (N + 1)) => hW_nonneg k))
                hWsum_le 3
            have hsumVV : 0 ≤ ∑ k ∈ Finset.range (N + 1), W k * V k ^ 4 := Finset.sum_nonneg (fun k _ => mul_nonneg (hW_nonneg k) (pow_nonneg (hV_nonneg k) 4))
            exact mul_le_mul_of_nonneg_right hW3 hsumVV
      _ ≤ (2 * Lx) ^ 3 * ∑ k ∈ Finset.range (N + 1), W k * (8 * (‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum
            intro k hk
            exact mul_le_mul_of_nonneg_left (hV4 k) (hW_nonneg k)
      _ = 8 * (2 * Lx) ^ 3 * ∑ k ∈ Finset.range (N + 1), W k * (‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk; ring
  -- integrate pointwise bound
  set fullχ : Finset (DirichletCharacter ℂ q) := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1) with hfulldef
  have hpoint_sum (t : ℝ) :
      ∑ χ ∈ fullχ, ‖fj 1 x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 ≤ 8 * (2 * Lx) ^ 3 * ∑ χ ∈ fullχ, ∑ k ∈ Finset.range (N + 1), W k * (‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro χ hχ
    exact hpoint t χ
  have hcont_term (k : ℕ) :
      Continuous (fun t : ℝ => ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4) := by
    apply continuous_finsetSum
    intro χ hχ
    exact ((partialSum_continuous_pS9 (U k) q χ).norm).pow 4
  have hcont_x :
      Continuous (fun t : ℝ => ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4) := by
    apply continuous_finsetSum
    intro χ hχ
    exact ((partialSum_continuous_pS9 x q χ).norm).pow 4
  have hint_left : IntervalIntegrable (fun t : ℝ => ∑ χ ∈ fullχ, ‖fj 1 x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4)
      MeasureTheory.volume (-T) T := by
    apply Continuous.intervalIntegrable
    apply continuous_finsetSum
    intro χ hχ
    exact ((fj_continuous_pS9 1 x q χ).norm).pow 4
  have hint_right : IntervalIntegrable (fun t : ℝ => 8 * (2 * Lx) ^ 3 * ∑ χ ∈ fullχ, ∑ k ∈ Finset.range (N + 1), W k * (‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4))
      MeasureTheory.volume (-T) T := by
    apply Continuous.intervalIntegrable
    apply Continuous.mul continuous_const
    apply continuous_finsetSum
    intro χ hχ
    apply continuous_finsetSum
    intro k hk
    apply Continuous.mul continuous_const
    apply Continuous.add
    · exact (((partialSum_continuous_pS9 (U k) q χ).norm).pow 4)
    · exact (((partialSum_continuous_pS9 x q χ).norm).pow 4)
  have hint_le : ∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖fj 1 x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 ≤ ∫ t in (-T)..T, 8 * (2 * Lx) ^ 3 * ∑ χ ∈ fullχ, ∑ k ∈ Finset.range (N + 1), W k * (‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4) := by
    apply intervalIntegral.integral_mono_on (by linarith) hint_left hint_right
    intro t ht
    exact hpoint_sum t
  have hterm_cont (k : ℕ) (χ : DirichletCharacter ℂ q) :
      Continuous (fun t : ℝ => ‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4) := by
    apply Continuous.add
    · exact (((partialSum_continuous_pS9 (U k) q χ).norm).pow 4)
    · exact (((partialSum_continuous_pS9 x q χ).norm).pow 4)
  have hrewrite_integral :
      ∫ t in (-T)..T, 8 * (2 * Lx) ^ 3 * ∑ χ ∈ fullχ, ∑ k ∈ Finset.range (N + 1), W k * (‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4) = 8 * (2 * Lx) ^ 3 * ∑ k ∈ Finset.range (N + 1), W k * ((∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4) + (∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hinside : ∀ t : ℝ, (∑ χ ∈ fullχ, ∑ k ∈ Finset.range (N + 1), W k * (‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) = ∑ k ∈ Finset.range (N + 1), W k * (∑ χ ∈ fullχ, (‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) := by
      intro t
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mul_sum]
    simp_rw [hinside]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hA : IntervalIntegrable (fun t : ℝ => ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4) MeasureTheory.volume (-T) T := by
        apply Continuous.intervalIntegrable
        apply continuous_finsetSum
        intro χ hχ
        exact ((partialSum_continuous_pS9 (U k) q χ).norm).pow 4
      have hB : IntervalIntegrable (fun t : ℝ => ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4) MeasureTheory.volume (-T) T := by
        apply Continuous.intervalIntegrable
        apply continuous_finsetSum
        intro χ hχ
        exact ((partialSum_continuous_pS9 x q χ).norm).pow 4
      rw [← intervalIntegral.integral_add hA hB]
      congr 1
      funext t
      rw [Finset.sum_add_distrib]
    · intro k hk
      apply Continuous.intervalIntegrable
      apply Continuous.mul continuous_const
      apply continuous_finsetSum
      intro χ hχ
      exact hterm_cont k χ
  have hbound_sum :
      ∑ k ∈ Finset.range (N + 1), W k * ((∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4) + (∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) ≤ 4 * Lx * ((10 * C9 + 384) * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d)) := by
    set Cq : ℝ := (10 * C9 + 384) * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d) with hCqdef
    have hCq0 : 0 ≤ Cq := by rw [hCqdef]; positivity
    have hinner : ∀ k ∈ Finset.range (N + 1), ((∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4) + (∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) ≤ 2 * Cq := by
      intro k hk
      have h1 := hU_integral_bound k hk
      have h2 := hPSx_integral_bound
      have h1' : ∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 ≤ (10 * C9 + 384) * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d) := by
        simpa [hfulldef] using h1
      have h2' : ∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4 ≤ (10 * C9 + 384) * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d) := by
        simpa [hfulldef] using h2
      linarith
    calc ∑ k ∈ Finset.range (N + 1), W k * ((∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4) + (∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4))
        ≤ ∑ k ∈ Finset.range (N + 1), W k * (2 * Cq) := by
            apply Finset.sum_le_sum
            intro k hk
            exact mul_le_mul_of_nonneg_left (hinner k hk) (hW_nonneg k)
      _ = 2 * Cq * ∑ k ∈ Finset.range (N + 1), W k := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk; ring
      _ ≤ 2 * Cq * (2 * Lx) := by
            apply mul_le_mul_of_nonneg_left hWsum_le
            positivity
      _ = 4 * Lx * Cq := by ring
  calc ∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖fj 1 x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4
      ≤ ∫ t in (-T)..T, 8 * (2 * Lx) ^ 3 * ∑ χ ∈ fullχ, ∑ k ∈ Finset.range (N + 1), W k * (‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4 + ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4) := hint_le
    _ = 8 * (2 * Lx) ^ 3 * ∑ k ∈ Finset.range (N + 1), W k * ((∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum (U k) χ t‖ ^ 4) + (∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.MeanValue132.partialSum x χ t‖ ^ 4)) := hrewrite_integral
    _ ≤ 8 * (2 * Lx) ^ 3 * (4 * Lx * ((10 * C9 + 384) * (q : ℝ) * T * Lx ^ (B9 + 4 + 2 * d))) := by
        apply mul_le_mul_of_nonneg_left hbound_sum
        positivity
    _ = 256 * (10 * C9 + 384) * (q : ℝ) * T * (Lx ^ 4 * Lx ^ (B9 + 4 + 2 * d)) := by ring
    _ = 256 * (10 * C9 + 384) * (q : ℝ) * T * Lx ^ (B9 + 8 + 2 * d) := by
        have hLxpos : 0 < Lx := by linarith
        rw [← Real.rpow_natCast Lx 4, ← Real.rpow_add hLxpos]
        congr 2
        ring
    _ = 256 * (10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 8 + 2 * d) := by
        rw [hLxdef]
private theorem cpow_neg_half_eq_exp_pS9 (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t)) = Complex.exp (-(Real.log (n : ℝ) / 2 : ℝ)) * Complex.exp (-(((Real.log (n : ℝ) * t : ℝ) : ℂ)) * Complex.I) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    have := Complex.ofReal_log (x := (n : ℝ)) (by positivity)
    simpa using this
  rw [Complex.cpow_def_of_ne_zero hn0, hlog]
  have hexp : (((Real.log (n : ℝ) : ℝ) : ℂ) * -(1 / 2 + (t : ℂ) * Complex.I))
      = ((-(Real.log (n : ℝ) / 2) : ℝ) : ℂ) + (-(((Real.log (n : ℝ) * t : ℝ) : ℂ)) * Complex.I) := by
    push_cast
    ring
  unfold LeanLab.BHP1997.Thm4.half
  rw [hexp, Complex.exp_add]
  simp only [Complex.ofReal_neg]
private theorem card_pairs_mul_eq_le_divisors_pS9 (D : Finset ℕ) (m : ℕ)
    (hDpos : ∀ n ∈ D, 0 < n) (hm : 0 < m) :
    ((D ×ˢ  D).filter (fun p : ℕ × ℕ => p.1 * p.2 = m)).card ≤ m.divisors.card := by
  classical
  let P := (D ×ˢ  D).filter (fun p : ℕ × ℕ => p.1 * p.2 = m)
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1) (P : Set (ℕ × ℕ)) := by
    intro a ha b hb hEq
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ha hb
    have ha1 : 0 < a.1 := hDpos a.1 ha.1.1
    have h1 : a.1 * a.2 = m := ha.2
    have h2 : b.1 * b.2 = m := hb.2
    have hb1eq : b.1 = a.1 := hEq.symm
    have hmul : a.1 * a.2 = a.1 * b.2 := by
      rw [h1, ← h2, hb1eq]
    have h2eq : a.2 = b.2 := Nat.mul_left_cancel ha1 hmul
    exact Prod.ext hEq h2eq
  have hcard := Finset.card_image_of_injOn (s := P) (f := fun p : ℕ × ℕ => p.1) hinj
  have himg_sub : P.image (fun p : ℕ × ℕ => p.1) ⊆ m.divisors := by
    intro d hd
    dsimp [P] at hd
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hd
    rcases hd with ⟨p, hp, rfl⟩
    obtain ⟨⟨h1, h2⟩, hprod⟩ := hp
    have hp1pos : 0 < p.1 := hDpos p.1 h1
    exact Nat.mem_divisors.mpr ⟨⟨p.2, hprod.symm⟩, hm.ne'⟩
  calc P.card = (P.image (fun p : ℕ × ℕ => p.1)).card := hcard.symm
    _ ≤ m.divisors.card := Finset.card_le_card himg_sub
private theorem fj_mobius_sq_eq_poly_pS9 {q : ℕ} [NeZero q] (jj : ℕ) (hjj : 11 ≤ jj)
    (x : ℝ) (hx : 0 ≤ x) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (fj jj x χ (LeanLab.BHP1997.Thm4.half t)) ^ 2 = LeanLab.BHP1997.Gallagher605.characterPolynomial χ
        (fun m : ℕ => (∑ n1 ∈ dyad x, ∑ n2 ∈ dyad x,
            if n1 * n2 = m then
              (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ)
            else 0) * Complex.exp (-(Real.log (m : ℝ) / 2 : ℝ)))
        (⌊2 * x⌋₊ * ⌊2 * x⌋₊) t := by
  classical
  set D : Finset ℕ := dyad x with hDdef
  set M : ℕ := ⌊2 * x⌋₊ with hMdef
  have hDpos : ∀ n ∈ D, 0 < n := by
    intro n hn
    simp only [D, dyad, Finset.mem_filter, Finset.mem_Icc] at hn
    omega
  have hDle : ∀ n ∈ D, n ≤ M := by
    intro n hn
    simp only [D, dyad, M, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact hn.1.2
  have hDmem : ∀ n ∈ D, 1 ≤ n := fun n hn => by
    have := hDpos n hn; omega
  let c : ℕ → ℂ := fun m => ∑ n1 ∈ D, ∑ n2 ∈ D,
    if n1 * n2 = m then
      (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ)
    else 0
  let a : ℕ → ℂ := fun m => c m * Complex.exp (-(Real.log (m : ℝ) / 2 : ℝ))
  have haj : ∀ n ∈ D, aj jj n = (ArithmeticFunction.moebius n : ℂ) := by
    intro n hn
    unfold aj
    have h1 : jj ≠ 1 := by omega
    have h2 : ¬ jj ≤ 10 := by omega
    simp [h1, h2]
  have hpair_set : ∀ n1 ∈ D, ∀ n2 ∈ D, n1 * n2 ∈ Finset.Icc 1 (M * M) := by
    intro n1 hn1 n2 hn2
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (hDpos n1 hn1) (hDpos n2 hn2), Nat.mul_le_mul (hDle n1 hn1) (hDle n2 hn2)⟩
  -- LHS as double sum
  have hLHS : (fj jj x χ (LeanLab.BHP1997.Thm4.half t)) ^ 2 = ∑ n1 ∈ D, ∑ n2 ∈ D, (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ) * χ (((n1 * n2 : ℕ)) : ZMod q) * ((n1 : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t)) * (n2 : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t))) := by
    rw [sq]
    unfold fj
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro n1 hn1
    apply Finset.sum_congr rfl
    intro n2 hn2
    rw [haj n1 hn1, haj n2 hn2]
    have hχ : χ n1 * χ n2 = χ (((n1 * n2 : ℕ)) : ZMod q) := by
      have h1 : χ n1 = χ (n1 : ZMod q) := rfl
      have h2 : χ n2 = χ (n2 : ZMod q) := rfl
      have h3 : χ (((n1 * n2 : ℕ)) : ZMod q) = χ ((n1 : ZMod q) * (n2 : ZMod q)) := by
        congr 1
        push_cast
        rfl
      rw [h3, map_mul]
    rw [← hχ]
    ring
  -- RHS as double sum
  have hRHS_expanded : LeanLab.BHP1997.Gallagher605.characterPolynomial χ a (M * M) t = ∑ m ∈ Finset.Icc 1 (M * M), c m * (Complex.exp (-(Real.log (m : ℝ) / 2 : ℝ)) * (χ (m : ZMod q) * Complex.exp (-(((Real.log (m : ℝ) * t : ℝ) : ℂ)) * Complex.I))) := by
    unfold LeanLab.BHP1997.Gallagher605.characterPolynomial
    apply Finset.sum_congr rfl
    intro m hm
    dsimp [a]
    ring
  rw [hLHS, hRHS_expanded]
  -- swap sums and collapse the if
  have hcollapse : ∀ n1 ∈ D, ∀ n2 ∈ D, ∑ m ∈ Finset.Icc 1 (M * M), (if n1 * n2 = m then
          (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ)
        else 0) * (Complex.exp (-(Real.log (m : ℝ) / 2 : ℝ)) * (χ (m : ZMod q) * Complex.exp (-(((Real.log (m : ℝ) * t : ℝ) : ℂ)) * Complex.I))) = (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ) * (Complex.exp (-(Real.log (((n1 * n2 : ℕ) : ℝ)) / 2 : ℝ)) * (χ (((n1 * n2 : ℕ)) : ZMod q) * Complex.exp (-(((Real.log (((n1 * n2 : ℕ) : ℝ)) * t : ℝ) : ℂ)) * Complex.I))) := by
    intro n1 hn1 n2 hn2
    have hmem := hpair_set n1 hn1 n2 hn2
    have h := Finset.sum_ite_eq_of_mem (Finset.Icc 1 (M * M))
      (n1 * n2) (fun m : ℕ => (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ) * (Complex.exp (-(Real.log (m : ℝ) / 2 : ℝ)) * (χ (m : ZMod q) * Complex.exp (-(((Real.log (m : ℝ) * t : ℝ) : ℂ)) * Complex.I)))) hmem
    -- rewrite the summand in h to match
    rw [← h]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hEq : n1 * n2 = m
    · simp [hEq]
    · simp [hEq]
  have hswap :
      (∑ m ∈ Finset.Icc 1 (M * M), c m * (Complex.exp (-(Real.log (m : ℝ) / 2 : ℝ)) * (χ (m : ZMod q) * Complex.exp (-(((Real.log (m : ℝ) * t : ℝ) : ℂ)) * Complex.I)))) = ∑ m ∈ Finset.Icc 1 (M * M), ∑ n1 ∈ D, ∑ n2 ∈ D, (if n1 * n2 = m then
            (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ)
          else 0) * (Complex.exp (-(Real.log (m : ℝ) / 2 : ℝ)) * (χ (m : ZMod q) * Complex.exp (-(((Real.log (m : ℝ) * t : ℝ) : ℂ)) * Complex.I))) := by
    apply Finset.sum_congr rfl
    intro m hm
    dsimp [c]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n1 hn1
    rw [Finset.sum_mul]
  rw [hswap]
  have hswap2 :
      (∑ m ∈ Finset.Icc 1 (M * M), ∑ n1 ∈ D, ∑ n2 ∈ D, (if n1 * n2 = m then
            (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ)
          else 0) * (Complex.exp (-(Real.log (m : ℝ) / 2 : ℝ)) * (χ (m : ZMod q) * Complex.exp (-(((Real.log (m : ℝ) * t : ℝ) : ℂ)) * Complex.I)))) = ∑ n1 ∈ D, ∑ n2 ∈ D, ∑ m ∈ Finset.Icc 1 (M * M), (if n1 * n2 = m then
          (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ)
        else 0) * (Complex.exp (-(Real.log (m : ℝ) / 2 : ℝ)) * (χ (m : ZMod q) * Complex.exp (-(((Real.log (m : ℝ) * t : ℝ) : ℂ)) * Complex.I))) := by
    -- rearrange three sums
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n1 hn1
    rw [Finset.sum_comm]
  rw [hswap2]
  apply Finset.sum_congr rfl
  intro n1 hn1
  apply Finset.sum_congr rfl
  intro n2 hn2
  rw [hcollapse n1 hn1 n2 hn2]
  -- now term equality
  rw [cpow_neg_half_eq_exp_pS9 n1 (hDmem n1 hn1) t, cpow_neg_half_eq_exp_pS9 n2 (hDmem n2 hn2) t]
  have hn1pos : (0 : ℝ) < n1 := by exact_mod_cast hDpos n1 hn1
  have hn2pos : (0 : ℝ) < n2 := by exact_mod_cast hDpos n2 hn2
  have hlogprod : Real.log (((n1 * n2 : ℕ) : ℝ)) = Real.log (n1 : ℝ) + Real.log (n2 : ℝ) := by
    push_cast
    exact Real.log_mul (ne_of_gt hn1pos) (ne_of_gt hn2pos)
  have hexpsplit : (((Real.log (((n1 * n2 : ℕ) : ℝ)) * t : ℝ) : ℂ) * Complex.I)
      = ((Real.log (n1 : ℝ) * t : ℝ) : ℂ) * Complex.I + ((Real.log (n2 : ℝ) * t : ℝ) : ℂ) * Complex.I := by
    rw [hlogprod]
    push_cast
    ring
  have hexp1 : Complex.exp (-(((Real.log (n1 : ℝ) * t : ℝ) : ℂ)) * Complex.I) * Complex.exp (-(((Real.log (n2 : ℝ) * t : ℝ) : ℂ)) * Complex.I) = Complex.exp (-(((Real.log (((n1 * n2 : ℕ) : ℝ)) * t : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add, hexpsplit]
    congr 1
    ring
  have hexp2 : Complex.exp (-(Real.log (n1 : ℝ) / 2 : ℝ)) * Complex.exp (-(Real.log (n2 : ℝ) / 2 : ℝ)) = Complex.exp (-(Real.log (((n1 * n2 : ℕ) : ℝ)) / 2 : ℝ)) := by
    rw [← Complex.exp_add, hlogprod]
    congr 1
    push_cast
    ring
  set E1 : ℂ := Complex.exp (-(Real.log (n1 : ℝ) / 2 : ℝ))
  set E2 : ℂ := Complex.exp (-(Real.log (n2 : ℝ) / 2 : ℝ))
  set P1 : ℂ := Complex.exp (-(((Real.log (n1 : ℝ) * t : ℝ) : ℂ)) * Complex.I)
  set P2 : ℂ := Complex.exp (-(((Real.log (n2 : ℝ) * t : ℝ) : ℂ)) * Complex.I)
  have hE : E1 * E2 = Complex.exp (-(Real.log (((n1 * n2 : ℕ) : ℝ)) / 2 : ℝ)) := hexp2
  have hP : P1 * P2 = Complex.exp (-(((Real.log (((n1 * n2 : ℕ) : ℝ)) * t : ℝ) : ℂ) * Complex.I)) := hexp1
  calc (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ) * χ (((n1 * n2 : ℕ)) : ZMod q) * ((E1 * P1) * (E2 * P2))
      = (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ) * (E1 * E2) * (χ (((n1 * n2 : ℕ)) : ZMod q) * (P1 * P2)) := by ring
    _ = (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ) * Complex.exp (-(Real.log (((n1 * n2 : ℕ) : ℝ)) / 2 : ℝ)) * (χ (((n1 * n2 : ℕ)) : ZMod q) * Complex.exp (-(((Real.log (((n1 * n2 : ℕ) : ℝ)) * t : ℝ) : ℂ) * Complex.I))) := by rw [hE, hP]
    _ = _ := by ring
private theorem characterPolynomial_continuous_pS9 (q : ℕ) (χ : DirichletCharacter ℂ q)
    (a : ℕ → ℂ) (M : ℕ) :
    Continuous (fun t : ℝ => LeanLab.BHP1997.Gallagher605.characterPolynomial χ a M t) := by
  unfold LeanLab.BHP1997.Gallagher605.characterPolynomial
  apply continuous_finsetSum
  intro n hn
  have hlin : Continuous (fun t : ℝ => -((Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    fun_prop
  exact continuous_const.mul (Complex.continuous_exp.comp hlin)
private theorem norm_c_le_divisors_pS9 {q : ℕ} [NeZero q] (x : ℝ) (hx : 0 ≤ x)
    (m : ℕ) (hm : 0 < m) :
    ‖∑ n1 ∈ dyad x, ∑ n2 ∈ dyad x,
        if n1 * n2 = m then
          (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ)
        else 0‖ ≤ (m.divisors.card : ℝ) := by
  classical
  let D : Finset ℕ := dyad x
  have hDpos : ∀ n ∈ D, 0 < n := by
    intro n hn
    simp only [D, dyad, Finset.mem_filter, Finset.mem_Icc] at hn
    omega
  let P : Finset (ℕ × ℕ) := (D ×ˢ  D).filter (fun p : ℕ × ℕ => p.1 * p.2 = m)
  have hsum_eq : (∑ n1 ∈ D, ∑ n2 ∈ D,
      if n1 * n2 = m then
        (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ)
      else 0) = ∑ p ∈ P, (ArithmeticFunction.moebius p.1 : ℂ) * (ArithmeticFunction.moebius p.2 : ℂ) := by
    dsimp [P]
    rw [Finset.sum_filter, Finset.sum_product]
  rw [hsum_eq]
  calc ‖∑ p ∈ P, (ArithmeticFunction.moebius p.1 : ℂ) * (ArithmeticFunction.moebius p.2 : ℂ)‖
      ≤ ∑ p ∈ P, ‖(ArithmeticFunction.moebius p.1 : ℂ) * (ArithmeticFunction.moebius p.2 : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ P, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [norm_mul]
        have h1 : ‖(ArithmeticFunction.moebius p.1 : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := p.1)
        have h2 : ‖(ArithmeticFunction.moebius p.2 : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := p.2)
        exact mul_le_one₀ h1 (norm_nonneg _) h2
    _ = (P.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (m.divisors.card : ℝ) := by
        exact_mod_cast card_pairs_mul_eq_le_divisors_pS9 D m hDpos hm
private theorem fj_mobius_integral_bound_pS9 (q : ℕ) [NeZero q]
    (jj : ℕ) (hjj : 11 ≤ jj) (x T N : ℝ)
    (hq1 : 1 ≤ q) (hx05 : 1 / 2 ≤ x) (hxN : x ≤ N ^ (1 / 10 : ℝ))
    (hN3 : 3 ≤ N) (hT2 : 2 ≤ T) (hN15 : N ^ (1 / 5 : ℝ) ≤ (q : ℝ) * T) :
    ∫ t in (-T)..T, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj jj x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 ≤ 3000 * Real.pi ^ 3 * (q : ℝ) * T * Real.log N ^ 8 := by
  classical
  set L : ℝ := Real.log N with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef]
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 ≤ L := by linarith
  set M : ℕ := ⌊2 * x⌋₊ with hMdef
  set M2 : ℕ := M * M with hM2def
  have hM_le : (M : ℝ) ≤ 2 * N ^ (1 / 10 : ℝ) := by
    rw [hMdef]
    have h1 : (M : ℝ) ≤ 2 * x := by
      rw [hMdef]
      exact Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * x)
    linarith
  have hM2_le : (M2 : ℝ) ≤ 4 * N ^ (1 / 5 : ℝ) := by
    rw [hM2def]
    push_cast
    have hsq : (M : ℝ) * (M : ℝ) ≤ (2 * N ^ (1 / 10 : ℝ)) * (2 * N ^ (1 / 10 : ℝ)) := by
      exact mul_le_mul hM_le hM_le (by positivity) (by positivity)
    calc (M : ℝ) * (M : ℝ) ≤ (2 * N ^ (1 / 10 : ℝ)) * (2 * N ^ (1 / 10 : ℝ)) := hsq
      _ = 4 * ((N ^ (1 / 10 : ℝ)) * (N ^ (1 / 10 : ℝ))) := by ring
      _ = 4 * (N ^ (1 / 10 : ℝ)) ^ 2 := by ring
      _ = 4 * N ^ (1 / 5 : ℝ) := by
            congr 1
            rw [← Real.rpow_natCast (N ^ (1 / 10 : ℝ)) 2, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ N)]
            norm_num
  have hM2_pos : 0 < M2 := by
    have hM1 : 1 ≤ M := by
      rw [hMdef]
      apply Nat.le_floor
      have h2 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hx05
      simpa [mul_comm] using h2
    have hMpos' : 0 < M := by omega
    rw [hM2def]
    exact Nat.mul_pos hMpos' hMpos'
  have hlogM2_le : Real.log (M2 : ℝ) ≤ 3 * L := by
    rw [hLdef]
    have hlogbound : Real.log (M2 : ℝ) ≤ Real.log (4 * N ^ (1 / 5 : ℝ)) := Real.log_le_log (by exact_mod_cast hM2_pos) hM2_le
    have h4N : 4 * N ^ (1 / 5 : ℝ) ≤ N ^ (3 : ℝ) := by
      have hpowle : N ^ (1 / 5 : ℝ) ≤ N := by
        have h := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ N)
          (by norm_num : (1 / 5 : ℝ) ≤ 1)
        simpa using h
      have h4le : (4 : ℝ) ≤ N * N := by nlinarith
      have h4Nle : 4 * N ^ (1 / 5 : ℝ) ≤ 4 * N := by
        exact mul_le_mul_of_nonneg_left hpowle (by norm_num)
      have h4N2 : 4 * N ≤ N * N * N := by nlinarith
      have hcube : N * N * N = N ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      calc 4 * N ^ (1 / 5 : ℝ) ≤ 4 * N := h4Nle
        _ ≤ N * N * N := h4N2
        _ = N ^ (3 : ℝ) := hcube
    have hlogineq : Real.log (4 * N ^ (1 / 5 : ℝ)) ≤ Real.log (N ^ (3 : ℝ)) := Real.log_le_log (by positivity) h4N
    have hlogN3 : Real.log (N ^ (3 : ℝ)) = 3 * Real.log N := by
      rw [Real.log_rpow (by linarith)]
    linarith
  let D : Finset ℕ := dyad x
  let c : ℕ → ℂ := fun m => ∑ n1 ∈ D, ∑ n2 ∈ D,
    if n1 * n2 = m then
      (ArithmeticFunction.moebius n1 : ℂ) * (ArithmeticFunction.moebius n2 : ℂ)
    else 0
  let a : ℕ → ℂ := fun m => c m * Complex.exp (-(Real.log (m : ℝ) / 2 : ℝ))
  have hnorm_fj : ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), ‖fj jj x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 = ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ a M2 t‖ ^ 2 := by
    intro χ t
    have hid := fj_mobius_sq_eq_poly_pS9 jj hjj x (by linarith) χ t
    have h1 := congrArg (fun z : ℂ => ‖z‖ ^ 2) hid
    rw [norm_pow] at h1
    have hM2eq : (⌊2 * x⌋₊ * ⌊2 * x⌋₊) = M2 := by rw [hM2def, hMdef]
    rw [hM2eq] at h1
    rw [show ‖fj jj x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4
        = (‖fj jj x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 2) ^ 2 from by ring]
    simpa [D, c, a] using h1
  set fullχ : Finset (DirichletCharacter ℂ q) := (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1) with hfulldef
  have hsum_le : ∀ t : ℝ, (∑ χ ∈ fullχ, ‖fj jj x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4) ≤ ∑ χ : DirichletCharacter ℂ q, ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ a M2 t‖ ^ 2 := by
    intro t
    calc ∑ χ ∈ fullχ, ‖fj jj x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4
        = ∑ χ ∈ fullχ, ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ a M2 t‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro χ hχ
            exact hnorm_fj χ t
      _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ a M2 t‖ ^ 2 := by
            rw [hfulldef, Finset.sum_filter]
            apply Finset.sum_le_sum
            intro χ hχ
            split_ifs with h
            · exact le_rfl
            · positivity
  have hcont_fj (χ : DirichletCharacter ℂ q) :
      Continuous (fun t : ℝ => ‖fj jj x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4) := by
    exact ((fj_continuous_pS9 jj x q χ).norm).pow 4
  have hcont_poly (χ : DirichletCharacter ℂ q) :
      Continuous (fun t : ℝ => ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ a M2 t‖ ^ 2) := by
    exact ((characterPolynomial_continuous_pS9 q χ a M2).norm).pow 2
  have hint_le : ∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖fj jj x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 ≤ ∫ t in (-T)..T, ∑ χ : DirichletCharacter ℂ q, ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ a M2 t‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · apply Continuous.intervalIntegrable
      apply continuous_finsetSum
      intro χ hχ
      exact hcont_fj χ
    · apply Continuous.intervalIntegrable
      apply continuous_finsetSum
      intro χ hχ
      exact hcont_poly χ
    · intro t ht
      exact hsum_le t
  have hswap_int : ∫ t in (-T)..T, ∑ χ : DirichletCharacter ℂ q, ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ a M2 t‖ ^ 2 = ∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T, ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ a M2 t‖ ^ 2 := by
    rw [intervalIntegral.integral_finsetSum]
    intro χ hχ
    exact (hcont_poly χ).intervalIntegrable _ _
  have hyb := LeanLab.BHP1997.Decomp513a.fixed_modulus_hybrid_mean_value q M2 a
    (by linarith : (1 : ℝ) ≤ T)
  have hcoef (n : ℕ) (hn : n ∈ Finset.Icc 1 M2) :
      ‖a n‖ ^ 2 ≤ ((n.divisors.card : ℝ) ^ 2) / (n : ℝ) := by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnpos : 0 < n := by omega
    dsimp only [a]
    rw [norm_mul, mul_pow]
    have hexpnorm : ‖Complex.exp (-(Real.log (n : ℝ) / 2 : ℝ))‖ = Real.exp (-(Real.log (n : ℝ) / 2)) := by
      simpa using Complex.norm_exp_ofReal (-(Real.log (n : ℝ) / 2))
    rw [hexpnorm, exp_neg_half_log_eq_inv_sqrt_pS9 hn1]
    have hc := norm_c_le_divisors_pS9 (q := q) x (by linarith) n hnpos
    have hc2 : ‖c n‖ ^ 2 ≤ (n.divisors.card : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
    have hinv : (1 / Real.sqrt (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    rw [hinv]
    calc ‖c n‖ ^ 2 * (1 / (n : ℝ))
        ≤ (n.divisors.card : ℝ) ^ 2 * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_right hc2 (by positivity)
      _ = (n.divisors.card : ℝ) ^ 2 / (n : ℝ) := by ring
  have hrhs_bound :
      (2 * Real.pi ^ 3) * ∑ n ∈ Finset.Icc 1 M2, ((q : ℝ) * T + (n : ℝ)) * ‖a n‖ ^ 2 ≤ 3000 * Real.pi ^ 3 * (q : ℝ) * T * L ^ 8 := by
    have hstep : ∑ n ∈ Finset.Icc 1 M2, ((q : ℝ) * T + (n : ℝ)) * ‖a n‖ ^ 2 ≤ (q : ℝ) * T * (256 * L ^ 4) + (4 * (q : ℝ) * T) * (256 * L ^ 4) := by
      calc ∑ n ∈ Finset.Icc 1 M2, ((q : ℝ) * T + (n : ℝ)) * ‖a n‖ ^ 2
          ≤ ∑ n ∈ Finset.Icc 1 M2, ((q : ℝ) * T + (n : ℝ)) * (((n.divisors.card : ℝ) ^ 2) / (n : ℝ)) := by
              apply Finset.sum_le_sum
              intro n hn
              exact mul_le_mul_of_nonneg_left (hcoef n hn) (by positivity)
        _ = (q : ℝ) * T * (LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment 2 M2) + ∑ n ∈ Finset.Icc 1 M2, ((n.divisors.card : ℝ) ^ 2) := by
              unfold LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment
              have hsplit : ∀ n ∈ Finset.Icc 1 M2, ((q : ℝ) * T + (n : ℝ)) * (((n.divisors.card : ℝ) ^ 2) / (n : ℝ)) = (q : ℝ) * T * (((n.divisors.card : ℝ) ^ 2) / (n : ℝ)) + ((n.divisors.card : ℝ) ^ 2) := by
                intro n hn
                have hnpos : (0 : ℝ) < n := by
                  exact_mod_cast (show 0 < n by
                    have := (Finset.mem_Icc.mp hn).1; omega)
                field_simp
              rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (q : ℝ) * T * (256 * L ^ 4) + (4 * (q : ℝ) * T) * (256 * L ^ 4) := by
              have hH := LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment_le 2 M2
              have hHle : LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment 2 M2 ≤ 256 * L ^ 4 := by
                have hbase : 1 + Real.log (M2 : ℝ) ≤ 4 * L := by linarith
                have hbase0 : 0 ≤ 1 + Real.log (M2 : ℝ) := by positivity
                calc LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment 2 M2
                    ≤ (1 + Real.log (M2 : ℝ)) ^ (2 ^ 2) := hH
                  _ = (1 + Real.log (M2 : ℝ)) ^ 4 := by norm_num
                  _ ≤ (4 * L) ^ 4 := pow_le_pow_left₀ hbase0 hbase 4
                  _ = 256 * L ^ 4 := by ring
              have hsum_tau : ∑ n ∈ Finset.Icc 1 M2, ((n.divisors.card : ℝ) ^ 2) ≤ (M2 : ℝ) * LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment 2 M2 := by
                unfold LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment
                rw [Finset.mul_sum]
                apply Finset.sum_le_sum
                intro n hn
                have hnpos : (0 : ℝ) < n := by
                  exact_mod_cast (show 0 < n by
                    have := (Finset.mem_Icc.mp hn).1; omega)
                have hnle : (n : ℝ) ≤ (M2 : ℝ) := by
                  exact_mod_cast (Finset.mem_Icc.mp hn).2
                calc ((n.divisors.card : ℝ) ^ 2)
                    = (n : ℝ) * (((n.divisors.card : ℝ) ^ 2) / (n : ℝ)) := by
                      field_simp
                  _ ≤ (M2 : ℝ) * (((n.divisors.card : ℝ) ^ 2) / (n : ℝ)) := by
                      exact mul_le_mul_of_nonneg_right hnle (by positivity)
              have hM2le_qT : (M2 : ℝ) ≤ 4 * ((q : ℝ) * T) := by
                have := mul_le_mul_of_nonneg_right hM2_le (by norm_num : (0 : ℝ) ≤ 4)
                have hqT := hN15
                nlinarith
              have hsum_tau_le : ∑ n ∈ Finset.Icc 1 M2, ((n.divisors.card : ℝ) ^ 2) ≤ 4 * ((q : ℝ) * T) * (256 * L ^ 4) := by
                calc _ ≤ (M2 : ℝ) * LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment 2 M2 := hsum_tau
                  _ ≤ (4 * ((q : ℝ) * T)) * (256 * L ^ 4) := by
                      apply mul_le_mul hM2le_qT hHle (LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment_nonneg 2 M2) (by positivity)
              have hqT0 : 0 ≤ (q : ℝ) * T := by positivity
              nlinarith
    calc (2 * Real.pi ^ 3) * ∑ n ∈ Finset.Icc 1 M2, ((q : ℝ) * T + (n : ℝ)) * ‖a n‖ ^ 2
        ≤ (2 * Real.pi ^ 3) * ((q : ℝ) * T * (256 * L ^ 4) + (4 * (q : ℝ) * T) * (256 * L ^ 4)) := by
            apply mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 2560 * Real.pi ^ 3 * (q : ℝ) * T * L ^ 4 := by ring
      _ ≤ 3000 * Real.pi ^ 3 * (q : ℝ) * T * L ^ 8 := by
            have hL4 : L ^ 4 ≤ L ^ 8 := pow_le_pow_right₀ hL1 (by norm_num)
            have hqT0 : 0 ≤ (q : ℝ) * T := by positivity
            have hbase : 0 ≤ (q : ℝ) * T * L ^ 4 := by positivity
            have hcoefpi : (2560 : ℝ) * Real.pi ^ 3 ≤ 3000 * Real.pi ^ 3 := by
              have : (0 : ℝ) < Real.pi ^ 3 := by positivity
              nlinarith
            calc 2560 * Real.pi ^ 3 * (q : ℝ) * T * L ^ 4
                = ((2560 : ℝ) * Real.pi ^ 3) * ((q : ℝ) * T * L ^ 4) := by ring
              _ ≤ (3000 * Real.pi ^ 3) * ((q : ℝ) * T * L ^ 8) := by
                  apply mul_le_mul hcoefpi _ hbase (by positivity)
                  exact mul_le_mul_of_nonneg_left hL4 hqT0
              _ = 3000 * Real.pi ^ 3 * (q : ℝ) * T * L ^ 8 := by ring
  calc ∫ t in (-T)..T, ∑ χ ∈ fullχ, ‖fj jj x χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4
      ≤ ∫ t in (-T)..T, ∑ χ : DirichletCharacter ℂ q, ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ a M2 t‖ ^ 2 := hint_le
    _ = ∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T, ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ a M2 t‖ ^ 2 := hswap_int
    _ ≤ (2 * Real.pi ^ 3) * ∑ n ∈ Finset.Icc 1 M2, ((q : ℝ) * T + (n : ℝ)) * ‖a n‖ ^ 2 := hyb
    _ ≤ 3000 * Real.pi ^ 3 * (q : ℝ) * T * L ^ 8 := hrhs_bound
    _ = 3000 * Real.pi ^ 3 * (q : ℝ) * T * Real.log N ^ 8 := by rw [hLdef]
private theorem logpow_le_rpow_pS9 (E δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℝ, 3 ≤ N₀ ∧ ∀ x : ℝ, N₀ ≤ x → Real.log x ^ E ≤ x ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop E hδ).bound one_pos
  obtain ⟨a, ha⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop (3 : ℝ)))
  refine ⟨a, ?_, fun x hx => ?_⟩
  · by_contra hlt
    push_neg at hlt
    have := (ha a le_rfl).2
    linarith
  · obtain ⟨h1, h3⟩ := ha x hx
    have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _), Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at h1
    exact h1
private theorem fj_small_x_norm_le_pS9 {q : ℕ} [NeZero q] (jj : ℕ) {x : ℝ}
    (hx05 : 1 / 2 ≤ x) (hx3 : x < 3) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖fj jj x χ (LeanLab.BHP1997.Thm4.half t)‖ ≤ 10 := by
  unfold fj
  have hayd : dyad x ⊆ Finset.Icc 1 5 := by
    intro n hn
    simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    have hfloor : ⌊2 * x⌋₊ ≤ 5 := by
      by_contra h
      have h6 : 6 ≤ ⌊2 * x⌋₊ := by omega
      have h6R : (6 : ℝ) ≤ 2 * x := by
        exact_mod_cast (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ 2 * x)).mp h6
      linarith
    exact ⟨by omega, by omega⟩
  have hlog5_le2 : Real.log (5 : ℝ) ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 5)]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [h2]
    have h := Real.exp_one_gt_d9
    nlinarith
  have hterm (n : ℕ) (hn : n ∈ dyad x) :
      ‖aj jj n * χ n * (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t))‖ ≤ 2 := by
    have hnI : n ∈ Finset.Icc 1 5 := hayd hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
    have hn5 : n ≤ 5 := (Finset.mem_Icc.mp hnI).2
    have hnpos : 0 < n := by omega
    have hnRpos : (0 : ℝ) < n := by exact_mod_cast hnpos
    rw [norm_mul, norm_mul]
    have hχ := DirichletCharacter.norm_le_one χ (n : ZMod q)
    have haj : ‖aj jj n‖ ≤ 2 := by
      unfold aj
      split_ifs with h1 h2
      · rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hn1))]
        have hle5 : Real.log (n : ℝ) ≤ Real.log (5 : ℝ) := Real.log_le_log hnRpos (by exact_mod_cast hn5)
        linarith
      · simp
      · rw [Complex.norm_intCast]
        have h := ArithmeticFunction.abs_moebius_le_one (n := n)
        have h' : (|(ArithmeticFunction.moebius n : ℤ)| : ℝ) ≤ 1 := by exact_mod_cast h
        linarith [h']
    have hcp : ‖(n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t))‖ ≤ 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hnpos]
      have hre : (-(LeanLab.BHP1997.Thm4.half t)).re = -(1 / 2 : ℝ) := by
        simp [LeanLab.BHP1997.Thm4.half]
      rw [hre]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num)
    calc ‖aj jj n‖ * ‖χ n‖ * ‖(n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t))‖
        ≤ 2 * 1 * 1 := by
          apply mul_le_mul (mul_le_mul haj hχ (norm_nonneg _) (by norm_num)) hcp (norm_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  calc ‖∑ n ∈ dyad x, aj jj n * χ n * (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t))‖
      ≤ ∑ n ∈ dyad x, ‖aj jj n * χ n * (n : ℂ) ^ (-(LeanLab.BHP1997.Thm4.half t))‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ dyad x, (2 : ℝ) := Finset.sum_le_sum hterm
    _ ≤ ∑ n ∈ Finset.Icc 1 5, (2 : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hayd
        intro n hn hnn; norm_num
    _ = 10 := by norm_num
set_option maxHeartbeats 4000000 in

theorem f_fourth_moment_312_leaf_S9 : ∀ ε : ℝ, 0 < ε → ∀ c5 : ℝ, 0 < c5 → ∃ c8 : ℝ, 0 ≤ c8 ∧
    ∃ c1m : ℝ, ∀ c1 ≥ c1m, ∃ c2m : ℝ, ∀ c2 ≥ c2m, ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (T2 : ℝ) (j : Fin 20),
      N₀ ≤ N → Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → T0cut N A lam ≤ |T2| →
      |T2| ≤ 2 * Tcut q N A lam ε → (∀ k, Nv k ≤ (N : ℝ) / A * Real.log N ^ c5) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.uIoc T2 (2 * T2), ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 4
        ≤ K * Real.log N ^ c8 * q * |T2| := by
  intro ε hε c5 hc5
  obtain ⟨B9, C9, hB9, hC9, hL9⟩ := by
    have h9 : LeanLab.BHP1997.MeanValue132.Lemma9 := LeanLab.BHP1997.DecompC165a.lemma9
    unfold LeanLab.BHP1997.MeanValue132.Lemma9 at h9
    exact h9
  set c8 : ℝ := max (B9 + 8 + 2 * c5) 8 with hc8def
  have hc8_nonneg : 0 ≤ c8 := by
    rw [hc8def]
    exact le_trans (by norm_num) (le_max_right _ _)
  have hc8_log : B9 + 8 + 2 * c5 ≤ c8 := le_max_left _ _
  have hc8_ge8 : 8 ≤ c8 := le_max_right _ _
  refine ⟨c8, hc8_nonneg, 1, fun c1 hc1 => ?_⟩
  refine ⟨0, fun c2 hc2 => ?_⟩
  refine ⟨1, by norm_num, ?_⟩
  obtain ⟨NL5, hNL5_ge3, hlog5_le⟩ := logpow_le_rpow_pS9 c5 (1 / 10 : ℝ) (by norm_num)
  obtain ⟨NL1, hNL1_ge3, hlog1_le⟩ := logpow_le_rpow_pS9 c1 (1 / 30 : ℝ) (by norm_num)
  set K : ℝ := max (512 * (10 * C9 + 384) * (10 + 2 * ε) ^ c8)
    (max (6000 * Real.pi ^ 3) 40000) with hKdef
  refine ⟨K, max (max NL5 NL1) 4, ?_⟩
  intro N A lam q _ Nv T2 j hN0 hH hC hT0 hT' hall
  have hN4 : (4 : ℝ) ≤ N := by
    have h4le : (4 : ℝ) ≤ max (max NL5 NL1) 4 := le_max_right _ _
    exact le_trans h4le hN0
  have hNL5_le : NL5 ≤ (N : ℝ) := by
    exact le_trans (le_trans (le_max_left NL5 NL1) (le_max_left (max NL5 NL1) 4)) hN0
  have hNL1_le : NL1 ≤ (N : ℝ) := by
    exact le_trans (le_trans (le_max_right NL5 NL1) (le_max_left (max NL5 NL1) 4)) hN0
  have hNpos : (0 : ℝ) < N := by linarith
  have hN3 : (3 : ℝ) ≤ N := by linarith
  set L : ℝ := Real.log N with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef]
    rw [Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hlog5N : L ^ c5 ≤ (N : ℝ) ^ (1 / 10 : ℝ) := hlog5_le N hNL5_le
  have hlog1N : L ^ c1 ≤ (N : ℝ) ^ (1 / 30 : ℝ) := hlog1_le N hNL1_le
  have hH' := hH
  unfold Hyp2 at hH'
  simp only [Real.rpow_one] at hH'
  obtain ⟨hA_lo, hA_hi, hq1, hLq, hq_hi, hlam⟩ := hH'
  have hApos : 0 < A := by
    have hNpow : 0 < (N : ℝ) ^ (3 / 5 : ℝ) := Real.rpow_pos_of_pos hNpos _
    have : 0 < (N : ℝ) ^ (3 / 5 : ℝ) * L := mul_pos hNpow hLpos
    linarith
  have hNA_ge : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) / A := by
    rw [le_div_iff₀ hApos]
    calc (N : ℝ) ^ (1 / 3 : ℝ) * A
        ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_left hA_hi (by positivity)
      _ = (N : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have hA_ge_N35 : (N : ℝ) ^ (3 / 5 : ℝ) * L ≤ A := hA_lo
  have hNA_le : (N : ℝ) / A ≤ (N : ℝ) ^ (2 / 5 : ℝ) / L := by
    have hAposL : 0 < (N : ℝ) ^ (3 / 5 : ℝ) * L := mul_pos (Real.rpow_pos_of_pos hNpos _) hLpos
    calc (N : ℝ) / A ≤ (N : ℝ) / ((N : ℝ) ^ (3 / 5 : ℝ) * L) := by
          exact div_le_div_of_nonneg_left (by linarith) hAposL hA_ge_N35
      _ = (N : ℝ) ^ (2 / 5 : ℝ) / L := by
          have hN35pos : 0 < (N : ℝ) ^ (3 / 5 : ℝ) := Real.rpow_pos_of_pos hNpos _
          rw [div_eq_div_iff (mul_pos hN35pos hLpos).ne' hLpos.ne']
          have hpow : (N : ℝ) ^ (2 / 5 : ℝ) * (N : ℝ) ^ (3 / 5 : ℝ) = (N : ℝ) := by
            rw [← Real.rpow_add hNpos]; norm_num
          calc (N : ℝ) * L = ((N : ℝ) ^ (2 / 5 : ℝ) * (N : ℝ) ^ (3 / 5 : ℝ)) * L := by rw [hpow]
            _ = (N : ℝ) ^ (2 / 5 : ℝ) * ((N : ℝ) ^ (3 / 5 : ℝ) * L) := by ring
  have hNA_le_N : (N : ℝ) / A ≤ N := by
    calc (N : ℝ) / A ≤ (N : ℝ) ^ (2 / 5 : ℝ) / L := hNA_le
      _ ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
          rw [div_le_iff₀ hLpos]
          have hpow : 0 ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by positivity
          nlinarith
      _ ≤ N := by
          have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N)
            (by norm_num : (2 / 5 : ℝ) ≤ 1)
          simpa using h
  have hq_le_N13 : (q : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
    have hA2 : A ^ 2 ≤ (N : ℝ) ^ (4 / 3 : ℝ) := by
      calc A ^ 2 ≤ ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := pow_le_pow_left₀ hApos.le hA_hi 2
        _ = (N : ℝ) ^ (4 / 3 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
            norm_num
    have hdiv : A ^ 2 / (N : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
      rw [div_le_iff₀ hNpos]
      calc A ^ 2 ≤ (N : ℝ) ^ (4 / 3 : ℝ) := hA2
        _ = (N : ℝ) ^ (1 / 3 : ℝ) * N := by
            calc (N : ℝ) ^ (4 / 3 : ℝ) = (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 : ℝ) := by
                  rw [← Real.rpow_add hNpos]; norm_num
              _ = (N : ℝ) ^ (1 / 3 : ℝ) * N := by rw [Real.rpow_one]
    have hLneg : L ^ (-c1) ≤ 1 := by
      exact Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
    calc (q : ℝ) ≤ A ^ 2 / (N : ℝ) * L ^ (-c1) := hq_hi
      _ ≤ A ^ 2 / (N : ℝ) * 1 := by
          apply mul_le_mul_of_nonneg_left hLneg
          positivity
      _ = A ^ 2 / (N : ℝ) := by ring
      _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) := hdiv
  have hNA_ge_1 : 1 ≤ (N : ℝ) / A := by
    have h := le_trans (Real.one_le_rpow (by linarith : (1 : ℝ) ≤ N) (by norm_num : (0 : ℝ) ≤ 1 / 3))
      hNA_ge
    simpa using h
  set T : ℝ := 2 * |T2| with hTdef
  have hT_ge : 8 * Real.pi * ((N : ℝ) / A) ≤ T := by
    have h1 : 2 * T0cut N A lam ≤ T := by
      rw [hTdef]
      have hT0' : 4 * Real.pi * (|lam| * (N : ℝ) + (N : ℝ) / A) ≤ |T2| := by
        simpa [T0cut] using hT0
      linarith
    have h2 : 8 * Real.pi * ((N : ℝ) / A) ≤ 2 * T0cut N A lam := by
      rw [T0cut]
      have hNApos : 0 ≤ (N : ℝ) / A := by positivity
      nlinarith [abs_nonneg lam, mul_nonneg (abs_nonneg lam) hNpos.le, Real.pi_pos]
    linarith
  have hT2 : 2 ≤ T := by
    have hpi : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
    have hNA1 : 1 ≤ (N : ℝ) / A := hNA_ge_1
    have : 8 * Real.pi * 1 ≤ 8 * Real.pi * ((N : ℝ) / A) := by
      gcongr
    linarith
  have hqT : (q : ℝ) ≤ T := by
    have h1 : (q : ℝ) ≤ (N : ℝ) / A := le_trans hq_le_N13 hNA_ge
    have h2 : (N : ℝ) / A ≤ T := by
      have hpi : (1 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
      have hX : 0 ≤ (N : ℝ) / A := by positivity
      have h := mul_le_mul_of_nonneg_right hpi hX
      simpa using le_trans h hT_ge
    exact le_trans h1 h2
  have hx05 : 1 / 2 ≤ Nv j := hC.1 j
  have hx_le_N : Nv j ≤ N := by
    calc Nv j ≤ ((N : ℝ) / A) * L ^ c5 := hall j
      _ ≤ (N : ℝ) ^ (2 / 5 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) := by
          apply mul_le_mul
          · calc (N : ℝ) / A ≤ (N : ℝ) ^ (2 / 5 : ℝ) / L := hNA_le
              _ ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
                  rw [div_le_iff₀ hLpos]
                  have hpow : 0 ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by positivity
                  nlinarith
          · exact hlog5N
          · positivity
          · positivity
      _ = (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hNpos]; norm_num
      _ ≤ N := by
          have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N)
            (by norm_num : (1 / 2 : ℝ) ≤ 1)
          simpa using h
  set X : ℝ := (N : ℝ) ^ (10 + 2 * ε) with hXdef
  have hX2 : 2 ≤ X := by
    rw [hXdef]
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N) (by linarith : (1 : ℝ) ≤ 10 + 2 * ε)
    calc (2 : ℝ) ≤ N := by linarith
      _ = (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ (N : ℝ) ^ (10 + 2 * ε) := h
  have hlogXdef : Real.log X = (10 + 2 * ε) * L := by
    rw [hXdef, Real.log_rpow hNpos, hLdef]
  have hlogX : 1 ≤ Real.log X := by
    rw [hlogXdef]
    nlinarith
  have h4xX : 4 * Nv j ≤ X := by
    have h1 : 4 * Nv j ≤ 4 * N := by linarith
    rw [hXdef]
    have h4N : 4 * N ≤ (N : ℝ) ^ (10 + 2 * ε) := by
      have h4N2 : (4 : ℝ) * N ≤ (N : ℝ) ^ 2 := by
        have hN : (4 : ℝ) ≤ (N : ℝ) := by linarith
        calc (4 : ℝ) * N ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right hN hNpos.le
          _ = (N : ℝ) ^ 2 := by ring
      have hN2pow : N ^ 2 ≤ (N : ℝ) ^ (10 + 2 * ε) := by
        rw [← Real.rpow_natCast N 2]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N) (by linarith : (2 : ℝ) ≤ 10 + 2 * ε)
      linarith
    linarith
  have hTX : 2 * T ≤ X := by
    have hqsqrt : (q : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
      calc (q : ℝ) ^ (1 / 2 : ℝ) ≤ ((N : ℝ) ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hq_le_N13 (by norm_num)
        _ = (N : ℝ) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_mul hNpos.le]; norm_num
    have hRge : (1 : ℝ) ≤ A ^ 2 / (N : ℝ) * L ^ (-c1) := by
      have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      exact le_trans hq1' hq_hi
    have hqRge : (1 : ℝ) ≤ (q : ℝ) * (A ^ 2 / (N : ℝ) * L ^ (-c1)) := by
      have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      nlinarith
    have hdenpos : 0 < (q : ℝ) * (A ^ 2 / (N : ℝ) * L ^ (-c1)) := lt_of_lt_of_le zero_lt_one hqRge
    have hlamN : |lam| * (N : ℝ) ≤ (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hlam hNpos.le
      have hsimp : (1 / ((q : ℝ) * (A ^ 2 / (N : ℝ) * L ^ (-c1)))) * (N : ℝ) ≤ N := by
        have hinv : 1 / ((q : ℝ) * (A ^ 2 / (N : ℝ) * L ^ (-c1))) ≤ 1 := by
          rw [div_le_one hdenpos]; exact hqRge
        exact mul_le_of_le_one_left hNpos.le hinv
      exact le_trans hmul hsimp
    have hsumNA : (N : ℝ) / A + |lam| * (N : ℝ) ≤ 2 * (N : ℝ) := by
      have h1 : (N : ℝ) / A ≤ (N : ℝ) := hNA_le_N
      linarith
    have hTcut_bound : Tcut q N A lam ε ≤ 2 * (N : ℝ) ^ (7 / 6 + 2 * ε) := by
      unfold Tcut
      have hNpowle : (N : ℝ) ^ (2 * ε) = (N : ℝ) ^ (2 * ε) := rfl
      have h1 : (q : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) / A + |lam| * (N : ℝ)) ≤ (N : ℝ) ^ (1 / 6 : ℝ) * (2 * N) := by
        apply mul_le_mul hqsqrt hsumNA (by positivity) (by positivity)
      have h2 : (N : ℝ) ^ (1 / 6 : ℝ) * (2 * N) ≤ 2 * (N : ℝ) ^ (7 / 6 : ℝ) := by
        have hpow : (N : ℝ) ^ (1 / 6 : ℝ) * N = (N : ℝ) ^ (7 / 6 : ℝ) := by
          calc (N : ℝ) ^ (1 / 6 : ℝ) * N = (N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (N : ℝ) ^ (1 / 6 + 1 : ℝ) := by rw [← Real.rpow_add hNpos]
            _ = (N : ℝ) ^ (7 / 6 : ℝ) := by norm_num
        have hEq : (N : ℝ) ^ (1 / 6 : ℝ) * (2 * N) = 2 * (N : ℝ) ^ (7 / 6 : ℝ) :=
          (mul_left_comm _ _ _).trans (congrArg (fun z : ℝ => 2 * z) hpow)
        exact le_of_eq hEq
      have h3 : (q : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) / A + |lam| * (N : ℝ)) * (N : ℝ) ^ (2 * ε) ≤ 2 * (N : ℝ) ^ (7 / 6 : ℝ) * (N : ℝ) ^ (2 * ε) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_trans h1 h2
      have h4 : 2 * (N : ℝ) ^ (7 / 6 : ℝ) * (N : ℝ) ^ (2 * ε) = 2 * (N : ℝ) ^ (7 / 6 + 2 * ε) :=
        (mul_assoc 2 ((N : ℝ) ^ (7 / 6 : ℝ)) ((N : ℝ) ^ (2 * ε))).trans
          (congrArg (fun z : ℝ => 2 * z) (Real.rpow_add hNpos (7 / 6) (2 * ε)).symm)
      linarith
    have hT_bound : T ≤ 4 * Tcut q N A lam ε := by
      rw [hTdef]
      have h := hT'
      have : 2 * |T2| ≤ 4 * Tcut q N A lam ε := by linarith
      exact this
    have hTX1 : T ≤ 4 * (2 * (N : ℝ) ^ (7 / 6 + 2 * ε)) := le_trans hT_bound (mul_le_mul_of_nonneg_left hTcut_bound (by norm_num))
    have hXeq : X = (N : ℝ) ^ (10 + 2 * ε) := hXdef
    rw [hXeq]
    have hpow : (N : ℝ) ^ (7 / 6 + 2 * ε) ≤ (N : ℝ) ^ (10 + 2 * ε) := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N) (by linarith)
    have h8 : 16 * (N : ℝ) ^ (7 / 6 + 2 * ε) ≤ (N : ℝ) ^ (10 + 2 * ε) := by
      have hNpowpos : 0 < (N : ℝ) ^ (7 / 6 + 2 * ε) := Real.rpow_pos_of_pos hNpos _
      have h1' : (16 : ℝ) ≤ (N : ℝ) ^ (53 / 6 : ℝ) := by
        have hbase : (1 : ℝ) ≤ N := by linarith
        have hpow2 : (N : ℝ) ^ (2 : ℝ) ≤ (N : ℝ) ^ (53 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase (by norm_num)
        have hN2ge : (16 : ℝ) ≤ (N : ℝ) ^ 2 := by
          have hm := mul_le_mul hN4 hN4 (by norm_num : (0 : ℝ) ≤ 4) (by linarith : (0 : ℝ) ≤ N)
          norm_num at hm
          simpa [pow_two] using hm
        have hN2eq : (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ 2 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        calc (16 : ℝ) ≤ (N : ℝ) ^ 2 := hN2ge
          _ = (N : ℝ) ^ (2 : ℝ) := hN2eq.symm
          _ ≤ (N : ℝ) ^ (53 / 6 : ℝ) := hpow2
      have hsplit : (N : ℝ) ^ (10 + 2 * ε) = (N : ℝ) ^ (7 / 6 + 2 * ε) * (N : ℝ) ^ (53 / 6 : ℝ) := by
        rw [← Real.rpow_add hNpos]
        congr 1
        ring
      rw [hsplit]
      have hle := mul_le_mul_of_nonneg_right h1' hNpowpos.le
      simpa [mul_comm] using hle
    have hTX1' : T ≤ 8 * (N : ℝ) ^ (7 / 6 + 2 * ε) := by linarith [hTX1]
    linarith
  have hqX : (q : ℝ) ≤ X := by
    have h1 : (q : ℝ) ≤ N := by
      exact le_trans hq_le_N13 (le_trans (by
        have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N)
          (by norm_num : (1 / 3 : ℝ) ≤ 1)
        simpa using h) le_rfl)
    have h2 : (N : ℝ) ≤ X := by
      rw [hXdef]
      have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N)
        (by linarith : (1 : ℝ) ≤ 10 + 2 * ε)
      simpa using h
    linarith
  have hxT : 2 * Nv j ≤ T * Real.log X ^ c5 := by
    have hx_hall : Nv j ≤ ((N : ℝ) / A) * L ^ c5 := hall j
    have hTNA : 2 * ((N : ℝ) / A) ≤ T := by
      have hpi : (1 : ℝ) ≤ 4 * Real.pi := by
        have := Real.pi_gt_three; nlinarith
      have := hT_ge
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) / A by positivity]
    have hlogXL : L ≤ Real.log X := by rw [hlogXdef]; nlinarith
    have hpow_le : L ^ c5 ≤ Real.log X ^ c5 := by
      exact Real.rpow_le_rpow hL0 hlogXL hc5.le
    calc 2 * Nv j ≤ 2 * (((N : ℝ) / A) * L ^ c5) := by linarith
      _ = (2 * ((N : ℝ) / A)) * L ^ c5 := by ring
      _ ≤ T * Real.log X ^ c5 := by
          apply mul_le_mul hTNA hpow_le (by positivity) (by linarith)
  set F : ℝ → ℝ := fun t => ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj (j.val + 1) (Nv j) χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4 with hFdef
  have hFcont : Continuous F := by
    apply continuous_finsetSum
    intro χ hχ
    exact ((fj_continuous_pS9 (j.val + 1) (Nv j) q χ).norm).pow 4
  have hF0 : ∀ t, 0 ≤ F t := by
    intro t
    apply Finset.sum_nonneg
    intro χ hχ
    positivity
  have hcmp := integral_uIoc_le_symm_pS9 T2 F hFcont hF0
  have hgoal_eq : (∫ t in Set.uIoc T2 (2 * T2), ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 4) = ∫ t in Set.uIoc T2 (2 * T2), F t := by
    simp only [F, LeanLab.BHP1997.Thm4.half]
  have hK_nonneg : 0 ≤ K := by
    rw [hKdef]
    have h1 : 0 ≤ 512 * (10 * C9 + 384) * (10 + 2 * ε) ^ c8 := by positivity
    exact le_trans h1 (le_max_left _ _)
  have hK_ge_big : 512 * (10 * C9 + 384) * (10 + 2 * ε) ^ c8 ≤ K := by
    rw [hKdef]; exact le_max_left _ _
  have hK_ge_mob : 6000 * Real.pi ^ 3 ≤ K := by
    rw [hKdef]
    exact le_trans (le_max_left (6000 * Real.pi ^ 3) 40000) (le_max_right _ _)
  have hK_ge_small : 40000 ≤ K := by
    rw [hKdef]
    exact le_trans (le_max_right (6000 * Real.pi ^ 3) 40000) (le_max_right _ _)
  have hLc8_ge1 : 1 ≤ L ^ c8 := by
    calc (1 : ℝ) = (1 : ℝ) ^ c8 := by simp
      _ ≤ L ^ c8 := Real.rpow_le_rpow (by norm_num) hL1 hc8_nonneg
  have htarget : ∫ t in Set.uIoc T2 (2 * T2), F t ≤ K * L ^ c8 * (q : ℝ) * |T2| := by
    by_cases hj10 : j.val < 10
    · have hjj_le10 : j.val + 1 ≤ 10 := by omega
      by_cases hx3 : Nv j < 3
      · -- small x
        have hsmall_norm : ∀ (t : ℝ) (χ : DirichletCharacter ℂ q), ‖fj (j.val + 1) (Nv j) χ (LeanLab.BHP1997.Thm4.half t)‖ ≤ 10 := by
          intro t χ
          exact fj_small_x_norm_le_pS9 (j.val + 1) hx05 hx3 χ t
        have hF_le : ∀ t, F t ≤ (q : ℝ) * 10000 := by
          intro t
          dsimp [F]
          calc ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj (j.val + 1) (Nv j) χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4
              ≤ ∑ _χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), (10000 : ℝ) := by
                apply Finset.sum_le_sum
                intro χ hχ
                have hn := hsmall_norm t χ
                calc ‖fj (j.val + 1) (Nv j) χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4
                    ≤ 10 ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hn 4
                  _ = 10000 := by norm_num
            _ = (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)).card : ℝ) * 10000 := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (q : ℝ) * 10000 := by
                apply mul_le_mul_of_nonneg_right _ (by norm_num)
                exact_mod_cast card_filter_char_le_pS9 q
        have hcmp_const : ∫ t in (-T)..T, F t ≤ ∫ t in (-T)..T, ((q : ℝ) * 10000) := by
          apply intervalIntegral.integral_mono_on (by linarith)
          · exact hFcont.intervalIntegrable _ _
          · exact intervalIntegrable_const
          · intro t ht; exact hF_le t
        have hconst_val : ∫ t in (-T)..T, ((q : ℝ) * 10000) = (q : ℝ) * 10000 * (2 * T) := by
          rw [intervalIntegral.integral_const]
          ring
        have hbound : ∫ t in (-T)..T, F t ≤ 40000 * (q : ℝ) * |T2| := by
          calc ∫ t in (-T)..T, F t ≤ ∫ t in (-T)..T, ((q : ℝ) * 10000) := hcmp_const
            _ = (q : ℝ) * 10000 * (2 * T) := hconst_val
            _ = (q : ℝ) * 10000 * (2 * (2 * |T2|)) := by rw [hTdef]
            _ = 40000 * (q : ℝ) * |T2| := by ring
        calc ∫ t in Set.uIoc T2 (2 * T2), F t
            ≤ ∫ t in (-(2 * |T2|))..(2 * |T2|), F t := hcmp
          _ = ∫ t in (-T)..T, F t := by rw [hTdef]
          _ ≤ 40000 * (q : ℝ) * |T2| := hbound
          _ ≤ K * L ^ c8 * (q : ℝ) * |T2| := by
              have hqT2 : 0 ≤ (q : ℝ) * |T2| := by positivity
              have h1 : (40000 : ℝ) ≤ K * L ^ c8 := by
                have := mul_le_mul_of_nonneg_right hK_ge_small (by linarith [hLc8_ge1] : 0 ≤ L ^ c8)
                nlinarith
              nlinarith
      · have hx_ge3 : 3 ≤ Nv j := not_lt.mp hx3
        by_cases hjj1 : j.val + 1 = 1
        · -- log weight
          have hlogB := fj_one_integral_bound_pS9 hB9 hC9 hL9 q (Nv j) T X c5
            (by exact_mod_cast hq1) hx_ge3 hT2 hX2 h4xX hTX hqX hqT (le_of_lt hc5) hxT hlogX
          have hstep : ∫ t in (-T)..T, F t ≤ 256 * (10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 8 + 2 * c5) := by
            simpa [F, hjj1] using hlogB
          have hlogXpow : Real.log X ^ (B9 + 8 + 2 * c5) ≤ (10 + 2 * ε) ^ c8 * L ^ c8 := by
            rw [hlogXdef]
            have hbase : 1 ≤ 10 + 2 * ε := by linarith
            have hbase0 : 0 ≤ 10 + 2 * ε := by linarith
            rw [Real.mul_rpow hbase0 hL0]
            apply mul_le_mul
            · exact Real.rpow_le_rpow_of_exponent_le hbase (by linarith [hc8_log])
            · exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [hc8_log])
            · positivity
            · positivity
          have hKbig : 512 * (10 * C9 + 384) * (10 + 2 * ε) ^ c8 ≤ K := hK_ge_big
          have hC9pos : 0 < 10 * C9 + 384 := by linarith
          calc ∫ t in Set.uIoc T2 (2 * T2), F t
              ≤ ∫ t in (-(2 * |T2|))..(2 * |T2|), F t := hcmp
            _ = ∫ t in (-T)..T, F t := by rw [hTdef]
            _ ≤ 256 * (10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 8 + 2 * c5) := hstep
            _ = 256 * (10 * C9 + 384) * (q : ℝ) * (2 * |T2|) * Real.log X ^ (B9 + 8 + 2 * c5) := by rw [hTdef]
            _ ≤ 256 * (10 * C9 + 384) * (q : ℝ) * (2 * |T2|) * ((10 + 2 * ε) ^ c8 * L ^ c8) := by
                apply mul_le_mul_of_nonneg_left hlogXpow
                positivity
            _ = (256 * (10 * C9 + 384) * (q : ℝ) * |T2| * 2) * ((10 + 2 * ε) ^ c8 * L ^ c8) := by ring
            _ ≤ K * L ^ c8 * (q : ℝ) * |T2| := by
                have hden : 0 ≤ (q : ℝ) * |T2| := by positivity
                have hKL : 512 * (10 * C9 + 384) * (10 + 2 * ε) ^ c8 ≤ K := hKbig
                have hpowpos : 0 ≤ (10 + 2 * ε) ^ c8 := by positivity
                have hLnon : 0 ≤ L ^ c8 := by positivity
                have hmul : 512 * (10 * C9 + 384) * (10 + 2 * ε) ^ c8 * L ^ c8 ≤ K * L ^ c8 := mul_le_mul_of_nonneg_right hKL hLnon
                nlinarith [mul_nonneg hLnon hden]
        · -- constant weight
          have hjj_ge2 : 2 ≤ j.val + 1 := by omega
          have hconB := fj_const_integral_bound_pS9 hB9 hC9 hL9 q (Nv j) T X c5 (j.val + 1)
            hjj_ge2 hjj_le10 (by exact_mod_cast hq1) hx_ge3 hT2 hX2 h4xX hTX hqX hqT
            (le_of_lt hc5) hxT hlogX
          have hstep : ∫ t in (-T)..T, F t ≤ 16 * (10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 4 + 2 * c5) := by
            simpa [F] using hconB
          have hlogXpow : Real.log X ^ (B9 + 4 + 2 * c5) ≤ (10 + 2 * ε) ^ c8 * L ^ c8 := by
            rw [hlogXdef]
            have hbase : 1 ≤ 10 + 2 * ε := by linarith
            have hbase0 : 0 ≤ 10 + 2 * ε := by linarith
            rw [Real.mul_rpow hbase0 hL0]
            apply mul_le_mul
            · exact Real.rpow_le_rpow_of_exponent_le hbase (by linarith [hc8_log])
            · exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [hc8_log])
            · positivity
            · positivity
          have hKbig : 512 * (10 * C9 + 384) * (10 + 2 * ε) ^ c8 ≤ K := hK_ge_big
          calc ∫ t in Set.uIoc T2 (2 * T2), F t
              ≤ ∫ t in (-(2 * |T2|))..(2 * |T2|), F t := hcmp
            _ = ∫ t in (-T)..T, F t := by rw [hTdef]
            _ ≤ 16 * (10 * C9 + 384) * (q : ℝ) * T * Real.log X ^ (B9 + 4 + 2 * c5) := hstep
            _ = 16 * (10 * C9 + 384) * (q : ℝ) * (2 * |T2|) * Real.log X ^ (B9 + 4 + 2 * c5) := by rw [hTdef]
            _ ≤ 16 * (10 * C9 + 384) * (q : ℝ) * (2 * |T2|) * ((10 + 2 * ε) ^ c8 * L ^ c8) := by
                apply mul_le_mul_of_nonneg_left hlogXpow
                positivity
            _ ≤ K * L ^ c8 * (q : ℝ) * |T2| := by
                have hden : 0 ≤ (q : ℝ) * |T2| := by positivity
                have hpowpos : 0 ≤ (10 + 2 * ε) ^ c8 := by positivity
                have hLnon : 0 ≤ L ^ c8 := by positivity
                have hmul : 512 * (10 * C9 + 384) * (10 + 2 * ε) ^ c8 * L ^ c8 ≤ K * L ^ c8 := mul_le_mul_of_nonneg_right hKbig hLnon
                nlinarith [mul_nonneg hLnon hden]
    · -- Mobius
      have hj10' : 10 ≤ j.val := not_lt.mp hj10
      have hjj11 : 11 ≤ j.val + 1 := by omega
      have hx10 : Nv j ≤ (N : ℝ) ^ (1 / 10 : ℝ) := hC.2.2.2 j hj10'
      have hN15 : (N : ℝ) ^ (1 / 5 : ℝ) ≤ (q : ℝ) * T := by
        have hpowle : (N : ℝ) ^ (1 / 5 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N) (by norm_num)
        have hTge : (N : ℝ) ^ (1 / 3 : ℝ) ≤ T := by
          have h1 : (1 : ℝ) ≤ 8 * Real.pi := by
            have := Real.pi_gt_three; nlinarith
          have := hT_ge
          nlinarith [show (0 : ℝ) ≤ (N : ℝ) / A by positivity, show (0 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) by positivity]
        have hqge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
        nlinarith [show (0 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) by positivity]
      have hmob := fj_mobius_integral_bound_pS9 q (j.val + 1) hjj11 (Nv j) T N
        (by exact_mod_cast hq1) hx05 hx10 hN3 hT2 hN15
      have hstep : ∫ t in (-T)..T, F t ≤ 3000 * Real.pi ^ 3 * (q : ℝ) * T * L ^ 8 := by
        simpa [F, hLdef] using hmob
      calc ∫ t in Set.uIoc T2 (2 * T2), F t
          ≤ ∫ t in (-(2 * |T2|))..(2 * |T2|), F t := hcmp
        _ = ∫ t in (-T)..T, F t := by rw [hTdef]
        _ ≤ 3000 * Real.pi ^ 3 * (q : ℝ) * T * L ^ 8 := hstep
        _ = 3000 * Real.pi ^ 3 * (q : ℝ) * (2 * |T2|) * L ^ 8 := by rw [hTdef]
        _ ≤ K * L ^ c8 * (q : ℝ) * |T2| := by
            have hden : 0 ≤ (q : ℝ) * |T2| := by positivity
            have hL8 : L ^ 8 ≤ L ^ c8 := by
              rw [← Real.rpow_natCast L 8]
              exact Real.rpow_le_rpow_of_exponent_le hL1 hc8_ge8
            have hmul : 6000 * Real.pi ^ 3 ≤ K := hK_ge_mob
            have hLnon : 0 ≤ L ^ 8 := by positivity
            have hLc8non : 0 ≤ L ^ c8 := by positivity
            have hmul2 : 6000 * Real.pi ^ 3 * L ^ 8 ≤ K * L ^ c8 := by
              apply mul_le_mul hmul hL8 hLnon hK_nonneg
            have := mul_le_mul_of_nonneg_right hmul2 hden
            calc 3000 * Real.pi ^ 3 * (q : ℝ) * (2 * |T2|) * L ^ 8
                = (6000 * Real.pi ^ 3 * L ^ 8) * ((q : ℝ) * |T2|) := by ring
              _ ≤ (K * L ^ c8) * ((q : ℝ) * |T2|) := this
              _ = K * L ^ c8 * (q : ℝ) * |T2| := by ring
  have hsum_int : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.uIoc T2 (2 * T2), ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 4)
      = ∫ t in Set.uIoc T2 (2 * T2), ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 4 := by
    rw [MeasureTheory.integral_finsetSum]
    intro χ hχ
    rw [Set.uIoc]
    have hc : Continuous (fun t : ℝ => ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 4) := by
      change Continuous (fun t : ℝ => ‖fj (j.val + 1) (Nv j) χ (LeanLab.BHP1997.Thm4.half t)‖ ^ 4)
      exact ((fj_continuous_pS9 (j.val + 1) (Nv j) q χ).norm).pow 4
    exact hc.integrableOn_Ioc
  calc ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ∫ t in Set.uIoc T2 (2 * T2), ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 4
      = ∫ t in Set.uIoc T2 (2 * T2), ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1), ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 4 := hsum_int
    _ = ∫ t in Set.uIoc T2 (2 * T2), F t := hgoal_eq
    _ ≤ K * L ^ c8 * (q : ℝ) * |T2| := htarget
    _ = K * Real.log N ^ c8 * (q : ℝ) * |T2| := by rw [hLdef]


/-- PROVED: `L^E ≤ x^{1/9}` for all large `x`, from `log x ^ E = o(x^{1/9})`. -/
theorem logpow_le_ninth_S9 (E : ℝ) : ∃ N₀ : ℝ, ∀ x : ℝ, N₀ ≤ x →
    Real.log x ^ E ≤ x ^ (1 / 9 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop E (by norm_num : (0 : ℝ) < 1 / 9)).bound one_pos
  obtain ⟨a, ha⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop (3 : ℝ)))
  refine ⟨a, fun x hx => ?_⟩
  obtain ⟨h1, h3⟩ := ha x hx
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at h1
  exact h1

/-- PROVED, page 267 read for (3.12): if `N_{j₁} N_{j₂} M ≤ N`,
`N_{j₁} N_{j₂} ≥ H^{4/3+δ}` with `H = N A⁻¹ ≥ 1`, and `L^E ≤ H^{1/3}`, then `M ≤ A L^{-E}`. -/
theorem prop2_312_M_S9 {N A L E δ P M : ℝ} (hA : 0 < A) (hH : 1 ≤ N / A) (hδ : 0 ≤ δ)
    (hL : 0 < L) (hM : 0 ≤ M) (hPM : P * M ≤ N) (hP : (N / A) ^ ((4 / 3 : ℝ) + δ) ≤ P)
    (hLE : L ^ E ≤ (N / A) ^ (1 / 3 : ℝ)) : M ≤ A * L ^ (-E) := by
  set H := N / A with hHdef
  have hH0 : 0 < H := by linarith
  have hN : N = A * H := by rw [hHdef]; field_simp
  have h43 : H * H ^ (1 / 3 : ℝ) ≤ H ^ ((4 / 3 : ℝ) + δ) := by
    calc H * H ^ (1 / 3 : ℝ) = H ^ (4 / 3 : ℝ) := by
          rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hH0, Real.rpow_one]
      _ ≤ H ^ ((4 / 3 : ℝ) + δ) := Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  have h3 : 0 < H ^ (1 / 3 : ℝ) := by positivity
  have hMH : M * H ^ (1 / 3 : ℝ) ≤ A := by
    have : H * (M * H ^ (1 / 3 : ℝ)) ≤ H * A := by
      calc H * (M * H ^ (1 / 3 : ℝ)) = (H * H ^ (1 / 3 : ℝ)) * M := by ring
        _ ≤ P * M := mul_le_mul_of_nonneg_right (le_trans h43 hP) hM
        _ ≤ N := hPM
        _ = H * A := by rw [hN]; ring
    exact le_of_mul_le_mul_left this hH0
  have hLE0 : 0 < L ^ E := by positivity
  rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, le_div_iff₀ hLE0]
  calc M * L ^ E ≤ M * H ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hLE hM
    _ ≤ A := hMH

/-- PROVED from the LEAFs `holder_312_leaf_S9`, `f_fourth_moment_312_leaf_S9` and
`mv_FJ_312_leaf_S9`: Proposition 2 for (3.12), `Prop2_312`. Constants:
`E = 2 (B + c₀) + c₈ + c₇`, `c₁ ≥ max(c₁', E)`, the rest from the fourth moment LEAF,
`K = (2 max(K₄, 0) max(K₆, 0))^{1/2}`, `N₀` also so large that `L^E ≤ N^{1/9}`. -/
theorem prop2_312_of_leaves_S9 : Prop2_312 := by
  intro δ hδ B _ c0 _ ε hε c5 hc5
  obtain ⟨c7, hc7, KB, N0B, hMV⟩ := mv_FJ_312_leaf_S9
  obtain ⟨c8, hc8, hF⟩ := f_fourth_moment_312_leaf_S9 ε hε c5 hc5
  set E : ℝ := 2 * (B + c0) + c8 + c7 with hEdef
  obtain ⟨N0L, hN0L⟩ := logpow_le_ninth_S9 E
  obtain ⟨c1m', hF1⟩ := hF
  refine ⟨max c1m' E, fun c1 hc1 => ?_⟩
  obtain ⟨c2m', hF2⟩ := hF1 c1 (le_trans (le_max_left _ _) hc1)
  refine ⟨c2m', fun c2 hc2 => ?_⟩
  obtain ⟨c3, hc3, KC, N0C, hFC⟩ := hF2 c2 hc2
  refine ⟨c3, hc3, Real.sqrt (2 * max KC 0 * max KB 0), max (max N0B N0C) (max N0L 3), ?_⟩
  intro N A lam q _ Nv T2 hN0 hH hC hT0 hT' hall hpair
  obtain ⟨i, j, hij, hp⟩ := hpair
  have hN3 : (3 : ℝ) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN0
  have hNL : N0L ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN0
  have hNB : N0B ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN0
  have hNC : N0C ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN0
  set L := Real.log N with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hL0 : 0 < L := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hH' := hH
  obtain ⟨hA1, hA2, _, _, hq3, _⟩ := hH'
  have hA : 0 < A := lt_of_lt_of_le (by positivity) hA1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hN13 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ N / A := by
    rw [le_div_iff₀ hA]
    calc (N : ℝ) ^ (1 / 3 : ℝ) * A ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hA2 (by positivity)
      _ = N := by rw [← Real.rpow_add hNpos]; norm_num
  have hHge : 1 ≤ (N : ℝ) / A :=
    le_trans (Real.one_le_rpow (by linarith) (by norm_num)) hN13
  have hTH : (N : ℝ) / A ≤ |T2| := le_trans (T0cut_ge_H_S9 hA hNpos.le) hT0
  have hLE : L ^ E ≤ ((N : ℝ) / A) ^ (1 / 3 : ℝ) := by
    calc L ^ E ≤ (N : ℝ) ^ (1 / 9 : ℝ) := hN0L N hNL
      _ = ((N : ℝ) ^ (1 / 3 : ℝ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_mul hNpos.le]; norm_num
      _ ≤ ((N : ℝ) / A) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hN13 (by norm_num)
  have hfi := hFC N A lam q Nv T2 i hNC hH hC hT0 hT' hall
  have hfj := hFC N A lam q Nv T2 j hNC hH hC hT0 hT' hall
  have hmv := hMV N q Nv ({i, j} : Finset (Fin 20))ᶜ T2 hNB hC (le_trans hHge hTH)
  have hhol := holder_312_leaf_S9 Nv q i j hij T2
  set M := ∏ k ∈ ({i, j} : Finset (Fin 20))ᶜ, Nv k with hMdef
  have hM0 : 0 ≤ M := Finset.prod_nonneg (fun k _ => le_trans (by norm_num) (hC.1 k))
  have hMN : Nv i * Nv j * M ≤ N := by
    have := Finset.prod_mul_prod_compl ({i, j} : Finset (Fin 20)) Nv
    rw [Finset.prod_pair hij] at this
    rw [this]; exact hC.2.2.1
  have hMA : M ≤ A * L ^ (-E) := prop2_312_M_S9 hA hHge hδ.le hL0 hM0 hMN hp hLE
  have har := prop1_312_arith_S9 (N := N) (q := (q : ℝ)) (L := L) (E := E) (T := |T2|) hL hA
    hNpos hq0 (le_trans (le_max_right _ _) hc1) le_rfl hq3 hTH hM0 hMA
  set KC' := max KC 0
  set KB' := max KB 0
  have hKC : 0 ≤ KC' := le_max_right _ _
  have hKB : 0 ≤ KB' := le_max_right _ _
  have hX : 0 ≤ (q : ℝ) * |T2| + M := by positivity
  have hL8 : 0 ≤ L ^ c8 := by positivity
  have hLc7 : 0 ≤ L ^ c7 := by positivity
  have hW : 0 ≤ |T2| * A / N := by positivity
  set Z := KC' * L ^ c8 * q * |T2| with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have b1 : KC * L ^ c8 * q * |T2| ≤ Z := by
    rw [hZ]; gcongr; exact le_max_left _ _
  have b2 : KB * ((q : ℝ) * |T2| + M) * L ^ c7 ≤ KB' * ((q : ℝ) * |T2| + M) * L ^ c7 := by
    gcongr; exact le_max_left _ _
  have hnn : ∀ k : Fin 20, 0 ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
      (· ≠ 1), ∫ t in Set.uIoc T2 (2 * T2),
        ‖fj (k.val + 1) (Nv k) χ (1 / 2 + t * Complex.I)‖ ^ 4 :=
    fun k => Finset.sum_nonneg (fun χ _ => MeasureTheory.integral_nonneg (fun t => by positivity))
  have q1 := Real.rpow_le_rpow (hnn i) (le_trans hfi b1) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have q2 := Real.rpow_le_rpow (hnn j) (le_trans hfj b1) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hsq : Z ^ (1 / 4 : ℝ) * Z ^ (1 / 4 : ℝ) = Real.sqrt Z := by
    rw [← Real.rpow_add' hZ0 (by norm_num), Real.sqrt_eq_rpow]; norm_num
  rw [show ∀ x : ℝ, Real.sqrt (2 * KC' * KB') * x * A * |T2| * L ^ (-B - c0)
      = Real.sqrt (2 * KC' * KB') * (x * A * |T2| * L ^ (-B - c0)) from fun x => by ring,
    eq312_rhs_S9 hNpos hq0.le]
  refine le_trans hhol ?_
  calc _ ≤ Z ^ (1 / 4 : ℝ) * Z ^ (1 / 4 : ℝ) *
        Real.sqrt (KB' * ((q : ℝ) * |T2| + M) * L ^ c7) := by
        apply mul_le_mul (mul_le_mul q1 q2 (Real.rpow_nonneg (hnn j) _)
          (Real.rpow_nonneg hZ0 _)) (Real.sqrt_le_sqrt (le_trans hmv b2))
          (Real.sqrt_nonneg _) (by positivity)
    _ = Real.sqrt (KC' * L ^ c8 * q * |T2|) *
        Real.sqrt (KB' * ((q : ℝ) * |T2| + M) * L ^ c7) := by rw [hsq]
    _ = Real.sqrt ((KC' * KB' * (L ^ c8 * L ^ c7)) *
          (((q : ℝ) * |T2|) * ((q : ℝ) * |T2| + M))) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; ring
    _ ≤ Real.sqrt ((KC' * KB' * (L ^ c8 * L ^ c7)) *
          (2 * ((q : ℝ) * N) * (|T2| * A / N) ^ 2 * L ^ (-E))) := by
        gcongr
    _ = Real.sqrt (2 * KC' * KB') *
          (((q : ℝ) * N) ^ (1 / 2 : ℝ) * (|T2| * A / N) * L ^ (-B - c0)) := by
        have hqN : (0 : ℝ) ≤ (q : ℝ) * N := by positivity
        have hpow : L ^ c8 * L ^ c7 * L ^ (-E) = (L ^ (-B - c0)) ^ 2 := by
          rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_natCast,
            ← Real.rpow_mul hL0.le]
          congr 1; rw [hEdef]; push_cast; ring
        have : (KC' * KB' * (L ^ c8 * L ^ c7)) *
              (2 * ((q : ℝ) * N) * (|T2| * A / N) ^ 2 * L ^ (-E))
            = (2 * KC' * KB') * ((q : ℝ) * N) * ((|T2| * A / N) * L ^ (-B - c0)) ^ 2 := by
          rw [mul_pow, ← hpow]; ring
        rw [this, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow ((q : ℝ) * N)]
        ring

/-- The LEAF `prop2_312_leaf` of SPLIT_eq312_1122d.lean, wired through the split. -/
theorem prop2_312_split_S9 : Prop2_312 := prop2_312_of_leaves_S9

/-- (3.12) from the six LEAFs of the three splits of worker C, burst 20261124. -/
theorem eq312_of_S9_leaves : Eq312 :=
  eq312_of_props prop1_312_of_leaves_S9 prop2_312_of_leaves_S9 prop3_312_of_leaves_S9

end

end LeanLab.Zhan1991

#print axioms LeanLab.Zhan1991.logpow_le_ninth_S9
#print axioms LeanLab.Zhan1991.prop2_312_M_S9
#print axioms LeanLab.Zhan1991.prop2_312_of_leaves_S9
#print axioms LeanLab.Zhan1991.eq312_of_S9_leaves
