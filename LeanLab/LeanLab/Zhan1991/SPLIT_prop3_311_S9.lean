/-
P0068 Zhan 1991, Proposition 3 of pages 267 and 268, display (3.16), split into two cited LEAFs.
Burst 20261124, session S9, unit S9-05. Source: papers/P0068.pdf, journal page 268, pdf page 10,
read from the page image rendered at 130 dpi. AI-written Lean code, Claude. Checked only by the
Lean kernel. Binary Goldbach is OPEN.

Page 268, proof of Proposition 3: with `F_i = Π_{j ∈ J_i} f_j`, Cauchy's inequality gives
`Σ_χ ∫ |F| ≤ (Σ_χ ∫ |F₁|²)^{1/2} (Σ_χ ∫ |F₂|²)^{1/2}`; Lemma 6 and (3.13) give
`Σ_χ ∫ |F_i|² ≪ (qH + M_i) L^{c₀}`; then
`(qH + M₁)^{1/2} (qH + M₂)^{1/2} L^{c₀} ≪ (qH + (qHAL^{-c₆})^{1/2} + N^{1/2}) L^{c₀} ≪ (qN)^{1/2} L^{-B-c₀}`
if `c₁, c₂, c₆` are large. The two analytic steps are LEAFs; the last chain is PROVED below.
-/
import LeanLab.Zhan1991.SPLIT_eq311_1122d
import LeanLab.Zhan1991.SPLIT_lemma6_1122d
import LeanLab.Perelli1996.Divisor103
import LeanLab.BHP1997.HybridWindow605

namespace LeanLab.Zhan1991
open Finset Real MeasureTheory

noncomputable section

/-- `F_i(s, χ) = Π_{j ∈ J_i} f_j(s, χ)`, page 268 of the proof of Proposition 3; `Nv j` is
`N_{j+1}` as in `Fprod`. -/
def FJ311 {q : ℕ} (Nv : Fin 20 → ℝ) (J : Finset (Fin 20)) (χ : DirichletCharacter ℂ q)
    (s : ℂ) : ℂ :=
  ∏ j ∈ J, fj (j.val + 1) (Nv j) χ s

/-- `F_J(1/2 + it, χ)` of page 268 is continuous in `t`. -/
theorem FJ311_continuous_S9 {q : ℕ} (Nv : Fin 20 → ℝ) (J : Finset (Fin 20))
    (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => FJ311 Nv J χ (1 / 2 + t * Complex.I)) := by
  unfold FJ311 fj
  apply continuous_finsetProd
  intro j _
  apply continuous_finsetSum
  intro n hn
  have hn1 : 1 ≤ n := by
    simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at hn
    exact hn.1.1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn0))

/-- Cauchy's inequality for integrals over `(a, b]` of continuous nonnegative functions. -/
theorem integral_cauchy_Ioc_S9 (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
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

/-- LEAF: page 268, first inequality of the proof of Proposition 3: Cauchy's inequality over
`χ ≠ χ₀` and `t ∈ (T₁, T₁ + H]` with `F = F₁ F₂`, `F₁ = Π_{J₁} f_j`, `F₂ = Π_{J \ J₁} f_j`.
Class EASY. -/
theorem cauchy_311_leaf_S9 (Nv : Fin 20 → ℝ) (q : ℕ) [NeZero q] (J1 : Finset (Fin 20))
    (T1 H : ℝ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.Ioc T1 (T1 + H), ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖
      ≤ Real.sqrt (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.Ioc T1 (T1 + H), ‖FJ311 Nv J1 χ (1 / 2 + t * Complex.I)‖ ^ 2) *
        Real.sqrt (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.Ioc T1 (T1 + H), ‖FJ311 Nv J1ᶜ χ (1 / 2 + t * Complex.I)‖ ^ 2) := by
  have hsplit : ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
      ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖ =
        ‖FJ311 Nv J1 χ (1 / 2 + t * Complex.I)‖ * ‖FJ311 Nv J1ᶜ χ (1 / 2 + t * Complex.I)‖ := by
    intro χ t
    rw [← norm_mul]
    unfold Fprod FJ311
    rw [Finset.prod_mul_prod_compl]
  calc _ = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.Ioc T1 (T1 + H),
            ‖FJ311 Nv J1 χ (1 / 2 + t * Complex.I)‖ * ‖FJ311 Nv J1ᶜ χ (1 / 2 + t * Complex.I)‖ := by
        simp only [hsplit]
    _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          Real.sqrt (∫ t in Set.Ioc T1 (T1 + H), ‖FJ311 Nv J1 χ (1 / 2 + t * Complex.I)‖ ^ 2) *
          Real.sqrt (∫ t in Set.Ioc T1 (T1 + H), ‖FJ311 Nv J1ᶜ χ (1 / 2 + t * Complex.I)‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro χ _
        exact integral_cauchy_Ioc_S9 _ _ (FJ311_continuous_S9 Nv J1 χ).norm
          (FJ311_continuous_S9 Nv J1ᶜ χ).norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) _ _
    _ ≤ _ := Real.sum_sqrt_mul_sqrt_le _
          (fun χ => integral_nonneg (fun _ => by positivity))
          (fun χ => integral_nonneg (fun _ => by positivity))

/-- `n ^ (-(t * I))` as a complex power is Gallagher's exponential term, for `n ≥ 1`. -/
private theorem cpow_neg_mul_I_nat_S9 (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-((t : ℂ) * Complex.I)) =
      Complex.exp (-((Real.log n * t : ℝ) : ℂ) * Complex.I) := by
  have hn0 : (n : ℂ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  have hlog : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) from by push_cast; ring]
    exact (Complex.ofReal_log (x := (n : ℝ)) (by positivity)).symm
  rw [Complex.cpow_def_of_ne_zero hn0, hlog]
  congr 1
  push_cast
  ring

/-- `‖n ^ (-(1/2))‖ = n ^ (-1/2)` for `n ≥ 1`. -/
private theorem norm_cpow_neg_half_nat_S9 (n : ℕ) (hn : 1 ≤ n) :
    ‖(n : ℂ) ^ (-(1 / 2 : ℂ))‖ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [show -(1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) from by push_cast; ring,
    Complex.norm_cpow_real, Complex.norm_natCast]

/-- Mean value over an arbitrary window for a Dirichlet polynomial, from Gallagher 1970
Theorem 2 (display 13) as proved in `LeanLab.BHP1997.HybridWindow605`: for `H ≥ 1`,
`Σ_{χ ≠ 1} ∫_{T₁}^{T₁+H} |Σ_{n≤X} b(n) χ(n) n^{-1/2-it}|² dt ≤ 2π³ Σ_{n≤X} (qH + n) |b(n)|²/n`.
The shift to an arbitrary window costs nothing, since `n^{-i(t+T₁)}` is `n^{-it}` with the
coefficients `b(n) n^{-iT₁}`, of the same modulus. -/
theorem mv_poly_gallagher_S9 (q : ℕ) [NeZero q] (X : ℕ) (b : ℕ → ℂ) (T1 H : ℝ) (hH : 1 ≤ H) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.Ioc T1 (T1 + H),
          ‖∑ n ∈ Finset.Icc 1 X, b n * χ n * (n : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I))‖ ^ 2
      ≤ 2 * Real.pi ^ 3 * ∑ n ∈ Finset.Icc 1 X, ((q : ℝ) * H + n) * ‖b n‖ ^ 2 * (n : ℝ)⁻¹ := by
  classical
  set c : ℕ → ℂ := fun n => b n * (n : ℂ) ^ (-(1 / 2 : ℂ)) with hc
  set c' : ℕ → ℂ := fun n => c n * (n : ℂ) ^ (-((T1 : ℂ) * Complex.I)) with hc'
  have hpoly : ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
      (∑ n ∈ Finset.Icc 1 X, b n * χ n * (n : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)))
        = LeanLab.BHP1997.Gallagher605.characterPolynomial χ c X t := by
    intro χ t
    unfold LeanLab.BHP1997.Gallagher605.characterPolynomial
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [hc]
    have hsplit : -(1 / 2 + (t : ℂ) * Complex.I) = -(1 / 2 : ℂ) + -((t : ℂ) * Complex.I) := by
      ring
    rw [hsplit, Complex.cpow_add (x := (n : ℂ)) (y := -(1 / 2 : ℂ))
      (z := -((t : ℂ) * Complex.I)) hn0, cpow_neg_mul_I_nat_S9 n hn1 t]
    ring
  have hshift : ∀ (χ : DirichletCharacter ℂ q) (x : ℝ),
      (∑ n ∈ Finset.Icc 1 X,
          b n * χ n * (n : ℂ) ^ (-(1 / 2 + ((x + T1) : ℝ) * Complex.I)))
        = LeanLab.BHP1997.Gallagher605.characterPolynomial χ c' X x := by
    intro χ x
    rw [hpoly χ (x + T1)]
    unfold LeanLab.BHP1997.Gallagher605.characterPolynomial
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp only [hc']
    rw [cpow_neg_mul_I_nat_S9 n hn1 T1]
    have hexp : -((Real.log n * (x + T1) : ℝ) : ℂ) * Complex.I =
        (-((Real.log n * x : ℝ) : ℂ) * Complex.I) +
          (-((Real.log n * T1 : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hexp, Complex.exp_add]
    ring
  have hcont : ∀ (χ : DirichletCharacter ℂ q), Continuous (fun x : ℝ =>
      ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ c' X x‖ ^ 2) := by
    intro χ
    unfold LeanLab.BHP1997.Gallagher605.characterPolynomial
    fun_prop
  have hpt : ∀ (χ : DirichletCharacter ℂ q),
      (∫ t in Set.Ioc T1 (T1 + H),
          ‖∑ n ∈ Finset.Icc 1 X, b n * χ n * (n : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I))‖ ^ 2)
        = ∫ x in Set.Ioc (0 : ℝ) H,
          ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ c' X x‖ ^ 2 := by
    intro χ
    set G : ℝ → ℝ := fun t : ℝ =>
      ‖∑ n ∈ Finset.Icc 1 X, b n * χ n * (n : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I))‖ ^ 2 with hG
    change (∫ t in Set.Ioc T1 (T1 + H), G t) = _
    rw [(intervalIntegral.integral_of_le (by linarith : T1 ≤ T1 + H)).symm]
    have hsub : (∫ x in (0 : ℝ)..H, G (x + T1)) = ∫ t in T1..(T1 + H), G t := by
      have h := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := H) (f := G) T1
      rw [zero_add, add_comm H T1] at h
      exact h
    rw [← hsub]
    rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ H)]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun x _ => by
      rw [hG]
      exact congrArg (fun z => ‖z‖ ^ 2) (hshift χ x))
  have hmono : ∀ χ : DirichletCharacter ℂ q,
      (∫ x in Set.Ioc (0 : ℝ) H,
          ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ c' X x‖ ^ 2) ≤
        ∫ x in (-H)..H, ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ c' X x‖ ^ 2 := by
    intro χ
    rw [(intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ H)).symm]
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (le_refl H)
      (Filter.Eventually.of_forall (fun _ => by positivity))
      ((hcont χ).intervalIntegrable (-H) H)
  have hnorm : ∀ n ∈ Finset.Icc 1 X, ‖c' n‖ ^ 2 ≤ ‖b n‖ ^ 2 * (n : ℝ)⁻¹ := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hT1n : ‖(n : ℂ) ^ (-((T1 : ℂ) * Complex.I))‖ = 1 := by
      rw [cpow_neg_mul_I_nat_S9 n hn1 T1]
      simpa using Complex.norm_exp_ofReal_mul_I (-(Real.log n * T1))
    have hhalf : ‖(n : ℂ) ^ (-(1 / 2 : ℂ))‖ ^ 2 = (n : ℝ)⁻¹ := by
      rw [norm_cpow_neg_half_nat_S9 n hn1, ← Real.rpow_two, ← Real.rpow_mul hn0.le]
      norm_num
      exact Real.rpow_neg_one (n : ℝ)
    have hc'val : ‖c' n‖ = ‖b n‖ * ‖(n : ℂ) ^ (-(1 / 2 : ℂ))‖ := by
      rw [hc', hc, norm_mul, norm_mul, hT1n, mul_one]
    rw [hc'val, mul_pow, hhalf]
  calc ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.Ioc T1 (T1 + H),
          ‖∑ n ∈ Finset.Icc 1 X, b n * χ n * (n : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I))‖ ^ 2
      = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ x in Set.Ioc (0 : ℝ) H,
            ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ c' X x‖ ^ 2 :=
        Finset.sum_congr rfl (fun χ _ => hpt χ)
    _ ≤ ∑ χ : DirichletCharacter ℂ q,
          ∫ x in Set.Ioc (0 : ℝ) H,
            ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ c' X x‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun χ _ _ => MeasureTheory.integral_nonneg (fun x => by positivity))
    _ ≤ ∑ χ : DirichletCharacter ℂ q,
          ∫ x in (-H)..H, ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ c' X x‖ ^ 2 :=
        Finset.sum_le_sum (fun χ _ => hmono χ)
    _ ≤ 2 * Real.pi ^ 3 * ∑ n ∈ Finset.Icc 1 X, ((q : ℝ) * H + n) * ‖c' n‖ ^ 2 :=
        LeanLab.BHP1997.Decomp513a.fixed_modulus_hybrid_mean_value q X c' hH
    _ ≤ 2 * Real.pi ^ 3 * ∑ n ∈ Finset.Icc 1 X, ((q : ℝ) * H + n) * ‖b n‖ ^ 2 * (n : ℝ)⁻¹ := by
        have h0 : (0 : ℝ) ≤ 2 * Real.pi ^ 3 := by positivity
        apply mul_le_mul_of_nonneg_left _ h0
        refine Finset.sum_le_sum (fun n hn => ?_)
        have hQ : (0 : ℝ) ≤ (q : ℝ) * H + n := by positivity
        calc ((q : ℝ) * H + n) * ‖c' n‖ ^ 2
            ≤ ((q : ℝ) * H + n) * (‖b n‖ ^ 2 * (n : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left (hnorm n hn) hQ
          _ = ((q : ℝ) * H + n) * ‖b n‖ ^ 2 * (n : ℝ)⁻¹ := by ring

/-! ### Private helpers for `FJ_poly_leaf_S9`: the Dirichlet polynomial of `F_J` -/

/-- The members of the dyadic range `I_j = (N_j, 2N_j]` are positive. -/
private theorem mvFJ_mem_dyad {x : ℝ} {n : ℕ} (h : n ∈ dyad x) : 1 ≤ n ∧ n ≤ ⌊2 * x⌋₊ := by
  simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at h
  exact h.1

/-- `(Π f_i)^z = Π f_i^z` for natural numbers `f_i`. -/
private theorem mvFJ_natCast_prod_cpow {ι : Type*} (s : Finset ι) (f : ι → ℕ) (z : ℂ) :
    ((∏ i ∈ s, f i : ℕ) : ℂ) ^ z = ∏ i ∈ s, ((f i : ℕ) : ℂ) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow, ih]

/-- A product over `univ.attach` is a product over the index type. -/
private theorem mvFJ_prod_attach_univ {k : ℕ} {M : Type*} [CommMonoid M]
    (p : ∀ x ∈ (Finset.univ : Finset (Fin k)), M) :
    ∏ x ∈ (Finset.univ : Finset (Fin k)).attach, p x x.2
      = ∏ i : Fin k, p i (Finset.mem_univ i) := by
  rw [Finset.prod_attach (f := fun x => p x (Finset.mem_univ x))]

/-- `Π_{i : Fin (k+1)} (if (i = 0 ∧ c) then L else 1) = (if c then L else 1)`. -/
private theorem mvFJ_prod_indicator (k : ℕ) (L : ℝ) (c : Prop) [Decidable c] :
    ∏ i : Fin (k + 1), (if (i.val = 0 ∧ c) then L else 1) = if c then L else 1 := by
  rw [Fin.prod_univ_succ]
  have h1 : ∀ i : Fin k, (if ((i.succ : Fin (k+1)).val = 0 ∧ c) then L else 1) = 1 := by
    intro i; simp
  simp [h1]

/-- A product of finite Dirichlet series with a character, over positive `n ≤ B i`, is the
Dirichlet series with the convolved coefficients, page 268 second line. -/
private theorem mvFJ_prod_dirpoly {ι : Type*} [DecidableEq ι] {q : ℕ} (s : Finset ι)
    (t : ι → Finset ℕ) (B : ι → ℕ) (ht : ∀ i, ∀ n ∈ t i, 1 ≤ n ∧ n ≤ B i)
    (c : ι → ℕ → ℂ) (χ : DirichletCharacter ℂ q) (z : ℂ) :
    ∏ i ∈ s, ∑ n ∈ t i, c i n * χ n * (n : ℂ) ^ (-z)
      = ∑ m ∈ Finset.Icc 1 (∏ i ∈ s, B i),
          (∑ p ∈ (s.pi t).filter (fun p => ∏ x ∈ s.attach, p x x.2 = m),
            ∏ x ∈ s.attach, c x (p x x.2)) * χ m * (m : ℂ) ^ (-z) := by
  rw [Finset.prod_sum]
  have hmap : ∀ p ∈ s.pi t, (∏ x ∈ s.attach, p x x.2) ∈ Finset.Icc 1 (∏ i ∈ s, B i) := by
    intro p hp
    rw [Finset.mem_pi] at hp
    rw [Finset.mem_Icc]
    constructor
    · exact Finset.one_le_prod' (fun x _ => (ht x (p x x.2) (hp x x.2)).1)
    · rw [← Finset.prod_attach s B]
      exact Finset.prod_le_prod' (fun x _ => (ht x (p x x.2) (hp x x.2)).2)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hpm := (Finset.mem_filter.mp hp).2
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← hpm, mvFJ_natCast_prod_cpow,
    Nat.cast_prod, map_prod]

/-- Products of nonnegative reals are monotone in each factor. -/
private theorem mvFJ_prod_le_real {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (h a (Finset.mem_insert_self a s))
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => h i (Finset.mem_insert_of_mem hi))) hfs hga

/-- `aj 1 n = log n`. -/
private theorem mvFJ_aj_one (n : ℕ) : aj 1 n = (Real.log n : ℂ) := by
  simp [aj]

/-- `aj j n = 1` for `1 < j ≤ 10`. -/
private theorem mvFJ_aj_mid {j : ℕ} (h1 : j ≠ 1) (h10 : j ≤ 10) (n : ℕ) : aj j n = 1 := by
  simp [aj, h1, h10]

/-- `aj j n = μ n` for `j > 10`. -/
private theorem mvFJ_aj_mu {j : ℕ} (h : ¬ j ≤ 10) (n : ℕ) :
    aj j n = ((ArithmeticFunction.moebius n : ℤ) : ℂ) := by
  have h1 : j ≠ 1 := by omega
  simp [aj, h1, h]

/-- Pointwise weight bound along a tuple: only the factor `j = 0` carries a logarithm. -/
private theorem mvFJ_norm_W_le (J : Finset (Fin 20)) (W : Fin 20 → ℕ → ℂ)
    (hW : ∀ j n, W j n = if j ∈ J then aj (j.val + 1) n else 1)
    (m : ℕ) (hm : 1 ≤ m) (p : ∀ i ∈ (Finset.univ : Finset (Fin 20)), ℕ)
    (hp1 : ∀ i, 1 ≤ p i (Finset.mem_univ i))
    (hpm : ∀ i, p i (Finset.mem_univ i) ≤ m) :
    ∀ i, ‖W i (p i (Finset.mem_univ i))‖ ≤ if (i.val = 0 ∧ i ∈ J) then Real.log m else 1 := by
  intro i
  by_cases hiJ : i ∈ J
  · rw [hW i, if_pos hiJ]
    by_cases hi0 : i.val = 0
    · rw [if_pos ⟨hi0, hiJ⟩]
      have hi1 : i.val + 1 = 1 := by omega
      have hn1 : 1 ≤ p i (Finset.mem_univ i) := hp1 i
      have hn1r : (1 : ℝ) ≤ (p i (Finset.mem_univ i) : ℝ) := by exact_mod_cast hn1
      have hn0 : (0 : ℝ) < (p i (Finset.mem_univ i) : ℝ) := by linarith
      have hle : (p i (Finset.mem_univ i) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpm i
      rw [hi1, mvFJ_aj_one]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn1r)]
      exact Real.log_le_log hn0 hle
    · rw [if_neg (fun h => hi0 h.1)]
      by_cases hi10 : i.val + 1 ≤ 10
      · rw [mvFJ_aj_mid (by omega) hi10, norm_one]
      · rw [mvFJ_aj_mu (by omega), Complex.norm_intCast]
        have := ArithmeticFunction.abs_moebius_le_one (n := p i (Finset.mem_univ i))
        have h2 : ((|ArithmeticFunction.moebius (p i (Finset.mem_univ i))| : ℤ) : ℝ) ≤ 1 := by
          exact_mod_cast this
        simpa using h2
  · rw [hW i, if_neg hiJ, if_neg (fun h => hiJ h.2), norm_one]

/-- The norm of the coefficient of a tuple of product `m` is at most `1 + log m`. -/
private theorem mvFJ_norm_prod_W (J : Finset (Fin 20)) (W : Fin 20 → ℕ → ℂ)
    (hW : ∀ j n, W j n = if j ∈ J then aj (j.val + 1) n else 1)
    (m : ℕ) (hm : 1 ≤ m) (p : ∀ i ∈ (Finset.univ : Finset (Fin 20)), ℕ)
    (hp1 : ∀ i, 1 ≤ p i (Finset.mem_univ i))
    (hpm : ∀ i, p i (Finset.mem_univ i) ≤ m) :
    ‖∏ i : Fin 20, W i (p i (Finset.mem_univ i))‖ ≤ 1 + Real.log m := by
  have hpt := mvFJ_norm_W_le J W hW m hm p hp1 hpm
  have hlog0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  calc ‖∏ i : Fin 20, W i (p i (Finset.mem_univ i))‖
      = ∏ i : Fin 20, ‖W i (p i (Finset.mem_univ i))‖ := norm_prod _ _
    _ ≤ ∏ i : Fin 20, (if (i.val = 0 ∧ i ∈ J) then Real.log m else 1) :=
        mvFJ_prod_le_real _ (fun i _ => norm_nonneg _) (fun i _ => hpt i)
    _ = (if (0 : Fin 20) ∈ J then Real.log m else 1) := mvFJ_prod_indicator 19 (Real.log m) _
    _ ≤ 1 + Real.log m := by
        by_cases h0 : (0 : Fin 20) ∈ J
        · rw [if_pos h0]; linarith
        · rw [if_neg h0]; linarith

/-- `d_k(0) = 0` for `k ≥ 1`. -/
private theorem mvFJ_dk313_zero (k : ℕ) (hk : 1 ≤ k) : (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k)) 0 = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [pow_succ, ArithmeticFunction.mul_zeta_apply, Nat.divisors_zero,
      Finset.sum_empty]

/-- At most `d_k(m)` tuples of members of sets of positive integers have product `m`. -/
private theorem mvFJ_card_le_dk (k : ℕ) : ∀ (m : ℕ) (T : Fin k → Finset ℕ),
    (∀ j, ∀ n ∈ T j, 1 ≤ n) →
    (((Finset.univ : Finset (Fin k)).pi T).filter
      (fun p => ∏ i : Fin k, p i (Finset.mem_univ i) = m)).card ≤ (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k)) m := by
  induction k with
  | zero =>
    intro m T hT
    have hdk : (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 0)) m = if m = 1 then 1 else 0 := by
      simp [ArithmeticFunction.one_apply]
    have hprod1 : ∀ p : ∀ x ∈ (Finset.univ : Finset (Fin 0)), ℕ,
        ∏ i : Fin 0, p i (Finset.mem_univ i) = 1 := by intro p; simp
    by_cases hm : m = 1
    · rw [hdk, if_pos hm]
      refine le_trans (Finset.card_filter_le _ _) ?_
      rw [show (Finset.univ : Finset (Fin 0)) = ∅ from rfl, Finset.pi_empty]
      simp
    · rw [hdk, if_neg hm]
      have hempty : (((Finset.univ : Finset (Fin 0)).pi T).filter
          (fun p => ∏ i : Fin 0, p i (Finset.mem_univ i) = m)) = ∅ := by
        apply Finset.filter_false_of_mem
        intro p _
        rw [hprod1 p]
        exact fun h => hm h.symm
      rw [hempty]
      simp
  | succ k ih =>
    intro m T hT
    set F : Finset (∀ x ∈ (Finset.univ : Finset (Fin (k+1))), ℕ) :=
      ((Finset.univ : Finset (Fin (k+1))).pi T).filter
        (fun p => ∏ i : Fin (k+1), p i (Finset.mem_univ i) = m) with hF
    have hmem : ∀ p ∈ F, (∀ i, p i (Finset.mem_univ i) ∈ T i) ∧
        ∏ i : Fin (k+1), p i (Finset.mem_univ i) = m ∧ p 0 (Finset.mem_univ 0) ≤ m := by
      intro p hp
      rw [hF, Finset.mem_filter, Finset.mem_pi] at hp
      obtain ⟨hpi, hprod⟩ := hp
      refine ⟨fun i => hpi i (Finset.mem_univ i), hprod, ?_⟩
      have h1 : p 0 (Finset.mem_univ 0) ≤ ∏ i : Fin (k+1), p i (Finset.mem_univ i) :=
        Finset.single_le_prod (fun i _ => hT i _ (hpi i (Finset.mem_univ i))) (Finset.mem_univ 0)
      rw [hprod] at h1
      exact h1
    have hmaps : Set.MapsTo (fun p : (∀ x ∈ (Finset.univ : Finset (Fin (k+1))), ℕ) =>
        p 0 (Finset.mem_univ 0)) (↑F) (↑(Finset.Icc 1 m) : Set ℕ) := by
      intro p hp
      rw [Finset.mem_coe, Finset.mem_Icc]
      obtain ⟨hpi, hprod, hle⟩ := hmem p hp
      exact ⟨hT 0 _ (hpi 0), hle⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hterm : ∀ b ∈ Finset.Icc 1 m,
        (F.filter (fun p => p 0 (Finset.mem_univ 0) = b)).card
          ≤ if b ∣ m then (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k)) (m / b) else 0 := by
      intro b hb
      rw [Finset.mem_Icc] at hb
      by_cases hdvd : b ∣ m
      · rw [if_pos hdvd]
        have hsplit : ∀ p ∈ F, p 0 (Finset.mem_univ 0) *
            (∏ i : Fin k, p i.succ (Finset.mem_univ i.succ)) = m := by
          intro p hp
          have h := (hmem p hp).2.1
          rw [Fin.prod_univ_succ] at h
          exact h
        set φ : (∀ x ∈ (Finset.univ : Finset (Fin (k+1))), ℕ) →
            (∀ x ∈ (Finset.univ : Finset (Fin k)), ℕ) :=
          fun p i _ => p i.succ (Finset.mem_univ i.succ) with hφ
        have hinj : Set.InjOn φ ↑(F.filter (fun p => p 0 (Finset.mem_univ 0) = b)) := by
          intro p hp q hq hpq
          simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
          have hp0 : p 0 (Finset.mem_univ 0) = b := hp.2
          have hq0 : q 0 (Finset.mem_univ 0) = b := hq.2
          have htail : ∀ i : Fin k,
              p i.succ (Finset.mem_univ i.succ) = q i.succ (Finset.mem_univ i.succ) := by
            intro i
            have h2 := congrFun (congrFun hpq i) (Finset.mem_univ i)
            simpa only [hφ] using h2
          funext x hx
          rcases Fin.eq_zero_or_eq_succ x with h | ⟨i, rfl⟩
          · subst h
            rw [hp0, hq0]
          · exact htail i
        have hmap2 : Set.MapsTo φ ↑(F.filter (fun p => p 0 (Finset.mem_univ 0) = b))
            ↑(((Finset.univ : Finset (Fin k)).pi (fun i => T i.succ)).filter
              (fun q => ∏ i : Fin k, q i (Finset.mem_univ i) = m / b)) := by
          intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter, hφ] at hp ⊢
          obtain ⟨hpF, hp0⟩ := hp
          obtain ⟨hpi, hprod, hle⟩ := hmem p hpF
          refine ⟨?_, ?_⟩
          · rw [Finset.mem_pi]
            intro i _
            exact hpi i.succ
          · have hs := hsplit p hpF
            have h1 : b * (∏ i : Fin k, p i.succ (Finset.mem_univ i.succ)) = m := by
              rw [← hp0]; exact hs
            exact Nat.eq_div_of_mul_eq_right (by omega) h1
        calc (F.filter (fun p => p 0 (Finset.mem_univ 0) = b)).card
            = ((F.filter (fun p => p 0 (Finset.mem_univ 0) = b)).image φ).card := by
                rw [Finset.card_image_of_injOn hinj]
          _ ≤ _ := Finset.card_le_card (by
                intro q hq
                rw [Finset.mem_image] at hq
                obtain ⟨p, hp, rfl⟩ := hq
                exact hmap2 hp)
          _ ≤ (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k)) (m / b) := ih (m / b) (fun i => T i.succ) (fun i n hn => hT i.succ n hn)
      · rw [if_neg hdvd]
        have hsplit : ∀ p ∈ F, p 0 (Finset.mem_univ 0) *
            (∏ i : Fin k, p i.succ (Finset.mem_univ i.succ)) = m := by
          intro p hp
          have h := (hmem p hp).2.1
          rw [Fin.prod_univ_succ] at h
          exact h
        have hempty : F.filter (fun p => p 0 (Finset.mem_univ 0) = b) = ∅ := by
          apply Finset.filter_false_of_mem
          intro p hp hp0
          have hs := hsplit p hp
          rw [hp0] at hs
          exact hdvd ⟨∏ i : Fin k, p i.succ (Finset.mem_univ i.succ), by rw [hs]⟩
        rw [hempty]
        simp
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.sum_filter]
    have hset : (Finset.Icc 1 m).filter (fun b => b ∣ m) = m.divisors := by
      ext b
      rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨h1, h2⟩, hd⟩
        exact ⟨hd, by omega⟩
      · rintro ⟨hd, hm0⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm0),
          Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd⟩, hd⟩
    rw [hset]
    have hbij : (∑ b ∈ m.divisors, (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k)) (m / b)) = ∑ d ∈ m.divisors, (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k)) d := by
      refine Finset.sum_bij' (fun b _ => m / b) (fun d _ => m / d) ?_ ?_ ?_ ?_ ?_
      · intro b hb
        exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.1 hb).1,
          (Nat.mem_divisors.1 hb).2⟩
      · intro d hd
        exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.1 hd).1,
          (Nat.mem_divisors.1 hd).2⟩
      · intro b hb
        exact Nat.div_div_self (Nat.mem_divisors.1 hb).1 (Nat.mem_divisors.1 hb).2
      · intro d hd
        exact Nat.div_div_self (Nat.mem_divisors.1 hd).1 (Nat.mem_divisors.1 hd).2
      · intro b hb
        rfl
    rw [hbij]
    have hstep : (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k+1))) m = ∑ d ∈ m.divisors, (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k)) d := by
      simp only [pow_succ, ArithmeticFunction.mul_zeta_apply]
    rw [hstep]

/-- PROVED, page 268, the display `F_i(s, χ) = Π_{j ∈ J_i} f_j(s, χ) = Σ_{n ≤ M_i} b_i(n) χ(n) n^{-s}`
with `b_i(n) ≪ d₂₀(n)`: multiplying out the Dirichlet polynomials `f_j` of (3.6), `j ∈ J`, gives
one Dirichlet polynomial supported on `n ≤ 2^{|J|} Π_{j ∈ J} N_j`, with coefficients
independent of `χ` and `s` and at most `d₂₀(n) (1 + log n)`; the factor `1 + log n` comes from
`a₁(n) = log n` and is the `L` of the proof. -/
theorem FJ_poly_leaf_S9 (Nv : Fin 20 → ℝ) (J : Finset (Fin 20)) :
    ∃ b : ℕ → ℂ, (∀ n, ‖b n‖ ≤ ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 20)) n : ℝ) * (1 + Real.log n)) ∧
      ∀ X : ℕ, (2 : ℝ) ^ J.card * ∏ j ∈ J, Nv j ≤ X →
        ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ),
          FJ311 Nv J χ s = ∑ n ∈ Finset.Icc 1 X, b n * χ n * (n : ℂ) ^ (-s) := by
  classical
  set T : Fin 20 → Finset ℕ := fun j => if j ∈ J then dyad (Nv j) else {1} with hT
  set W : Fin 20 → ℕ → ℂ := fun j n => if j ∈ J then aj (j.val + 1) n else 1 with hW
  set Bc : Fin 20 → ℕ := fun j => if j ∈ J then ⌊2 * Nv j⌋₊ else 1 with hBc
  set bFJ : ℕ → ℂ := fun m =>
      ∑ p ∈ ((Finset.univ : Finset (Fin 20)).pi T).filter
        (fun p => ∏ i : Fin 20, p i (Finset.mem_univ i) = m),
        ∏ i : Fin 20, W i (p i (Finset.mem_univ i)) with hbFJ
  have hWdef : ∀ j n, W j n = if j ∈ J then aj (j.val + 1) n else 1 := by
    intro j n; rw [hW]
  have hT1 : ∀ j, ∀ n ∈ T j, 1 ≤ n := by
    intro j n hn
    by_cases hj : j ∈ J
    · rw [hT] at hn
      simp only [if_pos hj] at hn
      exact (mvFJ_mem_dyad hn).1
    · rw [hT] at hn
      simp only [if_neg hj, Finset.mem_singleton] at hn
      omega
  have hTle : ∀ j, ∀ n ∈ T j, n ≤ Bc j := by
    intro j n hn
    by_cases hj : j ∈ J
    · rw [hT] at hn
      simp only [if_pos hj] at hn
      rw [hBc]
      simp only [if_pos hj]
      exact (mvFJ_mem_dyad hn).2
    · rw [hT] at hn
      simp only [if_neg hj, Finset.mem_singleton] at hn
      rw [hBc]
      simp only [if_neg hj]
      omega
  refine ⟨bFJ, ?hbound, ?hid⟩
  · intro m
    by_cases hm0 : m = 0
    · rw [hm0]
      have hempty : ((Finset.univ : Finset (Fin 20)).pi T).filter
          (fun p => ∏ i : Fin 20, p i (Finset.mem_univ i) = 0) = ∅ := by
        apply Finset.filter_false_of_mem
        intro p hp
        rw [Finset.mem_pi] at hp
        have h1 : 1 ≤ ∏ i : Fin 20, p i (Finset.mem_univ i) :=
          Finset.one_le_prod' (fun i _ => hT1 i _ (hp i (Finset.mem_univ i)))
        intro hcon
        rw [hcon] at h1
        omega
      have hb0 : bFJ 0 = 0 := by
        simp only [hbFJ, hempty, Finset.sum_empty]
      rw [hb0, mvFJ_dk313_zero 20 (by norm_num)]
      simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm0
      have hcard := mvFJ_card_le_dk 20 m T hT1
      have hlog0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1)
      calc ‖bFJ m‖ ≤ ∑ p ∈ ((Finset.univ : Finset (Fin 20)).pi T).filter
              (fun p => ∏ i : Fin 20, p i (Finset.mem_univ i) = m),
              ‖∏ i : Fin 20, W i (p i (Finset.mem_univ i))‖ := by
            rw [hbFJ]
            exact norm_sum_le _ _
        _ ≤ ∑ p ∈ ((Finset.univ : Finset (Fin 20)).pi T).filter
              (fun p => ∏ i : Fin 20, p i (Finset.mem_univ i) = m), (1 + Real.log m) := by
            apply Finset.sum_le_sum
            intro p hp
            rw [Finset.mem_filter, Finset.mem_pi] at hp
            obtain ⟨hpi, hprod⟩ := hp
            refine mvFJ_norm_prod_W J W hWdef m hm1 p ?_ ?_
            · intro i
              exact hT1 i _ (hpi i (Finset.mem_univ i))
            · intro i
              have h1 : p i (Finset.mem_univ i) ≤ ∏ j : Fin 20, p j (Finset.mem_univ j) :=
                Finset.single_le_prod (fun j _ => hT1 j _ (hpi j (Finset.mem_univ j)))
                  (Finset.mem_univ i)
              rw [hprod] at h1
              exact h1
        _ = ((((Finset.univ : Finset (Fin 20)).pi T).filter
              (fun p => ∏ i : Fin 20, p i (Finset.mem_univ i) = m)).card : ℝ) *
              (1 + Real.log m) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 20)) m : ℝ) * (1 + Real.log m) := by
            have hc : ((((Finset.univ : Finset (Fin 20)).pi T).filter
                (fun p => ∏ i : Fin 20, p i (Finset.mem_univ i) = m)).card : ℝ)
                ≤ ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 20)) m : ℝ) := by exact_mod_cast hcard
            have hpos : (0 : ℝ) ≤ 1 + Real.log m := by linarith
            exact mul_le_mul_of_nonneg_right hc hpos
  · intro X hX q χ s
    by_cases hneg : ∃ j ∈ J, Nv j < 0
    · obtain ⟨j0, hj0J, hj0⟩ := hneg
      have hfl : ⌊2 * Nv j0⌋₊ = 0 := by
        rw [Nat.floor_eq_zero]
        linarith
      have hdyad : dyad (Nv j0) = ∅ := by
        simp [dyad, hfl]
      have hTj0 : T j0 = ∅ := by
        rw [hT]
        simp only [if_pos hj0J]
        exact hdyad
      have hpi0 : ((Finset.univ : Finset (Fin 20)).pi T) = ∅ := by
        rw [Finset.pi_eq_empty]
        exact ⟨j0, Finset.mem_univ j0, hTj0⟩
      have hbzero : ∀ m, bFJ m = 0 := by
        intro m
        rw [hbFJ]
        simp only [hpi0, Finset.filter_empty, Finset.sum_empty]
      have hfj0 : FJ311 Nv J χ s = 0 := by
        unfold FJ311
        rw [Finset.prod_eq_zero_iff]
        exact ⟨j0, hj0J, by unfold fj; rw [hdyad, Finset.sum_empty]⟩
      rw [hfj0]
      have hsum0 : (∑ n ∈ Finset.Icc 1 X, bFJ n * χ n * (n : ℂ) ^ (-s)) = 0 := by
        apply Finset.sum_eq_zero
        intro n _
        rw [hbzero n, zero_mul, zero_mul]
      rw [hsum0]
    · push_neg at hneg
      have hLHS : (∏ j ∈ (Finset.univ : Finset (Fin 20)),
            ∑ n ∈ T j, W j n * χ n * (n : ℂ) ^ (-s)) = FJ311 Nv J χ s := by
        have h1 : (∏ j ∈ (Finset.univ : Finset (Fin 20)),
              ∑ n ∈ T j, W j n * χ n * (n : ℂ) ^ (-s))
            = ∏ j ∈ J, ∑ n ∈ T j, W j n * χ n * (n : ℂ) ^ (-s) :=
          (Finset.prod_subset (Finset.subset_univ J) (fun x _ hxJ => by
            rw [hT, hW]
            simp only [if_neg hxJ]
            simp)).symm
        rw [h1]
        unfold FJ311
        refine Finset.prod_congr rfl (fun j hj => ?_)
        rw [hT, hW]
        simp only [if_pos hj]
        rfl
      have hcoeff : ∀ m, (∑ p ∈ ((Finset.univ : Finset (Fin 20)).pi T).filter
            (fun p => ∏ x ∈ (Finset.univ : Finset (Fin 20)).attach, p x x.2 = m),
            ∏ x ∈ (Finset.univ : Finset (Fin 20)).attach, W x (p x x.2)) = bFJ m := by
        intro m
        rw [hbFJ]
        have hfilter : ((Finset.univ : Finset (Fin 20)).pi T).filter
              (fun p => ∏ x ∈ (Finset.univ : Finset (Fin 20)).attach, p x x.2 = m)
            = ((Finset.univ : Finset (Fin 20)).pi T).filter
              (fun p => ∏ i : Fin 20, p i (Finset.mem_univ i) = m) := by
          apply Finset.filter_congr
          intro p _
          rw [mvFJ_prod_attach_univ (p := p)]
        rw [hfilter]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [← Finset.prod_attach (f := fun i : Fin 20 => W i (p i (Finset.mem_univ i)))]
      have hdirpoly := mvFJ_prod_dirpoly (s := (Finset.univ : Finset (Fin 20))) T Bc
        (fun i n hn => ⟨hT1 i n hn, hTle i n hn⟩) W χ s
      rw [← hLHS, hdirpoly]
      have hstep1 : (∑ m ∈ Finset.Icc 1 (∏ i ∈ (Finset.univ : Finset (Fin 20)), Bc i),
            (∑ p ∈ ((Finset.univ : Finset (Fin 20)).pi T).filter
              (fun p => ∏ x ∈ (Finset.univ : Finset (Fin 20)).attach, p x x.2 = m),
              ∏ x ∈ (Finset.univ : Finset (Fin 20)).attach, W x (p x x.2)) * χ m *
              (m : ℂ) ^ (-s))
          = ∑ m ∈ Finset.Icc 1 (∏ i ∈ (Finset.univ : Finset (Fin 20)), Bc i),
              bFJ m * χ m * (m : ℂ) ^ (-s) :=
        Finset.sum_congr rfl (fun m _ => by rw [hcoeff m])
      rw [hstep1]
      have hMle : (∏ j ∈ (Finset.univ : Finset (Fin 20)), Bc j) ≤ X := by
        have hcast : ((∏ j ∈ (Finset.univ : Finset (Fin 20)), Bc j : ℕ) : ℝ)
            = ∏ j ∈ (Finset.univ : Finset (Fin 20)), ((Bc j : ℕ) : ℝ) := by
          push_cast
          ring
        have h1 : (∏ j ∈ (Finset.univ : Finset (Fin 20)), ((Bc j : ℕ) : ℝ))
            = ∏ j ∈ J, ((Bc j : ℕ) : ℝ) :=
          (Finset.prod_subset (Finset.subset_univ J) (fun x _ hxJ => by
            rw [hBc]
            simp only [if_neg hxJ]
            norm_num)).symm
        have h2 : (∏ j ∈ J, ((Bc j : ℕ) : ℝ)) ≤ ∏ j ∈ J, (2 * Nv j) := by
          refine mvFJ_prod_le_real J (fun j _ => by positivity) (fun j hj => ?_)
          rw [hBc]
          simp only [if_pos hj]
          exact Nat.floor_le (by linarith [hneg j hj])
        have h3 : (∏ j ∈ J, (2 * Nv j)) = (2 : ℝ) ^ J.card * ∏ j ∈ J, Nv j := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
        have h4 : ((∏ j ∈ (Finset.univ : Finset (Fin 20)), Bc j : ℕ) : ℝ) ≤ (X : ℝ) := by
          rw [hcast, h1]
          exact le_trans (le_trans h2 (le_of_eq h3)) hX
        exact_mod_cast h4
      have hsub : Finset.Icc 1 (∏ j ∈ (Finset.univ : Finset (Fin 20)), Bc j) ⊆
          Finset.Icc 1 X := by
        intro m hm
        rw [Finset.mem_Icc] at hm ⊢
        exact ⟨hm.1, le_trans hm.2 hMle⟩
      have hvan : ∀ m ∈ Finset.Icc 1 X,
          m ∉ Finset.Icc 1 (∏ j ∈ (Finset.univ : Finset (Fin 20)), Bc j) →
          bFJ m * χ m * (m : ℂ) ^ (-s) = 0 := by
        intro m hmX hmNot
        rw [Finset.mem_Icc] at hmX hmNot
        have hmM : (∏ j ∈ (Finset.univ : Finset (Fin 20)), Bc j) < m := by
          by_contra h
          exact hmNot ⟨hmX.1, not_lt.1 h⟩
        have hb0 : bFJ m = 0 := by
          simp only [hbFJ]
          have hempty : ((Finset.univ : Finset (Fin 20)).pi T).filter
              (fun p => ∏ i : Fin 20, p i (Finset.mem_univ i) = m) = ∅ := by
            apply Finset.filter_false_of_mem
            intro p hp
            rw [Finset.mem_pi] at hp
            have hle : ∏ i : Fin 20, p i (Finset.mem_univ i) ≤
                ∏ j ∈ (Finset.univ : Finset (Fin 20)), Bc j :=
              Finset.prod_le_prod' (fun i _ => hTle i _ (hp i (Finset.mem_univ i)))
            intro hcon
            rw [hcon] at hle
            omega
          rw [hempty, Finset.sum_empty]
        rw [hb0, zero_mul, zero_mul]
      rw [Finset.sum_subset hsub hvan]

/-- PROVED, page 268, the coefficient step: if `|b(n)| ≤ d(n) (1 + log n)` then
`Σ_{n ≤ X} (Q + n) |b(n)|² n⁻¹ ≤ (1 + log X)² (Q Σ_{n ≤ X} d(n)² n⁻¹ + Σ_{n ≤ X} d(n)²)`. -/
theorem coeff_sum_bound_S9 (X : ℕ) (Q : ℝ) (hQ : 0 ≤ Q) (b : ℕ → ℂ) (d : ℕ → ℝ)
    (hb : ∀ n, ‖b n‖ ≤ d n * (1 + Real.log n)) :
    ∑ n ∈ Finset.Icc 1 X, (Q + n) * ‖b n‖ ^ 2 * (n : ℝ)⁻¹
      ≤ (1 + Real.log X) ^ 2 * (Q * ∑ n ∈ Finset.Icc 1 X, d n ^ 2 / n +
          ∑ n ∈ Finset.Icc 1 X, d n ^ 2) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hnX : (n : ℝ) ≤ X := by exact_mod_cast (Finset.mem_Icc.mp hn).2
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlogX : Real.log n ≤ Real.log X := Real.log_le_log (by linarith) hnX
  have hb2 : ‖b n‖ ^ 2 ≤ d n ^ 2 * (1 + Real.log X) ^ 2 := by
    have h1 : ‖b n‖ ≤ |d n| * (1 + Real.log X) :=
      le_trans (hb n) (by
        calc d n * (1 + Real.log n) ≤ |d n| * (1 + Real.log n) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
          _ ≤ |d n| * (1 + Real.log X) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
    calc ‖b n‖ ^ 2 ≤ (|d n| * (1 + Real.log X)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = d n ^ 2 * (1 + Real.log X) ^ 2 := by rw [mul_pow, sq_abs]
  have hn0 : (0 : ℝ) < n := by linarith
  have hinv : 0 ≤ (n : ℝ)⁻¹ := by positivity
  calc (Q + n) * ‖b n‖ ^ 2 * (n : ℝ)⁻¹
      ≤ (Q + n) * (d n ^ 2 * (1 + Real.log X) ^ 2) * (n : ℝ)⁻¹ := by
        gcongr
    _ = (1 + Real.log X) ^ 2 * (Q * (d n ^ 2 / n) + d n ^ 2) := by
        field_simp

/-! ### Divisor moments (3.13) of page 266, for the coefficient step -/

/-- `Σ_{n ≤ N} d_k(n)/n ≤ H_N ^ k` for `k ≥ 1`: the second estimate of (3.13), from
`ArithmeticFunction.sum_Ioc_mul_eq_sum_sum` and the convolution `d_{k+1} = d_k * d_1`. -/
private theorem zeta_pow_div_sum_le_S9 (k N : ℕ) (hk : 1 ≤ k) :
    ∑ n ∈ Finset.Icc 1 N,
        (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) n : ℝ) / n
      ≤ (LeanLab.HeathBrown1985.Hn N) ^ k := by
  classical
  have hH0 : (0 : ℝ) ≤ LeanLab.HeathBrown1985.Hn N :=
    LeanLab.HeathBrown1985.Hn_nonneg N
  induction k with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      have hone : ∀ n ∈ Finset.Icc 1 N,
          ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 1) n : ℕ) : ℝ) / n = (n : ℝ)⁻¹ := by
        intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        rw [pow_one, ArithmeticFunction.zeta_apply, if_neg (by omega : n ≠ 0), Nat.cast_one, one_div]
      rw [Finset.sum_congr rfl hone, pow_one]
      rfl
    · have hIccIoc : Finset.Icc 1 N = Finset.Ioc 0 N := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_Ioc]
        omega
      set F : ArithmeticFunction ℝ :=
        ⟨fun n => (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) n : ℝ) / n,
          by simp⟩ with hF
      set G : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ)⁻¹, by simp⟩ with hG
      have hFapp : ∀ n, F n = (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) n : ℝ) / n :=
        fun n => rfl
      have hGapp : ∀ n, G n = (n : ℝ)⁻¹ := fun n => rfl
      have hFG : ∀ n : ℕ, (F * G) n =
          ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (j + 1)) n : ℕ) : ℝ) / n := by
        intro n
        rcases Nat.eq_zero_or_pos n with hn0 | hnpos
        · subst hn0
          simp
        · have hcast : ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (j + 1)) n : ℕ) : ℝ)
              = ∑ p ∈ n.divisorsAntidiagonal,
                  ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) p.1 : ℕ) : ℝ) := by
            rw [pow_succ, ArithmeticFunction.mul_apply, Nat.cast_sum]
            refine Finset.sum_congr rfl (fun p hp => ?_)
            obtain ⟨hprod, -⟩ := Nat.mem_divisorsAntidiagonal.mp hp
            have h2 : p.2 ≠ 0 := by
              intro h
              rw [h, mul_zero] at hprod
              omega
            rw [ArithmeticFunction.zeta_apply, if_neg h2]
            simp
          rw [hcast, Finset.sum_div, ArithmeticFunction.mul_apply]
          refine Finset.sum_congr rfl (fun p hp => ?_)
          rw [hFapp p.1, hGapp p.2]
          obtain ⟨hp_prod, -⟩ := Nat.mem_divisorsAntidiagonal.mp hp
          have hn : (n : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := by
            rw [← hp_prod, Nat.cast_mul]
          rw [hn, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
          ring
      have hsum := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum F G N
      calc ∑ n ∈ Finset.Icc 1 N,
              ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (j + 1)) n : ℕ) : ℝ) / n
          = ∑ n ∈ Finset.Ioc 0 N,
              ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (j + 1)) n : ℕ) : ℝ) / n := by
            rw [hIccIoc]
        _ = ∑ n ∈ Finset.Ioc 0 N, (F * G) n := Finset.sum_congr rfl (fun n _ => (hFG n).symm)
        _ = ∑ n ∈ Finset.Ioc 0 N, F n * ∑ m ∈ Finset.Ioc 0 (N / n), G m := hsum
        _ ≤ ∑ n ∈ Finset.Ioc 0 N, F n * LeanLab.HeathBrown1985.Hn N := by
            refine Finset.sum_le_sum (fun n _ => ?_)
            have hFn : 0 ≤ F n := by
              rw [hF]
              simp only [ArithmeticFunction.coe_mk]
              positivity
            refine mul_le_mul_of_nonneg_left ?_ hFn
            have hsub : Finset.Ioc 0 (N / n) ⊆ Finset.Icc 1 N := by
              intro m hm
              simp only [Finset.mem_Ioc, Finset.mem_Icc] at hm ⊢
              exact ⟨hm.1, hm.2.trans (Nat.div_le_self N n)⟩
            have hb : ∑ m ∈ Finset.Ioc 0 (N / n), G m =
                ∑ m ∈ Finset.Ioc 0 (N / n), (m : ℝ)⁻¹ := by
              rw [hG]
              simp only [ArithmeticFunction.coe_mk]
            rw [hb]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)
        _ = LeanLab.HeathBrown1985.Hn N * ∑ n ∈ Finset.Ioc 0 N, F n := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun n _ => mul_comm _ _)
        _ ≤ LeanLab.HeathBrown1985.Hn N *
              LeanLab.HeathBrown1985.Hn N ^ j := by
            refine mul_le_mul_of_nonneg_left ?_ hH0
            have hFsum : ∑ n ∈ Finset.Ioc 0 N, F n =
                ∑ n ∈ Finset.Icc 1 N,
                  ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) n : ℕ) : ℝ) / n := by
              rw [hIccIoc, hF]
              exact Finset.sum_congr rfl (fun n _ => rfl)
            rw [hFsum]
            exact ih hj1
        _ = LeanLab.HeathBrown1985.Hn N ^ (j + 1) := by ring

/-- `Σ_{n ≤ N} d_k(n) ≤ N H_N ^ k` for `k ≥ 1`: the first estimate of (3.13), from the
reciprocal moment. -/
private theorem zeta_pow_sum_le_S9 (k N : ℕ) (hk : 1 ≤ k) :
    ∑ n ∈ Finset.Icc 1 N, ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) n : ℕ) : ℝ)
      ≤ (N : ℝ) * (LeanLab.HeathBrown1985.Hn N) ^ k := by
  have hH0 : (0 : ℝ) ≤ LeanLab.HeathBrown1985.Hn N :=
    LeanLab.HeathBrown1985.Hn_nonneg N
  have hsplit : ∑ n ∈ Finset.Icc 1 N,
      ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) n : ℕ) : ℝ)
      = ∑ n ∈ Finset.Icc 1 N,
        ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) n : ℕ) : ℝ) / n * n := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    field_simp
  rw [hsplit]
  calc ∑ n ∈ Finset.Icc 1 N,
          ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) n : ℕ) : ℝ) / n * n
      ≤ ∑ n ∈ Finset.Icc 1 N,
          ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) n : ℕ) : ℝ) / n * N := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        have hnN : (n : ℝ) ≤ N := by
          have := (Finset.mem_Icc.mp hn).2
          exact_mod_cast this
        have h0 : (0 : ℝ) ≤ ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) n : ℕ) : ℝ) / n :=
          by positivity
        exact mul_le_mul_of_nonneg_left hnN h0
    _ = (N : ℝ) * ∑ n ∈ Finset.Icc 1 N,
          ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) n : ℕ) : ℝ) / n := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun n _ => mul_comm _ _)
    _ ≤ (N : ℝ) * LeanLab.HeathBrown1985.Hn N ^ k :=
        mul_le_mul_of_nonneg_left (zeta_pow_div_sum_le_S9 k N hk) (Nat.cast_nonneg N)

/-- At a prime power the `k`-fold divisor count is a multichoose coefficient. -/
private theorem zeta_pow_prime_pow_S9 (k : ℕ) : ∀ (p e : ℕ), p.Prime →
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) (p ^ e) = k.multichoose e := by
  induction k with
  | zero =>
    intro p e hp
    cases e with
    | zero => simp
    | succ e =>
      have hne : p ^ (e + 1) ≠ 1 := by
        have h1 : 1 < p ^ (e + 1) := Nat.one_lt_pow (by omega) hp.one_lt
        omega
      simp [ArithmeticFunction.one_apply_ne hne]
  | succ k ih =>
    intro p e hp
    rw [pow_succ, ArithmeticFunction.mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    have hsub : ∀ j : ℕ,
        ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) (p ^ j) = k.multichoose j :=
      fun j => ih p j hp
    simp only [hsub]
    rw [Nat.sum_range_multichoose, Nat.multichoose_eq]
    have heq : k + 1 + e - 1 = k + e := by omega
    rw [heq]
    simpa [Nat.add_comm] using (Nat.choose_symm_add (a := k) (b := e))

/-- The ratio recurrence for multichoose coefficients, without division. -/
private theorem multichoose_step_S9 (k e : ℕ) :
    (e + 1) * k.multichoose (e + 1) = (k + e) * k.multichoose e := by
  cases k with
  | zero => cases e <;> simp
  | succ k =>
    simp only [Nat.multichoose_eq]
    have h0 : k + 1 + (e + 1) - 1 = (k + e) + 1 := by omega
    have h1 : k + 1 + e - 1 = k + e := by omega
    rw [h0, h1]
    simpa [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (Nat.add_one_mul_choose_eq (k + e) e).symm

/-- Squaring a multichoose coefficient is dominated by squaring the top index. -/
private theorem multichoose_sq_le_S9 (k e : ℕ) :
    (k.multichoose e) ^ 2 ≤ (k ^ 2).multichoose e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h1 := multichoose_step_S9 k e
    have h2 := multichoose_step_S9 (k ^ 2) e
    have hratio : (k + e) ^ 2 ≤ (e + 1) * (k ^ 2 + e) := by
      have hs : (0 : ℤ) ≤ (e : ℤ) * ((k : ℤ) - 1) ^ 2 := by positivity
      exact_mod_cast (show ((k : ℤ) + e) ^ 2 ≤ ((e : ℤ) + 1) * ((k : ℤ) ^ 2 + e) by nlinarith)
    have hmul := Nat.mul_le_mul_left ((k + e) ^ 2) ih
    have hratio' := Nat.mul_le_mul_right ((k ^ 2).multichoose e) hratio
    have hsquare : (e + 1) ^ 2 * (k.multichoose (e + 1)) ^ 2 =
        (k + e) ^ 2 * (k.multichoose e) ^ 2 := by
      nlinarith [congrArg (fun n : ℕ => n ^ 2) h1]
    have hr : (e + 1) ^ 2 * (k ^ 2).multichoose (e + 1) =
        ((e + 1) * (k ^ 2 + e)) * (k ^ 2).multichoose e := by
      nlinarith [congrArg (fun n : ℕ => (e + 1) * n) h2]
    have htotal : (e + 1) ^ 2 * (k.multichoose (e + 1)) ^ 2 ≤
        (e + 1) ^ 2 * (k ^ 2).multichoose (e + 1) := by
      rw [hsquare, hr]
      exact hmul.trans hratio'
    exact Nat.le_of_mul_le_mul_left htotal (by positivity)

/-- `d_k(n) ^ 2 ≤ d_{k^2}(n)`: the square of the `k`-fold divisor count is dominated by the
`k`-squared fold count. -/
private theorem zeta_pow_sq_le_S9 (k n : ℕ) :
    (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) n) ^ 2
      ≤ ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (k ^ 2)) n := by
  by_cases hn : n = 0
  · subst hn
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp
    · have h1 : ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) 0 = 0 := by
        cases k with
        | zero => omega
        | succ k =>
          rw [pow_succ, ArithmeticFunction.mul_zeta_apply, Nat.divisors_zero, Finset.sum_empty]
      rw [h1]
      simp
  have hmult (j : ℕ) : ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.pow
  have hfactor (j : ℕ) : ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) n =
      ∏ p ∈ n.primeFactors,
        ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) (p ^ n.factorization p) := by
    have h := ArithmeticFunction.IsMultiplicative.multiplicative_factorization
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ j) (hmult j) hn
    simpa only [Finsupp.prod, Nat.support_factorization] using h
  rw [hfactor k, hfactor (k ^ 2), ← Finset.prod_pow]
  refine Finset.prod_le_prod' (fun p hp => ?_)
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [zeta_pow_prime_pow_S9 k p (n.factorization p) hpp,
    zeta_pow_prime_pow_S9 (k ^ 2) p (n.factorization p) hpp]
  exact multichoose_sq_le_S9 k (n.factorization p)

/-- LEAF: page 268, second and third lines of the proof of Proposition 3: Lemma 6 with
`T = H ≥ 1` applied to the Dirichlet polynomial `F_i = Σ_{n ≤ M_i} b_i(n) χ(n) n^{-s}`,
`b_i(n) ≪ d₂₀(n) L`, and the divisor moment bounds (3.13) give
`Σ_{χ≠χ₀} ∫_{T₁}^{T₁+H} |F_i(1/2+it, χ)|² dt ≪ (qH + M_i) L^{c₀}` with `M_i = Π_{j ∈ J_i} N_j`.
The exponent `c₀` of the paper is named `c7` here, since `c0` is already the free exponent of
(3.11). Class HARD. -/
theorem mv_FJ_311_leaf_S9 : ∃ c7 : ℝ, 0 ≤ c7 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (J : Finset (Fin 20)) (T1 H : ℝ),
      N₀ ≤ N → Cond35 N Nv → 1 ≤ H →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.Ioc T1 (T1 + H), ‖FJ311 Nv J χ (1 / 2 + t * Complex.I)‖ ^ 2
        ≤ K * ((q : ℝ) * H + ∏ j ∈ J, Nv j) * Real.log N ^ c7 := by
  classical
  refine ⟨402, by norm_num, 2 * Real.pi ^ 3 * 2 ^ 22 * 32 ^ 402, 3, ?_⟩
  intro N q _ Nv J T1 H hN hC hH
  have hN3 : (3 : ℝ) ≤ N := hN
  set L := Real.log N with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    have h9 := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 < L := by linarith
  set P := ∏ j ∈ J, Nv j with hPdef
  have hcard : J.card ≤ 20 := by simpa using Finset.card_le_univ J
  have hlow : ∀ I : Finset (Fin 20), (1 / 2 : ℝ) ^ 20 ≤ ∏ j ∈ I, Nv j := by
    intro I
    calc (1 / 2 : ℝ) ^ 20 ≤ (1 / 2 : ℝ) ^ I.card :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by simpa using Finset.card_le_univ I)
      _ = ∏ j ∈ I, (1 / 2 : ℝ) := by rw [Finset.prod_const]
      _ ≤ ∏ j ∈ I, Nv j := by
          induction I using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              have hsa : (0 : ℝ) ≤ ∏ j ∈ s, (1 / 2 : ℝ) :=
                Finset.prod_nonneg (fun _ _ => by norm_num)
              have hsb : (0 : ℝ) ≤ ∏ j ∈ s, Nv j :=
                Finset.prod_nonneg (fun j _ => le_trans (by norm_num) (hC.1 j))
              have h1 : (1 / 2 : ℝ) * ∏ j ∈ s, Nv j ≤ Nv a * ∏ j ∈ s, Nv j :=
                mul_le_mul_of_nonneg_right (hC.1 a) hsb
              have h2 : (1 / 2 : ℝ) * ∏ j ∈ s, (1 / 2 : ℝ) = (1 / 2 : ℝ) * ∏ j ∈ s, (1 / 2 : ℝ) :=
                rfl
              linarith
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) (hlow J)
  have hPN : P ≤ 2 ^ 20 * N := by
    have h1 : P * (1 / 2 : ℝ) ^ 20 ≤ P * ∏ j ∈ Jᶜ, Nv j :=
      mul_le_mul_of_nonneg_left (hlow Jᶜ) hP0.le
    rw [hPdef, Finset.prod_mul_prod_compl] at h1
    have h2 := le_trans h1 hC.2.2.1
    have h3 : P = P * (1 / 2 : ℝ) ^ 20 * 2 ^ 20 := by ring
    rw [h3]
    nlinarith
  set X : ℕ := max ⌈(2 : ℝ) ^ J.card * P⌉₊ 2 with hXdef
  have hXcast : (X : ℝ) = max (⌈(2 : ℝ) ^ J.card * P⌉₊ : ℝ) 2 := by
    rw [hXdef, Nat.cast_max]
    norm_num
  have hX1 : (2 : ℝ) ^ J.card * P ≤ X := by
    rw [hXcast]
    exact le_trans (Nat.le_ceil _) (le_max_left _ _)
  have hX2 : (2 : ℝ) ≤ X := by
    rw [hXcast]
    exact le_max_right _ _
  have hX3 : (X : ℝ) ≤ 2 ^ 22 * P := by
    rw [hXcast]
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 ^ J.card * P by positivity)
    have hc2 : (2 : ℝ) ^ J.card ≤ 2 ^ 20 := pow_le_pow_right₀ (by norm_num) hcard
    have hPlow : (1 / 2 : ℝ) ^ 20 ≤ P := hlow J
    have hPinv : (1 : ℝ) ≤ 2 ^ 20 * P := by
      have hm : (2 : ℝ) ^ 20 * (1 / 2 : ℝ) ^ 20 = 1 := by
        rw [← mul_pow]
        norm_num
      nlinarith [hPlow, hP0.le]
    have hc3 : (2 : ℝ) ^ J.card * P + 1 ≤ 2 ^ 22 * P := by nlinarith
    apply max_le
    · linarith
    · nlinarith
  have hlogX : Real.log X ≤ 31 * L := by
    have h1 : (X : ℝ) ≤ 2 ^ 42 * N := by
      calc (X : ℝ) ≤ 2 ^ 22 * P := hX3
        _ ≤ 2 ^ 22 * (2 ^ 20 * N) := by gcongr
        _ = 2 ^ 42 * N := by ring
    have h2 : Real.log X ≤ Real.log (2 ^ 42 * N) := Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    have h9 := Real.log_two_lt_d9
    push_cast at h2
    nlinarith
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  obtain ⟨b, hb, hF⟩ := FJ_poly_leaf_S9 Nv J
  have hLHS : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
      ∫ t in Set.Ioc T1 (T1 + H), ‖FJ311 Nv J χ (1 / 2 + t * Complex.I)‖ ^ 2)
      = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
      ∫ t in Set.Ioc T1 (T1 + H),
        ‖∑ n ∈ Finset.Icc 1 X, b n * χ n * (n : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I))‖ ^ 2 := by
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun t _ => by
      rw [hF X hX1 q χ (1 / 2 + (t : ℂ) * Complex.I)])
  rw [hLHS]
  refine le_trans (mv_poly_gallagher_S9 q X b T1 H hH) ?_
  have hcs := coeff_sum_bound_S9 X ((q : ℝ) * H) (by positivity) b
    (fun n => ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 20) n : ℕ) : ℝ)) hb
  have hsqd : ∀ n : ℕ,
      (((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 20) n : ℕ) : ℝ)) ^ 2
        ≤ ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 400) n : ℕ) : ℝ) := by
    intro n
    have h := zeta_pow_sq_le_S9 20 n
    have h2 : (20 : ℕ) ^ 2 = 400 := by norm_num
    rw [h2] at h
    exact_mod_cast h
  have hS1 : ∑ n ∈ Finset.Icc 1 X,
        (((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 20) n : ℕ) : ℝ)) ^ 2 / n
      ≤ LeanLab.HeathBrown1985.Hn X ^ 400 := by
    refine (Finset.sum_le_sum (fun n hn => ?_)).trans
      (zeta_pow_div_sum_le_S9 400 X (by norm_num))
    have hn0 : (0 : ℝ) < n := by
      have h1 := (Finset.mem_Icc.mp hn).1
      exact_mod_cast (by omega : 0 < n)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hsqd n) (by positivity)
  have hS2 : ∑ n ∈ Finset.Icc 1 X,
        (((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 20) n : ℕ) : ℝ)) ^ 2
      ≤ (X : ℝ) * LeanLab.HeathBrown1985.Hn X ^ 400 :=
    (Finset.sum_le_sum (fun n _ => hsqd n)).trans (zeta_pow_sum_le_S9 400 X (by norm_num))
  have hHnX : LeanLab.HeathBrown1985.Hn X ≤ 1 + Real.log X :=
    LeanLab.HeathBrown1985.Hn_le X
  have hHn0 : (0 : ℝ) ≤ LeanLab.HeathBrown1985.Hn X := LeanLab.HeathBrown1985.Hn_nonneg X
  have hlogle : 1 + Real.log X ≤ 32 * L := by linarith
  have hHle : LeanLab.HeathBrown1985.Hn X ≤ 32 * L := by linarith
  have hHpow : LeanLab.HeathBrown1985.Hn X ^ 400 ≤ (32 * L) ^ 400 :=
    pow_le_pow_left₀ hHn0 hHle 400
  have hlogsq : (1 + Real.log X) ^ 2 ≤ (32 * L) ^ 2 := pow_le_pow_left₀ (by linarith) hlogle 2
  have hQ0 : (0 : ℝ) ≤ (q : ℝ) * H := by positivity
  have hmid : ∑ n ∈ Finset.Icc 1 X, ((q : ℝ) * H + n) * ‖b n‖ ^ 2 * (n : ℝ)⁻¹
      ≤ (1 + Real.log X) ^ 2 * ((q : ℝ) * H * LeanLab.HeathBrown1985.Hn X ^ 400 +
          (X : ℝ) * LeanLab.HeathBrown1985.Hn X ^ 400) := by
    refine hcs.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 : (q : ℝ) * H * (∑ n ∈ Finset.Icc 1 X,
        (((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 20) n : ℕ) : ℝ)) ^ 2 / n)
        ≤ (q : ℝ) * H * LeanLab.HeathBrown1985.Hn X ^ 400 :=
      mul_le_mul_of_nonneg_left hS1 hQ0
    have h2 : (∑ n ∈ Finset.Icc 1 X,
        (((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 20) n : ℕ) : ℝ)) ^ 2)
        ≤ (X : ℝ) * LeanLab.HeathBrown1985.Hn X ^ 400 := hS2
    nlinarith
  refine le_trans (mul_le_mul_of_nonneg_left hmid (by positivity)) ?_
  have hBX : ((q : ℝ) * H + (X : ℝ)) ≤ 2 ^ 22 * ((q : ℝ) * H + P) := by
    have h1 : (X : ℝ) ≤ 2 ^ 22 * P := hX3
    have h2 : (1 : ℝ) ≤ 2 ^ 22 := by norm_num
    nlinarith
  have hHnB : LeanLab.HeathBrown1985.Hn X ^ 400 ≤ (32 * L) ^ 400 := hHpow
  calc 2 * Real.pi ^ 3 * ((1 + Real.log X) ^ 2 *
        ((q : ℝ) * H * LeanLab.HeathBrown1985.Hn X ^ 400 +
          (X : ℝ) * LeanLab.HeathBrown1985.Hn X ^ 400))
      = 2 * Real.pi ^ 3 * ((1 + Real.log X) ^ 2 * LeanLab.HeathBrown1985.Hn X ^ 400) *
          ((q : ℝ) * H + (X : ℝ)) := by ring
    _ ≤ 2 * Real.pi ^ 3 * ((32 * L) ^ 2 * (32 * L) ^ 400) *
          (2 ^ 22 * ((q : ℝ) * H + P)) := by
        have h1 : (1 + Real.log X) ^ 2 * LeanLab.HeathBrown1985.Hn X ^ 400
            ≤ (32 * L) ^ 2 * (32 * L) ^ 400 :=
          mul_le_mul hlogsq hHpow (by positivity) (by positivity)
        have h2 : (0 : ℝ) ≤ 2 * Real.pi ^ 3 := by positivity
        have h3 : (0 : ℝ) ≤ (1 + Real.log X) ^ 2 * LeanLab.HeathBrown1985.Hn X ^ 400 := by
          have := hHn0
          positivity
        have h4 : (0 : ℝ) ≤ (q : ℝ) * H + (X : ℝ) := by positivity
        calc 2 * Real.pi ^ 3 * ((1 + Real.log X) ^ 2 * LeanLab.HeathBrown1985.Hn X ^ 400) *
              ((q : ℝ) * H + (X : ℝ))
            ≤ 2 * Real.pi ^ 3 * ((32 * L) ^ 2 * (32 * L) ^ 400) *
                ((q : ℝ) * H + (X : ℝ)) := by
              gcongr
          _ ≤ 2 * Real.pi ^ 3 * ((32 * L) ^ 2 * (32 * L) ^ 400) *
                (2 ^ 22 * ((q : ℝ) * H + P)) := by
              gcongr
    _ = 2 * Real.pi ^ 3 * 2 ^ 22 * ((32 * L) ^ 402) * ((q : ℝ) * H + P) := by
        rw [← pow_add]
        ring
    _ = 2 * Real.pi ^ 3 * 2 ^ 22 * 32 ^ 402 *
          ((q : ℝ) * H + P) * L ^ (402 : ℝ) := by
        rw [mul_pow]
        have hrw : L ^ (402 : ℝ) = L ^ (402 : ℕ) := by
          rw [show (402 : ℝ) = ((402 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
        rw [hrw]
        ring


/-- PROVED, page 268, last two lines of the proof of Proposition 3: with `a = qH = qN/A`,
`M₁, M₂ ≤ A L^{-c₆}` and `M₁ M₂ ≤ N`,
`(a + M₁)(a + M₂) ≤ 4 q N L^{-E}` once `c₁, c₂, c₆ ≥ E`. -/
theorem prop3_arith_S9 {N : ℕ} {A q L E c1 c2 c6 M1 M2 : ℝ} (hL : 1 ≤ L) (hA : 0 < A)
    (hN : 0 < (N : ℝ)) (hq0 : 0 < q) (hc1 : E ≤ c1) (hc2 : E ≤ c2) (hc6 : E ≤ c6)
    (hq1 : L ^ c2 ≤ q) (hq2 : q ≤ A ^ 2 / N * L ^ (-c1))
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hM1A : M1 ≤ A * L ^ (-c6)) (hM2A : M2 ≤ A * L ^ (-c6))
    (hMM : M1 * M2 ≤ N) :
    (q * (N / A) + M1) * (q * (N / A) + M2) ≤ 4 * (q * N) * L ^ (-E) := by
  have hL0 : 0 < L := by linarith
  have e1 : L ^ (-c1) ≤ L ^ (-E) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have e6 : L ^ (-c6) ≤ L ^ (-E) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have e2 : L ^ (-E) * L ^ c2 ≥ 1 := by
    rw [← Real.rpow_add hL0]
    exact Real.one_le_rpow hL (by linarith)
  have hE0 : 0 < L ^ (-E) := Real.rpow_pos_of_pos hL0 _
  -- a² ≤ qN L^{-E}
  have t1 : (q * (N / A)) * (q * (N / A)) ≤ (q * N) * L ^ (-E) := by
    have : q * N / A ^ 2 ≤ L ^ (-E) := by
      rw [div_le_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_right hq2 hN.le
      have h' : A ^ 2 / N * L ^ (-c1) * N = A ^ 2 * L ^ (-c1) := by field_simp
      rw [h'] at h
      calc q * N ≤ A ^ 2 * L ^ (-c1) := h
        _ ≤ A ^ 2 * L ^ (-E) := mul_le_mul_of_nonneg_left e1 (by positivity)
        _ = L ^ (-E) * A ^ 2 := by ring
    calc (q * (N / A)) * (q * (N / A)) = (q * N) * (q * N / A ^ 2) := by field_simp
      _ ≤ (q * N) * L ^ (-E) := mul_le_mul_of_nonneg_left this (by positivity)
  have tM : ∀ M : ℝ, 0 ≤ M → M ≤ A * L ^ (-c6) → q * (N / A) * M ≤ (q * N) * L ^ (-E) := by
    intro M hM hMA
    calc q * (N / A) * M ≤ q * (N / A) * (A * L ^ (-c6)) :=
          mul_le_mul_of_nonneg_left hMA (by positivity)
      _ = (q * N) * L ^ (-c6) := by field_simp
      _ ≤ (q * N) * L ^ (-E) := mul_le_mul_of_nonneg_left e6 (by positivity)
  have t3 : M1 * M2 ≤ (q * N) * L ^ (-E) := by
    calc M1 * M2 ≤ N := hMM
      _ ≤ N * (L ^ (-E) * L ^ c2) := le_mul_of_one_le_right hN.le e2
      _ ≤ N * (L ^ (-E) * q) := by gcongr
      _ = (q * N) * L ^ (-E) := by ring
  have := tM M1 hM1 hM1A
  have := tM M2 hM2 hM2A
  nlinarith

/-- PROVED from the two LEAFs: Proposition 3 of page 268, `Prop3_311_1122d`. Constants:
`E = 2 (B + c₀ + c₇)`, `c₆, c₁, c₂ ≥ E`, `c₃ = 1`, `K = 2 max(K₆, 0)`, `N₀ = max(N₀', 3)`. -/
theorem prop3_311_of_leaves_S9 : Prop3_311_1122d := by
  intro B _ c0 _
  obtain ⟨c7, hc7, KB, N0B, hMV⟩ := mv_FJ_311_leaf_S9
  set E : ℝ := 2 * (B + c0 + c7) with hEdef
  refine ⟨E, fun c6 hc6 => ⟨E, fun c1 hc1 => ⟨E, fun c2 hc2 => ⟨1, one_pos,
    2 * max KB 0, max N0B 3, ?_⟩⟩⟩⟩
  intro N A lam q _ Nv T1 hN0 hH hC hT1 J1 hJ1 hJ2
  have hN3 : (3 : ℝ) ≤ N := le_trans (le_max_right _ _) hN0
  have hNB : N0B ≤ N := le_trans (le_max_left _ _) hN0
  set L := Real.log N with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hL0 : 0 < L := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨hA1, hA2, _, hq1, hq3, _⟩ := hH
  have hA : 0 < A := lt_of_lt_of_le (by positivity) hA1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hHge : 1 ≤ (N : ℝ) / A := by
    rw [le_div_iff₀ hA, one_mul]
    calc A ≤ (N : ℝ) ^ (2 / 3 : ℝ) := hA2
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = N := Real.rpow_one _
  have hpos : ∀ J : Finset (Fin 20), 0 ≤ ∏ j ∈ J, Nv j :=
    fun J => Finset.prod_nonneg (fun j _ => le_trans (by norm_num) (hC.1 j))
  have hMM : (∏ j ∈ J1, Nv j) * ∏ j ∈ J1ᶜ, Nv j ≤ N := by
    rw [Finset.prod_mul_prod_compl]; exact hC.2.2.1
  have h1 := hMV N q Nv J1 T1 (N / A) hNB hC hHge
  have h2 := hMV N q Nv J1ᶜ T1 (N / A) hNB hC hHge
  have hcs := cauchy_311_leaf_S9 Nv q J1 T1 (N / A)
  set K' := max KB 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  set M1 := ∏ j ∈ J1, Nv j
  set M2 := ∏ j ∈ J1ᶜ, Nv j
  have hLc7 : 0 ≤ L ^ c7 := (Real.rpow_pos_of_pos hL0 _).le
  have b1 : KB * ((q : ℝ) * (N / A) + M1) * L ^ c7 ≤ K' * ((q : ℝ) * (N / A) + M1) * L ^ c7 := by
    gcongr
    · have := hpos J1; positivity
    · exact le_max_left _ _
  have b2 : KB * ((q : ℝ) * (N / A) + M2) * L ^ c7 ≤ K' * ((q : ℝ) * (N / A) + M2) * L ^ c7 := by
    gcongr
    · have := hpos J1ᶜ; positivity
    · exact le_max_left _ _
  have har := prop3_arith_S9 (N := N) (q := (q : ℝ)) (L := L) (E := E) hL hA hNpos hq0
    hc1 hc2 hc6 hq1 hq3 (hpos J1) (hpos J1ᶜ) hJ1 hJ2 hMM
  have hX1 : 0 ≤ (q : ℝ) * (N / A) + M1 := by have := hpos J1; positivity
  have hX2 : 0 ≤ (q : ℝ) * (N / A) + M2 := by have := hpos J1ᶜ; positivity
  refine le_trans hcs ?_
  calc _ ≤ Real.sqrt (K' * ((q : ℝ) * (N / A) + M1) * L ^ c7) *
        Real.sqrt (K' * ((q : ℝ) * (N / A) + M2) * L ^ c7) := by
        gcongr
        · exact le_trans h1 b1
        · exact le_trans h2 b2
    _ = Real.sqrt ((K' * L ^ c7) ^ 2 *
          (((q : ℝ) * (N / A) + M1) * ((q : ℝ) * (N / A) + M2))) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; ring
    _ = K' * L ^ c7 * Real.sqrt (((q : ℝ) * (N / A) + M1) * ((q : ℝ) * (N / A) + M2)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    _ ≤ K' * L ^ c7 * Real.sqrt (4 * ((q : ℝ) * N) * L ^ (-E)) := by
        gcongr
    _ = 2 * K' * ((q : ℝ) * N) ^ (1 / 2 : ℝ) * L ^ (-B - c0) := by
        have hqN : (0 : ℝ) ≤ (q : ℝ) * N := by positivity
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
        have : L ^ c7 * L ^ (-E * (1 / 2)) = L ^ (-B - c0) := by
          rw [← Real.rpow_add hL0]; congr 1; rw [hEdef]; ring
        calc K' * L ^ c7 * (2 * ((q : ℝ) * N) ^ (1 / 2 : ℝ) * L ^ (-E * (1 / 2)))
            = 2 * K' * ((q : ℝ) * N) ^ (1 / 2 : ℝ) * (L ^ c7 * L ^ (-E * (1 / 2))) := by ring
          _ = _ := by rw [this]

/-- The LEAF `prop3_311_leaf_1122d` of SPLIT_eq311_1122d.lean, wired through the split. -/
theorem prop3_311_split_S9 : Prop3_311_1122d := prop3_311_of_leaves_S9

end

end LeanLab.Zhan1991

#print axioms LeanLab.Zhan1991.prop3_arith_S9
#print axioms LeanLab.Zhan1991.prop3_311_of_leaves_S9
#print axioms LeanLab.Zhan1991.mv_poly_gallagher_S9
#print axioms LeanLab.Zhan1991.FJ_poly_leaf_S9
#print axioms LeanLab.Zhan1991.coeff_sum_bound_S9
#print axioms LeanLab.Zhan1991.mv_FJ_311_leaf_S9
#print axioms LeanLab.Zhan1991.prop3_311_of_leaves_S9
#print axioms LeanLab.Zhan1991.cauchy_311_leaf_S9
#print axioms LeanLab.Zhan1991.prop3_311_split_S9
