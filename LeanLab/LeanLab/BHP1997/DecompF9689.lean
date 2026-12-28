/-
SPLIT of `s208b_leaf_rough_long_32` for FREE-nv-1 task9689.

The argument on pages 20 and 21 first estimates the Dirichlet polynomial with von Mangoldt
weights by a contour shift. It then passes to prime weights and decomposes the rough polynomial
into prime products. Partial summation over the last prime and summation over the number of
prime factors give the square-root saving with every prescribed logarithmic power.

This new file isolates those three estimates as LEAF lemmas. The assembly has the exact target
statement and contains no sorry. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.S208bLemma32LongFactorSplit
import LeanLab.BHP1997.ContourDecay11051
import LeanLab.BHP1997.S208RoughLowHeight

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- Range-filter sums with strict lower and closed upper real bounds are integer `Ioc` sums. -/
private lemma f9689_sum_filter_eq_Ioc (N N' : ℝ) (hN : 0 ≤ N) (hN' : 0 ≤ N') (f : ℕ → ℂ) :
    ∑ n ∈ (Finset.range (⌊N'⌋₊ + 1)).filter
        (fun n : ℕ => N < (n : ℝ) ∧ (n : ℝ) ≤ N'), f n
      = ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊N'⌋₊, f n := by
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨hr, hNn, hnN'⟩
    have h2 : n ≤ ⌊N'⌋₊ := (Nat.le_floor_iff hN').mpr hnN'
    have h1 : ⌊N⌋₊ < n := (Nat.floor_lt hN).mpr hNn
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, (Nat.floor_lt hN).mp h1, ?_⟩
    · exact Nat.lt_succ_of_le h2
    · exact le_trans (by exact_mod_cast h2) (Nat.floor_le hN')

/-- Norm of one von Mangoldt term at the critical line. -/
private lemma f9689_norm_vonMangoldt_term (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) /
        (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖
      ≤ ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) := by
  have hvm := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hvm]
  have hden : ‖(n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = Real.sqrt (n : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < n)]
    have hre : (((1 / 2 : ℂ) + (t : ℂ) * I).re) = (1 / 2 : ℝ) := by simp
    rw [hre, Real.sqrt_eq_rpow]
  rw [hden]
  have hnum : ArithmeticFunction.vonMangoldt n * ‖χ (n : ZMod q)‖ ≤
      ArithmeticFunction.vonMangoldt n := by
    simpa using mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ (n : ZMod q)) hvm
  exact div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)

/-- Norm of one prime term at the critical line. -/
private lemma f9689_norm_prime_term (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ)
    {p : ℕ} (hp : 0 < p) :
    ‖χ (p : ZMod q) / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖
      ≤ 1 / Real.sqrt (p : ℝ) := by
  rw [norm_div]
  have hden : ‖(p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = Real.sqrt (p : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos hp]
    have hre : (((1 / 2 : ℂ) + (t : ℂ) * I).re) = (1 / 2 : ℝ) := by simp
    rw [hre, Real.sqrt_eq_rpow]
  rw [hden]
  exact div_le_div_of_nonneg_right (DirichletCharacter.norm_le_one χ (p : ZMod q))
    (Real.sqrt_nonneg _)

/-- Eventual domination of any fixed power of `L` by `exp (L^(9/10) / 2)`. -/
private lemma f9689_eventually_exp_dominates (r : ℝ) :
    ∀ᶠ L : ℝ in Filter.atTop,
      1 ≤ L ∧
        2 * Real.log 2 ≤ L ^ ((9 / 10 : ℝ)) ∧
        6 * Real.sqrt 2 * L ^ (r + 1) ≤
          Real.exp (L ^ ((9 / 10 : ℝ)) / 2) := by
  have hc : (0 : ℝ) < 1 / (6 * Real.sqrt 2) := by positivity
  have hlittle : (fun y : ℝ => y ^ ((r + 1) * (10 / 9 : ℝ))) =o[Filter.atTop]
      fun y : ℝ => Real.exp ((1 / 2 : ℝ) * y) :=
    isLittleO_rpow_exp_pos_mul_atTop _ (by norm_num : (0 : ℝ) < 1 / 2)
  have hb : ∀ᶠ y : ℝ in Filter.atTop,
      ‖y ^ ((r + 1) * (10 / 9 : ℝ))‖ ≤
        (1 / (6 * Real.sqrt 2)) * ‖Real.exp ((1 / 2 : ℝ) * y)‖ :=
    hlittle.bound hc
  have ht : Filter.Tendsto (fun L : ℝ => L ^ ((9 / 10 : ℝ))) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)
  have hlog2 : ∀ᶠ L : ℝ in Filter.atTop, 2 * Real.log 2 ≤ L ^ ((9 / 10 : ℝ)) :=
    ht.eventually (Filter.eventually_ge_atTop (2 * Real.log 2))
  filter_upwards [ht.eventually hb, Filter.eventually_ge_atTop (1 : ℝ), hlog2] with L hLeb hL1 hLlog2
  refine ⟨hL1, hLlog2, ?_⟩
  · have hL0 : (0 : ℝ) ≤ L := by linarith
    have hy0 : (0 : ℝ) ≤ L ^ ((9 / 10 : ℝ)) := Real.rpow_nonneg hL0 _
    have hpow : ((L ^ ((9 / 10 : ℝ))) ^ ((r + 1) * (10 / 9 : ℝ))) = L ^ (r + 1) := by
      rw [← Real.rpow_mul hL0]
      have he : (9 / 10 : ℝ) * ((r + 1) * (10 / 9 : ℝ)) = r + 1 := by ring
      rw [he]
    have hn1 : ‖(L ^ ((9 / 10 : ℝ))) ^ ((r + 1) * (10 / 9 : ℝ))‖ = L ^ (r + 1) := by
      rw [hpow, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0 _)]
    have hn2 : ‖Real.exp ((1 / 2 : ℝ) * L ^ ((9 / 10 : ℝ)))‖ =
        Real.exp (L ^ ((9 / 10 : ℝ)) / 2) := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
      congr 1
      ring
    rw [hn1, hn2] at hLeb
    have hmul := mul_le_mul_of_nonneg_left hLeb (by positivity : (0 : ℝ) ≤ 6 * Real.sqrt 2)
    have hC : (6 * Real.sqrt 2) * (1 / (6 * Real.sqrt 2)) = 1 := by
      field_simp
    calc 6 * Real.sqrt 2 * L ^ (r + 1)
        ≤ (6 * Real.sqrt 2) * ((1 / (6 * Real.sqrt 2)) *
            Real.exp (L ^ ((9 / 10 : ℝ)) / 2)) := hmul
      _ = Real.exp (L ^ ((9 / 10 : ℝ)) / 2) := by rw [← mul_assoc, hC, one_mul]

/-- Non-prime part of the von Mangoldt polynomial over a multiplicative window. -/
private lemma f9689_nonprime_part_bound
    (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ)
    {N N' : ℝ} (hN : 1 ≤ N) (hN' : 1 ≤ N') (hN'2 : N' ≤ 2 * N) :
    ‖∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊N'⌋₊,
        (if n.Prime then (0 : ℂ) else
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) /
            (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖
      ≤ 2 * Real.sqrt 2 * Real.log (2 * N) := by
  have hN0 : 0 ≤ N := by linarith
  have hN'0 : 0 ≤ N' := by linarith
  have hNpos : 0 < N := by linarith
  have hsqrtNpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  set A := ⌊N⌋₊
  set B := ⌊N'⌋₊
  have hB1nat : 1 ≤ B := Nat.le_floor (by exact_mod_cast hN' : ((1 : ℕ) : ℝ) ≤ N')
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1nat
  have hB_le_N' : (B : ℝ) ≤ N' := Nat.floor_le hN'0
  have hB_le : (B : ℝ) ≤ 2 * N := hB_le_N'.trans hN'2
  have hB0 : 0 ≤ (B : ℝ) := by linarith
  have hterm : ∀ n ∈ Finset.Ioc A B,
      ‖(if n.Prime then (0 : ℂ) else
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) /
            (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖
        ≤ (if n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n) / Real.sqrt N := by
    intro n hn
    have hnA : A < n := (Finset.mem_Ioc.mp hn).1
    have hnB : n ≤ B := (Finset.mem_Ioc.mp hn).2
    have hnN : N < (n : ℝ) := (Nat.floor_lt hN0).mp hnA
    have hn1 : 1 ≤ n := by
      have : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt hN0 hnN
      exact_mod_cast this
    by_cases hp : n.Prime
    · simp [hp]
    · simp only [if_neg hp]
      have h1 := f9689_norm_vonMangoldt_term q χ t hn1
      refine h1.trans ?_
      have hvm := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      have hsqrtle : Real.sqrt N ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hnN.le
      exact div_le_div_of_nonneg_left hvm hsqrtNpos hsqrtle
  calc
    ‖∑ n ∈ Finset.Ioc A B, (if n.Prime then (0 : ℂ) else
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) /
            (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖
        ≤ ∑ n ∈ Finset.Ioc A B, ‖(if n.Prime then (0 : ℂ) else
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) /
            (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioc A B,
          (if n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n) / Real.sqrt N :=
        Finset.sum_le_sum hterm
    _ = (∑ n ∈ Finset.Ioc A B,
          (if n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n)) / Real.sqrt N := by
        rw [Finset.sum_div]
    _ ≤ (Chebyshev.psi (B : ℝ) - Chebyshev.theta (B : ℝ)) / Real.sqrt N := by
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
        have hsum_eq : ∑ n ∈ Finset.Ioc A B,
              (if n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n)
            = ∑ n ∈ (Finset.Ioc A B).filter (fun n => ¬ n.Prime),
                ArithmeticFunction.vonMangoldt n := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          by_cases hp : n.Prime <;> simp [hp]
        rw [hsum_eq]
        have hpsi : Chebyshev.psi (B : ℝ) - Chebyshev.theta (B : ℝ)
            = ∑ n ∈ (Finset.Ioc 0 B).filter (fun n => ¬ n.Prime),
                ArithmeticFunction.vonMangoldt n := by
          rw [Chebyshev.psi_sub_theta_eq_sum_not_prime (B : ℝ), Nat.floor_natCast]
        rw [hpsi]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => by
          exact ArithmeticFunction.vonMangoldt_nonneg)
        intro n hn
        obtain ⟨hnI, hnNP⟩ := Finset.mem_filter.mp hn
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, (Finset.mem_Ioc.mp hnI).2⟩, hnNP⟩
        exact lt_of_le_of_lt (Nat.zero_le A) (Finset.mem_Ioc.mp hnI).1
    _ ≤ (2 * Real.sqrt (B : ℝ) * Real.log (B : ℝ)) / Real.sqrt N := by
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact Chebyshev.psi_sub_theta_le hB1
    _ ≤ 2 * Real.sqrt 2 * Real.log (2 * N) := by
        have hlogB : Real.log (B : ℝ) ≤ Real.log (2 * N) := by
          apply Real.log_le_log (by linarith) hB_le
        have hlog2N0 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
        have hsqrtB : Real.sqrt (B : ℝ) ≤ Real.sqrt (2 * N) := Real.sqrt_le_sqrt hB_le
        have hnum : 2 * Real.sqrt (B : ℝ) * Real.log (B : ℝ)
            ≤ 2 * Real.sqrt (2 * N) * Real.log (2 * N) := by
          have h2sqrt : 2 * Real.sqrt (B : ℝ) ≤ 2 * Real.sqrt (2 * N) :=
            mul_le_mul_of_nonneg_left hsqrtB zero_le_two
          exact mul_le_mul h2sqrt hlogB (Real.log_nonneg hB1) (by positivity)
        refine (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)).trans ?_
        have hsqrt2N : Real.sqrt (2 * N) = Real.sqrt 2 * Real.sqrt N := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) N]
        rw [hsqrt2N]
        have hNne : Real.sqrt N ≠ 0 := hsqrtNpos.ne'
        field_simp [hNne]
        ring_nf
        rfl

/-- Variation of the logarithmic weight `1 / log n` on a dyadic window. -/
private lemma f9689_log_inv_variation {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ‖(((Real.log (B : ℝ) : ℝ) : ℂ)⁻¹)‖ +
      ∑ i ∈ Finset.Ico A B,
        ‖(((Real.log ((i + 1 : ℕ) : ℝ) : ℝ) : ℂ)⁻¹) -
          (((Real.log (i : ℝ) : ℝ) : ℂ)⁻¹)‖
      ≤ 2 / Real.log (A : ℝ) := by
  have hAlog : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hlog_pos : ∀ n ∈ Finset.Icc A B, 0 < Real.log (n : ℝ) := by
    intro n hn
    have hn1 : 1 < n := lt_of_lt_of_le (by omega : 1 < A) (Finset.mem_Icc.mp hn).1
    exact Real.log_pos (by exact_mod_cast hn1)
  have hlog_le : ∀ i ∈ Finset.Ico A B,
      Real.log (i : ℝ) ≤ Real.log ((i + 1 : ℕ) : ℝ) := by
    intro i hi
    have hiA : A ≤ i := (Finset.mem_Ico.mp hi).1
    have hi0 : (0 : ℝ) < (i : ℝ) := by
      have : 0 < i := lt_of_lt_of_le (by omega : 0 < A) hiA
      exact_mod_cast this
    exact Real.log_le_log hi0 (by exact_mod_cast Nat.le_succ i)
  have hdiff_norm : ∀ i ∈ Finset.Ico A B,
      ‖(((Real.log ((i + 1 : ℕ) : ℝ) : ℝ) : ℂ)⁻¹) -
          (((Real.log (i : ℝ) : ℝ) : ℂ)⁻¹)‖
        = (Real.log (i : ℝ))⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹ := by
    intro i hi
    have hmemA : i ∈ Finset.Icc A B := by
      have := Finset.mem_Ico.mp hi
      exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    have hmemB : i + 1 ∈ Finset.Icc A B := by
      have := Finset.mem_Ico.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
    have hpi := hlog_pos i hmemA
    have hpi1 := hlog_pos (i + 1) hmemB
    have hsub : (((Real.log ((i + 1 : ℕ) : ℝ) : ℝ) : ℂ)⁻¹) -
          (((Real.log (i : ℝ) : ℝ) : ℂ)⁻¹)
        = ((((Real.log ((i + 1 : ℕ) : ℝ))⁻¹ - (Real.log (i : ℝ))⁻¹ : ℝ)) : ℂ) := by
      push_cast
      ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have hle := hlog_le i hi
    have hineq : (Real.log ((i + 1 : ℕ) : ℝ))⁻¹ ≤ (Real.log (i : ℝ))⁻¹ :=
      inv_anti₀ hpi hle
    rw [abs_of_nonneg (by linarith)]
  have hsum_eq : ∑ i ∈ Finset.Ico A B,
        ((Real.log (i : ℝ))⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)
      = (Real.log (A : ℝ))⁻¹ - (Real.log (B : ℝ))⁻¹ := by
    have h := Finset.sum_Ico_sub (fun j : ℕ => (Real.log (j : ℝ))⁻¹) hAB
    have hneg : ∑ i ∈ Finset.Ico A B,
          ((Real.log (i : ℝ))⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)
        = -(∑ i ∈ Finset.Ico A B,
          ((Real.log ((i + 1 : ℕ) : ℝ))⁻¹ - (Real.log (i : ℝ))⁻¹)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hneg, h]
    ring
  have hsum_abs : ∑ i ∈ Finset.Ico A B,
        ‖(((Real.log ((i + 1 : ℕ) : ℝ) : ℝ) : ℂ)⁻¹) -
          (((Real.log (i : ℝ) : ℝ) : ℂ)⁻¹)‖
      = (Real.log (A : ℝ))⁻¹ - (Real.log (B : ℝ))⁻¹ := by
    rw [← hsum_eq]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact hdiff_norm i hi
  have hB2 : 2 ≤ B := le_trans hA hAB
  have hBpos : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (show 1 < B by omega)
  have hBlog : 0 < Real.log (B : ℝ) := Real.log_pos hBpos
  have hAposR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hBle : Real.log (A : ℝ) ≤ Real.log (B : ℝ) :=
    Real.log_le_log hAposR (by exact_mod_cast hAB)
  have hend : ‖(((Real.log (B : ℝ) : ℝ) : ℂ)⁻¹)‖ = (Real.log (B : ℝ))⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBlog]
  rw [hend, hsum_abs]
  have hinv : (Real.log (B : ℝ))⁻¹ ≤ (Real.log (A : ℝ))⁻¹ := inv_anti₀ hAlog hBle
  calc
    (Real.log (B : ℝ))⁻¹ +
        ((Real.log (A : ℝ))⁻¹ - (Real.log (B : ℝ))⁻¹)
        = (Real.log (A : ℝ))⁻¹ := by ring
    _ ≤ 2 / Real.log (A : ℝ) := by
        rw [div_eq_mul_inv]
        have h1 : (0 : ℝ) ≤ (Real.log (A : ℝ))⁻¹ := inv_nonneg.mpr hAlog.le
        linarith

/-- P0069 page 20, Lemma 5. Norm of one bare von Mangoldt term on the critical line. -/
theorem norm_bare_vonMangoldt_t12925 (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
        (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ =
      ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    Complex.norm_natCast_cpow_of_pos hn, Real.sqrt_eq_rpow]
  congr 2
  simp

/-- P0069 page 20, Lemma 5. The nonprime von Mangoldt mass of a dyadic window,
weighted by the reciprocal square root of the lower endpoint. -/
theorem nonprime_mass_t12925 {N N' : ℝ} (hN : 1 ≤ N) (hNN' : N ≤ N') (hN'2 : N' ≤ 2 * N) :
    ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊N'⌋₊).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n / Real.sqrt N ≤
      2 * Real.sqrt 2 * Real.log (2 * N) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hN'1 : 1 ≤ N' := hN.trans hNN'
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  set B := ⌊N'⌋₊
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast (Nat.le_floor (by exact_mod_cast hN'1 : ((1 : ℕ) : ℝ) ≤ N') : 1 ≤ B)
  have hB2 : (B : ℝ) ≤ 2 * N := (Nat.floor_le (by linarith)).trans hN'2
  rw [← Finset.sum_div, div_le_iff₀ hs]
  calc
    _ ≤ Chebyshev.psi (B : ℝ) - Chebyshev.theta (B : ℝ) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime (B : ℝ), Nat.floor_natCast]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      intro n hn
      obtain ⟨hnI, hnP⟩ := Finset.mem_filter.mp hn
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hnI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) h1, h2⟩, hnP⟩
    _ ≤ 2 * Real.sqrt (B : ℝ) * Real.log (B : ℝ) := Chebyshev.psi_sub_theta_le hB1
    _ ≤ 2 * Real.sqrt (2 * N) * Real.log (2 * N) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB2) zero_le_two)
        (Real.log_le_log (by linarith) hB2) (Real.log_nonneg hB1) (by positivity)
    _ = _ := by
      rw [Real.sqrt_mul zero_le_two]
      ring

/-- P0069 page 20, Lemma 5. Each bare von Mangoldt term in the window is at most
its weight divided by the square root of the lower endpoint. -/
theorem norm_bare_vonMangoldt_le_t12925 (t : ℝ) {N : ℝ} (hN : 0 < N) {n : ℕ}
    (hn : N < (n : ℝ)) :
    ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
        (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
      ArithmeticFunction.vonMangoldt n / Real.sqrt N := by
  rw [norm_bare_vonMangoldt_t12925 t (Nat.cast_pos.mp (hN.trans hn))]
  exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
    (Real.sqrt_pos.mpr hN) (Real.sqrt_le_sqrt hn.le)

/-- P0069 page 20, Lemma 5. Removing the principal character from the von Mangoldt
polynomial costs only the primes dividing the modulus and the nonprime mass. -/
theorem vonMangoldt_principal_difference_t12925 {q : ℕ} (hq : 0 < q) {N N' : ℝ}
    (hN : 1 ≤ N) (hNN' : N ≤ N') (hN'2 : N' ≤ 2 * N) (t : ℝ) :
    ‖(∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊N'⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ q) (n : ZMod q) /
          (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
      ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊N'⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
          (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
      (q.primeFactors.card : ℝ) * (Real.log (2 * N) / Real.sqrt N) +
        2 * Real.sqrt 2 * Real.log (2 * N) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  let S := Finset.Ioc ⌊N⌋₊ ⌊N'⌋₊
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  let f (n : ℕ) : ℂ := ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / (n : ℂ) ^ s
  have hmem : ∀ n ∈ S, N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn
    exact ⟨(Nat.floor_lt hN0.le).mp h1,
      ((Nat.cast_le.mpr h2).trans (Nat.floor_le (hN0.le.trans hNN'))).trans hN'2⟩
  have hdiff : (∑ n ∈ S, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (1 : DirichletCharacter ℂ q) (n : ZMod q) / (n : ℂ) ^ s) - ∑ n ∈ S, f n =
      -∑ n ∈ S.filter (fun n => ¬ n.Coprime q), f n := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hc : n.Coprime q
    · simp [hc, f, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hc)]
    · have hnu : ¬ IsUnit (n : ZMod q) := fun h => hc ((ZMod.isUnit_iff_coprime n q).mp h)
      simp [hc, f, MulChar.map_nonunit _ hnu]
  change ‖(∑ n ∈ S, _) - ∑ n ∈ S, f n‖ ≤ _
  rw [hdiff, norm_neg]
  let P := S.filter (fun n => n.Prime ∧ n ∣ q)
  let R := S.filter (fun n => ¬ n.Prime)
  have hsub : S.filter (fun n => ¬ n.Coprime q) ⊆ P ∪ R := by
    intro n hn
    obtain ⟨hnS, hc⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_union]
    by_cases hp : n.Prime
    · exact Or.inl (Finset.mem_filter.mpr ⟨hnS, hp, hp.dvd_iff_not_coprime.mpr hc⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hnS, hp⟩)
  have hdisj : Disjoint P R := Finset.disjoint_left.mpr fun n h1 h2 =>
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.1
  have hP : ∑ n ∈ P, ArithmeticFunction.vonMangoldt n / Real.sqrt N ≤
      (q.primeFactors.card : ℝ) * (Real.log (2 * N) / Real.sqrt N) := by
    have hcard : P.card ≤ q.primeFactors.card := Finset.card_le_card fun n hn => by
      obtain ⟨_, hp, hd⟩ := Finset.mem_filter.mp hn
      exact hp.mem_primeFactors hd hq.ne'
    calc
      _ ≤ ∑ _n ∈ P, Real.log (2 * N) / Real.sqrt N := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨h1, h2⟩ := hmem n (Finset.mem_filter.mp hn).1
        exact div_le_div_of_nonneg_right
          (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (hN0.trans h1) h2))
          (Real.sqrt_nonneg _)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (div_nonneg (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _))
  calc
    _ ≤ ∑ n ∈ S.filter (fun n => ¬ n.Coprime q), ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ S.filter (fun n => ¬ n.Coprime q),
          ArithmeticFunction.vonMangoldt n / Real.sqrt N :=
      Finset.sum_le_sum fun n hn =>
        norm_bare_vonMangoldt_le_t12925 t hN0 (hmem n (Finset.mem_filter.mp hn).1).1
    _ ≤ ∑ n ∈ P ∪ R, ArithmeticFunction.vonMangoldt n / Real.sqrt N :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
    _ = (∑ n ∈ P, ArithmeticFunction.vonMangoldt n / Real.sqrt N) +
          ∑ n ∈ R, ArithmeticFunction.vonMangoldt n / Real.sqrt N := Finset.sum_union hdisj
    _ ≤ _ := add_le_add hP (nonprime_mass_t12925 hN hNN' hN'2)

/-- P0069 page 20, Lemma 5. The bare von Mangoldt polynomial differs from the
logarithmically weighted prime polynomial by at most the nonprime mass. -/
theorem vonMangoldt_sub_prime_t12925 {N N' : ℝ} (hN : 1 ≤ N) (hNN' : N ≤ N')
    (hN'2 : N' ≤ 2 * N) (t : ℝ) :
    ‖(∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊N'⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
          (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
      ∑ p ∈ (Finset.Ioc ⌊N⌋₊ ⌊N'⌋₊).filter Nat.Prime,
        (Real.log p : ℂ) / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
      2 * Real.sqrt 2 * Real.log (2 * N) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  let S := Finset.Ioc ⌊N⌋₊ ⌊N'⌋₊
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  let f (n : ℕ) : ℂ := ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / (n : ℂ) ^ s
  have hsplit : (∑ n ∈ S, f n) -
      ∑ p ∈ S.filter Nat.Prime, (Real.log p : ℂ) / (p : ℂ) ^ s =
      ∑ n ∈ S.filter (fun n => ¬ n.Prime), f n := by
    rw [← Finset.sum_filter_add_sum_filter_not S Nat.Prime f]
    have hp : ∑ p ∈ S.filter Nat.Prime, f p =
        ∑ p ∈ S.filter Nat.Prime, (Real.log p : ℂ) / (p : ℂ) ^ s :=
      Finset.sum_congr rfl fun p hp => by
        simp only [f, ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
    rw [hp]
    ring
  change ‖(∑ n ∈ S, f n) - ∑ p ∈ S.filter Nat.Prime, _‖ ≤ _
  rw [hsplit]
  calc
    _ ≤ ∑ n ∈ S.filter (fun n => ¬ n.Prime), ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ S.filter (fun n => ¬ n.Prime),
          ArithmeticFunction.vonMangoldt n / Real.sqrt N :=
      Finset.sum_le_sum fun n hn => norm_bare_vonMangoldt_le_t12925 t hN0
        ((Nat.floor_lt hN0.le).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1)
    _ ≤ _ := nonprime_mass_t12925 hN hNN' hN'2

/-- P0069 page 20, Lemma 5. At the rough scale, a quadratic logarithmic error is
absorbed by the square root of the window length times the contour decay. -/
theorem quadratic_log_absorbed_t12925 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ N : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ N →
      N ≤ 2 * x ^ (11 / 20 + ε) →
      100 ≤ Real.log x ∧ Real.exp 1 ≤ N ∧ Real.log (2 * N) ≤ 3 * Real.log x ∧
        100 * Real.log x ^ 2 ≤
          N ^ (1 / 2 : ℝ) * Real.exp (-(Real.log x ^ (1 / 10 : ℝ))) := by
  have hlarge : Filter.Tendsto (fun x : ℝ => Real.exp (Real.log x ^ (9 / 10 : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop)
  have hsmall : Filter.Tendsto (fun x : ℝ => Real.log x ^ (4 / 5 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  obtain ⟨C, hC⟩ := Filter.eventually_atTop.mp
    ((s208_rough_threshold_dominates 3 0 (show (0 : ℝ) < 1 / 4 by norm_num)).and
      ((hlarge.eventually_ge_atTop (Real.exp 1)).and
        ((hsmall.eventually_ge_atTop (4 : ℝ)).and
          (Real.tendsto_log_atTop.eventually_ge_atTop (100 : ℝ)))))
  refine ⟨max 1 C, fun x hx N hN hNY => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  obtain ⟨hdom, hE, h4, hL⟩ := hC x ((le_max_right _ _).trans hx)
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  have hN1 : Real.exp 1 ≤ N := hE.trans hN
  have hN0 : 0 < N := (Real.exp_pos _).trans_le hN1
  simp only [zero_mul, Real.exp_zero, mul_one] at hdom
  refine ⟨hL, hN1, ?_, ?_⟩
  · have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
    have h4Y : 2 * N ≤ 4 * x ^ (11 / 20 + ε) := by linarith
    have hlog4 : Real.log 4 ≤ 4 := Real.log_le_self (by norm_num)
    calc
      _ ≤ Real.log (4 * x ^ (11 / 20 + ε)) := Real.log_le_log (by positivity) h4Y
      _ = Real.log 4 + (11 / 20 + ε) * L := by
        rw [Real.log_mul (by norm_num) hY0.ne', Real.log_rpow hx0]
      _ ≤ 4 + 1 * L := add_le_add hlog4 (mul_le_mul_of_nonneg_right (by linarith) hL0.le)
      _ ≤ 3 * L := by linarith
  · have hsplit : L ^ (9 / 10 : ℝ) = L ^ (4 / 5 : ℝ) * L ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_add hL0]
      norm_num
    have h10 : L ^ (1 / 10 : ℝ) ≤ 1 / 4 * L ^ (9 / 10 : ℝ) := by
      rw [hsplit]
      have := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hL0.le (1 / 10 : ℝ))
      linarith
    have hroot : Real.exp (1 / 2 * L ^ (9 / 10 : ℝ)) ≤ N ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hN0]
      apply Real.exp_le_exp.mpr
      have := Real.log_le_log (Real.exp_pos _) hN
      rw [Real.log_exp] at this
      linarith
    have h3 : L ^ (3 : ℝ) = L * L ^ 2 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    calc
      100 * L ^ 2 ≤ L * L ^ 2 := mul_le_mul_of_nonneg_right hL (sq_nonneg _)
      _ = L ^ (3 : ℝ) := h3.symm
      _ ≤ Real.exp (1 / 4 * L ^ (9 / 10 : ℝ)) := hdom
      _ ≤ Real.exp (1 / 2 * L ^ (9 / 10 : ℝ) + -(L ^ (1 / 10 : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (1 / 2 * L ^ (9 / 10 : ℝ)) * Real.exp (-(L ^ (1 / 10 : ℝ))) :=
        Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hroot (Real.exp_pos _).le

/-- P0069 page 20, Lemma 5. The principal character correction for the von Mangoldt
polynomial is bounded by the square root of the window length times the contour decay. -/
theorem vonMangoldt_difference_saving_t12925 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ N N' : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ N → N ≤ N' → N' ≤ 2 * N →
        N ≤ 2 * x ^ (11 / 20 + ε) → ∀ t : ℝ,
        ‖(∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊N'⌋₊,
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
              (1 : DirichletCharacter ℂ q) (n : ZMod q) /
              (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
          ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊N'⌋₊,
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
              (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          N ^ (1 / 2 : ℝ) * Real.exp (-(Real.log x ^ (1 / 10 : ℝ))) := by
  obtain ⟨C, hC⟩ := quadratic_log_absorbed_t12925 hε hε8
  refine ⟨max 1 C, fun x hx q hq hqQ N N' hN hNN' hN'2 hNY t => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  obtain ⟨hL, hNe, hlogN, habs⟩ := hC x ((le_max_right _ _).trans hx) N hN hNY
  set L := Real.log x
  have hL0 : 0 ≤ L := by linarith
  have hN1 : 1 ≤ N := (Real.one_le_exp zero_le_one).trans hNe
  have hY : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx1 (by linarith)
  have hqX : (q : ℝ) ≤ x := (Nat.cast_le.mpr hqQ).trans <|
    (S64LowExcCharNP.sieveQ_le_sixteenth hY).trans (by
      rw [← Real.rpow_mul (zero_le_one.trans hx1)]
      calc
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = _ := Real.rpow_one _)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcard : (q.primeFactors.card : ℝ) ≤ 2 * L := by
    refine (s208_primeFactors_card_le_log hq).trans ?_
    rw [div_le_iff₀ (by linarith)]
    have := Real.log_le_log (Nat.cast_pos.mpr hq) hqX
    nlinarith
  have hs1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN1
  have hlogN0 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have hterm : Real.log (2 * N) / Real.sqrt N ≤ 3 * L :=
    (div_le_self hlogN0 hs1).trans hlogN
  have hsq2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr (by norm_num)
  refine (vonMangoldt_principal_difference_t12925 hq hN1 hNN' hN'2 t).trans (le_trans ?_ habs)
  calc
    _ ≤ 2 * L * (3 * L) + 2 * 2 * (3 * L) :=
      add_le_add (mul_le_mul hcard hterm (div_nonneg hlogN0 (Real.sqrt_nonneg _)) (by linarith))
        (mul_le_mul (by linarith) hlogN hlogN0 (by norm_num))
    _ ≤ 100 * L ^ 2 := by nlinarith

/-- P0069 page 20, Lemma 5. Below the square root logarithm height cutoff the strong
prime number theorem bounds the logarithmically weighted prime polynomial. -/
theorem theta_twist_low_band_t12925 :
    ∃ b : ℝ, 0 < b ∧ ∃ K X : ℝ, 0 ≤ K ∧ ∀ x : ℝ, X ≤ x →
      ∀ N N' : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ N → N ≤ N' → N' ≤ 2 * N →
      ∀ t : ℝ, 1 ≤ |t| → |t| ≤ Real.exp (b * Real.log x ^ (9 / 20 : ℝ)) →
        ‖∑ p ∈ (Finset.Ioc ⌊N⌋₊ ⌊N'⌋₊).filter Nat.Prime,
          (Real.log p : ℂ) / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * N ^ (1 / 2 : ℝ) / |t| := by
  obtain ⟨c, C, hc, hC, htheta⟩ := s208_theta_root_log_error
  let b := c / 2
  have hb : 0 < b := half_pos hc
  have hlarge : Filter.Tendsto (fun x : ℝ => Real.exp (Real.log x ^ (9 / 10 : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (hlarge.eventually_ge_atTop (Real.exp 1))
  refine ⟨b, hb, 3 + 8 * C, max 1 X, by positivity, ?_⟩
  intro x hx N N' hN hNN' hN'2 t htl htu
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hNe : Real.exp 1 ≤ N := (hX x ((le_max_right _ _).trans hx)).trans hN
  have hN0 : 0 < N := (Real.exp_pos _).trans_le hNe
  have ht : 0 < |t| := zero_lt_one.trans_le htl
  let M := Real.log x ^ (9 / 20 : ℝ)
  let E := C * Real.exp (-(2 * b) * M)
  have hE : 0 ≤ E := by positivity
  have hlocal : ∀ y ∈ Set.Icc N N', |Chebyshev.theta y - y| ≤ E * y := by
    intro y hy
    have hey := hNe.trans hy.1
    have hy0 := (Real.exp_pos _).trans_le hey
    have hlog := Real.log_le_log (Real.exp_pos _) (hN.trans hy.1)
    rw [Real.log_exp] at hlog
    have hM : M ≤ Real.sqrt (Real.log y) := by
      refine le_trans (le_of_eq ?_) (Real.sqrt_le_sqrt hlog)
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0]
      norm_num [M]
    have he : Real.exp (-c * Real.sqrt (Real.log y)) ≤ Real.exp (-(2 * b) * M) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hM hc.le
      dsimp [b]
      linarith
    exact (htheta y hey).trans ((mul_le_mul_of_nonneg_left he (mul_nonneg hC hy0.le)).trans_eq
      (by dsimp [E]; ring))
  have hEt : E * |t| ≤ C / |t| := by
    apply (le_div_iff₀ ht).mpr
    calc
      _ = E * |t| ^ 2 := by ring
      _ ≤ E * Real.exp (b * M) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htu 2) hE
      _ = C * Real.exp (-(2 * b) * M + (b * M + b * M)) := by
        rw [Real.exp_add, Real.exp_add]
        dsimp [E]
        ring
      _ = _ := by
        rw [show -(2 * b) * M + (b * M + b * M) = 0 by ring, Real.exp_zero, mul_one]
  have hbudget : E * (3 + |t|) ≤ 4 * (C / |t|) := by
    calc
      _ ≤ E * (4 * |t|) := mul_le_mul_of_nonneg_left (by linarith) hE
      _ = 4 * (E * |t|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hEt (by norm_num)
  calc
    _ ≤ _ := s208_theta_twist_le hN0 hNN' hN'2 (abs_pos.mp ht) hE hlocal
    _ ≤ 3 * N ^ (1 / 2 : ℝ) / |t| + 2 * (4 * (C / |t|)) * N ^ (1 / 2 : ℝ) :=
      add_le_add le_rfl (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hbudget zero_le_two) (Real.rpow_nonneg hN0.le _))
    _ = _ := by ring

/-- P0069 page 20, Lemma 5. In the lower height band the bare von Mangoldt polynomial
has the contour decay and the reciprocal height decay. -/
theorem vonMangoldt_low_band_t12925 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ b : ℝ, 0 < b ∧ ∃ K X : ℝ, 0 ≤ K ∧ ∀ x : ℝ, X ≤ x →
      ∀ N N' : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ N → N ≤ N' → N' ≤ 2 * N →
        N ≤ 2 * x ^ (11 / 20 + ε) →
      ∀ t : ℝ, 1 ≤ |t| → |t| ≤ Real.exp (b * Real.log x ^ (9 / 20 : ℝ)) →
        ‖∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊N'⌋₊,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
            (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * N ^ (1 / 2 : ℝ) *
            (Real.exp (-(Real.log x ^ (1 / 10 : ℝ))) + 1 / |t|) := by
  obtain ⟨b, hb, K, X, hK, hX⟩ := theta_twist_low_band_t12925
  obtain ⟨Y, hY⟩ := quadratic_log_absorbed_t12925 hε hε8
  refine ⟨b, hb, K + 1, max X Y, by positivity, ?_⟩
  intro x hx N N' hN hNN' hN'2 hNY t htl htu
  obtain ⟨hL, hNe, hlogN, habs⟩ := hY x ((le_max_right _ _).trans hx) N hN hNY
  have hN1 : 1 ≤ N := (Real.one_le_exp zero_le_one).trans hNe
  have hsq2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr (by norm_num)
  have hnon : 2 * Real.sqrt 2 * Real.log (2 * N) ≤
      N ^ (1 / 2 : ℝ) * Real.exp (-(Real.log x ^ (1 / 10 : ℝ))) := by
    refine le_trans ?_ habs
    calc
      _ ≤ 2 * 2 * (3 * Real.log x) :=
        mul_le_mul (by linarith) hlogN (Real.log_nonneg (by linarith)) (by norm_num)
      _ ≤ _ := by nlinarith
  have hprime := hX x ((le_max_left _ _).trans hx) N N' hN hNN' hN'2 t htl htu
  have hroot : 0 ≤ N ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hexp : 0 ≤ Real.exp (-(Real.log x ^ (1 / 10 : ℝ))) := (Real.exp_pos _).le
  have hinv : 0 ≤ 1 / |t| := by positivity
  calc
    _ ≤ _ := norm_le_norm_add_norm_sub' _ _
    _ ≤ K * N ^ (1 / 2 : ℝ) / |t| +
          N ^ (1 / 2 : ℝ) * Real.exp (-(Real.log x ^ (1 / 10 : ℝ))) :=
      add_le_add hprime ((vonMangoldt_sub_prime_t12925 hN1 hNN' hN'2 t).trans hnon)
    _ = N ^ (1 / 2 : ℝ) * (K * (1 / |t|) + Real.exp (-(Real.log x ^ (1 / 10 : ℝ)))) := by
      ring
    _ ≤ N ^ (1 / 2 : ℝ) * ((K + 1) * (1 / |t|) +
          (K + 1) * Real.exp (-(Real.log x ^ (1 / 10 : ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ hroot
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by linarith) hinv
      · exact le_mul_of_one_le_left hexp (by linarith)
    _ = _ := by ring

/-- LEAF: The contour estimate for the von Mangoldt polynomial. On every interval `(N, N']`
with `N' ≤ 2N`, its critical-line norm is bounded by `N^(1/2)` times every negative power of
`Real.log x`, uniformly in the modulus and height ranges. The lower cutoff on `N` supplies the
exponential saving on the vertical contour, while the residue and horizontal contours are
absorbed by the height lower cutoff. -/
theorem LEAF_f9689_vonMangoldt_contour {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ N N' : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ N → N < N' → N' ≤ 2 * N →
        N ≤ 2 * x ^ (11 / 20 + ε) →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ n ∈ (Finset.range (⌊N'⌋₊ + 1)).filter
              (fun n : ℕ => N < (n : ℝ) ∧ (n : ℝ) ≤ N'),
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
              (1 : DirichletCharacter ℂ q) (n : ZMod q) /
              (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * N ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  intro A' hA'
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp
    (f11051_eventually_exp_neg_rpow_le A' (1 / 10) 1 (by norm_num) zero_lt_one)
  obtain ⟨Cₜ, hCₜ⟩ := f11051_height_log_saving A'
  obtain ⟨b, hb, K₁, X₁, hK₁, hlow⟩ := vonMangoldt_low_band_t12925 hε hε8
  obtain ⟨X₂, hdiff⟩ := vonMangoldt_difference_saving_t12925 hε hε8
  -- The remaining input is the contour shift of P0069 page 20 for the bare polynomial
  -- above the height band reached by the strong prime number theorem.
  suffices hhigh : ∃ K₂ X₃ : ℝ, 0 ≤ K₂ ∧ ∀ x : ℝ, X₃ ≤ x →
      ∀ N N' : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ N →
        N < N' → N' ≤ 2 * N → N ≤ 2 * x ^ (11 / 20 + ε) →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| →
        Real.exp (b * Real.log x ^ (9 / 20 : ℝ)) < |t| →
        |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊N'⌋₊,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
            (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K₂ * N ^ (1 / 2 : ℝ) * Real.log x ^ (-A') by
    obtain ⟨K₂, X₃, hK₂, hhigh⟩ := hhigh
    refine ⟨2 * K₁ + K₂ + 1,
      max (Real.exp (max L₀ 1)) (max Cₜ (max X₁ (max X₂ X₃))), ?_⟩
    intro x hx q hq hqQ N N' hN hNN' hN'2 hNY t ht₀ htY
    have hxexp : Real.exp (max L₀ 1) ≤ x := (le_max_left _ _).trans hx
    have hx₀ := (le_max_right _ _).trans hx
    have hxₜ : Cₜ ≤ x := (le_max_left _ _).trans hx₀
    have hxX := (le_max_right _ _).trans hx₀
    have hxY := (le_max_right _ _).trans hxX
    have hlog : max L₀ 1 ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hxexp
    have hL1 : 1 ≤ Real.log x := (le_max_right _ _).trans hlog
    have hL0 : 0 ≤ Real.log x := zero_le_one.trans hL1
    have hvertical : Real.exp (-(Real.log x ^ (1 / 10 : ℝ))) ≤ Real.log x ^ (-A') := by
      simpa only [one_mul] using (hL₀ (Real.log x) ((le_max_left L₀ 1).trans hlog)).2
    have hresidue : 1 / |t| ≤ Real.log x ^ (-A') := hCₜ x hxₜ t ht₀
    have hN0 : 0 ≤ N := ((Real.exp_pos _).trans_le hN).le
    have ht1 : 1 ≤ |t| := (Real.one_le_exp (Real.rpow_nonneg hL0 _)).trans ht₀
    have hroot : 0 ≤ N ^ (1 / 2 : ℝ) := Real.rpow_nonneg hN0 _
    have hsave : 0 ≤ Real.log x ^ (-A') := Real.rpow_nonneg hL0 _
    rw [f9689_sum_filter_eq_Ioc N N' hN0 (hN0.trans hNN'.le)]
    have hbare : ‖∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊N'⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) /
          (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
        (2 * K₁ + K₂) * N ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
      by_cases hband : |t| ≤ Real.exp (b * Real.log x ^ (9 / 20 : ℝ))
      · calc
          _ ≤ _ := hlow x ((le_max_left _ _).trans hxX) N N' hN hNN'.le hN'2 hNY t ht1 hband
          _ ≤ K₁ * N ^ (1 / 2 : ℝ) * (2 * Real.log x ^ (-A')) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK₁ hroot)
          _ = 2 * K₁ * N ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) hroot) hsave
      · exact (hhigh x ((le_max_right _ _).trans hxY) N N' hN hNN' hN'2 hNY t ht₀
          (lt_of_not_ge hband) htY).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hroot) hsave)
    have hcorr := hdiff x ((le_max_left _ _).trans hxY) q hq hqQ N N' hN hNN'.le hN'2 hNY t
    calc
      _ ≤ _ := norm_le_norm_add_norm_sub' _ _
      _ ≤ (2 * K₁ + K₂) * N ^ (1 / 2 : ℝ) * Real.log x ^ (-A') +
            N ^ (1 / 2 : ℝ) * Real.log x ^ (-A') :=
        add_le_add hbare (hcorr.trans (mul_le_mul_of_nonneg_left hvertical hroot))
      _ = _ := by ring
  sorry

/-- LEAF: Removal of higher prime powers and partial summation in the logarithmic weight. If the
von Mangoldt polynomial has the contour bound above, then the unweighted prime polynomial on
the same intervals has the same square-root bound with a different constant and threshold.
Prime powers contribute only lower-order terms, and division by `Real.log p` is handled by
partial summation. -/
theorem LEAF_f9689_prime_from_vonMangoldt {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hΛ : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ N N' : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ N → N < N' → N' ≤ 2 * N →
        N ≤ 2 * x ^ (11 / 20 + ε) →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ n ∈ (Finset.range (⌊N'⌋₊ + 1)).filter
              (fun n : ℕ => N < (n : ℝ) ∧ (n : ℝ) ≤ N'),
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
              (1 : DirichletCharacter ℂ q) (n : ZMod q) /
              (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * N ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ N N' : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ N → N < N' → N' ≤ 2 * N →
        N ≤ 2 * x ^ (11 / 20 + ε) →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊N'⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ N < (n : ℝ) ∧ (n : ℝ) ≤ N'),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) /
              (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * N ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  intro A' hA'
  obtain ⟨K0, C0, hΛb⟩ := hΛ (A' + 2) (by linarith : 0 < A' + 2)
  obtain ⟨X, hXev⟩ := Filter.eventually_atTop.mp (f9689_eventually_exp_dominates (A' + 2))
  refine ⟨4 * (max K0 1 + 1), max C0 (max 1 (Real.exp X)), ?_⟩
  intro x hx q hq1 hqQ N N' hEN hNN' hN'2 hNx t ht1 ht2
  have hxC0 : C0 ≤ x := (le_max_left _ _).trans hx
  have hxsmall : max 1 (Real.exp X) ≤ x := (le_max_right _ _).trans hx
  have hx1 : (1 : ℝ) ≤ x := (le_max_left _ _).trans hxsmall
  have hxExp : Real.exp X ≤ x := (le_max_right _ _).trans hxsmall
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hlog_ge : X ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos X) hxExp
    simpa [Real.log_exp] using h
  obtain ⟨hL1raw, hXlog2raw, hXdomraw⟩ := hXev (Real.log x) hlog_ge
  set L : ℝ := Real.log x with hL
  have hL1 : 1 ≤ L := hL1raw
  have hXlog2 : 2 * Real.log 2 ≤ L ^ ((9 / 10 : ℝ)) := hXlog2raw
  have hXdom : 6 * Real.sqrt 2 * L ^ ((A' + 2) + 1) ≤
      Real.exp (L ^ ((9 / 10 : ℝ)) / 2) := hXdomraw
  have hLpos : 0 < L := by linarith
  have hL0 : 0 ≤ L := by linarith
  set E : ℝ := Real.exp (L ^ ((9 / 10 : ℝ))) with hEdef
  have hE2 : (2 : ℝ) ≤ E := by
    have hpow1 : (1 : ℝ) ≤ L ^ ((9 / 10 : ℝ)) := by
      have := Real.rpow_le_rpow_of_exponent_le hL1 (show (0 : ℝ) ≤ 9 / 10 by norm_num)
      simpa using this
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      norm_num at h
      exact h
    exact hexp1.trans (Real.exp_le_exp.mpr hpow1)
  have hN2 : (2 : ℝ) ≤ N := hE2.trans hEN
  have hN0 : 0 ≤ N := by linarith
  have hNpos : 0 < N := by linarith
  have hN'0 : 0 ≤ N' := by linarith
  have hlogN : L ^ ((9 / 10 : ℝ)) ≤ Real.log N := by
    have h := Real.log_le_log (Real.exp_pos (L ^ ((9 / 10 : ℝ)))) hEN
    simpa [Real.log_exp, hEdef] using h
  have hlog2N : Real.log (2 * N) ≤ 3 * L := by
    have h2Npos : 0 < 2 * N := by linarith
    have hxpow_pos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxpos _
    have h2N_le : 2 * N ≤ 4 * x ^ (11 / 20 + ε) := by nlinarith
    have hlog4 : Real.log 4 ≤ 2 := by
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
        have h := Real.add_one_le_exp (1 : ℝ)
        norm_num at h
        exact h
      have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
        have hm := mul_le_mul hexp1 hexp1 (by norm_num) (by positivity)
        have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]
          norm_num
        linarith
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hexp2
      simpa [Real.log_exp] using h
    have hcoef : 11 / 20 + ε ≤ 1 := by linarith [hε8]
    calc Real.log (2 * N) ≤ Real.log (4 * x ^ (11 / 20 + ε)) := Real.log_le_log h2Npos h2N_le
      _ = Real.log 4 + Real.log (x ^ (11 / 20 + ε)) := by
            rw [Real.log_mul (by norm_num) hxpow_pos.ne']
      _ = Real.log 4 + (11 / 20 + ε) * Real.log x := by rw [Real.log_rpow hxpos]
      _ ≤ 2 + 1 * L := by
            have hmul : (11 / 20 + ε) * Real.log x ≤ 1 * L := by
              rw [hL]
              exact mul_le_mul_of_nonneg_right hcoef (Real.log_nonneg hx1)
            linarith
      _ ≤ 3 * L := by linarith
  set A : ℕ := ⌊N⌋₊ with hAdef
  set B : ℕ := ⌊N'⌋₊ with hBdef
  have hA2 : 2 ≤ A := by simpa [hAdef] using Nat.le_floor hN2
  have hAB : A ≤ B := Nat.floor_le_floor hNN'.le
  have hA_le_N : (A : ℝ) ≤ N := Nat.floor_le hN0
  have hB_le_N' : (B : ℝ) ≤ N' := Nat.floor_le hN'0
  have hB_le_2N : (B : ℝ) ≤ 2 * N := hB_le_N'.trans hN'2
  have hA_ge_half : N / 2 ≤ (A : ℝ) := by
    have hlt := Nat.lt_floor_add_one N
    rw [show (A : ℝ) = (⌊N⌋₊ : ℝ) from by rw [hAdef]]
    linarith
  have hlogA : L ^ ((9 / 10 : ℝ)) / 2 ≤ Real.log (A : ℝ) := by
    have hApos : (0 : ℝ) < (A : ℝ) := by
      have : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
      linarith
    have hlogA_ge : Real.log (N / 2) ≤ Real.log (A : ℝ) :=
      Real.log_le_log (by linarith) hA_ge_half
    have hlogN2 : Real.log (N / 2) = Real.log N - Real.log 2 := by
      rw [Real.log_div hNpos.ne' (by norm_num)]
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith [hlogN, hXlog2, hlogA_ge, hlogN2]
  let R : ℝ := (max K0 1 + 1) * N ^ (1 / 2 : ℝ) * L ^ (-(A' + 2))
  have hRnonneg : 0 ≤ R := by
    dsimp [R]
    have hNpow : 0 ≤ N ^ (1 / 2 : ℝ) := Real.rpow_nonneg hN0 _
    have hLpow : 0 ≤ L ^ (-(A' + 2)) := Real.rpow_nonneg hL0 _
    have hK : 0 ≤ max K0 1 + 1 := by
      have h1 : (0 : ℝ) ≤ max K0 1 := le_trans (by norm_num) (le_max_right K0 1)
      linarith
    positivity
  have hnon_le : 2 * Real.sqrt 2 * Real.log (2 * N) ≤
      N ^ (1 / 2 : ℝ) * L ^ (-(A' + 2)) := by
    have hNhalf : Real.exp (L ^ ((9 / 10 : ℝ)) / 2) ≤ N ^ (1 / 2 : ℝ) := by
      have hsqrt : Real.sqrt (Real.exp (L ^ ((9 / 10 : ℝ)))) =
          Real.exp (L ^ ((9 / 10 : ℝ)) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
        congr 1
        ring
      rw [← hsqrt, ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt hEN
    have hstep : 6 * Real.sqrt 2 * L ≤
        Real.exp (L ^ ((9 / 10 : ℝ)) / 2) * L ^ (-(A' + 2)) := by
      have hLpowpos : 0 < L ^ (-(A' + 2)) := Real.rpow_pos_of_pos hLpos _
      have hm := mul_le_mul_of_nonneg_right hXdom hLpowpos.le
      have heq : (6 * Real.sqrt 2 * L ^ ((A' + 2) + 1)) * L ^ (-(A' + 2)) =
          6 * Real.sqrt 2 * L := by
        have hLpowA : L ^ (A' + 2) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
        rw [Real.rpow_add hLpos (A' + 2) 1, Real.rpow_one,
          Real.rpow_neg hL0 (A' + 2)]
        field_simp [hLpowA]
      calc 6 * Real.sqrt 2 * L =
            (6 * Real.sqrt 2 * L ^ ((A' + 2) + 1)) * L ^ (-(A' + 2)) := heq.symm
        _ ≤ Real.exp (L ^ ((9 / 10 : ℝ)) / 2) * L ^ (-(A' + 2)) := hm
    have h1 : 2 * Real.sqrt 2 * Real.log (2 * N) ≤ 6 * Real.sqrt 2 * L := by
      calc 2 * Real.sqrt 2 * Real.log (2 * N) ≤ 2 * Real.sqrt 2 * (3 * L) :=
            mul_le_mul_of_nonneg_left hlog2N (by positivity)
        _ = 6 * Real.sqrt 2 * L := by ring
    calc 2 * Real.sqrt 2 * Real.log (2 * N) ≤ 6 * Real.sqrt 2 * L := h1
      _ ≤ Real.exp (L ^ ((9 / 10 : ℝ)) / 2) * L ^ (-(A' + 2)) := hstep
      _ ≤ N ^ (1 / 2 : ℝ) * L ^ (-(A' + 2)) :=
            mul_le_mul_of_nonneg_right hNhalf (Real.rpow_nonneg hL0 _)
  set χ : DirichletCharacter ℂ q := 1 with hχdef
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I with hsdef
  let a : ℕ → ℂ := fun m => if m.Prime then
        ((Real.log (m : ℝ) : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ s) else 0
  let f : ℕ → ℂ := fun m => ((Real.log (m : ℝ) : ℂ)⁻¹)
  have hpref : ∀ i : ℕ, A ≤ i → i ≤ B →
      ‖∑ m ∈ (Finset.Ioc A B).filter (fun m => m ≤ i), a m‖ ≤ R := by
    intro i hiA hiB
    have hfilter : (Finset.Ioc A B).filter (fun m => m ≤ i) = Finset.Ioc A i := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      omega
    rw [hfilter]
    by_cases hi : i = A
    · subst i
      rw [Finset.Ioc_self, Finset.sum_empty, norm_zero]
      exact hRnonneg
    · have hA_lt_i : A < i := lt_of_le_of_ne hiA (Ne.symm hi)
      have hA_lt_i' : ⌊N⌋₊ < i := by simpa [hAdef] using hA_lt_i
      have hNi : N < (i : ℝ) := (Nat.floor_lt hN0).mp hA_lt_i'
      have hi_le_2N : (i : ℝ) ≤ 2 * N := by
        have hiB' : (i : ℝ) ≤ (B : ℝ) := by exact_mod_cast hiB
        exact hiB'.trans hB_le_2N
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := by
        have : 1 ≤ i := le_trans (by omega : 1 ≤ A) hiA
        exact_mod_cast this
      have hΛsum : ‖∑ m ∈ Finset.Ioc A i,
            ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ s‖
          ≤ K0 * N ^ (1 / 2 : ℝ) * L ^ (-(A' + 2)) := by
        have h := hΛb x hxC0 q hq1 hqQ N (i : ℝ) hEN hNi hi_le_2N hNx t ht1 ht2
        have hrew : ∑ n ∈ (Finset.range (⌊(i : ℝ)⌋₊ + 1)).filter
              (fun n : ℕ => N < (n : ℝ) ∧ (n : ℝ) ≤ (i : ℝ)),
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                (1 : DirichletCharacter ℂ q) (n : ZMod q) /
                (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
            = ∑ n ∈ Finset.Ioc A i,
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) / (n : ℂ) ^ s := by
          rw [f9689_sum_filter_eq_Ioc N (i : ℝ) hN0 (by positivity)
            (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
              (1 : DirichletCharacter ℂ q) (n : ZMod q) /
              (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))]
          rw [Nat.floor_natCast]
        rw [← hrew]
        simpa [hL, hχdef, hsdef] using h
      have hnon : ‖∑ m ∈ Finset.Ioc A i,
            (if m.Prime then (0 : ℂ) else
              ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ s)‖
          ≤ N ^ (1 / 2 : ℝ) * L ^ (-(A' + 2)) := by
        have hN1 : (1 : ℝ) ≤ N := by linarith
        have h := f9689_nonprime_part_bound q χ t hN1 hi1 hi_le_2N
        have h' : ‖∑ m ∈ Finset.Ioc A i,
              (if m.Prime then (0 : ℂ) else
                ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ s)‖
            ≤ 2 * Real.sqrt 2 * Real.log (2 * N) := by
          simpa [hAdef, hsdef] using h
        exact h'.trans hnon_le
      have hsplit : ∑ m ∈ Finset.Ioc A i, a m
          = (∑ m ∈ Finset.Ioc A i,
              ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ s)
            - ∑ m ∈ Finset.Ioc A i,
              (if m.Prime then (0 : ℂ) else
                ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ s) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        by_cases hp : m.Prime
        · have hlog := ArithmeticFunction.vonMangoldt_apply_prime hp
          simp only [a, hp, if_true]
          rw [hlog]
          ring
        · simp [a, hp]
      rw [hsplit]
      calc ‖(∑ m ∈ Finset.Ioc A i,
              ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ s) -
            ∑ m ∈ Finset.Ioc A i,
              (if m.Prime then (0 : ℂ) else
                ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ s)‖
          ≤ ‖∑ m ∈ Finset.Ioc A i,
              ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ s‖ +
            ‖∑ m ∈ Finset.Ioc A i,
              (if m.Prime then (0 : ℂ) else
                ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ s)‖ :=
            norm_sub_le _ _
        _ ≤ K0 * N ^ (1 / 2 : ℝ) * L ^ (-(A' + 2)) +
              N ^ (1 / 2 : ℝ) * L ^ (-(A' + 2)) := add_le_add hΛsum hnon
        _ ≤ (max K0 1 + 1) * N ^ (1 / 2 : ℝ) * L ^ (-(A' + 2)) := by
            have hfact : 0 ≤ N ^ (1 / 2 : ℝ) * L ^ (-(A' + 2)) :=
              mul_nonneg (Real.rpow_nonneg hN0 _) (Real.rpow_nonneg hL0 _)
            have hKle : K0 + 1 ≤ max K0 1 + 1 := by
              have := le_max_left K0 1
              linarith
            calc K0 * N ^ (1 / 2 : ℝ) * L ^ (-(A' + 2)) +
                  N ^ (1 / 2 : ℝ) * L ^ (-(A' + 2))
                = (K0 + 1) * (N ^ (1 / 2 : ℝ) * L ^ (-(A' + 2))) := by ring
              _ ≤ (max K0 1 + 1) * (N ^ (1 / 2 : ℝ) * L ^ (-(A' + 2))) :=
                  mul_le_mul_of_nonneg_right hKle hfact
              _ = (max K0 1 + 1) * N ^ (1 / 2 : ℝ) * L ^ (-(A' + 2)) := by ring
        _ = R := by dsimp [R]
  have ha_bound : ‖∑ m ∈ Finset.Ioc A B, a m‖ ≤ R := by
    have h := hpref B hAB le_rfl
    have hfilt : (Finset.Ioc A B).filter (fun m => m ≤ B) = Finset.Ioc A B := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      omega
    rwa [hfilt] at h
  have hp_bound : ∀ i ∈ Finset.Ico A B,
      ‖∑ m ∈ (Finset.Ioc A B).filter (fun m => m ≤ i), a m‖ ≤ R :=
    fun i hi => hpref i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2.le
  have hws := LeanLab.BHP1997.Decomp514Abel.weighted_sum_norm_le (s := Finset.Ioc A B)
      (L := A) (U := B)
      (hs := fun m hm => ⟨le_of_lt (Finset.mem_Ioc.mp hm).1, (Finset.mem_Ioc.mp hm).2⟩)
      (f := f) (a := a) (R := R) (ha := ha_bound) (hp := hp_bound)
  have hvar := f9689_log_inv_variation hA2 hAB
  have hvar_le : ‖f B‖ + ∑ i ∈ Finset.Ico A B, ‖f (i + 1) - f i‖ ≤
      4 * L ^ (-(9 / 10 : ℝ)) := by
    have hlogApos : 0 < Real.log (A : ℝ) := by
      have hLpowpos : 0 < L ^ ((9 / 10 : ℝ)) := Real.rpow_pos_of_pos hLpos _
      linarith
    have h1 : 2 / Real.log (A : ℝ) ≤ 2 / (L ^ ((9 / 10 : ℝ)) / 2) := by
      apply div_le_div_of_nonneg_left zero_le_two
      · have hLpowpos : 0 < L ^ ((9 / 10 : ℝ)) := Real.rpow_pos_of_pos hLpos _
        linarith
      · exact hlogA
    have h2 : 2 / (L ^ ((9 / 10 : ℝ)) / 2) = 4 * L ^ (-(9 / 10 : ℝ)) := by
      rw [Real.rpow_neg hL0]
      have hLp : L ^ ((9 / 10 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
      field_simp [hLp]
      ring
    exact hvar.trans (h1.trans_eq h2)
  have hbound : ‖∑ m ∈ Finset.Ioc A B, f m * a m‖ ≤
      4 * (max K0 1 + 1) * N ^ (1 / 2 : ℝ) * L ^ (-A') := by
    calc ‖∑ m ∈ Finset.Ioc A B, f m * a m‖
        ≤ (‖f B‖ + ∑ i ∈ Finset.Ico A B, ‖f (i + 1) - f i‖) * R := hws
      _ ≤ (4 * L ^ (-(9 / 10 : ℝ))) * R := mul_le_mul_of_nonneg_right hvar_le hRnonneg
      _ = 4 * (max K0 1 + 1) * N ^ (1 / 2 : ℝ) *
            (L ^ (-(A' + 2)) * L ^ (-(9 / 10 : ℝ))) := by
            dsimp [R]
            ring
      _ = 4 * (max K0 1 + 1) * N ^ (1 / 2 : ℝ) *
            L ^ (-(A' + 2) + -(9 / 10 : ℝ)) := by
            rw [← Real.rpow_add hLpos]
      _ ≤ 4 * (max K0 1 + 1) * N ^ (1 / 2 : ℝ) * L ^ (-A') := by
            have hpowle : L ^ (-(A' + 2) + -(9 / 10 : ℝ)) ≤ L ^ (-A') := by
              apply Real.rpow_le_rpow_of_exponent_le hL1
              linarith
            have hfac : 0 ≤ 4 * (max K0 1 + 1) * N ^ (1 / 2 : ℝ) := by
              have hK : 0 ≤ max K0 1 + 1 := by
                have h1 : (0 : ℝ) ≤ max K0 1 := le_trans (by norm_num) (le_max_right K0 1)
                linarith
              exact mul_nonneg (mul_nonneg (by norm_num) hK) (Real.rpow_nonneg hN0 _)
            exact mul_le_mul_of_nonneg_left hpowle hfac
  have htarget_eq : ∑ p ∈ (Finset.range (⌊N'⌋₊ + 1)).filter
        (fun n : ℕ => n.Prime ∧ N < (n : ℝ) ∧ (n : ℝ) ≤ N'),
        χ (p : ZMod q) / (p : ℂ) ^ s
      = ∑ m ∈ Finset.Ioc A B, f m * a m := by
    have hstep1 : ∑ p ∈ (Finset.range (⌊N'⌋₊ + 1)).filter
        (fun n : ℕ => n.Prime ∧ N < (n : ℝ) ∧ (n : ℝ) ≤ N'),
        χ (p : ZMod q) / (p : ℂ) ^ s
        = ∑ n ∈ (Finset.range (⌊N'⌋₊ + 1)).filter
            (fun n : ℕ => N < (n : ℝ) ∧ (n : ℝ) ≤ N'),
            (if n.Prime then χ (n : ZMod q) / (n : ℂ) ^ s else 0) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hp : n.Prime <;> by_cases h2 : (N < (n : ℝ) ∧ (n : ℝ) ≤ N') <;>
        simp [hp, h2]
    rw [hstep1, f9689_sum_filter_eq_Ioc N N' hN0 hN'0]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmA : A < m := (Finset.mem_Ioc.mp hm).1
    have hmA' : ⌊N⌋₊ < m := by simpa [hAdef] using hmA
    have hmN : N < (m : ℝ) := (Nat.floor_lt hN0).mp hmA'
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have : m ≤ 1 := by omega
      have : (m : ℝ) ≤ 1 := by exact_mod_cast this
      linarith
    by_cases hp : m.Prime
    · have hlogpos : 0 < Real.log (m : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < m by omega))
      have hlogne : ((Real.log (m : ℝ) : ℝ) : ℂ) ≠ 0 := by
        exact Complex.ofReal_ne_zero.mpr hlogpos.ne'
      have hEq : ((Real.log (m : ℝ) : ℂ)⁻¹) *
          ((Real.log (m : ℝ) : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ s) =
          χ (m : ZMod q) / (m : ℂ) ^ s := by
        field_simp [hlogne]
      simpa [a, f, hp] using hEq.symm
    · simp [a, hp]
  have hgoal_sum : ‖∑ p ∈ (Finset.range (⌊N'⌋₊ + 1)).filter
        (fun n : ℕ => n.Prime ∧ N < (n : ℝ) ∧ (n : ℝ) ≤ N'),
        (1 : DirichletCharacter ℂ q) (p : ZMod q) /
          (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖
      = ‖∑ p ∈ (Finset.range (⌊N'⌋₊ + 1)).filter
        (fun n : ℕ => n.Prime ∧ N < (n : ℝ) ∧ (n : ℝ) ≤ N'),
        χ (p : ZMod q) / (p : ℂ) ^ s‖ := by
    rfl
  rw [hgoal_sum, htarget_eq]
  simpa [hL] using hbound



/-- Multiplicativity of the rough indicator at a prime factor. -/
private lemma f9689_upperRough_prime_mul {P m : ℕ} (hP : P.Prime) (hm : m ≠ 0) (z : ℝ) :
    upperRough (P * m) z = if z ≤ (P : ℝ) then upperRough m z else 0 := by
  have hsplit : (∀ p ∈ (P * m).primeFactors, z ≤ (p : ℝ)) ↔
      (∀ p ∈ P.primeFactors, z ≤ (p : ℝ)) ∧
        ∀ p ∈ m.primeFactors, z ≤ (p : ℝ) := by
    rw [Nat.primeFactors_mul hP.ne_zero hm, Finset.forall_mem_union]
  unfold upperRough
  by_cases hz : z ≤ (P : ℝ)
  · have hA : ∀ p ∈ P.primeFactors, z ≤ (p : ℝ) := by
      intro p hp
      have hpP : p = P := by
        have hmem : p ∈ ({P} : Finset ℕ) := by
          rwa [← Nat.Prime.primeFactors hP]
        simpa using hmem
      rw [hpP]
      exact hz
    rw [if_pos hz]
    by_cases hB : ∀ p ∈ m.primeFactors, z ≤ (p : ℝ)
    · have hboth : ∀ p ∈ (P * m).primeFactors, z ≤ (p : ℝ) :=
        hsplit.mpr ⟨hA, hB⟩
      rw [if_pos hboth, if_pos hB]
    · have hnot : ¬ ∀ p ∈ (P * m).primeFactors, z ≤ (p : ℝ) :=
        fun h => hB (hsplit.mp h).2
      rw [if_neg hnot, if_neg hB]
  · have hnotA : ¬ ∀ p ∈ P.primeFactors, z ≤ (p : ℝ) := by
      intro h
      have hmem : P ∈ P.primeFactors := by rw [Nat.Prime.primeFactors hP]; simp
      exact hz (h P hmem)
    rw [if_neg hz]
    have hnot : ¬ ∀ p ∈ (P * m).primeFactors, z ≤ (p : ℝ) :=
      fun h => hnotA (hsplit.mp h).1
    rw [if_neg hnot]

/-- Reindex a rough sum by the largest prime factor of the integer. -/
private lemma f9689_rough_reindex {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (z : ℝ)
    {a b : ℕ} (ha : 2 ≤ a) :
    ∑ n ∈ Finset.Ioc a b,
        (upperRough n z : ℂ) * χ (n : ZMod q) / (n : ℂ) ^ s
      = ∑ m ∈ Finset.Icc 1 b,
        ((upperRough m z : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ s) *
          ∑ P ∈ Finset.Ioc
            (max (a / m) (max (Nat.ceil z) (m.primeFactors.sup id) - 1)) (b / m),
            (primeWeight P : ℂ) * χ (P : ZMod q) / (P : ℂ) ^ s := by
  let W : ℕ → ℂ := fun n =>
    (upperRough n z : ℂ) * χ (n : ZMod q) / (n : ℂ) ^ s
  have h1 : ∑ n ∈ Finset.Ioc a b, W n =
      ∑ n ∈ Finset.Ioc a b, ∑ x ∈ Finset.Icc 1 b ×ˢ Finset.Icc 1 b,
        (if x.2 * x.1 = n ∧ x.2.Prime ∧ x.1.primeFactors.sup id ≤ x.2
          then W n else 0) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    exact (LeanLab.BHP1997.Rough514.largest_prime_decomp b n (by omega) hn2 (W n)).symm
  rw [h1, Finset.sum_comm]
  have h2 : ∀ x ∈ Finset.Icc 1 b ×ˢ Finset.Icc 1 b,
      ∑ n ∈ Finset.Ioc a b,
        (if x.2 * x.1 = n ∧ x.2.Prime ∧ x.1.primeFactors.sup id ≤ x.2
          then W n else 0)
      = (if x.2 * x.1 ∈ Finset.Ioc a b ∧ x.2.Prime ∧ x.1.primeFactors.sup id ≤ x.2
          then W (x.2 * x.1) else 0) := by
    intro x _
    by_cases hc : x.2 * x.1 ∈ Finset.Ioc a b ∧ x.2.Prime ∧ x.1.primeFactors.sup id ≤ x.2
    · rw [if_pos hc, Finset.sum_eq_single (x.2 * x.1)]
      · rw [if_pos ⟨rfl, hc.2⟩]
      · intro n _ hne
        rw [if_neg (fun h => hne h.1.symm)]
      · intro h
        exact absurd hc.1 h
    · rw [if_neg hc]
      apply Finset.sum_eq_zero
      intro n hn
      rw [if_neg]
      rintro ⟨h, hR⟩
      exact hc ⟨by rw [h]; exact hn, hR⟩
  rw [Finset.sum_congr rfl h2, Finset.sum_product]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmpos : 0 < m := by omega
  have hm0 : m ≠ 0 := by omega
  have hfilter : Finset.Ioc
        (max (a / m) (max (Nat.ceil z) (m.primeFactors.sup id) - 1)) (b / m) =
      (Finset.Icc 1 b).filter
        (fun P => max (a / m) (max (Nat.ceil z) (m.primeFactors.sup id) - 1) < P ∧
          P ≤ b / m) := by
    ext P
    constructor
    · intro hP
      have hP' := Finset.mem_Ioc.mp hP
      have hL0 : 0 ≤ max (a / m) (max (Nat.ceil z) (m.primeFactors.sup id) - 1) :=
        Nat.zero_le _
      have hP1 : 1 ≤ P := by omega
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hP1, hP'.2.trans (Nat.div_le_self b m)⟩, hP'.1, hP'.2⟩
    · intro hP
      obtain ⟨hI, h1, h2⟩ := Finset.mem_filter.mp hP
      exact Finset.mem_Ioc.mpr ⟨h1, h2⟩
  rw [hfilter, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  by_cases hp : P.Prime
  · have hχmul : χ ((P * m : ℕ) : ZMod q) =
        χ (P : ZMod q) * χ (m : ZMod q) := by
      rw [Nat.cast_mul, map_mul]
    have hcpow : ((P * m : ℕ) : ℂ) ^ s =
        (P : ℂ) ^ s * (m : ℂ) ^ s := by
      rw [Nat.cast_mul]
      exact Complex.natCast_mul_natCast_cpow P m s
    have i1 : a < P * m ↔ a / m < P := (Nat.div_lt_iff_lt_mul hmpos).symm
    have i2 : P * m ≤ b ↔ P ≤ b / m := (Nat.le_div_iff_mul_le hmpos).symm
    have hPpos : 0 < P := hp.pos
    by_cases hzP : z ≤ (P : ℝ)
    · have hZle : Nat.ceil z ≤ P := Nat.ceil_le.mpr hzP
      have hrough := f9689_upperRough_prime_mul hp hm0 z
      have hC1_iff : (P * m ∈ Finset.Ioc a b ∧ P.Prime ∧
            m.primeFactors.sup id ≤ P) ↔
          (max (a / m) (max (Nat.ceil z) (m.primeFactors.sup id) - 1) < P ∧
            P ≤ b / m) := by
        rw [Finset.mem_Ioc, i1, i2]
        constructor
        · rintro ⟨⟨h3, h4⟩, -, h5⟩
          refine ⟨max_lt h3 ?_, h4⟩
          have hmaxle : max (Nat.ceil z) (m.primeFactors.sup id) ≤ P :=
            max_le hZle h5
          omega
        · rintro ⟨hlt, h4⟩
          have h3 : a / m < P := lt_of_le_of_lt (le_max_left _ _) hlt
          have hmax2 : max (Nat.ceil z) (m.primeFactors.sup id) - 1 < P :=
            lt_of_le_of_lt (le_max_right _ _) hlt
          have h5 : m.primeFactors.sup id ≤ P := by
            have hle := le_max_right (Nat.ceil z) (m.primeFactors.sup id)
            omega
          exact ⟨⟨h3, h4⟩, hp, h5⟩
      have hW : W (P * m) =
          ((upperRough m z : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ s) *
            (χ (P : ZMod q) / (P : ℂ) ^ s) := by
        dsimp [W]
        rw [hrough, if_pos hzP, hχmul, hcpow]
        have hPne : (P : ℂ) ^ s ≠ 0 :=
          Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hp.ne_zero))
        have hmne : (m : ℂ) ^ s ≠ 0 :=
          Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hm0))
        field_simp [hPne, hmne]
        try ring
      have hpw : (primeWeight P : ℂ) = 1 := by
        unfold primeWeight
        simp [hp]
      by_cases hc : P * m ∈ Finset.Ioc a b ∧ P.Prime ∧ m.primeFactors.sup id ≤ P
      · have hc2 := hC1_iff.mp hc
        rw [if_pos hc, if_pos hc2, hW, hpw]
        ring
      · have hc2 : ¬ (max (a / m) (max (Nat.ceil z) (m.primeFactors.sup id) - 1) < P ∧
            P ≤ b / m) := fun h => hc (hC1_iff.mpr h)
        rw [if_neg hc, if_neg hc2]
        simp
    · have hrough0 : upperRough (P * m) z = 0 := by
        rw [f9689_upperRough_prime_mul hp hm0 z, if_neg hzP]
      have hC2false : ¬ (max (a / m) (max (Nat.ceil z) (m.primeFactors.sup id) - 1) < P ∧
            P ≤ b / m) := by
        rintro ⟨hlt, -⟩
        have hmax2 : max (Nat.ceil z) (m.primeFactors.sup id) - 1 < P :=
          lt_of_le_of_lt (le_max_right _ _) hlt
        have hZle : Nat.ceil z ≤ P := by
          have hle := le_max_left (Nat.ceil z) (m.primeFactors.sup id)
          omega
        exact hzP (Nat.ceil_le.mp hZle)
      rw [if_neg hC2false]
      by_cases hc : P * m ∈ Finset.Ioc a b ∧ P.Prime ∧ m.primeFactors.sup id ≤ P
      · have hW0 : W (P * m) = 0 := by
          dsimp [W]
          rw [hrough0]
          simp
        rw [if_pos hc, hW0, mul_zero]
      · rw [if_neg hc]
        simp
  · have hC1 : ¬ (P * m ∈ Finset.Ioc a b ∧ P.Prime ∧
        m.primeFactors.sup id ≤ P) := fun h => hp h.2.1
    have hpw : (primeWeight P : ℂ) = 0 := by
      unfold primeWeight
      simp [hp]
    rw [if_neg hC1, hpw]
    simp


/-- Norm of one rough term at the critical line. -/
private lemma f9689_norm_rough_term (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (z : ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖(upperRough m z : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ 1 / Real.sqrt (m : ℝ) := by
  have hden : ‖(m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = Real.sqrt (m : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < m)]
    have hre : (((1 / 2 : ℂ) + (t : ℂ) * I).re) = (1 / 2 : ℝ) := by simp
    rw [hre, Real.sqrt_eq_rpow]
  rw [norm_div, norm_mul, hden]
  have hr : ‖(upperRough m z : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold upperRough
    split_ifs <;> norm_num
  have hχ := DirichletCharacter.norm_le_one χ (m : ZMod q)
  have hnum : ‖(upperRough m z : ℂ)‖ * ‖χ (m : ZMod q)‖ ≤ 1 := by
    calc ‖(upperRough m z : ℂ)‖ * ‖χ (m : ZMod q)‖ ≤ 1 * 1 :=
          mul_le_mul hr hχ (norm_nonneg _) zero_le_one
      _ = 1 := by norm_num
  exact div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)

/-- Elementary bound `∑_{m ≤ b} m^(-1/2) ≤ 2 √b`. -/
private lemma f9689_sum_inv_sqrt_le (b : ℕ) :
    ∑ m ∈ Finset.Icc 1 b, (((m : ℝ) ^ (1 / 2 : ℝ))⁻¹) ≤
      2 * Real.sqrt (b : ℝ) := by
  induction b with
  | zero => simp
  | succ b ih =>
      have hins : Finset.Icc 1 (b + 1) = insert (b + 1) (Finset.Icc 1 b) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hins, Finset.sum_insert (by simp)]
      have hroot : (((b + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤
          2 * (Real.sqrt ((b + 1 : ℕ) : ℝ) - Real.sqrt (b : ℝ)) := by
        have hA : 0 < Real.sqrt ((b + 1 : ℕ) : ℝ) := by positivity
        have hB : 0 ≤ Real.sqrt (b : ℝ) := Real.sqrt_nonneg _
        have hsqA : Real.sqrt ((b + 1 : ℕ) : ℝ) ^ 2 = ((b + 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (by positivity)
        have hsqB : Real.sqrt (b : ℝ) ^ 2 = (b : ℝ) :=
          Real.sq_sqrt (by positivity)
        have hAB_le : Real.sqrt ((b + 1 : ℕ) : ℝ) * Real.sqrt (b : ℝ) ≤
            (b : ℝ) + 1 / 2 := by
          have hsq : (Real.sqrt ((b + 1 : ℕ) : ℝ) * Real.sqrt (b : ℝ)) ^ 2 =
              (b : ℝ) * ((b : ℝ) + 1) := by
            rw [mul_pow, hsqA, hsqB]
            push_cast
            ring
          have hnonneg : 0 ≤ Real.sqrt ((b + 1 : ℕ) : ℝ) * Real.sqrt (b : ℝ) := by
            positivity
          have hrhs_nonneg : 0 ≤ (b : ℝ) + 1 / 2 := by positivity
          have hsquare_le : (Real.sqrt ((b + 1 : ℕ) : ℝ) * Real.sqrt (b : ℝ)) ^ 2 ≤
              ((b : ℝ) + 1 / 2) ^ 2 := by
            rw [hsq]
            nlinarith
          exact le_of_sq_le_sq hsquare_le hrhs_nonneg
        have hineq : 1 ≤ 2 * Real.sqrt ((b + 1 : ℕ) : ℝ) *
            (Real.sqrt ((b + 1 : ℕ) : ℝ) - Real.sqrt (b : ℝ)) := by
          have hAA : Real.sqrt ((b + 1 : ℕ) : ℝ) * Real.sqrt ((b + 1 : ℕ) : ℝ) =
              ((b + 1 : ℕ) : ℝ) := by
            rw [← sq, hsqA]
          have hcalc : 2 * Real.sqrt ((b + 1 : ℕ) : ℝ) *
              (Real.sqrt ((b + 1 : ℕ) : ℝ) - Real.sqrt (b : ℝ))
              = 2 * (((b + 1 : ℕ) : ℝ) -
                  Real.sqrt ((b + 1 : ℕ) : ℝ) * Real.sqrt (b : ℝ)) := by
            calc 2 * Real.sqrt ((b + 1 : ℕ) : ℝ) *
                (Real.sqrt ((b + 1 : ℕ) : ℝ) - Real.sqrt (b : ℝ))
                = 2 * (Real.sqrt ((b + 1 : ℕ) : ℝ) *
                    Real.sqrt ((b + 1 : ℕ) : ℝ) -
                    Real.sqrt ((b + 1 : ℕ) : ℝ) * Real.sqrt (b : ℝ)) := by ring
              _ = 2 * (((b + 1 : ℕ) : ℝ) -
                    Real.sqrt ((b + 1 : ℕ) : ℝ) * Real.sqrt (b : ℝ)) := by rw [hAA]
          rw [hcalc]
          push_cast at hAB_le ⊢
          nlinarith
        rw [← Real.sqrt_eq_rpow, inv_eq_one_div, div_le_iff₀ hA]
        calc (1 : ℝ) ≤ 2 * Real.sqrt ((b + 1 : ℕ) : ℝ) *
              (Real.sqrt ((b + 1 : ℕ) : ℝ) - Real.sqrt (b : ℝ)) := hineq
          _ = (2 * (Real.sqrt ((b + 1 : ℕ) : ℝ) - Real.sqrt (b : ℝ))) *
              Real.sqrt ((b + 1 : ℕ) : ℝ) := by ring
      calc (((b + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ))⁻¹ +
            ∑ m ∈ Finset.Icc 1 b, (((m : ℝ) ^ (1 / 2 : ℝ))⁻¹)
          ≤ 2 * (Real.sqrt ((b + 1 : ℕ) : ℝ) - Real.sqrt (b : ℝ)) +
              2 * Real.sqrt (b : ℝ) := add_le_add hroot ih
        _ = 2 * Real.sqrt ((b + 1 : ℕ) : ℝ) := by ring

/-- Dyadic extension of a prime-sum bound from intervals `(N, N']` with `N' ≤ 2 N`
to an arbitrary integer interval `(L, U]`, with the single boundary term `P = B0`. -/
private lemma f9689_dyadic_sum_bound (g : ℕ → ℂ) {B0 : ℕ} {K E0 Xmax : ℝ}
    (hB0 : 0 < B0) (hK : 0 ≤ K) (hE0 : 0 ≤ E0)
    (hblock : ∀ N N' : ℕ, B0 ≤ N → N < N' → N' ≤ 2 * N → (N : ℝ) ≤ Xmax →
      ‖∑ P ∈ Finset.Ioc N N', g P‖ ≤ K * (N : ℝ) ^ (1 / 2 : ℝ) * E0) :
    ∀ L U : ℕ, B0 - 1 ≤ L → L ≤ U → (U : ℝ) ≤ Xmax →
      ‖∑ P ∈ Finset.Ioc L U, g P‖ ≤
        (if L < B0 then ‖g B0‖ else 0) + 4 * K * (U : ℝ) ^ (1 / 2 : ℝ) * E0 := by
  have hsqrtsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hfull : ∀ (m L : ℕ), B0 ≤ L → ((L * 2 ^ m : ℕ) : ℝ) ≤ Xmax →
      ‖∑ P ∈ Finset.Ioc L (L * 2 ^ m), g P‖ ≤
        3 * K * ((L * 2 ^ m : ℕ) : ℝ) ^ (1 / 2 : ℝ) * E0 := by
    intro m
    induction m with
    | zero =>
        intro L hLB hLend
        have hempty : Finset.Ioc L (L * 2 ^ 0) = ∅ := by simp
        rw [hempty, Finset.sum_empty, norm_zero]
        have hNnonneg : 0 ≤ ((L * 2 ^ 0 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hpow : 0 ≤ ((L * 2 ^ 0 : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_nonneg hNnonneg _
        have h3K : 0 ≤ 3 * K := mul_nonneg (by norm_num) hK
        exact mul_nonneg (mul_nonneg h3K hpow) hE0
    | succ m ih =>
        intro L hLB hLend
        let M : ℕ := L * 2 ^ m
        have hLM : L ≤ M := by
          dsimp [M]
          exact Nat.le_mul_of_pos_right L Nat.one_le_two_pow
        have hLB_M : B0 ≤ M := le_trans hLB hLM
        have hpow_succ : L * 2 ^ (m + 1) = M * 2 := by
          dsimp [M]
          rw [pow_succ]
          ring
        have hMpos : 0 < M := lt_of_lt_of_le hB0 hLB_M
        have hMend : (M : ℝ) ≤ Xmax := by
          have hle2 : (M : ℝ) ≤ ((L * 2 ^ (m + 1) : ℕ) : ℝ) := by
            rw [hpow_succ]
            push_cast
            have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
            nlinarith
          exact hle2.trans hLend
        have hsplit := Finset.sum_Ioc_consecutive (fun P => g P) hLM
          (show M ≤ L * 2 ^ (m + 1) by rw [hpow_succ]; omega)
        rw [← hsplit]
        refine (norm_add_le _ _).trans ?_
        have h1raw := ih L hLB hMend
        have h1 : ‖∑ P ∈ Finset.Ioc L M, g P‖ ≤
            3 * K * (M : ℝ) ^ (1 / 2 : ℝ) * E0 := by
          simpa [M] using h1raw
        have h2 := hblock M (L * 2 ^ (m + 1)) hLB_M
          (by rw [hpow_succ]; omega) (by rw [hpow_succ]; omega) hMend
        calc ‖∑ P ∈ Finset.Ioc L M, g P‖ +
              ‖∑ P ∈ Finset.Ioc M (L * 2 ^ (m + 1)), g P‖
            ≤ 3 * K * (M : ℝ) ^ (1 / 2 : ℝ) * E0 +
                K * (M : ℝ) ^ (1 / 2 : ℝ) * E0 := add_le_add h1 h2
          _ = 4 * K * (M : ℝ) ^ (1 / 2 : ℝ) * E0 := by ring
          _ ≤ 3 * K * ((L * 2 ^ (m + 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ) * E0 := by
              have hMcast : ((L * 2 ^ (m + 1) : ℕ) : ℝ) = 2 * (M : ℝ) := by
                rw [hpow_succ]
                push_cast
                ring
              have hsqrtM : (M : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (M : ℝ) := by
                rw [Real.sqrt_eq_rpow]
              have hsqrt2M : (2 * (M : ℝ)) ^ (1 / 2 : ℝ) =
                  Real.sqrt 2 * Real.sqrt (M : ℝ) := by
                rw [← Real.sqrt_eq_rpow]
                exact Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (M : ℝ)
              rw [hMcast, hsqrt2M, hsqrtM]
              have hcoef : (4 : ℝ) ≤ 3 * Real.sqrt 2 := by
                nlinarith [hsqrtsq, hsqrt2_nonneg]
              have hfac : 0 ≤ K * Real.sqrt (M : ℝ) * E0 := by
                have := Real.sqrt_nonneg (M : ℝ)
                exact mul_nonneg (mul_nonneg hK this) hE0
              have hstep := mul_le_mul_of_nonneg_right hcoef hfac
              have hgoal : 4 * K * Real.sqrt (M : ℝ) * E0 =
                  4 * (K * Real.sqrt (M : ℝ) * E0) := by ring
              have hgoal2 : 3 * K * (Real.sqrt 2 * Real.sqrt (M : ℝ)) * E0 =
                  3 * Real.sqrt 2 * (K * Real.sqrt (M : ℝ) * E0) := by ring
              rw [hgoal, hgoal2]
              exact hstep
  have hmain : ∀ L U : ℕ, B0 ≤ L → L ≤ U → (U : ℝ) ≤ Xmax →
      ‖∑ P ∈ Finset.Ioc L U, g P‖ ≤ 4 * K * (U : ℝ) ^ (1 / 2 : ℝ) * E0 := by
    intro L U hLB hLU hUmax
    rcases eq_or_lt_of_le hLU with rfl | hLU'
    · have hempty : Finset.Ioc L L = ∅ := by simp
      rw [hempty, Finset.sum_empty, norm_zero]
      have hpow : 0 ≤ (L : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg L) _
      have h4K : 0 ≤ 4 * K := mul_nonneg (by norm_num) hK
      exact mul_nonneg (mul_nonneg h4K hpow) hE0
    · have hLpos : 0 < L := lt_of_lt_of_le hB0 hLB
      have hex : ∃ m : ℕ, U ≤ L * 2 ^ m := by
        obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (y := (2 : ℝ)) (U : ℝ) (by norm_num)
        refine ⟨m, ?_⟩
        have hcastpow : ((2 : ℝ) ^ m) = ((2 ^ m : ℕ) : ℝ) := by
          push_cast
          ring
        have hm' : (U : ℝ) < ((2 ^ m : ℕ) : ℝ) := by rwa [hcastpow] at hm
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLpos
        have hpow_nonneg : 0 ≤ ((2 ^ m : ℕ) : ℝ) := by positivity
        have hle : (U : ℝ) ≤ (L : ℝ) * ((2 ^ m : ℕ) : ℝ) := by
          have hstep := mul_le_mul_of_nonneg_right hL1 hpow_nonneg
          nlinarith
        exact_mod_cast hle
      let m := Nat.find hex
      have hmU : U ≤ L * 2 ^ m := Nat.find_spec hex
      have hmmin : ∀ k < m, ¬ U ≤ L * 2 ^ k := fun k hk => Nat.find_min hex hk
      have hmpos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0] at hmU
        simp only [pow_zero, mul_one] at hmU
        omega
      let M := L * 2 ^ (m - 1)
      have hLM : L ≤ M := by
        dsimp [M]
        exact Nat.le_mul_of_pos_right L Nat.one_le_two_pow
      have hMB : B0 ≤ M := le_trans hLB hLM
      have hMU : M < U := by
        have hnot := hmmin (m - 1) (by omega)
        exact lt_of_not_ge hnot
      have hUle2M : U ≤ 2 * M := by
        have hpowm : L * 2 ^ m = 2 * M := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega]
          rw [pow_succ]
          dsimp [M]
          ring
        omega
      have hsplit := Finset.sum_Ioc_consecutive (fun P => g P) hLM hMU.le
      rw [← hsplit]
      refine (norm_add_le _ _).trans ?_
      have hMleX : (M : ℝ) ≤ Xmax := by
        have hMUle : (M : ℝ) ≤ (U : ℝ) := by exact_mod_cast hMU.le
        exact hMUle.trans hUmax
      have hMend : ((L * 2 ^ (m - 1) : ℕ) : ℝ) ≤ Xmax := by
        simpa [M] using hMleX
      have h1raw := hfull (m - 1) L hLB hMend
      have h1 : ‖∑ P ∈ Finset.Ioc L M, g P‖ ≤
          3 * K * (M : ℝ) ^ (1 / 2 : ℝ) * E0 := by
        simpa [M] using h1raw
      have h2 := hblock M U hMB hMU hUle2M hMleX
      calc ‖∑ P ∈ Finset.Ioc L M, g P‖ + ‖∑ P ∈ Finset.Ioc M U, g P‖
          ≤ 3 * K * (M : ℝ) ^ (1 / 2 : ℝ) * E0 +
              K * (M : ℝ) ^ (1 / 2 : ℝ) * E0 := add_le_add h1 h2
        _ = 4 * K * (M : ℝ) ^ (1 / 2 : ℝ) * E0 := by ring
        _ ≤ 4 * K * (U : ℝ) ^ (1 / 2 : ℝ) * E0 := by
            have hMleU : (M : ℝ) ≤ (U : ℝ) := by exact_mod_cast hMU.le
            have hsqrt := Real.sqrt_le_sqrt hMleU
            have hpowM : (M : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (M : ℝ) := by
              rw [Real.sqrt_eq_rpow]
            have hpowU : (U : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (U : ℝ) := by
              rw [Real.sqrt_eq_rpow]
            rw [hpowM, hpowU]
            have hfac : 0 ≤ 4 * K * E0 :=
              mul_nonneg (mul_nonneg (by norm_num) hK) hE0
            have hmul := mul_le_mul_of_nonneg_left hsqrt hfac
            nlinarith [hmul]
  intro L U hL hLU hUmax
  by_cases hLB : B0 ≤ L
  · have h := hmain L U hLB hLU hUmax
    rw [if_neg (not_lt.mpr hLB)]
    simpa using h
  · have hLlt : L < B0 := lt_of_not_ge hLB
    have hLval : L = B0 - 1 := by omega
    rw [if_pos hLlt]
    by_cases hUB : B0 ≤ U
    · have hsplit := Finset.sum_Ioc_consecutive (fun P => g P) (by omega : L ≤ B0) hUB
      have hsingle : Finset.Ioc L B0 = {B0} := by
        ext x
        simp only [Finset.mem_Ioc, Finset.mem_singleton]
        omega
      rw [← hsplit, hsingle, Finset.sum_singleton]
      refine (norm_add_le _ _).trans ?_
      have h2 := hmain B0 U le_rfl hUB hUmax
      exact add_le_add le_rfl h2
    · have hUL : U = L := by omega
      have hempty : Finset.Ioc L U = ∅ := by
        rw [hUL]
        simp
      rw [hempty, Finset.sum_empty, norm_zero]
      have hpow : 0 ≤ (U : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg U) _
      have hterm : 0 ≤ 4 * K * (U : ℝ) ^ (1 / 2 : ℝ) * E0 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) hpow) hE0
      have := norm_nonneg (g B0)
      linarith

set_option maxHeartbeats 3000000 in
/-- P0069 page 20, Lemma 5. The rough factorization transfers a pointwise
prime bound with its explicit saving. The lower endpoint contributes one
additional error of reciprocal square root size at the sifting threshold. -/
theorem s208_rough_from_prime_profile {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (upperHeight : ℝ → ℝ)
    (saving : ℝ → ℝ → ℝ)
    (hsaving : ∀ x : ℝ, 1 ≤ x → ∀ t : ℝ, 0 ≤ saving x t)
    (hP : ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ N N' : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ N → N < N' → N' ≤ 2 * N →
        N ≤ 2 * x ^ (11 / 20 + ε) →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ upperHeight x →
        ‖∑ p ∈ (Finset.range (⌊N'⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ N < (n : ℝ) ∧ (n : ℝ) ≤ N'),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) /
              (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * N ^ (1 / 2 : ℝ) * saving x t) :
    ∃ K C : ℝ, 0 ≤ K ∧ ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z M u v : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ z → z ≤ 2 * M + 1 →
        Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ M → M ≤ x ^ (11 / 20 + ε) →
        M ≤ u → u ≤ v → v ≤ 2 * M →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ upperHeight x →
        ‖∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (upperRough m z : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * M ^ (1 / 2 : ℝ) *
            (1 / Real.sqrt (Real.exp (Real.log x ^ (9 / 10 : ℝ))) + Real.log x * saving x t) := by
  obtain ⟨K0, C0, hPb⟩ := hP
  obtain ⟨X, hXev⟩ := Filter.eventually_atTop.mp (f9689_eventually_exp_dominates 0)
  let C := (2 + 16 * max K0 0) * Real.sqrt 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, max C0 (max 1 (Real.exp X)), hC, ?_⟩
  intro x hx q hq1 hqQ z M u v hzE hzM hME hMx hMu huv hvM t ht1 ht2
  have hxC0 : C0 ≤ x := (le_max_left _ _).trans hx
  have hxsmall : max 1 (Real.exp X) ≤ x := (le_max_right _ _).trans hx
  have hx1 : (1 : ℝ) ≤ x := (le_max_left _ _).trans hxsmall
  have hxExp : Real.exp X ≤ x := (le_max_right _ _).trans hxsmall
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hlog_ge : X ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos X) hxExp
    simpa [Real.log_exp] using h
  obtain ⟨hL1raw, hXlog2raw, _⟩ := hXev (Real.log x) hlog_ge
  set L : ℝ := Real.log x with hL
  have hL1 : 1 ≤ L := hL1raw
  have hXlog2 : 2 * Real.log 2 ≤ L ^ ((9 / 10 : ℝ)) := hXlog2raw
  have hLpos : 0 < L := by linarith
  have hL0 : 0 ≤ L := by linarith
  set E : ℝ := Real.exp (L ^ ((9 / 10 : ℝ))) with hEdef
  have hE2 : (2 : ℝ) ≤ E := by
    have hpow1 : (1 : ℝ) ≤ L ^ ((9 / 10 : ℝ)) := by
      have := Real.rpow_le_rpow_of_exponent_le hL1 (show (0 : ℝ) ≤ 9 / 10 by norm_num)
      simpa using this
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      norm_num at h
      exact h
    exact hexp1.trans (Real.exp_le_exp.mpr hpow1)
  have hM2 : (2 : ℝ) ≤ M := hE2.trans hME
  have hM0 : 0 ≤ M := by linarith
  have hMpos : 0 < M := by linarith
  have hu2 : (2 : ℝ) ≤ u := by linarith
  have hv2 : (2 : ℝ) ≤ v := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := by linarith
  set a : ℕ := ⌊u⌋₊ with ha_def
  set b : ℕ := ⌊v⌋₊ with hb_def
  have ha2 : 2 ≤ a := by
    have h : ((2 : ℕ) : ℝ) ≤ u := by exact_mod_cast hu2
    have := Nat.le_floor h
    simpa [ha_def] using this
  have hb2 : 2 ≤ b := by
    have h : ((2 : ℕ) : ℝ) ≤ v := by exact_mod_cast hv2
    have := Nat.le_floor h
    simpa [hb_def] using this
  have ha_le_u : (a : ℝ) ≤ u := by
    rw [ha_def]
    exact Nat.floor_le hu0
  have hb_le_v : (b : ℝ) ≤ v := by
    rw [hb_def]
    exact Nat.floor_le hv0
  have hlogb : Real.log (b : ℝ) ≤ 3 * L := by
    have hbpos : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hv_le : (b : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := by
      have h1 : (b : ℝ) ≤ v := hb_le_v
      have h2 : v ≤ 2 * x ^ (11 / 20 + ε) := by
        have h3 : v ≤ 2 * M := hvM
        have h4 : M ≤ x ^ (11 / 20 + ε) := hMx
        nlinarith
      exact h1.trans h2
    have hxpow_pos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxpos _
    have hcoef : 11 / 20 + ε ≤ 1 := by linarith [hε8]
    have hlog2_le : Real.log 2 ≤ 1 := by
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
        have h := Real.add_one_le_exp (1 : ℝ)
        norm_num at h
        exact h
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hexp1
      simpa [Real.log_exp] using h
    calc Real.log (b : ℝ) ≤ Real.log (2 * x ^ (11 / 20 + ε)) :=
          Real.log_le_log hbpos hv_le
      _ = Real.log 2 + (11 / 20 + ε) * Real.log x := by
            rw [Real.log_mul (by norm_num) hxpow_pos.ne', Real.log_rpow hxpos]
      _ ≤ 1 + 1 * L := by
            have hmul : (11 / 20 + ε) * Real.log x ≤ 1 * L := by
              rw [hL]
              exact mul_le_mul_of_nonneg_right hcoef (Real.log_nonneg hx1)
            linarith
      _ ≤ 3 * L := by linarith
  set χ : DirichletCharacter ℂ q := 1 with hχdef
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I with hsdef
  let E0 : ℝ := saving x t
  have hE0_nonneg : 0 ≤ E0 := hsaving x hx1 t
  let g : ℕ → ℂ := fun P => (primeWeight P : ℂ) * χ (P : ZMod q) / (P : ℂ) ^ s
  set B0 : ℕ := Nat.ceil E with hB0def
  have hB0_ge_E : E ≤ (B0 : ℝ) := by
    rw [hB0def]
    exact Nat.le_ceil E
  have hB0pos : 0 < B0 := by
    have h : (0 : ℝ) < (B0 : ℝ) := by linarith [hE2, hB0_ge_E]
    exact_mod_cast h
  have hB0_le_ceilz : B0 ≤ Nat.ceil z := by
    rw [hB0def]
    exact Nat.ceil_le.mpr (hzE.trans (Nat.le_ceil z))
  let Kp : ℝ := max K0 0
  have hKp0 : 0 ≤ Kp := le_max_right K0 0
  have hE_le_N : ∀ {N : ℕ}, B0 ≤ N → Real.exp (L ^ ((9 / 10 : ℝ))) ≤ (N : ℝ) := by
    intro N hNB
    have hB : (B0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNB
    have h := hB0_ge_E.trans hB
    simpa [hEdef] using h
  have hblock : ∀ N N' : ℕ, B0 ≤ N → N < N' → N' ≤ 2 * N →
      (N : ℝ) ≤ 2 * x ^ (11 / 20 + ε) →
      ‖∑ P ∈ Finset.Ioc N N', g P‖ ≤ Kp * (N : ℝ) ^ (1 / 2 : ℝ) * E0 := by
    intro N N' hNB hNN' hN'2 hNmax
    have hg_eq : ∑ P ∈ Finset.Ioc N N', g P =
        ∑ p ∈ (Finset.range (⌊(N' : ℝ)⌋₊ + 1)).filter
          (fun n : ℕ => n.Prime ∧ (N : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (N' : ℝ)),
          χ (p : ZMod q) / (p : ℂ) ^ s := by
      symm
      have hstep1 : (∑ p ∈ (Finset.range (⌊(N' : ℝ)⌋₊ + 1)).filter
            (fun n : ℕ => n.Prime ∧ (N : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (N' : ℝ)),
            χ (p : ZMod q) / (p : ℂ) ^ s)
          = (∑ n ∈ (Finset.range (⌊(N' : ℝ)⌋₊ + 1)).filter
            (fun n : ℕ => (N : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (N' : ℝ)),
            (if n.Prime then χ (n : ZMod q) / (n : ℂ) ^ s else 0)) := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hp : n.Prime <;>
          by_cases h2 : ((N : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (N' : ℝ)) <;> simp [hp, h2]
      rw [hstep1]
      rw [f9689_sum_filter_eq_Ioc (N : ℝ) (N' : ℝ) (Nat.cast_nonneg N)
        (Nat.cast_nonneg N')
        (fun n : ℕ => if n.Prime then χ (n : ZMod q) / (n : ℂ) ^ s else 0)]
      rw [Nat.floor_natCast, Nat.floor_natCast]
      refine Finset.sum_congr rfl fun P _ => ?_
      by_cases hp : P.Prime
      · dsimp [g]
        unfold primeWeight
        simp [hp]
      · dsimp [g]
        unfold primeWeight
        simp [hp]
    have hsum_eq : (∑ p ∈ (Finset.range (⌊(N' : ℝ)⌋₊ + 1)).filter
          (fun n : ℕ => n.Prime ∧ (N : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (N' : ℝ)),
          χ (p : ZMod q) / (p : ℂ) ^ s)
        = (∑ p ∈ (Finset.range (⌊(N' : ℝ)⌋₊ + 1)).filter
          (fun n : ℕ => n.Prime ∧ (N : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (N' : ℝ)),
          (1 : DirichletCharacter ℂ q) (p : ZMod q) /
            (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [hχdef, hsdef]
    have hNr : (N : ℝ) < (N' : ℝ) := by exact_mod_cast hNN'
    have hN'2r : (N' : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hN'2
    have hNE := hE_le_N hNB
    have h := hPb x hxC0 q hq1 hqQ (N : ℝ) (N' : ℝ) hNE hNr hN'2r hNmax t ht1 ht2
    have hcore : ‖∑ p ∈ (Finset.range (⌊(N' : ℝ)⌋₊ + 1)).filter
          (fun n : ℕ => n.Prime ∧ (N : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (N' : ℝ)),
          χ (p : ZMod q) / (p : ℂ) ^ s‖ ≤
        K0 * (N : ℝ) ^ (1 / 2 : ℝ) * E0 := by
      rw [hsum_eq]
      simpa [E0, hL] using h
    have hmono : K0 * (N : ℝ) ^ (1 / 2 : ℝ) * E0 ≤
        Kp * (N : ℝ) ^ (1 / 2 : ℝ) * E0 := by
      have hNpow : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
      have hK : K0 ≤ Kp := le_max_left K0 0
      have h1 := mul_le_mul_of_nonneg_right hK hNpow
      exact mul_le_mul_of_nonneg_right h1 hE0_nonneg
    rw [hg_eq]
    exact hcore.trans hmono
  have hdy : ∀ L0 U0 : ℕ, B0 - 1 ≤ L0 → L0 ≤ U0 →
      (U0 : ℝ) ≤ 2 * x ^ (11 / 20 + ε) →
      ‖∑ P ∈ Finset.Ioc L0 U0, g P‖ ≤
        (if L0 < B0 then ‖g B0‖ else 0) +
          4 * Kp * (U0 : ℝ) ^ (1 / 2 : ℝ) * E0 :=
    f9689_dyadic_sum_bound g hB0pos hKp0 hE0_nonneg hblock
  have hgB0 : ‖g B0‖ ≤ 1 / Real.sqrt E := by
    by_cases hp : B0.Prime
    · have hgw : g B0 = χ (B0 : ZMod q) / (B0 : ℂ) ^ s := by
        dsimp [g]
        unfold primeWeight
        simp [hp]
      rw [hgw]
      have h1 : ‖χ (B0 : ZMod q) / (B0 : ℂ) ^ s‖ ≤
          1 / Real.sqrt (B0 : ℝ) := by
        simpa [hsdef] using f9689_norm_prime_term q χ t hp.pos
      refine h1.trans ?_
      have hEpos : 0 < Real.sqrt E := Real.sqrt_pos.mpr (by linarith [hE2])
      apply div_le_div_of_nonneg_left zero_le_one hEpos
      exact Real.sqrt_le_sqrt hB0_ge_E
    · have hg0 : g B0 = 0 := by
        dsimp [g]
        unfold primeWeight
        simp [hp]
      rw [hg0, norm_zero]
      positivity
  let Lm : ℕ → ℕ := fun m =>
    max (a / m) (max (Nat.ceil z) (m.primeFactors.sup id) - 1)
  have hinner : ∀ m ∈ Finset.Icc 1 b,
      ‖∑ P ∈ Finset.Ioc (Lm m) (b / m), g P‖ ≤
        1 / Real.sqrt E + 4 * Kp * Real.sqrt ((b / m : ℕ) : ℝ) * E0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hLm_low : B0 - 1 ≤ Lm m := by
      dsimp [Lm]
      have hmax := le_max_right (a / m)
        (max (Nat.ceil z) (m.primeFactors.sup id) - 1)
      have hZ := le_max_left (Nat.ceil z) (m.primeFactors.sup id)
      omega
    have hU_bound : ((b / m : ℕ) : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := by
      have h1 : ((b / m : ℕ) : ℝ) ≤ (b : ℝ) := by
        exact_mod_cast Nat.div_le_self b m
      have h2 : (b : ℝ) ≤ v := hb_le_v
      have h3 : v ≤ 2 * x ^ (11 / 20 + ε) := by
        have h4 : v ≤ 2 * M := hvM
        have h5 : M ≤ x ^ (11 / 20 + ε) := hMx
        nlinarith
      exact h1.trans (h2.trans h3)
    by_cases hLU : Lm m ≤ b / m
    · have hdy_m := hdy (Lm m) (b / m) hLm_low hLU hU_bound
      have hbnd : (if Lm m < B0 then ‖g B0‖ else 0) ≤ 1 / Real.sqrt E := by
        by_cases h : Lm m < B0
        · rw [if_pos h]
          exact hgB0
        · rw [if_neg h]
          positivity
      have hpow_eq : (((b / m : ℕ) : ℝ) ^ (1 / 2 : ℝ)) =
          Real.sqrt ((b / m : ℕ) : ℝ) := by rw [Real.sqrt_eq_rpow]
      calc ‖∑ P ∈ Finset.Ioc (Lm m) (b / m), g P‖
          ≤ (if Lm m < B0 then ‖g B0‖ else 0) +
              4 * Kp * (((b / m : ℕ) : ℝ) ^ (1 / 2 : ℝ)) * E0 := hdy_m
        _ = (if Lm m < B0 then ‖g B0‖ else 0) +
              4 * Kp * Real.sqrt ((b / m : ℕ) : ℝ) * E0 := by rw [hpow_eq]
        _ ≤ 1 / Real.sqrt E + 4 * Kp * Real.sqrt ((b / m : ℕ) : ℝ) * E0 :=
              add_le_add hbnd le_rfl
    · have hempty : Finset.Ioc (Lm m) (b / m) = ∅ :=
        Finset.Ioc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty, norm_zero]
      have h1 : (0 : ℝ) ≤ 1 / Real.sqrt E := by positivity
      have h2 : 0 ≤ 4 * Kp * Real.sqrt ((b / m : ℕ) : ℝ) * E0 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hKp0)
          (Real.sqrt_nonneg _)) hE0_nonneg
      linarith
  have houter : ∀ m ∈ Finset.Icc 1 b,
      ‖(upperRough m z : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ s‖ ≤
        1 / Real.sqrt (m : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    simpa [hsdef] using f9689_norm_rough_term q χ t z hm1
  have htotal : ‖∑ m ∈ Finset.Icc 1 b,
        ((upperRough m z : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ s) *
          ∑ P ∈ Finset.Ioc (Lm m) (b / m), g P‖ ≤
      C * M ^ (1 / 2 : ℝ) * (1 / Real.sqrt E + L * E0) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ m ∈ Finset.Icc 1 b,
        ‖((upperRough m z : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ s) *
            ∑ P ∈ Finset.Ioc (Lm m) (b / m), g P‖ ≤
          (1 / Real.sqrt (m : ℝ)) *
            (1 / Real.sqrt E + 4 * Kp * Real.sqrt ((b / m : ℕ) : ℝ) * E0) := by
      intro m hm
      rw [norm_mul]
      exact mul_le_mul (houter m hm) (hinner m hm) (norm_nonneg _)
        (by positivity)
    refine (Finset.sum_le_sum hpt).trans ?_
    have hsplit_sum : ∑ m ∈ Finset.Icc 1 b,
          (1 / Real.sqrt (m : ℝ)) *
            (1 / Real.sqrt E + 4 * Kp * Real.sqrt ((b / m : ℕ) : ℝ) * E0) =
        (∑ m ∈ Finset.Icc 1 b, (1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt E)) +
          ∑ m ∈ Finset.Icc 1 b,
            (1 / Real.sqrt (m : ℝ)) *
              (4 * Kp * Real.sqrt ((b / m : ℕ) : ℝ) * E0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    have h1sum : ∑ m ∈ Finset.Icc 1 b,
          (1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt E) ≤
        (1 / Real.sqrt E) * (2 * Real.sqrt (b : ℝ)) := by
      have hconst : ∑ m ∈ Finset.Icc 1 b,
            (1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt E) =
          (1 / Real.sqrt E) * ∑ m ∈ Finset.Icc 1 b,
            (1 / Real.sqrt (m : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hconst]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hsqrt := f9689_sum_inv_sqrt_le b
      have hEq : ∑ m ∈ Finset.Icc 1 b, (1 / Real.sqrt (m : ℝ)) =
          ∑ m ∈ Finset.Icc 1 b, (((m : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Real.sqrt_eq_rpow, one_div]
      rw [hEq]
      exact hsqrt
    have h2sum : ∑ m ∈ Finset.Icc 1 b,
          (1 / Real.sqrt (m : ℝ)) *
            (4 * Kp * Real.sqrt ((b / m : ℕ) : ℝ) * E0) ≤
        4 * Kp * Real.sqrt (b : ℝ) * E0 * (1 + Real.log (b : ℝ)) := by
      have hpt2 : ∀ m ∈ Finset.Icc 1 b,
          (1 / Real.sqrt (m : ℝ)) *
              (4 * Kp * Real.sqrt ((b / m : ℕ) : ℝ) * E0) ≤
            4 * Kp * Real.sqrt (b : ℝ) * E0 * (1 / (m : ℝ)) := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hsqrtm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
        have hsqrt_div : Real.sqrt ((b / m : ℕ) : ℝ) ≤
            Real.sqrt (b : ℝ) / Real.sqrt (m : ℝ) := by
          have h1 : ((b / m : ℕ) : ℝ) ≤ (b : ℝ) / (m : ℝ) := Nat.cast_div_le
          refine (Real.sqrt_le_sqrt h1).trans_eq ?_
          rw [Real.sqrt_div (Nat.cast_nonneg b) (m : ℝ)]
        have hcoef : 0 ≤ 4 * Kp * E0 :=
          mul_nonneg (mul_nonneg (by norm_num) hKp0) hE0_nonneg
        have hinv_m : 0 ≤ 1 / Real.sqrt (m : ℝ) := by positivity
        calc (1 / Real.sqrt (m : ℝ)) *
              (4 * Kp * Real.sqrt ((b / m : ℕ) : ℝ) * E0)
            ≤ (1 / Real.sqrt (m : ℝ)) *
                (4 * Kp * (Real.sqrt (b : ℝ) / Real.sqrt (m : ℝ)) * E0) := by
              have hstep := mul_le_mul_of_nonneg_left hsqrt_div hcoef
              nlinarith [hstep, hinv_m]
          _ = 4 * Kp * Real.sqrt (b : ℝ) * E0 * (1 / (m : ℝ)) := by
              field_simp [hsqrtm.ne']
              rw [Real.sq_sqrt hmpos.le]
              ring
      refine (Finset.sum_le_sum hpt2).trans ?_
      have hEq : ∑ m ∈ Finset.Icc 1 b,
            4 * Kp * Real.sqrt (b : ℝ) * E0 * (1 / (m : ℝ)) =
          4 * Kp * Real.sqrt (b : ℝ) * E0 *
            ∑ m ∈ Finset.Icc 1 b, (1 / (m : ℝ)) := by
        rw [Finset.mul_sum]
      rw [hEq]
      apply mul_le_mul_of_nonneg_left _ (by
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hKp0)
          (Real.sqrt_nonneg (b : ℝ))) hE0_nonneg)
      have hharm := harmonic_le_one_add_log b
      rw [harmonic_eq_sum_Icc] at hharm
      push_cast at hharm
      have hsum : ∑ m ∈ Finset.Icc 1 b, (1 / (m : ℝ)) =
          ∑ m ∈ Finset.Icc 1 b, (m : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun m _ => by rw [one_div]
      rw [hsum]
      exact hharm
    have hb_le_2M : (b : ℝ) ≤ 2 * M := hb_le_v.trans hvM
    have hsqrtb_le : Real.sqrt (b : ℝ) ≤ Real.sqrt 2 * Real.sqrt (M : ℝ) := by
      refine (Real.sqrt_le_sqrt hb_le_2M).trans_eq ?_
      exact Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (M : ℝ)
    have hMpow : (M : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (M : ℝ) := by
      rw [Real.sqrt_eq_rpow]
    have hharm_le : 1 + Real.log (b : ℝ) ≤ 4 * L := by
      linarith [hlogb, hL1]
    have hroot : 0 ≤ Real.sqrt 2 * Real.sqrt M := by positivity
    have hinv : 0 ≤ 1 / Real.sqrt E := by positivity
    have hcoef₁ : 2 * Real.sqrt 2 ≤ C := by
      dsimp [C]
      nlinarith [Real.sqrt_nonneg 2, hKp0]
    have hcoef₂ : 16 * Kp * Real.sqrt 2 ≤ C := by
      dsimp [C, Kp]
      nlinarith [Real.sqrt_nonneg 2]
    rw [hsplit_sum]
    refine (add_le_add h1sum h2sum).trans ?_
    calc
      _ ≤ (1 / Real.sqrt E) * (2 * (Real.sqrt 2 * Real.sqrt M)) +
            4 * Kp * (Real.sqrt 2 * Real.sqrt M) * E0 * (4 * L) := by
              gcongr
      _ = (2 * Real.sqrt 2) * Real.sqrt M * (1 / Real.sqrt E) +
          (16 * Kp * Real.sqrt 2) * Real.sqrt M * (L * E0) := by ring
      _ ≤ C * Real.sqrt M * (1 / Real.sqrt E) + C * Real.sqrt M * (L * E0) :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoef₁ (Real.sqrt_nonneg _)) hinv)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef₂ (Real.sqrt_nonneg _))
            (mul_nonneg hL0 hE0_nonneg))
      _ = _ := by rw [hMpow]; ring
  have htarget_eq : ‖∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter
        (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v),
        (upperRough m z : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖
      = ‖∑ m ∈ Finset.Ioc a b,
          (upperRough m z : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ s‖ := by
    congr 1
    rw [f9689_sum_filter_eq_Ioc u v hu0 hv0
      (fun n : ℕ => (upperRough n z : ℂ) *
        (1 : DirichletCharacter ℂ q) (n : ZMod q) /
        (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))]
  rw [htarget_eq, f9689_rough_reindex (q := q) χ s z ha2]
  simpa [Lm, g, hL] using htotal

/-- P0069 page 20, Lemma 5. The rough number decomposition transfers prime
cancellation to the rough polynomial on the same chosen height band. -/
theorem s208_rough_from_prime_on_height_range {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (upperHeight : ℝ → ℝ)
    (hP : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ N N' : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ N → N < N' → N' ≤ 2 * N →
        N ≤ 2 * x ^ (11 / 20 + ε) →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ upperHeight x →
        ‖∑ p ∈ (Finset.range (⌊N'⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ N < (n : ℝ) ∧ (n : ℝ) ≤ N'),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) /
              (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * N ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z M u v : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ z → z ≤ 2 * M + 1 →
        Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ M → M ≤ x ^ (11 / 20 + ε) →
        M ≤ u → u ≤ v → v ≤ 2 * M →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ upperHeight x →
        ‖∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (upperRough m z : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * M ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  intro A' hA'
  let saving (x _t : ℝ) := Real.log x ^ (-(A' + 1))
  obtain ⟨K, X, hK, hX⟩ := s208_rough_from_prime_profile hε hε8 upperHeight saving
    (fun x hx _ => Real.rpow_nonneg (Real.log_nonneg hx) _) (hP (A' + 1) (by linarith))
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually
      (f11051_eventually_exp_neg_rpow_le A' (9 / 10) (1 / 2) (by norm_num) (by norm_num)))
  refine ⟨2 * K, max X U, ?_⟩
  intro x hx q hq hqQ z M u v hz hzM hM hMY hMu huv hv t htlo hthi
  have h := hX x ((le_max_left _ _).trans hx) q hq hqQ z M u v hz hzM hM hMY hMu huv hv t htlo hthi
  let L := Real.log x
  obtain ⟨hL, hdecay⟩ := hU x ((le_max_right _ _).trans hx)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hfoil : 1 / Real.sqrt (Real.exp (L ^ (9 / 10 : ℝ))) ≤ L ^ (-A') := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, one_div,
      ← Real.exp_neg]
    simpa only [mul_comm (L ^ (9 / 10 : ℝ))] using hdecay
  have hprod : L * saving x t = L ^ (-A') := by
    unfold saving
    change L * L ^ (-(A' + 1)) = _
    calc
      _ = L ^ (1 : ℝ) * L ^ (-(A' + 1)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hL0]; congr 1; ring
  have hM0 : 0 < M := (Real.exp_pos _).trans_le hM
  refine h.trans ?_
  change K * M ^ (1 / 2 : ℝ) * (1 / Real.sqrt (Real.exp (L ^ (9 / 10 : ℝ))) + L * saving x t)
    ≤ 2 * K * M ^ (1 / 2 : ℝ) * L ^ (-A')
  rw [hprod]
  calc
    _ ≤ K * M ^ (1 / 2 : ℝ) * (L ^ (-A') + L ^ (-A')) :=
      mul_le_mul_of_nonneg_left (add_le_add hfoil le_rfl) (mul_nonneg hK (Real.rpow_nonneg hM0.le _))
    _ = _ := by ring

/-- LEAF: The rough factorization and final partial summation. Assume the prime polynomial bound
on every admissible dyadic interval. Decompose a rough integer according to its ordered prime
factors, apply the assumed bound to the last prime, and sum the reciprocal square roots of the
possible cofactors. The resulting estimate for the rough polynomial has the same square-root
saving, with constants adjusted for the number of prime factors and the cofactor sum. -/
theorem LEAF_f9689_rough_from_prime {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hP : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ N N' : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ N → N < N' → N' ≤ 2 * N →
        N ≤ 2 * x ^ (11 / 20 + ε) →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊N'⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ N < (n : ℝ) ∧ (n : ℝ) ≤ N'),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) /
              (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * N ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z M u v : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ z → z ≤ 2 * M + 1 →
        Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ M → M ≤ x ^ (11 / 20 + ε) →
        M ≤ u → u ≤ v → v ≤ 2 * M →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (upperRough m z : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * M ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  exact s208_rough_from_prime_on_height_range hε hε8 (fun x => x ^ (11 / 20 + ε)) hP

/-- P0069 page 20, Lemma 5. The rough long factor has every logarithmic
saving over the height band supplied by the strong prime number theorem. -/
theorem s208b_rough_long_low_height {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ b : ℝ, 0 < b ∧
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z M u v : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ z → z ≤ 2 * M + 1 →
        Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ M → M ≤ x ^ (11 / 20 + ε) →
        M ≤ u → u ≤ v → v ≤ 2 * M →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ Real.exp (b * Real.log x ^ (9 / 20 : ℝ)) →
        ‖∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (upperRough m z : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * M ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  obtain ⟨b, hb, hprime⟩ := s208_prime_block_rough_scale hε hε8
  refine ⟨b, hb, s208_rough_from_prime_on_height_range hε hε8
    (fun x => Real.exp (b * Real.log x ^ (9 / 20 : ℝ))) ?_⟩
  intro A hA
  obtain ⟨K, X, hX⟩ := hprime A hA
  refine ⟨K, X, fun x hx q hq hqQ N N' hN hNN' hN' _hNx t htl hth => ?_⟩
  exact hX x hx q hq hqQ N N' hN hNN'.le hN' t htl hth


/-- P0069 page 20, Lemma 5. At lower heights the rough long factor
retains reciprocal height decay times one power of log x. -/
theorem s208b_rough_long_inverse_height {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ b : ℝ, 0 < b ∧
    ∃ K C : ℝ, 0 ≤ K ∧ ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z M u v : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ z → z ≤ 2 * M + 1 →
        Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ M → M ≤ x ^ (11 / 20 + ε) →
        M ≤ u → u ≤ v → v ≤ 2 * M →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ Real.exp (b * Real.log x ^ (9 / 20 : ℝ)) →
        ‖∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (upperRough m z : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * Real.log x * M ^ (1 / 2 : ℝ) / |t| := by
  obtain ⟨b, hb, K, X, _hK, hprime⟩ := s208_prime_block_rough_inverse_height hε hε8
  let upper (x : ℝ) := Real.exp (b * Real.log x ^ (9 / 20 : ℝ))
  have hp : ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ N N' : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ N → N < N' → N' ≤ 2 * N →
        N ≤ 2 * x ^ (11 / 20 + ε) →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ upper x →
        ‖∑ p ∈ (Finset.range (⌊N'⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ N < (n : ℝ) ∧ (n : ℝ) ≤ N'),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) /
              (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * N ^ (1 / 2 : ℝ) * |t|⁻¹ := by
    refine ⟨K, max 1 X, ?_⟩
    intro x hx q hq hqQ N N' hN hNN' hN' _ t htl hth
    have hx1 := (le_max_left _ _).trans hx
    have ht1 : 1 ≤ |t| := (Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg hx1) _)).trans htl
    simpa only [div_eq_mul_inv] using
      hprime x ((le_max_right _ _).trans hx) q hq hqQ N N' hN hNN'.le hN' t ht1 hth
  obtain ⟨K', C, hK', hC⟩ := s208_rough_from_prime_profile hε hε8 upper (fun _ t => |t|⁻¹)
    (fun _ _ t => inv_nonneg.mpr (abs_nonneg t)) hp
  obtain ⟨W, hW⟩ := Filter.eventually_atTop.mp
    (s208_rough_threshold_dominates 0 b (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨b, hb, 2 * K', max (Real.exp 1) (max C W), by positivity, ?_⟩
  intro x hx q hq hqQ z M u v hz hzM hM hMY hMu huv hv t htlo hthi
  let L := Real.log x
  have hlog : 1 ≤ L := by
    simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ((le_max_left _ _).trans hx)
  have htpos := (Real.exp_pos _).trans_le htlo
  have hCW := (le_max_right _ _).trans hx
  have hw := hW x ((le_max_right _ _).trans hCW)
  rw [Real.rpow_zero, one_mul] at hw
  have htE : |t| ≤ Real.sqrt (Real.exp (L ^ (9 / 10 : ℝ))) := by
    refine hthi.trans (hw.trans_eq ?_)
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  have he : 1 / Real.sqrt (Real.exp (L ^ (9 / 10 : ℝ))) ≤ |t|⁻¹ := by
    rw [one_div]
    exact inv_anti₀ htpos htE
  have hM0 : 0 < M := (Real.exp_pos _).trans_le hM
  refine (hC x ((le_max_left _ _).trans hCW) q hq hqQ z M u v hz hzM hM hMY hMu huv hv t
    htlo hthi).trans ?_
  change K' * M ^ (1 / 2 : ℝ) * (1 / Real.sqrt (Real.exp (L ^ (9 / 10 : ℝ))) + L * |t|⁻¹) ≤
    2 * K' * L * M ^ (1 / 2 : ℝ) / |t|
  have hle : |t|⁻¹ ≤ L * |t|⁻¹ := le_mul_of_one_le_left (inv_nonneg.mpr htpos.le) hlog
  calc
    _ ≤ K' * M ^ (1 / 2 : ℝ) * (L * |t|⁻¹ + L * |t|⁻¹) :=
      mul_le_mul_of_nonneg_left (add_le_add (he.trans hle) le_rfl) (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; ring


/-- Assembly of the rough long polynomial estimate from the three LEAF estimates. -/
theorem s208b_leaf_rough_long_32_F9689 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ∀ z M u v : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ z → z ≤ 2 * M + 1 → Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ M → M ≤ x ^ (11 / 20 + ε) → M ≤ u → u ≤ v → v ≤ 2 * M → ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) → ‖∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v), (upperRough m z : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ K * M ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  exact LEAF_f9689_rough_from_prime hε hε8
    (LEAF_f9689_prime_from_vonMangoldt hε hε8 (LEAF_f9689_vonMangoldt_contour hε hε8))

end LeanLab.BHP1997.DecompC165d
