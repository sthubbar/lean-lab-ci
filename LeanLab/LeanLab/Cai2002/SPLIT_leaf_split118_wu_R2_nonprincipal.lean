import LeanLab.Cai2002.Split118WuChar

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

private lemma r2_small_cutoff_floor_eq_one (x : ℝ) : ⌊x ^ (1 / 2)⌋₊ = 1 := by
  norm_num

open Classical in
private lemma r2_small_sum_char_cutoff_one_zero (q : ℕ) (hq : 1 ≤ q) (x : ℝ)
    (F : DirichletCharacter ℂ q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q,
      (if χ = 1 ∨ (⌊x ^ (1 / 2)⌋₊ : ℕ) < χ.conductor then 0 else F χ)) = 0 := by
  classical
  haveI : NeZero q := ⟨by omega⟩
  refine Finset.sum_eq_zero (fun χ _ => ?_)
  by_cases hχ : χ = 1
  · simp [hχ]
  · have hne : χ.conductor ≠ 1 := by
      intro h
      exact hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mpr h)
    have hpos : 0 < χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
    have hlt : (⌊x ^ (1 / 2)⌋₊ : ℕ) < χ.conductor := by
      rw [r2_small_cutoff_floor_eq_one x]
      omega
    split_ifs with h
    · rfl
    · exact absurd (Or.inr hlt) h

open Classical in
/-- LEAF: pointwise bound for the part of the nonprincipal character sum whose character
conductor is at most the square-root cutoff, uniformly in q with the reciprocal totient
weight and a summable reciprocal square modulus factor. -/
theorem leaf_r2_small_conductor :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ B0 : ℝ, 0 < B0 ∧ ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 3 ≤ x0 ∧
        ∀ B : ℝ, B0 ≤ B → ∀ x : ℝ, x0 ≤ x →
        ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
        ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
          (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
          ∀ q : ℕ, 1 ≤ q →
            q ≤ ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊ →
            (1 / (q.totient : ℝ)) *
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                    (fun l => l.Coprime q),
                  (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
                    (if χ = 1 ∨ (⌊x ^ (1 / 2)⌋₊ : ℕ) < χ.conductor then 0 else
                      conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                        ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                            z q < ((l * n : ℕ) : ℝ) ∧
                              ((l * n : ℕ) : ℝ) ≤ z q + h q),
                          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ ≤
              C * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) := by
  intro θ ε A hε hθ hθ1 hA
  refine ⟨1, by norm_num, 1, by norm_num, 3, le_rfl, ?_⟩
  intro B hB x hx g hg a h z ha hh hz q hq hqQ
  have hsum : (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
      (fun l => l.Coprime q),
        (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
          (if χ = 1 ∨ (⌊x ^ (1 / 2)⌋₊ : ℕ) < χ.conductor then 0 else
            conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
              ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                  z q < ((l * n : ℕ) : ℝ) ∧
                    ((l * n : ℕ) : ℝ) ≤ z q + h q),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) = 0 := by
    refine Finset.sum_eq_zero (fun l _ => ?_)
    rw [r2_small_sum_char_cutoff_one_zero q hq x
      (fun χ => conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
        ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
            z q < ((l * n : ℕ) : ℝ) ∧
              ((l * n : ℕ) : ℝ) ≤ z q + h q),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))]
    simp
  rw [hsum, norm_zero, mul_zero]
  have hxpos : 0 < x := by linarith
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)]
    exact Real.exp_one_lt_three.le
  have hlog : (1 : ℝ) ≤ Real.log x :=
    hlog3.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx)
  have hlogpos : 0 < Real.log x := by linarith
  have hxpow : 0 < x ^ θ := Real.rpow_pos_of_pos hxpos θ
  have hlogpow : 0 < Real.log x ^ (A + 1) := Real.rpow_pos_of_pos hlogpos (A + 1)
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq2 : 0 < (q : ℝ) ^ 2 := by positivity
  positivity

open Classical in
/-- LEAF: pointwise bound for the part of the nonprincipal character sum whose character
conductor exceeds the square-root cutoff, uniformly in q with the reciprocal totient
weight and a summable reciprocal square modulus factor. -/
theorem leaf_r2_large_conductor :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ B0 : ℝ, 0 < B0 ∧ ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 3 ≤ x0 ∧
        ∀ B : ℝ, B0 ≤ B → ∀ x : ℝ, x0 ≤ x →
        ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
        ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
          (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
          ∀ q : ℕ, 1 ≤ q →
            q ≤ ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊ →
            (1 / (q.totient : ℝ)) *
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                    (fun l => l.Coprime q),
                  (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
                    (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
                      conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                        ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                            z q < ((l * n : ℕ) : ℝ) ∧
                              ((l * n : ℕ) : ℝ) ≤ z q + h q),
                          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ ≤
              C * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) := by
  sorry

open Classical in
/-- unfold the definition of the nonprincipal character norm for a positive modulus
into an explicit norm of the filtered sum over l and over all Dirichlet characters. -/
private theorem r2_inner_unfold_aux (g : ℕ → ℝ) (L : ℕ) (z h : ℝ) (q a : ℕ) (hq : 1 ≤ q) :
    wuR2Inner g L z h q a =
      ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
        (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
          (if χ = 1 then 0 else
            conj (χ (a : ZMod q)) * χ (l : ZMod q) *
              ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                  z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ := by
  unfold wuR2Inner
  split_ifs with hq0
  · omega
  congr 1
  refine Finset.sum_congr rfl ?_
  intro l _
  congr 1
  refine Finset.sum_congr rfl ?_
  intro χ _
  by_cases h : χ = 1 <;> simp [h]

open Classical in
/-- split a sum over all Dirichlet characters into the conductor-at-most-R part
and the conductor-greater-than-R part, with the principal character discarded from both. -/
private theorem r2_inner_char_split_aux (q R : ℕ) (F : DirichletCharacter ℂ q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, (if χ = 1 then 0 else F χ)) =
      (∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 ∨ R < χ.conductor then 0 else F χ)) +
      (∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 ∨ χ.conductor ≤ R then 0 else F χ)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro χ _
  by_cases h1 : χ = 1
  · simp [h1]
  · by_cases hR : R < χ.conductor
    · have hle : ¬ χ.conductor ≤ R := not_le.mpr hR
      simp [h1, hR, hle]
    · have hle : χ.conductor ≤ R := not_lt.mp hR
      simp [h1, hle]

/-- distribute the scalar weight and split the sum over l into two sums, one for
each side of the character partition. -/
private theorem r2_inner_outer_split_aux (L q : ℕ) (g : ℕ → ℝ) (A B : ℕ → ℂ) :
    (∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), (g l : ℂ) * (A l + B l)) =
      (∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), (g l : ℂ) * A l) +
      (∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), (g l : ℂ) * B l) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [mul_add]

/-- the triangle inequality for the norm of a sum of two complex numbers. -/
private theorem r2_inner_norm_triangle_aux (A B : ℂ) : ‖A + B‖ ≤ ‖A‖ + ‖B‖ := by
  exact norm_add_le A B

open Classical in
/-- LEAF: the nonprincipal character norm is at most the sum of the two conductor-cutoff
norms, by splitting the character sum at a natural-number cutoff and applying the
triangle inequality. -/
theorem leaf_r2_inner_decomp :
    ∀ (g : ℕ → ℝ) (L : ℕ) (z h : ℝ) (q a R : ℕ), 1 ≤ q →
      wuR2Inner g L z h q a ≤
        ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
            (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
              (if χ = 1 ∨ R < χ.conductor then 0 else
                conj (χ (a : ZMod q)) * χ (l : ZMod q) *
                  ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
                    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ +
        ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
            (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
              (if χ = 1 ∨ χ.conductor ≤ R then 0 else
                conj (χ (a : ZMod q)) * χ (l : ZMod q) *
                  ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
                    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ := by
  intro g L z h q a R hq
  rw [r2_inner_unfold_aux g L z h q a hq]
  have hchar : ∀ l : ℕ,
      (∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 then 0 else
          conj (χ (a : ZMod q)) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) =
      (∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 ∨ R < χ.conductor then 0 else
          conj (χ (a : ZMod q)) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) +
      (∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 ∨ χ.conductor ≤ R then 0 else
          conj (χ (a : ZMod q)) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) := by
    intro l
    exact r2_inner_char_split_aux q R
      (fun χ => conj (χ (a : ZMod q)) * χ (l : ZMod q) *
        ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
            z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))
  have hsum :
      (∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
        (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
          (if χ = 1 then 0 else
            conj (χ (a : ZMod q)) * χ (l : ZMod q) *
              ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                  z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) =
      (∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
        (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
          (if χ = 1 ∨ R < χ.conductor then 0 else
            conj (χ (a : ZMod q)) * χ (l : ZMod q) *
              ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                  z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) +
      (∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
        (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
          (if χ = 1 ∨ χ.conductor ≤ R then 0 else
            conj (χ (a : ZMod q)) * χ (l : ZMod q) *
              ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                  z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) := by
    rw [← r2_inner_outer_split_aux L q g
      (fun l => ∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 ∨ R < χ.conductor then 0 else
          conj (χ (a : ZMod q)) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)))
      (fun l => ∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 ∨ χ.conductor ≤ R then 0 else
          conj (χ (a : ZMod q)) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)))]
    refine Finset.sum_congr rfl ?_
    intro l hl
    rw [hchar l]
  rw [hsum]
  exact r2_inner_norm_triangle_aux _ _

/-- factor the constant weight M out of the finite sum over q = 1, ..., Q. -/
private theorem r2_weighted_sum_factor_aux (Q : ℕ) (M : ℝ) :
    ∑ q ∈ Icc 1 Q, M * (1 / (q : ℝ) ^ 2) =
      M * ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) ^ 2) := by
  rw [Finset.mul_sum]

/-- for every positive integer q, the reciprocal square 1/q^2 is at most twice
the telescoping difference 1/q - 1/(q+1). -/
private theorem r2_inv_sq_le_telescope_aux (q : ℕ) (hq : 1 ≤ q) :
    1 / (q : ℝ) ^ 2 ≤ 2 * (1 / (q : ℝ) - 1 / ((q : ℝ) + 1)) := by
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1pos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  field_simp [ne_of_gt hqpos, ne_of_gt hq1pos]
  nlinarith

/-- the sum over q = 1, ..., Q of the telescoping difference 1/q - 1/(q+1)
equals 1 - 1/(Q+1). -/
private theorem r2_telescope_sum_aux (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) - 1 / ((q : ℝ) + 1)) = 1 - 1 / ((Q : ℝ) + 1) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ Q + 1), ih]
    push_cast
    have hQ : (Q : ℝ) + 1 > 0 := by positivity
    field_simp
    ring

/-- the remainder 1/(Q+1) is nonnegative, so 1 - 1/(Q+1) is at most 1. -/
private theorem r2_telescope_le_one_aux (Q : ℕ) :
    1 - 1 / ((Q : ℝ) + 1) ≤ 1 := by
  have hnonneg : (0 : ℝ) ≤ 1 / ((Q : ℝ) + 1) := by positivity
  linarith

/-- LEAF: the finite sum over q up to Q of M divided by q squared is at most two times M
for every nonnegative M and every Q, by comparison with a telescoping or zeta sum. -/
theorem leaf_r2_weighted_inv_sq_sum (Q : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∑ q ∈ Icc 1 Q, M * (1 / (q : ℝ) ^ 2) ≤ 2 * M := by
  rw [r2_weighted_sum_factor_aux Q M]
  have hsum : ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) ^ 2) ≤ 2 := by
    calc ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) ^ 2)
        ≤ ∑ q ∈ Icc 1 Q, 2 * (1 / (q : ℝ) - 1 / ((q : ℝ) + 1)) := by
          refine Finset.sum_le_sum ?_
          intro q hq
          exact r2_inv_sq_le_telescope_aux q (Finset.mem_Icc.mp hq).1
      _ = 2 * ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) - 1 / ((q : ℝ) + 1)) := by
          rw [Finset.mul_sum]
      _ = 2 * (1 - 1 / ((Q : ℝ) + 1)) := by
          rw [r2_telescope_sum_aux Q]
      _ ≤ 2 * 1 := by
          exact mul_le_mul_of_nonneg_left (r2_telescope_le_one_aux Q) (by norm_num)
      _ = 2 := by norm_num
  calc M * ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) ^ 2) ≤ M * 2 :=
        mul_le_mul_of_nonneg_left hsum hM
    _ = 2 * M := by ring

/-- Auxiliary logarithm bound on the allowed range. -/
private theorem r2_log_absorb_log_ge_one_aux (x : ℝ) (hx : 3 ≤ x) :
    1 ≤ log x := by
  have h3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)]
    exact Real.exp_one_lt_three.le
  exact h3.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx)

/-- Auxiliary monotonicity step for real powers. -/
private theorem r2_log_absorb_rpow_step_aux (u A : ℝ) (hu : 1 ≤ u) (hA : 0 < A) :
    u ^ A ≤ u ^ (A + 1) := by
  exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)

/-- Auxiliary comparison of quotients with positive denominators. -/
private theorem r2_log_absorb_div_step_aux (P u v : ℝ) (hP : 0 ≤ P) (hu : 0 < u)
    (huv : u ≤ v) :
    P / v ≤ P / u := by
  exact div_le_div_of_nonneg_left hP hu huv

/-- LEAF: for x at least 3, positive A and positive C, the factor with one extra power of
log x in the denominator is at most the same expression with the exponent A, so the extra
log power required by summing the reciprocal square majorant can be absorbed. -/
theorem leaf_r2_log_absorb (x θ A C : ℝ) (hx : 3 ≤ x) (hA : 0 < A) (hC : 0 < C) :
    2 * (C * x ^ θ / log x ^ (A + 1)) ≤ 2 * (C * x ^ θ / log x ^ A) := by
  have hxpos : 0 < x := by linarith
  have hlog : 1 ≤ log x := r2_log_absorb_log_ge_one_aux x hx
  have hlogpos : 0 < log x := lt_of_lt_of_le zero_lt_one hlog
  have hpow : log x ^ A ≤ log x ^ (A + 1) :=
    r2_log_absorb_rpow_step_aux (log x) A hlog hA
  have hnum : 0 ≤ C * x ^ θ :=
    mul_nonneg hC.le (Real.rpow_pos_of_pos hxpos θ).le
  have hden : 0 < log x ^ A := Real.rpow_pos_of_pos hlogpos A
  have hdiv : C * x ^ θ / log x ^ (A + 1) ≤ C * x ^ θ / log x ^ A :=
    r2_log_absorb_div_step_aux (C * x ^ θ) (log x ^ A)
      (log x ^ (A + 1)) hnum hden hpow
  exact mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 2)

open Classical in
/-- The target estimate assembled from the five leaves: split each nonprincipal character sum
at the square-root conductor cutoff, apply the two pointwise conductor bounds, sum the
resulting reciprocal square majorant, and absorb the extra log power. -/
theorem leaf_split118_wu_R2_nonprincipal_split :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊, 1 / (q.totient : ℝ) *
          wuR2Inner g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (z q) (h q) q (a q) ≤
            K * x ^ θ / log x ^ A := by
  intro θ ε A hε hθ hθ1 hA
  obtain ⟨B1, hB1, C1, hC1, x01, hx01, H1⟩ :=
    leaf_r2_small_conductor θ ε A hε hθ hθ1 hA
  obtain ⟨B2, hB2, C2, hC2, x02, hx02, H2⟩ :=
    leaf_r2_large_conductor θ ε A hε hθ hθ1 hA
  have hB : 0 < max B1 B2 := lt_of_lt_of_le hB1 (le_max_left _ _)
  have hCsum : 0 < C1 + C2 := by linarith
  refine ⟨max B1 B2, hB, 2 * (C1 + C2), by positivity, max x01 x02, ?_⟩
  intro x hx g hg a h z ha hh hz
  have hx01x : x01 ≤ x := le_trans (le_max_left _ _) hx
  have hx02x : x02 ≤ x := le_trans (le_max_right _ _) hx
  have hx3 : 3 ≤ x := le_trans hx01 hx01x
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)]
    exact Real.exp_one_lt_three.le
  have hlog : (1 : ℝ) ≤ Real.log x :=
    le_trans hlog3 (Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx3)
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < log x := lt_of_lt_of_le zero_lt_one hlog
  have hxpowpos : 0 < x ^ θ := Real.rpow_pos_of_pos hxpos θ
  have hlogpowpos : 0 < log x ^ (A + 1) := Real.rpow_pos_of_pos hlogpos (A + 1)
  have hMnonneg : 0 ≤ (C1 + C2) * x ^ θ / log x ^ (A + 1) := by positivity
  let Q := ⌊x ^ (θ - 1 / 2) / log x ^ max B1 B2⌋₊
  let L := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊
  let R := ⌊x ^ (1 / 2)⌋₊
  calc ∑ q ∈ Icc 1 Q,
        1 / (q.totient : ℝ) * wuR2Inner g L (z q) (h q) q (a q)
      ≤ ∑ q ∈ Icc 1 Q,
          ((C1 + C2) * x ^ θ / log x ^ (A + 1)) * (1 / (q : ℝ) ^ 2) := by
        refine Finset.sum_le_sum ?_
        intro q hqmem
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqmem).1
        have hqQ : q ≤ Q := (Finset.mem_Icc.mp hqmem).2
        have hqQ' : q ≤ ⌊x ^ (θ - 1 / 2) / log x ^ max B1 B2⌋₊ := hqQ
        have hs := H1 (max B1 B2) (le_max_left _ _) x hx01x g hg a h z ha hh hz
          q hq1 hqQ'
        have hl := H2 (max B1 B2) (le_max_right _ _) x hx02x g hg a h z ha hh hz
          q hq1 hqQ'
        have hdec := leaf_r2_inner_decomp g L (z q) (h q) q (a q) R hq1
        have hqφ : (0 : ℝ) < (q.totient : ℝ) := by
          exact_mod_cast Nat.totient_pos.2 (by omega : 0 < q)
        have hweighted := mul_le_mul_of_nonneg_left hdec
          (by positivity : (0 : ℝ) ≤ 1 / (q.totient : ℝ))
        have hsum := add_le_add hs hl
        have hcomb : 1 / (q.totient : ℝ) * wuR2Inner g L (z q) (h q) q (a q) ≤
            C1 * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) +
              C2 * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) := by
          linarith
        have hring : C1 * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) +
              C2 * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) =
            ((C1 + C2) * x ^ θ / log x ^ (A + 1)) * (1 / (q : ℝ) ^ 2) := by
          ring
        linarith
    _ ≤ 2 * ((C1 + C2) * x ^ θ / log x ^ (A + 1)) := by
        exact leaf_r2_weighted_inv_sq_sum Q
          ((C1 + C2) * x ^ θ / log x ^ (A + 1)) hMnonneg
    _ ≤ 2 * ((C1 + C2) * x ^ θ / log x ^ A) := by
        exact leaf_r2_log_absorb x θ A (C1 + C2) hx3 hA hCsum
    _ = (2 * (C1 + C2)) * x ^ θ / log x ^ A := by ring


end LeanLab.Cai2002
