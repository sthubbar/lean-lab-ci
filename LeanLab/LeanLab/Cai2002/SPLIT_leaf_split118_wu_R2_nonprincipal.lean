import LeanLab.Cai2002.Split118WuChar

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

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
  sorry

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
  sorry

/-- LEAF: the finite sum over q up to Q of M divided by q squared is at most two times M
for every nonnegative M and every Q, by comparison with a telescoping or zeta sum. -/
theorem leaf_r2_weighted_inv_sq_sum (Q : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∑ q ∈ Icc 1 Q, M * (1 / (q : ℝ) ^ 2) ≤ 2 * M := by
  sorry

/-- LEAF: for x at least 3, positive A and positive C, the factor with one extra power of
log x in the denominator is at most the same expression with the exponent A, so the extra
log power required by summing the reciprocal square majorant can be absorbed. -/
theorem leaf_r2_log_absorb (x θ A C : ℝ) (hx : 3 ≤ x) (hA : 0 < A) (hC : 0 < C) :
    2 * (C * x ^ θ / log x ^ (A + 1)) ≤ 2 * (C * x ^ θ / log x ^ A) := by
  sorry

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
