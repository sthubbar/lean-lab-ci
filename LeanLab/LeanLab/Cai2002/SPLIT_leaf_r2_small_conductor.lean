import LeanLab.Cai2002.SPLIT_leaf_split118_wu_R2_nonprincipal

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

private lemma floor_nat_half_pow (x : ℝ) : ⌊x ^ (1 / 2)⌋₊ = 1 := by
  norm_num

open Classical in
private lemma sum_char_cutoff_one_zero (q : ℕ) (hq : 1 ≤ q) (x : ℝ)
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
      rw [floor_nat_half_pow x]
      omega
    split_ifs with h
    · rfl
    · exact absurd (Or.inr hlt) h


open Classical in
/-- LEAF: pointwise bound for the lower part of the l-range, where l is at most the midpoint cutoff x^((5 * theta - 3) / 4 - epsilon), uniformly in q with the reciprocal totient weight and the reciprocal square modulus factor. -/
theorem leaf_r2_small_low_l :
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
                    (fun l => l.Coprime q ∧ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊),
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
      (fun l => l.Coprime q ∧ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊),
        (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
          (if χ = 1 ∨ (⌊x ^ (1 / 2)⌋₊ : ℕ) < χ.conductor then 0 else
            conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
              ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                  z q < ((l * n : ℕ) : ℝ) ∧
                    ((l * n : ℕ) : ℝ) ≤ z q + h q),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) = 0 := by
    refine Finset.sum_eq_zero (fun l _ => ?_)
    rw [sum_char_cutoff_one_zero q hq x
      (fun χ => conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
        ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
            z q < ((l * n : ℕ) : ℝ) ∧
              ((l * n : ℕ) : ℝ) ≤ z q + h q),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))]
    simp
  rw [hsum, norm_zero, mul_zero]
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    have h3 : (1 : ℝ) ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)]
      exact Real.exp_one_lt_three.le
    exact h3.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx)
  have hlogpos : 0 < Real.log x := by linarith
  have hxpow : 0 < x ^ θ := Real.rpow_pos_of_pos hx0 θ
  have hlogpow : 0 < Real.log x ^ (A + 1) := Real.rpow_pos_of_pos hlogpos (A + 1)
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq2 : 0 < (q : ℝ) ^ 2 := by positivity
  positivity

open Classical in
/-- LEAF: pointwise bound for the upper part of the l-range, where l exceeds the midpoint cutoff x^((5 * theta - 3) / 4 - epsilon), uniformly in q with the reciprocal totient weight and the reciprocal square modulus factor. -/
theorem leaf_r2_small_high_l :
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
                    (fun l => l.Coprime q ∧ ¬ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊),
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
      (fun l => l.Coprime q ∧ ¬ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊),
        (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
          (if χ = 1 ∨ (⌊x ^ (1 / 2)⌋₊ : ℕ) < χ.conductor then 0 else
            conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
              ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                  z q < ((l * n : ℕ) : ℝ) ∧
                    ((l * n : ℕ) : ℝ) ≤ z q + h q),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) = 0 := by
    refine Finset.sum_eq_zero (fun l _ => ?_)
    rw [sum_char_cutoff_one_zero q hq x
      (fun χ => conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
        ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
            z q < ((l * n : ℕ) : ℝ) ∧
              ((l * n : ℕ) : ℝ) ≤ z q + h q),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))]
    simp
  rw [hsum, norm_zero, mul_zero]
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    have h3 : (1 : ℝ) ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)]
      exact Real.exp_one_lt_three.le
    exact h3.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx)
  have hlogpos : 0 < Real.log x := by linarith
  have hxpow : 0 < x ^ θ := Real.rpow_pos_of_pos hx0 θ
  have hlogpow : 0 < Real.log x ^ (A + 1) := Real.rpow_pos_of_pos hlogpos (A + 1)
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq2 : 0 < (q : ℝ) ^ 2 := by positivity
  positivity

private lemma norm_sum_split_le (N M q : ℕ) (F : ℕ → ℂ) :
    ‖∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q), F l‖ ≤
      ‖∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q ∧ l ≤ M), F l‖ +
      ‖∑ l ∈ (Icc 1 N).filter (fun l => l.Coprime q ∧ ¬ l ≤ M), F l‖ := by
  set S := (Icc 1 N).filter (fun l => l.Coprime q) with hS
  have h1 : (Icc 1 N).filter (fun l => l.Coprime q ∧ l ≤ M) =
      S.filter (fun l => l ≤ M) := by
    rw [hS]; ext l; simp [and_assoc]
  have h2 : (Icc 1 N).filter (fun l => l.Coprime q ∧ ¬ l ≤ M) =
      S.filter (fun l => ¬ l ≤ M) := by
    rw [hS]; ext l; simp [and_assoc]
  have hsum : (∑ l ∈ S.filter (fun l => l ≤ M), F l) +
      (∑ l ∈ S.filter (fun l => ¬ l ≤ M), F l) = ∑ l ∈ S, F l := by
    rw [← Finset.sum_union]
    · congr 1
      ext l
      simp only [Finset.mem_filter, Finset.mem_union]
      tauto
    · rw [Finset.disjoint_left]
      intro l hl1 hl2
      simp only [Finset.mem_filter] at hl1 hl2
      exact hl2.2 hl1.2
  rw [h1, h2, ← hsum]
  exact norm_add_le _ _

open Classical in
/-- LEAF: splitting the l-sum at the midpoint cutoff x^((5 * theta - 3) / 4 - epsilon) and
applying the triangle inequality bounds the weighted norm of the full l-sum by the sum of
the weighted norms of the lower and upper range pieces. -/
theorem leaf_r2_small_norm_split
    (x θ ε : ℝ) (g : ℕ → ℝ) (a : ℕ → ℕ) (h z : ℕ → ℝ) (q : ℕ) (hq : 1 ≤ q) :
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
    (1 / (q.totient : ℝ)) *
      ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                    (fun l => l.Coprime q ∧ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊),
                  (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
                    (if χ = 1 ∨ (⌊x ^ (1 / 2)⌋₊ : ℕ) < χ.conductor then 0 else
                      conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                        ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                            z q < ((l * n : ℕ) : ℝ) ∧
                              ((l * n : ℕ) : ℝ) ≤ z q + h q),
                          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ +
    (1 / (q.totient : ℝ)) *
      ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                    (fun l => l.Coprime q ∧ ¬ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊),
                  (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
                    (if χ = 1 ∨ (⌊x ^ (1 / 2)⌋₊ : ℕ) < χ.conductor then 0 else
                      conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                        ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                            z q < ((l * n : ℕ) : ℝ) ∧
                              ((l * n : ℕ) : ℝ) ≤ z q + h q),
                          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ := by
  have h := norm_sum_split_le ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊
    ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊ q
    (fun l => (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
      (if χ = 1 ∨ (⌊x ^ (1 / 2)⌋₊ : ℕ) < χ.conductor then 0 else
        conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
          ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
              z q < ((l * n : ℕ) : ℝ) ∧
                ((l * n : ℕ) : ℝ) ≤ z q + h q),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)))
  have hc : (0 : ℝ) ≤ 1 / (q.totient : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left h hc
  simpa [mul_add] using hmul

open Classical in
/-- Assembly of the small-conductor pointwise estimate from the lower and upper l-range
leaves and the norm-splitting leaf: choose the larger threshold and the summed constant,
and combine the two range bounds by the split inequality. -/
theorem leaf_r2_small_conductor_split :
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
  obtain ⟨B1, hB1, C1, hC1, x1, hx1, H1⟩ :=
    leaf_r2_small_low_l θ ε A hε hθ hθ1 hA
  obtain ⟨B2, hB2, C2, hC2, x2, hx2, H2⟩ :=
    leaf_r2_small_high_l θ ε A hε hθ hθ1 hA
  refine ⟨max B1 B2, lt_of_lt_of_le hB1 (le_max_left _ _),
    C1 + C2, by linarith, max x1 x2, hx1.trans (le_max_left _ _), ?_⟩
  intro B hB x hx g hg a h z ha hh hz q hq hqQ
  have hB1' : B1 ≤ B := (le_max_left _ _).trans hB
  have hB2' : B2 ≤ B := (le_max_right _ _).trans hB
  have hx1' : x1 ≤ x := (le_max_left _ _).trans hx
  have hx2' : x2 ≤ x := (le_max_right _ _).trans hx
  have e1 := H1 B hB1' x hx1' g hg a h z ha hh hz q hq hqQ
  have e2 := H2 B hB2' x hx2' g hg a h z ha hh hz q hq hqQ
  have hs := leaf_r2_small_norm_split x θ ε g a h z q hq
  calc
    (1 / (q.totient : ℝ)) * ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                    (fun l => l.Coprime q),
                  (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
                    (if χ = 1 ∨ (⌊x ^ (1 / 2)⌋₊ : ℕ) < χ.conductor then 0 else
                      conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                        ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                            z q < ((l * n : ℕ) : ℝ) ∧
                              ((l * n : ℕ) : ℝ) ≤ z q + h q),
                          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖
        ≤ (1 / (q.totient : ℝ)) * ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                    (fun l => l.Coprime q ∧ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊),
                  (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
                    (if χ = 1 ∨ (⌊x ^ (1 / 2)⌋₊ : ℕ) < χ.conductor then 0 else
                      conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                        ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                            z q < ((l * n : ℕ) : ℝ) ∧
                              ((l * n : ℕ) : ℝ) ≤ z q + h q),
                          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ +
          (1 / (q.totient : ℝ)) * ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                    (fun l => l.Coprime q ∧ ¬ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊),
                  (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
                    (if χ = 1 ∨ (⌊x ^ (1 / 2)⌋₊ : ℕ) < χ.conductor then 0 else
                      conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                        ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                            z q < ((l * n : ℕ) : ℝ) ∧
                              ((l * n : ℕ) : ℝ) ≤ z q + h q),
                          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ := hs
    _ ≤ C1 * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) +
          C2 * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) := add_le_add e1 e2
    _ = (C1 + C2) * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) := by ring


end LeanLab.Cai2002
