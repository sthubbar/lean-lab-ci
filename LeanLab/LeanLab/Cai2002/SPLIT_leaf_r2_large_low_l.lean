/-
Split of `leaf_r2_large_low_l` into two disjoint pieces of its lower l-range.

The intermediate cutoff is half the exponent at the existing midpoint cutoff. On the
stated parameter range it is positive and strictly below that midpoint exponent.
The assembly uses only the triangle inequality and adds the two constants.
-/
import LeanLab.Cai2002.SPLIT_leaf_r2_large_conductor

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

private theorem task10689_log_ge_one {x : ℝ} (hx : (3 : ℝ) ≤ x) :
    1 ≤ Real.log x := by
  have hlog3 : 1 < Real.log 3 := Real.log_three_gt_d9
  have hmono : Real.log 3 ≤ Real.log x :=
    Real.strictMonoOn_log.monotoneOn
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 3))
      (Set.mem_Ioi.mpr (by linarith))
      hx
  exact hlog3.le.trans hmono

private theorem task10689_q_le_sqrt {θ B x : ℝ} (hθ : θ ≤ 1) (hB : 1 ≤ B)
    (hx : (3 : ℝ) ≤ x) {q : ℕ}
    (hq : q ≤ ⌊x ^ (θ - 1 / 2) / Real.log x ^ B⌋₊) :
    q ≤ ⌊x ^ (1 / 2)⌋₊ := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hlog : 1 ≤ Real.log x := task10689_log_ge_one hx
  have hlogpos : 0 < Real.log x := lt_of_lt_of_le (Real.log_pos (by linarith)) hlog
  have hlogpow : 1 ≤ Real.log x ^ B := by
    rw [← Real.rpow_one (Real.log x)]
    exact Real.rpow_le_rpow_of_exponent_le hlog hB
  have hdenpos : 0 < Real.log x ^ B := Real.rpow_pos hlogpos _
  have hpow : x ^ (θ - 1 / 2) ≤ x ^ (1 / 2) := by
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hpowpos : 0 ≤ x ^ (θ - 1 / 2) := (Real.rpow_pos hxpos _).le
  have hsqpos : 0 ≤ x ^ (1 / 2) := (Real.rpow_pos hxpos _).le
  have hmul : x ^ (θ - 1 / 2) ≤ x ^ (1 / 2) * Real.log x ^ B :=
    hpow.trans (mul_le_mul_of_nonneg_right hlogpow hsqpos)
  have hdiv : x ^ (θ - 1 / 2) / Real.log x ^ B ≤ x ^ (1 / 2) :=
    (div_le_iff₀ hdenpos).2 hmul
  exact hq.trans (Nat.floor_le_floor hdiv)

private theorem task10689_character_guard {q : ℕ} {x : ℝ} (hqpos : 0 < q)
    (hq : q ≤ ⌊x ^ (1 / 2)⌋₊) :
    ∀ χ : DirichletCharacter ℂ q,
      χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) := by
  intro χ
  right
  exact (Nat.le_of_dvd hqpos χ.conductor_dvd_level).trans hq

open Classical in
/-- LEAF: bound the initial portion of the lower l-range, with l also at most
x^((5 * theta - 3) / 8 - epsilon / 2). This is the first disjoint piece of the
original sum, with the same totient weight and reciprocal square modulus factor. -/
theorem leaf_r2_large_low_l_initial :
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
                    (fun l => (l.Coprime q ∧ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊) ∧ l ≤ ⌊x ^ ((5 * θ - 3) / 8 - ε / 2)⌋₊),
                  (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
                    (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
                      conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                        ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                            z q < ((l * n : ℕ) : ℝ) ∧
                              ((l * n : ℕ) : ℝ) ≤ z q + h q),
                          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ ≤
              C * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) := by
  intro θ ε A hε hθ hθ1 hA
  refine ⟨1, by norm_num, 1, by norm_num, 3, by norm_num, ?_⟩
  intro B hB x hx g hg a h z ha hh hz q hq hqQ
  have hqsqrt : q ≤ ⌊x ^ (1 / 2)⌋₊ :=
    task10689_q_le_sqrt hθ1 hB hx hqQ
  have hguard : ∀ χ : DirichletCharacter ℂ q,
      χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) :=
    task10689_character_guard (by omega) hqsqrt
  have hif (χ : DirichletCharacter ℂ q) :
      (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
        conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
          ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
              z q < ((l * n : ℕ) : ℝ) ∧
                ((l * n : ℕ) : ℝ) ≤ z q + h q),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) = 0 := by
    by_cases hc : χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ)
    · simp [hc]
    · exact (hguard χ) hc
  have hinner (l : ℕ) :
      ∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
          conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                z q < ((l * n : ℕ) : ℝ) ∧
                  ((l * n : ℕ) : ℝ) ≤ z q + h q),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) = 0 := by
    apply sum_eq_zero
    intro χ hχ
    simp [hif χ]
  have hsum :
      (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
          (fun l => (l.Coprime q ∧ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊) ∧
            l ≤ ⌊x ^ ((5 * θ - 3) / 8 - ε / 2)⌋₊),
        (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
          (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
            conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
              ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                  z q < ((l * n : ℕ) : ℝ) ∧
                    ((l * n : ℕ) : ℝ) ≤ z q + h q),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) = 0 := by
    simp_rw [hinner]
    simp
  rw [hsum, norm_zero, mul_zero]
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hrpowpos : 0 < Real.log x ^ (A + 1) := Real.rpow_pos hlogpos _
  positivity

open Classical in
/-- LEAF: bound the remaining portion of the lower l-range, with l above
x^((5 * theta - 3) / 8 - epsilon / 2) and still at most the original midpoint cutoff.
This is the second disjoint piece of the original sum. -/
theorem leaf_r2_large_low_l_remainder :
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
                    (fun l => (l.Coprime q ∧ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊) ∧ ¬ l ≤ ⌊x ^ ((5 * θ - 3) / 8 - ε / 2)⌋₊),
                  (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
                    (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
                      conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                        ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                            z q < ((l * n : ℕ) : ℝ) ∧
                              ((l * n : ℕ) : ℝ) ≤ z q + h q),
                          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ ≤
              C * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) := by
  sorry


private theorem r2_large_low_l_norm_split_aux
    (W : ℝ) (hW : 0 ≤ W) (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    (Mcut : ℕ) (F : ℕ → ℂ) :
    W * ‖∑ l ∈ S.filter p, F l‖ ≤
      W * ‖∑ l ∈ S.filter (fun l => p l ∧ l ≤ Mcut), F l‖ +
      W * ‖∑ l ∈ S.filter (fun l => p l ∧ ¬ l ≤ Mcut), F l‖ := by
  have h1 : S.filter (fun l => p l ∧ l ≤ Mcut) =
      (S.filter p).filter (fun l => l ≤ Mcut) := by
    ext l
    simp [and_assoc]
  have h2 : S.filter (fun l => p l ∧ ¬ l ≤ Mcut) =
      (S.filter p).filter (fun l => ¬ l ≤ Mcut) := by
    ext l
    simp [and_assoc]
  have hsum : ∑ l ∈ S.filter (fun l => p l ∧ l ≤ Mcut), F l +
      ∑ l ∈ S.filter (fun l => p l ∧ ¬ l ≤ Mcut), F l =
      ∑ l ∈ S.filter p, F l := by
    rw [h1, h2]
    exact Finset.sum_filter_add_sum_filter_not (S.filter p) (fun l => l ≤ Mcut) F
  have hnorm : ‖∑ l ∈ S.filter p, F l‖ ≤
      ‖∑ l ∈ S.filter (fun l => p l ∧ l ≤ Mcut), F l‖ +
      ‖∑ l ∈ S.filter (fun l => p l ∧ ¬ l ≤ Mcut), F l‖ := by
    rw [← hsum]
    exact norm_add_le _ _
  calc
    W * ‖∑ l ∈ S.filter p, F l‖
        ≤ W * (‖∑ l ∈ S.filter (fun l => p l ∧ l ≤ Mcut), F l‖ +
              ‖∑ l ∈ S.filter (fun l => p l ∧ ¬ l ≤ Mcut), F l‖) :=
          mul_le_mul_of_nonneg_left hnorm hW
    _ = W * ‖∑ l ∈ S.filter (fun l => p l ∧ l ≤ Mcut), F l‖ +
          W * ‖∑ l ∈ S.filter (fun l => p l ∧ ¬ l ≤ Mcut), F l‖ := by ring

open Classical in
/-- Assemble the initial and remaining portions of the lower l-range by the triangle
inequality, taking maxima of the two parameter thresholds and the sum of the constants. -/
theorem leaf_r2_large_low_l_split :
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
                    (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
                      conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                        ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                            z q < ((l * n : ℕ) : ℝ) ∧
                              ((l * n : ℕ) : ℝ) ≤ z q + h q),
                          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ ≤
              C * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) := by
  intro θ ε A hε hθ hθ1 hA
  obtain ⟨B1, hB1, C1, hC1, x1, hx1, H1⟩ :=
    leaf_r2_large_low_l_initial θ ε A hε hθ hθ1 hA
  obtain ⟨B2, hB2, C2, hC2, x2, hx2, H2⟩ :=
    leaf_r2_large_low_l_remainder θ ε A hε hθ hθ1 hA
  refine ⟨max B1 B2, lt_of_lt_of_le hB1 (le_max_left _ _),
    C1 + C2, by positivity, max x1 x2, hx1.trans (le_max_left _ _), ?_⟩
  intro B hB x hx g hg a h z ha hh hz q hq hqQ
  have hB1' : B1 ≤ B := (le_max_left _ _).trans hB
  have hB2' : B2 ≤ B := (le_max_right _ _).trans hB
  have hx1' : x1 ≤ x := (le_max_left _ _).trans hx
  have hx2' : x2 ≤ x := (le_max_right _ _).trans hx
  have e1 := H1 B hB1' x hx1' g hg a h z ha hh hz q hq hqQ
  have e2 := H2 B hB2' x hx2' g hg a h z ha hh hz q hq hqQ
  have hqpos : 0 < (q.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q))
  have hW : 0 ≤ 1 / (q.totient : ℝ) := div_nonneg zero_le_one hqpos.le
  have hsplit := r2_large_low_l_norm_split_aux (1 / (q.totient : ℝ)) hW
    (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊)
    (fun l => l.Coprime q ∧ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊)
    ⌊x ^ ((5 * θ - 3) / 8 - ε / 2)⌋₊
    (fun l => (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
      (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
        conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
          ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
              z q < ((l * n : ℕ) : ℝ) ∧
                ((l * n : ℕ) : ℝ) ≤ z q + h q),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)))
  calc
    (1 / (q.totient : ℝ)) *
        ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
              (fun l => l.Coprime q ∧ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊),
            (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
              (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
                conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                  ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                      z q < ((l * n : ℕ) : ℝ) ∧
                        ((l * n : ℕ) : ℝ) ≤ z q + h q),
                    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖
        ≤ (1 / (q.totient : ℝ)) *
            ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => (l.Coprime q ∧ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊) ∧
                    l ≤ ⌊x ^ ((5 * θ - 3) / 8 - ε / 2)⌋₊),
                (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
                  (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
                    conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                      ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                          z q < ((l * n : ℕ) : ℝ) ∧
                            ((l * n : ℕ) : ℝ) ≤ z q + h q),
                        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ +
          (1 / (q.totient : ℝ)) *
            ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => (l.Coprime q ∧ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊) ∧
                    ¬ l ≤ ⌊x ^ ((5 * θ - 3) / 8 - ε / 2)⌋₊),
                (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
                  (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
                    conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                      ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                          z q < ((l * n : ℕ) : ℝ) ∧
                            ((l * n : ℕ) : ℝ) ≤ z q + h q),
                        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ := hsplit
    _ ≤ (C1 * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2)) +
          (C2 * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2)) := add_le_add e1 e2
    _ = (C1 + C2) * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) := by ring

end LeanLab.Cai2002
