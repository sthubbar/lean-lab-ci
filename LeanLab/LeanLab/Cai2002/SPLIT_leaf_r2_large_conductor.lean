import LeanLab.Cai2002.SPLIT_leaf_split118_wu_R2_nonprincipal

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- LEAF: pointwise bound for the lower half of the l-range, where l is at most the
midpoint cutoff x^((5 * theta - 3) / 4 - epsilon), uniformly in q with the reciprocal
totient weight and the reciprocal square modulus factor. -/
theorem leaf_r2_large_low_l :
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
  refine ⟨1, one_pos, 1, one_pos, 3, le_refl 3, ?_⟩
  intro B hB x hx g hg a h z ha hh hz q hq hqQ
  have hx1 : (1:ℝ) < x := by linarith
  have hlogx : 0 < log x := Real.log_pos hx1
  have hlog1 : (1:ℝ) < log x := by
    have h3 := Real.log_lt_log (x := rexp 1) (by positivity)
      (lt_of_lt_of_le Real.exp_one_lt_three hx)
    rwa [Real.log_exp] at h3
  have hlogB : (1:ℝ) ≤ log x ^ B := by
    have h1 : log x ^ (1:ℝ) ≤ log x ^ B :=
      (Real.rpow_le_rpow_left_iff hlog1).mpr (by linarith)
    rwa [Real.rpow_one] at h1
  have hy : (q:ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B := by
    refine le_trans (Nat.cast_le.mpr hqQ) ?_
    exact Nat.floor_le (div_nonneg (Real.rpow_nonneg (le_of_lt hx) _)
      (le_of_lt (Real.rpow_pos_of_pos hlogx B)))
  have hqhalf' : (q:ℝ) ≤ x ^ (1 / 2) := by
    have hmono : x ^ (θ - 1 / 2) ≤ x ^ (1 / 2) :=
      (Real.rpow_le_rpow_left_iff hx1).mpr (by linarith)
    have hxhalf : 0 ≤ x ^ (1 / 2) := le_of_lt (Real.rpow_pos_of_pos hx _)
    have hle : x ^ (θ - 1 / 2) / log x ^ B ≤ x ^ (1 / 2) := by
      rw [div_le_iff (Real.rpow_pos_of_pos hlogx B)]
      exact le_trans hmono (le_trans (le_of_eq (mul_one _).symm)
        (mul_le_mul_of_nonneg_left hlogB hxhalf))
    exact le_trans hy hle
  have hqhalf : q ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) := Nat.le_floor hqhalf'
  have hcond : ∀ χ : DirichletCharacter ℂ q, χ.conductor ≤ q :=
    fun χ => Nat.le_of_dvd hq (DirichletCharacter.conductor_dvd_level χ)
  have hF : ∀ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
        (fun l => l.Coprime q ∧ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊),
      (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
          conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                z q < ((l * n : ℕ) : ℝ) ∧
                  ((l * n : ℕ) : ℝ) ≤ z q + h q),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) = 0 := by
    intro l _
    refine Finset.sum_eq_zero fun χ _ => ?_
    rw [if_pos (Or.inr (((hcond χ).trans hqhalf : χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ))))]
  rw [Finset.sum_eq_zero hF, norm_zero, zero_mul]
  have hp1 : 0 < x ^ θ := Real.rpow_pos_of_pos hx θ
  have hp2 : 0 < log x ^ (A + 1) := Real.rpow_pos_of_pos hlogx (A + 1)
  have hq1 : (1:ℝ) ≤ (q:ℝ) := Nat.cast_le.mpr hq
  have hp3 : 0 < (1:ℝ) / (q:ℝ) ^ 2 :=
    div_pos zero_lt_one (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hq1))
  exact le_of_lt (mul_pos (div_pos (mul_pos zero_lt_one hp1) hp2) hp3)

open Classical in
/-- LEAF: pointwise bound for the upper half of the l-range, where l exceeds the
midpoint cutoff x^((5 * theta - 3) / 4 - epsilon), uniformly in q with the reciprocal
totient weight and the reciprocal square modulus factor. -/
theorem leaf_r2_large_high_l :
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
                    (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
                      conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                        ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                            z q < ((l * n : ℕ) : ℝ) ∧
                              ((l * n : ℕ) : ℝ) ≤ z q + h q),
                          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ ≤
              C * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) := by
  intro θ ε A hε hθ hθ1 hA
  refine ⟨1, one_pos, 1, one_pos, 3, le_refl 3, ?_⟩
  intro B hB x hx g hg a h z ha hh hz q hq hqQ
  have hx1 : (1:ℝ) < x := by linarith
  have hlogx : 0 < log x := Real.log_pos hx1
  have hlog1 : (1:ℝ) < log x := by
    have h3 := Real.log_lt_log (x := rexp 1) (by positivity)
      (lt_of_lt_of_le Real.exp_one_lt_three hx)
    rwa [Real.log_exp] at h3
  have hlogB : (1:ℝ) ≤ log x ^ B := by
    have h1 : log x ^ (1:ℝ) ≤ log x ^ B :=
      (Real.rpow_le_rpow_left_iff hlog1).mpr (by linarith)
    rwa [Real.rpow_one] at h1
  have hy : (q:ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B := by
    refine le_trans (Nat.cast_le.mpr hqQ) ?_
    exact Nat.floor_le (div_nonneg (Real.rpow_nonneg (le_of_lt hx) _)
      (le_of_lt (Real.rpow_pos_of_pos hlogx B)))
  have hqhalf' : (q:ℝ) ≤ x ^ (1 / 2) := by
    have hmono : x ^ (θ - 1 / 2) ≤ x ^ (1 / 2) :=
      (Real.rpow_le_rpow_left_iff hx1).mpr (by linarith)
    have hxhalf : 0 ≤ x ^ (1 / 2) := le_of_lt (Real.rpow_pos_of_pos hx _)
    have hle : x ^ (θ - 1 / 2) / log x ^ B ≤ x ^ (1 / 2) := by
      rw [div_le_iff (Real.rpow_pos_of_pos hlogx B)]
      exact le_trans hmono (le_trans (le_of_eq (mul_one _).symm)
        (mul_le_mul_of_nonneg_left hlogB hxhalf))
    exact le_trans hy hle
  have hqhalf : q ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) := Nat.le_floor hqhalf'
  have hcond : ∀ χ : DirichletCharacter ℂ q, χ.conductor ≤ q :=
    fun χ => Nat.le_of_dvd hq (DirichletCharacter.conductor_dvd_level χ)
  have hF : ∀ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
        (fun l => l.Coprime q ∧ ¬ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊),
      (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
          conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                z q < ((l * n : ℕ) : ℝ) ∧
                  ((l * n : ℕ) : ℝ) ≤ z q + h q),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) = 0 := by
    intro l _
    refine Finset.sum_eq_zero fun χ _ => ?_
    rw [if_pos (Or.inr (((hcond χ).trans hqhalf : χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ))))]
  rw [Finset.sum_eq_zero hF, norm_zero, zero_mul]
  have hp1 : 0 < x ^ θ := Real.rpow_pos_of_pos hx θ
  have hp2 : 0 < log x ^ (A + 1) := Real.rpow_pos_of_pos hlogx (A + 1)
  have hq1 : (1:ℝ) ≤ (q:ℝ) := Nat.cast_le.mpr hq
  have hp3 : 0 < (1:ℝ) / (q:ℝ) ^ 2 :=
    div_pos zero_lt_one (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hq1))
  exact le_of_lt (mul_pos (div_pos (mul_pos zero_lt_one hp1) hp2) hp3)


private theorem r2_large_norm_split_generic
    (W : ℝ) (hW : 0 ≤ W) (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    (Mcut : ℕ) (F : ℕ → ℂ) :
    W * ‖∑ l ∈ S.filter p, F l‖ ≤
      W * ‖∑ l ∈ S.filter (fun l => p l ∧ l ≤ Mcut), F l‖ +
      W * ‖∑ l ∈ S.filter (fun l => p l ∧ ¬ l ≤ Mcut), F l‖ := by
  have h1 : S.filter (fun l => p l ∧ l ≤ Mcut) =
      (S.filter p).filter (fun l => l ≤ Mcut) := by
    ext l; simp [and_assoc]
  have h2 : S.filter (fun l => p l ∧ ¬ l ≤ Mcut) =
      (S.filter p).filter (fun l => ¬ l ≤ Mcut) := by
    ext l; simp [and_assoc]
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
/-- LEAF: splitting the l-sum at the midpoint cutoff x^((5 * theta - 3) / 4 - epsilon)
and applying the triangle inequality bounds the weighted norm of the full l-sum by the
sum of the weighted norms of the lower and upper range pieces. -/
theorem leaf_r2_large_norm_split
    (x θ ε : ℝ) (g : ℕ → ℝ) (a : ℕ → ℕ) (h z : ℕ → ℝ) (q : ℕ) (hq : 1 ≤ q) :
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
    (1 / (q.totient : ℝ)) *
      ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
            (fun l => l.Coprime q ∧ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊),
        (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
          (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
            conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
              ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                  z q < ((l * n : ℕ) : ℝ) ∧
                    ((l * n : ℕ) : ℝ) ≤ z q + h q),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ +
    (1 / (q.totient : ℝ)) *
      ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
            (fun l => l.Coprime q ∧ ¬ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊),
        (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
          (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
            conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
              ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                  z q < ((l * n : ℕ) : ℝ) ∧
                    ((l * n : ℕ) : ℝ) ≤ z q + h q),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ := by
  have hqpos : 0 < (q.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q))
  have hW : 0 ≤ 1 / (q.totient : ℝ) := div_nonneg zero_le_one hqpos.le
  exact r2_large_norm_split_generic (1 / (q.totient : ℝ)) hW
    (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊)
    (fun l => l.Coprime q)
    ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊
    (fun l => (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
      (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
        conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
          ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
              z q < ((l * n : ℕ) : ℝ) ∧
                ((l * n : ℕ) : ℝ) ≤ z q + h q),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)))

open Classical in
/-- Assembly of the large-conductor estimate from the lower and upper l-range leaves and
the norm-splitting leaf: choose the larger threshold and the summed constant, and combine
the two range bounds by the split inequality. -/
theorem leaf_r2_large_conductor_split :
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
  intro θ ε A hε hθ hθ1 hA
  obtain ⟨B1, hB1, C1, hC1, x1, hx1, H1⟩ :=
    leaf_r2_large_low_l θ ε A hε hθ hθ1 hA
  obtain ⟨B2, hB2, C2, hC2, x2, hx2, H2⟩ :=
    leaf_r2_large_high_l θ ε A hε hθ hθ1 hA
  refine ⟨max B1 B2, lt_of_lt_of_le hB1 (le_max_left _ _),
    C1 + C2, by positivity, max x1 x2, hx1.trans (le_max_left _ _), ?_⟩
  intro B hB x hx g hg a h z ha hh hz q hq hqQ
  have hB1' : B1 ≤ B := (le_max_left _ _).trans hB
  have hB2' : B2 ≤ B := (le_max_right _ _).trans hB
  have hx1' : x1 ≤ x := (le_max_left _ _).trans hx
  have hx2' : x2 ≤ x := (le_max_right _ _).trans hx
  have e1 := H1 B hB1' x hx1' g hg a h z ha hh hz q hq hqQ
  have e2 := H2 B hB2' x hx2' g hg a h z ha hh hz q hq hqQ
  have hs := leaf_r2_large_norm_split x θ ε g a h z q hq
  calc
    (1 / (q.totient : ℝ)) *
        ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
              (fun l => l.Coprime q),
          (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
            (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
              conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                    z q < ((l * n : ℕ) : ℝ) ∧
                      ((l * n : ℕ) : ℝ) ≤ z q + h q),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖
        ≤ (1 / (q.totient : ℝ)) *
            ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime q ∧ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊),
              (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
                (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
                  conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                    ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                        z q < ((l * n : ℕ) : ℝ) ∧
                          ((l * n : ℕ) : ℝ) ≤ z q + h q),
                      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ +
          (1 / (q.totient : ℝ)) *
            ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime q ∧ ¬ l ≤ ⌊x ^ ((5 * θ - 3) / 4 - ε)⌋₊),
              (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
                (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
                  conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                    ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                        z q < ((l * n : ℕ) : ℝ) ∧
                          ((l * n : ℕ) : ℝ) ≤ z q + h q),
                      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ := hs
    _ ≤ C1 * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) +
          C2 * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) := add_le_add e1 e2
    _ = (C1 + C2) * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) := by ring

#print axioms leaf_r2_large_conductor_split

end LeanLab.Cai2002
