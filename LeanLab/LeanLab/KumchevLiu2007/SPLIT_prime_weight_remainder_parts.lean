/-
P0088 page 15, the remainder `leaf_weight_removal_remainder` of S5-KG1, split by an exact pointwise
identity into the prime powers with exponent at least two and the primes below the cutoff z0.
burst-20261209 S5-KG1 p2. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_prime_weight_removal_parts

namespace LeanLab.KumchevLiu2007.BlockSplit628.S5WeightRemoval

open LeanLab.KumchevLiu2007.BlockSplit628
open Real MeasureTheory Task556a
attribute [local instance] Classical.propDecidable

/-- The remainder coefficient is minus chi m times Lambda m over log m off the primes, plus minus
chi m on the primes below the cutoff, for every m. -/
theorem wr_pointwise {q : ℕ} (χ : DirichletCharacter ℂ q) (X B ε : ℝ) (m : ℕ) :
    squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε)
        (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ)) m -
      squareCharacterCoefficient χ
        (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m *
        ((1 / Real.log (m : ℝ) : ℝ) : ℂ) =
    (if m.Prime then 0 else
        -(χ m * ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ))) +
      (if m.Prime ∧ ¬ Task506b.z0 X B ε ≤ (m : ℝ) then -χ m else 0) := by
  unfold squareCharacterCoefficient blockSquarePrimeWeight
  by_cases hp : m.Prime
  · have hlog : Real.log (m : ℝ) ≠ 0 := by
      have : (1 : ℝ) < m := by exact_mod_cast hp.one_lt
      exact (Real.log_pos this).ne'
    have hL : (ArithmeticFunction.vonMangoldt m : ℝ) = Real.log m :=
      ArithmeticFunction.vonMangoldt_apply_prime hp
    beta_reduce
    simp only [hL]
    simp only [Complex.ofReal_div, Complex.ofReal_one]
    have hlogC : ((Real.log (m : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlog
    generalize ((Real.log (m : ℝ) : ℝ) : ℂ) = ℓ at hlogC ⊢
    by_cases hz : Task506b.z0 X B ε ≤ (m : ℝ)
    · simp only [hp, hz, true_and, not_true_eq_false, ite_true, ite_false]
      split_ifs <;> first
        | ring1
        | (simp [mul_assoc, hlogC]; done)
        | (field_simp; done)
        | (field_simp; ring1)
        | (simp [mul_assoc, hlogC]; ring1)
    · simp only [hp, hz, true_and, not_false_eq_true, ite_true, ite_false]
      split_ifs <;> first
        | ring1
        | (simp [mul_assoc, hlogC]; done)
        | (field_simp; done)
        | (field_simp; ring1)
        | (simp [mul_assoc, hlogC]; ring1)
  · simp only [hp, false_and, ite_false, Complex.ofReal_div, Complex.ofReal_one]
    split_ifs <;> ring

/-- LEAF: P0088 page 15, the prime powers p^k with k at least 2 in the square window carry weight
chi m Lambda m over log m of size at most 1, and at most u / Y^(3/4) plus a multiple of log X of
them lie in each window t < m^2 at most t + u, so the energy is at most C W^2 log X^B to the minus
4, since W is at least Y^(5/8). Class MEDIUM. -/
theorem leaf_weight_removal_prime_powers (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (fun m => if m.Prime then 0 else
            -(χ m * ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C, X₀, hC, hPower⟩ := leaf_prime_power_energy B ε hB hε hε'
  refine ⟨C, X₀, hC, ?_⟩
  intro X hX W hW₁ hW₂ q hq hqP χ hχ u hu₁ hu₂
  let power : ℕ → ℂ := fun m => if IsPrimePow m ∧ ¬ m.Prime then
    ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0
  have hEq : ∀ m ∈ squareWindow (windowY X ε),
      (if m.Prime then 0 else
        -(χ m * ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ))) =
        -power m := by
    intro m _
    by_cases hp : m.Prime
    · simp [hp, power]
    by_cases hpp : IsPrimePow m
    · simp [hp, hpp, power, mul_comm]
    · simp [hp, hpp, power, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
  rw [additiveSquareEnergy_congr hEq]
  simpa only [additiveSquareEnergy, Finset.sum_neg_distrib, norm_neg, power] using
    hPower X hX W hW₁ hW₂ q hq hqP χ hχ u hu₁ hu₂

/-- For X at least 256 the cutoff z0 lies below every m of the square window. -/
lemma sp_z0_le (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) (X : ℝ) (hX : 256 ≤ X) (m : ℕ)
    (hm : m ∈ squareWindow (windowY X ε)) : Task506b.z0 X B ε ≤ (m : ℝ) := by
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hX0 : (0 : ℝ) < X := by linarith
  set Y := windowY X ε with hYdef
  have hYeq : Task506b.Y X ε = Y := rfl
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hX0 _
  -- Y ≥ 16
  have hY16 : (16 : ℝ) ≤ Y := by
    have h1 : X ^ (1 / 2 : ℝ) ≤ Y :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have h2 : (16 : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      rw [show (16 : ℝ) = Real.sqrt (16 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  set r := Y ^ (1 / 4 : ℝ) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hY0.le _
  have hr4 : r ^ 4 = Y := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hr2 : (2 : ℝ) ≤ r := by
    by_contra h
    push Not at h
    have : r ^ 4 < 2 ^ 4 := pow_lt_pow_left₀ h hr0 (by norm_num)
    rw [hr4] at this; linarith
  have hsq : Real.sqrt Y = r * r := by
    rw [Real.sqrt_eq_rpow, hr, ← Real.rpow_add hY0]; norm_num
  have hL : (1 : ℝ) ≤ Real.log X ^ B := by
    have : (1 : ℝ) ≤ Real.log X := by
      rw [Real.le_log_iff_exp_le hX0]
      exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hX
    exact Real.one_le_rpow this hB.le
  have hP : (Real.log X ^ B) ^ (-2 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ hL (by norm_num)
  have hm' : Real.sqrt Y / 2 ≤ (m : ℝ) := (Finset.mem_filter.mp hm).2.1
  have hz : Task506b.z0 X B ε = r * (Real.log X ^ B) ^ (-2 : ℤ) := by
    unfold Task506b.z0; rw [hYeq]
  rw [hz]
  calc r * (Real.log X ^ B) ^ (-2 : ℤ) ≤ r * 1 := mul_le_mul_of_nonneg_left hP hr0
    _ ≤ Real.sqrt Y / 2 := by rw [hsq]; nlinarith
    _ ≤ m := hm'

/-- So the small prime coefficient has zero energy. -/
theorem sp_energy_zero (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) (X : ℝ) (hX : 256 ≤ X)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℝ) :
    additiveSquareEnergy (windowY X ε) u
      (fun m => if m.Prime ∧ ¬ Task506b.z0 X B ε ≤ (m : ℝ) then -χ m else 0) = 0 := by
  unfold additiveSquareEnergy
  have : ∀ t : ℝ, ‖∑ m ∈ (squareWindow (windowY X ε)).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
      (if m.Prime ∧ ¬ Task506b.z0 X B ε ≤ (m : ℝ) then -χ m else 0)‖ ^ 2 = 0 := by
    intro t
    rw [Finset.sum_eq_zero]
    · simp
    · intro m hm
      have := sp_z0_le B ε hB hε X hX m (Finset.mem_filter.mp hm).1
      simp [this]
  simp only [this, intervalIntegral.integral_zero]

/-- PROVED in burst-20261209 S5-KG1 p3, formerly a LEAF of class EASY. P0088 page 8 display 34
and page 15, the primes below the cutoff z0 = Y^(1/4) times log X^B to the minus 2 do not meet the
square window, which starts at the square root of Y over 2, once X is large, so this energy
vanishes. -/
theorem leaf_weight_removal_small_primes (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (fun m => if m.Prime ∧ ¬ Task506b.z0 X B ε ≤ (m : ℝ) then -χ m else 0) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  refine ⟨1, 256, one_pos, ?_⟩
  intro X hX W _ _ q _ _ χ _ u _ _
  rw [sp_energy_zero B ε hB hε X hX χ u]
  have hP : 0 ≤ (Real.log X ^ B) ^ (-4 : ℤ) :=
    zpow_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) _
  exact mul_nonneg (mul_nonneg one_pos.le (sq_nonneg _)) hP

/-- P0088 page 15, the exact statement of `leaf_weight_removal_remainder`, from the pointwise
identity `wr_pointwise` and the energy triangle inequality.
CONDITIONAL ON `leaf_weight_removal_prime_powers` and `leaf_weight_removal_small_primes`. -/
theorem weight_removal_remainder_of_parts (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (fun m => squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε)
              (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ)) m -
            squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m *
            ((1 / Real.log (m : ℝ) : ℝ) : ℂ)) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C1, X1, hC1, h1⟩ := leaf_weight_removal_prime_powers B ε hB hε hε'
  obtain ⟨C2, X2, hC2, h2⟩ := leaf_weight_removal_small_primes B ε hB hε hε'
  refine ⟨2 * C1 + 2 * C2, max (max X1 X2) 2, by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hx1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hx2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hY0 : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith) _
  rw [show (fun m : ℕ => squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε)
              (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ)) m -
            squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m *
            ((1 / Real.log (m : ℝ) : ℝ) : ℂ)) =
      fun m : ℕ => (if m.Prime then 0 else
          -(χ m * ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ))) +
        (if m.Prime ∧ ¬ Task506b.z0 X B ε ≤ (m : ℝ) then -χ m else 0) from
      funext fun m => wr_pointwise χ X B ε m]
  have hA := h1 X hx1 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hB' := h2 X hx2 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  refine (wr_energy_add_le hY0 u _ _).trans ?_
  calc _ ≤ 2 * (C1 * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) +
        2 * (C2 * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) := by gcongr
    _ = (2 * C1 + 2 * C2) * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by ring

/-- The twin check against the KG1 LEAF. -/
example : type_of% @weight_removal_remainder_of_parts =
    type_of% @leaf_weight_removal_remainder := rfl

end LeanLab.KumchevLiu2007.BlockSplit628.S5WeightRemoval

#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S5WeightRemoval.wr_pointwise
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S5WeightRemoval.leaf_weight_removal_small_primes
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S5WeightRemoval.weight_removal_remainder_of_parts
