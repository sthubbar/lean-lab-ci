import LeanLab.KumchevLiu2007.SPLIT_block_square_prime_power_parts
import LeanLab.KumchevLiu2007.SPLIT_block_square_log_freeze

/-!
Kumchev and Liu 2007, P0088 page 15, removal of the von Mangoldt weight in the
prime part of A2.2. On the square window the prime coefficient equals the von
Mangoldt coefficient over log m minus the prime power terms, once the cutoff
z0 of page 8 display 34 lies below the window. The two remainders are leaves:
freezing log m by partial summation, and the prime powers.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Task556a MeasureTheory

/-- P0088 page 8 display 34 and page 2 display 5: for large X the cutoff
z0 = Y ^ (1/4) P ^ (-2) lies below every m of the square window, and every
such m is at least 2. -/
theorem eventually_z0_le_squareWindow (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ m ∈ squareWindow (windowY X ε),
      Task506b.z0 X B ε ≤ (m : ℝ) ∧ (2 : ℝ) ≤ m := by
  refine ⟨4096, fun X hX m hm => ?_⟩
  have hX0 : 0 < X := by linarith
  set Y := windowY X ε with hYdef
  have hY16 : 16 ≤ Y := by
    have h1 : X ^ (7 / 12 : ℝ) ≤ Y := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (4096 : ℝ) ^ (7 / 12 : ℝ) ≤ X ^ (7 / 12 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hX (by norm_num)
    have h3 : (4096 : ℝ) ^ (7 / 12 : ℝ) = 128 := by
      rw [show (4096 : ℝ) = 2 ^ (12 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hY0 : 0 ≤ Y := by linarith
  have hm' := (Finset.mem_filter.mp hm).2.1
  set s := Y ^ (1 / 4 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hY0 _
  have hs4 : s ^ 4 = Y := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hY0]
    norm_num
  have hsq : Real.sqrt Y = s ^ 2 := by
    rw [← hs4, show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hs2 : 2 ≤ s := by
    by_contra h
    push_neg at h
    have := pow_lt_pow_left₀ h hs0 (by norm_num : (4 : ℕ) ≠ 0)
    norm_num at this
    linarith
  have hL : 1 ≤ Real.log X ^ B := by
    have hl : 1 ≤ Real.log X := by
      rw [Real.le_log_iff_exp_le hX0]
      exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hX
    exact Real.one_le_rpow hl hB.le
  have hP : (Real.log X ^ B) ^ (-2 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ hL (by norm_num)
  have hz : Task506b.z0 X B ε = s * (Real.log X ^ B) ^ (-2 : ℤ) := rfl
  constructor
  · rw [hz]
    calc s * (Real.log X ^ B) ^ (-2 : ℤ) ≤ s * 1 := mul_le_mul_of_nonneg_left hP hs0
      _ ≤ s ^ 2 / 2 := by nlinarith
      _ = Real.sqrt Y / 2 := by rw [hsq]
      _ ≤ m := hm'
  · nlinarith

/-- P0088 page 15: on the square window, once the cutoff is below m and m is at
least 2, the prime coefficient is the von Mangoldt coefficient over log m minus
the prime powers with exponent at least two, each of weight Lambda(m) / log m. -/
theorem prime_coefficient_eq_vonMangoldt_div_log {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X B ε : ℝ) (m : ℕ) (hz : Task506b.z0 X B ε ≤ (m : ℝ)) (hm : (2 : ℝ) ≤ m) :
    squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε)
        (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ)) m =
      squareCharacterCoefficient χ
          (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m /
          ((Real.log (m : ℝ) : ℝ) : ℂ) -
        (if IsPrimePow m ∧ ¬ m.Prime then
          ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0) := by
  have hlog : (Real.log (m : ℝ) : ℂ) ≠ 0 := by
    have := Real.log_pos (by linarith : (1 : ℝ) < m)
    exact_mod_cast this.ne'
  unfold squareCharacterCoefficient blockSquarePrimeWeight
  simp only [Complex.ofReal_div, Complex.ofReal_one]
  by_cases hp : m.Prime
  · have hΛ : ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) = ((Real.log (m : ℝ) : ℝ) : ℂ) := by
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [hΛ]
    simp only [hp, hz, and_self, if_true, not_true_eq_false, and_false, if_false]
    generalize ((Real.log (m : ℝ) : ℝ) : ℂ) = L at hlog ⊢
    split_ifs <;> field_simp <;> ring
  · simp only [hp, false_and, if_false, not_false_eq_true, and_true]
    by_cases hpp : IsPrimePow m
    · simp only [hpp, if_true]
      generalize ((Real.log (m : ℝ) : ℝ) : ℂ) = L at hlog ⊢
      split_ifs <;> field_simp <;> ring
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
      simp only [hpp, if_false, Complex.ofReal_zero, mul_zero, zero_mul]
      generalize ((Real.log (m : ℝ) : ℝ) : ℂ) = L at hlog ⊢
      split_ifs <;> field_simp <;> ring

/-- P0088 page 5 hypothesis A2.2: only coefficients inside the square window
enter the fixed window energy. -/
theorem additiveSquareEnergy_congr {Y u : ℝ} {a b : ℕ → ℂ}
    (h : ∀ m ∈ squareWindow Y, a m = b m) :
    additiveSquareEnergy Y u a = additiveSquareEnergy Y u b := by
  unfold additiveSquareEnergy
  congr 1
  ext t
  rw [Finset.sum_congr rfl (fun m hm => h m (Finset.mem_filter.mp hm).1)]

/-- P0088 page 5 hypothesis A2.2: the fixed window integrand is a bounded
measurable step function. -/
theorem additiveSquareEnergy_integrable (Y u : ℝ) (c : ℕ → ℂ) :
    IntervalIntegrable (fun t : ℝ => ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2)
      volume (Y / 4) Y := by
  have hmeas : Measurable (fun t : ℝ => ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) := by
    simp_rw [Finset.sum_filter]
    refine (Measurable.norm (Finset.measurable_sum _ fun m _ => ?_)).pow_const 2
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add measurable_const))
  refine (intervalIntegrable_const (c := (∑ m ∈ squareWindow Y, ‖c m‖) ^ 2)).mono_fun'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))

/-- The fixed window energy is nonnegative for Y at least 0. -/
theorem additiveSquareEnergy_nonneg {Y : ℝ} (hY : 0 ≤ Y) (u : ℝ) (c : ℕ → ℂ) :
    0 ≤ additiveSquareEnergy Y u c :=
  intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)

/-- P0088 page 5 hypothesis A2.2: the energy of a difference of coefficients is
at most twice the sum of the two energies. -/
theorem additiveSquareEnergy_sub_le {Y : ℝ} (hY : 0 ≤ Y) (u : ℝ) (a b : ℕ → ℂ) :
    additiveSquareEnergy Y u (fun m => a m - b m) ≤
      2 * additiveSquareEnergy Y u a + 2 * additiveSquareEnergy Y u b := by
  unfold additiveSquareEnergy
  have ha := (additiveSquareEnergy_integrable Y u a).const_mul (2 : ℝ)
  have hb := (additiveSquareEnergy_integrable Y u b).const_mul (2 : ℝ)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ha hb]
  refine intervalIntegral.integral_mono_on (by linarith)
    (additiveSquareEnergy_integrable Y u _) (ha.add hb) (fun t _ => ?_)
  rw [Finset.sum_sub_distrib]
  set x := ∑ m ∈ (squareWindow Y).filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), a m
  set y := ∑ m ∈ (squareWindow Y).filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), b m
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2).trans ?_
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- LEAF: P0088 page 15, partial summation removing the factor 1 / log m. Class MEDIUM.
For m in a window of length about u / sqrt Y near sqrt t, 1 / log m differs from
1 / log m0 at the left end by about u / (Y log^2 X); the von Mangoldt coefficient
has size at most log X. So the energy of the von Mangoldt coefficient over log m
is at most C times its energy over log^2 X plus the freezing error, which is
about u^4 / (Y^2 log^2 X) plus Y / log^2 X, below W^2 P^(-4). -/
theorem leaf_vonMangoldt_div_log_energy (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (fun m => squareCharacterCoefficient χ
            (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m /
            ((Real.log (m : ℝ) : ℝ) : ℂ)) ≤
          C * (additiveSquareEnergy (windowY X ε) u
            (squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) /
              Real.log X ^ 2 + W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) :=
  -- Split: freeze log m at log sqrt t, then integrate.
  vonMangoldt_div_log_energy_of_freeze B ε hB hε hε'

/-- LEAF: P0088 page 15, the prime powers with exponent at least two. Class MEDIUM.
Each has weight Lambda(m) / log m = 1 / k at most 1/2. On the square window an
m interval of length l near sqrt Y holds at most l / Y ^ (1/4) plus a multiple
of log X of them, so the energy is about u^2 / sqrt Y plus Y log^2 X, below
W^2 P^(-4) since W is at least Y ^ (5/8) and u at most 3 W. -/
theorem leaf_prime_power_energy (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (fun m => if IsPrimePow m ∧ ¬ m.Prime then
            ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) :=
  -- Split: count per window, integrated over t from Y/4 to Y.
  prime_power_energy_of_pointwise B ε hB hε hε'

/-- P0088 page 15, the removal of the von Mangoldt weight, exact twin of
leaf_block_square_prime_weight_removal. CONDITIONAL ON
leaf_vonMangoldt_div_log_energy and leaf_prime_power_energy. -/
theorem block_square_prime_weight_removal_of_parts (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε)
            (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * (additiveSquareEnergy (windowY X ε) u
            (squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) /
              Real.log X ^ 2 + W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) := by
  obtain ⟨C1, X1, hC1, h1⟩ := leaf_vonMangoldt_div_log_energy B ε hB hε hε'
  obtain ⟨C2, X2, hC2, h2⟩ := leaf_prime_power_energy B ε hB hε hε'
  obtain ⟨X3, h3⟩ := eventually_z0_le_squareWindow B ε hB hε
  refine ⟨2 * C1 + 2 * C2, max (max X1 X2) (max X3 1), by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hx1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hx2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hx3 : X3 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hx4 : 1 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hY0 : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith) _
  rw [additiveSquareEnergy_congr (fun m hm => prime_coefficient_eq_vonMangoldt_div_log χ X B ε m
    (h3 X hx3 m hm).1 (h3 X hx3 m hm).2)]
  have hs := additiveSquareEnergy_sub_le hY0 u
    (fun m => squareCharacterCoefficient χ
      (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m /
      ((Real.log (m : ℝ) : ℝ) : ℂ))
    (fun m => if IsPrimePow m ∧ ¬ m.Prime then
      ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0)
  have e1 := h1 X hx1 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have e2 := h2 X hx2 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hE : 0 ≤ additiveSquareEnergy (windowY X ε) u
      (squareCharacterCoefficient χ
        (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) /
        Real.log X ^ 2 :=
    div_nonneg (additiveSquareEnergy_nonneg hY0 _ _) (sq_nonneg _)
  have hP : 0 ≤ W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) :=
    mul_nonneg (sq_nonneg _) (zpow_nonneg (Real.rpow_nonneg (Real.log_nonneg hx4) _) _)
  refine hs.trans ?_
  nlinarith

end LeanLab.KumchevLiu2007.BlockSplit628
