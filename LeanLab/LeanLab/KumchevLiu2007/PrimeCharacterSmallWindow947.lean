import LeanLab.KumchevLiu2007.PrimeShortIntervalCharacter_Leaves

/-!
Kumchev and Liu, arXiv 0801.0130, pages 5 and 15.
Very short subintervals reach the von Mangoldt error budget by counting integers.
The global endpoint estimate cannot meet the full-window budget.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task556a

open Real Complex LeanLab.KumchevLiu2007

/-- P0088 pages 5 and 15. The reciprocal logarithm model is smooth on
the full prime window for all sufficiently large X. -/
theorem f1Model_smooth_on_prime_window (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 11 / 36) :
    ∀ᶠ X : ℝ in Filter.atTop,
      ContDiffOn ℝ ⊤ (fun u : ℝ => 1 / Real.log u) (Set.Icc (X - windowY X ε) X) := by
  obtain ⟨X0, hX0, hwindow⟩ := psc_window_facts_t12538 1 ε one_pos hε hε1
  filter_upwards [Filter.eventually_ge_atTop X0] with X hX
  obtain ⟨_, hY, _, _, _⟩ := hwindow X hX
  refine psc_reciprocal_log_smooth.mono fun u hu => ?_
  change 1 < u
  linarith [hX0.trans hX, hu.1]

/-- The von Mangoldt bound for a sufficiently short subinterval of the
A1.2 window holds uniformly for every character. -/
theorem psc_character_small_subinterval (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hε1 : ε ≤ 11 / 36) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
      ∀ u v : ℝ, X - windowY X ε ≤ u → u ≤ v → v ≤ X →
      v - u ≤ windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) / Real.log X →
      ‖∑ m ∈ (primeWindow X (windowY X ε)).filter
          (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m‖ ≤
        2 * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
  classical
  obtain ⟨X0, hX0, hwindow⟩ := psc_window_facts_t12538 B ε hB hε hε1
  refine ⟨X0, le_trans (by norm_num) hX0, ?_⟩
  intro X hX q χ u v hu huv hv hwidth
  obtain ⟨hY, hY4, hL1, _, hsave⟩ := hwindow X hX
  let L := Real.log X
  let M := windowY X ε * (L ^ B) ^ (-5 : ℤ)
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hX1 : (1 : ℝ) ≤ X := le_trans (by norm_num) (hX0.trans hX)
  have hroot : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX1
  have hLM : L ≤ M := calc
    L ≤ L * L := le_mul_of_one_le_right hL.le hL1
    _ ≤ 6 * Real.sqrt X * L ^ 2 := by
      rw [← pow_two]
      exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)
    _ ≤ M := hsave
  have hw : (v - u) * L ≤ M := (le_div_iff₀ hL).mp hwidth
  let S := (primeWindow X (windowY X ε)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v)
  have hcard : (S.card : ℝ) ≤ v - u + 1 := by
    refine psc_card_window_le_t12538 v (v - u) (sub_nonneg.mpr huv) S ?_
    intro m hm
    have h := (Finset.mem_filter.mp hm).2
    simpa only [sub_sub_cancel] using h
  have hterm (m : ℕ) (hm : m ∈ S) :
      ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m‖ ≤ L := by
    have ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hm).2
    have hm0 : 0 < (m : ℝ) := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc
      _ ≤ ArithmeticFunction.vonMangoldt m :=
        mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
      _ ≤ L := ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hm0 (hhi.le.trans hv))
  change ‖∑ m ∈ S, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m‖ ≤ _
  calc
    _ ≤ ∑ m ∈ S, ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ S, L := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * L := by simp
    _ ≤ (v - u + 1) * L := mul_le_mul_of_nonneg_right hcard hL.le
    _ ≤ 2 * M := by linarith
    _ = _ := by dsimp only [M, L]; ring

/-- The global endpoint error envelope cannot meet the logarithmic
error budget of the full A1.2 window. -/
theorem psc_global_endpoint_budget_fails (B ε c : ℝ) (hB : 0 < B) (hε1 : ε ≤ 11 / 36) :
    ¬ ∃ C X0 : ℝ, ∀ X : ℝ, max 2 X0 ≤ X →
      X * Real.exp (-c * Real.sqrt (Real.log X)) ≤
        C * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
  rintro ⟨C, X0, hC⟩
  apply psc_long_interval_majorant_not_short (7 / 12 + ε / 2) c (by linarith)
  refine ⟨max C 0, max X0 (Real.exp 1), fun X hX => ?_⟩
  obtain ⟨hX2, hXmax⟩ := max_le_iff.mp hX
  obtain ⟨hXX0, hXe⟩ := max_le_iff.mp hXmax
  have hX0 : 0 < X := (by norm_num : (0 : ℝ) < 2).trans_le hX2
  have hL : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).mpr hXe
  have hP : 1 ≤ Real.log X ^ B := Real.one_le_rpow hL hB.le
  have hY : 0 ≤ windowY X ε := Real.rpow_nonneg hX0.le _
  have hsave : (Real.log X ^ B) ^ (-5 : ℤ) ≤ 1 :=
    zpow_le_one_of_nonpos₀ hP (by norm_num)
  calc
    _ ≤ C * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) :=
      hC X (max_le hX2 hXX0)
    _ ≤ max C 0 * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hY)
        (zpow_nonneg (zero_le_one.trans hP) _)
    _ ≤ max C 0 * windowY X ε :=
      mul_le_of_le_one_right (mul_nonneg (le_max_right _ _) hY) hsave
    _ = _ := rfl

end LeanLab.KumchevLiu2007.Task556a
