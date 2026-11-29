import LeanLab.HelfgottMajor.S2G4BoxFalseOf
import LeanLab.HelfgottMajor.ZeroCount1623

/-!
Counterexample reductions for the three thirds in
`SPLIT_negative_bottom_order_upper_upper_half`.
Book page 431, displays 16.20 and 16.21, uses a cumulative count error.
It gives no proportional error budget for these short windows.
The external witnesses are reproduced in `work/task719/refute_windows.py`.
The zero existence hypotheses below remain explicit.
These are CONDITIONAL refutations, not certified zero locations in Lean.
No sealed declaration is changed. AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.WindowCountRefutation719
open Real

/-- Any strip zero in a window contributes at least one to its multiplicity sum.
Derived counting support for book page 431, display 16.20. -/
theorem one_le_window_count (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ) (S : Set ℂ) (ρ : ℂ)
    (hz : DirichletCharacter.LFunction χ ρ = 0)
    (hre : 0 < ρ.re) (hre' : ρ.re < 1) (hT : |ρ.im| ≤ T) (hS : ρ ∈ S) :
    1 ≤ ∑' z : ZeroCount1623.ZeroIdx χ T,
      Set.indicator {z | z.val ∈ S}
        (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction χ) z.val : ℝ)) z := by
  have hne : ρ ≠ 1 := by
    intro heq
    simpa [heq] using hre'
  have hord : (1 : ℝ) ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
    exact_mod_cast DecompJ1153.one_le_analyticOrderNatAt_LFunction q χ ρ hne hz
  have hs := ZeroCount1623.summable_zeroIdx χ T
    (fun z => Set.indicator {z | z.val ∈ S}
      (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction χ) z.val : ℝ)) z)
  have hsingle := hs.le_tsum (⟨ρ, hz, hre, hre', hT⟩ : ZeroCount1623.ZeroIdx χ T)
    (fun z _ => Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) z)
  have hmem : (⟨ρ, hz, hre, hre', hT⟩ : ZeroCount1623.ZeroIdx χ T) ∈
      {z | z.val ∈ S} := hS
  rw [Set.indicator_of_mem hmem] at hsingle
  exact hord.trans hsingle

/-- For nonzero q at most 37, the twenty fourth budget is strictly below one.
Derived arithmetic for the three artificial windows, not a paper count. -/
theorem third_budget_lt_one (q : ℕ) [NeZero q] (hq : q ≤ 37) :
    (0.15 * log (q : ℝ) + 3.389) / 24 < 1 := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq37 : (q : ℝ) ≤ 37 := by exact_mod_cast hq
  have hlog := Real.log_le_sub_one_of_pos hq0
  linarith

/-- A zero in the first third at modulus 25 makes its sealed bound fail.
CONDITIONAL ON a zero in the bracket certified externally by Arb. -/
theorem first_third_bound_fails_of_zero (χ : DirichletCharacter ℂ 25) (ρ : ℂ)
    (hz : DirichletCharacter.LFunction χ ρ = 0)
    (hre : 0 < ρ.re) (hre' : ρ.re < 1)
    (hlo : -(9 / 8) ≤ ρ.im) (hhi : ρ.im < -(13 / 12)) :
    ¬ (∑' z : {z : ℂ // DirichletCharacter.LFunction χ z = 0 ∧
          0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ 2},
        Set.indicator {z | -(9 / 8) ≤ z.val.im ∧ z.val.im < -(13 / 12)}
          (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction χ) z.val : ℝ)) z) ≤
      (0.15 * log (25 : ℝ) + 3.389) / 24 := by
  have ht : |ρ.im| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hcount := one_le_window_count 25 χ 2
    {z | -(9 / 8) ≤ z.im ∧ z.im < -(13 / 12)} ρ hz hre hre' ht ⟨hlo, hhi⟩
  exact not_le.mpr ((third_budget_lt_one 25 (by norm_num)).trans_le hcount)

/-- A zero in the second third at modulus 37 makes its sealed bound fail.
CONDITIONAL ON a zero in the bracket certified externally by Arb. -/
theorem second_third_bound_fails_of_zero (χ : DirichletCharacter ℂ 37) (ρ : ℂ)
    (hz : DirichletCharacter.LFunction χ ρ = 0)
    (hre : 0 < ρ.re) (hre' : ρ.re < 1)
    (hlo : -(13 / 12) ≤ ρ.im) (hhi : ρ.im < -(25 / 24)) :
    ¬ (∑' z : {z : ℂ // DirichletCharacter.LFunction χ z = 0 ∧
          0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ 2},
        Set.indicator {z | -(13 / 12) ≤ z.val.im ∧ z.val.im < -(25 / 24)}
          (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction χ) z.val : ℝ)) z) ≤
      (0.15 * log (37 : ℝ) + 3.389) / 24 := by
  have ht : |ρ.im| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hcount := one_le_window_count 37 χ 2
    {z | -(13 / 12) ≤ z.im ∧ z.im < -(25 / 24)} ρ hz hre hre' ht ⟨hlo, hhi⟩
  exact not_le.mpr ((third_budget_lt_one 37 le_rfl).trans_le hcount)

/-- A zero in the last third at modulus 31 makes its sealed bound fail.
CONDITIONAL ON a zero in the bracket certified externally by Arb. -/
theorem last_third_bound_fails_of_zero (χ : DirichletCharacter ℂ 31) (ρ : ℂ)
    (hz : DirichletCharacter.LFunction χ ρ = 0)
    (hre : 0 < ρ.re) (hre' : ρ.re < 1)
    (hlo : -(25 / 24) ≤ ρ.im) (hhi : ρ.im < -1) :
    ¬ (∑' z : {z : ℂ // DirichletCharacter.LFunction χ z = 0 ∧
          0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ 2},
        Set.indicator {z | -(25 / 24) ≤ z.val.im ∧ z.val.im < -1}
          (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction χ) z.val : ℝ)) z) ≤
      (0.15 * log (31 : ℝ) + 3.389) / 24 := by
  have ht : |ρ.im| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hcount := one_le_window_count 31 χ 2
    {z | -(25 / 24) ≤ z.im ∧ z.im < -1} ρ hz hre hre' ht ⟨hlo, hhi⟩
  exact not_le.mpr ((third_budget_lt_one 31 (by norm_num)).trans_le hcount)

/-- The same modulus 25 zero refutes the assembly theorem's eighth budget.
CONDITIONAL ON the first zero witness. -/
theorem assembly_bound_fails_of_zero (χ : DirichletCharacter ℂ 25) (ρ : ℂ)
    (hz : DirichletCharacter.LFunction χ ρ = 0)
    (hre : 0 < ρ.re) (hre' : ρ.re < 1)
    (hlo : -(9 / 8) ≤ ρ.im) (hhi : ρ.im < -(13 / 12)) :
    ¬ (∑' z : {z : ℂ // DirichletCharacter.LFunction χ z = 0 ∧
          0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ 2},
        Set.indicator {z | -(9 / 8) ≤ z.val.im ∧ z.val.im < -1}
          (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction χ) z.val : ℝ)) z) ≤
      (0.15 * log (25 : ℝ) + 3.389) / 8 := by
  have ht : |ρ.im| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hcount := one_le_window_count 25 χ 2
    {z | -(9 / 8) ≤ z.im ∧ z.im < -1} ρ hz hre hre' ht ⟨hlo, by linarith⟩
  have hbudget : (0.15 * log (25 : ℝ) + 3.389) / 8 < 1 := by
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 25)
    linarith
  exact not_le.mpr (hbudget.trans_le hcount)

/-- One strip zero whose Mellin norm exceeds a window budget refutes that budget.
Derived support for P0014 pages 40 and 41, Lemma 4.5.
CONDITIONAL ON the explicit zero and Mellin norm hypotheses. -/
theorem window_mellin_bound_fails_of_zero (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T B : ℝ) (S : Set ℂ) (ρ : ℂ)
    (hz : DirichletCharacter.LFunction χ ρ = 0)
    (hre : 0 < ρ.re) (hre' : ρ.re < 1) (hT : |ρ.im| ≤ T) (hS : ρ ∈ S)
    (hB : B < ‖Decomp269a.gaussianMellin δ ρ‖) :
    ¬ (∑' z : ZeroCount1623.ZeroIdx χ T,
      Set.indicator {z | z.val ∈ S}
        (fun z => Decomp269b.mellinMassTerm χ δ z.val) z) ≤ B := by
  have hne : ρ ≠ 1 := by
    intro heq
    simpa [heq] using hre'
  have hord : (1 : ℝ) ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
    exact_mod_cast DecompJ1153.one_le_analyticOrderNatAt_LFunction q χ ρ hne hz
  have hmass : ‖Decomp269a.gaussianMellin δ ρ‖ ≤ Decomp269b.mellinMassTerm χ δ ρ := by
    unfold Decomp269b.mellinMassTerm
    nlinarith [norm_nonneg (Decomp269a.gaussianMellin δ ρ)]
  have hs := ZeroCount1623.summable_zeroIdx χ T
    (fun z => Set.indicator {z | z.val ∈ S}
      (fun z => Decomp269b.mellinMassTerm χ δ z.val) z)
  have hsingle := hs.le_tsum (⟨ρ, hz, hre, hre', hT⟩ : ZeroCount1623.ZeroIdx χ T)
    (fun z _ => Set.indicator_nonneg (fun _ _ => by
      unfold Decomp269b.mellinMassTerm
      positivity) z)
  have hmem : (⟨ρ, hz, hre, hre', hT⟩ : ZeroCount1623.ZeroIdx χ T) ∈
      {z | z.val ∈ S} := hS
  rw [Set.indicator_of_mem hmem] at hsingle
  exact not_le.mpr (hB.trans_le (hmass.trans hsingle))

end LeanLab.HelfgottMajor.WindowCountRefutation719
