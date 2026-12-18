import LeanLab.LanguascoPintzZaccagnini2007.PintzParameter758
import LeanLab.LanguascoPintzZaccagnini2007.ZeroFacts481
import LeanLab.LanguascoPintzZaccagnini2007.JutilaSrc481
import LeanLab.LanguascoPintzZaccagnini2007.Multiplicity481

/-!
Pintz 2018 pages 32 to 34, displays 10.2, 10.3, 10.5 and 10.6.
The tall inventory supplies both gaps in the window of the native formula.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real Filter

/-- Pintz display 10.3 with analytic multiplicities. At the printed
height and conductor scales, Jutila's rectangle estimate gives the
absolute exponent three in H. -/
theorem pintz_tall_zero_multiplicity869 (hJ : JutilaTheorem18_481) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H ≥ 0, ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ zeroBox481 X H (√(X : ℝ)) ((X : ℝ) ^ ((41 : ℝ) / 100))) →
        ∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ) ≤ C * Real.exp (3 * H) := by
  obtain ⟨C, hC, hcount⟩ := hJ (1 / 4) (by norm_num)
  refine ⟨C, hC, fun H hH => ⟨max 2 ⌈Real.exp (5 * H)⌉₊, fun X hX F hF => ?_⟩⟩
  have hX1 : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hX0 := zero_lt_one.trans hX1
  have hlogpos := Real.log_pos hX1
  have hex : Real.exp (5 * H) ≤ (X : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right 2 ⌈Real.exp (5 * H)⌉₊).trans hX)
  have hlog : 5 * H ≤ Real.log X := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hex
  have hdiv := (div_le_iff₀ hlogpos).mpr (show H ≤ 1 / 5 * Real.log X by linarith)
  have hnonneg := div_nonneg hH hlogpos.le
  let T := √(X : ℝ)
  let P := (X : ℝ) ^ ((41 : ℝ) / 100)
  have hT : 1 ≤ T := by
    dsimp [T]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hX1.le
  have hrect := hcount (1 - H / Real.log X) T P (by linarith) (by linarith) hT F
    (fun z hz => zeroBox_subset_jutilaRect481 X H T P (hF z hz))
  have hbase : P ^ 2 * T = (X : ℝ) ^ (33 / 25 : ℝ) := by
    dsimp only [P, T]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]
    congr 1
    norm_num
  have hp : (P ^ 2 * T) ^ ((2 + 1 / 4 : ℝ) * (1 - (1 - H / Real.log X))) =
      Real.exp ((297 / 100 : ℝ) * H) := by
    rw [hbase, ← Real.rpow_mul hX0.le, Real.rpow_def_of_pos hX0]
    congr 1
    field_simp
    ring
  rw [hp] at hrect
  exact hrect.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC)

/-- The multiplicity estimate bounds the number of distinct tall triples. -/
theorem pintz_tall_zero_count869 (hJ : JutilaTheorem18_481) {H : ℝ} (hH : 0 ≤ H) :
    ∃ M X₀ : ℕ, ∀ X ≥ X₀,
      (zeroBox481 X H (√(X : ℝ)) ((X : ℝ) ^ ((41 : ℝ) / 100))).ncard ≤ M := by
  classical
  obtain ⟨C, _, hcount⟩ := pintz_tall_zero_multiplicity869 hJ
  obtain ⟨X₀, hbound⟩ := hcount H hH
  refine ⟨⌈C * Real.exp (3 * H)⌉₊, X₀, fun X hX => ?_⟩
  let Z := zeroBox481 X H (√(X : ℝ)) ((X : ℝ) ^ ((41 : ℝ) / 100))
  have hZ : Z.Finite := zeroBox_finite481 X H _ _
  let F := hZ.toFinset
  have hF (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (hz : z ∈ F) : z ∈ Z :=
    hZ.mem_toFinset.mp hz
  have hcard : (F.card : ℝ) ≤ ∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ) := by
    rw [show (F.card : ℝ) = ∑ _z ∈ F, (1 : ℝ) by simp]
    apply Finset.sum_le_sum
    intro z hz
    exact_mod_cast (zeroBox_multiplicity_pos481 (hF z hz) : 1 ≤ _)
  rw [Set.ncard_eq_toFinset_card Z hZ]
  exact_mod_cast hcard.trans ((hbound X hX F hF).trans (Nat.le_ceil _))

/-- The cutoff window in Pintz displays 10.5 and 10.6 allows any positive
epsilon prime. One constant gap works for all sufficiently large integer X.
It separates the conductor lcms and the height threshold for every allowed
indexing of the tall box, with the pole at index zero. -/
theorem pintz_tall_parameter869 (hJ : JutilaTheorem18_481) {H ε' : ℝ} (hH : 0 ≤ H) (hε' : 0 < ε') :
    ∃ κ : ℝ, 0 < κ ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∃ P : ℝ, (X : ℝ) ^ ((41 : ℝ) / 100 - ε') ≤ P ∧ P ≤ (X : ℝ) ^ ((41 : ℝ) / 100) ∧
        ∀ (K : ℕ) (z : Fin (K + 1) → Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
          z 0 = ⟨1, 1, 1⟩ →
          (∀ i, i ≠ 0 → z i ∈ zeroBox481 X H (√(X : ℝ)) P) →
          (∀ i j, (Nat.lcm (z i).1 (z j).1 : ℝ) ≤ P →
            (Nat.lcm (z i).1 (z j).1 : ℝ) ≤ P * (X : ℝ) ^ (-κ)) ∧
          (∀ i, |(z i).2.2.im| ≤ P / (z i).1 * (X : ℝ) ^ κ →
            |(z i).2.2.im| ≤ P / (z i).1 * (X : ℝ) ^ (-4 * κ)) := by
  classical
  obtain ⟨M, Xd, hcount⟩ := pintz_tall_zero_count869 hJ hH
  let κ : ℝ := ε' / (10 * ((M : ℝ) + 1) ^ 2)
  refine ⟨κ, by dsimp [κ]; positivity, max 2 Xd, fun X hX => ?_⟩
  have hX1 : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hXpos : 0 < (X : ℝ) := zero_lt_one.trans hX1
  let Q := (X : ℝ) ^ ((41 : ℝ) / 100)
  let Z := zeroBox481 X H (√(X : ℝ)) Q
  have hZ : Z.Finite := zeroBox_finite481 X H _ _
  letI := hZ.fintype
  have hcard : Fintype.card (Option Z) ≤ M + 1 := by
    rw [Fintype.card_option, Set.fintypeCard_eq_ncard]
    apply Nat.succ_le_succ
    exact hcount X ((le_max_right _ _).trans hX)
  let r (i : Option Z) : ℕ := i.elim 1 fun w => w.val.1
  let γ (i : Option Z) : ℝ := i.elim 0 fun w => w.val.2.2.im
  have hr (i : Option Z) : 0 < r i := by
    cases i with
    | none => exact Nat.one_pos
    | some w => exact w.property.1
  obtain ⟨P, hP, hPQ, hpair, hheight⟩ :=
    pintz_major_parameter758 hX1 (Real.rpow_pos_of_pos hXpos _) hε' M hcard r hr γ
  have hlo : (X : ℝ) ^ ((41 : ℝ) / 100 - ε') ≤ P := by
    rw [sub_eq_add_neg, Real.rpow_add hXpos]
    exact hP
  refine ⟨P, hlo, hPQ, fun K z hz0 hz => ?_⟩
  have hrepr (i : Fin (K + 1)) : ∃ j : Option Z, (z i).1 = r j ∧ (z i).2.2.im = γ j := by
    by_cases hi : i = 0
    · subst i
      refine ⟨none, congrArg Sigma.fst hz0, ?_⟩
      simpa only [γ, Option.elim_none, Complex.one_im] using
        congrArg (fun w : Σ q : ℕ, DirichletCharacter ℂ q × ℂ => w.2.2.im) hz0
    · have hw := hz i hi
      exact ⟨some ⟨z i, hw.1, hw.2.1.trans hPQ, hw.2.2⟩, rfl, rfl⟩
  constructor
  · intro i j hij
    obtain ⟨i', hi', _⟩ := hrepr i
    obtain ⟨j', hj', _⟩ := hrepr j
    rw [hi', hj'] at hij ⊢
    exact hpair i' j' hij
  · intro i hi
    obtain ⟨i', hri, hγi⟩ := hrepr i
    rw [hγi, hri] at hi ⊢
    exact hheight i' hi

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.pintz_tall_zero_multiplicity869
#print axioms LeanLab.LPZ2007.pintz_tall_zero_count869
#print axioms LeanLab.LPZ2007.pintz_tall_parameter869
