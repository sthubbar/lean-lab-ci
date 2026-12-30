/-
Split of the negative-frequency prefix mean-square estimate into the outer and inner
halves of its integration segment. Each leaf bounds one half of the integral over the
negative range, and the assembly adds the two bounds using the ordering of the two
endpoints of the range and additivity of the interval integral.
-/
import LeanLab.BHP1997.SPLIT_leaf_518_M1_prefix

namespace LeanLab.BHP1997.Fable1129M1Split
open Classical Complex DecompC165b LowerShortC165 DQLeaf518Split
open scoped BigOperators
open MeasureTheory

/-- LEAF: bound the outer half of the negative-frequency integral of the prefix polynomial, from `-x^(11/20+ε)` to the midpoint of `-x^(11/20+ε)` and `-exp(log x^(1/3))`, by a constant times the standard main factor and a negative logarithm power, uniformly over the prefix cut `i`. -/
theorem leaf_518_M1_prefix_neg_outer (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      (∫ t in (-x ^ (11 / 20 + ε))..(-((x ^ (11 / 20 + ε) +
              Real.exp (Real.log x ^ (1 / 3 : ℝ))) / 2)),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (rawLower ε x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  sorry

/-- LEAF: bound the inner half of the negative-frequency integral of the prefix polynomial, from the midpoint of `-x^(11/20+ε)` and `-exp(log x^(1/3))` to `-exp(log x^(1/3))`, by a constant times the standard main factor and a negative logarithm power, uniformly over the prefix cut `i`. -/
theorem leaf_518_M1_prefix_neg_inner (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      (∫ t in (-((x ^ (11 / 20 + ε) +
              Real.exp (Real.log x ^ (1 / 3 : ℝ))) / 2))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (rawLower ε x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  sorry

/-- Assembly: the negative-frequency integral is the sum of its outer and inner halves by interval additivity on the ordered segment, and the two leaf bounds add with a constant uniform in the prefix cut. -/
theorem leaf_518_M1_prefix_neg_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ i ∈ Finset.Icc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊,
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ (rightInterval ε x).filter (fun m => m ≤ i), (rawLower ε x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨Co, ho⟩ := leaf_518_M1_prefix_neg_outer h4 h9 hε hε8 A hA
  obtain ⟨Ci, hi⟩ := leaf_518_M1_prefix_neg_inner h4 h9 hε hε8 A hA
  let Cconst : ℝ := max (Co + Ci) (max (max Co Ci) (max 1 (Real.exp 8)))
  refine ⟨Cconst, fun x hx q hq hqs i hi_mem => ?_⟩
  have hCsum : Co + Ci ≤ Cconst := le_max_left _ _
  have hCoC : Co ≤ Cconst :=
    le_trans (le_trans (le_max_left Co Ci) (le_max_left _ _)) (le_max_right _ _)
  have hCiC : Ci ≤ Cconst :=
    le_trans (le_trans (le_max_right Co Ci) (le_max_left _ _)) (le_max_right _ _)
  have hC1 : 1 ≤ Cconst :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hCexp : Real.exp 8 ≤ Cconst :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hx8 : Real.exp 8 ≤ x := le_trans hCexp hx
  have hx1 : 1 ≤ x := by
    have h1 : (1 : ℝ) ≤ Real.exp 8 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hx0 : 0 < x := by linarith
  have hCoX : Co ≤ x := le_trans hCoC hx
  have hCiX : Ci ≤ x := le_trans hCiC hx
  set Yv : ℝ := x ^ (11 / 20 + ε) with hYv
  set Ev : ℝ := Real.exp (Real.log x ^ (1 / 3 : ℝ)) with hEv
  have hYpos : 0 < Yv := by
    rw [hYv]
    exact Real.rpow_pos_of_pos hx0 _
  have hEpos : 0 < Ev := by
    rw [hEv]
    exact Real.exp_pos _
  have hEY : Ev ≤ Yv := by
    have h := LeanLab.BHP1997.Fable1129CharPrincipal.T0_le_Y (ε := ε) hε hx8
    rw [hYv, hEv]
    exact h
  set Sv : ℝ := (Yv + Ev) / 2 with hSv
  have hSlo : -Yv ≤ -Sv := by rw [hSv]; linarith
  have hShi : -Sv ≤ -Ev := by rw [hSv]; linarith
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hs1 : (1 : ℝ) ≤ sieveQ ε x := by exact_mod_cast le_trans hq hqs
  have hs0 : (0 : ℝ) < sieveQ ε x := by linarith
  set Tv : ℝ := Yv / ((q : ℝ) * sieveQ ε x) with hTv
  have hTpos : 0 < Tv := by
    rw [hTv]
    exact div_pos hYpos (mul_pos hqpos hs0)
  let Nset : Finset ℕ := (rightInterval ε x).filter (fun m => m ≤ i)
  let c : ℕ → ℂ := fun m => (rawLower ε x m : ℂ) *
    (1 : DirichletCharacter ℂ q) (m : ZMod q)
  let g : ℝ → ℝ := fun t : ℝ =>
    ‖∑ m ∈ Nset, c m / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (Tv ^ 2 + t ^ 2)
  have hgcont : Continuous g := by
    refine Continuous.div ?_ ?_ ?_
    · exact (dirichlet_poly_continuous Nset c).norm.pow 2
    · fun_prop
    · intro t
      have hT2 : 0 < Tv ^ 2 := sq_pos_of_pos hTpos
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      exact ne_of_gt (by linarith)
  have hI1 : IntervalIntegrable g volume (-Yv) (-Sv) := hgcont.intervalIntegrable _ _
  have hI2 : IntervalIntegrable g volume (-Sv) (-Ev) := hgcont.intervalIntegrable _ _
  have hsplit : (∫ t in (-Yv)..(-Ev), g t) =
      (∫ t in (-Yv)..(-Sv), g t) + (∫ t in (-Sv)..(-Ev), g t) :=
    (intervalIntegral.integral_add_adjacent_intervals hI1 hI2).symm
  have hbo := ho x hCoX q hq hqs i hi_mem
  have hbi := hi x hCiX q hq hqs i hi_mem
  have hbo' : (∫ t in (-Yv)..(-Sv), g t) ≤
      Co * (Yv / Tv ^ 2) * Real.log x ^ (-A) := by
    simpa only [hYv, hEv, hSv, hTv, Nset, c, g] using hbo
  have hbi' : (∫ t in (-Sv)..(-Ev), g t) ≤
      Ci * (Yv / Tv ^ 2) * Real.log x ^ (-A) := by
    simpa only [hYv, hEv, hSv, hTv, Nset, c, g] using hbi
  set K : ℝ := (Yv / Tv ^ 2) * Real.log x ^ (-A) with hK
  have hK0 : 0 ≤ K := by
    rw [hK]
    refine mul_nonneg (div_nonneg (le_of_lt hYpos) (sq_nonneg Tv)) ?_
    exact Real.rpow_nonneg (Real.log_nonneg hx1) (-A)
  have hmul : ∀ C : ℝ, C * (Yv / Tv ^ 2) * Real.log x ^ (-A) = C * K := by
    intro C
    rw [hK]
    ring
  rw [hmul Co] at hbo'
  rw [hmul Ci] at hbi'
  rw [hmul Cconst]
  have hgoal : (∫ t in (-Yv)..(-Ev), g t) =
      (∫ t in (-Yv)..(-Sv), g t) + (∫ t in (-Sv)..(-Ev), g t) := hsplit
  show (∫ t in (-Yv)..(-Ev), g t) ≤ Cconst * K
  rw [hgoal]
  calc
    (∫ t in (-Yv)..(-Sv), g t) + (∫ t in (-Sv)..(-Ev), g t)
        ≤ Co * K + Ci * K := add_le_add hbo' hbi'
    _ = (Co + Ci) * K := by ring
    _ ≤ Cconst * K := mul_le_mul_of_nonneg_right hCsum hK0

end LeanLab.BHP1997.Fable1129M1Split
