import LeanLab.KumchevLiu2007.P15ZeroCount947
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10

/-! ## The zero set and its multiplicities -/

/-- The nontrivial zeros of `L(s, χ)` up to height `T`, as a membership
predicate for a finite set. -/
def IsZeroSet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (Z : Finset ℂ) : Prop :=
  ∀ ρ : ℂ, ρ ∈ Z ↔ χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T

/-- The multiplicity of a zero. -/
noncomputable def mult {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ) : ℕ :=
  analyticOrderNatAt χ.LFunction ρ

end LeanLab.KumchevLiu2007.BlockSplit628.P10

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open Filter
open scoped Classical

/-- Increasing the logarithm exponent is uniform even when the base
logarithm is less than one. This combines absolute constants from separate
density ranges. -/
theorem log_power_le_with_constant {L a b : ℝ} (hL : Real.log 2 ≤ L) (hab : a ≤ b) :
    L ^ a ≤ Real.log 2 ^ (a - b) * L ^ b := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLp : 0 < L := h2.trans_le hL
  have hd := Real.rpow_le_rpow_of_nonpos h2 hL (sub_nonpos.mpr hab)
  calc
    L ^ a = L ^ (a - b) * L ^ b := by
      rw [← Real.rpow_add hLp]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hLp.le _)

/-- LEAF: EASY. Davenport chapter 16 pages 101 and 102 and Ramachandra
page 170 Remark 1. The total count supplies the density bound through
threshold seven twelfths, even without a conductor restriction. -/
theorem leaf_positive_total_count956 :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ≤ 7 / 12 →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  obtain ⟨C, hC, hCount⟩ := LeanLab.KumchevLiu2007.Task556a.p15_L_zero_count
  refine ⟨C * Real.log 2 ^ (1 - 22 : ℝ), by positivity, ?_⟩
  intro q _ χ hχ T hT Z hZ σ hσ
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hTqT : T ≤ (q : ℝ) * T := le_mul_of_one_le_left (by linarith) hq
  have hqT : 2 ≤ (q : ℝ) * T := hT.trans hTqT
  let L := Real.log ((q : ℝ) * T)
  let R := ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hqT
  have hL0 : 0 ≤ L := (Real.log_nonneg (by norm_num)).trans hL
  have hTR : T ≤ R := hTqT.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by linarith : 1 ≤ (q : ℝ) * T)
      (by linarith : (1 : ℝ) ≤ (12 / 5) * (1 - σ)))
  have hLog : L ≤ Real.log 2 ^ (1 - 22 : ℝ) * L ^ (22 : ℝ) := by
    simpa only [Real.rpow_one] using log_power_le_with_constant hL (by norm_num : (1 : ℝ) ≤ 22)
  have hLogUpper : 0 ≤ Real.log 2 ^ (1 - 22 : ℝ) * L ^ (22 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _) (Real.rpow_nonneg hL0 _)
  let S := (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => 0 ≤ ρ.im)
  have hS : S ⊆ Z := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  calc
    (∑ ρ ∈ S, (mult χ ρ : ℝ)) ≤ C * T * L :=
      hCount q χ hχ T hT S (fun ρ hρ => (hZ ρ).mp (hS hρ))
    _ = C * (L * T) := by ring
    _ ≤ C * ((Real.log 2 ^ (1 - 22 : ℝ) * L ^ (22 : ℝ)) * R) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hLog hTR (by linarith) hLogUpper) hC.le
    _ = (C * Real.log 2 ^ (1 - 22 : ℝ)) * (L ^ (22 : ℝ) * R) := by ring

/-- LEAF: MEDIUM. Ramachandra page 170 Remark 1 and Perelli page 485
display 21. Keep only the selected character and its nonnegative ordinates.
CONDITIONAL on the fixed modulus density estimate at delta equal to three. -/
theorem leaf_positive_density_projection956
    (hDensity : ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (T σ : ℝ), 2 ≤ T → (q : ℝ) ≤ T ^ (4 - (3 : ℝ)) →
      1 / 2 ≤ σ → σ ≤ 1 → ∀ W : DirichletCharacter ℂ q → Finset ℂ,
        (∀ χ ρ, ρ ∈ W χ → χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ W χ, (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
          C * ((q : ℝ) * T) ^ (12 * (1 - σ) / 5) * Real.log ((q : ℝ) * T) ^ (22 : ℕ)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → (q : ℝ) ≤ T →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ioc (7 / 12 : ℝ) 1 →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  obtain ⟨C, hC, hBound⟩ := hDensity
  refine ⟨C, hC.le, ?_⟩
  intro q _ χ _ T hT hq Z hZ σ hσ
  let S := (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => 0 ≤ ρ.im)
  let W : DirichletCharacter ℂ q → Finset ℂ := fun ψ => if ψ = χ then S else ∅
  have hW : ∀ ψ ρ, ρ ∈ W ψ →
      ψ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T := by
    intro ψ ρ hρ
    by_cases hψ : ψ = χ
    · subst ψ
      have hρS : ρ ∈ S := by simpa [W] using hρ
      obtain ⟨hρZ, hρσ⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hρS).1
      obtain ⟨hzero, _, hre, him⟩ := (hZ ρ).mp hρZ
      exact ⟨hzero, hρσ, hre, him⟩
    · simp [W, hψ] at hρ
  have hq' : (q : ℝ) ≤ T ^ (4 - (3 : ℝ)) := by
    simpa only [show (4 : ℝ) - 3 = 1 by norm_num, Real.rpow_one] using hq
  have hb := hBound q T σ hT hq' (by linarith [hσ.1]) (by linarith [hσ.2]) W hW
  have hSingle : (∑ ψ : DirichletCharacter ℂ q, ∑ ρ ∈ W ψ,
      (analyticOrderNatAt ψ.LFunction ρ : ℝ)) = ∑ ρ ∈ S, (mult χ ρ : ℝ) := by
    rw [Finset.sum_eq_single χ]
    · simp [W, mult]
    · intro ψ _ hψ
      simp [W, hψ]
    · simp
  rw [hSingle, ← Real.rpow_ofNat (Real.log ((q : ℝ) * T)) 22,
    show 12 * (1 - σ) / 5 = (12 / 5) * (1 - σ) by ring] at hb
  exact hb.trans (le_of_eq (by ring))

/-- LEAF: EASY. Montgomery chapter 12 page 98 display 12.10 and Ramachandra
page 170 Remark 1. Above five sixths the Montgomery exponent is at most
the twelve-fifths gap power. The log power increase has a uniform cost. -/
theorem leaf_positive_high_budget956 {x σ C M : ℝ}
    (hx : 2 ≤ x) (hσ : σ ∈ Set.Icc (5 / 6 : ℝ) 1) (hC : 0 ≤ C)
    (hBound : M ≤ C * (Real.log x ^ (14 : ℝ) * x ^ (2 * (1 - σ) / σ))) :
    M ≤ (C * Real.log 2 ^ (14 - 22 : ℝ)) *
      (Real.log x ^ (22 : ℝ) * x ^ ((12 / 5) * (1 - σ))) := by
  have hx1 : 1 ≤ x := by linarith
  have hL : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hLogUpper : 0 ≤ Real.log 2 ^ (14 - 22 : ℝ) * Real.log x ^ (22 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _)
      (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hExp : 2 * (1 - σ) / σ ≤ (12 / 5) * (1 - σ) := by
    rw [div_le_iff₀ hσ0]
    nlinarith [mul_nonneg (sub_nonneg.mpr hσ.2)
      (show 0 ≤ (12 / 5) * σ - 2 by linarith [hσ.1])]
  have hPow := Real.rpow_le_rpow_of_exponent_le hx1 hExp
  have hLog := log_power_le_with_constant hL (by norm_num : (14 : ℝ) ≤ 22)
  refine hBound.trans ?_
  calc
    C * (Real.log x ^ (14 : ℝ) * x ^ (2 * (1 - σ) / σ)) ≤
        C * ((Real.log 2 ^ (14 - 22 : ℝ) * Real.log x ^ (22 : ℝ)) *
          x ^ ((12 / 5) * (1 - σ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hLog hPow (Real.rpow_nonneg (by linarith) _) hLogUpper) hC
    _ = _ := by ring

/-- LEAF: EASY. The total count from Davenport chapter 16 page 101 is too
large to give the bound of Ramachandra page 170 at conductor one and
threshold three quarters by comparison of the two majorants alone. -/
theorem leaf_positive_total_count_insufficient956 (D : ℝ) :
    ∀ᶠ T : ℝ in atTop,
      D * (Real.log T ^ (22 : ℝ) * T ^ (3 / 5 : ℝ)) < T * Real.log T := by
  have hLittle := ((isLittleO_log_rpow_rpow_atTop (21 : ℝ)
    (show 0 < (2 / 5 : ℝ) by norm_num)).const_mul_left D).bound
      (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hLittle, eventually_gt_atTop (1 : ℝ)] with T hSmall hT
  have hT0 : 0 < T := by linarith
  have hPower : 0 < T ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hT0 _
  have hLoss : D * Real.log T ^ (21 : ℝ) < T ^ (2 / 5 : ℝ) := by
    rw [Real.norm_of_nonneg hPower.le] at hSmall
    calc
      D * Real.log T ^ (21 : ℝ) ≤ ‖D * Real.log T ^ (21 : ℝ)‖ := Real.le_norm_self _
      _ ≤ (1 / 2) * T ^ (2 / 5 : ℝ) := hSmall
      _ < _ := by linarith
  have hLog : 0 < Real.log T := Real.log_pos hT
  have hmul := mul_lt_mul_of_pos_right hLoss
    (mul_pos hLog (Real.rpow_pos_of_pos hT0 (3 / 5 : ℝ)))
  calc
    D * (Real.log T ^ (22 : ℝ) * T ^ (3 / 5 : ℝ)) =
        (D * Real.log T ^ (21 : ℝ)) * (Real.log T * T ^ (3 / 5 : ℝ)) := by
      rw [show (22 : ℝ) = 21 + 1 by norm_num, Real.rpow_add hLog, Real.rpow_one]
      ring
    _ < T ^ (2 / 5 : ℝ) * (Real.log T * T ^ (3 / 5 : ℝ)) := hmul
    _ = T * Real.log T := by
      rw [mul_left_comm, ← Real.rpow_add hT0,
        show (2 / 5 : ℝ) + 3 / 5 = 1 by norm_num, Real.rpow_one, mul_comm]

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916
