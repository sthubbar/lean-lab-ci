/-
PKUM unit U01.  The leaf `leaf_case3_dyadic_log_scale` is FALSE for large
epsilon: the bound J^8 ≤ (log X)^16 has no dependence on epsilon, but J must
exceed about (7/24 + eps/4) log X / log 2.  Counterexample X = exp 3,
eps = 10^6.  AI wrote the Lean code.  Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_leaf_case3_lemma33_removal_core

namespace LeanLab.KumchevLiu2007.Eq33RouteD.Case3RemovalD1123

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD

theorem leaf_case3_dyadic_log_scale_false_pkum :
    ¬ (∀ (X ε : ℝ), Real.exp 3 ≤ X → 0 < ε →
      ∃ J : ℕ, ⌊Real.sqrt (windowY X ε)⌋₊ + 1 < 2 ^ J ∧
        (J : ℝ) ^ 8 ≤ Real.log X ^ (16 : ℝ)) := by
  intro h
  obtain ⟨J, hJ1, hJ2⟩ := h (Real.exp 3) 1000000 le_rfl (by norm_num)
  have hlog : Real.log (Real.exp 3) = 3 := Real.log_exp 3
  rw [hlog] at hJ2
  have h316 : (3 : ℝ) ^ (16 : ℝ) = 43046721 := by
    rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  rw [h316] at hJ2
  have hY : windowY (Real.exp 3) 1000000 = Real.exp (3 * (7 / 12 + 1000000 / 2)) := by
    unfold windowY
    rw [← Real.exp_mul]
  have hsq : Real.sqrt (windowY (Real.exp 3) 1000000) = Real.exp (3 * (7 / 12 + 1000000 / 2) / 2) := by
    rw [hY, Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  have hfl : Real.exp 750000 ≤ ((⌊Real.sqrt (windowY (Real.exp 3) 1000000)⌋₊ + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (Real.sqrt (windowY (Real.exp 3) 1000000))
    rw [hsq] at this
    push_cast
    have h2 : Real.exp 750000 ≤ Real.exp (3 * (7 / 12 + 1000000 / 2) / 2) :=
      Real.exp_le_exp.mpr (by norm_num)
    rw [hsq]; linarith
  have hlt : ((⌊Real.sqrt (windowY (Real.exp 3) 1000000)⌋₊ + 1 : ℕ) : ℝ) < (2 : ℝ) ^ J := by
    exact_mod_cast hJ1
  have h2J : (2 : ℝ) ^ J ≤ Real.exp J := by
    have h21 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    calc (2 : ℝ) ^ J ≤ (Real.exp 1) ^ J := pow_le_pow_left₀ (by norm_num) h21 J
      _ = Real.exp J := by rw [← Real.exp_nat_mul]; simp
  have hJgt : (750000 : ℝ) < J := by
    have : Real.exp 750000 < Real.exp J := by linarith
    exact Real.exp_lt_exp.mp this
  have h8 : (750000 : ℝ) ^ 8 < (J : ℝ) ^ 8 :=
    pow_lt_pow_left₀ hJgt (by norm_num) (by norm_num)
  norm_num at h8
  linarith

#print axioms leaf_case3_dyadic_log_scale_false_pkum

end LeanLab.KumchevLiu2007.Eq33RouteD.Case3RemovalD1123
