import LeanLab.KumchevLiu2007.SPLIT_block_inner_model_tail

/-!
The unrestricted dyadic budget used in the lab's Case 3 split.
P0088 uses an epsilon constrained by the range of H.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Eq33RouteD.Case3RemovalD1123

open Task556a

/-- P0088 page 12 Case 3, a diagnostic for the lab's unrestricted auxiliary
budget. At X equal to exp three and epsilon twelve, the budget forces
J at most nine while the square-root cutoff exceeds 512. -/
theorem case3_dyadic_log_scale_counterexample :
    ¬ ∃ J : ℕ, ⌊Real.sqrt (windowY (Real.exp 3) 12)⌋₊ + 1 < 2 ^ J ∧
      (J : ℝ) ^ 8 ≤ Real.log (Real.exp 3) ^ (16 : ℝ) := by
  rintro ⟨J, hcover, hbudget⟩
  have hroot : Real.sqrt (windowY (Real.exp 3) 12) = Real.exp (79 / 8) := by
    rw [windowY, Real.sqrt_eq_rpow, ← Real.rpow_mul (Real.exp_pos 3).le,
      Real.rpow_def_of_pos (Real.exp_pos 3), Real.log_exp]
    norm_num
  have htwo : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
  have hcap : (512 : ℝ) < Real.sqrt (windowY (Real.exp 3) 12) := calc
    _ = (2 : ℝ) ^ (9 : ℕ) := by norm_num
    _ < (Real.exp 1) ^ (9 : ℕ) :=
      pow_lt_pow_left₀ htwo (by norm_num) (by decide)
    _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
    _ < _ := by rw [hroot]; exact Real.exp_lt_exp.mpr (by norm_num)
  have hfloor : 512 ≤ ⌊Real.sqrt (windowY (Real.exp 3) 12)⌋₊ :=
    Nat.le_floor (by exact_mod_cast hcap.le)
  have hJpow : (J : ℝ) ^ 8 ≤ (9 : ℝ) ^ 8 := by
    rw [Real.log_exp] at hbudget
    convert hbudget using 1
    norm_num
  have hJreal : (J : ℝ) ≤ 9 :=
    (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by norm_num) (by decide)).mp hJpow
  have hJ : J ≤ 9 := by exact_mod_cast hJreal
  have hpow : (2 : ℕ) ^ J ≤ 512 := by
    exact (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hJ).trans (by decide)
  omega

/-- P0088 page 12 Case 3. The dyadic budget holds in the written range,
where the square window is no larger than the ambient scale. -/
theorem case3_dyadic_log_scale_of_epsilon_le (X ε : ℝ)
    (hX : Real.exp 3 ≤ X) (hε : ε ≤ 5 / 6) :
    ∃ J : ℕ, ⌊Real.sqrt (windowY X ε)⌋₊ + 1 < 2 ^ J ∧
      (J : ℝ) ^ 8 ≤ Real.log X ^ (16 : ℝ) := by
  have hX3 : 3 ≤ X := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have hL : 3 ≤ Real.log X := (Real.le_log_iff_exp_le (by linarith)).mpr hX
  have hY : windowY X ε ≤ X := by
    unfold windowY
    calc
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = _ := Real.rpow_one _
  have hsqrt : Real.sqrt X ≤ X - 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith [sq_nonneg (X - 3)]⟩
  have hN : ((⌊Real.sqrt (windowY X ε)⌋₊ + 1 : ℕ) : ℝ) ≤ X := by
    push_cast
    linarith [(Nat.floor_le (Real.sqrt_nonneg (windowY X ε))).trans
      ((Real.sqrt_le_sqrt hY).trans hsqrt)]
  obtain ⟨J, hJ, hJlog⟩ := BlockSplit628.dyadic_count hX3
  refine ⟨J, by exact_mod_cast hN.trans_lt hJ, ?_⟩
  have hJle : (J : ℝ) ≤ Real.log X ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ Real.log X - 3 by linarith)
      (show 0 ≤ Real.log X by linarith)]
  calc
    _ ≤ (Real.log X ^ 2) ^ 8 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJle 8
    _ = _ := by rw [← pow_mul, ← Real.rpow_natCast]; norm_num

end LeanLab.KumchevLiu2007.Eq33RouteD.Case3RemovalD1123
