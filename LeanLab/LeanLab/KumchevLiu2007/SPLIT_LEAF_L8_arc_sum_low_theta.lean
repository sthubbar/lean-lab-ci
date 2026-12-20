/-
Split of the sealed OPEN leaf `LEAF_L8_arc_sum_low_theta` in
`LeanLab.KumchevLiu2007.DecompF10656`.  The statement is kept verbatim in
`LEAF_L8_arc_sum_low_theta_split`, which is proved from five leaves below
with no sorry of its own.  The leaves separate the eventual parameter
comparisons, the widths_small side conditions, the termA arc expansion,
the comparison of the two arc parameters, and the removal of the arc
center shift.  No existing declaration is changed and no definition is
added.
-/
import LeanLab.KumchevLiu2007.DecompF10656

namespace LeanLab.KumchevLiu2007.Task768e

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: Step 1, eventual parameter comparisons.  For large X the
logarithmic power P = (log X)^B is at least one, 4 P^6 is at most
X^(7/18), X^(7/18) is at most Y^(2/3), Y^(2/3) is at most Y, and Y is
at least one, with Y = windowY X epsilon. -/
theorem LEAF_L8_parameter_bounds {B ε η : ℝ} (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      3 ≤ X ∧
      1 ≤ Real.log X ^ B ∧
      4 * (Real.log X ^ B) ^ 6 ≤ X ^ (7 / 18 : ℝ) ∧
      X ^ (7 / 18 : ℝ) ≤ (windowY X ε) ^ (2 / 3 : ℝ) ∧
      (windowY X ε) ^ (2 / 3 : ℝ) ≤ windowY X ε ∧
      1 ≤ windowY X ε := by
  obtain ⟨X9, hparams⟩ := LEAF_L9_parameters hB hε hε' hη
  refine ⟨max X9 3, ?_⟩
  intro X hX
  set Y := windowY X ε with hY
  have hparams' := hparams X (le_trans (le_max_left _ _) hX)
  dsimp only at hparams'
  obtain ⟨hL2, hP1, hK, hthird, hRone, hz0e, hP4, hlogz, hratio, hlogR⟩ := hparams'
  have hX3 : (3 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hY1 : 1 ≤ Y := by dsimp [Y, windowY]; exact Real.one_le_rpow hX1 (by positivity)
  have hKbase : X ^ (7 / 18 : ℝ) ≤ Y ^ (2 / 3 : ℝ) := by
    change X ^ (7 / 18 : ℝ) ≤ (X ^ (7 / 12 + ε / 2 : ℝ)) ^ (2 / 3 : ℝ)
    rw [← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  refine ⟨hX3, hP1, hK, hKbase, ?_, hY1⟩
  calc
    Y ^ (2 / 3 : ℝ) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    _ = Y := Real.rpow_one Y

/-- LEAF: Step 2, the width side conditions.  With 1 at most P,
4 P^6 at most K, K at most Y, and K P^(-4) at most H at most Y P^(-4),
the inner and outer arc widths satisfy the comparison and smallness
conditions needed for the arc decomposition. -/
theorem LEAF_L8_width_conditions {P H Y K : ℝ} (hP1 : 1 ≤ P) (hK : 4 * P ^ 6 ≤ K) (hKY : K ≤ Y)
    (hHlo : K * P ^ (-4 : ℤ) ≤ H) (hHhi : H ≤ Y * P ^ (-4 : ℤ)) :
    (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H / P)⁻¹ ∧
      P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (H / P)⁻¹) < 1 ∧
      0 ≤ (Y * P ^ (-2 : ℤ) / P)⁻¹ := by
  exact BlockSplit628.widths_small hP1 hK hKY hHlo hHhi

/-- LEAF: Step 3, expansion of termA over the inner major arcs.  Under
the width conditions, the integral over the inner major arcs splits as
the sum over arcPairs P of the single shifted arc integrals. -/
theorem LEAF_L8_termA_arc_expansion (X Y H P : ℝ) (n : ℕ) (hP1 : 1 ≤ P)
    (hδ : (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H / P)⁻¹)
    (hs : P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (H / P)⁻¹) < 1)
    (hδ0 : 0 ≤ (Y * P ^ (-2 : ℤ) / P)⁻¹) :
    termA X Y H P n =
      ∑ v ∈ arcPairs P,
        ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
          (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc (Y * P ^ (-2 : ℤ) / P) v,
          fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
            (T1 X Y (α - v.2 / v.1) * T2 Y P (α - v.2 / v.1)) := by
  exact BlockSplit628.termA_eq_general X Y H P n hP1 hδ hs hδ0

/-- LEAF: Step 4, arc parameter comparison.  Under the width conditions,
the arc sum with the inner cutoff parameter Y P^(-2) / P equals the same
arc sum with the outer cutoff parameter H / P, keeping the shifted
integrands. -/
theorem LEAF_L8_arc_parameter_comparison (X Y H P : ℝ) (n : ℕ) (hP1 : 1 ≤ P)
    (hδ : (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H / P)⁻¹)
    (hs : P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (H / P)⁻¹) < 1) :
    (∑ v ∈ arcPairs P,
        ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
          (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc (Y * P ^ (-2 : ℤ) / P) v,
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
            T1 X Y (α - v.2 / v.1) * T2 Y P (α - v.2 / v.1))
      =
    (∑ v ∈ arcPairs P,
        ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
          (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc (H / P) v,
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
            T1 X Y (α - v.2 / v.1) * T2 Y P (α - v.2 / v.1)) := by
  sorry

/-- LEAF: Step 5, removal of the arc center shift.  With 0 < P and
0 < H, the arc sum on the H / P arcs with the shifted integrands equals
the arc sum on the same arcs with the unshifted integrands. -/
theorem LEAF_L8_arc_shift_removal (X Y H P : ℝ) (n : ℕ) (hP1 : 1 ≤ P)
    (hP : 0 < P) (hH : 0 < H) :
    (∑ v ∈ arcPairs P,
        ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
          (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc (H / P) v,
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
            T1 X Y (α - v.2 / v.1) * T2 Y P (α - v.2 / v.1))
      =
    (∑ v ∈ arcPairs P,
        ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
          (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        ∫ β in Set.Ioc (0 : ℝ) 1 ∩ arc (H / P) v,
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
            T1 X Y β * T2 Y P β) := by
  sorry

/-- The exponential Fourier factor is the standard negative Fourier
character on the unit circle. -/
private lemma F10656L8_exp_eq_fourier (n : ℕ) (β : ℝ) :
    (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) =
      fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

/-- The exact sealed statement, assembled from the five leaves above. -/
theorem LEAF_L8_arc_sum_low_theta_split {B ε η : ℝ} (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ X8 : ℝ, ∀ X H : ℝ, X8 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ,
        termA X (windowY X ε) H (Real.log X ^ B) n =
          ∑ v ∈ arcPairs (Real.log X ^ B),
            ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
              (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
              ∫ β in Set.Ioc (0 : ℝ) 1 ∩ arc (H / (Real.log X ^ B)) v,
                (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
                  T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β := by
  obtain ⟨Xp, hXp⟩ := LEAF_L8_parameter_bounds hB hε hε' hη
  refine ⟨Xp, ?_⟩
  intro X H hX hlo hhi n
  obtain ⟨hX3, hP1, hK6, hKbase, hKY3, hY1⟩ := hXp X hX
  let P : ℝ := Real.log X ^ B
  let Y : ℝ := windowY X ε
  let K : ℝ := Y ^ (2 / 3 : ℝ)
  have hPpos : 0 < P := lt_of_lt_of_le zero_lt_one hP1
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  have hK6' : 4 * P ^ 6 ≤ K := by
    dsimp only [P, K, Y]
    exact hK6.trans hKbase
  have hKY : K ≤ Y := hKY3
  have hHloK : K * P ^ (-4 : ℤ) ≤ H := by
    have hpow : Y ^ (2 / 3 : ℝ) ≤ Y ^ (2 / 3 + η) := by
      apply Real.rpow_le_rpow_of_exponent_le hY1
      linarith
    have hz : 0 ≤ P ^ (-4 : ℤ) := zpow_nonneg hPpos.le _
    calc
      K * P ^ (-4 : ℤ) = Y ^ (2 / 3 : ℝ) * P ^ (-4 : ℤ) := by rfl
      _ ≤ Y ^ (2 / 3 + η) * P ^ (-4 : ℤ) := mul_le_mul_of_nonneg_right hpow hz
      _ ≤ H := hlo
  have hHpos : 0 < H := lt_of_lt_of_le (mul_pos (lt_of_lt_of_le zero_lt_one
    (by
      dsimp only [K]
      exact Real.one_le_rpow hY1 (by norm_num))) (zpow_pos hPpos _)) hHloK
  obtain ⟨hδ, hs, hδ0⟩ :=
    LEAF_L8_width_conditions (P := P) (H := H) (Y := Y) (K := K)
      hP1 hK6' hKY hHloK hhi
  have hExp := LEAF_L8_termA_arc_expansion X Y H P n hP1 hδ hs hδ0
  have hExp' : termA X Y H P n =
      (∑ v ∈ arcPairs P,
        ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
          (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc (Y * P ^ (-2 : ℤ) / P) v,
          (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * α))) : ℂ) *
            T1 X Y (α - v.2 / v.1) * T2 Y P (α - v.2 / v.1)) := by
    rw [hExp]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    congr 1
    simp_rw [← F10656L8_exp_eq_fourier n, ← mul_assoc]
  have hParam := LEAF_L8_arc_parameter_comparison X Y H P n hP1 hδ hs
  have hShift := LEAF_L8_arc_shift_removal X Y H P n hP1 hPpos hHpos
  dsimp only [P, Y] at hExp' hParam hShift ⊢
  rw [hExp', hParam, hShift]

end LeanLab.KumchevLiu2007.Task768e
