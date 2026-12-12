/-
Kumchev and Liu 2007, P0088. The first term of display 28 on the low theta2 slice at the
endpoint eps = 5/6, where Y = X^(7/12+eps/2) = X and the prime interval I1 of page 2
display 5 is the whole interval from 0 to X.

The proof of Task768a.termA_low_theta, page 7 display 27, goes through unchanged at Y = X
except for the tail integral of the display before 27,
  the integral of T1 T2 e(-beta n) over 1/(q Q0) at most |beta| at most 1/2.
There Task768a.inner_window_bound uses Y at most X/2, so that every weight 1/log m1 is
at most 2/log X, and Task768a.outer_square_bound uses Y/X at most X^(-delta). Both fail at
Y = X: the weights 1/log m1 run from 1/log 2 down to 1/log X, so the lower edge m1 = 2
carries a jump of size 1/log 2 and the weights have total variation of order one.

This file splits that tail into two pieces at Y = X, both PROVED in
SPLIT_low_theta_termA_edge_tail.lean, burst-20261211 S5-01-p2, by partial summation in m1 as in the
paper's proof of display 22 from display 21:
* leaf_inner_window_edge: the inner sum over m1 for one m2 is at most a constant times
  (1 + log P) min(1, 1/(b(|n - m2^2| + 1))) plus the old edge weight over log X.
* leaf_outer_square_edge: the sum over m2 of these majorants is O(Y^(1/2) P^(-5/4)).
The rest is PROVED here: the arc sum and regrouping at Y = X, the tail bound per q, and
the exact statement of Task768f.leaf_termA_low_theta_edge, by the proof of
Task768a.termA_low_theta. The per q bound Y^(1/2) P^(-5/4) is weaker than the paper's
Y^(1/2) P^(-2) and is what display 27 with error Y^(1/2) P^(-1/4) needs after the sum
over q at most P.

No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_low_theta_termA_edge_tail

namespace LeanLab.KumchevLiu2007.Task768AEdge

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- Formerly a LEAF, now PROVED in SPLIT_low_theta_termA_edge_tail.lean. P0088 page 7, the display before 27, inner sum over m1 at the endpoint Y = X,
by partial summation as in the proof of display 22 from display 21. Class MEDIUM.
CITED. For q at most P and b = P^3/(q X), the sum over m1 below X of
(1/log m1) K_b(m1 + m2^2 - n) is at most C (1 + log P) min(1, 1/(b(|n - m2^2| + 1)))
plus C times the edge weight of Task768a.inner_window_bound over log X. Route: Abel
summation with Task768a.kernelPrimitive_min_bound; see the file header and the notes. -/
theorem leaf_inner_window_edge :
    ∀ B : ℝ, 0 < B → ∃ C X0 : ℝ, 0 < C ∧
      ∀ X : ℝ, X0 ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ n m2 : ℕ,
        m2 ∈ squareWindow X →
        |(fun (X Y b : ℝ) (n m2 : ℕ) => ∑ m1 ∈ primeWindow X Y, 1 / Real.log (m1 : ℝ) * (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))) X X ((X * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) n m2| ≤
          C * ((1 + Real.log (Real.log X ^ B)) *
                min 1 (1 / (((X * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) *
                  (|(n : ℝ) - (m2 : ℝ) ^ 2| + 1))) +
            (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X X ((X * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) n m2 / Real.log X) := by
  exact Task768AEdgeW.inner_window_edge_proved

/-- Formerly a LEAF, now PROVED in SPLIT_low_theta_termA_edge_tail.lean. P0088 page 7, the display before 27, outer sum over m2 at the endpoint Y = X.
Class MEDIUM. CITED. With f2 at most 2 by Task768a.abs_f2Weight_le_two and squares in
the interval from X^(1/2)/2 to X^(1/2) spaced at least X^(1/2)/2 apart, the number of m2
with |n - m2^2| below k X^(1/2)/2 is at most 2k + 2, so the sum of
min(1, 1/(b(|n - m2^2| + 1))) is O((b X^(1/2))^(-1) (1 + log(b X))) =
O(X^(1/2) P^(-2) (1 + log P)); the edge part is Task768a.edgeDecay_sum_le. Both are
O(X^(1/2) P^(-5/4)) after the factor 1 + log P. -/
theorem leaf_outer_square_edge :
    ∀ B : ℝ, 0 < B → ∀ C : ℝ, 0 < C → ∃ C' X0 : ℝ, 0 < C' ∧
      ∀ X : ℝ, X0 ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ n : ℕ,
        ∑ m2 ∈ squareWindow X,
            |f2Weight (X ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) (m2 : ℝ)| *
              (C * ((1 + Real.log (Real.log X ^ B)) *
                min 1 (1 / (((X * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) *
                  (|(n : ℝ) - (m2 : ℝ) ^ 2| + 1))) +
            (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X X ((X * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) n m2 / Real.log X)) ≤
          C' * Real.sqrt X * (Real.log X ^ B) ^ (-(5 / 4 : ℝ)) := by
  exact Task768AEdgeW.outer_square_edge_proved

/-- PROVED from the two pieces above, by Task768a.tail_kernel_identity and
Task768a.kernel_sum_swap. P0088 page 7, the display before 27, at Y = X: the integral of
T1 T2 e(-beta n) over 1/(q Q0) at most |beta| at most 1/2 is O(Y^(1/2) P^(-5/4)),
uniformly in q at most P and in n. -/
theorem tail_bound_edge :
    ∀ B : ℝ, 0 < B → ∃ C X0 : ℝ, 0 < C ∧
      ∀ X : ℝ, X0 ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ n : ℕ,
        ‖(∫ β in (-(1 / 2 : ℝ))..(1 / 2),
            fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) *
              (T1 X X β * T2 X (Real.log X ^ B) β)) -
          ∫ β in -((X * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q)..
              ((X * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q),
            fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) *
              (T1 X X β * T2 X (Real.log X ^ B) β)‖ ≤
          C * Real.sqrt X * (Real.log X ^ B) ^ (-(5 / 4 : ℝ)) := by
  intro B hB
  obtain ⟨C, X1, hC, hI⟩ := leaf_inner_window_edge B hB
  obtain ⟨C', X2, hC', hO⟩ := leaf_outer_square_edge B hB C hC
  refine ⟨C', max X1 X2, hC', fun X hX q hq1 hqP n => ?_⟩
  have h1 : X1 ≤ X := (le_max_left _ _).trans hX
  have h2 : X2 ≤ X := (le_max_right _ _).trans hX
  rw [Task768a.tail_kernel_identity, Complex.norm_real, Real.norm_eq_abs]
  set z := X ^ (1/4:ℝ) * (Real.log X ^ B) ^ (-2:ℤ) with hz
  set b := (X * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q with hb
  change |∑ m1 ∈ primeWindow X X, ∑ m2 ∈ squareWindow X,
    1 / Real.log (m1:ℝ) * f2Weight z (m2:ℝ) *
      (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (-(n:ℤ)+(m1:ℤ)+((m2^2:ℕ):ℤ))| ≤ _
  apply (Task768a.kernel_sum_swap X X z b n).trans
  apply (Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left
    (hI X h1 q hq1 hqP n m hm) (abs_nonneg (f2Weight z (m:ℝ)))).trans
  exact hO X h2 q hq1 hqP n

/-- PROVED. At eps = 5/6 the window length is Y = X^(7/12+eps/2) = X. -/
theorem windowY_edge (X : ℝ) : windowY X (5 / 6) = X := by
  unfold windowY
  rw [show (7 / 12 + 5 / 6 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]

/-- PROVED. P0088 page 7, step to display 27, arc disjointness on M0 at Y = X: the proof of
Task768a.termA_arc_sum, which needs only X^(7/18) at most Y. -/
theorem termA_arc_sum_edge :
    ∀ B : ℝ, 0 < B → ∃ X0 : ℝ, ∀ X H : ℝ, X0 ≤ X →
      X ^ (7 / 18 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ X * (Real.log X ^ B) ^ (-4 : ℤ) → ∀ n : ℕ,
        termA X X H (Real.log X ^ B) n =
          ∑ v ∈ arcPairs (Real.log X ^ B),
            ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
              (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
            ∫ α in Set.Ioc (0 : ℝ) 1 ∩
                arc (X * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B) v,
              fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
                (T1 X X (α - v.2 / v.1) *
                  T2 X (Real.log X ^ B) (α - v.2 / v.1)) := by
  intro B hB
  have hlit := (isLittleO_log_rpow_rpow_atTop (B * 6)
    (show (0 : ℝ) < 7 / 18 by norm_num)).bound (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop (3 : ℝ)).and hlit)
  refine ⟨X0, ?_⟩
  intro X H hX hlo hhi n
  obtain ⟨hX3, hbd⟩ := hX0 X hX
  have hX0' : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0']
    exact Real.exp_one_lt_three.le.trans hX3
  set P := Real.log X ^ B with hPdef
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  have hP6 : Real.log X ^ (B * 6) = P ^ 6 := by
    rw [Real.rpow_mul (by linarith), ← Real.rpow_natCast]; norm_num [hPdef]
  rw [hP6, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0'.le _)] at hbd
  have hK : 4 * P ^ 6 ≤ X ^ (7 / 18 : ℝ) := by linarith
  have hKY : X ^ (7 / 18 : ℝ) ≤ X := by
    have h := Real.rpow_le_rpow_of_exponent_le hX1 (show (7 / 18 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  obtain ⟨hδ, hs, hδ0⟩ := Task768a.widths_small hP1 hK hKY hlo hhi
  exact Task768a.termA_eq_general X X H P n hP1 hδ hs hδ0

/-- PROVED from tail_bound_edge and the two pieces above. P0088 page 7
display 27, the first term of display 28 against S2(n, P) I(n), low theta2 slice, at the
endpoint eps = 5/6: the exact statement of Task768f.leaf_termA_low_theta_edge, by the
proof of Task768a.termA_low_theta. -/
theorem termA_low_theta_edge_of_parts :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, ε = 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ,
          ‖termA X (windowY X ε) H (Real.log X ^ B) n -
            series2 n (Real.log X ^ B) * (singInt X (windowY X ε) (Real.log X ^ B) n : ℂ)‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B hB ε hε η hη
  subst hε
  obtain ⟨X1, hA⟩ := termA_arc_sum_edge B hB
  obtain ⟨X2, hR1⟩ := Task768a.R_gt_one B hB (5 / 6) (by norm_num)
  obtain ⟨C, X3, hC, hT⟩ := tail_bound_edge B hB
  refine ⟨C, max (max X1 X2) (max X3 3), hC, ?_⟩
  intro X H hX hlo _hmid hhi n
  have hX1 : X1 ≤ X := le_trans (le_max_left _ _ |>.trans (le_max_left _ _)) hX
  have hX2 : X2 ≤ X := le_trans (le_max_right _ _ |>.trans (le_max_left _ _)) hX
  have hX3 : X3 ≤ X := le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hX
  have hX4 : (3 : ℝ) ≤ X := le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hX
  have hW := windowY_edge X
  have hRX := hR1 X hX2
  rw [hW] at hlo hhi hRX ⊢
  set P := Real.log X ^ B with hP
  have hXpos : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    exact Real.exp_one_lt_three.le.trans hX4
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  have hPpos : 0 < P := by linarith
  have hX1' : 1 ≤ X := by linarith
  have hKY : X ^ (7 / 18 : ℝ) ≤ X ^ (2 / 3 + η) :=
    Real.rpow_le_rpow_of_exponent_le hX1' (by linarith)
  have hlo' : X ^ (7 / 18 : ℝ) * P ^ (-4 : ℤ) ≤ H :=
    le_trans (mul_le_mul_of_nonneg_right hKY (zpow_nonneg hPpos.le _)) hlo
  set F : ℝ → ℂ := fun β => fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) *
    (T1 X X β * T2 X P β) with hF
  set b : ℕ → ℝ := fun q => (X * P ^ (-2 : ℤ) / P)⁻¹ / q with hb
  have hfull : (singInt X X P n : ℂ) = ∫ β in (-(1 / 2 : ℝ))..(1 / 2), F β :=
    (Task768a.fourier_completion X X P n).symm
  have hser : series2 n P = ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, U1534.A2 n q := rfl
  have hreg := Task768a.regroup_general P (X * P ^ (-2 : ℤ) / P) hRX n
    (fun β => T1 X X β * T2 X P β) (Task768a.T1T2_continuous _ _ _)
  have hid : termA X X H P n - series2 n P * (singInt X X P n : ℂ) =
      -∑ q ∈ Finset.Icc 1 ⌊P⌋₊, U1534.A2 n q *
        ((∫ β in (-(1 / 2 : ℝ))..(1 / 2), F β) - ∫ β in -(b q)..(b q), F β) := by
    rw [hA X H hX1 hlo' hhi n, hreg, hfull, hser, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    ring
  rw [hid, norm_neg]
  have hterm : ∀ q ∈ Finset.Icc 1 ⌊P⌋₊, ‖U1534.A2 n q *
      ((∫ β in (-(1 / 2 : ℝ))..(1 / 2), F β) - ∫ β in -(b q)..(b q), F β)‖ ≤
        C * Real.sqrt X * P ^ (-(5 / 4 : ℝ)) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hq1 : 1 ≤ q := hq.1
    have hqP : (q : ℝ) ≤ P := (Nat.cast_le.mpr hq.2).trans (Nat.floor_le hPpos.le)
    rw [norm_mul]
    calc ‖U1534.A2 n q‖ * ‖(∫ β in (-(1 / 2 : ℝ))..(1 / 2), F β) -
          ∫ β in -(b q)..(b q), F β‖
        ≤ 1 * (C * Real.sqrt X * P ^ (-(5 / 4 : ℝ))) :=
          mul_le_mul (Task768a.A2_norm_le_one n q) (hT X hX3 q hq1 hqP n) (norm_nonneg _)
            zero_le_one
      _ = C * Real.sqrt X * P ^ (-(5 / 4 : ℝ)) := one_mul _
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hfl : ((⌊P⌋₊ : ℕ) : ℝ) ≤ P := Nat.floor_le hPpos.le
  have hs : 0 ≤ C * Real.sqrt X := mul_nonneg hC.le (Real.sqrt_nonneg _)
  have hz : P * P ^ (-(5 / 4 : ℝ)) = P ^ (-(1 / 4 : ℝ)) := by
    rw [show (-(1 / 4 : ℝ)) = 1 + (-(5 / 4 : ℝ)) by norm_num, Real.rpow_add hPpos,
      Real.rpow_one]
  have hzpos : 0 ≤ P ^ (-(5 / 4 : ℝ)) := (Real.rpow_pos_of_pos hPpos _).le
  calc ((⌊P⌋₊ : ℕ) : ℝ) * (C * Real.sqrt X * P ^ (-(5 / 4 : ℝ)))
      ≤ P * (C * Real.sqrt X * P ^ (-(5 / 4 : ℝ))) := by
        gcongr
    _ = C * Real.sqrt X * (P * P ^ (-(5 / 4 : ℝ))) := by ring
    _ = C * Real.sqrt X * P ^ (-(1 / 4 : ℝ)) := by rw [hz]

end LeanLab.KumchevLiu2007.Task768AEdge

#print axioms LeanLab.KumchevLiu2007.Task768AEdge.tail_bound_edge
#print axioms LeanLab.KumchevLiu2007.Task768AEdge.termA_arc_sum_edge
#print axioms LeanLab.KumchevLiu2007.Task768AEdge.termA_low_theta_edge_of_parts
