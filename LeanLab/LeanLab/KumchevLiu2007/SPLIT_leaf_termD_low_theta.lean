/-
Split of the fourth major arc term on the low theta2 slice into its pieces,
for workers to pick up one piece at a time. The fourth term is the integral
over the inner major arcs of the prime discrepancy times the square model.
This file states the pointwise prime discrepancy bound, the L1 bound for the
square model on the same inner arcs, and the measure bound for the arc set.
The assembly multiplies the pointwise bound by the L1 bound and closes the
sealed fourth term estimate from those two leaves.

The leaves are independent of each other; the assembly uses the first two.
No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_major_arc_low_theta_terms

namespace LeanLab.KumchevLiu2007.Task768e

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-! ### Leaf one, display 25 for the fourth term: the pointwise prime
discrepancy on the inner major arcs. -/

/-- LEAF: display 25, the pointwise prime discrepancy on the inner major arcs.
On every inner arc point, the prime exponential sum minus its smooth model is
at most a constant times the window times P to the minus two. This is the
pointwise input for the fourth term: one norm inequality, no integral, and no
square model factor. -/
theorem leaf_termD_pointwise_discrepancy :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α ∈ Set.Ioc (0 : ℝ) 1 ∩
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖primeSum X (windowY X ε) α -
              S1star X (windowY X ε) H (Real.log X ^ B) α‖ ≤
            C * windowY X ε * (Real.log X ^ B) ^ (-2 : ℝ) := by
  sorry

/-! ### Leaf two, display 26 first step: the square model in L1 on the inner
major arcs. -/

/-- LEAF: display 26, the L1 bound for the square model on the inner major
arcs. The integral over the inner arc set of the norm of the square model is
at most a constant times P to the seven quarters divided by the square root
of the window. This is the L1 input for the fourth term: one integral
estimate, with no prime factor. -/
theorem leaf_termD_square_model_l1 :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
            C * (Real.log X ^ B) ^ (7 / 4 : ℝ) / Real.sqrt (windowY X ε) := by
  sorry

/-! ### Leaf three, the measure of the inner major arc set. -/

/-- LEAF: the measure of the inner major arc set in one period. The inner arc
set is a union of arcs whose radius is P to the third over the window, over at
most P conductors with at most q coprime numerators each, so its measure is at
most a constant times P to the fourth over the window. This is the crude arc
count behind the L1 estimates: one measure inequality, no integrand. -/
theorem leaf_termD_inner_arc_volume_bound :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
        (volume (Set.Ioc (0 : ℝ) 1 ∩
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B))).toReal ≤
          C * (Real.log X ^ B) ^ (4 : ℝ) / windowY X ε := by
  sorry

/-! ### Private helpers for the assembly, proved here. -/

/-- Integrability and monotonicity give the product integral bound: the
integral of the prime discrepancy times the square model is at most the pointwise
bound for the prime discrepancy times the L1 norm of the square model. -/
private theorem low_theta_product_integral_le
    (X Y H P K : ℝ)
    (hK : ∀ α ∈ Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P,
      ‖primeSum X Y α - S1star X Y H P α‖ ≤ K) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P,
        ‖(primeSum X Y α - S1star X Y H P α) * S2star Y H P α‖) ≤
      K * ∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P,
        ‖S2star Y H P α‖ := by
  set S : Set ℝ := Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P
  have hSm : MeasurableSet S := measurableSet_Ioc.inter (measurableSet_majorArcs _ P)
  have hSI : S ⊆ Set.Ioc (0 : ℝ) 1 := Set.inter_subset_left
  haveI : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hSI).trans_lt measure_Ioc_lt_top).ne
  have hinteg : Integrable (fun α => ‖S2star Y H P α‖) (volume.restrict S) :=
    MemLp.integrable (by simp)
      ((S2star_memLp_top Y H P).norm.mono_measure (Measure.restrict_le_self (s := S)))
  have hgi : Integrable (fun α => K * ‖S2star Y H P α‖) (volume.restrict S) :=
    hinteg.const_mul K
  have hmono : (∫ α in S, ‖(primeSum X Y α - S1star X Y H P α) * S2star Y H P α‖) ≤
      ∫ α in S, K * ‖S2star Y H P α‖ := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun α => norm_nonneg _) hgi ?_
    refine (ae_restrict_of_forall_mem hSm fun α hα => ?_)
    dsimp only
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hK α hα) (norm_nonneg _)
  calc (∫ α in S, ‖(primeSum X Y α - S1star X Y H P α) * S2star Y H P α‖)
      ≤ ∫ α in S, K * ‖S2star Y H P α‖ := hmono
    _ = K * ∫ α in S, ‖S2star Y H P α‖ := by rw [integral_const_mul]

/-! ### The assembly: the sealed fourth term estimate from the two leaves. -/

/-- Display 26 from the two leaves above: the integral over the inner major arcs
of the prime discrepancy times the square model is at most a constant times the
square root of the window times P to the minus one quarter. The assembly
multiplies the pointwise bound by the L1 bound and collects the exponents. -/
theorem leaf_termD_low_theta_split :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖(primeSum X (windowY X ε) α -
              S1star X (windowY X ε) H (Real.log X ^ B) α) *
            S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B hB ε hε hε56 η hη
  obtain ⟨C1, X1, hC1, k1⟩ := leaf_termD_pointwise_discrepancy B hB ε hε hε56 η hη
  obtain ⟨C2, X2, hC2, k2⟩ := leaf_termD_square_model_l1 B hB ε hε hε56 η hη
  refine ⟨C1 * C2, max (max X1 X2) 3, by positivity, ?_⟩
  intro X H hX hlo hmid hhi
  have hX1 : X1 ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX2 : X2 ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX3 : (3 : ℝ) ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  set Y := windowY X ε
  set P := Real.log X ^ B
  have hP : 0 < P := Real.rpow_pos_of_pos hL B
  have hY : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hK := k1 X H hX1 hlo hmid hhi
  have hS2 := k2 X H hX2 hlo hmid hhi
  have hprod := low_theta_product_integral_le X Y H P (C1 * Y * P ^ (-2 : ℝ)) hK
  have hKnn : 0 ≤ C1 * Y * P ^ (-2 : ℝ) :=
    mul_nonneg (mul_nonneg hC1.le hY.le) (Real.rpow_nonneg hP.le _)
  refine hprod.trans ?_
  refine (mul_le_mul_of_nonneg_left hS2 hKnn).trans (le_of_eq ?_)
  have hp : P ^ (-2 : ℝ) * P ^ (7 / 4 : ℝ) = P ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hP]; norm_num
  have hyy : Y / Real.sqrt Y = Real.sqrt Y := Real.div_sqrt
  calc C1 * Y * P ^ (-2 : ℝ) * (C2 * P ^ (7 / 4 : ℝ) / Real.sqrt Y)
      = C1 * C2 * (Y / Real.sqrt Y) * (P ^ (-2 : ℝ) * P ^ (7 / 4 : ℝ)) := by ring
    _ = C1 * C2 * Real.sqrt Y * P ^ (-(1 / 4 : ℝ)) := by rw [hp, hyy]

#print axioms LeanLab.KumchevLiu2007.Task768e.leaf_termD_pointwise_discrepancy
#print axioms LeanLab.KumchevLiu2007.Task768e.leaf_termD_square_model_l1
#print axioms LeanLab.KumchevLiu2007.Task768e.leaf_termD_inner_arc_volume_bound
#print axioms LeanLab.KumchevLiu2007.Task768e.leaf_termD_low_theta_split

end LeanLab.KumchevLiu2007.Task768e
