/-
Kumchev and Liu 2007, P0088. The third term of display 28 on the low theta2 slice,
page 6 display 24.

BlockSplit628.bound_termC is proved from block_outer_model_mean_square for blocks
H at least X^(7/18+eps) P^(-4), eps at most 7/18. Display 24 only needs H at least
8 P^2 Y^(1/2) and the bound for T2 of display 22. On the low slice, H at least
Y^(2/3+eta) P^(-4) gives that, and display 22 for T2 is proved for every eps at most
5/6 in SPLIT_low_theta_T2_wide.lean. This file copies the proof of
BlockSplit628.b24_S2MS with those two changes, then runs the Cauchy step of
bound_termC. The final result termC_low_theta is the statement of
Task768e.leaf_termC_low_theta. No sorry. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_block_outer_model_mean_square
import LeanLab.KumchevLiu2007.SPLIT_low_theta_T2_wide

namespace LeanLab.KumchevLiu2007.Task768k

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- For X at least one and eps at most 5/6 the window Y is at most X. -/
theorem windowY_le_wide {X ε : ℝ} (hX : 1 ≤ X) (hε' : ε ≤ 5 / 6) : windowY X ε ≤ X := by
  unfold windowY
  calc X ^ (7 / 12 + ε / 2) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    _ = X := Real.rpow_one X

/-- Page 4 display 14: for large X the block length bound H at least Y^(2/3+eta) P^(-4)
gives 8 P^6 Y^(1/2) at most Y^(2/3+eta), the size condition behind display 24. -/
theorem ev_low {B ε η : ℝ} (hB : 0 < B) (hε : 0 < ε) (hη : 0 < η) :
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → 3 ≤ X ∧
      8 * (Real.log X ^ B) ^ 6 * Real.sqrt (windowY X ε) ≤ windowY X ε ^ (2 / 3 + η) := by
  have hlo := isLittleO_log_rpow_rpow_atTop (6 * B) (show (0:ℝ) < 7 / 72 by norm_num)
  have hb := hlo.bound (show (0:ℝ) < 1 / 8 by norm_num)
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.1 hb
  refine ⟨max X1 3, fun X hX => ?_⟩
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hX1' : 1 ≤ X := by linarith
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX1'
  refine ⟨hX3, ?_⟩
  have h := hX1 X ((le_max_left _ _).trans hX)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
    Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)] at h
  have hpow : (Real.log X ^ B) ^ 6 = Real.log X ^ (6 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog]; norm_num [mul_comm]
  have hYge : 1 ≤ windowY X ε := Real.one_le_rpow hX1' (by linarith)
  have hYpos : 0 < windowY X ε := by linarith
  have hsq : Real.sqrt (windowY X ε) = windowY X ε ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hXY : X ^ ((7 : ℝ) / 72) ≤ windowY X ε ^ (1 / 6 : ℝ) := by
    unfold windowY
    rw [← Real.rpow_mul hXpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1' (by linarith)
  have hsplit : windowY X ε ^ (1 / 6 : ℝ) * windowY X ε ^ (1 / 2 : ℝ) = windowY X ε ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hYpos]; norm_num
  have hmono : windowY X ε ^ (2 / 3 : ℝ) ≤ windowY X ε ^ (2 / 3 + η) :=
    Real.rpow_le_rpow_of_exponent_le hYge (by linarith)
  have hsqnn : 0 ≤ Real.sqrt (windowY X ε) := Real.sqrt_nonneg _
  rw [hpow]
  calc 8 * Real.log X ^ (6 * B) * Real.sqrt (windowY X ε)
      ≤ X ^ ((7 : ℝ) / 72) * Real.sqrt (windowY X ε) :=
        mul_le_mul_of_nonneg_right (by linarith) hsqnn
    _ ≤ windowY X ε ^ (1 / 6 : ℝ) * windowY X ε ^ (1 / 2 : ℝ) := by
        rw [hsq]
        exact mul_le_mul_of_nonneg_right hXY (Real.rpow_nonneg hYpos.le _)
    _ = windowY X ε ^ (2 / 3 : ℝ) := hsplit
    _ ≤ _ := hmono

/-- P0088 page 6 display 24 on the low theta2 slice: the mean square of S2star over the major
arcs outside the inner arcs. The proof of BlockSplit628.b24_S2MS, with display 22 for T2
from Task768w.t2_bound_wide and the block condition 8 P^2 Y^(1/2) at most H from ev_low. -/
theorem termC_mean_square_low :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H (Real.log X ^ B) \
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B)),
          ‖S2star (windowY X ε) H (Real.log X ^ B) α‖ ^ 2) ≤
            C * (Real.log X ^ B) ^ (-(1 / 2 : ℝ)) := by
  intro B hB ε hε hε' η hη
  obtain ⟨C, X1, hC, hT⟩ := Task768w.t2_bound_wide B hB ε hε hε'
  obtain ⟨Cg, hCg, hG⟩ := b24_gms
  obtain ⟨X2, hL⟩ := ev_low (η := η) hB hε hη
  refine ⟨2 * C ^ 2 * (Cg + 1), max X1 X2, by positivity, ?_⟩
  intro X H hX hlo
  have hX1 : X1 ≤ X := (le_max_left _ _).trans hX
  have hX2 : X2 ≤ X := (le_max_right _ _).trans hX
  obtain ⟨hX3, hbig⟩ := hL X hX2
  have hXpos : 0 < X := by linarith
  have hlog1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    exact Real.exp_one_lt_three.le.trans hX3
  set P := Real.log X ^ B with hPdef
  set Y := windowY X ε with hYdef
  have hP1 : 1 ≤ P := Real.one_le_rpow hlog1 hB.le
  have hP : 0 < P := by linarith
  have hY1 : 1 ≤ Y := windowY_ge_one (by linarith) hε
  have hY : 0 < Y := by linarith
  have hsY1 : 1 ≤ Real.sqrt Y := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hY1
  have hsY : 0 < Real.sqrt Y := by linarith
  -- H is at least 8 P^2 Y^(1/2)
  have hz : P ^ (-4 : ℤ) = (P ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have hH8 : 8 * P ^ 2 * Real.sqrt Y ≤ H := by
    refine le_trans ?_ hlo
    rw [hz]
    have h4 : 0 < P ^ 4 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ h4]
    calc 8 * P ^ 2 * Real.sqrt Y * P ^ 4 = 8 * P ^ 6 * Real.sqrt Y := by ring
      _ ≤ _ := hbig
  have hHpos : 0 < H := lt_of_lt_of_le (by positivity) hH8
  have hRP : 2 * P < H / P := by
    rw [lt_div_iff₀ hP]
    nlinarith [mul_le_mul_of_nonneg_left hsY1 (by positivity : (0 : ℝ) ≤ 8 * P ^ 2)]
  have hPH : P / H ≤ 1 / (4 * Real.sqrt Y) := by
    rw [div_le_div_iff₀ hHpos (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hP1 (by positivity : (0 : ℝ) ≤ 4 * P * Real.sqrt Y)]
  have hT2 : ∀ β : ℝ, |β| ≤ P / H → ‖T2 Y P β‖ ≤ C * Real.sqrt Y / (1 + Y * |β|) :=
    fun β hβ => hT X hX1 β (hβ.trans hPH)
  -- the majorant
  set g : ℕ × ℕ → ℝ → ℝ := fun v => Set.indicator
    {x : ℝ | P ^ 3 / ((v.1 : ℝ) * Y) < |x - (v.2 : ℝ) / v.1|}
    (fun x => ‖U1534.gaussS v.1 v.2‖ ^ 2 / (Nat.totient v.1 : ℝ) ^ 2 * (C ^ 2 / Y) /
      (x - (v.2 : ℝ) / v.1) ^ 2) with hgdef
  have hr : ∀ v ∈ arcPairs P, 0 < P ^ 3 / ((v.1 : ℝ) * Y) := fun v hv => by
    have : (1 : ℝ) ≤ v.1 := by exact_mod_cast b24_one_le hv
    positivity
  have hgi : ∀ v ∈ arcPairs P, Integrable (g v) := fun v hv =>
    (b24_tail_int (hr v hv) _).1
  have hGi : Integrable (fun x => ∑ v ∈ arcPairs P, g v x) := integrable_finsetSum _ hgi
  have hg0 : ∀ v x, 0 ≤ g v x := fun v x =>
    Set.indicator_nonneg (fun x _ => by positivity) x
  set S : Set ℝ := Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P)
  have hSm : MeasurableSet S := measurableSet_Ioc.inter
    ((measurableSet_majorArcs H P).diff (measurableSet_majorArcs _ P))
  have hSI : S ⊆ Set.Ioc (0 : ℝ) 1 := Set.inter_subset_left
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hSI).trans_lt measure_Ioc_lt_top).ne
  obtain ⟨m2, c2, b2⟩ := b24_S2star_props Y H P
  have hfi : IntegrableOn (fun α => ‖S2star Y H P α‖ ^ 2) S := by
    refine (MemLp.of_bound (m2.norm.pow_const 2).aestronglyMeasurable (c2 ^ 2)
      (Filter.Eventually.of_forall fun α => ?_)).integrable le_rfl
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (b2 α) 2
  -- step 1: pointwise majorant on S
  have step1 : (∫ α in S, ‖S2star Y H P α‖ ^ 2) ≤ ∫ α in S, ∑ v ∈ arcPairs P, g v α :=
    setIntegral_mono_on hfi hGi.integrableOn hSm fun α hα =>
      b24_pw hY hP hC hRP hT2 α hα.2.2
  -- step 2: enlarge to the whole line
  have step2 : (∫ α in S, ∑ v ∈ arcPairs P, g v α) ≤ ∫ α, ∑ v ∈ arcPairs P, g v α :=
    setIntegral_le_integral hGi
      (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun v _ => hg0 v x)
  -- step 3: the tail integrals
  have step3 : (∫ α, ∑ v ∈ arcPairs P, g v α) =
      2 * C ^ 2 / P ^ 3 * ∑ v ∈ arcPairs P,
        (v.1 : ℝ) * (‖U1534.gaussS v.1 v.2‖ ^ 2 / (Nat.totient v.1 : ℝ) ^ 2) := by
    rw [integral_finsetSum _ hgi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [(b24_tail_int (hr v hv) _).2]
    have hq : (0 : ℝ) < v.1 := by
      have : (1 : ℝ) ≤ v.1 := by exact_mod_cast b24_one_le hv
      linarith
    field_simp
  -- step 4: the arithmetic of display 24
  have step4 := b24_asb hP1 hCg.le hG
  have hP3 : P ^ (5 / 2 : ℝ) / P ^ 3 = P ^ (-(1 / 2 : ℝ)) := by
    rw [show (P ^ 3 : ℝ) = P ^ (3 : ℝ) by norm_cast, ← Real.rpow_sub hP]
    norm_num
  calc (∫ α in S, ‖S2star Y H P α‖ ^ 2)
      ≤ 2 * C ^ 2 / P ^ 3 * ∑ v ∈ arcPairs P,
        (v.1 : ℝ) * (‖U1534.gaussS v.1 v.2‖ ^ 2 / (Nat.totient v.1 : ℝ) ^ 2) :=
        step1.trans (step2.trans step3.le)
    _ ≤ 2 * C ^ 2 / P ^ 3 * ((Cg + 1) * P ^ (5 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left step4 (by positivity)
    _ = 2 * C ^ 2 * (Cg + 1) * (P ^ (5 / 2 : ℝ) / P ^ 3) := by ring
    _ = 2 * C ^ 2 * (Cg + 1) * P ^ (-(1 / 2 : ℝ)) := by rw [hP3]

/-- P0088 page 6 display 24, third term of display 28 over M minus M0, on the low theta2
slice. The statement of Task768e.leaf_termC_low_theta. The proof of
BlockSplit628.bound_termC with the mean square of termC_mean_square_low. -/
theorem termC_low_theta :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ, ‖termC X (windowY X ε) H (Real.log X ^ B) n‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B hB ε hε hε' η hη
  obtain ⟨C, X0, hC, hbound⟩ := termC_mean_square_low B hB ε hε hε' η hη
  refine ⟨Real.sqrt (2 * C), max X0 3, by positivity, ?_⟩
  intro X H hX hlo _hmid _hhi n
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hX1 : 1 ≤ X := by linarith
  let Y := windowY X ε
  let P := Real.log X ^ B
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by linarith)
  have hYX : Y ≤ X := windowY_le_wide hX1 hε'
  have hP : 0 < P := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  exact prime_pair_integral_le (sub_nonneg.mpr hYX) hY1
    (S := Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P)) Set.inter_subset_left
    (S2star Y H P) (S2star_memLp_top Y H P) hC.le
    (hbound X H ((le_max_left _ _).trans hX) hlo) hP n

end LeanLab.KumchevLiu2007.Task768k

#print axioms LeanLab.KumchevLiu2007.Task768k.termC_low_theta
