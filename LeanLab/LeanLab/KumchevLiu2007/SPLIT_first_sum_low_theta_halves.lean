/-
Kumchev and Liu 2007, P0088. The low theta2 LEAF
Task768f.leaf_first_sum_low_theta, page 15 Lemma 3.4 for lambda0' of display
52, split as BlockSplit628.first_sum_block splits it: z at most 2, where the
weight is 1 and the bound is the proved unweighted square energy, ported here
to the low slice; and z above 2, cut at Y/2 into the two halves of the t
range, each a LEAF.

No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Block628
import LeanLab.KumchevLiu2007.SPLIT_low_theta_upper_edges
import LeanLab.KumchevLiu2007.SPLIT_lower_half_low_theta_unit

namespace LeanLab.KumchevLiu2007.Task768g

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 11 Lemma 3.4 on page 15 for lambda0', t from Y/4 to Y/2, low theta2 slice. Class HARD.
CITED. Rough weight at z from 2 to z1 = Y ^ (1/6 + delta/2), delta the
smaller of eps and eta/2. Same body as BlockSplit628.block_rough_lower_half
with the low slice block length. 
PROVED p9: Task768j.lower_half_low_theta_of_unit, no new LEAF. -/
theorem leaf_lower_half_low_theta (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + min ε (η / 2) / 2) →
        (∫ t in windowY X ε / 4..windowY X ε / 2,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  exact Task768j.lower_half_low_theta_of_unit A hA

/-- LEAF: P0088 page 11 Lemma 3.4 on page 15 for lambda0', t from Y/2 to Y, low theta2 slice. Class HARD.
CITED. Rough weight at z from 2 to z1 = Y ^ (1/6 + delta/2). Same body as
BlockSplit628.block_rough_upper_half_with_edge with the low slice block
length. 
Split p8: proved by Task768i from a core LEAF up to Y - H. -/
theorem leaf_upper_half_low_theta (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + min ε (η / 2) / 2) →
        (∫ t in windowY X ε / 2..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  exact Task768i.upper_half_low_theta_of_core A hA

/-- P0088 page 15, lambda0' at z at most 2: the weight is 1 and the bound is
the proved unweighted square energy, Task674.unweighted_square_energy_bound.
Port of BlockSplit628.first_small_block to the low slice: the margin
7/24 + eps/4 + 7/72 at most 7/18 + eps/3 still holds. -/
theorem first_small_block_low_theta (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  refine ⟨A + 2, by linarith, ?_⟩
  intro B hB ε hε hε' η hη
  obtain ⟨T1, ht1⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (A + 4 * B) (by norm_num : (0 : ℝ) < 7 / 72)).bound
      (by norm_num : (0 : ℝ) < 1))
  obtain ⟨T2, ht2⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (A + 1) (by norm_num : (0 : ℝ) < 7 / 24)).bound
      (by norm_num : (0 : ℝ) < 1))
  refine ⟨64, max 3 (max T1 T2), by norm_num, by linarith [le_max_left (3 : ℝ) (max T1 T2)], ?_⟩
  intro X H hX hlowY _hmid hhigh α q v hcop hqP hqQ hclose
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    exact Real.exp_one_lt_three.le.trans hX3
  have hL : 0 < Real.log X := by linarith
  have hT : 0 < Real.log X ^ A := Real.rpow_pos_of_pos hL _
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL _
  have hB0 : 0 ≤ B := by linarith
  have hP1 : 1 ≤ Real.log X ^ B := Real.one_le_rpow hL1 hB0
  have hT1 : 1 ≤ Real.log X ^ A := Real.one_le_rpow hL1 hA.le
  have hY : 1 ≤ windowY X ε := Real.one_le_rpow hX1 (by linarith : 0 ≤ 7 / 12 + ε / 2)
  have hR : Real.sqrt (windowY X ε) = X ^ (7 / 24 + ε / 4) := by
    rw [Real.sqrt_eq_rpow, windowY, ← Real.rpow_mul hX0.le]
    congr 1
    ring
  have hR0 : 0 < Real.sqrt (windowY X ε) := Real.sqrt_pos.mpr (by linarith)
  have hAbs1 : Real.log X ^ A * (Real.log X ^ B) ^ 4 ≤ X ^ (7 / 72 : ℝ) := by
    have h := ht1 X (((le_max_left _ _).trans (le_max_right _ _)).trans hX)
    have heq : Real.log X ^ A * (Real.log X ^ B) ^ 4 = Real.log X ^ (A + 4 * B) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, ← Real.rpow_add hL]
      congr 1
      ring
    rw [heq]
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL (A + 4 * B)),
      abs_of_pos (Real.rpow_pos_of_pos hX0 (7 / 72 : ℝ)), one_mul] using h
  have hAbs2 : Real.log X ^ (A + 1) ≤ X ^ (7 / 24 : ℝ) := by
    have h := ht2 X (((le_max_right _ _).trans (le_max_right _ _)).trans hX)
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL (A + 1)),
      abs_of_pos (Real.rpow_pos_of_pos hX0 (7 / 24 : ℝ)), one_mul] using h
  have hP4 : 0 < (Real.log X ^ B) ^ 4 := by positivity
  have hlow : X ^ (7 / 18 + (ε / 3 + η * (7 / 12 + ε / 2))) *
      (Real.log X ^ B) ^ (-4 : ℤ) ≤ H := by
    have he : windowY X ε ^ (2 / 3 + η) =
        X ^ (7 / 18 + (ε / 3 + η * (7 / 12 + ε / 2))) := by
      unfold windowY
      rw [← Real.rpow_mul hX0.le]
      congr 1
      ring
    rwa [← he]
  have hlow' : X ^ (7 / 18 + (ε / 3 + η * (7 / 12 + ε / 2))) / (Real.log X ^ B) ^ 4 ≤ H := by
    simpa only [zpow_neg, zpow_ofNat, div_eq_mul_inv] using hlow
  have hRT : Real.sqrt (windowY X ε) * Real.log X ^ A ≤ H := by
    refine le_trans ((le_div_iff₀ hP4).mpr ?_) hlow'
    calc
      _ = Real.sqrt (windowY X ε) * (Real.log X ^ A * (Real.log X ^ B) ^ 4) := by ring
      _ ≤ Real.sqrt (windowY X ε) * X ^ (7 / 72 : ℝ) :=
        mul_le_mul_of_nonneg_left hAbs1 hR0.le
      _ = X ^ (7 / 24 + ε / 4 + 7 / 72) := by rw [hR, ← Real.rpow_add hX0]
      _ ≤ X ^ (7 / 18 + (ε / 3 + η * (7 / 12 + ε / 2))) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
  have hroot : Real.sqrt (windowY X ε) ≤ H :=
    (le_mul_of_one_le_right hR0.le hT1).trans hRT
  have hH0 : 0 ≤ H := hR0.le.trans hroot
  have hHpos : 0 < H := hR0.trans_le hroot
  have hqpos : (0 : ℝ) < q := hP.trans hqP
  have hqn : 1 ≤ q := by exact_mod_cast (show 0 < q by exact_mod_cast hqpos)
  have hHX : H ≤ X := by
    have hP4one : 1 ≤ (Real.log X ^ B) ^ 4 := one_le_pow₀ hP1
    have hhigh' : H ≤ windowY X ε / (Real.log X ^ B) ^ 4 := by
      simpa only [zpow_neg, zpow_ofNat, div_eq_mul_inv] using hhigh
    refine hhigh'.trans ((div_le_self (by linarith : 0 ≤ windowY X ε) hP4one).trans ?_)
    simpa only [windowY, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : 7 / 12 + ε / 2 ≤ (1 : ℝ))
  have hqX : (q : ℝ) ≤ X := hqQ.trans ((div_le_self hH0 hP1).trans hHX)
  have hlogq : Real.log (q : ℝ) ≤ Real.log X := Real.log_le_log hqpos hqX
  have hJ : 1 + Real.log (q : ℝ) ≤ 2 * Real.log X := by linarith
  have hTq : Real.log X ^ A ≤ (q : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : A ≤ B)).trans hqP.le
  have hTL : Real.log X ^ A * Real.log X ≤ Real.log X ^ B := by
    calc
      Real.log X ^ A * Real.log X = Real.log X ^ (A + 1) := by
        rw [Real.rpow_add hL, Real.rpow_one]
      _ ≤ Real.log X ^ B := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hJR : (1 + Real.log (q : ℝ)) * Real.log X ^ A ≤ 2 * Real.sqrt (windowY X ε) := by
    calc
      _ ≤ (2 * Real.log X) * Real.log X ^ A := mul_le_mul_of_nonneg_right hJ hT.le
      _ = 2 * Real.log X ^ (A + 1) := by rw [Real.rpow_add hL, Real.rpow_one]; ring
      _ ≤ 2 * X ^ (7 / 24 : ℝ) := by gcongr
      _ ≤ 2 * Real.sqrt (windowY X ε) := by
        rw [hR]
        gcongr
        linarith
  have hqPJ : (q : ℝ) * Real.log X ^ B ≤ H := (le_div_iff₀ hP).mp hqQ
  have hqJ : (q : ℝ) * (1 + Real.log (q : ℝ)) * Real.log X ^ A ≤ 2 * H := by
    calc
      _ ≤ (q : ℝ) * (2 * Real.log X) * Real.log X ^ A := by gcongr
      _ = 2 * (q : ℝ) * (Real.log X ^ A * Real.log X) := by ring
      _ ≤ 2 * (q : ℝ) * Real.log X ^ B := by gcongr
      _ ≤ 2 * H := by nlinarith
  have happ : |α - (v : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 :=
    (Eq33RouteD.display41_of_minor (by omega : 0 < q) hqQ hclose).le
  exact (Task674.unweighted_square_energy_bound (windowY X ε) H α (windowY X ε / 4)
    (windowY X ε) hY hroot (by positivity) (by linarith) le_rfl
    hqn hcop happ).trans (Task674.quadratic_budget_le H (Real.sqrt (windowY X ε)) q
      (1 + Real.log q) (Real.log X ^ A) hH0 hR0 hT hRT hTq hJR hqJ)

/-- P0088 page 15 Lemma 3.4 for lambda0' on the low theta2 slice, from the two
half LEAFs and the proved z at most 2 case, by the proof of
BlockSplit628.first_sum_block. Exact twin of Task768f.leaf_first_sum_low_theta. -/
theorem first_sum_low_theta_of_halves (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
          ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
          Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
          |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
          ∀ z : ℝ, z ≤ windowY X ε ^ (1 / 6 + min ε (η / 2) / 2) →
          (∫ t in windowY X ε / 4..windowY X ε,
            ‖∑ m ∈ (squareWindow (windowY X ε)).filter
                (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
              roughWeight z m *
                fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
              C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨BL, hBL, hLower⟩ := leaf_lower_half_low_theta A hA
  obtain ⟨BU, hBU, hUpper⟩ := leaf_upper_half_low_theta A hA
  obtain ⟨BS, hBS, hSmall⟩ := first_small_block_low_theta A hA
  refine ⟨max BL (max BU BS), hBL.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hε hε' η hη
  obtain ⟨CL, XL, hCL, hXL, hLo⟩ := hLower B ((le_max_left _ _).trans hB) ε hε hε' η hη
  obtain ⟨CU, XU, hCU, _, hUp⟩ := hUpper B
    ((le_max_left _ _).trans ((le_max_right _ _).trans hB)) ε hε hε' η hη
  obtain ⟨CS, XS, hCS, _, hSm⟩ := hSmall B
    ((le_max_right _ _).trans ((le_max_right _ _).trans hB)) ε hε hε' η hη
  refine ⟨CL + CU + CS, max XL (max XU XS), by positivity, hXL.trans (le_max_left _ _), ?_⟩
  intro X H hX hlo hmid hhi α q a hcop hqP hqQ hclose z hz
  have hXL' : XL ≤ X := (le_max_left _ _).trans hX
  have hXU : XU ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXS : XS ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hL : 0 < Real.log X := Real.log_pos (by linarith [hXL.trans hXL'])
  have hscale : 0 ≤ H ^ 2 / Real.log X ^ A := by positivity
  by_cases hz2 : z ≤ 2
  · simp only [Eq33RouteD.roughWeight_eq_one_of_le_two z hz2, one_mul]
    calc
      _ ≤ CS * H ^ 2 / Real.log X ^ A :=
        hSm X H hXS hlo hmid hhi α q a hcop hqP hqQ hclose
      _ = CS * (H ^ 2 / Real.log X ^ A) := by ring
      _ ≤ (CL + CU + CS) * (H ^ 2 / Real.log X ^ A) :=
        mul_le_mul_of_nonneg_right (by linarith) hscale
      _ = _ := by ring
  · have hLw := hLo X H hXL' hlo hmid hhi α q a hcop hqP hqQ hclose z (lt_of_not_ge hz2) hz
    have hUw := hUp X H hXU hlo hmid hhi α q a hcop hqP hqQ hclose z (lt_of_not_ge hz2) hz
    let c : ℕ → ℂ := fun m => roughWeight z m *
      fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
    have hLeft := short_sum_sq_intervalIntegrable (squareWindow (windowY X ε)) c H
      (windowY X ε / 4) (windowY X ε / 2)
    have hRight := short_sum_sq_intervalIntegrable (squareWindow (windowY X ε)) c H
      (windowY X ε / 2) (windowY X ε)
    change (∫ t in windowY X ε / 4..windowY X ε,
      ‖∑ m ∈ (squareWindow (windowY X ε)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) ≤ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hLeft hRight]
    calc
      _ ≤ CL * H ^ 2 / Real.log X ^ A + CU * H ^ 2 / Real.log X ^ A := add_le_add hLw hUw
      _ = (CL + CU) * (H ^ 2 / Real.log X ^ A) := by ring
      _ ≤ (CL + CU + CS) * (H ^ 2 / Real.log X ^ A) :=
        mul_le_mul_of_nonneg_right (by linarith) hscale
      _ = _ := by ring

end LeanLab.KumchevLiu2007.Task768g

#print axioms LeanLab.KumchevLiu2007.Task768g.first_small_block_low_theta
#print axioms LeanLab.KumchevLiu2007.Task768g.first_sum_low_theta_of_halves
