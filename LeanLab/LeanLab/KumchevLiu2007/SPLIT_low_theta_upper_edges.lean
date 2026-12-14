/-
Kumchev and Liu 2007, P0088. The two low theta2 Lemma 3.4 LEAFs that carry
the upper edge of the t range, Task768g.leaf_upper_half_low_theta and
Task768h.leaf_prime_cofactor_dyadic_low_theta, split as
BlockSplit628.block_rough_upper_half_with_edge and
block_prime_cofactor_dyadic_with_edge split them: the core Lemma 3.4 range
up to Y - H, a LEAF each, and the terminal interval from Y - H to Y, bounded
trivially by BlockRoughEdge628.square_energy_with_upper_edge once the block
is longer than the square root of Y.

No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Block628
import LeanLab.KumchevLiu2007.SPLIT_upper_half_low_theta_unit
import LeanLab.KumchevLiu2007.SPLIT_prime_cofactor_low_theta_unit

namespace LeanLab.KumchevLiu2007.Task768i

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Eq33RouteD BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 11 Lemma 3.4 on page 15 for lambda0', t from Y/2 to Y - H, low theta2 slice. Class HARD.
CITED. z from 2 to z1 = Y ^ (1/6 + delta/2), delta the smaller of eps and
eta/2. Same body as BlockSplit628.block_rough_upper_half on the low slice.
Split p10: proved by Task768k from BlockSplit628.upper_half_lemma34_unit. -/
theorem leaf_upper_half_core_low_theta (A : ℝ) (hA : 0 < A) :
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
        (∫ t in windowY X ε / 2..(windowY X ε - H),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  exact Task768k.upper_half_core_low_theta_of_unit A hA

/-- LEAF: P0088 page 11 Lemma 3.4 on page 15 for lambda0'' on one dyadic prime range, t from Y/4 to Y - H, low theta2 slice. Class HARD.
CITED. Cutoff z1 = Y ^ (1/6 + delta/2). Same body as
BlockSplit628.block_prime_cofactor_dyadic on the low slice.
Split p11: proved by Task768l from cofactor_typeI628 and cofactor_typeII628. -/
theorem leaf_prime_cofactor_core_low_theta (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M →
        (∫ t in windowY X ε / 4..(windowY X ε - H),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + min ε (η / 2) / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + min ε (η / 2) / 2)) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  exact Task768l.prime_cofactor_core_low_theta_of_bulk A hA

/-- Page 15 Lemma 3.4 parameter margin on the low slice, the same statement
and proof as Task768d.block_root_eventually_theta, repeated here because that
file imports this one. -/
theorem root_eventually_theta (B ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ X0 : ℝ, 3 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        Real.sqrt (windowY X ε) ≤ H := by
  have hd : 0 < 7 / 72 + ε / 12 + η * (7 / 12 + ε / 2) := by positivity
  have ht := (isLittleO_log_rpow_rpow_atTop (4 * B) hd).bound one_pos
  obtain ⟨X0, ht⟩ := Filter.eventually_atTop.mp ht
  refine ⟨max 3 X0, le_max_left _ _, ?_⟩
  intro X H hX hH
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL _
  have h := ht X ((le_max_right _ _).trans hX)
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at h
  have he : (Real.log X ^ B) ^ (4 : ℕ) = Real.log X ^ (4 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    norm_num
    ring
  have hroot : Real.sqrt (windowY X ε) = X ^ (7 / 24 + ε / 4) := by
    rw [Real.sqrt_eq_rpow, windowY, ← Real.rpow_mul hX0.le]
    congr 1
    ring
  have hlow : windowY X ε ^ (2 / 3 + η) =
      X ^ (7 / 18 + (ε / 3 + η * (7 / 12 + ε / 2))) := by
    unfold windowY
    rw [← Real.rpow_mul hX0.le]
    congr 1
    ring
  refine le_trans ?_ hH
  rw [hroot, hlow, zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP 4), he]
  calc X ^ (7 / 24 + ε / 4) * Real.log X ^ (4 * B) ≤
      X ^ (7 / 24 + ε / 4) * X ^ (7 / 72 + ε / 12 + η * (7 / 12 + ε / 2)) := by gcongr
    _ = X ^ (7 / 18 + (ε / 3 + η * (7 / 12 + ε / 2))) := by
      rw [← Real.rpow_add hX0]
      congr 1
      ring

/-- P0088 page 15, lambda0' from Y/2 to Y on the low slice: the core LEAF
plus the terminal interval, by the proof of
BlockSplit628.block_rough_upper_half_with_edge. Exact twin of
Task768g.leaf_upper_half_low_theta. -/
theorem upper_half_low_theta_of_core (A : ℝ) (hA : 0 < A) :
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
  obtain ⟨B0, hB0, hleaf⟩ := leaf_upper_half_core_low_theta A hA
  refine ⟨max B0 (max 1 (A / 4)), hB0.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hε hε' η hη
  obtain ⟨C, X0, hC, hX0, hcore⟩ := hleaf B ((le_max_left _ _).trans hB) ε hε hε' η hη
  obtain ⟨X1, hX1, hroot⟩ := root_eventually_theta B ε η hε hη
  refine ⟨C + 4, max X0 (max X1 (Real.exp 2)), by positivity,
    hX0.trans (le_max_left _ _), ?_⟩
  intro X H hX hlo hmid hhi α q a hcop hqP hqQ hclose z hz2 hz
  have hX0' : X0 ≤ X := (le_max_left _ _).trans hX
  have hX1' : X1 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXe : Real.exp 2 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hX3 := hX1.trans hX1'
  have hY1 : 1 ≤ windowY X ε := Real.one_le_rpow (by linarith) (by linarith)
  have hB1 : 1 ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hB)
  obtain ⟨hL, hH2, hsmall⟩ := upper_edge_parameters hXe (by linarith [hY1]) hB1 hhi
  have hB4 : A / 4 ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans hB)
  have henergy := hcore X H hX0' hlo hmid hhi α q a hcop hqP hqQ hclose z hz2 hz

  have h := square_energy_with_upper_edge (squareWindow (windowY X ε))
    (fun m => roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    (by linarith [hY1]) (hroot X H hX1' hlo) hH2 hsmall hL hB4 zero_le_one
    (fun m _ => by
      rw [norm_mul, show ‖fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ = 1 from
        Circle.norm_coe _, mul_one]
      exact roughWeight_norm_le_one z m) henergy
  convert h using 1
  ring

/-- P0088 page 15, lambda0'' on one dyadic range from Y/4 to Y on the low
slice: the core LEAF plus the terminal interval, by the proof of
BlockSplit628.block_prime_cofactor_dyadic_with_edge. Exact twin of
Task768h.leaf_prime_cofactor_dyadic_low_theta. -/
theorem prime_cofactor_dyadic_low_theta_of_core (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + min ε (η / 2) / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + min ε (η / 2) / 2)) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, hleaf⟩ := leaf_prime_cofactor_core_low_theta A hA
  refine ⟨max B0 (max 1 (A / 4)), hB0.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hε hε' η hη
  obtain ⟨C, X0, hC, hX0, hcore⟩ := hleaf B ((le_max_left _ _).trans hB) ε hε hε' η hη
  obtain ⟨X1, hX1, hroot⟩ := root_eventually_theta B ε η hε hη
  refine ⟨C + 16, max X0 (max X1 (Real.exp 2)), by positivity,
    hX0.trans (le_max_left _ _), ?_⟩
  intro X H hX hlo hmid hhi α q a hcop hqP hqQ hclose M hM
  have hX0' : X0 ≤ X := (le_max_left _ _).trans hX
  have hX1' : X1 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXe : Real.exp 2 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hX3 := hX1.trans hX1'
  have hY1 : 1 ≤ windowY X ε := Real.one_le_rpow (by linarith) (by linarith)
  have hB1 : 1 ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hB)
  obtain ⟨hL, hH2, hsmall⟩ := upper_edge_parameters hXe (by linarith [hY1]) hB1 hhi
  have hB4 : A / 4 ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans hB)
  have henergy := hcore X H hX0' hlo hmid hhi α q a hcop hqP hqQ hclose M hM

  let c : ℕ → ℂ := fun m =>
    (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
        windowY X ε ^ (1 / 6 + min ε (η / 2) / 2) ≤ (p : ℝ) ∧
        (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
        p ∣ m)).filter (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      roughWeight (windowY X ε ^ (1 / 6 + min ε (η / 2) / 2)) (m / p)) *
      fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  have hc : ∀ m ∈ squareWindow (windowY X ε), ‖c m‖ ≤ 2 := by
    intro m hm
    dsimp only [c]
    rw [norm_mul, show ‖fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ = 1 from
      Circle.norm_coe _, mul_one]
    exact interior_coeff_norm_le_two _ (min ε (η / 2)) _ M _ hY1 (le_min hε.le (by linarith)) m hm
  have hi := square_energy_with_upper_edge (squareWindow (windowY X ε)) c
    (by linarith [hY1]) (hroot X H hX1' hlo) hH2 hsmall hL hB4 (by norm_num) hc henergy
  convert hi using 1
  ring

end LeanLab.KumchevLiu2007.Task768i

#print axioms LeanLab.KumchevLiu2007.Task768i.root_eventually_theta
#print axioms LeanLab.KumchevLiu2007.Task768i.upper_half_low_theta_of_core
#print axioms LeanLab.KumchevLiu2007.Task768i.prime_cofactor_dyadic_low_theta_of_core
