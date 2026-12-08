/-
Kumchev and Liu 2007, P0088. The low theta2 A2.3 LEAF
Task768d.leaf_rough_block_bulk_low_theta split by page 15 display 52, the
Buchstab identity lambda0 = lambda0' - lambda0'', as Task628.rough_block_bulk
splits it, with one change: the cutoff is z1 = Y ^ (1/6 + delta/2) where
delta is the smaller of eps and eta/2, the paper's epsilon for the low slice.
With the window eps itself z1 can exceed H Y ^ (-1/2), so the page 15
condition for Lemma 3.4 would fail when eta is small. Proved here: display 52
at that z1, and the assembly. Two new LEAFs: Lemma 3.4 for lambda0' and for
lambda0''.

No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Block628
import LeanLab.KumchevLiu2007.SPLIT_first_sum_low_theta_halves
import LeanLab.KumchevLiu2007.SPLIT_second_sum_low_theta_dyadic

namespace LeanLab.KumchevLiu2007.Task768f

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Task628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 15, Lemma 3.4 for lambda0' of display 52 with z = z1 = Y ^ (1/6 + delta/2), low theta2 slice. Class HARD.
CITED. Lemma 3.4 with x = Y, y = H, (m, k) = (1, m), delta the smaller of eps
and eta/2. Same body as BlockSplit628.first_sum_block with the low slice
block length.
Split p6: proved by Task768g from two half LEAFs. -/
theorem leaf_first_sum_low_theta (A : ℝ) (hA : 0 < A) :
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
  exact Task768g.first_sum_low_theta_of_halves A hA

/-- LEAF: P0088 page 15, Lemma 3.4 for lambda0'' of display 52, the primes from z1 to z0, low theta2 slice. Class HARD.
CITED. Lemma 3.4 with x = Y, y = H, (m, k) = (p, m p ^ (-1)), z = z1 =
Y ^ (1/6 + delta/2); the hypothesis on M fixes z0 of display 34. Same body
as BlockSplit628.second_sum_block_of_dyadic with the low slice block length.
Split p7: proved by Task768h from the dyadic LEAF. -/
theorem leaf_second_sum_low_theta (A : ℝ) (hA : 0 < A) :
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
          (∫ t in windowY X ε / 4..windowY X ε,
            ‖∑ m ∈ (squareWindow (windowY X ε)).filter
                (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
              (∑ p ∈ (Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                  windowY X ε ^ (1 / 6 + min ε (η / 2) / 2) ≤ (p : ℝ) ∧
                  (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                  p ∣ m),
                roughWeight (windowY X ε ^ (1 / 6 + min ε (η / 2) / 2)) (m / p)) *
                fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
              C * H ^ 2 / Real.log X ^ A := by
  exact Task768h.second_sum_low_theta_of_dyadic A hA

/-- P0088 page 15 display 52 at z1 = Y ^ (1/6 + delta/2) for any delta above 0,
the same proof as Eq33RouteD.display52_identity, which fixes delta = eps. -/
theorem display52_identity_delta (B ε δ : ℝ) (hB : 0 < B) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      windowY X ε ^ (1 / 6 + δ / 2) ≤
        windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) →
      ∀ m ∈ squareWindow (windowY X ε),
        roughWeight (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) m =
          roughWeight (windowY X ε ^ (1 / 6 + δ / 2)) m -
            ∑ p ∈ (Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + δ / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m),
              roughWeight (windowY X ε ^ (1 / 6 + δ / 2)) (m / p) := by
  refine ⟨max 2 (Real.exp (2 ^ (1 / B))), le_max_left _ _, ?_⟩
  intro X hX hz m hm
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hXe : Real.exp (2 ^ (1 / B)) ≤ X := (le_max_right _ _).trans hX
  have hY1 : 1 ≤ windowY X ε := by
    unfold windowY
    exact Real.one_le_rpow (by linarith) (by positivity)
  have hY0 : 0 < windowY X ε := by linarith
  have hlog : (2 : ℝ) ^ (1 / B) ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact hXe
  have hP : 2 ≤ Real.log X ^ B := by
    have h := Real.rpow_le_rpow (by positivity) hlog hB.le
    rwa [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hB.ne', Real.rpow_one] at h
  have hmw := (Finset.mem_filter.mp hm).2
  have hsq0 : 0 < Real.sqrt (windowY X ε) := Real.sqrt_pos.mpr hY0
  apply Eq33RouteD.buchstab_core _ _ m (Real.rpow_nonneg hY0.le _) hz
  · have hpow : (windowY X ε ^ (1 / 6 + δ / 2)) ^ 3 =
        windowY X ε ^ ((1 / 6 + δ / 2) * 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
      norm_num
    have hs : Real.sqrt (windowY X ε) ≤ windowY X ε ^ ((1 / 6 + δ / 2) * 3) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    linarith [hmw.2]
  · have h4 : 4 ≤ (Real.log X ^ B) ^ 2 := by nlinarith
    have hw : (Real.log X ^ B) ^ (-2 : ℤ) ≤ 1 / 4 := by
      rw [zpow_neg, zpow_ofNat, one_div]
      exact inv_anti₀ (by norm_num) h4
    have hw0 : 0 < (Real.log X ^ B) ^ (-2 : ℤ) := zpow_pos (by linarith) _
    have hYq : (windowY X ε ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (windowY X ε) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
      norm_num
    rw [mul_pow, hYq]
    have hw2 : ((Real.log X ^ B) ^ (-2 : ℤ)) ^ 2 ≤ 1 / 2 := by nlinarith
    have hprod := mul_le_mul_of_nonneg_left hw2 hsq0.le
    linarith [hmw.1]
  · have hpos : (0 : ℝ) < m := lt_of_lt_of_le (half_pos hsq0) hmw.1
    exact_mod_cast hpos

/-- P0088 page 7 hypothesis A2.3 from Y/4 to Y on the low theta2 slice, from
the two Lemma 3.4 LEAFs and display 52 at z1 = Y ^ (1/6 + delta/2), by the
proof of Task628.rough_block_bulk. Exact twin of
Task768d.leaf_rough_block_bulk_low_theta. -/
theorem rough_block_bulk_low_theta_of_sums (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
          ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
          (∫ t in (windowY X ε / 4)..windowY X ε,
            ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) ≤
              C * H ^ 2 / Real.log X ^ (A + 2) := by
  have hA2 : 0 < A + 2 := by linarith
  obtain ⟨B1, hB1, h1⟩ := leaf_first_sum_low_theta (A + 2) hA2
  obtain ⟨B2, hB2, h2⟩ := leaf_second_sum_low_theta (A + 2) hA2
  refine ⟨max B1 B2, lt_max_of_lt_left hB1, ?_⟩
  intro B hB ε hε hε56 η hη
  have hBpos : 0 < B := (lt_max_of_lt_left hB1).trans_le hB
  have hδ : 0 < min ε (η / 2) := lt_min hε (by linarith)
  have hε' : 0 < ε / 3 + η * (7 / 12 + ε / 2) := by positivity
  obtain ⟨C1, X1, hC1, hX1, k1⟩ := h1 B ((le_max_left _ _).trans hB) ε hε hε56 η hη
  obtain ⟨C2, X2, hC2, hX2, k2⟩ := h2 B ((le_max_right _ _).trans hB) ε hε hε56 η hη
  obtain ⟨X3, hX3, k3⟩ := display52_identity_delta B ε (min ε (η / 2)) hBpos hε hδ
  obtain ⟨X4, hX4, k4⟩ := BlockSplit628.logPower_le_block_H B _ hBpos hε'
  refine ⟨2 * C1 + 2 * C2, max X1 (max X2 (max X3 X4)), by positivity,
    hX1.trans (le_max_left _ _), ?_⟩
  intro X H hX hH hmid hHX α hα
  have hXa : X1 ≤ X := (le_max_left _ _).trans hX
  have hXb : X2 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hXc : X3 ≤ X :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX
  have hXd : X4 ≤ X :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX
  have hX2' : 2 ≤ X := hX1.trans hXa
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hq : 0 ≤ H ^ 2 / Real.log X ^ (A + 2) := by positivity
  have hlowX : X ^ (7 / 18 + (ε / 3 + η * (7 / 12 + ε / 2))) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H := by
    have he : windowY X ε ^ (2 / 3 + η) =
        X ^ (7 / 18 + (ε / 3 + η * (7 / 12 + ε / 2))) := by
      unfold windowY
      rw [← Real.rpow_mul (by linarith)]
      congr 1
      ring
    rwa [← he]
  obtain ⟨q, a, hcop, hqP, hqQ, hclose⟩ :=
    Eq33RouteD.minor_arc_dirichlet (Real.rpow_pos_of_pos hL B) (k4 X H hXd hlowX) hα
  have e1 := k1 X H hXa hH hmid hHX α q a hcop hqP hqQ hclose
  have e2 := k2 X H hXb hH hmid hHX α q a hcop hqP hqQ hclose
  unfold roughShortSum
  by_cases hz : windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤
      windowY X ε ^ (1 / 6 + min ε (η / 2) / 2)
  · refine (e1 _ hz).trans ?_
    have hr : C1 * H ^ 2 / Real.log X ^ (A + 2) = C1 * (H ^ 2 / Real.log X ^ (A + 2)) := by
      ring
    have hr' : (2 * C1 + 2 * C2) * H ^ 2 / Real.log X ^ (A + 2) =
        (2 * C1 + 2 * C2) * (H ^ 2 / Real.log X ^ (A + 2)) := by ring
    rw [hr, hr']
    exact mul_le_mul_of_nonneg_right (by linarith) hq
  · have hY : 0 < windowY X ε := by
      unfold windowY
      exact Real.rpow_pos_of_pos (by linarith) _
    have hid := k3 X hXc (not_le.mp hz).le
    refine (Eq33RouteD.short_sum_sub_mean_square_le (squareWindow (windowY X ε)) _ _ _
      (fun m : ℕ => (fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) : ℂ))
      H _ _ _ _ (by linarith) hid (e1 _ le_rfl) e2).trans ?_
    apply le_of_eq
    ring

end LeanLab.KumchevLiu2007.Task768f

#print axioms LeanLab.KumchevLiu2007.Task768f.display52_identity_delta
#print axioms LeanLab.KumchevLiu2007.Task768f.rough_block_bulk_low_theta_of_sums
