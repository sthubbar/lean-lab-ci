/- Cai 2002 pages 602 to 604. Endpoint estimates for display 4.13. -/
import LeanLab.Cai2002.Split118SieveTwo

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- The Li increment over [a, b] is at most (b - a) / log a for 2 ≤ a ≤ b. Proved. -/
theorem li118_inc_le_H (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    li118 b - li118 a ≤ (b - a) / Real.log a := by
  let f : ℝ → ℝ := fun t => 1 / Real.log t
  have hc (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
      IntervalIntegrable f MeasureTheory.volume u v := by
    apply ContinuousOn.intervalIntegrable_of_Icc huv
    exact continuousOn_const.div
      (continuousOn_id.log (fun t ht => by change t ≠ 0; linarith [ht.1]))
      (fun t ht => ne_of_gt (Real.log_pos (by linarith [ht.1])))
  have hi := intervalIntegral.integral_add_adjacent_intervals (hc 2 a le_rfl ha) (hc a b ha hab)
  have hid : li118 b - li118 a = ∫ t in a..b, f t := by
    change (∫ t in (2 : ℝ)..b, f t) - (∫ t in (2 : ℝ)..a, f t) = _
    linarith
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  rw [hid]
  have hm : (∫ t in a..b, f t) ≤ ∫ _t in a..b, (1 / Real.log a : ℝ) := by
    apply intervalIntegral.integral_mono_on hab (hc a b ha hab)
      (continuous_const.intervalIntegrable _ _)
    intro t ht
    dsimp [f]
    apply one_div_le_one_div_of_le hla
    exact Real.log_le_log (by linarith) ht.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  calc _ ≤ (b - a) * (1 / Real.log a) := hm
    _ = (b - a) / Real.log a := by ring

/-- LEAF: Cai 2002 page 602 to 603, the range of E: every e = p1 p2 in E has
e < N^{2/3}, so (N - N^θ)/e ≥ 2 once N is large. Class EASY. -/
theorem leaf118TwoH_endpoint :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ e ∈ caiE118Two N,
      0 < e ∧ 2 ≤ ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e := by
  -- e = p1 p2 < sqrt(p1 N) < N^{2/3}, and N - N^{19/20} ≥ 2 N^{2/3} for N ≥ 2^20.
  refine ⟨2 ^ 20, fun N hN e he => ?_⟩
  classical
  simp only [caiE118Two, Finset.mem_filter] at he
  rcases he with ⟨_, p1, _, p2, _, hp1, hp2, heq, _, hp1lt, _, hp2ub, _⟩
  have hp1pos : 0 < p1 := hp1.pos
  have hepos : 0 < e := by
    rw [heq]
    exact Nat.mul_pos hp1pos hp2.pos
  refine ⟨hepos, ?_⟩
  have hNnat : (1 : ℕ) ≤ N := le_trans (by norm_num : 1 ≤ 2 ^ 20) hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNnat
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp1R : (0 : ℝ) < p1 := by exact_mod_cast hp1pos
  have h2pow : (2 : ℝ) ^ (20 : ℝ) ≤ (N : ℝ) := by
    simp only [Real.rpow_ofNat]
    norm_cast
  rw [z2] at hp1lt
  have hp1_lt_third : (p1 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) :=
    lt_of_lt_of_le hp1lt
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 3.29 : ℝ) ≤ 1 / 3))
  have hmul : (p1 : ℝ) * (N : ℝ) < (N : ℝ) ^ (4 / 3 : ℝ) := by
    have hlt : (p1 : ℝ) * (N : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) :=
      mul_lt_mul_of_pos_right hp1_lt_third hNpos
    have hpow : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) = (N : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_add_one hNpos.ne']
      congr 1
      norm_num
    exact hlt.trans_eq hpow
  have hhalf : (p1 : ℝ) * (((N : ℝ) / p1) ^ (1 / 2 : ℝ)) =
      ((p1 : ℝ) * (N : ℝ)) ^ (1 / 2 : ℝ) := by
    have hnn : (0 : ℝ) ≤ (N : ℝ) / p1 := div_nonneg hNpos.le hp1R.le
    have hsq : ((p1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = p1 := by
      rw [← Real.rpow_mul hp1R.le, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    have hprod : ((p1 : ℝ) ^ (2 : ℝ)) * ((N : ℝ) / p1) = (p1 : ℝ) * (N : ℝ) := by
      rw [Real.rpow_two]
      field_simp [hp1R.ne']
    calc (p1 : ℝ) * (((N : ℝ) / p1) ^ (1 / 2 : ℝ))
        = ((p1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (((N : ℝ) / p1) ^ (1 / 2 : ℝ)) := by rw [hsq]
      _ = (((p1 : ℝ) ^ (2 : ℝ)) * ((N : ℝ) / p1)) ^ (1 / 2 : ℝ) := by
          rw [← Real.mul_rpow (Real.rpow_nonneg hp1R.le _) hnn]
      _ = ((p1 : ℝ) * (N : ℝ)) ^ (1 / 2 : ℝ) := by rw [hprod]
  have heN : (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) := by
    have hpow : ((N : ℝ) ^ (4 / 3 : ℝ)) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_mul hNpos.le]
      congr 1
      norm_num
    calc (e : ℝ) = (p1 : ℝ) * (p2 : ℝ) := by rw [heq, Nat.cast_mul]
      _ < (p1 : ℝ) * (((N : ℝ) / p1) ^ (1 / 2 : ℝ)) :=
          mul_lt_mul_of_pos_left hp2ub hp1R
      _ = ((p1 : ℝ) * (N : ℝ)) ^ (1 / 2 : ℝ) := hhalf
      _ < ((N : ℝ) ^ (4 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_lt_rpow (mul_nonneg hp1R.le hNpos.le) hmul (by norm_num)
      _ = (N : ℝ) ^ (2 / 3 : ℝ) := hpow
  have h32 : (32 : ℝ) ≤ ((2 : ℝ) ^ (20 : ℝ)) ^ (17 / 60 : ℝ) := by
    have h32eq : (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by
      simp only [Real.rpow_ofNat]
      norm_num
    rw [h32eq]
    exact le_of_le_of_eq
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (5 : ℝ) ≤ (20 : ℝ) * (17 / 60)))
      (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (20 : ℝ) (17 / 60))
  have h1760 : (32 : ℝ) ≤ (N : ℝ) ^ (17 / 60 : ℝ) :=
    le_trans h32 (Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h2pow (by norm_num))
  have h120eq : ((2 : ℝ) ^ (20 : ℝ)) ^ (1 / 20 : ℝ) = 2 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (20 : ℝ) * (1 / 20) = 1 by norm_num, Real.rpow_one]
  have h120 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := by
    rw [← h120eq]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h2pow (by norm_num)
  have hsplit : (N : ℝ) ^ (1 / 3 : ℝ) =
      (N : ℝ) ^ (17 / 60 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) := by
    rw [← Real.rpow_add hNpos, show (17 / 60 : ℝ) + 1 / 20 = 1 / 3 by norm_num]
  have h13 : (2 : ℝ) + (N : ℝ) ^ (17 / 60 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
    rw [hsplit]
    have hx : (2 : ℝ) ≤ (N : ℝ) ^ (17 / 60 : ℝ) := le_trans (by norm_num) h1760
    calc (2 : ℝ) + (N : ℝ) ^ (17 / 60 : ℝ)
        = (N : ℝ) ^ (17 / 60 : ℝ) + 2 := by ring
      _ ≤ (N : ℝ) ^ (17 / 60 : ℝ) + (N : ℝ) ^ (17 / 60 : ℝ) := add_le_add_right hx _
      _ = (2 : ℝ) * (N : ℝ) ^ (17 / 60 : ℝ) := by ring
      _ ≤ (N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (17 / 60 : ℝ) :=
          mul_le_mul_of_nonneg_right h120 (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ (17 / 60 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) := mul_comm _ _
  have hmain : (2 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) ≤
      (N : ℝ) - (N : ℝ) ^ (19 / 20 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right h13 (Real.rpow_nonneg hNpos.le (2 / 3))
    have hrhs : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) = N := by
      rw [← Real.rpow_add hNpos, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one]
    have hlhs : ((2 : ℝ) + (N : ℝ) ^ (17 / 60 : ℝ)) * (N : ℝ) ^ (2 / 3 : ℝ) =
        (2 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) + (N : ℝ) ^ (19 / 20 : ℝ) := by
      rw [add_mul, ← Real.rpow_add hNpos, show (17 / 60 : ℝ) + 2 / 3 = 19 / 20 by norm_num]
    rw [hlhs, hrhs] at hmul
    linarith
  have h2e : (2 : ℝ) * (e : ℝ) ≤ (N : ℝ) - (N : ℝ) ^ (19 / 20 : ℝ) := by
    have hlt : (2 : ℝ) * (e : ℝ) < (2 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) :=
      mul_lt_mul_of_pos_left heN (by norm_num)
    exact le_of_lt (lt_of_lt_of_le hlt hmain)
  have h95 : (0.95 : ℝ) = 19 / 20 := by norm_num
  rw [h95]
  exact (le_div_iff₀ (by exact_mod_cast hepos)).mpr h2e

end LeanLab.Cai2002
