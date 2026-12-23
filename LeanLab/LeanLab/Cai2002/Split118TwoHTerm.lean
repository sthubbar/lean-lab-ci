/-
Cai 2002 (P0044), page 603 to 604, display 4.13: the termwise bound for e = p1 p2 in E,
N^θ / (e log ((N - N^θ)/e)) is at most N^θ / log N times 1/(p1 p2 (1 - a - b - η)) with
a = log p1 / log N and b = log p2 / log N. Burst-20261209, session S2, unit S2-01.
AI wrote the Lean code, Claude. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.Cai2002.LemmaSum

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Cai 2002 page 603 to 604, display 4.13, termwise reduction: for η in (0, 1/10] and
large N, each e = p1 p2 of the set E has N - N^0.95 ≥ N^(1-η), hence
log ((N - N^0.95)/e) ≥ log N (1 - a - b - η), and the term is bounded as stated, with the
denominator 1 - a - b - η positive because e < N^(2/3). Class EASY. -/
theorem twoH_term_le (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 10) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ p1 p2 : ℕ, p1.Prime → p2.Prime →
      z1 N ≤ (p1 : ℝ) → (p1 : ℝ) < z2 N → z2 N ≤ (p2 : ℝ) →
      (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ) →
      0 < 1 - Real.log p1 / Real.log N - Real.log p2 / Real.log N - η ∧
      (N : ℝ) ^ (0.95 : ℝ) /
          (((p1 * p2 : ℕ) : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / ((p1 * p2 : ℕ) : ℝ))) ≤
        ((N : ℝ) ^ (0.95 : ℝ) / Real.log N) *
          ((1 / (p1 : ℝ)) * (1 / (p2 : ℝ)) *
            (1 / (1 - Real.log p1 / Real.log N - Real.log p2 / Real.log N - η))) := by
  classical
  refine ⟨max (2 ^ 20) ⌈(2 : ℝ) ^ (1 / η)⌉₊, fun N hN p1 p2 hp1 hp2 h1a h1b h2a h2b => ?_⟩
  have hN20 : 2 ^ 20 ≤ N := le_trans (le_max_left _ _) hN
  have hNc : ⌈(2 : ℝ) ^ (1 / η)⌉₊ ≤ N := le_trans (le_max_right _ _) hN
  have hNη : (2 : ℝ) ^ (1 / η) ≤ (N : ℝ) := (Nat.ceil_le).mp hNc
  have hN1 : (1 : ℝ) ≤ N := by
    have : (1 : ℕ) ≤ N := le_trans (by norm_num : 1 ≤ 2 ^ 20) hN20
    exact_mod_cast this
  have hNpos : (0 : ℝ) < N := by linarith
  have hp1pos : (0 : ℝ) < p1 := by exact_mod_cast hp1.pos
  have hp2pos : (0 : ℝ) < p2 := by exact_mod_cast hp2.pos
  have h2pow : (2 : ℝ) ^ (20 : ℝ) ≤ (N : ℝ) := by
    simp only [Real.rpow_ofNat]
    norm_cast
  have hL : 0 < Real.log N := Real.log_pos (by
    have : (2 : ℝ) ^ (20 : ℝ) = 1048576 := by
      simp only [Real.rpow_ofNat]; norm_num
    linarith)
  -- range of e
  rw [z2] at h1b
  have hp1_lt_third : (p1 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) :=
    lt_of_lt_of_le h1b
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
    have hnn : (0 : ℝ) ≤ (N : ℝ) / p1 := div_nonneg hNpos.le hp1pos.le
    have hsq : ((p1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = p1 := by
      rw [← Real.rpow_mul hp1pos.le, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    have hprod : ((p1 : ℝ) ^ (2 : ℝ)) * ((N : ℝ) / p1) = (p1 : ℝ) * (N : ℝ) := by
      rw [Real.rpow_two]
      field_simp [hp1pos.ne']
    calc (p1 : ℝ) * (((N : ℝ) / p1) ^ (1 / 2 : ℝ))
        = ((p1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (((N : ℝ) / p1) ^ (1 / 2 : ℝ)) := by rw [hsq]
      _ = (((p1 : ℝ) ^ (2 : ℝ)) * ((N : ℝ) / p1)) ^ (1 / 2 : ℝ) := by
          rw [← Real.mul_rpow (Real.rpow_nonneg hp1pos.le _) hnn]
      _ = ((p1 : ℝ) * (N : ℝ)) ^ (1 / 2 : ℝ) := by rw [hprod]
  have heN : (p1 : ℝ) * (p2 : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) := by
    have hpow : ((N : ℝ) ^ (4 / 3 : ℝ)) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_mul hNpos.le]
      congr 1
      norm_num
    calc (p1 : ℝ) * (p2 : ℝ)
        < (p1 : ℝ) * (((N : ℝ) / p1) ^ (1 / 2 : ℝ)) := mul_lt_mul_of_pos_left h2b hp1pos
      _ = ((p1 : ℝ) * (N : ℝ)) ^ (1 / 2 : ℝ) := hhalf
      _ < ((N : ℝ) ^ (4 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_lt_rpow (mul_nonneg hp1pos.le hNpos.le) hmul (by norm_num)
      _ = (N : ℝ) ^ (2 / 3 : ℝ) := hpow
  have hlogp : Real.log ((p1 : ℝ) * (p2 : ℝ)) = Real.log p1 + Real.log p2 :=
    Real.log_mul hp1pos.ne' hp2pos.ne'
  have hloge : Real.log p1 + Real.log p2 < 2 / 3 * Real.log N := by
    rw [← hlogp]
    calc Real.log ((p1 : ℝ) * (p2 : ℝ))
        < Real.log ((N : ℝ) ^ (2 / 3 : ℝ)) :=
          Real.log_lt_log (mul_pos hp1pos hp2pos) heN
      _ = 2 / 3 * Real.log N := Real.log_rpow hNpos _
  -- positivity of the denominator
  have hcL : (1 - Real.log p1 / Real.log N - Real.log p2 / Real.log N - η) * Real.log N
      = Real.log N - Real.log p1 - Real.log p2 - η * Real.log N := by
    field_simp
  have hηL : 0 ≤ η * Real.log N := by positivity
  have hηL1 : η * Real.log N ≤ 1 / 10 * Real.log N :=
    mul_le_mul_of_nonneg_right hη1 hL.le
  have hcpos : 0 < 1 - Real.log p1 / Real.log N - Real.log p2 / Real.log N - η := by
    have : 0 < (1 - Real.log p1 / Real.log N - Real.log p2 / Real.log N - η) * Real.log N := by
      rw [hcL]; linarith
    exact pos_of_mul_pos_left this hL.le |> fun h => by
      by_contra hneg
      push_neg at hneg
      nlinarith
  refine ⟨hcpos, ?_⟩
  -- N - N^0.95 ≥ N/2
  have h005 : (2 : ℝ) ≤ (N : ℝ) ^ (0.05 : ℝ) := by
    have h120eq : ((2 : ℝ) ^ (20 : ℝ)) ^ (0.05 : ℝ) = 2 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (20 : ℝ) * 0.05 = 1 by norm_num, Real.rpow_one]
    rw [← h120eq]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h2pow (by norm_num)
  have hsplit : (N : ℝ) = (N : ℝ) ^ (0.95 : ℝ) * (N : ℝ) ^ (0.05 : ℝ) := by
    rw [← Real.rpow_add hNpos, show (0.95 : ℝ) + 0.05 = 1 by norm_num, Real.rpow_one]
  have hTnn : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) := Real.rpow_nonneg hNpos.le _
  have hT : 2 * (N : ℝ) ^ (0.95 : ℝ) ≤ (N : ℝ) := by
    calc 2 * (N : ℝ) ^ (0.95 : ℝ) ≤ (N : ℝ) ^ (0.95 : ℝ) * (N : ℝ) ^ (0.05 : ℝ) := by
          nlinarith
      _ = N := hsplit.symm
  have hTpos : 0 < (N : ℝ) ^ (0.95 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hhalfN : (N : ℝ) / 2 ≤ (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) := by linarith
  -- log 2 ≤ η log N
  have hlog2 : Real.log 2 ≤ η * Real.log N := by
    have h1 : Real.log ((2 : ℝ) ^ (1 / η)) ≤ Real.log N :=
      Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hNη
    rw [Real.log_rpow (by norm_num)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hη.le
    have h3 : η * (1 / η * Real.log 2) = Real.log 2 := by field_simp
    linarith
  have hepos : 0 < (p1 : ℝ) * (p2 : ℝ) := mul_pos hp1pos hp2pos
  have hlogterm : (1 - Real.log p1 / Real.log N - Real.log p2 / Real.log N - η) * Real.log N ≤
      Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / ((p1 : ℝ) * (p2 : ℝ))) := by
    rw [hcL]
    have hpos1 : 0 < (N : ℝ) / 2 / ((p1 : ℝ) * (p2 : ℝ)) := by positivity
    have hle : (N : ℝ) / 2 / ((p1 : ℝ) * (p2 : ℝ)) ≤
        ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / ((p1 : ℝ) * (p2 : ℝ)) :=
      div_le_div_of_nonneg_right hhalfN hepos.le
    have h1 := Real.log_le_log hpos1 hle
    have h2 : Real.log ((N : ℝ) / 2 / ((p1 : ℝ) * (p2 : ℝ))) =
        Real.log N - Real.log 2 - (Real.log p1 + Real.log p2) := by
      rw [Real.log_div (by positivity) hepos.ne', Real.log_div hNpos.ne' (by norm_num), hlogp]
    linarith
  have hDpos : 0 < (1 - Real.log p1 / Real.log N - Real.log p2 / Real.log N - η) * Real.log N :=
    mul_pos hcpos hL
  push_cast
  have hrhs : (N : ℝ) ^ (0.95 : ℝ) / Real.log N *
      (1 / (p1 : ℝ) * (1 / (p2 : ℝ)) *
        (1 / (1 - Real.log p1 / Real.log N - Real.log p2 / Real.log N - η))) =
      (N : ℝ) ^ (0.95 : ℝ) /
        ((p1 : ℝ) * (p2 : ℝ) *
          ((1 - Real.log p1 / Real.log N - Real.log p2 / Real.log N - η) * Real.log N)) := by
    field_simp
  rw [hrhs]
  apply div_le_div_of_nonneg_left hTpos.le (mul_pos hepos hDpos)
  exact mul_le_mul_of_nonneg_left hlogterm hepos.le

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.twoH_term_le
