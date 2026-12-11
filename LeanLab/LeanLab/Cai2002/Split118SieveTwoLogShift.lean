/-
Proof of the EASY LEAF `leaf118TwoPNT_log_shift`, Split118SieveTwoPNT.lean, P0044, Cai 2002
page 604, display 4.13: replacing log((N - N^theta)/e) by log(N/e) costs a factor 1 + delta'
for N large. ROUTE BURST burst-20261210, session S3, KEEP GOING on target Cai2002, part p4 of
claude/Cai2002-S3-b1210-ps.

* PROVED `cai413s_ratio_small`: N^0.95 / N tends to 0.
* PROVED `leaf118TwoPNT_log_shift_proved`, and `leaf118TwoPNT_log_shift_leaf_proved` with the
  exact type of the LEAF: log(N/e) = log((N - N^theta)/e) + log(N/(N - N^theta)), the second
  term at most 2 N^theta / N, and log((N - N^theta)/e) >= log 2 by `leaf118TwoH_endpoint`.

The proof was written by a workflow subagent and checked by the Lean kernel here. After this
branch `leaf118TwoH_prime_sum` rests on the cited HARD LEAF `leaf118TwoPNT_mertens_double`
only. No new definition. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118SieveTwoPNT

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- Eventually N^0.95 / N is at most any positive c. -/
theorem cai413s_ratio_small (c : ℝ) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N : ℝ) ^ (0.95 : ℝ) / N ≤ c := by
  have ht : Filter.Tendsto (fun x : ℝ => x ^ (-(0.05 : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have ht2 := ht.comp tendsto_natCast_atTop_atTop
  have hev := (ht2.eventually (gt_mem_nhds hc)).and (Filter.eventually_ge_atTop 1)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hev
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN0 N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have heq : (N : ℝ) ^ (0.95 : ℝ) / N = (N : ℝ) ^ (-(0.05 : ℝ)) := by
    rw [div_eq_iff hNpos.ne', ← Real.rpow_add_one hNpos.ne']
    norm_num
  rw [heq]
  exact (le_of_lt h1)

/-- Proof of leaf118TwoPNT_log_shift. -/
theorem leaf118TwoPNT_log_shift_proved (δ' : ℝ) (hδ' : 0 < δ') :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) ≤
        (1 + δ') * ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log ((N : ℝ) / e)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N1, h1⟩ := leaf118TwoH_endpoint
  obtain ⟨N2, h2⟩ := cai413s_ratio_small (min (1 / 2) (δ' * Real.log 2 / 2))
    (lt_min (by norm_num) (by positivity))
  refine ⟨max (max N1 N2) 1, fun N hN => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set M : ℝ := (N : ℝ) ^ (0.95 : ℝ) with hM
  have hM0 : 0 ≤ M := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hu := h2 N hN2
  try rw [← hM] at hu
  have hu1 : M / N ≤ 1 / 2 := le_trans hu (min_le_left _ _)
  have hu2 : M / N ≤ δ' * Real.log 2 / 2 := le_trans hu (min_le_right _ _)
  have hMN : M ≤ N / 2 := by
    rw [div_le_iff₀ hNpos] at hu1; linarith
  have hNM : 0 < (N : ℝ) - M := by linarith
  -- the key: log(N/(N-M)) ≤ δ' log 2
  have hkey : Real.log ((N : ℝ) / (N - M)) ≤ δ' * Real.log 2 := by
    have hx := Real.log_le_sub_one_of_pos (div_pos hNpos hNM)
    have hq : (N : ℝ) / (N - M) - 1 = M / (N - M) := by
      field_simp; ring
    have hq2 : M / (N - M) ≤ 2 * (M / N) := by
      rw [div_le_iff₀ hNM]
      have : 2 * (M / N) * (N - M) = 2 * M - 2 * M * (M / N) := by
        field_simp
      rw [this]
      have : M * (M / N) ≤ M * (1 / 2) := mul_le_mul_of_nonneg_left hu1 hM0
      nlinarith
    linarith
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  obtain ⟨hep, h2e⟩ := h1 N hN1 e he
  try rw [← hM] at h2e
  have heR : (0 : ℝ) < e := by exact_mod_cast hep
  have hb : Real.log 2 ≤ Real.log ((N - M) / e) := Real.log_le_log (by norm_num) h2e
  have hbpos : 0 < Real.log ((N - M) / e) := lt_of_lt_of_le hl2 hb
  have hdiff : Real.log ((N : ℝ) / e) = Real.log ((N - M) / e) + Real.log ((N : ℝ) / (N - M)) := by
    rw [← Real.log_mul (div_pos hNM heR).ne' (div_pos hNpos hNM).ne']
    congr 1
    field_simp
  have hapos : 0 < Real.log ((N : ℝ) / e) := by
    rw [hdiff]
    have : 0 ≤ Real.log ((N : ℝ) / (N - M)) :=
      Real.log_nonneg (by rw [le_div_iff₀ hNM]; linarith)
    linarith
  have hab : Real.log ((N : ℝ) / e) ≤ (1 + δ') * Real.log ((N - M) / e) := by
    rw [hdiff]
    nlinarith
  rw [mul_div_assoc']
  rw [div_le_div_iff₀ (mul_pos heR hbpos) (mul_pos heR hapos)]
  have := mul_le_mul_of_nonneg_left hab (mul_nonneg hM0 heR.le)
  nlinarith

/-- `leaf118TwoPNT_log_shift` of Split118SieveTwoPNT.lean, exact type. -/
theorem leaf118TwoPNT_log_shift_leaf_proved : type_of% @leaf118TwoPNT_log_shift :=
  leaf118TwoPNT_log_shift_proved

#print axioms cai413s_ratio_small
#print axioms leaf118TwoPNT_log_shift_leaf_proved

end LeanLab.Cai2002
