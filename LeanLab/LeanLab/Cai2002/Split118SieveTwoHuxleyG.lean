/-
Split118SieveTwoHuxleyG: the EASY LEAF leaf118TwoHF_cell of Split118SieveTwoHuxleyF.lean PROVED,
Mertens on cells, Cai 2002, P0044, page 604, display 4.13. ROUTE BURST S9 burst-20261210, KEEP GOING.
Proof from the lab's explicit Mertens second theorem mertens2_block of AlmostPrimes/Decomp1528b.lean.
A subagent wrote the proof; it was checked here. No new definition, no new LEAF.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split118SieveTwoHuxleyF
import LeanLab.AlmostPrimes.Decomp1528b

open Finset Real LeanLab.AlmostPrimes.Decomp1528b
noncomputable section
namespace LeanLab.Cai2002

/-- The exact statement of leaf118TwoHF_cell, Mertens on cells, PROVED from mertens2_block of
AlmostPrimes/Decomp1528b.lean with N0 = ⌈exp (20/(b0 η) + 20/b0 + 20)⌉: upper bound from the block
(N^u/2, N^v], lower bound from the block (N^u, N^v/2] when log (v/u) > η, errors at most
10/(u log N). -/
theorem huxF_cell (b0 b1 : ℝ) (hb0 : 0 < b0) (hb1 : b1 < 1) (η : ℝ) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ u v : ℝ, b0 ≤ u → u ≤ v → v ≤ b1 →
      |∑ p ∈ (range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ u ≤ (p : ℝ) ∧
          (p : ℝ) < (N : ℝ) ^ v), 1 / (p : ℝ) - Real.log (v / u)| ≤ η := by
  refine ⟨⌈exp (20 / (b0 * η) + 20 / b0 + 20)⌉₊, fun N hN u v hu huv hv => ?_⟩
  have hb0η : 0 < b0 * η := mul_pos hb0 hη
  have hc1 : 0 < 20 / (b0 * η) := by positivity
  have hc2 : 0 < 20 / b0 := by positivity
  have hNe : exp (20 / (b0 * η) + 20 / b0 + 20) ≤ (N:ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have hNpos : (0:ℝ) < N := lt_of_lt_of_le (exp_pos _) hNe
  have hLL0 : 20 / (b0 * η) + 20 / b0 + 20 ≤ log (N:ℝ) := by
    rw [← log_exp (20 / (b0 * η) + 20 / b0 + 20)]; exact log_le_log (exp_pos _) hNe
  set L := log (N:ℝ) with hLdef
  have h1 : 20 / (b0 * η) ≤ L := by linarith
  have h2 : 20 / b0 ≤ L := by linarith
  have hlL : 0 < L := by linarith
  have hbL : 20 ≤ b0 * L := by rw [div_le_iff₀ hb0] at h2; linarith
  have hbηL : 20 ≤ η * (b0 * L) := by rw [div_le_iff₀ hb0η] at h1; linarith
  have hu0 : 0 < u := lt_of_lt_of_le hb0 hu
  have hv0 : 0 < v := by linarith
  have hbuL : b0 * L ≤ u * L := mul_le_mul_of_nonneg_right hu hlL.le
  have huL : 20 ≤ u * L := le_trans hbL hbuL
  have hvL : u * L ≤ v * L := mul_le_mul_of_nonneg_right huv hlL.le
  have hηuL : 20 ≤ η * (u * L) := le_trans hbηL (mul_le_mul_of_nonneg_left hbuL hη.le)
  have hNu : (N:ℝ)^u = exp (u*L) := by rw [rpow_def_of_pos hNpos, mul_comm]
  have hNv : (N:ℝ)^v = exp (v*L) := by rw [rpow_def_of_pos hNpos, mul_comm]
  have hlog2 : log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have hlog2p : 0 < log 2 := log_pos (by norm_num)
  have hN1 : (1:ℝ) ≤ N := by
    have : (1:ℝ) ≤ exp (20 / (b0 * η) + 20 / b0 + 20) := one_le_exp (by positivity)
    linarith
  have hNvN : exp (v*L) ≤ N := by
    rw [← hNv]
    calc (N:ℝ)^v ≤ (N:ℝ)^(1:ℝ) := rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N := rpow_one _
  have hlogvu : log (v/u) = log v - log u := log_div hv0.ne' hu0.ne'
  have hexpu : 21 ≤ exp (u*L) := by have := add_one_le_exp (u*L); linarith
  have hexpuv : exp (u*L) ≤ exp (v*L) := exp_le_exp.2 hvL
  have h6 : 6 / (u*L) ≤ η := by rw [div_le_iff₀ (by positivity)]; linarith
  have h10 : 10 / (u*L) ≤ η := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [hNu, hNv]
  set S := ∑ p ∈ (range (N + 1)).filter (fun p : ℕ => p.Prime ∧ exp (u*L) ≤ (p : ℝ) ∧
          (p : ℝ) < exp (v*L)), 1 / (p : ℝ) with hS
  have hS0 : 0 ≤ S := sum_nonneg (fun p _ => by positivity)
  rw [abs_sub_le_iff]; constructor
  · -- upper bound
    have hy1 : (2:ℝ) ≤ exp (u*L) / 2 := by linarith
    have hyx1 : exp (u*L) / 2 ≤ exp (v*L) := by linarith
    have hsub : (range (N + 1)).filter (fun p : ℕ => p.Prime ∧ exp (u*L) ≤ (p : ℝ) ∧
          (p : ℝ) < exp (v*L)) ⊆ (Ioc ⌊exp (u*L) / 2⌋₊ ⌊exp (v*L)⌋₊).filter Nat.Prime := by
      intro p hp
      simp only [mem_filter, mem_range, mem_Ioc] at hp ⊢
      obtain ⟨_, hpp, hup, hpv⟩ := hp
      exact ⟨⟨(Nat.floor_lt (by positivity)).2 (by linarith), Nat.le_floor hpv.le⟩, hpp⟩
    have hT := sum_le_sum_of_subset_of_nonneg hsub
      (f := fun p : ℕ => 1 / (p:ℝ)) (fun p _ _ => by positivity)
    have hB := (abs_le.1 (mertens2_block hy1 hyx1)).2
    have hlx1 : log (exp (v*L)) = v*L := log_exp _
    have hly1 : log (exp (u*L) / 2) = u*L - log 2 := by
      rw [log_div (exp_pos _).ne' two_ne_zero, log_exp]
    rw [hlx1, hly1] at hB
    have hApos : 0 < u*L - log 2 := by linarith
    have hkey : log (v*L) - log (u*L - log 2) - log (v/u) ≤ log 2 / (u*L - log 2) := by
      rw [hlogvu, log_mul hv0.ne' hlL.ne']
      have := log_le_sub_one_of_pos (show 0 < u*L/(u*L - log 2) by positivity)
      rw [log_div (by positivity) hApos.ne', log_mul hu0.ne' hlL.ne'] at this
      have e : u*L/(u*L - log 2) - 1 = log 2 / (u*L - log 2) := by field_simp; ring
      linarith
    have h4 : 4 / (u*L - log 2) ≤ 8/(u*L) := by
      rw [div_le_div_iff₀ hApos (by positivity)]; linarith
    have h5 : log 2 / (u*L - log 2) ≤ 2/(u*L) := by
      rw [div_le_div_iff₀ hApos (by positivity)]
      have := mul_lt_mul_of_pos_left hlog2 (by linarith : 0 < u*L)
      linarith
    have e10 : 8/(u*L) + 2/(u*L) = 10/(u*L) := by ring
    have hT' : S ≤ ∑ p ∈ (Ioc ⌊exp (u*L) / 2⌋₊ ⌊exp (v*L)⌋₊).filter Nat.Prime, (1:ℝ) / p := hT
    linarith
  · -- lower bound
    by_cases hc : log (v/u) ≤ η
    · linarith
    push Not at hc
    have hvu : η * u < v - u := by
      have := log_le_sub_one_of_pos (show 0 < v/u by positivity)
      have h' : η < v/u - 1 := by linarith
      have : v/u - 1 = (v - u)/u := by field_simp
      rw [this, lt_div_iff₀ hu0] at h'
      linarith
    have hvuL : 20 ≤ (v - u) * L := by
      have : η * u * L ≤ (v - u) * L := mul_le_mul_of_nonneg_right hvu.le hlL.le
      nlinarith
    have hy2 : (2:ℝ) ≤ exp (u*L) := by linarith
    have hyx2 : exp (u*L) ≤ exp (v*L) / 2 := by
      have e : exp (v*L) = exp (u*L) * exp ((v-u)*L) := by rw [← exp_add]; ring_nf
      have : 21 ≤ exp ((v-u)*L) := by have := add_one_le_exp ((v-u)*L); linarith
      rw [e]; nlinarith [exp_pos (u*L)]
    have hsub : (Ioc ⌊exp (u*L)⌋₊ ⌊exp (v*L) / 2⌋₊).filter Nat.Prime ⊆
        (range (N + 1)).filter (fun p : ℕ => p.Prime ∧ exp (u*L) ≤ (p : ℝ) ∧
          (p : ℝ) < exp (v*L)) := by
      intro p hp
      simp only [mem_filter, mem_range, mem_Ioc] at hp ⊢
      obtain ⟨⟨hp1, hp2⟩, hpp⟩ := hp
      have hp1' := (Nat.floor_lt (by positivity)).1 hp1
      have hp2' := (Nat.le_floor_iff (by positivity)).1 hp2
      have hpN : (p:ℝ) ≤ N := by linarith [exp_pos (v*L)]
      have hpN' : p ≤ N := by exact_mod_cast hpN
      exact ⟨by omega, hpp, hp1'.le, by linarith [exp_pos (v*L)]⟩
    have hT := sum_le_sum_of_subset_of_nonneg hsub
      (f := fun p : ℕ => 1 / (p:ℝ)) (fun p _ _ => by positivity)
    have hB := (abs_le.1 (mertens2_block hy2 hyx2)).1
    have hlx2 : log (exp (v*L) / 2) = v*L - log 2 := by
      rw [log_div (exp_pos _).ne' two_ne_zero, log_exp]
    have hly2 : log (exp (u*L)) = u*L := log_exp _
    rw [hlx2, hly2] at hB
    have hBpos : 0 < v*L - log 2 := by linarith
    have hkey : -(log 2 / (v*L - log 2)) ≤ log (v*L - log 2) - log (u*L) - log (v/u) := by
      rw [hlogvu, log_mul hu0.ne' hlL.ne']
      have := log_le_sub_one_of_pos (show 0 < v*L/(v*L - log 2) by positivity)
      rw [log_div (by positivity) hBpos.ne', log_mul hv0.ne' hlL.ne'] at this
      have e : v*L/(v*L - log 2) - 1 = log 2 / (v*L - log 2) := by field_simp; ring
      linarith
    have h5 : log 2 / (v*L - log 2) ≤ 2/(u*L) := by
      rw [div_le_div_iff₀ hBpos (by positivity)]
      have := mul_lt_mul_of_pos_left hlog2 (by linarith : 0 < u*L)
      linarith
    have e6 : 2/(u*L) + 4/(u*L) = 6/(u*L) := by ring
    have hT' : ∑ p ∈ (Ioc ⌊exp (u*L)⌋₊ ⌊exp (v*L) / 2⌋₊).filter Nat.Prime, (1:ℝ) / p ≤ S := hT
    linarith

/-- Check, not a new statement: same type as the LEAF of Split118SieveTwoHuxleyF.lean. -/
example : (type_of% @leaf118TwoHF_cell) = (type_of% @huxF_cell) := rfl

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.huxF_cell
