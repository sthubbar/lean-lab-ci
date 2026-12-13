/-
Split118SieveTwoHuxleyD: the MEDIUM LEAF leaf118TwoHB_mertens_window of Split118SieveTwoHuxleyC.lean
PROVED, Cai 2002, P0044, page 604, display 4.13: the sum of 1/p over primes p in
[N^(1/11), N^(1/3.29)) is at most 2 for N ≥ exp 100. ROUTE BURST S9 burst-20261210, KEEP GOING.
Proof from the lab's explicit Mertens second theorem mertens2_block of
AlmostPrimes/Decomp1528b.lean with y = N^(1/11)/2 and x = N^(1/3.29): the sum is at most
log (log x / log y) + 4 / log y ≤ log 4 + 4/7.
No new definition, no new LEAF. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split118SieveTwoHuxleyC
import LeanLab.AlmostPrimes.Decomp1528b

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- The exact statement of leaf118TwoHB_mertens_window. PROVED from mertens2_block with
N0 = ⌈exp 100⌉. -/
theorem huxB_mertens_window :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ p1 ∈ (range (N + 1)).filter (fun p1 : ℕ => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N),
        1 / (p1 : ℝ) ≤ 2 := by
  refine ⟨⌈Real.exp 100⌉₊, fun N hN => ?_⟩
  have hNe : Real.exp 100 ≤ N := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hNe
  have hL : 100 ≤ Real.log N := by
    rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos _) hNe
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  set y : ℝ := (N : ℝ) ^ (1 / 11 : ℝ) / 2 with hy
  set x : ℝ := (N : ℝ) ^ (1 / 3.29 : ℝ) with hx
  have hlogy : Real.log y = Real.log N / 11 - Real.log 2 := by
    rw [hy, Real.log_div (by positivity) (by norm_num), Real.log_rpow hN0]; ring
  have hlogx : Real.log x = (100 / 329) * Real.log N := by
    rw [hx, Real.log_rpow hN0]; norm_num
  have hly7 : 7 ≤ Real.log y := by rw [hlogy]; linarith
  have hy2 : 2 ≤ y := by
    have : Real.log 2 ≤ Real.log y := by linarith
    have hypos : 0 < y := by positivity
    exact (Real.log_le_log_iff (by norm_num) hypos).mp this
  have hyx : y ≤ x := by
    have : Real.log y ≤ Real.log x := by rw [hlogy, hlogx]; linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp this
  have hblock := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block hy2 hyx
  have hsub : (range (N + 1)).filter (fun p1 : ℕ => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N) ⊆
      (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨_, hpr, hz1, hz2⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr⟩
    · have hyp : y < p := by
        have : (N : ℝ) ^ (1 / 11 : ℝ) ≤ p := hz1
        have hpos : 0 < (N : ℝ) ^ (1 / 11 : ℝ) := by positivity
        rw [hy]; linarith
      exact (Nat.floor_lt (by linarith)).mpr hyp
    · exact Nat.le_floor (le_of_lt hz2)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => by positivity : ∀ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, p ∉ _ → 0 ≤ (1 : ℝ) / p)
  have hup := le_of_abs_le hblock
  have hly : 0 < Real.log y := by linarith
  have hlx : 0 < Real.log x := by linarith [hyx, Real.log_le_log (by linarith) hyx]
  have hratio : Real.log (Real.log x) - Real.log (Real.log y) ≤ 2 * Real.log 2 := by
    rw [← Real.log_div hlx.ne' hly.ne']
    have h4 : Real.log x / Real.log y ≤ 4 := by
      rw [div_le_iff₀ hly, hlogx, hlogy]; linarith
    calc Real.log (Real.log x / Real.log y) ≤ Real.log 4 :=
          Real.log_le_log (by positivity) h4
      _ = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h4y : 4 / Real.log y ≤ 4 / 7 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hly7
  linarith

/-- Check, not a new statement: same type as the LEAF of Split118SieveTwoHuxleyC.lean. -/
example : (type_of% @leaf118TwoHB_mertens_window) = (type_of% @huxB_mertens_window) := rfl

end LeanLab.Cai2002
#print axioms LeanLab.Cai2002.huxB_mertens_window
