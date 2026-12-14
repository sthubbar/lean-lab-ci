/-
Split118SieveTwoHuxleyC: the HARD LEAF leaf118TwoHB_pair_sum of Split118SieveTwoHuxleyB.lean split
along Cai 2002, P0044, pages 603 to 604, display 4.13. ROUTE BURST S9 burst-20261210, KEEP GOING.
The paper writes e = p1 p2 with N^(1/11) ≤ p1 < N^(1/3.29) ≤ p2 < (N / p1)^(1/2) and evaluates the
double prime sum one prime at a time.
* huxB_pair_nonneg and huxB_sum_le_pairs, PROVED: the sum over E is at most the double sum over
  the pairs, coprimality dropped.
* leaf118TwoHB_inner, HARD: the sum in p2, uniformly in p1, against the b integral.
* leaf118TwoHB_outer, HARD: the weighted sum in p1 against the a integral.
* leaf118TwoHB_mertens_window, PROVED: Mertens' theorem, the sum of 1/p1 on the window is at most 2,
  from AlmostPrimes/Decomp1528b.mertens2_block on the block [y, x] with y = N^(1/11)/2, x = N^(1/3.29).
* leaf118TwoHB_pair_sum_of_split, PROVED from them: the exact statement of leaf118TwoHB_pair_sum.
No new definition. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split118SieveTwoHuxleyB
import LeanLab.AlmostPrimes.Decomp1528b

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Cai 2002 pages 603 to 604, display 4.13, the inner prime number theorem step in p2:
uniformly for primes p1 in [N^(1/11), N^(1/3.29)), with a = log p1 / log N, the sum over primes
p2 in [N^(1/3.29), (N / p1)^(1/2)) of 1 / (p2 log (N / (p1 p2))) is at most
(log (2.29 - 3.29 a) / (1 - a) + δ) / log N for large N: the b integral of 1/(b (1 - a - b))
over [1/3.29, (1 - a)/2] in b = log p2 / log N.
Class HARD: Mertens' theorem or the prime number theorem with partial summation, uniform in p1. -/
theorem leaf118TwoHB_inner (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ p1 : ℕ, p1.Prime → z1 N ≤ (p1 : ℝ) → (p1 : ℝ) < z2 N →
      ∑ p2 ∈ (range (N + 1)).filter (fun p2 : ℕ => p2.Prime ∧ z2 N ≤ (p2 : ℝ) ∧
          (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ)),
        1 / ((p2 : ℝ) * Real.log ((N : ℝ) / ((p1 : ℝ) * p2))) ≤
      (Real.log (2.29 - 3.29 * (Real.log p1 / Real.log N)) / (1 - Real.log p1 / Real.log N) + δ) /
        Real.log N := by
  sorry

/-- LEAF: Cai 2002 page 604, display 4.13, the outer prime number theorem step in p1: the sum
over primes p1 in [N^(1/11), N^(1/3.29)) of (1/p1) log (2.29 - 3.29 a) / (1 - a),
a = log p1 / log N, tends to the integral over a in [1/11, 1/3.29] of
log (2.29 - 3.29 a) / (a (1 - a)).
Class HARD: Mertens' theorem with a Riemann-Stieltjes comparison for a continuous weight. -/
theorem leaf118TwoHB_outer (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ p1 ∈ (range (N + 1)).filter (fun p1 : ℕ => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N),
        (1 / (p1 : ℝ)) * (Real.log (2.29 - 3.29 * (Real.log p1 / Real.log N)) /
          (1 - Real.log p1 / Real.log N)) ≤
      (∫ a in (1 / 11 : ℝ)..(1 / 3.29), Real.log (2.29 - 3.29 * a) / (a * (1 - a))) + δ := by
  sorry

/-- Cai 2002 page 604, Mertens' theorem on the window of p1: the sum of 1/p1 over primes
p1 in [N^(1/11), N^(1/3.29)) tends to log (11 / 3.29); here only a bound 2 is used, for large N.
PROVED from Decomp1528b.mertens2_block: the window [N^(1/11), N^(1/3.29)) sits inside the block
(Ioc floor y, floor x] with y = N^(1/11)/2 and x = N^(1/3.29), log x / log y at most 4, and
log (log x) - log (log y) at most 2 log 2, so the sum is at most log (log x / log y) + 4 / log y
at most 2 log 2 + 4 / 7 below 2. -/
theorem leaf118TwoHB_mertens_window :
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

/-- A pair p1 < N^(1/3.29) ≤ p2 < (N/p1)^(1/2) with p1 ≤ N has 0 < p1 p2 < N, so
1 / (p1 p2 log (N / (p1 p2))) ≥ 0. PROVED. -/
theorem huxB_pair_nonneg (N p1 p2 : ℕ) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp1N : p1 ≤ N)
    (hp2N : (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ)) :
    0 ≤ 1 / (((p1 * p2 : ℕ) : ℝ) * Real.log ((N : ℝ) / ((p1 * p2 : ℕ) : ℝ))) := by
  have hp1pos : (0 : ℝ) < p1 := by exact_mod_cast hp1.pos
  have hp2pos : (0 : ℝ) < p2 := by exact_mod_cast hp2.pos
  have hN : (0 : ℝ) < N := lt_of_lt_of_le hp1pos (by exact_mod_cast hp1N)
  have h0 : 0 ≤ (N : ℝ) / p1 := by positivity
  have hsq : (p2 : ℝ) ^ 2 < (N : ℝ) / p1 := by
    have hsqrt : (((N : ℝ) / p1) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ) / p1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
    calc (p2 : ℝ) ^ 2 < (((N : ℝ) / p1) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_lt_pow_left₀ hp2N hp2pos.le (by norm_num)
      _ = (N : ℝ) / p1 := hsqrt
  have he2 : ((p1 : ℝ) * p2) ^ 2 < (N : ℝ) ^ 2 := by
    have : ((p1 : ℝ) * p2) ^ 2 = (p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2 := by ring
    rw [this]
    calc (p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2 < (p1 : ℝ) ^ 2 * ((N : ℝ) / p1) :=
          mul_lt_mul_of_pos_left hsq (by positivity)
      _ = (p1 : ℝ) * N := by field_simp
      _ ≤ (N : ℝ) * N := mul_le_mul_of_nonneg_right (by exact_mod_cast hp1N) hN.le
      _ = (N : ℝ) ^ 2 := by ring
  have hle : (p1 : ℝ) * p2 ≤ N := le_of_lt (lt_of_pow_lt_pow_left₀ 2 hN.le he2)
  push_cast
  apply div_nonneg zero_le_one
  apply mul_nonneg (by positivity)
  apply Real.log_nonneg
  rw [le_div_iff₀ (by positivity), one_mul]
  exact hle

/-- The sum over E is at most the double sum over the pairs (p1, p2) of page 603: E is contained
in the image of the pairs under multiplication, the coprimality condition is dropped, and every
term is nonnegative. PROVED. -/
theorem huxB_sum_le_pairs (N : ℕ) :
    ∑ e ∈ caiE118Two N, 1 / ((e : ℝ) * Real.log ((N : ℝ) / e)) ≤
      ∑ p1 ∈ (range (N + 1)).filter (fun p1 : ℕ => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N),
        ∑ p2 ∈ (range (N + 1)).filter (fun p2 : ℕ => p2.Prime ∧ z2 N ≤ (p2 : ℝ) ∧
            (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ)),
          1 / (((p1 * p2 : ℕ) : ℝ) * Real.log ((N : ℝ) / ((p1 * p2 : ℕ) : ℝ))) := by
  set P1 := (range (N + 1)).filter (fun p1 : ℕ => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N)
  set P2 : ℕ → Finset ℕ := fun p1 => (range (N + 1)).filter (fun p2 : ℕ => p2.Prime ∧
    z2 N ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ))
  set f : ℕ → ℝ := fun e => 1 / ((e : ℝ) * Real.log ((N : ℝ) / e))
  have hsub : caiE118Two N ⊆ (P1.sigma P2).image (fun x => x.1 * x.2) := by
    intro e he
    unfold caiE118Two at he
    rw [Finset.mem_filter] at he
    obtain ⟨_, p1, hp1r, p2, hp2r, hp1, hp2, rfl, hz1, hz12, hz2, hp2N, _⟩ := he
    rw [Finset.mem_range] at hp1r hp2r
    rw [Finset.mem_image]
    refine ⟨⟨p1, p2⟩, ?_, rfl⟩
    rw [Finset.mem_sigma]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp1r, hp1, hz1, hz12⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp2r, hp2, hz2, hp2N⟩⟩
  have hnn : ∀ x ∈ P1.sigma P2, 0 ≤ f (x.1 * x.2) := by
    intro x hx
    rw [Finset.mem_sigma] at hx
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨hr1, hp1, _, _⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, hp2, _, hp2N⟩ := Finset.mem_filter.mp h2
    exact huxB_pair_nonneg N x.1 x.2 hp1 hp2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr1)) hp2N
  have hnn' : ∀ e ∈ (P1.sigma P2).image (fun x => x.1 * x.2), 0 ≤ f e := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    exact hnn x hx
  calc ∑ e ∈ caiE118Two N, f e ≤ ∑ e ∈ (P1.sigma P2).image (fun x => x.1 * x.2), f e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e he _ => hnn' e he)
    _ ≤ ∑ x ∈ P1.sigma P2, f (x.1 * x.2) :=
        Finset.sum_image_le_of_nonneg hnn'
    _ = ∑ p1 ∈ P1, ∑ p2 ∈ P2 p1, f (p1 * p2) := Finset.sum_sigma _ _ _

/-- The exact statement of leaf118TwoHB_pair_sum of Split118SieveTwoHuxleyB.lean, PROVED from the
three LEAFs above: the sum over E is at most the double sum over (p1, p2), the inner sum in p2 is
leaf118TwoHB_inner at δ/4, and the outer sums in p1 are leaf118TwoHB_outer at δ/2 and
leaf118TwoHB_mertens_window. -/
theorem leaf118TwoHB_pair_sum_of_split (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ e ∈ caiE118Two N, 1 / ((e : ℝ) * Real.log ((N : ℝ) / e)) ≤
        ((∫ a in (1 / 11 : ℝ)..(1 / 3.29), Real.log (2.29 - 3.29 * a) / (a * (1 - a))) + δ) /
          Real.log N := by
  obtain ⟨N1, h1⟩ := leaf118TwoHB_inner (δ / 4) (by positivity)
  obtain ⟨N2, h2⟩ := leaf118TwoHB_outer (δ / 2) (by positivity)
  obtain ⟨N3, h3⟩ := leaf118TwoHB_mertens_window
  refine ⟨max (max N1 N2) (max N3 1), fun N hN => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N3 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNone : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hNone)
  set J := ∫ a in (1 / 11 : ℝ)..(1 / 3.29), Real.log (2.29 - 3.29 * a) / (a * (1 - a))
  set P1 := (range (N + 1)).filter (fun p1 : ℕ => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N)
  set G : ℕ → ℝ := fun p1 => Real.log (2.29 - 3.29 * (Real.log p1 / Real.log N)) /
    (1 - Real.log p1 / Real.log N)
  have hstep : ∀ p1 ∈ P1,
      ∑ p2 ∈ (range (N + 1)).filter (fun p2 : ℕ => p2.Prime ∧ z2 N ≤ (p2 : ℝ) ∧
          (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ)),
        1 / (((p1 * p2 : ℕ) : ℝ) * Real.log ((N : ℝ) / ((p1 * p2 : ℕ) : ℝ))) ≤
      (1 / (p1 : ℝ)) * G p1 / Real.log N + (δ / 4) * (1 / (p1 : ℝ)) / Real.log N := by
    intro p1 hp1
    obtain ⟨_, hpr, hz1, hz2⟩ := Finset.mem_filter.mp hp1
    have hp1pos : (0 : ℝ) < p1 := by exact_mod_cast hpr.pos
    have heq : ∀ p2 : ℕ, 1 / (((p1 * p2 : ℕ) : ℝ) * Real.log ((N : ℝ) / ((p1 * p2 : ℕ) : ℝ))) =
        (1 / (p1 : ℝ)) * (1 / ((p2 : ℝ) * Real.log ((N : ℝ) / ((p1 : ℝ) * p2)))) := by
      intro p2
      push_cast
      rw [one_div, one_div, one_div, mul_assoc, mul_inv]
    rw [Finset.sum_congr rfl (fun p2 _ => heq p2), ← Finset.mul_sum]
    have hin := h1 N hN1 p1 hpr hz1 hz2
    have := mul_le_mul_of_nonneg_left hin (one_div_nonneg.mpr hp1pos.le)
    calc _ ≤ _ := this
      _ = _ := by simp only [G]; ring
  have hm := h3 N hN3
  have ho := h2 N hN2
  calc ∑ e ∈ caiE118Two N, 1 / ((e : ℝ) * Real.log ((N : ℝ) / e))
      ≤ _ := huxB_sum_le_pairs N
    _ ≤ ∑ p1 ∈ P1, ((1 / (p1 : ℝ)) * G p1 / Real.log N +
          (δ / 4) * (1 / (p1 : ℝ)) / Real.log N) := Finset.sum_le_sum hstep
    _ = ((∑ p1 ∈ P1, (1 / (p1 : ℝ)) * G p1) +
          (δ / 4) * ∑ p1 ∈ P1, 1 / (p1 : ℝ)) / Real.log N := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum,
          add_div]
    _ ≤ (J + δ) / Real.log N := by
        apply div_le_div_of_nonneg_right _ hlogN
        have : (δ / 4) * ∑ p1 ∈ P1, 1 / (p1 : ℝ) ≤ (δ / 4) * 2 :=
          mul_le_mul_of_nonneg_left hm (by positivity)
        have ho' : ∑ p1 ∈ P1, (1 / (p1 : ℝ)) * G p1 ≤ J + δ / 2 := ho
        linarith

/-- Check, not a new statement: same type as the LEAF of Split118SieveTwoHuxleyB.lean. -/
example : (type_of% @leaf118TwoHB_pair_sum) = (type_of% @leaf118TwoHB_pair_sum_of_split) := rfl

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.huxB_pair_nonneg
#print axioms LeanLab.Cai2002.leaf118TwoHB_mertens_window
#print axioms LeanLab.Cai2002.huxB_sum_le_pairs
#print axioms LeanLab.Cai2002.leaf118TwoHB_pair_sum_of_split
