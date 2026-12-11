/-
Split118SieveTwoHuxleyE: the HARD LEAFs leaf118TwoHB_outer and leaf118TwoHB_inner of
Split118SieveTwoHuxleyC.lean, Cai 2002, P0044, pages 603 to 604, display 4.13, both PROVED from one
general LEAF. ROUTE BURST S9 burst-20261210, KEEP GOING.
* leaf118TwoHB_mertens_riemann_unif, MEDIUM: Mertens' theorem as a Riemann sum, uniformly in a
  parameter: for F continuous on [a0, a1] × [b0, b1], 0 < b0 < b1 < 1, the sum over primes p in
  [N^b0, N^β') of F (a, log p / log N) / p is at most the integral of F(a, b)/b over [b0, β'] plus δ
  for large N, uniformly in a and β'.
* huxB_weight_cont, huxB_inner_weight_cont, huxB_half_window and huxB_b_integral, PROVED: the two
  weights of Cai page 604 are continuous, (N/p1)^(1/2) = N^((1 - a)/2), and the b integral of
  1/((1 - a - b) b) over [1/3.29, (1 - a)/2] is log (2.29 - 3.29 a)/(1 - a).
* leaf118TwoHB_outer_of_split and leaf118TwoHB_inner_of_split, PROVED from the LEAF: the exact
  statements of leaf118TwoHB_outer and leaf118TwoHB_inner.
No new definition. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split118SieveTwoHuxleyC

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Cai 2002 pages 603 to 604, display 4.13, the step from the prime sum in p2 to the integral
in b = log p2 / log N, in general form and uniformly in a parameter: for F continuous on
[a0, a1] × [b0, b1] with 0 < b0, b1 < 1, the sum over primes p in [N^b0, N^β') of
F (a, log p / log N) / p is at most the integral of F(a, b)/b over [b0, β'] plus δ, for large N
uniformly in a in [a0, a1] and β' in [b0, b1].
Class MEDIUM: mertens2_block of AlmostPrimes/Decomp1528b.lean on each cell of a fine partition of
[b0, b1], uniform continuity of F on the compact set, and an upper Riemann sum for F(a, b)/b. -/
theorem leaf118TwoHB_mertens_riemann_unif (F : ℝ × ℝ → ℝ) (a0 a1 b0 b1 : ℝ) (hb0 : 0 < b0)
    (hb01 : b0 < b1) (hb1 : b1 < 1) (hF : ContinuousOn F (Set.Icc a0 a1 ×ˢ Set.Icc b0 b1))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ a ∈ Set.Icc a0 a1, ∀ β' ∈ Set.Icc b0 b1,
      ∑ p ∈ (range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ b0 ≤ (p : ℝ) ∧
          (p : ℝ) < (N : ℝ) ^ β'),
        (1 / (p : ℝ)) * F (a, Real.log p / Real.log N) ≤ (∫ b in b0..β', F (a, b) / b) + δ := by
  sorry

/-- The weight log (2.29 - 3.29 a) / (1 - a) of Cai page 604 is continuous on [1/11, 1/3.29]:
there 2.29 - 3.29 a ≥ 1.29 and 1 - a > 0. PROVED. -/
theorem huxB_weight_cont :
    ContinuousOn (fun a : ℝ => Real.log (2.29 - 3.29 * a) / (1 - a))
      (Set.Icc (1 / 11) (1 / 3.29)) := by
  apply ContinuousOn.div
  · apply ContinuousOn.log (by fun_prop)
    intro a ha
    have : a ≤ 1 / 3.29 := ha.2
    have h : 3.29 * a ≤ 1 := by
      have := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 3.29)
      linarith [show (3.29 : ℝ) * (1 / 3.29) = 1 by norm_num]
    linarith
  · fun_prop
  · intro a ha
    have : a ≤ 1 / 3.29 := ha.2
    have : (1 / 3.29 : ℝ) < 1 := by norm_num
    linarith

/-- The exact statement of leaf118TwoHB_outer, PROVED from leaf118TwoHB_mertens_riemann_unif with
F(a', a) = log (2.29 - 3.29 a)/(1 - a), no dependence on a', b0 = 1/11, β' = b1 = 1/3.29, z1 N = N^(1/11), z2 N = N^(1/3.29),
and F(a)/a = log (2.29 - 3.29 a)/(a (1 - a)). -/
theorem leaf118TwoHB_outer_of_split (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ p1 ∈ (range (N + 1)).filter (fun p1 : ℕ => p1.Prime ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N),
        (1 / (p1 : ℝ)) * (Real.log (2.29 - 3.29 * (Real.log p1 / Real.log N)) /
          (1 - Real.log p1 / Real.log N)) ≤
      (∫ a in (1 / 11 : ℝ)..(1 / 3.29), Real.log (2.29 - 3.29 * a) / (a * (1 - a))) + δ := by
  obtain ⟨N0, h⟩ := leaf118TwoHB_mertens_riemann_unif
    (fun x : ℝ × ℝ => Real.log (2.29 - 3.29 * x.2) / (1 - x.2)) 0 0 (1 / 11) (1 / 3.29)
    (by norm_num) (by norm_num) (by norm_num)
    (huxB_weight_cont.comp continuousOn_snd (fun x hx => (Set.mem_prod.mp hx).2)) δ hδ
  refine ⟨N0, fun N hN => ?_⟩
  have hint : (∫ a in (1 / 11 : ℝ)..(1 / 3.29),
      (fun a : ℝ => Real.log (2.29 - 3.29 * a) / (1 - a)) a / a) =
      ∫ a in (1 / 11 : ℝ)..(1 / 3.29), Real.log (2.29 - 3.29 * a) / (a * (1 - a)) := by
    apply intervalIntegral.integral_congr
    intro a _
    simp only
    rw [div_div, mul_comm (1 - a) a]
  rw [← hint]
  exact h N hN 0 ⟨le_rfl, le_rfl⟩ (1 / 3.29) ⟨by norm_num, le_rfl⟩

/-- Check, not a new statement: same type as the LEAF of Split118SieveTwoHuxleyC.lean. -/
example : (type_of% @leaf118TwoHB_outer) = (type_of% @leaf118TwoHB_outer_of_split) := rfl

/-- Cai 2002 page 604, display 4.13, the b integral: for a in [1/11, 1/3.29], the integral
of 1/((1 - a - b) b) over b in [1/3.29, (1 - a)/2] is log (2.29 - 3.29 a)/(1 - a), from the
antiderivative (log b - log (1 - a - b))/(1 - a).
PROVED by integral_eq_sub_of_hasDerivAt. -/
theorem huxB_b_integral (a : ℝ) (ha : a ∈ Set.Icc (1 / 11 : ℝ) (1 / 3.29)) :
    (∫ b in (1 / 3.29 : ℝ)..((1 - a) / 2), 1 / (1 - a - b) / b) =
      Real.log (2.29 - 3.29 * a) / (1 - a) := by
  obtain ⟨ha1, ha2⟩ := ha
  have hc : (1 / 3.29 : ℝ) < 0.304 := by norm_num
  have hc' : (0.303 : ℝ) < 1 / 3.29 := by norm_num
  have hlo : (1 / 3.29 : ℝ) ≤ (1 - a) / 2 := by linarith
  have h1a : 0 < 1 - a := by linarith
  set Φ : ℝ → ℝ := fun b => (Real.log b - Real.log (1 - a - b)) / (1 - a) with hΦ
  have hderiv : ∀ x ∈ Set.uIcc (1 / 3.29 : ℝ) ((1 - a) / 2),
      HasDerivAt Φ (1 / (1 - a - x) / x) x := by
    intro x hx
    rw [Set.uIcc_of_le hlo] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < 1 - a - x := by linarith
    have d1 := Real.hasDerivAt_log hx0.ne'
    have d2 := ((hasDerivAt_id x).const_sub (1 - a)).log hy0.ne'
    have := (d1.sub d2).div_const (1 - a)
    convert this using 1
    · funext y; simp only [hΦ, Pi.sub_apply, id]
    · simp only [id]; field_simp; ring
  have hcont : ContinuousOn (fun x : ℝ => 1 / (1 - a - x) / x)
      (Set.uIcc (1 / 3.29 : ℝ) ((1 - a) / 2)) := by
    rw [Set.uIcc_of_le hlo]
    apply ContinuousOn.div (ContinuousOn.div continuousOn_const (by fun_prop) ?_)
      continuousOn_id
    · intro x hx; exact (show (0 : ℝ) < x by linarith [hx.1]).ne'
    · intro x hx; exact (show (0 : ℝ) < 1 - a - x by linarith [hx.2]).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  simp only [hΦ]
  have hm : 1 - a - (1 - a) / 2 = (1 - a) / 2 := by ring
  rw [hm, sub_self, zero_div, zero_sub]
  have hq : (0 : ℝ) < 1 - a - 1 / 3.29 := by linarith
  have hr : (2.29 - 3.29 * a) = (1 - a - 1 / 3.29) / (1 / 3.29) := by field_simp; ring
  rw [hr, Real.log_div hq.ne' (by norm_num)]
  ring

/-- For a prime p1 with a = log p1 / log N, (N / p1)^(1/2) = N^((1 - a)/2), N ≥ 2. PROVED. -/
theorem huxB_half_window (N p1 : ℕ) (hN : 2 ≤ N) (hp1 : 0 < p1) :
    ((N : ℝ) / p1) ^ (1 / 2 : ℝ) =
      (N : ℝ) ^ ((1 - Real.log p1 / Real.log N) / 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp0 : (0 : ℝ) < p1 := by exact_mod_cast hp1
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hpa : (N : ℝ) ^ (Real.log p1 / Real.log N) = p1 := by
    rw [Real.rpow_def_of_pos hN0, mul_div_cancel₀ _ hL.ne', Real.exp_log hp0]
  calc ((N : ℝ) / p1) ^ (1 / 2 : ℝ)
      = ((N : ℝ) ^ (1 - Real.log p1 / Real.log N)) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_sub hN0, Real.rpow_one, hpa]
    _ = (N : ℝ) ^ ((1 - Real.log p1 / Real.log N) / 2) := by
        rw [← Real.rpow_mul hN0.le]; ring_nf

/-- The weight 1/(1 - a - b) of Cai page 604 is continuous on [1/11, 1/3.29] × [1/3.29, 5/11],
where 1 - a - b ≥ 1 - 1/3.29 - 5/11 > 0. PROVED. -/
theorem huxB_inner_weight_cont :
    ContinuousOn (fun x : ℝ × ℝ => 1 / (1 - x.1 - x.2))
      (Set.Icc (1 / 11 : ℝ) (1 / 3.29) ×ˢ Set.Icc (1 / 3.29 : ℝ) (5 / 11)) := by
  apply ContinuousOn.div continuousOn_const (by fun_prop)
  intro x hx
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := hx
  have : (1 / 3.29 : ℝ) < 0.31 := by norm_num
  have : (5 / 11 : ℝ) < 0.46 := by norm_num
  linarith

/-- The exact statement of leaf118TwoHB_inner, PROVED from leaf118TwoHB_mertens_riemann_unif with
F(a, b) = 1/(1 - a - b) on [1/11, 1/3.29] × [1/3.29, 5/11] and β' = (1 - a)/2, the identity
log (N/(p1 p2)) = log N (1 - a - b), huxB_half_window and huxB_b_integral. -/
theorem leaf118TwoHB_inner_of_split (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ p1 : ℕ, p1.Prime → z1 N ≤ (p1 : ℝ) → (p1 : ℝ) < z2 N →
      ∑ p2 ∈ (range (N + 1)).filter (fun p2 : ℕ => p2.Prime ∧ z2 N ≤ (p2 : ℝ) ∧
          (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ)),
        1 / ((p2 : ℝ) * Real.log ((N : ℝ) / ((p1 : ℝ) * p2))) ≤
      (Real.log (2.29 - 3.29 * (Real.log p1 / Real.log N)) / (1 - Real.log p1 / Real.log N) + δ) /
        Real.log N := by
  obtain ⟨N0, h⟩ := leaf118TwoHB_mertens_riemann_unif (fun x : ℝ × ℝ => 1 / (1 - x.1 - x.2))
    (1 / 11) (1 / 3.29) (1 / 3.29) (5 / 11) (by norm_num) (by norm_num) (by norm_num)
    huxB_inner_weight_cont δ hδ
  refine ⟨max N0 2, fun N hN p1 hp1 hz1 hz2 => ?_⟩
  have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hp0 : (0 : ℝ) < p1 := by exact_mod_cast hp1.pos
  set a := Real.log p1 / Real.log N with ha
  have ha1 : 1 / 11 ≤ a := by
    have : Real.log ((N : ℝ) ^ (1 / 11 : ℝ)) ≤ Real.log p1 :=
      Real.log_le_log (by positivity) hz1
    rw [Real.log_rpow hNpos] at this
    rw [ha, le_div_iff₀ hL]; linarith
  have ha2 : a ≤ 1 / 3.29 := by
    have : Real.log p1 < Real.log ((N : ℝ) ^ (1 / 3.29 : ℝ)) :=
      Real.log_lt_log hp0 hz2
    rw [Real.log_rpow hNpos] at this
    rw [ha, div_le_iff₀ hL]; linarith
  have haI : a ∈ Set.Icc (1 / 11 : ℝ) (1 / 3.29) := ⟨ha1, ha2⟩
  have hβI : (1 - a) / 2 ∈ Set.Icc (1 / 3.29 : ℝ) (5 / 11) := by
    have : (1 / 3.29 : ℝ) < 0.31 := by norm_num
    constructor <;> linarith
  have hmain := h N hN0' a haI ((1 - a) / 2) hβI
  rw [huxB_b_integral a haI] at hmain
  rw [huxB_half_window N p1 hN2 hp1.pos]
  have hterm : ∀ p2 ∈ (range (N + 1)).filter (fun p2 : ℕ => p2.Prime ∧ z2 N ≤ (p2 : ℝ) ∧
      (p2 : ℝ) < (N : ℝ) ^ ((1 - a) / 2)),
      1 / ((p2 : ℝ) * Real.log ((N : ℝ) / ((p1 : ℝ) * p2))) =
        (1 / Real.log N) * ((1 / (p2 : ℝ)) *
          (fun x : ℝ × ℝ => 1 / (1 - x.1 - x.2)) (a, Real.log p2 / Real.log N)) := by
    intro p2 hp2
    have hp2pos : (0 : ℝ) < p2 := by exact_mod_cast (Finset.mem_filter.mp hp2).2.1.pos
    have hlog : Real.log ((N : ℝ) / ((p1 : ℝ) * p2)) =
        Real.log N * (1 - a - Real.log p2 / Real.log N) := by
      rw [Real.log_div hNpos.ne' (by positivity), Real.log_mul hp0.ne' hp2pos.ne', ha]
      field_simp
      ring
    rw [hlog]
    simp only
    rw [one_div, one_div, one_div, one_div, mul_inv, mul_inv]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  calc (1 / Real.log N) * ∑ p2 ∈ (range (N + 1)).filter (fun p2 : ℕ => p2.Prime ∧
        z2 N ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (N : ℝ) ^ ((1 - a) / 2)),
        (1 / (p2 : ℝ)) * (fun x : ℝ × ℝ => 1 / (1 - x.1 - x.2)) (a, Real.log p2 / Real.log N)
      ≤ (1 / Real.log N) * (Real.log (2.29 - 3.29 * a) / (1 - a) + δ) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by ring

/-- Check, not a new statement: same type as the LEAF of Split118SieveTwoHuxleyC.lean. -/
example : (type_of% @leaf118TwoHB_inner) = (type_of% @leaf118TwoHB_inner_of_split) := rfl

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.huxB_weight_cont
#print axioms LeanLab.Cai2002.leaf118TwoHB_outer_of_split
#print axioms LeanLab.Cai2002.huxB_half_window
#print axioms LeanLab.Cai2002.huxB_b_integral
#print axioms LeanLab.Cai2002.huxB_inner_weight_cont
#print axioms LeanLab.Cai2002.leaf118TwoHB_inner_of_split
