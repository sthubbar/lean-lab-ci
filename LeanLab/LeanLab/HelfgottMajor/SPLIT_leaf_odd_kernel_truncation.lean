import LeanLab.HelfgottMajor.SPLIT_leaf_odd_case
import LeanLab.HelfgottMajor.SPLIT_S2G5OddSharpPeriod_822

/-!
Split of `leaf_odd_kernel_truncation`, the kernel step of the odd branch of the explicit
Polya-Vinogradov inequality, see the header of `SPLIT_leaf_odd_case.lean` and P0014, the explicit
Polya-Vinogradov input of the major arc chapter of Helfgott's ternary Goldbach book.

The parent asks, for every cutoff `H >= 1` at once, that each partial sum of an odd primitive
character modulo `q >= 8` be at most `f(H) = sqrt q / pi * (sum_{h <= H} 1/h) + (2/5) q log q / H`.
Being uniform in `H`, that is the same as a bound by the minimum of `f` over `H`, and the minimum
sits at `H` of size `(2/5) pi sqrt q log q`, where `f` is at least
`sqrt q / pi * (1/2 log q + log log q + 17/10)`. The split is therefore:

* `leaf_odd_sharp_bound_large`: the cutoff free sharp odd bound
  `||S(n)|| <= sqrt q / pi * (1/2 log q + log log q + 17/10)` for `q > 1200`, which is the range of
  the sharpened explicit odd Polya-Vinogradov bounds, Pomerance 2011 route with the refinements of
  Frolenkov and Soundararajan 2013 and Bordignon and Kerr, whose leading constants are at or below
  `1/(2 pi)`;
* `leaf_odd_sharp_bound_small`: the same bound on the finite range `8 <= q <= 1200`, a finite
  computation over the odd primitive characters of those moduli;
* `odd_kernel_cutoff_optimization`, proved here: for every `H >= 1`, the cutoff free bound is at
  most `f(H)`, from `sum_{h <= H} 1/h >= log H + 1/2`, which is `gamma > 1/2`, and
  `log H + c / H >= log c + 1`.

Numerical check, S95, numpy: over all odd characters of prime modulus `11 <= p < 4000`,
the ratio of the largest partial sum to the cutoff free bound is at most `0.754`, reached at `p = 11`.
-/

namespace LeanLab.HelfgottMajor.PolyaVinogradov123
open Real

/- Auxiliary periodicity lemmas, restated here as `private` helpers: the module that records them
(`HelfgottMajor/S2G5OddSharpPeriod.lean`) imports this file, so they cannot be imported back. -/

/-- A function on `ZMod q` summed over `q` consecutive naturals is its full sum. -/
private lemma kernel_sum_consecutive {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range q, f ((n + i : ℕ) : ZMod q) = ∑ a : ZMod q, f a := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => f ((n + i : ℕ) : ZMod q))]
  apply Fintype.sum_bijective (fun i : Fin q => ((n + (i : ℕ) : ℕ) : ZMod q))
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [ZMod.card]⟩
    intro i j hij
    simp only at hij
    rw [ZMod.natCast_eq_natCast_iff'] at hij
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    have h1 : Nat.ModEq q (n + (i : ℕ)) (n + (j : ℕ)) := hij
    have h2 : Nat.ModEq q (i : ℕ) (j : ℕ) := Nat.ModEq.add_left_cancel' n h1
    have h3 : (i : ℕ) % q = (j : ℕ) % q := h2
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h3
  · intro i; rfl

/-- Periodicity of the partial sums of a nontrivial character: `S(n + q) = S(n)`. -/
private lemma kernel_partial_sum_add_period {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (h : χ ≠ 1) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 (n + q), χ (m : ZMod q) = ∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q) := by
  have hI : ∀ N : ℕ, ∑ m ∈ Finset.Icc 1 N, χ (m : ZMod q) =
      ∑ k ∈ Finset.range N, χ ((1 + k : ℕ) : ZMod q) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ, Nat.add_comm 1 N]
  rw [hI, hI, Finset.sum_range_add]
  have hb := kernel_sum_consecutive (fun a => χ a) (1 + n)
  have hz : ∑ k ∈ Finset.range q, χ ((1 + (n + k) : ℕ) : ZMod q) = 0 := by
    rw [← MulChar.sum_eq_zero_of_ne_one h, ← hb]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Nat.add_assoc]
  rw [hz, add_zero]

/-- Reduction to one period: `S(n) = S(n % q)` for a nontrivial character. -/
private lemma kernel_partial_sum_mod {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (h : χ ≠ 1) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q) = ∑ m ∈ Finset.Icc 1 (n % q), χ (m : ZMod q) := by
  have key : ∀ r k : ℕ, ∑ m ∈ Finset.Icc 1 (r + q * k), χ (m : ZMod q) =
      ∑ m ∈ Finset.Icc 1 r, χ (m : ZMod q) := by
    intro r k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, kernel_partial_sum_add_period χ h, ih]
  conv_lhs => rw [← Nat.mod_add_div n q]
  exact key _ _

/-- An odd character is nontrivial. -/
private lemma kernel_ne_one_of_odd {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (h_odd : χ (-1) ≠ 1) : χ ≠ 1 := by
  intro h; apply h_odd; rw [h]; exact MulChar.one_apply isUnit_one.neg

/-- LEAF: sharpened explicit odd Polya-Vinogradov, large moduli. For an odd primitive character
modulo `q > 1200`, every partial sum is at most `sqrt q / pi * (1/2 log q + log log q + 17/10)`,
that is `1/(2 pi) sqrt q log q + 1/pi sqrt q log log q + 0.542 sqrt q`. This is the Polya Fourier
expansion of the odd sawtooth kernel with the Gauss sum of norm `sqrt q`, in the sharpened explicit
form of Pomerance 2011 and Frolenkov and Soundararajan 2013, and for large `q` it also follows from the
leading constant `3/(8 pi)` of Bordignon; the threshold `1200` has to be checked against the
explicit lower order terms of the cited source. HARD -/
theorem leaf_odd_sharp_bound_large {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (h_odd : χ (-1) ≠ 1) (hq : 1200 < q) (n : ℕ) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) := by
  rw [kernel_partial_sum_mod χ (kernel_ne_one_of_odd χ h_odd) n]
  obtain ⟨hK, hH, hHJ⟩ := leaf_period_cutoffs_822 (q := q) (by omega)
  exact (leaf_period_box_bound_822 χ hχ h_odd (by omega) (n % q) _ _ hK hH hHJ).trans
    (leaf_period_box_budget_822 hq)

/-- LEAF: the same cutoff free odd bound on the finite range `8 <= q <= 1200`, a finite
computation: by periodicity only `n < q` matters, and for each modulus and each odd primitive
character the largest partial sum is compared with
`sqrt q / pi * (1/2 log q + log log q + 17/10)`. The S95 numerics give a ratio at most `0.754` on the
prime moduli. HARD, a large certified finite computation over characters. -/
theorem leaf_odd_sharp_bound_small {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (h_odd : χ (-1) ≠ 1) (hq8 : 8 ≤ q) (hq : q ≤ 1200) (n : ℕ) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) := by
  rw [kernel_partial_sum_mod χ (kernel_ne_one_of_odd χ h_odd) n]
  by_cases h15 : q ≤ 15
  · exact leaf_period_of_mass_822 χ h_odd hq8 hq (n % q)
      (leaf_period_mass_first_822 hq8 h15 (n % q) (Nat.mod_lt n (NeZero.pos q)))
  by_cases h676 : 676 ≤ q
  · obtain ⟨hK, hH, hHJ⟩ := leaf_period_cutoffs_822 (q := q) (by omega)
    exact (leaf_period_box_bound_822 χ hχ h_odd (by omega) (n % q) _ _ hK hH hHJ).trans
      (leaf_period_box_medium_budget_822 h676)
  by_cases hlast : n % q + 1 < q
  · exact leaf_period_intermediate_822 χ hχ h_odd (by omega) (by omega) (n % q) hlast
  have hfull := kernel_partial_sum_add_period χ (kernel_ne_one_of_odd χ h_odd) 0
  have hqn : n % q + 1 = q := by
    have := Nat.mod_lt n (NeZero.pos q); omega
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.2 (by omega)
  have hz : χ ((n % q + 1 : ℕ) : ZMod q) = 0 := by
    rw [hqn, ZMod.natCast_self]; exact MulChar.map_zero χ
  have he : ∑ m ∈ Finset.Icc 1 (n % q + 1), χ (m : ZMod q) =
      ∑ m ∈ Finset.Icc 1 (0 : ℕ), χ (m : ZMod q) := by
    rw [hqn]; simpa only [Nat.zero_add] using hfull
  rw [Finset.sum_Icc_succ_top (by omega), hz, add_zero] at he
  rw [he]
  simp only [show Finset.Icc 1 (0 : ℕ) = ∅ by decide, Finset.sum_empty, norm_zero]
  refine le_trans ?_ (leaf_period_dyadic_budget_822 hq8 hq)
  positivity

/-- The optimization over the cutoff: for `q >= 8` and every `H >= 1`, the cutoff free bound is at
most `sqrt q / pi * sum_{h <= H} 1/h + (2/5) q log q / H`. With `c = (2/5) pi sqrt q log q`, this
is `sum_{h <= H} 1/h >= log H + 1/2`, which is `gamma > 1/2`, then `log H + c/H >= log c + 1`, and
`log c >= 1/2 log q + log log q + 1/5` because `log (2 pi / 5) >= 1 - 5/(2 pi) >= 1/5`. -/
theorem odd_kernel_cutoff_optimization {q : ℕ} (hq8 : 8 ≤ q) (H : ℕ) (hH : 1 ≤ H) :
    sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) ≤
      sqrt (q : ℝ) / π * (∑ h ∈ Finset.Icc 1 H, (1 : ℝ) / (h : ℝ)) +
        2 / 5 * ((q : ℝ) * log (q : ℝ)) / (H : ℝ) := by
  have hqR : (8 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq8
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlogq : (0 : ℝ) < log (q : ℝ) := Real.log_pos (by linarith)
  have hsqpos : (0 : ℝ) < sqrt (q : ℝ) := Real.sqrt_pos.2 hqpos
  have hπ : (0 : ℝ) < π := pi_pos
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  -- harmonic sum lower bound
  have heq : (∑ h ∈ Finset.Icc 1 H, (1 : ℝ) / (h : ℝ)) = (harmonic H : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Rat.cast_inv, Rat.cast_natCast]
    simp [one_div]
  have hharm : log (H : ℝ) + 1 / 2 ≤ (∑ h ∈ Finset.Icc 1 H, (1 : ℝ) / (h : ℝ)) := by
    rw [heq]
    have h1 := eulerMascheroniConstant_lt_eulerMascheroniSeq' H
    have h2 := one_half_lt_eulerMascheroniConstant
    have hH0 : H ≠ 0 := by omega
    simp only [eulerMascheroniSeq', hH0, ite_false] at h1
    linarith
  -- the constant c
  set c : ℝ := 2 / 5 * π * (sqrt (q : ℝ) * log (q : ℝ)) with hc
  have hcpos : 0 < c := by positivity
  have hlogc : log c = log (2 / 5 * π) + (1 / 2 * log (q : ℝ) + log (log (q : ℝ))) := by
    rw [hc, Real.log_mul (by positivity) (by positivity),
      Real.log_mul hsqpos.ne' hlogq.ne', Real.log_sqrt hqpos.le]
    ring
  have hlog25 : (1 : ℝ) / 5 ≤ log (2 / 5 * π) := by
    have hx : (5 : ℝ) / 4 ≤ 2 / 5 * π := by linarith [Real.pi_gt_d2]
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 / 5 * π by positivity)
    have hinv : (2 / 5 * π)⁻¹ ≤ 4 / 5 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    linarith
  -- log H + c / H >= log c + 1
  have hkey : log c + 1 ≤ log (H : ℝ) + c / (H : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < c / (H : ℝ) by positivity)
    rw [Real.log_div hcpos.ne' hHpos.ne'] at h
    linarith
  -- assemble
  have hmain : 1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10 ≤
      (∑ h ∈ Finset.Icc 1 H, (1 : ℝ) / (h : ℝ)) + c / (H : ℝ) := by
    linarith
  have hu : (0 : ℝ) ≤ sqrt (q : ℝ) / π := by positivity
  have hstep := mul_le_mul_of_nonneg_left hmain hu
  have herr : sqrt (q : ℝ) / π * (c / (H : ℝ)) = 2 / 5 * ((q : ℝ) * log (q : ℝ)) / (H : ℝ) := by
    have hqsq : sqrt (q : ℝ) * sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hqpos.le
    have h0 : sqrt (q : ℝ) / π * (c / (H : ℝ)) =
        2 / 5 * ((sqrt (q : ℝ) * sqrt (q : ℝ)) * log (q : ℝ)) / (H : ℝ) := by
      rw [hc]
      field_simp
    rw [h0, hqsq]
  have hsplit : sqrt (q : ℝ) / π * ((∑ h ∈ Finset.Icc 1 H, (1 : ℝ) / (h : ℝ)) + c / (H : ℝ)) =
      sqrt (q : ℝ) / π * (∑ h ∈ Finset.Icc 1 H, (1 : ℝ) / (h : ℝ)) +
        sqrt (q : ℝ) / π * (c / (H : ℝ)) := mul_add _ _ _
  rw [hsplit, herr] at hstep
  exact hstep

/-- Assembly: `leaf_odd_kernel_truncation` from the two cutoff free leaves and the proved
optimization over the cutoff `H`. -/
theorem leaf_odd_kernel_truncation_split {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) (h_odd : χ (-1) ≠ 1) (hq8 : 8 ≤ q)
    (H : ℕ) (hH : 1 ≤ H) (n : ℕ) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt (q : ℝ) / π * (∑ h ∈ Finset.Icc 1 H, (1 : ℝ) / (h : ℝ)) +
        2 / 5 * ((q : ℝ) * log (q : ℝ)) / (H : ℝ) := by
  -- `hq` is implied by `hq8` and is kept only to match the parent statement exactly
  clear hq
  have hfree : ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤
      sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) := by
    rcases le_or_gt q 1200 with hs | hl
    · exact leaf_odd_sharp_bound_small χ hχ h_odd hq8 hs n
    · exact leaf_odd_sharp_bound_large χ hχ h_odd hl n
  exact hfree.trans (odd_kernel_cutoff_optimization hq8 H hH)

end LeanLab.HelfgottMajor.PolyaVinogradov123
