import LeanLab.LanguascoPintzZaccagnini2007.JutilaPrincipalShift864
import LeanLab.LanguascoPintzZaccagnini2007.JutilaBilinearAlgebra855

namespace LeanLab.LPZ2007

open Complex
open scoped BigOperators

noncomputable section

/-- Reindex the divisor-restricted smoothing by multiples of the divisor.
This gives the inner series on Jutila page 53 after display 3.6.
AI wrote the Lean code. Goldbach is open. -/
theorem jutila_smoothed_multiples864 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (u : ℂ) {d : ℕ} (hd : d ≠ 0) (M N : ℝ) :
    (∑' n : ℕ, if d ∣ n then LSeries.term (fun n : ℕ => χ n) u n *
        ((Real.exp (-((n : ℝ) / N)) : ℂ) - (Real.exp (-((n : ℝ) / M)) : ℂ))
      else 0) =
      LSeries.term (fun n : ℕ => χ n) u d *
        ∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) u n *
          ((Real.exp (-((n : ℝ) / (N / d))) : ℂ) - (Real.exp (-((n : ℝ) / (M / d))) : ℂ)) := by
  classical
  let f (n : ℕ) := LSeries.term (fun n : ℕ => χ n) u n
  let g (n : ℕ) := if d ∣ n then f n *
    ((Real.exp (-((n : ℝ) / N)) : ℂ) - (Real.exp (-((n : ℝ) / M)) : ℂ)) else 0
  have hsupport : Function.support g ⊆ Set.range (fun n : ℕ => d * n) := by
    intro n hn
    have hdn : d ∣ n := by
      by_contra h
      exact hn (ite_eq_right h)
    obtain ⟨m, hm⟩ := hdn
    exact ⟨m, hm.symm⟩
  have hterm (n : ℕ) : f (d * n) = f d * f n := by
    by_cases hn : n = 0
    · simp [f, hn]
    have hcast (n : ℕ) : ((n : ℝ) : ℂ) = (n : ℂ) := by simp
    have hpow : (((d : ℂ) * (n : ℂ)) ^ u) = (d : ℂ) ^ u * (n : ℂ) ^ u := by
      rw [← hcast d, ← hcast n, mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
    simp only [f, LSeries.term_of_ne_zero hd, LSeries.term_of_ne_zero hn,
      LSeries.term_of_ne_zero (mul_ne_zero hd hn), Nat.cast_mul, map_mul, hpow, div_mul_div_comm]
  change (∑' n, g n) = _
  rw [← (mul_right_injective₀ hd).tsum_eq hsupport, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hcut (Y : ℝ) : ((d * n : ℕ) : ℝ) / Y = n / (Y / d) := by
    rw [Nat.cast_mul, div_div_eq_mul_div, mul_comm]
  dsimp only [g]
  rw [ite_eq_left (dvd_mul_right d n), hterm, hcut N, hcut M]
  ring

/-- The smoothed Dirichlet series and each divisor restriction converge absolutely. -/
theorem jutila_smoothed_summable864 {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℂ)
    (hu : 0 ≤ u.re) (M N : ℝ) (hM : 0 < M) (hN : 0 < N) (d : ℕ) :
    Summable fun n : ℕ => if d ∣ n then LSeries.term (fun n : ℕ => χ n) u n *
        ((Real.exp (-((n : ℝ) / N)) : ℂ) - (Real.exp (-((n : ℝ) / M)) : ℂ)) else 0 := by
  have hseries (Y : ℝ) (hY : 0 < Y) :
      Summable (fun n : ℕ => LSeries.term (fun n : ℕ => χ n) u n *
        (Real.exp (-((n : ℝ) / Y)) : ℂ)) := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (Real.exp_pos (-(1 / Y))).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))) fun n => ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    have hterm : ‖LSeries.term (fun n : ℕ => χ n) u n‖ ≤ 1 := by
      by_cases hn : n = 0
      · simp [hn]
      rw [LSeries.term_of_ne_zero hn, norm_div, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      exact (div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)).trans
        ((div_le_one (by positivity)).mpr (Real.one_le_rpow hn₁ hu))
    have he : -(n / Y : ℝ) = n * -(1 / Y) := by ring
    rw [he]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hterm (Real.exp_pos _).le
  have hsum := (hseries N hN).sub (hseries M hM)
  refine hsum.norm.of_norm_bounded fun n => ?_
  rw [mul_sub]
  by_cases hd : d ∣ n
  · simp [hd]
  · simp [hd]

/-- Jutila page 53 expands a pair of pseudocharacter weights into divisor sums.
The smoothed inner series for divisor d has the cutoffs divided by d. -/
theorem jutila_weighted_pair_smoothed864 {m : ℕ} (χ : DirichletCharacter ℂ m)
    (q q' : ℕ) (R : ℝ) (u : ℂ) (hu : 0 ≤ u.re)
    (M N : ℝ) (hM : 0 < M) (hN : 0 < N) :
    let S (q : ℕ) := (Finset.range (⌊R⌋₊ + 1)).filter (fun r => Nat.Coprime r q ∧ Squarefree r)
    let f (n : ℕ) := LSeries.term (fun n : ℕ => χ n) u n
    let W (A B : ℝ) (n : ℕ) :=
      (Real.exp (-((n : ℝ) / B)) : ℂ) - (Real.exp (-((n : ℝ) / A)) : ℂ)
    (∑' n : ℕ, ((jutC1129 R q n * jutC1129 R q' n : ℝ) : ℂ) * (f n * W M N n)) =
      ∑ r ∈ S q, ∑ r' ∈ S q', ∑ d ∈ (r * r').divisors,
        ((jutH1129 (fun p => 1 - (p : ℝ)) r r' d / ((r : ℝ) * r') : ℝ) : ℂ) *
          (f d * ∑' n : ℕ, f n * W (M / d) (N / d) n) := by
  classical
  intro S f W
  let H (r r' d : ℕ) := jutH1129 (fun p => 1 - (p : ℝ)) r r' d
  let g (r r' d n : ℕ) := ((H r r' d / ((r : ℝ) * r') : ℝ) : ℂ) *
    (if d ∣ n then f n * W M N n else 0)
  have hprod (n : ℕ) (hn : n ≠ 0) :
      jutC1129 R q n * jutC1129 R q' n =
        ∑ r ∈ S q, ∑ r' ∈ S q', ∑ d ∈ (r * r').divisors,
          if d ∣ n then H r r' d / ((r : ℝ) * r') else 0 := by
    rw [jutila_c_product_divisors_task855 R q q' n hn]
    refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun r' hr' => ?_
    have hr₀ : r ≠ 0 := ((Finset.mem_filter.mp hr).2.2).ne_zero
    have hr'₀ : r' ≠ 0 := ((Finset.mem_filter.mp hr').2.2).ne_zero
    have hrr := mul_ne_zero hr₀ hr'₀
    have hsub :
        ((r * r').divisors.filter fun d => d ∣ n) ⊆ n.divisors := by
      intro d hd
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, hn⟩
    rw [← Finset.sum_filter, Finset.sum_div]
    symm
    refine Finset.sum_subset hsub fun d hd he => ?_
    have hz := jutH_support1129 (fun p => 1 - (p : ℝ)) r r' d hrr fun hdvd =>
      he (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hrr⟩, (Nat.mem_divisors.mp hd).1⟩)
    change jutH1129 (fun p => 1 - (p : ℝ)) r r' d / ((r : ℝ) * r') = 0
    rw [hz, zero_div]
  have hnEq (n : ℕ) :
      ((jutC1129 R q n * jutC1129 R q' n : ℝ) : ℂ) * (f n * W M N n) =
        ∑ r ∈ S q, ∑ r' ∈ S q', ∑ d ∈ (r * r').divisors, g r r' d n := by
    by_cases hn : n = 0
    · simp [hn, f, g]
    rw [hprod n hn]
    push_cast
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ =>
      Finset.sum_congr rfl fun d _ => ?_
    by_cases hdiv : d ∣ n <;> simp [g, hdiv]
  have hsum (r r' d : ℕ) : Summable (g r r' d) :=
    (jutila_smoothed_summable864 χ u hu M N hM hN d).mul_left _
  simp_rw [hnEq]
  rw [Summable.tsum_finsetSum (fun r _ => summable_sum fun r' _ =>
    summable_sum fun d _ => hsum r r' d)]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Summable.tsum_finsetSum (fun r' _ => summable_sum fun d _ => hsum r r' d)]
  refine Finset.sum_congr rfl fun r' hr' => ?_
  rw [Summable.tsum_finsetSum (fun d _ => hsum r r' d)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd₀ : d ≠ 0 := by
    intro hz
    subst d
    exact (Nat.mem_divisors.mp hd).2 (zero_dvd_iff.mp (Nat.mem_divisors.mp hd).1)
  unfold g
  rw [tsum_mul_left, jutila_smoothed_multiples864 χ u hd₀ M N]

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_smoothed_multiples864
#print axioms LeanLab.LPZ2007.jutila_smoothed_summable864
#print axioms LeanLab.LPZ2007.jutila_weighted_pair_smoothed864
