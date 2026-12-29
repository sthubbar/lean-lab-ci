/-
Split of HelfgottArcs.SharpLargeSieve252.sharp_additive_large_sieve252.
The sharp additive large sieve is derived through the Selberg extremal weight:
a nonnegative summable weight on the integers majorizing the interval indicator
whose periodized Fourier series is constant at integers and vanishes at all
well-spaced differences. No new definitions are introduced.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.HelfgottArcs.SharpLargeSieve252

namespace LeanLab.HelfgottArcs.Decomp119
open Finset

/-- LEAF: Selberg extremal weight. There is a nonnegative summable real weight on
the integers, at least one on every integer in the interval M < n <= M + N,
whose periodized Fourier series equals N - 1 + 1/delta at integer frequencies
and vanishes at every real frequency at distance at least delta from the
integers. -/
theorem selberg_weight252 (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (M : ℤ) (N : ℕ) (hN : 1 ≤ N) :
    ∃ w : ℤ → ℝ,
      (∀ n : ℤ, 0 ≤ w n) ∧
      (∀ n ∈ Ioc M (M + N), 1 ≤ w n) ∧
      Summable w ∧
      (∀ t : ℝ, |t - round t| = 0 →
        (∑' n : ℤ, ((w n : ℝ) : ℂ) * e ((n : ℝ) * t)) =
          (((N : ℝ) - 1 + 1 / δ : ℝ) : ℂ)) ∧
      (∀ t : ℝ, δ ≤ |t - round t| →
        (∑' n : ℤ, ((w n : ℝ) : ℂ) * e ((n : ℝ) * t)) = 0) := by
  sorry

/-- LEAF: finite duality. If the transpose exponential sum obeys the bound with
constant C for every coefficient vector b, then the original large sieve bound
follows for every coefficient vector a by Cauchy-Schwarz and cancellation. -/
theorem sharp_of_dual252 (s : Finset ℕ) (θ : ℕ → ℝ) (M : ℤ) (N : ℕ) (C : ℝ)
    (hC : 0 ≤ C)
    (hdual : ∀ b : ℕ → ℂ,
      ∑ n ∈ Ioc M (M + N), ‖∑ r ∈ s, b r * e ((n : ℝ) * θ r)‖ ^ 2 ≤
        C * ∑ r ∈ s, ‖b r‖ ^ 2) :
    ∀ a : ℤ → ℂ,
      ∑ r ∈ s, ‖∑ n ∈ Ioc M (M + N), a n * e ((n : ℝ) * θ r)‖ ^ 2 ≤
        C * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  sorry

/-- LEAF: pointwise expansion of the squared norm of a finite exponential sum
into the double sum of coefficient products times the phase of the frequency
difference. -/
theorem energy_expansion252 (s : Finset ℕ) (θ : ℕ → ℝ) (b : ℕ → ℂ) (n : ℤ) :
    ((‖∑ r ∈ s, b r * e ((n : ℝ) * θ r)‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ s, ∑ r' ∈ s,
        b r * (starRingEnd ℂ) (b r') * e ((n : ℝ) * (θ r - θ r')) := by
  sorry

/-- LEAF: interchange of an absolutely summable weight series with the finite
double sum of coefficient products. -/
theorem weight_interchange252 (w : ℤ → ℝ) (hw : Summable w)
    (s : Finset ℕ) (θ : ℕ → ℝ) (b : ℕ → ℂ) :
    (∑' n : ℤ, ((w n : ℝ) : ℂ) *
        (∑ r ∈ s, ∑ r' ∈ s,
          b r * (starRingEnd ℂ) (b r') * e ((n : ℝ) * (θ r - θ r')))) =
      ∑ r ∈ s, ∑ r' ∈ s,
        b r * (starRingEnd ℂ) (b r') *
          (∑' n : ℤ, ((w n : ℝ) : ℂ) * e ((n : ℝ) * (θ r - θ r'))) := by
  sorry

private lemma norm_e_h252 (x : ℝ) : ‖e x‖ = 1 := by
  unfold LeanLab.HelfgottArcs.e
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) =
      (((2 * Real.pi * x : ℝ)) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_sum_exp_le252 (s : Finset ℕ) (θ : ℕ → ℝ) (b : ℕ → ℂ) (n : ℤ) :
    ‖∑ r ∈ s, b r * e ((n : ℝ) * θ r)‖ ≤ ∑ r ∈ s, ‖b r‖ := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  exact sum_congr rfl (fun r _ => by rw [norm_mul, norm_e_h252, mul_one])

/-- The split theorem: the sharp additive large sieve assembled from the four
leaves with no remaining sorry. -/
theorem sharp_additive_large_sieve252_split (s : Finset ℕ) (θ : ℕ → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hs : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' →
      δ ≤ |θ r - θ r' - round (θ r - θ r')|)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ r ∈ s, ‖∑ n ∈ Ioc M (M+N), a n * e ((n:ℝ)*θ r)‖^2 ≤
      ((N:ℝ)-1+1/δ) * ∑ n ∈ Ioc M (M+N), ‖a n‖^2 := by
  classical
  have hC0 : (0 : ℝ) ≤ (N : ℝ) - 1 + 1 / δ := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hinv : (0 : ℝ) ≤ 1 / δ := by positivity
    linarith
  refine sharp_of_dual252 s θ M N ((N : ℝ) - 1 + 1 / δ) hC0 ?_ a
  intro b
  set C : ℝ := (N : ℝ) - 1 + 1 / δ with hCdef
  set I : Finset ℤ := Ioc M (M + N) with hIdef
  obtain ⟨w, hw0, hw1, hwsum, hwint, hwoff⟩ := selberg_weight252 δ hδ hδ1 M N hN
  set U : ℤ → ℂ := fun n => ∑ r ∈ s, b r * e ((n : ℝ) * θ r) with hUdef
  set A : ℝ := ∑ r ∈ s, ‖b r‖ ^ 2 with hAdef
  set B : ℝ := (∑ r ∈ s, ‖b r‖) ^ 2 with hBdef
  have hU_bound : ∀ n : ℤ, ‖U n‖ ^ 2 ≤ B := by
    intro n
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_exp_le252 s θ b n) 2
  have hgsum : Summable (fun n : ℤ => w n * ‖U n‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hw0 n) (sq_nonneg _))
      (fun n => ?_) (hwsum.mul_right B)
    exact mul_le_mul_of_nonneg_left (hU_bound n) (hw0 n)
  have hstep1 : ∑ n ∈ I, ‖U n‖ ^ 2 ≤ ∑ n ∈ I, w n * ‖U n‖ ^ 2 := by
    refine sum_le_sum (fun n hn => ?_)
    simpa using mul_le_mul_of_nonneg_right (hw1 n hn) (sq_nonneg (‖U n‖))
  have hstep2 : ∑ n ∈ I, w n * ‖U n‖ ^ 2 ≤ ∑' n : ℤ, w n * ‖U n‖ ^ 2 := by
    refine Summable.sum_le_tsum I (fun n _ => mul_nonneg (hw0 n) (sq_nonneg _)) hgsum
  set T : ℝ := ∑' n : ℤ, w n * ‖U n‖ ^ 2 with hTdef
  -- pointwise complex identity with the weight
  have hVw : ∀ n : ℤ,
      ((w n * ‖U n‖ ^ 2 : ℝ) : ℂ) =
        ((w n : ℝ) : ℂ) *
          (∑ r ∈ s, ∑ r' ∈ s,
            b r * (starRingEnd ℂ) (b r') * e ((n : ℝ) * (θ r - θ r'))) := by
    intro n
    rw [← energy_expansion252 s θ b n]
    push_cast
    ring
  have hTcomplex : ((T : ℝ) : ℂ) =
      ∑' n : ℤ, ((w n : ℝ) : ℂ) *
        (∑ r ∈ s, ∑ r' ∈ s,
          b r * (starRingEnd ℂ) (b r') * e ((n : ℝ) * (θ r - θ r'))) := by
    rw [hTdef, Complex.ofReal_tsum]
    exact tsum_congr (fun n => hVw n)
  have hinner : ∀ r ∈ s, ∀ r' ∈ s,
      (∑' n : ℤ, ((w n : ℝ) : ℂ) * e ((n : ℝ) * (θ r - θ r'))) =
        if r = r' then (C : ℂ) else 0 := by
    intro r hr r' hr'
    by_cases hrr : r = r'
    · subst hrr
      rw [if_pos rfl]
      have hzero : |(0 : ℝ) - round (0 : ℝ)| = (0 : ℝ) := by
        rw [round_zero]; norm_num
      have h := hwint 0 hzero
      simpa [hCdef, LeanLab.HelfgottArcs.e] using h
    · rw [if_neg hrr]
      have hsep := hs r hr r' hr' hrr
      exact hwoff (θ r - θ r') hsep
  have hcollapse : (∑' n : ℤ, ((w n : ℝ) : ℂ) *
        (∑ r ∈ s, ∑ r' ∈ s,
          b r * (starRingEnd ℂ) (b r') * e ((n : ℝ) * (θ r - θ r')))) =
      (C : ℂ) * (A : ℂ) := by
    rw [weight_interchange252 w hwsum s θ b]
    have hstep : ∀ r ∈ s,
        ∑ r' ∈ s, b r * (starRingEnd ℂ) (b r') *
          (∑' n : ℤ, ((w n : ℝ) : ℂ) * e ((n : ℝ) * (θ r - θ r'))) =
        b r * (starRingEnd ℂ) (b r) * (C : ℂ) := by
      intro r hr
      rw [Finset.sum_eq_single r]
      · rw [hinner r hr r hr, if_pos rfl]
      · intro r' hr' hne
        rw [hinner r hr r' hr', if_neg (fun h : r = r' => hne h.symm), mul_zero]
      · intro hnot
        exact (hnot hr).elim
    rw [sum_congr rfl hstep]
    rw [hAdef, Complex.ofReal_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro r hr
    rw [Complex.mul_conj', ← Complex.ofReal_pow]
    ring
  have hTA : T = C * A := by
    apply Complex.ofReal_injective
    calc ((T : ℝ) : ℂ)
        = ∑' n : ℤ, ((w n : ℝ) : ℂ) *
            (∑ r ∈ s, ∑ r' ∈ s,
              b r * (starRingEnd ℂ) (b r') * e ((n : ℝ) * (θ r - θ r'))) := hTcomplex
      _ = (C : ℂ) * (A : ℂ) := hcollapse
      _ = ((C * A : ℝ) : ℂ) := by push_cast; ring
  calc ∑ n ∈ I, ‖U n‖ ^ 2
      ≤ ∑ n ∈ I, w n * ‖U n‖ ^ 2 := hstep1
    _ ≤ T := hstep2
    _ = C * A := hTA

end LeanLab.HelfgottArcs.Decomp119
