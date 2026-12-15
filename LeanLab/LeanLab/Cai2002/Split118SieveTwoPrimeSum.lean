/-
Split of the HARD LEAF `leaf118TwoH_prime_sum`, Split118SieveTwoHuxley.lean, P0044, Cai 2002,
pages 603 to 604, display 4.13: the double prime sum over e = p1 p2 in E of
N^theta / (e log((N - N^theta)/e)) against the integral of log(2.29 - 3.29/(s + 1))/s from
2.29 to 10. ROUTE BURST burst-20261210, session S3, KEEP GOING on target Cai2002.

With p1 = N^alpha and p2 = N^beta, E is 1/11 <= alpha < 1/3.29, 1/3.29 <= beta < (1 - alpha)/2,
and the prime number theorem turns the sum into N^theta / log N times the double integral
J = integral over alpha in [1/11, 1/3.29] of the integral over beta in [1/3.29, (1 - alpha)/2] of
1 / (alpha beta (1 - alpha - beta)). The split follows the two steps of the paper:

* LEAF `leaf118TwoPS_pnt_double_sum`, class HARD, cited PNT: the prime sum is at most
  (J + delta) N^theta / log N for N large, by partial summation in p2 and in p1 with
  pi(t) = li(t) + O(t / log^2 t), and log((N - N^theta)/e) = log(N/e) + o(1).
* LEAF `leaf118TwoPS_integral_eval`, class MEDIUM, calculus: J equals the integral of display
  4.13. The inner integral is log(3.29 (1 - alpha) - 1)/(1 - alpha) by the partial fractions
  1/(beta (c - beta)) = (1/c)(1/beta + 1/(c - beta)), c = 1 - alpha; then s = (1 - alpha)/alpha
  maps [1/11, 1/3.29] onto [2.29, 10] with d alpha / (alpha (1 - alpha)) = - ds / s and
  3.29 s/(s + 1) - 1 = 2.29 - 3.29/(s + 1).
* PROVED `leaf118TwoH_prime_sum_of_split`: the exact statement of `leaf118TwoH_prime_sum`.

No new definition. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118SieveTwoHuxley

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- The inner integral of display 4.13: for `1/11 ≤ α ≤ 1/3.29`, the integral of
`1/(α β (1 - α - β))` in `β` from `1/3.29` to `(1 - α)/2` is `log (3.29 (1 - α) - 1)/(α (1 - α))`,
by the partial fractions `1/(β (c - β)) = (1/c) (1/β + 1/(c - β))` with `c = 1 - α`. -/
private lemma integral_inner_118 (α : ℝ) (hα1 : (1 / 11 : ℝ) ≤ α) (hα2 : α ≤ (1 / 3.29 : ℝ)) :
    ∫ β in (1 / 3.29 : ℝ)..((1 - α) / 2), 1 / (α * β * (1 - α - β)) =
      Real.log (3.29 * (1 - α) - 1) / (α * (1 - α)) := by
  have hBpos : (0 : ℝ) < 1 / 3.29 := by norm_num
  have h11pos : (0 : ℝ) < 1 / 11 := by norm_num
  have hαpos : 0 < α := lt_of_lt_of_le h11pos hα1
  have hαne : α ≠ 0 := ne_of_gt hαpos
  have hαlt : α < 1 := by
    have : (1 / 3.29 : ℝ) < 1 := by norm_num
    linarith
  have hcpos : 0 < 1 - α := by linarith
  have hcne : 1 - α ≠ 0 := ne_of_gt hcpos
  have hBne : (1 / 3.29 : ℝ) ≠ 0 := ne_of_gt hBpos
  have hlt : (1 / 3.29 : ℝ) < (1 - α) / 2 := by
    have h1 : (1 / 3.29 : ℝ) < (1 - 1 / 3.29) / 2 := by norm_num
    have h2 : (1 - 1 / 3.29 : ℝ) / 2 ≤ (1 - α) / 2 := by linarith
    linarith
  have hcB : (0 : ℝ) < 1 - α - 1 / 3.29 := by
    have : (0 : ℝ) < 1 - 1 / 3.29 := by norm_num
    linarith
  -- the antiderivative in β
  have hderiv : ∀ β ∈ Set.uIcc (1 / 3.29 : ℝ) ((1 - α) / 2),
      HasDerivAt (fun β : ℝ => (α * (1 - α))⁻¹ * (Real.log β - Real.log (1 - α - β)))
        (1 / (α * β * (1 - α - β))) β := by
    intro β hβ
    have hβ1 : (1 / 3.29 : ℝ) ≤ β := by
      rcases (Set.mem_uIcc.1 hβ) with ⟨a, _⟩ | ⟨a, _⟩
      · exact a
      · linarith
    have hβ2 : β ≤ (1 - α) / 2 := by
      rcases (Set.mem_uIcc.1 hβ) with ⟨_, a⟩ | ⟨_, a⟩
      · exact a
      · linarith
    have hβpos : 0 < β := lt_of_lt_of_le hBpos hβ1
    have hβne : β ≠ 0 := ne_of_gt hβpos
    have hcline : (0 : ℝ) < 1 - α - β := by linarith
    have hclne : 1 - α - β ≠ 0 := ne_of_gt hcline
    have h1 : HasDerivAt (fun β : ℝ => Real.log β) β⁻¹ β := Real.hasDerivAt_log hβne
    have h2 : HasDerivAt (fun β : ℝ => Real.log (1 - α - β)) (-(1 - α - β)⁻¹) β := by
      have hin : HasDerivAt (fun β : ℝ => 1 - α - β) (-1) β := by
        have hid : HasDerivAt (fun y : ℝ => y) (1 : ℝ) β := hasDerivAt_id β
        simpa using hid.const_sub (1 - α)
      have hlog := hin.log hclne
      simpa [neg_div] using hlog
    have hb : HasDerivAt (fun β : ℝ => Real.log β - Real.log (1 - α - β))
        (β⁻¹ - (-(1 - α - β)⁻¹)) β := h1.sub h2
    have hc := hb.const_mul ((α * (1 - α))⁻¹)
    have hval : (α * (1 - α))⁻¹ * (β⁻¹ - (-(1 - α - β)⁻¹)) =
        1 / (α * β * (1 - α - β)) := by
      have hβeq : β⁻¹ - (-(1 - α - β)⁻¹) = β⁻¹ + (1 - α - β)⁻¹ := by ring
      rw [hβeq]
      field_simp
      ring
    rw [hval] at hc
    exact hc
  have hint : IntervalIntegrable (fun β : ℝ => 1 / (α * β * (1 - α - β)))
      MeasureTheory.volume (1 / 3.29) ((1 - α) / 2) := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact ((by fun_prop : Continuous fun β : ℝ => α * β * (1 - α - β))).continuousOn
    · intro β hβ
      have hβ1 : (1 / 3.29 : ℝ) ≤ β := by
        rcases (Set.mem_uIcc.1 hβ) with ⟨a, _⟩ | ⟨a, _⟩
        · exact a
        · linarith
      have hβ2 : β ≤ (1 - α) / 2 := by
        rcases (Set.mem_uIcc.1 hβ) with ⟨_, a⟩ | ⟨_, a⟩
        · exact a
        · linarith
      have hβpos : 0 < β := lt_of_lt_of_le hBpos hβ1
      have hcline : (0 : ℝ) < 1 - α - β := by linarith
      exact mul_ne_zero (mul_ne_zero hαne (ne_of_gt hβpos)) (ne_of_gt hcline)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hFTC]
  -- evaluate the antiderivative at the endpoints
  have hmid : (1 : ℝ) - α - (1 - α) / 2 = (1 - α) / 2 := by ring
  have hlog0 : Real.log ((1 - α) / 2) - Real.log (1 - α - (1 - α) / 2) = 0 := by
    rw [hmid, sub_self]
  have hlogeq : Real.log (1 - α - 1 / 3.29) - Real.log (1 / 3.29) =
      Real.log (3.29 * (1 - α) - 1) := by
    rw [← Real.log_div (ne_of_gt hcB) hBne]
    congr 1
    field_simp
  -- turn the goal into the endpoint value
  have hexp : (α * (1 - α))⁻¹ * (Real.log ((1 - α) / 2) - Real.log (1 - α - (1 - α) / 2)) -
      (α * (1 - α))⁻¹ * (Real.log (1 / 3.29) - Real.log (1 - α - 1 / 3.29)) =
      Real.log (3.29 * (1 - α) - 1) / (α * (1 - α)) := by
    rw [hlog0]
    have h2 : (α * (1 - α))⁻¹ * (Real.log (1 / 3.29) - Real.log (1 - α - 1 / 3.29)) =
        -(α * (1 - α))⁻¹ * (Real.log (1 - α - 1 / 3.29) - Real.log (1 / 3.29)) := by ring
    rw [h2, hlogeq]
    field_simp
    ring
  exact hexp

/-- The pointwise algebra of the substitution `s = (1 - α)/α`, written with `s = x⁻¹ - 1`:
the composed integrand times the derivative `-x⁻²` is `-log (3.29 (1 - x) - 1)/(x (1 - x))`. -/
private lemma comp_identity_118 (x : ℝ) (hx : 0 < x) (hx1 : x ≠ 1) :
    (Real.log (2.29 - 3.29 / ((x⁻¹ - 1) + 1)) / (x⁻¹ - 1)) * (-(x ^ 2)⁻¹) =
      -(Real.log (3.29 * (1 - x) - 1) / (x * (1 - x))) := by
  have hxne : x ≠ 0 := ne_of_gt hx
  have hxs : x⁻¹ - 1 + 1 = x⁻¹ := by ring
  rw [hxs, div_inv_eq_mul]
  have harg : (2.29 : ℝ) - 3.29 * x = 3.29 * (1 - x) - 1 := by ring
  rw [harg]
  have hsub : x⁻¹ - 1 = (1 - x) / x := by field_simp
  rw [hsub]
  have h1x : (1 : ℝ) - x ≠ 0 := by
    intro h
    exact hx1 (by linarith)
  field_simp

/-- The outer integral of display 4.13: substituting `s = (1 - α)/α = α⁻¹ - 1`, so that
`dα/(α (1 - α)) = -ds/s` and `3.29 (1 - α) - 1 = 2.29 - 3.29/(s + 1)`, turns the integral over
`α ∈ [1/11, 1/3.29]` into the integral over `s ∈ [2.29, 10]`. -/
private lemma integral_outer_118 :
    (∫ α in (1 / 11 : ℝ)..(1 / 3.29), Real.log (3.29 * (1 - α) - 1) / (α * (1 - α))) =
      ∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s := by
  have hAB : (1 / 11 : ℝ) ≤ 1 / 3.29 := by norm_num
  have hcont : ContinuousOn (fun x : ℝ => x⁻¹ - 1) (Set.uIcc (1 / 11 : ℝ) (1 / 3.29)) := by
    have hne : ∀ x ∈ Set.uIcc (1 / 11 : ℝ) (1 / 3.29), x ≠ 0 := by
      intro x hx
      have hx1 : (1 / 11 : ℝ) ≤ x := by
        rcases Set.mem_uIcc.1 hx with ⟨a, _⟩ | ⟨a, _⟩
        · exact a
        · linarith
      exact ne_of_gt (lt_of_lt_of_le (by norm_num) hx1)
    have hinv : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc (1 / 11 : ℝ) (1 / 3.29)) :=
      (continuousOn_id (s := Set.uIcc (1 / 11 : ℝ) (1 / 3.29))).inv₀ hne
    have hsub' : ContinuousOn ((fun x : ℝ => x⁻¹) - (fun _ : ℝ => (1 : ℝ)))
        (Set.uIcc (1 / 11 : ℝ) (1 / 3.29)) := hinv.sub continuousOn_const
    exact hsub'
  have hderiv : ∀ x ∈ Set.Ioo (min (1 / 11 : ℝ) (1 / 3.29)) (max (1 / 11 : ℝ) (1 / 3.29)),
      HasDerivAt (fun x : ℝ => x⁻¹ - 1) (-(x ^ 2)⁻¹) x := by
    intro x hx
    rw [min_eq_left hAB, max_eq_right hAB] at hx
    have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) (le_of_lt hx.1)
    have hxne : x ≠ 0 := ne_of_gt hxpos
    simpa using (hasDerivAt_inv hxne).sub_const 1
  have hnonpos : ∀ x ∈ Set.Ioo (min (1 / 11 : ℝ) (1 / 3.29)) (max (1 / 11 : ℝ) (1 / 3.29)),
      (-(x ^ 2)⁻¹) ≤ 0 := by
    intro x _
    have h0 : (0 : ℝ) ≤ (x ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg x)
    linarith
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := (1 / 11 : ℝ)) (b := (1 / 3.29 : ℝ))
    (f := fun x : ℝ => x⁻¹ - 1) (f' := fun x : ℝ => -(x ^ 2)⁻¹)
    (g := fun u : ℝ => Real.log (2.29 - 3.29 / (u + 1)) / u) hcont hderiv hnonpos
  have hfa : (1 / 11 : ℝ)⁻¹ - 1 = 10 := by norm_num
  have hfb : (1 / 3.29 : ℝ)⁻¹ - 1 = 2.29 := by norm_num
  rw [hfa, hfb] at hsub
  have hcongr : (∫ x in (1 / 11 : ℝ)..(1 / 3.29),
        (fun u : ℝ => Real.log (2.29 - 3.29 / (u + 1)) / u) ((fun x : ℝ => x⁻¹ - 1) x) *
          (-(x ^ 2)⁻¹)) =
      ∫ x in (1 / 11 : ℝ)..(1 / 3.29), -(Real.log (3.29 * (1 - x) - 1) / (x * (1 - x))) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx1 : (1 / 11 : ℝ) ≤ x := by
      rcases Set.mem_uIcc.1 hx with ⟨a, _⟩ | ⟨a, _⟩
      · exact a
      · linarith
    have hx2 : x ≤ (1 / 3.29 : ℝ) := by
      rcases Set.mem_uIcc.1 hx with ⟨_, a⟩ | ⟨a, _⟩
      · exact a
      · linarith
    have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx1
    have hx1ne : x ≠ 1 := by
      have hlt1 : (1 / 3.29 : ℝ) < 1 := by norm_num
      linarith
    exact comp_identity_118 x hxpos hx1ne
  simp only [Function.comp_apply] at hsub
  rw [hcongr] at hsub
  have hneg : (∫ x in (1 / 11 : ℝ)..(1 / 3.29),
        -(Real.log (3.29 * (1 - x) - 1) / (x * (1 - x)))) =
      -(∫ x in (1 / 11 : ℝ)..(1 / 3.29), Real.log (3.29 * (1 - x) - 1) / (x * (1 - x))) :=
    intervalIntegral.integral_neg
  have hsym : (∫ u in (10 : ℝ)..(2.29), Real.log (2.29 - 3.29 / (u + 1)) / u) =
      -(∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s) :=
    intervalIntegral.integral_symm (a := (2.29 : ℝ)) (b := (10 : ℝ))
  rw [hneg, hsym] at hsub
  exact neg_inj.1 hsub

/-- LEAF: Cai 2002 pages 603 to 604, display 4.13, the prime number theorem step: for every
delta > 0 and N large, the sum over e = p1 p2 in E of N^theta / (e log((N - N^theta)/e)),
theta = 0.95, is at most (J + delta) N^theta / log N, J the double integral over
1/11 <= alpha <= 1/3.29, 1/3.29 <= beta <= (1 - alpha)/2 of 1/(alpha beta (1 - alpha - beta)).
Partial summation in p2 and then in p1 with the prime number theorem
pi(t) = li(t) + O(t / log^2 t); the coprimality to N only removes terms, and
log((N - N^theta)/e) = log(N/e) + O(N^(theta - 1)). Class HARD, cited PNT input. -/
theorem leaf118TwoPS_pnt_double_sum (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∑ e ∈ caiE118Two N, (N : ℝ) ^ (0.95 : ℝ) /
          ((e : ℝ) * Real.log (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) ≤
        ((∫ α in (1 / 11 : ℝ)..(1 / 3.29), ∫ β in (1 / 3.29 : ℝ)..((1 - α) / 2),
            1 / (α * β * (1 - α - β))) + δ) *
          ((N : ℝ) ^ (0.95 : ℝ) / Real.log N) := by
  sorry

/-- LEAF: Cai 2002 page 604, display 4.13, the evaluation of the double integral: the integral
over alpha in [1/11, 1/3.29] of the integral over beta in [1/3.29, (1 - alpha)/2] of
1/(alpha beta (1 - alpha - beta)) equals the integral of log(2.29 - 3.29/(s + 1))/s from 2.29
to 10. Inner integral by partial fractions in beta, equal to log(3.29 (1 - alpha) - 1)/(1 - alpha)
over alpha; outer by s = (1 - alpha)/alpha. Class MEDIUM. -/
theorem leaf118TwoPS_integral_eval :
    (∫ α in (1 / 11 : ℝ)..(1 / 3.29), ∫ β in (1 / 3.29 : ℝ)..((1 - α) / 2),
        1 / (α * β * (1 - α - β))) =
      ∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s := by
  have hcongr : (∫ α in (1 / 11 : ℝ)..(1 / 3.29), ∫ β in (1 / 3.29 : ℝ)..((1 - α) / 2),
        1 / (α * β * (1 - α - β))) =
      ∫ α in (1 / 11 : ℝ)..(1 / 3.29), Real.log (3.29 * (1 - α) - 1) / (α * (1 - α)) := by
    apply intervalIntegral.integral_congr
    intro α hα
    have hα1 : (1 / 11 : ℝ) ≤ α := by
      rcases Set.mem_uIcc.1 hα with ⟨a, _⟩ | ⟨a, _⟩
      · exact a
      · linarith
    have hα2 : α ≤ (1 / 3.29 : ℝ) := by
      rcases Set.mem_uIcc.1 hα with ⟨_, a⟩ | ⟨a, _⟩
      · exact a
      · linarith
    exact integral_inner_118 α hα1 hα2
  rw [hcongr, integral_outer_118]

/-- The exact statement of `leaf118TwoH_prime_sum` from the two LEAFs of this file, by
rewriting the double integral with `leaf118TwoPS_integral_eval`. CONDITIONAL ON both. -/
theorem leaf118TwoH_prime_sum_of_split : type_of% @leaf118TwoH_prime_sum := by
  intro δ hδ
  obtain ⟨N0, h⟩ := leaf118TwoPS_pnt_double_sum δ hδ
  refine ⟨N0, fun N hN => ?_⟩
  have := h N hN
  rwa [leaf118TwoPS_integral_eval] at this

#print axioms leaf118TwoH_prime_sum_of_split

end LeanLab.Cai2002
