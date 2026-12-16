/-
Split of `leaf_case3_lemma33_removal_core` in
`LeanLab.KumchevLiu2007.SPLIT_case3_removal_D`: the Case 3 block with
D < Y^(1/2), the range where the divisor block can meet the square roots
of the window.  The easy parameter, dyadic and support steps are separated
from the finite window comparison that removes the order and product
restrictions.  AI wrote the Lean code.  Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_case3_removal_D

namespace LeanLab.KumchevLiu2007.Eq33RouteD.Case3RemovalD1123

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: Choose the threshold X0 so that the logarithm power 2B is at most
X^(epsilon/4) for every X ≥ X0.  This is the little-o balance used to absorb
the squared cutoff into the power margin of X. -/
theorem leaf_case3_cutoff_balance (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      Real.log X ^ (2 * B) ≤ X ^ (ε / 4) := by
  sorry

/-- LEAF: From the power margin X^(epsilon/4) dominating the squared cutoff,
the written lower and upper bounds on H, and z ≤ Y^(1/6 + epsilon/2), the
single-product cutoff satisfies log X ^ B * z ≤ H / (sqrt Y * log X ^ B). -/
theorem leaf_case3_cutoff_margin (X H B ε z : ℝ) (hX : 1 < X) (hB : 0 < B)
    (hε : 0 < ε) (hlow : X ^ (7 / 18 + ε) ≤ H) (hhigh : H ≤ X ^ (1 - ε))
    (hbal : Real.log X ^ (2 * B) ≤ X ^ (ε / 4))
    (hz2 : 2 < z) (hz : z ≤ windowY X ε ^ (1 / 6 + ε / 2)) :
    Real.log X ^ B * z ≤ H / (Real.sqrt (windowY X ε) * Real.log X ^ B) := by
  sorry

/-- LEAF: Dyadic count for the square window.  For X ≥ exp 3 and epsilon > 0
there is a natural J with floor(sqrt(windowY X epsilon)) + 1 < 2 ^ J and
(J : R) ^ 8 ≤ (log X) ^ 16, absorbing the eighth power of the dyadic loss
into the sixteenth power of the logarithm. -/
theorem leaf_case3_dyadic_log_scale (X ε : ℝ) (hX : Real.exp 3 ≤ X) (hε : 0 < ε) :
    ∃ J : ℕ, ⌊Real.sqrt (windowY X ε)⌋₊ + 1 < 2 ^ J ∧
      (J : ℝ) ^ 8 ≤ Real.log X ^ (16 : ℝ) := by
  sorry

/-- LEAF: Finite window comparison.  On an arbitrary finite set S contained in
{1,...,N} with N + 1 < 2^J and any coefficient sequence c, there are a, b
with |a e| ≤ 1, a supported on P ≤ e < V, and |b v| ≤ tau(v), such that the
window mean square of the restricted double Mobius block is at most
J^8 times the window mean square of the unrestricted bilinear sum
sum_{e | n} a e * b (n / e). -/
theorem leaf_case3_finite_window_core (S : Finset ℕ)
    (N J : ℕ) (hS : ∀ n ∈ S, n ≤ N) (hJ : N + 1 < 2 ^ J)
    (l u H : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u) (c : ℕ → ℂ)
    (P z D V : ℝ) (hP : 1 < P) (hz : 0 < z) (hPV : P * z ≤ V) :
    let E (w : ℕ → ℂ) := ∫ t in l..u,
      ‖∑ n ∈ S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
        w n * c n‖ ^ 2
    ∃ a b : ℕ → ℂ, (∀ e, ‖a e‖ ≤ 1) ∧
      (∀ e : ℕ, ¬(P ≤ (e : ℝ) ∧ (e : ℝ) < V) → a e = 0) ∧
      (∀ v : ℕ, ‖b v‖ ≤ (v.divisors.card : ℝ)) ∧
      E (fun n => ∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
        if (Squarefree e ∧ Squarefree f ∧
            (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
            (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
            D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
            (e : ℝ) < V ∧ ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ V ≤ (e : ℝ) * q)
        then ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
          ((ArithmeticFunction.moebius f : ℤ) : ℂ)
        else 0) ≤ (J : ℝ) ^ 8 * E (fun n => ∑ e ∈ n.divisors, a e * b (n / e)) := by
  sorry

/-- LEAF: Support identity.  If a vanishes outside P ≤ e < V and
V = H / (sqrt Y * P), then the unrestricted divisor sum of a e * b (n / e)
equals its restriction to divisors d with P ≤ d and d * sqrt Y * P ≤ H.
The empty divisor set at n = 0 gives zero on both sides. -/
theorem leaf_case3_support_filter_identity (n : ℕ) (a b : ℕ → ℂ) (P H Y V : ℝ)
    (hP : 1 < P) (hY : 0 < Y) (hV : V = H / (Real.sqrt Y * P))
    (ha : ∀ e : ℕ, ¬(P ≤ (e : ℝ) ∧ (e : ℝ) < V) → a e = 0) :
    (∑ e ∈ n.divisors, a e * b (n / e)) =
    ∑ d ∈ n.divisors.filter (fun d : ℕ => P ≤ (d : ℝ) ∧
      (d : ℝ) * Real.sqrt Y * P ≤ H), a d * b (n / d) := by
  sorry

/-- LEAF: Coefficient bounds at exponent 16.  A unit-bounded sequence
supported on P ≤ e < V is bounded by tau(d)^16, and a sequence bounded by
tau(k) is also bounded by tau(k)^16; at zero both sides force the term to
vanish. -/
theorem leaf_case3_coefficient_bounds (a b : ℕ → ℂ) (P V : ℝ) (hP : 1 < P)
    (ha1 : ∀ e : ℕ, ‖a e‖ ≤ 1)
    (ha0 : ∀ e : ℕ, ¬(P ≤ (e : ℝ) ∧ (e : ℝ) < V) → a e = 0)
    (hb : ∀ k : ℕ, ‖b k‖ ≤ (k.divisors.card : ℝ)) :
    (∀ d : ℕ, ‖a d‖ ≤ (d.divisors.card : ℝ) ^ 16) ∧
      (∀ k : ℕ, ‖b k‖ ≤ (k.divisors.card : ℝ) ^ 16) := by
  sorry

/-- Assembly of the split leaves at the exact target statement. -/
theorem leaf_case3_lemma33_removal_core_split :
    ∃ c0 : ℕ, ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε →
      ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) → ∀ α : ℝ,
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        ∀ D : ℝ, 1 ≤ D → H ≤ D * Real.sqrt (windowY X ε) * Real.log X ^ B →
        H < windowY X ε * Real.log X ^ B →
        D < Real.sqrt (windowY X ε) →
        ∃ w v : ℕ → ℂ, (∀ d : ℕ, ‖w d‖ ≤ (d.divisors.card : ℝ) ^ c0) ∧
          (∀ k : ℕ, ‖v k‖ ≤ (k.divisors.card : ℝ) ^ c0) ∧
        (∫ t in (windowY X ε / 2)..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ e ∈ m.divisors, ∑ f ∈ (m / e).divisors,
              if (Squarefree e ∧ Squarefree f ∧
                  (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
                  (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
                  D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
                  (e : ℝ) < H / (Real.sqrt (windowY X ε) * Real.log X ^ B) ∧
                  ∃ q : ℕ, q.Prime ∧ q ∣ f ∧
                    H / (Real.sqrt (windowY X ε) * Real.log X ^ B) ≤ (e : ℝ) * q)
              then ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
                ((ArithmeticFunction.moebius f : ℤ) : ℂ)
              else 0) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            Real.log X ^ (c0 : ℝ) *
        (∫ t in (windowY X ε / 2)..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ d ∈ m.divisors.filter (fun d : ℕ => Real.log X ^ B ≤ (d : ℝ) ∧
                (d : ℝ) * Real.sqrt (windowY X ε) * Real.log X ^ B ≤ H),
              w d * v (m / d)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) +
            Real.log X ^ (c0 : ℝ) := by
  refine ⟨16, ?_⟩
  intro B hB ε hε
  obtain ⟨X1, hX1, hbal⟩ := leaf_case3_cutoff_balance B hB ε hε
  let X0 : ℝ := max X1 (max 3 (Real.exp 3))
  have hX0 : 2 ≤ X0 := hX1.trans (le_max_left _ _)
  refine ⟨X0, hX0, ?_⟩
  intro X H hX hlow hhigh α z hz2 hz D hD1 hD3 hsmall hDbig
  have hXX1 : X1 ≤ X := (le_max_left _ _).trans hX
  have hXexp : Real.exp 3 ≤ X :=
    (le_max_right 3 (Real.exp 3)).trans (((le_max_right X1 (max 3 (Real.exp 3)))).trans hX)
  have hX3 : 3 ≤ X := by
    have h := hXexp
    have he3 : (3 : ℝ) ≤ Real.exp 3 := by
      have h1 := Real.add_one_le_exp (3 : ℝ)
      linarith [Real.exp_pos (3 : ℝ)]
    linarith
  have hXpos : 0 < X := by linarith
  have hX1gt : 1 < X := by linarith
  have hL3 : 3 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    exact hXexp
  have hL : 0 < Real.log X := by linarith
  have hbalX : Real.log X ^ (2 * B) ≤ X ^ (ε / 4) := hbal X hXX1
  have hmargin :=
    leaf_case3_cutoff_margin X H B ε z hX1gt hB hε hlow hhigh hbalX hz2 hz
  let Y : ℝ := windowY X ε
  let P : ℝ := Real.log X ^ B
  let V : ℝ := H / (Real.sqrt Y * P)
  have hY : 0 < Y := by
    dsimp only [Y]
    unfold windowY
    exact Real.rpow_pos_of_pos hXpos _
  have hP : 1 < P := by
    dsimp only [P]
    exact Real.one_lt_rpow (by linarith) hB
  have hPV : P * z ≤ V := by
    dsimp only [P, V]
    simpa [Y] using hmargin
  obtain ⟨J, hJ, hJ8⟩ := leaf_case3_dyadic_log_scale X ε hXexp hε
  let N : ℕ := ⌊Real.sqrt Y⌋₊
  have hS : ∀ n ∈ squareWindow Y, n ≤ N := by
    intro n hn
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
  have hJ' : N + 1 < 2 ^ J := by
    dsimp only [N, Y]
    exact hJ
  let χ : ℕ → ℂ := fun n => fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  have hYlo : 0 ≤ Y / 2 := by positivity
  have hEnds : Y / 2 ≤ Y := by
    have := hY
    linarith
  obtain ⟨a, b, ha1, hasupp, hb, hcore⟩ :=
    leaf_case3_finite_window_core (squareWindow Y) N J hS hJ' (Y / 2) Y H hYlo hEnds
      χ P z D V hP (by linarith) hPV
  have hfilter : ∀ n : ℕ,
      (∑ e ∈ n.divisors, a e * b (n / e)) =
      ∑ d ∈ n.divisors.filter (fun d : ℕ => P ≤ (d : ℝ) ∧
        (d : ℝ) * Real.sqrt Y * P ≤ H), a d * b (n / d) := by
    intro n
    exact leaf_case3_support_filter_identity n a b P H Y V hP hY rfl hasupp
  have hEeq : (fun n => ∑ e ∈ n.divisors, a e * b (n / e)) =
      (fun n => ∑ d ∈ n.divisors.filter (fun d : ℕ => P ≤ (d : ℝ) ∧
        (d : ℝ) * Real.sqrt Y * P ≤ H), a d * b (n / d)) := by
    funext n
    exact hfilter n
  have hbound := leaf_case3_coefficient_bounds a b P V hP ha1 hasupp hb
  refine ⟨a, b, hbound.1, hbound.2, ?_⟩
  rw [hEeq] at hcore
  have hE_nonneg : 0 ≤ ∫ t in (Y / 2)..Y,
      ‖∑ m ∈ (squareWindow Y).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        (∑ d ∈ m.divisors.filter (fun d : ℕ => P ≤ (d : ℝ) ∧
          (d : ℝ) * Real.sqrt Y * P ≤ H), a d * b (m / d)) * χ m‖ ^ 2 :=
    intervalIntegral.integral_nonneg hEnds (fun _ _ => sq_nonneg _)
  have hstep : (J : ℝ) ^ 8 *
      (∫ t in (Y / 2)..Y,
        ‖∑ m ∈ (squareWindow Y).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (∑ d ∈ m.divisors.filter (fun d : ℕ => P ≤ (d : ℝ) ∧
            (d : ℝ) * Real.sqrt Y * P ≤ H), a d * b (m / d)) * χ m‖ ^ 2) ≤
      Real.log X ^ (16 : ℝ) *
      (∫ t in (Y / 2)..Y,
        ‖∑ m ∈ (squareWindow Y).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (∑ d ∈ m.divisors.filter (fun d : ℕ => P ≤ (d : ℝ) ∧
            (d : ℝ) * Real.sqrt Y * P ≤ H), a d * b (m / d)) * χ m‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hJ8 hE_nonneg
  have hL16 : 0 ≤ Real.log X ^ (16 : ℝ) := Real.rpow_nonneg hL.le _
  refine hcore.trans (hstep.trans ?_)
  exact le_add_of_nonneg_right hL16

end LeanLab.KumchevLiu2007.Eq33RouteD.Case3RemovalD1123

#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.Case3RemovalD1123.leaf_case3_lemma33_removal_core_split
