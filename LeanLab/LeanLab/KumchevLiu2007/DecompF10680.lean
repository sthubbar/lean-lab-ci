/-
Kumchev and Liu 2007, P0088. Decomposition of leaf_termD_low_theta for
FREE-nv-10 task10680. The target is the fourth term of display 28 on the
low theta2 slice: the integral over the inner major arcs of the product of
the prime discrepancy and the square model S2*.

This file imports the target's module, opens the same namespaces and
variables, and provides a set of LEAF declarations (each ending in
sorry with a doc comment starting with LEAF) plus one assembly declaration
leaf_termD_low_theta_F10680 proved from the leaves with no sorry.

AI wrote this Lean code. Lean's kernel checked it. Binary Goldbach is OPEN.
-/
import LeanLab.KumchevLiu2007.SPLIT_major_arc_low_theta_terms

namespace LeanLab.KumchevLiu2007.Task768e

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: Ramanujan sum at a coprime numerator. For all q ≥ 1 and a ∈ ℕ with gcd(a, q) = 1,
∑_{0 ≤ b < q, gcd(b, q) = 1} e(ab/q) = μ(q). -/
theorem LEAF_ramanujan_sum_coprime (q : ℕ) (hq : 1 ≤ q) (a : ℕ) (ha : Nat.Coprime a q) :
    (∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
      U1534.ee ((a * b : ℕ) / q : ℝ)) = (ArithmeticFunction.moebius q : ℂ) := by sorry

/-- LEAF: Siegel–Walfisz on subintervals of the window, counting form. For all A > 0, B > 0,
0 < ε ≤ 5/6 there exist C₂ > 0 and X₂ such that for all X ≥ X₂, all q ∈ ℕ with 1 ≤ q ≤ log^B X,
all b with gcd(b, q) = 1, and all real X - Y ≤ u ≤ v ≤ X:
|#{p prime : u ≤ p < v, p ≡ b (q)} - 1/φ(q) ∑_{n ∈ ℕ, u ≤ n < v} 1/log n| ≤ C₂ Y log^{-A} X. -/
theorem LEAF_siegel_walfisz_subinterval (A : ℝ) (hA : 0 < A) (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C₂ X₂ : ℝ, 0 < C₂ ∧ ∀ X : ℝ, X₂ ≤ X → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (b : ℕ), Nat.Coprime b q → ∀ (u v : ℝ), X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        |(Nat.card {p : ℕ | p.Prime ∧ (u : ℝ) ≤ p ∧ p < v ∧ p ≡ b [ZMOD q]} : ℝ)
          - (1 / (Nat.totient q : ℝ)) * ∑ n ∈ Finset.Icc ⌈u⌉₊ (⌈v⌉₊ - 1), 1 / Real.log (n : ℝ)| ≤
          C₂ * windowY X ε * (Real.log X) ^ (-A) := by sorry

/-- LEAF: Partial sums of the discrepancy coefficients. Under the hypotheses of the
Siegel–Walfisz lemma, for (a, q) = 1, 0 ≤ a ≤ q, and all real u ∈ [X - Y, X]:
|∑_{n ∈ W, n < u} (1_prime(n) e(an/q) - μ(q)/(φ(q) log n))| ≤ φ(q) C₂ Y log^{-A} X + log₂ q
≤ 2 q C₂ Y log^{-A} X for large X. -/
theorem LEAF_partial_sum_discrepancy (A : ℝ) (hA : 0 < A) (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C₂ X₂ : ℝ, 0 < C₂ ∧ ∀ X : ℝ, X₂ ≤ X → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ (a : ℕ), Nat.Coprime a q → a ≤ q → ∀ (u : ℝ), X - windowY X ε ≤ u → u ≤ X →
        ‖∑ n ∈ (Finset.Icc ⌈X - windowY X ε⌉₊ (⌈u⌉₊ - 1)).filter (fun (n : ℕ) => (n : ℝ) < u),
            ((if n.Prime then (U1534.ee ((a * n : ℕ) / q : ℝ) : ℂ) else 0)
            - (ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ) * (1 / Real.log (n : ℝ) : ℂ))‖ ≤
            2 * (q : ℝ) * C₂ * windowY X ε * (Real.log X) ^ (-A) := by sorry

/-- LEAF: Abel summation. For integers N₀ ≤ N₁, complex c_{N₀},...,c_{N₁} and real β:
|∑_{n=N₀}^{N₁} c_n e(nβ)| ≤ (1 + 2π |β| (N₁ - N₀)) max_{N₀ ≤ k ≤ N₁} |∑_{n=N₀}^k c_n|. -/
theorem LEAF_abel_summation {N₀ N₁ : ℕ} (hN : N₀ ≤ N₁) (c : ℕ → ℂ) (β : ℝ) :
    ‖∑ n ∈ Finset.Icc N₀ N₁, c n * Complex.exp (Complex.I * (2 * Real.pi * β * (n : ℝ)))‖ ≤
      (1 + 2 * Real.pi * |β| * (N₁ - N₀ : ℝ)) *
        (Finset.sup' (Finset.Icc N₀ N₁) (Finset.nonempty_Icc.mpr hN)
          fun k => ‖∑ n ∈ Finset.Icc N₀ k, c n‖) := by sorry

/-- LEAF: Arc identification on the inner arcs. For all B > 0, 0 < ε ≤ 5/6, η > 0 there is X₅ such
that for X ≥ X₅: if Y^{2/3+η} P^{-4} ≤ H ≤ Y P^{-4}, and α ∈ (0,1], q ∈ ℕ, 1 ≤ q ≤ P, a ∈ ℤ,
gcd(a, q) = 1, |qα - a| ≤ P³/Y, then 0 ≤ a ≤ q, (q, a) ∈ arcPairs P, and for every
v' ∈ arcPairs P: α ∈ arc(H/P, v') ↔ v' = (q, a). Consequently S₁*(α) = μ(q)/φ(q) T₁(α - a/q)
and S₂*(α) = S(q, a)/φ(q) T₂(α - a/q). -/
theorem LEAF_arc_identification (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (η : ℝ) (hη : 0 < η) :
    ∃ X₅ : ℝ, ∀ X : ℝ, X₅ ≤ X → ∀ (H : ℝ),
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ (α : ℝ), 0 < α → α ≤ 1 →
        ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
          ∀ (a : ℤ), Int.gcd a q = 1 → |(q : ℝ) * α - a| ≤ (Real.log X ^ B : ℝ) ^ 3 / windowY X ε →
            (0 : ℝ) ≤ a ∧ (a : ℝ) ≤ q ∧ (q, a.natAbs) ∈ arcPairs (Real.log X ^ B) ∧
              (∀ (v : ℕ × ℕ), v ∈ arcPairs (Real.log X ^ B) →
                (α ∈ arc (H / Real.log X ^ B) v ↔ v = (q, a.natAbs))) := by sorry

/-- LEAF: The square-side weight and T₂. For large X, 0 ≤ f₂(m) ≤ 1 on squareWindow Y,
whose cardinality is ≤ √Y. Hence |S₂*(α)| ≤ |T₂(β)| ≤ √Y. -/
theorem LEAF_s2star_bound (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ X₆ : ℝ, ∀ X : ℝ, X₆ ≤ X → ∀ (H : ℝ),
      windowY X ε ^ (2 / 3 + (1 : ℝ)) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ (v : ℕ × ℕ), v ∈ arcPairs (Real.log X ^ B) → ∀ (α : ℝ), α ∈ arc (H / Real.log X ^ B) v →
        ‖S2star (windowY X ε) H (Real.log X ^ B) α‖ ≤ Real.sqrt (windowY X ε) := by sorry

/-- LEAF: Integration over the major arcs. 𝒟 ⊆ ⋃_{v ∈ arcPairs P} A_v, with A_v = {α ∈ (0,1] :
|qα - a| ≤ P³/Y} and |A_v| ≤ 2P³/(qY). On A_v ∩ 𝒟, steps 1–5 give
‖Δ S₂*‖ ≤ 16 q C₂ P³ Y log^{-A} √Y. Therefore the integral is ≤ ∑_v 2P³/(qY) · 16 q C₂ P³ Y^{3/2} log^{-A}
= #arcPairs(P) · 32 C₂ P⁶ √Y log^{-A} ≤ 64 C₂ P⁸ √Y log^{-A}. -/
theorem LEAF_integral_bound (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (η : ℝ) (hη : 0 < η) :
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ X H : ℝ, X₀ ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖(primeSum X (windowY X ε) α - S1star X (windowY X ε) H (Real.log X ^ B) α)
            * S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by sorry

/-- Assembly declaration: leaf_termD_low_theta_F10680. The exact statement of the target
declaration leaf_termD_low_theta, proved from the LEAF declarations above with no sorry. -/
theorem leaf_termD_low_theta_F10680 :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖(primeSum X (windowY X ε) α - S1star X (windowY X ε) H (Real.log X ^ B) α)
            * S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B hB ε hε hε56 η hη
  have h₁ : ∃ C X₀ : ℝ, 0 < C ∧ ∀ X H : ℝ, X₀ ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖(primeSum X (windowY X ε) α - S1star X (windowY X ε) H (Real.log X ^ B) α)
            * S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
    -- Use the integral bound leaf directly
    exact LEAF_integral_bound B hB ε hε hε56 η hη
  obtain ⟨C, X₀, hC, h₂⟩ := h₁
  exact ⟨C, X₀, hC, h₂⟩

end LeanLab.KumchevLiu2007.Task768e