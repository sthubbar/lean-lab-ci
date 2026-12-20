import LeanLab.KumchevLiu2007.SPLIT_left_half_middle_H_by_range
import LeanLab.KumchevLiu2007.SPLIT_left_half_quarter_edge_case3
import LeanLab.KumchevLiu2007.TypeOneEdge870
/-
Kumchev and Liu 2007, P0088, page 10 Lemmas 3.1 and 3.2, the two exponential sum lemmas
that Case 1 and Case 2 of the proof of Lemma 3.4 on page 11 rest on, in the form needed on
the edge [Y - H/4, Y] where the window is cut at n^2 < Y by I2 of display (5), with
y = H/4 and L = log X. The sum over m near M and k of the paper is written with n = mk, so
the coefficient of e(alpha n^2) is the sum over the divisors m of n. burst-20261212 S1-p3.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 10 Lemma 3.1, type I, c = 1, for 1 <= M <= L^B, inside the range
M <= x^(1/4) L^(-B) of the lemma for X large, on the edge [Y - H/4, Y] with the window cut at
n^2 < Y by I2 of display (5), y = H/4. Class HARD. CITED-LEFT: the paper omits the proof and
cites Kumchev reference 14, Lemma 3.1, stated there for the uncut window. -/
theorem edge_lemma31 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M → M ≤ Real.log X ^ B →
        ∀ am : ℕ → ℂ, (∀ m : ℕ, ‖am m‖ ≤ (m.divisors.card : ℝ)) →
        (∀ m : ℕ, am m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) →
        (∫ s in (windowY X ε - H / 4)..(windowY X ε),
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
            (∑ m ∈ n.divisors, am m) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := BlockSplit628.type_one_edge_subinterval A hA
  refine ⟨B0, hB0, ?_⟩
  intro B hB ε hε
  obtain ⟨C, X0, hC, hX0, bound⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hlow _ hHlo hHhi α q a hcop hqP hqQ hclose M hM1 hM2 am ham hsupp
  have hH : 0 < H := by linarith
  exact bound X H hX hlow hHlo hHhi α q a hcop hqP hqQ hclose
    M hM1 hM2 am ham hsupp _ _ le_rfl (by linarith) le_rfl

/-- Formerly a LEAF; PROVED in burst-20261212 S1-p4 from the LEAF edge_lemma32_tau at c = 1.
P0088 page 10 Lemma 3.2, type II, c = 1, for L^B <= M <= y Y^(-1/2) L^(-B), on the
edge [Y - H/4, Y] with the window cut at n^2 < Y by I2 of display (5), y = H/4. Class HARD.
CITED-LEFT: the paper omits the proof and cites Kumchev reference 14, Lemma 3.2, stated
there for the uncut window. -/
theorem edge_lemma32 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, Real.log X ^ B ≤ M → M ≤ H / 4 / Real.sqrt (windowY X ε) / Real.log X ^ B →
        ∀ am : ℕ → ℂ, (∀ m : ℕ, ‖am m‖ ≤ (m.divisors.card : ℝ)) →
        (∀ m : ℕ, am m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) →
        ∀ bk : ℕ → ℂ, (∀ k : ℕ, 1 ≤ k → ‖bk k‖ ≤ (k.divisors.card : ℝ)) →
        (∫ s in (windowY X ε - H / 4)..(windowY X ε),
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
            (∑ m ∈ n.divisors, am m * bk (n / m)) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := edge_lemma32_tau A 1 hA one_pos
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hH hHU hlo hhi α q a hcop hqP hqQ hclose M hM1 hM2 am ham hsupp bk hbk
  exact k X H hX hH hHU hlo hhi α q a hcop hqP hqQ hclose M hM1 hM2 am
    (fun m _ => by rw [Real.rpow_one]; exact ham m) hsupp bk
    (fun k hk => by rw [Real.rpow_one]; exact hbk k (Nat.one_le_iff_ne_zero.mpr hk))

end LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit

#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.edge_lemma32
