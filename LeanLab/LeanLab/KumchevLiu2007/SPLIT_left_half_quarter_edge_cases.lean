import LeanLab.KumchevLiu2007.SPLIT_left_half_middle_H_quarters
import LeanLab.KumchevLiu2007.Prep1122KLLemma34Cases
import LeanLab.KumchevLiu2007.SPLIT_left_half_quarter_edge_lemmas
/-
Kumchev and Liu 2007, P0088. Split of the LEAF quarter_piece_edge, the window cut at
n^2 < Y by I2 of display (5) on [Y - H/4, Y], along the proof of Lemma 3.4 on pages 11
and 12: the Moebius expansion of Phi, the dyadic cut of d, and display 42 in the three
cases. Here x = Y/2 scale, y = H/4, L = log X. burst-20261212 S1-p2.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- PROVED. P0088 page 11, Case 1 and Case 2: the sum of mu of d over the admissible divisors
d of n near D is the sum over all divisors m of n of the coefficient a_m equal to mu of m on
the admissible m near D and 0 elsewhere, the a_m of Lemmas 3.1 and 3.2 with M = D. -/
theorem edge_coef_eq (z D : ℝ) (n : ℕ) :
    (∑ d ∈ (n.divisors.filter
        (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
        (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
      ((ArithmeticFunction.moebius d : ℤ) : ℂ)) =
    ∑ m ∈ n.divisors, (if (Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) < z) ∧
        (D ≤ (m : ℝ) ∧ (m : ℝ) < 2 * D)
      then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) := by
  rw [Finset.filter_filter, Finset.sum_filter]

/-- PROVED. The coefficient of edge_coef_eq is bounded by tau(m), as |mu| <= 1 and m is
squarefree, so nonzero, where it is nonzero, and vanishes off M = D <= m < 2D. -/
theorem edge_coef_bound (z D : ℝ) (m : ℕ) :
    ‖(if (Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) < z) ∧
        (D ≤ (m : ℝ) ∧ (m : ℝ) < 2 * D)
      then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0)‖ ≤ (m.divisors.card : ℝ) ∧
    ((if (Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) < z) ∧
        (D ≤ (m : ℝ) ∧ (m : ℝ) < 2 * D)
      then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) ≠ 0 →
      D ≤ (m : ℝ) ∧ (m : ℝ) < 2 * D) := by
  constructor
  · split_ifs with h
    · have hm0 : m ≠ 0 := by
        rintro rfl
        exact not_squarefree_zero h.1.1
      have h1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
        have : 0 < m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm0⟩
        exact_mod_cast this
      rw [Complex.norm_intCast]
      exact le_trans (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one) h1
    · simp
  · intro hne
    by_contra hc
    exact hne (by rw [if_neg fun h => hc h.2])

/-- Formerly a LEAF; PROVED in burst-20261212 S1-p3 from the LEAF edge_lemma31, the paper's
reduction of Case 1 to Lemma 3.1 with a_m = mu(m) on the admissible m near D. P0088 page 11, display 42 in Case 1, D at most L^B, for M = 1 and a_1 = 1 with
n = kd, on the edge [Y - H/4, Y] where the window is cut at n^2 < Y by I2 of display (5),
y = H/4. The paper derives Case 1 from Lemma 3.1 with the convolution b_r of mu of d over
d near D, d dividing Pi of z. Class HARD. CITED-LEFT on Lemma 3.1, Kumchev reference 14. -/
theorem edge_case_one (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        ∀ D : ℝ, 1 ≤ D → D ≤ Real.log X ^ B →
        (∫ s in (windowY X ε - H / 4)..(windowY X ε),
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
            (∑ d ∈ (n.divisors.filter
                (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
                (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
              ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := edge_lemma31 A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hH hHU hlo hhi α q a hcop hqP hqQ hclose z hz2 hz D hD1 hD2
  have hk := k X H hX hH hHU hlo hhi α q a hcop hqP hqQ hclose D hD1 hD2
    (fun m => if (Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) < z) ∧
        (D ≤ (m : ℝ) ∧ (m : ℝ) < 2 * D)
      then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0)
    (fun m => (edge_coef_bound z D m).1) (fun m => (edge_coef_bound z D m).2)
  refine le_trans (le_of_eq ?_) hk
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [Finset.sum_congr rfl fun n _ => by rw [edge_coef_eq z D n]]

/-- Formerly a LEAF; PROVED in burst-20261212 S1-p3 from the LEAF edge_lemma32, the paper's
reduction of Case 2 to Lemma 3.2 with a_m = mu(m) on the admissible m near D and b_k = 1. P0088 page 11, display 42 in Case 2, D from L^B to y Y^(-1/2) L^(-B), for M = 1
and a_1 = 1 with n = kd, on the edge [Y - H/4, Y] where the window is cut at n^2 < Y by I2
of display (5), y = H/4. The paper derives Case 2 from Lemma 3.2 with coefficients mu of d
on d near D, d dividing Pi of z, and b_r = 1. Class HARD. CITED-LEFT on Lemma 3.2,
Kumchev reference 14. -/
theorem edge_case_two (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        ∀ D : ℝ, Real.log X ^ B ≤ D → D ≤ H / 4 / Real.sqrt (windowY X ε) / Real.log X ^ B →
        (∫ s in (windowY X ε - H / 4)..(windowY X ε),
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
            (∑ d ∈ (n.divisors.filter
                (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
                (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
              ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := edge_lemma32 A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hH hHU hlo hhi α q a hcop hqP hqQ hclose z hz2 hz D hD1 hD2
  have hk := k X H hX hH hHU hlo hhi α q a hcop hqP hqQ hclose D hD1 hD2
    (fun m => if (Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) < z) ∧
        (D ≤ (m : ℝ) ∧ (m : ℝ) < 2 * D)
      then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0)
    (fun m => (edge_coef_bound z D m).1) (fun m => (edge_coef_bound z D m).2)
    (fun _ => (1 : ℂ)) (fun k hk => by
      have : 0 < k.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      simpa using (show (1 : ℝ) ≤ (k.divisors.card : ℝ) by exact_mod_cast this))
  refine le_trans (le_of_eq ?_) hk
  refine intervalIntegral.integral_congr fun s _ => ?_
  try simp only [mul_one]
  rw [Finset.sum_congr rfl fun n _ => by rw [edge_coef_eq z D n]]

/-- LEAF: P0088 pages 11 and 12, display 42 in Case 3, D at least V = y Y^(-1/2) L^(-B),
for M = 1 and a_1 = 1 with n = kd, on the edge [Y - H/4, Y] where the window is cut at
n^2 < Y by I2 of display (5), y = H/4. The paper factors d = p1 ... pr at the unique s with
L^B at most z^(-1) V at most p1 ... ps at most V at most p1 ... ps+1, removes the conditions
by Lemma 3.3 and ends with Lemma 3.2 in u = mkp'd2 and v = pd1. Class HARD. CITED-LEFT on
Lemma 3.3, Kumchev reference 12 Lemma 2.7, and Lemma 3.2, Kumchev reference 14. -/
theorem edge_case_three (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        ∀ D : ℝ, H / 4 / Real.sqrt (windowY X ε) / Real.log X ^ B ≤ D →
        (∫ s in (windowY X ε - H / 4)..(windowY X ε),
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
            (∑ d ∈ (n.divisors.filter
                (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
                (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
              ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  sorry

end LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit

#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.edge_case_one
#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.edge_case_two
#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.edge_coef_eq
#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.edge_coef_bound
