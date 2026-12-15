import LeanLab.KumchevLiu2007.SPLIT_left_half_middle_H_quarters
/-
Kumchev and Liu 2007, P0088. The two inputs of Case 3 of the proof of Lemma 3.4, pages 10
to 12, on the edge [Y - H/4, Y] where the window is cut at n^2 < Y by I2 of display (5),
y = H/4, L = log X, V = y Y^(-1/2) L^(-B): Lemma 3.2 with coefficients bounded by tau^c, and
the use of Lemma 3.3 that removes the summation conditions after the factorisation of page 12.
Sums over m near M and k are written with n = mk. burst-20261212 S1-p4.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 10 Lemma 3.2, type II, |a_m| <= tau(m)^c and |b_k| <= tau(k)^c, for
L^B <= M <= y Y^(-1/2) L^(-B), on the edge [Y - H/4, Y] with the window cut at n^2 < Y by I2
of display (5), y = H/4. Class HARD. CITED-LEFT: the paper omits the proof and cites Kumchev
reference 14, Lemma 3.2, stated there for the uncut window. -/
theorem edge_lemma32_tau (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, Real.log X ^ B ≤ M → M ≤ H / 4 / Real.sqrt (windowY X ε) / Real.log X ^ B →
        ∀ am : ℕ → ℂ, (∀ m : ℕ, m ≠ 0 → ‖am m‖ ≤ (m.divisors.card : ℝ) ^ c) →
        (∀ m : ℕ, am m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) →
        ∀ bk : ℕ → ℂ, (∀ k : ℕ, k ≠ 0 → ‖bk k‖ ≤ (k.divisors.card : ℝ) ^ c) →
        (∫ s in (windowY X ε - H / 4)..(windowY X ε),
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
            (∑ m ∈ n.divisors, am m * bk (n / m)) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  sorry

/-- LEAF: P0088 page 12, Case 3 of the proof of Lemma 3.4, the use of Lemma 3.3, Kumchev
reference 12 Lemma 2.7, on the edge [Y - H/4, Y] with the window cut at n^2 < Y by I2 of
display (5), y = H/4, V = y Y^(-1/2) L^(-B). Left side: display 42 with M = 1 over n = e f k,
e = d1 p, f = p' d2, as in Lemma34Case3General1122.block_eq_case3. Right side: L^c times the
Lemma 3.2 shaped integral in v = pd1 near one dyadic M in L^B to V and u = kp'd2, plus L^c;
the dyadic split is paid by L^c and the coefficients, bounded by tau^c, are chosen before the
integral over s. Class HARD. CITED-LEFT on Lemma 3.3, Kumchev reference 12 Lemma 2.7. -/
theorem edge_case3_lemma33 :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε →
      ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        ∀ D : ℝ, H / 4 / Real.sqrt (windowY X ε) / Real.log X ^ B ≤ D →
        ∃ M : ℝ, Real.log X ^ B ≤ M ∧ M ≤ H / 4 / Real.sqrt (windowY X ε) / Real.log X ^ B ∧
        ∃ am bk : ℕ → ℂ, (∀ m : ℕ, m ≠ 0 → ‖am m‖ ≤ (m.divisors.card : ℝ) ^ c0) ∧
          (∀ m : ℕ, am m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) ∧
          (∀ k : ℕ, k ≠ 0 → ‖bk k‖ ≤ (k.divisors.card : ℝ) ^ c0) ∧
        (∫ s in (windowY X ε - H / 4)..(windowY X ε),
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
            (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
              if (Squarefree e ∧ Squarefree f ∧
                  (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
                  (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
                  D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
                  (e : ℝ) < H / 4 / Real.sqrt (windowY X ε) / Real.log X ^ B ∧
                  ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ H / 4 / Real.sqrt (windowY X ε) / Real.log X ^ B ≤ (e : ℝ) * q)
              then ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
                ((ArithmeticFunction.moebius f : ℤ) : ℂ)
              else 0) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
          Real.log X ^ c0 *
          (∫ s in (windowY X ε - H / 4)..(windowY X ε),
          ‖∑ n ∈ (squareWindow (windowY X ε)).filter
              (fun n : ℕ => s < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ s + H / 4),
            (∑ m ∈ n.divisors, am m * bk (n / m)) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) +
          Real.log X ^ c0 := by
  -- First step of the comparison: every Mobius factor has complex norm at most one.
  have hμ : ∀ n : ℕ, ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
    intro n
    rw [Complex.norm_intCast]
    simpa [Complex.norm_real, Real.norm_eq_abs] using ArithmeticFunction.abs_moebius_le_one n
  -- The remaining step must reindex the dyadic factors and compare the
  -- structured convolution with the Lemma 3.2 convolution.  The in-tree
  -- general Case 3 leaf has the corresponding squarefree factorisation but
  -- does not provide the cited removal of the p'-condition.
  sorry

end LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit
