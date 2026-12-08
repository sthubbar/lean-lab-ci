/-
Split306TwoParamB: the T bounds of BJS Proposition 13 with display 29 at every upper end,
ROUTE BURST S4 burst-20261208, units S4-01 leaf306_T_even_bound and S4-02 leaf306_T_odd_bound.
Bordignon, Johnston and Starichkova, arXiv 2207.09452v6, papers/P0009.pdf, Proposition 13, pages
10 to 14, which is Proposition 2.9 of the journal version, papers/P0009-journal.pdf, page 2512.
The proof sums Lemma 11 over n. Lemma 11 as printed, with display 29 at the single upper end z,
is false at n = 3, see Refute1127Lemma11Printed.lean; Split306TwoParamA.lean states it with
display 29 at every upper end w at most z, which the induction needs. Here the copies of the
τ route of Wire1122cTauT.lean use that Lemma 11, and the T bounds follow with the recomputed
constants 132 and 135 of Wire1122cTauT2.lean for ε at most 1/100000, since the sums of τ_n
exceed the Table 1 constants 106 and 107, see notes/burst-20261122/Cai2002-theorem6-repair.md.
The journal version has the same display 29, Table 1 and display 2.29 as the arXiv version.
Existing statements are not changed. No LEAF and no new definition in this file; the only
LEAF below it is leaf306_stieltjes_tp of Split306TwoParamA.lean, and the LEAFs under
leaf306_display18.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split306TwoParamA
import LeanLab.Cai2002.Wire1122cTauT2

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- The τ route of BJS Proposition 13, pages 10 to 14, upper half, with display 29 at every upper end w at most z. Copy of tau_T_odd_bound_1122c with leaf306_lemma11_tp. CONDITIONAL ON leaf306_stieltjes_tp. -/
theorem tau_T_odd_bound_tp (F f : ℝ → ℝ) (hF : LeanLab.ChenExplicit.IsLinearSieveFns F f)
    (ε : ℝ) (hε : 0 < ε)
    (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (K : ℝ) (hK1 : 1 < K) (hKε : K < 1 + ε)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (C : ℝ) (htau : ∀ N : ℕ,
      ∑ n ∈ (Finset.Icc 1 N).filter Odd, bjsTau306 bjsC306 ε n ≤ C)
    (D : ℝ) (hD : z ≤ D) :
    ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd,
        rosserT306 P g z D n ≤
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
        (F (log D / log z) - 1 +
          ε * C * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) := by
  classical
  set s := log D / log z with hsdef
  have hlogz : 0 < log z := log_pos (by linarith)
  have hs1 : 1 ≤ s := by
    rw [hsdef, le_div_iff₀ hlogz, one_mul]; exact log_le_log (by linarith) hD
  have hV0 := V_nonneg306 P z g hgp
  have hh0 : 0 ≤ LeanLab.ChenExplicit.hSieve s := hSieve_nonneg306 s (by linarith)
  have hcpos : ∀ n, 0 < bjsC306 n := bjsC306_pos
  have hT : ∀ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd, rosserT306 P g z D n ≤
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
        (bjsF306 n s + ε * bjsTau306 bjsC306 ε n * exp 2 * LeanLab.ChenExplicit.hSieve s) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    exact leaf306_lemma11_tp P hP g hg hgp ε hε K hK1 hKε bjsC306 hcpos
      (fun m hm s' hs' => leaf306_display18 m hm s' hs') n hn.1.1 z hz h29 D (by nlinarith) (Or.inl ⟨hn.2, hs1⟩)
  have hf : ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd, bjsF306 n s ≤ F s - 1 := by
    rw [Finset.sum_filter]
    refine sum_le_hasSum _ (fun n _ => ?_) (leaf306_display13_1122c F f hF s hs1)
    split_ifs with ho
    · exact leaf306_fn_nonneg n s (Or.inl ⟨ho, hs1⟩)
    · exact le_refl 0
  have hτ := htau (LeanLab.ChenExplicit.primesBelowIn P z).card
  have hco : 0 ≤ (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * ε * exp 2 *
      LeanLab.ChenExplicit.hSieve s :=
    mul_nonneg (mul_nonneg (mul_nonneg hV0 hε.le) (exp_pos _).le) hh0
  calc _ ≤ ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd, (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
        (bjsF306 n s + ε * bjsTau306 bjsC306 ε n * exp 2 * LeanLab.ChenExplicit.hSieve s) :=
        Finset.sum_le_sum hT
    _ = (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd, bjsF306 n s +
        ((∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * ε * exp 2 *
          LeanLab.ChenExplicit.hSieve s) * ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd, bjsTau306 bjsC306 ε n := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun n _ => by ring)
    _ ≤ (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * (F s - 1) +
        ((∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * ε * exp 2 *
          LeanLab.ChenExplicit.hSieve s) * C :=
        add_le_add (mul_le_mul_of_nonneg_left hf hV0) (mul_le_mul_of_nonneg_left hτ hco)
    _ = _ := by ring

/-- The τ route of BJS Proposition 13, pages 10 to 14, lower half, with display 29 at every upper end w at most z. Copy of tau_T_even_bound_1122c with leaf306_lemma11_tp. CONDITIONAL ON leaf306_stieltjes_tp. -/
theorem tau_T_even_bound_tp (F f : ℝ → ℝ) (hF : LeanLab.ChenExplicit.IsLinearSieveFns F f)
    (ε : ℝ) (hε : 0 < ε)
    (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (K : ℝ) (hK1 : 1 < K) (hKε : K < 1 + ε)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (C : ℝ) (htau : ∀ N : ℕ,
      ∑ n ∈ (Finset.Icc 1 N).filter Even, bjsTau306 bjsC306 ε n ≤ C)
    (D : ℝ) (hD : z ^ 2 ≤ D) :
    ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Even,
        rosserT306 P g z D n ≤
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
        (1 - f (log D / log z) +
          ε * C * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) := by
  classical
  set s := log D / log z with hsdef
  have hlogz : 0 < log z := log_pos (by linarith)
  have hs1 : 2 ≤ s := by
    rw [hsdef, le_div_iff₀ hlogz]
    have h2 : log (z ^ 2) ≤ log D := log_le_log (by positivity) hD
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  have hV0 := V_nonneg306 P z g hgp
  have hh0 : 0 ≤ LeanLab.ChenExplicit.hSieve s := hSieve_nonneg306 s (by linarith)
  have hcpos : ∀ n, 0 < bjsC306 n := bjsC306_pos
  have hT : ∀ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Even, rosserT306 P g z D n ≤
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
        (bjsF306 n s + ε * bjsTau306 bjsC306 ε n * exp 2 * LeanLab.ChenExplicit.hSieve s) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    exact leaf306_lemma11_tp P hP g hg hgp ε hε K hK1 hKε bjsC306 hcpos
      (fun m hm s' hs' => leaf306_display18 m hm s' hs') n hn.1.1 z hz h29 D (by nlinarith) (Or.inr ⟨hn.2, hs1⟩)
  have hf : ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Even, bjsF306 n s ≤ 1 - f s := by
    rw [Finset.sum_filter]
    refine sum_le_hasSum _ (fun n _ => ?_) (leaf306_display14_1122c F f hF s hs1)
    split_ifs with ho
    · exact leaf306_fn_nonneg n s (Or.inr ⟨ho, hs1⟩)
    · exact le_refl 0
  have hτ := htau (LeanLab.ChenExplicit.primesBelowIn P z).card
  have hco : 0 ≤ (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * ε * exp 2 *
      LeanLab.ChenExplicit.hSieve s :=
    mul_nonneg (mul_nonneg (mul_nonneg hV0 hε.le) (exp_pos _).le) hh0
  calc _ ≤ ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Even, (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
        (bjsF306 n s + ε * bjsTau306 bjsC306 ε n * exp 2 * LeanLab.ChenExplicit.hSieve s) :=
        Finset.sum_le_sum hT
    _ = (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Even, bjsF306 n s +
        ((∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * ε * exp 2 *
          LeanLab.ChenExplicit.hSieve s) * ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Even, bjsTau306 bjsC306 ε n := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun n _ => by ring)
    _ ≤ (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * (1 - f s) +
        ((∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * ε * exp 2 *
          LeanLab.ChenExplicit.hSieve s) * C :=
        add_le_add (mul_le_mul_of_nonneg_left hf hV0) (mul_le_mul_of_nonneg_left hτ hco)
    _ = _ := by ring

/-- BJS Proposition 13, pages 10 to 14, upper half, with the recomputed constant 132 in place
of Table 1's C_1 = 106, for ε at most 1/100000, display 29 at every upper end w at most z.
CONDITIONAL ON leaf306_stieltjes_tp and on the LEAFs under leaf306_display18. -/
theorem T_odd_bound132_tp (F f : ℝ → ℝ) (hF : LeanLab.ChenExplicit.IsLinearSieveFns F f)
    (ε : ℝ) (hε : 0 < ε) (hε5 : ε ≤ 1 / 100000)
    (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (K : ℝ) (hK1 : 1 < K) (hKε : K < 1 + ε)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (D : ℝ) (hD : z ≤ D) :
    ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd,
        rosserT306 P g z D n ≤
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
        (F (log D / log z) - 1 +
          ε * 132 * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) :=
  tau_T_odd_bound_tp F f hF ε hε P hP z hz g hg hgp K hK1 hKε h29 132
    (tau_odd_sum_final1122c ε hε hε5) D hD

/-- BJS Proposition 13, pages 10 to 14, lower half, with the recomputed constant 135 in place
of Table 1's C_2 = 107, for ε at most 1/100000, display 29 at every upper end w at most z.
CONDITIONAL ON leaf306_stieltjes_tp and on the LEAFs under leaf306_display18. -/
theorem T_even_bound135_tp (F f : ℝ → ℝ) (hF : LeanLab.ChenExplicit.IsLinearSieveFns F f)
    (ε : ℝ) (hε : 0 < ε) (hε5 : ε ≤ 1 / 100000)
    (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (K : ℝ) (hK1 : 1 < K) (hKε : K < 1 + ε)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (D : ℝ) (hD : z ^ 2 ≤ D) :
    ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Even,
        rosserT306 P g z D n ≤
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
        (1 - f (log D / log z) +
          ε * 135 * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) :=
  tau_T_even_bound_tp F f hF ε hε P hP z hz g hg hgp K hK1 hKε h29 135
    (tau_even_sum_final1122c ε hε hε5) D hD

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.leaf306_lemma11_tp
#print axioms LeanLab.Cai2002.T_odd_bound132_tp
#print axioms LeanLab.Cai2002.T_even_bound135_tp
