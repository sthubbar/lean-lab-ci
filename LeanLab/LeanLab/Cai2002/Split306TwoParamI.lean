import LeanLab.Cai2002.Split306TwoParamG

/-
Split306TwoParamI: the HARD LEAF leaf306_stieltjes_large_tp of Split306TwoParamC.lean, BJS
display 34, PROVED from leaf306_abel_stieltjes_tp of Split306TwoParamAbel306.lean.
ROUTE BURST S9 burst-20261210, unit S9-01.
Bordignon, Johnston and Starichkova, arXiv 2207.09452v6, papers/P0009.pdf, Lemma 11, page 11;
Nathanson, Additive Number Theory: The Classical Bases, Theorem 9.5.
* leaf306_stieltjes_large_tp_proved306: the proof of leaf306_stieltjes_large_tp_live306 of H with
  the PROVED lemma in place of the LEAF; the exact statement of leaf306_stieltjes_large_tp. PROVED.
The Abel summation itself, abel_step_tp306, abel_core_tp306, leaf306_abel_weights_tp and
leaf306_abel_stieltjes_tp, moved down to Split306TwoParamAbel306.lean so that F can cite them.
No new definition, no new LEAF. AI wrote the Lean code. Binary Goldbach is open.
-/

open Finset Real MeasureTheory
noncomputable section
namespace LeanLab.Cai2002


/-- The exact statement of the HARD LEAF leaf306_stieltjes_large_tp of Split306TwoParamC.lean,
BJS display 34 for s ≥ 3. PROVED: the proof of leaf306_stieltjes_large_tp_final306 of
Split306TwoParamF.lean with phi = f_(n-1) + B h and leaf306_abel_stieltjes_tp in place of
the LEAF. -/
theorem leaf306_stieltjes_large_tp_proved306 (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ)
    (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (K : ℝ) (hK1 : 1 < K)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (n : ℕ) (hn : 2 ≤ n) (B : ℝ) (hB : 0 ≤ B) (D : ℝ) (hD0 : 0 < D)
    (hs : 3 ≤ log D / log z) :
    ∑ p ∈ LeanLab.ChenExplicit.primesBelowIn P z,
      g p * (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
        (bjsF306 (n - 1) (log (D / (p : ℝ)) / log (p : ℝ)) +
          B * LeanLab.ChenExplicit.hSieve (log (D / (p : ℝ)) / log (p : ℝ))) ≤
      (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q)) *
        ((K - 1) * (bjsF306 (n - 1) (log D / log z - 1) +
            B * LeanLab.ChenExplicit.hSieve (log D / log z - 1)) +
          K / (log D / log z) * ∫ t in Set.Ioi (log D / log z),
            (bjsF306 (n - 1) (t - 1) + B * LeanLab.ChenExplicit.hSieve (t - 1))) := by
  have hdom : ∀ x : ℝ, 2 ≤ x → (Odd (n - 1) ∧ 1 ≤ x) ∨ (Even (n - 1) ∧ 2 ≤ x) := fun x hx => by
    rcases Nat.even_or_odd (n - 1) with he | ho
    · exact Or.inr ⟨he, hx⟩
    · exact Or.inl ⟨ho, by linarith⟩
  have hint_f := fshift_integrable_tp306 (n - 1) (by omega) (log D / log z) hs
  have hint_h := leaf306_hshift_integrable (log D / log z) (by linarith)
  exact leaf306_abel_stieltjes_tp P hP z hz g hgp K hK1 h29
    (fun x => bjsF306 (n - 1) x + B * LeanLab.ChenExplicit.hSieve x)
    (fun x y hx hxy => add_le_add (fn_antitone_tp306 (n - 1) (by omega) x y (hdom x hx) hxy)
      (mul_le_mul_of_nonneg_left (hSieve_antitone_tp306_split x y (by linarith) hxy) hB))
    (fun x hx => add_nonneg (leaf306_fn_nonneg (n - 1) x (hdom x hx))
      (mul_nonneg hB (hSieve_nonneg306 x (by linarith))))
    D hD0 hs (hint_f.add (hint_h.const_mul B))

/-- Check, not a new statement: same type as the HARD LEAF of Split306TwoParamC.lean. -/
example : (type_of% @leaf306_stieltjes_large_tp) = (type_of% @leaf306_stieltjes_large_tp_proved306) :=
  rfl

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.leaf306_abel_stieltjes_tp
#print axioms LeanLab.Cai2002.leaf306_stieltjes_large_tp_proved306
