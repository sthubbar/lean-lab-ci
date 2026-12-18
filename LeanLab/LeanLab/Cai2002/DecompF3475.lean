/-
Decomposition of `leaf306_T_odd_bound` for the odd-indexed Rosser bound.

The assembly keeps the target statement exactly. It splits the estimate into the finite
odd main-term sum and the remaining error budget. The second leaf is the analytic
estimate still to be discharged.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split306Theorem6

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Step one of the odd Rosser bound. For every finite cutoff and every scale at
least one, the sum of the odd finite-sieve main terms is at most the linear-sieve value
`F s - 1`. -/
theorem leaf306_F3475_main_sum (F f : ℝ → ℝ)
    (hF : LeanLab.ChenExplicit.IsLinearSieveFns F f)
    (N : ℕ) (s : ℝ) (hs : 1 ≤ s) :
    ∑ n ∈ (Finset.Icc 1 N).filter Odd, bjsF306 n s ≤ F s - 1 := by
  rw [Finset.sum_filter]
  refine sum_le_hasSum _ (fun n _ => ?_) (leaf306_display13 F f hF s hs)
  split_ifs with ho
  · exact leaf306_fn_nonneg n s (Or.inl ⟨ho, hs⟩)
  · exact le_refl 0

/-- Every row of Table 1 has C₁ at least 3, so the error `ε * 3 * exp 2 * h(s)` of the
n = 1 base leaf `leaf306_lemma11_base` fits under the row budget `ε * C₁ * exp 2 * h(s)`. -/
theorem table1_C1_ge306 (k C₁ C₂ : ℕ)
    (hrow : (k, C₁, C₂) ∈ LeanLab.ChenExplicit.table1) : 3 ≤ C₁ := by
  unfold LeanLab.ChenExplicit.table1 at hrow
  simp at hrow
  omega

/-- LEAF: Step two of the odd Rosser bound. The odd Rosser terms are at most their
finite main terms plus the table error budget `ε C₁ e² h(s)`. -/
theorem leaf306_F3475_error_budget
    (F f : ℝ → ℝ) (hF : LeanLab.ChenExplicit.IsLinearSieveFns F f)
    (k C₁ C₂ : ℕ) (hrow : (k, C₁, C₂) ∈ LeanLab.ChenExplicit.table1)
    (ε : ℝ) (hε : 0 < ε) (hεk : ε ≤ 1 / (k : ℝ))
    (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative)
    (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (K : ℝ) (hK1 : 1 < K) (hKε : K < 1 + ε)
    (h29 : ∀ u : ℝ, 1 < u → u < z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log z / log u))
    (D : ℝ) (hD : z ≤ D) :
    ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd,
        rosserT306 P g z D n ≤
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
          (∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd,
            bjsF306 n (log D / log z)) +
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
        (ε * C₁ * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) := by
  classical
  set s : ℝ := log D / log z with hsdef
  set F : Finset ℕ :=
    (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd with hFdef
  have hlogz : 0 < log z := log_pos (by linarith)
  have hs1 : 1 ≤ log D / log z := by
    rw [le_div_iff₀ hlogz, one_mul]
    exact log_le_log (by linarith) hD
  have hV0 : 0 ≤ ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p) :=
    V_nonneg306 P z g hgp
  have hD0 : 0 < D := by linarith
  have hC1 : 3 ≤ C₁ := table1_C1_ge306 k C₁ C₂ hrow
  have hC1' : (3 : ℝ) ≤ (C₁ : ℝ) := by exact_mod_cast hC1
  -- the n = 1 Rosser term against its main term and a 3 ε slice of the budget
  have hT1 : rosserT306 P g z D 1 ≤
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
        (bjsF306 1 s + ε * 3 * exp 2 * LeanLab.ChenExplicit.hSieve s) := by
    have h := leaf306_lemma11_base P hP z hz g hg hgp ε hε K hK1 hKε h29 D hD0 hs1
    rwa [← hsdef] at h
  by_cases hN2 : (LeanLab.ChenExplicit.primesBelowIn P z).card ≤ 2
  · -- At most two sieving primes: the only odd index is n = 1, and the base leaf
    -- leaf306_lemma11_base closes the case against the Table 1 budget.
    have hFsub : F ⊆ {1} := by
      intro n hn
      rw [hFdef, Finset.mem_filter, Finset.mem_Icc] at hn
      rcases Nat.lt_or_ge n 2 with h1 | h1
      · omega
      · have hmod : n % 2 = 1 := Nat.odd_iff.mp hn.2.2
        omega
    rcases Finset.subset_singleton_iff.mp hFsub with hF0 | hF1
    · rw [hF0]
      simp only [Finset.sum_empty, mul_zero, add_zero]
      exact mul_nonneg hV0 (mul_nonneg
        (mul_nonneg (mul_nonneg hε.le (Nat.cast_nonneg _)) (exp_pos _).le)
        (hSieve_nonneg306 s (by linarith)))
    · rw [hF1]
      simp only [Finset.sum_singleton]
      have h3e : ε * 3 ≤ ε * (C₁ : ℝ) := mul_le_mul_of_nonneg_right hC1' hε.le
      calc rosserT306 P g z D 1 ≤
          (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
            (bjsF306 1 s + ε * 3 * exp 2 * LeanLab.ChenExplicit.hSieve s) := hT1
        _ = (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * bjsF306 1 s +
            (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
              (ε * 3 * exp 2 * LeanLab.ChenExplicit.hSieve s) := by ring
        _ ≤ (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * bjsF306 1 s +
            (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
              (ε * (C₁ : ℝ) * exp 2 * LeanLab.ChenExplicit.hSieve s) :=
          add_le_add_left (mul_le_mul_of_nonneg_left h3e hV0) _
        _ = _ := rfl
  · -- At least three sieving primes: the n = 1 term is discharged by the base leaf, and
    -- the odd indices n ≥ 3 carry the finite Rosser comparison still to be proved.
    push_neg at hN2
    have h1F : 1 ∈ F := by
      rw [hFdef]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩, by decide⟩
    have hLsplit : ∑ n ∈ F, rosserT306 P g z D n
        = rosserT306 P g z D 1 + ∑ n ∈ Finset.erase F 1, rosserT306 P g z D n := by
      rw [← Finset.insert_erase h1F, Finset.sum_insert (by simp)]
      ring
    have hRsplit : ∑ n ∈ F, bjsF306 n s
        = bjsF306 1 s + ∑ n ∈ Finset.erase F 1, bjsF306 n s := by
      rw [← Finset.insert_erase h1F, Finset.sum_insert (by simp)]
      ring
    have hcore : ∑ n ∈ Finset.erase F 1, rosserT306 P g z D n ≤
        (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
            (∑ n ∈ Finset.erase F 1, bjsF306 n s) +
          (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
            (ε * ((C₁ - 3 : ℕ) : ℝ) * exp 2 * LeanLab.ChenExplicit.hSieve s) := by
      -- The finite Rosser comparison for the odd indices n ≥ 3, the analytic core of
      -- BJS Lemma 11 past the base case. Open in this run.
      sorry
    have hpos2 : 0 ≤ exp 2 * LeanLab.ChenExplicit.hSieve s :=
      mul_nonneg (exp_pos _).le (hSieve_nonneg306 s (by linarith))
    have h3e : ε * 3 ≤ ε * (C₁ : ℝ) := mul_le_mul_of_nonneg_right hC1' hε.le
    have hAB : ε * 3 * exp 2 * LeanLab.ChenExplicit.hSieve s
        ≤ ε * (C₁ : ℝ) * exp 2 * LeanLab.ChenExplicit.hSieve s := by
      nlinarith [hpos2]
    have hCs : ε * 3 * exp 2 * LeanLab.ChenExplicit.hSieve s +
        ε * ((C₁ - 3 : ℕ) : ℝ) * exp 2 * LeanLab.ChenExplicit.hSieve s
        = ε * (C₁ : ℝ) * exp 2 * LeanLab.ChenExplicit.hSieve s := by
      push_cast
      ring
    have hVc : (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
          (ε * 3 * exp 2 * LeanLab.ChenExplicit.hSieve s) +
        (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
          (ε * ((C₁ - 3 : ℕ) : ℝ) * exp 2 * LeanLab.ChenExplicit.hSieve s)
        = (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
          (ε * (C₁ : ℝ) * exp 2 * LeanLab.ChenExplicit.hSieve s) := by
      rw [← mul_add, hCs]
    have e1 : (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
          (bjsF306 1 s + ε * 3 * exp 2 * LeanLab.ChenExplicit.hSieve s)
        = (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * bjsF306 1 s +
          (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
            (ε * 3 * exp 2 * LeanLab.ChenExplicit.hSieve s) := by ring
    have e2 : (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
          (bjsF306 1 s + ∑ n ∈ Finset.erase F 1, bjsF306 n s)
        = (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) * bjsF306 1 s +
          (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
            (∑ n ∈ Finset.erase F 1, bjsF306 n s) := by ring
    rw [hLsplit, hRsplit]
    linarith [hT1, hcore, e1, e2, hVc, mul_le_mul_of_nonneg_left hAB hV0]

/-- The odd-indexed Rosser bound, assembled from the finite main-term estimate and the
error-budget estimate. -/
theorem leaf306_T_odd_bound_F3475 (F f : ℝ → ℝ) (hF : LeanLab.ChenExplicit.IsLinearSieveFns F f)
    (k C₁ C₂ : ℕ) (hrow : (k, C₁, C₂) ∈ LeanLab.ChenExplicit.table1)
    (ε : ℝ) (hε : 0 < ε) (hεk : ε ≤ 1 / (k : ℝ))
    (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (K : ℝ) (hK1 : 1 < K) (hKε : K < 1 + ε)
    (h29 : ∀ u : ℝ, 1 < u → u < z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log z / log u))
    (D : ℝ) (hD : z ≤ D) :
    ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd,
        rosserT306 P g z D n ≤
      (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
        (F (log D / log z) - 1 +
          ε * C₁ * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) := by
  have hlogz : 0 < log z := log_pos (by linarith)
  have hs : 1 ≤ log D / log z := by
    rw [le_div_iff₀ hlogz, one_mul]
    exact log_le_log (by linarith) hD
  have hmain := leaf306_F3475_main_sum F f hF
    (LeanLab.ChenExplicit.primesBelowIn P z).card (log D / log z) hs
  have herr := leaf306_F3475_error_budget F f hF k C₁ C₂ hrow ε hε hεk P hP z hz
    g hg hgp K hK1 hKε h29 D hD
  have hV : 0 ≤ ∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p) :=
    V_nonneg306 P z g hgp
  calc
    ∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd,
        rosserT306 P g z D n ≤
        (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
            (∑ n ∈ (Finset.Icc 1 (LeanLab.ChenExplicit.primesBelowIn P z).card).filter Odd,
              bjsF306 n (log D / log z)) +
          (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
            (ε * C₁ * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) := herr
    _ ≤ (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
            (F (log D / log z) - 1) +
          (∏ p ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g p)) *
            (ε * C₁ * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) :=
      add_le_add (mul_le_mul_of_nonneg_left hmain hV) (le_refl _)
    _ = _ := by ring

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.leaf306_T_odd_bound_F3475
