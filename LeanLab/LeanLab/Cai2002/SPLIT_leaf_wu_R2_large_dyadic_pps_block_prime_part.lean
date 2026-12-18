/-
Split of the leaf `leaf_wu_R2_large_dyadic_pps_block_prime_part` into two estimates
according to the size of the prime inner index n.  The inner prime sum is cut at
N = floor(x^(1/4)): the lower prime range n <= N and the upper prime range n > N.
The assembly splits the inner finite sum at N, uses linearity of the l-sum and the
triangle inequality, and adds the two constants.

Three private helper lemmas give the proved trivial per-character reduction used in
both leaf attempts.  The two leaf proofs reduce each character sum to that trivial
bound and stop at the conductor block aggregation, which needs the hybrid large
sieve step of the block argument.  No definitions added. AI wrote the Lean code.
-/
import LeanLab.Cai2002.SPLIT_leaf_wu_R2_large_dyadic_pps

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

private lemma splitBPP_norm_cut {S : Finset ℕ} {u p q : ℕ → ℂ}
    (h : ∀ l ∈ S, u l = p l + q l) :
    ‖∑ l ∈ S, u l‖ ≤ ‖∑ l ∈ S, p l‖ + ‖∑ l ∈ S, q l‖ := by
  have hsum : ∑ l ∈ S, u l = ∑ l ∈ S, p l + ∑ l ∈ S, q l := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l hl => h l hl)
  rw [hsum]
  exact norm_add_le _ _

private lemma splitBPP3_inner_norm_le {f : ℕ} (χ : DirichletCharacter ℂ f) (S : Finset ℕ) :
    ‖∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
      ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum (fun n _ => ?_)
  rw [norm_mul, Complex.norm_real, abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg n)]
  exact mul_le_mul_of_nonneg_left (χ.norm_le_one (n : ZMod f))
    (ArithmeticFunction.vonMangoldt_nonneg n)

private lemma splitBPP3_sum_vonMangoldt_le {S : Finset ℕ} {z : ℝ} (hz : 0 ≤ z)
    (hS : ∀ n ∈ S, (n : ℝ) ≤ z) :
    ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ (S.card : ℝ) * Real.log (z + 2) := by
  have hterm : ∀ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log (z + 2) := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      calc (ArithmeticFunction.vonMangoldt 0 : ℝ) ≤ Real.log ((0 : ℕ) : ℝ) :=
            ArithmeticFunction.vonMangoldt_le_log
        _ = 0 := Real.log_zero
        _ ≤ Real.log (z + 2) := Real.log_nonneg (by linarith)
    · calc (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log ((n : ℕ) : ℝ) :=
            ArithmeticFunction.vonMangoldt_le_log
        _ ≤ Real.log (z + 2) :=
            Real.log_le_log (by exact_mod_cast h0) (by have := hS n hn; linarith)
  calc ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℝ) ≤
      ∑ n ∈ S, Real.log (z + 2) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * Real.log (z + 2) := by rw [Finset.sum_const, smul_eq_mul]

private lemma splitBPP3_inner_norm_le_log {f : ℕ} (χ : DirichletCharacter ℂ f)
    (S : Finset ℕ) (z : ℝ) (hz : 0 ≤ z) (hS : ∀ n ∈ S, (n : ℝ) ≤ z) :
    ‖∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
      ((⌊z⌋₊ + 1 : ℕ) : ℝ) * Real.log (z + 2) := by
  refine le_trans (splitBPP3_inner_norm_le χ S) ?_
  refine le_trans (splitBPP3_sum_vonMangoldt_le hz hS) ?_
  have hsub : S ⊆ Finset.range (⌊z⌋₊ + 1) := by
    intro n hn
    rw [Finset.mem_range]
    refine Nat.cast_lt.mp ?_
    exact lt_trans (hS n hn) (Nat.lt_floor_add_one z)
  gcongr
  exact_mod_cast Finset.card_le_card hsub

open Classical in
/-- LEAF: the lower prime range of one binary logarithm block. The inner prime sum is
restricted to primes n at most floor(x^(1/4)); the conductor block, the dyadic l block
and all parameter bounds are those of the full block estimate. -/
theorem leaf_wu_R2_large_dyadic_pps_block_prime_part_lower_prime :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → (5 * θ - 3) / 2 - ε ≤ 1 / 2 + ε →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
      ∀ j : ℕ, 2 ^ j ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ ((range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                      n.Prime))).filter (fun n => n ≤ ⌊x ^ ((1 : ℝ) / 4)⌋₊),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 6) := by
  intro θ ε A hε hθ1 hθ2 hA hle
  refine ⟨1, by norm_num, 1, by norm_num, 1, by norm_num, 3, ?_⟩
  intro x hx g hg hgs M H Z hMHZ Q' hQ1 hQ2 j hj
  have hxpos : (0 : ℝ) < x := by linarith
  set LL : ℕ := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLL
  set Ncut : ℕ := ⌊x ^ ((1 : ℝ) / 4)⌋₊ with hNcut
  set Lset : (f : ℕ) → DirichletCharacter ℂ f → Finset ℕ :=
    fun f χ => (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j) with hLset
  set InnerP : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ :=
    fun f χ l => ∑ n ∈ ((range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
        ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
          n.Prime))).filter (fun n => n ≤ Ncut),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) with hInnerP
  have hper : ∀ (f : ℕ) (χ : DirichletCharacter ℂ f),
      ‖∑ l ∈ Lset f χ, (g l : ℂ) * χ (l : ZMod f) * InnerP f χ l‖ ≤
        (LL : ℝ) * ((⌊Z f χ + H f χ⌋₊ + 1 : ℕ) : ℝ) * Real.log (Z f χ + H f χ + 2) := by
    intro f χ
    have hZ0 : 0 ≤ Z f χ + H f χ := by
      obtain ⟨_, _, _, hH0, hZ1, _⟩ := hMHZ f χ
      linarith
    have hcardLL : (Finset.card (Icc 1 LL) : ℕ) = LL := by rw [Nat.card_Icc]; omega
    have hstep : ∀ l ∈ Lset f χ,
        ‖(g l : ℂ) * χ (l : ZMod f) * InnerP f χ l‖ ≤
          ((⌊Z f χ + H f χ⌋₊ + 1 : ℕ) : ℝ) * Real.log (Z f χ + H f χ + 2) := by
      intro l _
      have hsplit : ‖(g l : ℂ) * χ (l : ZMod f)‖ = |g l| * ‖χ (l : ZMod f)‖ := by
        rw [norm_mul, Complex.norm_real]
      have hgc : |g l| * ‖χ (l : ZMod f)‖ ≤ 1 :=
        le_trans (mul_le_mul (hg l) (χ.norm_le_one (l : ZMod f)) (abs_nonneg _)
          zero_le_one) (by norm_num)
      have h3 : ‖InnerP f χ l‖ ≤
          ((⌊Z f χ + H f χ⌋₊ + 1 : ℕ) : ℝ) * Real.log (Z f χ + H f χ + 2) := by
        refine splitBPP3_inner_norm_le_log χ _ (Z f χ + H f χ) hZ0 ?_
        intro n hn
        have h4 := Finset.mem_filter.mp hn
        have h5 := Finset.mem_filter.mp h4.1
        rw [Finset.mem_range] at h5
        exact (Nat.cast_le.mpr (by omega)).trans (Nat.floor_le hZ0)
      calc ‖(g l : ℂ) * χ (l : ZMod f) * InnerP f χ l‖ ≤
            ‖(g l : ℂ) * χ (l : ZMod f)‖ * ‖InnerP f χ l‖ := norm_mul_le _ _
        _ ≤ |g l| * ‖χ (l : ZMod f)‖ * ‖InnerP f χ l‖ := by rw [hsplit]
        _ ≤ (1 : ℝ) * ‖InnerP f χ l‖ := mul_le_mul_of_nonneg_right hgc (norm_nonneg _)
        _ ≤ ((⌊Z f χ + H f χ⌋₊ + 1 : ℕ) : ℝ) * Real.log (Z f χ + H f χ + 2) := by
            rw [one_mul]; exact h3
    calc ‖∑ l ∈ Lset f χ, (g l : ℂ) * χ (l : ZMod f) * InnerP f χ l‖ ≤
          ∑ l ∈ Lset f χ, ‖(g l : ℂ) * χ (l : ZMod f) * InnerP f χ l‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ Lset f χ,
            ((⌊Z f χ + H f χ⌋₊ + 1 : ℕ) : ℝ) * Real.log (Z f χ + H f χ + 2) :=
          Finset.sum_le_sum hstep
      _ = (Finset.card (Lset f χ) : ℝ) *
            (((⌊Z f χ + H f χ⌋₊ + 1 : ℕ) : ℝ) * Real.log (Z f χ + H f χ + 2)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (LL : ℝ) * (((⌊Z f χ + H f χ⌋₊ + 1 : ℕ) : ℝ) * Real.log (Z f χ + H f χ + 2)) := by
          gcongr
          exact_mod_cast ((Finset.card_le_card (Finset.filter_subset _ _)).trans hcardLL)
  -- BLOCKED: the conductor block aggregation of hper cannot reach
  -- K * Q' * x ^ θ / log x ^ (A + 6) by elementary bounds.  Even the refined
  -- elementary route with the interval count H / l + 1 per l and the dyadic block
  -- bound with sum of 1 / l at most 1 needs Q' * log x ^ (A + 7) <= K, which
  -- contradicts Q' >= log x ^ r for r > 0 at large x.  The missing input is the
  -- hybrid large sieve step of the block argument.  See the BLOCKED lines in
  -- PROGRESS.md.
  sorry

open Classical in
/-- LEAF: the upper prime range of one binary logarithm block. The inner prime sum is
restricted to primes n strictly above floor(x^(1/4)); the conductor block, the dyadic l
block and all parameter bounds are those of the full block estimate. -/
theorem leaf_wu_R2_large_dyadic_pps_block_prime_part_upper_prime :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → (5 * θ - 3) / 2 - ε ≤ 1 / 2 + ε →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
      ∀ j : ℕ, 2 ^ j ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ ((range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                      n.Prime))).filter (fun n => ¬ n ≤ ⌊x ^ ((1 : ℝ) / 4)⌋₊),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 6) := by
  intro θ ε A hε hθ1 hθ2 hA hle
  refine ⟨1, by norm_num, 1, by norm_num, 1, by norm_num, 3, ?_⟩
  intro x hx g hg hgs M H Z hMHZ Q' hQ1 hQ2 j hj
  have hxpos : (0 : ℝ) < x := by linarith
  set LL : ℕ := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLL
  set Ncut : ℕ := ⌊x ^ ((1 : ℝ) / 4)⌋₊ with hNcut
  set Lset : (f : ℕ) → DirichletCharacter ℂ f → Finset ℕ :=
    fun f χ => (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j) with hLset
  set InnerP : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ :=
    fun f χ l => ∑ n ∈ ((range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
        ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
          n.Prime))).filter (fun n => ¬ n ≤ Ncut),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) with hInnerP
  have hper : ∀ (f : ℕ) (χ : DirichletCharacter ℂ f),
      ‖∑ l ∈ Lset f χ, (g l : ℂ) * χ (l : ZMod f) * InnerP f χ l‖ ≤
        (LL : ℝ) * ((⌊Z f χ + H f χ⌋₊ + 1 : ℕ) : ℝ) * Real.log (Z f χ + H f χ + 2) := by
    intro f χ
    have hZ0 : 0 ≤ Z f χ + H f χ := by
      obtain ⟨_, _, _, hH0, hZ1, _⟩ := hMHZ f χ
      linarith
    have hcardLL : (Finset.card (Icc 1 LL) : ℕ) = LL := by rw [Nat.card_Icc]; omega
    have hstep : ∀ l ∈ Lset f χ,
        ‖(g l : ℂ) * χ (l : ZMod f) * InnerP f χ l‖ ≤
          ((⌊Z f χ + H f χ⌋₊ + 1 : ℕ) : ℝ) * Real.log (Z f χ + H f χ + 2) := by
      intro l _
      have hsplit : ‖(g l : ℂ) * χ (l : ZMod f)‖ = |g l| * ‖χ (l : ZMod f)‖ := by
        rw [norm_mul, Complex.norm_real]
      have hgc : |g l| * ‖χ (l : ZMod f)‖ ≤ 1 :=
        le_trans (mul_le_mul (hg l) (χ.norm_le_one (l : ZMod f)) (abs_nonneg _)
          zero_le_one) (by norm_num)
      have h3 : ‖InnerP f χ l‖ ≤
          ((⌊Z f χ + H f χ⌋₊ + 1 : ℕ) : ℝ) * Real.log (Z f χ + H f χ + 2) := by
        refine splitBPP3_inner_norm_le_log χ _ (Z f χ + H f χ) hZ0 ?_
        intro n hn
        have h4 := Finset.mem_filter.mp hn
        have h5 := Finset.mem_filter.mp h4.1
        rw [Finset.mem_range] at h5
        exact (Nat.cast_le.mpr (by omega)).trans (Nat.floor_le hZ0)
      calc ‖(g l : ℂ) * χ (l : ZMod f) * InnerP f χ l‖ ≤
            ‖(g l : ℂ) * χ (l : ZMod f)‖ * ‖InnerP f χ l‖ := norm_mul_le _ _
        _ ≤ |g l| * ‖χ (l : ZMod f)‖ * ‖InnerP f χ l‖ := by rw [hsplit]
        _ ≤ (1 : ℝ) * ‖InnerP f χ l‖ := mul_le_mul_of_nonneg_right hgc (norm_nonneg _)
        _ ≤ ((⌊Z f χ + H f χ⌋₊ + 1 : ℕ) : ℝ) * Real.log (Z f χ + H f χ + 2) := by
            rw [one_mul]; exact h3
    calc ‖∑ l ∈ Lset f χ, (g l : ℂ) * χ (l : ZMod f) * InnerP f χ l‖ ≤
          ∑ l ∈ Lset f χ, ‖(g l : ℂ) * χ (l : ZMod f) * InnerP f χ l‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ Lset f χ,
            ((⌊Z f χ + H f χ⌋₊ + 1 : ℕ) : ℝ) * Real.log (Z f χ + H f χ + 2) :=
          Finset.sum_le_sum hstep
      _ = (Finset.card (Lset f χ) : ℝ) *
            (((⌊Z f χ + H f χ⌋₊ + 1 : ℕ) : ℝ) * Real.log (Z f χ + H f χ + 2)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (LL : ℝ) * (((⌊Z f χ + H f χ⌋₊ + 1 : ℕ) : ℝ) * Real.log (Z f χ + H f χ + 2)) := by
          gcongr
          exact_mod_cast ((Finset.card_le_card (Finset.filter_subset _ _)).trans hcardLL)
  -- BLOCKED: the conductor block aggregation of hper cannot reach
  -- K * Q' * x ^ θ / log x ^ (A + 6) by elementary bounds.  Even the refined
  -- elementary route with the interval count H / l + 1 per l and the dyadic block
  -- bound with sum of 1 / l at most 1 needs Q' * log x ^ (A + 7) <= K, which
  -- contradicts Q' >= log x ^ r for r > 0 at large x.  The missing input is the
  -- hybrid large sieve step of the block argument.  See the BLOCKED lines in
  -- PROGRESS.md.
  sorry

open Classical in
/-- ASSEMBLY: combine the lower and upper prime range estimates by splitting the inner
prime sum at floor(x^(1/4)), using linearity of the l-sum and the triangle inequality,
and adding the two constants. -/
theorem leaf_wu_R2_large_dyadic_pps_block_prime_part_split :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → (5 * θ - 3) / 2 - ε ≤ 1 / 2 + ε →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
      ∀ j : ℕ, 2 ^ j ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                      n.Prime)),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 6) := by
  intro θ ε A hε hθ1 hθ2 hA hle
  obtain ⟨B1, hB1, r1, hr1, K1, hK1, x1, h1⟩ :=
    leaf_wu_R2_large_dyadic_pps_block_prime_part_lower_prime θ ε A hε hθ1 hθ2 hA hle
  obtain ⟨B2, hB2, r2, hr2, K2, hK2, x2, h2⟩ :=
    leaf_wu_R2_large_dyadic_pps_block_prime_part_upper_prime θ ε A hε hθ1 hθ2 hA hle
  refine ⟨max B1 B2, lt_max_of_lt_left hB1, max r1 r2, lt_max_of_lt_left hr1,
    K1 + K2, by positivity, max (max x1 x2) 3, ?_⟩
  intro x hx g hg hgs M H Z hMHZ Q' hQ1 hQ2 j hj
  have hxa : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  have hlog : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlogpos : 0 < Real.log x := by linarith
  have hlogmono : ∀ a b : ℝ, a ≤ b → Real.log x ^ a ≤ Real.log x ^ b :=
    fun a b hab => Real.rpow_le_rpow_of_exponent_le hlog hab
  have hdiv : ∀ a b : ℝ, a ≤ b →
      x ^ (θ - 1 / 2) / Real.log x ^ b ≤ x ^ (θ - 1 / 2) / Real.log x ^ a :=
    fun a b hab => div_le_div_of_nonneg_left (Real.rpow_nonneg hxpos.le _)
      (Real.rpow_pos_of_pos hlogpos _) (hlogmono a b hab)
  have hMHZ1 : ∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B1 ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨a, b, c', d, e, f'⟩ := hMHZ f χ
    exact ⟨a, b.trans (hdiv _ _ (le_max_left _ _)), c', d, e, f'⟩
  have hMHZ2 : ∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B2 ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨a, b, c', d, e, f'⟩ := hMHZ f χ
    exact ⟨a, b.trans (hdiv _ _ (le_max_right _ _)), c', d, e, f'⟩
  have hQ11 : Real.log x ^ r1 ≤ Q' := (hlogmono _ _ (le_max_left _ _)).trans hQ1
  have hQ12 : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B1 :=
    hQ2.trans (hdiv _ _ (le_max_left _ _))
  have hQ21 : Real.log x ^ r2 ≤ Q' := (hlogmono _ _ (le_max_right _ _)).trans hQ1
  have hQ22 : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B2 :=
    hQ2.trans (hdiv _ _ (le_max_right _ _))
  have key1 := h1 x hxa g hg hgs M H Z hMHZ1 Q' hQ11 hQ12 j hj
  have key2 := h2 x hxb g hg hgs M H Z hMHZ2 Q' hQ21 hQ22 j hj
  set LL : ℕ := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLL
  set Ncut : ℕ := ⌊x ^ ((1 : ℝ) / 4)⌋₊ with hNcut
  set Blk : Finset ℕ := (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)) with hBlk
  set Prim : (f : ℕ) → Finset (DirichletCharacter ℂ f) :=
    fun f => (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive) with hPrim
  set Lset : (f : ℕ) → DirichletCharacter ℂ f → Finset ℕ :=
    fun f χ => (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j) with hLset
  set Inner : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ :=
    fun f χ n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) with hInner
  set Sset : (f : ℕ) → DirichletCharacter ℂ f → ℕ → Finset ℕ :=
    fun f χ l => (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
      ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧ n.Prime)) with hSset
  set Slow : (f : ℕ) → DirichletCharacter ℂ f → ℕ → Finset ℕ :=
    fun f χ l => (Sset f χ l).filter (fun n => n ≤ Ncut) with hSlow
  set Shigh : (f : ℕ) → DirichletCharacter ℂ f → ℕ → Finset ℕ :=
    fun f χ l => (Sset f χ l).filter (fun n => ¬ n ≤ Ncut) with hShigh
  set U : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ :=
    fun f χ l => (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ Sset f χ l, Inner f χ n with hU
  set P : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ :=
    fun f χ l => (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ Slow f χ l, Inner f χ n with hP
  set Q : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ :=
    fun f χ l => (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ Shigh f χ l, Inner f χ n with hQ
  have hinner : ∀ f χ l,
      ∑ n ∈ Sset f χ l, Inner f χ n =
        ∑ n ∈ Slow f χ l, Inner f χ n + ∑ n ∈ Shigh f χ l, Inner f χ n := by
    intro f χ l
    simp only [Slow, Shigh]
    exact (Finset.sum_filter_add_sum_filter_not (Sset f χ l) (fun n : ℕ => n ≤ Ncut)
      (Inner f χ)).symm
  have hu : ∀ f χ l, U f χ l = P f χ l + Q f χ l := by
    intro f χ l
    simp only [U, P, Q]
    rw [hinner f χ l, mul_add]
  have hcut : ∀ f χ,
      ‖∑ l ∈ Lset f χ, U f χ l‖ ≤
        ‖∑ l ∈ Lset f χ, P f χ l‖ + ‖∑ l ∈ Lset f χ, Q f χ l‖ := by
    intro f χ
    exact splitBPP_norm_cut (fun l _ => hu f χ l)
  have hmain :
      ∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, U f χ l‖ ≤
        (∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, P f χ l‖) +
        (∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, Q f χ l‖) := by
    calc
      ∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, U f χ l‖
          ≤ ∑ f ∈ Blk, ∑ χ ∈ Prim f,
              (‖∑ l ∈ Lset f χ, P f χ l‖ + ‖∑ l ∈ Lset f χ, Q f χ l‖) :=
            Finset.sum_le_sum (fun f _ => Finset.sum_le_sum (fun χ _ => hcut f χ))
      _ = (∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, P f χ l‖) +
            (∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, Q f χ l‖) := by
            simp_rw [Finset.sum_add_distrib]
  have hPbound : (∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, P f χ l‖) ≤
      K1 * Q' * x ^ θ / Real.log x ^ (A + 6) := by
    simpa only [Blk, Prim, Lset, LL, Ncut, Slow, Sset, Inner, P] using key1
  have hQbound : (∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖∑ l ∈ Lset f χ, Q f χ l‖) ≤
      K2 * Q' * x ^ θ / Real.log x ^ (A + 6) := by
    simpa only [Blk, Prim, Lset, LL, Ncut, Shigh, Sset, Inner, Q] using key2
  have hK : K1 * Q' * x ^ θ / Real.log x ^ (A + 6) +
      K2 * Q' * x ^ θ / Real.log x ^ (A + 6) =
      (K1 + K2) * Q' * x ^ θ / Real.log x ^ (A + 6) := by ring
  exact hmain.trans ((add_le_add hPbound hQbound).trans hK.le)

#print axioms leaf_wu_R2_large_dyadic_pps_block_prime_part_split

end LeanLab.Cai2002
