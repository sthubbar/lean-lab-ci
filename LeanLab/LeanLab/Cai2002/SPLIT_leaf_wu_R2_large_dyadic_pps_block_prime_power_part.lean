/-
Split of the nonprime part of one dyadic block.

The inner sum is cut into prime squares and the remaining nonprime indices.  The two
estimates have the same final logarithmic saving and are added in the assembly.

No definitions added.
-/
import LeanLab.Cai2002.SPLIT_leaf_wu_R2_large_dyadic_pps

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

open Classical in
private lemma ppsPart_sum_prime_square_cut (R : Finset ℕ) (P : ℕ → Prop)
    [DecidablePred P] (w : ℕ → ℂ) :
    ∑ n ∈ R.filter (fun n => P n ∧ ¬ n.Prime), w n =
      (∑ n ∈ R.filter (fun n => P n ∧ ∃ p : ℕ, p.Prime ∧ n = p ^ 2), w n) +
      ∑ n ∈ R.filter (fun n => P n ∧ ¬ n.Prime ∧
        ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2), w n := by
  let s := R.filter (fun n => P n ∧ ¬ n.Prime)
  have hsplit := Finset.sum_filter_add_sum_filter_not s
    (fun n : ℕ => ∃ p : ℕ, p.Prime ∧ n = p ^ 2) w
  have hsq : s.filter (fun n : ℕ => ∃ p : ℕ, p.Prime ∧ n = p ^ 2) =
      R.filter (fun n => P n ∧ ∃ p : ℕ, p.Prime ∧ n = p ^ 2) := by
    ext n
    simp only [s, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hnR, hP, hnp⟩, hsq⟩
      exact ⟨hnR, hP, hsq⟩
    · rintro ⟨hnR, hP, p, hp, hn⟩
      refine ⟨⟨hnR, hP, ?_⟩, ⟨p, hp, hn⟩⟩
      rw [hn]
      exact Nat.Prime.not_prime_pow (by norm_num)
  have hhi : s.filter (fun n : ℕ => ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2) =
      R.filter (fun n => P n ∧ ¬ n.Prime ∧
        ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2) := by
    ext n
    simp only [s, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hnR, hP, hnp⟩, hnsq⟩
      exact ⟨hnR, hP, hnp, hnsq⟩
    · rintro ⟨hnR, hP, hnp, hnsq⟩
      exact ⟨⟨hnR, hP, hnp⟩, hnsq⟩
  change ∑ n ∈ s, w n = _
  rw [← hsq, ← hhi]
  exact hsplit.symm

open Classical in
/-- LEAF: Separate the nonprime inner indices into prime squares and the remaining
indices.  This finite decomposition and the triangle inequality reduce the full norm
sum to the two restricted norm sums below. -/
theorem leaf_wu_R2_large_dyadic_pps_block_prime_power_part_prime_square_cut
    (θ ε : ℝ) (x : ℝ) (g : ℕ → ℝ)
    (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ)
    (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ) (Q' : ℝ) (j : ℕ) :
    ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                      ¬ n.Prime)),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
      (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                      ∃ p : ℕ, p.Prime ∧ n = p ^ 2)),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) +
      (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                      ¬ n.Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2)),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) := by
  classical
  calc
    ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
            ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
              (g l : ℂ) * χ (l : ZMod f) *
              ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                  ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                    ¬ n.Prime)),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
            (‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
              (g l : ℂ) * χ (l : ZMod f) *
              ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                  ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                    ∃ p : ℕ, p.Prime ∧ n = p ^ 2)),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
            ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
              (g l : ℂ) * χ (l : ZMod f) *
              ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                  ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                    ¬ n.Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2)),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) := by
      apply Finset.sum_le_sum
      intro f hf
      apply Finset.sum_le_sum
      intro χ hχ
      have hdecomp :
          (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
              (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                  ¬ n.Prime)),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) =
          (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
              (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                  ∃ p : ℕ, p.Prime ∧ n = p ^ 2)),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) +
          ∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
              (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                  ¬ n.Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2)),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro l hl
        rw [← mul_add]
        congr 1
        exact ppsPart_sum_prime_square_cut _ _ _
      rw [hdecomp]
      exact norm_add_le _ _
    _ = _ := by simp only [Finset.sum_add_distrib]

open Classical in
private lemma ppsPart_prime_square_sum_reindex (N : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (w : ℕ → ℂ) :
    ∑ n ∈ (range (N + 1)).filter (fun n => P n ∧
        ∃ p : ℕ, p.Prime ∧ n = p ^ 2), w n =
      ∑ p ∈ (range (N + 1)).filter (fun p => p.Prime ∧ p ^ 2 < N + 1 ∧ P (p ^ 2)),
        w (p ^ 2) := by
  have h : (range (N + 1)).filter (fun n => P n ∧
        ∃ p : ℕ, p.Prime ∧ n = p ^ 2) =
      ((range (N + 1)).filter (fun p => p.Prime ∧ p ^ 2 < N + 1 ∧ P (p ^ 2))).image
        (fun p => p ^ 2) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hnN, hP, p, hp, rfl⟩
      have hpN : p < N + 1 := by
        have hle : p ≤ p ^ 2 := by
          rw [pow_two]
          exact Nat.le_mul_of_pos_left p hp.pos
        omega
      exact ⟨p, ⟨hpN, hp, hnN, hP⟩, rfl⟩
    · rintro ⟨p, ⟨hpN, hp, hpsq, hP⟩, rfl⟩
      exact ⟨hpsq, hP, p, hp, rfl⟩
  rw [h, Finset.sum_image (f := w) (g := fun p => p ^ 2)
    (fun x _ y _ hxy => Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) hxy)]

private lemma ppsPart_vonMangoldt_prime_square {p : ℕ} (hp : p.Prime) :
    (ArithmeticFunction.vonMangoldt (p ^ 2) : ℂ) = (Real.log p : ℂ) := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by norm_num : (2 : ℕ) ≠ 0),
    ArithmeticFunction.vonMangoldt_apply_prime hp]

open Classical in
/-- LEAF: Estimate the prime-square part of one binary logarithm block.  Only indices
of the form p squared with p prime occur in the inner sum, so this is the first of the
two restricted prime-power estimates. -/
theorem leaf_wu_R2_large_dyadic_pps_block_prime_power_part_prime_squares :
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
                      ∃ p : ℕ, p.Prime ∧ n = p ^ 2)),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 6) := by
  sorry

open Classical in
/-- LEAF: Estimate the nonprime indices that remain after removing prime squares.
The von Mangoldt weight vanishes away from prime powers, hence these contributing
indices have exponent at least three; this is the higher-prime-power error estimate. -/
theorem leaf_wu_R2_large_dyadic_pps_block_prime_power_part_higher :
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
                      ¬ n.Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2)),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 6) := by
  sorry

open Classical in
/-- Assemble the prime-square and higher-prime-power estimates through the finite cut. -/
theorem leaf_wu_R2_large_dyadic_pps_block_prime_power_part_split :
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
                      ¬ n.Prime)),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 6) := by
  intro θ ε A hε hθ1 hθ2 hA hle
  obtain ⟨B1, hB1, r1, hr1, K1, hK1, x1, h1⟩ :=
    leaf_wu_R2_large_dyadic_pps_block_prime_power_part_prime_squares
      θ ε A hε hθ1 hθ2 hA hle
  obtain ⟨B2, hB2, r2, hr2, K2, hK2, x2, h2⟩ :=
    leaf_wu_R2_large_dyadic_pps_block_prime_power_part_higher
      θ ε A hε hθ1 hθ2 hA hle
  refine ⟨max B1 B2, lt_max_of_lt_left hB1, max r1 r2, lt_max_of_lt_left hr1, K1 + K2,
    by positivity, max (max x1 x2) 3, ?_⟩
  intro x hx g hg hgs M H Z hMHZ Q' hQ1 hQ2 j hj
  have hxa : x1 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hxb : x2 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := by linarith
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)]
    exact Real.exp_one_lt_three.le
  have hlog : 1 ≤ Real.log x := hlog3.trans (Real.log_le_log (by norm_num) hx3)
  have hlogpos : 0 < Real.log x := by linarith
  have hlogmono : ∀ a b : ℝ, a ≤ b → Real.log x ^ a ≤ Real.log x ^ b :=
    fun a b hab => Real.rpow_le_rpow_of_exponent_le hlog hab
  have hdiv : ∀ a b : ℝ, a ≤ b →
      x ^ (θ - 1 / 2) / Real.log x ^ b ≤ x ^ (θ - 1 / 2) / Real.log x ^ a :=
    fun a b hab => div_le_div_of_nonneg_left (Real.rpow_nonneg hxpos.le _)
      (Real.rpow_pos_of_pos hlogpos _) (hlogmono a b hab)
  have hMHZ1 : ∀ f χ, 1 ≤ M f χ ∧
      (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B1 ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨hM1, hMB, hH0, hHy, hZ1, hZ2⟩ := hMHZ f χ
    exact ⟨hM1, hMB.trans (hdiv _ _ (le_max_left _ _)), hH0, hHy, hZ1, hZ2⟩
  have hMHZ2 : ∀ f χ, 1 ≤ M f χ ∧
      (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B2 ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨hM1, hMB, hH0, hHy, hZ1, hZ2⟩ := hMHZ f χ
    exact ⟨hM1, hMB.trans (hdiv _ _ (le_max_right _ _)), hH0, hHy, hZ1, hZ2⟩
  have hQ11 : Real.log x ^ r1 ≤ Q' := (hlogmono _ _ (le_max_left _ _)).trans hQ1
  have hQ12 : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B1 :=
    hQ2.trans (hdiv _ _ (le_max_left _ _))
  have hQ21 : Real.log x ^ r2 ≤ Q' := (hlogmono _ _ (le_max_right _ _)).trans hQ1
  have hQ22 : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B2 :=
    hQ2.trans (hdiv _ _ (le_max_right _ _))
  have hcut := leaf_wu_R2_large_dyadic_pps_block_prime_power_part_prime_square_cut
    θ ε x g M H Z Q' j
  have key1 := h1 x hxa g hg hgs M H Z hMHZ1 Q' hQ11 hQ12 j hj
  have key2 := h2 x hxb g hg hgs M H Z hMHZ2 Q' hQ21 hQ22 j hj
  have hfin : K1 * Q' * x ^ θ / Real.log x ^ (A + 6) +
      K2 * Q' * x ^ θ / Real.log x ^ (A + 6) =
      (K1 + K2) * Q' * x ^ θ / Real.log x ^ (A + 6) := by ring
  exact hcut.trans ((add_le_add key1 key2).trans hfin.le)

end LeanLab.Cai2002
