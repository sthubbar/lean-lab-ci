/-
Split of the leaf `leaf_wu_R2_ricci_tail_j2_bound` of
Cai2002/SPLIT_leaf_wu_R2_large_dyadic_ricci_tail.lean.

The top piece of the n-cut, n above x^((5 - 5 theta)/2 + 2 eps), is itself cut at
the intermediate height x^((5 - 5 theta)/2 + 5 eps / 2). The norm of the inner
n-sum is bounded by the sum of the norms of the two restricted pieces, each
restricted piece is bounded by the target form with its own constants, and the
assembly adds the constants and takes the larger exponents and threshold. The
elementary monotonicity of x^(theta - 1/2) / log(x)^b in the exponent b is
isolated as its own leaf.

No definitions added. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.SPLIT_leaf_wu_R2_large_dyadic_ricci_tail

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- LEAF: Split of the top n-sum at the intermediate height x^((5 - 5 theta)/2 + 5 eps / 2).
The window z < l n at most z + h with n strictly above x^((5 - 5 theta)/2 + 2 eps) is
partitioned into the part with n at most the intermediate height and the part with n
strictly above it; the triangle inequality bounds each norm of the full inner sum by the
sum of the norms of the two pieces, and summing over f and chi gives the stated
inequality. -/
theorem leaf_wu_R2_ricci_tail_j2_n_cut
    (θ ε : ℝ) (x : ℝ) (g : ℕ → ℝ)
    (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ)
    (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ) (Q' : ℝ) :
    ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                    (g l : ℂ) * χ (l : ZMod f) *
                    ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                        Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                          n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ)),
                      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
      (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                    (g l : ℂ) * χ (l : ZMod f) *
                    ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                        Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                          n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
                          (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2)),
                      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) +
      (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                    (g l : ℂ) * χ (l : ZMod f) *
                    ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                        Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                          n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
                          x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ)),
                      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) := by
  have hcut : ∀ (f : ℕ) (χ : DirichletCharacter ℂ f),
      (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
          (fun l => l.Coprime (M f χ)),
        (g l : ℂ) * χ (l : ZMod f) *
        ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
          Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
            n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ)),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) =
      (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
          (fun l => l.Coprime (M f χ)),
        (g l : ℂ) * χ (l : ZMod f) *
        ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
          Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
            n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
            (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2)),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) +
      (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
          (fun l => l.Coprime (M f χ)),
        (g l : ℂ) * χ (l : ZMod f) *
        ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
          Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
            n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
            x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ)),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) := by
    intro f χ
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← mul_add]
    congr 1
    set s := (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
      Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
        n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ))
    have hsplit := Finset.sum_filter_add_sum_filter_not s
      (fun n : ℕ => (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2))
      (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f))
    calc
      ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
          Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
            n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ)),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) =
          ∑ n ∈ s, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := rfl
      _ = ∑ n ∈ s.filter (fun n : ℕ =>
            (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2)),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) +
        ∑ n ∈ s.filter (fun n : ℕ =>
            ¬ (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2)),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := hsplit.symm
      _ = (∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
            Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
              n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
              (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2)),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) +
        (∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
            Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
              n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
              x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ)),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) := by
        congr 1
        · exact Finset.sum_congr (by ext n; simp only [s, Finset.mem_filter, and_assoc])
            (fun _ _ => rfl)
        · exact Finset.sum_congr
            (by ext n; simp only [s, Finset.mem_filter, and_assoc, not_le])
            (fun _ _ => rfl)
  calc
    _ ≤ ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          (‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
              (fun l => l.Coprime (M f χ)),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
                (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
          ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
              (fun l => l.Coprime (M f χ)),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
                x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) := by
      refine Finset.sum_le_sum (fun f _ => Finset.sum_le_sum (fun χ _ => ?_))
      rw [hcut f χ]
      exact norm_add_le _ _
    _ = _ := by simp only [Finset.sum_add_distrib]

open Classical in
/-- LEAF: Lower part of the top n-cut, n above x^((5 - 5 theta)/2 + 2 eps) and at most
x^((5 - 5 theta)/2 + 5 eps / 2). This is the shorter of the two restricted n-sums in the
top piece; the same top-piece Dirichlet polynomial bound and hybrid large sieve estimate
apply to it, giving the target form with its own constants B, r, K and threshold x0. -/
theorem leaf_wu_R2_ricci_tail_j2_piece_low :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 4 / 5 + 4 * ε / 5 < θ →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, (l : ℝ) ≤ x ^ (2 / 7 + ε) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                    (g l : ℂ) * χ (l : ZMod f) *
                    ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                        Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                          n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
                          (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2)),
                      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  -- PROOF ATTEMPT: the low sub-piece of the top Ricci tail needs Wu 1993's cited hybrid large sieve
  -- (Lemma 2.6, Ricci's method with Perron's formula, T = x⁴), uniform in the n-subrange:
  --   ∑_{f,χ} ‖∑_l g(l)χ(l)∑_{n∈window∩(x^a,x^b]} Λ(n)χ(n)‖ ≤ K Q' x^θ / log^(A+5) x.
  -- That cited analytic bound is not formalized in this repository or Mathlib: repo grep for
  -- hybrid/large_sieve/ricci/j2_bound and a mathlib LargeSieve grep find nothing usable, and every
  -- leaf in this import chain (leaf_wu_R2_large_dyadic_ricci_tail, j_split, j1_bound, j2_bound;
  -- Split118WuR2LargeCases) is itself an open CITED-wall sorry. leaf_wu_R2_ricci_tail_j2_n_cut goes
  -- the opposite direction (full sum ≤ sum of pieces), and ‖sub-sum‖ ≤ ‖full sum‖ is false for
  -- complex sums, so the open top-piece bound cannot be invoked. A crude Λ-count bound is too weak
  -- by a positive power of x (it needs Q'·x^((5θ-3)/2-ε)·log^(A+6) x ≤ K, which fails at
  -- Q' ≈ x^(θ-1/2)/log^B x). Stuck at the missing cited sieve lemma.
  sorry

open Classical in
/-- LEAF: Upper part of the top n-cut, n strictly above x^((5 - 5 theta)/2 + 5 eps / 2) and
still above x^((5 - 5 theta)/2 + 2 eps). This is the remaining restricted n-sum in the top
piece; the same top-piece Dirichlet polynomial bound and hybrid large sieve estimate apply
to it, giving the target form with its own constants B, r, K and threshold x0. -/
theorem leaf_wu_R2_ricci_tail_j2_piece_high :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 4 / 5 + 4 * ε / 5 < θ →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, (l : ℝ) ≤ x ^ (2 / 7 + ε) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                    (g l : ℂ) * χ (l : ZMod f) *
                    ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                        Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                          n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
                          x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ)),
                      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  sorry

/-- LEAF: Monotonicity of x^(theta - 1/2) / log(x)^b in the real exponent b for x ≥ 3.
Since log x ≥ 1, the denominator log(x)^b is nondecreasing in b, so dividing the fixed
positive numerator x^(theta - 1/2) by it reverses the inequality for b1 ≤ b2. -/
theorem leaf_wu_R2_ricci_tail_j2_log_div_mono
    (θ x a b : ℝ) (hx : 3 ≤ x) (hab : a ≤ b) :
    x ^ (θ - 1 / 2) / Real.log x ^ b ≤ x ^ (θ - 1 / 2) / Real.log x ^ a := by
  have hx0 : 0 < x := by linarith
  have hlog : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlogpos : 0 < Real.log x := by linarith
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx0.le _)
    (Real.rpow_pos_of_pos hlogpos _) (Real.rpow_le_rpow_of_exponent_le hlog hab)

open Classical in
/-- Assembly of the split: the cut bounds the top piece by the sum of its lower and upper
restricted pieces; the two restricted piece estimates hold for suitable constants K1 and
K2, and choosing the larger B and r, the sum K1 + K2 and the larger threshold x0 gives the
top-piece bound of the target. -/
theorem leaf_wu_R2_ricci_tail_j2_bound_split :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 4 / 5 + 4 * ε / 5 < θ →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, (l : ℝ) ≤ x ^ (2 / 7 + ε) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                    (g l : ℂ) * χ (l : ZMod f) *
                    ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                        Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                          n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ)),
                      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  intro θ ε A hε hθ1 hθ2 hA hlt
  obtain ⟨B1, hB1, r1, hr1, K1, hK1, x1, h1⟩ :=
    leaf_wu_R2_ricci_tail_j2_piece_low θ ε A hε hθ1 hθ2 hA hlt
  obtain ⟨B2, hB2, r2, hr2, K2, hK2, x2, h2⟩ :=
    leaf_wu_R2_ricci_tail_j2_piece_high θ ε A hε hθ1 hθ2 hA hlt
  refine ⟨max B1 B2, lt_max_of_lt_left hB1, max r1 r2, lt_max_of_lt_left hr1, K1 + K2,
    by positivity, max (max x1 x2) 3, fun x hx g hg hgs M H Z hMHZ Q' hQ1 hQ2 => ?_⟩
  have hxa : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hdiv : ∀ a b : ℝ, a ≤ b →
      x ^ (θ - 1 / 2) / Real.log x ^ b ≤ x ^ (θ - 1 / 2) / Real.log x ^ a :=
    fun a b hab => leaf_wu_R2_ricci_tail_j2_log_div_mono θ x a b hx3 hab
  have hMHZ1 : ∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B1 ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨a, b, c, d, e, f'⟩ := hMHZ f χ
    exact ⟨a, b.trans (hdiv _ _ (le_max_left _ _)), c, d, e, f'⟩
  have hMHZ2 : ∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B2 ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨a, b, c, d, e, f'⟩ := hMHZ f χ
    exact ⟨a, b.trans (hdiv _ _ (le_max_right _ _)), c, d, e, f'⟩
  have hQ11 : Real.log x ^ r1 ≤ Q' := by
    have hlog : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)).trans hQ1
  have hQ12 : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B1 :=
    hQ2.trans (hdiv _ _ (le_max_left _ _))
  have hQ21 : Real.log x ^ r2 ≤ Q' := by
    have hlog : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le hlog (le_max_right _ _)).trans hQ1
  have hQ22 : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B2 :=
    hQ2.trans (hdiv _ _ (le_max_right _ _))
  have hcut := leaf_wu_R2_ricci_tail_j2_n_cut θ ε x g M H Z Q'
  have key2 := h1 x hxa g hg hgs M H Z hMHZ1 Q' hQ11 hQ12
  have key3 := h2 x hxb g hg hgs M H Z hMHZ2 Q' hQ21 hQ22
  have hfin : K1 * Q' * x ^ θ / Real.log x ^ (A + 5) +
      K2 * Q' * x ^ θ / Real.log x ^ (A + 5) =
      (K1 + K2) * Q' * x ^ θ / Real.log x ^ (A + 5) := by ring
  exact le_trans hcut (le_trans (add_le_add key2 key3) hfin.le)

#print axioms leaf_wu_R2_ricci_tail_j2_bound_split

end LeanLab.Cai2002
