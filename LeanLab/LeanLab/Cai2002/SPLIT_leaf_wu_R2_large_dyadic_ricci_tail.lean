/-
Split of the leaf `leaf_wu_R2_large_dyadic_ricci_tail` of Cai2002/Split118WuR2LargeCases.lean.

The argument for this step, in the second case of the dyadic bound where the coefficients g
are supported on l above x^(2/7 + eps), runs as follows: Perron's formula with T = x^4 at
height 1 + delta applied to the n-series whose von Mangoldt coefficients carry (n, m) = 1,
a cut of that series into a bottom piece and a top piece, a shift of the bottom piece to
sigma = 1 whose horizontal segments are paid by Q' y x^(-A-5), and the hybrid large sieve
of Ricci's method on each piece, paired with its dual on the l side. The leaves below follow
that skeleton: the exact cut of the n-sum, the two piece estimates, and the pure sieve input
on which both piece estimates rest. The assembly chains the cut with the two piece estimates
and adds the constants.

No definitions added. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2LargeCases
import LeanLab.Linnik.HilbertCosecant

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- LEAF: Exact cut of the inner n-sum at the bottom of its range. The window
z < l n at most z + h is cut by the condition n at most x^((5 - 5 theta)/2 + 2 eps) into two
disjoint pieces that add back to the full n-sum for every l, so the dyadic sum of the norms
is at most the sum of the two dyadic sums of the restricted norms. This is the first step of
the printed argument: the n-series is cut in two before Perron's formula is applied, and the
cutoff x^((5 - 5 theta)/2 + 2 eps) sits strictly inside the range of n that meets the
windows, above its lower end x^((5 - 5 theta)/2 + eps) and below its top. -/
theorem leaf_wu_R2_ricci_tail_j_split :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 4 / 5 + 4 * ε / 5 < θ →
      ∀ B r : ℝ, 0 < B → 0 < r → ∀ x : ℝ, 3 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, (l : ℝ) ≤ x ^ (2 / 7 + ε) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                    (g l : ℂ) * χ (l : ZMod f) *
                    ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                        Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                          n.Coprime (M f χ) ∧ (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 2 * ε)),
                      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                    (g l : ℂ) * χ (l : ZMod f) *
                    ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                        Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                          n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ)),
                      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ := by
  intro θ ε A hε hθ1 hθ2 hA hlt B r hB hr x hx3 g hg hgs M H Z hMHZ Q' hQ1 hQ2
  set C : ℝ := x ^ ((5 - 5 * θ) / 2 + 2 * ε) with hC
  have hcut : ∀ (f : ℕ) (χ : DirichletCharacter ℂ f),
      wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ) =
        (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
            Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
              n.Coprime (M f χ) ∧ (n : ℝ) ≤ C),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) +
        (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
            Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
              n.Coprime (M f χ) ∧ C < (n : ℝ)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) := by
    intro f χ
    unfold wuEm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← mul_add]
    congr 1
    set s := (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
      Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
        n.Coprime (M f χ))
    have hsplit := Finset.sum_filter_add_sum_filter_not s (fun n : ℕ => (n : ℝ) ≤ C)
      (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f))
    calc
      ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
          Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
            n.Coprime (M f χ)),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)
          = ∑ n ∈ s, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := rfl
      _ = ∑ n ∈ s.filter (fun n : ℕ => (n : ℝ) ≤ C),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) +
          ∑ n ∈ s.filter (fun n : ℕ => ¬ (n : ℝ) ≤ C),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := hsplit.symm
      _ = (∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                n.Coprime (M f χ) ∧ (n : ℝ) ≤ C),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) +
          (∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                n.Coprime (M f χ) ∧ C < (n : ℝ)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) := by
        congr 1
        · exact Finset.sum_congr (by ext n; simp only [s, Finset.mem_filter, and_assoc])
            (fun _ _ => rfl)
        · exact Finset.sum_congr
            (by ext n; simp only [s, Finset.mem_filter, and_assoc, not_le])
            (fun _ _ => rfl)
  have hbound : ∀ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
      ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
        ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
              (g l : ℂ) * χ (l : ZMod f) *
              ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                  n.Coprime (M f χ) ∧ (n : ℝ) ≤ C),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
          ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
              (g l : ℂ) * χ (l : ZMod f) *
              ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                  n.Coprime (M f χ) ∧ C < (n : ℝ)),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ := by
    intro f _ χ _
    rw [hcut f χ]
    exact norm_add_le _ _
  calc
    _ ≤ ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
            (‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                  Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                    n.Coprime (M f χ) ∧ (n : ℝ) ≤ C),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
            ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                  Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                    n.Coprime (M f χ) ∧ C < (n : ℝ)),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) :=
      Finset.sum_le_sum (fun f hf => Finset.sum_le_sum (fun χ hχ => hbound f hf χ hχ))
    _ = _ := by
      simp only [Finset.sum_add_distrib, hC]

open Classical in
/-- Triangle-inequality helper for either piece of the n-cut: dropping the l-coprimality
filter and the unit modulus of `g l` and `χ l`, the norm of the restricted character sum
is at most the sum of `Λ n` over the same window. -/
private lemma ricci_cut_piece_norm_le
    {f : ℕ} (χ : DirichletCharacter ℂ f) (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1)
    (L m : ℕ) (z h Y : ℝ) :
    ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m),
        (g l : ℂ) * χ (l : ZMod f) *
        ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
            n.Coprime m ∧ (n : ℝ) ≤ Y),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
      ≤ ∑ l ∈ Icc 1 L,
        ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
            n.Coprime m ∧ (n : ℝ) ≤ Y),
          ArithmeticFunction.vonMangoldt n := by
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m),
        ‖(g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
            z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
              n.Coprime m ∧ (n : ℝ) ≤ Y),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
      ≤ ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m),
          ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
            z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
              n.Coprime m ∧ (n : ℝ) ≤ Y),
            ArithmeticFunction.vonMangoldt n := by
        refine Finset.sum_le_sum (fun l _ => ?_)
        have hgl : ‖(g l : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact hg l
        have hχl : ‖χ (l : ZMod f)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
        have hin : ‖∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
                n.Coprime m ∧ (n : ℝ) ≤ Y),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
            ≤ ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
                n.Coprime m ∧ (n : ℝ) ≤ Y),
              ArithmeticFunction.vonMangoldt n := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
            (DirichletCharacter.norm_le_one χ _)
        calc ‖(g l : ℂ) * χ (l : ZMod f) *
              ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
                  n.Coprime m ∧ (n : ℝ) ≤ Y),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
            = ‖(g l : ℂ)‖ * ‖χ (l : ZMod f)‖ *
              ‖∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
                  n.Coprime m ∧ (n : ℝ) ≤ Y),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ := by
              rw [norm_mul, norm_mul]
          _ ≤ 1 * 1 *
              ‖∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
                  n.Coprime m ∧ (n : ℝ) ≤ Y),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ := by
              gcongr
          _ = ‖∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
                  n.Coprime m ∧ (n : ℝ) ≤ Y),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ := by ring
          _ ≤ _ := hin
    _ ≤ ∑ l ∈ Icc 1 L,
        ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
            n.Coprime m ∧ (n : ℝ) ≤ Y),
          ArithmeticFunction.vonMangoldt n := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro l _ _
        exact Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)

open Classical in
/-- LEAF: Bottom piece of the n-cut, n at most x^((5 - 5 theta)/2 + 2 eps). This piece meets
the windows z < l n at most z + h only for l in the top part of the l range, and its n-series
is a short Dirichlet polynomial. The printed argument moves its contour to sigma = 1, pays
the horizontal segments out of Q' y x^(-A-5), and bounds what remains by the hybrid large
sieve; the resulting power of x is negative, which gives the bound of the target for this
piece alone. -/
theorem leaf_wu_R2_ricci_tail_j1_bound :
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
                          n.Coprime (M f χ) ∧ (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 2 * ε)),
                      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  sorry

open Classical in
/-- The two restricted pieces of `wuEm` at an arbitrary real cutoff add up to `wuEm`. -/
private lemma wuEm_eq_ricci_cut_add (g : ℕ → ℝ) (L m : ℕ) {f : ℕ}
    (χ : DirichletCharacter ℂ f) (z h C : ℝ) :
    wuEm g L m χ z h =
      (∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m),
        (g l : ℂ) * χ (l : ZMod f) *
        ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
            n.Coprime m ∧ (n : ℝ) ≤ C),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) +
      (∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m),
        (g l : ℂ) * χ (l : ZMod f) *
        ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
            n.Coprime m ∧ C < (n : ℝ)),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) := by
  unfold wuEm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [← mul_add]
  congr 1
  set s := (range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime m)
  have hsplit := Finset.sum_filter_add_sum_filter_not s (fun n : ℕ => (n : ℝ) ≤ C)
    (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f))
  calc
    ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime m),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)
        = ∑ n ∈ s, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := rfl
    _ = ∑ n ∈ s.filter (fun n : ℕ => (n : ℝ) ≤ C),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) +
        ∑ n ∈ s.filter (fun n : ℕ => ¬ (n : ℝ) ≤ C),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := hsplit.symm
    _ = _ := by
      congr 1
      · exact Finset.sum_congr (by ext n; simp only [s, Finset.mem_filter, and_assoc])
          (fun _ _ => rfl)
      · exact Finset.sum_congr
          (by ext n; simp only [s, Finset.mem_filter, and_assoc, not_le])
          (fun _ _ => rfl)

open Classical in
/-- The top piece is dominated by the uncut sum and the bottom piece. -/
private lemma ricci_top_norm_le_full_add_bottom (g : ℕ → ℝ) (L m : ℕ) {f : ℕ}
    (χ : DirichletCharacter ℂ f) (z h C : ℝ) :
    ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m),
        (g l : ℂ) * χ (l : ZMod f) *
        ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
            n.Coprime m ∧ C < (n : ℝ)),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
      ‖wuEm g L m χ z h‖ +
      ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m),
        (g l : ℂ) * χ (l : ZMod f) *
        ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
            n.Coprime m ∧ (n : ℝ) ≤ C),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ := by
  rw [wuEm_eq_ricci_cut_add g L m χ z h C]
  let bottom := ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m),
    (g l : ℂ) * χ (l : ZMod f) *
    ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
        n.Coprime m ∧ (n : ℝ) ≤ C),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)
  let top := ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m),
    (g l : ℂ) * χ (l : ZMod f) *
    ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧
        n.Coprime m ∧ C < (n : ℝ)),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)
  change ‖top‖ ≤ ‖bottom + top‖ + ‖bottom‖
  simpa using norm_sub_le (bottom + top) bottom

open Classical in
/-- LEAF: Top piece of the n-cut, n above x^((5 - 5 theta)/2 + 2 eps): the long piece, a
Dirichlet polynomial in n bounded by the hybrid large sieve paired with its dual on the l
side, exactly as in the printed endgame; for 4/5 + 4 eps / 5 < theta the resulting powers
of x are negative, which gives the bound of the target for this piece alone. -/
theorem leaf_wu_R2_ricci_tail_j2_bound :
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
  obtain ⟨B0, hB0, r0, hr0, K0, hK0, x0, h0⟩ :=
    leaf_wu_R2_large_dyadic_ricci_tail θ ε A hε hθ1 hθ2 hA hlt
  obtain ⟨B1, hB1, r1, hr1, K1, hK1, x1, h1⟩ :=
    leaf_wu_R2_ricci_tail_j1_bound θ ε A hε hθ1 hθ2 hA hlt
  refine ⟨max B0 B1, lt_max_of_lt_left hB0, max r0 r1, lt_max_of_lt_left hr0, K0 + K1,
    by positivity, max (max x0 x1) 3, fun x hx g hg hgs M H Z hMHZ Q' hQ1 hQ2 => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hxa : x0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : x1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1 : 1 ≤ x := by linarith
  have hlog : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlogpos : 0 < Real.log x := by linarith
  have hlogmono : ∀ a b : ℝ, a ≤ b → Real.log x ^ a ≤ Real.log x ^ b :=
    fun a b hab => Real.rpow_le_rpow_of_exponent_le hlog hab
  have hdiv : ∀ a b : ℝ, a ≤ b →
      x ^ (θ - 1 / 2) / Real.log x ^ b ≤ x ^ (θ - 1 / 2) / Real.log x ^ a :=
    fun a b hab => div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_pos_of_pos hlogpos _) (hlogmono a b hab)
  have hMHZ0 : ∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B0 ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨a, b, c, d, e, f'⟩ := hMHZ f χ
    exact ⟨a, b.trans (hdiv _ _ (le_max_left _ _)), c, d, e, f'⟩
  have hMHZ1 : ∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B1 ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨a, b, c, d, e, f'⟩ := hMHZ f χ
    exact ⟨a, b.trans (hdiv _ _ (le_max_right _ _)), c, d, e, f'⟩
  have hQ10 : Real.log x ^ r0 ≤ Q' := (hlogmono _ _ (le_max_left _ _)).trans hQ1
  have hQ20 : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B0 :=
    hQ2.trans (hdiv _ _ (le_max_left _ _))
  have hQ11 : Real.log x ^ r1 ≤ Q' := (hlogmono _ _ (le_max_right _ _)).trans hQ1
  have hQ21 : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B1 :=
    hQ2.trans (hdiv _ _ (le_max_right _ _))
  have key0 := h0 x hxa g hg hgs M H Z hMHZ0 Q' hQ10 hQ20
  have key1 := h1 x hxb g hg hgs M H Z hMHZ1 Q' hQ11 hQ21
  have hpoint : ∀ f χ,
      ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
            (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
            Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
              n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
        ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ +
        ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
            (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
            Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
              n.Coprime (M f χ) ∧ (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 2 * ε)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ := by
    intro f χ
    exact ricci_top_norm_le_full_add_bottom g _ (M f χ) χ (Z f χ) (H f χ) _
  have keycut :
      (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                (fun l => l.Coprime (M f χ)),
              (g l : ℂ) * χ (l : ZMod f) *
              ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                  n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ)),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) ≤
      (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖) +
      (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                (fun l => l.Coprime (M f χ)),
              (g l : ℂ) * χ (l : ZMod f) *
              ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                  n.Coprime (M f χ) ∧ (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 2 * ε)),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) := by
    calc
      _ ≤ ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
            (‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ +
            ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                (fun l => l.Coprime (M f χ)),
              (g l : ℂ) * χ (l : ZMod f) *
              ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                  n.Coprime (M f χ) ∧ (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 2 * ε)),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) :=
        Finset.sum_le_sum (fun f _ => Finset.sum_le_sum (fun χ _ => hpoint f χ))
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hfin : K0 * Q' * x ^ θ / Real.log x ^ (A + 5) +
      K1 * Q' * x ^ θ / Real.log x ^ (A + 5) =
      (K0 + K1) * Q' * x ^ θ / Real.log x ^ (A + 5) := by ring
  exact keycut.trans ((add_le_add key0 key1).trans hfin.le)

/-- `(Ioc M (M + N)).card = N` for `ℤ`-indexed intervals. -/
private lemma card_Ioc_int_eq (M : ℤ) (N : ℕ) : (Ioc M (M + N)).card = N := by
  rw [Int.card_Ioc]; omega

/-- Duality: a dual bound with constant `Δ ≥ 0` gives the primal bound with the same `Δ`. -/
private lemma primal_of_dual {ι : Type*} [DecidableEq ι] {s : Finset ι} {α : ι → ℝ} {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (M : ℤ) (N : ℕ)
    (hdual : ∀ b : ι → ℂ,
      ∑ n ∈ Ioc M (M + N), ‖LeanLab.PNTPort.LargeSieve.dualSum s α b n‖ ^ 2 ≤
        Δ * ∑ r ∈ s, ‖b r‖ ^ 2)
    (a : ℤ → ℂ) :
    ∑ r ∈ s, ‖∑ n ∈ Ioc M (M + N), a n * LeanLab.PNTPort.LargeSieve.e (n * α r)‖ ^ 2 ≤
      Δ * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  set I := Ioc M (M + N)
  set S : ι → ℂ := fun r => ∑ n ∈ I, a n * LeanLab.PNTPort.LargeSieve.e (n * α r) with hS
  set b : ι → ℂ := fun r => (starRingEnd ℂ) (S r) with hb
  set X := ∑ r ∈ s, ‖S r‖ ^ 2 with hXdef
  have hX0 : 0 ≤ X := sum_nonneg (fun _ _ => by positivity)
  have hX : (X : ℂ) = ∑ n ∈ I, a n * LeanLab.PNTPort.LargeSieve.dualSum s α b n := by
    rw [hXdef, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_pow, ← Complex.conj_mul']
    unfold LeanLab.PNTPort.LargeSieve.dualSum
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro r _
    rw [hS, mul_sum]
    apply sum_congr rfl; intro n _
    rw [hb]
    ring
  have h1 : X ≤ ∑ n ∈ I, ‖a n‖ * ‖LeanLab.PNTPort.LargeSieve.dualSum s α b n‖ := by
    have : X = ‖(X : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hX0]
    rw [this, hX]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp_rw [norm_mul]
  have h2 := sum_mul_sq_le_sq_mul_sq I (fun n => ‖a n‖)
    (fun n => ‖LeanLab.PNTPort.LargeSieve.dualSum s α b n‖)
  have h3 := hdual b
  have hbX : ∑ r ∈ s, ‖b r‖ ^ 2 = X := by
    rw [hXdef]; apply sum_congr rfl; intro r _; rw [hb, Complex.norm_conj]
  rw [hbX] at h3
  set Aa := ∑ n ∈ I, ‖a n‖ ^ 2
  have hAa : 0 ≤ Aa := sum_nonneg (fun _ _ => by positivity)
  have key : X ^ 2 ≤ Aa * (Δ * X) := by
    calc X ^ 2 ≤ (∑ n ∈ I, ‖a n‖ * ‖LeanLab.PNTPort.LargeSieve.dualSum s α b n‖) ^ 2 :=
          pow_le_pow_left₀ hX0 h1 2
      _ ≤ Aa * ∑ n ∈ I, ‖LeanLab.PNTPort.LargeSieve.dualSum s α b n‖ ^ 2 := h2
      _ ≤ Aa * (Δ * X) := mul_le_mul_of_nonneg_left h3 hAa
  rcases eq_or_lt_of_le hX0 with h | h
  · rw [← h]; positivity
  · have : X * X ≤ X * (Δ * Aa) := by nlinarith
    exact le_of_mul_le_mul_left this h

/-- Exact diagonal and off-diagonal Fourier energy identity (Gallagher 1975). -/
private lemma fourier_energy_split {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (t : Finset ℤ) (α : ι → ℝ) (b : ι → ℂ) :
    ∑ n ∈ t, ‖∑ r ∈ s, b r * LeanLab.PNTPort.LargeSieve.e (n * α r)‖ ^ 2 =
      (t.card : ℝ) * ∑ r ∈ s, ‖b r‖ ^ 2 +
      ∑ r ∈ s, ∑ r' ∈ s.erase r,
        (b r * (starRingEnd ℂ) (b r') *
          ∑ n ∈ t, LeanLab.PNTPort.LargeSieve.e (n * (α r - α r'))).re := by
  classical
  have hn (n : ℤ) : ‖∑ r ∈ s, b r * LeanLab.PNTPort.LargeSieve.e (n * α r)‖ ^ 2 =
      ∑ r ∈ s, ∑ r' ∈ s, (b r * (starRingEnd ℂ) (b r') *
        LeanLab.PNTPort.LargeSieve.e (n * (α r - α r'))).re := by
    have h := congrArg Complex.re (LeanLab.PNTPort.LargeSieve.normSq_dualSum s α b n)
    simpa only [LeanLab.PNTPort.LargeSieve.dualSum, Complex.ofReal_re, Complex.re_sum] using h
  simp_rw [hn]
  rw [sum_comm]
  have hr (r : ι) (hr : r ∈ s) :
      (∑ n ∈ t, ∑ r' ∈ s,
        (b r * (starRingEnd ℂ) (b r') *
          LeanLab.PNTPort.LargeSieve.e (n * (α r - α r'))).re) =
      (t.card : ℝ) * ‖b r‖ ^ 2 + ∑ r' ∈ s.erase r,
        (b r * (starRingEnd ℂ) (b r') *
          ∑ n ∈ t, LeanLab.PNTPort.LargeSieve.e (n * (α r - α r'))).re := by
    rw [sum_comm]
    rw [← sum_erase_add _ _ hr]
    simp only [sub_self, mul_zero, LeanLab.PNTPort.LargeSieve.e_zero, mul_one,
      Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, sum_const, nsmul_eq_mul]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro r' hr'
    rw [mul_sum, Complex.re_sum]
  rw [sum_congr rfl hr, sum_add_distrib, mul_sum]

/-- Normalization of the circular kernel (Montgomery and Vaughan 1974, pp. 73 to 82). -/
private lemma circular_kernel_eq_cosecant (θ : ℝ) :
    LeanLab.PNTPort.LargeSieve.e (θ / 2) /
        (LeanLab.PNTPort.LargeSieve.e θ - 1) =
      1 / (2 * Complex.I * (Real.sin (Real.pi * θ) : ℂ)) := by
  have hx : LeanLab.PNTPort.LargeSieve.e θ =
      LeanLab.PNTPort.LargeSieve.e (θ / 2) ^ 2 := by
    rw [pow_two, ← LeanLab.PNTPort.LargeSieve.e_add]
    congr 1
    ring
  have he : LeanLab.PNTPort.LargeSieve.e (θ / 2) ≠ 0 :=
    Complex.exp_ne_zero _
  have hs : LeanLab.PNTPort.LargeSieve.e (θ / 2) -
      (LeanLab.PNTPort.LargeSieve.e (θ / 2))⁻¹ =
      2 * Complex.I * (Real.sin (Real.pi * θ) : ℂ) := by
    unfold LeanLab.PNTPort.LargeSieve.e
    have harg : Complex.I * ((2 * Real.pi * (θ / 2) : ℝ) : ℂ) =
        (Real.pi * θ : ℂ) * Complex.I := by push_cast; ring
    simp only [harg]
    rw [← Complex.exp_neg]
    rw [show -((Real.pi * θ : ℂ) * Complex.I) =
      (-((Real.pi * θ : ℂ))) * Complex.I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
    ring
  have hd : LeanLab.PNTPort.LargeSieve.e θ - 1 =
      LeanLab.PNTPort.LargeSieve.e (θ / 2) *
        (2 * Complex.I * (Real.sin (Real.pi * θ) : ℂ)) := by
    rw [← hs, mul_sub, mul_inv_cancel₀ he, ← pow_two, ← hx]
  rw [hd, div_mul_eq_div_div, div_self he]

/-- The finite geometric kernel at both endpoints (Gallagher 1975 p. 131). -/
private lemma geometric_kernel_endpoints (M : ℤ) (N : ℕ) {θ : ℝ}
    (hθ : 0 < LeanLab.PNTPort.LargeSieve.dist0 θ) :
    ∑ n ∈ Ioc M (M + N), LeanLab.PNTPort.LargeSieve.e (n * θ) =
      (LeanLab.PNTPort.LargeSieve.e (((M : ℝ) + N + 1 / 2) * θ) -
        LeanLab.PNTPort.LargeSieve.e (((M : ℝ) + 1 / 2) * θ)) *
        (LeanLab.PNTPort.LargeSieve.e (θ / 2) /
          (LeanLab.PNTPort.LargeSieve.e θ - 1)) := by
  have hpos : 0 < ‖LeanLab.PNTPort.LargeSieve.e θ - 1‖ :=
    lt_of_lt_of_le (by linarith) (LeanLab.PNTPort.LargeSieve.four_dist0_le θ)
  have hne : LeanLab.PNTPort.LargeSieve.e θ ≠ 1 := by
    intro h
    simp [h] at hpos
  have hk : (∑ n ∈ Ioc M (M + N), LeanLab.PNTPort.LargeSieve.e (n * θ)) =
      LeanLab.PNTPort.LargeSieve.e (((M : ℝ) + 1) * θ) *
        ∑ k ∈ range N, LeanLab.PNTPort.LargeSieve.e (k * θ) := by
    rw [Int.Ioc_eq_finset_map, sum_map]
    simp only [add_sub_cancel_left, Int.toNat_natCast, Function.Embedding.trans_apply,
      Nat.castEmbedding_apply, addLeftEmbedding_apply]
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [← LeanLab.PNTPort.LargeSieve.e_add]
    congr 1
    push_cast
    ring
  have he1 : LeanLab.PNTPort.LargeSieve.e (((M : ℝ) + N + 1 / 2) * θ) *
        LeanLab.PNTPort.LargeSieve.e (θ / 2) =
      LeanLab.PNTPort.LargeSieve.e (((M : ℝ) + 1) * θ) *
        LeanLab.PNTPort.LargeSieve.e (N * θ) := by
    rw [← LeanLab.PNTPort.LargeSieve.e_add, ← LeanLab.PNTPort.LargeSieve.e_add]
    congr 1
    ring
  have he0 : LeanLab.PNTPort.LargeSieve.e (((M : ℝ) + 1 / 2) * θ) *
        LeanLab.PNTPort.LargeSieve.e (θ / 2) =
      LeanLab.PNTPort.LargeSieve.e (((M : ℝ) + 1) * θ) := by
    rw [← LeanLab.PNTPort.LargeSieve.e_add]
    congr 1
    ring
  rw [hk]
  simp_rw [LeanLab.PNTPort.LargeSieve.e_nat_mul]
  rw [geom_sum_eq hne]
  simp only [← mul_div_assoc, sub_mul, mul_sub, mul_one]
  rw [← LeanLab.PNTPort.LargeSieve.e_nat_mul, he1, he0]

/-- The circular Hilbert bound controls both endpoints of the geometric kernel. -/
private lemma offdiagonal_bound_of_hilbert {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (α : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hs : LeanLab.PNTPort.LargeSieve.Spaced s α δ)
    (hh : ∀ v : ι → ℂ,
      ‖∑ r ∈ s, ∑ r' ∈ s.erase r,
        v r * (starRingEnd ℂ) (v r') *
          (LeanLab.PNTPort.LargeSieve.e ((α r - α r') / 2) /
            (LeanLab.PNTPort.LargeSieve.e (α r - α r') - 1))‖ ≤
        (1 / (2 * δ)) * ∑ r ∈ s, ‖v r‖ ^ 2)
    (b : ι → ℂ) (M : ℤ) (N : ℕ) :
    ‖∑ r ∈ s, ∑ r' ∈ s.erase r,
      b r * (starRingEnd ℂ) (b r') *
        ∑ n ∈ Ioc M (M + N),
          LeanLab.PNTPort.LargeSieve.e (n * (α r - α r'))‖ ≤
      (1 / δ) * ∑ r ∈ s, ‖b r‖ ^ 2 := by
  classical
  let H : (ι → ℂ) → ℂ := fun v => ∑ r ∈ s, ∑ r' ∈ s.erase r,
    v r * (starRingEnd ℂ) (v r') *
      (LeanLab.PNTPort.LargeSieve.e ((α r - α r') / 2) /
        (LeanLab.PNTPort.LargeSieve.e (α r - α r') - 1))
  let v : ℝ → ι → ℂ := fun u r => b r * LeanLab.PNTPort.LargeSieve.e (u * α r)
  have hphase (u : ℝ) (r r' : ι) :
      v u r * (starRingEnd ℂ) (v u r') = b r * (starRingEnd ℂ) (b r') *
        LeanLab.PNTPort.LargeSieve.e (u * (α r - α r')) := by
    simp only [v, map_mul, ← LeanLab.PNTPort.LargeSieve.e_neg]
    rw [show u * (α r - α r') = u * α r + -(u * α r') by ring,
      LeanLab.PNTPort.LargeSieve.e_add]
    ring
  have henergy (u : ℝ) : ∑ r ∈ s, ‖v u r‖ ^ 2 = ∑ r ∈ s, ‖b r‖ ^ 2 := by
    simp only [v, norm_mul, LeanLab.PNTPort.LargeSieve.norm_e, mul_one]
  have hH (u : ℝ) : ‖H (v u)‖ ≤ (1 / (2 * δ)) * ∑ r ∈ s, ‖b r‖ ^ 2 := by
    simpa only [henergy] using hh (v u)
  have heq : (∑ r ∈ s, ∑ r' ∈ s.erase r,
      b r * (starRingEnd ℂ) (b r') *
        ∑ n ∈ Ioc M (M + N), LeanLab.PNTPort.LargeSieve.e (n * (α r - α r'))) =
      H (v ((M : ℝ) + N + 1 / 2)) - H (v ((M : ℝ) + 1 / 2)) := by
    simp only [H, ← sum_sub_distrib]
    apply sum_congr rfl
    intro r hr
    apply sum_congr rfl
    intro r' hr'
    have hθ : 0 < LeanLab.PNTPort.LargeSieve.dist0 (α r - α r') :=
      hδ.trans_le (hs r hr r' (mem_erase.mp hr').2 (mem_erase.mp hr').1.symm)
    rw [geometric_kernel_endpoints M N hθ, hphase, hphase]
    ring
  rw [heq]
  calc
    _ ≤ ‖H (v ((M : ℝ) + N + 1 / 2))‖ + ‖H (v ((M : ℝ) + 1 / 2))‖ := norm_sub_le _ _
    _ ≤ (1 / (2 * δ)) * (∑ r ∈ s, ‖b r‖ ^ 2) +
        (1 / (2 * δ)) * (∑ r ∈ s, ‖b r‖ ^ 2) := add_le_add (hH _) (hH _)
    _ = _ := by ring

/-- The cosecant estimate gives the normalized circular estimate with its exact factor one half. -/
private lemma circular_hilbert_of_cosecant {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (α : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (b : ι → ℂ)
    (hh : ‖∑ r ∈ s, ∑ r' ∈ s.erase r,
        b r * (starRingEnd ℂ) (b r') /
          (Real.sin (Real.pi * (α r - α r')) : ℂ)‖ ≤
        (1 / δ) * ∑ r ∈ s, ‖b r‖ ^ 2) :
    ‖∑ r ∈ s, ∑ r' ∈ s.erase r,
      b r * (starRingEnd ℂ) (b r') *
        (LeanLab.PNTPort.LargeSieve.e ((α r - α r') / 2) /
          (LeanLab.PNTPort.LargeSieve.e (α r - α r') - 1))‖ ≤
      (1 / (2 * δ)) * ∑ r ∈ s, ‖b r‖ ^ 2 := by
  have he : (∑ r ∈ s, ∑ r' ∈ s.erase r,
      b r * (starRingEnd ℂ) (b r') *
        (LeanLab.PNTPort.LargeSieve.e ((α r - α r') / 2) /
          (LeanLab.PNTPort.LargeSieve.e (α r - α r') - 1))) =
      (1 / (2 * Complex.I)) * ∑ r ∈ s, ∑ r' ∈ s.erase r,
        b r * (starRingEnd ℂ) (b r') /
          (Real.sin (Real.pi * (α r - α r')) : ℂ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro r hr
    rw [mul_sum]
    apply sum_congr rfl
    intro r' hr'
    rw [circular_kernel_eq_cosecant]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hc : ‖(1 : ℂ) / (2 * Complex.I)‖ = 1 / 2 := by
    norm_num [norm_div, norm_mul]
  rw [he, norm_mul, hc]
  calc
    _ ≤ (1 / 2) * ((1 / δ) * ∑ r ∈ s, ‖b r‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hh (by norm_num)
    _ = _ := by ring

/-- Exact finite duality preserves the sharp constant: sharp spaced sampling. -/
private lemma spaced_sampling_sharp {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (α : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hs : LeanLab.PNTPort.LargeSieve.Spaced s α δ)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ r ∈ s, ‖∑ n ∈ Ioc M (M + N), a n * LeanLab.PNTPort.LargeSieve.e (n * α r)‖ ^ 2 ≤
      ((N : ℝ) + 1 / δ) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  apply primal_of_dual (by positivity) M N
  intro b
  change (∑ n ∈ Ioc M (M + N),
    ‖∑ r ∈ s, b r * LeanLab.PNTPort.LargeSieve.e (n * α r)‖ ^ 2) ≤ _
  rw [fourier_energy_split]
  have hcard : (Ioc M (M + (N : ℤ))).card = N := card_Ioc_int_eq M N
  rw [hcard]
  have hre : (∑ r ∈ s, ∑ r' ∈ s.erase r,
      (b r * (starRingEnd ℂ) (b r') *
        ∑ n ∈ Ioc M (M + N), LeanLab.PNTPort.LargeSieve.e (n * (α r - α r'))).re) ≤
      (1 / δ) * ∑ r ∈ s, ‖b r‖ ^ 2 := by
    simpa only [Complex.re_sum] using
      (Complex.re_le_norm _).trans
        (offdiagonal_bound_of_hilbert s α hδ hs
          (fun v => circular_hilbert_of_cosecant s α hδ v
            (LeanLab.Linnik.HilbertCosecant.cosecant_hilbert s α hδ hs v)) b M N)
  calc
    _ ≤ (N : ℝ) * (∑ r ∈ s, ‖b r‖ ^ 2) + (1 / δ) * ∑ r ∈ s, ‖b r‖ ^ 2 :=
      add_le_add le_rfl hre
    _ = _ := by ring

/-- The Farey sum regrouped by denominator. -/
private lemma farey_sum_eq' (Q : ℕ) (F : ℕ × ℕ → ℝ) :
    ∑ x ∈ LeanLab.PNTPort.LargeSieve.farey Q, F x
      = ∑ q ∈ Icc 1 Q, ∑ c ∈ (range q).filter (fun c => Nat.Coprime c q), F (q, c) := by
  unfold LeanLab.PNTPort.LargeSieve.farey
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun q hq => ?_
  rw [mem_Icc] at hq
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext c
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, h2⟩

/-- Farey spacing turns the sharp dual constant into `N + Q²`. -/
private lemma farey_sampling_sharp (a : ℕ → ℂ) (M N Q : ℕ) :
    ∑ q ∈ Icc 1 Q, ∑ c ∈ (range q).filter (fun c => Nat.Coprime c q),
      ‖∑ n ∈ Ioc M (M + N), a n *
        LeanLab.PNTPort.LargeSieve.e (n * ((c : ℝ) / q))‖ ^ 2 ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  classical
  by_cases hQ : Q = 0
  · subst Q
    simp only [show Icc 1 (0 : ℕ) = ∅ by decide, sum_empty,
      Nat.cast_zero, zero_pow, add_zero]
    positivity
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero hQ
  let emb : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩
  have hI : Ioc (M : ℤ) ((M : ℤ) + N) = (Ioc M (M + N)).map emb := by
    ext z
    simp only [Finset.mem_Ioc, Finset.mem_map, emb, Function.Embedding.coeFn_mk,
      Int.ofNat_eq_natCast]
    constructor
    · rintro ⟨hz1, hz2⟩
      refine ⟨z.toNat, ⟨?_, ?_⟩, ?_⟩ <;> omega
    · rintro ⟨n, ⟨hn1, hn2⟩, rfl⟩
      constructor <;> omega
  have hδ : (0 : ℝ) < 1 / (Q : ℝ) ^ 2 := by positivity
  have hbound := spaced_sampling_sharp
    (LeanLab.PNTPort.LargeSieve.farey Q) LeanLab.PNTPort.LargeSieve.fareyPt
    hδ (LeanLab.PNTPort.LargeSieve.farey_spaced Q)
    (fun z : ℤ => a z.toNat) (M : ℤ) N
  rw [hI] at hbound
  simp only [sum_map, emb, Function.Embedding.coeFn_mk,
    Int.ofNat_eq_natCast, Int.toNat_natCast, Int.cast_natCast] at hbound
  have hconst : (1 : ℝ) / (1 / (Q : ℝ) ^ 2) = (Q : ℝ) ^ 2 := by simp
  rw [hconst] at hbound
  rw [farey_sum_eq'] at hbound
  simpa only [LeanLab.PNTPort.LargeSieve.fareyPt, Nat.coprime_comm] using hbound

/-- The sharp additive large sieve at Farey fractions (Selberg; Montgomery 1971). -/
private lemma additive_large_sieve_sharp (a : ℕ → ℂ) (M N Q : ℕ) :
    ∑ q ∈ Icc 1 Q, ∑ c ∈ (range q).filter (fun c => Nat.Coprime c q),
      ‖∑ n ∈ Ioc M (M + N), a n * LeanLab.PNTPort.LargeSieve.e (n * ((c : ℝ) / q))‖ ^ 2 ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 :=
  farey_sampling_sharp a M N Q

open Classical in
/-- Character orthogonality reduces the multiplicative sieve to additive sums. -/
private lemma primitive_sieve_le_additive (a : ℕ → ℂ) (M N Q : ℕ) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
        ‖∑ n ∈ Ioc M (M + N), a n * χ n‖ ^ 2 ≤
    ∑ q ∈ Icc 1 Q, ∑ c ∈ (range q).filter (fun c => Nat.Coprime c q),
      ‖∑ n ∈ Ioc M (M + N),
        (starRingEnd ℂ) (a n) * LeanLab.PNTPort.LargeSieve.e (n * ((c : ℝ) / q))‖ ^ 2 := by
  classical
  apply sum_le_sum
  intro q hq
  letI : NeZero q := ⟨by have := (mem_Icc.mp hq).1; omega⟩
  let emb : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩
  let I : Finset ℤ := (Ioc M (M + N)).map emb
  let az : ℤ → ℂ := fun z => a z.toNat
  have h := LeanLab.PNTPort.LargeSieve.prim_chars_le I az (q := q)
  simpa only [I, az, sum_map, emb, Function.Embedding.coeFn_mk,
    Int.ofNat_eq_natCast, Int.toNat_natCast, Int.cast_natCast, Int.cast_ofNat] using h

open Classical in
/-- The sharp multiplicative large sieve over primitive characters. -/
private lemma char_large_sieve (a : ℕ → ℂ) (M N Q : ℕ) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
        ‖∑ n ∈ Ioc M (M + N), a n * χ n‖ ^ 2 ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  classical
  calc
    _ ≤ _ := primitive_sieve_le_additive a M N Q
    _ ≤ ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ Ioc M (M + N), ‖(starRingEnd ℂ) (a n)‖ ^ 2 :=
      additive_large_sieve_sharp (fun n => (starRingEnd ℂ) (a n)) M N Q
    _ = _ := by simp only [Complex.norm_conj]


open Classical in
private lemma sum_range_eq_sum_Ioc_mul_char {f : ℕ} (hf : 2 ≤ f) (χ : DirichletCharacter ℂ f)
    (g : ℕ → ℂ) (N : ℕ) :
    ∑ l ∈ range N, g l * χ (l : ZMod f) =
      ∑ n ∈ Ioc 0 N, (if n < N then g n else 0) * χ (n : ZMod f) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hsplit : Ioc 0 N = insert N (Ioc 0 (N - 1)) := by
      ext n; simp only [mem_Ioc, mem_insert]; omega
    have hNnot : N ∉ Ioc 0 (N - 1) := by simp [mem_Ioc]
    rw [hsplit, sum_insert hNnot, if_neg (lt_irrefl N), zero_mul, zero_add]
    have hrange : range N = insert 0 (Ioc 0 (N - 1)) := by
      ext n; simp only [mem_range, mem_insert, mem_Ioc]; omega
    have h0not : (0 : ℕ) ∉ Ioc 0 (N - 1) := by simp [mem_Ioc]
    rw [hrange, sum_insert h0not]
    have h0 : χ (0 : ZMod f) = 0 := by
      have hnu : ¬ IsUnit (0 : ZMod f) := by
        rw [show (0 : ZMod f) = ((0 : ℕ) : ZMod f) by simp]
        rw [ZMod.isUnit_iff_coprime 0 f]
        simp only [Nat.coprime_zero_left]
        omega
      exact χ.map_nonunit hnu
    have hzero : g 0 * χ ((0 : ℕ) : ZMod f) = 0 := by
      rw [Nat.cast_zero, h0, mul_zero]
    rw [hzero, zero_add]
    refine sum_congr rfl (fun n hn => ?_)
    have hlt : n < N := by
      rw [mem_Ioc] at hn; omega
    simp [hlt]

open Classical in
/-- LEAF: The sieve input for both piece estimates, in its pure form: over the conductor
block, the second moment of the primitive character sums of any bounded coefficients on
l below N is at most (4 Q'^2 + N) times N. This is the unweighted primitive form of the
hybrid large sieve; the weighted and continuous forms used inside the two piece estimates
follow from it. It carries no von Mangoldt weights and no window conditions. -/
theorem leaf_wu_R2_ricci_tail_large_sieve :
    ∀ Q' : ℝ, 1 ≤ Q' → ∀ N : ℕ, ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∑ f ∈ Icc 2 ⌊2 * Q'⌋₊,
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ range N, (g l : ℂ) * χ (l : ZMod f)‖ ^ 2 ≤
        (4 * Q' ^ 2 + (N : ℝ)) * N := by
  intro Q' hQ' N g hg
  classical
  set Q : ℕ := ⌊2 * Q'⌋₊ with hQdef
  have hQge : 2 ≤ Q := by
    rw [hQdef]
    exact Nat.le_floor (show (2 : ℝ) ≤ 2 * Q' by linarith)
  have hQle : (Q : ℝ) ≤ 2 * Q' := by
    rw [hQdef]
    exact Nat.floor_le (show (0 : ℝ) ≤ 2 * Q' by linarith)
  have hQ1 : 1 ≤ Q := by omega
  set a : ℕ → ℂ := fun n => if n < N then (g n : ℂ) else 0 with ha
  have hinner : ∀ f ∈ Icc 2 Q,
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
        ‖∑ l ∈ range N, (g l : ℂ) * χ (l : ZMod f)‖ ^ 2 =
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
        ‖∑ n ∈ Ioc 0 N, a n * χ (n : ZMod f)‖ ^ 2 := by
    intro f hf
    have hf2 : 2 ≤ f := (mem_Icc.mp hf).1
    refine sum_congr rfl (fun χ _ => ?_)
    rw [sum_range_eq_sum_Ioc_mul_char hf2 χ (fun n => (g n : ℂ)) N]
  have hsum_le : ∑ f ∈ Icc 2 Q,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ l ∈ range N, (g l : ℂ) * χ (l : ZMod f)‖ ^ 2 ≤
      ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ Ioc 0 N, a n * χ (n : ZMod q)‖ ^ 2 := by
    calc
      _ = ∑ f ∈ Icc 2 Q,
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ n ∈ Ioc 0 N, a n * χ (n : ZMod f)‖ ^ 2 := by
            refine sum_congr rfl (fun f hf => ?_)
            exact hinner f hf
      _ ≤ ∑ f ∈ Icc 2 Q, ((f : ℝ) / f.totient) *
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ n ∈ Ioc 0 N, a n * χ (n : ZMod f)‖ ^ 2 := by
            refine sum_le_sum (fun f hf => ?_)
            have hf2 : 2 ≤ f := (mem_Icc.mp hf).1
            have hphi : (0 : ℝ) < f.totient := by
              exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < f)
            have hle : (1 : ℝ) ≤ (f : ℝ) / f.totient := by
              rw [le_div_iff₀ hphi]
              have h := Nat.totient_le f
              have h' : (f.totient : ℝ) ≤ f := by exact_mod_cast h
              linarith
            have hnonneg : 0 ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter
                (fun χ => χ.IsPrimitive),
                ‖∑ n ∈ Ioc 0 N, a n * χ (n : ZMod f)‖ ^ 2 :=
              sum_nonneg (fun _ _ => by positivity)
            calc _ = 1 * _ := (one_mul _).symm
              _ ≤ ((f : ℝ) / f.totient) * _ := mul_le_mul_of_nonneg_right hle hnonneg
      _ ≤ ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
              ‖∑ n ∈ Ioc 0 N, a n * χ (n : ZMod q)‖ ^ 2 := by
            refine sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro f hf
              rw [mem_Icc] at hf ⊢
              omega
            · intro q _ _
              apply mul_nonneg
              · positivity
              · exact sum_nonneg (fun _ _ => by positivity)
  have hsharp := char_large_sieve a 0 N Q
  simp only [zero_add] at hsharp
  have hnorma : ∀ n, ‖a n‖ ^ 2 ≤ 1 := by
    intro n
    simp only [ha]
    split_ifs with hn
    · rw [Complex.norm_real, Real.norm_eq_abs]
      have h := hg n
      have hnn := abs_nonneg (g n)
      nlinarith
    · simp
  have hsumN : ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2 ≤ (N : ℝ) := by
    calc
      ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2 ≤ ∑ n ∈ Ioc 0 N, (1 : ℝ) :=
        sum_le_sum (fun n _ => hnorma n)
      _ = ((Ioc 0 N).card : ℝ) := by simp
      _ = (N : ℝ) := by simp
  have hQ2 : (Q : ℝ) ^ 2 ≤ 4 * Q' ^ 2 := by
    have hQnn : (0 : ℝ) ≤ Q := by positivity
    have : (Q : ℝ) ^ 2 ≤ (2 * Q') ^ 2 := by
      exact pow_le_pow_left₀ hQnn hQle 2
    nlinarith
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
            ‖∑ n ∈ Ioc 0 N, a n * χ (n : ZMod q)‖ ^ 2 := hsum_le
    _ ≤ ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Ioc 0 N, ‖a n‖ ^ 2 := hsharp
    _ ≤ ((N : ℝ) + (Q : ℝ) ^ 2) * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hsumN (by positivity)
    _ ≤ ((4 * Q' ^ 2 + (N : ℝ))) * (N : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    _ = (4 * Q' ^ 2 + (N : ℝ)) * N := by ring

set_option maxHeartbeats 2000000 in
open Classical in
/-- Assembly of the split: the cut leaf splits the dyadic sum into the two restricted
pieces, and the two piece estimates bound each piece by the form of the target with
constants K1 and K2; the target follows with K1 + K2, the larger B and r, and the larger
threshold x0. -/
theorem leaf_wu_R2_large_dyadic_ricci_tail_split: ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 4 / 5 + 4 * ε / 5 < θ → ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, (l : ℝ) ≤ x ^ (2 / 7 + ε) → g l = 0) → ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ), (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧ 0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) → ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B → ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)), ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤ K * Q' * x ^ θ / log x ^ (A + 5) := by
  intro θ ε A hε hθ1 hθ2 hA hlt
  obtain ⟨B1, hB1, r1, hr1, K1, hK1, x1, h1⟩ :=
    leaf_wu_R2_ricci_tail_j1_bound θ ε A hε hθ1 hθ2 hA hlt
  obtain ⟨B2, hB2, r2, hr2, K2, hK2, x2, h2⟩ :=
    leaf_wu_R2_ricci_tail_j2_bound θ ε A hε hθ1 hθ2 hA hlt
  refine ⟨max B1 B2, lt_max_of_lt_left hB1, max r1 r2, lt_max_of_lt_left hr1, K1 + K2,
    by positivity, max (max x1 x2) 3, fun x hx g hg hgs M H Z hMHZ Q' hQ1 hQ2 => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hxa : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1 : 1 ≤ x := by linarith
  have hlog : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlogpos : 0 < Real.log x := by linarith
  have hlogmono : ∀ a b : ℝ, a ≤ b → Real.log x ^ a ≤ Real.log x ^ b :=
    fun a b hab => Real.rpow_le_rpow_of_exponent_le hlog hab
  have hdiv : ∀ a b : ℝ, a ≤ b →
      x ^ (θ - 1 / 2) / Real.log x ^ b ≤ x ^ (θ - 1 / 2) / Real.log x ^ a :=
    fun a b hab => div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_pos_of_pos hlogpos _) (hlogmono a b hab)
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
  have hQ11 : Real.log x ^ r1 ≤ Q' := (hlogmono _ _ (le_max_left _ _)).trans hQ1
  have hQ12 : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B1 :=
    hQ2.trans (hdiv _ _ (le_max_left _ _))
  have hQ21 : Real.log x ^ r2 ≤ Q' := (hlogmono _ _ (le_max_right _ _)).trans hQ1
  have hQ22 : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B2 :=
    hQ2.trans (hdiv _ _ (le_max_right _ _))
  have key1 := leaf_wu_R2_ricci_tail_j_split θ ε A hε hθ1 hθ2 hA hlt (max B1 B2) (max r1 r2)
    (lt_max_of_lt_left hB1) (lt_max_of_lt_left hr1) x hx3 g hg hgs M H Z hMHZ Q' hQ1 hQ2
  have key2 := h1 x hxa g hg hgs M H Z hMHZ1 Q' hQ11 hQ12
  have key3 := h2 x hxb g hg hgs M H Z hMHZ2 Q' hQ21 hQ22
  have hfin : K1 * Q' * x ^ θ / Real.log x ^ (A + 5) +
      K2 * Q' * x ^ θ / Real.log x ^ (A + 5) =
      (K1 + K2) * Q' * x ^ θ / Real.log x ^ (A + 5) := by ring
  exact le_trans key1 (le_trans (add_le_add key2 key3) hfin.le)

#print axioms leaf_wu_R2_large_dyadic_ricci_tail_split

end LeanLab.Cai2002
