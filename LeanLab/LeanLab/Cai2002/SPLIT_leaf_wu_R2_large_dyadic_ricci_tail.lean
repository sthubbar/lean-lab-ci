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
  sorry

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
  sorry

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
  sorry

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
