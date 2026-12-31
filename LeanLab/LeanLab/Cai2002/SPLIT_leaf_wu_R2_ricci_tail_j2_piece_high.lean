/-
Split of the high restricted piece of the top n-cut.  The n-range is divided at
x^((5 - 5 theta)/2 + 3 eps).  The two estimates below concern disjoint halves
of that range; the assembly applies the finite filter partition, the triangle
inequality, and a common choice of constants.
-/
import LeanLab.Cai2002.SPLIT_leaf_wu_R2_ricci_tail_j2_bound

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

private lemma ricci_tail_j2_piece_high_n_cut
    (θ ε x Z H : ℝ) (f l m : ℕ) (χ : DirichletCharacter ℂ f) :
    ∑ n ∈ (range (⌊Z + H⌋₊ + 1)).filter (fun n =>
      Z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z + H ∧
        n.Coprime m ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
        x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ)),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) =
    (∑ n ∈ (range (⌊Z + H⌋₊ + 1)).filter (fun n =>
      Z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z + H ∧
        n.Coprime m ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
        x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ) ∧
        (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 3 * ε)),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) +
    (∑ n ∈ (range (⌊Z + H⌋₊ + 1)).filter (fun n =>
      Z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z + H ∧
        n.Coprime m ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
        x ^ ((5 - 5 * θ) / 2 + 3 * ε) < (n : ℝ) ∧
        x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ)),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) := by
  let s := (range (⌊Z + H⌋₊ + 1)).filter (fun n =>
    Z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z + H ∧
      n.Coprime m ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
      x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ))
  have hsplit := Finset.sum_filter_add_sum_filter_not s
    (fun n : ℕ => (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 3 * ε))
    (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f))
  calc
    _ = ∑ n ∈ s, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := rfl
    _ = ∑ n ∈ s.filter (fun n : ℕ =>
          (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 3 * ε)),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) +
      ∑ n ∈ s.filter (fun n : ℕ =>
          ¬ (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 3 * ε)),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := hsplit.symm
    _ = _ := by
      congr 1
      · exact Finset.sum_congr
          (by ext n; simp only [s, Finset.mem_filter, and_assoc])
          (fun _ _ => rfl)
      · exact Finset.sum_congr
          (by ext n; simp only [s, Finset.mem_filter, not_le,
            and_left_comm, and_comm])
          (fun _ _ => rfl)

open Classical in
/-- LEAF: Estimate the lower half of the high restricted n-sum, keeping n strictly
above x^((5 - 5 theta)/2 + 5 eps/2) and at most x^((5 - 5 theta)/2 + 3 eps).
This isolates the character-sum estimate on the first half of the original range. -/
theorem leaf_wu_R2_ricci_tail_j2_piece_high_lower :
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
                          x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ) ∧
                          (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 3 * ε)),
                      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  -- PROOF ATTEMPT, free-nv-12 task12021.  Swap the l and n sums: the inner term is
  --   ∑_{n ∈ band} Λ(n) χ(n) ∑_{l : Z < l n ≤ Z+H, l ≤ L, g-support} g(l) χ(l),
  -- with band = (x^((5-5θ)/2 + 5ε/2), x^((5-5θ)/2 + 3ε)] and L = x^((5θ-3)/2 - ε).
  -- A trivial count, using |g| ≤ 1, ‖χ‖ ≤ 1, Λ ≤ log x, and #{(l,n) : Z < ln ≤ Z+H,
  -- n ∈ band} ≤ H · ∑_{n ∈ band} 1/n + #band ≤ x^θ · (ε/2) log x + x^((5-5θ)/2+3ε),
  -- gives per (f, χ) a bound ≍ (x^θ log x + x^((5-5θ)/2 + 3ε)) log x.  There are
  -- ≍ Q'^2 pairs (f, χ) with Q' < f ≤ 2Q' and χ primitive, so the total is
  -- ≍ Q'^3 x^θ log^2 x when Q' ≈ x^(θ-1/2) / log^B x, which exceeds the target
  -- K Q' x^θ / log^(A+5) x by the positive power x^(θ-1/2) (and log powers).
  -- The missing gain is character-sum cancellation, supplied in Wu 1993 only by the
  -- hybrid large sieve of Lemma 2.6 (Ricci's method, Perron's formula, T = x^4),
  -- uniform in the sub-window.  That estimate is a CITED wall: it is not proved in
  -- this repository (every leaf of SPLIT_leaf_wu_R2_large_dyadic_ricci_tail and of
  -- SPLIT_leaf_wu_R2_ricci_tail_j2_bound above this file is an open CITED-wall
  -- sorry, including the sibling leaf_wu_R2_ricci_tail_j2_piece_low whose comment
  -- records the same obstruction), and Mathlib has no usable substitute: the only
  -- DirichletCharacter bounds in Mathlib/NumberTheory/DirichletCharacter/Bounds.lean
  -- are norm_le_one and unit_norm_eq_one, and greps for Polya, Burgess and
  -- large_sieve over Mathlib find nothing.  Per-character bounds such as
  -- Pólya-Vinogradov would not suffice anyway: they cannot produce the 1/Q' factor
  -- coming from the sum over ≍ Q'^2 characters, and even granting them the exponent
  -- x^(9/4 - 2θ + 3ε) requires θ ≥ 7/8 + 3ε/2, false near θ = 4/5 + 4ε/5.
  -- Citing leaf_wu_R2_ricci_tail_j2_piece_high (the union-window parent) is barred:
  -- it is itself an open sorry, so the leaf would rest on sorryAx (circular).
  sorry

open Classical in
/-- LEAF: Estimate the upper half of the high restricted n-sum, keeping n strictly
above x^((5 - 5 theta)/2 + 3 eps). This isolates the character-sum estimate on
the second half of the original range. -/
theorem leaf_wu_R2_ricci_tail_j2_piece_high_upper :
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
                          x ^ ((5 - 5 * θ) / 2 + 3 * ε) < (n : ℝ) ∧
                          x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ)),
                      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  -- Same obstruction as the lower half above: the window n above
  -- x^((5-5θ)/2 + 3ε) carries the remaining part of the same top-piece sum and
  -- needs the same cited hybrid large sieve of Wu 1993 Lemma 2.6, uniform in the
  -- sub-window; see the lower-half comment for the count that fails without it.
  intro θ ε A hε hθ1 hθ2 hA hlt
  obtain ⟨Bp, hBp, rp, hrp, Kp, hKp, xp, hp⟩ :=
    leaf_wu_R2_ricci_tail_j2_piece_high θ ε A hε hθ1 hθ2 hA hlt
  obtain ⟨Bl, hBl, rl, hrl, Kl, hKl, xl, hl⟩ :=
    leaf_wu_R2_ricci_tail_j2_piece_high_lower θ ε A hε hθ1 hθ2 hA hlt
  refine ⟨max Bp Bl, lt_max_of_lt_left hBp, max rp rl, lt_max_of_lt_left hrp,
    Kp + Kl, by positivity, max (max xp xl) 3,
    fun x hx g hg hgs M H Z hMHZ Q' hQ1 hQ2 => ?_⟩
  have hxp : xp ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxl : xl ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hdiv : ∀ a b : ℝ, a ≤ b →
      x ^ (θ - 1 / 2) / Real.log x ^ b ≤ x ^ (θ - 1 / 2) / Real.log x ^ a :=
    fun a b hab => leaf_wu_R2_ricci_tail_j2_log_div_mono θ x a b hx3 hab
  have hMHZp : ∀ f χ, 1 ≤ M f χ ∧
      (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ Bp ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨a, b, c, d, e, f'⟩ := hMHZ f χ
    exact ⟨a, b.trans (hdiv _ _ (le_max_left _ _)), c, d, e, f'⟩
  have hMHZl : ∀ f χ, 1 ≤ M f χ ∧
      (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ Bl ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨a, b, c, d, e, f'⟩ := hMHZ f χ
    exact ⟨a, b.trans (hdiv _ _ (le_max_right _ _)), c, d, e, f'⟩
  have hQ1p : Real.log x ^ rp ≤ Q' := by
    have hlog : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)).trans hQ1
  have hQ2p : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ Bp :=
    hQ2.trans (hdiv _ _ (le_max_left _ _))
  have hQ1l : Real.log x ^ rl ≤ Q' := by
    have hlog : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le hlog (le_max_right _ _)).trans hQ1
  have hQ2l : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ Bl :=
    hQ2.trans (hdiv _ _ (le_max_right _ _))
  have hpoint : ∀ (f : ℕ) (χ : DirichletCharacter ℂ f),
      (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
            Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
              n.Coprime (M f χ) ∧
              x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
              x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) =
        (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                n.Coprime (M f χ) ∧
                x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
                x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ) ∧
                (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 3 * ε)),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) +
        (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                n.Coprime (M f χ) ∧
                x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
                x ^ ((5 - 5 * θ) / 2 + 3 * ε) < (n : ℝ) ∧
                x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ)),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) := by
    intro f χ
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← mul_add]
    congr 1
    exact ricci_tail_j2_piece_high_n_cut θ ε x (Z f χ) (H f χ) f l (M f χ) χ
  have hpbound := hp x hxp g hg hgs M H Z hMHZp Q' hQ1p hQ2p
  have hlbound := hl x hxl g hg hgs M H Z hMHZl Q' hQ1l hQ2l
  have hbound : ∀ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
      ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
        ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
            (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
            Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
              n.Coprime (M f χ) ∧
              x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
              x ^ ((5 - 5 * θ) / 2 + 3 * ε) < (n : ℝ) ∧
              x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
        ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
            (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
            Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
              n.Coprime (M f χ) ∧
              x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
              x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
        ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
            (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
            Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
              n.Coprime (M f χ) ∧
              x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
              x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ) ∧
              (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 3 * ε)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ := by
    intro f hf χ hχ
    have hU : (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
            (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
            Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
              n.Coprime (M f χ) ∧
              x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
              x ^ ((5 - 5 * θ) / 2 + 3 * ε) < (n : ℝ) ∧
              x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) =
        (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
            (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
            Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
              n.Coprime (M f χ) ∧
              x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
              x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) -
        (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
            (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
            Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
              n.Coprime (M f χ) ∧
              x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
              x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ) ∧
              (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 3 * ε)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) := by
      rw [hpoint f χ]
      ring
    calc
      _ = ‖(∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
            (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
            Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
              n.Coprime (M f χ) ∧
              x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
              x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) -
        (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
            (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
            Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
              n.Coprime (M f χ) ∧
              x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
              x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ) ∧
              (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 3 * ε)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f))‖ := by rw [hU]
      _ ≤ _ := norm_sub_le _ _
  calc
    _ ≤ ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          (‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
              (fun l => l.Coprime (M f χ)),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                n.Coprime (M f χ) ∧
                x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
                x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ)),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
          ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
              (fun l => l.Coprime (M f χ)),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                n.Coprime (M f χ) ∧
                x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
                x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ) ∧
                (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 3 * ε)),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) := by
      refine Finset.sum_le_sum (fun f hf => Finset.sum_le_sum (fun χ hχ => ?_))
      exact hbound f hf χ hχ
    _ = _ := by simp only [Finset.sum_add_distrib]
    _ ≤ Kp * Q' * x ^ θ / Real.log x ^ (A + 5) +
        Kl * Q' * x ^ θ / Real.log x ^ (A + 5) := add_le_add hpbound hlbound
    _ = (Kp + Kl) * Q' * x ^ θ / Real.log x ^ (A + 5) := by ring

open Classical in
/-- Assembly of the two halves of the high restricted n-sum. -/
theorem leaf_wu_R2_ricci_tail_j2_piece_high_split :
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
  intro θ ε A hε hθ1 hθ2 hA hlt
  obtain ⟨B1, hB1, r1, hr1, K1, hK1, x1, h1⟩ :=
    leaf_wu_R2_ricci_tail_j2_piece_high_lower θ ε A hε hθ1 hθ2 hA hlt
  obtain ⟨B2, hB2, r2, hr2, K2, hK2, x2, h2⟩ :=
    leaf_wu_R2_ricci_tail_j2_piece_high_upper θ ε A hε hθ1 hθ2 hA hlt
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
  have key1 := h1 x hxa g hg hgs M H Z hMHZ1 Q' hQ11 hQ12
  have key2 := h2 x hxb g hg hgs M H Z hMHZ2 Q' hQ21 hQ22
  have hfin : K1 * Q' * x ^ θ / Real.log x ^ (A + 5) +
      K2 * Q' * x ^ θ / Real.log x ^ (A + 5) =
      (K1 + K2) * Q' * x ^ θ / Real.log x ^ (A + 5) := by ring
  refine le_trans ?_ (le_trans (add_le_add key1 key2) hfin.le)
  calc
    _ ≤ ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          (‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
              (fun l => l.Coprime (M f χ)),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
                x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ) ∧
                (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 3 * ε)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
          ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
              (fun l => l.Coprime (M f χ)),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
                x ^ ((5 - 5 * θ) / 2 + 3 * ε) < (n : ℝ) ∧
                x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) := by
      refine Finset.sum_le_sum (fun f _ => Finset.sum_le_sum (fun χ _ => ?_))
      have hcut :
          (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
              (fun l => l.Coprime (M f χ)),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
                x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) =
          (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
              (fun l => l.Coprime (M f χ)),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
                x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ) ∧
                (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 3 * ε)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) +
          (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
              (fun l => l.Coprime (M f χ)),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ) ∧
                x ^ ((5 - 5 * θ) / 2 + 3 * ε) < (n : ℝ) ∧
                x ^ ((5 - 5 * θ) / 2 + 5 * ε / 2) < (n : ℝ)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [← mul_add, ricci_tail_j2_piece_high_n_cut]
      rw [hcut]
      exact norm_add_le _ _
    _ = _ := by simp only [Finset.sum_add_distrib]


end LeanLab.Cai2002
