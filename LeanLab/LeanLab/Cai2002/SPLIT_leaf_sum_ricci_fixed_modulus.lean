/-
Split of the leaf `leaf_sum_ricci_fixed_modulus` of
Cai2002/SPLIT_LEAF_sum_ricci_over_chars.lean.

The inner von Mangoldt window of every character sum is cut at the height
x ^ ((5 - 5 * θ) / 2 + 2 * ε) into a lower restricted piece and an upper restricted
piece. The two restricted sums over primitive characters are bounded separately,
and the assembly adds the two bounds and takes the larger constants. No definitions added.
-/
import LeanLab.Cai2002.SPLIT_LEAF_sum_ricci_over_chars

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Exact split of the inner n-sum in `wuEm` at the height x ^ ((5 - 5 * θ) / 2 + 2 * ε).
The filter defining the inner von Mangoldt sum is partitioned into the terms with
(n : ℝ) at most that height and the terms with (n : ℝ) strictly above it, so the
character sum is the sum of its lower restricted piece and its upper restricted piece. -/
theorem leaf_sum_ricci_fixed_modulus_n_cut
    (θ ε x : ℝ) (g : ℕ → ℝ)
    (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ)
    (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ)
    {f : ℕ} (χ : DirichletCharacter ℂ f) :
    wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ) =
      (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                    n.Coprime (M f χ) ∧ (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 2 * ε)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) +
      (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                    n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) := by
  classical
  unfold wuEm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [← mul_add]
  congr 1
  set S : Finset ℕ := (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n : ℕ =>
    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
      n.Coprime (M f χ)) with hS
  have hsplit := Finset.sum_filter_add_sum_filter_not S
    (fun n : ℕ => (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 2 * ε))
    (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f))
  rw [← hsplit]
  congr 1
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [hS, Finset.mem_filter, and_assoc]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [hS, Finset.mem_filter, not_le, and_assoc]

/-- LEAF: Lower piece of the inner n-cut, with (n : ℝ) at most x ^ ((5 - 5 * θ) / 2 + 2 * ε). The inner von Mangoldt window in every character sum is restricted to this lower n-range, and the sum over primitive characters modulo each fixed modulus f is bounded by K * x ^ θ / Real.log x ^ (A + 5). -/
theorem leaf_sum_ricci_fixed_modulus_low :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      1 / 2 + ε < (5 * θ - 3) / 2 - ε →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ,
        4 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
        (∀ l : ℕ, (l : ℝ) ≤ x ^ (2 / 7 + ε) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ)
        (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, Real.log x ^ r ≤ Q' →
        Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B →
      ∀ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
              (g l : ℂ) * χ (l : ZMod f) *
              ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                  Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                    n.Coprime (M f χ) ∧ (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 2 * ε)),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
            K * x ^ θ / Real.log x ^ (A + 5) := by
  sorry

/-- LEAF: Upper piece of the inner n-cut, with (n : ℝ) strictly above x ^ ((5 - 5 * θ) / 2 + 2 * ε). The inner von Mangoldt window in every character sum is restricted to this upper n-range, and the sum over primitive characters modulo each fixed modulus f is bounded by K * x ^ θ / Real.log x ^ (A + 5). -/
theorem leaf_sum_ricci_fixed_modulus_high :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      1 / 2 + ε < (5 * θ - 3) / 2 - ε →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ,
        4 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
        (∀ l : ℕ, (l : ℝ) ≤ x ^ (2 / 7 + ε) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ)
        (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, Real.log x ^ r ≤ Q' →
        Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B →
      ∀ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
              (g l : ℂ) * χ (l : ZMod f) *
              ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                  Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                    n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ)),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
            K * x ^ θ / Real.log x ^ (A + 5) := by
  sorry

/-- Assembly of the split: the inner n-cut writes each character sum as the sum of its
lower and upper restricted pieces, the triangle inequality bounds the sum of the norms by the
sum of the two piece norms, and the two piece estimates with the larger B, the larger r,
the sum K1 + K2 and the larger threshold x0 give the fixed-modulus bound. -/
theorem leaf_sum_ricci_fixed_modulus_split :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      1 / 2 + ε < (5 * θ - 3) / 2 - ε →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ,
        4 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
        (∀ l : ℕ, (l : ℝ) ≤ x ^ (2 / 7 + ε) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ)
        (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, Real.log x ^ r ≤ Q' →
        Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B →
      ∀ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
            K * x ^ θ / Real.log x ^ (A + 5) := by
  intro θ ε A hε hθlo hθhi hA hlt
  obtain ⟨B1, hB1, r1, hr1, K1, hK1, x1, hx1, h1⟩ :=
    leaf_sum_ricci_fixed_modulus_low θ ε A hε hθlo hθhi hA hlt
  obtain ⟨B2, hB2, r2, hr2, K2, hK2, x2, hx2, h2⟩ :=
    leaf_sum_ricci_fixed_modulus_high θ ε A hε hθlo hθhi hA hlt
  refine ⟨max B1 B2, lt_max_of_lt_left hB1, max r1 r2, lt_max_of_lt_left hr1,
    K1 + K2, by positivity, max (max x1 x2) 4, le_max_right _ _, ?_⟩
  intro x hx g hg hsupp M H Z hMHZ Q' hQ1 hQ2
  have hx4 : 4 ≤ x := le_trans (le_max_right _ _) hx
  have hxa : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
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
  intro f hf
  have hlow := h1 x hxa g hg hsupp M H Z hMHZ1 Q' hQ11 hQ12 f hf
  have hhigh := h2 x hxb g hg hsupp M H Z hMHZ2 Q' hQ21 hQ22 f hf
  have hsplit : ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
      ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
              (g l : ℂ) * χ (l : ZMod f) *
              ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                  Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                    n.Coprime (M f χ) ∧ (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 2 * ε)),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) +
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
              (g l : ℂ) * χ (l : ZMod f) *
              ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                  Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                    n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ)),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) := by
    calc
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖
          ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              (‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                  (g l : ℂ) * χ (l : ZMod f) *
                  ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                      Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                    n.Coprime (M f χ) ∧ (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 2 * ε)),
                    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
               ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                  (g l : ℂ) * χ (l : ZMod f) *
                  ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                      Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                    n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ)),
                    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) := by
            refine Finset.sum_le_sum (fun χ hχ => ?_)
            rw [leaf_sum_ricci_fixed_modulus_n_cut θ ε x g M H Z χ]
            exact norm_add_le _ _
      _ = _ := Finset.sum_add_distrib
  calc
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
        ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖
        ≤ (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
            ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                    n.Coprime (M f χ) ∧ (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 2 * ε)),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) +
          (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
            ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                    n.Coprime (M f χ) ∧ x ^ ((5 - 5 * θ) / 2 + 2 * ε) < (n : ℝ)),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) := hsplit
    _ ≤ K1 * x ^ θ / Real.log x ^ (A + 5) + K2 * x ^ θ / Real.log x ^ (A + 5) :=
        add_le_add hlow hhigh
    _ = (K1 + K2) * x ^ θ / Real.log x ^ (A + 5) := by ring

end LeanLab.Cai2002
