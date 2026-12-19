/-
Fourth split, of `leaf_karLemma2_shifted_average_bound` of `SPLIT_s5_S5_03c_weyl_shift`, Karacuba
1971 Lemma 2 p. 243 to 244, cited there without proof to Vinogradov [2].

Source read for this split: I. M. Vinogradov, The Method of Trigonometrical Sums in the Theory of
Numbers, translation of the 1947 monograph by K. F. Roth and A. Davenport, Interscience 1954,
Chapter VI, Lemma 6 p. 96 to 101 and Theorem I p. 101 to 105. The 1971 Russian edition that
Karacuba cites was NOT readable in this session, so the explicit constant `(8n)^(0.5 n l)` is
unverified against the source; see the notes file. The proof in the source uses a SINGLE shift
`x ↦ x + y`, `0 ≤ y < Y`, not the double shift `x + y z`; so the split takes `Z = 1`.

* `karTaylorCoeff`: NEW DEFINITION, display (28) p. 98, `Y_s = m f^(s)(y) / s!`.
* `karLemma2_taylor_shift`: PROVED, display (28) and the display after it p. 98: the shifted sum
  has the same modulus as the sum with the Taylor coefficients `Y_s(y)`.
* `karLemma2_power_mean`: PROVED, display (27) p. 97, Holder: the mean of the `|S(y)|` is at most
  the power mean of order `2B`.
* `karLemma2_coeff_perturb`: PROVED, helper for the next step, p. 98: moving the coefficients
  inside the box `Ω_y` changes the sum by `O(P^(1-ρ'))`, in explicit form. Not in the assembly.
* `leaf_karLemma2_power_mean_bound`: PROVED by delegation to `s5_03_power_mean_bound_of_leaves`,
  CONDITIONAL ON `KarLemma1`: the rest of Lemma 6
  and of Theorem I, for the power mean of the Taylor form sums.
* `leaf_karLemma2_shifted_average_bound_of_leaves`: the parent leaf verbatim, PROVED from them.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.ExceptionalSet.SPLIT_s5_S5_03c_weyl_shift

namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open LeanLab.ExceptionalSet.U1539

/-- Vinogradov 1947, Roth and Davenport translation, Chapter VI display (28) p. 98: the Taylor
coefficient `Y_s = Y_s(y) = m f^(s)(y) / s!` of `m f(y + x)` in powers of `x`, for
`f(x) = α_{n+1} x^(n+1) + ... + α_1 x`; explicitly `m Σ_j C(j, s) α_j y^(j - s)`, where the
terms with `j < s` vanish because the binomial coefficient does. In particular
`Y_{n+1} = m α_{n+1}`. -/
noncomputable def karTaylorCoeff (m n : ℕ) (α : ℕ → ℝ) (y s : ℕ) : ℝ :=
  m * ∑ j ∈ Finset.Icc 1 (n + 1), (Nat.choose j s : ℝ) * α j * (y : ℝ) ^ (j - s)

private theorem eC_add_w (a b : ℝ) : eC (a + b) = eC a * eC b := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem sum_Icc_one_eq_range (g : ℕ → ℝ) (N : ℕ) :
    ∑ s ∈ Finset.Icc 1 N, g s = ∑ i ∈ Finset.range N, g (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private theorem eC_sub_le_w (a b : ℝ) : ‖eC a - eC b‖ ≤ 2 * Real.pi * |a - b| := by
  have h : eC a = eC b * eC (a - b) := by
    rw [← eC_add_w]; congr 1; ring
  rw [h, ← mul_sub_one, norm_mul, norm_eC, one_mul]
  have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (a - b))
  have h3 : eC (a - b) = Complex.exp (Complex.I * ((2 * Real.pi * (a - b) : ℝ) : ℂ)) := by
    unfold eC; congr 1; push_cast; ring
  rw [h3]
  refine h2.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

/- Steps left in the source for the LEAF below: replace each `(Y_1, ..., Y_n)` by a box `Ω_y` of
sides `P^(-s-ρ')` at cost `O(P^(1-ρ'))` per sum, see `karLemma2_coeff_perturb`, and integrate over
the box, p. 98 to 99; the boxes cover each point modulo one at most
`H = (m + q P^(1-r-ρ'))(P q^(-1) + 1)` times, by the elimination p. 99 to 100 and Lemma 8c of
Chapter I, which is Karacuba Lemma 3; the remaining integral over the unit cube is the mean value
of Lemma 1; then the choice of `k` and the exponent arithmetic of p. 102 to 105. -/

/-- PROVED by delegation to `s5_03_power_mean_bound_of_leaves` of the imported
`SPLIT_s5_S5_03_mvt_range`, whose statement is this one with `karTaylorCoeff` unfolded:
Vinogradov 1947 Chapter VI, the rest of Lemma 6 p. 98 to 101 and of Theorem I p. 101 to
105, which is Karacuba 1971 Lemma 2 p. 243 to 244 for `n ≥ 12`, CONDITIONAL ON `KarLemma1`, in
the range `P ≥ (8 n)^(13 n^3)`, `m < P^(τ/2)`. There are a shift length `Y ≥ 1`, in the
source `Y = [P^(1-ρ')]`, and a Holder exponent `2B`, in the source `B = b (k + h)`, such that the
power mean of order `2B` over `1 ≤ y ≤ Y` of the Taylor form sums
`|Σ_x e(Y_1(y) x + ... + Y_{n+1}(y) x^(n+1))|`, plus the shift loss `2 Y`, stays below
`(8n)^(0.5 n l) m^(2ρ/τ) P^(1-ρ)`. -/
theorem leaf_karLemma2_power_mean_bound (h1 : KarLemma1) :
    ∀ n m P : ℕ, 12 ≤ n → 0 < m → 0 < P → ∀ α : ℕ → ℝ, ∀ r : ℕ, 2 ≤ r → r ≤ n + 1 →
    ∀ (a : ℤ) (q : ℕ) (θ : ℝ), Int.gcd a q = 1 → 1 < q → (q : ℝ) < (P : ℝ) ^ r → |θ| ≤ 1 →
      α r = a / q + θ / (q : ℝ) ^ 2 →
      (8 * (n : ℝ)) ^ (13 * n ^ 3) ≤ (P : ℝ) →
      (m : ℝ) < (P : ℝ) ^ (karTau P q r / 2) →
      let τ := karTau P q r
      let l := Real.log (12 * n * (n + 1) / τ)
      let ρ := τ / (3 * (n : ℝ) ^ 2 * l)
      ∃ Y B : ℕ, 1 ≤ Y ∧ 1 ≤ B ∧
        ((1 / (Y : ℝ)) * ∑ y ∈ Finset.Icc 1 Y,
          ‖∑ x ∈ Finset.Icc 1 P,
            eC (∑ s ∈ Finset.Icc 1 (n + 1), karTaylorCoeff m n α y s * (x : ℝ) ^ s)‖ ^ (2 * B))
          ^ ((1 : ℝ) / (2 * B))
        + 2 * (Y : ℝ) <
        (8 * n : ℝ) ^ (0.5 * n * l) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) := by
  exact s5_03_power_mean_bound_of_leaves h1

/-- PROVED from the leaf, the Taylor identity and Holder: the statement of
`leaf_karLemma2_shifted_average_bound` verbatim, with `Z = 1`. -/
theorem leaf_karLemma2_shifted_average_bound_of_leaves (h1 : KarLemma1) :
    ∀ n m P : ℕ, 12 ≤ n → 0 < m → 0 < P → ∀ α : ℕ → ℝ, ∀ r : ℕ, 2 ≤ r → r ≤ n + 1 →
    ∀ (a : ℤ) (q : ℕ) (θ : ℝ), Int.gcd a q = 1 → 1 < q → (q : ℝ) < (P : ℝ) ^ r → |θ| ≤ 1 →
      α r = a / q + θ / (q : ℝ) ^ 2 →
      (8 * (n : ℝ)) ^ (13 * n ^ 3) ≤ (P : ℝ) →
      (m : ℝ) < (P : ℝ) ^ (karTau P q r / 2) →
      let τ := karTau P q r
      let l := Real.log (12 * n * (n + 1) / τ)
      let ρ := τ / (3 * (n : ℝ) ^ 2 * l)
      ∃ Y Z : ℕ, 1 ≤ Y ∧ 1 ≤ Z ∧
        (1 / ((Y : ℝ) * Z)) * ∑ y ∈ Finset.Icc 1 Y, ∑ z ∈ Finset.Icc 1 Z,
          ‖∑ x ∈ Finset.Icc 1 P,
            eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * ((x : ℝ) + y * z) ^ j)‖
        + 2 * (Y : ℝ) * Z <
        (8 * n : ℝ) ^ (0.5 * n * l) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) := by
  intro n m P hn hm hP α r hr2 hr a q θ hg hq hqP hθ hα hlarge hs
  obtain ⟨Y, B, hY, hB, hb⟩ := leaf_karLemma2_power_mean_bound h1 n m P hn hm hP α r hr2 hr
    a q θ hg hq hqP hθ hα hlarge hs
  intro τ l ρ
  refine ⟨Y, 1, hY, le_refl 1, ?_⟩
  refine lt_of_le_of_lt ?_ hb
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, mul_one]
  have hpm := karLemma2_power_mean
    (fun y => ‖∑ x ∈ Finset.Icc 1 P,
      eC (∑ s ∈ Finset.Icc 1 (n + 1), karTaylorCoeff m n α y s * (x : ℝ) ^ s)‖)
    (fun _ => norm_nonneg _) Y B hY hB
  have hEq : ∑ y ∈ Finset.Icc 1 Y, ‖∑ x ∈ Finset.Icc 1 P,
        eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * ((x : ℝ) + y) ^ j)‖ =
      ∑ y ∈ Finset.Icc 1 Y, ‖∑ x ∈ Finset.Icc 1 P,
        eC (∑ s ∈ Finset.Icc 1 (n + 1), karTaylorCoeff m n α y s * (x : ℝ) ^ s)‖ :=
    Finset.sum_congr rfl fun y _ => karLemma2_taylor_shift m n P α y
  rw [hEq]
  linarith

/-- Twin: the assembly has exactly the type of the open leaf. -/
example : type_of% @leaf_karLemma2_shifted_average_bound :=
  @leaf_karLemma2_shifted_average_bound_of_leaves

end LeanLab.ExceptionalSet.U1539.KaracubaSplit

#print axioms LeanLab.ExceptionalSet.U1539.KaracubaSplit.leaf_karLemma2_shifted_average_bound_of_leaves
#print axioms LeanLab.ExceptionalSet.U1539.KaracubaSplit.karLemma2_taylor_shift
#print axioms LeanLab.ExceptionalSet.U1539.KaracubaSplit.karLemma2_taylor_point
#print axioms LeanLab.ExceptionalSet.U1539.KaracubaSplit.karLemma2_power_mean
#print axioms LeanLab.ExceptionalSet.U1539.KaracubaSplit.karLemma2_coeff_perturb
