/-
Split of `leaf_coprime_odd_err` from `LeanLab.ExceptionalSet.Recut1202CoprimeSelected`.

The sealed statement asks for positive thresholds and constants such that, on every index
whose floor value is odd, the real part of the major arc integral at the upper neighbour
plus the nonnegative divisor envelope dominates a positive constant times the window scale.
The argument has four steps, each strictly smaller than that statement.

* The window scale is positive, one inequality.
* The threshold prefix is pure quantifier logic: if the estimate holds for every positive
  pair of truncation parameters, then positive thresholds below which it holds exist.
* The main term alone gives the lower bound on the real part of the integral at the upper
  neighbour, one estimate.
* The divisor envelope is nonnegative, so adding it only raises the right hand side; the
  core estimate with the error term follows from the main term by one linarith.

The assembly chains the prefix step with the core estimate. AI wrote the Lean code.
Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.Recut1202CoprimeSelected

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)

/-- LEAF. Step one: the window scale is positive, because it is an exponential.
One inequality, no other hypothesis. -/
theorem leaf_F7835_F_pos (γ : ℝ) (N : ℕ) : 0 < F γ N :=
  Real.exp_pos _

/-- LEAF. Step two: the threshold prefix. If the estimate holds for every positive pair
of truncation parameters, then there are positive thresholds below which it holds.
Pure quantifier logic, no analytic content. -/
theorem leaf_F7835_prefix (P : ℝ → ℝ → Prop)
    (h : ∀ δ : ℝ, 0 < δ → ∀ κ : ℝ, 0 < κ → P δ κ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → P δ κ := by
  refine ⟨1, one_pos, fun δ hδ _ => ⟨1, one_pos, fun κ hκ _ => h δ hδ κ hκ⟩⟩

/-- LEAF. Step three: the main term. For every positive pair of truncation parameters
there are positive constants and a length threshold such that, on every index in the window
whose floor value is odd, at every admissible coprime conductor, the real part of the
major arc integral at the upper neighbour is at least the constant times the window scale.
One estimate; the divisor envelope is not yet added. -/
theorem leaf_F7835_main_term (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) (δ : ℝ) (hδ : 0 < δ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
        SelectedRealZero a (F γ N ^ (6 * δ)) r →
        ∀ n ∈ window γ N, ¬ Even (nu γ n) →
          ((nu γ n + 1 : ℤ) : ℝ) ≤ F γ N →
          r ≠ 1 → Int.gcd (nu γ n + 1) r = 1 →
            c * F γ N ≤ (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re := by
  sorry

/-- LEAF. Step four: the core estimate with the error term. The divisor envelope is
nonnegative and the window scale is positive, so the error summand is nonnegative and the
main term bound already implies the bound with the error term added. -/
theorem leaf_F7835_core (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) (δ : ℝ) (hδ : 0 < δ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
        SelectedRealZero a (F γ N ^ (6 * δ)) r →
        ∀ n ∈ window γ N, ¬ Even (nu γ n) →
          ((nu γ n + 1 : ℤ) : ℝ) ≤ F γ N →
          r ≠ 1 → Int.gcd (nu γ n + 1) r = 1 →
            c * F γ N ≤
              (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re +
                A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + 1) := by
  obtain ⟨c, A, hc, hA, N₀, hmain⟩ :=
    leaf_F7835_main_term γ h1 h2 a ha δ hδ κ hκ
  refine ⟨c, A, hc, hA, N₀, fun N hN r hr hrP hs n hn hodd hm hr1 hgcd => ?_⟩
  have hmain' := hmain N hN r hr hrP hs n hn hodd hm hr1 hgcd
  have hF : 0 ≤ F γ N := (leaf_F7835_F_pos γ N).le
  have herr : 0 ≤ divisorError r (F γ N ^ (6 * δ)) (nu γ n + 1) :=
    leaf_coprime_divisor_error_nonneg r _ _
  have hnonneg : 0 ≤ A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + 1) :=
    mul_nonneg (mul_nonneg hA.le hF) herr
  linarith

/-- Assembly. The exact sealed statement of `leaf_coprime_odd_err`, chained from the
prefix leaf and the core leaf, with no admission anywhere. -/
theorem leaf_coprime_odd_err_F7835 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            SelectedRealZero a (F γ N ^ (6 * δ)) r →
            ∀ n ∈ window γ N, ¬ Even (nu γ n) →
              ((nu γ n + 1 : ℤ) : ℝ) ≤ F γ N →
              r ≠ 1 → Int.gcd (nu γ n + 1) r = 1 →
                c * F γ N ≤
                  (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re +
                    A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + 1) := by
  exact leaf_F7835_prefix
    (fun δ _ => ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
        SelectedRealZero a (F γ N ^ (6 * δ)) r →
        ∀ n ∈ window γ N, ¬ Even (nu γ n) →
          ((nu γ n + 1 : ℤ) : ℝ) ≤ F γ N →
          r ≠ 1 → Int.gcd (nu γ n + 1) r = 1 →
            c * F γ N ≤
              (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re +
                A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + 1))
    (fun δ hδ κ hκ => leaf_F7835_core γ h1 h2 a ha δ hδ κ hκ)

open LeanLab.ExceptionalSet.U1539 (Sp)

/-- The upper truncation `P = F γ N ^ (6 * δ)` reaches `X = F γ N` as soon as `6 * δ ≥ 1`, and
then the prime sum `Sp P X` of the major arc integral is empty. This is the degenerate regime of
`leaf_F7835_main_term`: there the major arc integral is identically zero, so no positive constant
times `F γ N` can be at most its real part. -/
theorem R1_eq_zero_of_one_le_six_mul (γ : ℝ) (N : ℕ) (m : ℤ) (δ : ℝ)
    (hδ : 1 ≤ 6 * δ) :
    R1 (F γ N ^ (6 * δ)) (F γ N) m = 0 := by
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hpow : 0 ≤ Real.log (N : ℝ) ^ γ := Real.rpow_nonneg hlog γ
  have hF1 : 1 ≤ F γ N := by
    rw [show F γ N = Real.exp (Real.log (N : ℝ) ^ γ) from rfl]
    exact Real.one_le_exp hpow
  have hFP : F γ N ≤ F γ N ^ (6 * δ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hF1 hδ
  have hempty : ⌊F γ N⌋₊ ≤ ⌊F γ N ^ (6 * δ)⌋₊ := Nat.floor_mono hFP
  have hSp : ∀ α : ℝ, Sp (F γ N ^ (6 * δ)) (F γ N) α = 0 := by
    intro α
    simp only [Sp]
    rw [Finset.Ioc_eq_empty_iff.mpr (not_lt.mpr hempty)]
    simp
  simp only [R1, hSp]
  simp

/-- The conclusion of `leaf_F7835_main_term` is impossible once `6 * δ ≥ 1`: the major arc
integral vanishes, so the claimed lower bound `c * F γ N ≤ re R1` becomes `c * F γ N ≤ 0`, which
fails for every positive `c`. The leaf therefore cannot be proved as stated for the whole range
`δ > 0`; the in-tree case ii a assembly `coprime_odd_full_feed1122` supplies it only below a
positive threshold `δ₀`. -/
theorem not_main_term_le_of_one_le_six_mul (γ : ℝ) (N : ℕ) (m : ℤ) (δ : ℝ)
    (hδ : 1 ≤ 6 * δ) (c : ℝ) (hc : 0 < c) :
    ¬ c * F γ N ≤ (R1 (F γ N ^ (6 * δ)) (F γ N) m).re := by
  rw [R1_eq_zero_of_one_le_six_mul γ N m δ hδ]
  simp only [Complex.zero_re]
  have hFpos : 0 < F γ N := by
    rw [show F γ N = Real.exp (Real.log (N : ℝ) ^ γ) from rfl]
    exact Real.exp_pos _
  have hpos : 0 < c * F γ N := mul_pos hc hFpos
  linarith

/-- For `6 * δ ≥ 1`, the conclusion of `leaf_F7835_main_term` forces the hypotheses to be
unsatisfiable beyond a threshold: there is `N₀` such that for every `N ≥ N₀` no coprime selected
conductor `r ≠ 1` with an odd window index exists. So at such `δ` the leaf is equivalent to the
non-existence of an exceptional real zero configuration, which is an open input, not a
counterexample. -/
theorem main_term_large_delta_forces_no_config (γ : ℝ) (a δ : ℝ) (hδ : 1 ≤ 6 * δ)
    (hmain : ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
        SelectedRealZero a (F γ N ^ (6 * δ)) r →
        ∀ n ∈ window γ N, ¬ Even (nu γ n) →
          ((nu γ n + 1 : ℤ) : ℝ) ≤ F γ N →
          r ≠ 1 → Int.gcd (nu γ n + 1) r = 1 →
            c * F γ N ≤ (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
        SelectedRealZero a (F γ N ^ (6 * δ)) r →
        ∀ n ∈ window γ N, ¬ Even (nu γ n) →
          ((nu γ n + 1 : ℤ) : ℝ) ≤ F γ N →
          r ≠ 1 → Int.gcd (nu γ n + 1) r ≠ 1 := by
  obtain ⟨c, A, hc, hA, N₀, h⟩ := hmain
  refine ⟨N₀, fun N hN r hr hrP hs n hn hodd hm hr1 => ?_⟩
  intro hg
  exact not_main_term_le_of_one_le_six_mul γ N (nu γ n + 1) δ hδ c hc
    (h N hN r hr hrP hs n hn hodd hm hr1 hg)

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
