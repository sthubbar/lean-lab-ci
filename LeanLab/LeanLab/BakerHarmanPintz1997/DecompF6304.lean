/-
SPLIT of large_prime_transfer (FREE-nv-1 task6304).
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BakerHarmanPintz1997.Decomp409c

noncomputable section
namespace LeanLab.BakerHarmanPintz1997.DecompF6304
open Finset Decomp1518
open LeanLab.BakerHarmanPintz1997.Decomp409c
attribute [local instance] Classical.propDecidable

/-- LEAF. The regrouped form of primePart 2, obtained by applying
`primePart_regroup` with the large-prime filter, satisfies Holds42.
This is the core analytic step: the large-pm prime error sum inherits
the transfer estimate from the regrouped coefficient family. -/
theorem large_prime_transfer_regrouped_holds42 :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
    ∀ (B : ℝ) (a b : ℝ → ℕ → ℂ) (M N z : ℝ → ℝ),
      (∀ x k, ‖a x k‖ ≤ tau k ^ B) → (∀ x k, ‖b x k‖ ≤ tau k ^ B) →
      Ev (fun x => z x = x ^ (0.1 : ℝ) ∧ M x ≤ N x ∧ N x ≤ x ^ (0.4 : ℝ)) →
      Holds42 ε fun x k =>
        ∑ n ∈ Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, if n ∣ k then
          ∑ u ∈ (k / n).divisors, ∑ p ∈ u.primeFactors,
            if u / p ∈ Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊ ∧ wof x ≤ (p : ℝ) ∧ (p : ℝ) < z x ∧
              primeRegion x (u / p) p = 2 then
              a x (u / p) * b x n * psi (k / n / u) (p : ℝ) else 0 else 0 := by
  sorry

/-- LEAF. The primePart 2 coefficients agree eventually with the regrouped
form from `primePart_regroup`. This is the identity step: for large x and
positive k, the two double sums are equal termwise. -/
theorem large_prime_transfer_congr :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
    ∀ (B : ℝ) (a b : ℝ → ℕ → ℂ) (M N z : ℝ → ℝ),
      (∀ x k, ‖a x k‖ ≤ tau k ^ B) → (∀ x k, ‖b x k‖ ≤ tau k ^ B) →
      Ev (fun x => z x = x ^ (0.1 : ℝ) ∧ M x ≤ N x ∧ N x ≤ x ^ (0.4 : ℝ)) →
      Ev (fun x => ∀ k : ℕ, 0 < k →
        primePart 2 x (a x) (b x) (M x) (N x) (wof x) (z x) k =
        (∑ n ∈ Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, if n ∣ k then
          ∑ u ∈ (k / n).divisors, ∑ p ∈ u.primeFactors,
            if u / p ∈ Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊ ∧ wof x ≤ (p : ℝ) ∧ (p : ℝ) < z x ∧
              primeRegion x (u / p) p = 2 then
              a x (u / p) * b x n * psi (k / n / u) (p : ℝ) else 0 else 0)) := by
  sorry

/-- LEAF. The large-prime range term bounds: for region 2, each term in the
primePart 2 sum satisfies the cofactor bound h ≤ x^0.18 and the two displayed
ratios mp/n ≤ x^0.1 and n/(mp) ≤ 2 x^(-0.06). This leaf collects the numerical
inputs from `large_prime_term_bounds` into a single eventually-true statement. -/
theorem large_prime_transfer_term_bounds :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
    ∀ (B : ℝ) (a b : ℝ → ℕ → ℂ) (M N z : ℝ → ℝ),
      (∀ x k, ‖a x k‖ ≤ tau k ^ B) → (∀ x k, ‖b x k‖ ≤ tau k ^ B) →
      Ev (fun x => z x = x ^ (0.1 : ℝ) ∧ M x ≤ N x ∧ N x ≤ x ^ (0.4 : ℝ)) →
      Ev (fun x => ∀ (k m n p : ℕ), 0 < k → m * n ∣ k → p ∣ k / (m * n) →
        primeRegion x m p = 2 →
        ((k / (m * n) / p : ℕ) : ℝ) ≤ x ^ (0.18 : ℝ) ∧
        ((m : ℝ) * (p : ℝ)) / (n : ℝ) ≤ x ^ (0.1 : ℝ) ∧
        (n : ℝ) / ((m : ℝ) * (p : ℝ)) ≤ 2 * x ^ (-0.06 : ℝ)) := by
  sorry

/-- Assembly: large_prime_transfer for the region-2 (large pm) case.
Proved from the three leaves above: the regrouped form satisfies Holds42,
primePart 2 agrees eventually with the regrouped form, and the term bounds
hold eventually. The assembly chains these with `holds42_congr_ev`. -/
theorem large_prime_transfer_F6304 :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
    ∀ (B : ℝ) (a b : ℝ → ℕ → ℂ) (M N z : ℝ → ℝ),
      (∀ x k, ‖a x k‖ ≤ tau k ^ B) → (∀ x k, ‖b x k‖ ≤ tau k ^ B) →
      Ev (fun x => z x = x ^ (0.1 : ℝ) ∧ M x ≤ N x ∧ N x ≤ x ^ (0.4 : ℝ)) →
      Holds42 ε fun x k => primePart 2 x (a x) (b x) (M x) (N x) (wof x) (z x) k := by
  obtain ⟨ε1, hε1, h1⟩ := large_prime_transfer_regrouped_holds42
  obtain ⟨ε2, hε2, h2⟩ := large_prime_transfer_congr
  refine ⟨min ε1 ε2, lt_min hε1 hε2, fun ε hε hεsmall B a b M N z ha hb hcond => ?_⟩
  have hε1' : ε < ε1 := hεsmall.trans_le (min_le_left _ _)
  have hε2' : ε < ε2 := hεsmall.trans_le (min_le_right _ _)
  have hreg := h1 ε hε hε1' B a b M N z ha hb hcond
  have hcongr := h2 ε hε hε2' B a b M N z ha hb hcond
  refine holds42_congr_ev ?_ hreg
  obtain ⟨X, hX⟩ := hcongr
  exact ⟨X, fun x hx k hk => (hX x hx k hk).symm⟩

end LeanLab.BakerHarmanPintz1997.DecompF6304
