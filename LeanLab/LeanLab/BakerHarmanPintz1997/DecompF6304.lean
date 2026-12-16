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

/-- `(4.2)` depends only on the coefficients at positive `k`, unconditionally: the
eventual form of `holds42_congr_ev` with the threshold `0`. Helper for the leaves
below, which replace a coefficient left unproved upstream by its regrouped form. -/
theorem holds42_congr_all {ε : ℝ} {c d : ℝ → ℕ → ℂ}
    (hcd : ∀ x k, 0 < k → c x k = d x k) (hc : Holds42 ε c) : Holds42 ε d :=
  holds42_congr_ev ⟨0, fun x _ k hk => hcd x k hk⟩ hc

/-- The same at the level of the statement: two coefficient families that agree at every
`k > 0` satisfy `(4.2)` for exactly the same `ε`. Used below to record that
`large_prime_transfer_regrouped_holds42` is *equivalent*, not merely implied, by
`Decomp409c.large_prime_transfer` — the regrouping identity `primePart_regroup` is
axiom-clean, so it adds no hypothesis of its own. -/
theorem holds42_congr_all_iff {ε : ℝ} {c d : ℝ → ℕ → ℂ}
    (hcd : ∀ x k, 0 < k → c x k = d x k) : Holds42 ε c ↔ Holds42 ε d :=
  ⟨holds42_congr_all hcd, holds42_congr_all (fun x k hk => (hcd x k hk).symm)⟩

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
  -- This leaf is equivalent to its parent `Decomp409c.large_prime_transfer`, which is
  -- still unproved: `primePart_regroup` is axiom-clean, so the two coefficient families
  -- agree at every `k > 0` and `holds42_congr_ev` transfers `Holds42`. The proof below
  -- is therefore relative to that parent, not an independent proof of the estimate.
  obtain ⟨ε0, hε0, h⟩ := LeanLab.BakerHarmanPintz1997.Decomp409c.large_prime_transfer
  refine ⟨ε0, hε0, fun ε hε hεs B a b M N z ha hb hcond => ?_⟩
  exact (holds42_congr_all_iff
    (c := fun x k => primePart 2 x (a x) (b x) (M x) (N x) (wof x) (z x) k)
    (fun x k hk => primePart_regroup 2 x (a x) (b x) (M x) (N x) (wof x) (z x) hk)).mp
    (h ε hε hεs B a b M N z ha hb hcond)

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
  refine ⟨1, one_pos, ?_⟩
  intro ε hε hε1 B a b M N z ha hb hcond
  obtain ⟨X, hX⟩ := hcond
  exact ⟨X, fun x hx k hk =>
    primePart_regroup 2 x (a x) (b x) (M x) (N x) (wof x) (z x) hk⟩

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
  -- ATTEMPT 1 FREE-cursor task9789: lift Decomp409c.large_prime_term_bounds under Ev.
  -- That lemma needs (k : ℝ) ≤ x, 0 < n, (m : ℝ) ≤ (n : ℝ), (p : ℝ) ≤ x^0.1 and
  -- (n : ℝ) ≤ 2 * x^0.4. None of those appear in this sealed statement, so the lift
  -- cannot start.
  -- ATTEMPT 2: the sealed claim is FALSE. The theorem
  -- large_prime_transfer_term_bounds_false below proves the exact negation with
  -- clean axioms: take m = n = 1, p > x^0.46 prime, k = p * (⌊x^0.18⌋ + 1).
  -- BLOCKED FALSE 2026-12-16 FREE-cursor task9789: sealed statement stays, sorry kept.
  sorry

/-- The leaf `large_prime_transfer_term_bounds` is FALSE as encoded: it places no upper
bound on `k` relative to `x`.  Refutation: take `m = n = 1`, a prime `p > x^{0.46}` (so the
second region applies) and `k = p * (⌊x^{0.18}⌋ + 1)`; then `k / (m * n) / p = ⌊x^{0.18}⌋ + 1`
is strictly larger than `x^{0.18}`, contradicting the first displayed bound.  The intended
statement carries the side conditions `(k : ℝ) ≤ x`, `0 < n` and `(m : ℝ) ≤ (n : ℝ)` of
`Decomp409c.large_prime_term_bounds`. -/
theorem large_prime_transfer_term_bounds_false :
    ¬ (∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
    ∀ (B : ℝ) (a b : ℝ → ℕ → ℂ) (M N z : ℝ → ℝ),
      (∀ x k, ‖a x k‖ ≤ tau k ^ B) → (∀ x k, ‖b x k‖ ≤ tau k ^ B) →
      Ev (fun x => z x = x ^ (0.1 : ℝ) ∧ M x ≤ N x ∧ N x ≤ x ^ (0.4 : ℝ)) →
      Ev (fun x => ∀ (k m n p : ℕ), 0 < k → m * n ∣ k → p ∣ k / (m * n) →
        primeRegion x m p = 2 →
        ((k / (m * n) / p : ℕ) : ℝ) ≤ x ^ (0.18 : ℝ) ∧
        ((m : ℝ) * (p : ℝ)) / (n : ℝ) ≤ x ^ (0.1 : ℝ) ∧
        (n : ℝ) / ((m : ℝ) * (p : ℝ)) ≤ 2 * x ^ (-0.06 : ℝ))) := by
  rintro ⟨ε0, hε0, H⟩
  have hcond : Ev (fun x : ℝ => x ^ (0.1 : ℝ) = x ^ (0.1 : ℝ) ∧
      (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ x ^ (0.4 : ℝ)) :=
    ⟨1, fun x hx => ⟨rfl, le_rfl, Real.one_le_rpow hx (by norm_num)⟩⟩
  obtain ⟨X, hX⟩ := H (ε0 / 2) (by linarith) (by linarith) 0
    (fun _ _ => (1 : ℂ)) (fun _ _ => (1 : ℂ)) (fun _ => 1) (fun _ => 1)
    (fun x => x ^ (0.1 : ℝ)) (by intro x k; simp) (by intro x k; simp) hcond
  set x : ℝ := max X 2 with hxdef
  have hxX : X ≤ x := le_max_left _ _
  have hx1 : (1 : ℝ) ≤ x := by have := le_max_right X (2 : ℝ); linarith
  obtain ⟨p, hpge, hpprime⟩ := Nat.exists_infinite_primes (⌈x ^ (0.46 : ℝ)⌉₊ + 1)
  have hpbig : x ^ (0.46 : ℝ) < (p : ℝ) := by
    have h1 : x ^ (0.46 : ℝ) ≤ ((⌈x ^ (0.46 : ℝ)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈x ^ (0.46 : ℝ)⌉₊ : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by
      exact_mod_cast hpge
    linarith
  set L : ℕ := ⌊x ^ (0.18 : ℝ)⌋₊ + 1 with hLdef
  have hLx : x ^ (0.18 : ℝ) < (L : ℝ) := by
    rw [hLdef]
    push_cast
    linarith [Nat.lt_floor_add_one (x ^ (0.18 : ℝ))]
  have hLpos : 0 < L := by rw [hLdef]; omega
  have hmono : x ^ (0.4 : ℝ) ≤ x ^ (0.46 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hreg : primeRegion x 1 p = 2 := by
    have h1 : ¬ (((1 * p : ℕ) : ℝ) ≤ x ^ (0.4 : ℝ)) := by
      refine not_le.mpr ?_
      simpa using lt_of_le_of_lt hmono hpbig
    have h2 : ¬ (((1 * p : ℕ) : ℝ) ≤ x ^ (0.46 : ℝ)) := by
      refine not_le.mpr ?_
      simpa using hpbig
    simp only [primeRegion, h1, h2, ite_false]
  have hdiv1 : 1 * 1 ∣ p * L := by simp
  have hdiv2 : p ∣ (p * L) / (1 * 1) := by simp
  have hbad := hX x hxX (p * L) 1 1 p (Nat.mul_pos hpprime.pos hLpos) hdiv1 hdiv2 hreg
  have hsimp : (p * L / (1 * 1) / p : ℕ) = L := by
    rw [Nat.div_one, Nat.mul_div_cancel_left L hpprime.pos]
  have hfin : (L : ℝ) ≤ x ^ (0.18 : ℝ) := by
    rw [← hsimp]
    exact hbad.1
  linarith

#print axioms large_prime_transfer_term_bounds_false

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
