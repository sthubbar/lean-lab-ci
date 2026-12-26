/-
Split of `leaf_display71_paper_half_normalized_display` of
`SPLIT_display71_paper_half.lean`. The normalized half-range display is
separated into three leaves: the unnormalized half-range display with the
singular product kept and the bracket restricted to the nonnegative range, the
lower comparison of the singular product with its main factor, and the
nonnegativity of the main factor. The assembly combines them by a sign split on
the bracket and reuses the proved nonnegativity of the right side.
-/
import LeanLab.Teravainen2016.SPLIT_display71_paper_half

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- LEAF: the half-range display inequality with the singular product kept as
printed, restricted to `0 < ε ≤ 1`, `3 Q ≤ N`, and to a nonnegative bracket
`∑ χ(t - n) - ε N / Q ≥ 0`. It is the weighted prime lower-bound inequality
before the singular product is compared with its main factor. -/
theorem leaf_display71_paper_half_unnormalized_positive_bracket :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ Cc : ℕ, ∃ A : ℕ,
      ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → (Cc : ℝ) ^ 20 ≤ w →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ N₀ : ℕ,
      ∀ χ : ℤ → ℝ, (∀ n, 0 ≤ χ n) →
      ∀ (c : Fin Cc → ℂ) (α : Fin Cc → ℝ), (∀ k, ‖c k‖ ≤ Cc) →
        (∀ n : ℤ, (χ n : ℂ) = ∑ k, c k * eC (α k * n)) →
      ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℕ, 1 ≤ Q →
        (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
        Lemma71Adapted α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
        3 * Q ≤ N →
        ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
        ∀ t : ℤ, |(t : ℝ)| ≤ 5 * (N : ℝ) / 3 → ∀ c₀ ∈ QRes Q (WW J w) b,
          0 ≤ (∑ n ∈ (half N).filter (fun n => n % Q = c₀), χ (t - n)) - ε * N / Q →
          δ₀ * singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) *
              ((∑ n ∈ (half N).filter (fun n => n % Q = c₀), χ (t - n)) - ε * N / Q) ≤
            Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) *
              ∑ n ∈ ((half N).filter (fun n : ℕ => Good (WW J w * (n : ℤ) + b))).filter
                (fun n => n % Q = c₀), χ (t - n) := by
  sorry

/-- LEAF: the singular-product lower comparison for the shifted linear form
`Q W n + (W c₀ + b)`: an absolute positive constant times
`(W / φ(W))^(3/2) * Q / #(QRes Q W b)` is at most `singularS` of the form.
This is the local-factor estimate that replaces the singular product by its
main factor. -/
theorem leaf_display71_paper_half_singular_lower :
    ∃ cS : ℝ, 0 < cS ∧ ∀ J w : ℕ, 5 ≤ J → wBig ≤ w →
      ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
      ∀ Q : ℕ, 1 ≤ Q → ∀ c₀ ∈ QRes Q (WW J w) b,
        cS * (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) *
          ((Q : ℝ) / #(QRes Q (WW J w) b)) ≤
        singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) := by
  obtain ⟨cS, hcS, H⟩ := SingularLower1122d.singular_series_lower_proved
  exact ⟨cS, hcS, fun J w hJ hw b _ _ hAmen Q hQ c₀ hc₀ => H J w hJ hw b hAmen Q hQ c₀ hc₀⟩

/-- LEAF: the main factor `(W / φ(W))^(3/2) * Q / #(QRes Q W b)` is
nonnegative for every admissible modulus, shift and residue class, including
the degenerate case of an empty residue set where Lean division is zero. -/
theorem leaf_display71_paper_half_main_factor_nonneg (J w Q : ℕ) (b : ℤ) :
    0 ≤ (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) *
      ((Q : ℝ) / #(QRes Q (WW J w) b)) := by
  have hW : 0 < WW J w := WW_pos' J w
  have hWnat : 0 < (WW J w).toNat := by omega
  have hφnat : 0 < Nat.totient (WW J w).toNat := Nat.totient_pos.mpr hWnat
  have hφ : (0 : ℝ) < (Nat.totient (WW J w).toNat : ℝ) := by exact_mod_cast hφnat
  have hWr : (0 : ℝ) < (WW J w : ℝ) := by exact_mod_cast hW
  have hratio : 0 ≤ (WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ) := by positivity
  have hpow : 0 ≤ ((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_nonneg hratio _
  have hcard : (0 : ℝ) ≤ (#(QRes Q (WW J w) b) : ℕ) := Nat.cast_nonneg _
  have hq : 0 ≤ (Q : ℝ) / (#(QRes Q (WW J w) b) : ℕ) := div_nonneg (Nat.cast_nonneg Q) hcard
  exact mul_nonneg hpow hq

/-- The sealed statement, from the three leaves: the unnormalized display on
the positive bracket, the singular-product lower comparison, and the
nonnegativity of the main factor; the nonpositive bracket case is controlled by
the already proved nonnegativity of the right side. -/
theorem leaf_display71_paper_half_normalized_display_split :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ Cc : ℕ, ∃ A : ℕ,
      ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → (Cc : ℝ) ^ 20 ≤ w →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ N₀ : ℕ,
      ∀ χ : ℤ → ℝ, (∀ n, 0 ≤ χ n) →
      ∀ (c : Fin Cc → ℂ) (α : Fin Cc → ℝ), (∀ k, ‖c k‖ ≤ Cc) →
        (∀ n : ℤ, (χ n : ℂ) = ∑ k, c k * eC (α k * n)) →
      ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℕ, 1 ≤ Q →
        (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
        Lemma71Adapted α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
        3 * Q ≤ N →
        ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
        ∀ t : ℤ, |(t : ℝ)| ≤ 5 * (N : ℝ) / 3 → ∀ c₀ ∈ QRes Q (WW J w) b,
          δ₁ * (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) *
              ((Q : ℝ) / #(QRes Q (WW J w) b)) *
              (∑ n ∈ (half N).filter (fun n => n % Q = c₀), χ (t - n) - ε * N / Q) ≤
            Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) *
              ∑ n ∈ ((half N).filter (fun n : ℕ => Good (WW J w * (n : ℤ) + b))).filter
                (fun n => n % Q = c₀), χ (t - n) := by
  obtain ⟨δ₀, hδ₀, Hcore⟩ := leaf_display71_paper_half_unnormalized_positive_bracket
  obtain ⟨cS, hcS, Hsing⟩ := leaf_display71_paper_half_singular_lower
  refine ⟨δ₀ * cS, mul_pos hδ₀ hcS, ?_⟩
  intro Cc
  obtain ⟨A, HA⟩ := Hcore Cc
  refine ⟨A, ?_⟩
  intro J w hJ hw hCw ε hε hε1
  obtain ⟨N₀, HN₀⟩ := HA J w hJ hw hCw ε hε hε1
  refine ⟨N₀, ?_⟩
  intro χ hχ c α hc hrep N hN Q hQ hQle hAd h3Q b hb0 hbW hAmen t ht c₀ hc₀
  let M : ℝ := (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) *
      ((Q : ℝ) / #(QRes Q (WW J w) b))
  let B : ℝ := (∑ n ∈ (half N).filter (fun n => n % Q = c₀), χ (t - n)) - ε * N / Q
  let R : ℝ := Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) *
      ∑ n ∈ ((half N).filter (fun n : ℕ => Good (WW J w * (n : ℤ) + b))).filter
        (fun n => n % Q = c₀), χ (t - n)
  have hM : 0 ≤ M := by
    simpa [M] using leaf_display71_paper_half_main_factor_nonneg J w Q b
  have hS : cS * M ≤ singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) := by
    have h := Hsing J w hJ hw b hb0 hbW hAmen Q hQ c₀ hc₀
    simpa [M, mul_assoc] using h
  have hR : 0 ≤ R := by
    simpa [R] using leaf_display71_paper_half_right_nonnegative N Q hQ h3Q (WW J w) b c₀ t χ hχ
  have hgoal : δ₀ * cS * M * B ≤ R := by
    by_cases hB : 0 ≤ B
    · have hcore := HN₀ χ hχ c α hc hrep N hN Q hQ hQle hAd h3Q b hb0 hbW hAmen t ht c₀ hc₀
        (by simpa [B] using hB)
      have hcore' : δ₀ * singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) * B ≤ R := by
        simpa [B, R] using hcore
      have hstep : δ₀ * cS * M * B ≤
          δ₀ * singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) * B := by
        have h1 : cS * M * B ≤ singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) * B :=
          mul_le_mul_of_nonneg_right hS hB
        have h2 := mul_le_mul_of_nonneg_left h1 hδ₀.le
        calc δ₀ * cS * M * B = δ₀ * ((cS * M) * B) := by ring
          _ ≤ δ₀ * (singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) * B) := h2
          _ = δ₀ * singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) * B := by ring
      exact le_trans hstep hcore'
    · have hBle : B ≤ 0 := le_of_not_ge hB
      have hcoef : 0 ≤ δ₀ * cS * M := mul_nonneg (mul_nonneg hδ₀.le hcS.le) hM
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos hcoef hBle) hR
  simpa [M, B, R, mul_assoc] using hgoal

end LeanLab.Teravainen2016
