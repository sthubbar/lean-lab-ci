/-
Split of `display71_paper_dyad : Display71PaperOn dyad` from `SPLIT_display71_paper.lean`
into five open leaves and one closed assembly.

- `leaf_display71_paper_dyad_singularS_nonnegative`: nonnegativity of the singular product.
- `leaf_display71_paper_dyad_singular_upper`: the upper comparison of the singular product with
  `(W / phi(W))^(3/2) Q / #QRes`.
- `leaf_display71_paper_dyad_normalized_display`: the normalized display inequality on the
  dyadic range with the printed adapted hypothesis, restricted to small `ε` and `3 Q ≤ N`.
- `leaf_display71_paper_dyad_large_N_quarter`: the logarithmic-power estimate giving `3 Q ≤ N`
  eventually.
- `leaf_display71_paper_dyad_right_nonnegative`: nonnegativity of the right hand side for
  nonnegative `χ`.

The assembly replaces the singular product by its main factor using the upper comparison,
handles the sign cases of the bracket, and supplies the range condition from the large `N`
leaf. AI wrote the Lean code. The binary Goldbach conjecture is OPEN.
-/
import LeanLab.Teravainen2016.DecompF10414
import LeanLab.Teravainen2016.SPLIT_display71_half
import LeanLab.Teravainen2016.SPLIT_display71_paper

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-! ### Leaves -/

/-- LEAF: the singular product `singularS K c` is nonnegative for every pair of integers
`K`, `c`. Each local factor is a nonnegative quotient. This separates the sign of the
singular factor from the analytic estimate. -/
theorem leaf_display71_paper_dyad_singularS_nonnegative (K c : ℤ) :
    0 ≤ singularS K c := by
  exact _root_.LeanLab.Teravainen2016.leaf_display71_dyad_singularS_nonnegative K c

/-- LEAF: the upper half of the singular product comparison. There is an absolute constant
`cU > 0` such that for every admissible pair `J, w`, every amenable shift `0 ≤ b < WW J w`
and every `c₀ ∈ QRes Q (WW J w) b`, the singular product is at most `cU` times
`(W / phi(W))^(3/2) * Q / #QRes`. This isolates the local-factor bookkeeping from the
weighted prime estimate. -/
theorem leaf_display71_paper_dyad_singular_upper :
    ∃ cU : ℝ, 0 < cU ∧ ∀ J w : ℕ, 5 ≤ J → wBig ≤ w →
      ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
      ∀ Q : ℕ, 1 ≤ Q → ∀ c₀ ∈ QRes Q (WW J w) b,
        singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) ≤
          cU * (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) *
            ((Q : ℝ) / #(QRes Q (WW J w) b)) := by
  exact _root_.LeanLab.Teravainen2016.leaf_display71_dyad_singular_upper

/-- LEAF: the normalized form of the display inequality on the dyadic range for small
`ε ≤ 1`. The singular product is replaced by its main factor
`(W / phi(W))^(3/2) * Q / #QRes`, the range satisfies `3 Q ≤ N`, and the adapted
hypothesis has the threshold exponent first and the denominator exponent second. -/
theorem leaf_display71_paper_dyad_normalized_display :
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
              (∑ n ∈ (dyad N).filter (fun n => n % Q = c₀), χ (t - n) - ε * N / Q) ≤
            Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) *
              ∑ n ∈ ((dyad N).filter (fun n : ℕ => Good (WW J w * (n : ℤ) + b))).filter
                (fun n => n % Q = c₀), χ (t - n) := by
  sorry

/-- LEAF: for each natural exponent `B`, once `N` is large enough, every `Q ≥ 1` satisfying
`Q ≤ (log N)^B` also satisfies the range condition `3 Q ≤ N`. This is the elementary
logarithmic-power estimate needed to supply `3 Q ≤ N` to the normalized display. -/
theorem leaf_display71_paper_dyad_large_N_quarter (B : ℕ) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ Q : ℕ, 1 ≤ Q →
      (Q : ℝ) ≤ Real.log (N : ℝ) ^ B → 3 * Q ≤ N := by
  exact _root_.LeanLab.Teravainen2016.leaf_display71_half_large_N_quarter B

/-- LEAF: on the range `3 Q ≤ N` with `Q ≥ 1`, the right side of the display inequality
is nonnegative whenever `χ` is pointwise nonnegative: the logarithm is nonnegative and the
sum of nonnegative terms is nonnegative. This is the trivial sign case used when the
bracket on the left is at most zero. -/
theorem leaf_display71_paper_dyad_right_nonnegative
    (N Q : ℕ) (hQ : 1 ≤ Q) (hQN : 3 * Q ≤ N)
    (W b : ℤ) (c₀ : ℕ) (t : ℤ) (χ : ℤ → ℝ) (hχ : ∀ n, 0 ≤ χ n) :
    0 ≤ Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) *
      ∑ n ∈ ((dyad N).filter (fun n : ℕ => Good (W * (n : ℤ) + b))).filter
        (fun n => n % Q = c₀), χ (t - n) := by
  have h3Q : (3 : ℝ) * (Q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hQN
  have hQpos : (0 : ℝ) < (3 : ℝ) * (Q : ℝ) := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    positivity
  have hratio : (1 : ℝ) ≤ (N : ℝ) / (3 * (Q : ℝ)) := by
    rw [le_div_iff₀ hQpos]
    linarith
  have hlog : 0 ≤ Real.log ((N : ℝ) / (3 * Q)) :=
    Real.log_nonneg (by simpa using hratio)
  have hpow : 0 ≤ Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_nonneg hlog _
  have hsum : 0 ≤ ∑ n ∈ ((dyad N).filter (fun n : ℕ => Good (W * (n : ℤ) + b))).filter
      (fun n => n % Q = c₀), χ (t - n) :=
    Finset.sum_nonneg (fun n _ => hχ (t - n))
  exact mul_nonneg hpow hsum

private theorem display71_paper_dyad_B_nonnegative (J w Q : ℕ) (b : ℤ) :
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
  have hQr : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hcard : (0 : ℝ) ≤ (#(QRes Q (WW J w) b) : ℝ) := Nat.cast_nonneg _
  have hq : 0 ≤ (Q : ℝ) / (#(QRes Q (WW J w) b) : ℝ) := div_nonneg hQr hcard
  exact mul_nonneg hpow hq

/-- The assembly: the normalized display gives the bound with the singular main factor, the
upper comparison replaces that factor by the singular product up to an absolute constant, and
the sign leaves dispose of the nonpositive bracket case. For `ε > 1` the normalized display
at `ε = 1` is used, and the range condition `3 Q ≤ N` is supplied by the logarithmic-power
leaf. -/
theorem display71_paper_dyad_split : Display71PaperOn dyad := by
  obtain ⟨cU, hcUpos, hSU⟩ := leaf_display71_paper_dyad_singular_upper
  obtain ⟨δ₁, hδ₁pos, hCore⟩ := leaf_display71_paper_dyad_normalized_display
  have hSnn : ∀ K c : ℤ, 0 ≤ singularS K c := leaf_display71_paper_dyad_singularS_nonnegative
  have hLarge := leaf_display71_paper_dyad_large_N_quarter
  have hRnn := leaf_display71_paper_dyad_right_nonnegative
  refine ⟨δ₁ / (2 * cU), by positivity, ?_⟩
  intro Cc
  obtain ⟨A, hA⟩ := hCore Cc
  refine ⟨A, ?_⟩
  intro J w hJ hw hCw ε hε
  let ε' : ℝ := if ε ≤ 1 then ε else 1
  have hε'pos : 0 < ε' := by
    dsimp [ε']
    split_ifs with h
    · exact hε
    · norm_num
  have hε'le : ε' ≤ 1 := by
    dsimp [ε']
    split_ifs with h
    · exact h
    · exact le_rfl
  have hε_le : ε' ≤ ε := by
    dsimp [ε']
    split_ifs with h
    · exact le_rfl
    · exact le_of_lt (lt_of_not_ge h)
  obtain ⟨N₀, hN₀⟩ := hA J w hJ hw hCw ε' hε'pos hε'le
  obtain ⟨N₁, hN₁⟩ := hLarge (A * (3 * Cc) ^ Cc)
  refine ⟨max N₀ N₁, ?_⟩
  intro χ hχ c α hc hrep N hN Q hQ hQle hAd
  have hN₀le : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN₁le : N₁ ≤ N := le_trans (le_max_right _ _) hN
  have hQN : 3 * Q ≤ N := hN₁ N hN₁le Q hQ hQle
  intro b hb0 hbW hamen t ht c₀ hc₀
  have hcore' := hN₀ χ hχ c α hc hrep N hN₀le Q hQ hQle hAd hQN b hb0 hbW hamen t ht c₀ hc₀
  set W : ℤ := WW J w
  set S : ℝ := singularS ((Q : ℤ) * W) (W * c₀ + b)
  set B0 : ℝ := (((W : ℝ) / (Nat.totient W.toNat : ℝ)) ^ ((3 : ℝ) / 2)) *
      ((Q : ℝ) / #(QRes Q W b))
  set As : ℝ := ∑ n ∈ (dyad N).filter (fun n => n % Q = c₀), χ (t - n)
  set G : ℝ := ∑ n ∈ ((dyad N).filter (fun n : ℕ => Good (W * (n : ℤ) + b))).filter
      (fun n => n % Q = c₀), χ (t - n)
  set L : ℝ := Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2)
  have hBnn : 0 ≤ B0 := display71_paper_dyad_B_nonnegative J w Q b
  have hSU' : S ≤ cU * B0 := by
    simpa [S, B0, W, mul_assoc] using hSU J w hJ hw b hb0 hbW hamen Q hQ c₀ hc₀
  have hRnn' : 0 ≤ L * G := by
    simpa [L, G, W, mul_assoc] using hRnn N Q hQ hQN W b c₀ t χ hχ
  have hcore'' : δ₁ * B0 * (As - ε' * N / Q) ≤ L * G := by
    simpa [B0, As, G, L, W, mul_assoc] using hcore'
  have hcoreε : δ₁ * B0 * (As - ε * N / Q) ≤ L * G := by
    have hNQ : (0 : ℝ) ≤ (N : ℝ) / Q := by positivity
    have hεmul : ε' * ((N : ℝ) / Q) ≤ ε * ((N : ℝ) / Q) :=
      mul_le_mul_of_nonneg_right hε_le hNQ
    have hXle : As - ε * N / Q ≤ As - ε' * N / Q := by
      have h1 : ε * (N : ℝ) / Q = ε * ((N : ℝ) / Q) := by ring
      have h2 : ε' * (N : ℝ) / Q = ε' * ((N : ℝ) / Q) := by ring
      linarith
    have hBδ : 0 ≤ δ₁ * B0 := mul_nonneg hδ₁pos.le hBnn
    calc δ₁ * B0 * (As - ε * N / Q)
        = (δ₁ * B0) * (As - ε * N / Q) := by ring
      _ ≤ (δ₁ * B0) * (As - ε' * N / Q) := mul_le_mul_of_nonneg_left hXle hBδ
      _ = δ₁ * B0 * (As - ε' * N / Q) := by ring
      _ ≤ L * G := hcore''
  change δ₁ / (2 * cU) * S * (As - ε * N / Q) ≤ L * G
  by_cases hX : 0 ≤ As - ε * N / Q
  · have hmulS : S * (As - ε * N / Q) ≤ (cU * B0) * (As - ε * N / Q) :=
      mul_le_mul_of_nonneg_right hSU' hX
    have hδpos : 0 ≤ δ₁ / (2 * cU) := by positivity
    have hstep1 : δ₁ / (2 * cU) * (S * (As - ε * N / Q)) ≤
        δ₁ / (2 * cU) * ((cU * B0) * (As - ε * N / Q)) :=
      mul_le_mul_of_nonneg_left hmulS hδpos
    have hBX : 0 ≤ B0 * (As - ε * N / Q) := mul_nonneg hBnn hX
    have hcomp : δ₁ / (2 * cU) * ((cU * B0) * (As - ε * N / Q)) ≤
        δ₁ * (B0 * (As - ε * N / Q)) := by
      have hcoef : δ₁ / (2 * cU) * cU = δ₁ / 2 := by
        field_simp [hcUpos.ne']
      calc δ₁ / (2 * cU) * ((cU * B0) * (As - ε * N / Q))
          = (δ₁ / (2 * cU) * cU) * (B0 * (As - ε * N / Q)) := by ring
        _ = (δ₁ / 2) * (B0 * (As - ε * N / Q)) := by rw [hcoef]
        _ ≤ δ₁ * (B0 * (As - ε * N / Q)) := by
            exact mul_le_mul_of_nonneg_right (by linarith) hBX
    calc δ₁ / (2 * cU) * S * (As - ε * N / Q)
        = δ₁ / (2 * cU) * (S * (As - ε * N / Q)) := by ring
      _ ≤ δ₁ / (2 * cU) * ((cU * B0) * (As - ε * N / Q)) := hstep1
      _ ≤ δ₁ * (B0 * (As - ε * N / Q)) := hcomp
      _ = δ₁ * B0 * (As - ε * N / Q) := by ring
      _ ≤ L * G := hcoreε
  · have hXneg : As - ε * N / Q ≤ 0 := le_of_not_ge hX
    have hSX : S * (As - ε * N / Q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hSnn _ _) hXneg
    have hδpos : 0 ≤ δ₁ / (2 * cU) := by positivity
    have hLHS : δ₁ / (2 * cU) * (S * (As - ε * N / Q)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hδpos hSX
    have hLHS' : δ₁ / (2 * cU) * S * (As - ε * N / Q) ≤ 0 := by
      calc δ₁ / (2 * cU) * S * (As - ε * N / Q)
          = δ₁ / (2 * cU) * (S * (As - ε * N / Q)) := by ring
        _ ≤ 0 := hLHS
    linarith


end LeanLab.Teravainen2016
