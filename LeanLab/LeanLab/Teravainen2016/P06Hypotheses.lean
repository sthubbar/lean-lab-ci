/-
Teräväinen, arXiv:1611.08585v2, Hypothesis 6.4 and display 7.3.
Shared definitions and scale estimates for the four P06 route modules.
AI wrote the Lean code. Goldbach is open.
-/

import LeanLab.Teravainen2016.SingularLower1122d
import LeanLab.Teravainen2016.SemilinearWeights
import LeanLab.Teravainen2016.SieveMargin

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

namespace P06

/-! ### Definitions for Hypothesis 6.4 -/

/-- The support `D^{+,LIN}` of the upper bound linear sieve weights with level `D` and sifting
parameter `z`, as printed in Lemma 9.1 on page 35: `d = p₁ ⋯ p_r ≤ D`, `z ≥ p₁ > ⋯ > p_r` and
`p₁ ⋯ p_{2k-2} p_{2k-1}³ ≤ D` for all `k ≥ 1`. The semilinear lower bound support is
`SemilinearSupport false D z` of SemilinearWeights.lean, printed in Theorem 1.5. -/
def LinSupport (D z : ℝ) (d : ℕ) : Prop :=
  (d : ℝ) ≤ D ∧ ∃ ps : List ℕ,
    ps.prod = d ∧ ps.Pairwise (fun p q => q < p) ∧
    (∀ p ∈ ps, p.Prime ∧ (p : ℝ) ≤ z) ∧
    ∀ k : ℕ, 1 ≤ k → 2 * k - 1 ≤ ps.length →
      (((ps.take (2 * k - 2)).prod : ℕ) : ℝ) * ((ps.getD (2 * k - 2) 1 : ℕ) : ℝ) ^ 3 ≤ D

/-- The range `n ∼ X`, that is `X ≤ n < 2X`, page 5. -/
def win (X : ℕ) : Finset ℕ := Ico X (2 * X)

/-- The bracket of the second estimate of Hypothesis 6.4, page 22, for `L(n) = K n + b`, the
sequence `u` on `n ∼ X` and the modulus `d`:
`∑_{n ∼ X, L(n) ∈ ℙ, L(n) ≡ 1 (mod d)} u_n - (1/φ(d)) (K/φ(K)) ∑_{n ∼ X} u_n / log(K n)`. -/
noncomputable def discSem (K b : ℤ) (X : ℕ) (u : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ n ∈ (win X).filter (fun n : ℕ =>
      (K * (n : ℤ) + b).toNat.Prime ∧ (d : ℤ) ∣ K * (n : ℤ) + b - 1), u n -
    (((1 / (Nat.totient d : ℝ)) * ((K : ℝ) / (Nat.totient K.natAbs : ℝ)) : ℝ) : ℂ) *
      ∑ n ∈ win X, u n / ((Real.log ((K : ℝ) * n) : ℝ) : ℂ)

/-- The second estimate of Hypothesis 6.4, page 22, with the error `E` on the right and absolute
values over the support of the lower bound semilinear weights of level `X^ρ₂` and sifting
parameter `X^{1/σ}`. -/
def HypSem (K b : ℤ) (X : ℕ) (u : ℕ → ℂ) (ρ₂ σ E : ℝ) : Prop :=
  ∑ d ∈ (range (⌊(X : ℝ) ^ ρ₂⌋₊ + 1)).filter (fun d : ℕ =>
      SemilinearSupport false ((X : ℝ) ^ ρ₂) ((X : ℝ) ^ (1 / σ)) d ∧ IsCoprime (d : ℤ) K),
    ‖discSem K b X u d‖ ≤ E

/-- The bracket of the first estimate of Hypothesis 6.4, page 22, for the moduli `ℓ` and `d`:
`∑_{n ∼ X, L(n) = ℓ p + 1, L(n) ≡ 0 (mod d)} u_n - (1/φ(d)) (K/φ(K/δ)) ∑_{n ∼ X} u_n / (ℓ log(K n/ℓ))`,
where `δ = (b - 1, K)`. -/
noncomputable def brLin (K b : ℤ) (X : ℕ) (u : ℕ → ℂ) (ℓ d : ℕ) : ℂ :=
  ∑ n ∈ (win X).filter (fun n : ℕ =>
      (∃ p : ℕ, p.Prime ∧ K * (n : ℤ) + b = (ℓ : ℤ) * p + 1) ∧ (d : ℤ) ∣ K * (n : ℤ) + b), u n -
    (((1 / (Nat.totient d : ℝ)) *
      ((K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)) : ℝ) : ℂ) *
      ∑ n ∈ win X, u n / (((ℓ : ℝ) * Real.log ((K : ℝ) * n / ℓ) : ℝ) : ℂ)

/-- The inner sum of the first estimate of Hypothesis 6.4, page 22, for the modulus `d` and the
sequence `g`: the sum over `ℓ ≤ X^{0.9}`, `(ℓ, K) = δ`, `(ℓ, d) = 1` of `g(ℓ)` times the bracket
`brLin`. -/
noncomputable def discLin (K b : ℤ) (X : ℕ) (u : ℕ → ℂ) (g : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ ℓ ∈ (Icc 1 ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊).filter (fun ℓ : ℕ =>
      Int.gcd (ℓ : ℤ) K = Int.gcd (b - 1) K ∧ Nat.Coprime ℓ d),
    g ℓ * brLin K b X u ℓ d

/-- The first estimate of Hypothesis 6.4, page 22, with the error `E` on the right and absolute
values over the support of the upper bound linear weights of level `X^ρ₁` and sifting parameter
`X^{1/5}`. -/
def HypLin (K b : ℤ) (X : ℕ) (u : ℕ → ℂ) (ρ₁ : ℝ) (g : ℕ → ℂ) (E : ℝ) : Prop :=
  ∑ d ∈ (range (⌊(X : ℝ) ^ ρ₁⌋₊ + 1)).filter (fun d : ℕ =>
      LinSupport ((X : ℝ) ^ ρ₁) ((X : ℝ) ^ ((1 : ℝ) / 5)) d ∧ IsCoprime (d : ℤ) K),
    ‖discLin K b X u g d‖ ≤ E

/-- Definition 6.2, page 21: `g` is of convolution type for `X` and `σ`,
`g(ℓ) = ∑_{ℓ = k m, X^{1/σ} ≤ k ≤ X^{1 - 1/σ}} α_k β_m` with `|α_k|, |β_k| ≤ τ(k)² log k`. -/
def ConvType (X : ℕ) (σ : ℝ) (g : ℕ → ℂ) : Prop :=
  ∃ α β : ℕ → ℂ,
    (∀ k, ‖α k‖ ≤ ((Nat.divisors k).card : ℝ) ^ 2 * Real.log k) ∧
    (∀ k, ‖β k‖ ≤ ((Nat.divisors k).card : ℝ) ^ 2 * Real.log k) ∧
    ∀ ℓ : ℕ, g ℓ = ∑ km ∈ (Nat.divisorsAntidiagonal ℓ).filter (fun km : ℕ × ℕ =>
      (X : ℝ) ^ (1 / σ) ≤ km.1 ∧ (km.1 : ℝ) ≤ (X : ℝ) ^ (1 - 1 / σ)), α km.1 * β km.2

/-- The conclusion of Lemma 7.1, page 29, for one frequency `α`, with the alternative fixed:
`major = true` is `q ∣ Q`, `major = false` is `q / (q, Q²) ≥ (log N)^A`. The other clauses are
those of `Lemma71Adapted`. -/
def FreqAdapted (major : Bool) (α : ℝ) (W : ℤ) (N A B Q : ℕ) : Prop :=
  ∃ a : ℤ, ∃ q : ℕ, ∃ εk : ℝ, α = (W : ℝ) * a / q + εk ∧ IsCoprime a (q : ℤ) ∧
    1 ≤ q ∧ (q : ℝ) ≤ N / Real.log N ^ (100 * B) ∧
    |εk| ≤ Real.log N ^ (100 * B) * W / (q * N) ∧
    (if major then q ∣ Q else Real.log N ^ A ≤ (q : ℝ) / (Nat.gcd q (Q ^ 2) : ℝ))

/-- The second estimate of Hypothesis 6.4 for the phases of Section 7, as Section 10 states it in
(10.1): for `L(m) = Q W m + W c₀ + b`, the scale `X` within one of `N/(3Q)` and the sequence `e(ξ m)` with
`ξ = -Q α`, `α` one frequency of Lemma 7.1, the sum is `≪ X (log X)^{-200}` at the parameters
(7.2). The constants depend on `ε`, `C`, `W` and `A` only, and `A` is large in terms of `ε` and
`C` only. The frequency condition is the conclusion of Lemma 7.1 at the scale `N`, from which
(7.3) at the scale `x` follows. -/
def PhaseSem (major : Bool) : Prop :=
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted major α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
      HypSem ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X (fun m : ℕ => eC (-((Q : ℝ) * α) * m))
        (3 / 7 - 10 * ε) (3 + ε) (Cst * X / Real.log X ^ 200)

/-- The first estimate of Hypothesis 6.4 for the phases of Section 7, as Section 10 states it in
(10.2), uniformly over the sequences `g` of convolution type. Same conventions as `PhaseSem`. -/
def PhaseLin (major : Bool) : Prop :=
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted major α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
    ∀ g : ℕ → ℂ, ConvType X (3 + ε) g →
      HypLin ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X (fun m : ℕ => eC (-((Q : ℝ) * α) * m))
        (1 / 2 - 10 * ε) g (Cst * X / Real.log X ^ 200)

/-- The statement of Theorem 6.5, page 22, the weighted sieve for primes `p` with `p - 1` in `𝒮`.
Reading. `n ∼ X`. The hypothesis is Hypothesis 6.4 with the constant `Cst`, in the absolute value
form `HypSem` and `HypLin`. `K ≤ (log X)^A`, and the shift is `0 ≤ b < K` as elsewhere in this
folder. The sequence is bounded by `M`, and the term `O(X^{1/2})` is weakened to
`δ₀ 𝔖(L) ε M X (log X)^{-3/2}` for every `ε > 0` once `X ≥ X₀`, which is all that (7.1) uses.
The inequality is multiplied by `(log X)^{3/2}`. -/
def Theorem65 : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ ρ₁ ρ₂ σ : ℝ, 1 / 3 < ρ₂ → ρ₂ < ρ₁ → ρ₁ < 1 / 2 → 3 < σ → σ < 4 →
    SieveH ρ₁ ρ₂ σ → ∀ (A : ℕ) (Cst ε : ℝ), 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∀ K b : ℤ, Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ A →
    ∀ (M : ℝ) (ω : ℕ → ℝ), (∀ n, 0 ≤ ω n) → (∀ n, ω n ≤ M) →
      HypSem K b X (fun n => (ω n : ℂ)) ρ₂ σ (Cst * (∑ n ∈ win X, ω n) / Real.log X ^ 100) →
      (∀ g : ℕ → ℂ, ConvType X σ g →
        HypLin K b X (fun n => (ω n : ℂ)) ρ₁ g (Cst * (∑ n ∈ win X, ω n) / Real.log X ^ 100)) →
      δ₀ * singularS K b * (∑ n ∈ win X, ω n - ε * M * X) ≤
        Real.log X ^ ((3 : ℝ) / 2) *
          ∑ n ∈ (win X).filter (fun n : ℕ => Good (K * (n : ℤ) + b)), ω n

private theorem p06_scale_bounds_p06v8q (B L₀ : ℕ) (W : ℤ) (hW : 0 < W) :
    ∃ N₀ : ℕ, ∀ N Q X : ℕ, N₀ ≤ N → 1 ≤ Q →
      (Q : ℝ) ≤ Real.log N ^ B →
      N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
      L₀ ≤ X ∧ 12 ≤ X ∧ 3 * Q ≤ N ∧ Real.log N ≤ 3 * Real.log X ∧
      (Q : ℝ) * (W : ℝ) ≤ Real.log X ^ (B + 1) ∧
      (W : ℝ) * Real.log N ^ (100 * B) ≤ Real.log X ^ (100 * B + 1) := by
  have hWr : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  let C : ℝ := (W : ℝ) * (3 : ℝ) ^ (100 * B) + 1
  let Mreq : ℕ := max (max L₀ 12) (Nat.ceil (Real.exp C) + 1)
  obtain ⟨N₁, hN₁⟩ := eventually_log_rpow_le_sqrt 1 (B : ℝ)
  refine ⟨max N₁ ((3 * (Mreq + 1)) ^ 2), fun N Q X hN hQ hQlog hX1 hX2 => ?_⟩
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNsq : (3 * (Mreq + 1)) ^ 2 ≤ N := le_trans (le_max_right _ _) hN
  have hM12 : 12 ≤ Mreq := le_trans (le_max_right L₀ 12) (le_max_left _ _)
  have hM12r : (12 : ℝ) ≤ (Mreq : ℝ) := by exact_mod_cast hM12
  have hML₀ : L₀ ≤ Mreq := le_trans (le_max_left L₀ 12) (le_max_left _ _)
  have hML₀r : (L₀ : ℝ) ≤ (Mreq : ℝ) := by exact_mod_cast hML₀
  have hNsqR : ((3 * (Mreq + 1) : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hNsq
  have hNposNat : 0 < N :=
    lt_of_lt_of_le (pow_pos (by omega : 0 < 3 * (Mreq + 1)) 2) hNsq
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNposNat
  have hsqrtlb : (3 : ℝ) * ((Mreq : ℝ) + 1) ≤ Real.sqrt (N : ℝ) := by
    have h1 : Real.sqrt (((3 * (Mreq + 1) : ℕ) : ℝ) ^ 2) ≤ Real.sqrt (N : ℝ) :=
      Real.sqrt_le_sqrt hNsqR
    rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((3 * (Mreq + 1) : ℕ) : ℝ))] at h1
    push_cast at h1
    exact h1
  have hQle_sqrt : (Q : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have h := hN₁ N hNN₁
    rw [Real.rpow_natCast, one_mul] at h
    exact hQlog.trans h
  have hQposNat : 0 < Q := by omega
  have hqpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQposNat
  have hsqrtpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hratio : (1 : ℝ) ≤ Real.sqrt (N : ℝ) / (Q : ℝ) := by
    rw [le_div_iff₀ hqpos]
    simpa using hQle_sqrt
  have hNdiv : (N : ℝ) / (3 * (Q : ℝ)) =
      (Real.sqrt (N : ℝ) / 3) * (Real.sqrt (N : ℝ) / (Q : ℝ)) := by
    calc
      (N : ℝ) / (3 * (Q : ℝ))
          = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) / (3 * (Q : ℝ)) := by
              conv_lhs =>
                rw [show (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) from
                  (Real.mul_self_sqrt (Nat.cast_nonneg N)).symm]
      _ = (Real.sqrt (N : ℝ) / 3) * (Real.sqrt (N : ℝ) / (Q : ℝ)) := by
              field_simp
  have hX1R : (N : ℝ) ≤ 3 * (Q : ℝ) * ((X : ℝ) + 1) := by exact_mod_cast hX1
  have hXp1 : (N : ℝ) / (3 * (Q : ℝ)) ≤ (X : ℝ) + 1 := by
    rw [div_le_iff₀ (by positivity : 0 < 3 * (Q : ℝ))]
    calc (N : ℝ) ≤ 3 * (Q : ℝ) * ((X : ℝ) + 1) := hX1R
      _ = ((X : ℝ) + 1) * (3 * (Q : ℝ)) := by ring
  have hleft : Real.sqrt (N : ℝ) / 3 ≤ (N : ℝ) / (3 * (Q : ℝ)) := by
    rw [hNdiv]
    calc Real.sqrt (N : ℝ) / 3 = (Real.sqrt (N : ℝ) / 3) * 1 := by ring
      _ ≤ (Real.sqrt (N : ℝ) / 3) * (Real.sqrt (N : ℝ) / (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ 3 * ((X : ℝ) + 1) := by linarith
  have hM_le_X : (Mreq : ℝ) ≤ (X : ℝ) := by
    have := hsqrtlb
    linarith
  have hXL : L₀ ≤ X := by
    have h1 : (L₀ : ℝ) ≤ (X : ℝ) := le_trans hML₀r hM_le_X
    exact_mod_cast h1
  have hX12 : 12 ≤ X := by
    have h1 : (12 : ℝ) ≤ (X : ℝ) := le_trans hM12r hM_le_X
    exact_mod_cast h1
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have h12r : (12 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX12
    linarith
  have hXgt1 : (1 : ℝ) < (X : ℝ) := by
    have h12r : (12 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX12
    linarith
  have hN9 : 9 ≤ N := by
    have hM1 : 13 ≤ 3 * (Mreq + 1) := by omega
    have hsq : 169 ≤ (3 * (Mreq + 1)) ^ 2 := by
      have := Nat.pow_le_pow_left hM1 2
      norm_num at this ⊢
      exact this
    omega
  have hsqrt_ge3 : (3 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have h9r : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN9
    calc (3 : ℝ) = Real.sqrt 9 := by norm_num
      _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt h9r
  have h3sqrt_le_N : 3 * Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    calc 3 * Real.sqrt (N : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
          mul_le_mul_of_nonneg_right hsqrt_ge3 hsqrtpos.le
      _ = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
  have h3Qr : (3 : ℝ) * (Q : ℝ) ≤ (N : ℝ) := by
    have h3qle : (3 : ℝ) * (Q : ℝ) ≤ 3 * Real.sqrt (N : ℝ) :=
      mul_le_mul_of_nonneg_left hQle_sqrt (by norm_num)
    exact le_trans h3qle h3sqrt_le_N
  have h3QN : 3 * Q ≤ N := by exact_mod_cast h3Qr
  have hN_sqrt : (N : ℝ) ≤ 3 * Real.sqrt (N : ℝ) * ((X : ℝ) + 1) := by
    calc (N : ℝ) ≤ 3 * (Q : ℝ) * ((X : ℝ) + 1) := hX1R
      _ ≤ 3 * Real.sqrt (N : ℝ) * ((X : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hQle_sqrt (by norm_num)
  have hs_le : Real.sqrt (N : ℝ) ≤ 3 * ((X : ℝ) + 1) := by
    have h' : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) ≤
        Real.sqrt (N : ℝ) * (3 * ((X : ℝ) + 1)) := by
      calc Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
        _ ≤ 3 * Real.sqrt (N : ℝ) * ((X : ℝ) + 1) := hN_sqrt
        _ = Real.sqrt (N : ℝ) * (3 * ((X : ℝ) + 1)) := by ring
    exact le_of_mul_le_mul_left h' hsqrtpos
  have hN_le9 : (N : ℝ) ≤ 9 * ((X : ℝ) + 1) ^ 2 := by
    calc (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
          (Real.mul_self_sqrt (Nat.cast_nonneg N)).symm
      _ ≤ (3 * ((X : ℝ) + 1)) * (3 * ((X : ℝ) + 1)) :=
          mul_le_mul hs_le hs_le hsqrtpos.le (by positivity)
      _ = 9 * ((X : ℝ) + 1) ^ 2 := by ring
  have hpoly : 9 * ((X : ℝ) + 1) ^ 2 ≤ (X : ℝ) ^ 3 := by
    have hX12r : (12 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX12
    have h1 : (0 : ℝ) ≤ (X : ℝ) ^ 2 * ((X : ℝ) - 12) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have h2 : (0 : ℝ) ≤ ((X : ℝ) - 3) ^ 2 - 12 := by
      nlinarith [sq_nonneg ((X : ℝ) - 9)]
    nlinarith [h1, h2]
  have hN_le_X3 : (N : ℝ) ≤ (X : ℝ) ^ 3 := le_trans hN_le9 hpoly
  have hlogNle : Real.log N ≤ 3 * Real.log X := by
    have h := Real.log_le_log hNpos hN_le_X3
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hC_le_logX : C ≤ Real.log (X : ℝ) := by
    have hMceil : Nat.ceil (Real.exp C) + 1 ≤ Mreq := le_max_right _ _
    have hMceilR : ((Nat.ceil (Real.exp C) + 1 : ℕ) : ℝ) ≤ (Mreq : ℝ) := by exact_mod_cast hMceil
    have hXgeCeil : ((Nat.ceil (Real.exp C) + 1 : ℕ) : ℝ) ≤ (X : ℝ) := le_trans hMceilR hM_le_X
    have hceil_ge : Real.exp C ≤ (Nat.ceil (Real.exp C) : ℝ) := Nat.le_ceil (Real.exp C)
    have hlt : C < Real.log (X : ℝ) := by
      rw [Real.lt_log_iff_exp_lt hXpos]
      push_cast at hXgeCeil
      linarith
    exact le_of_lt hlt
  have hlogXpos : 0 < Real.log (X : ℝ) := Real.log_pos hXgt1
  have hlogXnonneg : 0 ≤ Real.log (X : ℝ) := hlogXpos.le
  have hW3_le : (W : ℝ) * (3 : ℝ) ^ (100 * B) ≤ Real.log (X : ℝ) := by
    dsimp only [C] at hC_le_logX
    linarith
  have hBle : B ≤ 100 * B := by omega
  have h3pow : (3 : ℝ) ^ B ≤ (3 : ℝ) ^ (100 * B) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hBle
  have hW3B_le : (W : ℝ) * (3 : ℝ) ^ B ≤ Real.log (X : ℝ) := by
    calc (W : ℝ) * (3 : ℝ) ^ B ≤ (W : ℝ) * (3 : ℝ) ^ (100 * B) :=
          mul_le_mul_of_nonneg_left h3pow hWr.le
      _ ≤ Real.log (X : ℝ) := hW3_le
  have hlogNpos : 0 < Real.log (N : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < N by omega)
  have hpow_le : Real.log N ^ B ≤ (3 * Real.log X) ^ B :=
    pow_le_pow_left₀ hlogNpos.le hlogNle B
  have hmul_le : (Q : ℝ) * (W : ℝ) ≤ Real.log X ^ (B + 1) := by
    calc (Q : ℝ) * (W : ℝ) ≤ (Real.log N ^ B) * (W : ℝ) :=
          mul_le_mul_of_nonneg_right hQlog hWr.le
      _ ≤ ((3 * Real.log X) ^ B) * (W : ℝ) :=
          mul_le_mul_of_nonneg_right hpow_le hWr.le
      _ = (Real.log X ^ B) * ((3 : ℝ) ^ B * (W : ℝ)) := by rw [mul_pow]; ring
      _ ≤ (Real.log X ^ B) * Real.log X := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hlogXnonneg B)
          rw [mul_comm]
          exact hW3B_le
      _ = Real.log X ^ (B + 1) := by rw [pow_succ]
  have hpow2 : Real.log N ^ (100 * B) ≤ (3 * Real.log X) ^ (100 * B) :=
    pow_le_pow_left₀ hlogNpos.le hlogNle (100 * B)
  have hfreqle : (W : ℝ) * Real.log N ^ (100 * B) ≤ Real.log X ^ (100 * B + 1) := by
    calc (W : ℝ) * Real.log N ^ (100 * B)
        ≤ (W : ℝ) * ((3 * Real.log X) ^ (100 * B)) :=
          mul_le_mul_of_nonneg_left hpow2 hWr.le
      _ = ((W : ℝ) * (3 : ℝ) ^ (100 * B)) * Real.log X ^ (100 * B) := by rw [mul_pow]; ring
      _ ≤ Real.log X * Real.log X ^ (100 * B) :=
          mul_le_mul_of_nonneg_right hW3_le (pow_nonneg hlogXnonneg _)
      _ = Real.log X ^ (100 * B + 1) := by rw [pow_succ]; ring
  exact ⟨hXL, hX12, h3QN, hlogNle, hmul_le, hfreqle⟩

private theorem p06_freqAdapted_major_dist_p06v8q
    {N Q X A B : ℕ} {W : ℤ} {α : ℝ} (hW : 0 < W)
    (hQ : 1 ≤ Q) (h3QN : 3 * Q ≤ N) (hX2 : 3 * Q * X ≤ N + 3 * Q)
    (hfreq : FreqAdapted true α W N A B Q) :
    distInt (-(Q : ℝ) * α) * X ≤ (W : ℝ) * Real.log N ^ (100 * B) := by
  unfold FreqAdapted at hfreq
  rcases hfreq with ⟨a, q, εk, hαeq, hcop, hq1, hqle, hε, hmajor⟩
  simp only [if_true] at hmajor
  obtain ⟨j, hj⟩ := hmajor
  have hqne : (q : ℝ) ≠ 0 := by
    have : q ≠ 0 := by omega
    exact_mod_cast this
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hQposR : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by
    have : 1 ≤ N := by omega
    exact_mod_cast this)
  have hWr : (0 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW.le
  have hαeqQ : (Q : ℝ) * α =
      (j : ℝ) * (W : ℝ) * (a : ℝ) + (Q : ℝ) * εk := by
    rw [hαeq, hj]
    push_cast
    field_simp [hqne]
  let z : ℤ := (j : ℤ) * W * a
  have hzR : (z : ℝ) = (j : ℝ) * (W : ℝ) * (a : ℝ) := by
    dsimp only [z]; push_cast; ring
  have hdist : distInt ((Q : ℝ) * α) ≤ |(Q : ℝ) * εk| := by
    rw [distInt, hαeqQ]
    have h := round_le ((j : ℝ) * (W : ℝ) * (a : ℝ) + (Q : ℝ) * εk) z
    have hsub : (j : ℝ) * (W : ℝ) * (a : ℝ) + (Q : ℝ) * εk - (z : ℝ) =
        (Q : ℝ) * εk := by rw [hzR]; ring
    rwa [hsub] at h
  have hQXle : (Q : ℝ) * (X : ℝ) ≤ (N : ℝ) := by
    have hX2R : 3 * (Q : ℝ) * (X : ℝ) ≤ (N : ℝ) + 3 * (Q : ℝ) := by exact_mod_cast hX2
    have h3QNR : 3 * (Q : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3QN
    nlinarith
  have hQεX : (Q : ℝ) * |εk| * X ≤ Real.log N ^ (100 * B) * (W : ℝ) := by
    have hεR : |εk| ≤ Real.log N ^ (100 * B) * (W : ℝ) / ((q : ℝ) * (N : ℝ)) := by
      simpa only [Nat.cast_mul] using hε
    calc
      (Q : ℝ) * |εk| * X = |εk| * ((Q : ℝ) * (X : ℝ)) := by ring
      _ ≤ |εk| * (N : ℝ) := mul_le_mul_of_nonneg_left hQXle (abs_nonneg _)
      _ ≤ (Real.log N ^ (100 * B) * (W : ℝ) / ((q : ℝ) * (N : ℝ))) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hεR (Nat.cast_nonneg N)
      _ = Real.log N ^ (100 * B) * (W : ℝ) / (q : ℝ) := by
          field_simp [hNpos.ne', hqne]
      _ ≤ Real.log N ^ (100 * B) * (W : ℝ) := by
          have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
          exact div_le_self (mul_nonneg (pow_nonneg hlogN0 _) hWr) hqR
  have habsQ : |(Q : ℝ) * εk| = (Q : ℝ) * |εk| := by
    rw [abs_mul, abs_of_nonneg hQposR]
  calc
    distInt (-(Q : ℝ) * α) * X = distInt ((Q : ℝ) * α) * X := by
      rw [show -(Q : ℝ) * α = -((Q : ℝ) * α) by ring, distInt_neg]
    _ ≤ |(Q : ℝ) * εk| * X := mul_le_mul_of_nonneg_right hdist (Nat.cast_nonneg X)
    _ = (Q : ℝ) * |εk| * X := by rw [habsQ]
    _ ≤ Real.log N ^ (100 * B) * (W : ℝ) := hQεX
    _ = (W : ℝ) * Real.log N ^ (100 * B) := by ring

/-- Transport the size and logarithm bounds of display 7.3 to the reindexed sieve dyad. -/
theorem phase_scale_bounds (B L₀ : ℕ) (W : ℤ) (hW : 0 < W) :
    ∃ N₀ : ℕ, ∀ N Q X : ℕ, N₀ ≤ N → 1 ≤ Q →
      (Q : ℝ) ≤ Real.log N ^ B →
      N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
      L₀ ≤ X ∧ 12 ≤ X ∧ 3 * Q ≤ N ∧ Real.log N ≤ 3 * Real.log X ∧
      (Q : ℝ) * (W : ℝ) ≤ Real.log X ^ (B + 1) ∧
      (W : ℝ) * Real.log N ^ (100 * B) ≤ Real.log X ^ (100 * B + 1) :=
  p06_scale_bounds_p06v8q B L₀ W hW

/-- The major alternative of display 7.3 bounds the distance of the reindexed phase from an integer. -/
theorem adapted_major_dist_mul_le
    {N Q X A B : ℕ} {W : ℤ} {α : ℝ} (hW : 0 < W)
    (hQ : 1 ≤ Q) (h3QN : 3 * Q ≤ N) (hX2 : 3 * Q * X ≤ N + 3 * Q)
    (hfreq : FreqAdapted true α W N A B Q) :
    distInt (-(Q : ℝ) * α) * X ≤ (W : ℝ) * Real.log N ^ (100 * B) :=
  p06_freqAdapted_major_dist_p06v8q hW hQ h3QN hX2 hfreq

/-- Moduli of the upper linear sieve estimate of Hypothesis 6.4. -/
noncomputable def linArcModuli (K : ℤ) (X : ℕ) (ρ : ℝ) : Finset ℕ :=
  (range (⌊(X : ℝ) ^ ρ⌋₊ + 1)).filter (fun d : ℕ =>
    LinSupport ((X : ℝ) ^ ρ) ((X : ℝ) ^ ((1 : ℝ) / 5)) d ∧ IsCoprime (d : ℤ) K)

/-- The eligible convolution indices for one sieve modulus in Hypothesis 6.4. -/
noncomputable def linArcScales (K b : ℤ) (X d : ℕ) : Finset ℕ :=
  (Icc 1 ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊).filter (fun ℓ : ℕ =>
    Int.gcd (ℓ : ℤ) K = Int.gcd (b - 1) K ∧ Nat.Coprime ℓ d)

/-- The prime indices of the summand for fixed ℓ and d in display 10.2. -/
noncomputable def linArcPrimeIndices (K b : ℤ) (X ℓ d : ℕ) : Finset ℕ :=
  (win X).filter (fun n : ℕ =>
    (∃ p : ℕ, p.Prime ∧ K * (n : ℤ) + b = (ℓ : ℤ) * p + 1) ∧
      (d : ℤ) ∣ K * (n : ℤ) + b)

/-- The progression coefficient of the model term in display 10.2. -/
noncomputable def linArcModelCoeff (K b : ℤ) (d : ℕ) : ℂ :=
  (((1 / (Nat.totient d : ℝ)) *
    ((K : ℝ) / (Nat.totient (K.natAbs / Int.gcd (b - 1) K) : ℝ)) : ℝ) : ℂ)

/-- The reciprocal of this denominator is the model weight for fixed ℓ and n in display 10.2. -/
noncomputable def linArcDenominator (K : ℤ) (ℓ n : ℕ) : ℂ :=
  (((ℓ : ℝ) * Real.log ((K : ℝ) * n / ℓ) : ℝ) : ℂ)

end P06

end LeanLab.Teravainen2016
