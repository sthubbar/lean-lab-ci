/-
P0076 J. Teräväinen, arXiv 1611.08585v2. Split of `paper_weighted_prime_input`, Proposition 3.2
on page 9, job P06.

The cut is made at the seam the paper itself uses. Section 6 proves the weighted sieve
Theorem 6.5 from Hypothesis 6.4. Section 10 proves Hypothesis 6.4 for the phases `e(ξ n)`, in
four parts: major and minor arcs, for the semilinear and for the linear sieve. Section 7 joins
the two through display (7.1). The five LEAF statements below are those five results. The
numerical claim on page 22 that `H(1/2 - 10ε, 3/7 - 10ε, 3 + ε)` holds for small `ε` is proved
here as `sieveH_at_72`.

Everything else is proved here: Hypothesis 6.4 passes from the phases to
`ω_m = χ(t - (Q m + c₀))` by linearity, the lab range `n ∼ N/3`, `n ≡ c₀ (mod Q)` is reindexed
onto a dyadic range `m ∼ X` up to one point at each end, and display (7.1) in the printed
exponent order, `Display71PaperOn dyad`, follows. Proposition 5.1 and Proposition 3.2 then follow
from the proved Lemma 7.1, the singular series comparison and Lemmas 5.2 and 5.3.

Hypothesis 6.4 is stated here with absolute values over the supports of the sieve weights. This
is what Section 10 proves, see (10.3), (10.6) and (10.7) on pages 37 and 38, and it implies the
signed form of page 22 for any weights bounded by one on those supports. So `leaf_P06_theorem65`
assumes more than the printed Theorem 6.5 and the four phase leaves claim what Section 10 claims.

One deviation from the print. The frequency condition of the four phase leaves is the conclusion
of Lemma 7.1 at the lab scale `N`, where `n ∼ N/3`, since that is what `Display71PaperOn`
supplies. The paper applies Lemma 7.1 at its own `N`, a third of the lab one. So the leaves allow
denominators `q` up to a bounded factor beyond (7.3). Section 10 uses only `q ≤ x (log x)^{-99B}`
up to constants, but this is a reading and not the printed line.

`prop32_of_inputs` is Proposition 3.2 CONDITIONAL ON the five statements as hypotheses, and its
axioms are the three standard ones, so no other open step hides under the split.

No leaf is proved. The target stays CONDITIONAL. AI wrote the Lean code. The binary Goldbach
conjecture is OPEN.
-/
import LeanLab.Teravainen2016.SPLIT_display71_paper
import LeanLab.Teravainen2016.HalfIntervalRefinement
import LeanLab.Teravainen2016.DecompF10414
import LeanLab.Teravainen2016.SemilinearWeights
import LeanLab.Teravainen2016.SieveRemark66
import LeanLab.Teravainen2016.SieveIntegrals
import LeanLab.Teravainen2016.SieveIntegralBounds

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

/-! ### The five leaves -/

/-- LEAF. Theorem 6.5, page 22. Class HARD, pages 23 to 28: the semilinear sieve for the lower
bound of `S`, the linear sieve with the switching of Iwaniec for the upper bound of `T`, and the
numerical condition `H`. -/
theorem leaf_P06_theorem65 : Theorem65 := by
  sorry

/-- Page 22: `H(ρ₁, ρ₂, σ)` of Definition 6.3 holds at the parameters (7.2),
`ρ₁ = 1/2 - 10ε`, `ρ₂ = 3/7 - 10ε`, `σ = 3 + ε`, for small `ε > 0`. PROVED here: the case
`ε = 0` has margin above `1/1000` by `sieve_parameter_margin` of SieveIntegralBounds.lean, and
both sides are continuous in `ε`, as in `sieveH_385_small_perturbation` of SieveRemark66.lean. -/
theorem sieveH_at_72 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      SieveH (1 / 2 - 10 * ε) (3 / 7 - 10 * ε) (3 + ε) := by
  let ρ (ε : ℝ) := sieveClip (2 / 5) (1 / 2) (1 / 2 - 10 * ε)
  let r (ε : ℝ) := sieveClip (2 / 5) (3 / 7) (3 / 7 - 10 * ε)
  let σ (ε : ℝ) := sieveClip 3 (7 / 2) (3 + ε)
  let gap (ε : ℝ) :=
    sieveLeftClosed (r ε) (σ ε) - (ρ ε)⁻¹ * stableSieveRightIntegral (σ ε) -
      1 / (10 : ℝ) ^ 10
  have hρ : Continuous ρ := by dsimp [ρ, sieveClip]; fun_prop
  have hr : Continuous r := by dsimp [r, sieveClip]; fun_prop
  have hσ : Continuous σ := by dsimp [σ, sieveClip]; fun_prop
  have hρmin (ε : ℝ) : (2 : ℝ) / 5 ≤ ρ ε :=
    (sieveClip_bounds (by norm_num : (2 : ℝ) / 5 ≤ 1 / 2) _).1
  have hrmin (ε : ℝ) : (2 : ℝ) / 5 ≤ r ε :=
    (sieveClip_bounds (by norm_num : (2 : ℝ) / 5 ≤ 3 / 7) _).1
  have hσmin (ε : ℝ) : (3 : ℝ) ≤ σ ε :=
    (sieveClip_bounds (by norm_num : (3 : ℝ) ≤ 7 / 2) _).1
  have hprodgt (ε : ℝ) : 1 < r ε * σ ε := by nlinarith [hrmin ε, hσmin ε]
  have hprod : Continuous (fun ε => r ε * σ ε) := hr.mul hσ
  have hsum : Continuous (fun ε => Real.sqrt (r ε * σ ε) + Real.sqrt (r ε * σ ε - 1)) :=
    (Real.continuous_sqrt.comp hprod).add
      (Real.continuous_sqrt.comp (hprod.sub continuous_const))
  have hL : Continuous (fun ε => sieveLeftClosed (r ε) (σ ε)) := by
    unfold sieveLeftClosed
    exact (hsum.log (fun ε => ne_of_gt (add_pos_of_pos_of_nonneg
      (Real.sqrt_pos.mpr (by linarith [hprodgt ε])) (Real.sqrt_nonneg _)))).div
      (Real.continuous_sqrt.comp hr)
      (fun ε => (Real.sqrt_pos.mpr (by linarith [hrmin ε])).ne')
  have hR : Continuous (fun ε => (ρ ε)⁻¹ * stableSieveRightIntegral (σ ε)) :=
    (hρ.inv₀ (fun ε => by linarith [hρmin ε])).mul (continuous_stableSieveRightIntegral.comp hσ)
  have hG : Continuous gap := (hL.sub hR).sub continuous_const
  have hgap : 0 < gap 0 := by
    have hρ₀ : ρ 0 = 1 / 2 := by norm_num [ρ, sieveClip]
    have hr₀ : r 0 = 3 / 7 := by norm_num [r, sieveClip]
    have hσ₀ : σ 0 = 3 := by norm_num [σ, sieveClip]
    dsimp only [gap]
    rw [hρ₀, hr₀, hσ₀, stableSieveRightIntegral_eq (by norm_num) (by norm_num)]
    have hp := sieve_parameter_margin (ε := 0) le_rfl (by norm_num)
    simp only [sub_zero, add_zero] at hp
    rw [sieve_left_integral_eq (by norm_num) (by norm_num),
      general_sieve_right_substitution (by norm_num) (by norm_num)] at hp
    norm_num at hp ⊢
    linarith
  have hopen : IsOpen {ε : ℝ | 0 < gap ε} := isOpen_lt continuous_const hG
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hgap)
  refine ⟨min (δ / 2) (1 / 1000), lt_min (by linarith) (by norm_num), ?_⟩
  intro ε hε he
  have heδ : ε < δ := lt_of_le_of_lt (he.trans (min_le_left _ _)) (by linarith)
  have hes : ε ≤ 1 / 1000 := he.trans (min_le_right _ _)
  have hp : 0 < gap ε := hball (Metric.mem_ball.mpr (by
    simpa [Real.dist_eq, abs_of_pos hε] using heδ))
  have hρε : ρ ε = 1 / 2 - 10 * ε := sieveClip_eq (by linarith) (by linarith)
  have hrε : r ε = 3 / 7 - 10 * ε := sieveClip_eq (by linarith) (by linarith)
  have hσε : σ ε = 3 + ε := sieveClip_eq (by linarith) (by linarith)
  have hs₀ : (3 : ℝ) ≤ 3 + ε := by linarith
  have hs₁ : (3 : ℝ) + ε ≤ 7 / 2 := by linarith
  dsimp only [gap] at hp
  rw [hρε, hrε, hσε, stableSieveRightIntegral_eq hs₀ hs₁] at hp
  unfold SieveH
  rw [sieve_left_integral_eq (by linarith) (by nlinarith),
    general_sieve_right_substitution hs₀ hs₁,
    show (1 : ℝ) / (2 * (1 / 2 - 10 * ε)) = (1 / 2 - 10 * ε)⁻¹ / 2 by field_simp]
  linarith only [hp, show (1 / 2 - 10 * ε)⁻¹ / 2 *
      (2 * ∫ u in (0 : ℝ)..generalSieveEndpoint (3 + ε), generalSieveRight (3 + ε) u) =
      (1 / 2 - 10 * ε)⁻¹ *
        (∫ u in (0 : ℝ)..generalSieveEndpoint (3 + ε), generalSieveRight (3 + ε) u) by ring]

/-- LEAF. Section 10.2, pages 38 to 39: Hypothesis 6.4 for the semilinear sieve on the major
arcs `q ∣ Q`, by partial summation and the Bombieri and Vinogradov theorem. Class HARD. -/
theorem leaf_P06_semilinear_major : PhaseSem true := by
  sorry

/-- LEAF. Section 10.4, pages 41 to 43: Hypothesis 6.4 for the semilinear sieve on the minor
arcs `q / (q, Q²) ≥ (log N)^A`, by Vaughan's identity, Lemmas 8.1 and 8.2 and the factorization
of the semilinear weights in Lemma 9.2. Class HARD. -/
theorem leaf_P06_semilinear_minor : PhaseSem false := by
  sorry

/-- LEAF. Section 10.3, pages 39 to 41: Hypothesis 6.4 for the linear sieve on the major arcs
`q ∣ Q`. Class HARD. -/
theorem leaf_P06_linear_major : PhaseLin true := by
  sorry

/-- LEAF. Section 10.5, pages 43 to 44: Hypothesis 6.4 for the linear sieve on the minor arcs,
by Lemma 8.2 and the factorization of the linear weights in Lemma 9.1. Class HARD. -/
theorem leaf_P06_linear_minor : PhaseLin false := by
  sorry

/-! ### Linearity of Hypothesis 6.4 -/

theorem discSem_linear {C : ℕ} (K b : ℤ) (X : ℕ) (c : Fin C → ℂ) (u : Fin C → ℕ → ℂ) (d : ℕ) :
    discSem K b X (fun n => ∑ k, c k * u k n) d = ∑ k, c k * discSem K b X (u k) d := by
  unfold discSem
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
    ring

theorem brLin_linear {C : ℕ} (K b : ℤ) (X : ℕ) (c : Fin C → ℂ) (u : Fin C → ℕ → ℂ) (ℓ d : ℕ) :
    brLin K b X (fun n => ∑ k, c k * u k n) ℓ d = ∑ k, c k * brLin K b X (u k) ℓ d := by
  unfold brLin
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
    ring

theorem discLin_linear {C : ℕ} (K b : ℤ) (X : ℕ) (c : Fin C → ℂ) (u : Fin C → ℕ → ℂ)
    (g : ℕ → ℂ) (d : ℕ) :
    discLin K b X (fun n => ∑ k, c k * u k n) g d = ∑ k, c k * discLin K b X (u k) g d := by
  unfold discLin
  simp only [brLin_linear, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ _ => ?_
  ring

theorem sum_norm_linear_le {ι : Type*} (s : Finset ι) {C : ℕ} (c : Fin C → ℂ)
    (D : Fin C → ι → ℂ) (E : ℝ) (hc : ∀ k, ‖c k‖ ≤ C) (hD : ∀ k, ∑ d ∈ s, ‖D k d‖ ≤ E) :
    ∑ d ∈ s, ‖∑ k, c k * D k d‖ ≤ C * (C * E) := by
  calc ∑ d ∈ s, ‖∑ k, c k * D k d‖ ≤ ∑ d ∈ s, ∑ k, (C : ℝ) * ‖D k d‖ := by
        refine Finset.sum_le_sum fun d _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hc k) (norm_nonneg _)
    _ = ∑ k : Fin C, (C : ℝ) * ∑ d ∈ s, ‖D k d‖ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ _k : Fin C, (C : ℝ) * E :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hD k) (Nat.cast_nonneg C)
    _ = C * (C * E) := by simp

theorem hypSem_linear {C : ℕ} (K b : ℤ) (X : ℕ) (c : Fin C → ℂ) (u : Fin C → ℕ → ℂ)
    (ρ₂ σ E : ℝ) (hc : ∀ k, ‖c k‖ ≤ C) (h : ∀ k, HypSem K b X (u k) ρ₂ σ E) :
    HypSem K b X (fun n => ∑ k, c k * u k n) ρ₂ σ (C * (C * E)) := by
  unfold HypSem
  simp only [discSem_linear]
  exact sum_norm_linear_le _ c (fun k d => discSem K b X (u k) d) E hc h

theorem hypLin_linear {C : ℕ} (K b : ℤ) (X : ℕ) (c : Fin C → ℂ) (u : Fin C → ℕ → ℂ)
    (ρ₁ : ℝ) (g : ℕ → ℂ) (E : ℝ) (hc : ∀ k, ‖c k‖ ≤ C) (h : ∀ k, HypLin K b X (u k) ρ₁ g E) :
    HypLin K b X (fun n => ∑ k, c k * u k n) ρ₁ g (C * (C * E)) := by
  unfold HypLin
  simp only [discLin_linear]
  exact sum_norm_linear_le _ c (fun k d => discLin K b X (u k) g d) E hc h

theorem hypSem_mono {K b : ℤ} {X : ℕ} {u : ℕ → ℂ} {ρ₂ σ E E' : ℝ}
    (h : HypSem K b X u ρ₂ σ E) (hE : E ≤ E') : HypSem K b X u ρ₂ σ E' :=
  le_trans h hE

theorem hypLin_mono {K b : ℤ} {X : ℕ} {u : ℕ → ℂ} {ρ₁ : ℝ} {g : ℕ → ℂ} {E E' : ℝ}
    (h : HypLin K b X u ρ₁ g E) (hE : E ≤ E') : HypLin K b X u ρ₁ g E' :=
  le_trans h hE

/-! ### The weight `ω_m = χ(t - (Q m + c₀))` as a combination of phases -/

theorem eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem chi_le_sq {Cc : ℕ} (χ : ℤ → ℝ) (hχ : ∀ n, 0 ≤ χ n) (c : Fin Cc → ℂ) (α : Fin Cc → ℝ)
    (hc : ∀ k, ‖c k‖ ≤ Cc) (hrep : ∀ n : ℤ, (χ n : ℂ) = ∑ k, c k * eC (α k * n)) (n : ℤ) :
    χ n ≤ (Cc : ℝ) ^ 2 := by
  have h1 : ‖(χ n : ℂ)‖ ≤ ∑ _k : Fin Cc, (Cc : ℝ) := by
    rw [hrep n]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, eC_norm, mul_one]
    exact hc k
  rw [Complex.norm_real, Real.norm_of_nonneg (hχ n)] at h1
  simpa [sq] using h1

theorem omega_eq_sum {Cc : ℕ} (χ : ℤ → ℝ) (c : Fin Cc → ℂ) (α : Fin Cc → ℝ)
    (hrep : ∀ n : ℤ, (χ n : ℂ) = ∑ k, c k * eC (α k * n)) (t : ℤ) (Q c₀ : ℕ) :
    (fun m : ℕ => ((χ (t - ((Q * m + c₀ : ℕ) : ℤ)) : ℝ) : ℂ)) =
      fun m : ℕ => ∑ k, (c k * eC (α k * ((t : ℝ) - c₀))) * eC (-((Q : ℝ) * α k) * m) := by
  funext m
  rw [hrep]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, ← eC_add]
  congr 2
  push_cast
  ring

/-! ### Reindexing the lab range onto a dyadic range -/

theorem mem_dyad' {N n : ℕ} : n ∈ dyad N ↔ N ≤ 3 * n ∧ 3 * n < 2 * N := by
  simp only [dyad, mem_filter, mem_range]
  constructor
  · rintro ⟨_, h1, h2⟩
    constructor
    · have : (N : ℝ) ≤ 3 * (n : ℝ) := by linarith
      exact_mod_cast this
    · have : 3 * (n : ℝ) < 2 * (N : ℝ) := by linarith
      exact_mod_cast this
  · rintro ⟨h1, h2⟩
    have h1' : (N : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast h1
    have h2' : 3 * (n : ℝ) < 2 * (N : ℝ) := by exact_mod_cast h2
    exact ⟨by omega, by linarith, by linarith⟩

/-- The least `X` with `N ≤ 3 (Q X + c₀)`, the first index of the reindexed range. -/
theorem exists_scale (N Q c₀ : ℕ) (hQ : 1 ≤ Q) :
    ∃ X : ℕ, N ≤ 3 * (Q * X + c₀) ∧ ∀ m : ℕ, m < X → 3 * (Q * m + c₀) < N := by
  have hex : ∃ m, N ≤ 3 * (Q * m + c₀) := ⟨N, by nlinarith⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_le.mp (Nat.find_min hex hm)⟩

theorem scale_bounds {N Q c₀ X : ℕ} (hc : c₀ < Q) (hN : 12 * Q ≤ N)
    (hX1 : N ≤ 3 * (Q * X + c₀)) (hX2 : ∀ m : ℕ, m < X → 3 * (Q * m + c₀) < N) :
    3 ≤ X ∧ N ≤ 4 * Q * X ∧ 3 * Q * X ≤ N + 3 * Q := by
  have h3 : 3 ≤ X := by
    by_contra h
    have hX : X ≤ 2 := by omega
    have : Q * X ≤ Q * 2 := Nat.mul_le_mul_left Q hX
    omega
  obtain ⟨Y, rfl⟩ : ∃ Y, X = Y + 1 := ⟨X - 1, by omega⟩
  have h2 := hX2 Y (Nat.lt_succ_self Y)
  have h4 : Q * 3 ≤ Q * (Y + 1) := Nat.mul_le_mul_left Q h3
  refine ⟨h3, ?_, ?_⟩
  · nlinarith
  · nlinarith

theorem lab_mass_le {N Q c₀ X : ℕ} (hc : c₀ < Q)
    (hX1 : N ≤ 3 * (Q * X + c₀)) (hX2 : ∀ m : ℕ, m < X → 3 * (Q * m + c₀) < N)
    (ψ : ℕ → ℝ) (hψ : ∀ n, 0 ≤ ψ n) :
    ∑ n ∈ (dyad N).filter (fun n => n % Q = c₀), ψ n ≤
      ∑ m ∈ Ico X (2 * X + 1), ψ (Q * m + c₀) := by
  have hQ : 0 < Q := by omega
  have hinj : ∀ x ∈ Ico X (2 * X + 1), ∀ y ∈ Ico X (2 * X + 1),
      Q * x + c₀ = Q * y + c₀ → x = y := by
    intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left hQ (Nat.add_right_cancel h)
  rw [← Finset.sum_image (f := ψ) (g := fun m => Q * m + c₀) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hd, hmod⟩ := mem_filter.mp hn
    obtain ⟨h1, h2⟩ := mem_dyad'.mp hd
    have hdm : Q * (n / Q) + n % Q = n := Nat.div_add_mod n Q
    rw [hmod] at hdm
    refine mem_image.mpr ⟨n / Q, mem_Ico.mpr ⟨?_, ?_⟩, hdm⟩
    · by_contra h
      have := hX2 (n / Q) (not_le.mp h)
      omega
    · by_contra h
      have hk : 2 * X + 1 ≤ n / Q := by omega
      have h5 : Q * (2 * X + 1) ≤ Q * (n / Q) := Nat.mul_le_mul_left Q hk
      have h6 : Q * (2 * X + 1) = 2 * (Q * X) + Q := by ring
      omega
  · intro n _ _
    exact hψ n

theorem win_good_le {N Q c₀ X : ℕ} (hc : c₀ < Q)
    (hX1 : N ≤ 3 * (Q * X + c₀)) (hX2 : ∀ m : ℕ, m < X → 3 * (Q * m + c₀) < N)
    (P : ℕ → Prop) (ψ : ℕ → ℝ) (hψ : ∀ n, 0 ≤ ψ n) (M : ℝ) (hM : ∀ n, ψ n ≤ M) :
    ∑ m ∈ (Ico X (2 * X)).filter (fun m => P (Q * m + c₀)), ψ (Q * m + c₀) ≤
      ∑ n ∈ ((dyad N).filter P).filter (fun n => n % Q = c₀), ψ n + M := by
  have hQ : 0 < Q := by omega
  rw [← Finset.sum_filter_add_sum_filter_not ((Ico X (2 * X)).filter (fun m => P (Q * m + c₀)))
    (fun m => 3 * (Q * m + c₀) < 2 * N)]
  apply add_le_add
  · have hinj : ∀ x ∈ ((Ico X (2 * X)).filter (fun m => P (Q * m + c₀))).filter
        (fun m => 3 * (Q * m + c₀) < 2 * N),
        ∀ y ∈ ((Ico X (2 * X)).filter (fun m => P (Q * m + c₀))).filter
          (fun m => 3 * (Q * m + c₀) < 2 * N),
        Q * x + c₀ = Q * y + c₀ → x = y := by
      intro x _ y _ h
      exact Nat.eq_of_mul_eq_mul_left hQ (Nat.add_right_cancel h)
    rw [← Finset.sum_image (f := ψ) (g := fun m => Q * m + c₀) hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
      obtain ⟨hm1, hm2⟩ := mem_filter.mp hm
      obtain ⟨hm3, hm4⟩ := mem_filter.mp hm1
      obtain ⟨hm5, _⟩ := mem_Ico.mp hm3
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_dyad'.mpr ⟨?_, hm2⟩, hm4⟩, ?_⟩
      · have h7 : Q * X ≤ Q * m := Nat.mul_le_mul_left Q hm5
        omega
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    · intro n _ _
      exact hψ n
  · have hsub : (((Ico X (2 * X)).filter (fun m => P (Q * m + c₀))).filter
        (fun m => ¬ 3 * (Q * m + c₀) < 2 * N)) ⊆ {2 * X - 1} := by
      intro m hm
      obtain ⟨hm1, hm2⟩ := mem_filter.mp hm
      obtain ⟨hm3, _⟩ := mem_filter.mp hm1
      obtain ⟨hm5, hm6⟩ := mem_Ico.mp hm3
      rw [mem_singleton]
      by_contra h
      have hle : m + 2 ≤ 2 * X := by omega
      have h2 := hX2 (X - 1) (by omega)
      have h7 : Q * m ≤ Q * (2 * (X - 1)) := Nat.mul_le_mul_left Q (by omega)
      have h8 : Q * (2 * (X - 1)) = 2 * (Q * (X - 1)) := by ring
      omega
    calc ∑ m ∈ ((Ico X (2 * X)).filter (fun m => P (Q * m + c₀))).filter
          (fun m => ¬ 3 * (Q * m + c₀) < 2 * N), ψ (Q * m + c₀)
        ≤ ∑ m ∈ ({2 * X - 1} : Finset ℕ), ψ (Q * m + c₀) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hψ _)
      _ ≤ M := by
          rw [Finset.sum_singleton]
          exact hM _

/-! ### Largeness of `N` -/

theorem eventually_scale (B : ℕ) (T : ℝ) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ Q : ℕ, (Q : ℝ) ≤ Real.log N ^ B →
      T * Real.log N ^ 2 * Q ≤ N := by
  obtain ⟨N₁, hN₁⟩ := eventually_log_rpow_le_sqrt (max T 0) (((B + 2 : ℕ) : ℝ))
  refine ⟨max N₁ 3, fun N hN Q hQ => ?_⟩
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have h := hN₁ N (le_trans (le_max_left _ _) hN)
  rw [Real.rpow_natCast, pow_add] at h
  have hsq : Real.sqrt N ≤ N := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  have hT : T ≤ max T 0 := le_max_left _ _
  have hT0 : 0 ≤ max T 0 := le_max_right _ _
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hl2 : 0 ≤ Real.log N ^ 2 := by positivity
  calc T * Real.log N ^ 2 * Q ≤ max T 0 * Real.log N ^ 2 * Q := by
        apply mul_le_mul_of_nonneg_right _ hQ0
        exact mul_le_mul_of_nonneg_right hT hl2
    _ ≤ max T 0 * Real.log N ^ 2 * Real.log N ^ B :=
        mul_le_mul_of_nonneg_left hQ (mul_nonneg hT0 hl2)
    _ = max T 0 * (Real.log N ^ B * Real.log N ^ 2) := by ring
    _ ≤ Real.sqrt N := h
    _ ≤ N := hsq

theorem eventually_log_ge (T : ℝ) : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → T ≤ Real.log N := by
  refine ⟨⌈Real.exp T⌉₊, fun N hN => ?_⟩
  have h1 : Real.exp T ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have := Real.log_le_log (Real.exp_pos T) h1
  rwa [Real.log_exp] at this

/-! ### Assembly of display (7.1) -/

/-- The frequencies of `Lemma71Adapted` are major or minor one by one. -/
theorem freqAdapted_of_adapted {C : ℕ} {α : Fin C → ℝ} {W : ℤ} {N A B Q : ℕ}
    (h : Lemma71Adapted α W N A B Q) (k : Fin C) :
    FreqAdapted true (α k) W N A B Q ∨ FreqAdapted false (α k) W N A B Q := by
  obtain ⟨a, q, εk, e1, e2, e3, e4, e5, e6⟩ := h k
  rcases e6 with hmaj | hmin
  · exact Or.inl ⟨a, q, εk, e1, e2, e3, e4, e5, by simpa using hmaj⟩
  · exact Or.inr ⟨a, q, εk, e1, e2, e3, e4, e5, by simpa using hmin⟩

/-- The singular product on the refined progression is bounded below by an absolute constant. -/
theorem singularS_lower_const :
    ∃ cS : ℝ, 0 < cS ∧ ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∀ b : ℤ, Amenable (WW J w) b →
      ∀ Q : ℕ, 1 ≤ Q → ∀ c₀ ∈ QRes Q (WW J w) b,
        cS ≤ singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) := by
  obtain ⟨cS, hcS, HS⟩ := singular_series_lower
  refine ⟨cS, hcS, fun J w hJ hw b hb Q hQ c₀ hc₀ => ?_⟩
  have h := HS J w hJ hw b hb Q hQ c₀ hc₀
  have hWpos : 0 < WW J w := WW_pos' J w
  have hWn : 0 < (WW J w).toNat := by
    have : ((WW J w).toNat : ℤ) = WW J w := Int.toNat_of_nonneg hWpos.le
    omega
  have hφ0 : (0 : ℝ) < (Nat.totient (WW J w).toNat : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hWn
  have hφle : (Nat.totient (WW J w).toNat : ℝ) ≤ (WW J w : ℝ) := by
    have h1 : (Nat.totient (WW J w).toNat : ℝ) ≤ ((WW J w).toNat : ℝ) := by
      exact_mod_cast Nat.totient_le _
    have h2 : (((WW J w).toNat : ℤ) : ℝ) = (WW J w : ℝ) := by
      rw [Int.toNat_of_nonneg hWpos.le]
    have h3 : (((WW J w).toNat : ℤ) : ℝ) = ((WW J w).toNat : ℝ) := by push_cast; rfl
    linarith
  have hr1 : (1 : ℝ) ≤ (WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ) := by
    rw [le_div_iff₀ hφ0]
    linarith
  have hr2 : (1 : ℝ) ≤ ((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow hr1 (by norm_num)
  have hne := qres_nonempty J w hJ hw b hb Q hQ
  have hcard0 : (0 : ℝ) < (#(QRes Q (WW J w) b) : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hne
  have hcardle : (#(QRes Q (WW J w) b) : ℝ) ≤ (Q : ℝ) := by
    have : #(QRes Q (WW J w) b) ≤ #(range Q) := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hr3 : (1 : ℝ) ≤ (Q : ℝ) / #(QRes Q (WW J w) b) := by
    rw [le_div_iff₀ hcard0]
    linarith
  calc cS = cS * 1 * 1 := by ring
    _ ≤ cS * (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) *
          ((Q : ℝ) / #(QRes Q (WW J w) b)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hr2 hcS.le) hr3 (by norm_num)
        positivity
    _ ≤ _ := h

/-- The error of Hypothesis 6.4 for the weight is below its mass over `(log X)^100` once the
mass is at least `ε' X` and `log X` is large. -/
theorem hyp_error_le (Cc : ℕ) {M Cm ε' L S' : ℝ} {X : ℕ} (hCcM : (Cc : ℝ) ^ 2 ≤ M)
    (hCm0 : 0 ≤ Cm) (hε' : 0 < ε') (hL1 : 1 ≤ L) (hX : (0 : ℝ) < X)
    (hlog : 2 * (M * Cm / ε') ≤ 2 * L) (hlow : ε' * X ≤ S') :
    (Cc : ℝ) * (Cc * (Cm * X / L ^ 200)) ≤ 1 * S' / L ^ 100 := by
  have hL100 : (0 : ℝ) < L ^ 100 := by positivity
  have h6 : (Cc : ℝ) * Cc * Cm ≤ M * Cm := by
    apply mul_le_mul_of_nonneg_right _ hCm0
    nlinarith only [hCcM]
  have h7 : M * Cm ≤ ε' * L := by
    have h9 : M * Cm / ε' ≤ L := by linarith only [hlog]
    rw [div_le_iff₀ hε'] at h9
    linarith only [h9]
  have h10 : L ≤ L ^ 100 := le_self_pow₀ hL1 (by norm_num)
  have h5 : (Cc : ℝ) * Cc * Cm ≤ ε' * L ^ 100 := by
    nlinarith only [h6, h7, mul_le_mul_of_nonneg_left h10 hε'.le]
  have h11 : (Cc : ℝ) * (Cc * (Cm * X / L ^ 200)) =
      (Cc * Cc * Cm) * X / (L ^ 100 * L ^ 100) := by
    rw [← pow_add]
    ring
  rw [h11, one_mul, div_le_div_iff₀ (by positivity) hL100]
  have h12 : (Cc : ℝ) * Cc * Cm * X ≤ ε' * L ^ 100 * X :=
    mul_le_mul_of_nonneg_right h5 hX.le
  have h13 : ε' * X * L ^ 100 ≤ S' * L ^ 100 :=
    mul_le_mul_of_nonneg_right hlow hL100.le
  nlinarith only [mul_le_mul_of_nonneg_right h12 hL100.le,
    mul_le_mul_of_nonneg_right h13 hL100.le]

set_option maxHeartbeats 1600000 in
/-- Display (7.1), page 30, in the printed exponent order, CONDITIONAL ON Theorem 6.5 and the
four parts of Section 10. No `sorry` enters this proof. -/
theorem display71_paper_dyad_of_inputs (h65 : Theorem65)
    (hSM : PhaseSem true) (hSm : PhaseSem false) (hLM : PhaseLin true) (hLm : PhaseLin false) :
    Display71PaperOn dyad := by
  obtain ⟨δ₀, hδ₀, T65⟩ := h65
  obtain ⟨e₀, he₀, hH⟩ := sieveH_at_72
  obtain ⟨e₁, he₁, SM⟩ := hSM
  obtain ⟨e₂, he₂, Sm⟩ := hSm
  obtain ⟨e₃, he₃, LM⟩ := hLM
  obtain ⟨e₄, he₄, Lm⟩ := hLm
  obtain ⟨cS, hcS, HS⟩ := singularS_lower_const
  obtain ⟨ε, hε, hε0, hε1, hε2, hε3, hε4, hεs⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ e₀ ∧ ε ≤ e₁ ∧ ε ≤ e₂ ∧ ε ≤ e₃ ∧ ε ≤ e₄ ∧ ε ≤ 1 / 1000 := by
    refine ⟨min (min (min e₀ e₁) (min e₂ e₃)) (min e₄ (1 / 1000)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (lt_min he₀ he₁) (lt_min he₂ he₃)) (lt_min he₄ (by norm_num))
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hκ0 : (0 : ℝ) < (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨δ₀ / (2 : ℝ) ^ ((3 : ℝ) / 2), div_pos hδ₀ hκ0, fun Cc => ?_⟩
  obtain ⟨A₁, hA₁⟩ := SM ε hε hε1 Cc
  obtain ⟨A₂, hA₂⟩ := Sm ε hε hε2 Cc
  obtain ⟨A₃, hA₃⟩ := LM ε hε hε3 Cc
  obtain ⟨A₄, hA₄⟩ := Lm ε hε hε4 Cc
  refine ⟨max (max A₁ A₂) (max A₃ A₄), fun J w hJ hw hCw ε' hε' => ?_⟩
  obtain ⟨C₁, N₁, h1⟩ := hA₁ _ ((le_max_left _ _).trans (le_max_left _ _)) J w hJ hw
  obtain ⟨C₂, N₂, h2⟩ := hA₂ _ ((le_max_right _ _).trans (le_max_left _ _)) J w hJ hw
  obtain ⟨C₃, N₃, h3⟩ := hA₃ _ ((le_max_left _ _).trans (le_max_right _ _)) J w hJ hw
  obtain ⟨C₄, N₄, h4⟩ := hA₄ _ ((le_max_right _ _).trans (le_max_right _ _)) J w hJ hw
  generalize hAdef : max (max A₁ A₂) (max A₃ A₄) = A at h1 h2 h3 h4 ⊢
  generalize hBdef : A * (3 * Cc) ^ Cc = B at h1 h2 h3 h4 ⊢
  -- the common constant of the four phase leaves
  obtain ⟨Cm, hCm0, hC1, hC2, hC3, hC4⟩ :
      ∃ Cm : ℝ, 0 ≤ Cm ∧ C₁ ≤ Cm ∧ C₂ ≤ Cm ∧ C₃ ≤ Cm ∧ C₄ ≤ Cm := by
    refine ⟨max (max (max C₁ C₂) (max C₃ C₄)) 0, le_max_right _ _, ?_, ?_, ?_, ?_⟩
    · exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hM : (0 : ℝ) < (Cc : ℝ) ^ 2 + 1 := by positivity
  generalize hMdef : (Cc : ℝ) ^ 2 + 1 = M at hM
  have hCcM : (Cc : ℝ) ^ 2 ≤ M := by rw [← hMdef]; exact le_add_of_nonneg_right zero_le_one
  obtain ⟨X₀, hT⟩ := T65 (1 / 2 - 10 * ε) (3 / 7 - 10 * ε) (3 + ε) (by linarith only [hε, hεs])
    (by linarith only [hε, hεs]) (by linarith only [hε, hεs]) (by linarith only [hε, hεs])
    (by linarith only [hε, hεs]) (hH ε hε hε0) (B + 1) 1 (ε' / M) (by positivity)
  have hWpos : (0 : ℝ) < (WW J w : ℝ) := by exact_mod_cast WW_pos' J w
  obtain ⟨Na, hNa⟩ := eventually_scale B
    (12 + 4 * X₀ + 4 * M / ε' + 4 * M / (δ₀ * cS * ε'))
  obtain ⟨Nb, hNb⟩ := eventually_scale (2 * B) 16
  obtain ⟨Nc, hNc⟩ := eventually_log_ge
    (2 + (WW J w : ℝ) * 2 ^ (B + 1) + 2 * (M * Cm / ε'))
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) (max (max Na Nb) Nc), ?_⟩
  intro χ hχ c α hc hrep N hN Q hQ hQle hAd b hb0 hbW hamen t ht c₀ hc₀
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN1, hN2⟩, hN3, hN4⟩, ⟨hNa', hNb'⟩, hNc'⟩ := hN
  -- basic sizes
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le one_pos hQr
  have hLg := hNc N hNc'
  have ht3 : (0 : ℝ) ≤ 2 * (M * Cm / ε') := by positivity
  have ht2 : (0 : ℝ) ≤ (WW J w : ℝ) * 2 ^ (B + 1) := by positivity
  have hlog1 : (1 : ℝ) ≤ Real.log N := by linarith only [hLg, ht2, ht3]
  have hlog2 : (1 : ℝ) ≤ Real.log N ^ 2 := one_le_pow₀ hlog1
  have hNpos : (0 : ℝ) < N := by
    by_contra h
    have h0 : (N : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg N)
    rw [h0, Real.log_zero] at hlog1
    linarith only [hlog1]
  have hsc := hNa N hNa' Q hQle
  have hta : (0 : ℝ) ≤ 4 * X₀ := by positivity
  have htb : (0 : ℝ) ≤ 4 * M / ε' := by positivity
  have htc : (0 : ℝ) ≤ 4 * M / (δ₀ * cS * ε') := by positivity
  have key : ∀ s : ℝ, 0 ≤ s → s ≤ 12 + 4 * X₀ + 4 * M / ε' + 4 * M / (δ₀ * cS * ε') →
      s * Real.log N ^ 2 * Q ≤ N := by
    intro s _ hsT
    refine le_trans ?_ hsc
    apply mul_le_mul_of_nonneg_right _ hQ0.le
    exact mul_le_mul_of_nonneg_right hsT (by positivity)
  have key' : ∀ s : ℝ, 0 ≤ s → s ≤ 12 + 4 * X₀ + 4 * M / ε' + 4 * M / (δ₀ * cS * ε') →
      s * Q ≤ N := by
    intro s hs hsT
    refine le_trans ?_ (key s hs hsT)
    apply mul_le_mul_of_nonneg_right _ hQ0.le
    exact le_mul_of_one_le_right hs hlog2
  have h12r : (12 : ℝ) * Q ≤ N := key' 12 (by norm_num) (by linarith only [hta, htb, htc])
  have h12 : 12 * Q ≤ N := by exact_mod_cast h12r
  have hX0r : 4 * (X₀ : ℝ) * Q ≤ N := key' _ hta (by linarith only [hta, htb, htc])
  have hMr : 4 * M / ε' * Q ≤ N := key' _ htb (by linarith only [hta, htb, htc])
  have hMr2 : 4 * M / (δ₀ * cS * ε') * Real.log N ^ 2 * Q ≤ N := key _ htc (by linarith only [hta, htb, htc])
  have h16 : (16 : ℝ) * (Q : ℝ) ^ 2 ≤ N := by
    have hq2 : ((Q ^ 2 : ℕ) : ℝ) ≤ Real.log N ^ (2 * B) := by
      push_cast
      rw [mul_comm 2 B, pow_mul]
      exact pow_le_pow_left₀ hQ0.le hQle 2
    have := hNb N hNb' (Q ^ 2) hq2
    push_cast at this
    nlinarith only [this, mul_nonneg (sub_nonneg.mpr hlog2) (sq_nonneg (Q : ℝ))]
  -- the scale
  have hc₀Q : c₀ < Q := mem_range.mp (mem_filter.mp hc₀).1
  obtain ⟨X, hX1, hX2⟩ := exists_scale N Q c₀ hQ
  obtain ⟨hX3, hXa, hXb⟩ := scale_bounds hc₀Q h12 hX1 hX2
  have hXa3 : N ≤ 3 * Q * (X + 1) := by
    have e : 3 * Q * (X + 1) = 3 * (Q * X) + 3 * Q := by ring
    omega
  have hX3r : (3 : ℝ) ≤ X := by exact_mod_cast hX3
  have hXpos : (0 : ℝ) < X := by linarith only [hX3r]
  have hXar : (N : ℝ) ≤ 4 * Q * X := by exact_mod_cast hXa
  have hXbr : 3 * (Q : ℝ) * X ≤ N + 3 * Q := by exact_mod_cast hXb
  have hQX : (Q : ℝ) * X ≤ 5 / 12 * N := by linarith only [hXbr, h12r]
  have hXN : (X : ℝ) ≤ N := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hQr) hXpos.le, hQX, hNpos]
  have hXX₀ : X₀ ≤ X := by
    have : (X₀ : ℝ) * Q ≤ X * Q := by nlinarith only [hX0r, hXar]
    have := le_of_mul_le_mul_right this hQ0
    exact_mod_cast this
  have hNX : (N : ℝ) ≤ (X : ℝ) ^ 2 := by
    have h5 : (N : ℝ) * N ≤ N * (X : ℝ) ^ 2 := by
      calc (N : ℝ) * N ≤ (4 * Q * X) * (4 * Q * X) :=
            mul_le_mul hXar hXar hNpos.le (by positivity)
        _ = 16 * (Q : ℝ) ^ 2 * (X : ℝ) ^ 2 := by ring
        _ ≤ N * (X : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h16 (by positivity)
    exact le_of_mul_le_mul_left h5 hNpos
  have hlogNX : Real.log N ≤ 2 * Real.log X := by
    have := Real.log_le_log hNpos hNX
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlogX1 : (1 : ℝ) ≤ Real.log X := by linarith only [hlogNX, hLg, ht2, ht3]
  have hlogX0 : (0 : ℝ) ≤ Real.log X := by linarith only [hlogX1]
  have hlogXN : Real.log X ≤ Real.log N := Real.log_le_log hXpos hXN
  -- the refined progression
  obtain ⟨hb'0, hb'lt, hAm'⟩ := amenable_refined_residue hamen hb0 hbW hc₀
  rw [mul_comm (WW J w) (Q : ℤ)] at hb'lt hAm'
  have hK : (((Q : ℤ) * WW J w : ℤ) : ℝ) ≤ Real.log X ^ (B + 1) := by
    push_cast
    have h5 : (Q : ℝ) ≤ (2 * Real.log X) ^ B :=
      hQle.trans (pow_le_pow_left₀ (by linarith only [hlog1]) hlogNX B)
    have h6 : (WW J w : ℝ) * 2 ^ B ≤ Real.log X := by
      have : (WW J w : ℝ) * 2 ^ (B + 1) ≤ 2 * Real.log X := by linarith only [hLg, ht3, hlogNX]
      rw [pow_succ] at this
      nlinarith only [this]
    calc (Q : ℝ) * (WW J w : ℝ) ≤ (2 * Real.log X) ^ B * (WW J w : ℝ) :=
          mul_le_mul_of_nonneg_right h5 hWpos.le
      _ = Real.log X ^ B * ((WW J w : ℝ) * 2 ^ B) := by rw [mul_pow]; ring
      _ ≤ Real.log X ^ B * Real.log X :=
          mul_le_mul_of_nonneg_left h6 (pow_nonneg hlogX0 B)
      _ = Real.log X ^ (B + 1) := by rw [pow_succ]
  -- logarithms at the two scales
  have hy4 : (4 : ℝ) ≤ (N : ℝ) / (3 * Q) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [h12r]
  have hXy : (X : ℝ) ≤ ((N : ℝ) / (3 * Q)) ^ 2 := by
    have h5 : (X : ℝ) ≤ (N : ℝ) / (3 * Q) + 1 := by
      rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
      nlinarith only [hXbr]
    nlinarith only [h5, hy4]
  have hlL0 : (0 : ℝ) ≤ Real.log ((N : ℝ) / (3 * Q)) := Real.log_nonneg (by linarith only [hy4])
  have hlogXL : Real.log X ≤ 2 * Real.log ((N : ℝ) / (3 * Q)) := by
    have := Real.log_le_log hXpos hXy
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlX0 : (0 : ℝ) ≤ Real.log X ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hlogX0 _
  have hlXκ : Real.log X ^ ((3 : ℝ) / 2) ≤
      (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) := by
    rw [← Real.mul_rpow (by norm_num) hlL0]
    exact Real.rpow_le_rpow hlogX0 hlogXL (by norm_num)
  have hlXN : Real.log X ^ ((3 : ℝ) / 2) ≤ Real.log N ^ 2 := by
    calc Real.log X ^ ((3 : ℝ) / 2) ≤ Real.log X ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlogX1 (by norm_num)
      _ = Real.log X ^ 2 := Real.rpow_two _
      _ ≤ Real.log N ^ 2 := pow_le_pow_left₀ hlogX0 hlogXN 2
  -- the weight and its two sums
  have hχM : ∀ n : ℤ, χ n ≤ M := fun n => (chi_le_sq χ hχ c α hc hrep n).trans hCcM
  have hmass : ∑ n ∈ (dyad N).filter (fun n => n % Q = c₀), χ (t - n) ≤
      ∑ m ∈ win X, χ (t - ((Q * m + c₀ : ℕ) : ℤ)) + M := by
    have h5 := lab_mass_le hc₀Q hX1 hX2 (fun n : ℕ => χ (t - (n : ℤ))) (fun n => hχ _)
    rw [Finset.sum_Ico_succ_top (by omega : X ≤ 2 * X)] at h5
    have h6 := hχM (t - ((Q * (2 * X) + c₀ : ℕ) : ℤ))
    unfold win
    linarith only [h5, h6]
  have hfilt : (win X).filter (fun n : ℕ =>
      Good ((Q : ℤ) * WW J w * (n : ℤ) + (WW J w * c₀ + b))) =
      (Ico X (2 * X)).filter (fun m : ℕ => Good (WW J w * ((Q * m + c₀ : ℕ) : ℤ) + b)) := by
    unfold win
    refine Finset.filter_congr fun m _ => ?_
    have h5 : (Q : ℤ) * WW J w * (m : ℤ) + (WW J w * c₀ + b) =
        WW J w * ((Q * m + c₀ : ℕ) : ℤ) + b := by
      push_cast
      ring
    rw [h5]
  have hgood : ∑ m ∈ (win X).filter (fun n : ℕ =>
        Good ((Q : ℤ) * WW J w * (n : ℤ) + (WW J w * c₀ + b))), χ (t - ((Q * m + c₀ : ℕ) : ℤ)) ≤
      ∑ n ∈ ((dyad N).filter (fun n : ℕ => Good (WW J w * (n : ℤ) + b))).filter
        (fun n => n % Q = c₀), χ (t - n) + M := by
    rw [hfilt]
    exact win_good_le hc₀Q hX1 hX2 (fun n : ℕ => Good (WW J w * (n : ℤ) + b))
      (fun n : ℕ => χ (t - (n : ℤ))) (fun n => hχ _) M (fun n => hχM _)
  have hGlab0 : 0 ≤ ∑ n ∈ ((dyad N).filter (fun n : ℕ => Good (WW J w * (n : ℤ) + b))).filter
      (fun n => n % Q = c₀), χ (t - n) := Finset.sum_nonneg fun n _ => hχ _
  have hS := HS J w hJ hw b hamen Q hQ c₀ hc₀
  have hS0 : 0 ≤ singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) := by
    linarith only [hS, hcS]
  have hlL32 : 0 ≤ Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hlL0 _
  generalize hMlab : ∑ n ∈ (dyad N).filter (fun n => n % Q = c₀), χ (t - n) = Mlab at hmass ⊢
  generalize hGlab : ∑ n ∈ ((dyad N).filter (fun n : ℕ => Good (WW J w * (n : ℤ) + b))).filter
      (fun n => n % Q = c₀), χ (t - n) = Glab at hgood hGlab0 ⊢
  generalize hSdef : singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) = S at hS hS0 ⊢
  generalize hlLdef : Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) = lL at hlXκ hlL32 ⊢
  by_cases hcase : Mlab ≤ ε' * N / Q
  · -- nothing to prove
    have h5 : δ₀ / (2 : ℝ) ^ ((3 : ℝ) / 2) * S * (Mlab - ε' * N / Q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (div_pos hδ₀ hκ0).le hS0) (by linarith only [hcase])
    exact h5.trans (mul_nonneg hlL32 hGlab0)
  · -- the main case
    have hcase' : ε' * N / Q < Mlab := not_le.mp hcase
    have hMq : M ≤ ε' * N / (4 * Q) := by
      rw [le_div_iff₀ (by positivity)]
      have h5 : 4 * M / ε' * Q * ε' ≤ N * ε' := mul_le_mul_of_nonneg_right hMr hε'.le
      have h6 : 4 * M / ε' * Q * ε' = M * (4 * Q) := by field_simp
      linarith only [h5, h6]
    have hMq2 : Real.log N ^ 2 * M ≤ δ₀ * cS * ε' * N / (4 * Q) := by
      rw [le_div_iff₀ (by positivity)]
      have hpos : 0 < δ₀ * cS * ε' := by positivity
      have h5 : 4 * M / (δ₀ * cS * ε') * Real.log N ^ 2 * Q * (δ₀ * cS * ε') ≤
          N * (δ₀ * cS * ε') := mul_le_mul_of_nonneg_right hMr2 hpos.le
      have h6 : 4 * M / (δ₀ * cS * ε') * Real.log N ^ 2 * Q * (δ₀ * cS * ε') =
          Real.log N ^ 2 * M * (4 * Q) := by field_simp
      linarith only [h5, h6]
    have hεX : ε' * X ≤ ε' * N / (2 * Q) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hQX hε'.le, mul_pos hε' hNpos]
    have hquarter : ε' * N / (4 * Q) = ε' * N / Q / 4 := by field_simp
    have hhalf : ε' * N / (2 * Q) = ε' * N / Q / 2 := by field_simp
    have hεNQ : 0 < ε' * N / Q := by positivity
    have hM'low : ε' * X ≤ ∑ m ∈ win X, χ (t - ((Q * m + c₀ : ℕ) : ℤ)) := by
      linarith only [hmass, hcase', hMq, hεX, hquarter, hhalf, hεNQ]
    -- Hypothesis 6.4 for the weight
    have hc' : ∀ k : Fin Cc, ‖c k * eC (α k * ((t : ℝ) - c₀))‖ ≤ Cc := by
      intro k
      rw [norm_mul, eC_norm, mul_one]
      exact hc k
    have hXpow : (0 : ℝ) ≤ X / Real.log X ^ 200 := by positivity
    have hEm : ∀ Ci : ℝ, Ci ≤ Cm → Ci * X / Real.log X ^ 200 ≤ Cm * X / Real.log X ^ 200 := by
      intro Ci hCi
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hCi hXpow
    have hE : (Cc : ℝ) * (Cc * (Cm * X / Real.log X ^ 200)) ≤
        1 * (∑ m ∈ win X, χ (t - ((Q * m + c₀ : ℕ) : ℤ))) / Real.log X ^ 100 :=
      hyp_error_le Cc hCcM hCm0 hε' hlogX1 hXpos
        (by linarith only [hLg, ht2, hlogNX]) hM'low
    have hfun := omega_eq_sum χ c α hrep t Q c₀
    have hSemk : ∀ k : Fin Cc, HypSem ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
        (fun m : ℕ => eC (-((Q : ℝ) * α k) * m)) (3 / 7 - 10 * ε) (3 + ε)
        (Cm * X / Real.log X ^ 200) := by
      intro k
      rcases freqAdapted_of_adapted hAd k with hf | hf
      · exact hypSem_mono (h1 N hN1 Q hQ hQle X hXa3 hXb b hb0 hbW hamen c₀ hc₀ (α k) hf)
          (hEm C₁ hC1)
      · exact hypSem_mono (h2 N hN2 Q hQ hQle X hXa3 hXb b hb0 hbW hamen c₀ hc₀ (α k) hf)
          (hEm C₂ hC2)
    have hLink : ∀ g : ℕ → ℂ, ConvType X (3 + ε) g → ∀ k : Fin Cc,
        HypLin ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
        (fun m : ℕ => eC (-((Q : ℝ) * α k) * m)) (1 / 2 - 10 * ε) g
        (Cm * X / Real.log X ^ 200) := by
      intro g hg k
      rcases freqAdapted_of_adapted hAd k with hf | hf
      · exact hypLin_mono (h3 N hN3 Q hQ hQle X hXa3 hXb b hb0 hbW hamen c₀ hc₀ (α k) hf g hg)
          (hEm C₃ hC3)
      · exact hypLin_mono (h4 N hN4 Q hQ hQle X hXa3 hXb b hb0 hbW hamen c₀ hc₀ (α k) hf g hg)
          (hEm C₄ hC4)
    have hSemω : HypSem ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
        (fun m : ℕ => ((χ (t - ((Q * m + c₀ : ℕ) : ℤ)) : ℝ) : ℂ)) (3 / 7 - 10 * ε) (3 + ε)
        (1 * (∑ m ∈ win X, χ (t - ((Q * m + c₀ : ℕ) : ℤ))) / Real.log X ^ 100) := by
      rw [hfun]
      exact hypSem_mono (hypSem_linear _ _ X _ _ _ _ _ hc' hSemk) hE
    have hLinω : ∀ g : ℕ → ℂ, ConvType X (3 + ε) g →
        HypLin ((Q : ℤ) * WW J w) (WW J w * c₀ + b) X
        (fun m : ℕ => ((χ (t - ((Q * m + c₀ : ℕ) : ℤ)) : ℝ) : ℂ)) (1 / 2 - 10 * ε) g
        (1 * (∑ m ∈ win X, χ (t - ((Q * m + c₀ : ℕ) : ℤ))) / Real.log X ^ 100) := by
      intro g hg
      rw [hfun]
      exact hypLin_mono (hypLin_linear _ _ X _ _ _ g _ hc' (hLink g hg)) hE
    -- Theorem 6.5
    have hT65 := hT X hXX₀ ((Q : ℤ) * WW J w) (WW J w * c₀ + b) hAm' hb'0 hb'lt hK M
      (fun m : ℕ => χ (t - ((Q * m + c₀ : ℕ) : ℤ))) (fun m => hχ _) (fun m => hχM _)
      hSemω hLinω
    rw [hSdef] at hT65
    have hεM : ε' / M * M = ε' := by field_simp
    rw [hεM] at hT65
    generalize hM'def : ∑ m ∈ win X, χ (t - ((Q * m + c₀ : ℕ) : ℤ)) = M' at hmass hM'low hT65
    generalize hG'def : ∑ m ∈ (win X).filter (fun n : ℕ =>
        Good ((Q : ℤ) * WW J w * (n : ℤ) + (WW J w * c₀ + b))),
        χ (t - ((Q * m + c₀ : ℕ) : ℤ)) = G' at hgood hT65
    generalize hlXdef : Real.log X ^ ((3 : ℝ) / 2) = lX at hlX0 hlXκ hlXN hT65
    -- arithmetic
    have hP0 : 0 ≤ δ₀ * S := mul_nonneg hδ₀.le hS0
    have hbr : 0 ≤ (M' - ε' * X) - ε' * N / (4 * Q) - (Mlab - ε' * N / Q) := by
      rw [hquarter]
      rw [hhalf] at hεX
      rw [hquarter] at hMq
      linarith only [hmass, hεX, hMq]
    have h20 := mul_nonneg hP0 hbr
    have h21 : δ₀ * cS * (ε' * N / (4 * Q)) ≤ δ₀ * S * (ε' * N / (4 * Q)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hS hδ₀.le
    have h22 : lX * G' ≤ lX * (Glab + M) := mul_le_mul_of_nonneg_left hgood hlX0
    have h23 : lX * M ≤ Real.log N ^ 2 * M := mul_le_mul_of_nonneg_right hlXN hM.le
    have h24 : lX * Glab ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * lL * Glab :=
      mul_le_mul_of_nonneg_right hlXκ hGlab0
    have h25 : δ₀ * cS * (ε' * N / (4 * Q)) = δ₀ * cS * ε' * N / (4 * Q) := by ring
    have e20 : δ₀ * S * ((M' - ε' * X) - ε' * N / (4 * Q) - (Mlab - ε' * N / Q)) =
        δ₀ * S * (M' - ε' * X) - δ₀ * S * (ε' * N / (4 * Q)) -
          δ₀ * S * (Mlab - ε' * N / Q) := by ring
    have e22 : lX * (Glab + M) = lX * Glab + lX * M := by ring
    have h26 : δ₀ * S * (Mlab - ε' * N / Q) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * lL * Glab := by
      linarith only [h20, e20, hT65, h21, h22, e22, h23, h24, hMq2, h25]
    calc δ₀ / (2 : ℝ) ^ ((3 : ℝ) / 2) * S * (Mlab - ε' * N / Q)
        = δ₀ * S * (Mlab - ε' * N / Q) / (2 : ℝ) ^ ((3 : ℝ) / 2) := by ring
      _ ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * lL * Glab / (2 : ℝ) ^ ((3 : ℝ) / 2) :=
          div_le_div_of_nonneg_right h26 hκ0.le
      _ = lL * Glab := by field_simp

/-! ### Proposition 5.1 and Proposition 3.2 -/

/-- Proposition 5.1, page 18, for `n ∼ N/3`, CONDITIONAL ON Theorem 6.5 and the four parts of
Section 10, through the proved Lemma 7.1 and the proved singular series comparison. -/
theorem prop51_dyad_of_inputs (h65 : Theorem65)
    (hSM : PhaseSem true) (hSm : PhaseSem false) (hLM : PhaseLin true) (hLm : PhaseLin false) :
    Prop51On dyad :=
  prop51On_of_paper_display71 dyad (display71_paper_dyad_of_inputs h65 hSM hSm hLM hLm)

/-- Proposition 3.2, page 9, CONDITIONAL ON Theorem 6.5 and the four parts of Section 10,
through the proved Lemmas 5.2 and 5.3. -/
theorem prop32_of_inputs (h65 : Theorem65)
    (hSM : PhaseSem true) (hSm : PhaseSem false) (hLM : PhaseLin true) (hLm : PhaseLin false) :
    Prop32 := by
  apply prop32On_of_split dyad _ (prop51_dyad_of_inputs h65 hSM hSm hLM hLm) lemma52_dyad lemma53
    qres_nonempty
  intro N
  refine ⟨Nat.ceil ((N : ℝ) / 3), fun n hn hnm => ?_⟩
  simp only [dyad, mem_filter] at hn
  refine ⟨lt_of_le_of_ne hn.2.1 ?_, hn.2.2⟩
  intro h
  apply hnm
  rw [h, Nat.ceil_natCast]

/-! ### The definitions are not empty -/

/-- `1` lies in the linear support at every level at least `1`, so the sums over `d` in
`HypLin` are not empty. The semilinear case is `semilinearSupport_one`. -/
theorem linSupport_one {D z : ℝ} (hD : 1 ≤ D) : LinSupport D z 1 := by
  refine ⟨by simpa using hD, [], by simp, by simp, by simp, ?_⟩
  intro k hk hlen
  simp only [List.length_nil] at hlen
  omega

/-- The zero sequence is of convolution type, so the quantifier over `g` is not empty. -/
theorem convType_zero (X : ℕ) (σ : ℝ) : ConvType X σ (fun _ => 0) := by
  refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, ?_⟩
  · intro k
    simp only [norm_zero]
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast h))
  · intro k
    simp only [norm_zero]
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast h))
  · intro ℓ
    simp

end P06

/-- The split of `paper_weighted_prime_input`, Proposition 3.2 on page 9: it follows from the
five leaves of this file. The body uses no `sorry` of its own. -/
theorem paper_weighted_prime_input_split : Prop32 :=
  P06.prop32_of_inputs P06.leaf_P06_theorem65 P06.leaf_P06_semilinear_major
    P06.leaf_P06_semilinear_minor P06.leaf_P06_linear_major P06.leaf_P06_linear_minor

/-- Twin check: the split has the sealed type of `paper_weighted_prime_input` of
MainInputs.lean. -/
theorem paper_weighted_prime_input_P06 : type_of% @paper_weighted_prime_input :=
  paper_weighted_prime_input_split

end LeanLab.Teravainen2016

#print axioms LeanLab.Teravainen2016.P06.sieveH_at_72
#print axioms LeanLab.Teravainen2016.P06.hypSem_linear
#print axioms LeanLab.Teravainen2016.P06.hypLin_linear
#print axioms LeanLab.Teravainen2016.P06.lab_mass_le
#print axioms LeanLab.Teravainen2016.P06.win_good_le
#print axioms LeanLab.Teravainen2016.P06.singularS_lower_const
#print axioms LeanLab.Teravainen2016.P06.display71_paper_dyad_of_inputs
#print axioms LeanLab.Teravainen2016.P06.prop51_dyad_of_inputs
#print axioms LeanLab.Teravainen2016.P06.prop32_of_inputs
#print axioms LeanLab.Teravainen2016.P06.linSupport_one
#print axioms LeanLab.Teravainen2016.P06.convType_zero
#print axioms LeanLab.Teravainen2016.paper_weighted_prime_input_split
#print axioms LeanLab.Teravainen2016.paper_weighted_prime_input_P06
