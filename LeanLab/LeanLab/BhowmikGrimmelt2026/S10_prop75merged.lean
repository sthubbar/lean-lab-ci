/-
S10, burst-20261124, step prop75merged. P0029 Bhowmik and Grimmelt 2026, Section 7, proof of
Proposition 7.5, pages 27 and 28.

Target: the merged estimate, the mean square over `N ≤ X` of `I - N 𝔖(N) - 𝓜 - 𝒵`, with `I`
the smoothed major arc integral at `R = X ^ ϑ`, `η = R ^ (-1/4)`, `T_q = η X q / R`. This is the
hypothesis `hmerged` of `leaf_main_iff_zero_pair_S10` and the conclusion of
`merged_of_prop75_S10` on branch claude/BhowmikGrimmelt2026-prop75main.

The paper's route from `I` to `N 𝔖(N) + 𝓜 + 𝒵`, which we split into four leaves:
* `leaf_char_expansion_S10`, display 7.10 page 27: `I` against the character expansion
  `Σ A_q(N; χ₁, χ₂) Σ_q^φ(N; χ₁, χ₂)` of display 7.11.
* `leaf_inner_lemma74_S10`, display 7.13 page 28: the first use of Lemma 7.4, on the inner
  sum over `n₂`, turning the character expansion into `innerExpS10`.
* `leaf_outer_lemma74_S10`, the pole pole, pole zero and zero zero display page 28: the second
  use of Lemma 7.4, on the outer sum over `n₁`, turning `innerExpS10` into the pole pole sum
  plus `𝓜` of display 7.15 plus `𝒵` of display 7.16.
* `leaf_pole_pole_S10`, the term `N 𝔖(N)` of display 7.17 page 28 with display 7.20 page 29 at
  `ρ₁ = ρ₂ = 1`: the pole pole sum against `N 𝔖(N)`.

Each leaf is a mean square estimate with the right hand side shape of display 7.17. The paper
states 7.10 and the two uses of 7.12 as identities up to `O_A(N ^ (-A))`; the mean square form
is what the assembly needs, and it is implied by the pointwise forms. `merged_split_S10` is
the assembly, without sorry, from the four leaves.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.Statements
import LeanLab.BhowmikGrimmelt2026.Eq74
import LeanLab.BhowmikGrimmelt2026.Decomp107
import LeanLab.PNTPort.DirichletZF.U1482Jensen

namespace LeanLab.BhowmikGrimmelt2026

open Real Filter Topology MeasureTheory ArithmeticFunction

attribute [local instance] Classical.propDecidable

/-! ## Definitions, each the display it names -/

/-- `Σ_q^φ(N; χ₁, χ₂)`, display 7.11 page 27, at `T = T_q`:
`Σ_{n₁, n₂ ≥ 1} Λ(n₁) Λ(n₂) φ(n₁/N) φ(n₂/N) χ₁(n₁) χ₂(n₂) G_T(N - n₁ - n₂)`. The sum is
finite since `φ(n/N) = 0` for `n ≥ N`; `n = 0` has `Λ(0) = 0`. -/
noncomputable def SigPhiS10 (ϕ G : ℝ → ℝ) (N : ℕ) (T : ℝ) {r₁ r₂ : ℕ}
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂) : ℂ :=
  ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1),
    ((vonMangoldt n₁ * vonMangoldt n₂ * ϕ (n₁ / N) * ϕ (n₂ / N) *
      GT G T ((N : ℝ) - n₁ - n₂) : ℝ) : ℂ) * χ₁ n₁ * χ₂ n₂

/-- The right hand side of display 7.10 page 27: the sum over primitive `χ₁ mod r₁`,
`χ₂ mod r₂`, `r₁, r₂ ≤ R`, and `q ≤ R` of `A_q(N; χ₁, χ₂) Σ_q^φ(N; χ₁, χ₂)`; `Aq` vanishes
unless `[r₁, r₂] | q`. Indexed as in `EM`, with `r + 1` and `q + 1` for `r, q < ⌊R⌋`. -/
noncomputable def charExpS10 (ϕ G : ℝ → ℝ) (N : ℕ) (R : ℝ) (T : ℕ → ℝ) : ℂ :=
  ∑ r₁ ∈ Finset.range ⌊R⌋₊, ∑ r₂ ∈ Finset.range ⌊R⌋₊,
    ∑ χ₁ : DirichletCharacter ℂ (r₁ + 1), ∑ χ₂ : DirichletCharacter ℂ (r₂ + 1),
      if χ₁.IsPrimitive ∧ χ₂.IsPrimitive then
        ∑ q ∈ Finset.range ⌊R⌋₊, Aq χ₁ χ₂ N (q + 1) * SigPhiS10 ϕ G N (T (q + 1)) χ₁ χ₂
      else 0

/-- `Ψ_{n₁}(t) = φ(n₁/N) φ(t/N) G_T(N - n₁ - t)`, page 28, first line of Section 7.4. -/
noncomputable def PsiS10 (ϕ G : ℝ → ℝ) (N n₁ : ℕ) (T : ℝ) (t : ℝ) : ℝ :=
  ϕ (n₁ / N) * ϕ (t / N) * GT G T ((N : ℝ) - n₁ - t)

/-- The character expansion after the first use of Lemma 7.4, display 7.13 page 28: in each
`Σ_q^φ = Σ_{n₁} Λ(n₁) χ₁(n₁) Σ_{n₂} Λ(n₂) χ₂(n₂) Ψ_{n₁}(n₂)` the inner sum is replaced by
`1_{χ₂ = χ₀^{(1)}} ∫₀^∞ Ψ_{n₁} - Σ_{ρ₂} ∫₀^∞ Ψ_{n₁}(t) t^{ρ₂ - 1} dt`, zeros of `L(s, χ₂)`
with multiplicity, as in `Lemma74`. -/
noncomputable def innerExpS10 (ϕ G : ℝ → ℝ) (N : ℕ) (R : ℝ) (T : ℕ → ℝ) : ℂ :=
  ∑ r₁ ∈ Finset.range ⌊R⌋₊, ∑ r₂ ∈ Finset.range ⌊R⌋₊,
    ∑ χ₁ : DirichletCharacter ℂ (r₁ + 1), ∑ χ₂ : DirichletCharacter ℂ (r₂ + 1),
      if χ₁.IsPrimitive ∧ χ₂.IsPrimitive then
        ∑ q ∈ Finset.range ⌊R⌋₊, Aq χ₁ χ₂ N (q + 1) *
          ∑ n₁ ∈ Finset.range (N + 1), (vonMangoldt n₁ : ℂ) * χ₁ n₁ *
            ((if χ₂ = 1 then ∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n₁ (T (q + 1)) t : ℂ)
              else 0) -
             ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ₂ ρ = 0},
               (mult χ₂ ρ : ℂ) * mellinR (PsiS10 ϕ G N n₁ (T (q + 1))) ρ)
      else 0

/-- The pole pole sum, line (pole–pole) of the display on page 28 summed against `A_q`: only
`χ₁ = χ₂ = χ₀^{(1)}` contributes, giving `Σ_{q ≤ R} A_q(N; χ₀, χ₀) I_q^φ(N; 1, 1)`. -/
noncomputable def polePoleS10 (ϕ G : ℝ → ℝ) (N : ℕ) (R : ℝ) (T : ℕ → ℝ) : ℂ :=
  ∑ q ∈ Finset.range ⌊R⌋₊, Aq chi1 chi1 N (q + 1) * Iphi ϕ G N (T (q + 1)) 1 1


/-! ## Private helpers: unfolding the smoothed integral -/

/-- Orthogonality of the additive exponential over a full unit interval. -/
private lemma integral_ee_int_S10 (j : ℤ) :
    ∫ α in (0 : ℝ)..1, ee ((j : ℝ) * α) = if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · subst j
    simp [ee]
  · rw [if_neg hj]
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ)) ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hjc : (j : ℂ) ≠ 0 := by exact_mod_cast hj
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hjc
    have hrw : (fun α : ℝ => ee ((j : ℝ) * α)) =
        fun α : ℝ => Complex.exp ((2 * Real.pi * Complex.I * (j : ℂ)) * α) := by
      funext α
      unfold ee
      congr 1
      push_cast
      ring
    rw [hrw, integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hphase : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * j) = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * j = (j : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [hphase, sub_self, zero_div]

/-- `GThat` as a finite sum over the integer support of `GT`. -/
private lemma GThat_finite_S10 {G : ℝ → ℝ} (hsupp : Function.support G ⊆ Set.Icc (-2) 2)
    {T : ℝ} (hT : 0 < T) (β : ℝ) :
    GThat G T β = ∑ n ∈ Finset.Icc ⌈-2 * T⌉ ⌊2 * T⌋, (GT G T n : ℂ) * ee (β * n) := by
  unfold GThat
  apply tsum_eq_sum
  intro n hn
  simp [GT_int_eq_zero hsupp hT n hn]

/-- `Sphi` squared, expanded as a finite double exponential sum. -/
private lemma Sphi_sq_S10 (ϕ : ℝ → ℝ) (N : ℕ) (α : ℝ) :
    Sphi ϕ N α ^ 2 =
      ∑ n1 ∈ Finset.range (N + 1), ∑ n2 ∈ Finset.range (N + 1),
        (((vonMangoldt n1 * ϕ (n1 / N) : ℝ) : ℂ) *
            ((vonMangoldt n2 * ϕ (n2 / N) : ℝ) : ℂ)) *
          ee ((((n1 : ℤ) + (n2 : ℤ) : ℤ) : ℝ) * α) := by
  unfold Sphi
  rw [sq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n1 h1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n2 h2
  have h : ee (α * n1) * ee (α * n2) = ee ((((n1 : ℤ) + (n2 : ℤ) : ℤ) : ℝ) * α) := by
    rw [ee_mul]
    congr 1
    push_cast
    ring
  calc (((vonMangoldt n1 * ϕ (n1 / N) : ℝ) : ℂ) * ee (α * n1)) *
        (((vonMangoldt n2 * ϕ (n2 / N) : ℝ) : ℂ) * ee (α * n2))
      = (((vonMangoldt n1 * ϕ (n1 / N) : ℝ) : ℂ) *
          ((vonMangoldt n2 * ϕ (n2 / N) : ℝ) : ℂ)) * (ee (α * n1) * ee (α * n2)) := by ring
    _ = (((vonMangoldt n1 * ϕ (n1 / N) : ℝ) : ℂ) *
          ((vonMangoldt n2 * ϕ (n2 / N) : ℝ) : ℂ)) *
          ee ((((n1 : ℤ) + (n2 : ℤ) : ℤ) : ℝ) * α) := by rw [h]

/-- Pointwise expansion of the integrand into a finite exponential sum. -/
private lemma integrand_expand_S10 (ϕ G : ℝ → ℝ) (hG : IsMajorWeight G) (N : ℕ)
    (R : ℝ) (T : ℕ → ℝ) (hT : ∀ q ∈ Finset.Icc 1 ⌊R⌋₊, 0 < T q) (α : ℝ) :
    Sphi ϕ N α ^ 2 * bRhat G R T α * ee (-((N : ℝ) * α)) =
      ∑ n1 ∈ Finset.range (N + 1), ∑ n2 ∈ Finset.range (N + 1),
        ∑ q ∈ Finset.Icc 1 ⌊R⌋₊, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ∑ n ∈ Finset.Icc ⌈-2 * T q⌉ ⌊2 * T q⌋,
            (((vonMangoldt n1 * ϕ (n1 / N) : ℝ) : ℂ) *
              ((vonMangoldt n2 * ϕ (n2 / N) : ℝ) : ℂ) *
              (GT G (T q) n : ℂ) * ee (-((a : ℝ) * (n : ℝ) / q))) *
            ee ((((n : ℤ) + (n1 : ℤ) + (n2 : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) := by
  classical
  rw [Sphi_sq_S10 ϕ N α, bRhat_eq hG.supp hG.even R T hT α]
  have hB : (∑ q ∈ Finset.Icc 1 ⌊R⌋₊, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      GThat G (T q) (α - a / q)) =
      ∑ q ∈ Finset.Icc 1 ⌊R⌋₊, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ∑ n ∈ Finset.Icc ⌈-2 * T q⌉ ⌊2 * T q⌋, (GT G (T q) n : ℂ) * ee ((α - a / q) * n) := by
    apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_congr rfl
    intro a ha
    exact GThat_finite_S10 hG.supp (hT q hq) _
  rw [hB]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n1 h1
  apply Finset.sum_congr rfl
  intro n2 h2
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro n hn
  have key : ee ((((n1 : ℤ) + (n2 : ℤ) : ℤ) : ℝ) * α) *
        ee ((α - (a : ℝ) / (q : ℝ)) * (n : ℝ)) * ee (-((N : ℝ) * α))
      = ee ((((n : ℤ) + (n1 : ℤ) + (n2 : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) *
          ee (-((a : ℝ) * (n : ℝ) / (q : ℝ))) := by
    have harg : ((((n1 : ℤ) + (n2 : ℤ) : ℤ) : ℝ) * α + (α - (a : ℝ) / (q : ℝ)) * (n : ℝ) +
          -((N : ℝ) * α))
        = ((((n : ℤ) + (n1 : ℤ) + (n2 : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) +
            (-((a : ℝ) * (n : ℝ) / (q : ℝ))) := by
      push_cast
      ring
    calc ee ((((n1 : ℤ) + (n2 : ℤ) : ℤ) : ℝ) * α) *
          ee ((α - (a : ℝ) / (q : ℝ)) * (n : ℝ)) * ee (-((N : ℝ) * α))
        = ee ((((n1 : ℤ) + (n2 : ℤ) : ℤ) : ℝ) * α +
              (α - (a : ℝ) / (q : ℝ)) * (n : ℝ)) * ee (-((N : ℝ) * α)) := by
            rw [ee_mul]
      _ = ee ((((n1 : ℤ) + (n2 : ℤ) : ℤ) : ℝ) * α + (α - (a : ℝ) / (q : ℝ)) * (n : ℝ) +
              -((N : ℝ) * α)) := by
            rw [ee_mul]
      _ = ee (((((n : ℤ) + (n1 : ℤ) + (n2 : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) +
              (-((a : ℝ) * (n : ℝ) / (q : ℝ)))) := by rw [harg]
      _ = ee ((((n : ℤ) + (n1 : ℤ) + (n2 : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) *
          ee (-((a : ℝ) * (n : ℝ) / (q : ℝ))) := (ee_mul _ _).symm
  have hgrp : (((vonMangoldt n1 * ϕ (n1 / N) : ℝ) : ℂ) *
        ((vonMangoldt n2 * ϕ (n2 / N) : ℝ) : ℂ) * ee ((((n1 : ℤ) + (n2 : ℤ) : ℤ) : ℝ) * α)) *
        ((GT G (T q) n : ℂ) * ee ((α - (a : ℝ) / (q : ℝ)) * (n : ℝ))) * ee (-((N : ℝ) * α))
      = (((vonMangoldt n1 * ϕ (n1 / N) : ℝ) : ℂ) *
          ((vonMangoldt n2 * ϕ (n2 / N) : ℝ) : ℂ) * (GT G (T q) n : ℂ)) *
        (ee ((((n1 : ℤ) + (n2 : ℤ) : ℤ) : ℝ) * α) *
          ee ((α - (a : ℝ) / (q : ℝ)) * (n : ℝ)) * ee (-((N : ℝ) * α))) := by ring
  rw [hgrp, key]
  ring

/-- Integral of a finite exponential sum over the unit interval. -/
private lemma integral_finset_ee_S10 {ι : Type*} (S : Finset ι) (c : ι → ℂ) (j : ι → ℤ) :
    ∫ α in (0 : ℝ)..1, (∑ i ∈ S, c i * ee ((j i : ℝ) * α))
      = ∑ i ∈ S, if j i = 0 then c i else 0 := by
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_const_mul, integral_ee_int_S10]
    by_cases h : j i = 0 <;> simp [h]
  · intro i hi
    exact (continuous_const.mul (ee_contDiff.continuous.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 1

/-- The smoothed integral unfolded into a finite exponential sum. -/
private theorem integral_unfold_S10 (ϕ G : ℝ → ℝ) (hG : IsMajorWeight G) (N : ℕ)
    (R : ℝ) (T : ℕ → ℝ) (hT : ∀ q ∈ Finset.Icc 1 ⌊R⌋₊, 0 < T q) :
    ∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 * bRhat G R T α * ee (-((N : ℝ) * α)) =
      ∑ n1 ∈ Finset.range (N + 1), ∑ n2 ∈ Finset.range (N + 1),
        ∑ q ∈ Finset.Icc 1 ⌊R⌋₊, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ∑ n ∈ Finset.Icc ⌈-2 * T q⌉ ⌊2 * T q⌋,
            if (n : ℤ) + (n1 : ℤ) + (n2 : ℤ) = (N : ℤ) then
              (((vonMangoldt n1 * ϕ (n1 / N) : ℝ) : ℂ) *
                ((vonMangoldt n2 * ϕ (n2 / N) : ℝ) : ℂ) *
                (GT G (T q) n : ℂ) * ee (-((a : ℝ) * (n : ℝ) / q)))
            else 0 := by
  have hfun : (fun α : ℝ => Sphi ϕ N α ^ 2 * bRhat G R T α * ee (-((N : ℝ) * α)))
      = fun α : ℝ => ∑ n1 ∈ Finset.range (N + 1), ∑ n2 ∈ Finset.range (N + 1),
        ∑ q ∈ Finset.Icc 1 ⌊R⌋₊, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ∑ n ∈ Finset.Icc ⌈-2 * T q⌉ ⌊2 * T q⌋,
            (((vonMangoldt n1 * ϕ (n1 / N) : ℝ) : ℂ) *
              ((vonMangoldt n2 * ϕ (n2 / N) : ℝ) : ℂ) *
              (GT G (T q) n : ℂ) * ee (-((a : ℝ) * (n : ℝ) / q))) *
            ee ((((n : ℤ) + (n1 : ℤ) + (n2 : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) := by
    funext α
    exact integrand_expand_S10 ϕ G hG N R T hT α
  rw [hfun]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro n1 h1
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro n2 h2
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro q hq
        rw [intervalIntegral.integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro a ha
          rw [intervalIntegral.integral_finsetSum]
          · apply Finset.sum_congr rfl
            intro n hn
            rw [intervalIntegral.integral_const_mul, integral_ee_int_S10]
            by_cases hc : (n : ℤ) + (n1 : ℤ) + (n2 : ℤ) = (N : ℤ)
            · have hz : (n : ℤ) + (n1 : ℤ) + (n2 : ℤ) - (N : ℤ) = 0 := by omega
              rw [if_pos hz, if_pos hc]
              ring
            · have hz : (n : ℤ) + (n1 : ℤ) + (n2 : ℤ) - (N : ℤ) ≠ 0 := by omega
              rw [if_neg hz, if_neg hc]
              ring
          · intro n hn
            exact (continuous_const.mul (ee_contDiff.continuous.comp
              (continuous_const.mul continuous_id))).intervalIntegrable 0 1
        · intro a ha
          apply Continuous.intervalIntegrable
          apply continuous_finsetSum
          intro n hn
          exact continuous_const.mul (ee_contDiff.continuous.comp
            (continuous_const.mul continuous_id))
      · intro q hq
        apply Continuous.intervalIntegrable
        apply continuous_finsetSum
        intro a ha
        apply continuous_finsetSum
        intro n hn
        exact continuous_const.mul (ee_contDiff.continuous.comp
          (continuous_const.mul continuous_id))
    · intro n2 h2
      apply Continuous.intervalIntegrable
      apply continuous_finsetSum
      intro q hq
      apply continuous_finsetSum
      intro a ha
      apply continuous_finsetSum
      intro n hn
      exact continuous_const.mul (ee_contDiff.continuous.comp
        (continuous_const.mul continuous_id))
  · intro n1 h1
    apply Continuous.intervalIntegrable
    apply continuous_finsetSum
    intro n2 h2
    apply continuous_finsetSum
    intro q hq
    apply continuous_finsetSum
    intro a ha
    apply continuous_finsetSum
    intro n hn
    exact continuous_const.mul (ee_contDiff.continuous.comp
      (continuous_const.mul continuous_id))

/-- The same expansion with the integer sum over `n` eliminated in favour of `N - n₁ - n₂`. -/
private theorem integral_unfold_S10' (ϕ G : ℝ → ℝ) (hG : IsMajorWeight G) (N : ℕ)
    (R : ℝ) (T : ℕ → ℝ) (hT : ∀ q ∈ Finset.Icc 1 ⌊R⌋₊, 0 < T q) :
    ∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 * bRhat G R T α * ee (-((N : ℝ) * α)) =
      ∑ n1 ∈ Finset.range (N + 1), ∑ n2 ∈ Finset.range (N + 1),
        ∑ q ∈ Finset.Icc 1 ⌊R⌋₊, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          (((vonMangoldt n1 * ϕ (n1 / N) : ℝ) : ℂ) *
            ((vonMangoldt n2 * ϕ (n2 / N) : ℝ) : ℂ) *
            (GT G (T q) ((N : ℝ) - n1 - n2) : ℂ) * ee ((a : ℝ) * ((n1 : ℝ) + n2 - N) / q)) := by
  rw [integral_unfold_S10 ϕ G hG N R T hT]
  apply Finset.sum_congr rfl
  intro n1 h1
  apply Finset.sum_congr rfl
  intro n2 h2
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro a ha
  have hq0 : 0 < T q := hT q hq
  set n0 : ℤ := (N : ℤ) - (n1 : ℤ) - (n2 : ℤ) with hn0
  have hcond : ∀ n : ℤ, ((n : ℤ) + (n1 : ℤ) + (n2 : ℤ) = (N : ℤ)) ↔ n = n0 := by
    intro n
    rw [hn0]
    omega
  have hn0R : (n0 : ℝ) = (N : ℝ) - (n1 : ℝ) - (n2 : ℝ) := by
    rw [hn0]
    push_cast
    ring
  have hexp : -((a : ℝ) * (n0 : ℝ) / (q : ℝ)) =
      (a : ℝ) * ((n1 : ℝ) + (n2 : ℝ) - (N : ℝ)) / (q : ℝ) := by
    rw [hn0]
    push_cast
    ring
  by_cases hmem : n0 ∈ Finset.Icc ⌈-2 * T q⌉ ⌊2 * T q⌋
  · rw [Finset.sum_eq_single n0]
    · rw [if_pos ((hcond n0).mpr rfl), ← hn0R, ← hexp]
    · intro n hn hne
      rw [if_neg (fun h => hne ((hcond n).mp h))]
    · intro h
      exact absurd hmem h
  · have hzero : ∀ n ∈ Finset.Icc ⌈-2 * T q⌉ ⌊2 * T q⌋,
        (if (n : ℤ) + (n1 : ℤ) + (n2 : ℤ) = (N : ℤ) then
          (((vonMangoldt n1 * ϕ (n1 / N) : ℝ) : ℂ) *
            ((vonMangoldt n2 * ϕ (n2 / N) : ℝ) : ℂ) *
            (GT G (T q) n : ℂ) * ee (-((a : ℝ) * (n : ℝ) / q)))
        else 0) = 0 := by
      intro n hn
      rw [if_neg]
      intro h
      exact hmem (by rwa [← (hcond n).mp h])
    rw [Finset.sum_eq_zero hzero, ← hn0R]
    simp [GT_int_eq_zero hG.supp hq0 n0 hmem]

/-- The unfolded integral in terms of Ramanujan sums. -/
private theorem integral_unfold_ramanujan_S10 (ϕ G : ℝ → ℝ) (hG : IsMajorWeight G) (N : ℕ)
    (R : ℝ) (T : ℕ → ℝ) (hT : ∀ q ∈ Finset.Icc 1 ⌊R⌋₊, 0 < T q) :
    ∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 * bRhat G R T α * ee (-((N : ℝ) * α)) =
      ∑ n1 ∈ Finset.range (N + 1), ∑ n2 ∈ Finset.range (N + 1),
        ∑ q ∈ Finset.Icc 1 ⌊R⌋₊,
          (((vonMangoldt n1 * ϕ (n1 / N) : ℝ) : ℂ) *
            ((vonMangoldt n2 * ϕ (n2 / N) : ℝ) : ℂ) *
            (GT G (T q) ((N : ℝ) - n1 - n2) : ℂ) *
            ramanujan q ((n1 : ℤ) + (n2 : ℤ) - (N : ℤ))) := by
  rw [integral_unfold_S10' ϕ G hG N R T hT]
  apply Finset.sum_congr rfl
  intro n1 h1
  apply Finset.sum_congr rfl
  intro n2 h2
  apply Finset.sum_congr rfl
  intro q hq
  rw [ramanujan, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have harg : (a : ℝ) * ((n1 : ℝ) + (n2 : ℝ) - (N : ℝ)) / (q : ℝ) =
      (a : ℝ) * ((((n1 : ℤ) + (n2 : ℤ) - (N : ℤ) : ℤ) : ℝ)) / (q : ℝ) := by
    push_cast
    ring
  rw [harg]


/-! ## Private helpers added in pass 20261215: `PsiS10` regularity and support -/

private lemma phiS10_zero_of_le {ϕ : ℝ → ℝ} (hϕ : IsPhi ϕ) {x : ℝ}
    (hx : x ≤ 1 / 5 ∨ 4 / 5 ≤ x) : ϕ x = 0 := by
  refine image_eq_zero_of_notMem_tsupport ?_
  intro hmem
  have h := hϕ.supp hmem
  rw [Set.mem_Ioo] at h
  rcases hx with hx | hx <;> linarith [h.1, h.2]

private lemma phiS10_tsupport_min {ϕ : ℝ → ℝ} (hϕ : IsPhi ϕ) :
    ∃ m : ℝ, 1 / 5 < m ∧ ∀ x ∈ tsupport ϕ, m ≤ x := by
  have hne : (tsupport ϕ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hz : ∀ t : ℝ, ϕ t * ϕ (1 - t) = 0 := by
      intro t
      have h1 : ϕ t = 0 := image_eq_zero_of_notMem_tsupport (by rw [h]; simp)
      simp [h1]
    have h0 := hϕ.norm_one
    simp [hz] at h0
  obtain ⟨m, hm_mem, hmin⟩ :=
    hϕ.compact.exists_isMinOn hne (continuousOn_id)
  refine ⟨m, ?_, ?_⟩
  · have h := hϕ.supp hm_mem
    exact h.1
  · intro x hx
    exact hmin hx

private lemma PsiS10_smooth {ϕ G : ℝ → ℝ} (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (N n1 : ℕ) (T : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (PsiS10 ϕ G N n1 T) := by
  unfold PsiS10 GT
  have hlin : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => t / (N : ℝ)) :=
    contDiff_id.div_const _
  have hlin2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun t : ℝ => ((N : ℝ) - (n1 : ℝ) - t) / T) :=
    ((contDiff_const.sub contDiff_const).sub contDiff_id).div_const T
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => ϕ (t / (N : ℝ))) :=
    hϕ.smooth.comp hlin
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => G (((N : ℝ) - n1 - t) / T)) :=
    hG.smooth.comp hlin2
  have h3 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun t : ℝ => T⁻¹ * G (((N : ℝ) - n1 - t) / T)) :=
    contDiff_const.mul h2
  exact (contDiff_const.mul h1).mul h3

private lemma PsiS10_hasCompactSupport {ϕ G : ℝ → ℝ} (hϕ : IsPhi ϕ)
    {N : ℕ} (hN : 0 < N) (n1 : ℕ) (T : ℝ) :
    HasCompactSupport (PsiS10 ϕ G N n1 T) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  refine HasCompactSupport.intro
    (K := (fun x : ℝ => x * (N : ℝ)) '' tsupport ϕ)
    (hϕ.compact.image (by fun_prop)) ?_
  intro t ht
  unfold PsiS10
  have hphi : ϕ (t / (N : ℝ)) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    apply ht
    refine ⟨t / (N : ℝ), hmem, ?_⟩
    field_simp
  simp [hphi]

private lemma PsiS10_tsupport_subset_Ioi {ϕ G : ℝ → ℝ} (hϕ : IsPhi ϕ)
    {N : ℕ} (hN : 0 < N) (n1 : ℕ) (T : ℝ) :
    tsupport (PsiS10 ϕ G N n1 T) ⊆ Set.Ioi ((N : ℝ) / 5) := by
  obtain ⟨m, hm1, hmmin⟩ := phiS10_tsupport_min hϕ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hclosed : IsClosed {t : ℝ | t / (N : ℝ) ∈ tsupport ϕ} :=
    isClosed_tsupport ϕ |>.preimage (continuous_id.div_const _)
  have hsub : Function.support (PsiS10 ϕ G N n1 T) ⊆ {t : ℝ | t / (N : ℝ) ∈ tsupport ϕ} := by
    intro t ht
    unfold PsiS10 at ht
    have hφt : ϕ (t / (N : ℝ)) ≠ 0 := by
      intro hz
      simp [hz] at ht
    exact subset_tsupport ϕ (Function.mem_support.mpr hφt)
  have hts : tsupport (PsiS10 ϕ G N n1 T) ⊆ {t : ℝ | t / (N : ℝ) ∈ tsupport ϕ} :=
    closure_minimal hsub hclosed
  intro t ht
  have hmem := hts ht
  have hle := hmmin _ hmem
  have hmul : (N : ℝ) * m ≤ t := by
    have h2 : m * (N : ℝ) ≤ t := (le_div_iff₀ hNpos).mp hle
    linarith
  have hNm : (N : ℝ) / 5 < (N : ℝ) * m := by
    have := mul_lt_mul_of_pos_left hm1 hNpos
    simpa [div_eq_mul_inv, mul_comm] using this
  exact lt_of_lt_of_le hNm hmul


/-- The inner `n₂` sum of `SigPhiS10` is the full `ℕ`-tsum against `PsiS10`, since `φ(n₂/N)`
vanishes for `n₂ > N`. -/
private lemma inner_sum_S10 {ϕ G : ℝ → ℝ} (hϕ : IsPhi ϕ) (N : ℕ) (hN : 1 ≤ N)
    (n1 : ℕ) (T : ℝ) {r2 : ℕ} (χ2 : DirichletCharacter ℂ (r2 + 1)) :
    ∑ n2 ∈ Finset.range (N + 1),
        ((vonMangoldt n1 * vonMangoldt n2 * ϕ (n1 / N) * ϕ (n2 / N) *
          GT G T ((N : ℝ) - n1 - n2) : ℝ) : ℂ) * χ2 n2
      = (vonMangoldt n1 : ℂ) *
        ∑' n : ℕ, (vonMangoldt n : ℂ) * χ2 n * (PsiS10 ϕ G N n1 T n : ℂ) := by
  classical
  have hterm : (fun n : ℕ => (vonMangoldt n : ℂ) * χ2 n * (PsiS10 ϕ G N n1 T n : ℂ))
      = fun n : ℕ => ((vonMangoldt n : ℂ) * χ2 n * (PsiS10 ϕ G N n1 T n : ℂ)) := rfl
  rw [tsum_eq_sum (s := Finset.range (N + 1)) (f := fun n : ℕ =>
      (vonMangoldt n : ℂ) * χ2 n * (PsiS10 ϕ G N n1 T n : ℂ)) ?_]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n2 hn2
    unfold PsiS10
    push_cast
    ring
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hn4 : (4 : ℝ) / 5 ≤ (n : ℝ) / (N : ℝ) := by
      have hnge : (N : ℝ) + 1 ≤ (n : ℝ) := by
        have : N + 1 ≤ n := by omega
        exact_mod_cast this
      have hdiv : (1 : ℝ) ≤ (n : ℝ) / (N : ℝ) := by
        rw [le_div_iff₀ hNpos]
        nlinarith
      linarith
    have hphi : ϕ ((n : ℝ) / (N : ℝ)) = 0 := phiS10_zero_of_le hϕ (Or.inr hn4)
    simp [PsiS10, hphi]


/-! ## Private helpers added in pass 20261215: character orthogonality and Parseval -/

private lemma star_ee_S10 (x : ℝ) :
    starRingEnd ℂ (ee x) = ee (-x) := by
  unfold ee
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

private lemma char_orthog_all_S10 {q : ℕ} [NeZero q] (a b : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, starRingEnd ℂ (χ a) * χ b =
      if a = b ∧ IsUnit a then (Nat.totient q : ℂ) else 0 := by
  classical
  by_cases ha : IsUnit a
  · by_cases hb : IsUnit b
    · have hc (χ : DirichletCharacter ℂ q) : starRingEnd ℂ (χ a) = χ a⁻¹ := by
        have hna : χ a ≠ 0 := MulChar.apply_ne_zero_iff.mpr ha
        have hmul : χ a * χ a⁻¹ = 1 := by
          rw [← map_mul, ZMod.mul_inv_of_unit a ha, map_one]
        have hi : χ a⁻¹ = (χ a)⁻¹ := by
          apply mul_left_cancel₀ hna
          rw [hmul, mul_inv_cancel₀ hna]
        rw [hi]
        change star (χ a) = (χ a)⁻¹
        rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
      simp_rw [hc]
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b]
      by_cases hab : a = b
      · rw [if_pos hab, if_pos ⟨hab, ha⟩]
      · rw [if_neg hab, if_neg (fun h => hab h.1)]
    · have hzero : ∀ χ : DirichletCharacter ℂ q, starRingEnd ℂ (χ a) * χ b = 0 := by
        intro χ
        rw [MulChar.map_nonunit _ hb, mul_zero]
      rw [Finset.sum_eq_zero (fun χ _ => hzero χ)]
      have hnot : ¬(a = b ∧ IsUnit a) := fun h => hb (h.1 ▸ ha)
      rw [if_neg hnot]
  · have hzero : ∀ χ : DirichletCharacter ℂ q, starRingEnd ℂ (χ a) * χ b = 0 := by
      intro χ
      have h0 : χ a = 0 := MulChar.map_nonunit χ ha
      simp [h0]
    rw [Finset.sum_eq_zero (fun χ _ => hzero χ)]
    have hnot : ¬(a = b ∧ IsUnit a) := fun h => ha h.2
    rw [if_neg hnot]

private lemma unit_filter_card_S10 (q : ℕ) [NeZero q] :
    (Finset.univ.filter (fun a : ZMod q => IsUnit a)).card = Nat.totient q := by
  classical
  have hA : Finset.univ.image (fun u : (ZMod q)ˣ => (u : ZMod q)) =
      Finset.univ.filter (fun a : ZMod q => IsUnit a) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ u.isUnit, fun ha => ⟨ha.unit, ha.unit_spec⟩⟩
  rw [← hA, Finset.card_image_of_injective _ Units.val_injective, Finset.card_univ]
  exact ZMod.card_units_eq_totient q

private lemma sum_norm_sq_tauConj_S10 (q : ℕ) [NeZero q] :
    ∑ χ : DirichletCharacter ℂ q, ‖tauConj χ‖ ^ 2 = (Nat.totient q : ℝ) ^ 2 := by
  classical
  have hstar (χ : DirichletCharacter ℂ q) :
      starRingEnd ℂ (tauConj χ) =
        ∑ m : ZMod q, χ m * ee (-((m.val : ℝ) / (q : ℝ))) := by
    unfold tauConj
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [map_mul]
    have hss : starRingEnd ℂ (starRingEnd ℂ (χ m)) = χ m := by
      change star (star (χ m)) = χ m
      rw [star_star]
    rw [hss, star_ee_S10]
  have hcomplex : ∑ χ : DirichletCharacter ℂ q,
      tauConj χ * starRingEnd ℂ (tauConj χ) = (Nat.totient q : ℂ) ^ 2 := by
    calc ∑ χ : DirichletCharacter ℂ q, tauConj χ * starRingEnd ℂ (tauConj χ)
        = ∑ χ : DirichletCharacter ℂ q,
            (∑ a : ZMod q, starRingEnd ℂ (χ a) * ee ((a.val : ℝ) / (q : ℝ))) *
            (∑ b : ZMod q, χ b * ee (-((b.val : ℝ) / (q : ℝ)))) := by
          apply Finset.sum_congr rfl
          intro χ hχ
          rw [hstar χ]
          rfl
      _ = ∑ χ : DirichletCharacter ℂ q, ∑ a : ZMod q, ∑ b : ZMod q,
            (starRingEnd ℂ (χ a) * ee ((a.val : ℝ) / (q : ℝ))) *
              (χ b * ee (-((b.val : ℝ) / (q : ℝ)))) := by
          apply Finset.sum_congr rfl
          intro χ hχ
          rw [Fintype.sum_mul_sum]
      _ = ∑ a : ZMod q, ∑ b : ZMod q, ∑ χ : DirichletCharacter ℂ q,
            (starRingEnd ℂ (χ a) * ee ((a.val : ℝ) / (q : ℝ))) *
              (χ b * ee (-((b.val : ℝ) / (q : ℝ)))) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.sum_comm]
      _ = ∑ a : ZMod q, ∑ b : ZMod q,
            (ee ((a.val : ℝ) / (q : ℝ)) * ee (-((b.val : ℝ) / (q : ℝ)))) *
              (∑ χ : DirichletCharacter ℂ q, starRingEnd ℂ (χ a) * χ b) := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro χ hχ
          ring
      _ = ∑ a : ZMod q, ∑ b : ZMod q,
            (ee ((a.val : ℝ) / (q : ℝ)) * ee (-((b.val : ℝ) / (q : ℝ)))) *
              (if a = b ∧ IsUnit a then (Nat.totient q : ℂ) else 0) := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          rw [char_orthog_all_S10 a b]
      _ = ∑ a : ZMod q, if IsUnit a then (Nat.totient q : ℂ) else 0 := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.sum_eq_single a]
          · by_cases haU : IsUnit a
            · simp only [true_and, haU, if_true]
              rw [ee_mul]
              have hz : (a.val : ℝ) / (q : ℝ) + -((a.val : ℝ) / (q : ℝ)) = 0 := by ring
              rw [hz]
              simp [ee]
            · simp [haU]
          · intro b hb hne
            have hnot : ¬(a = b ∧ IsUnit a) := fun h => hne h.1.symm
            simp [hnot]
          · intro h
            simp at h
      _ = (Nat.totient q : ℂ) ^ 2 := by
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul, unit_filter_card_S10]
          push_cast
          ring
  have hcast : ((∑ χ : DirichletCharacter ℂ q, ‖tauConj χ‖ ^ 2 : ℝ) : ℂ) =
      ∑ χ : DirichletCharacter ℂ q, tauConj χ * starRingEnd ℂ (tauConj χ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro χ hχ
    rw [Complex.ofReal_pow]
    exact (Complex.mul_conj' (tauConj χ)).symm
  rw [hcomplex] at hcast
  have hcast' : ((∑ χ : DirichletCharacter ℂ q, ‖tauConj χ‖ ^ 2 : ℝ) : ℂ) =
      (((Nat.totient q : ℝ) ^ 2 : ℝ) : ℂ) := by
    simpa using hcast
  exact Complex.ofReal_injective hcast'

private lemma sum_norm_sq_cChi_S10 (q : ℕ) [NeZero q] (N : ℤ) :
    ∑ χ : DirichletCharacter ℂ q, ‖cChi χ N‖ ^ 2 = (Nat.totient q : ℝ) ^ 2 := by
  classical
  have hstar (χ : DirichletCharacter ℂ q) :
      starRingEnd ℂ (cChi χ N) =
        ∑ m : ZMod q, starRingEnd ℂ (χ m) * ee (-((m.val : ℝ) * N / (q : ℝ))) := by
    unfold cChi
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [map_mul, star_ee_S10]
  have hcomplex : ∑ χ : DirichletCharacter ℂ q,
      cChi χ N * starRingEnd ℂ (cChi χ N) = (Nat.totient q : ℂ) ^ 2 := by
    calc ∑ χ : DirichletCharacter ℂ q, cChi χ N * starRingEnd ℂ (cChi χ N)
        = ∑ χ : DirichletCharacter ℂ q,
            (∑ a : ZMod q, χ a * ee ((a.val : ℝ) * N / (q : ℝ))) *
            (∑ b : ZMod q, starRingEnd ℂ (χ b) * ee (-((b.val : ℝ) * N / (q : ℝ)))) := by
          apply Finset.sum_congr rfl
          intro χ hχ
          rw [hstar χ]
          rfl
      _ = ∑ χ : DirichletCharacter ℂ q, ∑ a : ZMod q, ∑ b : ZMod q,
            (χ a * ee ((a.val : ℝ) * N / (q : ℝ))) *
              (starRingEnd ℂ (χ b) * ee (-((b.val : ℝ) * N / (q : ℝ)))) := by
          apply Finset.sum_congr rfl
          intro χ hχ
          rw [Fintype.sum_mul_sum]
      _ = ∑ a : ZMod q, ∑ b : ZMod q, ∑ χ : DirichletCharacter ℂ q,
            (χ a * ee ((a.val : ℝ) * N / (q : ℝ))) *
              (starRingEnd ℂ (χ b) * ee (-((b.val : ℝ) * N / (q : ℝ)))) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.sum_comm]
      _ = ∑ a : ZMod q, ∑ b : ZMod q,
            (ee ((a.val : ℝ) * N / (q : ℝ)) * ee (-((b.val : ℝ) * N / (q : ℝ)))) *
              (∑ χ : DirichletCharacter ℂ q, χ a * starRingEnd ℂ (χ b)) := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro χ hχ
          ring
      _ = ∑ a : ZMod q, ∑ b : ZMod q,
            (ee ((a.val : ℝ) * N / (q : ℝ)) * ee (-((b.val : ℝ) * N / (q : ℝ)))) *
              (if b = a ∧ IsUnit b then (Nat.totient q : ℂ) else 0) := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          rw [show (∑ χ : DirichletCharacter ℂ q, χ a * starRingEnd ℂ (χ b)) =
              ∑ χ : DirichletCharacter ℂ q, starRingEnd ℂ (χ b) * χ a from
              Finset.sum_congr rfl (fun χ _ => mul_comm _ _)]
          rw [char_orthog_all_S10 b a]
      _ = ∑ a : ZMod q, if IsUnit a then (Nat.totient q : ℂ) else 0 := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.sum_eq_single a]
          · by_cases haU : IsUnit a
            · simp only [true_and, haU, if_true]
              rw [ee_mul]
              have hz : (a.val : ℝ) * N / (q : ℝ) + -((a.val : ℝ) * N / (q : ℝ)) = 0 := by ring
              rw [hz]
              simp [ee]
            · simp [haU]
          · intro b hb hne
            have hnot : ¬(b = a ∧ IsUnit b) := fun h => hne h.1
            simp [hnot]
          · intro h
            simp at h
      _ = (Nat.totient q : ℂ) ^ 2 := by
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul, unit_filter_card_S10]
          push_cast
          ring
  have hcast : ((∑ χ : DirichletCharacter ℂ q, ‖cChi χ N‖ ^ 2 : ℝ) : ℂ) =
      ∑ χ : DirichletCharacter ℂ q, cChi χ N * starRingEnd ℂ (cChi χ N) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro χ hχ
    rw [Complex.ofReal_pow]
    exact (Complex.mul_conj' (cChi χ N)).symm
  rw [hcomplex] at hcast
  have hcast' : ((∑ χ : DirichletCharacter ℂ q, ‖cChi χ N‖ ^ 2 : ℝ) : ℂ) =
      (((Nat.totient q : ℝ) ^ 2 : ℝ) : ℂ) := by
    simpa using hcast
  exact Complex.ofReal_injective hcast'


/-! ## Private helpers added in pass 20261215: uniform derivative bounds for `PsiS10` -/

private lemma iteratedDeriv_bound_of_compact_support (f : ℝ → ℝ)
    (hf : HasCompactSupport f)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ∃ B : ℕ → ℝ, ∀ k x, 0 ≤ B k ∧ |iteratedDeriv k f x| ≤ B k := by
  have h : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv k f x| ≤ C := by
    intro k
    obtain ⟨C, hC0, hC⟩ := hf.exists_bound_iteratedFDeriv hs k
    refine ⟨C, hC0, fun x => ?_⟩
    have hx := hC k le_rfl x
    have heq : ‖iteratedFDeriv ℝ k f x‖ = ‖iteratedDeriv k f x‖ :=
      norm_iteratedFDeriv_eq_norm_iteratedDeriv
    rw [heq, Real.norm_eq_abs] at hx
    exact hx
  choose B hB using h
  exact ⟨B, fun k x => ⟨(hB k).1, (hB k).2 x⟩⟩

private lemma G_hasCompactSupport_S10 {G : ℝ → ℝ} (hG : IsMajorWeight G) :
    HasCompactSupport G := by
  refine HasCompactSupport.intro' (K := Set.Icc (-2 : ℝ) 2) isCompact_Icc isClosed_Icc ?_
  intro x hx
  by_contra h
  exact hx (hG.supp (Function.mem_support.mpr h))

private lemma PsiS10_deriv_bound (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G) :
    ∃ M : ℕ → ℝ, ∀ k (N n1 : ℕ) (T x : ℝ), 1 ≤ N → 1 ≤ T →
      |iteratedDeriv k (PsiS10 ϕ G N n1 T) x| ≤ M k := by
  obtain ⟨Bϕ, hBϕ⟩ := iteratedDeriv_bound_of_compact_support ϕ hϕ.compact hϕ.smooth
  obtain ⟨BG, hBG⟩ := iteratedDeriv_bound_of_compact_support G
    (G_hasCompactSupport_S10 hG) hG.smooth
  have hphi_div : ∀ (N : ℕ), 1 ≤ N → ∀ (k : ℕ) (x : ℝ),
      |iteratedDeriv k (fun t : ℝ => ϕ (t / (N : ℝ))) x| ≤ Bϕ k := by
    intro N hN k x
    have hNne : (N : ℝ) ≠ 0 := by positivity
    have hfun : (fun t : ℝ => ϕ (t / (N : ℝ))) =
        fun t : ℝ => ϕ ((N : ℝ)⁻¹ * t) := by
      funext t
      rw [div_eq_inv_mul]
    rw [hfun, iteratedDeriv_comp_const_mul (hϕ.smooth.of_le (by simp))]
    have hc : |((N : ℝ)⁻¹) ^ k| ≤ 1 := by
      rw [abs_pow, abs_inv, abs_of_nonneg (by positivity)]
      refine pow_le_one₀ (by positivity) ?_
      rw [inv_le_one₀ (by positivity)]
      exact_mod_cast hN
    calc |((N : ℝ)⁻¹) ^ k * iteratedDeriv k ϕ ((N : ℝ)⁻¹ * x)|
        = |((N : ℝ)⁻¹) ^ k| * |iteratedDeriv k ϕ ((N : ℝ)⁻¹ * x)| := abs_mul _ _
      _ ≤ 1 * Bϕ k := mul_le_mul hc (hBϕ k _).2 (abs_nonneg _) zero_le_one
      _ = Bϕ k := one_mul _
  have hG_div : ∀ (T : ℝ), 1 ≤ T → ∀ (k : ℕ) (x : ℝ),
      |iteratedDeriv k (fun t : ℝ => G (t / T)) x| ≤ BG k := by
    intro T hT k x
    have hfun : (fun t : ℝ => G (t / T)) =
        fun t : ℝ => G (T⁻¹ * t) := by
      funext t
      rw [div_eq_inv_mul]
    rw [hfun, iteratedDeriv_comp_const_mul (hG.smooth.of_le (by simp))]
    have hc : |(T⁻¹) ^ k| ≤ 1 := by
      rw [abs_pow, abs_inv, abs_of_nonneg (by positivity)]
      refine pow_le_one₀ (by positivity) ?_
      rw [inv_le_one₀ (by positivity)]
      exact hT
    calc |(T⁻¹) ^ k * iteratedDeriv k G (T⁻¹ * x)|
        = |(T⁻¹) ^ k| * |iteratedDeriv k G (T⁻¹ * x)| := abs_mul _ _
      _ ≤ 1 * BG k := mul_le_mul hc (hBG k _).2 (abs_nonneg _) zero_le_one
      _ = BG k := one_mul _
  have hG_shift : ∀ (a T : ℝ), 1 ≤ T → ∀ (k : ℕ) (x : ℝ),
      |iteratedDeriv k (fun t : ℝ => G ((a - t) / T)) x| ≤ BG k := by
    intro a T hT k x
    have hfun : (fun t : ℝ => G ((a - t) / T)) =
        fun t : ℝ => (fun u : ℝ => G (u / T)) (a - t) := rfl
    rw [hfun]
    rw [iteratedDeriv_comp_const_sub (n := k) (f := fun u : ℝ => G (u / T)) (s := a)]
    simp only [smul_eq_mul]
    have hc : |(-1 : ℝ) ^ k| = 1 := by
      rw [abs_pow, abs_neg, abs_one, one_pow]
    rw [abs_mul, hc, one_mul]
    exact hG_div T hT k (a - x)
  refine ⟨fun k => ∑ i ∈ Finset.range (k + 1),
      (Nat.choose k i : ℝ) * (Bϕ 0 * Bϕ i) * BG (k - i), fun k N n1 T x hN hT => ?_⟩
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  set f : ℝ → ℝ := fun t => ϕ ((n1 : ℝ) / (N : ℝ)) * ϕ (t / (N : ℝ)) with hfdef
  set g : ℝ → ℝ := fun t => T⁻¹ * G (((N : ℝ) - n1 - t) / T) with hgdef
  have hPsi : PsiS10 ϕ G N n1 T = fun t => f t * g t := by
    funext t
    simp only [PsiS10, GT, hfdef, hgdef]
  have hf_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := by
    apply contDiff_const.mul
    have hlin : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => t / (N : ℝ)) :=
      contDiff_id.div_const _
    exact hϕ.smooth.comp hlin
  have hg_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := by
    apply contDiff_const.mul
    have hlin : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun t : ℝ => ((N : ℝ) - n1 - t) / T) :=
      ((contDiff_const.sub contDiff_const).sub contDiff_id).div_const T
    exact hG.smooth.comp hlin
  have hf_bound : ∀ i (y : ℝ), |iteratedDeriv i f y| ≤ Bϕ 0 * Bϕ i := by
    intro i y
    have hconst : f = fun t => ϕ ((n1 : ℝ) / (N : ℝ)) *
        (fun s : ℝ => ϕ (s / (N : ℝ))) t := rfl
    rw [hconst, iteratedDeriv_const_mul_field]
    rw [abs_mul]
    have hc0 : |ϕ ((n1 : ℝ) / (N : ℝ))| ≤ Bϕ 0 := by
      simpa using (hBϕ 0 ((n1 : ℝ) / (N : ℝ))).2
    exact mul_le_mul hc0 (hphi_div N hN i y) (abs_nonneg _) (hBϕ 0 0).1
  have hg_bound : ∀ i (y : ℝ), |iteratedDeriv i g y| ≤ BG i := by
    intro i y
    have hconst : g = fun t => T⁻¹ * (fun s : ℝ => G (((N : ℝ) - n1 - s) / T)) t := rfl
    rw [hconst, iteratedDeriv_const_mul_field, abs_mul]
    have habsT : |T⁻¹| ≤ 1 := by
      rw [abs_inv, abs_of_nonneg (by positivity), inv_le_one₀ (by positivity)]
      exact hT
    calc |T⁻¹| * |iteratedDeriv i (fun s : ℝ => G (((N : ℝ) - n1 - s) / T)) y|
        ≤ 1 * BG i := by
          apply mul_le_mul habsT (hG_shift ((N : ℝ) - n1) T hT i y) (abs_nonneg _) zero_le_one
      _ = BG i := one_mul _
  rw [hPsi]
  have hmul := iteratedDeriv_mul (n := k) (x := x) (f := f) (g := g)
    (hf_smooth.of_le (by simp)).contDiffAt (hg_smooth.of_le (by simp)).contDiffAt
  rw [show (fun t : ℝ => f t * g t) = f * g from rfl, hmul]
  calc |∑ i ∈ Finset.range (k + 1),
        (Nat.choose k i : ℝ) * iteratedDeriv i f x * iteratedDeriv (k - i) g x|
      ≤ ∑ i ∈ Finset.range (k + 1),
          |(Nat.choose k i : ℝ) * iteratedDeriv i f x * iteratedDeriv (k - i) g x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (k + 1),
          (Nat.choose k i : ℝ) * (Bϕ 0 * Bϕ i) * BG (k - i) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_mul]
        have hc : 0 ≤ (Nat.choose k i : ℝ) := by positivity
        have hfi := hf_bound i x
        have hgi := hg_bound (k - i) x
        calc |(Nat.choose k i : ℝ)| * |iteratedDeriv i f x| * |iteratedDeriv (k - i) g x|
            ≤ (Nat.choose k i : ℝ) * (Bϕ 0 * Bϕ i) * BG (k - i) := by
              have h1 : 0 ≤ Bϕ 0 * Bϕ i := mul_nonneg (hBϕ 0 x).1 (hBϕ i x).1
              have h2 : 0 ≤ |iteratedDeriv (k - i) g x| := abs_nonneg _
              have h3 : 0 ≤ BG (k - i) := (hBG (k - i) x).1
              calc |(Nat.choose k i : ℝ)| * |iteratedDeriv i f x| *
                    |iteratedDeriv (k - i) g x|
                  = (Nat.choose k i : ℝ) * |iteratedDeriv i f x| *
                    |iteratedDeriv (k - i) g x| := by
                      rw [abs_of_nonneg hc]
                _ ≤ (Nat.choose k i : ℝ) * (Bϕ 0 * Bϕ i) * |iteratedDeriv (k - i) g x| := by
                      apply mul_le_mul_of_nonneg_right _ h2
                      exact mul_le_mul_of_nonneg_left hfi hc
                _ ≤ (Nat.choose k i : ℝ) * (Bϕ 0 * Bϕ i) * BG (k - i) := by
                      apply mul_le_mul_of_nonneg_left hgi
                      exact mul_nonneg hc h1


/-! ## Private helpers added in pass 20261215: pointwise Lemma 7.4 error for `PsiS10` -/

private lemma inner_lemma74_error_S10 (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 5 ≤ N → ∀ (n1 : ℕ) (T : ℝ), 1 ≤ T →
      ∀ {r : ℕ} [NeZero r] (χ2 : DirichletCharacter ℂ r), χ2.IsPrimitive →
        ‖(∑' n : ℕ, (vonMangoldt n : ℂ) * χ2 n * (PsiS10 ϕ G N n1 T n : ℂ)) -
            (if χ2 = 1 then ∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n1 T t : ℂ) else 0) +
            (∑' ρ2 : {ρ : ℂ // DirichletCharacter.LFunction χ2 ρ = 0},
              (mult χ2 ρ2 : ℂ) * mellinR (PsiS10 ϕ G N n1 T) ρ2)‖ ≤
          C * (((N : ℝ) / 5) ^ (-A)) := by
  obtain ⟨M, hM⟩ := PsiS10_deriv_bound ϕ G hϕ hG
  obtain ⟨C, hC⟩ := lemma74 A hA M
  refine ⟨max C 0, le_max_right _ _, fun N hN n1 T hT r hr χ2 hprim => ?_⟩
  have hNpos : 0 < N := by omega
  have h5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hS : 1 ≤ (N : ℝ) / 5 := by linarith
  have hcont : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (PsiS10 ϕ G N n1 T) :=
    PsiS10_smooth hϕ hG N n1 T
  have hcomp : HasCompactSupport (PsiS10 ϕ G N n1 T) :=
    PsiS10_hasCompactSupport hϕ hNpos n1 T
  have hts : tsupport (PsiS10 ϕ G N n1 T) ⊆ Set.Ioi ((N : ℝ) / 5) :=
    PsiS10_tsupport_subset_Ioi hϕ hNpos n1 T
  have hbound : ∀ k x, |iteratedDeriv k (PsiS10 ϕ G N n1 T) x| ≤ M k := by
    intro k x
    exact hM k N n1 T x (by omega) hT
  have h := hC r χ2 hprim ((N : ℝ) / 5) (PsiS10 ϕ G N n1 T) hS hcont hcomp hts hbound
  have hC0 : 0 ≤ (N : ℝ) / 5 := by positivity
  have hp : 0 ≤ ((N : ℝ) / 5) ^ (-A) := Real.rpow_nonneg hC0 _
  calc ‖(∑' n : ℕ, (vonMangoldt n : ℂ) * χ2 n * (PsiS10 ϕ G N n1 T n : ℂ)) -
            (if χ2 = 1 then ∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n1 T t : ℂ) else 0) +
            (∑' ρ2 : {ρ : ℂ // DirichletCharacter.LFunction χ2 ρ = 0},
              (mult χ2 ρ2 : ℂ) * mellinR (PsiS10 ϕ G N n1 T) ρ2)‖
      ≤ C * ((N : ℝ) / 5) ^ (-A) := h
    _ ≤ max C 0 * ((N : ℝ) / 5) ^ (-A) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hp


/-! ## Private helpers added in pass 20261215: expansion of `charExpS10 - innerExpS10` -/

private lemma charExp_sub_inner_S10 (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (N : ℕ) (hN : 1 ≤ N)
    (R : ℝ) (T : ℕ → ℝ) :
    charExpS10 ϕ G N R T - innerExpS10 ϕ G N R T =
      ∑ r1 ∈ Finset.range ⌊R⌋₊, ∑ r2 ∈ Finset.range ⌊R⌋₊,
        ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
          if χ1.IsPrimitive ∧ χ2.IsPrimitive then
            ∑ q ∈ Finset.range ⌊R⌋₊, Aq χ1 χ2 (N : ℤ) (q + 1) *
              ∑ n1 ∈ Finset.range (N + 1), (vonMangoldt n1 : ℂ) * χ1 n1 *
                ((∑' n : ℕ, (vonMangoldt n : ℂ) * χ2 n *
                    (PsiS10 ϕ G N n1 (T (q + 1)) n : ℂ)) -
                  (if χ2 = 1 then
                    ∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n1 (T (q + 1)) t : ℂ)
                   else 0) +
                  (∑' ρ2 : {ρ : ℂ // DirichletCharacter.LFunction χ2 ρ = 0},
                    (mult χ2 ρ2 : ℂ) * mellinR (PsiS10 ϕ G N n1 (T (q + 1))) ρ2))
          else 0 := by
  classical
  unfold charExpS10 innerExpS10
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r1 hr1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r2 hr2
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro χ1 hχ1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro χ2 hχ2
  by_cases hprim : χ1.IsPrimitive ∧ χ2.IsPrimitive
  · simp only [hprim, and_self, ite_true]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    rw [← mul_sub]
    congr 1
    have hB : (∑ n1 ∈ Finset.range (N + 1), ∑ n2 ∈ Finset.range (N + 1),
          ((vonMangoldt n1 * vonMangoldt n2 * ϕ (n1 / N) * ϕ (n2 / N) *
            GT G (T (q + 1)) ((N : ℝ) - n1 - n2) : ℝ) : ℂ) * χ1 n1 * χ2 n2)
        = ∑ n1 ∈ Finset.range (N + 1), (vonMangoldt n1 : ℂ) * χ1 n1 *
            (∑' n : ℕ, (vonMangoldt n : ℂ) * χ2 n *
              (PsiS10 ϕ G N n1 (T (q + 1)) n : ℂ)) := by
      apply Finset.sum_congr rfl
      intro n1 hn1
      calc ∑ n2 ∈ Finset.range (N + 1),
            ((vonMangoldt n1 * vonMangoldt n2 * ϕ (n1 / N) * ϕ (n2 / N) *
              GT G (T (q + 1)) ((N : ℝ) - n1 - n2) : ℝ) : ℂ) * χ1 n1 * χ2 n2
          = ∑ n2 ∈ Finset.range (N + 1), χ1 n1 *
              (((vonMangoldt n1 * vonMangoldt n2 * ϕ (n1 / N) * ϕ (n2 / N) *
                GT G (T (q + 1)) ((N : ℝ) - n1 - n2) : ℝ) : ℂ) * χ2 n2) := by
            apply Finset.sum_congr rfl
            intro n2 hn2
            ring
        _ = χ1 n1 * ∑ n2 ∈ Finset.range (N + 1),
              (((vonMangoldt n1 * vonMangoldt n2 * ϕ (n1 / N) * ϕ (n2 / N) *
                GT G (T (q + 1)) ((N : ℝ) - n1 - n2) : ℝ) : ℂ) * χ2 n2) := by
            rw [Finset.mul_sum]
        _ = χ1 n1 * ((vonMangoldt n1 : ℂ) *
              ∑' n : ℕ, (vonMangoldt n : ℂ) * χ2 n *
                (PsiS10 ϕ G N n1 (T (q + 1)) n : ℂ)) := by
            rw [inner_sum_S10 hϕ N hN n1 (T (q + 1)) χ2]
        _ = (vonMangoldt n1 : ℂ) * χ1 n1 *
              ∑' n : ℕ, (vonMangoldt n : ℂ) * χ2 n *
                (PsiS10 ϕ G N n1 (T (q + 1)) n : ℂ) := by ring
    rw [SigPhiS10, hB, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n1 hn1
    ring
  · simp only [hprim, if_false, sub_zero]


/-! ## Private helpers added in pass 20261215: the degenerate small-`N` terms `N ≤ 2` -/

private lemma phi_mul_vonMangoldt_eq_zero_of_le_two {ϕ : ℝ → ℝ} (hϕ : IsPhi ϕ)
    {N n : ℕ} (hN : N ≤ 2) (hn : n ∈ Finset.range (N + 1)) :
    (vonMangoldt n * ϕ ((n : ℝ) / (N : ℝ))) = 0 := by
  rw [Finset.mem_range] at hn
  have hn2 : n ≤ 2 := by omega
  interval_cases n
  · simp
  · simp [ArithmeticFunction.vonMangoldt_apply_one]
  · have hN2 : N = 2 := by omega
    subst N
    have hphi1 : ϕ (1 : ℝ) = 0 :=
      phiS10_zero_of_le hϕ (x := (1 : ℝ)) (Or.inr (by norm_num))
    have harg : (((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 := by norm_num
    rw [harg, hphi1, mul_zero]

private lemma charExpS10_eq_zero_of_le_two (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ)
    (N : ℕ) (hN : N ≤ 2) (R : ℝ) (T : ℕ → ℝ) :
    charExpS10 ϕ G N R T = 0 := by
  classical
  unfold charExpS10
  apply Finset.sum_eq_zero
  intro r1 hr1
  apply Finset.sum_eq_zero
  intro r2 hr2
  apply Finset.sum_eq_zero
  intro χ1 hχ1
  apply Finset.sum_eq_zero
  intro χ2 hχ2
  split_ifs with hprim
  · apply Finset.sum_eq_zero
    intro q hq
    rw [SigPhiS10]
    have hs : (∑ n1 ∈ Finset.range (N + 1), ∑ n2 ∈ Finset.range (N + 1),
        ((vonMangoldt n1 * vonMangoldt n2 * ϕ ((n1 : ℝ) / (N : ℝ)) *
          ϕ ((n2 : ℝ) / (N : ℝ)) * GT G (T (q + 1)) ((N : ℝ) - n1 - n2) : ℝ) : ℂ) *
            χ1 n1 * χ2 n2) = 0 := by
      apply Finset.sum_eq_zero
      intro n1 hn1
      have h1 : (vonMangoldt n1 * ϕ ((n1 : ℝ) / (N : ℝ))) = 0 :=
        phi_mul_vonMangoldt_eq_zero_of_le_two hϕ hN hn1
      apply Finset.sum_eq_zero
      intro n2 hn2
      have hcoef : (vonMangoldt n1 * vonMangoldt n2 * ϕ ((n1 : ℝ) / (N : ℝ)) *
          ϕ ((n2 : ℝ) / (N : ℝ)) *
            GT G (T (q + 1)) ((N : ℝ) - n1 - n2)) = 0 := by
        calc vonMangoldt n1 * vonMangoldt n2 * ϕ ((n1 : ℝ) / (N : ℝ)) *
              ϕ ((n2 : ℝ) / (N : ℝ)) * GT G (T (q + 1)) ((N : ℝ) - n1 - n2)
            = (vonMangoldt n1 * ϕ ((n1 : ℝ) / (N : ℝ))) *
              (vonMangoldt n2 * ϕ ((n2 : ℝ) / (N : ℝ))) *
              GT G (T (q + 1)) ((N : ℝ) - n1 - n2) := by ring
          _ = 0 := by rw [h1, zero_mul, zero_mul]
      rw [hcoef]
      simp
    rw [hs, mul_zero]
  · simp

private lemma innerExpS10_eq_zero_of_le_two (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ)
    (N : ℕ) (hN : N ≤ 2) (R : ℝ) (T : ℕ → ℝ) :
    innerExpS10 ϕ G N R T = 0 := by
  classical
  unfold innerExpS10
  apply Finset.sum_eq_zero
  intro r1 hr1
  apply Finset.sum_eq_zero
  intro r2 hr2
  apply Finset.sum_eq_zero
  intro χ1 hχ1
  apply Finset.sum_eq_zero
  intro χ2 hχ2
  by_cases hprim : χ1.IsPrimitive ∧ χ2.IsPrimitive
  · rw [if_pos hprim]
    apply Finset.sum_eq_zero
    intro q hq
    rw [mul_eq_zero]
    right
    apply Finset.sum_eq_zero
    intro n1 hn1
    have h1 : (vonMangoldt n1 * ϕ ((n1 : ℝ) / (N : ℝ))) = 0 :=
      phi_mul_vonMangoldt_eq_zero_of_le_two hϕ hN hn1
    by_cases hΛ : vonMangoldt n1 = 0
    · simp [hΛ]
    · have hφ : ϕ ((n1 : ℝ) / (N : ℝ)) = 0 :=
        (mul_eq_zero.mp h1).resolve_left hΛ
      have hPsi : PsiS10 ϕ G N n1 (T (q + 1)) = fun _ => 0 := by
        funext t
        unfold PsiS10
        simp [hφ]
      have hint : (∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n1 (T (q + 1)) t : ℂ)) = 0 := by
        rw [hPsi]; simp
      have hmell : ∀ ρ : ℂ, mellinR (PsiS10 ϕ G N n1 (T (q + 1))) ρ = 0 := by
        intro ρ
        unfold mellinR
        rw [hPsi]; simp
      have hzero : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ2 ρ = 0},
          (mult χ2 ρ : ℂ) * mellinR (PsiS10 ϕ G N n1 (T (q + 1))) ρ) = 0 := by
        simp [hmell]
      by_cases hχ2 : χ2 = 1
      · rw [if_pos hχ2, hint, hzero]
        simp
      · rw [if_neg hχ2, hzero]
        simp
  · rw [if_neg hprim]


/-! ## Private helpers added in pass 20261216: unconditional tsum norm bound and character Parseval -/

private lemma norm_tsum_le_tsum_norm_S10 {ι : Type*} (f : ι → ℂ) :
    ‖∑' i, f i‖ ≤ ∑' i, ‖f i‖ := by
  by_cases h : Summable fun i => ‖f i‖
  · exact norm_tsum_le_tsum_norm h
  · have hf : ¬ Summable f := fun hf => h hf.norm
    rw [tsum_eq_zero_of_not_summable hf, tsum_eq_zero_of_not_summable h]
    simp

private lemma primChar_changeLevel_conductor_S10 {Q d : ℕ} [NeZero Q] (hd : d ∣ Q)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) :
    (DirichletCharacter.changeLevel hd χ).conductor = d := by
  rw [DirichletCharacter.conductor_changeLevel]
  exact hχ

private lemma primChar_sigma_changeLevel_inj_S10 {Q : ℕ} [NeZero Q] :
    Function.Injective
      (fun p : (Σ d : Q.divisors, {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}) =>
        DirichletCharacter.changeLevel (Nat.mem_divisors.mp p.1.2).1 p.2.1) := by
  intro p p' h
  rcases p with ⟨d, ⟨χ, hχ⟩⟩
  rcases p' with ⟨d', ⟨χ', hχ'⟩⟩
  simp only at h hχ hχ'
  have hd1 : (DirichletCharacter.changeLevel (Nat.mem_divisors.mp d.2).1 χ).conductor = d.1 :=
    primChar_changeLevel_conductor_S10 _ hχ
  have hd2 : (DirichletCharacter.changeLevel (Nat.mem_divisors.mp d'.2).1 χ').conductor = d'.1 :=
    primChar_changeLevel_conductor_S10 _ hχ'
  rw [h] at hd1
  have hd_eq : d.1 = d'.1 := hd1.symm.trans hd2
  have hdsub : d = d' := Subtype.ext hd_eq
  subst hdsub
  have hinj := DirichletCharacter.changeLevel_injective (R := ℂ)
    (n := d.1) (m := Q) (Nat.mem_divisors.mp d.2).1
  have hχeq : χ = χ' := hinj (by simpa using h)
  subst hχeq
  rfl

private lemma sum_prim_chars_le_sum_all_S10 {Q : ℕ} [NeZero Q]
    (F : DirichletCharacter ℂ Q → ℝ) (hF : ∀ ψ, 0 ≤ F ψ) :
    (∑ d : Q.divisors, ∑ χ : DirichletCharacter ℂ d.1,
        if hχ : χ.IsPrimitive then
          F (DirichletCharacter.changeLevel (Nat.mem_divisors.mp d.2).1 χ) else 0)
      ≤ ∑ ψ : DirichletCharacter ℂ Q, F ψ := by
  classical
  let g : (Σ d : Q.divisors, {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}) →
      DirichletCharacter ℂ Q :=
    fun p => DirichletCharacter.changeLevel (Nat.mem_divisors.mp p.1.2).1 p.2.1
  have hinj : Function.Injective g := primChar_sigma_changeLevel_inj_S10
  have hleft : (∑ d : Q.divisors, ∑ χ : DirichletCharacter ℂ d.1,
        if hχ : χ.IsPrimitive then
          F (DirichletCharacter.changeLevel (Nat.mem_divisors.mp d.2).1 χ) else 0)
      = ∑ p : (Σ d : Q.divisors, {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}),
          F (g p) := by
    have hR : (∑ p : (Σ d : Q.divisors, {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}),
        F (g p)) = ∑ d : Q.divisors,
          ∑ χ : {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}, F (g ⟨d, χ⟩) := by
      calc
        (∑ p : (Σ d : Q.divisors, {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}),
            F (g p))
            = ∑ p : (Σ d : Q.divisors, {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}),
                F (g ⟨p.1, p.2⟩) := by
              apply Finset.sum_congr rfl
              intro p _
              rw [Sigma.eta]
        _ = ∑ d : Q.divisors,
              ∑ χ : {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}, F (g ⟨d, χ⟩) :=
            Fintype.sum_sigma' (fun d : Q.divisors =>
              fun χ : {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive} => F (g ⟨d, χ⟩))
    rw [hR]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have h1 : (∑ χ : DirichletCharacter ℂ d.1,
        if hχ : χ.IsPrimitive then
          F (DirichletCharacter.changeLevel (Nat.mem_divisors.mp d.2).1 χ) else 0)
        = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d.1)).filter
            (fun χ => χ.IsPrimitive),
            F (DirichletCharacter.changeLevel (Nat.mem_divisors.mp d.2).1 χ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro χ _
      simp only [dite_eq_ite]
    rw [h1]
    exact Finset.sum_subtype (Finset.univ.filter (fun χ : DirichletCharacter ℂ d.1 =>
      χ.IsPrimitive)) (by intro χ; simp)
      (fun χ : DirichletCharacter ℂ d.1 =>
        F (DirichletCharacter.changeLevel (Nat.mem_divisors.mp d.2).1 χ))
  rw [hleft]
  have himg : (∑ p : (Σ d : Q.divisors, {χ : DirichletCharacter ℂ d.1 // χ.IsPrimitive}),
        F (g p))
      = ∑ ψ ∈ Finset.univ.image g, F ψ := by
    rw [Finset.sum_image]
    intro x _ y _ hxy
    exact hinj hxy
  rw [himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun ψ _ _ => hF ψ)


private lemma sum_prim_pairs_le_sum_all_S10 {Q : ℕ} [NeZero Q]
    (F : DirichletCharacter ℂ Q → DirichletCharacter ℂ Q → ℝ)
    (hF : ∀ ψ1 ψ2, 0 ≤ F ψ1 ψ2) :
    (∑ d1 : Q.divisors, ∑ d2 : Q.divisors,
      ∑ χ1 : DirichletCharacter ℂ d1.1, ∑ χ2 : DirichletCharacter ℂ d2.1,
        if χ1.IsPrimitive ∧ χ2.IsPrimitive then
          F (DirichletCharacter.changeLevel (Nat.mem_divisors.mp d1.2).1 χ1)
            (DirichletCharacter.changeLevel (Nat.mem_divisors.mp d2.2).1 χ2) else 0)
      ≤ ∑ ψ1 : DirichletCharacter ℂ Q, ∑ ψ2 : DirichletCharacter ℂ Q, F ψ1 ψ2 := by
  classical
  let G : DirichletCharacter ℂ Q → ℝ := fun ψ1 =>
    ∑ d2 : Q.divisors, ∑ χ2 : DirichletCharacter ℂ d2.1,
      if hχ2 : χ2.IsPrimitive then
        F ψ1 (DirichletCharacter.changeLevel (Nat.mem_divisors.mp d2.2).1 χ2) else 0
  have hG : ∀ ψ1, 0 ≤ G ψ1 := by
    intro ψ1
    apply Finset.sum_nonneg
    intro d2 _
    apply Finset.sum_nonneg
    intro χ2 _
    by_cases h : χ2.IsPrimitive
    · simp only [dite_eq_ite, h, if_true]
      exact hF ψ1 _
    · simp [dite_eq_ite, h]
  have hEq : (∑ d1 : Q.divisors, ∑ d2 : Q.divisors,
      ∑ χ1 : DirichletCharacter ℂ d1.1, ∑ χ2 : DirichletCharacter ℂ d2.1,
        if χ1.IsPrimitive ∧ χ2.IsPrimitive then
          F (DirichletCharacter.changeLevel (Nat.mem_divisors.mp d1.2).1 χ1)
            (DirichletCharacter.changeLevel (Nat.mem_divisors.mp d2.2).1 χ2) else 0)
      = ∑ d1 : Q.divisors, ∑ χ1 : DirichletCharacter ℂ d1.1,
          if hχ1 : χ1.IsPrimitive then
            G (DirichletCharacter.changeLevel (Nat.mem_divisors.mp d1.2).1 χ1) else 0 := by
    apply Finset.sum_congr rfl
    intro d1 _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro χ1 _
    by_cases h1 : χ1.IsPrimitive
    · simp only [dite_eq_ite, h1, true_and, if_true]
      simp only [G]
      apply Finset.sum_congr rfl
      intro d2 _
      apply Finset.sum_congr rfl
      intro χ2 _
      by_cases h2 : χ2.IsPrimitive
      · simp [dite_eq_ite, h2]
      · simp [dite_eq_ite, h2]
    · simp [dite_eq_ite, h1]
  rw [hEq]
  refine (sum_prim_chars_le_sum_all_S10 G hG).trans ?_
  apply Finset.sum_le_sum
  intro ψ1 _
  exact sum_prim_chars_le_sum_all_S10 (fun ψ2 => F ψ1 ψ2) (fun ψ2 => hF ψ1 ψ2)

private lemma char_parseval_bound_S10 (Q : ℕ) [NeZero Q]
    (a c : DirichletCharacter ℂ Q → ℝ)
    (ha0 : ∀ ψ, 0 ≤ a ψ) (hc0 : ∀ ψ, 0 ≤ c ψ)
    (hA2 : ∑ ψ : DirichletCharacter ℂ Q, a ψ ^ 2 = (Nat.totient Q : ℝ) ^ 2)
    (hC2 : ∑ ψ : DirichletCharacter ℂ Q, c ψ ^ 2 = (Nat.totient Q : ℝ) ^ 2)
    (hcard : (Fintype.card (DirichletCharacter ℂ Q) : ℝ) = (Nat.totient Q : ℝ)) :
    (∑ ψ1 : DirichletCharacter ℂ Q, ∑ ψ2 : DirichletCharacter ℂ Q,
        a ψ1 * a ψ2 * c (ψ1 * ψ2))
      ≤ (Nat.totient Q : ℝ) ^ (7 / 2 : ℝ) := by
  classical
  set P : ℝ := (Nat.totient Q : ℝ) with hP
  have hP0 : 0 ≤ P := Nat.cast_nonneg _
  have hP1 : 1 ≤ P := by
    rw [hP]
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos Q)
  have hsumC : ∀ ψ1 : DirichletCharacter ℂ Q,
      ∑ ψ2 : DirichletCharacter ℂ Q, c (ψ1 * ψ2) ^ 2 = P ^ 2 := by
    intro ψ1
    rw [← hC2]
    simpa using (Equiv.sum_comp (Equiv.mulLeft ψ1)
      (fun ψ : DirichletCharacter ℂ Q => c ψ ^ 2))
  have hinner : ∀ ψ1 : DirichletCharacter ℂ Q,
      ∑ ψ2 : DirichletCharacter ℂ Q, a ψ2 * c (ψ1 * ψ2) ≤ P ^ 2 := by
    intro ψ1
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (DirichletCharacter ℂ Q))
      (fun ψ2 => a ψ2) (fun ψ2 => c (ψ1 * ψ2))
    have h1 : ∑ ψ2 : DirichletCharacter ℂ Q, a ψ2 ^ 2 = P ^ 2 := hA2
    have h2 := hsumC ψ1
    have h3 : √(P ^ 2) * √(P ^ 2) = P ^ 2 := by
      rw [Real.sqrt_sq hP0]; ring
    calc ∑ ψ2 : DirichletCharacter ℂ Q, a ψ2 * c (ψ1 * ψ2)
        ≤ √(∑ ψ2 : DirichletCharacter ℂ Q, a ψ2 ^ 2) *
            √(∑ ψ2 : DirichletCharacter ℂ Q, c (ψ1 * ψ2) ^ 2) := hCS
      _ = P ^ 2 := by rw [h1, h2]; exact h3
  have hsumA : ∑ ψ1 : DirichletCharacter ℂ Q, a ψ1 ≤ P * √P := by
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (DirichletCharacter ℂ Q))
      (fun ψ1 => a ψ1) (fun _ => (1 : ℝ))
    have hsum1 : ∑ _ψ1 : DirichletCharacter ℂ Q, (1 : ℝ) ^ 2 = P := by
      simp [hcard]
    calc ∑ ψ1 : DirichletCharacter ℂ Q, a ψ1
        = ∑ ψ1 : DirichletCharacter ℂ Q, a ψ1 * 1 := by simp
      _ ≤ √(∑ ψ1 : DirichletCharacter ℂ Q, a ψ1 ^ 2) *
            √(∑ _ψ1 : DirichletCharacter ℂ Q, (1 : ℝ) ^ 2) := hCS
      _ = P * √P := by rw [hA2, hsum1, Real.sqrt_sq hP0]
  have hPpos : 0 < P := lt_of_lt_of_le zero_lt_one hP1
  have hP23 : P * √P = P ^ ((3 : ℝ) / 2) := by
    calc P * √P = P ^ (1 : ℝ) * P ^ ((1 : ℝ) / 2) := by
          rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = P ^ ((1 : ℝ) + (1 : ℝ) / 2) := (Real.rpow_add hPpos _ _).symm
      _ = P ^ ((3 : ℝ) / 2) := by congr 1; norm_num
  have hmain : (∑ ψ1 : DirichletCharacter ℂ Q, ∑ ψ2 : DirichletCharacter ℂ Q,
        a ψ1 * a ψ2 * c (ψ1 * ψ2))
      = ∑ ψ1 : DirichletCharacter ℂ Q,
          a ψ1 * (∑ ψ2 : DirichletCharacter ℂ Q, a ψ2 * c (ψ1 * ψ2)) := by
    apply Finset.sum_congr rfl
    intro ψ1 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ψ2 _
    ring
  rw [hmain]
  calc (∑ ψ1 : DirichletCharacter ℂ Q,
          a ψ1 * (∑ ψ2 : DirichletCharacter ℂ Q, a ψ2 * c (ψ1 * ψ2)))
      ≤ ∑ ψ1 : DirichletCharacter ℂ Q, a ψ1 * P ^ 2 := by
        apply Finset.sum_le_sum
        intro ψ1 _
        exact mul_le_mul_of_nonneg_left (hinner ψ1) (ha0 ψ1)
    _ = (∑ ψ1 : DirichletCharacter ℂ Q, a ψ1) * P ^ 2 := by
        rw [Finset.sum_mul]
    _ ≤ (P * √P) * P ^ 2 := by
        exact mul_le_mul_of_nonneg_right hsumA (by positivity)
    _ = P ^ ((7 : ℝ) / 2) := by
        rw [hP23, ← Real.rpow_natCast, ← Real.rpow_add hPpos]
        congr 1
        norm_num



private lemma sum_range_succ_eq_sum_Icc_S10 (M : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ Finset.range M, f (r + 1)) = ∑ d ∈ Finset.Icc 1 M, f d := by
  have hset : Finset.Icc 1 M = (Finset.range M).image (fun r : ℕ => r + 1) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨d - 1, by omega, by omega⟩
    · rintro ⟨r, hr, rfl⟩
      omega
  rw [hset, Finset.sum_image (f := f) (g := fun r : ℕ => r + 1)]
  intro a _ b _ h
  exact Nat.succ.inj h

private lemma sum_range_comm_dep_S10
    {α β : ℕ → Type*} [∀ n, Fintype (α n)] [∀ n, Fintype (β n)]
    (M : ℕ) (f : ∀ r1 r2, α r1 → β r2 → ℕ → ℝ) :
    (∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
      ∑ χ1 : α r1, ∑ χ2 : β r2, ∑ q ∈ Finset.range M, f r1 r2 χ1 χ2 q)
    = ∑ q ∈ Finset.range M, ∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
      ∑ χ1 : α r1, ∑ χ2 : β r2, f r1 r2 χ1 χ2 q := by
  calc
    (∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
      ∑ χ1 : α r1, ∑ χ2 : β r2, ∑ q ∈ Finset.range M, f r1 r2 χ1 χ2 q)
        = ∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
            ∑ χ1 : α r1, ∑ q ∈ Finset.range M, ∑ χ2 : β r2,
              f r1 r2 χ1 χ2 q := by
          apply Finset.sum_congr rfl
          intro r1 _
          apply Finset.sum_congr rfl
          intro r2 _
          apply Finset.sum_congr rfl
          intro χ1 _
          rw [Finset.sum_comm]
    _ = ∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
            ∑ q ∈ Finset.range M, ∑ χ1 : α r1, ∑ χ2 : β r2,
              f r1 r2 χ1 χ2 q := by
          apply Finset.sum_congr rfl
          intro r1 _
          apply Finset.sum_congr rfl
          intro r2 _
          rw [Finset.sum_comm]
    _ = ∑ r1 ∈ Finset.range M, ∑ q ∈ Finset.range M,
            ∑ r2 ∈ Finset.range M, ∑ χ1 : α r1, ∑ χ2 : β r2,
              f r1 r2 χ1 χ2 q := by
          apply Finset.sum_congr rfl
          intro r1 _
          rw [Finset.sum_comm]
    _ = ∑ q ∈ Finset.range M, ∑ r1 ∈ Finset.range M,
            ∑ r2 ∈ Finset.range M, ∑ χ1 : α r1, ∑ χ2 : β r2,
              f r1 r2 χ1 χ2 q := by
          rw [Finset.sum_comm]

private lemma Aq_level_self_S10 {Q : ℕ} [NeZero Q]
    (ψ1 ψ2 : DirichletCharacter ℂ Q) (N : ℤ) :
    Aq ψ1 ψ2 N Q =
      tauConj ψ1 * tauConj ψ2 * cChi (ψ1 * ψ2) N / (Nat.totient Q : ℂ) ^ 2 := by
  unfold Aq
  rw [dif_pos (show Q ∣ Q ∧ Q ∣ Q from ⟨dvd_refl Q, dvd_refl Q⟩)]
  simp only [DirichletCharacter.changeLevel_self]

private lemma Aq_changeLevel_eq_S10 {Q d1 d2 : ℕ} [NeZero Q]
    (hd1 : d1 ∣ Q) (hd2 : d2 ∣ Q)
    (χ1 : DirichletCharacter ℂ d1) (χ2 : DirichletCharacter ℂ d2) (N : ℤ) :
    Aq χ1 χ2 N Q =
      Aq (DirichletCharacter.changeLevel hd1 χ1)
        (DirichletCharacter.changeLevel hd2 χ2) N Q := by
  unfold Aq
  rw [dif_pos (show d1 ∣ Q ∧ d2 ∣ Q from ⟨hd1, hd2⟩)]
  rw [dif_pos (show Q ∣ Q ∧ Q ∣ Q from ⟨dvd_refl Q, dvd_refl Q⟩)]
  simp only [DirichletCharacter.changeLevel_self]

private lemma sum_norm_Aq_dichar_le_phi32_S10 (N : ℤ) (Q : ℕ) [NeZero Q] :
    (∑ d1 : Q.divisors, ∑ d2 : Q.divisors,
      ∑ χ1 : DirichletCharacter ℂ d1.1, ∑ χ2 : DirichletCharacter ℂ d2.1,
        if χ1.IsPrimitive ∧ χ2.IsPrimitive then ‖Aq χ1 χ2 N Q‖ else 0)
      ≤ (Nat.totient Q : ℝ) ^ ((3 : ℝ) / 2) := by
  classical
  -- replace Aq at levels d1,d2 by Aq of the lifted characters at level Q
  have hlift : (∑ d1 : Q.divisors, ∑ d2 : Q.divisors,
      ∑ χ1 : DirichletCharacter ℂ d1.1, ∑ χ2 : DirichletCharacter ℂ d2.1,
        if χ1.IsPrimitive ∧ χ2.IsPrimitive then ‖Aq χ1 χ2 N Q‖ else 0)
      = ∑ d1 : Q.divisors, ∑ d2 : Q.divisors,
          ∑ χ1 : DirichletCharacter ℂ d1.1, ∑ χ2 : DirichletCharacter ℂ d2.1,
            if χ1.IsPrimitive ∧ χ2.IsPrimitive then
              ‖Aq (DirichletCharacter.changeLevel (Nat.mem_divisors.mp d1.2).1 χ1)
                (DirichletCharacter.changeLevel (Nat.mem_divisors.mp d2.2).1 χ2) N Q‖
            else 0 := by
    apply Finset.sum_congr rfl; intro d1 _
    apply Finset.sum_congr rfl; intro d2 _
    apply Finset.sum_congr rfl; intro χ1 _
    apply Finset.sum_congr rfl; intro χ2 _
    by_cases hp : χ1.IsPrimitive ∧ χ2.IsPrimitive
    · simp only [hp, if_true]
      rw [Aq_changeLevel_eq_S10 (Nat.mem_divisors.mp d1.2).1
        (Nat.mem_divisors.mp d2.2).1 χ1 χ2 N]
    · simp only [hp, if_false]
  rw [hlift]
  let F : DirichletCharacter ℂ Q → DirichletCharacter ℂ Q → ℝ :=
    fun ψ1 ψ2 => ‖Aq ψ1 ψ2 N Q‖
  have hF0 : ∀ ψ1 ψ2, 0 ≤ F ψ1 ψ2 := fun _ _ => norm_nonneg _
  have hpair := sum_prim_pairs_le_sum_all_S10 (Q := Q) F hF0
  refine hpair.trans ?_
  set P : ℝ := (Nat.totient Q : ℝ) with hP
  have hPpos : 0 < P := by
    rw [hP]
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos Q)
  have hcard : (Fintype.card (DirichletCharacter ℂ Q) : ℝ) = P := by
    rw [hP]
    have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ Q
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast h
  have hparse := char_parseval_bound_S10 Q
    (fun ψ : DirichletCharacter ℂ Q => ‖tauConj ψ‖)
    (fun ψ : DirichletCharacter ℂ Q => ‖cChi ψ N‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (sum_norm_sq_tauConj_S10 Q) (sum_norm_sq_cChi_S10 Q N) hcard
  have hnormAq : ∀ ψ1 ψ2 : DirichletCharacter ℂ Q,
      ‖Aq ψ1 ψ2 N Q‖ =
        ‖tauConj ψ1‖ * ‖tauConj ψ2‖ * ‖cChi (ψ1 * ψ2) N‖ / P ^ 2 := by
    intro ψ1 ψ2
    rw [Aq_level_self_S10, hP]
    rw [norm_div, norm_mul, norm_mul, norm_pow]
    simp [Complex.norm_natCast]
  have heq : (∑ ψ1 : DirichletCharacter ℂ Q, ∑ ψ2 : DirichletCharacter ℂ Q,
        ‖Aq ψ1 ψ2 N Q‖)
      = (∑ ψ1 : DirichletCharacter ℂ Q, ∑ ψ2 : DirichletCharacter ℂ Q,
          ‖tauConj ψ1‖ * ‖tauConj ψ2‖ * ‖cChi (ψ1 * ψ2) N‖) / P ^ 2 := by
    simp_rw [hnormAq]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ψ1 _
    rw [Finset.sum_div]
  rw [heq]
  have hdiv : (∑ ψ1 : DirichletCharacter ℂ Q, ∑ ψ2 : DirichletCharacter ℂ Q,
        ‖tauConj ψ1‖ * ‖tauConj ψ2‖ * ‖cChi (ψ1 * ψ2) N‖) / P ^ 2
      ≤ P ^ ((3 : ℝ) / 2) := by
    refine (div_le_iff₀ (pow_pos hPpos 2)).mpr ?_
    have h7 := hparse
    have hEqPow : P ^ ((3 : ℝ) / 2) * P ^ 2 = P ^ ((7 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hPpos]
      congr 1
      norm_num
    rw [hEqPow]
    exact h7
  exact hdiv

private lemma sum_prim_range_norm_Aq_le_S10 (N : ℤ) (M Q : ℕ) [NeZero Q] (hQM : Q ≤ M) :
    (∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
      ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
        if χ1.IsPrimitive ∧ χ2.IsPrimitive then ‖Aq χ1 χ2 N Q‖ else 0)
    ≤ (Nat.totient Q : ℝ) ^ ((3 : ℝ) / 2) := by
  classical
  let G : ℕ → ℕ → ℝ := fun d1 d2 =>
    ∑ χ1 : DirichletCharacter ℂ d1, ∑ χ2 : DirichletCharacter ℂ d2,
      if χ1.IsPrimitive ∧ χ2.IsPrimitive then ‖Aq χ1 χ2 N Q‖ else 0
  have hrange : (∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
      ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
        if χ1.IsPrimitive ∧ χ2.IsPrimitive then ‖Aq χ1 χ2 N Q‖ else 0)
      = ∑ d1 ∈ Finset.Icc 1 M, ∑ d2 ∈ Finset.Icc 1 M, G d1 d2 := by
    let H : ℕ → ℝ := fun d1 => ∑ r2 ∈ Finset.range M,
      ∑ χ1 : DirichletCharacter ℂ d1, ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
        if χ1.IsPrimitive ∧ χ2.IsPrimitive then ‖Aq χ1 χ2 N Q‖ else 0
    have hL : (∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
      ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
        if χ1.IsPrimitive ∧ χ2.IsPrimitive then ‖Aq χ1 χ2 N Q‖ else 0)
        = ∑ r1 ∈ Finset.range M, H (r1 + 1) := rfl
    rw [hL, sum_range_succ_eq_sum_Icc_S10 M H]
    apply Finset.sum_congr rfl
    intro d1 _
    have hinner : (∑ r2 ∈ Finset.range M,
        ∑ χ1 : DirichletCharacter ℂ d1, ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
          if χ1.IsPrimitive ∧ χ2.IsPrimitive then ‖Aq χ1 χ2 N Q‖ else 0)
        = ∑ r2 ∈ Finset.range M, G d1 (r2 + 1) := by
      apply Finset.sum_congr rfl; intro r2 _; rfl
    dsimp only [H]
    rw [hinner]
    exact sum_range_succ_eq_sum_Icc_S10 M (fun d2 => G d1 d2)
  have hsub1 : (∑ d1 ∈ Finset.Icc 1 M, ∑ d2 ∈ Finset.Icc 1 M, G d1 d2)
      = ∑ d1 ∈ Q.divisors, ∑ d2 ∈ Finset.Icc 1 M, G d1 d2 := by
    symm
    apply Finset.sum_subset
    · intro d hd
      rw [Nat.mem_divisors] at hd
      rw [Finset.mem_Icc]
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (NeZero.pos Q)
      exact ⟨Nat.one_le_iff_ne_zero.mpr hdpos.ne',
        le_trans (Nat.le_of_dvd (NeZero.pos Q) hd.1) hQM⟩
    · intro d1 hd1Icc hd1not
      apply Finset.sum_eq_zero
      intro d2 _
      simp only [G]
      apply Finset.sum_eq_zero
      intro χ1 _
      apply Finset.sum_eq_zero
      intro χ2 _
      have hdvd : ¬ d1 ∣ Q := fun h => hd1not (Nat.mem_divisors.mpr ⟨h, NeZero.ne Q⟩)
      have hAq0 : Aq χ1 χ2 N Q = 0 := by
        unfold Aq
        rw [dif_neg (fun h : d1 ∣ Q ∧ d2 ∣ Q => hdvd h.1)]
      simp [hAq0]
  have hsub2 : (∑ d1 ∈ Q.divisors, ∑ d2 ∈ Finset.Icc 1 M, G d1 d2)
      = ∑ d1 ∈ Q.divisors, ∑ d2 ∈ Q.divisors, G d1 d2 := by
    apply Finset.sum_congr rfl
    intro d1 _
    symm
    apply Finset.sum_subset
    · intro d hd
      rw [Nat.mem_divisors] at hd
      rw [Finset.mem_Icc]
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (NeZero.pos Q)
      exact ⟨Nat.one_le_iff_ne_zero.mpr hdpos.ne',
        le_trans (Nat.le_of_dvd (NeZero.pos Q) hd.1) hQM⟩
    · intro d2 hd2Icc hd2not
      simp only [G]
      apply Finset.sum_eq_zero
      intro χ1 _
      apply Finset.sum_eq_zero
      intro χ2 _
      have hdvd : ¬ d2 ∣ Q := fun h => hd2not (Nat.mem_divisors.mpr ⟨h, NeZero.ne Q⟩)
      have hAq0 : Aq χ1 χ2 N Q = 0 := by
        unfold Aq
        rw [dif_neg (fun h : d1 ∣ Q ∧ d2 ∣ Q => hdvd h.2)]
      simp [hAq0]
  rw [hrange, hsub1, hsub2]
  have houter : (∑ d1 ∈ Q.divisors, ∑ d2 ∈ Q.divisors, G d1 d2)
      = ∑ d1 : Q.divisors, ∑ d2 : Q.divisors, G d1.1 d2.1 := by
    rw [Finset.sum_subtype (p := fun x => x ∈ Q.divisors) (s := Q.divisors)
      (by intro x; exact Iff.rfl) (fun d1 => ∑ d2 ∈ Q.divisors, G d1 d2)]
    apply Finset.sum_congr rfl
    intro d1 _
    rw [Finset.sum_subtype (p := fun x => x ∈ Q.divisors) (s := Q.divisors)
      (by intro x; exact Iff.rfl) (fun d2 => G d1.1 d2)]
  rw [houter]
  exact sum_norm_Aq_dichar_le_phi32_S10 N Q

private lemma sum_norm_Aq_chars_triple_le_S10 (N : ℤ) (M : ℕ) :
    (∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
      ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
        if χ1.IsPrimitive ∧ χ2.IsPrimitive then
          ∑ q ∈ Finset.range M, ‖Aq χ1 χ2 N (q + 1)‖ else 0)
    ≤ (M : ℝ) ^ ((5 : ℝ) / 2) := by
  classical
  have hrewrite : (∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
      ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
        if χ1.IsPrimitive ∧ χ2.IsPrimitive then
          ∑ q ∈ Finset.range M, ‖Aq χ1 χ2 N (q + 1)‖ else 0)
      = ∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
          ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
            ∑ q ∈ Finset.range M,
              if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                ‖Aq χ1 χ2 N (q + 1)‖ else 0 := by
    apply Finset.sum_congr rfl; intro r1 _
    apply Finset.sum_congr rfl; intro r2 _
    apply Finset.sum_congr rfl; intro χ1 _
    apply Finset.sum_congr rfl; intro χ2 _
    by_cases hp : χ1.IsPrimitive ∧ χ2.IsPrimitive
    · simp [hp]
    · simp [hp]
  rw [hrewrite]
  rw [sum_range_comm_dep_S10 (α := fun r => DirichletCharacter ℂ (r + 1))
    (β := fun r => DirichletCharacter ℂ (r + 1)) M
    (fun r1 r2 χ1 χ2 q =>
      if χ1.IsPrimitive ∧ χ2.IsPrimitive then ‖Aq χ1 χ2 N (q + 1)‖ else 0)]
  calc (∑ q ∈ Finset.range M, ∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
        ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
          if χ1.IsPrimitive ∧ χ2.IsPrimitive then
            ‖Aq χ1 χ2 N (q + 1)‖ else 0)
      ≤ ∑ q ∈ Finset.range M, (Nat.totient (q + 1) : ℝ) ^ ((3 : ℝ) / 2) := by
        apply Finset.sum_le_sum; intro q hq
        haveI : NeZero (q + 1) := ⟨Nat.succ_ne_zero q⟩
        have hqM : q + 1 ≤ M := by rw [Finset.mem_range] at hq; omega
        exact sum_prim_range_norm_Aq_le_S10 N M (q + 1) hqM
    _ ≤ ∑ q ∈ Finset.range M, (M : ℝ) ^ ((3 : ℝ) / 2) := by
        apply Finset.sum_le_sum; intro q hq
        have hqM : q + 1 ≤ M := by rw [Finset.mem_range] at hq; omega
        have hle : (Nat.totient (q + 1) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.totient_le (q + 1)
        have hleM : ((q + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hqM
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (le_trans hle hleM) (by norm_num)
    _ = (M : ℝ) * (M : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (M : ℝ) ^ ((5 : ℝ) / 2) := by
        by_cases hM0 : M = 0
        · subst hM0; simp
        · have hMpos : (0 : ℝ) < (M : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero hM0
          calc (M : ℝ) * (M : ℝ) ^ ((3 : ℝ) / 2)
              = ((M : ℝ) ^ (1 : ℝ)) * ((M : ℝ) ^ ((3 : ℝ) / 2)) := by rw [Real.rpow_one]
            _ = (M : ℝ) ^ ((1 : ℝ) + (3 : ℝ) / 2) := (Real.rpow_add hMpos _ _).symm
            _ = (M : ℝ) ^ ((5 : ℝ) / 2) := by congr 1; norm_num


private lemma sum_vonMangoldt_range_le_S10 (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ≤ ((N : ℝ) + 1) ^ 2 := by
  have hpt : ∀ n ∈ Finset.range (N + 1), vonMangoldt n ≤ (n : ℝ) := by
    intro n hn
    rw [Finset.mem_range] at hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · have h1 : vonMangoldt n ≤ Real.log (n : ℝ) := vonMangoldt_le_log
      have h2 : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := by
        have h := Real.log_le_sub_one_of_pos (x := (n : ℝ)) (by exact_mod_cast hpos)
        linarith
      have h3 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
      linarith
  calc (∑ n ∈ Finset.range (N + 1), vonMangoldt n)
      ≤ ∑ n ∈ Finset.range (N + 1), (n : ℝ) := Finset.sum_le_sum hpt
    _ ≤ ∑ _n ∈ Finset.range (N + 1), (N : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [Finset.mem_range] at hn
        exact_mod_cast Nat.le_of_lt_succ hn
    _ = ((N : ℝ) + 1) * (N : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ((N : ℝ) + 1) ^ 2 := by
        have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        nlinarith

private lemma sum_inv_sq_le_two_S10 (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, ((n : ℝ)⁻¹) ^ 2) ≤ 2 := by
  rw [← sum_range_succ_eq_sum_Icc_S10 X (fun n : ℕ => ((n : ℝ)⁻¹) ^ 2)]
  have hstrong : ∀ Y : ℕ, 1 ≤ Y →
      (∑ k ∈ Finset.range Y, (((k + 1 : ℕ) : ℝ)⁻¹) ^ 2) ≤
        2 - ((Y : ℕ) : ℝ)⁻¹ := by
    intro Y hY
    induction Y, hY using Nat.le_induction with
    | base => norm_num
    | succ Y hY1 ih =>
        rw [Finset.sum_range_succ]
        have hYpos : (0 : ℝ) < (Y : ℝ) := by
          exact_mod_cast (show 0 < Y by omega)
        have hY1pos : (0 : ℝ) < ((Y + 1 : ℕ) : ℝ) := by positivity
        have hterm : ((((Y + 1 : ℕ) : ℝ)⁻¹) ^ 2) ≤
            ((Y : ℝ)⁻¹) - (((Y + 1 : ℕ) : ℝ)⁻¹) := by
          rw [inv_pow, inv_sub_inv (ne_of_gt hYpos) (ne_of_gt hY1pos)]
          rw [show (((Y + 1 : ℕ) : ℝ)) - (Y : ℝ) = 1 by push_cast; ring]
          simp only [one_div]
          apply inv_anti₀ (by positivity)
          have hle : (Y : ℝ) ≤ ((Y + 1 : ℕ) : ℝ) := by push_cast; linarith
          nlinarith
        calc (∑ k ∈ Finset.range Y, (((k + 1 : ℕ) : ℝ)⁻¹) ^ 2) +
              ((((Y + 1 : ℕ) : ℝ)⁻¹) ^ 2)
            ≤ (2 - ((Y : ℕ) : ℝ)⁻¹) +
                (((Y : ℝ)⁻¹) - (((Y + 1 : ℕ) : ℝ)⁻¹)) := add_le_add ih hterm
          _ = 2 - (((Y + 1 : ℕ) : ℝ)⁻¹) := by ring
  rcases Nat.eq_zero_or_pos X with h0 | hpos
  · subst h0
    simp
  · exact (hstrong X hpos).trans (by
      have := inv_nonneg.mpr (show (0 : ℝ) ≤ (X : ℝ) by positivity)
      linarith)

private theorem leaf_inner_large_S10 (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      (∑ N ∈ (Finset.Icc 1 X).filter (fun N => 5 ≤ N),
        ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          innerExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2) ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  obtain ⟨Cerr, hCerr0, hCerr⟩ := inner_lemma74_error_S10 ϕ G hϕ hG 3 (by norm_num)
  refine ⟨Cerr ^ 2 * 500000 / (Real.log 2) ^ 5, fun X hX => ?_⟩
  set R : ℝ := (X : ℝ) ^ ϑ with hR
  set M : ℕ := ⌊R⌋₊ with hM
  set Tf : ℕ → ℝ := fun q => R ^ (-(1 / 4) : ℝ) * (X : ℝ) * q / R with hTf
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hR0 : 0 < R := by rw [hR]; exact Real.rpow_pos_of_pos hX0 ϑ
  have hR1 : 1 ≤ R := by rw [hR]; exact Real.one_le_rpow hX1 hϑ0.le
  have hM1 : 1 ≤ M := by rw [hM]; exact Nat.le_floor (by simpa using hR1)
  have hMR : (M : ℝ) ≤ R := by rw [hM]; exact Nat.floor_le hR0.le
  have hbase : (1 : ℝ) ≤ R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R := by
    have e1 : R ^ (-(1 / 4) : ℝ) = (X : ℝ) ^ (ϑ * (-(1 / 4))) := by
      rw [hR]; exact (Real.rpow_mul hX0.le ϑ (-(1 / 4))).symm
    have e2 : (X : ℝ) / R = (X : ℝ) ^ (1 - ϑ) := by
      rw [hR, Real.rpow_sub hX0, Real.rpow_one]
    have e3 : R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R = R ^ (-(1 / 4) : ℝ) * ((X : ℝ) / R) := by ring
    rw [e3, e1, e2, ← Real.rpow_add hX0]
    exact Real.one_le_rpow hX1 (by linarith)
  have hTf_ge : ∀ q : ℕ, 1 ≤ Tf (q + 1) := by
    intro q
    rw [hTf]
    have hq : (1 : ℝ) ≤ (((q + 1 : ℕ) : ℝ)) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le q)
    have hA0 : (0 : ℝ) ≤ R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R := by positivity
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) * (((q + 1 : ℕ) : ℝ)) :=
          mul_le_mul hbase hq (by norm_num) hA0
      _ = R ^ (-(1 / 4) : ℝ) * (X : ℝ) * ((q + 1 : ℕ) : ℝ) / R := by ring
  have hNbound : ∀ N ∈ Finset.Icc 5 X,
      ‖charExpS10 ϕ G N R Tf - innerExpS10 ϕ G N R Tf‖ ≤
        Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ)) * ((N : ℝ) + 1) ^ 2 *
          (M : ℝ) ^ ((5 : ℝ) / 2) := by
    intro N hNmem
    have hN5 : 5 ≤ N := (Finset.mem_Icc.mp hNmem).1
    have hN1 : 1 ≤ N := by omega
    rw [charExp_sub_inner_S10 ϕ G hϕ N hN1 R Tf]
    have hsumΛ : (∑ n1 ∈ Finset.range (N + 1), vonMangoldt n1) ≤
        ((N : ℝ) + 1) ^ 2 := sum_vonMangoldt_range_le_S10 N
    have hsumΛ0 : 0 ≤ ∑ n1 ∈ Finset.range (N + 1), vonMangoldt n1 :=
      Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)
    have hConst0 : 0 ≤ Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ)) := by
      apply mul_nonneg hCerr0
      apply Real.rpow_nonneg
      positivity
    let B : ℂ → ℝ := fun z => ‖z‖
    have h1 : ‖∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
        ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
          if χ1.IsPrimitive ∧ χ2.IsPrimitive then
            ∑ q ∈ Finset.range M, Aq χ1 χ2 (N : ℤ) (q + 1) *
              ∑ n1 ∈ Finset.range (N + 1), (vonMangoldt n1 : ℂ) * χ1 n1 *
                ((∑' n : ℕ, (vonMangoldt n : ℂ) * χ2 n *
                    (PsiS10 ϕ G N n1 (Tf (q + 1)) n : ℂ)) -
                  (if χ2 = 1 then
                    ∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n1 (Tf (q + 1)) t : ℂ)
                   else 0) +
                  (∑' ρ2 : {ρ : ℂ // DirichletCharacter.LFunction χ2 ρ = 0},
                    (mult χ2 ρ2 : ℂ) * mellinR (PsiS10 ϕ G N n1 (Tf (q + 1))) ρ2))
          else 0‖
        ≤ ∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
            ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
              if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                ∑ q ∈ Finset.range M,
                  (Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ))) *
                    (∑ n1 ∈ Finset.range (N + 1), vonMangoldt n1) *
                    ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖
              else 0 := by
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum; intro r1 _
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum; intro r2 _
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum; intro χ1 _
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum; intro χ2 _
      by_cases hp : χ1.IsPrimitive ∧ χ2.IsPrimitive
      · rw [if_pos hp, if_pos hp]
        refine (norm_sum_le _ _).trans ?_
        apply Finset.sum_le_sum; intro q _
        rw [norm_mul]
        have hbrk : ‖∑ n1 ∈ Finset.range (N + 1), (vonMangoldt n1 : ℂ) * χ1 n1 *
              ((∑' n : ℕ, (vonMangoldt n : ℂ) * χ2 n *
                  (PsiS10 ϕ G N n1 (Tf (q + 1)) n : ℂ)) -
                (if χ2 = 1 then
                  ∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n1 (Tf (q + 1)) t : ℂ)
                 else 0) +
                (∑' ρ2 : {ρ : ℂ // DirichletCharacter.LFunction χ2 ρ = 0},
                  (mult χ2 ρ2 : ℂ) * mellinR (PsiS10 ϕ G N n1 (Tf (q + 1))) ρ2))‖
            ≤ (∑ n1 ∈ Finset.range (N + 1), vonMangoldt n1) *
                (Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ))) := by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ n1 ∈ Finset.range (N + 1), ‖(vonMangoldt n1 : ℂ) * χ1 n1 *
                ((∑' n : ℕ, (vonMangoldt n : ℂ) * χ2 n *
                    (PsiS10 ϕ G N n1 (Tf (q + 1)) n : ℂ)) -
                  (if χ2 = 1 then
                    ∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n1 (Tf (q + 1)) t : ℂ)
                   else 0) +
                  (∑' ρ2 : {ρ : ℂ // DirichletCharacter.LFunction χ2 ρ = 0},
                    (mult χ2 ρ2 : ℂ) * mellinR (PsiS10 ϕ G N n1 (Tf (q + 1))) ρ2))‖
              ≤ ∑ n1 ∈ Finset.range (N + 1),
                  vonMangoldt n1 * (Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ))) := by
                apply Finset.sum_le_sum; intro n1 _
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (vonMangoldt_nonneg)]
                have hχ1le : ‖χ1 n1‖ ≤ 1 := DirichletCharacter.norm_le_one χ1 (n1 : ZMod (r1 + 1))
                haveI : NeZero (r2 + 1) := ⟨Nat.succ_ne_zero r2⟩
                have hbrkN := hCerr N hN5 n1 (Tf (q + 1)) (hTf_ge q) χ2 hp.2
                calc vonMangoldt n1 * ‖χ1 n1‖ *
                      ‖(∑' n : ℕ, (vonMangoldt n : ℂ) * χ2 n *
                          (PsiS10 ϕ G N n1 (Tf (q + 1)) n : ℂ)) -
                        (if χ2 = 1 then
                          ∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n1 (Tf (q + 1)) t : ℂ)
                         else 0) +
                        (∑' ρ2 : {ρ : ℂ // DirichletCharacter.LFunction χ2 ρ = 0},
                          (mult χ2 ρ2 : ℂ) * mellinR (PsiS10 ϕ G N n1 (Tf (q + 1))) ρ2)‖
                    ≤ vonMangoldt n1 * 1 * (Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ))) := by
                      apply mul_le_mul
                      · exact mul_le_mul_of_nonneg_left hχ1le vonMangoldt_nonneg
                      · exact hbrkN
                      · exact norm_nonneg _
                      · exact mul_nonneg vonMangoldt_nonneg zero_le_one
                  _ = vonMangoldt n1 * (Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ))) := by ring
            _ = (∑ n1 ∈ Finset.range (N + 1), vonMangoldt n1) *
                (Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ))) := by
                rw [Finset.sum_mul]
        calc ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ *
              ‖∑ n1 ∈ Finset.range (N + 1), (vonMangoldt n1 : ℂ) * χ1 n1 *
                ((∑' n : ℕ, (vonMangoldt n : ℂ) * χ2 n *
                    (PsiS10 ϕ G N n1 (Tf (q + 1)) n : ℂ)) -
                  (if χ2 = 1 then
                    ∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n1 (Tf (q + 1)) t : ℂ)
                   else 0) +
                  (∑' ρ2 : {ρ : ℂ // DirichletCharacter.LFunction χ2 ρ = 0},
                    (mult χ2 ρ2 : ℂ) * mellinR (PsiS10 ϕ G N n1 (Tf (q + 1))) ρ2))‖
            ≤ ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ *
                ((∑ n1 ∈ Finset.range (N + 1), vonMangoldt n1) *
                  (Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ)))) :=
              mul_le_mul_of_nonneg_left hbrk (norm_nonneg _)
          _ = (Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ))) *
                (∑ n1 ∈ Finset.range (N + 1), vonMangoldt n1) *
                ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ := by ring
      · rw [if_neg hp, if_neg hp]
        simp
    have h1eq : (∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
            ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
              if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                ∑ q ∈ Finset.range M,
                  (Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ))) *
                    (∑ n1 ∈ Finset.range (N + 1), vonMangoldt n1) *
                    ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖
              else 0)
        = (Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ))) *
            (∑ n1 ∈ Finset.range (N + 1), vonMangoldt n1) *
            (∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
              ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
                if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                  ∑ q ∈ Finset.range M, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0) := by
      let C0 : ℝ := (Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ))) *
        (∑ n1 ∈ Finset.range (N + 1), vonMangoldt n1)
      have hpt : ∀ (r1 r2 : ℕ) (χ1 : DirichletCharacter ℂ (r1 + 1))
          (χ2 : DirichletCharacter ℂ (r2 + 1)),
          (if χ1.IsPrimitive ∧ χ2.IsPrimitive then
              ∑ q ∈ Finset.range M,
                (Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ))) *
                  (∑ n1 ∈ Finset.range (N + 1), vonMangoldt n1) *
                  ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖
            else 0)
          = C0 * (if χ1.IsPrimitive ∧ χ2.IsPrimitive then
              ∑ q ∈ Finset.range M, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0) := by
        intro r1 r2 χ1 χ2
        by_cases hp : χ1.IsPrimitive ∧ χ2.IsPrimitive
        · rw [if_pos hp, if_pos hp]
          simp only [C0, Finset.mul_sum]
        · rw [if_neg hp, if_neg hp, mul_zero]
      simp_rw [hpt]
      simp only [← Finset.mul_sum]
      rfl
    have h2 : (Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ))) *
            (∑ n1 ∈ Finset.range (N + 1), vonMangoldt n1) *
            (∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
              ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
                if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                  ∑ q ∈ Finset.range M, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0)
        ≤ Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ)) * ((N : ℝ) + 1) ^ 2 *
            (M : ℝ) ^ ((5 : ℝ) / 2) := by
      have htriple := sum_norm_Aq_chars_triple_le_S10 (N : ℤ) M
      have htriple0 : 0 ≤ ∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
              ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
                if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                  ∑ q ∈ Finset.range M, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0 := by
        apply Finset.sum_nonneg; intro r1 _
        apply Finset.sum_nonneg; intro r2 _
        apply Finset.sum_nonneg; intro χ1 _
        apply Finset.sum_nonneg; intro χ2 _
        split_ifs
        · exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
        · exact le_rfl
      have hMnonneg : (0 : ℝ) ≤ (M : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg M) _
      have hNpos : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by positivity
      have hprod := mul_le_mul hsumΛ htriple htriple0 hNpos
      calc (Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ))) *
            (∑ n1 ∈ Finset.range (N + 1), vonMangoldt n1) *
            (∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
              ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
                if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                  ∑ q ∈ Finset.range M, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0)
          = (Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ))) *
              ((∑ n1 ∈ Finset.range (N + 1), vonMangoldt n1) *
                (∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
                  ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
                    if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                      ∑ q ∈ Finset.range M, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0)) := by ring
        _ ≤ (Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ))) *
              (((N : ℝ) + 1) ^ 2 * (M : ℝ) ^ ((5 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hprod hConst0
        _ = Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ)) * ((N : ℝ) + 1) ^ 2 *
            (M : ℝ) ^ ((5 : ℝ) / 2) := by ring
    exact (h1.trans_eq h1eq).trans h2
  -- sum the squared bounds over N
  have hfilt : (Finset.Icc 1 X).filter (fun N => 5 ≤ N) = Finset.Icc 5 X := by
    ext N
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt]
  have hsum_sq : ∑ N ∈ Finset.Icc 5 X,
        ‖charExpS10 ϕ G N R Tf - innerExpS10 ϕ G N R Tf‖ ^ 2
      ≤ Cerr ^ 2 * 500000 * (M : ℝ) ^ 5 := by
    calc ∑ N ∈ Finset.Icc 5 X,
          ‖charExpS10 ϕ G N R Tf - innerExpS10 ϕ G N R Tf‖ ^ 2
        ≤ ∑ N ∈ Finset.Icc 5 X,
            (Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ)) * ((N : ℝ) + 1) ^ 2 *
              (M : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 := by
          apply Finset.sum_le_sum; intro N hN
          have hnn : 0 ≤ ‖charExpS10 ϕ G N R Tf - innerExpS10 ϕ G N R Tf‖ := norm_nonneg _
          exact pow_le_pow_left₀ hnn (hNbound N hN) 2
      _ ≤ ∑ N ∈ Finset.Icc 5 X,
            (Cerr ^ 2 * 250000 * (M : ℝ) ^ 5 * ((N : ℝ)⁻¹) ^ 2) := by
          apply Finset.sum_le_sum; intro N hN
          have hN5 : 5 ≤ N := (Finset.mem_Icc.mp hN).1
          have hNpos : (0 : ℝ) < (N : ℝ) := by
            have : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN5
            linarith
          have hNge1 : (1 : ℝ) ≤ (N : ℝ) :=
            le_trans (by norm_num : (1 : ℝ) ≤ 5) (by exact_mod_cast hN5)
          have hpow : (((N : ℝ) / 5) ^ (-3 : ℝ)) = 125 * ((N : ℝ)⁻¹) ^ 3 := by
            rw [Real.div_rpow (le_of_lt hNpos) (by norm_num : (0 : ℝ) ≤ 5),
              show (-3 : ℝ) = -((3 : ℝ)) by norm_num,
              Real.rpow_neg hNpos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5),
              show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, Real.rpow_natCast]
            field_simp
            ring
          have hNp1 : ((N : ℝ) + 1) ^ 2 ≤ (2 * (N : ℝ)) ^ 2 := by
            have h1' : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith
            exact pow_le_pow_left₀ (by linarith) h1' 2
          have hAB : (((N : ℝ) / 5) ^ (-3 : ℝ)) * ((N : ℝ) + 1) ^ 2 ≤
              500 * ((N : ℝ)⁻¹) := by
            rw [hpow]
            calc 125 * ((N : ℝ)⁻¹) ^ 3 * ((N : ℝ) + 1) ^ 2
                ≤ 125 * ((N : ℝ)⁻¹) ^ 3 * (2 * (N : ℝ)) ^ 2 := by
                  apply mul_le_mul_of_nonneg_left hNp1
                  positivity
              _ = 500 * ((N : ℝ)⁻¹) := by
                  field_simp [ne_of_gt hNpos]
                  ring
          have hCnn : 0 ≤ Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ)) * ((N : ℝ) + 1) ^ 2 *
              (M : ℝ) ^ ((5 : ℝ) / 2) := by
            have hc : 0 ≤ Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ)) := by
              apply mul_nonneg hCerr0
              apply Real.rpow_nonneg
              positivity
            have hm : 0 ≤ (M : ℝ) ^ ((5 : ℝ) / 2) :=
              Real.rpow_nonneg (Nat.cast_nonneg M) _
            positivity
          have hC2 : ((M : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = (M : ℝ) ^ 5 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M)]
            norm_num
          calc (Cerr * (((N : ℝ) / 5) ^ (-3 : ℝ)) * ((N : ℝ) + 1) ^ 2 *
                (M : ℝ) ^ ((5 : ℝ) / 2)) ^ 2
              = Cerr ^ 2 * ((((N : ℝ) / 5) ^ (-3 : ℝ)) * ((N : ℝ) + 1) ^ 2) ^ 2 *
                  ((M : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 := by ring
            _ ≤ Cerr ^ 2 * (500 * ((N : ℝ)⁻¹)) ^ 2 *
                  ((M : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 := by
                apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
                apply mul_le_mul_of_nonneg_left _ (sq_nonneg Cerr)
                have hAB0 : 0 ≤ (((N : ℝ) / 5) ^ (-3 : ℝ)) * ((N : ℝ) + 1) ^ 2 := by
                  apply mul_nonneg
                  · apply Real.rpow_nonneg
                    positivity
                  · positivity
                exact pow_le_pow_left₀ hAB0 hAB 2
            _ = Cerr ^ 2 * 250000 * ((M : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 * ((N : ℝ)⁻¹) ^ 2 := by ring
            _ = Cerr ^ 2 * 250000 * (M : ℝ) ^ 5 * ((N : ℝ)⁻¹) ^ 2 := by rw [hC2]
      _ = Cerr ^ 2 * 250000 * (M : ℝ) ^ 5 *
            (∑ N ∈ Finset.Icc 5 X, ((N : ℝ)⁻¹) ^ 2) := by
          rw [Finset.mul_sum]
      _ ≤ Cerr ^ 2 * 250000 * (M : ℝ) ^ 5 *
            (∑ N ∈ Finset.Icc 1 X, ((N : ℝ)⁻¹) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro N hN
            rw [Finset.mem_Icc] at hN ⊢
            omega
          · intro N _ _
            positivity
      _ ≤ Cerr ^ 2 * 250000 * (M : ℝ) ^ 5 * 2 := by
          apply mul_le_mul_of_nonneg_left (sum_inv_sq_le_two_S10 X)
          positivity
      _ = Cerr ^ 2 * 500000 * (M : ℝ) ^ 5 := by ring
  refine hsum_sq.trans ?_
  have hM5 : (M : ℝ) ^ 5 ≤ (X : ℝ) ^ (5 * ϑ) := by
    have h1 : (M : ℝ) ^ 5 ≤ R ^ 5 :=
      pow_le_pow_left₀ (Nat.cast_nonneg M) hMR 5
    have h2 : R ^ 5 = (X : ℝ) ^ (5 * ϑ) := by
      rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
      congr 1
      push_cast
      ring
    exact h1.trans_eq h2
  have hExp : (X : ℝ) ^ (5 * ϑ) ≤ (X : ℝ) ^ (3 - ϑ) := by
    apply Real.rpow_le_rpow_of_exponent_le hX1
    linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
  have hlog5 : (Real.log 2) ^ 5 ≤ (Real.log X) ^ 5 :=
    pow_le_pow_left₀ hlog2pos.le hlogX 5
  have hcomp : (X : ℝ) ^ (5 * ϑ) ≤
      (1 / (Real.log 2) ^ 5) * (X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5 := by
    have hcoef : 1 ≤ (1 / (Real.log 2) ^ 5) * (Real.log X) ^ 5 := by
      rw [one_div, inv_mul_eq_div, one_le_div (pow_pos hlog2pos 5)]
      exact hlog5
    calc (X : ℝ) ^ (5 * ϑ) ≤ (X : ℝ) ^ (3 - ϑ) := hExp
      _ = (X : ℝ) ^ (3 - ϑ) * 1 := (mul_one _).symm
      _ ≤ (X : ℝ) ^ (3 - ϑ) * ((1 / (Real.log 2) ^ 5) * (Real.log X) ^ 5) := by
          apply mul_le_mul_of_nonneg_left hcoef
          exact Real.rpow_nonneg hX0.le _
      _ = (1 / (Real.log 2) ^ 5) * (X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5 := by ring
  have hCerr2 : 0 ≤ Cerr ^ 2 * 500000 := by positivity
  calc Cerr ^ 2 * 500000 * (M : ℝ) ^ 5
      ≤ Cerr ^ 2 * 500000 * (X : ℝ) ^ (5 * ϑ) := by
        apply mul_le_mul_of_nonneg_left hM5 hCerr2
    _ ≤ Cerr ^ 2 * 500000 * ((1 / (Real.log 2) ^ 5) * (X : ℝ) ^ (3 - ϑ) *
          (Real.log X) ^ 5) := by
        apply mul_le_mul_of_nonneg_left hcomp hCerr2
    _ = Cerr ^ 2 * 500000 / (Real.log 2) ^ 5 * (X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5 := by
        field_simp [ne_of_gt (pow_pos hlog2pos 5)]
    _ ≤ Cerr ^ 2 * 500000 / (Real.log 2) ^ 5 *
          (((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ))) * (Real.log X) ^ 5 := by
        have hnonnegcoef : 0 ≤ Cerr ^ 2 * 500000 / (Real.log 2) ^ 5 := by positivity
        have hlogpow0 : 0 ≤ (Real.log X) ^ 5 := by positivity
        have hsumge : (X : ℝ) ^ (3 - ϑ) ≤
            (X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ) := by
          have : 0 ≤ (X : ℝ) ^ (13 / 5 : ℝ) := Real.rpow_nonneg hX0.le _
          linarith
        calc Cerr ^ 2 * 500000 / (Real.log 2) ^ 5 * (X : ℝ) ^ (3 - ϑ) *
              (Real.log X) ^ 5
            = (Cerr ^ 2 * 500000 / (Real.log 2) ^ 5) *
                ((X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5) := by ring
          _ ≤ (Cerr ^ 2 * 500000 / (Real.log 2) ^ 5) *
                (((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) *
                  (Real.log X) ^ 5) := by
              apply mul_le_mul_of_nonneg_left _ hnonnegcoef
              exact mul_le_mul_of_nonneg_right hsumge hlogpow0
          _ = Cerr ^ 2 * 500000 / (Real.log 2) ^ 5 *
                ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) *
                  (Real.log X) ^ 5 := by ring


/-! ## S10b helpers: Mellin integration by parts, trivial zeros, zero window count -/

private theorem mellinR_negative_bound_S10b (Ψ : ℝ → ℝ) (S C : ℝ) (hS : 0 < S)
    (hsupp : tsupport Ψ ⊆ Set.Ioi S) (hb : ∀ x, |Ψ x| ≤ C)
    (s : ℂ) (hs : s.re < 0) :
    ‖mellinR Ψ s‖ ≤ C * (-(S ^ s.re) / s.re) := by
  have heq : mellinR Ψ s = ∫ x in Set.Ioi S, (Ψ x : ℂ) * (x : ℂ) ^ (s - 1) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Set.Ioi_subset_Ioi hS.le)
    intro x hx
    have hz : Ψ x = 0 := by
      by_contra hn
      exact hx.2 (hsupp (subset_tsupport Ψ hn))
    simp [hz]
  rw [heq]
  calc
    _ ≤ ∫ x in Set.Ioi S, C * x ^ (s.re - 1) := by
      apply norm_integral_le_of_norm_le
        ((integrableOn_Ioi_rpow_of_lt (by linarith : s.re - 1 < -1) hS).const_mul C)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (hS.trans hx)]
      simpa using mul_le_mul_of_nonneg_right (hb x)
        (Real.rpow_nonneg (le_of_lt (hS.trans hx)) (s.re - 1))
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hS]
      simp

private theorem mellin_interval_parts_S10b (Ψ : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hsm : ContDiff ℝ 1 Ψ) (s : ℂ) :
    s * (∫ x in a..b, (Ψ x : ℂ) * (x : ℂ) ^ (s - 1)) =
      (Ψ b : ℂ) * (b : ℂ) ^ s - (Ψ a : ℂ) * (a : ℂ) ^ s -
        ∫ x in a..b, (↑(deriv Ψ x) : ℂ) * (x : ℂ) ^ s := by
  have hpow : ContinuousOn (fun x : ℝ => (x : ℂ) ^ s) (Set.uIcc a b) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply Complex.continuousAt_ofReal_cpow_const
    right
    have hx' : a ≤ x := (Set.uIcc_of_le hab ▸ hx).1
    exact ne_of_gt (ha.trans_le hx')
  have hpow' : ContinuousOn (fun x : ℝ => s * (x : ℂ) ^ (s - 1)) (Set.uIcc a b) := by
    apply continuousOn_const.mul
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply Complex.continuousAt_ofReal_cpow_const
    right
    have hx' : a ≤ x := (Set.uIcc_of_le hab ▸ hx).1
    exact ne_of_gt (ha.trans_le hx')
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun x => (Ψ x : ℂ)) (v := fun x : ℝ => (x : ℂ) ^ s)
    (u' := fun x => (↑(deriv Ψ x) : ℂ)) (v' := fun x : ℝ => s * (x : ℂ) ^ (s - 1))
    ((Complex.continuous_ofReal.comp hsm.continuous).continuousOn) hpow
    (fun x hx => (hsm.differentiable (by norm_num)).differentiableAt.hasDerivAt.ofReal_comp)
    (fun x hx => by
      by_cases hs : s = 0
      · subst s
        simpa using hasDerivAt_const x (1 : ℂ)
      · exact hasDerivAt_ofReal_cpow_const
          (ne_of_gt (lt_of_lt_of_le ha (by simpa [min_eq_left hab] using hx.1.le))) hs)
    ((Complex.continuous_ofReal.comp (hsm.continuous_deriv (by norm_num))).intervalIntegrable a b)
    hpow'.intervalIntegrable
  convert hh using 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  ring
/-- Repeated Mellin integration by parts on a positive interval with vanishing endpoint jets. Derived from page 27. -/
private theorem mellin_interval_iterated_parts_S10b (Ψ : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (s : ℂ) (k : ℕ)
    (hz : ∀ j < k, iteratedDeriv j Ψ a = 0 ∧ iteratedDeriv j Ψ b = 0) :
    (∏ j ∈ Finset.range k, (s + (j : ℂ))) *
        (∫ x in a..b, (Ψ x : ℂ) * (x : ℂ) ^ (s - 1)) =
      (-1 : ℂ) ^ k * ∫ x in a..b,
        (↑(iteratedDeriv k Ψ x) : ℂ) * (x : ℂ) ^ (s + (k : ℂ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsmk : ContDiff ℝ 1 (iteratedDeriv k Ψ) := by
      apply (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp _).2
      exact hsm.of_le (by exact_mod_cast le_top)
    have hk := mellin_interval_parts_S10b (iteratedDeriv k Ψ) a b ha hab hsmk (s + k)
    have hz' := hz k (Nat.lt_succ_self k)
    simp only [hz'.1, hz'.2, Complex.ofReal_zero, zero_mul, sub_self, zero_sub] at hk
    have hi := ih (fun j hj => hz j (Nat.lt_succ_of_lt hj))
    rw [Finset.prod_range_succ]
    calc
      _ = (s + k) * ((∏ j ∈ Finset.range k, (s + (j : ℂ))) *
          (∫ x in a..b, (Ψ x : ℂ) * (x : ℂ) ^ (s - 1))) := by ring
      _ = (-1 : ℂ) ^ k * ((s + k) * (∫ x in a..b,
          (↑(iteratedDeriv k Ψ x) : ℂ) * (x : ℂ) ^ (s + k - 1))) := by rw [hi]; ring
      _ = (-1 : ℂ) ^ k * (-(∫ x in a..b,
          (↑(deriv (iteratedDeriv k Ψ) x) : ℂ) * (x : ℂ) ^ (s + k))) := by rw [hk]
      _ = _ := by
        rw [pow_succ]
        simp only [iteratedDeriv_succ, Nat.cast_add, Nat.cast_one]
        rw [show s + ((k : ℂ) + 1) - 1 = s + k by ring]
        ring

/-- Restrict the Mellin integral to a positive interval containing the support. Derived from page 27. -/
private theorem mellinR_finite_interval_S10b (Ψ : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hsupp : tsupport Ψ ⊆ Set.Ioc a b) (s : ℂ) :
    mellinR Ψ s = ∫ x in a..b, (Ψ x : ℂ) * (x : ℂ) ^ (s - 1) := by
  rw [intervalIntegral.integral_of_le hab]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
  · intro x hx
    exact ha.trans hx.1
  · intro x hx
    have hz : Ψ x = 0 := by
      by_contra hn
      exact hx.2 (hsupp (subset_tsupport Ψ hn))
    simp [hz]
/-- Repeated integration by parts for the full Mellin transform shifts its argument by the derivative order. Derived from page 27. -/
private theorem mellinR_iterated_parts_S10b (Ψ : ℝ → ℝ) (S : ℝ) (hS : 0 < S)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ)
    (hcs : HasCompactSupport Ψ) (hsupp : tsupport Ψ ⊆ Set.Ioi S) (s : ℂ) (k : ℕ) :
    (∏ j ∈ Finset.range k, (s + (j : ℂ))) * mellinR Ψ s =
      (-1 : ℂ) ^ k * mellinR (iteratedDeriv k Ψ) (s + (k : ℂ)) := by
  obtain ⟨u, hu⟩ := hcs.isCompact.bddAbove
  let R := max (S + 1) (u + 1)
  have hSR : S ≤ R := by dsimp [R]; linarith [le_max_left (S + 1) (u + 1)]
  have hR : u < R := by dsimp [R]; linarith [le_max_right (S + 1) (u + 1)]
  have hd : ∀ j, tsupport (iteratedDeriv j Ψ) ⊆ tsupport Ψ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iteratedDeriv_succ]
      exact tsupport_deriv_subset.trans ih
  have hi : ∀ j, tsupport (iteratedDeriv j Ψ) ⊆ Set.Ioc S R := by
    intro j x hx
    exact ⟨hsupp (hd j hx), (hu (hd j hx)).trans hR.le⟩
  have hz : ∀ j < k, iteratedDeriv j Ψ S = 0 ∧ iteratedDeriv j Ψ R = 0 := by
    intro j hj
    constructor
    · by_contra hn
      exact lt_irrefl S (hsupp (hd j (subset_tsupport _ hn)))
    · by_contra hn
      exact (not_le_of_gt hR) (hu (hd j (subset_tsupport _ hn)))
  rw [mellinR_finite_interval_S10b Ψ S R hS hSR (by simpa using hi 0),
    mellinR_finite_interval_S10b (iteratedDeriv k Ψ) S R hS hSR (hi k)]
  exact mellin_interval_iterated_parts_S10b Ψ S R hS hSR hsm s k hz


private theorem ne_one_of_primitive_S10b {r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) (hr : r ≠ 1) : χ ≠ 1 := by
  intro h
  apply hr
  rw [DirichletCharacter.isPrimitive_def, h, DirichletCharacter.conductor_one] at hχ
  exact hχ.symm

/-- The gamma factor of a Dirichlet character is nonzero on `Re s > 0`. -/
private theorem gammaFactor_ne_zero_of_re_pos_S10b {r : ℕ} (χ : DirichletCharacter ℂ r)
    {s : ℂ} (hs : 0 < s.re) : DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with hχ | hχ
  · rw [DirichletCharacter.Even.gammaFactor_def hχ]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [DirichletCharacter.Odd.gammaFactor_def hχ]
    exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith)

/-- `Λ(s, χ) = L(s, χ) γ(s, χ)` when the gamma factor does not vanish. -/
private theorem completed_eq_L_mul_gammaFactor_S10b {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) {s : ℂ} (h : s ≠ 0 ∨ r ≠ 1)
    (hΓ : DirichletCharacter.gammaFactor χ s ≠ 0) :
    DirichletCharacter.completedLFunction χ s =
      DirichletCharacter.LFunction χ s * DirichletCharacter.gammaFactor χ s := by
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s h, div_mul_cancel₀ _ hΓ]

/-- The root number of a primitive character is nonzero. -/
private theorem rootNumber_ne_zero_S10b {r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) : DirichletCharacter.rootNumber χ ≠ 0 := by
  rcases eq_or_ne r 1 with rfl | hr
  · rw [DirichletCharacter.rootNumber_modOne]
    exact one_ne_zero
  have hne := ne_one_of_primitive_S10b hχ hr
  intro hRoot
  have h := hχ.completedLFunction_one_sub (-1 : ℂ)
  rw [hRoot, mul_zero, zero_mul] at h
  have h2 : DirichletCharacter.completedLFunction χ (2 : ℂ) = 0 := by
    convert h using 2
    ring
  have hΓ := gammaFactor_ne_zero_of_re_pos_S10b χ (s := (2 : ℂ)) (by simp)
  rw [completed_eq_L_mul_gammaFactor_S10b χ (Or.inr hr) hΓ] at h2
  exact mul_ne_zero (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne)
    (by simp)) hΓ h2

/-- Davenport ch. 9: `Λ(s, χ) ≠ 0` on `Re s ≤ 0`, away from `s = 0` unless `χ ≠ 1`. -/
private theorem completed_ne_zero_of_re_nonpos_S10b {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} (hχ : χ.IsPrimitive) {s : ℂ} (hs : s.re ≤ 0)
    (h : s ≠ 0 ∨ χ ≠ 1) : DirichletCharacter.completedLFunction χ s ≠ 0 := by
  have hfe := hχ.completedLFunction_one_sub (1 - s)
  rw [sub_sub_cancel] at hfe
  rw [hfe]
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have h1 : 0 < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have h1' : 1 - s ≠ 0 := by
    intro e
    rw [e] at h1
    simp at h1
  have hΓ := gammaFactor_ne_zero_of_re_pos_S10b (χ⁻¹) h1
  refine mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hr0))
    (rootNumber_ne_zero_S10b hχ)) ?_
  rw [completed_eq_L_mul_gammaFactor_S10b (χ⁻¹) (Or.inl h1') hΓ]
  refine mul_ne_zero (DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ⁻¹) ?_ ?_) hΓ
  · rcases h with h | h
    · right
      intro e
      exact h (by linear_combination -e)
    · left
      exact inv_ne_one.mpr h
  · simp only [Complex.sub_re, Complex.one_re]; linarith

/-- `L(s, χ) = Λ(s, χ) (Γℝ (s + a))⁻¹` off `s = 0`, for a primitive `χ` of parity `a`. -/
private theorem LFunction_eq_completed_mul_inv_S10b {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} {a : ℕ} (ha : (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1))
    {s : ℂ} (hs : s ≠ 0) :
    DirichletCharacter.LFunction χ s =
      DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ (s + a))⁻¹ := by
  rcases eq_or_ne r 1 with rfl | hr
  · have hχ1 : χ = 1 := Subsingleton.elim χ 1
    have hev : χ.Even := by rw [hχ1]; exact map_one _
    have ha0 : a = 0 := by
      rcases ha with ⟨-, h⟩ | ⟨ho, -⟩
      · exact h
      · exact absurd hev ho.not_even
    subst ha0
    rw [hχ1, DirichletCharacter.LFunction_modOne_eq,
      DirichletCharacter.completedLFunction_modOne_eq,
      riemannZeta_def_of_ne_zero hs, div_eq_mul_inv, Nat.cast_zero, add_zero]
  · have hγ : DirichletCharacter.gammaFactor χ s = Complex.Gammaℝ (s + a) := by
      rcases ha with ⟨he, rfl⟩ | ⟨ho, rfl⟩
      · rw [DirichletCharacter.Even.gammaFactor_def he]; norm_num
      · rw [DirichletCharacter.Odd.gammaFactor_def ho]; norm_num
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hr),
      div_eq_mul_inv, hγ]

/-- A zero of a primitive `L(s, χ)` with `Re ρ < 0` is a trivial zero `-a - 2k`. -/
private theorem zero_eq_trivial_of_re_neg_S10b {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} (hprim : χ.IsPrimitive) {a : ℕ}
    (ha : (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1)) {ρ : ℂ}
    (hρ : DirichletCharacter.LFunction χ ρ = 0) (hρ0 : ρ.re < 0) :
    ∃ k : ℕ, ρ = -((a : ℂ) + 2 * k) := by
  have hρne : ρ ≠ 0 := by
    intro h
    rw [h] at hρ0
    simp at hρ0
  have hγ : DirichletCharacter.gammaFactor χ ρ = 0 := by
    by_contra hγ
    have hΛ : DirichletCharacter.completedLFunction χ ρ = 0 := by
      have h := hρ
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ ρ (Or.inl hρne)] at h
      exact (div_eq_zero_iff.mp h).resolve_right hγ
    have hfe := hprim.completedLFunction_one_sub (1 - ρ)
    rw [sub_sub_cancel] at hfe
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
    have hc : (r : ℂ) ^ ((1 - ρ) - 1 / 2) * DirichletCharacter.rootNumber χ ≠ 0 :=
      mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hr0)) (rootNumber_ne_zero_S10b hprim)
    have hzero : DirichletCharacter.completedLFunction χ⁻¹ (1 - ρ) = 0 := by
      have h : (r : ℂ) ^ ((1 - ρ) - 1 / 2) * DirichletCharacter.rootNumber χ *
          DirichletCharacter.completedLFunction χ⁻¹ (1 - ρ) = 0 := by
        rw [← hfe, hΛ]
      exact (mul_eq_zero.mp h).resolve_left hc
    have h1re : 0 < (1 - ρ).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have hΓ : DirichletCharacter.gammaFactor χ⁻¹ (1 - ρ) ≠ 0 :=
      gammaFactor_ne_zero_of_re_pos_S10b (χ⁻¹) h1re
    have hL0 : DirichletCharacter.LFunction χ⁻¹ (1 - ρ) = 0 := by
      have h := hzero
      rw [completed_eq_L_mul_gammaFactor_S10b (χ⁻¹)
        (Or.inl (by intro e; rw [e] at h1re; simp at h1re)) hΓ] at h
      exact (mul_eq_zero.mp h).resolve_right hΓ
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ⁻¹)
      (Or.inr (by intro e; exact hρne (by linear_combination -e)))
      (by simp only [Complex.sub_re, Complex.one_re]; linarith) hL0
  rcases ha with ⟨he, rfl⟩ | ⟨ho, rfl⟩
  · rw [DirichletCharacter.Even.gammaFactor_def he] at hγ
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hγ
    exact ⟨n, by linear_combination hn⟩
  · rw [DirichletCharacter.Odd.gammaFactor_def ho] at hγ
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hγ
    exact ⟨n, by linear_combination hn⟩


/-- A primitive L-function has no zeros on the imaginary axis other than possibly `s = 0`. -/
private theorem LFunction_ne_zero_of_re_eq_zero_S10b {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} (hχ : χ.IsPrimitive) {ρ : ℂ} (hre : ρ.re = 0)
    (him : ρ.im ≠ 0) : DirichletCharacter.LFunction χ ρ ≠ 0 := by
  have hρne : ρ ≠ 0 := by
    intro h
    apply him
    rw [h]
    simp
  have hγ : DirichletCharacter.gammaFactor χ ρ ≠ 0 := by
    rcases χ.even_or_odd with he | ho
    · rw [DirichletCharacter.Even.gammaFactor_def he]
      intro hz
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hz
      have h2 : ρ.im = 0 := by
        have h3 := congrArg Complex.im hn
        simpa using h3
      exact him h2
    · rw [DirichletCharacter.Odd.gammaFactor_def ho]
      intro hz
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hz
      have h2 : ρ.im = 0 := by
        have h3 := congrArg Complex.im hn
        simpa using h3
      exact him h2
  intro hL
  have hΛ : DirichletCharacter.completedLFunction χ ρ = 0 := by
    have h := hL
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ ρ (Or.inl hρne)] at h
    exact (div_eq_zero_iff.mp h).resolve_right hγ
  have hfe := hχ.completedLFunction_one_sub (1 - ρ)
  rw [sub_sub_cancel] at hfe
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hc : (r : ℂ) ^ ((1 - ρ) - 1 / 2) * DirichletCharacter.rootNumber χ ≠ 0 :=
    mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hr0)) (rootNumber_ne_zero_S10b hχ)
  have hzero : DirichletCharacter.completedLFunction χ⁻¹ (1 - ρ) = 0 := by
    have h : (r : ℂ) ^ ((1 - ρ) - 1 / 2) * DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction χ⁻¹ (1 - ρ) = 0 := by
      rw [← hfe, hΛ]
    exact (mul_eq_zero.mp h).resolve_left hc
  have h1re : 0 < (1 - ρ).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hΓ : DirichletCharacter.gammaFactor χ⁻¹ (1 - ρ) ≠ 0 :=
    gammaFactor_ne_zero_of_re_pos_S10b (χ⁻¹) h1re
  have hL0 : DirichletCharacter.LFunction χ⁻¹ (1 - ρ) = 0 := by
    have h := hzero
    rw [completed_eq_L_mul_gammaFactor_S10b (χ⁻¹)
      (Or.inl (by intro e; rw [e] at h1re; simp at h1re)) hΓ] at h
    exact (mul_eq_zero.mp h).resolve_right hΓ
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ⁻¹)
    (Or.inr (by intro e; exact hρne (by linear_combination -e)))
    (by simp only [Complex.sub_re, Complex.one_re]; linarith) hL0

/-- An odd primitive `L`-function does not vanish at `s = 0`. -/
private theorem LFunction_ne_zero_zero_odd_S10b {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} (hχ : χ.IsPrimitive) (ho : χ.Odd) :
    DirichletCharacter.LFunction χ 0 ≠ 0 := by
  rcases eq_or_ne r 1 with hr | hr
  · subst hr
    have h1 : χ = 1 := Subsingleton.elim χ 1
    rw [h1, DirichletCharacter.LFunction_modOne_eq, riemannZeta_zero]
    norm_num
  have hne : χ ≠ 1 := ne_one_of_primitive_S10b hχ hr
  have hψ : ContinuousAt (fun s : ℂ => (Complex.Gammaℝ (s + ((1 : ℕ) : ℂ)))⁻¹) 0 :=
    (Complex.differentiable_Gammaℝ_inv.continuous.comp
      (by fun_prop : Continuous fun s : ℂ => s + ((1 : ℕ) : ℂ))).continuousAt
  have hΛc : ContinuousAt (DirichletCharacter.completedLFunction χ) 0 :=
    (DirichletCharacter.differentiable_completedLFunction hne 0).continuousAt
  have hLc : ContinuousAt (DirichletCharacter.LFunction χ) 0 :=
    (DirichletCharacter.differentiable_LFunction hne 0).continuousAt
  have hEqP : DirichletCharacter.LFunction χ =ᶠ[𝓝[≠] 0]
      fun s => DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ (s + ((1 : ℕ) : ℂ)))⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact LFunction_eq_completed_mul_inv_S10b (a := 1) (Or.inr ⟨ho, rfl⟩) hs
  have hgp : Tendsto (fun s : ℂ => DirichletCharacter.completedLFunction χ s *
      (Complex.Gammaℝ (s + ((1 : ℕ) : ℂ)))⁻¹) (𝓝[≠] 0)
      (𝓝 (DirichletCharacter.completedLFunction χ 0 * (Complex.Gammaℝ (0 + ((1 : ℕ) : ℂ)))⁻¹)) :=
    (hΛc.mul hψ).mono_left nhdsWithin_le_nhds
  have hLp : Tendsto (DirichletCharacter.LFunction χ) (𝓝[≠] 0)
      (𝓝 (DirichletCharacter.completedLFunction χ 0 * (Complex.Gammaℝ (0 + ((1 : ℕ) : ℂ)))⁻¹)) :=
    hgp.congr' hEqP.symm
  have hL2 : Tendsto (DirichletCharacter.LFunction χ) (𝓝[≠] 0)
      (𝓝 (DirichletCharacter.LFunction χ 0)) := hLc.mono_left nhdsWithin_le_nhds
  have hval : DirichletCharacter.LFunction χ 0 =
      DirichletCharacter.completedLFunction χ 0 * (Complex.Gammaℝ (0 + ((1 : ℕ) : ℂ)))⁻¹ :=
    tendsto_nhds_unique hL2 hLp
  rw [hval]
  have hg : (Complex.Gammaℝ (0 + ((1 : ℕ) : ℂ)))⁻¹ ≠ 0 := by
    have h1 : (0 + ((1 : ℕ) : ℂ)) = 1 := by norm_num
    rw [h1, Complex.Gammaℝ_one]
    norm_num
  exact mul_ne_zero (completed_ne_zero_of_re_nonpos_S10b hχ le_rfl (Or.inr hne)) hg

/-- A zero of a primitive `L`-function in the closed half-plane `Re <= 0` is a trivial zero
`-a - 2k` of the parity `a` of the character. -/
private theorem zero_eq_trivial_of_re_nonpos_S10b {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} (hprim : χ.IsPrimitive) {a : ℕ}
    (ha : (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1)) {ρ : ℂ}
    (hρ : DirichletCharacter.LFunction χ ρ = 0) (hre : ρ.re ≤ 0) :
    ∃ k : ℕ, ρ = -((a : ℂ) + 2 * k) := by
  rcases lt_or_eq_of_le hre with h | h
  · exact zero_eq_trivial_of_re_neg_S10b hprim ha hρ h
  · by_cases him : ρ.im = 0
    · have hρz : ρ = 0 := by
        refine Complex.ext ?_ ?_
        · rw [h]
          simp
        · simpa using him
      rcases ha with ⟨he, rfl⟩ | ⟨ho, h1⟩
      · exact ⟨0, by rw [hρz]; norm_num⟩
      · subst h1
        rw [hρz] at hρ
        exact absurd hρ (LFunction_ne_zero_zero_odd_S10b hprim ho)
    · exact absurd hρ (LFunction_ne_zero_of_re_eq_zero_S10b hprim h him)

/-- The Gamma recurrence iterated, valid at the poles as well. -/
private theorem inv_Gamma_eq_prod_S10b (k : ℕ) (w : ℂ) :
    (Complex.Gamma w)⁻¹ = (∏ j ∈ Finset.range (k + 1), (w + (j : ℂ))) *
      (Complex.Gamma (w + ((k : ℂ) + 1)))⁻¹ := by
  induction k with
  | zero =>
      simp only [zero_add, Finset.range_one, Finset.prod_singleton, Nat.cast_zero, add_zero]
      exact Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one w
  | succ k ih =>
      rw [ih, Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (w + ((k : ℂ) + 1)),
        Finset.prod_range_succ _ (k + 1)]
      have e : w + ((k : ℂ) + 1) + 1 = w + (((k + 1 : ℕ) : ℂ) + 1) := by push_cast; ring
      rw [e]
      push_cast
      ring

/-- The trivial-zero factorization `L(s, χ) = (s + a + 2k) v(s)` with `v` analytic and
`v(-a - 2k) ≠ 0`, for primitive `χ` of parity `a` and `a + 2k ≠ 0`. -/
private theorem trivial_factor_S10b {r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r}
    {a : ℕ} (ha : (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1))
    (hLid : ∀ s : ℂ, s ≠ 0 → DirichletCharacter.LFunction χ s =
      DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ (s + a))⁻¹)
    (k : ℕ)
    (hΛa : AnalyticAt ℂ (DirichletCharacter.completedLFunction χ) (-((a : ℂ) + 2 * k)))
    (hΛne : ∀ s : ℂ, s.re ≤ 0 → s ≠ 0 → DirichletCharacter.completedLFunction χ s ≠ 0)
    (hk : a + 2 * k ≠ 0) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v (-((a : ℂ) + 2 * k)) ∧ v (-((a : ℂ) + 2 * k)) ≠ 0 ∧
      ∀ s, s ≠ 0 → DirichletCharacter.LFunction χ s = (s + ((a : ℂ) + 2 * k)) * v s := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨(DirichletCharacter.completedLFunction χ) * fun s : ℂ =>
      ((π : ℂ) ^ ((s + a) / 2) * ((∏ j ∈ Finset.range k, ((s + a) / 2 + (j : ℂ))) *
        ((1 / 2) * (Complex.Gamma ((s + a) / 2 + ((k : ℂ) + 1)))⁻¹))), ?_, ?_, ?_⟩
  · have h1 : Differentiable ℂ fun s : ℂ => (s + a) / 2 := by fun_prop
    have hgd : Differentiable ℂ (fun s : ℂ => (π : ℂ) ^ ((s + a) / 2) *
        ((∏ j ∈ Finset.range k, ((s + a) / 2 + (j : ℂ))) *
          ((1 / 2) * (Complex.Gamma ((s + a) / 2 + ((k : ℂ) + 1)))⁻¹))) := by
      refine (h1.const_cpow (Or.inl hπ)).mul ?_
      refine (Differentiable.fun_finsetProd (u := Finset.range k)
        (f := fun j (s : ℂ) => ((s + a) / 2 + (j : ℂ))) (fun j _ => by fun_prop)).mul ?_
      exact (Complex.differentiable_one_div_Gamma.comp (h1.add_const _)).const_mul _
    exact hΛa.mul (hgd.analyticAt _)
  · have hre : (-((a : ℂ) + 2 * k)).re ≤ 0 := by
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [show -((a : ℂ) + 2 * k) = ((-((a : ℝ) + 2 * k) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
      linarith
    have hne0 : -((a : ℂ) + 2 * k) ≠ 0 := by
      intro h
      apply hk
      have hr : ((a : ℝ) + 2 * k) = 0 := by
        have h' := congrArg Complex.re h
        rw [show -((a : ℂ) + 2 * k) = ((-((a : ℝ) + 2 * k) : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re] at h'
        simp only [Complex.zero_re] at h'
        linarith
      have h2 : ((a + 2 * k : ℕ) : ℝ) = 0 := by push_cast; linarith
      exact_mod_cast h2
    have hΛ := hΛne (-((a : ℂ) + 2 * k)) hre hne0
    have hw : (-((a : ℂ) + 2 * k) + a) / 2 = -(k : ℂ) := by push_cast; ring
    refine mul_ne_zero hΛ (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hπ)) ?_)
    refine mul_ne_zero ?_ ?_
    · rw [Finset.prod_ne_zero_iff]
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      intro h
      have h2 : ((j : ℂ) - (k : ℂ)) = 0 := by linear_combination h
      have h3 : (j : ℂ) = (k : ℂ) := by linear_combination h2
      have h4 : j = k := Nat.cast_injective h3
      omega
    · have hΓ1 : Complex.Gamma ((-((a : ℂ) + 2 * k) + a) / 2 + ((k : ℂ) + 1)) = 1 := by
        rw [hw]; norm_num
      rw [hΓ1]
      norm_num
  · intro s hs
    simp only [Pi.mul_apply]
    rw [hLid s hs, Complex.Gammaℝ_def, mul_inv, ← Complex.cpow_neg,
      show -(-(s + a) / 2) = (s + a) / 2 by ring, inv_Gamma_eq_prod_S10b k ((s + a) / 2),
      Finset.prod_range_succ]
    push_cast
    ring

/-- The trivial zeros are simple: `mult χ (-a - 2k) = 1` for `a + 2k ≠ 0`. -/
private theorem mult_trivial_S10b {r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r}
    {a : ℕ} (ha : (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1))
    (hLid : ∀ s : ℂ, s ≠ 0 → DirichletCharacter.LFunction χ s =
      DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ (s + a))⁻¹)
    (k : ℕ)
    (hΛa : AnalyticAt ℂ (DirichletCharacter.completedLFunction χ) (-((a : ℂ) + 2 * k)))
    (hΛne : ∀ s : ℂ, s.re ≤ 0 → s ≠ 0 → DirichletCharacter.completedLFunction χ s ≠ 0)
    (hLan : ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (DirichletCharacter.LFunction χ) s)
    (hk : a + 2 * k ≠ 0) :
    mult χ (-((a : ℂ) + 2 * k)) = 1 := by
  obtain ⟨v, hvd, hv0, hveq⟩ := trivial_factor_S10b ha hLid k hΛa hΛne hk
  set p : ℂ := -((a : ℂ) + 2 * k) with hp
  have hre : p.re = -((a : ℝ) + 2 * k) := by
    rw [hp, show -((a : ℂ) + 2 * k) = ((-((a : ℝ) + 2 * k) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  have hp1 : p ≠ 1 := by
    intro h
    have h' := congrArg Complex.re h
    rw [hre, Complex.one_re] at h'
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hp0 : p ≠ 0 := by
    intro h
    apply hk
    have h' := congrArg Complex.re h
    rw [hre, Complex.zero_re] at h'
    have h2 : ((a + 2 * k : ℕ) : ℝ) = 0 := by push_cast; linarith
    exact_mod_cast h2
  have hLana : AnalyticAt ℂ (DirichletCharacter.LFunction χ) p := hLan p hp1
  have hp' : p + ((a : ℂ) + 2 * k) = 0 := by rw [hp]; ring
  have hLp : DirichletCharacter.LFunction χ p = 0 := by
    rw [hveq p hp0, hp']; ring
  have hev : DirichletCharacter.LFunction χ =ᶠ[nhds p]
      fun s => (s + ((a : ℂ) + 2 * k)) * v s := by
    filter_upwards [isOpen_ne.mem_nhds hp0] with s hs
    exact hveq s hs
  have ho : analyticOrderAt (DirichletCharacter.LFunction χ) p = ((1 : ℕ) : ℕ∞) := by
    rw [hLana.analyticOrderAt_eq_natCast]
    refine ⟨v, by rwa [hp], by rwa [hp], ?_⟩
    filter_upwards [isOpen_ne.mem_nhds hp0] with s hs
    rw [hveq s hs, hp]
    simp only [pow_one, smul_eq_mul]
    ring
  simp [mult, analyticOrderNatAt, ho]

/-- Davenport chapter 19, the Gamma factor has no zero in the right half plane. -/
private theorem gamma_factor_ne_zero_S10b {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) : χ.gammaFactor s ≠ 0 := by
  classical
  unfold DirichletCharacter.gammaFactor
  split_ifs
  · exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.one_re]
    linarith

/-- Davenport chapter 19, reflection of a primitive strip zero to the inverse character. -/
private theorem primitive_zero_reflection_S10b {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {ρ : ℂ} (hρ : DirichletCharacter.LFunction χ ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    DirichletCharacter.LFunction χ⁻¹ (1 - ρ) = 0 := by
  have hρ0 : ρ ≠ 0 := by
    intro h
    simpa [h] using h0
  have hc : DirichletCharacter.completedLFunction χ ρ = 0 := by
    have h := χ.LFunction_eq_completed_div_gammaFactor ρ (Or.inl hρ0)
    rw [hρ] at h
    exact (div_eq_zero_iff).mp h.symm |>.resolve_right (gamma_factor_ne_zero_S10b χ h0)
  have hi : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hχ
  have he := hi.completedLFunction_one_sub ρ
  simp only [inv_inv, hc, mul_zero] at he
  have hr : 1 - ρ ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at this
    linarith
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ _ (Or.inl hr), he, zero_div]

/-- Removing Euler factors adds no zeros in the open right half plane. -/
private theorem character_euler_factor_ne_S10b {r : ℕ} (χ : DirichletCharacter ℂ r)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - χ (p : ZMod r) * (p : ℂ) ^ (-s) ≠ 0 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hn : ‖χ (p : ZMod r) * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.neg_re]
    calc
      _ ≤ 1 * (p : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right
        (DirichletCharacter.norm_le_one χ _) (by positivity)
      _ < 1 := by
        rw [one_mul]
        exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  intro hz
  have hh : χ (p : ZMod r) * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hz).symm
  rw [hh, norm_one] at hn
  exact (lt_irrefl 1) hn

/-- The complete imprimitive Euler product is nonzero in the open right half plane. -/
private theorem character_euler_product_ne_S10b {r : ℕ} (χ : DirichletCharacter ℂ r)
    (q : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (∏ p ∈ q.primeFactors, (1 - χ (p : ZMod r) * (p : ℂ) ^ (-s))) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact character_euler_factor_ne_S10b χ (Nat.prime_of_mem_primeFactors hp) hs

/-- Inducing a character preserves every zero in the open critical strip. -/
private theorem character_zero_changeLevel_S10b {r q : ℕ} [NeZero r] [NeZero q]
    (hd : r ∣ q) (χ : DirichletCharacter ℂ r) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    DirichletCharacter.LFunction (DirichletCharacter.changeLevel hd χ) s = 0 ↔
      DirichletCharacter.LFunction χ s = 0 := by
  have hs : s ≠ 1 := by intro h; simp [h] at hs1
  rw [DirichletCharacter.LFunction_changeLevel hd χ (Or.inr hs),
    mul_eq_zero, or_iff_left (character_euler_product_ne_S10b χ q hs0)]

/-- Inducing a character preserves analytic multiplicities in the open critical strip. -/
private theorem character_mult_changeLevel_S10b {r q : ℕ} [NeZero r] [NeZero q]
    (hd : r ∣ q) (χ : DirichletCharacter ℂ r) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    mult (DirichletCharacter.changeLevel hd χ) s = mult χ s := by
  let P : ℂ → ℂ := fun z => ∏ p ∈ q.primeFactors,
    (1 - χ (p : ZMod r) * (p : ℂ) ^ (-z))
  have hs : s ≠ 1 := by intro h; simp [h] at hs1
  have hP : AnalyticAt ℂ P s := by
    apply Finset.analyticAt_fun_prod
    intro p hp
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hps : (p : ℂ) ∈ Complex.slitPlane := Complex.natCast_mem_slitPlane.mpr
      (Nat.prime_of_mem_primeFactors hp).ne_zero
    fun_prop
  have hL : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s := by
    apply DifferentiableOn.analyticAt (s := {1}ᶜ) _
      (isOpen_compl_singleton.mem_nhds hs)
    intro z hz
    exact (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz)).differentiableWithinAt
  have he : DirichletCharacter.LFunction (DirichletCharacter.changeLevel hd χ) =ᶠ[nhds s]
      (fun z => DirichletCharacter.LFunction χ z * P z) := by
    filter_upwards [eventually_ne_nhds hs] with z hz
    exact DirichletCharacter.LFunction_changeLevel hd χ (Or.inr hz)
  unfold mult analyticOrderNatAt
  congr 1
  rw [analyticOrderAt_congr he]
  change analyticOrderAt (DirichletCharacter.LFunction χ * P) s = _
  have hP0 : P s ≠ 0 := character_euler_product_ne_S10b χ q hs0
  have hPo : analyticOrderAt P s = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hP0)
  rw [analyticOrderAt_mul hL hP, hPo, add_zero]


/-- Davenport chapter 9, the Gamma factor of the functional equation is analytic in the right
half plane. Used for P0029 page 11 display 3.7. -/
private theorem gamma_factor_analyticAt_S10b {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ χ.gammaFactor s := by
  classical
  have hinv : AnalyticAt ℂ (fun z => (χ.gammaFactor z)⁻¹) s := by
    apply Differentiable.analyticAt
    unfold DirichletCharacter.gammaFactor
    split_ifs
    · exact Complex.differentiable_Gammaℝ_inv
    · exact Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  have h := hinv.inv (inv_ne_zero (gamma_factor_ne_zero_S10b χ hs))
  have he : (fun z => (χ.gammaFactor z)⁻¹)⁻¹ = χ.gammaFactor := by
    funext z
    simp only [Pi.inv_apply, inv_inv]
  rwa [he] at h

/-- Davenport chapter 9, the functional equation of a primitive character, read as one
inequality of analytic orders: the order of L(s, χ) at a strip point ρ is at most the order
of L(s, χ⁻¹) at 1 - ρ. Used for P0029 page 11 display 3.7. -/
private theorem primitive_order_reflection_le_S10b {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≤
      analyticOrderAt (DirichletCharacter.LFunction χ⁻¹) (1 - ρ) := by
  have hi : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hχ
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let H : ℂ → ℂ := fun s => (q : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ⁻¹ *
    χ.gammaFactor s * (χ⁻¹.gammaFactor (1 - s))⁻¹
  have hρ1 : ρ ≠ 1 := by intro h; simp [h] at h1
  -- analyticity of the multiplier
  have hH : AnalyticAt ℂ H ρ := by
    have hpow : AnalyticAt ℂ (fun s : ℂ => (q : ℂ) ^ (s - 1 / 2)) ρ := by
      apply Differentiable.analyticAt
      intro s
      exact (differentiableAt_id.sub_const _).const_cpow (Or.inl hq)
    have hg2 : AnalyticAt ℂ (fun s : ℂ => (χ⁻¹.gammaFactor (1 - s))⁻¹) ρ := by
      classical
      apply Differentiable.analyticAt
      unfold DirichletCharacter.gammaFactor
      split_ifs
      · exact Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.const_sub 1)
      · exact Complex.differentiable_Gammaℝ_inv.comp
          ((differentiable_id.const_sub 1).add_const 1)
    exact ((hpow.mul analyticAt_const).mul (gamma_factor_analyticAt_S10b χ h0)).mul hg2
  -- analyticity of the L function
  have hL : AnalyticAt ℂ (DirichletCharacter.LFunction χ) ρ := by
    have hd : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {(1 : ℂ)}ᶜ := fun s hs =>
      (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl hs)).differentiableWithinAt
    exact hd.analyticAt (isOpen_compl_singleton.mem_nhds hρ1)
  -- the functional equation near ρ
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hev : (DirichletCharacter.LFunction χ⁻¹ ∘ fun s : ℂ => 1 - s) =ᶠ[𝓝 ρ]
      H * DirichletCharacter.LFunction χ := by
    filter_upwards [hopen.mem_nhds (show ρ ∈ {s : ℂ | 0 < s.re ∧ s.re < 1} from ⟨h0, h1⟩)]
      with s hs
    have hs0 : s ≠ 0 := by
      intro h
      have := hs.1
      simp [h] at this
    have hr : 1 - s ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at this
      linarith [hs.2]
    have hg := gamma_factor_ne_zero_S10b χ hs.1
    have hc : DirichletCharacter.completedLFunction χ s =
        DirichletCharacter.LFunction χ s * χ.gammaFactor s := by
      rw [χ.LFunction_eq_completed_div_gammaFactor s (Or.inl hs0), div_mul_cancel₀ _ hg]
    have he := hi.completedLFunction_one_sub s
    rw [inv_inv] at he
    simp only [Function.comp_apply, Pi.mul_apply, H]
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ _ (Or.inl hr), he, hc,
      div_eq_mul_inv]
    ring
  have hcomp : analyticOrderAt (DirichletCharacter.LFunction χ⁻¹ ∘ fun s : ℂ => 1 - s) ρ =
      analyticOrderAt (DirichletCharacter.LFunction χ⁻¹) (1 - ρ) := by
    have hg : AnalyticAt ℂ (fun s : ℂ => 1 - s) ρ :=
      (differentiable_id.const_sub (1 : ℂ)).analyticAt ρ
    have hd : deriv (fun s : ℂ => 1 - s) ρ ≠ 0 := by
      rw [deriv_const_sub, deriv_id'']
      norm_num
    exact analyticOrderAt_comp_of_deriv_ne_zero hg hd
  rw [← hcomp, analyticOrderAt_congr hev, analyticOrderAt_mul hH hL]
  exact le_add_self

/-- Davenport chapter 9, the functional equation of a primitive character keeps the
multiplicity of a zero in the open critical strip: the multiplicity of L(s, χ⁻¹) at 1 - ρ
equals the multiplicity of L(s, χ) at ρ. This covers the trivial character of level 1, the
Riemann zeta function. Used for P0029 page 11 display 3.7. -/
private theorem primitive_mult_reflection_S10b {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    mult χ⁻¹ (1 - ρ) = mult χ ρ := by
  have hi : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hχ
  have ha := primitive_order_reflection_le_S10b χ hχ h0 h1
  have hb := primitive_order_reflection_le_S10b χ⁻¹ hi
    (ρ := 1 - ρ) (by simp only [Complex.sub_re, Complex.one_re]; linarith)
    (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  rw [inv_inv, sub_sub_cancel] at hb
  unfold mult analyticOrderNatAt
  rw [le_antisymm hb ha]

/-- Davenport chapter 9 with the Euler factors of chapter 5: a character induced from a
primitive one keeps strip multiplicities under ρ ↦ 1 - ρ. Used for P0029 page 11
display 3.7. -/
private theorem induced_mult_reflection_S10b {r q : ℕ} [NeZero r] [NeZero q] (hd : r ∣ q)
    (ψ : DirichletCharacter ℂ r) (hψ : ψ.IsPrimitive)
    {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    mult (DirichletCharacter.changeLevel hd ψ)⁻¹ (1 - ρ) =
      mult (DirichletCharacter.changeLevel hd ψ) ρ := by
  have h0' : 0 < (1 - ρ).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have h1' : (1 - ρ).re < 1 := by simp only [Complex.sub_re, Complex.one_re]; linarith
  rw [← map_inv, character_mult_changeLevel_S10b hd ψ⁻¹ h0' h1',
    character_mult_changeLevel_S10b hd ψ h0 h1]
  exact primitive_mult_reflection_S10b ψ hψ h0 h1

/-- Davenport chapter 9, the functional equation keeps the multiplicity of a zero in the
open critical strip for every Dirichlet character, by passing to the primitive character
that induces it. Used for P0029 page 11 display 3.7. -/
private theorem character_mult_reflection_S10b {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    mult χ⁻¹ (1 - ρ) = mult χ ρ := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hd := χ.conductor_dvd_level
  have h := induced_mult_reflection_S10b hd χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive h0 h1
  simpa only [χ.changeLevel_primitiveCharacter] using h

/-- Davenport chapter 9, a zero of L(s, χ) in the open critical strip reflects to a zero of
L(s, χ⁻¹) at 1 - ρ, for every Dirichlet character. Used for P0029 page 11 display 3.7. -/
private theorem character_zero_reflection_S10b {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {ρ : ℂ}
    (hρ : DirichletCharacter.LFunction χ ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    DirichletCharacter.LFunction χ⁻¹ (1 - ρ) = 0 := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hd := χ.conductor_dvd_level
  have h0' : 0 < (1 - ρ).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have h1' : (1 - ρ).re < 1 := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hz : DirichletCharacter.LFunction χ.primitiveCharacter ρ = 0 := by
    have h : DirichletCharacter.LFunction χ ρ = 0 ↔
        DirichletCharacter.LFunction χ.primitiveCharacter ρ = 0 := by
      simpa only [χ.changeLevel_primitiveCharacter] using
        character_zero_changeLevel_S10b hd χ.primitiveCharacter h0 h1
    exact h.mp hρ
  have hr := primitive_zero_reflection_S10b χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive hz h0 h1
  have h := (character_zero_changeLevel_S10b hd χ.primitiveCharacter⁻¹ h0' h1').mpr hr
  rw [map_inv] at h
  simpa only [χ.changeLevel_primitiveCharacter] using h


/-- P0029 page 11 display 3.7, Davenport chapter 16: the Jensen count of zeros with
`1/2 ≤ Re ρ < 1` and ordinate within one half of `τ`, with multiplicity, for every character
of level `q`. A principal character is induced from the modulus one character, whose
`L` function is the Riemann zeta function, and inducing keeps strip zeros and
multiplicities. -/
private theorem right_half_window_count_S10b {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ)
    (s : Finset ℂ) (hs : ∀ ρ ∈ s, ρ ∈ LeanLab.PNTPort.DirichletZF.U1482.RW (DirichletCharacter.LFunction χ) τ) :
    ∑ ρ ∈ s, (mult χ ρ : ℝ) ≤
      Real.log (24 * LeanLab.PNTPort.DirichletZF.Z * q * (|τ| + 4) ^ 2) / Real.log (7 / 6) := by
  by_cases hχ : χ = 1
  · have hd : 1 ∣ q := one_dvd q
    have hχ' : χ = DirichletCharacter.changeLevel hd (1 : DirichletCharacter ℂ 1) := by
      rw [hχ, DirichletCharacter.changeLevel_one]
    have hpos : ∀ ρ ∈ s, 0 < ρ.re ∧ ρ.re < 1 := by
      intro ρ hρ
      obtain ⟨-, h0, h1, -⟩ := hs ρ hρ
      exact ⟨by linarith, h1⟩
    have hsum : ∑ ρ ∈ s, (mult χ ρ : ℝ) =
        ∑ ρ ∈ s, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      obtain ⟨h0, h1⟩ := hpos ρ hρ
      rw [hχ', character_mult_changeLevel_S10b hd (1 : DirichletCharacter ℂ 1) h0 h1]
      unfold mult
      rw [DirichletCharacter.LFunction_modOne_eq]
    have hmem : ∀ ρ ∈ s, ρ ∈ LeanLab.PNTPort.DirichletZF.U1482.RW riemannZeta τ := by
      intro ρ hρ
      obtain ⟨hz, h0, h1, hi⟩ := hs ρ hρ
      obtain ⟨hp0, hp1⟩ := hpos ρ hρ
      refine ⟨?_, h0, h1, hi⟩
      rw [hχ'] at hz
      have := (character_zero_changeLevel_S10b hd (1 : DirichletCharacter ℂ 1) hp0 hp1).mp hz
      rwa [DirichletCharacter.LFunction_modOne_eq] at this
    rw [hsum]
    refine ((LeanLab.PNTPort.DirichletZF.U1482.rw_count_zeta τ).2 s hmem).trans ?_
    have hZ := LeanLab.PNTPort.DirichletZF.Z_pos
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hl : (0 : ℝ) < Real.log (7 / 6) := Real.log_pos (by norm_num)
    apply div_le_div_of_nonneg_right _ hl.le
    apply Real.log_le_log (by positivity)
    have hp : (0 : ℝ) ≤ 24 * LeanLab.PNTPort.DirichletZF.Z * (|τ| + 4) ^ 2 := by positivity
    nlinarith
  · exact (LeanLab.PNTPort.DirichletZF.U1482.rw_count_L hχ τ).2 s hs

/-- Absorbing the Jensen bound into a multiple of `log (q (|t| + 2))`, using `1 ≤ q` and
`2 ≤ q (|t| + 2)`. Arithmetic behind P0029 page 11 display 3.7. -/
private theorem right_window_absorb_S10b {q : ℕ} [NeZero q] {t τ : ℝ} (hτ : |τ| ≤ |t| + 1 / 2) :
    Real.log (24 * LeanLab.PNTPort.DirichletZF.Z * q * (|τ| + 4) ^ 2) / Real.log (7 / 6) ≤
      ((Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2) / Real.log (7 / 6)) *
        Real.log ((q : ℝ) * (|t| + 2)) := by
  have hZ1 := LeanLab.PNTPort.DirichletZF.one_le_Z
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have ht := abs_nonneg t
  have hτ0 := abs_nonneg τ
  have hl : (0 : ℝ) < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set x : ℝ := (q : ℝ) * (|t| + 2) with hx
  have hx2 : 2 ≤ x := by nlinarith
  have hlx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlZ : 0 ≤ Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) := Real.log_nonneg (by linarith)
  have hle : 24 * LeanLab.PNTPort.DirichletZF.Z * q * (|τ| + 4) ^ 2 ≤ 216 * LeanLab.PNTPort.DirichletZF.Z * x ^ 2 := by
    have h1 : (|τ| + 4) ^ 2 ≤ (3 * (|t| + 2)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : (q : ℝ) * (|τ| + 4) ^ 2 ≤ 9 * x ^ 2 := by
      have h3 : (q : ℝ) * (|τ| + 4) ^ 2 ≤ (q : ℝ) * (3 * (|t| + 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h4 : (q : ℝ) * (3 * (|t| + 2)) ^ 2 ≤ (q : ℝ) ^ 2 * (3 * (|t| + 2)) ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      have h5 : (q : ℝ) ^ 2 * (3 * (|t| + 2)) ^ 2 = 9 * x ^ 2 := by rw [hx]; ring
      linarith
    have h6 : 24 * LeanLab.PNTPort.DirichletZF.Z * q * (|τ| + 4) ^ 2 = 24 * LeanLab.PNTPort.DirichletZF.Z * ((q : ℝ) * (|τ| + 4) ^ 2) := by ring
    rw [h6]
    have : 24 * LeanLab.PNTPort.DirichletZF.Z * ((q : ℝ) * (|τ| + 4) ^ 2) ≤ 24 * LeanLab.PNTPort.DirichletZF.Z * (9 * x ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have hlog : Real.log (24 * LeanLab.PNTPort.DirichletZF.Z * q * (|τ| + 4) ^ 2) ≤
      (Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2) * Real.log x := by
    calc Real.log (24 * LeanLab.PNTPort.DirichletZF.Z * q * (|τ| + 4) ^ 2) ≤ Real.log (216 * LeanLab.PNTPort.DirichletZF.Z * x ^ 2) :=
          Real.log_le_log (by positivity) hle
      _ = Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) + 2 * Real.log x := by
          rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; norm_num
      _ ≤ Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 * Real.log x + 2 * Real.log x := by
          have : Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) = Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 * Real.log 2 := by
            field_simp
          have h7 : Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 * Real.log 2 ≤
              Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 * Real.log x :=
            mul_le_mul_of_nonneg_left hlx (by positivity)
          linarith
      _ = (Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2) * Real.log x := by ring
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hlog hl.le

/-- P0029 page 11 display 3.7, the right half of the zero count that the survey uses without
stating it, from Davenport, Multiplicative Number Theory, chapter 16: the zeros of
`L (s, χ)` with `1/2 ≤ Re ρ < 1` and ordinate within one of `t`, counted with multiplicity,
number at most a constant times `log (q (|t| + 2))`. Every character is covered, principal
or not. The window of half width one is split at `t` into two windows of half width one
half, each counted by Jensen's formula. -/
private theorem right_window_count_S10b :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
      (Z : Finset ℂ),
      (∀ ρ ∈ Z, DirichletCharacter.LFunction χ ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧
        |ρ.im - t| ≤ 1) →
      ∑ ρ ∈ Z, (mult χ ρ : ℝ) ≤ A * Real.log ((q : ℝ) * (|t| + 2)) := by
  have hZ1 := LeanLab.PNTPort.DirichletZF.one_le_Z
  have hl : (0 : ℝ) < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlZ : 0 ≤ Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) :=
    Real.log_nonneg (by linarith)
  refine ⟨2 * ((Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2) /
    Real.log (7 / 6)), by positivity, ?_⟩
  intro q _ χ t S hS
  have h1 : ∑ ρ ∈ S with ρ.im ≤ t, (mult χ ρ : ℝ) ≤
      ((Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2) /
        Real.log (7 / 6)) * Real.log ((q : ℝ) * (|t| + 2)) := by
    refine (right_half_window_count_S10b χ (t - 1 / 2) _ ?_).trans
      (right_window_absorb_S10b ?_)
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ
      obtain ⟨hz, h0, h1, hi⟩ := hS ρ hρ.1
      refine ⟨hz, h0, h1, ?_⟩
      have := abs_le.mp hi
      rw [abs_le]; constructor <;> linarith [hρ.2]
    · have := abs_sub t (1 / 2)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
      exact this
  have h2 : ∑ ρ ∈ S with ¬ ρ.im ≤ t, (mult χ ρ : ℝ) ≤
      ((Real.log (216 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2) /
        Real.log (7 / 6)) * Real.log ((q : ℝ) * (|t| + 2)) := by
    refine (right_half_window_count_S10b χ (t + 1 / 2) _ ?_).trans
      (right_window_absorb_S10b ?_)
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ
      obtain ⟨hz, h0, h1, hi⟩ := hS ρ hρ.1
      refine ⟨hz, h0, h1, ?_⟩
      have := abs_le.mp hi
      have h3 := not_le.mp hρ.2
      rw [abs_le]; constructor <;> linarith
    · have := abs_add_le t (1 / 2)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
      exact this
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun ρ : ℂ => ρ.im ≤ t)
    (fun ρ => (mult χ ρ : ℝ))
  linarith


/-- P0029 page 11 display 3.7, the left half of the zero count, from Davenport chapter 9:
the zeros of `L (s, χ)` with `0 < Re ρ < 1/2` and ordinate within one of `t` are carried by
`ρ ↦ 1 - ρ`, injectively and with the same multiplicity, to zeros of `L (s, χ⁻¹)` with
`1/2 ≤ Re < 1` and ordinate within one of `-t`, so any bound for the right half of the
inverse character at `-t` bounds them. -/
private theorem left_window_reflect_S10b {A : ℝ}
    (hA : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (Z : Finset ℂ),
      (∀ ρ ∈ Z, DirichletCharacter.LFunction χ ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧
        |ρ.im - t| ≤ 1) →
      ∑ ρ ∈ Z, (mult χ ρ : ℝ) ≤ A * Real.log ((q : ℝ) * (|t| + 2)))
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 / 2 ∧
      |ρ.im - t| ≤ 1) :
    ∑ ρ ∈ Z, (mult χ ρ : ℝ) ≤ A * Real.log ((q : ℝ) * (|t| + 2)) := by
  have himg : ∑ ρ ∈ Z.image (fun ρ : ℂ => 1 - ρ), (mult χ⁻¹ ρ : ℝ) =
      ∑ ρ ∈ Z, (mult χ ρ : ℝ) := by
    rw [Finset.sum_image (fun a _ b _ h => sub_right_injective h)]
    apply Finset.sum_congr rfl
    intro ρ hρ
    obtain ⟨-, h0, h1, -⟩ := hZ ρ hρ
    rw [character_mult_reflection_S10b χ h0 (by linarith)]
  rw [← himg]
  have h := hA q χ⁻¹ (-t) (Z.image (fun ρ : ℂ => 1 - ρ)) (by
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨ρ, hρ, rfl⟩ := hw
    obtain ⟨hz, h0, h1, him⟩ := hZ ρ hρ
    refine ⟨character_zero_reflection_S10b χ hz h0 (by linarith), ?_, ?_, ?_⟩
    · simp only [Complex.sub_re, Complex.one_re]; linarith
    · simp only [Complex.sub_re, Complex.one_re]; linarith
    · simp only [Complex.sub_im, Complex.one_im]
      rw [abs_le] at him ⊢
      constructor <;> linarith)
  rwa [abs_neg] at h

/-- P0029 page 11 display 3.7, the zero count behind the bound of the zero sum, which the
survey uses without stating it, from Davenport, Multiplicative Number Theory, chapters 9
and 16: the zeros of `L (s, χ)` in the open critical strip with ordinate within one of `t`,
counted with multiplicity, number at most a constant times `log (q (|t| + 2))`. The zeros
with real part at least one half are counted by `right_window_count_S10b`, the Jensen count;
the others are reflected by the functional equation to the inverse character. -/
private theorem zero_window_count_full_S10b :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
      (Z : Finset ℂ),
      (∀ ρ ∈ Z, DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im - t| ≤ 1) →
      ∑ ρ ∈ Z, (mult χ ρ : ℝ) ≤ A * Real.log ((q : ℝ) * (|t| + 2)) := by
  obtain ⟨A, hA0, hA⟩ := right_window_count_S10b
  refine ⟨2 * A, by positivity, ?_⟩
  intro q _ χ t S hS
  have h1 : ∑ ρ ∈ S with 1 / 2 ≤ ρ.re, (mult χ ρ : ℝ) ≤
      A * Real.log ((q : ℝ) * (|t| + 2)) := by
    apply hA q χ t
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨hz, -, h1, him⟩ := hS ρ hρ.1
    exact ⟨hz, hρ.2, h1, him⟩
  have h2 : ∑ ρ ∈ S with ¬ 1 / 2 ≤ ρ.re, (mult χ ρ : ℝ) ≤
      A * Real.log ((q : ℝ) * (|t| + 2)) := by
    apply left_window_reflect_S10b hA χ t
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨hz, h0, -, him⟩ := hS ρ hρ.1
    exact ⟨hz, h0, not_le.mp hρ.2, him⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun ρ : ℂ => 1 / 2 ≤ ρ.re)
    (fun ρ => (mult χ ρ : ℝ))
  linarith


private lemma exists_abs_phi_bound_S10b {ϕ : ℝ → ℝ} (hϕ : IsPhi ϕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |ϕ x| ≤ C := by
  obtain ⟨C, hC⟩ := hϕ.compact.exists_bound_of_continuous hϕ.smooth.continuous
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  simp only [Real.norm_eq_abs] at hC
  exact (hC x).trans (le_max_left _ _)

/-- A uniform bound for `G`. -/
private lemma exists_abs_G_bound_S10b {G : ℝ → ℝ} (hG : IsMajorWeight G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |G x| ≤ C := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := G)
    hG.smooth.continuous.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (-2 : ℝ) 2
  · simp only [Real.norm_eq_abs] at hB
    exact (hB x hx).trans (le_max_left _ _)
  · have h0 : G x = 0 := by
      by_contra h
      exact hx (hG.supp (Function.mem_support.mpr h))
    rw [h0, abs_zero]
    exact le_max_right _ _

/-! ## Private helpers added in pass 20261216: small-`N` (`N ≤ 4`) bound on `charExpS10` -/

private lemma SigPhiS10_norm_le_S10b (ϕ G : ℝ → ℝ) (hG : IsMajorWeight G)
    {N : ℕ} {T : ℝ} (hT : 0 < T) {r₁ r₂ : ℕ}
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    {Cφ CG : ℝ} (hCφ : ∀ x, |ϕ x| ≤ Cφ) (hCG : ∀ x, |G x| ≤ CG) :
    ‖SigPhiS10 ϕ G N T χ₁ χ₂‖ ≤
      (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2 * Cφ ^ 2 * CG / T := by
  have hGT : ∀ x : ℝ, |GT G T x| ≤ CG / T := by
    intro x
    rw [GT, abs_mul, abs_inv, abs_of_pos hT]
    calc T⁻¹ * |G (x / T)| ≤ T⁻¹ * CG :=
          mul_le_mul_of_nonneg_left (hCG _) (by positivity)
      _ = CG / T := by field_simp
  unfold SigPhiS10
  refine (norm_sum_le _ _).trans ?_
  have hstep1 : ∀ n₁ ∈ Finset.range (N + 1),
      ‖∑ n₂ ∈ Finset.range (N + 1),
        ((vonMangoldt n₁ * vonMangoldt n₂ * ϕ (n₁ / N) * ϕ (n₂ / N) *
          GT G T ((N : ℝ) - n₁ - n₂) : ℝ) : ℂ) * χ₁ n₁ * χ₂ n₂‖
      ≤ (vonMangoldt n₁ * Cφ) *
          (∑ n₂ ∈ Finset.range (N + 1), vonMangoldt n₂ * Cφ) * (CG / T) := by
    intro n₁ _
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n₂ ∈ Finset.range (N + 1),
          ‖((vonMangoldt n₁ * vonMangoldt n₂ * ϕ (n₁ / N) * ϕ (n₂ / N) *
            GT G T ((N : ℝ) - n₁ - n₂) : ℝ) : ℂ) * χ₁ n₁ * χ₂ n₂‖
        ≤ ∑ n₂ ∈ Finset.range (N + 1),
            (vonMangoldt n₁ * Cφ) * (vonMangoldt n₂ * Cφ) * (CG / T) := by
          apply Finset.sum_le_sum; intro n₂ _
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          have hχ1 : ‖χ₁ n₁‖ ≤ 1 := DirichletCharacter.norm_le_one χ₁ _
          have hχ2 : ‖χ₂ n₂‖ ≤ 1 := DirichletCharacter.norm_le_one χ₂ _
          have h1 := hCφ (n₁ / (N : ℝ))
          have h2 := hCφ (n₂ / (N : ℝ))
          have h3 := hGT ((N : ℝ) - n₁ - n₂)
          have hΛ1 : 0 ≤ vonMangoldt n₁ := vonMangoldt_nonneg
          have hΛ2 : 0 ≤ vonMangoldt n₂ := vonMangoldt_nonneg
          have hCφ0 : 0 ≤ Cφ := le_trans (abs_nonneg _) h1
          have hCG0 : 0 ≤ CG / T := le_trans (abs_nonneg _) h3
          calc |vonMangoldt n₁ * vonMangoldt n₂| * |ϕ (n₁ / (N : ℝ))| *
                |ϕ (n₂ / (N : ℝ))| * |GT G T ((N : ℝ) - n₁ - n₂)| * ‖χ₁ n₁‖ * ‖χ₂ n₂‖
              ≤ vonMangoldt n₁ * vonMangoldt n₂ * Cφ * Cφ * (CG / T) * 1 * 1 := by
                rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg, abs_of_nonneg vonMangoldt_nonneg]
                gcongr
                all_goals first | assumption | positivity | norm_num
          _ = (vonMangoldt n₁ * Cφ) * (vonMangoldt n₂ * Cφ) * (CG / T) := by ring
      _ = (vonMangoldt n₁ * Cφ) *
            (∑ n₂ ∈ Finset.range (N + 1), vonMangoldt n₂ * Cφ) * (CG / T) := by
          rw [Finset.mul_sum, Finset.sum_mul]
  calc ∑ n₁ ∈ Finset.range (N + 1),
        ‖∑ n₂ ∈ Finset.range (N + 1),
          ((vonMangoldt n₁ * vonMangoldt n₂ * ϕ (n₁ / N) * ϕ (n₂ / N) *
            GT G T ((N : ℝ) - n₁ - n₂) : ℝ) : ℂ) * χ₁ n₁ * χ₂ n₂‖
      ≤ ∑ n₁ ∈ Finset.range (N + 1),
          (vonMangoldt n₁ * Cφ) *
            (∑ n₂ ∈ Finset.range (N + 1), vonMangoldt n₂ * Cφ) * (CG / T) :=
        Finset.sum_le_sum hstep1
    _ = (∑ n₁ ∈ Finset.range (N + 1), vonMangoldt n₁ * Cφ) *
          (∑ n₂ ∈ Finset.range (N + 1), vonMangoldt n₂ * Cφ) * (CG / T) := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2 * Cφ ^ 2 * CG / T := by
        rw [← Finset.sum_mul]
        ring

private lemma charExpS10_small_le_S10b (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → ∀ N : ℕ, N ≤ 4 →
      ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
          (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ≤
        C * (X : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_abs_phi_bound_S10b hϕ
  obtain ⟨CG, hCG0, hCG⟩ := exists_abs_G_bound_S10b hG
  refine ⟨625 * Cφ ^ 2 * CG, by positivity, fun X hX N hN => ?_⟩
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  set R : ℝ := (X : ℝ) ^ ϑ with hR
  set M : ℕ := ⌊R⌋₊ with hM
  set Tf : ℕ → ℝ := fun q => R ^ (-(1 / 4) : ℝ) * (X : ℝ) * q / R with hTf
  have hR0 : 0 < R := by rw [hR]; exact Real.rpow_pos_of_pos hX0 ϑ
  have hMle : (M : ℝ) ≤ R := by rw [hM]; exact Nat.floor_le hR0.le
  have hcoef : R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R = (X : ℝ) ^ (1 - 5 * ϑ / 4) := by
    have e1 : R ^ (-(1 / 4) : ℝ) = (X : ℝ) ^ (ϑ * (-(1 / 4))) := by
      rw [hR]; exact (Real.rpow_mul hX0.le ϑ (-(1 / 4))).symm
    have e2 : (X : ℝ) / R = (X : ℝ) ^ (1 - ϑ) := by
      rw [hR, Real.rpow_sub hX0, Real.rpow_one]
    have e3 : R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R = R ^ (-(1 / 4) : ℝ) * ((X : ℝ) / R) := by ring
    rw [e3, e1, e2, ← Real.rpow_add hX0]
    congr 1
    ring
  have hbase : (1 : ℝ) ≤ (X : ℝ) ^ (1 - 5 * ϑ / 4) :=
    Real.one_le_rpow hX1 (by linarith)
  have hT_ge : ∀ q : ℕ, 1 ≤ Tf (q + 1) := by
    intro q
    change 1 ≤ R ^ (-(1 / 4) : ℝ) * (X : ℝ) * ((q + 1 : ℕ) : ℝ) / R
    have heq : R ^ (-(1 / 4) : ℝ) * (X : ℝ) * ((q + 1 : ℕ) : ℝ) / R
        = (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) * ((q + 1 : ℕ) : ℝ) := by ring
    rw [heq, hcoef]
    have hq : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le q)
    have hbase0 : (0 : ℝ) ≤ (X : ℝ) ^ (1 - 5 * ϑ / 4) :=
      le_trans (by norm_num) hbase
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (X : ℝ) ^ (1 - 5 * ϑ / 4) * ((q + 1 : ℕ) : ℝ) :=
          mul_le_mul hbase hq (by norm_num) hbase0
  have hT_inv : ∀ q : ℕ, (Tf (q + 1))⁻¹ ≤ (X : ℝ) ^ (5 * ϑ / 4 - 1) := by
    intro q
    have h1 := hT_ge q
    have hpos : (0 : ℝ) < Tf (q + 1) := by linarith
    change (R ^ (-(1 / 4) : ℝ) * (X : ℝ) * ((q + 1 : ℕ) : ℝ) / R)⁻¹ ≤
      (X : ℝ) ^ (5 * ϑ / 4 - 1)
    have heq : R ^ (-(1 / 4) : ℝ) * (X : ℝ) * ((q + 1 : ℕ) : ℝ) / R
        = (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) * ((q + 1 : ℕ) : ℝ) := by ring
    rw [heq, hcoef]
    have hq : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le q)
    have hc0 : (0 : ℝ) < (X : ℝ) ^ (1 - 5 * ϑ / 4) := lt_of_lt_of_le zero_lt_one hbase
    rw [show (5 * ϑ / 4 - 1) = -(1 - 5 * ϑ / 4) by ring, Real.rpow_neg hX0.le]
    apply inv_anti₀ (by positivity)
    calc (X : ℝ) ^ (1 - 5 * ϑ / 4) = (X : ℝ) ^ (1 - 5 * ϑ / 4) * 1 := by ring
      _ ≤ (X : ℝ) ^ (1 - 5 * ϑ / 4) * ((q + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hq hc0.le
  have hsumΛ : (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2 ≤ 625 := by
    have h1 := sum_vonMangoldt_range_le_S10 N
    have h0 : 0 ≤ ∑ n ∈ Finset.range (N + 1), vonMangoldt n :=
      Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)
    have hN' : ((N : ℝ) + 1) ^ 2 ≤ 25 := by
      have hNr : (N : ℝ) ≤ 4 := by exact_mod_cast hN
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    have h2 : (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2 ≤
        (((N : ℝ) + 1) ^ 2) ^ 2 :=
      pow_le_pow_left₀ h0 h1 2
    calc (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2
        ≤ (((N : ℝ) + 1) ^ 2) ^ 2 := h2
      _ = ((N : ℝ) + 1) ^ 4 := by ring
      _ ≤ 5 ^ 4 := by
          apply pow_le_pow_left₀ (by positivity)
          have hNr : (N : ℝ) ≤ 4 := by exact_mod_cast hN
          linarith
      _ ≤ 625 := by norm_num
  -- bound the character sum by `M^(5/2)`
  have hchar : (∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
      ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
        if χ1.IsPrimitive ∧ χ2.IsPrimitive then
          ∑ q ∈ Finset.range M, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0)
      ≤ (M : ℝ) ^ ((5 : ℝ) / 2) :=
    sum_norm_Aq_chars_triple_le_S10 (N : ℤ) M
  unfold charExpS10
  refine (norm_sum_le _ _).trans ?_
  have hstep : ∀ r1 ∈ Finset.range ⌊R⌋₊,
      ‖∑ r2 ∈ Finset.range ⌊R⌋₊,
        ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
          if χ1.IsPrimitive ∧ χ2.IsPrimitive then
            ∑ q ∈ Finset.range ⌊R⌋₊, Aq χ1 χ2 N (q + 1) * SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2
          else 0‖
      ≤ 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) *
          ∑ r2 ∈ Finset.range ⌊R⌋₊,
            ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
              if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                ∑ q ∈ Finset.range ⌊R⌋₊, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0 := by
    intro r1 _
    refine (norm_sum_le _ _).trans ?_
    have hinner : ∀ r2 ∈ Finset.range ⌊R⌋₊,
        ‖∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
            if χ1.IsPrimitive ∧ χ2.IsPrimitive then
              ∑ q ∈ Finset.range ⌊R⌋₊, Aq χ1 χ2 N (q + 1) * SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2
            else 0‖
        ≤ (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) *
            ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
              if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                ∑ q ∈ Finset.range ⌊R⌋₊, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0 := by
      intro r2 _
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun χ1 _ => ?_)
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun χ2 _ => ?_)
      split_ifs with hp
      · refine (norm_sum_le _ _).trans ?_
        have hq : ∀ q ∈ Finset.range ⌊R⌋₊,
            ‖Aq χ1 χ2 N (q + 1) * SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2‖
              ≤ (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) *
                  ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ := by
          intro q _
          haveI : NeZero (q + 1) := ⟨Nat.succ_ne_zero q⟩
          rw [norm_mul]
          have hΛb := SigPhiS10_norm_le_S10b ϕ G hG (N := N) (T := Tf (q + 1))
            (by have := hT_ge q; linarith) χ1 χ2 hCφ hCG
          have hCφ0' : 0 ≤ Cφ ^ 2 := sq_nonneg Cφ
          have hsig0 : 0 ≤ (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2 := sq_nonneg _
          have hCG0' : 0 ≤ CG := hCG0
          have h1 : ‖SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2‖ ≤
              (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) := by
            have h2 := hΛb.trans (mul_le_mul_of_nonneg_left (hT_inv q)
              (by positivity : (0 : ℝ) ≤ (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2 * Cφ ^ 2 * CG))
            calc ‖SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2‖
                ≤ (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2 * Cφ ^ 2 * CG *
                    (X : ℝ) ^ (5 * ϑ / 4 - 1) := h2
              _ ≤ 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) := by
                  have hx0 : (0 : ℝ) ≤ (X : ℝ) ^ (5 * ϑ / 4 - 1) := Real.rpow_nonneg hX0.le _
                  have := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hsumΛ (sq_nonneg Cφ)) hCG0'
                  nlinarith [mul_nonneg hCG0' hx0, sq_nonneg Cφ, hCG0']
          calc ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ *
                ‖SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2‖
              ≤ ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ *
                  (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) :=
                mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
            _ = 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) *
                  ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ := by ring
        calc ∑ q ∈ Finset.range ⌊R⌋₊,
              ‖Aq χ1 χ2 N (q + 1) * SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2‖
            ≤ ∑ q ∈ Finset.range ⌊R⌋₊,
                (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) *
                  ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ := Finset.sum_le_sum hq
          _ = (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) *
                ∑ q ∈ Finset.range ⌊R⌋₊, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ := by
              rw [Finset.mul_sum]
      · simp
    calc ∑ r2 ∈ Finset.range ⌊R⌋₊,
          ‖∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
            if χ1.IsPrimitive ∧ χ2.IsPrimitive then
              ∑ q ∈ Finset.range ⌊R⌋₊, Aq χ1 χ2 N (q + 1) * SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2
            else 0‖
        ≤ ∑ r2 ∈ Finset.range ⌊R⌋₊,
            (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) *
              ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
                if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                  ∑ q ∈ Finset.range ⌊R⌋₊, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0 :=
          Finset.sum_le_sum hinner
      _ = (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) *
            ∑ r2 ∈ Finset.range ⌊R⌋₊,
              ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
                if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                  ∑ q ∈ Finset.range ⌊R⌋₊, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0 := by
          rw [Finset.mul_sum]
  calc ∑ r1 ∈ Finset.range ⌊R⌋₊,
        ‖∑ r2 ∈ Finset.range ⌊R⌋₊,
          ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
            if χ1.IsPrimitive ∧ χ2.IsPrimitive then
              ∑ q ∈ Finset.range ⌊R⌋₊, Aq χ1 χ2 N (q + 1) * SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2
            else 0‖
      ≤ ∑ r1 ∈ Finset.range ⌊R⌋₊,
          625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) *
            ∑ r2 ∈ Finset.range ⌊R⌋₊,
              ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
                if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                  ∑ q ∈ Finset.range ⌊R⌋₊, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0 :=
        Finset.sum_le_sum hstep
    _ = 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) *
          ∑ r1 ∈ Finset.range ⌊R⌋₊, ∑ r2 ∈ Finset.range ⌊R⌋₊,
            ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
              if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                ∑ q ∈ Finset.range ⌊R⌋₊, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0 := by
        rw [Finset.mul_sum]
    _ ≤ 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) * (M : ℝ) ^ ((5 : ℝ) / 2) := by
        apply mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [hM] using hchar
    _ ≤ 625 * Cφ ^ 2 * CG * ((X : ℝ) ^ (5 * ϑ / 4 - 1) * (X : ℝ) ^ (5 * ϑ / 2)) := by
        have hM52 : (M : ℝ) ^ ((5 : ℝ) / 2) ≤ (X : ℝ) ^ (5 * ϑ / 2) := by
          have h1 : (M : ℝ) ^ ((5 : ℝ) / 2) ≤ R ^ ((5 : ℝ) / 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg M) hMle (by norm_num)
          have h2 : R ^ ((5 : ℝ) / 2) = (X : ℝ) ^ (5 * ϑ / 2) := by
            rw [hR, ← Real.rpow_mul hX0.le]
            congr 1
            ring
          exact h1.trans_eq h2
        have hcoef0 : 0 ≤ 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) := by positivity
        calc 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) * (M : ℝ) ^ ((5 : ℝ) / 2)
            ≤ 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) * (X : ℝ) ^ (5 * ϑ / 2) :=
              mul_le_mul_of_nonneg_left hM52 hcoef0
          _ = 625 * Cφ ^ 2 * CG * ((X : ℝ) ^ (5 * ϑ / 4 - 1) * (X : ℝ) ^ (5 * ϑ / 2)) := by ring
    _ ≤ 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (2 / 3 : ℝ) := by
        have hexp : (X : ℝ) ^ (5 * ϑ / 4 - 1) * (X : ℝ) ^ (5 * ϑ / 2) ≤
            (X : ℝ) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add hX0]
          apply Real.rpow_le_rpow_of_exponent_le hX1
          linarith
        have hcoef0 : 0 ≤ 625 * Cφ ^ 2 * CG := by positivity
        calc 625 * Cφ ^ 2 * CG * ((X : ℝ) ^ (5 * ϑ / 4 - 1) * (X : ℝ) ^ (5 * ϑ / 2))
            ≤ 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (2 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_left hexp hcoef0




private lemma charExpS10_small_sq_S10b (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X →
      (∑ N ∈ Finset.Icc 1 4,
        ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2) ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  obtain ⟨C, hC0, hC⟩ := charExpS10_small_le_S10b ϕ G hϕ hG ϑ hϑ0 hϑ
  refine ⟨4 * C ^ 2 / (Real.log 2) ^ 5, by positivity, fun X hX => ?_⟩
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
  have hlog5 : (Real.log 2) ^ 5 ≤ (Real.log X) ^ 5 :=
    pow_le_pow_left₀ hlog2.le hlogX 5
  have hpow : ∀ N ∈ Finset.Icc 1 4,
      ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
          (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2
        ≤ C ^ 2 * (X : ℝ) ^ (4 / 3 : ℝ) := by
    intro N hN
    have hN4 : N ≤ 4 := (Finset.mem_Icc.mp hN).2
    have h1 := hC X hX N hN4
    have h2 : (C * (X : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = C ^ 2 * (X : ℝ) ^ (4 / 3 : ℝ) := by
      rw [mul_pow, sq (C : ℝ)]
      congr 1
      rw [← Real.rpow_natCast ((X : ℝ) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hX0.le]
      norm_num
    calc ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
          (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2
        ≤ (C * (X : ℝ) ^ (2 / 3 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = C ^ 2 * (X : ℝ) ^ (4 / 3 : ℝ) := h2
  calc (∑ N ∈ Finset.Icc 1 4,
        ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2)
      ≤ ∑ _N ∈ Finset.Icc 1 4, (C ^ 2 * (X : ℝ) ^ (4 / 3 : ℝ)) :=
        Finset.sum_le_sum hpow
    _ = 4 * (C ^ 2 * (X : ℝ) ^ (4 / 3 : ℝ)) := by
        rw [Finset.sum_const]
        have hc : (Finset.Icc 1 4).card = 4 := by decide
        rw [hc, nsmul_eq_mul]
        norm_num
    _ = 4 * C ^ 2 * (X : ℝ) ^ (4 / 3 : ℝ) := by ring
    _ ≤ 4 * C ^ 2 * (X : ℝ) ^ (3 - ϑ) := by
        have hle : (4 / 3 : ℝ) ≤ 3 - ϑ := by linarith
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hX1 hle) (by positivity)
    _ ≤ (4 * C ^ 2 / (Real.log 2) ^ 5) * (X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5 := by
        have h1 : (1 : ℝ) ≤ (1 / (Real.log 2) ^ 5) * (Real.log X) ^ 5 := by
          rw [one_div, inv_mul_eq_div, one_le_div (pow_pos hlog2 5)]
          exact hlog5
        have hXa0 : (0 : ℝ) ≤ (X : ℝ) ^ (3 - ϑ) := Real.rpow_nonneg hX0.le _
        calc 4 * C ^ 2 * (X : ℝ) ^ (3 - ϑ)
            ≤ 4 * C ^ 2 * (X : ℝ) ^ (3 - ϑ) * 1 := by simp
          _ ≤ 4 * C ^ 2 * (X : ℝ) ^ (3 - ϑ) *
                ((1 / (Real.log 2) ^ 5) * (Real.log X) ^ 5) := by
              apply mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (4 * C ^ 2 / (Real.log 2) ^ 5) * (X : ℝ) ^ (3 - ϑ) *
                (Real.log X) ^ 5 := by ring
    _ ≤ (4 * C ^ 2 / (Real.log 2) ^ 5) *
          ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * (Real.log X) ^ 5 := by
        have hcoef : 0 ≤ 4 * C ^ 2 / (Real.log 2) ^ 5 := by positivity
        have hsum : (X : ℝ) ^ (3 - ϑ) ≤
            (X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ) := by
          have : 0 ≤ (X : ℝ) ^ (13 / 5 : ℝ) := Real.rpow_nonneg hX0.le _
          linarith
        have hlog0 : 0 ≤ (Real.log X) ^ 5 := by positivity
        calc (4 * C ^ 2 / (Real.log 2) ^ 5) * (X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5
            = (4 * C ^ 2 / (Real.log 2) ^ 5) *
                ((X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5) := by ring
          _ ≤ (4 * C ^ 2 / (Real.log 2) ^ 5) *
                (((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * (Real.log X) ^ 5) := by
              apply mul_le_mul_of_nonneg_left _ hcoef
              exact mul_le_mul_of_nonneg_right hsum hlog0
          _ = (4 * C ^ 2 / (Real.log 2) ^ 5) *
                ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * (Real.log X) ^ 5 := by ring



/-! ## S10b helpers: small char bounds, `PsiS10` support and strip decay, trivial zero multiplicity -/

private lemma PsiS10_nonneg_S10b {ϕ G : ℝ → ℝ} (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (N n1 : ℕ) {T : ℝ} (hT : 0 < T) (t : ℝ) :
    0 ≤ PsiS10 ϕ G N n1 T t := by
  unfold PsiS10 GT
  have h1 : 0 ≤ ϕ (n1 / (N : ℝ)) := hϕ.nonneg _
  have h2 : 0 ≤ ϕ (t / (N : ℝ)) := hϕ.nonneg _
  have h3 : 0 ≤ T⁻¹ := inv_nonneg.mpr hT.le
  have h4 : 0 ≤ G (((N : ℝ) - n1 - t) / T) := hG.nonneg _
  positivity

private lemma PsiS10_tsupport_subset_Icc_S10b {ϕ G : ℝ → ℝ} (hϕ : IsPhi ϕ)
    {N : ℕ} (hN : 0 < N) (n1 : ℕ) (T : ℝ) :
    tsupport (PsiS10 ϕ G N n1 T) ⊆ Set.Icc ((N : ℝ) / 5) ((N : ℝ) * 4 / 5) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsub1 : tsupport (fun t : ℝ => ϕ (t / (N : ℝ))) ⊆
      Set.Icc ((N : ℝ) / 5) ((N : ℝ) * 4 / 5) := by
    refine closure_minimal ?_ isClosed_Icc
    intro t ht
    have hmem : t / (N : ℝ) ∈ tsupport ϕ := subset_tsupport ϕ ht
    have h1 := hϕ.supp hmem
    rw [Set.mem_Ioo] at h1
    constructor
    · have h2 : t / (N : ℝ) * (N : ℝ) > (1 / 5) * (N : ℝ) :=
        mul_lt_mul_of_pos_right h1.1 hNpos
      rw [div_mul_cancel₀ _ hNpos.ne'] at h2
      nlinarith
    · have h2 : t / (N : ℝ) * (N : ℝ) < (4 / 5) * (N : ℝ) :=
        mul_lt_mul_of_pos_right h1.2 hNpos
      rw [div_mul_cancel₀ _ hNpos.ne'] at h2
      nlinarith
  have hsub2 : tsupport (PsiS10 ϕ G N n1 T) ⊆ tsupport (fun t : ℝ => ϕ (t / (N : ℝ))) := by
    have hfun : PsiS10 ϕ G N n1 T =
        fun t : ℝ => ϕ (n1 / (N : ℝ)) * (ϕ (t / (N : ℝ)) * GT G T ((N : ℝ) - n1 - t)) := by
      funext t; unfold PsiS10; ring
    rw [hfun]
    intro x hx
    have hx' : x ∈ tsupport (fun t : ℝ => (fun _ : ℝ => ϕ (n1 / (N : ℝ))) t *
        (fun t : ℝ => ϕ (t / (N : ℝ)) * GT G T ((N : ℝ) - n1 - t)) t) := hx
    exact tsupport_mul_subset_left (tsupport_mul_subset_right hx')
  exact hsub2.trans hsub1

private lemma PsiS10_deriv_tsupport_subset_S10b {Ψ : ℝ → ℝ} (k : ℕ) :
    tsupport (iteratedDeriv k Ψ) ⊆ tsupport Ψ := by
  induction k with
  | zero => simpa using (subset_rfl : tsupport Ψ ⊆ tsupport Ψ)
  | succ k ih =>
      rw [iteratedDeriv_succ]
      exact tsupport_deriv_subset.trans ih

private theorem PsiS10_mellinR_strip_decay_S10b (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ)
    (hG : IsMajorWeight G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 3 ≤ N → N ≤ 4 → ∀ (n1 : ℕ) (T : ℝ), 1 ≤ T →
      ∀ (σ t : ℝ), 0 ≤ σ → σ ≤ 1 →
        ‖mellinR (PsiS10 ϕ G N n1 T) (((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          C / (1 + |t|) ^ 3 := by
  obtain ⟨M, hM⟩ := PsiS10_deriv_bound ϕ G hϕ hG
  have hM0 : 0 ≤ M 0 := le_trans (abs_nonneg _) (hM 0 3 0 1 0 (by norm_num) le_rfl)
  have hM3 : 0 ≤ M 3 := le_trans (abs_nonneg _) (hM 3 3 0 1 0 (by norm_num) le_rfl)
  refine ⟨2048 * (|M 0| + |M 3| + 1), by positivity, ?_⟩
  intro N hN3 hN4 n1 T hT σ t hσ0 hσ1
  have hNpos : 0 < N := by omega
  have hN1 : 1 ≤ N := by omega
  set Ψ : ℝ → ℝ := PsiS10 ϕ G N n1 T with hΨ
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hs
  have hs_re : s.re = σ := by simp [hs]
  have hs_im : s.im = t := by simp [hs]
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ := PsiS10_smooth hϕ hG N n1 T
  have hcs : HasCompactSupport Ψ := PsiS10_hasCompactSupport hϕ hNpos n1 T
  have hsupp : tsupport Ψ ⊆ Set.Ioi (1 / 10 : ℝ) := by
    have h := PsiS10_tsupport_subset_Icc_S10b (G := G) hϕ hNpos n1 T
    refine h.trans ?_
    intro x hx
    have hN3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hx1 : (3 : ℝ) / 5 ≤ x := by
      have h1 := hx.1
      have : (3 : ℝ) / 5 ≤ (N : ℝ) / 5 := by linarith
      linarith
    show (1 / 10 : ℝ) < x
    linarith [hx1]
  have hsuppIoc : tsupport Ψ ⊆ Set.Ioc (1 / 10 : ℝ) 4 := by
    have h := PsiS10_tsupport_subset_Icc_S10b (G := G) hϕ hNpos n1 T
    refine h.trans ?_
    intro x hx
    refine ⟨?_, ?_⟩
    · have hN3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      have hx1 : (3 : ℝ) / 5 ≤ x := by
        have := hx.1; linarith
      linarith
    · have hN4R : (N : ℝ) ≤ 4 := by exact_mod_cast hN4
      have hx2 := hx.2
      nlinarith
  have hsupp3Ioc : tsupport (iteratedDeriv 3 Ψ) ⊆ Set.Ioc (1 / 10 : ℝ) 4 :=
    (PsiS10_deriv_tsupport_subset_S10b 3).trans hsuppIoc
  have hbound0 : ‖mellinR Ψ s‖ ≤ 40 * |M 0| := by
    rw [mellinR_finite_interval_S10b Ψ (1 / 10) 4 (by norm_num) (by norm_num) hsuppIoc s]
    have hbound : ‖∫ x in (1 / 10 : ℝ)..4, (Ψ x : ℂ) * (x : ℂ) ^ (s - 1)‖ ≤
        (10 * M 0) * |(4 : ℝ) - 1 / 10| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      have hxIoc : x ∈ Set.Ioc (1 / 10 : ℝ) 4 := by
        have hx' := hx
        rw [Set.uIoc_of_le (by norm_num : (1 / 10 : ℝ) ≤ 4)] at hx'
        exact hx'
      have hxpos : 0 < x := by linarith [hxIoc.1]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
      have hsub : (s - 1).re = σ - 1 := by simp [hs_re]
      rw [hsub]
      have hxge : (1 / 10 : ℝ) ≤ x := hxIoc.1.le
      have hpow : x ^ (σ - 1) ≤ 10 := by
        rcases le_total 1 x with hx1 | hx1
        · have h0 : x ^ (σ - 1) ≤ x ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
          rw [Real.rpow_zero] at h0
          linarith
        · have h0 : x ^ (σ - 1) ≤ x ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hxpos hx1 (by linarith)
          rw [Real.rpow_neg_one] at h0
          have hxinv : x⁻¹ ≤ 10 := by
            rw [inv_le_comm₀ hxpos (by norm_num : (0 : ℝ) < 10)]
            norm_num
            linarith
          exact h0.trans hxinv
      have hΛ0 : |Ψ x| ≤ M 0 := by
        simpa [iteratedDeriv_zero] using hM 0 N n1 T x hN1 hT
      calc |Ψ x| * x ^ (σ - 1) ≤ M 0 * 10 := by
            exact mul_le_mul hΛ0 hpow (by positivity) hM0
        _ = 10 * M 0 := by ring
    have hlen : |(4 : ℝ) - 1 / 10| = 39 / 10 := by norm_num
    rw [hlen] at hbound
    have h39 : (10 * M 0) * (39 / 10) ≤ 40 * |M 0| := by
      have : (10 * M 0) * (39 / 10) = 39 * M 0 := by ring
      rw [this]
      have hle : M 0 ≤ |M 0| := le_abs_self _
      nlinarith
    exact hbound.trans h39
  by_cases ht : |t| ≤ 1
  · have hden8 : (1 + |t|) ^ 3 ≤ 8 := by
      have hb : 1 + |t| ≤ 2 := by linarith
      have hnonneg : (0 : ℝ) ≤ 1 + |t| := by positivity
      calc (1 + |t|) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hnonneg hb 3
        _ = 8 := by norm_num
    have hdenpos : 0 < (1 + |t|) ^ 3 := by positivity
    have hinv : (1 : ℝ) / 8 ≤ 1 / (1 + |t|) ^ 3 :=
      (one_div_le_one_div (by norm_num) hdenpos).mpr hden8
    have hC : 40 * |M 0| ≤ (2048 * (|M 0| + |M 3| + 1)) / (1 + |t|) ^ 3 := by
      rw [le_div_iff₀ hdenpos]
      have h1 : (40 * |M 0|) * (1 + |t|) ^ 3 ≤ (40 * |M 0|) * 8 := by
        exact mul_le_mul_of_nonneg_left hden8 (by positivity)
      have h2 : (40 * |M 0|) * 8 ≤ 2048 * (|M 0| + |M 3| + 1) := by
        have : 0 ≤ |M 3| + 1 := by positivity
        nlinarith [abs_nonneg (M 0)]
      nlinarith
    exact hbound0.trans hC
  · push_neg at ht
    have ht1 : (1 : ℝ) < |t| := ht
    have htpos : 0 < |t| := by linarith
    have hparts := mellinR_iterated_parts_S10b Ψ (1 / 10) (by norm_num) hsm hcs hsupp s 3
    have hnormeq : ‖(∏ j ∈ Finset.range 3, (s + (j : ℂ)))‖ * ‖mellinR Ψ s‖ =
        ‖mellinR (iteratedDeriv 3 Ψ) (s + (3 : ℂ))‖ := by
      have h2 := congrArg norm hparts
      rw [norm_mul, norm_mul, norm_pow] at h2
      norm_num at h2
      rw [norm_prod]
      simpa using h2
    have hderivBound : ‖mellinR (iteratedDeriv 3 Ψ) (s + (3 : ℂ))‖ ≤ 256 * M 3 := by
      rw [mellinR_finite_interval_S10b (iteratedDeriv 3 Ψ) (1 / 10) 4 (by norm_num) (by norm_num)
        hsupp3Ioc (s + (3 : ℂ))]
      have hbound : ‖∫ x in (1 / 10 : ℝ)..4,
          ((iteratedDeriv 3 Ψ x : ℝ) : ℂ) * (x : ℂ) ^ ((s + (3 : ℂ)) - 1)‖ ≤
          (64 * M 3) * |(4 : ℝ) - 1 / 10| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro x hx
        have hxIoc : x ∈ Set.Ioc (1 / 10 : ℝ) 4 := by
          have hx' := hx
          rw [Set.uIoc_of_le (by norm_num : (1 / 10 : ℝ) ≤ 4)] at hx'
          exact hx'
        have hxpos : 0 < x := by linarith [hxIoc.1]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
        have hsub : ((s + (3 : ℂ)) - 1).re = σ + 2 := by
          simp [hs_re]; ring
        rw [hsub]
        have hpow : x ^ (σ + 2) ≤ 64 := by
          rcases le_total 1 x with hx1 | hx1
          · have h0 : x ^ (σ + 2) ≤ x ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
            have h1 : x ^ (3 : ℝ) ≤ (4 : ℝ) ^ (3 : ℝ) :=
              Real.rpow_le_rpow hxpos.le hxIoc.2 (by norm_num)
            calc x ^ (σ + 2) ≤ x ^ (3 : ℝ) := h0
              _ ≤ (4 : ℝ) ^ (3 : ℝ) := h1
              _ = 64 := by norm_num
          · have h0 : x ^ (σ + 2) ≤ 1 :=
              Real.rpow_le_one hxpos.le hx1 (by linarith)
            linarith
        have hΛ3 : |iteratedDeriv 3 Ψ x| ≤ M 3 := hM 3 N n1 T x hN1 hT
        calc |iteratedDeriv 3 Ψ x| * x ^ (σ + 2) ≤ M 3 * 64 :=
              mul_le_mul hΛ3 hpow (by positivity) hM3
          _ = 64 * M 3 := by ring
      have hlen : |(4 : ℝ) - 1 / 10| = 39 / 10 := by norm_num
      rw [hlen] at hbound
      have : (64 * M 3) * (39 / 10) ≤ 256 * M 3 := by
        have : M 3 * ((64 : ℝ) * (39 / 10)) ≤ M 3 * 256 := by
          apply mul_le_mul_of_nonneg_left _ hM3
          norm_num
        nlinarith
      exact hbound.trans this
    -- lower bound on product
    have hPge : |t| ^ 3 ≤ ‖(∏ j ∈ Finset.range 3, (s + (j : ℂ)))‖ := by
      have hprod : ‖(∏ j ∈ Finset.range 3, (s + (j : ℂ)))‖ =
          ∏ j ∈ Finset.range 3, ‖s + (j : ℂ)‖ := by
        rw [norm_prod]
      have hprod2 : (∏ j ∈ Finset.range 3, ‖s + (j : ℂ)‖) =
          ‖s + ((0 : ℕ) : ℂ)‖ * ‖s + ((1 : ℕ) : ℂ)‖ * ‖s + ((2 : ℕ) : ℂ)‖ := by
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
      have h0 : |t| ≤ ‖s + ((0 : ℕ) : ℂ)‖ := by
        have := Complex.abs_im_le_norm s
        simpa [hs_im] using this
      have h1 : |t| ≤ ‖s + ((1 : ℕ) : ℂ)‖ := by
        have := Complex.abs_im_le_norm (s + ((1 : ℕ) : ℂ))
        simpa [hs_im] using this
      have h2 : |t| ≤ ‖s + ((2 : ℕ) : ℂ)‖ := by
        have := Complex.abs_im_le_norm (s + ((2 : ℕ) : ℂ))
        simpa [hs_im] using this
      rw [hprod, hprod2]
      have h01 : |t| * |t| ≤
          ‖s + ((0 : ℕ) : ℂ)‖ * ‖s + ((1 : ℕ) : ℂ)‖ :=
        mul_le_mul h0 h1 (abs_nonneg t) (norm_nonneg _)
      calc |t| ^ 3 = |t| * |t| * |t| := by ring
        _ ≤ (‖s + ((0 : ℕ) : ℂ)‖ * ‖s + ((1 : ℕ) : ℂ)‖) *
              ‖s + ((2 : ℕ) : ℂ)‖ :=
            mul_le_mul h01 h2 (abs_nonneg t) (by positivity)
        _ = ‖s + ((0 : ℕ) : ℂ)‖ * ‖s + ((1 : ℕ) : ℂ)‖ *
              ‖s + ((2 : ℕ) : ℂ)‖ := by ring
    have hPpos : 0 < ‖(∏ j ∈ Finset.range 3, (s + (j : ℂ)))‖ := by
      have : 0 < |t| ^ 3 := by positivity
      exact lt_of_lt_of_le this hPge
    have hmell : ‖mellinR Ψ s‖ ≤ 256 * M 3 / |t| ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      calc ‖mellinR Ψ s‖ * |t| ^ 3 ≤ ‖mellinR Ψ s‖ *
            ‖(∏ j ∈ Finset.range 3, (s + (j : ℂ)))‖ := by
              apply mul_le_mul_of_nonneg_left hPge (norm_nonneg _)
        _ = ‖mellinR (iteratedDeriv 3 Ψ) (s + (3 : ℂ))‖ := by
              rw [← hnormeq]; ring
        _ ≤ 256 * M 3 := hderivBound
    have hbin : 1 / |t| ^ 3 ≤ 8 / (1 + |t|) ^ 3 := by
      have hden : (1 + |t|) ^ 3 ≤ 8 * |t| ^ 3 := by
        have : 1 + |t| ≤ 2 * |t| := by linarith
        calc (1 + |t|) ^ 3 ≤ (2 * |t|) ^ 3 := by
              apply pow_le_pow_left₀ (by positivity) this 3
          _ = 8 * |t| ^ 3 := by ring
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc ‖mellinR Ψ s‖ ≤ 256 * M 3 / |t| ^ 3 := hmell
      _ = (256 * M 3) * (1 / |t| ^ 3) := by ring
      _ ≤ (256 * M 3) * (8 / (1 + |t|) ^ 3) := by
            exact mul_le_mul_of_nonneg_left hbin (by positivity)
      _ ≤ (2048 * (|M 0| + |M 3| + 1)) / (1 + |t|) ^ 3 := by
            rw [div_eq_mul_inv]
            have hcoef : 256 * M 3 * 8 ≤ 2048 * (|M 0| + |M 3| + 1) := by
              have hM3le : M 3 ≤ |M 3| := le_abs_self _
              have h0 : 0 ≤ |M 0| := abs_nonneg _
              nlinarith
            have hinv0 : 0 ≤ ((1 + |t|) ^ 3)⁻¹ := by positivity
            calc (256 * M 3) * (8 * ((1 + |t|) ^ 3)⁻¹)
                = (256 * M 3 * 8) * ((1 + |t|) ^ 3)⁻¹ := by ring
              _ ≤ (2048 * (|M 0| + |M 3| + 1)) * ((1 + |t|) ^ 3)⁻¹ :=
                  mul_le_mul_of_nonneg_right hcoef hinv0
              _ = (2048 * (|M 0| + |M 3| + 1)) / (1 + |t|) ^ 3 := by rw [div_eq_mul_inv]

private lemma exists_parity_S10b {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) :
    ∃ a : ℕ, (χ.Even ∧ a = 0) ∨ (χ.Odd ∧ a = 1) := by
  rcases χ.even_or_odd with h | h
  · exact ⟨0, Or.inl ⟨h, rfl⟩⟩
  · exact ⟨1, Or.inr ⟨h, rfl⟩⟩

private lemma LFunction_zero_re_lt_one_S10b {r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r}
    (hprim : χ.IsPrimitive) {ρ : ℂ} (hρ : DirichletCharacter.LFunction χ ρ = 0) :
    ρ.re < 1 := by
  by_contra hcon
  push_neg at hcon
  rcases eq_or_ne r 1 with hr | hr
  · subst hr
    have h1 : χ = 1 := Subsingleton.elim χ 1
    rw [h1, DirichletCharacter.LFunction_modOne_eq] at hρ
    exact riemannZeta_ne_zero_of_one_le_re hcon hρ
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
      (Or.inl (ne_one_of_primitive_S10b hprim hr)) hcon hρ

private lemma LFunction_analyticAt_of_ne_one_S10b {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (DirichletCharacter.LFunction χ) s := by
  have hd : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) ({1}ᶜ : Set ℂ) := by
    intro z hz
    have hz1 : z ≠ 1 := by simpa using hz
    exact (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz1)).differentiableWithinAt
  exact hd.analyticAt (isOpen_compl_singleton.mem_nhds hs)

private lemma completed_analyticAt_S10b {r : ℕ} [NeZero r]
    (χ : DirichletCharacter ℂ r) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    AnalyticAt ℂ (DirichletCharacter.completedLFunction χ) s := by
  have hopen : IsOpen (({0, 1} : Set ℂ)ᶜ) := by
    rw [show (({0, 1} : Set ℂ)ᶜ) = ({0} : Set ℂ)ᶜ ∩ ({1} : Set ℂ)ᶜ by ext x; simp]
    exact isOpen_compl_singleton.inter isOpen_compl_singleton
  have hd : DifferentiableOn ℂ (DirichletCharacter.completedLFunction χ) (({0, 1} : Set ℂ)ᶜ) := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h; apply hz; simp [h]
    have hz1 : z ≠ 1 := by intro h; apply hz; simp [h]
    exact (DirichletCharacter.differentiableAt_completedLFunction χ z
      (Or.inl hz0) (Or.inl hz1)).differentiableWithinAt
  exact hd.analyticAt (hopen.mem_nhds (by simp [hs0, hs1]))

private theorem mult_zero_even_S10b {r : ℕ} [NeZero r] {χ : DirichletCharacter ℂ r}
    (hprim : χ.IsPrimitive) (hr : r ≠ 1) (hev : χ.Even) :
    mult χ 0 = 1 := by
  have hne : χ ≠ 1 := ne_one_of_primitive_S10b hprim hr
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  let v : ℂ → ℂ := fun s => DirichletCharacter.completedLFunction χ s *
    ((Real.pi : ℂ) ^ (s / 2) * (1 / 2) * (Complex.Gamma (s / 2 + 1))⁻¹)
  have hLall : ∀ s : ℂ, DirichletCharacter.LFunction χ s = s * v s := by
    intro s
    have hGammaInv : (Complex.Gammaℝ s)⁻¹ =
        s * ((Real.pi : ℂ) ^ (s / 2) * (1 / 2) * (Complex.Gamma (s / 2 + 1))⁻¹) := by
      rw [Complex.Gammaℝ_def, mul_inv, ← Complex.cpow_neg,
        show -(-(s) / 2) = s / 2 by ring]
      have hrec := inv_Gamma_eq_prod_S10b 0 (s / 2)
      simp only [zero_add, Finset.range_one, Finset.prod_singleton] at hrec
      rw [hrec]
      ring_nf
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hr),
      DirichletCharacter.Even.gammaFactor_def hev, div_eq_mul_inv, hGammaInv]
    simp only [v]
    ring
  have hv_an : AnalyticAt ℂ v 0 := by
    have hcomp : AnalyticAt ℂ (DirichletCharacter.completedLFunction χ) 0 :=
      (DirichletCharacter.differentiable_completedLFunction hne).analyticAt 0
    have hpow : AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2)) 0 := by
      apply Differentiable.analyticAt
      intro s
      exact ((differentiable_id.div_const (2 : ℂ)).const_cpow (Or.inl hpi)).differentiableAt
    have hgam : AnalyticAt ℂ (fun s : ℂ => (Complex.Gamma (s / 2 + 1))⁻¹) 0 := by
      apply Differentiable.analyticAt
      exact Complex.differentiable_one_div_Gamma.comp
        ((differentiable_id.div_const (2 : ℂ)).add_const (1 : ℂ))
    exact hcomp.mul ((hpow.mul analyticAt_const).mul hgam)
  have hv0 : v 0 ≠ 0 := by
    have hc0 : DirichletCharacter.completedLFunction χ 0 ≠ 0 :=
      completed_ne_zero_of_re_nonpos_S10b hprim le_rfl (Or.inr hne)
    change DirichletCharacter.completedLFunction χ 0 *
      ((Real.pi : ℂ) ^ ((0 : ℂ) / 2) * (1 / 2) *
        (Complex.Gamma ((0 : ℂ) / 2 + 1))⁻¹) ≠ 0
    refine mul_ne_zero hc0 (mul_ne_zero (mul_ne_zero ?_ (by norm_num)) ?_)
    · simp
    · rw [show (0 : ℂ) / 2 + 1 = 1 by norm_num, Complex.Gamma_one]
      norm_num
  have ho : analyticOrderAt (DirichletCharacter.LFunction χ) 0 = ((1 : ℕ) : ℕ∞) := by
    rw [(DirichletCharacter.differentiable_LFunction hne).analyticAt 0 |>.analyticOrderAt_eq_natCast]
    refine ⟨v, hv_an, hv0, ?_⟩
    filter_upwards with s
    rw [hLall s]
    simp [sub_zero, pow_one, smul_eq_mul]
  unfold mult analyticOrderNatAt
  rw [ho]
  simp


/-! ## S10b helpers: trivial zero sums and strip zero sums -/

private lemma iteratedDeriv_eq_zero_on_Iio_S10b {Ψ : ℝ → ℝ}
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hzero : ∀ t, t < 1 → Ψ t = 0)
    (k : ℕ) {x : ℝ} (hx : x < 1) : iteratedDeriv k Ψ x = 0 := by
  induction k generalizing x with
  | zero => simpa using hzero x hx
  | succ k ih =>
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv k Ψ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
        exact ih hy
      rw [hev.deriv_eq]
      simp

private lemma iteratedDeriv_zero_deriv_support_subset_S10b {Ψ : ℝ → ℝ} (k : ℕ) :
    tsupport (iteratedDeriv k Ψ) ⊆ tsupport Ψ := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

private lemma intervalIntegrable_deriv_mul_cpow_S10b {Ψ : ℝ → ℝ}
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (j : ℕ) {c : ℂ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => ((iteratedDeriv j Ψ x : ℝ) : ℂ) * (x : ℂ) ^ c) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have hxmem : x ∈ Set.Icc a b := by
    have h := hx
    rw [Set.uIcc_of_le hab] at h
    exact h
  have hxpos : 0 < x := lt_of_lt_of_le ha hxmem.1
  apply ContinuousAt.continuousWithinAt
  have hc1 : ContinuousAt (fun x : ℝ => ((iteratedDeriv j Ψ x : ℝ) : ℂ)) x :=
    (Complex.continuous_ofReal.comp (hsm.continuous_iteratedDeriv j (by simp))).continuousAt
  have hc2 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ c) x := by
    apply Complex.continuousAt_ofReal_cpow_const
    right
    exact_mod_cast hxpos.ne'
  exact hc1.mul hc2

private lemma mellinR_flat_nonpos_bound_S10b {Ψ : ℝ → ℝ} {M : ℕ → ℝ}
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ)
    (hzero : ∀ t, t ≤ 1 → Ψ t = 0)
    (hsupp4 : ∀ x ∈ tsupport Ψ, x ≤ 4)
    (hb : ∀ k x, |iteratedDeriv k Ψ x| ≤ M k) (hM0 : 0 ≤ M 0)
    {s : ℂ} (hsre : s.re ≤ 0) :
    ‖mellinR Ψ s‖ ≤ 4 * M 0 := by
  have hzero_lt : ∀ t, t < 1 → Ψ t = 0 := fun t ht => hzero t ht.le
  have hsupp_half : tsupport Ψ ⊆ Set.Ioi (1 / 2 : ℝ) := by
    have h1 : tsupport Ψ ⊆ Set.Ici (1 : ℝ) := by
      refine closure_minimal ?_ isClosed_Ici
      intro x hx
      have hxne : Ψ x ≠ 0 := hx
      have hx1 : 1 < x := by
        by_contra hle
        push_neg at hle
        exact hxne (hzero x hle)
      exact le_of_lt hx1
    intro x hx
    have := h1 hx
    simp only [Set.mem_Ici] at this
    simp only [Set.mem_Ioi]
    linarith
  have hsuppIoc : tsupport Ψ ⊆ Set.Ioc (1 / 2 : ℝ) 4 :=
    fun x hx => ⟨hsupp_half hx, hsupp4 x hx⟩
  have hfin := mellinR_finite_interval_S10b Ψ (1 / 2) 4 (by norm_num) (by norm_num) hsuppIoc s
  set f : ℝ → ℂ := fun x => (Ψ x : ℂ) * (x : ℂ) ^ (s - 1) with hf
  have hfin' : mellinR Ψ s = ∫ x in (1 / 2 : ℝ)..4, f x := by
    rw [hfin]
  have h1 : IntervalIntegrable f volume (1 / 2 : ℝ) 1 := by
    have := intervalIntegrable_deriv_mul_cpow_S10b (Ψ := Ψ) hsm 0
      (c := (s - 1)) (a := (1 / 2 : ℝ)) (b := 1) (by norm_num) (by norm_num)
    simpa [f, iteratedDeriv_zero] using this
  have h2 : IntervalIntegrable f volume (1 : ℝ) 4 := by
    have := intervalIntegrable_deriv_mul_cpow_S10b (Ψ := Ψ) hsm 0
      (c := (s - 1)) (a := (1 : ℝ)) (b := 4) (by norm_num) (by norm_num)
    simpa [f, iteratedDeriv_zero] using this
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hfirst : ∫ x in (1 / 2 : ℝ)..1, f x = 0 := by
    have hcong : (∫ x in (1 / 2 : ℝ)..1, f x) = ∫ x in (1 / 2 : ℝ)..1, (0 : ℂ) :=
      intervalIntegral.integral_congr_Ioo_of_le (μ := volume) (f := f) (g := fun _ => (0 : ℂ))
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (by
          intro x hx
          have hx1 : x < 1 := hx.2
          simp [f, hzero_lt x hx1])
    rw [hcong]
    simp
  have hsecond : ‖∫ x in (1 : ℝ)..4, f x‖ ≤ 3 * M 0 := by
    have hbnd : ‖∫ x in (1 : ℝ)..4, f x‖ ≤ M 0 * |(4 : ℝ) - 1| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      have hxIoc : x ∈ Set.Ioc (1 : ℝ) 4 := by
        have hx' := hx
        rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 4)] at hx'
        exact hx'
      have hxpos : 0 < x := by linarith [hxIoc.1]
      have hxge : (1 : ℝ) ≤ x := hxIoc.1.le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
      have hsub : (s - 1).re = s.re - 1 := by simp
      rw [hsub]
      have hexp : s.re - 1 ≤ 0 := by linarith
      have hpow : x ^ (s.re - 1) ≤ 1 := by
        have h := Real.rpow_le_rpow_of_exponent_le hxge hexp
        rwa [Real.rpow_zero] at h
      have hΛ0 : |Ψ x| ≤ M 0 := by simpa using hb 0 x
      calc |Ψ x| * x ^ (s.re - 1) ≤ M 0 * 1 :=
            mul_le_mul hΛ0 hpow (by positivity) hM0
        _ = M 0 := by ring
    have hlen : |(4 : ℝ) - 1| = 3 := by norm_num
    rw [hlen] at hbnd
    nlinarith
  rw [hfin', ← hsplit, hfirst, zero_add]
  exact hsecond.trans (by nlinarith)

private lemma mellinR_neg_flat_bound_S10b {Ψ : ℝ → ℝ} {M : ℕ → ℝ}
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hcs : HasCompactSupport Ψ)
    (hzero : ∀ t, t ≤ 1 → Ψ t = 0)
    (hsupp4 : ∀ x ∈ tsupport Ψ, x ≤ 4)
    (hb : ∀ k x, |iteratedDeriv k Ψ x| ≤ M k) (hM2 : 0 ≤ M 2)
    (m : ℕ) (hm : 2 ≤ m) :
    ‖mellinR Ψ (-(m : ℂ))‖ ≤ 4 * M 2 / ((m : ℝ) * ((m : ℝ) - 1)) := by
  have hzero_lt : ∀ t, t < 1 → Ψ t = 0 := fun t ht => hzero t ht.le
  have hsupp_half : tsupport Ψ ⊆ Set.Ioi (1 / 2 : ℝ) := by
    have h1 : tsupport Ψ ⊆ Set.Ici (1 : ℝ) := by
      refine closure_minimal ?_ isClosed_Ici
      intro x hx
      have hxne : Ψ x ≠ 0 := hx
      have hx1 : 1 < x := by
        by_contra hle
        push_neg at hle
        exact hxne (hzero x hle)
      exact le_of_lt hx1
    intro x hx
    have := h1 hx
    simp only [Set.mem_Ici] at this
    simp only [Set.mem_Ioi]
    linarith
  have hsupp2 : tsupport (iteratedDeriv 2 Ψ) ⊆ Set.Ioc (1 / 2 : ℝ) 4 := by
    intro x hx
    have hx_tsp : x ∈ tsupport Ψ := iteratedDeriv_zero_deriv_support_subset_S10b 2 hx
    refine ⟨?_, hsupp4 x hx_tsp⟩
    by_contra hle
    push_neg at hle
    have hxlt1 : x < 1 := by linarith
    have hnev : iteratedDeriv 2 Ψ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hxlt1] with y hy
      exact iteratedDeriv_eq_zero_on_Iio_S10b hsm hzero_lt 2 hy
    have hnot : x ∉ tsupport (iteratedDeriv 2 Ψ) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      exact hnev
    exact hnot hx
  set s : ℂ := -(m : ℂ) with hs
  have hparts := mellinR_iterated_parts_S10b Ψ (1 / 2) (by norm_num) hsm hcs hsupp_half s 2
  have hPval : (∏ j ∈ Finset.range 2, (s + (j : ℂ))) = (((m : ℝ) * ((m : ℝ) - 1) : ℝ) : ℂ) := by
    rw [hs]
    rw [Finset.prod_range_succ, Finset.prod_range_one]
    push_cast
    ring
  have hPnorm : ‖(∏ j ∈ Finset.range 2, (s + (j : ℂ)))‖ = (m : ℝ) * ((m : ℝ) - 1) := by
    rw [hPval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    have hm2' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hPpos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := by
    have hm2' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hnormeq : ‖(∏ j ∈ Finset.range 2, (s + (j : ℂ)))‖ * ‖mellinR Ψ s‖ =
      ‖mellinR (iteratedDeriv 2 Ψ) (s + (2 : ℂ))‖ := by
    have h2 := congrArg norm hparts
    rw [norm_mul, norm_mul, norm_pow] at h2
    norm_num at h2
    rw [norm_prod]
    simpa using h2
  have hderiv : ‖mellinR (iteratedDeriv 2 Ψ) (s + (2 : ℂ))‖ ≤ 4 * M 2 := by
    have hfin := mellinR_finite_interval_S10b (iteratedDeriv 2 Ψ) (1 / 2) 4 (by norm_num)
      (by norm_num) hsupp2 (s + (2 : ℂ))
    rw [hfin]
    set g : ℝ → ℂ := fun x => ((iteratedDeriv 2 Ψ x : ℝ) : ℂ) * (x : ℂ) ^ ((s + (2 : ℂ)) - 1)
      with hg
    have h1 : IntervalIntegrable g volume (1 / 2 : ℝ) 1 := by
      have := intervalIntegrable_deriv_mul_cpow_S10b (Ψ := Ψ) hsm 2
        (c := ((s + (2 : ℂ)) - 1)) (a := (1 / 2 : ℝ)) (b := 1) (by norm_num) (by norm_num)
      exact this
    have h2 : IntervalIntegrable g volume (1 : ℝ) 4 := by
      have := intervalIntegrable_deriv_mul_cpow_S10b (Ψ := Ψ) hsm 2
        (c := ((s + (2 : ℂ)) - 1)) (a := (1 : ℝ)) (b := 4) (by norm_num) (by norm_num)
      exact this
    have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hfirst : ∫ x in (1 / 2 : ℝ)..1, g x = 0 := by
      have hcong : (∫ x in (1 / 2 : ℝ)..1, g x) = ∫ x in (1 / 2 : ℝ)..1, (0 : ℂ) :=
        intervalIntegral.integral_congr_Ioo_of_le (μ := volume) (f := g) (g := fun _ => (0 : ℂ))
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (by
            intro x hx
            have hx1 : x < 1 := hx.2
            have hzd : iteratedDeriv 2 Ψ x = 0 :=
              iteratedDeriv_eq_zero_on_Iio_S10b hsm hzero_lt 2 hx1
            simp [g, hzd])
      rw [hcong]
      simp
    have hsecond : ‖∫ x in (1 : ℝ)..4, g x‖ ≤ 3 * M 2 := by
      have hbnd : ‖∫ x in (1 : ℝ)..4, g x‖ ≤ M 2 * |(4 : ℝ) - 1| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro x hx
        have hxIoc : x ∈ Set.Ioc (1 : ℝ) 4 := by
          have hx' := hx
          rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 4)] at hx'
          exact hx'
        have hxpos : 0 < x := by linarith [hxIoc.1]
        have hxge : (1 : ℝ) ≤ x := hxIoc.1.le
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
        have hsub : ((s + (2 : ℂ)) - 1).re = -((m : ℝ) - 1) := by
          rw [hs]; simp; ring
        rw [hsub]
        have hexp : -((m : ℝ) - 1) ≤ 0 := by
          have hm2' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        have hpow : x ^ (-((m : ℝ) - 1)) ≤ 1 := by
          have h := Real.rpow_le_rpow_of_exponent_le hxge hexp
          rwa [Real.rpow_zero] at h
        have hΛ2 : |iteratedDeriv 2 Ψ x| ≤ M 2 := hb 2 x
        calc |iteratedDeriv 2 Ψ x| * x ^ (-((m : ℝ) - 1)) ≤ M 2 * 1 :=
              mul_le_mul hΛ2 hpow (by positivity) hM2
          _ = M 2 := by ring
      have hlen : |(4 : ℝ) - 1| = 3 := by norm_num
      rw [hlen] at hbnd
      nlinarith
    rw [← hsplit, hfirst, zero_add]
    exact hsecond.trans (by nlinarith)
  rw [le_div_iff₀ hPpos]
  calc ‖mellinR Ψ (-(m : ℂ))‖ * ((m : ℝ) * ((m : ℝ) - 1))
      = ‖(∏ j ∈ Finset.range 2, (s + (j : ℂ)))‖ * ‖mellinR Ψ s‖ := by
          rw [hPnorm]; ring
    _ = ‖mellinR (iteratedDeriv 2 Ψ) (s + (2 : ℂ))‖ := hnormeq
    _ ≤ 4 * M 2 := hderiv

private lemma sum_range_inv_succ_sq_le_two_S10b (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), (((n + 1 : ℕ) : ℝ)⁻¹) ^ 2) ≤ 2 := by
  have h := sum_range_succ_eq_sum_Icc_S10 (N + 1) (fun d : ℕ => ((d : ℝ)⁻¹) ^ 2)
  -- h : ∑ r∈range(N+1), ((r+1)⁻¹)^2 = ∑ d∈Icc 1 (N+1), (d⁻¹)^2
  have h2 : (∑ n ∈ Finset.range (N + 1), (((n + 1 : ℕ) : ℝ)⁻¹) ^ 2) =
      ∑ d ∈ Finset.Icc 1 (N + 1), ((d : ℝ)⁻¹) ^ 2 := by
    simpa using h
  rw [h2]
  exact sum_inv_sq_le_two_S10 (N + 1)

private lemma sum_abs_window_le_S10b (K : Finset ℤ) :
    (∑ k ∈ K, ((1 : ℝ) + |(k : ℝ)|)⁻¹ ^ 2) ≤ 4 := by
  classical
  let g : ℕ → ℝ := fun n => (((1 : ℝ) + (n : ℝ))⁻¹) ^ 2
  have hg0 : ∀ n, 0 ≤ g n := fun n => by positivity
  have hgsum : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), g n ≤ 2 := by
    intro N
    have h := sum_range_inv_succ_sq_le_two_S10b N
    have heq : (∑ n ∈ Finset.range (N + 1), g n) =
        ∑ n ∈ Finset.range (N + 1), (((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 := by
      apply Finset.sum_congr rfl
      intro n _
      simp [g, add_comm]
    rw [heq]
    exact h
  have hsumrange : ∀ M : ℕ, ∑ n ∈ Finset.range M, g n ≤ 2 := by
    intro M
    rcases M with _ | M
    · simp [g]
    · simpa using hgsum M
  let H : ℤ → ℝ := fun k => ((1 : ℝ) + |(k : ℝ)|)⁻¹ ^ 2
  have hHpos : ∀ k, H k = g k.natAbs := by
    intro k
    by_cases hk : 0 ≤ k
    · have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
        rw [abs_of_nonneg (by exact_mod_cast hk)]
        have hkZ : k = (k.natAbs : ℤ) := Int.eq_natAbs_of_nonneg hk
        rw [hkZ]
        norm_num
      change ((1 : ℝ) + |(k : ℝ)|)⁻¹ ^ 2 = ((1 : ℝ) + (k.natAbs : ℝ))⁻¹ ^ 2
      rw [habs]
    · have hkn : k < 0 := lt_of_not_ge hk
      have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
        rw [abs_of_neg (by exact_mod_cast hkn)]
        have hkZ : k = -(k.natAbs : ℤ) := Int.eq_neg_natAbs_of_nonpos hkn.le
        have hcast : (k : ℝ) = -(k.natAbs : ℝ) := by exact_mod_cast hkZ
        linarith
      change ((1 : ℝ) + |(k : ℝ)|)⁻¹ ^ 2 = ((1 : ℝ) + (k.natAbs : ℝ))⁻¹ ^ 2
      rw [habs]
  have hpart : ∀ (T : Finset ℤ), (∀ k ∈ T, 0 ≤ k) → (∑ k ∈ T, H k) ≤ 2 := by
    intro T hT
    have hinj : Set.InjOn (fun k : ℤ => k.natAbs) (T : Set ℤ) := by
      intro a ha b hb hab
      exact (Int.natAbs_inj_of_nonneg_of_nonneg (hT a ha) (hT b hb)).mp hab
    obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range (T.image (fun k : ℤ => k.natAbs))
    calc ∑ k ∈ T, H k = ∑ n ∈ T.image (fun k : ℤ => k.natAbs), g n := by
          simp_rw [hHpos]
          exact (Finset.sum_image (s := T) (f := fun n : ℕ => g n) hinj).symm
      _ ≤ ∑ n ∈ Finset.range M, g n :=
          Finset.sum_le_sum_of_subset_of_nonneg hM (fun n _ _ => hg0 n)
      _ ≤ 2 := hsumrange M
  have hpartneg : ∀ (T : Finset ℤ), (∀ k ∈ T, k ≤ 0) → (∑ k ∈ T, H k) ≤ 2 := by
    intro T hT
    have hinj : Set.InjOn (fun k : ℤ => k.natAbs) (T : Set ℤ) := by
      intro a ha b hb hab
      exact (Int.natAbs_inj_of_nonpos_of_nonpos (hT a ha) (hT b hb)).mp hab
    obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range (T.image (fun k : ℤ => k.natAbs))
    calc ∑ k ∈ T, H k = ∑ n ∈ T.image (fun k : ℤ => k.natAbs), g n := by
          simp_rw [hHpos]
          exact (Finset.sum_image (s := T) (f := fun n : ℕ => g n) hinj).symm
      _ ≤ ∑ n ∈ Finset.range M, g n :=
          Finset.sum_le_sum_of_subset_of_nonneg hM (fun n _ _ => hg0 n)
      _ ≤ 2 := hsumrange M
  have hsplit := Finset.sum_filter_add_sum_filter_not K (fun k : ℤ => 0 ≤ k) H
  have hpos := hpart (K.filter (fun k : ℤ => 0 ≤ k)) (fun k hk => (Finset.mem_filter.mp hk).2)
  have hneg := hpartneg (K.filter (fun k : ℤ => ¬ 0 ≤ k)) (fun k hk => by
    have h := (Finset.mem_filter.mp hk).2
    omega)
  rw [← hsplit]
  linarith

private lemma inv_quadratic_nonneg_S10b (m : ℕ) :
    0 ≤ ((m : ℝ) * ((m : ℝ) - 1) + 1)⁻¹ := by
  by_cases hm : m = 0
  · subst hm; norm_num
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    have hden : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) + 1 := by nlinarith
    positivity

private lemma sum_inv_quadratic_le_five_S10b (K : Finset ℕ) :
    (∑ m ∈ K, ((m : ℝ) * ((m : ℝ) - 1) + 1)⁻¹) ≤ 5 := by
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range K
  rcases N with _ | M
  · have hK : K = ∅ := Finset.subset_empty.mp hN
    simp [hK]
  · have hsumle : (∑ m ∈ K, ((m : ℝ) * ((m : ℝ) - 1) + 1)⁻¹) ≤
        ∑ m ∈ Finset.range (M + 1), ((m : ℝ) * ((m : ℝ) - 1) + 1)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hN (fun m _ _ => inv_quadratic_nonneg_S10b m)
    refine hsumle.trans ?_
    have hB : ∀ m : ℕ, ((m : ℝ) * ((m : ℝ) - 1) + 1)⁻¹ ≤
        (if m = 0 then (1 : ℝ) else 2 * ((m : ℝ)⁻¹) ^ 2) := by
      intro m
      by_cases hm0 : m = 0
      · subst hm0; simp
      · simp only [if_neg hm0]
        have hm1 : (1 : ℕ) ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hden : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) + 1 := by nlinarith
        have hm2pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
        have hineq : (m : ℝ) ^ 2 ≤ 2 * ((m : ℝ) * ((m : ℝ) - 1) + 1) := by
          nlinarith [sq_nonneg ((m : ℝ) - 1)]
        have hcomp : ((m : ℝ) * ((m : ℝ) - 1) + 1)⁻¹ ≤ 2 / (m : ℝ) ^ 2 := by
          rw [show ((m : ℝ) * ((m : ℝ) - 1) + 1)⁻¹ =
              1 / ((m : ℝ) * ((m : ℝ) - 1) + 1) by rw [one_div]]
          rw [div_le_div_iff₀ hden hm2pos]
          nlinarith
        calc ((m : ℝ) * ((m : ℝ) - 1) + 1)⁻¹ ≤ 2 / (m : ℝ) ^ 2 := hcomp
          _ = 2 * ((m : ℝ)⁻¹) ^ 2 := by rw [inv_pow]; field_simp
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (M + 1))
      (fun m : ℕ => 0 < m) (fun m : ℕ => (if m = 0 then (1 : ℝ) else 2 * ((m : ℝ)⁻¹) ^ 2))
    have hpos_filt : (∑ m ∈ (Finset.range (M + 1)).filter (fun m : ℕ => 0 < m),
        (if m = 0 then (1 : ℝ) else 2 * ((m : ℝ)⁻¹) ^ 2)) =
        2 * ∑ m ∈ (Finset.range (M + 1)).filter (fun m : ℕ => 0 < m), ((m : ℝ)⁻¹) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hpos : 0 < m := (Finset.mem_filter.mp hm).2
      have hm0 : m ≠ 0 := by omega
      simp [hm0]
    have hnonpos_filt : (∑ m ∈ (Finset.range (M + 1)).filter (fun m : ℕ => ¬ 0 < m),
        (if m = 0 then (1 : ℝ) else 2 * ((m : ℝ)⁻¹) ^ 2)) = 1 := by
      have hset : (Finset.range (M + 1)).filter (fun m : ℕ => ¬ 0 < m) = {0} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        omega
      rw [hset]
      simp
    have hsum_ite : (∑ m ∈ Finset.range (M + 1),
        (if m = 0 then (1 : ℝ) else 2 * ((m : ℝ)⁻¹) ^ 2)) =
        1 + 2 * ∑ m ∈ (Finset.range (M + 1)).filter (fun m : ℕ => 0 < m), ((m : ℝ)⁻¹) ^ 2 := by
      rw [← hsplit, hpos_filt, hnonpos_filt]
      ring
    calc (∑ m ∈ Finset.range (M + 1), ((m : ℝ) * ((m : ℝ) - 1) + 1)⁻¹)
        ≤ ∑ m ∈ Finset.range (M + 1),
            (if m = 0 then (1 : ℝ) else 2 * ((m : ℝ)⁻¹) ^ 2) :=
          Finset.sum_le_sum (fun m _ => hB m)
      _ = 1 + 2 * ∑ m ∈ (Finset.range (M + 1)).filter (fun m : ℕ => 0 < m),
            ((m : ℝ)⁻¹) ^ 2 := hsum_ite
      _ ≤ 1 + 2 * ∑ m ∈ Finset.Icc 1 (M + 1), ((m : ℝ)⁻¹) ^ 2 := by
          have hsub : (Finset.range (M + 1)).filter (fun m : ℕ => 0 < m) ⊆
              Finset.Icc 1 (M + 1) := by
            intro m hm
            rw [Finset.mem_filter, Finset.mem_range] at hm
            rw [Finset.mem_Icc]
            omega
          have hle : (∑ m ∈ (Finset.range (M + 1)).filter (fun m : ℕ => 0 < m),
              ((m : ℝ)⁻¹) ^ 2) ≤
              ∑ m ∈ Finset.Icc 1 (M + 1), ((m : ℝ)⁻¹) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)
          linarith
      _ ≤ 1 + 2 * 2 := by
          have h := sum_inv_sq_le_two_S10 (M + 1)
          linarith
      _ = 5 := by norm_num

private lemma log_mul_abs_add_two_le_S10b {r : ℕ} [NeZero r] (k : ℤ) :
    Real.log ((r : ℝ) * (|(k : ℝ)| + 2)) ≤
      2 * Real.log ((r : ℝ) + 2) * (|(k : ℝ)| + 1) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  set X : ℝ := |(k : ℝ)| with hX
  have hX0 : 0 ≤ X := abs_nonneg _
  have hbase : (0 : ℝ) < (r : ℝ) + 2 := by positivity
  have hA1 : (1 : ℝ) ≤ Real.log ((r : ℝ) + 2) := by
    rw [Real.le_log_iff_exp_le hbase]
    have := Real.exp_one_lt_three
    linarith
  have hle_arg : (r : ℝ) * (X + 2) ≤ ((r : ℝ) + 2) * (X + 2) := by
    have : 0 ≤ X + 2 := by linarith
    nlinarith
  have hlog1 : Real.log ((r : ℝ) * (X + 2)) ≤
      Real.log ((r : ℝ) + 2) + Real.log (X + 2) := by
    calc Real.log ((r : ℝ) * (X + 2)) ≤ Real.log (((r : ℝ) + 2) * (X + 2)) :=
          Real.log_le_log (by positivity) hle_arg
      _ = Real.log ((r : ℝ) + 2) + Real.log (X + 2) := by
          rw [Real.log_mul (by positivity) (by positivity)]
  have hlog2 : Real.log (X + 2) ≤ X + 1 := by
    have := Real.log_le_sub_one_of_pos (x := X + 2) (by linarith)
    linarith
  have hX1 : (1 : ℝ) ≤ X + 1 := by linarith
  have hA0 : 0 ≤ Real.log ((r : ℝ) + 2) := by linarith
  calc Real.log ((r : ℝ) * (X + 2))
      ≤ Real.log ((r : ℝ) + 2) + (X + 1) := by linarith
    _ ≤ 2 * Real.log ((r : ℝ) + 2) * (X + 1) := by
        have h1 : Real.log ((r : ℝ) + 2) ≤ Real.log ((r : ℝ) + 2) * (X + 1) := by
          nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (r : ℝ) + 2)]
        have h2 : X + 1 ≤ Real.log ((r : ℝ) + 2) * (X + 1) := by
          nlinarith
        nlinarith

private lemma trivial_zero_finset_sum_le_S10b {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} (hprim : χ.IsPrimitive)
    {Ψ : ℝ → ℝ} {M : ℕ → ℝ}
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hcs : HasCompactSupport Ψ)
    (hzero : ∀ t, t ≤ 1 → Ψ t = 0)
    (hsupp4 : ∀ x ∈ tsupport Ψ, x ≤ 4)
    (hb : ∀ k x, |iteratedDeriv k Ψ x| ≤ M k) (hM0 : 0 ≤ M 0) (hM2 : 0 ≤ M 2)
    (u : Finset {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re ≤ 0}) :
    ∑ ρ ∈ u, (mult χ (ρ : ℂ) : ℝ) * ‖mellinR Ψ (ρ : ℂ)‖ ≤ 80 * (M 0 + M 2) := by
  classical
  obtain ⟨a, ha⟩ := exists_parity_S10b χ
  let kOf : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re ≤ 0} → ℕ :=
    fun ρ => Classical.choose (zero_eq_trivial_of_re_nonpos_S10b hprim ha ρ.2.1 ρ.2.2)
  have hk_spec : ∀ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re ≤ 0},
      (ρ : ℂ) = -(((a : ℂ) + 2 * (kOf ρ : ℂ))) := fun ρ =>
    Classical.choose_spec (zero_eq_trivial_of_re_nonpos_S10b hprim ha ρ.2.1 ρ.2.2)
  let mOf : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re ≤ 0} → ℕ :=
    fun ρ => a + 2 * kOf ρ
  have hm_eq : ∀ ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re ≤ 0},
      (ρ : ℂ) = -((mOf ρ : ℕ) : ℂ) := by
    intro ρ
    rw [hk_spec ρ]
    congr 2
    simp [mOf]
  have hm_inj : Set.InjOn mOf (u : Set {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re ≤ 0}) := by
    intro ρ1 _ ρ2 _ h
    apply Subtype.ext
    have h1 := hm_eq ρ1
    have h2 := hm_eq ρ2
    rw [h] at h1
    exact h1.trans h2.symm
  have hpoint : ∀ ρ ∈ u, (mult χ (ρ : ℂ) : ℝ) * ‖mellinR Ψ (ρ : ℂ)‖ ≤
      16 * (M 0 + M 2) / (((mOf ρ : ℕ) : ℝ) * (((mOf ρ : ℕ) : ℝ) - 1) + 1) := by
    intro ρ hρ
    have hρzero : DirichletCharacter.LFunction χ (ρ : ℂ) = 0 := ρ.2.1
    have hρre : (ρ : ℂ).re ≤ 0 := ρ.2.2
    have hρc : (ρ : ℂ) = -((mOf ρ : ℕ) : ℂ) := hm_eq ρ
    by_cases hm0 : mOf ρ = 0
    · have hzeroρ : (ρ : ℂ) = 0 := by rw [hρc, hm0]; simp
      have hr : r ≠ 1 := by
        intro hr1
        subst hr1
        have hval := congrFun (DirichletCharacter.LFunction_modOne_eq (χ := χ)) (ρ : ℂ)
        have hζ : riemannZeta (ρ : ℂ) = 0 := hval.symm.trans hρzero
        have hζ0 : riemannZeta (0 : ℂ) = 0 := by simpa [hzeroρ] using hζ
        rw [riemannZeta_zero] at hζ0
        norm_num at hζ0
      have hev : χ.Even := by
        rcases ha with ⟨he, ha0⟩ | ⟨ho, ha1⟩
        · exact he
        · exfalso
          have hm : mOf ρ = 0 := hm0
          simp [mOf, ha1] at hm
      have hmult : mult χ (ρ : ℂ) = 1 := by
        rw [hzeroρ]
        exact mult_zero_even_S10b hprim hr hev
      have hmb : ‖mellinR Ψ (ρ : ℂ)‖ ≤ 16 * (M 0 + M 2) := by
        rw [hzeroρ]
        have hb0 : ‖mellinR Ψ 0‖ ≤ 4 * M 0 :=
          mellinR_flat_nonpos_bound_S10b hsm hzero hsupp4 hb hM0 le_rfl
        nlinarith
      have hden : (((mOf ρ : ℕ) : ℝ) * (((mOf ρ : ℕ) : ℝ) - 1) + 1) = 1 := by
        rw [hm0]; norm_num
      rw [hden, div_one, hmult]
      simpa using hmb
    · have hmpos : 0 < mOf ρ := Nat.pos_of_ne_zero hm0
      have hLid : ∀ s : ℂ, s ≠ 0 → DirichletCharacter.LFunction χ s =
          DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ (s + a))⁻¹ :=
        fun s hs => LFunction_eq_completed_mul_inv_S10b ha hs
      have hΛa : AnalyticAt ℂ (DirichletCharacter.completedLFunction χ)
          (-((a : ℂ) + 2 * (kOf ρ : ℂ))) := by
        have hmval : (mOf ρ : ℝ) = (a : ℝ) + 2 * (kOf ρ : ℝ) := by
          unfold mOf
          push_cast
          ring
        have hre2 : ((-((a : ℂ) + 2 * (kOf ρ : ℂ)))).re =
            -((a : ℝ) + 2 * (kOf ρ : ℝ)) := by
          simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_natCast,
            Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
          norm_num
        have hs0 : -((a : ℂ) + 2 * (kOf ρ : ℂ)) ≠ 0 := by
          intro h
          have hre := congrArg Complex.re h
          rw [hre2, Complex.zero_re] at hre
          have hposR : (0 : ℝ) < (mOf ρ : ℝ) := by exact_mod_cast hmpos
          linarith
        have hs1 : -((a : ℂ) + 2 * (kOf ρ : ℂ)) ≠ 1 := by
          intro h
          have hre := congrArg Complex.re h
          rw [hre2, Complex.one_re] at hre
          have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
          have hk0 : (0 : ℝ) ≤ (kOf ρ : ℝ) := Nat.cast_nonneg _
          linarith
        exact completed_analyticAt_S10b χ hs0 hs1
      have hΛne : ∀ s : ℂ, s.re ≤ 0 → s ≠ 0 →
          DirichletCharacter.completedLFunction χ s ≠ 0 := by
        intro s hs hs0
        exact completed_ne_zero_of_re_nonpos_S10b hprim hs (Or.inl hs0)
      have hLan : ∀ s : ℂ, s ≠ 1 →
          AnalyticAt ℂ (DirichletCharacter.LFunction χ) s :=
        fun s hs => LFunction_analyticAt_of_ne_one_S10b χ hs
      have hkne : a + 2 * kOf ρ ≠ 0 := by omega
      have hmult : mult χ (ρ : ℂ) = 1 := by
        have hc : (ρ : ℂ) = -((a : ℂ) + 2 * (kOf ρ : ℂ)) := hk_spec ρ
        rw [hc]
        exact mult_trivial_S10b ha hLid (kOf ρ) hΛa hΛne hLan hkne
      have hm_cast : (ρ : ℂ) = -(mOf ρ : ℂ) := hm_eq ρ
      have hmell : ‖mellinR Ψ (ρ : ℂ)‖ ≤
          16 * (M 0 + M 2) / (((mOf ρ : ℕ) : ℝ) * (((mOf ρ : ℕ) : ℝ) - 1) + 1) := by
        rw [hm_cast]
        by_cases hm1 : mOf ρ = 1
        · have hb1 : ‖mellinR Ψ (-(1 : ℂ))‖ ≤ 4 * M 0 := by
            have := mellinR_flat_nonpos_bound_S10b hsm hzero hsupp4 hb hM0
              (s := (-1 : ℂ)) (by norm_num)
            simpa using this
          have hden : (((mOf ρ : ℕ) : ℝ) * (((mOf ρ : ℕ) : ℝ) - 1) + 1) = 1 := by
            rw [hm1]; norm_num
          have hgoal : ‖mellinR Ψ (-((mOf ρ : ℕ) : ℂ))‖ = ‖mellinR Ψ (-(1 : ℂ))‖ := by
            rw [hm1]; norm_num
          rw [hden, div_one, hgoal]
          nlinarith
        · have hm2 : 2 ≤ mOf ρ := by omega
          have hb2 : ‖mellinR Ψ (-((mOf ρ : ℕ) : ℂ))‖ ≤
              4 * M 2 / (((mOf ρ : ℕ) : ℝ) * (((mOf ρ : ℕ) : ℝ) - 1)) :=
            mellinR_neg_flat_bound_S10b hsm hcs hzero hsupp4 hb hM2 (mOf ρ) hm2
          have hmm : (2 : ℝ) ≤ (mOf ρ : ℝ) := by exact_mod_cast hm2
          have hprod_pos : 0 < ((mOf ρ : ℝ) * ((mOf ρ : ℝ) - 1)) := by nlinarith
          have hp1 : (1 : ℝ) ≤ ((mOf ρ : ℝ) * ((mOf ρ : ℝ) - 1)) := by nlinarith
          have hp2 : ((mOf ρ : ℝ) * ((mOf ρ : ℝ) - 1) + 1) ≤
              2 * ((mOf ρ : ℝ) * ((mOf ρ : ℝ) - 1)) := by linarith
          have hSnonneg : 0 ≤ M 0 + M 2 := by linarith
          have h1 : 4 * M 2 / ((mOf ρ : ℝ) * ((mOf ρ : ℝ) - 1)) ≤
              8 * (M 0 + M 2) / ((mOf ρ : ℝ) * ((mOf ρ : ℝ) - 1)) := by
            apply div_le_div_of_nonneg_right _ hprod_pos.le
            nlinarith
          have h2 : 8 * (M 0 + M 2) / ((mOf ρ : ℝ) * ((mOf ρ : ℝ) - 1)) ≤
              16 * (M 0 + M 2) / ((mOf ρ : ℝ) * ((mOf ρ : ℝ) - 1) + 1) := by
            rw [div_le_div_iff₀ hprod_pos (by positivity)]
            have := mul_le_mul_of_nonneg_left hp2 hSnonneg
            nlinarith
          push_cast at hb2
          exact hb2.trans (h1.trans h2)
      rw [hmult]
      push_cast
      rw [one_mul]
      exact hmell
  have hsum1 : ∑ ρ ∈ u, (mult χ (ρ : ℂ) : ℝ) * ‖mellinR Ψ (ρ : ℂ)‖ ≤
      ∑ ρ ∈ u, 16 * (M 0 + M 2) /
        (((mOf ρ : ℕ) : ℝ) * (((mOf ρ : ℕ) : ℝ) - 1) + 1) :=
    Finset.sum_le_sum hpoint
  have hsum2 : (∑ ρ ∈ u, 16 * (M 0 + M 2) /
        (((mOf ρ : ℕ) : ℝ) * (((mOf ρ : ℕ) : ℝ) - 1) + 1)) =
      ∑ m ∈ u.image mOf, 16 * (M 0 + M 2) /
        (((m : ℕ) : ℝ) * (((m : ℕ) : ℝ) - 1) + 1) := by
    exact (Finset.sum_image (s := u)
      (f := fun m : ℕ => 16 * (M 0 + M 2) /
        (((m : ℕ) : ℝ) * (((m : ℕ) : ℝ) - 1) + 1)) hm_inj).symm
  have hK := sum_inv_quadratic_le_five_S10b (u.image mOf)
  have hconst : 0 ≤ 16 * (M 0 + M 2) := by positivity
  calc ∑ ρ ∈ u, (mult χ (ρ : ℂ) : ℝ) * ‖mellinR Ψ (ρ : ℂ)‖
      ≤ ∑ ρ ∈ u, 16 * (M 0 + M 2) /
          (((mOf ρ : ℕ) : ℝ) * (((mOf ρ : ℕ) : ℝ) - 1) + 1) := hsum1
    _ = ∑ m ∈ u.image mOf, 16 * (M 0 + M 2) /
          (((m : ℕ) : ℝ) * (((m : ℕ) : ℝ) - 1) + 1) := hsum2
    _ = 16 * (M 0 + M 2) *
          ∑ m ∈ u.image mOf, (((m : ℕ) : ℝ) * (((m : ℕ) : ℝ) - 1) + 1)⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        rw [div_eq_mul_inv]
    _ ≤ 16 * (M 0 + M 2) * 5 := by
        exact mul_le_mul_of_nonneg_left hK hconst
    _ = 80 * (M 0 + M 2) := by ring

private lemma strip_zero_finset_sum_le_S10b {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r}
    (Ψ : ℝ → ℝ) {C A : ℝ} (hC : 0 ≤ C) (hA0 : 0 ≤ A)
    (hAcount : ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (t : ℝ) (Z : Finset ℂ),
      (∀ ρ ∈ Z, DirichletCharacter.LFunction ψ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1) →
      ∑ ρ ∈ Z, (mult ψ ρ : ℝ) ≤ A * Real.log ((q : ℝ) * (|t| + 2)))
    (hdec : ∀ σ t : ℝ, 0 ≤ σ → σ ≤ 1 →
      ‖mellinR Ψ (((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤ C / (1 + |t|) ^ 3)
    (u : Finset {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}) :
    ∑ ρ ∈ u, (mult χ (ρ : ℂ) : ℝ) * ‖mellinR Ψ (ρ : ℂ)‖ ≤
      80 * A * C * Real.log ((r : ℝ) + 2) := by
  classical
  let kOf : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} → ℤ :=
    fun ρ => ⌊(ρ : ℂ).im⌋
  let K : Finset ℤ := u.image kOf
  let F : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} → ℝ :=
    fun ρ => (mult χ (ρ : ℂ) : ℝ) * ‖mellinR Ψ (ρ : ℂ)‖
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := u) (t := K) (g := kOf) (f := F)
    (fun ρ hρ => Finset.mem_image_of_mem kOf hρ)
  rw [← hfiber]
  have hfiberBound : ∀ k ∈ K,
      ∑ ρ ∈ u.filter (fun ρ => kOf ρ = k), F ρ ≤
        (8 * C / (1 + |(k : ℝ)|) ^ 3) *
          (A * Real.log ((r : ℝ) * (|(k : ℝ)| + 2))) := by
    intro k hk
    have hterm : ∀ ρ ∈ u.filter (fun ρ => kOf ρ = k),
        F ρ ≤ (8 * C / (1 + |(k : ℝ)|) ^ 3) * (mult χ (ρ : ℂ) : ℝ) := by
      intro ρ hρmem
      have hρu : ρ ∈ u := (Finset.mem_filter.mp hρmem).1
      have hkf : kOf ρ = k := (Finset.mem_filter.mp hρmem).2
      have hρzero : DirichletCharacter.LFunction χ (ρ : ℂ) = 0 := ρ.2.1
      have hρre0 : 0 < (ρ : ℂ).re := ρ.2.2.1
      have hρre1 : (ρ : ℂ).re < 1 := ρ.2.2.2
      have him_dec : (ρ : ℂ) = (((ρ : ℂ).re : ℂ) + ((ρ : ℂ).im : ℂ) * Complex.I) :=
        (Complex.re_add_im (ρ : ℂ)).symm
      have hnb : ‖mellinR Ψ (ρ : ℂ)‖ ≤ C / (1 + |(ρ : ℂ).im|) ^ 3 := by
        have h := hdec (ρ : ℂ).re (ρ : ℂ).im hρre0.le hρre1.le
        rw [Complex.re_add_im (ρ : ℂ)] at h
        exact h
      have hfloor : (k : ℝ) = ⌊(ρ : ℂ).im⌋ := by
        rw [← hkf]
      have hk1 : (k : ℝ) ≤ (ρ : ℂ).im := by rw [hfloor]; exact Int.floor_le _
      have hk2 : (ρ : ℂ).im < (k : ℝ) + 1 := by
        rw [hfloor]; exact Int.lt_floor_add_one _
      have himk : |(ρ : ℂ).im - (k : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have hden_ge : (1 + |(k : ℝ)|) / 2 ≤ 1 + |(ρ : ℂ).im| := by
        have hsub := abs_abs_sub_abs_le_abs_sub (ρ : ℂ).im (k : ℝ)
        have hb := abs_le.mp (hsub.trans himk)
        by_cases hkcase : |(k : ℝ)| ≤ 1
        · nlinarith [abs_nonneg ((ρ : ℂ).im)]
        · push_neg at hkcase
          have : (1 + |(k : ℝ)|) / 2 ≤ |(k : ℝ)| := by linarith
          nlinarith [hb.1, hb.2, abs_nonneg ((ρ : ℂ).im)]
      have hden_pos_im : 0 < 1 + |(ρ : ℂ).im| := by positivity
      have hden_pos_k : 0 < 1 + |(k : ℝ)| := by positivity
      have hcube : ((1 + |(k : ℝ)|) / 2) ^ 3 ≤ (1 + |(ρ : ℂ).im|) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hden_ge 3
      have hcube' : ((1 + |(k : ℝ)|) ^ 3) / 8 ≤ (1 + |(ρ : ℂ).im|) ^ 3 := by
        have : ((1 + |(k : ℝ)|) / 2) ^ 3 = ((1 + |(k : ℝ)|) ^ 3) / 8 := by ring
        linarith
      have hinv : 1 / (1 + |(ρ : ℂ).im|) ^ 3 ≤ 8 / (1 + |(k : ℝ)|) ^ 3 := by
        rw [show (8 : ℝ) / (1 + |(k : ℝ)|) ^ 3 =
            1 / (((1 + |(k : ℝ)|) ^ 3) / 8) by field_simp]
        have hnumden : 0 < (1 + |(ρ : ℂ).im|) ^ 3 := pow_pos hden_pos_im 3
        have hkden : 0 < (1 + |(k : ℝ)|) ^ 3 :=
          pow_pos (by linarith [abs_nonneg (k : ℝ)]) 3
        have hkden8 : 0 < ((1 + |(k : ℝ)|) ^ 3) / 8 := div_pos hkden (by norm_num)
        exact (one_div_le_one_div hnumden hkden8).mpr hcube'
      have hnb2 : ‖mellinR Ψ (ρ : ℂ)‖ ≤ 8 * C / (1 + |(k : ℝ)|) ^ 3 := by
        have hCden : 0 ≤ C / (1 + |(ρ : ℂ).im|) ^ 3 := by positivity
        calc ‖mellinR Ψ (ρ : ℂ)‖ ≤ C / (1 + |(ρ : ℂ).im|) ^ 3 := hnb
          _ = C * (1 / (1 + |(ρ : ℂ).im|) ^ 3) := by rw [div_eq_mul_inv, inv_eq_one_div]
          _ ≤ C * (8 / (1 + |(k : ℝ)|) ^ 3) :=
              mul_le_mul_of_nonneg_left hinv hC
          _ = 8 * C / (1 + |(k : ℝ)|) ^ 3 := by ring
      have hmult_nonneg : 0 ≤ (mult χ (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
      have hcoef_nonneg : 0 ≤ 8 * C / (1 + |(k : ℝ)|) ^ 3 := by positivity
      calc F ρ = (mult χ (ρ : ℂ) : ℝ) * ‖mellinR Ψ (ρ : ℂ)‖ := rfl
        _ ≤ (mult χ (ρ : ℂ) : ℝ) * (8 * C / (1 + |(k : ℝ)|) ^ 3) :=
            mul_le_mul_of_nonneg_left hnb2 hmult_nonneg
        _ = (8 * C / (1 + |(k : ℝ)|) ^ 3) * (mult χ (ρ : ℂ) : ℝ) := by ring
    calc ∑ ρ ∈ u.filter (fun ρ => kOf ρ = k), F ρ
        ≤ ∑ ρ ∈ u.filter (fun ρ => kOf ρ = k),
            (8 * C / (1 + |(k : ℝ)|) ^ 3) * (mult χ (ρ : ℂ) : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (8 * C / (1 + |(k : ℝ)|) ^ 3) *
            ∑ ρ ∈ u.filter (fun ρ => kOf ρ = k), (mult χ (ρ : ℂ) : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (8 * C / (1 + |(k : ℝ)|) ^ 3) *
            (A * Real.log ((r : ℝ) * (|(k : ℝ)| + 2))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          let Z : Finset ℂ := (u.filter (fun ρ => kOf ρ = k)).image Subtype.val
          have hcond : ∀ ρ ∈ Z, DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧
              ρ.re < 1 ∧ |ρ.im - (k : ℝ)| ≤ 1 := by
            intro z hz
            rw [Finset.mem_image] at hz
            obtain ⟨ρ, hρmem, rfl⟩ := hz
            have hkf : kOf ρ = k := (Finset.mem_filter.mp hρmem).2
            refine ⟨ρ.2.1, ρ.2.2.1, ρ.2.2.2, ?_⟩
            have hfloor : (k : ℝ) = ⌊(ρ : ℂ).im⌋ := by rw [← hkf]
            have hk1 : (k : ℝ) ≤ (ρ : ℂ).im := by rw [hfloor]; exact Int.floor_le _
            have hk2 : (ρ : ℂ).im < (k : ℝ) + 1 := by
              rw [hfloor]; exact Int.lt_floor_add_one _
            rw [abs_le]; constructor <;> linarith
          have hcount := hAcount r χ (k : ℝ) Z hcond
          have hsum_eq : ∑ ρ ∈ u.filter (fun ρ => kOf ρ = k), (mult χ (ρ : ℂ) : ℝ) =
              ∑ z ∈ Z, (mult χ z : ℝ) := by
            let Z : Finset ℂ := (u.filter (fun ρ => kOf ρ = k)).image Subtype.val
            have hinj : Set.InjOn (fun x : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
                0 < ρ.re ∧ ρ.re < 1} => (x : ℂ)) (u.filter (fun ρ => kOf ρ = k) : Set _) :=
              fun a _ b _ h => Subtype.ext h
            exact (Finset.sum_image (s := u.filter (fun ρ => kOf ρ = k))
              (f := fun z : ℂ => (mult χ z : ℝ)) hinj).symm
          rw [hsum_eq]
          exact hcount
  calc ∑ k ∈ K, ∑ ρ ∈ u.filter (fun ρ => kOf ρ = k), F ρ
      ≤ ∑ k ∈ K, (8 * C / (1 + |(k : ℝ)|) ^ 3) *
          (A * Real.log ((r : ℝ) * (|(k : ℝ)| + 2))) :=
        Finset.sum_le_sum hfiberBound
    _ ≤ ∑ k ∈ K, (16 * A * C * Real.log ((r : ℝ) + 2)) * ((1 + |(k : ℝ)|)⁻¹ ^ 2) := by
        apply Finset.sum_le_sum
        intro k hk
        have hlog := log_mul_abs_add_two_le_S10b (r := r) k
        have hcoef_nonneg : 0 ≤ 8 * C / (1 + |(k : ℝ)|) ^ 3 := by positivity
        have hden_pos : 0 < 1 + |(k : ℝ)| := by positivity
        calc (8 * C / (1 + |(k : ℝ)|) ^ 3) *
              (A * Real.log ((r : ℝ) * (|(k : ℝ)| + 2)))
            ≤ (8 * C / (1 + |(k : ℝ)|) ^ 3) *
                (A * (2 * Real.log ((r : ℝ) + 2) * (|(k : ℝ)| + 1))) := by
              apply mul_le_mul_of_nonneg_left _ hcoef_nonneg
              exact mul_le_mul_of_nonneg_left hlog hA0
          _ = (16 * A * C * Real.log ((r : ℝ) + 2)) *
                ((1 + |(k : ℝ)|)⁻¹ ^ 2) := by
              field_simp
              ring
    _ = (16 * A * C * Real.log ((r : ℝ) + 2)) *
          ∑ k ∈ K, ((1 + |(k : ℝ)|)⁻¹ ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ (16 * A * C * Real.log ((r : ℝ) + 2)) * 4 := by
        apply mul_le_mul_of_nonneg_left (sum_abs_window_le_S10b K) ?_
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
        have hlog_nonneg : 0 ≤ Real.log ((r : ℝ) + 2) := Real.log_nonneg (by linarith)
        positivity
    _ ≤ 80 * A * C * Real.log ((r : ℝ) + 2) := by
        have hlog_nonneg : 0 ≤ Real.log ((r : ℝ) + 2) := by
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
          exact Real.log_nonneg (by linarith)
        have hAC : 0 ≤ A * C := mul_nonneg hA0 hC
        nlinarith


/-! ## S10b helpers: lower bound at trivial zeros and the bracket bound -/

private lemma real_rpow_mul_continuousOn_S10b {Ψ : ℝ → ℝ}
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (c : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun x : ℝ => Ψ x * x ^ c) (Set.uIcc a b) := by
  intro x hx
  have hxmem : x ∈ Set.Icc a b := by
    have h := hx
    rw [Set.uIcc_of_le hab] at h
    exact h
  have hxpos : 0 < x := lt_of_lt_of_le ha hxmem.1
  apply ContinuousAt.continuousWithinAt
  have h1 : ContinuousAt (fun x : ℝ => Ψ x) x := hsm.continuous.continuousAt
  have h2 : ContinuousAt (fun x : ℝ => x ^ c) x := by
    apply Real.continuousAt_rpow_const
    exact Or.inl hxpos.ne'
  exact h1.mul h2

private lemma mellinR_neg_lower_bound_S10b {Ψ : ℝ → ℝ}
    (hnn : ∀ t, 0 ≤ Ψ t) (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ)
    (hsupp_low : tsupport Ψ ⊆ Set.Ioi (1 / 10 : ℝ))
    (hsupp4 : ∀ x ∈ tsupport Ψ, x ≤ 4)
    {u v c : ℝ} (hu : 1 / 10 < u) (huv : u < v) (hv1 : v < 1) (hc : 0 < c)
    (hΨ : ∀ t ∈ Set.Icc u v, c ≤ Ψ t) {m : ℕ} (hm : 1 ≤ m) :
    c * (v - u) * v ^ (-(m : ℝ) - 1) ≤ ‖mellinR Ψ (-(m : ℂ))‖ := by
  have hsuppIoc : tsupport Ψ ⊆ Set.Ioc (1 / 10 : ℝ) 4 :=
    fun x hx => ⟨hsupp_low hx, hsupp4 x hx⟩
  have hfin := mellinR_finite_interval_S10b Ψ (1 / 10) 4 (by norm_num) (by norm_num)
    hsuppIoc (-(m : ℂ))
  let F : ℝ → ℝ := fun t => Ψ t * t ^ ((-(m : ℝ)) - 1)
  have hcomplex_eq : mellinR Ψ (-(m : ℂ)) =
      ((∫ t in (1 / 10 : ℝ)..4, F t) : ℂ) := by
    rw [hfin]
    have hpt : (∫ x in (1 / 10 : ℝ)..4, (Ψ x : ℂ) * (x : ℂ) ^ ((-(m : ℂ)) - 1)) =
        ∫ x in (1 / 10 : ℝ)..4, ((F x : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have htmem : t ∈ Set.Icc (1 / 10 : ℝ) 4 := by
        have h := ht
        rw [Set.uIcc_of_le (by norm_num : (1 / 10 : ℝ) ≤ 4)] at h
        exact h
      have htpos : 0 < t := by linarith [htmem.1]
      have hcp : (t : ℂ) ^ ((-(m : ℂ)) - 1) = ((t ^ ((-(m : ℝ)) - 1) : ℝ) : ℂ) := by
        have h := Complex.ofReal_cpow htpos.le ((-(m : ℝ)) - 1)
        have hexp : (((-(m : ℝ)) - 1 : ℝ) : ℂ) = (-(m : ℂ)) - 1 := by
          push_cast
          ring
        rw [hexp] at h
        exact h.symm
      dsimp [F]
      rw [hcp, ← Complex.ofReal_mul]
    rw [hpt, intervalIntegral.integral_ofReal]
  have hF_cont : ContinuousOn F (Set.uIcc (1 / 10 : ℝ) 4) :=
    real_rpow_mul_continuousOn_S10b hsm _ (by norm_num) (by norm_num)
  have hFint : IntervalIntegrable F volume (1 / 10 : ℝ) 4 :=
    hF_cont.intervalIntegrable
  have hF_nonneg : ∀ t ∈ Set.Icc (1 / 10 : ℝ) 4, 0 ≤ F t := by
    intro t ht
    apply mul_nonneg (hnn t)
    exact Real.rpow_nonneg (by linarith [ht.1]) _
  have hF_nonneg_Ioc : 0 ≤ᵐ[volume.restrict (Set.Ioc (1 / 10 : ℝ) 4)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hF_nonneg t ⟨le_of_lt ht.1, ht.2⟩
  have hmono : (∫ t in u..v, F t) ≤ ∫ t in (1 / 10 : ℝ)..4, F t :=
    intervalIntegral.integral_mono_interval (le_of_lt hu) (le_of_lt huv)
      (by linarith) hF_nonneg_Ioc hFint
  have hlower : c * (v - u) * v ^ (-(m : ℝ) - 1) ≤ ∫ t in u..v, F t := by
    have hconst_le : ∀ t ∈ Set.Icc u v, c * v ^ (-(m : ℝ) - 1) ≤ F t := by
      intro t ht
      have htpos : 0 < t := by linarith [ht.1, hu]
      have htle : t ≤ v := ht.2
      have hpow_ge : v ^ (-(m : ℝ) - 1) ≤ t ^ (-(m : ℝ) - 1) :=
        Real.rpow_le_rpow_of_nonpos htpos htle (by linarith : (-(m : ℝ) - 1) ≤ 0)
      have hcΨ : c ≤ Ψ t := hΨ t ht
      calc c * v ^ (-(m : ℝ) - 1) ≤ Ψ t * v ^ (-(m : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right hcΨ (Real.rpow_nonneg (by linarith [htpos]) _)
        _ ≤ Ψ t * t ^ (-(m : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hpow_ge (hnn t)
    have hF_cont_uv : ContinuousOn F (Set.uIcc u v) :=
      hF_cont.mono (by
        intro x hx
        rw [Set.uIcc_of_le (by linarith : u ≤ v)] at hx
        rw [Set.uIcc_of_le (by norm_num : (1 / 10 : ℝ) ≤ 4)]
        exact ⟨by linarith [hx.1, hu], by linarith [hx.2, hv1]⟩)
    have hFint_uv : IntervalIntegrable F volume u v := hF_cont_uv.intervalIntegrable
    have hint_le := intervalIntegral.integral_mono_on (le_of_lt huv)
      (intervalIntegrable_const (μ := volume)) hFint_uv
      (fun t ht => hconst_le t ht)
    have hconst_int : (∫ t in u..v, c * v ^ (-(m : ℝ) - 1)) =
        c * (v - u) * v ^ (-(m : ℝ) - 1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith
  have hnorm : ‖mellinR Ψ (-(m : ℂ))‖ = ∫ t in (1 / 10 : ℝ)..4, F t := by
    rw [hcomplex_eq, intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_eq_abs]
    have hnn_int : 0 ≤ ∫ t in (1 / 10 : ℝ)..4, F t :=
      intervalIntegral.integral_nonneg (by norm_num) hF_nonneg
    exact abs_of_nonneg hnn_int
  rw [hnorm]
  exact hlower.trans hmono

private lemma exists_pos_interval_S10b {Ψ : ℝ → ℝ} (hcont : Continuous Ψ)
    (hnn : ∀ t, 0 ≤ Ψ t) {t0 : ℝ} (ht0low : 1 / 10 < t0) (ht01 : t0 < 1)
    (hpos0 : 0 < Ψ t0) :
    ∃ u v c : ℝ, 1 / 10 < u ∧ u < v ∧ v < 1 ∧ 0 < c ∧
      ∀ t ∈ Set.Icc u v, c ≤ Ψ t := by
  obtain ⟨δ1, hδ1pos, hδ1⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := t0)) (Ψ t0 / 2) (by positivity)
  let δ : ℝ := min (min (min (δ1 / 2) (t0 / 2)) ((t0 - 1 / 10) / 2)) ((1 - t0) / 2)
  have hδpos : 0 < δ := by
    refine lt_min ?_ ?_
    · refine lt_min ?_ ?_
      · refine lt_min ?_ ?_
        · linarith
        · linarith
      · linarith
    · linarith
  have hδle1 : δ ≤ δ1 / 2 :=
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδle_t0 : δ ≤ t0 / 2 :=
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδle_low : δ ≤ (t0 - 1 / 10) / 2 :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hδle_right : δ ≤ (1 - t0) / 2 := min_le_right _ _
  refine ⟨t0 - δ, t0 + δ, Ψ t0 / 2, ?_, ?_, ?_, by positivity, ?_⟩
  · have : δ ≤ (t0 - 1 / 10) / 2 := hδle_low
    linarith
  · linarith
  · have : δ ≤ (1 - t0) / 2 := hδle_right
    linarith
  · intro t ht
    have hdist_le : |t - t0| ≤ δ := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have hdist_lt : |t - t0| < δ1 := by
      have : δ ≤ δ1 / 2 := hδle1
      linarith
    have hdist_real : dist t t0 < δ1 := by
      simpa [Real.dist_eq] using hdist_lt
    have h := hδ1 hdist_real
    have hdist_abs : |Ψ t - Ψ t0| < Ψ t0 / 2 := by
      simpa [Real.dist_eq] using h
    rw [abs_lt] at hdist_abs
    linarith [hdist_abs.1]

private lemma PsiS10_zero_sum_eq_zero_of_below_S10b {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} (hprim : χ.IsPrimitive)
    {Ψ : ℝ → ℝ} (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hcs : HasCompactSupport Ψ)
    (hnn : ∀ t, 0 ≤ Ψ t)
    (hsupp_low : tsupport Ψ ⊆ Set.Ioi (1 / 10 : ℝ))
    (hsupp4 : ∀ x ∈ tsupport Ψ, x ≤ 4)
    {t0 : ℝ} (ht0low : 1 / 10 < t0) (ht01 : t0 < 1) (hpos0 : 0 < Ψ t0) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0},
      (mult χ ρ : ℂ) * mellinR Ψ ρ) = 0 := by
  classical
  obtain ⟨u, v, c, hu, huv, hv1, hc, hΨ⟩ :=
    exists_pos_interval_S10b hsm.continuous hnn ht0low ht01 hpos0
  obtain ⟨a, ha⟩ := exists_parity_S10b χ
  let mfun : ℕ → ℕ := fun k => a + 2 * (k + 1)
  have hmfun_ge : ∀ k, 2 ≤ mfun k := by
    intro k
    rcases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [mfun] <;> omega
  let ρfun : ℕ → {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0} := fun k =>
    ⟨-((mfun k : ℕ) : ℂ), by
      have hcoeeq : -((mfun k : ℕ) : ℂ) = -((a : ℂ) + 2 * ((k + 1 : ℕ) : ℂ)) := by
        congr 1
        simp [mfun]
      rw [hcoeeq]
      rcases ha with ⟨hev, rfl⟩ | ⟨ho, rfl⟩
      · have hz := DirichletCharacter.Even.LFunction_neg_two_mul_nat_add_one hev k
        convert hz using 2
        push_cast
        ring
      · have hz := DirichletCharacter.Odd.LFunction_neg_two_mul_nat_sub_one ho (k + 1)
        convert hz using 2
        push_cast
        ring⟩
  have hmult_one : ∀ k, mult χ (ρfun k) = 1 := by
    intro k
    have hLid : ∀ s : ℂ, s ≠ 0 → DirichletCharacter.LFunction χ s =
        DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ (s + a))⁻¹ :=
      fun s hs => LFunction_eq_completed_mul_inv_S10b ha hs
    have hmpos : 2 ≤ mfun k := hmfun_ge k
    have hcoeeq : -((mfun k : ℕ) : ℂ) = -((a : ℂ) + 2 * ((k + 1 : ℕ) : ℂ)) := by
      congr 1; simp [mfun]
    have hre_eq : ((-((a : ℂ) + 2 * ((k + 1 : ℕ) : ℂ)))).re =
        -((a : ℝ) + 2 * ((k + 1 : ℕ) : ℝ)) := by
      simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_natCast, Complex.mul_re,
        Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
      norm_num
    have hcoeeq_zero : -((a : ℂ) + 2 * ((k + 1 : ℕ) : ℂ)) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      rw [hre_eq, Complex.zero_re] at hre
      have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have hk0 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      linarith
    have hcoeeq_one : -((a : ℂ) + 2 * ((k + 1 : ℕ) : ℂ)) ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      rw [hre_eq, Complex.one_re] at hre
      have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have hk0 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hΛa : AnalyticAt ℂ (DirichletCharacter.completedLFunction χ)
        (-((a : ℂ) + 2 * ((k + 1 : ℕ) : ℂ))) :=
      completed_analyticAt_S10b χ hcoeeq_zero hcoeeq_one
    have hΛne : ∀ s : ℂ, s.re ≤ 0 → s ≠ 0 →
        DirichletCharacter.completedLFunction χ s ≠ 0 :=
      fun s hs hs0 => completed_ne_zero_of_re_nonpos_S10b hprim hs (Or.inl hs0)
    have hLan : ∀ s : ℂ, s ≠ 1 →
        AnalyticAt ℂ (DirichletCharacter.LFunction χ) s :=
      fun s hs => LFunction_analyticAt_of_ne_one_S10b χ hs
    have hkne : a + 2 * (k + 1) ≠ 0 := by
      have := hmfun_ge k
      simp [mfun] at this ⊢
    have h := mult_trivial_S10b ha hLid (k + 1) hΛa hΛne hLan hkne
    simpa [ρfun, hcoeeq] using h
  have hinj : Function.Injective ρfun := by
    intro k1 k2 h
    have hval := congrArg (fun z : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0} => (z : ℂ)) h
    simp only [ρfun] at hval
    have hre := congrArg Complex.re hval
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    have hm : mfun k1 = mfun k2 := by
      have h2 : ((mfun k1 : ℕ) : ℝ) = ((mfun k2 : ℕ) : ℝ) := by linarith
      exact_mod_cast h2
    simp [mfun] at hm
    omega
  have hterm_ge : ∀ k : ℕ,
      c * (v - u) * v ^ (-((mfun k : ℝ)) - 1) ≤
        ‖(mult χ (ρfun k) : ℂ) * mellinR Ψ (ρfun k)‖ := by
    intro k
    have hbt := mellinR_neg_lower_bound_S10b hnn hsm hsupp_low hsupp4 hu huv hv1 hc hΨ
      (m := mfun k) (by have := hmfun_ge k; omega)
    have hfun : ρfun k = -((mfun k : ℕ) : ℂ) := rfl
    rw [hmult_one k]
    have hval : ((ρfun k : ℂ)) = -((mfun k : ℕ) : ℂ) := rfl
    simpa [hval] using hbt
  have hnotsumm : ¬ Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0} =>
      ‖(mult χ ρ : ℂ) * mellinR Ψ ρ‖) := by
    intro hs
    have hseq : Summable (fun k : ℕ =>
        ‖(mult χ (ρfun k) : ℂ) * mellinR Ψ (ρfun k)‖) := hs.comp_injective hinj
    have htend : Tendsto (fun k : ℕ =>
        ‖(mult χ (ρfun k) : ℂ) * mellinR Ψ (ρfun k)‖) atTop (𝓝 0) :=
      hseq.tendsto_atTop_zero
    have hlt1 : ∀ᶠ k : ℕ in atTop,
        ‖(mult χ (ρfun k) : ℂ) * mellinR Ψ (ρfun k)‖ < 1 :=
      htend.eventually (Iio_mem_nhds zero_lt_one)
    have hvpos : 0 < v := by linarith [hu, huv]
    have hposr : (1 : ℝ) < v⁻¹ := (one_lt_inv₀ hvpos).2 hv1
    set R : ℝ := v⁻¹ with hR
    have hR1 : 1 < R := by rw [hR]; exact hposr
    have hpow : Tendsto (fun k : ℕ => (R ^ 2) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by nlinarith)
    have hCpos : 0 < c * (v - u) := mul_pos hc (by linarith)
    have hge1 : ∀ᶠ k : ℕ in atTop,
        1 ≤ c * (v - u) * v ^ (-((mfun k : ℝ)) - 1) := by
      have hev := hpow.eventually_ge_atTop ((c * (v - u))⁻¹)
      filter_upwards [hev] with k hk
      have hvpow_ge : (R ^ 2) ^ k ≤ v ^ (-((mfun k : ℝ)) - 1) := by
        have hmk : (mfun k : ℝ) ≥ (2 * (k : ℝ) + 2) := by
          have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
          simp [mfun]
          nlinarith
        have hexp_le : -((mfun k : ℝ)) - 1 ≤ -(2 * (k : ℝ) + 3) := by linarith
        have h1 : v ^ (-(2 * (k : ℝ) + 3)) ≤ v ^ (-((mfun k : ℝ)) - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hvpos hv1.le hexp_le
        have h2 : v ^ (-(2 * (k : ℝ) + 3)) = R ^ (2 * k + 3) := by
          have he : -(2 * (k : ℝ) + 3) = -(((2 * k + 3 : ℕ) : ℝ)) := by push_cast; ring
          rw [he, Real.rpow_neg hvpos.le, Real.rpow_natCast, hR, inv_pow]
        have h3 : R ^ (2 * k + 3) = R ^ 3 * (R ^ 2) ^ k := by
          rw [show 2 * k + 3 = 3 + 2 * k by omega, pow_add, pow_mul]
        have h4 : (1 : ℝ) ≤ R ^ 3 := one_le_pow₀ hR1.le
        have h5 : (1 : ℝ) ≤ R ^ 3 * (R ^ 2) ^ k := by
          have hR2 : (1 : ℝ) ≤ R ^ 2 := by nlinarith [hR1]
          have hk1 : (1 : ℝ) ≤ (R ^ 2) ^ k := one_le_pow₀ hR2
          calc (1 : ℝ) = 1 * 1 := by ring
            _ ≤ R ^ 3 * (R ^ 2) ^ k :=
                mul_le_mul h4 hk1 zero_le_one (by positivity)
        calc (R ^ 2) ^ k = 1 * (R ^ 2) ^ k := by ring
          _ ≤ R ^ 3 * (R ^ 2) ^ k := by
              exact mul_le_mul_of_nonneg_right h4 (pow_nonneg (by positivity) k)
          _ = R ^ (2 * k + 3) := h3.symm
          _ = v ^ (-(2 * (k : ℝ) + 3)) := h2.symm
          _ ≤ v ^ (-((mfun k : ℝ)) - 1) := h1
      have hk' : (c * (v - u))⁻¹ ≤ (R ^ 2) ^ k := hk
      have hCinv := inv_le_inv₀ hCpos (by positivity : 0 < (R ^ 2) ^ k)
      -- hk' is (c(v-u))⁻¹ ≤ (R^2)^k, multiply by c(v-u)
      have hprod : 1 ≤ c * (v - u) * (R ^ 2) ^ k := by
        have hle := mul_le_mul_of_nonneg_left hk' hCpos.le
        rwa [mul_inv_cancel₀ hCpos.ne'] at hle
      calc (1 : ℝ) = 1 := rfl
        _ ≤ c * (v - u) * (R ^ 2) ^ k := hprod
        _ ≤ c * (v - u) * v ^ (-((mfun k : ℝ)) - 1) := by
            apply mul_le_mul_of_nonneg_left hvpow_ge hCpos.le
    have hcontra := hlt1.and hge1
    obtain ⟨k, hk1, hk2⟩ := hcontra.exists
    have hge_term : 1 ≤ ‖(mult χ (ρfun k) : ℂ) * mellinR Ψ (ρfun k)‖ :=
      hk2.trans (hterm_ge k)
    linarith
  have htsum_zero : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0},
      ‖(mult χ ρ : ℂ) * mellinR Ψ ρ‖) = 0 :=
    tsum_eq_zero_of_not_summable hnotsumm
  have hbound : ‖∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0},
      (mult χ ρ : ℂ) * mellinR Ψ ρ‖ ≤ 0 := by
    refine (norm_tsum_le_tsum_norm_S10 (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0} =>
      (mult χ ρ : ℂ) * mellinR Ψ ρ)).trans ?_
    rw [htsum_zero]
  exact norm_le_zero_iff.mp hbound

private lemma strip_zero_finset_complex_le_S10b {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} (Ψ : ℝ → ℝ) {C A : ℝ} (hC : 0 ≤ C) (hA0 : 0 ≤ A)
    (hAcount : ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (t : ℝ) (Z : Finset ℂ),
      (∀ ρ ∈ Z, DirichletCharacter.LFunction ψ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1) →
      ∑ ρ ∈ Z, (mult ψ ρ : ℝ) ≤ A * Real.log ((q : ℝ) * (|t| + 2)))
    (hdec : ∀ σ t : ℝ, 0 ≤ σ → σ ≤ 1 →
      ‖mellinR Ψ (((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤ C / (1 + |t|) ^ 3)
    (S : Finset ℂ)
    (hS : ∀ z ∈ S, DirichletCharacter.LFunction χ z = 0 ∧ 0 < z.re ∧ z.re < 1) :
    ∑ z ∈ S, (mult χ z : ℝ) * ‖mellinR Ψ z‖ ≤ 80 * A * C * Real.log ((r : ℝ) + 2) := by
  let Zs := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}
  let f : {z // z ∈ S} → Zs := fun x =>
    ⟨x.1, ⟨(hS x.1 x.2).1, (hS x.1 x.2).2.1, (hS x.1 x.2).2.2⟩⟩
  let u : Finset Zs := S.attach.image f
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun y : Zs => (y : ℂ)) hab
  have hsum : ∑ z ∈ S, (mult χ z : ℝ) * ‖mellinR Ψ z‖ =
      ∑ ρ ∈ u, (mult χ (ρ : ℂ) : ℝ) * ‖mellinR Ψ (ρ : ℂ)‖ := by
    have h1 : ∑ ρ ∈ u, (mult χ (ρ : ℂ) : ℝ) * ‖mellinR Ψ (ρ : ℂ)‖ =
        ∑ x ∈ S.attach, (mult χ (x.1 : ℂ) : ℝ) * ‖mellinR Ψ (x.1 : ℂ)‖ := by
      dsimp [u]
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    rw [h1]
    rw [← Finset.sum_attach]
  rw [hsum]
  exact strip_zero_finset_sum_le_S10b Ψ hC hA0 hAcount hdec u

private lemma trivial_zero_finset_complex_le_S10b {r : ℕ} [NeZero r]
    {χ : DirichletCharacter ℂ r} (hprim : χ.IsPrimitive)
    {Ψ : ℝ → ℝ} {M : ℕ → ℝ}
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ) (hcs : HasCompactSupport Ψ)
    (hzero : ∀ t, t ≤ 1 → Ψ t = 0)
    (hsupp4 : ∀ x ∈ tsupport Ψ, x ≤ 4)
    (hb : ∀ k x, |iteratedDeriv k Ψ x| ≤ M k) (hM0 : 0 ≤ M 0) (hM2 : 0 ≤ M 2)
    (S : Finset ℂ)
    (hS : ∀ z ∈ S, DirichletCharacter.LFunction χ z = 0 ∧ z.re ≤ 0) :
    ∑ z ∈ S, (mult χ z : ℝ) * ‖mellinR Ψ z‖ ≤ 80 * (M 0 + M 2) := by
  let Zt := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re ≤ 0}
  let f : {z // z ∈ S} → Zt := fun x =>
    ⟨x.1, ⟨(hS x.1 x.2).1, (hS x.1 x.2).2⟩⟩
  let u : Finset Zt := S.attach.image f
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun y : Zt => (y : ℂ)) hab
  have hsum : ∑ z ∈ S, (mult χ z : ℝ) * ‖mellinR Ψ z‖ =
      ∑ ρ ∈ u, (mult χ (ρ : ℂ) : ℝ) * ‖mellinR Ψ (ρ : ℂ)‖ := by
    have h1 : ∑ ρ ∈ u, (mult χ (ρ : ℂ) : ℝ) * ‖mellinR Ψ (ρ : ℂ)‖ =
        ∑ x ∈ S.attach, (mult χ (x.1 : ℂ) : ℝ) * ‖mellinR Ψ (x.1 : ℂ)‖ := by
      dsimp [u]
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    rw [h1]
    rw [← Finset.sum_attach]
  rw [hsum]
  exact trivial_zero_finset_sum_le_S10b hprim hsm hcs hzero hsupp4 hb hM0 hM2 u

private lemma PsiS10_integral_norm_le_S10b {ϕ G : ℝ → ℝ} (hϕ : IsPhi ϕ)
    {N : ℕ} (hN3 : 3 ≤ N) (hN4 : N ≤ 4) (n1 : ℕ) (T : ℝ) (hT : 1 ≤ T)
    {M : ℕ → ℝ} (hb : ∀ k x, |iteratedDeriv k (PsiS10 ϕ G N n1 T) x| ≤ M k)
    (hM0 : 0 ≤ M 0) :
    ‖∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n1 T t : ℂ)‖ ≤ 4 * M 0 := by
  have hNpos : 0 < N := by omega
  have hN1 : 1 ≤ N := by omega
  set Ψ : ℝ → ℝ := PsiS10 ϕ G N n1 T with hΨ
  have hsuppIoc : tsupport Ψ ⊆ Set.Ioc (1 / 10 : ℝ) 4 := by
    have h := PsiS10_tsupport_subset_Icc_S10b (G := G) hϕ hNpos n1 T
    refine h.trans ?_
    intro x hx
    refine ⟨?_, ?_⟩
    · have hN3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      have hx1 : (3 : ℝ) / 5 ≤ x := by
        have := hx.1; linarith
      linarith
    · have hN4R : (N : ℝ) ≤ 4 := by exact_mod_cast hN4
      have := hx.2; nlinarith
  have hfin := mellinR_finite_interval_S10b Ψ (1 / 10) 4 (by norm_num) (by norm_num)
    hsuppIoc 1
  have heq : (∫ t in Set.Ioi (0 : ℝ), (Ψ t : ℂ)) = ∫ x in (1 / 10 : ℝ)..4, (Ψ x : ℂ) := by
    have h1 : (∫ t in Set.Ioi (0 : ℝ), (Ψ t : ℂ)) = mellinR Ψ 1 := by
      unfold mellinR
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      simp
    rw [h1, hfin]
    apply intervalIntegral.integral_congr
    intro x hx
    simp
  rw [heq]
  have hbnd : ‖∫ x in (1 / 10 : ℝ)..4, (Ψ x : ℂ)‖ ≤ M 0 * |(4 : ℝ) - 1 / 10| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hΛ0 : |Ψ x| ≤ M 0 := by simpa using hb 0 x
    simpa [Complex.norm_real, Real.norm_eq_abs] using hΛ0
  have hlen : |(4 : ℝ) - 1 / 10| = 39 / 10 := by norm_num
  rw [hlen] at hbnd
  nlinarith

private theorem PsiS10_bracket_bound_S10b (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G) :
    ∃ C0 C1 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧
      ∀ (N : ℕ), 3 ≤ N → N ≤ 4 → ∀ (n1 : ℕ) (T : ℝ), 1 ≤ T →
        ∀ {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
          ‖(if χ = 1 then ∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n1 T t : ℂ) else 0) -
            (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0},
              (mult χ ρ : ℂ) * mellinR (PsiS10 ϕ G N n1 T) ρ)‖ ≤
            C0 + C1 * Real.log ((r : ℝ) + 2) := by
  obtain ⟨M, hM⟩ := PsiS10_deriv_bound ϕ G hϕ hG
  have hMnonneg : ∀ k, 0 ≤ M k := by
    intro k
    exact le_trans (abs_nonneg _) (hM k 3 0 1 0 (by norm_num) le_rfl)
  obtain ⟨Cstrip, hCstrip0, hstrip⟩ := PsiS10_mellinR_strip_decay_S10b ϕ G hϕ hG
  obtain ⟨A, hA0, hAcount⟩ := zero_window_count_full_S10b
  refine ⟨80 * (M 0 + M 2) + 4 * M 0, 80 * A * Cstrip,
    by nlinarith [hMnonneg 0, hMnonneg 2], mul_nonneg (mul_nonneg (by norm_num) hA0) hCstrip0, ?_⟩
  intro N hN3 hN4 n1 T hT r hrinst χ hprim
  haveI : NeZero r := hrinst
  set Ψ : ℝ → ℝ := PsiS10 ϕ G N n1 T with hΨ
  have hNpos : 0 < N := by omega
  have hN1 : 1 ≤ N := by omega
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ := PsiS10_smooth hϕ hG N n1 T
  have hcs : HasCompactSupport Ψ := PsiS10_hasCompactSupport hϕ hNpos n1 T
  have hnn : ∀ t, 0 ≤ Ψ t := fun t => PsiS10_nonneg_S10b hϕ hG N n1 (by linarith) t
  have hb : ∀ k x, |iteratedDeriv k Ψ x| ≤ M k := fun k x => hM k N n1 T x hN1 hT
  have hsuppIcc := PsiS10_tsupport_subset_Icc_S10b (G := G) hϕ hNpos n1 T
  have hsupp_low : tsupport Ψ ⊆ Set.Ioi (1 / 10 : ℝ) := by
    refine hsuppIcc.trans ?_
    intro x hx
    have hN3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hx1 : (3 : ℝ) / 5 ≤ x := by
      have := hx.1; linarith
    show (1 / 10 : ℝ) < x
    linarith
  have hsupp4 : ∀ x ∈ tsupport Ψ, x ≤ 4 := by
    intro x hx
    have hN4R : (N : ℝ) ≤ 4 := by exact_mod_cast hN4
    have := (hsuppIcc hx).2
    nlinarith
  have hlog_nonneg : 0 ≤ Real.log ((r : ℝ) + 2) := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
    exact Real.log_nonneg (by linarith)
  have hC1_nonneg : 0 ≤ 80 * A * Cstrip := by positivity
  have hC1_log_nonneg : 0 ≤ (80 * A * Cstrip) * Real.log ((r : ℝ) + 2) :=
    mul_nonneg hC1_nonneg hlog_nonneg
  have hint : ‖∫ t in Set.Ioi (0 : ℝ), (Ψ t : ℂ)‖ ≤ 4 * M 0 :=
    PsiS10_integral_norm_le_S10b hϕ hN3 hN4 n1 T hT (M := M) hb (hMnonneg 0)
  by_cases hAcase : ∃ t0 : ℝ, 0 < t0 ∧ t0 < 1 ∧ Ψ t0 ≠ 0
  · obtain ⟨t0, ht00, ht01, hne0⟩ := hAcase
    have hpos0 : 0 < Ψ t0 := lt_of_le_of_ne (hnn t0) (Ne.symm hne0)
    have ht0low : 1 / 10 < t0 := by
      have hmem : t0 ∈ tsupport Ψ := subset_tsupport Ψ (by simpa [Function.mem_support] using hne0)
      exact hsupp_low hmem
    have hsum0 := PsiS10_zero_sum_eq_zero_of_below_S10b hprim hsm hcs hnn hsupp_low hsupp4
      ht0low ht01 hpos0
    have hI : ‖(if χ = 1 then ∫ t in Set.Ioi (0 : ℝ), (Ψ t : ℂ) else 0)‖ ≤ 4 * M 0 := by
      by_cases hχ1 : χ = 1
      · simp [hχ1]; exact hint
      · simp [hχ1]; nlinarith [hMnonneg 0]
    have hbr : ‖(if χ = 1 then ∫ t in Set.Ioi (0 : ℝ), (Ψ t : ℂ) else 0) -
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0},
          (mult χ ρ : ℂ) * mellinR Ψ ρ)‖ ≤ 4 * M 0 := by
      rw [hsum0, sub_zero]
      exact hI
    have hC0ge : 4 * M 0 ≤ 80 * (M 0 + M 2) + 4 * M 0 := by
      have hM0 := hMnonneg 0
      have hM2 := hMnonneg 2
      nlinarith
    linarith [hbr, hC0ge, hC1_log_nonneg]
  · push_neg at hAcase
    have hzero_lt1 : ∀ t, t < 1 → Ψ t = 0 := by
      intro t ht
      by_cases ht0 : 0 < t
      · exact hAcase t ht0 ht
      · push_neg at ht0
        by_contra hne
        have hmem : t ∈ tsupport Ψ := subset_tsupport Ψ (by simpa [Function.mem_support] using hne)
        have hlow := hsupp_low hmem
        have hlow' : (1 / 10 : ℝ) < t := hlow
        linarith
    have hzero_le1 : ∀ t, t ≤ 1 → Ψ t = 0 := by
      intro t ht
      by_cases ht1 : t < 1
      · exact hzero_lt1 t ht1
      · have ht_eq : t = 1 := by linarith
        subst ht_eq
        by_contra hne
        have hopen_pre : IsOpen (Ψ ⁻¹' (({0} : Set ℝ)ᶜ)) :=
          isOpen_compl_singleton.preimage hsm.continuous
        have hopen_supp : IsOpen (Function.support Ψ) := by
          rw [show Function.support Ψ = Ψ ⁻¹' (({0} : Set ℝ)ᶜ) by
            ext x
            simp [Function.support]]
          exact hopen_pre
        have hmem : (1 : ℝ) ∈ Function.support Ψ := by simpa [Function.mem_support] using hne
        obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hopen_supp 1 hmem
        let δ := min (ε / 2) (1 / 2)
        have hδpos : 0 < δ := lt_min (by positivity) (by norm_num)
        let x : ℝ := 1 - δ
        have hxball : x ∈ Metric.ball (1 : ℝ) ε := by
          rw [Metric.mem_ball, Real.dist_eq]
          have h1 : δ ≤ ε / 2 := min_le_left _ _
          have h2 : δ ≤ 1 / 2 := min_le_right _ _
          have hxneg : x - 1 = -δ := by simp [x]
          rw [hxneg, abs_neg, abs_of_pos hδpos]
          linarith
        have hxne : Ψ x ≠ 0 := by
          have := hball hxball
          simpa [Function.mem_support] using this
        have hx01 : 0 < x ∧ x < 1 := by
          have h2 : δ ≤ 1 / 2 := min_le_right _ _
          have hδpos' : 0 < δ := hδpos
          constructor <;> simp [x] <;> linarith
        exact hxne (hAcase x hx01.1 hx01.2)
    -- Bound the full zero sum via finite sums
    have hfinite : ∀ u : Finset {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0},
        ∑ ρ ∈ u, (mult χ (ρ : ℂ) : ℝ) * ‖mellinR Ψ (ρ : ℂ)‖ ≤
          80 * (M 0 + M 2) + 80 * A * Cstrip * Real.log ((r : ℝ) + 2) := by
      intro u
      let S : Finset ℂ := u.image Subtype.val
      have hsumS : ∑ ρ ∈ u, (mult χ (ρ : ℂ) : ℝ) * ‖mellinR Ψ (ρ : ℂ)‖ =
          ∑ z ∈ S, (mult χ z : ℝ) * ‖mellinR Ψ z‖ := by
        dsimp [S]
        exact (Finset.sum_image (s := u)
          (f := fun z : ℂ => (mult χ z : ℝ) * ‖mellinR Ψ z‖)
          Subtype.val_injective.injOn).symm
      rw [hsumS]
      let P : ℂ → Prop := fun z => 0 < z.re ∧ z.re < 1
      let SS : Finset ℂ := S.filter P
      let ST : Finset ℂ := S.filter (fun z => ¬ P z)
      have hsplit := Finset.sum_filter_add_sum_filter_not S P
        (fun z => (mult χ z : ℝ) * ‖mellinR Ψ z‖)
      have hSSmem : ∀ z ∈ S, P z → DirichletCharacter.LFunction χ z = 0 := by
        intro z hz _
        rw [Finset.mem_image] at hz
        obtain ⟨ρ, _, rfl⟩ := hz
        exact ρ.2
      have hSSbound : ∑ z ∈ SS, (mult χ z : ℝ) * ‖mellinR Ψ z‖ ≤
          80 * A * Cstrip * Real.log ((r : ℝ) + 2) := by
        refine strip_zero_finset_complex_le_S10b (χ := χ) (C := Cstrip) (A := A)
          Ψ hCstrip0 hA0 hAcount ?_ SS ?_
        · intro σ t hσ0 hσ1
          exact hstrip N hN3 hN4 n1 T hT σ t hσ0 hσ1
        · intro z hz
          rw [Finset.mem_filter] at hz
          exact ⟨hSSmem z hz.1 hz.2, hz.2.1, hz.2.2⟩
      have hSTbound : ∑ z ∈ ST, (mult χ z : ℝ) * ‖mellinR Ψ z‖ ≤ 80 * (M 0 + M 2) := by
        apply trivial_zero_finset_complex_le_S10b hprim hsm hcs hzero_le1 hsupp4 hb
          (hMnonneg 0) (hMnonneg 2) ST
        intro z hz
        rw [Finset.mem_filter] at hz
        have hzS := hz.1
        have hnP := hz.2
        have hz0 : DirichletCharacter.LFunction χ z = 0 := by
          rw [Finset.mem_image] at hzS
          obtain ⟨ρ, _, rfl⟩ := hzS
          exact ρ.2
        have hre_le : z.re ≤ 0 := by
          by_contra h
          push_neg at h
          have hre_lt : z.re < 1 := LFunction_zero_re_lt_one_S10b hprim hz0
          exact hnP ⟨h, hre_lt⟩
        exact ⟨hz0, hre_le⟩
      rw [← hsplit]
      linarith [hSSbound, hSTbound]
    have htsumnorm : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0},
        ‖(mult χ ρ : ℂ) * mellinR Ψ ρ‖) ≤
        80 * (M 0 + M 2) + 80 * A * Cstrip * Real.log ((r : ℝ) + 2) := by
      apply Real.tsum_le_of_sum_le (fun ρ => norm_nonneg _)
      intro u
      have hbridge : ∑ ρ ∈ u, ‖(mult χ ρ : ℂ) * mellinR Ψ ρ‖ =
          ∑ ρ ∈ u, (mult χ (ρ : ℂ) : ℝ) * ‖mellinR Ψ (ρ : ℂ)‖ := by
        apply Finset.sum_congr rfl
        intro ρ _
        rw [norm_mul, Complex.norm_natCast]
      rw [hbridge]
      exact hfinite u
    have hsum_norm : ‖∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0},
        (mult χ ρ : ℂ) * mellinR Ψ ρ‖ ≤
        80 * (M 0 + M 2) + 80 * A * Cstrip * Real.log ((r : ℝ) + 2) :=
      (norm_tsum_le_tsum_norm_S10 (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0} =>
        (mult χ ρ : ℂ) * mellinR Ψ ρ)).trans htsumnorm
    have hI : ‖(if χ = 1 then ∫ t in Set.Ioi (0 : ℝ), (Ψ t : ℂ) else 0)‖ ≤ 4 * M 0 := by
      by_cases hχ1 : χ = 1
      · simp [hχ1]; exact hint
      · simp [hχ1]; nlinarith [hMnonneg 0]
    have htri : ‖(if χ = 1 then ∫ t in Set.Ioi (0 : ℝ), (Ψ t : ℂ) else 0) -
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0},
          (mult χ ρ : ℂ) * mellinR Ψ ρ)‖ ≤
        4 * M 0 + (80 * (M 0 + M 2) + 80 * A * Cstrip * Real.log ((r : ℝ) + 2)) :=
      (norm_sub_le _ _).trans (add_le_add hI hsum_norm)
    have hrearr : 4 * M 0 + (80 * (M 0 + M 2) + 80 * A * Cstrip * Real.log ((r : ℝ) + 2)) =
        (80 * (M 0 + M 2) + 4 * M 0) + (80 * A * Cstrip) * Real.log ((r : ℝ) + 2) := by ring
    rwa [hrearr] at htri

private lemma log_add_two_le_rpow_S10b {X : ℕ} (hX : 2 ≤ X) :
    Real.log ((X : ℝ) + 2) ≤ 36 * (X : ℝ) ^ ((1 : ℝ) / 18) := by
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlog := Real.log_le_rpow_div (x := (X : ℝ) + 2) (by positivity) (by norm_num : (0 : ℝ) < 1 / 18)
  have hXplus : (X : ℝ) + 2 ≤ 2 * (X : ℝ) := by linarith
  have hpow : ((X : ℝ) + 2) ^ ((1 : ℝ) / 18) ≤ (2 * (X : ℝ)) ^ ((1 : ℝ) / 18) :=
    Real.rpow_le_rpow (by positivity) hXplus (by norm_num)
  have h2X : (2 * (X : ℝ)) ^ ((1 : ℝ) / 18) =
      (2 : ℝ) ^ ((1 : ℝ) / 18) * (X : ℝ) ^ ((1 : ℝ) / 18) :=
    Real.mul_rpow (by norm_num) hX0.le
  have h2le : (2 : ℝ) ^ ((1 : ℝ) / 18) ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) / 18 ≤ 1)
    simpa using this
  have hXpow0 : 0 ≤ (X : ℝ) ^ ((1 : ℝ) / 18) := Real.rpow_nonneg hX0.le _
  have hdiv : Real.log ((X : ℝ) + 2) ≤ 18 * ((X : ℝ) + 2) ^ ((1 : ℝ) / 18) := by
    calc Real.log ((X : ℝ) + 2) ≤ ((X : ℝ) + 2) ^ ((1 : ℝ) / 18) / (1 / 18) := hlog
      _ = 18 * ((X : ℝ) + 2) ^ ((1 : ℝ) / 18) := by ring
  have hpowle : ((X : ℝ) + 2) ^ ((1 : ℝ) / 18) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 18) := by
    calc ((X : ℝ) + 2) ^ ((1 : ℝ) / 18) ≤ (2 * (X : ℝ)) ^ ((1 : ℝ) / 18) := hpow
      _ = (2 : ℝ) ^ ((1 : ℝ) / 18) * (X : ℝ) ^ ((1 : ℝ) / 18) := h2X
      _ ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 18) := mul_le_mul_of_nonneg_right h2le hXpow0
  linarith

private lemma innerExpS10_small_sq_S10b (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X →
      (∑ N ∈ Finset.Icc 1 4,
        ‖innerExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2) ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  obtain ⟨C0, C1, hC0, hC1, hbracket⟩ := PsiS10_bracket_bound_S10b ϕ G hϕ hG
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨8 * 625 * (C0 + 36 * C1) ^ 2 / (Real.log 2) ^ 5, by positivity, fun X hX => ?_⟩
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  set R : ℝ := (X : ℝ) ^ ϑ with hR
  set M : ℕ := ⌊R⌋₊ with hM
  set Tf : ℕ → ℝ := fun q => R ^ (-(1 / 4) : ℝ) * (X : ℝ) * q / R with hTf
  have hR0 : 0 < R := by rw [hR]; exact Real.rpow_pos_of_pos hX0 ϑ
  have hR1 : 1 ≤ R := by rw [hR]; exact Real.one_le_rpow hX1 hϑ0.le
  have hMle : (M : ℝ) ≤ R := by rw [hM]; exact Nat.floor_le hR0.le
  have hcoef : R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R = (X : ℝ) ^ (1 - 5 * ϑ / 4) := by
    have e1 : R ^ (-(1 / 4) : ℝ) = (X : ℝ) ^ (ϑ * (-(1 / 4))) := by
      rw [hR]; exact (Real.rpow_mul hX0.le ϑ (-(1 / 4))).symm
    have e2 : (X : ℝ) / R = (X : ℝ) ^ (1 - ϑ) := by
      rw [hR, Real.rpow_sub hX0, Real.rpow_one]
    have e3 : R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R = R ^ (-(1 / 4) : ℝ) * ((X : ℝ) / R) := by ring
    rw [e3, e1, e2, ← Real.rpow_add hX0]
    congr 1
    ring
  have hbase1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 - 5 * ϑ / 4) :=
    Real.one_le_rpow hX1 (by linarith)
  have hTf_ge : ∀ q : ℕ, 1 ≤ Tf (q + 1) := by
    intro q
    have heq : Tf (q + 1) = ((X : ℝ) ^ (1 - 5 * ϑ / 4)) * ((q + 1 : ℕ) : ℝ) := by
      simp only [hTf]
      rw [show R ^ (-(1 / 4) : ℝ) * (X : ℝ) * ((q + 1 : ℕ) : ℝ) / R =
          (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) * ((q + 1 : ℕ) : ℝ) by ring, hcoef]
    rw [heq]
    have hq : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le q)
    have hbase0 : 0 ≤ (X : ℝ) ^ (1 - 5 * ϑ / 4) := by linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (X : ℝ) ^ (1 - 5 * ϑ / 4) * ((q + 1 : ℕ) : ℝ) :=
          mul_le_mul hbase1 hq (by norm_num) hbase0
  have hlogX_le : Real.log ((X : ℝ) + 2) ≤ 36 * (X : ℝ) ^ ((1 : ℝ) / 18) :=
    log_add_two_le_rpow_S10b hX
  have hlogXpow_ge_one : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 18) := Real.one_le_rpow hX1 (by norm_num)
  have hCbr : ∀ (r2 : ℕ), r2 < M → C0 + C1 * Real.log (((r2 + 1 : ℕ) : ℝ) + 2) ≤
      (C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18) := by
    intro r2 hr2
    have hrM : ((r2 + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr hr2
    have hle : ((r2 + 1 : ℕ) : ℝ) + 2 ≤ (X : ℝ) + 2 := by
      have hMleX : (M : ℝ) ≤ (X : ℝ) := by
        have hRX : R ≤ (X : ℝ) := by
          rw [hR]
          calc (X : ℝ) ^ ϑ ≤ (X : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
            _ = (X : ℝ) := Real.rpow_one (X : ℝ)
        linarith
      linarith
    have hlogle : Real.log (((r2 + 1 : ℕ) : ℝ) + 2) ≤ Real.log ((X : ℝ) + 2) :=
      Real.log_le_log (by positivity) hle
    have hC1log : C1 * Real.log (((r2 + 1 : ℕ) : ℝ) + 2) ≤
        C1 * (36 * (X : ℝ) ^ ((1 : ℝ) / 18)) :=
      mul_le_mul_of_nonneg_left (hlogle.trans hlogX_le) hC1
    have hC0le : C0 ≤ C0 * (X : ℝ) ^ ((1 : ℝ) / 18) := by
      calc C0 = C0 * 1 := by ring
        _ ≤ C0 * (X : ℝ) ^ ((1 : ℝ) / 18) :=
            mul_le_mul_of_nonneg_left hlogXpow_ge_one hC0
    nlinarith
  -- bound each N = 3,4
  have hNbound : ∀ N : ℕ, 3 ≤ N → N ≤ 4 →
      ‖innerExpS10 ϕ G N R Tf‖ ≤ 25 * (C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18) * (M : ℝ) ^ ((5 : ℝ) / 2) := by
    intro N hN3 hN4
    have hN1 : 1 ≤ N := by omega
    have hsumΛ : (∑ n1 ∈ Finset.range (N + 1), vonMangoldt n1) ≤ 25 := by
      have h1 := sum_vonMangoldt_range_le_S10 N
      have hN4R : (N : ℝ) ≤ 4 := by exact_mod_cast hN4
      have : ((N : ℝ) + 1) ^ 2 ≤ 25 := by
        have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        nlinarith
      exact h1.trans this
    have hsumΛ0 : 0 ≤ ∑ n1 ∈ Finset.range (N + 1), vonMangoldt n1 :=
      Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)
    unfold innerExpS10
    refine (norm_sum_le _ _).trans ?_
    have hstep1 : ∀ r1 ∈ Finset.range M,
        ‖∑ r2 ∈ Finset.range M,
          ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
            if χ1.IsPrimitive ∧ χ2.IsPrimitive then
              ∑ q ∈ Finset.range M, Aq χ1 χ2 N (q + 1) *
                ∑ n1 ∈ Finset.range (N + 1), (vonMangoldt n1 : ℂ) * χ1 n1 *
                  ((if χ2 = 1 then ∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n1 (Tf (q + 1)) t : ℂ) else 0) -
                    ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ2 ρ = 0},
                      (mult χ2 ρ : ℂ) * mellinR (PsiS10 ϕ G N n1 (Tf (q + 1))) ρ)
            else 0‖
        ≤ 25 * (C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18) *
            ∑ r2 ∈ Finset.range M,
              ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
                if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                  ∑ q ∈ Finset.range M, ‖Aq χ1 χ2 N (q + 1)‖
                else 0 := by
      intro r1 hr1
      refine (norm_sum_le _ _).trans ?_
      have hstep2 : ∀ r2 ∈ Finset.range M,
          ‖∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
              if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                ∑ q ∈ Finset.range M, Aq χ1 χ2 N (q + 1) *
                  ∑ n1 ∈ Finset.range (N + 1), (vonMangoldt n1 : ℂ) * χ1 n1 *
                    ((if χ2 = 1 then ∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n1 (Tf (q + 1)) t : ℂ) else 0) -
                      ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ2 ρ = 0},
                        (mult χ2 ρ : ℂ) * mellinR (PsiS10 ϕ G N n1 (Tf (q + 1))) ρ)
              else 0‖
          ≤ (25 * (C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18)) *
              ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
                if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                  ∑ q ∈ Finset.range M, ‖Aq χ1 χ2 N (q + 1)‖
                else 0 := by
        intro r2 hr2
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun χ1 _ => ?_)
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun χ2 _ => ?_)
        by_cases hp : χ1.IsPrimitive ∧ χ2.IsPrimitive
        · simp only [if_pos hp]
          refine (norm_sum_le _ _).trans ?_
          have hq : ∀ q ∈ Finset.range M,
              ‖Aq χ1 χ2 N (q + 1) *
                  ∑ n1 ∈ Finset.range (N + 1), (vonMangoldt n1 : ℂ) * χ1 n1 *
                    ((if χ2 = 1 then ∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n1 (Tf (q + 1)) t : ℂ) else 0) -
                      ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ2 ρ = 0},
                        (mult χ2 ρ : ℂ) * mellinR (PsiS10 ϕ G N n1 (Tf (q + 1))) ρ)‖
              ≤ (25 * (C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18)) * ‖Aq χ1 χ2 N (q + 1)‖ := by
            intro q hqmem
            have hinn : ‖∑ n1 ∈ Finset.range (N + 1), (vonMangoldt n1 : ℂ) * χ1 n1 *
                  ((if χ2 = 1 then ∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n1 (Tf (q + 1)) t : ℂ) else 0) -
                    ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ2 ρ = 0},
                      (mult χ2 ρ : ℂ) * mellinR (PsiS10 ϕ G N n1 (Tf (q + 1))) ρ)‖
                ≤ 25 * (C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18) := by
              refine (norm_sum_le _ _).trans ?_
              have hpt : ∀ n1 ∈ Finset.range (N + 1),
                  ‖(vonMangoldt n1 : ℂ) * χ1 n1 *
                    ((if χ2 = 1 then ∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n1 (Tf (q + 1)) t : ℂ) else 0) -
                      ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ2 ρ = 0},
                        (mult χ2 ρ : ℂ) * mellinR (PsiS10 ϕ G N n1 (Tf (q + 1))) ρ)‖
                    ≤ vonMangoldt n1 * ((C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18)) := by
                intro n1 hn1
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg vonMangoldt_nonneg]
                have hχ1le : ‖χ1 n1‖ ≤ 1 := DirichletCharacter.norm_le_one χ1 _
                have hbr := hbracket N hN3 hN4 n1 (Tf (q + 1)) (hTf_ge q) χ2 hp.2
                have hbr2 : ‖(if χ2 = 1 then ∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n1 (Tf (q + 1)) t : ℂ) else 0) -
                    ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ2 ρ = 0},
                      (mult χ2 ρ : ℂ) * mellinR (PsiS10 ϕ G N n1 (Tf (q + 1))) ρ‖
                    ≤ (C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18) :=
                  hbr.trans (hCbr r2 (Finset.mem_range.mp hr2))
                have hχ2le : ‖χ2 n1‖ ≤ 1 := DirichletCharacter.norm_le_one χ2 _
                have hbr2' : ‖(if χ2 = 1 then ∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n1 (Tf (q + 1)) t : ℂ) else 0) -
                    ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ2 ρ = 0},
                      (mult χ2 ρ : ℂ) * mellinR (PsiS10 ϕ G N n1 (Tf (q + 1))) ρ‖
                    ≤ (C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18) := hbr2
                calc vonMangoldt n1 * ‖χ1 n1‖ *
                    ‖(if χ2 = 1 then ∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n1 (Tf (q + 1)) t : ℂ) else 0) -
                      ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ2 ρ = 0},
                        (mult χ2 ρ : ℂ) * mellinR (PsiS10 ϕ G N n1 (Tf (q + 1))) ρ‖
                    ≤ vonMangoldt n1 * 1 * ((C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18)) := by
                      apply mul_le_mul
                      · exact mul_le_mul_of_nonneg_left hχ1le vonMangoldt_nonneg
                      · exact hbr2'
                      · exact norm_nonneg _
                      · exact mul_nonneg vonMangoldt_nonneg zero_le_one
                  _ = vonMangoldt n1 * ((C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18)) := by ring
              calc ∑ n1 ∈ Finset.range (N + 1),
                    ‖(vonMangoldt n1 : ℂ) * χ1 n1 *
                      ((if χ2 = 1 then ∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n1 (Tf (q + 1)) t : ℂ) else 0) -
                        ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ2 ρ = 0},
                          (mult χ2 ρ : ℂ) * mellinR (PsiS10 ϕ G N n1 (Tf (q + 1))) ρ)‖
                  ≤ ∑ n1 ∈ Finset.range (N + 1),
                      vonMangoldt n1 * ((C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18)) :=
                    Finset.sum_le_sum hpt
                _ = (∑ n1 ∈ Finset.range (N + 1), vonMangoldt n1) *
                      ((C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18)) := by rw [Finset.sum_mul]
                _ ≤ 25 * ((C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18)) :=
                    mul_le_mul_of_nonneg_right hsumΛ (by positivity)
                _ = 25 * (C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18) := by ring
            calc ‖Aq χ1 χ2 N (q + 1) * (∑ n1 ∈ Finset.range (N + 1),
                  (vonMangoldt n1 : ℂ) * χ1 n1 *
                    ((if χ2 = 1 then ∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n1 (Tf (q + 1)) t : ℂ) else 0) -
                      ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ2 ρ = 0},
                        (mult χ2 ρ : ℂ) * mellinR (PsiS10 ϕ G N n1 (Tf (q + 1))) ρ))‖
                = ‖Aq χ1 χ2 N (q + 1)‖ *
                    ‖∑ n1 ∈ Finset.range (N + 1), (vonMangoldt n1 : ℂ) * χ1 n1 *
                      ((if χ2 = 1 then ∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n1 (Tf (q + 1)) t : ℂ) else 0) -
                        ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ2 ρ = 0},
                          (mult χ2 ρ : ℂ) * mellinR (PsiS10 ϕ G N n1 (Tf (q + 1))) ρ)‖ := norm_mul _ _
              _ ≤ ‖Aq χ1 χ2 N (q + 1)‖ *
                    (25 * (C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18)) :=
                    mul_le_mul_of_nonneg_left hinn (norm_nonneg _)
              _ = (25 * (C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18)) *
                    ‖Aq χ1 χ2 N (q + 1)‖ := by ring
          calc ∑ q ∈ Finset.range M,
                ‖Aq χ1 χ2 N (q + 1) * (∑ n1 ∈ Finset.range (N + 1),
                  (vonMangoldt n1 : ℂ) * χ1 n1 *
                    ((if χ2 = 1 then ∫ t in Set.Ioi (0 : ℝ), (PsiS10 ϕ G N n1 (Tf (q + 1)) t : ℂ) else 0) -
                      ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ2 ρ = 0},
                        (mult χ2 ρ : ℂ) * mellinR (PsiS10 ϕ G N n1 (Tf (q + 1))) ρ))‖
              ≤ ∑ q ∈ Finset.range M,
                  (25 * (C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18)) *
                    ‖Aq χ1 χ2 N (q + 1)‖ := Finset.sum_le_sum hq
            _ = (25 * (C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18)) *
                  ∑ q ∈ Finset.range M, ‖Aq χ1 χ2 N (q + 1)‖ := by rw [Finset.mul_sum]
        · simp [hp]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hstep2
    refine (Finset.sum_le_sum hstep1).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_norm_Aq_chars_triple_le_S10 (N : ℤ) M) (by positivity)
  -- sum over N in Icc 1 4
  have hN12 : ∀ N ∈ Finset.Icc 1 4, N < 3 →
      ‖innerExpS10 ϕ G N R Tf‖ = 0 := by
    intro N hN hNlt
    have hN2 : N ≤ 2 := by
      have := (Finset.mem_Icc.mp hN).1
      omega
    rw [innerExpS10_eq_zero_of_le_two ϕ G hϕ N hN2 R Tf, norm_zero]
  have hsum_sq : (∑ N ∈ Finset.Icc 1 4, ‖innerExpS10 ϕ G N R Tf‖ ^ 2) ≤
      2 * (25 * (C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18) * (M : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 := by
    have hsubset : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [hsubset]
    have hsum : (∑ N ∈ ({1, 2, 3, 4} : Finset ℕ), ‖innerExpS10 ϕ G N R Tf‖ ^ 2)
        = ‖innerExpS10 ϕ G 3 R Tf‖ ^ 2 + ‖innerExpS10 ϕ G 4 R Tf‖ ^ 2 := by
      have h1 : ‖innerExpS10 ϕ G 1 R Tf‖ ^ 2 = 0 := by
        rw [innerExpS10_eq_zero_of_le_two ϕ G hϕ 1 (by norm_num) R Tf, norm_zero]
        norm_num
      have h2 : ‖innerExpS10 ϕ G 2 R Tf‖ ^ 2 = 0 := by
        rw [innerExpS10_eq_zero_of_le_two ϕ G hϕ 2 (by norm_num) R Tf, norm_zero]
        norm_num
      have heq : ({1, 2, 3, 4} : Finset ℕ) = insert 1 (insert 2 (insert 3 {4})) := by decide
      rw [heq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, h1, h2]
      ring
    rw [hsum]
    have h3 := hNbound 3 (by norm_num) (by norm_num)
    have h4 := hNbound 4 (by norm_num) (by norm_num)
    have h3sq : ‖innerExpS10 ϕ G 3 R Tf‖ ^ 2 ≤
        (25 * (C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18) * (M : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h3 2
    have h4sq : ‖innerExpS10 ϕ G 4 R Tf‖ ^ 2 ≤
        (25 * (C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18) * (M : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h4 2
    linarith
  refine hsum_sq.trans ?_
  have hMpow : (M : ℝ) ^ 5 ≤ (X : ℝ) ^ (20 / 9 : ℝ) := by
    have hMleR : (M : ℝ) ≤ R := hMle
    have h1 : (M : ℝ) ^ 5 ≤ R ^ 5 := by
      exact pow_le_pow_left₀ (Nat.cast_nonneg M) hMleR 5
    have h2 : R ^ 5 = (X : ℝ) ^ (5 * ϑ) := by
      rw [hR, ← Real.rpow_natCast ((X : ℝ) ^ ϑ) 5, ← Real.rpow_mul hX0.le]
      congr 1
      ring
    have h3 : (X : ℝ) ^ (5 * ϑ) ≤ (X : ℝ) ^ (20 / 9 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    linarith
  have hXpow_sq : ((X : ℝ) ^ ((1 : ℝ) / 18)) ^ 2 = (X : ℝ) ^ ((1 : ℝ) / 9) := by
    rw [← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 18)) 2, ← Real.rpow_mul hX0.le]
    congr 1; norm_num
  have hMpow_sq : ((M : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = (M : ℝ) ^ 5 := by
    rw [← Real.rpow_natCast ((M : ℝ) ^ ((5 : ℝ) / 2)) 2, ← Real.rpow_mul (Nat.cast_nonneg M)]
    norm_num
  have hprod_le : 2 * (25 * (C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18) *
        (M : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 ≤
      8 * 625 * (C0 + 36 * C1) ^ 2 / (Real.log 2) ^ 5 *
        ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * (Real.log X) ^ 5 := by
    have hnorm_sq : (25 * (C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18) *
          (M : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 =
        625 * (C0 + 36 * C1) ^ 2 * ((X : ℝ) ^ ((1 : ℝ) / 18)) ^ 2 *
          ((M : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 := by ring
    have hbase : (X : ℝ) ^ ((1 : ℝ) / 9) * (M : ℝ) ^ 5 ≤
        (X : ℝ) ^ (1 / 9 : ℝ) * (X : ℝ) ^ (20 / 9 : ℝ) := by
      apply mul_le_mul_of_nonneg_left hMpow
      exact Real.rpow_nonneg hX0.le _
    have hexp : (X : ℝ) ^ (1 / 9 : ℝ) * (X : ℝ) ^ (20 / 9 : ℝ) = (X : ℝ) ^ (21 / 9 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have h21 : (X : ℝ) ^ (21 / 9 : ℝ) ≤ (X : ℝ) ^ (13 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have hXle : (X : ℝ) ^ (13 / 5 : ℝ) ≤
        (X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ) := by
      have : 0 ≤ (X : ℝ) ^ (3 - ϑ) := Real.rpow_nonneg hX0.le _
      linarith
    have hlog2le : (Real.log 2) ^ 5 ≤ (Real.log X) ^ 5 := by
      have hlog2le' := Real.log_le_log (by norm_num : (0:ℝ) < 2) hX2
      exact pow_le_pow_left₀ hlog2pos.le hlog2le' 5
    have hconst0 : 0 ≤ 2 * (625 * (C0 + 36 * C1) ^ 2) := by positivity
    have hmain : (X : ℝ) ^ ((1 : ℝ) / 9) * (M : ℝ) ^ 5 ≤
        (X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ) := by
      exact (hbase.trans (le_of_eq hexp)).trans (h21.trans hXle)
    have hstep1 : 2 * (25 * (C0 + 36 * C1) * (X : ℝ) ^ ((1 : ℝ) / 18) *
        (M : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 ≤
        2 * (625 * (C0 + 36 * C1) ^ 2) *
          ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) := by
      rw [hnorm_sq, hXpow_sq, hMpow_sq]
      have h := mul_le_mul_of_nonneg_left hmain
        (by positivity : 0 ≤ 2 * (625 * (C0 + 36 * C1) ^ 2))
      simpa [mul_assoc] using h
    have hstep2 : 2 * (625 * (C0 + 36 * C1) ^ 2) *
          ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) ≤
        8 * 625 * (C0 + 36 * C1) ^ 2 / (Real.log 2) ^ 5 *
          ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * (Real.log X) ^ 5 := by
      have hratio : (1 : ℝ) ≤ (Real.log X) ^ 5 / (Real.log 2) ^ 5 := by
        rw [one_le_div (pow_pos hlog2pos 5)]
        exact hlog2le
      have hone : (1 : ℝ) ≤ 4 / (Real.log 2) ^ 5 * (Real.log X) ^ 5 := by
        have htmp : (1 : ℝ) ≤ 4 * ((Real.log X) ^ 5 / (Real.log 2) ^ 5) := by
          nlinarith [hratio]
        calc (1 : ℝ) ≤ 4 * ((Real.log X) ^ 5 / (Real.log 2) ^ 5) := htmp
          _ = 4 / (Real.log 2) ^ 5 * (Real.log X) ^ 5 := by ring
      have hconst0 : 0 ≤ 2 * (625 * (C0 + 36 * C1) ^ 2) *
          ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) := by positivity
      calc 2 * (625 * (C0 + 36 * C1) ^ 2) *
            ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ))
          = 2 * (625 * (C0 + 36 * C1) ^ 2) *
            ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * 1 := by ring
        _ ≤ 2 * (625 * (C0 + 36 * C1) ^ 2) *
            ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) *
              (4 / (Real.log 2) ^ 5 * (Real.log X) ^ 5) := by
            exact mul_le_mul_of_nonneg_left hone hconst0
        _ = 8 * 625 * (C0 + 36 * C1) ^ 2 / (Real.log 2) ^ 5 *
              ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * (Real.log X) ^ 5 := by
            have hlog2pow : (Real.log 2) ^ 5 ≠ 0 := ne_of_gt (pow_pos hlog2pos 5)
            field_simp [hlog2pow]
            ring
    exact hstep1.trans hstep2
  exact hprod_le


/-! ## Private helpers added in pass 20261217: small `N` and the `cChi` frequency sign -/

private lemma smoothedIntegral_eq_zero_of_le_two (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ)
    (N : ℕ) (hN : N ≤ 2) (R : ℝ) (T : ℕ → ℝ) :
    (∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 * bRhat G R T α * ee (-((N : ℝ) * α))) = 0 := by
  have hSphi : Sphi ϕ N = fun _ => 0 := by
    funext α
    unfold Sphi
    apply Finset.sum_eq_zero
    intro n hn
    have h := phi_mul_vonMangoldt_eq_zero_of_le_two hϕ hN hn
    simp [h]
  rw [hSphi]
  simp

private lemma leaf_char_expansion_small_eq_zero (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ)
    (X : ℕ) (ϑ : ℝ) :
    (∑ N ∈ (Finset.Icc 1 X).filter (fun N => N ≤ 2),
        ‖(∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
            bRhat G ((X : ℝ) ^ ϑ)
              (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
            ee (-((N : ℝ) * α))) -
          charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2) = 0 := by
  apply Finset.sum_eq_zero
  intro N hN
  rw [Finset.mem_filter] at hN
  have hN2 : N ≤ 2 := hN.2
  have hI := smoothedIntegral_eq_zero_of_le_two ϕ G hϕ N hN2 ((X : ℝ) ^ ϑ)
    (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)
  have hC := charExpS10_eq_zero_of_le_two ϕ G hϕ N hN2 ((X : ℝ) ^ ϑ)
    (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)
  rw [hI, hC]
  simp

private lemma ee_val_mul_int_S10 {q : ℕ} [NeZero q] (a : ZMod q) (N : ℤ) :
    ee ((a.val : ℝ) * N / q) = ZMod.stdAddChar ((N : ZMod q) * a) := by
  rw [show (N : ZMod q) * a = ((N * (a.val : ℤ) : ℤ) : ZMod q) by simp,
    ZMod.stdAddChar_coe]
  unfold ee
  congr 1
  push_cast
  ring

/-- Negating the frequency in a twisted Ramanujan sum costs evaluation at `-1`. -/
private lemma cChi_neg_S10 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℤ) :
    cChi χ (-N) = χ (-1 : ZMod q) * cChi χ N := by
  classical
  unfold cChi
  simp_rw [ee_val_mul_int_S10]
  rw [Finset.mul_sum, ← (Equiv.neg (ZMod q)).sum_comp]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [Equiv.neg_apply, Int.cast_neg]
  rw [show (-N : ZMod q) * -a = (N : ZMod q) * a by ring]
  rw [show -a = (-1 : ZMod q) * a by simp, map_mul]
  ring
  all_goals simp


/-! ## Leaves. Scales throughout: `R = X ^ ϑ`, `T_q = R ^ (-1/4) X q / R`. -/

/-- LEAF: display 7.10, page 27, the character expansion of the smoothed integral. Class
MEDIUM. The paper writes 7.10 as an identity "by the same computation as in (5.1)"; read in
mean square with the shape of 7.17, since the induced versus primitive characters differ at
prime powers dividing `q`, see the note. -/
theorem leaf_char_expansion_S10 (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖(∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
            bRhat G ((X : ℝ) ^ ϑ)
              (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
            ee (-(N * α))) -
          charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  refine ⟨1, fun X hX => ?_⟩
  have hX0 : (0 : ℝ) < X := by
    exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ X := by
    exact_mod_cast (show 1 ≤ X by omega)
  have hR : 1 ≤ (X : ℝ) ^ ϑ := Real.one_le_rpow hX1 hϑ0.le
  have hT : ∀ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ ϑ⌋₊,
      0 < ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ := by
    intro q hq
    have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
    have hRp : 0 < (X : ℝ) ^ ϑ := Real.rpow_pos_of_pos hX0 ϑ
    have hRp4 : 0 < ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) :=
      Real.rpow_pos_of_pos hRp _
    exact div_pos (mul_pos (mul_pos hRp4 hX0) hqR) hRp
  have hFourier (α : ℝ) :=
    bRhat_eq hG.supp hG.even ((X : ℝ) ^ ϑ)
      (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) hT α
  sorry

/-- LEAF: display 7.13, page 28, the first use of Lemma 7.4, display 7.12 page 27, on the inner
sum over `n₂` with `S = N/5`. Class MEDIUM. The `O_A(N ^ (-A))` errors, summed over `n₁ ≤ N`,
`q ≤ R` and the characters against `A_q`, are small in mean square. -/
theorem leaf_inner_lemma74_S10 (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          innerExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  obtain ⟨Clarge, hlarge⟩ := leaf_inner_large_S10 ϕ G hϕ hG ϑ hϑ0 hϑ
  obtain ⟨Cchar, hCchar0, hCchar⟩ := charExpS10_small_sq_S10b ϕ G hϕ hG ϑ hϑ0 hϑ
  obtain ⟨Cinner, hCinner0, hCinner⟩ := innerExpS10_small_sq_S10b ϕ G hϕ hG ϑ hϑ0 hϑ
  refine ⟨Clarge + 2 * Cchar + 2 * Cinner, fun X hX => ?_⟩
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  set B : ℝ := ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 with hB
  have hB0 : 0 ≤ B := by
    have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have h1 : 0 ≤ (X : ℝ) ^ (3 - ϑ) := Real.rpow_nonneg hX0.le _
    have h2 : 0 ≤ (X : ℝ) ^ (13 / 5 : ℝ) := Real.rpow_nonneg hX0.le _
    have h3 : 0 ≤ (Real.log X) ^ 5 := by positivity
    rw [hB]
    positivity
  let F : ℕ → ℝ := fun N => ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
      (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
    innerExpS10 ϕ G N ((X : ℝ) ^ ϑ)
      (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2
  have hlargeB : (∑ N ∈ (Finset.Icc 1 X).filter (fun N => 5 ≤ N), F N) ≤ Clarge * B := by
    have h := hlarge X hX
    have hB' : B = ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := rfl
    rw [hB']
    simpa [F, mul_assoc] using h
  have hsmall_filter : (∑ N ∈ (Finset.Icc 1 X).filter (fun N => ¬ 5 ≤ N), F N) ≤
      2 * Cchar * B + 2 * Cinner * B := by
    have hsub : (Finset.Icc 1 X).filter (fun N => ¬ 5 ≤ N) ⊆ Finset.Icc 1 4 := by
      intro N hN
      rw [Finset.mem_filter, Finset.mem_Icc] at hN
      rw [Finset.mem_Icc]
      omega
    have hpoint : ∀ N, F N ≤
        2 * ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 +
          2 * ‖innerExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 := by
      intro N
      have hnorm := norm_sub_le (charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ))
        (innerExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ))
      have hsq : ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          innerExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 ≤
          (‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ +
           ‖innerExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have h2 : (‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ +
           ‖innerExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖) ^ 2 ≤
          2 * ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 +
          2 * ‖innerExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 := by
        nlinarith [sq_nonneg (‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ -
          ‖innerExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖)]
      exact hsq.trans h2
    have hsum_le : (∑ N ∈ (Finset.Icc 1 X).filter (fun N => ¬ 5 ≤ N), F N) ≤
        ∑ N ∈ Finset.Icc 1 4,
          (2 * ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
              (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 +
            2 * ‖innerExpS10 ϕ G N ((X : ℝ) ^ ϑ)
              (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2) := by
      calc ∑ N ∈ (Finset.Icc 1 X).filter (fun N => ¬ 5 ≤ N), F N
          ≤ ∑ N ∈ (Finset.Icc 1 X).filter (fun N => ¬ 5 ≤ N),
              (2 * ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
                  (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 +
                2 * ‖innerExpS10 ϕ G N ((X : ℝ) ^ ϑ)
                  (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2) :=
            Finset.sum_le_sum (fun N _ => hpoint N)
        _ ≤ ∑ N ∈ Finset.Icc 1 4,
              (2 * ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
                  (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 +
                2 * ‖innerExpS10 ϕ G N ((X : ℝ) ^ ϑ)
                  (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun N _ _ => by positivity)
    refine hsum_le.trans ?_
    have hCchar' := hCchar X hX
    have hCinner' := hCinner X hX
    have hsplit2 : (∑ N ∈ Finset.Icc 1 4,
          (2 * ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
              (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 +
            2 * ‖innerExpS10 ϕ G N ((X : ℝ) ^ ϑ)
              (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2)) =
        2 * (∑ N ∈ Finset.Icc 1 4,
          ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
              (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2) +
        2 * (∑ N ∈ Finset.Icc 1 4,
          ‖innerExpS10 ϕ G N ((X : ℝ) ^ ϑ)
              (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    rw [hsplit2]
    have hBchar : Cchar * B = Cchar * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
      rw [hB]; ring
    have hBinner : Cinner * B = Cinner * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
      rw [hB]; ring
    linarith [mul_le_mul_of_nonneg_left hCchar' zero_le_two,
      mul_le_mul_of_nonneg_left hCinner' zero_le_two]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) (fun N => 5 ≤ N) F
  rw [← hsplit]
  calc (∑ N ∈ (Finset.Icc 1 X).filter (fun N => 5 ≤ N), F N) +
        ∑ N ∈ (Finset.Icc 1 X).filter (fun N => ¬ 5 ≤ N), F N
      ≤ Clarge * B + (2 * Cchar * B + 2 * Cinner * B) := add_le_add hlargeB hsmall_filter
    _ = (Clarge + 2 * Cchar + 2 * Cinner) * B := by ring
    _ = (Clarge + 2 * Cchar + 2 * Cinner) *
          (((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5) := by rw [hB]
    _ = (Clarge + 2 * Cchar + 2 * Cinner) *
          ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by ring

/-! ## Private helpers added in pass 20261217: conditional outer isolation -/

private theorem leaf_eta_admissible_pre (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      10 * ((X : ℝ) ^ ϑ) ^ 2 ≤ ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X := by
  set δ : ℝ := 1 - 9 / 4 * ϑ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  refine ⟨max 1 ⌈(10 : ℝ) ^ (1 / δ)⌉₊, ?_⟩
  intro X hX
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast le_trans (le_max_left _ _) hX
  have hx : (0 : ℝ) < X := by linarith
  have hc : (10 : ℝ) ^ (1 / δ) ≤ X := by
    have h1 : (10 : ℝ) ^ (1 / δ) ≤ (⌈(10 : ℝ) ^ (1 / δ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(10 : ℝ) ^ (1 / δ)⌉₊ : ℝ) ≤ X := by
      exact_mod_cast le_trans (le_max_right _ _) hX
    linarith
  have h10 : (10 : ℝ) ≤ (X : ℝ) ^ δ := by
    have := Real.rpow_le_rpow (by positivity) hc hδ0.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ0.ne', Real.rpow_one] at this
  have e1 : ((X : ℝ) ^ ϑ) ^ 2 = (X : ℝ) ^ (2 * ϑ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; ring_nf
  have e2 : ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X = (X : ℝ) ^ (2 * ϑ) * (X : ℝ) ^ δ := by
    rw [← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    have : ((X : ℝ) ^ (ϑ * -(1 / 4) : ℝ)) * X = (X : ℝ) ^ (ϑ * -(1 / 4) : ℝ) * (X : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
    rw [this, ← Real.rpow_add hx]
    congr 1; rw [hδ]; ring
  rw [e1, e2]
  have hp : 0 < (X : ℝ) ^ (2 * ϑ) := Real.rpow_pos_of_pos hx _
  nlinarith


private theorem small_X_absorb_pre (F g : ℕ → ℝ) (X₀ : ℕ) (hg : ∀ X : ℕ, 2 ≤ X → 0 < g X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → X < X₀ → F X ≤ C * g X := by
  classical
  let t : ℕ → ℝ := fun X => if 2 ≤ X then |F X| / g X else 0
  have ht : ∀ X, 0 ≤ t X := by
    intro X; simp only [t]; split_ifs with h
    · exact div_nonneg (abs_nonneg _) (hg X h).le
    · exact le_rfl
  refine ⟨∑ X ∈ Finset.range X₀, t X, Finset.sum_nonneg (fun X _ => ht X), ?_⟩
  intro X h2 hX
  have hle : t X ≤ ∑ X ∈ Finset.range X₀, t X :=
    Finset.single_le_sum (fun Y _ => ht Y) (Finset.mem_range.2 hX)
  have hgx := hg X h2
  have hval : t X * g X = |F X| := by
    simp only [t, if_pos h2]; field_simp
  calc F X ≤ |F X| := le_abs_self _
    _ = t X * g X := hval.symm
    _ ≤ (∑ X ∈ Finset.range X₀, t X) * g X := mul_le_mul_of_nonneg_right hle hgx.le


private theorem norm_sq_le_two_S10_pre (a b : ℂ) : ‖a‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
    simpa using norm_add_le (a - b) b
  have h0 : 0 ≤ ‖a‖ := norm_nonneg _
  have hsq : ‖a‖ ^ 2 ≤ (‖a - b‖ + ‖b‖) ^ 2 := by
    rw [pow_two, pow_two]; exact mul_le_mul h h h0 (by positivity)
  nlinarith [sq_nonneg (‖a - b‖ - ‖b‖)]


private theorem sq_transfer_S10_pre (f g : ℕ → ℕ → ℂ) (B : ℕ → ℝ) (C₀ : ℝ)
    (hfg : ∀ X : ℕ, 2 ≤ X → ∑ N ∈ Finset.Icc 1 X, ‖f X N - g X N‖ ^ 2 ≤ C₀ * B X)
    (hg : ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∑ N ∈ Finset.Icc 1 X, ‖g X N‖ ^ 2 ≤ C * B X) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∑ N ∈ Finset.Icc 1 X, ‖f X N‖ ^ 2 ≤ C * B X := by
  obtain ⟨C, hC⟩ := hg
  refine ⟨2 * C₀ + 2 * C, fun X hX => ?_⟩
  calc ∑ N ∈ Finset.Icc 1 X, ‖f X N‖ ^ 2
      ≤ ∑ N ∈ Finset.Icc 1 X, (2 * ‖f X N - g X N‖ ^ 2 + 2 * ‖g X N‖ ^ 2) :=
        Finset.sum_le_sum fun N _ => norm_sq_le_two_S10_pre _ _
    _ = 2 * ∑ N ∈ Finset.Icc 1 X, ‖f X N - g X N‖ ^ 2 +
          2 * ∑ N ∈ Finset.Icc 1 X, ‖g X N‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (C₀ * B X) + 2 * (C * B X) := by linarith [hfg X hX, hC X hX]
    _ = (2 * C₀ + 2 * C) * B X := by ring


private theorem leaf_rphi_major_of_lemma73_S10_pre (h73 : Lemma73) (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ)
    (hG : IsMajorWeight G) (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖(rphi ϕ N : ℂ) -
          ∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
            bRhat G ((X : ℝ) ^ ϑ)
              (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
            ee (-(N * α))‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  obtain ⟨C₇, h₇⟩ := h73 ϕ G hϕ hG ϑ hϑ0 (by linarith)
  obtain ⟨X₀, hX₀⟩ := leaf_eta_admissible_pre ϑ hϑ0 hϑ
  set F : ℕ → ℝ := fun X => ∑ N ∈ Finset.Icc 1 X,
        ‖(rphi ϕ N : ℂ) -
          ∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
            bRhat G ((X : ℝ) ^ ϑ)
              (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
            ee (-(N * α))‖ ^ 2 with hF
  set g : ℕ → ℝ := fun X => ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5
    with hgdef
  have hgpos : ∀ X : ℕ, 2 ≤ X → 0 < g X := by
    intro X hX
    have hx : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    simp only [g]; positivity
  obtain ⟨Cs, hCs0, hCs⟩ := small_X_absorb_pre F g X₀ hgpos
  refine ⟨Cs + 2 * max C₇ 0, ?_⟩
  intro X hX
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hx : (0 : ℝ) < X := by linarith
  have hgX := hgpos X hX
  suffices key : F X ≤ (Cs + 2 * max C₇ 0) * g X by rw [mul_assoc]; exact key
  by_cases hsmall : X < X₀
  · have := hCs X hX hsmall
    nlinarith [le_max_right C₇ 0]
  · replace hsmall := not_lt.mp hsmall
    have hr1 : (1 : ℝ) ≤ (X : ℝ) ^ ϑ := Real.one_le_rpow hx1 hϑ0.le
    have hr : (0 : ℝ) < (X : ℝ) ^ ϑ := by linarith
    set r := (X : ℝ) ^ ϑ with hrdef
    set η := r ^ (-(1 / 4) : ℝ) with hηdef
    have hη0 : 0 < η := Real.rpow_pos_of_pos hr _
    have hη1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)
    have h := h₇ X hX η hη0 hη1 (hX₀ X hsmall)
    have hη4 : η ^ 4 = r⁻¹ := by
      rw [hηdef, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      norm_num [Real.rpow_neg_one]
    have he1 : r⁻¹ * (X : ℝ) ^ 3 = (X : ℝ) ^ (3 - ϑ) := by
      rw [Real.rpow_sub hx, hrdef]
      norm_num [div_eq_inv_mul]
    have he2 : (X : ℝ) ^ (-(2 / 5) : ℝ) * (X : ℝ) ^ 3 = (X : ℝ) ^ (13 / 5 : ℝ) := by
      rw [show (13 / 5 : ℝ) = -(2 / 5) + (3 : ℕ) by norm_num, Real.rpow_add hx,
        Real.rpow_natCast]
    have hrhs : C₇ * (r⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ) + η ^ 4) * (X : ℝ) ^ 3 *
        Real.log X ^ 5 =
        C₇ * (2 * (X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
      rw [hη4, ← he1, ← he2]; ring
    have hl : 0 ≤ Real.log X := Real.log_nonneg hx1
    have hp1 : 0 ≤ (X : ℝ) ^ (3 - ϑ) := (Real.rpow_pos_of_pos hx _).le
    have hp2 : 0 ≤ (X : ℝ) ^ (13 / 5 : ℝ) := (Real.rpow_pos_of_pos hx _).le
    have hL5 : 0 ≤ Real.log X ^ 5 := pow_nonneg hl 5
    have hstep : C₇ * (2 * (X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 ≤
        2 * max C₇ 0 * g X := by
      simp only [g]
      have hA : 0 ≤ (2 * (X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
        positivity
      have hm := le_max_left C₇ 0
      have hm0 := le_max_right C₇ 0
      nlinarith [mul_le_mul_of_nonneg_right hm hA, mul_nonneg hm0 (mul_nonneg hp2 hL5)]
    have hFX : F X ≤ C₇ * (r⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ) + η ^ 4) * (X : ℝ) ^ 3 *
        Real.log X ^ 5 := by
      simp only [F]; exact h
    nlinarith [mul_nonneg hCs0 hgX.le]


private theorem merged_of_prop75_S10_pre (h75 : Prop75) (h73 : Lemma73) (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ)
    (hG : IsMajorWeight G) (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖(∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
            bRhat G ((X : ℝ) ^ ϑ)
              (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
            ee (-(N * α))) - N * singular N -
          Mterm ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          Zterm ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  obtain ⟨C₁, h₁⟩ := leaf_rphi_major_of_lemma73_S10_pre h73 ϕ G hϕ hG ϑ hϑ0 hϑ
  obtain ⟨C₅, h₅⟩ := h75 ϕ G hϕ hG ϑ hϑ0 hϑ
  have key := sq_transfer_S10_pre
    (fun X N => (∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
            bRhat G ((X : ℝ) ^ ϑ)
              (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
            ee (-(N * α))) - N * singular N -
          Mterm ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          Zterm ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ))
    (fun X N => (rphi ϕ N : ℂ) - N * singular N -
          Mterm ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          Zterm ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ))
    (fun X : ℕ => ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5) C₁
    (fun X hX => by
      calc _ = ∑ N ∈ Finset.Icc 1 X,
              ‖(rphi ϕ N : ℂ) -
                ∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
                  bRhat G ((X : ℝ) ^ ϑ)
                    (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
                  ee (-(N * α))‖ ^ 2 := by
            refine Finset.sum_congr rfl fun N _ => ?_
            rw [← norm_neg]; congr 2; ring
        _ ≤ _ := by rw [← mul_assoc]; exact h₁ X hX)
    ⟨C₅, fun X hX => by rw [← mul_assoc]; exact h₅ X hX⟩
  obtain ⟨C, hC⟩ := key
  exact ⟨C, fun X hX => by rw [mul_assoc]; exact hC X hX⟩


/-! ## Private helpers: Ramanujan sums as divisor sums, and totient bounds -/

private lemma ee_add'_pre (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma ee_nat_mul_pre (k : ℕ) (x : ℝ) : ee ((k : ℝ) * x) = (ee x) ^ k := by
  induction k with
  | zero => simp [ee]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ee_add'_pre, ih, pow_succ]

private lemma two_pi_I_ne_zero_pre : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
  have h1 : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  exact mul_ne_zero h1 Complex.I_ne_zero

private lemma ee_one_pre : ee (1 : ℝ) = 1 := by unfold ee; norm_num

private lemma ee_int_mul_pre (k : ℤ) (x : ℝ) : ee ((k : ℝ) * x) = (ee x) ^ k := by
  unfold ee
  have harg : (2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) * x : ℝ) : ℂ))
      = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) := by push_cast; ring
  rw [harg, Complex.exp_int_mul]

private lemma ee_int_cast_pre (k : ℤ) : ee ((k : ℝ)) = 1 := by
  have h := ee_int_mul_pre k 1
  rw [mul_one] at h
  rw [h, ee_one_pre, one_zpow]

private lemma ee_eq_one_iff_pre {x : ℝ} : ee x = 1 ↔ ∃ k : ℤ, x = (k : ℝ) := by
  constructor
  · intro h
    have h' : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = 1 := h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h'
    refine ⟨n, ?_⟩
    have hx : (2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ)
        = (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℝ) : ℂ) := by rw [hn]; push_cast; ring
    exact Complex.ofReal_injective (mul_left_cancel₀ two_pi_I_ne_zero_pre hx)
  · rintro ⟨k, rfl⟩
    exact ee_int_cast_pre k

/-- The orthogonality relation `Σ_{b<m} e(bN/m) = m` if `m ∣ N`, else `0`. -/
private lemma sum_ee_orth_pre {m : ℕ} (hm : 0 < m) (N : ℤ) :
    ∑ b ∈ Finset.range m, ee (((b : ℝ) * (N : ℝ)) / m) =
      if (m : ℤ) ∣ N then (m : ℝ) else 0 := by
  have hmR : ((m : ℝ)) ≠ 0 := by positivity
  set c : ℂ := ee ((N : ℝ) / m) with hc
  have hterm : ∀ b ∈ Finset.range m, ee (((b : ℝ) * (N : ℝ)) / m) = c ^ b := by
    intro b _
    have harg : ((b : ℝ) * (N : ℝ)) / m = (b : ℝ) * ((N : ℝ) / m) := by field_simp
    rw [harg, ee_nat_mul_pre]
  rw [Finset.sum_congr rfl hterm]
  have hcm : c ^ m = 1 := by
    have h1 : c ^ m = ee ((m : ℝ) * ((N : ℝ) / m)) := by
      rw [hc]; exact (ee_nat_mul_pre m ((N : ℝ) / m)).symm
    rw [h1, mul_div_cancel₀ (N : ℝ) hmR, ee_int_cast_pre]
  have hiff : c = 1 ↔ (m : ℤ) ∣ N := by
    rw [hc, ee_eq_one_iff_pre]
    constructor
    · rintro ⟨k, hk⟩
      have h2 : (N : ℝ) = (k : ℝ) * (m : ℝ) := by
        rw [div_eq_iff hmR] at hk
        linarith [hk]
      have h3 : N = k * (m : ℤ) := by exact_mod_cast h2
      exact ⟨k, by rw [h3]; ring⟩
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      push_cast
      field_simp
  by_cases h1 : c = 1
  · rw [ite_eq_left (hiff.mp h1)]
    simp [h1]
  · rw [ite_eq_right (fun h => h1 (hiff.mpr h))]
    rw [geom_sum_eq h1 m, hcm]
    simp

private lemma sum_moebius_divisors_pre (n : ℕ) :
    ∑ d ∈ n.divisors, (moebius d : ℤ) = if n = 1 then 1 else 0 := by
  have h := ArithmeticFunction.coe_mul_zeta_apply (f := moebius) (x := n)
  rw [moebius_mul_coe_zeta] at h
  rw [← h]
  exact ArithmeticFunction.one_apply

private lemma divisors_filter_dvd_eq_gcd_pre {q a : ℕ} (hq : q ≠ 0) :
    q.divisors.filter (fun d => d ∣ a) = (a.gcd q).divisors := by
  have hg : a.gcd q ∣ q := Nat.gcd_dvd_right a q
  have hg0 : a.gcd q ≠ 0 := by
    rcases Nat.eq_zero_or_pos (a.gcd q) with h | h
    · rw [h] at hg; exact absurd (Nat.eq_zero_of_zero_dvd hg) hq
    · exact h.ne'
  rw [← Nat.divisors_filter_dvd_of_dvd hq hg]
  refine Finset.filter_congr (fun d hd => ?_)
  simp only [Nat.mem_divisors] at hd
  exact ⟨fun h => Nat.dvd_gcd h hd.1, fun h => Nat.dvd_trans h (Nat.gcd_dvd_left a q)⟩

private lemma indicator_coprime_pre {q : ℕ} (hq : q ≠ 0) (a : ℕ) :
    (if a.gcd q = 1 then (1:ℂ) else 0)
      = ∑ d ∈ q.divisors, (if d ∣ a then (moebius d : ℂ) else 0) := by
  rw [← Finset.sum_filter, divisors_filter_dvd_eq_gcd_pre hq]
  have h := congrArg (fun z : ℤ => (z : ℂ)) (sum_moebius_divisors_pre (a.gcd q))
  push_cast at h
  exact h.symm

private lemma sum_range_filter_dvd_pre {q d : ℕ} (hd : 0 < d) (hdq : d ∣ q) (g : ℕ → ℂ) :
    ∑ a ∈ (Finset.range q).filter (fun a => d ∣ a), g a
      = ∑ b ∈ Finset.range (q / d), g (d * b) := by
  have hdq' : d * (q / d) = q := Nat.mul_div_cancel' hdq
  have hset : (Finset.range q).filter (fun a => d ∣ a)
      = (Finset.range (q / d)).image (fun b => d * b) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨haq, b, rfl⟩
      refine ⟨b, ?_, rfl⟩
      rw [← hdq'] at haq
      exact Nat.lt_of_mul_lt_mul_left haq
    · rintro ⟨b, hb, rfl⟩
      refine ⟨?_, ⟨b, rfl⟩⟩
      rw [← hdq']
      exact Nat.mul_lt_mul_of_pos_left hb hd
  rw [hset, Finset.sum_image]
  intro x _ y _ hxy
  exact Nat.eq_of_mul_eq_mul_left hd hxy

/-- The Ramanujan sum as a divisor sum: `c_q(N) = Σ_{d ∣ q, (q/d) ∣ N} μ(d)·(q/d)`. -/
private lemma ramanujan_eq_complex_pre (q : ℕ) (N : ℤ) :
    ramanujan q N = ∑ d ∈ q.divisors,
      (moebius d : ℂ) * (if ((q / d : ℕ) : ℤ) ∣ N then ((q / d : ℕ) : ℂ) else 0) := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    simp [ramanujan]
  have hq0 : q ≠ 0 := hq.ne'
  have hfilter : (Finset.range q).filter (fun a => Nat.Coprime a q)
      = (Finset.range q).filter (fun a => a.gcd q = 1) :=
    Finset.filter_congr (fun a _ => Nat.coprime_iff_gcd_eq_one)
  rw [ramanujan, hfilter, Finset.sum_filter]
  have hstep1 : ∑ a ∈ Finset.range q, (if a.gcd q = 1 then ee (((a : ℝ) * (N : ℝ)) / q) else 0)
      = ∑ a ∈ Finset.range q,
          (∑ d ∈ q.divisors, (if d ∣ a then (moebius d : ℂ) else 0))
            * ee (((a : ℝ) * (N : ℝ)) / q) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have h1 : (if a.gcd q = 1 then (1:ℂ) else 0) * ee (((a : ℝ) * (N : ℝ)) / q)
        = (if a.gcd q = 1 then ee (((a : ℝ) * (N : ℝ)) / q) else 0) := by
      by_cases h : a.gcd q = 1 <;> simp [h]
    rw [← h1, indicator_coprime_pre hq0 a]
  rw [hstep1]
  have hstep2 : ∀ a ∈ Finset.range q,
      (∑ d ∈ q.divisors, (if d ∣ a then (moebius d : ℂ) else 0))
        * ee (((a : ℝ) * (N : ℝ)) / q)
      = ∑ d ∈ q.divisors,
          (if d ∣ a then (moebius d : ℂ) else 0) * ee (((a : ℝ) * (N : ℝ)) / q) := by
    intro a _
    rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl hstep2, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hdvd : d ∣ q := (Nat.mem_divisors.mp hd).1
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd hq
  have hm0 : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hdvd) hd0
  have hfac : ∑ a ∈ Finset.range q,
        (if d ∣ a then (moebius d : ℂ) else 0) * ee (((a : ℝ) * (N : ℝ)) / q)
      = ∑ a ∈ Finset.range q,
          (if d ∣ a then (moebius d : ℂ) * ee (((a : ℝ) * (N : ℝ)) / q) else 0) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : d ∣ a <;> simp [h]
  rw [hfac, ← Finset.sum_filter, sum_range_filter_dvd_pre hd0 hdvd, ← Finset.mul_sum]
  congr 1
  have hqd : d * (q / d) = q := Nat.mul_div_cancel' hdvd
  have hqd0 : ((q / d : ℕ) : ℝ) ≠ 0 := by positivity
  have harg : ∀ b : ℕ, ee (((d * b : ℕ) : ℝ) * (N : ℝ) / q)
      = ee (((b : ℝ) * (N : ℝ)) / (((q / d : ℕ)) : ℝ)) := by
    intro b
    congr 1
    rw [Nat.cast_div hdvd (by positivity : ((d : ℕ) : ℝ) ≠ 0), ← hqd]
    push_cast
    have hdR : ((d : ℕ) : ℝ) ≠ 0 := by positivity
    have hmR : ((q / d : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl (fun b _ => harg b), sum_ee_orth_pre hm0 N]
  have hcd : ((q : ℤ) / (d : ℤ)) = (((q / d : ℕ)) : ℤ) := (Int.natCast_div q d).symm
  by_cases h : (((q / d : ℕ)) : ℤ) ∣ N
  · rw [ite_eq_left h, ite_eq_left h]
    norm_num
  · rw [ite_eq_right h, ite_eq_right h]
    norm_num

/-- The Ramanujan sum, with the real divisor sum written out. -/
private lemma ramanujan_eq_re_preal_pre (N q : ℕ) :
    ramanujan q (N : ℤ) = ∑ d ∈ q.divisors,
      ((((moebius d : ℤ)) : ℝ) : ℂ) *
        ((if (q / d : ℕ) ∣ N then ((((q / d : ℕ)) : ℝ) : ℂ) else 0)) := by
  rw [ramanujan_eq_complex_pre]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  have hiff : ((((q / d : ℕ)) : ℤ) ∣ ((N : ℕ) : ℤ)) ↔ (q / d : ℕ) ∣ N := Int.natCast_dvd_natCast
  have hmc : (moebius d : ℂ) = ((((moebius d : ℤ)) : ℝ) : ℂ) := by push_cast; ring
  have hif : (if ((((q / d : ℕ)) : ℤ) ∣ ((N : ℕ) : ℤ)) then (((q / d : ℕ)) : ℂ) else 0)
      = ((if (q / d : ℕ) ∣ N then ((((q / d : ℕ)) : ℝ) : ℂ) else 0)) := by
    by_cases hd : (q / d : ℕ) ∣ N
    · rw [ite_eq_left (hiff.mpr hd), ite_eq_left hd]
      norm_num
    · rw [ite_eq_right (fun hh => hd (hiff.mp hh)), ite_eq_right hd]
  rw [hmc, hif]

private lemma cN_eq_pre (N q : ℕ) :
    (ramanujan q (N : ℤ)).re = ∑ d ∈ q.divisors,
      ((moebius d : ℤ) : ℝ) * (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0) := by
  rw [ramanujan_eq_re_preal_pre, Complex.re_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  by_cases hd : (q / d : ℕ) ∣ N
  · rw [ite_eq_left hd, ite_eq_left hd, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [ite_eq_right hd, ite_eq_right hd]
    simp

/-! ### New in this pass: the tail bound -/

/-- `|c_q(N)| ≤ Σ_{e ∣ N, e ∣ q} e`. -/
private lemma cN_abs_le_dvd_pre (N q : ℕ) (hN : 1 ≤ N) :
    |(ramanujan q (N : ℤ)).re| ≤ ∑ e ∈ N.divisors, (if e ∣ q then (e : ℝ) else 0) := by
  rw [cN_eq_pre]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hmu1 : ∀ d : ℕ, |((moebius d : ℤ) : ℝ)| ≤ 1 := by
    intro d
    have h := abs_moebius_le_one (n := d)
    rw [abs_le] at h ⊢
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  have hstep1 : ∑ d ∈ q.divisors,
      |((moebius d : ℤ) : ℝ) * (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0)|
      ≤ ∑ d ∈ q.divisors, (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0) := by
    apply Finset.sum_le_sum
    intro d _
    rw [abs_mul]
    have hmu := hmu1 d
    have hnn : (0 : ℝ) ≤ (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0) := by
      split_ifs <;> positivity
    calc |((moebius d : ℤ) : ℝ)| * |(if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0)|
        ≤ 1 * |(if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0)| :=
          mul_le_mul_of_nonneg_right hmu (abs_nonneg _)
      _ = |(if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0)| := one_mul _
      _ = (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0) := abs_of_nonneg hnn
  refine le_trans hstep1 ?_
  have himg : (q.divisors.filter (fun d => (q / d : ℕ) ∣ N)).image (fun d => q / d) ⊆
      N.divisors.filter (fun e => e ∣ q) := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    have hdN : (q / d : ℕ) ∣ N := (Finset.mem_filter.mp hd).2
    have hdq : d ∣ q := (Nat.mem_divisors.mp (Finset.mem_of_mem_filter d hd)).1
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdN, by omega⟩, Nat.div_dvd_of_dvd hdq⟩
  have hinj : Set.InjOn (fun d => q / d) ↑(q.divisors.filter (fun d => (q / d : ℕ) ∣ N)) := by
    intro d hd d' hd' heq
    have hd1 : d ∈ q.divisors := Finset.mem_of_mem_filter d hd
    have hd1' : d' ∈ q.divisors := Finset.mem_of_mem_filter d' hd'
    obtain ⟨hdq, hq0⟩ := Nat.mem_divisors.mp hd1
    obtain ⟨hdq', -⟩ := Nat.mem_divisors.mp hd1'
    have h1 : q / (q / d) = d := Nat.div_div_self hdq hq0
    have h2 : q / (q / d') = d' := Nat.div_div_self hdq' hq0
    have heq' : q / d = q / d' := heq
    rw [heq'] at h1
    rw [h1] at h2
    exact h2
  calc ∑ d ∈ q.divisors, (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0)
      = ∑ d ∈ q.divisors.filter (fun d => (q / d : ℕ) ∣ N), ((q / d : ℕ) : ℝ) :=
        (Finset.sum_filter _ _).symm
    _ = ∑ e ∈ (q.divisors.filter (fun d => (q / d : ℕ) ∣ N)).image (fun d => q / d), (e : ℝ) :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ e ∈ N.divisors.filter (fun e => e ∣ q), (e : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun e _ _ => by positivity)
    _ = ∑ e ∈ N.divisors, (if e ∣ q then (e : ℝ) else 0) := Finset.sum_filter _ _

/-- `n ≤ φ(n) d(n)`, since `n / φ(n) = Π_{p ∣ n} p/(p-1) ≤ 2 ^ ω(n) ≤ d(n)`. -/
private lemma le_totient_mul_card_divisors_pre (n : ℕ) :
    n ≤ Nat.totient n * n.divisors.card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hid := Nat.totient_mul_prod_primeFactors n
  have h2 : ∏ p ∈ n.primeFactors, p ≤
      2 ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun p hp => ?_)
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have h3 : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
    rw [Nat.card_divisors hn.ne', ← Finset.prod_const]
    refine Finset.prod_le_prod (fun p hp => ?_)
    have hp' : p ∈ n.factorization.support := by rwa [Nat.support_factorization]
    have : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp'
    omega
  have hQ : 0 < ∏ p ∈ n.primeFactors, (p - 1) := by
    refine Finset.prod_pos fun p hp => ?_
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hmain : n * ∏ p ∈ n.primeFactors, (p - 1) ≤
      (Nat.totient n * n.divisors.card) * ∏ p ∈ n.primeFactors, (p - 1) := by
    calc n * ∏ p ∈ n.primeFactors, (p - 1)
        = Nat.totient n * ∏ p ∈ n.primeFactors, p := hid.symm
      _ ≤ Nat.totient n * (2 ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ h2
      _ ≤ Nat.totient n * (n.divisors.card * ∏ p ∈ n.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
      _ = (Nat.totient n * n.divisors.card) * ∏ p ∈ n.primeFactors, (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmain hQ


/-- `n ^ a / φ(n)² ≤ K n ^ (a - 2 + 2t)`, from the elementary `n / φ(n) ≤ e (1 + ω(n))`,
`ω(n) log 2 ≤ log n` and `log n ≤ n ^ t / t`. -/
private lemma totient_rpow_bound_pre {t : ℝ} (ht : 0 < t) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ a : ℝ,
      (n : ℝ) ^ a / (Nat.totient n : ℝ) ^ 2 ≤ K * (n : ℝ) ^ (a - 2 + 2 * t) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  refine ⟨(Real.exp 1 * ((Real.log 2)⁻¹ * (1 + t⁻¹))) ^ 2, by positivity, ?_⟩
  set K : ℝ := (Real.exp 1 * ((Real.log 2)⁻¹ * (1 + t⁻¹))) ^ 2 with hK
  intro n hn a
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnR : (0 : ℝ) < n := by linarith
  have hφ : (0 : ℝ) < (Nat.totient n : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hω : (n.primeFactors.card : ℝ) ≤ Real.log n / Real.log 2 := by
    rw [le_div_iff₀ hl2]
    exact LeanLab.HeathBrown1985.card_primeFactors_mul_log_two_le n hn
  have hlog : Real.log n ≤ (n : ℝ) ^ t / t := Real.log_le_rpow_div hnR.le ht
  have hnt1 : (1 : ℝ) ≤ (n : ℝ) ^ t := Real.one_le_rpow hn1 ht.le
  have hinv : (1 : ℝ) ≤ (Real.log 2)⁻¹ := by
    rw [← one_div, one_le_div hl2]
    exact hl2le
  have hratio : (n : ℝ) / (Nat.totient n : ℝ) ≤
      Real.exp 1 * ((Real.log 2)⁻¹ * (1 + t⁻¹)) * (n : ℝ) ^ t := by
    have h1 := LeanLab.HeathBrown1985.div_totient_le n hn
    have h2 : 1 + (n.primeFactors.card : ℝ) ≤ (Real.log 2)⁻¹ * (1 + Real.log n) := by
      have h3 : Real.log n / Real.log 2 = (Real.log 2)⁻¹ * Real.log n := div_eq_inv_mul ..
      rw [h3] at hω
      nlinarith [hinv, hω]
    have h4 : 1 + Real.log n ≤ (1 + t⁻¹) * (n : ℝ) ^ t := by
      have h5 : Real.log n ≤ t⁻¹ * (n : ℝ) ^ t := by
        rw [← div_eq_inv_mul]; exact hlog
      nlinarith [hnt1, h5]
    calc (n : ℝ) / (Nat.totient n : ℝ) ≤ Real.exp 1 * (1 + (n.primeFactors.card : ℝ)) := h1
      _ ≤ Real.exp 1 * ((Real.log 2)⁻¹ * (1 + Real.log n)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
      _ ≤ Real.exp 1 * ((Real.log 2)⁻¹ * ((1 + t⁻¹) * (n : ℝ) ^ t)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
          exact mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hl2.le)
      _ = Real.exp 1 * ((Real.log 2)⁻¹ * (1 + t⁻¹)) * (n : ℝ) ^ t := by ring
  have hsq : ((n : ℝ) / (Nat.totient n : ℝ)) ^ 2 ≤ K * (n : ℝ) ^ (2 * t) := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (n : ℝ) / (Nat.totient n : ℝ)) hratio 2
    rw [mul_pow] at h
    have e : ((n : ℝ) ^ t) ^ 2 = (n : ℝ) ^ (2 * t) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
      congr 1
      push_cast
      ring
    rwa [e] at h
  have hφsq : (0 : ℝ) < (Nat.totient n : ℝ) ^ 2 := by positivity
  have hsq' : (n : ℝ) ^ 2 ≤ K * (n : ℝ) ^ (2 * t) * (Nat.totient n : ℝ) ^ 2 := by
    rw [div_pow] at hsq
    exact (div_le_iff₀ hφsq).mp hsq
  rw [div_le_iff₀ hφsq]
  calc (n : ℝ) ^ a = (n : ℝ) ^ (a - 2) * (n : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hnR]
        congr 1
        ring
    _ ≤ (n : ℝ) ^ (a - 2) * (K * (n : ℝ) ^ (2 * t) * (Nat.totient n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq' (Real.rpow_pos_of_pos hnR _).le
    _ = K * (n : ℝ) ^ (a - 2 + 2 * t) * (Nat.totient n : ℝ) ^ 2 := by
        rw [Real.rpow_add hnR]
        ring

/-- Summing `if IsUnit` over `ZMod Q` is summing over the coprime residues below `Q`. -/
private lemma zmod_sum_ite_isUnit_pre (Q : ℕ) [NeZero Q] (f : ℕ → ℂ) :
    (∑ a : ZMod Q, if IsUnit a then f a.val else 0)
      = ∑ a ∈ (Finset.range Q).filter (fun a => Nat.Coprime a Q), f a := by
  have hA : Finset.univ.image (fun u : (ZMod Q)ˣ => (u : ZMod Q))
      = Finset.univ.filter (fun a : ZMod Q => IsUnit a) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ u.isUnit, fun ha => ⟨ha.unit, ha.unit_spec⟩⟩
  have hB : Finset.univ.image (fun u : (ZMod Q)ˣ => ((u : ZMod Q)).val)
      = (Finset.range Q).filter (fun a => Nat.Coprime a Q) := by
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime u⟩,
      fun ⟨hbQ, hbc⟩ => ⟨ZMod.unitOfCoprime b hbc,
        by rw [ZMod.coe_unitOfCoprime, ZMod.val_cast_of_lt hbQ]⟩⟩
  rw [← Finset.sum_filter, ← hA, ← hB]
  rw [Finset.sum_image (g := fun u : (ZMod Q)ˣ => ((u : ZMod Q)).val) (f := fun b : ℕ => f b)
      (fun x _ y _ h => Units.ext (ZMod.val_injective Q h))]
  rw [Finset.sum_image (g := fun u : (ZMod Q)ˣ => (u : ZMod Q)) (f := fun a : ZMod Q => f a.val)
      (fun x _ y _ h => Units.ext h)]

/-- `c_Q(1) = μ(Q)`: the twisted Ramanujan sum at `N = 1` is the Möbius function. -/
private lemma ramanujan_one_eq_moebius_pre (Q : ℕ) (hQ : 0 < Q) :
    (∑ a ∈ (Finset.range Q).filter (fun a => Nat.Coprime a Q), ee ((a : ℝ) / Q))
      = (moebius Q : ℂ) := by
  have h := ramanujan_eq_complex_pre Q (1 : ℤ)
  have hL : ramanujan Q (1 : ℤ)
      = ∑ a ∈ (Finset.range Q).filter (fun a => Nat.Coprime a Q), ee ((a : ℝ) / Q) := by
    rw [ramanujan]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    norm_num
  rw [hL] at h
  have hdiv : (∑ d ∈ Q.divisors, (moebius d : ℂ) *
      (if (((Q / d : ℕ) : ℤ) ∣ (1 : ℤ)) then (((Q / d : ℕ)) : ℂ) else 0))
      = (moebius Q : ℂ) := by
    refine (Finset.sum_eq_single Q ?_ ?_).trans ?_
    · intro d hd hdne
      have hdvd : d ∣ Q := (Nat.mem_divisors.mp hd).1
      have h1 : (Q / d : ℕ) ≠ 1 := by
        intro h1
        exact hdne (by rw [← Nat.mul_div_cancel' hdvd, h1, mul_one])
      have hnd : ¬ ((Q / d : ℕ) : ℤ) ∣ (1 : ℤ) := by
        intro hh
        exact h1 (Nat.dvd_one.mp (by exact_mod_cast hh))
      rw [if_neg hnd, mul_zero]
    · intro hmem
      exact absurd (Nat.mem_divisors.mpr ⟨dvd_refl Q, hQ.ne'⟩) hmem
    · rw [Nat.div_self hQ]
      simp
  rw [hdiv] at h
  exact h

/-- The Gauss sum of the trivial character is `μ(Q)`. -/
private lemma tauConj_one_pre (Q : ℕ) [NeZero Q] :
    tauConj (1 : DirichletCharacter ℂ Q) = (moebius Q : ℂ) := by
  have hQ : 0 < Q := NeZero.pos Q
  have hpt : ∀ a : ZMod Q,
      starRingEnd ℂ ((1 : DirichletCharacter ℂ Q) a) * ee ((a.val : ℝ) / Q)
        = (if IsUnit a then ee ((a.val : ℝ) / Q) else 0) := by
    intro a
    by_cases ha : IsUnit a
    · rw [if_pos ha, MulChar.one_apply ha, map_one, one_mul]
    · rw [if_neg ha]
      have hz : ((1 : DirichletCharacter ℂ Q) a) = 0 := MulChar.map_nonunit _ ha
      rw [hz]
      simp
  rw [tauConj, Finset.sum_congr rfl (fun a _ => hpt a),
    zmod_sum_ite_isUnit_pre (Q := Q) (f := fun n => ee ((n : ℝ) / Q))]
  exact ramanujan_one_eq_moebius_pre Q hQ

/-- The twisted Ramanujan sum of the trivial character is `c_Q(N)`. -/
private lemma cChi_one_pre (Q : ℕ) [NeZero Q] (N : ℤ) :
    cChi (1 : DirichletCharacter ℂ Q) N = ramanujan Q N := by
  have hpt : ∀ a : ZMod Q,
      (1 : DirichletCharacter ℂ Q) a * ee ((a.val : ℝ) * N / Q)
        = (if IsUnit a then ee ((a.val : ℝ) * N / Q) else 0) := by
    intro a
    by_cases ha : IsUnit a
    · rw [if_pos ha, MulChar.one_apply ha, one_mul]
    · rw [if_neg ha, MulChar.map_nonunit _ ha, zero_mul]
  rw [cChi, ramanujan, Finset.sum_congr rfl (fun a _ => hpt a),
    zmod_sum_ite_isUnit_pre (Q := Q) (f := fun n => ee ((n : ℝ) * N / Q))]

/-- The modulus-`Q` term at the pair of trivial characters is `μ(Q)^2 c_Q(N) / φ(Q)^2`. -/
private lemma Aq_chi1_chi1_pre (N : ℤ) (Q : ℕ) [NeZero Q] :
    Aq chi1 chi1 N Q = (moebius Q : ℂ) ^ 2 * ramanujan Q N / (Nat.totient Q : ℂ) ^ 2 := by
  rw [Aq]
  split_ifs with h
  · simp only [chi1, DirichletCharacter.changeLevel_one, one_mul]
    rw [tauConj_one_pre, cChi_one_pre]
    ring
  · exact absurd ⟨one_dvd Q, one_dvd Q⟩ h

/-- The Ramanujan sum is real. -/
private lemma ramanujan_im_zero_pre (N q : ℕ) : (ramanujan q (N : ℤ)).im = 0 := by
  rw [ramanujan_eq_re_preal_pre, Complex.im_sum]
  refine Finset.sum_eq_zero (fun d _ => ?_)
  by_cases h : (q / d : ℕ) ∣ N
  · rw [if_pos h, ← Complex.ofReal_mul, Complex.ofReal_im]
  · rw [if_neg h]
    simp

/-- Hence it is the image of its real part. -/
private lemma ramanujan_eq_re_pre (N q : ℕ) :
    ramanujan q (N : ℤ) = ((ramanujan q (N : ℤ)).re : ℂ) := by
  refine Complex.ext ?_ ?_
  · simp
  · simp [ramanujan_im_zero_pre]


/-! ## Private helpers: the two leaves -/

/-- The tail of the singular series beyond `⌊X ^ ϑ⌋`: `≤ K X ^ (-(3/4) ϑ) d(N)`, uniformly in
`X ≥ 2`, `1 ≤ N`.  From `|c_q(N)| ≤ Σ_{e ∣ (q, N)} e`, the Rankin factor `(q/R) ^ (3/4)` on
`q > R`, `φ(em) ≥ φ(e) φ(m)` and `n / φ(n) ≤ K n ^ (1/16)`. -/
private lemma singular_tail_cut_pre (ϑ : ℝ) (hϑ0 : 0 < ϑ) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2 ≤ X → ∀ N : ℕ, 1 ≤ N →
      |∑ k ∈ Finset.Icc 1 ⌊(X : ℝ) ^ ϑ⌋₊,
          ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 / (Nat.totient k : ℝ) ^ 2 *
            (ramanujan k (N : ℤ)).re - singular N| ≤
        K * (X : ℝ) ^ (-(3 / 4) * ϑ) * (N.divisors.card : ℝ) := by
  obtain ⟨K1, hK1pos, hK1⟩ := totient_rpow_bound_pre (t := 1 / 16) (by norm_num)
  set G : ℕ → ℝ := fun k => (k : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient k : ℝ) ^ 2 with hG
  have hG0 : ∀ k, 0 ≤ G k := fun k => by rw [hG]; positivity
  have hGsum : Summable G := by
    have hbase : Summable (fun m : ℕ => 1 / (m : ℝ) ^ (9 / 8 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    refine Summable.of_nonneg_of_le hG0 (fun m => ?_) (hbase.mul_left K1)
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      simp [hG]
    · have hKm := hK1 m h (3 / 4)
      rw [show G m = (m : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient m : ℝ) ^ 2 from rfl]
      calc (m : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient m : ℝ) ^ 2
          ≤ K1 * (m : ℝ) ^ ((3 : ℝ) / 4 - 2 + 2 * (1 / 16)) := hKm
        _ = K1 * (1 / (m : ℝ) ^ (9 / 8 : ℝ)) := by
            rw [show ((3 : ℝ) / 4 - 2 + 2 * (1 / 16)) = -(9 / 8) by norm_num,
              Real.rpow_neg (Nat.cast_nonneg m), one_div]
  set S : ℝ := ∑' m : ℕ, G m with hS
  have hS1 : 1 ≤ S := by
    have h := hGsum.sum_le_tsum (Finset.range 2) (fun m _ => hG0 m)
    have e : ∑ m ∈ Finset.range 2, G m = 1 := by
      simp [Finset.sum_range_succ, hG]
    rw [hS, ← e]
    exact h
  refine ⟨S * K1 * (K1 + 1) + 1, by positivity, ?_⟩
  intro X hX N hN
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hX)
  have hX0 : (0 : ℝ) < X := by linarith
  set R : ℝ := (X : ℝ) ^ ϑ with hR
  have hR0 : 0 < R := Real.rpow_pos_of_pos hX0 ϑ
  set M : ℕ := ⌊R⌋₊ with hM
  have hRlt : ∀ k : ℕ, M < k → R < (k : ℝ) := by
    intro k hk
    have h1 : ((M : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
      have h2 : M + 1 ≤ k := hk
      exact_mod_cast h2
    have h3 : R < (M : ℝ) + 1 := by
      have := Nat.lt_floor_add_one R
      simpa [hM, Nat.cast_add, Nat.cast_one] using this
    linarith
  set f : ℕ → ℝ := fun k => ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
      (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re with hf
  set g : ℕ → ℝ := fun k => if k ≤ M then f k else 0 with hgg
  set hh : ℕ → ℝ := fun k => if k ≤ M then 0 else f k with hhh
  have hgs : Summable g := by
    apply summable_of_ne_finset_zero (s := Finset.range (M + 1))
    intro k hk
    have hk' : ¬ k ≤ M := by rw [Finset.mem_range] at hk; omega
    simp only [hgg, ite_eq_right hk']
  have hgt : ∑' k, g k = ∑ k ∈ Finset.Icc 1 M, f k := by
    rw [tsum_eq_sum (s := Finset.range (M + 1))]
    · have hset : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp)]
      have hg0 : g 0 = 0 := by simp [hgg, hf]
      rw [hg0, zero_add]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' : k ≤ M := (Finset.mem_Icc.mp hk).2
      simp only [hgg, ite_eq_left hk']
    · intro k hk
      have hk' : ¬ k ≤ M := by rw [Finset.mem_range] at hk; omega
      simp only [hgg, ite_eq_right hk']
  -- pointwise majorant
  have hpt : ∀ k : ℕ, |hh k| ≤
      R ^ (-(3 / 4) : ℝ) * (G k * ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) := by
    intro k
    have hscr : (0 : ℝ) ≤ ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0) :=
      Finset.sum_nonneg (fun e _ => by split_ifs <;> positivity)
    by_cases hk : k ≤ M
    · simp only [hhh, ite_eq_left hk, abs_zero]
      exact mul_nonneg (Real.rpow_nonneg hR0.le _) (mul_nonneg (hG0 k) hscr)
    · simp only [hhh, ite_eq_right hk]
      have hkM : M < k := by omega
      have hk1 : 1 ≤ k := by omega
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hφ : (0 : ℝ) < (Nat.totient k : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk1
      have hφ2 : (0 : ℝ) < (Nat.totient k : ℝ) ^ 2 := by positivity
      have hmu : ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 ≤ 1 := by
        refine (sq_le_one_iff_abs_le_one _).mpr ?_
        have h := abs_moebius_le_one (n := k)
        rw [abs_le] at h
        rw [abs_le]
        constructor
        · exact_mod_cast h.1
        · exact_mod_cast h.2
      have hc := cN_abs_le_dvd_pre N k hN
      have hfabs : |f k| ≤
          (∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) / (Nat.totient k : ℝ) ^ 2 := by
        have e1 : |f k| = ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 *
            |(ramanujan k (N : ℤ)).re| / (Nat.totient k : ℝ) ^ 2 := by
          rw [hf, abs_mul, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hφ2.le]
          ring
        rw [e1]
        calc ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 * |(ramanujan k (N : ℤ)).re| /
              (Nat.totient k : ℝ) ^ 2
            ≤ 1 * (∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) /
              (Nat.totient k : ℝ) ^ 2 := by
              apply div_le_div_of_nonneg_right _ hφ2.le
              exact mul_le_mul hmu hc (abs_nonneg _) (by norm_num)
          _ = (∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) /
              (Nat.totient k : ℝ) ^ 2 := by rw [one_mul]
      have hkey : 1 ≤ R ^ (-(3 / 4) : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [Real.rpow_neg hR0.le, inv_mul_eq_div, one_le_div (by positivity)]
        exact Real.rpow_le_rpow hR0.le (le_of_lt (hRlt k hkM)) (by norm_num)
      calc |f k| ≤ (∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) /
            (Nat.totient k : ℝ) ^ 2 := hfabs
        _ = 1 * ((∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) /
            (Nat.totient k : ℝ) ^ 2) := (one_mul _).symm
        _ ≤ (R ^ (-(3 / 4) : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 4)) *
            ((∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) /
            (Nat.totient k : ℝ) ^ 2) := by
              apply mul_le_mul_of_nonneg_right hkey
              positivity
        _ = R ^ (-(3 / 4) : ℝ) * (G k *
            ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) := by
              rw [show G k = (k : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient k : ℝ) ^ 2 from rfl]
              field_simp
              try ring
  -- per-divisor sums
  have hdiv : ∀ e ∈ N.divisors, ∀ M₀ : ℕ,
      ∑ k ∈ (Finset.range M₀).filter (fun k => e ∣ k), G k ≤
        (e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2 * S := by
    intro e he M₀
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    have heR : (0 : ℝ) < e := by exact_mod_cast he1
    have hφe : (0 : ℝ) < (Nat.totient e : ℝ) := by exact_mod_cast Nat.totient_pos.mpr he1
    have hGe : ∀ m : ℕ, G (e * m) ≤
        ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) * G m := by
      intro m
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        simp [hG]
      · have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hφm : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
        have hsup : (Nat.totient e : ℝ) * (Nat.totient m : ℝ) ≤ (Nat.totient (e * m) : ℝ) := by
          exact_mod_cast Nat.totient_super_multiplicative e m
        have hsup2 : ((Nat.totient e : ℝ) * (Nat.totient m : ℝ)) ^ 2 ≤
            (Nat.totient (e * m) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hsup 2
        have hnum : ((e : ℝ) ^ ((3 : ℝ) / 4)) * ((m : ℝ) ^ ((3 : ℝ) / 4)) =
            ((e * m : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [Nat.cast_mul, ← Real.mul_rpow heR.le hmR.le]
        have hstep : G (e * m) ≤ ((e : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((3 : ℝ) / 4)) /
            ((Nat.totient e : ℝ) * (Nat.totient m : ℝ)) ^ 2 := by
          rw [hG, hnum]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsup2
        have hsplit : ((e : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((3 : ℝ) / 4)) /
            ((Nat.totient e : ℝ) * (Nat.totient m : ℝ)) ^ 2 =
            ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) *
              ((m : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient m : ℝ) ^ 2) := by
          field_simp
          try ring
        rw [hsplit] at hstep
        exact hstep
    have hsub : (Finset.range M₀).filter (fun k => e ∣ k) ⊆
        (Finset.range M₀).image (fun m => e * m) := by
      intro k hk
      obtain ⟨hkM, hdk⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_range] at hkM
      refine Finset.mem_image.mpr ⟨k / e, ?_, Nat.mul_div_cancel' hdk⟩
      rw [Finset.mem_range]
      exact lt_of_le_of_lt (Nat.div_le_self k e) hkM
    have hinj : Set.InjOn (fun m => e * m) ↑(Finset.range M₀) := by
      intro x _ y _ hxy
      exact Nat.eq_of_mul_eq_mul_left he1 hxy
    calc ∑ k ∈ (Finset.range M₀).filter (fun k => e ∣ k), G k
        ≤ ∑ k ∈ (Finset.range M₀).image (fun m => e * m), G k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hG0 k)
      _ = ∑ m ∈ Finset.range M₀, G (e * m) := Finset.sum_image hinj
      _ ≤ ∑ m ∈ Finset.range M₀, ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) * G m :=
          Finset.sum_le_sum (fun m _ => hGe m)
      _ = ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) * ∑ m ∈ Finset.range M₀, G m :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) * S :=
          mul_le_mul_of_nonneg_left (hGsum.sum_le_tsum _ (fun m _ => hG0 m)) (by positivity)
  have hswap : ∀ M₀ : ℕ, ∑ k ∈ Finset.range M₀,
      (G k * ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) =
      ∑ e ∈ N.divisors, (e : ℝ) *
        ∑ k ∈ (Finset.range M₀).filter (fun k => e ∣ k), G k := by
    intro M₀
    calc ∑ k ∈ Finset.range M₀, (G k * ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0))
        = ∑ k ∈ Finset.range M₀,
            ∑ e ∈ N.divisors, (G k * (if e ∣ k then (e : ℝ) else 0)) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ e ∈ N.divisors,
            ∑ k ∈ Finset.range M₀, (G k * (if e ∣ k then (e : ℝ) else 0)) :=
          Finset.sum_comm
      _ = ∑ e ∈ N.divisors, (e : ℝ) *
            ∑ k ∈ (Finset.range M₀).filter (fun k => e ∣ k), G k := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          by_cases h : e ∣ k
          · rw [if_pos h, if_pos h]; ring
          · rw [if_neg h, if_neg h, mul_zero]
  have hEbound : ∀ e ∈ N.divisors,
      (e : ℝ) * ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) ≤ K1 * 1 := by
    intro e he
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    have h := hK1 e he1 (7 / 4)
    have hpow : (e : ℝ) ^ ((7 : ℝ) / 4 - 2 + 2 * (1 / 16)) ≤ 1 := by
      rw [show ((7 : ℝ) / 4 - 2 + 2 * (1 / 16)) = -(1 / 8) by norm_num, Real.rpow_neg
        (Nat.cast_nonneg e)]
      rw [inv_le_one₀ (by positivity)]
      exact Real.one_le_rpow (by exact_mod_cast he1) (by norm_num)
    have e1 : (e : ℝ) * ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) =
        (e : ℝ) ^ ((7 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2 := by
      have heR : (0 : ℝ) < e := by exact_mod_cast he1
      rw [show ((7 : ℝ) / 4) = 1 + (3 : ℝ) / 4 by norm_num, Real.rpow_add heR,
        Real.rpow_one]
      ring
    rw [e1]
    calc (e : ℝ) ^ ((7 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2 ≤ K1 * (e : ℝ) ^ ((7 : ℝ) / 4 - 2 + 2 * (1 / 16)) := h
      _ ≤ K1 * 1 := mul_le_mul_of_nonneg_left hpow hK1pos.le
  have hpartial : ∀ M₀ : ℕ, ∑ k ∈ Finset.range M₀, |hh k| ≤
      R ^ (-(3 / 4) : ℝ) * (S * (K1 * (N.divisors.card : ℝ))) := by
    intro M₀
    calc ∑ k ∈ Finset.range M₀, |hh k|
        ≤ ∑ k ∈ Finset.range M₀,
            R ^ (-(3 / 4) : ℝ) * (G k * ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) :=
          Finset.sum_le_sum (fun k _ => hpt k)
      _ = R ^ (-(3 / 4) : ℝ) * ∑ k ∈ Finset.range M₀,
            (G k * ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) := by
          rw [Finset.mul_sum]
      _ = R ^ (-(3 / 4) : ℝ) * ∑ e ∈ N.divisors, (e : ℝ) *
            ∑ k ∈ (Finset.range M₀).filter (fun k => e ∣ k), G k := by
          rw [hswap M₀]
      _ ≤ R ^ (-(3 / 4) : ℝ) * ∑ e ∈ N.divisors, (e : ℝ) *
            ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2 * S) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hR0.le _)
          refine Finset.sum_le_sum (fun e he => ?_)
          exact mul_le_mul_of_nonneg_left (hdiv e he M₀) (by positivity)
      _ = R ^ (-(3 / 4) : ℝ) * (S * ∑ e ∈ N.divisors,
            (e : ℝ) * ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2)) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          ring
      _ ≤ R ^ (-(3 / 4) : ℝ) * (S * ∑ e ∈ N.divisors, K1 * 1) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hR0.le _)
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact Finset.sum_le_sum (fun e he => hEbound e he)
      _ = R ^ (-(3 / 4) : ℝ) * (S * (K1 * (N.divisors.card : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hsabs : Summable (fun k => |hh k|) :=
    summable_of_sum_range_le (fun k => abs_nonneg _) hpartial
  have hhs : Summable hh := hsabs.of_abs
  have htail : |∑' k, hh k| ≤ R ^ (-(3 / 4) : ℝ) * (S * (K1 * (N.divisors.card : ℝ))) := by
    have h1 := norm_tsum_le_tsum_norm (f := hh) (by simpa [Real.norm_eq_abs] using hsabs)
    simp only [Real.norm_eq_abs] at h1
    exact h1.trans (Real.tsum_le_of_sum_range_le (fun k => abs_nonneg _) hpartial)
  have hfgh : ∀ k, f k = g k + hh k := by
    intro k
    by_cases hk : k ≤ M
    · simp only [hgg, hhh, ite_eq_left hk, add_zero]
    · simp only [hgg, hhh, ite_eq_right hk, zero_add]
  have hsum : ∑' k, f k = ∑ k ∈ Finset.Icc 1 M, f k + ∑' k, hh k := by
    rw [show (∑' k, f k) = ∑' k, (g k + hh k) from congrArg tsum (funext hfgh),
      hgs.tsum_add hhs, hgt]
  have hAsing : singular N = ∑' k, f k := rfl
  have hkey : ∑ k ∈ Finset.Icc 1 M, f k - singular N = -(∑' k, hh k) := by
    rw [hAsing, hsum]; ring
  rw [hkey, abs_neg]
  have hRpow : R ^ (-(3 / 4) : ℝ) = (X : ℝ) ^ (-(3 / 4) * ϑ) := by
    rw [hR, ← Real.rpow_mul hX0.le]
    congr 1
    ring
  calc |∑' k, hh k| ≤ R ^ (-(3 / 4) : ℝ) * (S * (K1 * (N.divisors.card : ℝ))) := htail
    _ = (S * K1) * ((X : ℝ) ^ (-(3 / 4) * ϑ) * (N.divisors.card : ℝ)) := by
        rw [hRpow]; ring
    _ ≤ (S * K1 * (K1 + 1) + 1) * ((X : ℝ) ^ (-(3 / 4) * ϑ) * (N.divisors.card : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _
          (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _) (Nat.cast_nonneg _))
        have hSK : 0 ≤ S * K1 := mul_nonneg (tsum_nonneg hG0) hK1pos.le
        calc S * K1 = S * K1 * 1 := by ring
          _ ≤ S * K1 * (K1 + 1) := mul_le_mul_of_nonneg_left (by linarith) hSK
          _ ≤ S * K1 * (K1 + 1) + 1 := by linarith
    _ = (S * K1 * (K1 + 1) + 1) * (X : ℝ) ^ (-(3 / 4) * ϑ) * (N.divisors.card : ℝ) := by
        ring

/-! ## Private helpers for `leaf_pole_integral_S10_pre`: totient bounds

Route A (see `results/BhowmikGrimmelt2026-S10_prop75poles-NOTES-20261205T0830Z.md`) needs
`n / phi(n)^2 <= 2` and `1 / phi(m)^2 <= 2 / m`. -/

/-- `n ≤ 2 φ(n)²`, the elementary `n / φ(n)² ≤ 2`, in `ℕ`. -/
private theorem totient_sq_two_pre (n : ℕ) (hn : 1 ≤ n) : n ≤ 2 * Nat.totient n ^ 2 := by
  have hpt : ∀ p ∈ n.primeFactors.erase 2, p ≤ (p - 1) ^ 2 := by
    intro p hp
    have hne : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hmem : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hmem
    have h3 : 3 ≤ p := by have := hpp.two_le; omega
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    subst hq
    have hq2 : 2 ≤ q := by omega
    simp only [Nat.add_sub_cancel]
    nlinarith
  have hprod : ∏ p ∈ n.primeFactors.erase 2, p
      ≤ ∏ p ∈ n.primeFactors.erase 2, (p - 1) ^ 2 :=
    Finset.prod_le_prod' (fun p hp => hpt p hp)
  have hmain : ∏ p ∈ n.primeFactors, p ≤ 2 * ∏ p ∈ n.primeFactors, (p - 1) ^ 2 := by
    by_cases h2 : 2 ∈ n.primeFactors
    · conv_lhs => rw [show n.primeFactors = insert 2 (n.primeFactors.erase 2) from
        (Finset.insert_erase h2).symm]
      conv_rhs => rw [show n.primeFactors = insert 2 (n.primeFactors.erase 2) from
        (Finset.insert_erase h2).symm]
      rw [Finset.prod_insert (Finset.notMem_erase 2 _),
        Finset.prod_insert (Finset.notMem_erase 2 _)]
      simp only [Nat.reduceSub, one_pow, one_mul]
      linarith [hprod]
    · rw [Finset.erase_eq_of_notMem h2] at hprod
      have h0 : (0:ℕ) ≤ ∏ p ∈ n.primeFactors, (p - 1) ^ 2 := Nat.zero_le _
      linarith
  rw [Finset.prod_pow] at hmain
  have hid := Nat.totient_mul_prod_primeFactors n
  set A := ∏ p ∈ n.primeFactors, p with hA
  set B := ∏ p ∈ n.primeFactors, (p - 1) with hB
  have hBpos : 0 < B := by
    rw [hB]
    refine Finset.prod_pos (fun p hp => ?_)
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hAle : A ≤ n := by
    rw [hA]; exact Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  have hsq : (Nat.totient n * A) ^ 2 = (n * B) ^ 2 := by rw [hid]
  have hA2 : A ^ 2 ≤ 2 * n * B ^ 2 := by
    have h1 : A ^ 2 = A * A := by ring
    rw [h1]
    calc A * A ≤ (2 * B ^ 2) * n := Nat.mul_le_mul hmain hAle
      _ = 2 * n * B ^ 2 := by ring
  have key : n ^ 2 * B ^ 2 ≤ (2 * n * Nat.totient n ^ 2) * B ^ 2 := by
    calc n ^ 2 * B ^ 2 = (n * B) ^ 2 := by ring
      _ = (Nat.totient n * A) ^ 2 := by rw [hsq]
      _ = Nat.totient n ^ 2 * A ^ 2 := by ring
      _ ≤ Nat.totient n ^ 2 * (2 * n * B ^ 2) := Nat.mul_le_mul_left _ hA2
      _ = (2 * n * Nat.totient n ^ 2) * B ^ 2 := by ring
  have hB2 : 0 < B ^ 2 := pow_pos hBpos 2
  have h1 : n ^ 2 ≤ 2 * n * Nat.totient n ^ 2 := Nat.le_of_mul_le_mul_right key hB2
  have hnpos : 0 < n := by omega
  have h2 : n * n ≤ n * (2 * Nat.totient n ^ 2) := by
    calc n * n = n ^ 2 := by ring
      _ ≤ 2 * n * Nat.totient n ^ 2 := h1
      _ = n * (2 * Nat.totient n ^ 2) := by ring
  exact Nat.le_of_mul_le_mul_left h2 hnpos

/-- `n ≤ 2 φ(n)²` in `ℝ`. -/
private theorem totient_sq_two_pre_real_pre (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ≤ 2 * (Nat.totient n : ℝ) ^ 2 := by
  have h := totient_sq_two_pre n hn
  have h1 : ((n : ℝ)) ≤ ((2 * Nat.totient n ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h1 ⊢
  linarith

/-- `n / φ(n)² ≤ 2`. -/
private theorem mul_div_totient_sq_le_pre (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) / (Nat.totient m : ℝ) ^ 2 ≤ 2 := by
  have h := totient_sq_two_pre_real_pre m hm
  have hφ : (0 : ℝ) < (Nat.totient m : ℝ) := by
    have := Nat.totient_pos.mpr hm
    exact_mod_cast this
  rw [div_le_iff₀ (pow_pos hφ 2)]
  linarith

/-- `1 / φ(m)² ≤ 2 / m`. -/
private theorem inv_totient_sq_le_pre (m : ℕ) (hm : 1 ≤ m) :
    1 / (Nat.totient m : ℝ) ^ 2 ≤ 2 / m := by
  have h := totient_sq_two_pre_real_pre m hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hφ : (0 : ℝ) < (Nat.totient m : ℝ) := by
    have := Nat.totient_pos.mpr hm
    exact_mod_cast this
  rw [div_le_div_iff₀ (pow_pos hφ 2) hm0, one_mul]
  exact h

/-! ## Private helpers for `leaf_pole_integral_S10_pre`

Pointwise, `I_q^φ(N; 1, 1) = B_φ(1,1)·N + O(T_q)` with a constant uniform in `N` and `T ≥ 1`:
Lemma 7.6 at `ρ₁ = ρ₂ = 1` for `T ≤ N`, and an `L¹·L^∞` bound on the support box of `φ` for
`T ≥ N`.  Then the divisor-sum bound
`Σ_{q < M} (q+1)·‖A_q(N; χ₀, χ₀)‖ ≤ C·M^{1/8}·(1 + log M)·d(N)`. -/

/-- `φ` vanishes off `[1/5, 4/5]`. -/
private lemma phi_eq_zero_of_le_pre {ϕ : ℝ → ℝ} (hϕ : IsPhi ϕ) {x : ℝ}
    (hx : x ≤ 1 / 5 ∨ 4 / 5 ≤ x) : ϕ x = 0 := by
  refine image_eq_zero_of_notMem_tsupport ?_
  intro hmem
  have h := hϕ.supp hmem
  rw [Set.mem_Ioo] at h
  rcases hx with hx | hx <;> linarith [h.1, h.2]

/-- A uniform bound for `φ`. -/
private lemma exists_abs_phi_bound_pre {ϕ : ℝ → ℝ} (hϕ : IsPhi ϕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |ϕ x| ≤ C := by
  obtain ⟨C, hC⟩ := hϕ.compact.exists_bound_of_continuous hϕ.smooth.continuous
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  simp only [Real.norm_eq_abs] at hC
  exact (hC x).trans (le_max_left _ _)

/-- A uniform bound for `G`. -/
private lemma exists_abs_G_bound_pre {G : ℝ → ℝ} (hG : IsMajorWeight G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |G x| ≤ C := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := G)
    hG.smooth.continuous.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (-2 : ℝ) 2
  · simp only [Real.norm_eq_abs] at hB
    exact (hB x hx).trans (le_max_left _ _)
  · have h0 : G x = 0 := by
      by_contra h
      exact hx (hG.supp (Function.mem_support.mpr h))
    rw [h0, abs_zero]
    exact le_max_right _ _

/-! ## Private helpers added in pass 20261216: small-`N` (`N ≤ 4`) bound on `charExpS10` -/

private lemma SigPhiS10_norm_le_S10_pre (ϕ G : ℝ → ℝ) (hG : IsMajorWeight G)
    {N : ℕ} {T : ℝ} (hT : 0 < T) {r₁ r₂ : ℕ}
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    {Cφ CG : ℝ} (hCφ : ∀ x, |ϕ x| ≤ Cφ) (hCG : ∀ x, |G x| ≤ CG) :
    ‖SigPhiS10 ϕ G N T χ₁ χ₂‖ ≤
      (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2 * Cφ ^ 2 * CG / T := by
  have hGT : ∀ x : ℝ, |GT G T x| ≤ CG / T := by
    intro x
    rw [GT, abs_mul, abs_inv, abs_of_pos hT]
    calc T⁻¹ * |G (x / T)| ≤ T⁻¹ * CG :=
          mul_le_mul_of_nonneg_left (hCG _) (by positivity)
      _ = CG / T := by field_simp
  unfold SigPhiS10
  refine (norm_sum_le _ _).trans ?_
  have hstep1 : ∀ n₁ ∈ Finset.range (N + 1),
      ‖∑ n₂ ∈ Finset.range (N + 1),
        ((vonMangoldt n₁ * vonMangoldt n₂ * ϕ (n₁ / N) * ϕ (n₂ / N) *
          GT G T ((N : ℝ) - n₁ - n₂) : ℝ) : ℂ) * χ₁ n₁ * χ₂ n₂‖
      ≤ (vonMangoldt n₁ * Cφ) *
          (∑ n₂ ∈ Finset.range (N + 1), vonMangoldt n₂ * Cφ) * (CG / T) := by
    intro n₁ _
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n₂ ∈ Finset.range (N + 1),
          ‖((vonMangoldt n₁ * vonMangoldt n₂ * ϕ (n₁ / N) * ϕ (n₂ / N) *
            GT G T ((N : ℝ) - n₁ - n₂) : ℝ) : ℂ) * χ₁ n₁ * χ₂ n₂‖
        ≤ ∑ n₂ ∈ Finset.range (N + 1),
            (vonMangoldt n₁ * Cφ) * (vonMangoldt n₂ * Cφ) * (CG / T) := by
          apply Finset.sum_le_sum; intro n₂ _
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          have hχ1 : ‖χ₁ n₁‖ ≤ 1 := DirichletCharacter.norm_le_one χ₁ _
          have hχ2 : ‖χ₂ n₂‖ ≤ 1 := DirichletCharacter.norm_le_one χ₂ _
          have h1 := hCφ (n₁ / (N : ℝ))
          have h2 := hCφ (n₂ / (N : ℝ))
          have h3 := hGT ((N : ℝ) - n₁ - n₂)
          have hΛ1 : 0 ≤ vonMangoldt n₁ := vonMangoldt_nonneg
          have hΛ2 : 0 ≤ vonMangoldt n₂ := vonMangoldt_nonneg
          have hCφ0 : 0 ≤ Cφ := le_trans (abs_nonneg _) h1
          have hCG0 : 0 ≤ CG / T := le_trans (abs_nonneg _) h3
          calc |vonMangoldt n₁ * vonMangoldt n₂| * |ϕ (n₁ / (N : ℝ))| *
                |ϕ (n₂ / (N : ℝ))| * |GT G T ((N : ℝ) - n₁ - n₂)| * ‖χ₁ n₁‖ * ‖χ₂ n₂‖
              ≤ vonMangoldt n₁ * vonMangoldt n₂ * Cφ * Cφ * (CG / T) * 1 * 1 := by
                rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg, abs_of_nonneg vonMangoldt_nonneg]
                gcongr
                all_goals first | assumption | positivity | norm_num
          _ = (vonMangoldt n₁ * Cφ) * (vonMangoldt n₂ * Cφ) * (CG / T) := by ring
      _ = (vonMangoldt n₁ * Cφ) *
            (∑ n₂ ∈ Finset.range (N + 1), vonMangoldt n₂ * Cφ) * (CG / T) := by
          rw [Finset.mul_sum, Finset.sum_mul]
  calc ∑ n₁ ∈ Finset.range (N + 1),
        ‖∑ n₂ ∈ Finset.range (N + 1),
          ((vonMangoldt n₁ * vonMangoldt n₂ * ϕ (n₁ / N) * ϕ (n₂ / N) *
            GT G T ((N : ℝ) - n₁ - n₂) : ℝ) : ℂ) * χ₁ n₁ * χ₂ n₂‖
      ≤ ∑ n₁ ∈ Finset.range (N + 1),
          (vonMangoldt n₁ * Cφ) *
            (∑ n₂ ∈ Finset.range (N + 1), vonMangoldt n₂ * Cφ) * (CG / T) :=
        Finset.sum_le_sum hstep1
    _ = (∑ n₁ ∈ Finset.range (N + 1), vonMangoldt n₁ * Cφ) *
          (∑ n₂ ∈ Finset.range (N + 1), vonMangoldt n₂ * Cφ) * (CG / T) := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2 * Cφ ^ 2 * CG / T := by
        rw [← Finset.sum_mul]
        ring

private lemma charExpS10_small_le_S10_pre (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → ∀ N : ℕ, N ≤ 4 →
      ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
          (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ≤
        C * (X : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_abs_phi_bound_pre hϕ
  obtain ⟨CG, hCG0, hCG⟩ := exists_abs_G_bound_pre hG
  refine ⟨625 * Cφ ^ 2 * CG, by positivity, fun X hX N hN => ?_⟩
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  set R : ℝ := (X : ℝ) ^ ϑ with hR
  set M : ℕ := ⌊R⌋₊ with hM
  set Tf : ℕ → ℝ := fun q => R ^ (-(1 / 4) : ℝ) * (X : ℝ) * q / R with hTf
  have hR0 : 0 < R := by rw [hR]; exact Real.rpow_pos_of_pos hX0 ϑ
  have hMle : (M : ℝ) ≤ R := by rw [hM]; exact Nat.floor_le hR0.le
  have hcoef : R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R = (X : ℝ) ^ (1 - 5 * ϑ / 4) := by
    have e1 : R ^ (-(1 / 4) : ℝ) = (X : ℝ) ^ (ϑ * (-(1 / 4))) := by
      rw [hR]; exact (Real.rpow_mul hX0.le ϑ (-(1 / 4))).symm
    have e2 : (X : ℝ) / R = (X : ℝ) ^ (1 - ϑ) := by
      rw [hR, Real.rpow_sub hX0, Real.rpow_one]
    have e3 : R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R = R ^ (-(1 / 4) : ℝ) * ((X : ℝ) / R) := by ring
    rw [e3, e1, e2, ← Real.rpow_add hX0]
    congr 1
    ring
  have hbase : (1 : ℝ) ≤ (X : ℝ) ^ (1 - 5 * ϑ / 4) :=
    Real.one_le_rpow hX1 (by linarith)
  have hT_ge : ∀ q : ℕ, 1 ≤ Tf (q + 1) := by
    intro q
    change 1 ≤ R ^ (-(1 / 4) : ℝ) * (X : ℝ) * ((q + 1 : ℕ) : ℝ) / R
    have heq : R ^ (-(1 / 4) : ℝ) * (X : ℝ) * ((q + 1 : ℕ) : ℝ) / R
        = (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) * ((q + 1 : ℕ) : ℝ) := by ring
    rw [heq, hcoef]
    have hq : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le q)
    have hbase0 : (0 : ℝ) ≤ (X : ℝ) ^ (1 - 5 * ϑ / 4) :=
      le_trans (by norm_num) hbase
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (X : ℝ) ^ (1 - 5 * ϑ / 4) * ((q + 1 : ℕ) : ℝ) :=
          mul_le_mul hbase hq (by norm_num) hbase0
  have hT_inv : ∀ q : ℕ, (Tf (q + 1))⁻¹ ≤ (X : ℝ) ^ (5 * ϑ / 4 - 1) := by
    intro q
    have h1 := hT_ge q
    have hpos : (0 : ℝ) < Tf (q + 1) := by linarith
    change (R ^ (-(1 / 4) : ℝ) * (X : ℝ) * ((q + 1 : ℕ) : ℝ) / R)⁻¹ ≤
      (X : ℝ) ^ (5 * ϑ / 4 - 1)
    have heq : R ^ (-(1 / 4) : ℝ) * (X : ℝ) * ((q + 1 : ℕ) : ℝ) / R
        = (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) * ((q + 1 : ℕ) : ℝ) := by ring
    rw [heq, hcoef]
    have hq : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le q)
    have hc0 : (0 : ℝ) < (X : ℝ) ^ (1 - 5 * ϑ / 4) := lt_of_lt_of_le zero_lt_one hbase
    rw [show (5 * ϑ / 4 - 1) = -(1 - 5 * ϑ / 4) by ring, Real.rpow_neg hX0.le]
    apply inv_anti₀ (by positivity)
    calc (X : ℝ) ^ (1 - 5 * ϑ / 4) = (X : ℝ) ^ (1 - 5 * ϑ / 4) * 1 := by ring
      _ ≤ (X : ℝ) ^ (1 - 5 * ϑ / 4) * ((q + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hq hc0.le
  have hsumΛ : (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2 ≤ 625 := by
    have h1 := sum_vonMangoldt_range_le_S10 N
    have h0 : 0 ≤ ∑ n ∈ Finset.range (N + 1), vonMangoldt n :=
      Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)
    have hN' : ((N : ℝ) + 1) ^ 2 ≤ 25 := by
      have hNr : (N : ℝ) ≤ 4 := by exact_mod_cast hN
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    have h2 : (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2 ≤
        (((N : ℝ) + 1) ^ 2) ^ 2 :=
      pow_le_pow_left₀ h0 h1 2
    calc (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2
        ≤ (((N : ℝ) + 1) ^ 2) ^ 2 := h2
      _ = ((N : ℝ) + 1) ^ 4 := by ring
      _ ≤ 5 ^ 4 := by
          apply pow_le_pow_left₀ (by positivity)
          have hNr : (N : ℝ) ≤ 4 := by exact_mod_cast hN
          linarith
      _ ≤ 625 := by norm_num
  -- bound the character sum by `M^(5/2)`
  have hchar : (∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
      ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
        if χ1.IsPrimitive ∧ χ2.IsPrimitive then
          ∑ q ∈ Finset.range M, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0)
      ≤ (M : ℝ) ^ ((5 : ℝ) / 2) :=
    sum_norm_Aq_chars_triple_le_S10 (N : ℤ) M
  unfold charExpS10
  refine (norm_sum_le _ _).trans ?_
  have hstep : ∀ r1 ∈ Finset.range ⌊R⌋₊,
      ‖∑ r2 ∈ Finset.range ⌊R⌋₊,
        ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
          if χ1.IsPrimitive ∧ χ2.IsPrimitive then
            ∑ q ∈ Finset.range ⌊R⌋₊, Aq χ1 χ2 N (q + 1) * SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2
          else 0‖
      ≤ 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) *
          ∑ r2 ∈ Finset.range ⌊R⌋₊,
            ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
              if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                ∑ q ∈ Finset.range ⌊R⌋₊, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0 := by
    intro r1 _
    refine (norm_sum_le _ _).trans ?_
    have hinner : ∀ r2 ∈ Finset.range ⌊R⌋₊,
        ‖∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
            if χ1.IsPrimitive ∧ χ2.IsPrimitive then
              ∑ q ∈ Finset.range ⌊R⌋₊, Aq χ1 χ2 N (q + 1) * SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2
            else 0‖
        ≤ (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) *
            ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
              if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                ∑ q ∈ Finset.range ⌊R⌋₊, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0 := by
      intro r2 _
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun χ1 _ => ?_)
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun χ2 _ => ?_)
      split_ifs with hp
      · refine (norm_sum_le _ _).trans ?_
        have hq : ∀ q ∈ Finset.range ⌊R⌋₊,
            ‖Aq χ1 χ2 N (q + 1) * SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2‖
              ≤ (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) *
                  ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ := by
          intro q _
          haveI : NeZero (q + 1) := ⟨Nat.succ_ne_zero q⟩
          rw [norm_mul]
          have hΛb := SigPhiS10_norm_le_S10_pre ϕ G hG (N := N) (T := Tf (q + 1))
            (by have := hT_ge q; linarith) χ1 χ2 hCφ hCG
          have hCφ0' : 0 ≤ Cφ ^ 2 := sq_nonneg Cφ
          have hsig0 : 0 ≤ (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2 := sq_nonneg _
          have hCG0' : 0 ≤ CG := hCG0
          have h1 : ‖SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2‖ ≤
              (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) := by
            have h2 := hΛb.trans (mul_le_mul_of_nonneg_left (hT_inv q)
              (by positivity : (0 : ℝ) ≤ (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2 * Cφ ^ 2 * CG))
            calc ‖SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2‖
                ≤ (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2 * Cφ ^ 2 * CG *
                    (X : ℝ) ^ (5 * ϑ / 4 - 1) := h2
              _ ≤ 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) := by
                  have hx0 : (0 : ℝ) ≤ (X : ℝ) ^ (5 * ϑ / 4 - 1) := Real.rpow_nonneg hX0.le _
                  have := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hsumΛ (sq_nonneg Cφ)) hCG0'
                  nlinarith [mul_nonneg hCG0' hx0, sq_nonneg Cφ, hCG0']
          calc ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ *
                ‖SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2‖
              ≤ ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ *
                  (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) :=
                mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
            _ = 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) *
                  ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ := by ring
        calc ∑ q ∈ Finset.range ⌊R⌋₊,
              ‖Aq χ1 χ2 N (q + 1) * SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2‖
            ≤ ∑ q ∈ Finset.range ⌊R⌋₊,
                (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) *
                  ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ := Finset.sum_le_sum hq
          _ = (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) *
                ∑ q ∈ Finset.range ⌊R⌋₊, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ := by
              rw [Finset.mul_sum]
      · simp
    calc ∑ r2 ∈ Finset.range ⌊R⌋₊,
          ‖∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
            if χ1.IsPrimitive ∧ χ2.IsPrimitive then
              ∑ q ∈ Finset.range ⌊R⌋₊, Aq χ1 χ2 N (q + 1) * SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2
            else 0‖
        ≤ ∑ r2 ∈ Finset.range ⌊R⌋₊,
            (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) *
              ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
                if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                  ∑ q ∈ Finset.range ⌊R⌋₊, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0 :=
          Finset.sum_le_sum hinner
      _ = (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) *
            ∑ r2 ∈ Finset.range ⌊R⌋₊,
              ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
                if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                  ∑ q ∈ Finset.range ⌊R⌋₊, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0 := by
          rw [Finset.mul_sum]
  calc ∑ r1 ∈ Finset.range ⌊R⌋₊,
        ‖∑ r2 ∈ Finset.range ⌊R⌋₊,
          ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
            if χ1.IsPrimitive ∧ χ2.IsPrimitive then
              ∑ q ∈ Finset.range ⌊R⌋₊, Aq χ1 χ2 N (q + 1) * SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2
            else 0‖
      ≤ ∑ r1 ∈ Finset.range ⌊R⌋₊,
          625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) *
            ∑ r2 ∈ Finset.range ⌊R⌋₊,
              ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
                if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                  ∑ q ∈ Finset.range ⌊R⌋₊, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0 :=
        Finset.sum_le_sum hstep
    _ = 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) *
          ∑ r1 ∈ Finset.range ⌊R⌋₊, ∑ r2 ∈ Finset.range ⌊R⌋₊,
            ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
              if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                ∑ q ∈ Finset.range ⌊R⌋₊, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0 := by
        rw [Finset.mul_sum]
    _ ≤ 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) * (M : ℝ) ^ ((5 : ℝ) / 2) := by
        apply mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [hM] using hchar
    _ ≤ 625 * Cφ ^ 2 * CG * ((X : ℝ) ^ (5 * ϑ / 4 - 1) * (X : ℝ) ^ (5 * ϑ / 2)) := by
        have hM52 : (M : ℝ) ^ ((5 : ℝ) / 2) ≤ (X : ℝ) ^ (5 * ϑ / 2) := by
          have h1 : (M : ℝ) ^ ((5 : ℝ) / 2) ≤ R ^ ((5 : ℝ) / 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg M) hMle (by norm_num)
          have h2 : R ^ ((5 : ℝ) / 2) = (X : ℝ) ^ (5 * ϑ / 2) := by
            rw [hR, ← Real.rpow_mul hX0.le]
            congr 1
            ring
          exact h1.trans_eq h2
        have hcoef0 : 0 ≤ 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) := by positivity
        calc 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) * (M : ℝ) ^ ((5 : ℝ) / 2)
            ≤ 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) * (X : ℝ) ^ (5 * ϑ / 2) :=
              mul_le_mul_of_nonneg_left hM52 hcoef0
          _ = 625 * Cφ ^ 2 * CG * ((X : ℝ) ^ (5 * ϑ / 4 - 1) * (X : ℝ) ^ (5 * ϑ / 2)) := by ring
    _ ≤ 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (2 / 3 : ℝ) := by
        have hexp : (X : ℝ) ^ (5 * ϑ / 4 - 1) * (X : ℝ) ^ (5 * ϑ / 2) ≤
            (X : ℝ) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add hX0]
          apply Real.rpow_le_rpow_of_exponent_le hX1
          linarith
        have hcoef0 : 0 ≤ 625 * Cφ ^ 2 * CG := by positivity
        calc 625 * Cφ ^ 2 * CG * ((X : ℝ) ^ (5 * ϑ / 4 - 1) * (X : ℝ) ^ (5 * ϑ / 2))
            ≤ 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (2 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_left hexp hcoef0




private lemma charExpS10_small_sq_S10_pre (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X →
      (∑ N ∈ Finset.Icc 1 4,
        ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2) ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  obtain ⟨C, hC0, hC⟩ := charExpS10_small_le_S10_pre ϕ G hϕ hG ϑ hϑ0 hϑ
  refine ⟨4 * C ^ 2 / (Real.log 2) ^ 5, by positivity, fun X hX => ?_⟩
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
  have hlog5 : (Real.log 2) ^ 5 ≤ (Real.log X) ^ 5 :=
    pow_le_pow_left₀ hlog2.le hlogX 5
  have hpow : ∀ N ∈ Finset.Icc 1 4,
      ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
          (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2
        ≤ C ^ 2 * (X : ℝ) ^ (4 / 3 : ℝ) := by
    intro N hN
    have hN4 : N ≤ 4 := (Finset.mem_Icc.mp hN).2
    have h1 := hC X hX N hN4
    have h2 : (C * (X : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = C ^ 2 * (X : ℝ) ^ (4 / 3 : ℝ) := by
      rw [mul_pow, sq (C : ℝ)]
      congr 1
      rw [← Real.rpow_natCast ((X : ℝ) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hX0.le]
      norm_num
    calc ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
          (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2
        ≤ (C * (X : ℝ) ^ (2 / 3 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = C ^ 2 * (X : ℝ) ^ (4 / 3 : ℝ) := h2
  calc (∑ N ∈ Finset.Icc 1 4,
        ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2)
      ≤ ∑ _N ∈ Finset.Icc 1 4, (C ^ 2 * (X : ℝ) ^ (4 / 3 : ℝ)) :=
        Finset.sum_le_sum hpow
    _ = 4 * (C ^ 2 * (X : ℝ) ^ (4 / 3 : ℝ)) := by
        rw [Finset.sum_const]
        have hc : (Finset.Icc 1 4).card = 4 := by decide
        rw [hc, nsmul_eq_mul]
        norm_num
    _ = 4 * C ^ 2 * (X : ℝ) ^ (4 / 3 : ℝ) := by ring
    _ ≤ 4 * C ^ 2 * (X : ℝ) ^ (3 - ϑ) := by
        have hle : (4 / 3 : ℝ) ≤ 3 - ϑ := by linarith
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hX1 hle) (by positivity)
    _ ≤ (4 * C ^ 2 / (Real.log 2) ^ 5) * (X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5 := by
        have h1 : (1 : ℝ) ≤ (1 / (Real.log 2) ^ 5) * (Real.log X) ^ 5 := by
          rw [one_div, inv_mul_eq_div, one_le_div (pow_pos hlog2 5)]
          exact hlog5
        have hXa0 : (0 : ℝ) ≤ (X : ℝ) ^ (3 - ϑ) := Real.rpow_nonneg hX0.le _
        calc 4 * C ^ 2 * (X : ℝ) ^ (3 - ϑ)
            ≤ 4 * C ^ 2 * (X : ℝ) ^ (3 - ϑ) * 1 := by simp
          _ ≤ 4 * C ^ 2 * (X : ℝ) ^ (3 - ϑ) *
                ((1 / (Real.log 2) ^ 5) * (Real.log X) ^ 5) := by
              apply mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (4 * C ^ 2 / (Real.log 2) ^ 5) * (X : ℝ) ^ (3 - ϑ) *
                (Real.log X) ^ 5 := by ring
    _ ≤ (4 * C ^ 2 / (Real.log 2) ^ 5) *
          ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * (Real.log X) ^ 5 := by
        have hcoef : 0 ≤ 4 * C ^ 2 / (Real.log 2) ^ 5 := by positivity
        have hsum : (X : ℝ) ^ (3 - ϑ) ≤
            (X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ) := by
          have : 0 ≤ (X : ℝ) ^ (13 / 5 : ℝ) := Real.rpow_nonneg hX0.le _
          linarith
        have hlog0 : 0 ≤ (Real.log X) ^ 5 := by positivity
        calc (4 * C ^ 2 / (Real.log 2) ^ 5) * (X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5
            = (4 * C ^ 2 / (Real.log 2) ^ 5) *
                ((X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5) := by ring
          _ ≤ (4 * C ^ 2 / (Real.log 2) ^ 5) *
                (((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * (Real.log X) ^ 5) := by
              apply mul_le_mul_of_nonneg_left _ hcoef
              exact mul_le_mul_of_nonneg_right hsum hlog0
          _ = (4 * C ^ 2 / (Real.log 2) ^ 5) *
                ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * (Real.log X) ^ 5 := by ring

/-- `I_q^φ(N; ρ₁, ρ₂)` at `ρ₁ = ρ₂ = 1` is the plain double integral. -/
private lemma iphi_one_one_eq_pre (ϕ G : ℝ → ℝ) (N T : ℝ) :
    Iphi ϕ G N T 1 1
      = ∫ u₁ in Set.Ioi (0 : ℝ), ∫ u₂ in Set.Ioi (0 : ℝ),
          ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ) := by
  unfold Iphi
  simp only [sub_self, Complex.cpow_zero, mul_one]

/-- On `Ioi 0`, an integral of a function vanishing off `(p, q)` is an interval integral. -/
private lemma setIntegral_Ioi_eq_interval_pre {f : ℝ → ℂ} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (h : ∀ x, (x ≤ p ∨ q ≤ x) → f x = 0) :
    (∫ x in Set.Ioi (0 : ℝ), f x) = ∫ x in p..q, f x := by
  have h1 : (∫ x in Set.Ioi (0 : ℝ), f x) = ∫ x in Set.Ioc p q, f x :=
    MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun x hx => by
        rw [Set.mem_Ioc] at hx
        exact Set.mem_Ioi.mpr (lt_trans hp hx.1))
      (fun x hx => by
        rw [Set.mem_sdiff, Set.mem_Ioc, not_and_or] at hx
        obtain ⟨-, hx⟩ := hx
        exact h x (hx.elim (fun h' => Or.inl (le_of_not_gt h'))
          (fun h' => Or.inr (le_of_not_ge h'))))
  exact h1.trans (intervalIntegral.integral_of_le hpq).symm

/-- `Iphi` at `1, 1` as a double interval integral over the support box of `φ`. -/
private lemma iphi_double_interval_pre (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) {N T : ℝ} (hN : 0 < N) :
    Iphi ϕ G N T 1 1
      = ∫ u₁ in (N / 5)..(4 * N / 5), ∫ u₂ in (N / 5)..(4 * N / 5),
          ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ) := by
  rw [iphi_one_one_eq_pre]
  have h5 : (0 : ℝ) < N / 5 := by positivity
  have h54 : N / 5 ≤ 4 * N / 5 := by linarith
  have hq : ∀ x : ℝ, (x ≤ N / 5 ∨ 4 * N / 5 ≤ x) → x / N ≤ 1 / 5 ∨ 4 / 5 ≤ x / N := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (by rw [div_le_iff₀ hN]; linarith)
    · exact Or.inr (by rw [le_div_iff₀ hN]; linarith)
  have hz₂ : ∀ u₁ u₂ : ℝ, (u₂ ≤ N / 5 ∨ 4 * N / 5 ≤ u₂) →
      ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ) = 0 := by
    intro u₁ u₂ hu
    rw [phi_eq_zero_of_le_pre hϕ (hq u₂ hu)]
    simp
  have hinner : ∀ u₁ : ℝ, (∫ u₂ in Set.Ioi (0 : ℝ),
        ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ))
      = ∫ u₂ in (N / 5)..(4 * N / 5),
          ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ) :=
    fun u₁ => setIntegral_Ioi_eq_interval_pre h5 h54 (fun u₂ hu => hz₂ u₁ u₂ hu)
  calc ∫ u₁ in Set.Ioi (0 : ℝ), ∫ u₂ in Set.Ioi (0 : ℝ),
        ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ)
      = ∫ u₁ in Set.Ioi (0 : ℝ), ∫ u₂ in (N / 5)..(4 * N / 5),
          ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u₁ _ => hinner u₁)
    _ = ∫ u₁ in (N / 5)..(4 * N / 5), ∫ u₂ in (N / 5)..(4 * N / 5),
          ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ) := by
        refine setIntegral_Ioi_eq_interval_pre h5 h54 (fun u₁ hu => ?_)
        have hz : ∀ u₂ : ℝ,
            ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ) = 0 := by
          intro u₂
          rw [phi_eq_zero_of_le_pre hϕ (hq u₁ hu)]
          simp
        simp only [hz, intervalIntegral.integral_zero]

/-- A double interval integral of a uniformly bounded integrand. -/
private lemma norm_double_interval_le_pre {F : ℝ → ℝ → ℂ} {C a b : ℝ} (hab : a ≤ b)
    (h : ∀ u₁ u₂, ‖F u₁ u₂‖ ≤ C) :
    ‖∫ u₁ in a..b, (∫ u₂ in a..b, F u₁ u₂)‖ ≤ C * (b - a) ^ 2 := by
  have hb0 : (0 : ℝ) ≤ b - a := by linarith
  have h1 : ∀ x ∈ Set.uIoc a b, ‖∫ u₂ in a..b, F x u₂‖ ≤ C * (b - a) := by
    intro x _
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y => F x y) (C := C) (a := a) (b := b) (fun y _ => h x y)
    rwa [abs_of_nonneg hb0] at h2
  calc ‖∫ u₁ in a..b, (∫ u₂ in a..b, F u₁ u₂)‖ ≤ (C * (b - a)) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x => ∫ u₂ in a..b, F x u₂)
          (C := C * (b - a)) (a := a) (b := b) h1
    _ = C * (b - a) ^ 2 := by rw [abs_of_nonneg hb0]; ring

/-- Lemma 7.6 at `ρ₁ = ρ₂ = 1`, `T ≤ N`: `I_q^φ(N; 1, 1) = N + O(T)`. -/
private lemma iphi_taylor_pre (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (T : ℝ), 1 ≤ N → 1 ≤ T → T ≤ N →
      ‖Iphi ϕ G (N : ℝ) T 1 1 - (N : ℂ)‖ ≤ C * T := by
  obtain ⟨C, hC⟩ := (lemma76 ϕ G hϕ hG).2
  refine ⟨|C|, abs_nonneg C, fun N T hN hT hTN => ?_⟩
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have h := hC (N : ℝ) T hT hTN 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp)
  rw [show ((1 : ℂ) + 1 - 1) = 1 by norm_num, Complex.cpow_one, Bphi_one_one hϕ, one_mul,
    show (((1 : ℂ) + 1).re - 1) = 1 by norm_num, Real.rpow_one,
    show ((1 : ℂ) + 1).im = 0 by norm_num, abs_zero, add_zero, mul_one] at h
  rw [show C * (N : ℝ) * T / (N : ℝ) = C * T by field_simp] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))

/-- The crude bound `|I_q^φ(N; 1, 1)| ≤ C N²/T`, from `|G| ≤ C_G` and `φ` supported in
`(N/5, 4N/5)`. -/
private lemma iphi_crude_pre (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (T : ℝ), 1 ≤ N → 0 < T →
      ‖Iphi ϕ G (N : ℝ) T 1 1‖ ≤ C * (N : ℝ) ^ 2 / T := by
  obtain ⟨Cϕ, hCϕ0, hCϕ⟩ := exists_abs_phi_bound_pre hϕ
  obtain ⟨CG, hCG0, hCG⟩ := exists_abs_G_bound_pre hG
  refine ⟨Cϕ ^ 2 * CG * 9 / 25, by positivity, fun N T hN hT => ?_⟩
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hCG0' : (0 : ℝ) ≤ CG / T := by positivity
  have hGTb : ∀ x : ℝ, |GT G T x| ≤ CG / T := by
    intro x
    have h1 : |G (x / T)| ≤ CG := hCG _
    rw [GT, abs_mul, abs_inv, abs_of_pos hT]
    calc T⁻¹ * |G (x / T)| ≤ T⁻¹ * CG := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = CG / T := by field_simp
  have hb : ∀ u₁ u₂ : ℝ,
      ‖((ϕ (u₁ / (N : ℝ)) * ϕ (u₂ / (N : ℝ)) * GT G T ((N : ℝ) - u₁ - u₂) : ℝ) : ℂ)‖
        ≤ Cϕ ^ 2 * CG / T := by
    intro u₁ u₂
    have h1 := hCϕ (u₁ / (N : ℝ))
    have h2 := hCϕ (u₂ / (N : ℝ))
    have h3 := hGTb ((N : ℝ) - u₁ - u₂)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
    calc |ϕ (u₁ / (N : ℝ))| * |ϕ (u₂ / (N : ℝ))| * |GT G T ((N : ℝ) - u₁ - u₂)|
        ≤ (Cϕ * Cϕ) * (CG / T) :=
          mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hCϕ0) h3 (abs_nonneg _) (by positivity)
      _ = Cϕ ^ 2 * CG / T := by ring
  have hmain := norm_double_interval_le_pre (F := fun u₁ u₂ =>
      ((ϕ (u₁ / (N : ℝ)) * ϕ (u₂ / (N : ℝ)) * GT G T ((N : ℝ) - u₁ - u₂) : ℝ) : ℂ))
    (C := Cϕ ^ 2 * CG / T) (a := (N : ℝ) / 5) (b := 4 * (N : ℝ) / 5)
    (by linarith) hb
  rw [iphi_double_interval_pre ϕ G hϕ hN0]
  have hb'a : 4 * (N : ℝ) / 5 - (N : ℝ) / 5 = 3 * (N : ℝ) / 5 := by ring
  calc ‖∫ u₁ in (N : ℝ) / 5..4 * (N : ℝ) / 5,
        ∫ u₂ in (N : ℝ) / 5..4 * (N : ℝ) / 5,
          ((ϕ (u₁ / (N : ℝ)) * ϕ (u₂ / (N : ℝ)) * GT G T ((N : ℝ) - u₁ - u₂) : ℝ) : ℂ)‖
      ≤ (Cϕ ^ 2 * CG / T) * (4 * (N : ℝ) / 5 - (N : ℝ) / 5) ^ 2 := hmain
    _ = Cϕ ^ 2 * CG * 9 / 25 * (N : ℝ) ^ 2 / T := by rw [hb'a]; ring

/-- The pointwise law with constant uniform in `N` and `T ≥ 1`. -/
private lemma iphi_err_pre (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (T : ℝ), 1 ≤ N → 1 ≤ T →
      ‖Iphi ϕ G (N : ℝ) T 1 1 - (N : ℂ)‖ ≤ C * T := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := iphi_taylor_pre ϕ G hϕ hG
  obtain ⟨C₂, hC₂0, hC₂⟩ := iphi_crude_pre ϕ G hϕ hG
  refine ⟨max C₁ (C₂ + 1), by positivity, fun N T hN hT => ?_⟩
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  by_cases h : T ≤ (N : ℝ)
  · exact (hC₁ N T hN hT h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · push_neg at h
    have h1 : ‖Iphi ϕ G (N : ℝ) T 1 1 - (N : ℂ)‖ ≤ C₂ * (N : ℝ) ^ 2 / T + (N : ℝ) := by
      have hA := hC₂ N T hN (by linarith)
      have hB : ‖(N : ℂ)‖ = (N : ℝ) := by simp
      calc ‖Iphi ϕ G (N : ℝ) T 1 1 - (N : ℂ)‖
          ≤ ‖Iphi ϕ G (N : ℝ) T 1 1‖ + ‖(N : ℂ)‖ := norm_sub_le _ _
        _ = ‖Iphi ϕ G (N : ℝ) T 1 1‖ + (N : ℝ) := by rw [hB]
        _ ≤ C₂ * (N : ℝ) ^ 2 / T + (N : ℝ) := by linarith [hA]
    have h2 : C₂ * (N : ℝ) ^ 2 / T ≤ C₂ * (N : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : (0 : ℝ) ≤ C₂ * (N : ℝ) := mul_nonneg hC₂0 hN0.le
      have h3 : C₂ * (N : ℝ) * (N : ℝ) ≤ C₂ * (N : ℝ) * T :=
        mul_le_mul_of_nonneg_left (le_of_lt h) h1
      nlinarith [h3]
    have h3 : C₂ * (N : ℝ) ^ 2 / T + (N : ℝ) ≤ (C₂ + 1) * (N : ℝ) := by linarith
    refine h1.trans (h3.trans ?_)
    exact mul_le_mul (le_max_right _ _) (le_of_lt h) hN0.le
      (le_trans (by linarith : (0 : ℝ) ≤ C₂ + 1) (le_max_right _ _))

/-- The factors `e ∣ q+1` survive the shift `q ↦ q+1`. -/
private lemma sum_range_filter_succ_dvd_pre (M e : ℕ) (G : ℕ → ℝ) :
    ∑ q ∈ (Finset.range M).filter (fun q => e ∣ q + 1), G (q + 1)
      = ∑ k ∈ (Finset.Icc 1 M).filter (fun k => e ∣ k), G k := by
  have hset : (Finset.Icc 1 M).filter (fun k => e ∣ k)
      = ((Finset.range M).filter (fun q => e ∣ q + 1)).image (fun q => q + 1) := by
    ext k
    constructor
    · intro hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨h1, h2⟩, m, rfl⟩ := hk
      rw [Finset.mem_image]
      exact ⟨e * m - 1, by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rw [show e * m - 1 + 1 = e * m by omega]
        exact ⟨m, rfl⟩,
        by omega⟩
    · intro hk
      rw [Finset.mem_image] at hk
      obtain ⟨q, hq, hqk⟩ := hk
      rw [Finset.mem_filter, Finset.mem_range] at hq
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hqk ▸ hq.2⟩
  rw [hset, Finset.sum_image (f := G) (g := fun q : ℕ => q + 1) (fun x _ y _ hxy => by
    have h' : x + 1 = y + 1 := hxy
    omega)]

/-- The multiples of `e` in `Icc 1 M` are `e·m` for `m ∈ Icc 1 (M/e)`. -/
private lemma sum_filter_dvd_Icc_pre (M e : ℕ) (he : 1 ≤ e) (g : ℕ → ℝ) :
    ∑ k ∈ (Finset.Icc 1 M).filter (fun k => e ∣ k), g k
      = ∑ m ∈ Finset.Icc 1 (M / e), g (e * m) := by
  have he0 : 0 < e := he
  have hset : (Finset.Icc 1 M).filter (fun k => e ∣ k)
      = (Finset.Icc 1 (M / e)).image (fun m => e * m) := by
    ext k
    constructor
    · intro hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨h1, h2⟩, m, rfl⟩ := hk
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at h1
        · exact h
      rw [Finset.mem_image]
      refine ⟨m, ?_, rfl⟩
      rw [Finset.mem_Icc]
      exact ⟨hm1, by rw [Nat.le_div_iff_mul_le he0, Nat.mul_comm]; exact h2⟩
    · intro hk
      rw [Finset.mem_image] at hk
      obtain ⟨m, hm, rfl⟩ := hk
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
        (Nat.mul_le_mul_left e hm.2).trans (Nat.mul_div_le M e)⟩, ⟨m, rfl⟩⟩
  rw [hset, Finset.sum_image (f := g) (g := fun m : ℕ => e * m) (fun x _ y _ hxy => by
    have h' : e * x = e * y := hxy
    exact Nat.eq_of_mul_eq_mul_left he0 h')]

/-- `Σ_{m ∈ Icc 1 L} m^{-7/8} ≤ (1 + log L) L^{1/8}`. -/
private lemma sum_rpow_inv_le_pre (L : ℕ) (hL : 1 ≤ L) :
    ∑ m ∈ Finset.Icc 1 L, (m : ℝ) ^ (-(7 / 8) : ℝ)
      ≤ (1 + Real.log L) * (L : ℝ) ^ (1 / 8 : ℝ) := by
  have hL0 : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hLp : (0 : ℝ) ≤ (L : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg hL0.le _
  have hterm : ∀ m ∈ Finset.Icc 1 L,
      (m : ℝ) ^ (-(7 / 8) : ℝ) = (m : ℝ) ^ (1 / 8 : ℝ) * (m : ℝ)⁻¹ := by
    intro m hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by
      have := (Finset.mem_Icc.mp hm).1
      exact_mod_cast this
    rw [show (-(7 / 8) : ℝ) = (1 / 8 : ℝ) - 1 by norm_num, Real.rpow_sub hm0, Real.rpow_one,
      div_eq_mul_inv]
  rw [Finset.sum_congr rfl hterm]
  calc ∑ m ∈ Finset.Icc 1 L, (m : ℝ) ^ (1 / 8 : ℝ) * (m : ℝ)⁻¹
      ≤ ∑ m ∈ Finset.Icc 1 L, (L : ℝ) ^ (1 / 8 : ℝ) * (m : ℝ)⁻¹ := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        have hm0 : (0 : ℝ) < (m : ℝ) := by
          have := (Finset.mem_Icc.mp hm).1
          exact_mod_cast this
        have hmL : (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hm0.le hmL (by norm_num))
          (by positivity)
    _ = (L : ℝ) ^ (1 / 8 : ℝ) * ∑ m ∈ Finset.Icc 1 L, (m : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
    _ = (L : ℝ) ^ (1 / 8 : ℝ) * LeanLab.HeathBrown1985.Hn L := by
        rw [LeanLab.HeathBrown1985.Hn]
    _ ≤ (L : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log L) :=
        mul_le_mul_of_nonneg_left (LeanLab.HeathBrown1985.Hn_le L) hLp
    _ = (1 + Real.log L) * (L : ℝ) ^ (1 / 8 : ℝ) := by ring
/-- The `q`-sum against `A_q(N; χ₀, χ₀)`, bounded by `M^{1/8}(1 + log M) d(N)`. -/
private lemma sum_norm_Aq_le_pre :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N M : ℕ), 1 ≤ N →
      ∑ q ∈ Finset.range M, ((q + 1 : ℕ) : ℝ) * ‖Aq chi1 chi1 (N : ℤ) (q + 1)‖
        ≤ C * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ) * (N.divisors.card : ℝ) := by
  obtain ⟨K1, hK1pos, hK1⟩ := totient_rpow_bound_pre (t := 1 / 16) (by norm_num)
  refine ⟨K1, hK1pos.le, fun N M hN => ?_⟩
  have hcoef : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) / (Nat.totient k : ℝ) ^ 2 ≤ K1 * (k : ℝ) ^ (-(7 / 8) : ℝ) := by
    intro k hk
    have h := hK1 k hk 1
    rwa [Real.rpow_one, show (1 : ℝ) - 2 + 2 * (1 / 16) = -(7 / 8) by norm_num] at h
  rcases Nat.eq_zero_or_pos M with hM0 | hM1
  · subst hM0
    have hz : (0 : ℝ) ^ (1 / 8 : ℝ) = 0 := Real.zero_rpow (show (1 / 8 : ℝ) ≠ 0 by norm_num)
    simp [hz]
  have hterm : ∀ q ∈ Finset.range M,
      ((q + 1 : ℕ) : ℝ) * ‖Aq chi1 chi1 (N : ℤ) (q + 1)‖
        ≤ ∑ e ∈ N.divisors,
            (if e ∣ q + 1 then (e : ℝ) * (((q + 1 : ℕ) : ℝ) / (Nat.totient (q + 1) : ℝ) ^ 2)
              else 0) := by
    intro q _
    haveI : NeZero (q + 1) := ⟨by omega⟩
    have hAq : ‖Aq chi1 chi1 (N : ℤ) (q + 1)‖
        ≤ (∑ e ∈ N.divisors, (if e ∣ q + 1 then (e : ℝ) else 0))
            / (Nat.totient (q + 1) : ℝ) ^ 2 := by
      rw [Aq_chi1_chi1_pre]
      have hk0 : (0 : ℝ) < (Nat.totient (q + 1) : ℝ) := by
        have h := Nat.totient_pos.mpr (by omega : 0 < q + 1)
        exact_mod_cast h
      have hcast : ((ArithmeticFunction.moebius (q + 1) : ℤ) : ℂ)
          = ((((ArithmeticFunction.moebius (q + 1) : ℤ)) : ℝ) : ℂ) := by push_cast; ring
      have hmu : ‖((ArithmeticFunction.moebius (q + 1) : ℤ) : ℂ) ^ 2‖ ≤ 1 := by
        rw [norm_pow, hcast, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |((ArithmeticFunction.moebius (q + 1) : ℤ) : ℝ)| ≤ 1 := by
          have h2 := abs_moebius_le_one (n := q + 1)
          rw [← Int.cast_abs]
          exact_mod_cast h2
        have h3 : |((ArithmeticFunction.moebius (q + 1) : ℤ) : ℝ)| ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        simpa using h3
      have hram : ‖ramanujan (q + 1) (N : ℤ)‖
          ≤ ∑ e ∈ N.divisors, (if e ∣ q + 1 then (e : ℝ) else 0) := by
        rw [ramanujan_eq_re_pre, Complex.norm_real, Real.norm_eq_abs]
        exact cN_abs_le_dvd_pre N (q + 1) hN
      have hden : ‖(Nat.totient (q + 1) : ℂ) ^ 2‖ = (Nat.totient (q + 1) : ℝ) ^ 2 := by
        rw [norm_pow]
        congr 1
        rw [show ((Nat.totient (q + 1) : ℕ) : ℂ)
            = (((Nat.totient (q + 1) : ℕ) : ℝ) : ℂ) from by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [norm_div, hden]
      have hnum : ‖(ArithmeticFunction.moebius (q + 1) : ℂ) ^ 2 * ramanujan (q + 1) (N : ℤ)‖
          ≤ ∑ e ∈ N.divisors, (if e ∣ q + 1 then (e : ℝ) else 0) := by
        rw [norm_mul]
        simpa using mul_le_mul hmu hram (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      have hk0sq : (0 : ℝ) < (Nat.totient (q + 1) : ℝ) ^ 2 := by positivity
      exact div_le_div_of_nonneg_right hnum hk0sq.le
    have hk0 : (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by positivity
    refine (mul_le_mul_of_nonneg_left hAq hk0).trans (le_of_eq ?_)
    rw [show ((q + 1 : ℕ) : ℝ) * ((∑ e ∈ N.divisors, (if e ∣ q + 1 then (e : ℝ) else 0))
          / (Nat.totient (q + 1) : ℝ) ^ 2)
        = (∑ e ∈ N.divisors, (if e ∣ q + 1 then (e : ℝ) else 0))
          * (((q + 1 : ℕ) : ℝ) / (Nat.totient (q + 1) : ℝ) ^ 2) from by ring,
      Finset.sum_mul]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases h : e ∣ q + 1 <;> simp only [h, if_true, if_false] <;> ring
  have hswap : ∑ q ∈ Finset.range M,
        ∑ e ∈ N.divisors,
          (if e ∣ q + 1 then (e : ℝ) * (((q + 1 : ℕ) : ℝ) / (Nat.totient (q + 1) : ℝ) ^ 2)
            else 0)
      = ∑ e ∈ N.divisors, (e : ℝ) *
          ∑ k ∈ (Finset.Icc 1 M).filter (fun k => e ∣ k),
            (k : ℝ) / (Nat.totient k : ℝ) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [← Finset.sum_filter, Finset.mul_sum,
      ← sum_range_filter_succ_dvd_pre M e (fun k => (e : ℝ) * ((k : ℝ) / (Nat.totient k : ℝ) ^ 2))]
  have hper : ∀ e ∈ N.divisors, (e : ℝ) *
      ∑ k ∈ (Finset.Icc 1 M).filter (fun k => e ∣ k), (k : ℝ) / (Nat.totient k : ℝ) ^ 2
      ≤ (e : ℝ) * (K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log M)) := by
    intro e he
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    have he0 : 0 < e := he1
    have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
    have hMm : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hMp : (0 : ℝ) ≤ (M : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg hMm _
    have hlogM : (0 : ℝ) ≤ 1 + Real.log M := by
      have h : (0 : ℝ) ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM1)
      linarith
    have hRhspos : (0 : ℝ) ≤ K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log M) := by
      have h2 : (0 : ℝ) ≤ (e : ℝ)⁻¹ := by positivity
      positivity
    refine mul_le_mul_of_nonneg_left ?_ heR.le
    by_cases hMe : e ≤ M
    · have hL1 : 1 ≤ M / e := by
        rw [Nat.le_div_iff_mul_le he0]; simpa using hMe
      have hL0 : (0 : ℝ) < ((M / e : ℕ) : ℝ) := by exact_mod_cast hL1
      have hMeR : ((M / e : ℕ) : ℝ) ≤ (M : ℝ) / (e : ℝ) := Nat.cast_div_le
      rw [sum_filter_dvd_Icc_pre M e he1]
      calc ∑ m ∈ Finset.Icc 1 (M / e), ((e * m : ℕ) : ℝ) / (Nat.totient (e * m) : ℝ) ^ 2
          ≤ ∑ m ∈ Finset.Icc 1 (M / e),
              K1 * (((e * m : ℕ)) : ℝ) ^ (-(7 / 8) : ℝ) := by
            refine Finset.sum_le_sum (fun m hm => ?_)
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have h1 : 1 ≤ e * m :=
              Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
            exact hcoef (e * m) h1
        _ = K1 * (e : ℝ) ^ (-(7 / 8) : ℝ) *
              ∑ i ∈ Finset.Icc 1 (M / e), (i : ℝ) ^ (-(7 / 8) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun m _ => ?_)
            rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg e) (Nat.cast_nonneg m)]
            ring
        _ ≤ K1 * (e : ℝ) ^ (-(7 / 8) : ℝ) *
              ((1 + Real.log ((M / e : ℕ) : ℝ)) * ((M / e : ℕ) : ℝ) ^ (1 / 8 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (sum_rpow_inv_le_pre (M / e) hL1) ?_
            positivity
        _ ≤ K1 * (e : ℝ) ^ (-(7 / 8) : ℝ) *
              ((1 + Real.log ((M / e : ℕ) : ℝ)) * ((M : ℝ) / (e : ℝ)) ^ (1 / 8 : ℝ)) := by
            have hlogMe : (0 : ℝ) ≤ 1 + Real.log ((M / e : ℕ) : ℝ) := by
              have h5 : (1 : ℝ) ≤ ((M / e : ℕ) : ℝ) := by exact_mod_cast hL1
              have h6 : (0 : ℝ) ≤ Real.log ((M / e : ℕ) : ℝ) := Real.log_nonneg h5
              linarith
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine mul_le_mul_of_nonneg_left ?_ hlogMe
            exact Real.rpow_le_rpow (by positivity) hMeR (by norm_num)
        _ = K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log ((M / e : ℕ) : ℝ)) := by
            have hdiv : ((M : ℝ) / (e : ℝ)) ^ (1 / 8 : ℝ)
                = (M : ℝ) ^ (1 / 8 : ℝ) / (e : ℝ) ^ (1 / 8 : ℝ) :=
              Real.div_rpow hMm heR.le (1 / 8)
            have hcomb : (e : ℝ) ^ (-(7 / 8) : ℝ) * ((e : ℝ) ^ (1 / 8 : ℝ))⁻¹ = (e : ℝ)⁻¹ := by
              rw [← Real.rpow_neg heR.le, ← Real.rpow_add heR,
                show (-(7 / 8) : ℝ) + (-(1 / 8)) = -1 by norm_num, Real.rpow_neg heR.le,
                Real.rpow_one]
            rw [hdiv, div_eq_mul_inv]
            calc K1 * (e : ℝ) ^ (-(7 / 8) : ℝ) *
                  ((1 + Real.log ((M / e : ℕ) : ℝ)) *
                    ((M : ℝ) ^ (1 / 8 : ℝ) * ((e : ℝ) ^ (1 / 8 : ℝ))⁻¹))
                = (K1 * ((1 + Real.log ((M / e : ℕ) : ℝ)) * (M : ℝ) ^ (1 / 8 : ℝ))) *
                    ((e : ℝ) ^ (-(7 / 8) : ℝ) * ((e : ℝ) ^ (1 / 8 : ℝ))⁻¹) := by ring
              _ = (K1 * ((1 + Real.log ((M / e : ℕ) : ℝ)) * (M : ℝ) ^ (1 / 8 : ℝ))) *
                    (e : ℝ)⁻¹ := by rw [hcomb]
              _ = K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ)
                    * (1 + Real.log ((M / e : ℕ) : ℝ)) := by ring
        _ ≤ K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log M) := by
            have h1 : Real.log ((M / e : ℕ) : ℝ) ≤ Real.log M := by
              refine Real.log_le_log hL0 ?_
              exact_mod_cast (Nat.div_le_self M e)
            have h2 : (0 : ℝ) ≤ K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ) := by
              have h3 : (0 : ℝ) ≤ (e : ℝ)⁻¹ := by positivity
              positivity
            exact mul_le_mul_of_nonneg_left (by linarith) h2
    · have hempty : (Finset.Icc 1 M).filter (fun k => e ∣ k) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr (fun k hk => ?_)
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk
        obtain ⟨⟨hk1, hk2⟩, m, rfl⟩ := hk
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at hk1
        · have h4 : e ≤ e * m := by
            have h5 : e * 1 ≤ e * m := Nat.mul_le_mul_left e h
            simpa using h5
          omega
      rw [hempty, Finset.sum_empty]
      exact hRhspos
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [hswap]
  refine (Finset.sum_le_sum hper).trans (le_of_eq ?_)
  calc ∑ e ∈ N.divisors,
        (e : ℝ) * (K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log M))
      = ∑ _e ∈ N.divisors, (K1 * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ)) := by
        refine Finset.sum_congr rfl (fun e he => ?_)
        have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
        have heR : (e : ℝ) ≠ 0 := by positivity
        rw [show (e : ℝ) * (K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log M))
            = ((e : ℝ) * (e : ℝ)⁻¹) * (K1 * (M : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log M)) by ring,
          mul_inv_cancel₀ heR, one_mul]
        ring
    _ = K1 * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ) * (N.divisors.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        try ring

/-- LEAF: display 7.20 page 29, Lemma 7.6, at `ρ₁ = ρ₂ = 1`, with `B_φ(1, 1) = 1` from
display 7.1 page 26, inserted into the pole pole sum of page 28. Class MEDIUM. Pointwise
`I_q^φ(N; 1, 1) = N B_φ(1, 1) + O_A(N ^ (-A))` for `1 ≤ T_q ≤ N`; the error times
`Σ_{q ≤ R} |A_q(N; χ₀, χ₀)|` is small in mean square. -/
private theorem leaf_pole_integral_S10_pre (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖polePoleS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          (N : ℂ) * ∑ q ∈ Finset.range ⌊(X : ℝ) ^ ϑ⌋₊, Aq chi1 chi1 N (q + 1)‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  obtain ⟨CE, hCE0, hCE⟩ := iphi_err_pre ϕ G hϕ hG
  obtain ⟨CA, hCA0, hCA⟩ := sum_norm_Aq_le_pre
  refine ⟨(CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5, fun X hX => ?_⟩
  set Tf : ℕ → ℝ := fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * (X : ℝ) * q / (X : ℝ) ^ ϑ with hTf
  set R : ℝ := (X : ℝ) ^ ϑ with hR
  set M : ℕ := ⌊R⌋₊ with hM
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlX : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
  have hR0 : 0 < R := by rw [hR]; exact Real.rpow_pos_of_pos hX0 ϑ
  have hR1 : 1 ≤ R := by rw [hR]; exact Real.one_le_rpow hX1 hϑ0.le
  have hRX : R ≤ (X : ℝ) := by
    have h : R ≤ (X : ℝ) ^ (1 : ℝ) := by
      rw [hR]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    rwa [Real.rpow_one] at h
  have hM1 : 1 ≤ M := by rw [hM]; exact Nat.le_floor (by simpa using hR1)
  have hMR : (M : ℝ) ≤ R := by rw [hM]; exact Nat.floor_le hR0.le
  have hMRX : (M : ℝ) ≤ (X : ℝ) := le_trans hMR hRX
  have hTfk : ∀ q : ℕ, Tf q = R ^ (-(1 / 4) : ℝ) * (X : ℝ) * (q : ℝ) / R := by
    intro q; rw [hTf]
  have hTfmul : ∀ q : ℕ, Tf (q + 1) = (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) * ((q + 1 : ℕ) : ℝ) := by
    intro q; rw [hTfk]; push_cast; ring
  have hcval : R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R = (X : ℝ) ^ (1 - 5 * ϑ / 4) := by
    have e1 : R ^ (-(1 / 4) : ℝ) = (X : ℝ) ^ (ϑ * (-(1 / 4))) := by
      rw [hR]; exact (Real.rpow_mul hX0.le ϑ (-(1 / 4))).symm
    have e2 : (X : ℝ) / R = (X : ℝ) ^ (1 - ϑ) := by
      rw [hR, Real.rpow_sub hX0, Real.rpow_one]
    have e3 : R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R = R ^ (-(1 / 4) : ℝ) * ((X : ℝ) / R) := by ring
    rw [e3, e1, e2, ← Real.rpow_add hX0]
    congr 1
    ring
  have hbase : (1 : ℝ) ≤ R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R := by
    rw [hcval]; exact Real.one_le_rpow hX1 (by linarith)
  have hT1 : ∀ q : ℕ, 1 ≤ Tf (q + 1) := by
    intro q
    rw [hTfmul]
    have hq : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le q)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) * ((q + 1 : ℕ) : ℝ) :=
          mul_le_mul hbase hq (by norm_num) (le_trans (by norm_num) hbase)
  have hpoint : ∀ N ∈ Finset.Icc 1 X,
      polePoleS10 ϕ G N R Tf - (N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 N (q + 1)
        = ∑ q ∈ Finset.range M,
            Aq chi1 chi1 (N : ℤ) (q + 1) * (Iphi ϕ G (N : ℝ) (Tf (q + 1)) 1 1 - (N : ℂ)) := by
    intro N _
    rw [hM]
    unfold polePoleS10
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun q _ => by ring)
  have hNbound : ∀ N ∈ Finset.Icc 1 X,
      ‖polePoleS10 ϕ G N R Tf - (N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 N (q + 1)‖
        ≤ (CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
            (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ) * (N.divisors.card : ℝ)) := by
    intro N hN
    have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hN).1
    rw [hpoint N hN]
    calc ‖∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) *
          (Iphi ϕ G (N : ℝ) (Tf (q + 1)) 1 1 - (N : ℂ))‖
        ≤ ∑ q ∈ Finset.range M, ‖Aq chi1 chi1 (N : ℤ) (q + 1) *
            (Iphi ϕ G (N : ℝ) (Tf (q + 1)) 1 1 - (N : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ Finset.range M, ‖Aq chi1 chi1 (N : ℤ) (q + 1)‖ * (CE * Tf (q + 1)) := by
          refine Finset.sum_le_sum (fun q _ => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hCE N (Tf (q + 1)) hN1 (hT1 q)) (norm_nonneg _)
      _ = (CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
            ∑ q ∈ Finset.range M, ((q + 1 : ℕ) : ℝ) * ‖Aq chi1 chi1 (N : ℤ) (q + 1)‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          rw [hTfmul]; ring
      _ ≤ (CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
            (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ) * (N.divisors.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (hCA N M hN1) (by positivity)
  have hsum : ∑ N ∈ Finset.Icc 1 X,
      ‖polePoleS10 ϕ G N R Tf - (N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 N (q + 1)‖ ^ 2
      ≤ ((CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
          (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ))) ^ 2 *
        ∑ N ∈ Finset.Icc 1 X, ((N.divisors.card : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun N hN => ?_)
    have h1 := hNbound N hN
    have h2 : (0 : ℝ) ≤ ‖polePoleS10 ϕ G N R Tf -
        (N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 N (q + 1)‖ := norm_nonneg _
    calc ‖polePoleS10 ϕ G N R Tf - (N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 N (q + 1)‖ ^ 2
        ≤ ((CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
            (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ) * (N.divisors.card : ℝ))) ^ 2 :=
          pow_le_pow_left₀ h2 h1 2
      _ = ((CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
            (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ))) ^ 2 *
            ((N.divisors.card : ℝ)) ^ 2 := by ring
  have hd2 : ∑ N ∈ Finset.Icc 1 X, ((N.divisors.card : ℝ)) ^ 2
      ≤ (X : ℝ) * (1 + Real.log X) ^ 3 := by
    have h := LeanLab.HeathBrown1985.sum_sq_divisors_le X
    have hH : LeanLab.HeathBrown1985.Hn X ≤ 1 + Real.log X := LeanLab.HeathBrown1985.Hn_le X
    have hH0 : (0 : ℝ) ≤ LeanLab.HeathBrown1985.Hn X := LeanLab.HeathBrown1985.Hn_nonneg X
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH0 hH 3) (by positivity))
  have hstep1 : ∑ N ∈ Finset.Icc 1 X,
      ‖polePoleS10 ϕ G N R Tf - (N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 N (q + 1)‖ ^ 2
      ≤ ((CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
          (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ))) ^ 2 *
        ((X : ℝ) * (1 + Real.log X) ^ 3) :=
    hsum.trans (mul_le_mul_of_nonneg_left hd2 (by positivity))
  have hlogM : Real.log (M : ℝ) ≤ Real.log (X : ℝ) := by
    have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    exact Real.log_le_log hM0 hMRX
  have hM18 : ((M : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (M : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M)]
    congr 1
    push_cast
    ring
  have hR14 : R ^ (1 / 4 : ℝ) = (X : ℝ) ^ (ϑ / 4) := by
    rw [hR, ← Real.rpow_mul hX0.le]
    congr 1
    ring
  have hc2 : (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) ^ 2 = (X : ℝ) ^ (2 - 5 * ϑ / 2) := by
    rw [hcval, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    congr 1
    push_cast
    ring
  have hcomb : (X : ℝ) ^ (2 - 5 * ϑ / 2) * R ^ (1 / 4 : ℝ) * (X : ℝ)
      = (X : ℝ) ^ (3 - 9 * ϑ / 4) := by
    rw [hR14]
    calc (X : ℝ) ^ (2 - 5 * ϑ / 2) * (X : ℝ) ^ (ϑ / 4) * (X : ℝ)
        = (X : ℝ) ^ (2 - 5 * ϑ / 2) * ((X : ℝ) ^ (ϑ / 4) * (X : ℝ) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]
            ring
      _ = (X : ℝ) ^ (2 - 5 * ϑ / 2) * (X : ℝ) ^ (ϑ / 4 + 1) := by
            rw [← Real.rpow_add hX0]
      _ = (X : ℝ) ^ ((2 - 5 * ϑ / 2) + (ϑ / 4 + 1)) := by
            rw [← Real.rpow_add hX0]
      _ = (X : ℝ) ^ (3 - 9 * ϑ / 4) := by
            congr 1
            ring
  have hlogb : (1 + Real.log X) ^ 5 ≤ (1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5 := by
    have h1 : 1 + Real.log X ≤ (1 + (Real.log 2)⁻¹) * Real.log X := by
      have h2 : 1 ≤ (Real.log 2)⁻¹ * Real.log X := by
        rw [← div_eq_inv_mul, le_div_iff₀ hl2]; linarith
      nlinarith
    calc (1 + Real.log X) ^ 5 ≤ ((1 + (Real.log 2)⁻¹) * Real.log X) ^ 5 :=
          pow_le_pow_left₀ (by linarith) h1 5
      _ = (1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5 := by rw [mul_pow]
  have hstep2 : ((CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
          (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ))) ^ 2 *
        ((X : ℝ) * (1 + Real.log X) ^ 3)
      ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (3 - 9 * ϑ / 4) * (1 + Real.log X) ^ 5 := by
    have h0 : (0 : ℝ) ≤ (CE * CA) ^ 2 := by positivity
    have hA : (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) ^ 2 ≤ (X : ℝ) ^ (2 - 5 * ϑ / 2) := le_of_eq hc2
    have hlogM1 : (0 : ℝ) ≤ 1 + Real.log M := by
      have h : (0 : ℝ) ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM1)
      linarith
    have hB : (1 + Real.log M) ^ 2 ≤ (1 + Real.log X) ^ 2 :=
      pow_le_pow_left₀ hlogM1 (by linarith) 2
    have hC : ((M : ℝ) ^ (1 / 8 : ℝ)) ^ 2 ≤ R ^ (1 / 4 : ℝ) := by
      rw [hM18]
      exact Real.rpow_le_rpow (Nat.cast_nonneg M) hMR (by norm_num)
    have h1 : (CE * CA) ^ 2 * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) ^ 2
        ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (2 - 5 * ϑ / 2) := mul_le_mul_of_nonneg_left hA h0
    have h2 : (CE * CA) ^ 2 * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) ^ 2 * (1 + Real.log M) ^ 2
        ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (2 - 5 * ϑ / 2) * (1 + Real.log X) ^ 2 :=
      mul_le_mul h1 hB (by positivity) (by positivity)
    have h3 : (CE * CA) ^ 2 * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) ^ 2 * (1 + Real.log M) ^ 2
          * ((M : ℝ) ^ (1 / 8 : ℝ)) ^ 2
        ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (2 - 5 * ϑ / 2) * (1 + Real.log X) ^ 2 * R ^ (1 / 4 : ℝ) :=
      mul_le_mul h2 hC (by positivity) (by positivity)
    have h4 : (CE * CA) ^ 2 * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) ^ 2 * (1 + Real.log M) ^ 2
          * ((M : ℝ) ^ (1 / 8 : ℝ)) ^ 2 * ((X : ℝ) * (1 + Real.log X) ^ 3)
        ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (2 - 5 * ϑ / 2) * (1 + Real.log X) ^ 2 * R ^ (1 / 4 : ℝ)
          * ((X : ℝ) * (1 + Real.log X) ^ 3) :=
      mul_le_mul h3 (le_refl _) (by positivity) (by positivity)
    calc ((CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
          (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ))) ^ 2 *
        ((X : ℝ) * (1 + Real.log X) ^ 3)
        = (CE * CA) ^ 2 * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) ^ 2 * (1 + Real.log M) ^ 2
          * ((M : ℝ) ^ (1 / 8 : ℝ)) ^ 2 * ((X : ℝ) * (1 + Real.log X) ^ 3) := by ring
      _ ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (2 - 5 * ϑ / 2) * (1 + Real.log X) ^ 2 * R ^ (1 / 4 : ℝ)
          * ((X : ℝ) * (1 + Real.log X) ^ 3) := h4
      _ = (CE * CA) ^ 2 * (X : ℝ) ^ (2 - 5 * ϑ / 2) * (1 + Real.log X) ^ 2 * R ^ (1 / 4 : ℝ)
          * ((X : ℝ) * (1 + Real.log X) ^ 3) := rfl
      _ = (CE * CA) ^ 2 * ((X : ℝ) ^ (2 - 5 * ϑ / 2) * R ^ (1 / 4 : ℝ) * (X : ℝ)) *
            ((1 + Real.log X) ^ 2 * (1 + Real.log X) ^ 3) := by ring
      _ = (CE * CA) ^ 2 * (X : ℝ) ^ (3 - 9 * ϑ / 4) * (1 + Real.log X) ^ 5 := by
          rw [hcomb, ← pow_add]
  have hstep3 : (CE * CA) ^ 2 * (X : ℝ) ^ (3 - 9 * ϑ / 4) * (1 + Real.log X) ^ 5
      ≤ (CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5 * (X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5 := by
    have h0 : (0 : ℝ) ≤ (CE * CA) ^ 2 := by positivity
    have h1 : (X : ℝ) ^ (3 - 9 * ϑ / 4) ≤ (X : ℝ) ^ (3 - ϑ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have ha : (CE * CA) ^ 2 * (X : ℝ) ^ (3 - 9 * ϑ / 4) ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (3 - ϑ) :=
      mul_le_mul_of_nonneg_left h1 h0
    have hb : (CE * CA) ^ 2 * (X : ℝ) ^ (3 - 9 * ϑ / 4) * (1 + Real.log X) ^ 5
        ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (3 - ϑ) *
            ((1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5) :=
      mul_le_mul ha hlogb (by positivity) (by positivity)
    calc (CE * CA) ^ 2 * (X : ℝ) ^ (3 - 9 * ϑ / 4) * (1 + Real.log X) ^ 5
        ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (3 - ϑ) *
            ((1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5) := hb
      _ = (CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5 * (X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5 := by
          ring
  have hstep4 : (CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5 * (X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5
      ≤ (CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5 *
          ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * (Real.log X) ^ 5 := by
    have h0 : (0 : ℝ) ≤ (CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5 := by positivity
    have h1 : (X : ℝ) ^ (3 - ϑ) ≤ (X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ) :=
      le_add_of_nonneg_right (Real.rpow_nonneg hX0.le _)
    have h3 : (CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5 * (X : ℝ) ^ (3 - ϑ)
        ≤ (CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5 *
            ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 h0
    exact mul_le_mul h3 (le_refl _) (by positivity) (by positivity)
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))


/-- LEAF: the tail `q > R` of the singular series in the main term `N 𝔖(N)` of display 7.17
page 28, with `A_q(N; χ₀, χ₀) = μ(q)² c_q(N) / φ(q)²` from display 6.4 page 23 and the
singular series 2.9 page 6. Class MEDIUM. -/
private theorem leaf_singular_tail_S10_pre (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖(N : ℂ) * ∑ q ∈ Finset.range ⌊(X : ℝ) ^ ϑ⌋₊, Aq chi1 chi1 N (q + 1) -
          N * singular N‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  obtain ⟨K, hKpos, hK⟩ := singular_tail_cut_pre ϑ hϑ0
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨K ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5, fun X hX => ?_⟩
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hX)
  have hX0 : (0 : ℝ) < X := by linarith
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hpX : ∀ a : ℝ, (0 : ℝ) ≤ (X : ℝ) ^ a := fun a => Real.rpow_nonneg (by positivity) a
  have hlX : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
  have hlX0 : 0 < Real.log X := lt_of_lt_of_le hl2 hlX
  have hlog1 : (1 : ℝ) ≤ 1 + Real.log X := by linarith
  set M : ℕ := ⌊(X : ℝ) ^ ϑ⌋₊ with hM
  set D : ℝ := K * (X : ℝ) ^ (-(3 / 4) * ϑ) with hD
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hIcc : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  -- the `A_q` sum is the cast of the real truncation of the singular series
  have hsumEq : ∀ N : ℕ, (∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1)) =
      (((∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
        (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) : ℝ) : ℂ) := by
    intro N
    have hterm : ∀ q : ℕ, Aq chi1 chi1 (N : ℤ) (q + 1) =
        ((((ArithmeticFunction.moebius (q + 1) : ℤ) : ℝ) ^ 2 / (Nat.totient (q + 1) : ℝ) ^ 2 *
          (ramanujan (q + 1) (N : ℤ)).re : ℝ) : ℂ) := by
      intro q
      rw [Aq_chi1_chi1_pre, ramanujan_eq_re_pre]
      push_cast
      simp only [Complex.ofReal_re]
      ring
    rw [Finset.sum_congr rfl (fun q _ => hterm q), ← Complex.ofReal_sum]
    congr 1
    have step : (∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
        (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) =
        ∑ q ∈ Finset.range M, ((ArithmeticFunction.moebius (q + 1) : ℤ) : ℝ) ^ 2 /
          (Nat.totient (q + 1) : ℝ) ^ 2 * (ramanujan (q + 1) (N : ℤ)).re := by
      rw [hIcc, Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl (fun q _ => by rw [add_comm])
    rw [step]
  -- pointwise bound
  have hpoint : ∀ N ∈ Finset.Icc 1 X,
      ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
        (N : ℂ) * (singular N : ℂ)‖ ≤ (N : ℝ) * D * (N.divisors.card : ℝ) := by
    intro N hN
    have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hN).1
    have hb := hK X hX N hN1
    rw [hsumEq N]
    have hcast : ((N : ℂ) * (((∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
          (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) : ℝ) : ℂ) -
          (N : ℂ) * ((singular N : ℝ) : ℂ)) =
        (((N : ℝ) * (∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
          (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) - (N : ℝ) * singular N : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs,
      show |(N : ℝ) * (∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
          (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) - (N : ℝ) * singular N| =
        (N : ℝ) * |(∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
          (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) - singular N| from by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]]
    rw [hD]
    calc (N : ℝ) * |(∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
          (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) - singular N|
        ≤ (N : ℝ) * (K * (X : ℝ) ^ (-(3 / 4) * ϑ) * (N.divisors.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (N : ℝ) * (K * (X : ℝ) ^ (-(3 / 4) * ϑ)) * (N.divisors.card : ℝ) := by ring
  -- summation
  have hsum_le : ∑ N ∈ Finset.Icc 1 X,
      ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
        (N : ℂ) * (singular N : ℂ)‖ ^ 2 ≤
      (K ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5) *
        ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
    have hd2 : ∑ N ∈ Finset.Icc 1 X, ((N.divisors.card : ℝ)) ^ 2 ≤
        (X : ℝ) * (1 + Real.log X) ^ 3 := by
      have h := LeanLab.HeathBrown1985.sum_sq_divisors_le X
      have hH : (LeanLab.HeathBrown1985.Hn X) ≤ 1 + Real.log X :=
        LeanLab.HeathBrown1985.Hn_le X
      have hH0 : (0 : ℝ) ≤ LeanLab.HeathBrown1985.Hn X := LeanLab.HeathBrown1985.Hn_nonneg X
      refine h.trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH0 hH 3) (by positivity)
    have hstep1 : ∑ N ∈ Finset.Icc 1 X,
        ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
          (N : ℂ) * (singular N : ℂ)‖ ^ 2 ≤
        ∑ N ∈ Finset.Icc 1 X, (((X : ℝ) * D) * (N.divisors.card : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum (fun N hN => ?_)
      have h1 := hpoint N hN
      have h2 : (0 : ℝ) ≤ ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
          (N : ℂ) * (singular N : ℂ)‖ := norm_nonneg _
      have hNle : (N : ℝ) ≤ X := by exact_mod_cast (Finset.mem_Icc.mp hN).2
      have hd0 : (0 : ℝ) ≤ (N.divisors.card : ℝ) := by positivity
      have h3 : (N : ℝ) * D * (N.divisors.card : ℝ) ≤ ((X : ℝ) * D) * (N.divisors.card : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hd0
        exact mul_le_mul_of_nonneg_right hNle hD0
      calc ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
            (N : ℂ) * (singular N : ℂ)‖ ^ 2
          ≤ ((N : ℝ) * D * (N.divisors.card : ℝ)) ^ 2 := by
            exact pow_le_pow_left₀ h2 h1 2
        _ ≤ (((X : ℝ) * D) * (N.divisors.card : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h3 2
    have hstep2 : ∑ N ∈ Finset.Icc 1 X, (((X : ℝ) * D) * (N.divisors.card : ℝ)) ^ 2 =
        (X : ℝ) ^ 2 * D ^ 2 * ∑ N ∈ Finset.Icc 1 X, ((N.divisors.card : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun N _ => ?_)
      ring
    -- the powers
    have hXD : (X : ℝ) ^ 2 * D ^ 2 = K ^ 2 * (X : ℝ) ^ (2 - 3 / 2 * ϑ) := by
      rw [hD]
      have h1 : ((X : ℝ) ^ (-(3 / 4) * ϑ)) ^ 2 = (X : ℝ) ^ (2 * (-(3 / 4) * ϑ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
        congr 1
        push_cast
        ring
      have h2 : (X : ℝ) ^ 2 * (X : ℝ) ^ (2 * (-(3 / 4) * ϑ)) =
          (X : ℝ) ^ (2 - 3 / 2 * ϑ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hX0]
        congr 1
        push_cast
        ring
      calc (X : ℝ) ^ 2 * (K * (X : ℝ) ^ (-(3 / 4) * ϑ)) ^ 2
          = (X : ℝ) ^ 2 * (K ^ 2 * ((X : ℝ) ^ (-(3 / 4) * ϑ)) ^ 2) := by ring
        _ = (X : ℝ) ^ 2 * (K ^ 2 * (X : ℝ) ^ (2 * (-(3 / 4) * ϑ))) := by rw [h1]
        _ = K ^ 2 * ((X : ℝ) ^ 2 * (X : ℝ) ^ (2 * (-(3 / 4) * ϑ))) := by ring
        _ = K ^ 2 * (X : ℝ) ^ (2 - 3 / 2 * ϑ) := by rw [h2]
    have hlogb : (1 + Real.log X) ^ 3 ≤ (1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5 := by
      have h1 : 1 + Real.log X ≤ (1 + (Real.log 2)⁻¹) * Real.log X := by
        have h2 : 1 ≤ (Real.log 2)⁻¹ * Real.log X := by
          rw [← div_eq_inv_mul, le_div_iff₀ hl2]
          linarith
        nlinarith
      have h3 : (1 + Real.log X) ^ 3 ≤ (1 + Real.log X) ^ 5 := by
        have : (1 + Real.log X) ^ 5 = (1 + Real.log X) ^ 3 * (1 + Real.log X) ^ 2 := by ring
        rw [this]
        have h4 : (1 : ℝ) ≤ (1 + Real.log X) ^ 2 := by nlinarith
        exact le_mul_of_one_le_right (by positivity) h4
      calc (1 + Real.log X) ^ 3 ≤ (1 + Real.log X) ^ 5 := h3
        _ ≤ ((1 + (Real.log 2)⁻¹) * Real.log X) ^ 5 := pow_le_pow_left₀ (by linarith) h1 5
        _ = (1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5 := by rw [mul_pow]
    have hXpow : (X : ℝ) ^ (2 - 3 / 2 * ϑ) * (X : ℝ) = (X : ℝ) ^ (3 - 3 / 2 * ϑ) := by
      rw [show (3 : ℝ) - 3 / 2 * ϑ = (2 - 3 / 2 * ϑ) + 1 by ring, Real.rpow_add hX0,
        Real.rpow_one]
    have hXpow2 : (X : ℝ) ^ (3 - 3 / 2 * ϑ) ≤ (X : ℝ) ^ (3 - ϑ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hXpow0 : (0 : ℝ) ≤ (X : ℝ) ^ (3 - 3 / 2 * ϑ) := by positivity
    calc ∑ N ∈ Finset.Icc 1 X,
        ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
          (N : ℂ) * (singular N : ℂ)‖ ^ 2
        ≤ ∑ N ∈ Finset.Icc 1 X, (((X : ℝ) * D) * (N.divisors.card : ℝ)) ^ 2 := hstep1
      _ = (X : ℝ) ^ 2 * D ^ 2 * ∑ N ∈ Finset.Icc 1 X, ((N.divisors.card : ℝ)) ^ 2 := hstep2
      _ ≤ (X : ℝ) ^ 2 * D ^ 2 * ((X : ℝ) * (1 + Real.log X) ^ 3) := by
          apply mul_le_mul_of_nonneg_left hd2
          exact mul_nonneg (by positivity) (by positivity)
      _ = K ^ 2 * ((X : ℝ) ^ (2 - 3 / 2 * ϑ) * (X : ℝ)) * (1 + Real.log X) ^ 3 := by
          rw [hXD]; ring
      _ = K ^ 2 * (X : ℝ) ^ (3 - 3 / 2 * ϑ) * (1 + Real.log X) ^ 3 := by rw [hXpow]
      _ ≤ K ^ 2 * (X : ℝ) ^ (3 - ϑ) * ((1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5) := by
          have h1 : K ^ 2 * (X : ℝ) ^ (3 - 3 / 2 * ϑ) ≤ K ^ 2 * (X : ℝ) ^ (3 - ϑ) :=
            mul_le_mul_of_nonneg_left hXpow2 (by positivity)
          have h2 : (0 : ℝ) ≤ (1 + Real.log X) ^ 3 := by positivity
          have h3 : (0 : ℝ) ≤ K ^ 2 * (X : ℝ) ^ (3 - ϑ) :=
            mul_nonneg (by positivity) (hpX _)
          calc K ^ 2 * (X : ℝ) ^ (3 - 3 / 2 * ϑ) * (1 + Real.log X) ^ 3
              ≤ (K ^ 2 * (X : ℝ) ^ (3 - ϑ)) * (1 + Real.log X) ^ 3 :=
                mul_le_mul_of_nonneg_right h1 h2
            _ ≤ (K ^ 2 * (X : ℝ) ^ (3 - ϑ)) *
                  ((1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5) :=
                mul_le_mul_of_nonneg_left hlogb h3
      _ = (K ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5) * (X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5 := by ring
      _ ≤ (K ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5) *
            ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * (Real.log X) ^ 5 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_add_of_nonneg_right (hpX _)
  exact hsum_le

/-- Assembly of `leaf_pole_pole_S10` from the two pole lemmas, by
`P - N 𝔖 = (P - N Σ_q A_q) + (N Σ_q A_q - N 𝔖)`. -/
private theorem pole_pole_assembly_S10_pre (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖polePoleS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          N * singular N‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  obtain ⟨C₁, h₁⟩ := leaf_pole_integral_S10_pre ϕ G hϕ hG ϑ hϑ0 hϑ
  obtain ⟨C₂, h₂⟩ := leaf_singular_tail_S10_pre ϑ hϑ0 hϑ
  refine ⟨2 * (C₁ + C₂), fun X hX => ?_⟩
  set A : ℕ → ℂ := fun N => polePoleS10 ϕ G N ((X : ℝ) ^ ϑ)
      (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
        (N : ℂ) * ∑ q ∈ Finset.range ⌊(X : ℝ) ^ ϑ⌋₊, Aq chi1 chi1 N (q + 1) with hA
  set B : ℕ → ℂ := fun N => (N : ℂ) * ∑ q ∈ Finset.range ⌊(X : ℝ) ^ ϑ⌋₊, Aq chi1 chi1 N (q + 1) -
        (((N : ℝ) * singular N : ℝ) : ℂ) with hB
  have hAs : ∑ N ∈ Finset.Icc 1 X, ‖A N‖ ^ 2 ≤
      C₁ * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
    simpa [hA] using h₁ X hX
  have hBs : ∑ N ∈ Finset.Icc 1 X, ‖B N‖ ^ 2 ≤
      C₂ * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
    simpa [hB] using h₂ X hX
  have hkey : ∀ N : ℕ,
      polePoleS10 ϕ G N ((X : ℝ) ^ ϑ)
          (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) - N * singular N =
        A N + B N := by
    intro N
    rw [hA, hB]
    push_cast
    ring
  calc ∑ N ∈ Finset.Icc 1 X,
        ‖polePoleS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) - N * singular N‖ ^ 2
      = ∑ N ∈ Finset.Icc 1 X, ‖A N + B N‖ ^ 2 := by
        refine Finset.sum_congr rfl fun N _ => ?_
        rw [hkey N]
    _ ≤ ∑ N ∈ Finset.Icc 1 X, 2 * (‖A N‖ ^ 2 + ‖B N‖ ^ 2) := by
        refine Finset.sum_le_sum fun N _ => ?_
        nlinarith [norm_add_le (A N) (B N), norm_nonneg (A N), norm_nonneg (B N),
          norm_nonneg (A N + B N), sq_nonneg (‖A N‖ - ‖B N‖)]
    _ = 2 * (∑ N ∈ Finset.Icc 1 X, ‖A N‖ ^ 2 + ∑ N ∈ Finset.Icc 1 X, ‖B N‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * (C₁ * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 +
          C₂ * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5) := by
        nlinarith [hAs, hBs]
    _ = 2 * (C₁ + C₂) * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
        ring


private theorem norm_add4_sq_le_S10_pre (a b c d : ℂ) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    calc ‖a + b + c + d‖ ≤ ‖a + b + c‖ + ‖d‖ := norm_add_le _ _
      _ ≤ ‖a + b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_add_le _ _
  have h0 : 0 ≤ ‖a + b + c + d‖ := norm_nonneg _
  have hsq : ‖a + b + c + d‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 := by
    rw [pow_two, pow_two]; exact mul_le_mul h h h0 (by positivity)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

/-- Abstract four term mean square addition: if each of `f₁, f₂, f₃, f₄` has mean square at
most `Cᵢ B X`, so does their sum with constant `4 (C₁ + C₂ + C₃ + C₄)`. PROVED. -/
private theorem ms_add4_S10_pre (f₁ f₂ f₃ f₄ : ℕ → ℕ → ℂ) (B : ℕ → ℝ)
    (h₁ : ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∑ N ∈ Finset.Icc 1 X, ‖f₁ X N‖ ^ 2 ≤ C * B X)
    (h₂ : ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∑ N ∈ Finset.Icc 1 X, ‖f₂ X N‖ ^ 2 ≤ C * B X)
    (h₃ : ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∑ N ∈ Finset.Icc 1 X, ‖f₃ X N‖ ^ 2 ≤ C * B X)
    (h₄ : ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∑ N ∈ Finset.Icc 1 X, ‖f₄ X N‖ ^ 2 ≤ C * B X) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X, ‖f₁ X N + f₂ X N + f₃ X N + f₄ X N‖ ^ 2 ≤ C * B X := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  obtain ⟨C₃, h₃⟩ := h₃
  obtain ⟨C₄, h₄⟩ := h₄
  refine ⟨4 * (C₁ + C₂ + C₃ + C₄), fun X hX => ?_⟩
  calc ∑ N ∈ Finset.Icc 1 X, ‖f₁ X N + f₂ X N + f₃ X N + f₄ X N‖ ^ 2
      ≤ ∑ N ∈ Finset.Icc 1 X,
          4 * (‖f₁ X N‖ ^ 2 + ‖f₂ X N‖ ^ 2 + ‖f₃ X N‖ ^ 2 + ‖f₄ X N‖ ^ 2) :=
        Finset.sum_le_sum fun N _ => norm_add4_sq_le_S10_pre _ _ _ _
    _ = 4 * (∑ N ∈ Finset.Icc 1 X, ‖f₁ X N‖ ^ 2 + ∑ N ∈ Finset.Icc 1 X, ‖f₂ X N‖ ^ 2 +
          ∑ N ∈ Finset.Icc 1 X, ‖f₃ X N‖ ^ 2 + ∑ N ∈ Finset.Icc 1 X, ‖f₄ X N‖ ^ 2) := by
        rw [← Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
    _ ≤ 4 * (C₁ * B X + C₂ * B X + C₃ * B X + C₄ * B X) := by
        linarith [h₁ X hX, h₂ X hX, h₃ X hX, h₄ X hX]
    _ = 4 * (C₁ + C₂ + C₃ + C₄) * B X := by ring


/-- LEAF: the display with lines (pole–pole), (pole–zero), (zero–zero), page 28, the second use
of Lemma 7.4 on the outer sum over `n₁`, summed against `A_q` and regrouped by the definitions
7.15 of `𝓜` and 7.16 of `𝒵`. Class HARD: the outer weight
`u ↦ φ(u/N) ∫₀^∞ φ(t/N) G_T(N - u - t) t^{ρ₂ - 1} dt` is complex valued and the zero sums must
be interchanged with the sums over `q` and the characters. -/
theorem leaf_outer_lemma74_S10 (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖innerExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          polePoleS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          Mterm ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          Zterm ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  set Tf : ℕ → ℕ → ℝ := fun X q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ
    with hTf
  set B : ℕ → ℝ := fun X => ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5
    with hB
  have fix : ∀ (f : ℕ → ℕ → ℂ),
      (∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∑ N ∈ Finset.Icc 1 X, ‖f X N‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5) →
      ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∑ N ∈ Finset.Icc 1 X, ‖f X N‖ ^ 2 ≤ C * B X := by
    rintro f ⟨C, hC⟩
    exact ⟨C, fun X hX => by simp only [hB]; rw [← mul_assoc]; exact hC X hX⟩
  have hmerged : ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖(∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 * bRhat G ((X : ℝ) ^ ϑ) (Tf X) α *
            ee (-(N * α))) - N * singular N -
          Mterm ϕ G N ((X : ℝ) ^ ϑ) (Tf X) - Zterm ϕ G N ((X : ℝ) ^ ϑ) (Tf X)‖ ^ 2 ≤
        C * B X := by
    apply fix
    simpa only [hTf] using
      (merged_of_prop75_S10_pre prop75 lemma73 ϕ G hϕ hG ϑ hϑ0 hϑ)
  have hchar_rev : ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) -
          (∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 * bRhat G ((X : ℝ) ^ ϑ) (Tf X) α *
            ee (-(N * α)))‖ ^ 2 ≤ C * B X := by
    obtain ⟨C, hC⟩ := fix _ (leaf_char_expansion_S10 ϕ G hϕ hG ϑ hϑ0 hϑ)
    refine ⟨C, fun X hX => ?_⟩
    calc
      _ = ∑ N ∈ Finset.Icc 1 X,
          ‖(∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 * bRhat G ((X : ℝ) ^ ϑ) (Tf X) α *
              ee (-(N * α))) - charExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X)‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro N hN
            rw [norm_sub_rev]
      _ ≤ C * B X := by
            simpa only [hTf] using hC X hX
  have hinner_rev : ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖innerExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) -
          charExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X)‖ ^ 2 ≤ C * B X := by
    obtain ⟨C, hC⟩ := fix _ (leaf_inner_lemma74_S10 ϕ G hϕ hG ϑ hϑ0 hϑ)
    refine ⟨C, fun X hX => ?_⟩
    calc
      _ = ∑ N ∈ Finset.Icc 1 X,
          ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) -
            innerExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X)‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro N hN
            rw [norm_sub_rev]
      _ ≤ C * B X := by
            simpa only [hTf] using hC X hX
  have hpole_rev : ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖(N : ℂ) * singular N - polePoleS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X)‖ ^ 2 ≤
          C * B X := by
    obtain ⟨C, hC⟩ := fix _ (pole_pole_assembly_S10_pre ϕ G hϕ hG ϑ hϑ0 hϑ)
    refine ⟨C, fun X hX => ?_⟩
    calc
      _ = ∑ N ∈ Finset.Icc 1 X,
          ‖polePoleS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) - N * singular N‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro N hN
            rw [norm_sub_rev]
      _ ≤ C * B X := by
            simpa only [hTf] using hC X hX
  have key := ms_add4_S10_pre
    (fun X N => (∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
          bRhat G ((X : ℝ) ^ ϑ) (Tf X) α * ee (-(N * α))) - N * singular N -
        Mterm ϕ G N ((X : ℝ) ^ ϑ) (Tf X) - Zterm ϕ G N ((X : ℝ) ^ ϑ) (Tf X))
    (fun X N => charExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) -
      ∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 * bRhat G ((X : ℝ) ^ ϑ) (Tf X) α * ee (-(N * α)))
    (fun X N => innerExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) -
      charExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X))
    (fun X N => (N : ℂ) * singular N - polePoleS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X)) B
    hmerged hchar_rev hinner_rev hpole_rev
  obtain ⟨C, hC⟩ := key
  refine ⟨C, fun X hX => ?_⟩
  calc
    _ = ∑ N ∈ Finset.Icc 1 X,
        ‖((∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
            bRhat G ((X : ℝ) ^ ϑ) (Tf X) α * ee (-(N * α))) - N * singular N -
          Mterm ϕ G N ((X : ℝ) ^ ϑ) (Tf X) - Zterm ϕ G N ((X : ℝ) ^ ϑ) (Tf X)) +
          (charExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) -
            ∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 * bRhat G ((X : ℝ) ^ ϑ) (Tf X) α *
              ee (-(N * α))) +
          (innerExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) -
            charExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X)) +
          ((N : ℂ) * singular N - polePoleS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X))‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro N hN
      congr 2
      push_cast
      ring
    _ ≤ C * B X := hC X hX
    _ = C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
      simp only [hB]
      ring


/-! ## Private helpers: Ramanujan sums as divisor sums, and totient bounds -/

private lemma ee_add' (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma ee_nat_mul (k : ℕ) (x : ℝ) : ee ((k : ℝ) * x) = (ee x) ^ k := by
  induction k with
  | zero => simp [ee]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ee_add', ih, pow_succ]

private lemma two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
  have h1 : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  exact mul_ne_zero h1 Complex.I_ne_zero

private lemma ee_one : ee (1 : ℝ) = 1 := by unfold ee; norm_num

private lemma ee_int_mul (k : ℤ) (x : ℝ) : ee ((k : ℝ) * x) = (ee x) ^ k := by
  unfold ee
  have harg : (2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) * x : ℝ) : ℂ))
      = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) := by push_cast; ring
  rw [harg, Complex.exp_int_mul]

private lemma ee_int_cast (k : ℤ) : ee ((k : ℝ)) = 1 := by
  have h := ee_int_mul k 1
  rw [mul_one] at h
  rw [h, ee_one, one_zpow]

private lemma ee_eq_one_iff {x : ℝ} : ee x = 1 ↔ ∃ k : ℤ, x = (k : ℝ) := by
  constructor
  · intro h
    have h' : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = 1 := h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h'
    refine ⟨n, ?_⟩
    have hx : (2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ)
        = (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℝ) : ℂ) := by rw [hn]; push_cast; ring
    exact Complex.ofReal_injective (mul_left_cancel₀ two_pi_I_ne_zero hx)
  · rintro ⟨k, rfl⟩
    exact ee_int_cast k

/-- The orthogonality relation `Σ_{b<m} e(bN/m) = m` if `m ∣ N`, else `0`. -/
private lemma sum_ee_orth {m : ℕ} (hm : 0 < m) (N : ℤ) :
    ∑ b ∈ Finset.range m, ee (((b : ℝ) * (N : ℝ)) / m) =
      if (m : ℤ) ∣ N then (m : ℝ) else 0 := by
  have hmR : ((m : ℝ)) ≠ 0 := by positivity
  set c : ℂ := ee ((N : ℝ) / m) with hc
  have hterm : ∀ b ∈ Finset.range m, ee (((b : ℝ) * (N : ℝ)) / m) = c ^ b := by
    intro b _
    have harg : ((b : ℝ) * (N : ℝ)) / m = (b : ℝ) * ((N : ℝ) / m) := by field_simp
    rw [harg, ee_nat_mul]
  rw [Finset.sum_congr rfl hterm]
  have hcm : c ^ m = 1 := by
    have h1 : c ^ m = ee ((m : ℝ) * ((N : ℝ) / m)) := by
      rw [hc]; exact (ee_nat_mul m ((N : ℝ) / m)).symm
    rw [h1, mul_div_cancel₀ (N : ℝ) hmR, ee_int_cast]
  have hiff : c = 1 ↔ (m : ℤ) ∣ N := by
    rw [hc, ee_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      have h2 : (N : ℝ) = (k : ℝ) * (m : ℝ) := by
        rw [div_eq_iff hmR] at hk
        linarith [hk]
      have h3 : N = k * (m : ℤ) := by exact_mod_cast h2
      exact ⟨k, by rw [h3]; ring⟩
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      push_cast
      field_simp
  by_cases h1 : c = 1
  · rw [ite_eq_left (hiff.mp h1)]
    simp [h1]
  · rw [ite_eq_right (fun h => h1 (hiff.mpr h))]
    rw [geom_sum_eq h1 m, hcm]
    simp

private lemma sum_moebius_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, (moebius d : ℤ) = if n = 1 then 1 else 0 := by
  have h := ArithmeticFunction.coe_mul_zeta_apply (f := moebius) (x := n)
  rw [moebius_mul_coe_zeta] at h
  rw [← h]
  exact ArithmeticFunction.one_apply

private lemma divisors_filter_dvd_eq_gcd {q a : ℕ} (hq : q ≠ 0) :
    q.divisors.filter (fun d => d ∣ a) = (a.gcd q).divisors := by
  have hg : a.gcd q ∣ q := Nat.gcd_dvd_right a q
  have hg0 : a.gcd q ≠ 0 := by
    rcases Nat.eq_zero_or_pos (a.gcd q) with h | h
    · rw [h] at hg; exact absurd (Nat.eq_zero_of_zero_dvd hg) hq
    · exact h.ne'
  rw [← Nat.divisors_filter_dvd_of_dvd hq hg]
  refine Finset.filter_congr (fun d hd => ?_)
  simp only [Nat.mem_divisors] at hd
  exact ⟨fun h => Nat.dvd_gcd h hd.1, fun h => Nat.dvd_trans h (Nat.gcd_dvd_left a q)⟩

private lemma indicator_coprime {q : ℕ} (hq : q ≠ 0) (a : ℕ) :
    (if a.gcd q = 1 then (1:ℂ) else 0)
      = ∑ d ∈ q.divisors, (if d ∣ a then (moebius d : ℂ) else 0) := by
  rw [← Finset.sum_filter, divisors_filter_dvd_eq_gcd hq]
  have h := congrArg (fun z : ℤ => (z : ℂ)) (sum_moebius_divisors (a.gcd q))
  push_cast at h
  exact h.symm

private lemma sum_range_filter_dvd {q d : ℕ} (hd : 0 < d) (hdq : d ∣ q) (g : ℕ → ℂ) :
    ∑ a ∈ (Finset.range q).filter (fun a => d ∣ a), g a
      = ∑ b ∈ Finset.range (q / d), g (d * b) := by
  have hdq' : d * (q / d) = q := Nat.mul_div_cancel' hdq
  have hset : (Finset.range q).filter (fun a => d ∣ a)
      = (Finset.range (q / d)).image (fun b => d * b) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨haq, b, rfl⟩
      refine ⟨b, ?_, rfl⟩
      rw [← hdq'] at haq
      exact Nat.lt_of_mul_lt_mul_left haq
    · rintro ⟨b, hb, rfl⟩
      refine ⟨?_, ⟨b, rfl⟩⟩
      rw [← hdq']
      exact Nat.mul_lt_mul_of_pos_left hb hd
  rw [hset, Finset.sum_image]
  intro x _ y _ hxy
  exact Nat.eq_of_mul_eq_mul_left hd hxy

/-- The Ramanujan sum as a divisor sum: `c_q(N) = Σ_{d ∣ q, (q/d) ∣ N} μ(d)·(q/d)`. -/
private lemma ramanujan_eq_complex (q : ℕ) (N : ℤ) :
    ramanujan q N = ∑ d ∈ q.divisors,
      (moebius d : ℂ) * (if ((q / d : ℕ) : ℤ) ∣ N then ((q / d : ℕ) : ℂ) else 0) := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    simp [ramanujan]
  have hq0 : q ≠ 0 := hq.ne'
  have hfilter : (Finset.range q).filter (fun a => Nat.Coprime a q)
      = (Finset.range q).filter (fun a => a.gcd q = 1) :=
    Finset.filter_congr (fun a _ => Nat.coprime_iff_gcd_eq_one)
  rw [ramanujan, hfilter, Finset.sum_filter]
  have hstep1 : ∑ a ∈ Finset.range q, (if a.gcd q = 1 then ee (((a : ℝ) * (N : ℝ)) / q) else 0)
      = ∑ a ∈ Finset.range q,
          (∑ d ∈ q.divisors, (if d ∣ a then (moebius d : ℂ) else 0))
            * ee (((a : ℝ) * (N : ℝ)) / q) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have h1 : (if a.gcd q = 1 then (1:ℂ) else 0) * ee (((a : ℝ) * (N : ℝ)) / q)
        = (if a.gcd q = 1 then ee (((a : ℝ) * (N : ℝ)) / q) else 0) := by
      by_cases h : a.gcd q = 1 <;> simp [h]
    rw [← h1, indicator_coprime hq0 a]
  rw [hstep1]
  have hstep2 : ∀ a ∈ Finset.range q,
      (∑ d ∈ q.divisors, (if d ∣ a then (moebius d : ℂ) else 0))
        * ee (((a : ℝ) * (N : ℝ)) / q)
      = ∑ d ∈ q.divisors,
          (if d ∣ a then (moebius d : ℂ) else 0) * ee (((a : ℝ) * (N : ℝ)) / q) := by
    intro a _
    rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl hstep2, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hdvd : d ∣ q := (Nat.mem_divisors.mp hd).1
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd hq
  have hm0 : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hdvd) hd0
  have hfac : ∑ a ∈ Finset.range q,
        (if d ∣ a then (moebius d : ℂ) else 0) * ee (((a : ℝ) * (N : ℝ)) / q)
      = ∑ a ∈ Finset.range q,
          (if d ∣ a then (moebius d : ℂ) * ee (((a : ℝ) * (N : ℝ)) / q) else 0) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : d ∣ a <;> simp [h]
  rw [hfac, ← Finset.sum_filter, sum_range_filter_dvd hd0 hdvd, ← Finset.mul_sum]
  congr 1
  have hqd : d * (q / d) = q := Nat.mul_div_cancel' hdvd
  have hqd0 : ((q / d : ℕ) : ℝ) ≠ 0 := by positivity
  have harg : ∀ b : ℕ, ee (((d * b : ℕ) : ℝ) * (N : ℝ) / q)
      = ee (((b : ℝ) * (N : ℝ)) / (((q / d : ℕ)) : ℝ)) := by
    intro b
    congr 1
    rw [Nat.cast_div hdvd (by positivity : ((d : ℕ) : ℝ) ≠ 0), ← hqd]
    push_cast
    have hdR : ((d : ℕ) : ℝ) ≠ 0 := by positivity
    have hmR : ((q / d : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl (fun b _ => harg b), sum_ee_orth hm0 N]
  have hcd : ((q : ℤ) / (d : ℤ)) = (((q / d : ℕ)) : ℤ) := (Int.natCast_div q d).symm
  by_cases h : (((q / d : ℕ)) : ℤ) ∣ N
  · rw [ite_eq_left h, ite_eq_left h]
    norm_num
  · rw [ite_eq_right h, ite_eq_right h]
    norm_num

/-- The Ramanujan sum, with the real divisor sum written out. -/
private lemma ramanujan_eq_real (N q : ℕ) :
    ramanujan q (N : ℤ) = ∑ d ∈ q.divisors,
      ((((moebius d : ℤ)) : ℝ) : ℂ) *
        ((if (q / d : ℕ) ∣ N then ((((q / d : ℕ)) : ℝ) : ℂ) else 0)) := by
  rw [ramanujan_eq_complex]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  have hiff : ((((q / d : ℕ)) : ℤ) ∣ ((N : ℕ) : ℤ)) ↔ (q / d : ℕ) ∣ N := Int.natCast_dvd_natCast
  have hmc : (moebius d : ℂ) = ((((moebius d : ℤ)) : ℝ) : ℂ) := by push_cast; ring
  have hif : (if ((((q / d : ℕ)) : ℤ) ∣ ((N : ℕ) : ℤ)) then (((q / d : ℕ)) : ℂ) else 0)
      = ((if (q / d : ℕ) ∣ N then ((((q / d : ℕ)) : ℝ) : ℂ) else 0)) := by
    by_cases hd : (q / d : ℕ) ∣ N
    · rw [ite_eq_left (hiff.mpr hd), ite_eq_left hd]
      norm_num
    · rw [ite_eq_right (fun hh => hd (hiff.mp hh)), ite_eq_right hd]
  rw [hmc, hif]

private lemma cN_eq (N q : ℕ) :
    (ramanujan q (N : ℤ)).re = ∑ d ∈ q.divisors,
      ((moebius d : ℤ) : ℝ) * (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0) := by
  rw [ramanujan_eq_real, Complex.re_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  by_cases hd : (q / d : ℕ) ∣ N
  · rw [ite_eq_left hd, ite_eq_left hd, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [ite_eq_right hd, ite_eq_right hd]
    simp

/-! ### New in this pass: the tail bound -/

/-- `|c_q(N)| ≤ Σ_{e ∣ N, e ∣ q} e`. -/
private lemma cN_abs_le_dvd (N q : ℕ) (hN : 1 ≤ N) :
    |(ramanujan q (N : ℤ)).re| ≤ ∑ e ∈ N.divisors, (if e ∣ q then (e : ℝ) else 0) := by
  rw [cN_eq]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hmu1 : ∀ d : ℕ, |((moebius d : ℤ) : ℝ)| ≤ 1 := by
    intro d
    have h := abs_moebius_le_one (n := d)
    rw [abs_le] at h ⊢
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  have hstep1 : ∑ d ∈ q.divisors,
      |((moebius d : ℤ) : ℝ) * (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0)|
      ≤ ∑ d ∈ q.divisors, (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0) := by
    apply Finset.sum_le_sum
    intro d _
    rw [abs_mul]
    have hmu := hmu1 d
    have hnn : (0 : ℝ) ≤ (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0) := by
      split_ifs <;> positivity
    calc |((moebius d : ℤ) : ℝ)| * |(if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0)|
        ≤ 1 * |(if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0)| :=
          mul_le_mul_of_nonneg_right hmu (abs_nonneg _)
      _ = |(if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0)| := one_mul _
      _ = (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0) := abs_of_nonneg hnn
  refine le_trans hstep1 ?_
  have himg : (q.divisors.filter (fun d => (q / d : ℕ) ∣ N)).image (fun d => q / d) ⊆
      N.divisors.filter (fun e => e ∣ q) := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    have hdN : (q / d : ℕ) ∣ N := (Finset.mem_filter.mp hd).2
    have hdq : d ∣ q := (Nat.mem_divisors.mp (Finset.mem_of_mem_filter d hd)).1
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdN, by omega⟩, Nat.div_dvd_of_dvd hdq⟩
  have hinj : Set.InjOn (fun d => q / d) ↑(q.divisors.filter (fun d => (q / d : ℕ) ∣ N)) := by
    intro d hd d' hd' heq
    have hd1 : d ∈ q.divisors := Finset.mem_of_mem_filter d hd
    have hd1' : d' ∈ q.divisors := Finset.mem_of_mem_filter d' hd'
    obtain ⟨hdq, hq0⟩ := Nat.mem_divisors.mp hd1
    obtain ⟨hdq', -⟩ := Nat.mem_divisors.mp hd1'
    have h1 : q / (q / d) = d := Nat.div_div_self hdq hq0
    have h2 : q / (q / d') = d' := Nat.div_div_self hdq' hq0
    have heq' : q / d = q / d' := heq
    rw [heq'] at h1
    rw [h1] at h2
    exact h2
  calc ∑ d ∈ q.divisors, (if (q / d : ℕ) ∣ N then ((q / d : ℕ) : ℝ) else 0)
      = ∑ d ∈ q.divisors.filter (fun d => (q / d : ℕ) ∣ N), ((q / d : ℕ) : ℝ) :=
        (Finset.sum_filter _ _).symm
    _ = ∑ e ∈ (q.divisors.filter (fun d => (q / d : ℕ) ∣ N)).image (fun d => q / d), (e : ℝ) :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ e ∈ N.divisors.filter (fun e => e ∣ q), (e : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun e _ _ => by positivity)
    _ = ∑ e ∈ N.divisors, (if e ∣ q then (e : ℝ) else 0) := Finset.sum_filter _ _

/-- `n ≤ φ(n) d(n)`, since `n / φ(n) = Π_{p ∣ n} p/(p-1) ≤ 2 ^ ω(n) ≤ d(n)`. -/
private lemma le_totient_mul_card_divisors (n : ℕ) :
    n ≤ Nat.totient n * n.divisors.card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hid := Nat.totient_mul_prod_primeFactors n
  have h2 : ∏ p ∈ n.primeFactors, p ≤
      2 ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun p hp => ?_)
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have h3 : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
    rw [Nat.card_divisors hn.ne', ← Finset.prod_const]
    refine Finset.prod_le_prod (fun p hp => ?_)
    have hp' : p ∈ n.factorization.support := by rwa [Nat.support_factorization]
    have : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp'
    omega
  have hQ : 0 < ∏ p ∈ n.primeFactors, (p - 1) := by
    refine Finset.prod_pos fun p hp => ?_
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hmain : n * ∏ p ∈ n.primeFactors, (p - 1) ≤
      (Nat.totient n * n.divisors.card) * ∏ p ∈ n.primeFactors, (p - 1) := by
    calc n * ∏ p ∈ n.primeFactors, (p - 1)
        = Nat.totient n * ∏ p ∈ n.primeFactors, p := hid.symm
      _ ≤ Nat.totient n * (2 ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ h2
      _ ≤ Nat.totient n * (n.divisors.card * ∏ p ∈ n.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
      _ = (Nat.totient n * n.divisors.card) * ∏ p ∈ n.primeFactors, (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmain hQ


/-- `n ^ a / φ(n)² ≤ K n ^ (a - 2 + 2t)`, from the elementary `n / φ(n) ≤ e (1 + ω(n))`,
`ω(n) log 2 ≤ log n` and `log n ≤ n ^ t / t`. -/
private lemma totient_rpow_bound {t : ℝ} (ht : 0 < t) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ a : ℝ,
      (n : ℝ) ^ a / (Nat.totient n : ℝ) ^ 2 ≤ K * (n : ℝ) ^ (a - 2 + 2 * t) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  refine ⟨(Real.exp 1 * ((Real.log 2)⁻¹ * (1 + t⁻¹))) ^ 2, by positivity, ?_⟩
  set K : ℝ := (Real.exp 1 * ((Real.log 2)⁻¹ * (1 + t⁻¹))) ^ 2 with hK
  intro n hn a
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnR : (0 : ℝ) < n := by linarith
  have hφ : (0 : ℝ) < (Nat.totient n : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hω : (n.primeFactors.card : ℝ) ≤ Real.log n / Real.log 2 := by
    rw [le_div_iff₀ hl2]
    exact LeanLab.HeathBrown1985.card_primeFactors_mul_log_two_le n hn
  have hlog : Real.log n ≤ (n : ℝ) ^ t / t := Real.log_le_rpow_div hnR.le ht
  have hnt1 : (1 : ℝ) ≤ (n : ℝ) ^ t := Real.one_le_rpow hn1 ht.le
  have hinv : (1 : ℝ) ≤ (Real.log 2)⁻¹ := by
    rw [← one_div, one_le_div hl2]
    exact hl2le
  have hratio : (n : ℝ) / (Nat.totient n : ℝ) ≤
      Real.exp 1 * ((Real.log 2)⁻¹ * (1 + t⁻¹)) * (n : ℝ) ^ t := by
    have h1 := LeanLab.HeathBrown1985.div_totient_le n hn
    have h2 : 1 + (n.primeFactors.card : ℝ) ≤ (Real.log 2)⁻¹ * (1 + Real.log n) := by
      have h3 : Real.log n / Real.log 2 = (Real.log 2)⁻¹ * Real.log n := div_eq_inv_mul ..
      rw [h3] at hω
      nlinarith [hinv, hω]
    have h4 : 1 + Real.log n ≤ (1 + t⁻¹) * (n : ℝ) ^ t := by
      have h5 : Real.log n ≤ t⁻¹ * (n : ℝ) ^ t := by
        rw [← div_eq_inv_mul]; exact hlog
      nlinarith [hnt1, h5]
    calc (n : ℝ) / (Nat.totient n : ℝ) ≤ Real.exp 1 * (1 + (n.primeFactors.card : ℝ)) := h1
      _ ≤ Real.exp 1 * ((Real.log 2)⁻¹ * (1 + Real.log n)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
      _ ≤ Real.exp 1 * ((Real.log 2)⁻¹ * ((1 + t⁻¹) * (n : ℝ) ^ t)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
          exact mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hl2.le)
      _ = Real.exp 1 * ((Real.log 2)⁻¹ * (1 + t⁻¹)) * (n : ℝ) ^ t := by ring
  have hsq : ((n : ℝ) / (Nat.totient n : ℝ)) ^ 2 ≤ K * (n : ℝ) ^ (2 * t) := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (n : ℝ) / (Nat.totient n : ℝ)) hratio 2
    rw [mul_pow] at h
    have e : ((n : ℝ) ^ t) ^ 2 = (n : ℝ) ^ (2 * t) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
      congr 1
      push_cast
      ring
    rwa [e] at h
  have hφsq : (0 : ℝ) < (Nat.totient n : ℝ) ^ 2 := by positivity
  have hsq' : (n : ℝ) ^ 2 ≤ K * (n : ℝ) ^ (2 * t) * (Nat.totient n : ℝ) ^ 2 := by
    rw [div_pow] at hsq
    exact (div_le_iff₀ hφsq).mp hsq
  rw [div_le_iff₀ hφsq]
  calc (n : ℝ) ^ a = (n : ℝ) ^ (a - 2) * (n : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hnR]
        congr 1
        ring
    _ ≤ (n : ℝ) ^ (a - 2) * (K * (n : ℝ) ^ (2 * t) * (Nat.totient n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq' (Real.rpow_pos_of_pos hnR _).le
    _ = K * (n : ℝ) ^ (a - 2 + 2 * t) * (Nat.totient n : ℝ) ^ 2 := by
        rw [Real.rpow_add hnR]
        ring

/-- Summing `if IsUnit` over `ZMod Q` is summing over the coprime residues below `Q`. -/
private lemma zmod_sum_ite_isUnit (Q : ℕ) [NeZero Q] (f : ℕ → ℂ) :
    (∑ a : ZMod Q, if IsUnit a then f a.val else 0)
      = ∑ a ∈ (Finset.range Q).filter (fun a => Nat.Coprime a Q), f a := by
  have hA : Finset.univ.image (fun u : (ZMod Q)ˣ => (u : ZMod Q))
      = Finset.univ.filter (fun a : ZMod Q => IsUnit a) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ u.isUnit, fun ha => ⟨ha.unit, ha.unit_spec⟩⟩
  have hB : Finset.univ.image (fun u : (ZMod Q)ˣ => ((u : ZMod Q)).val)
      = (Finset.range Q).filter (fun a => Nat.Coprime a Q) := by
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime u⟩,
      fun ⟨hbQ, hbc⟩ => ⟨ZMod.unitOfCoprime b hbc,
        by rw [ZMod.coe_unitOfCoprime, ZMod.val_cast_of_lt hbQ]⟩⟩
  rw [← Finset.sum_filter, ← hA, ← hB]
  rw [Finset.sum_image (g := fun u : (ZMod Q)ˣ => ((u : ZMod Q)).val) (f := fun b : ℕ => f b)
      (fun x _ y _ h => Units.ext (ZMod.val_injective Q h))]
  rw [Finset.sum_image (g := fun u : (ZMod Q)ˣ => (u : ZMod Q)) (f := fun a : ZMod Q => f a.val)
      (fun x _ y _ h => Units.ext h)]

/-- `c_Q(1) = μ(Q)`: the twisted Ramanujan sum at `N = 1` is the Möbius function. -/
private lemma ramanujan_one_eq_moebius (Q : ℕ) (hQ : 0 < Q) :
    (∑ a ∈ (Finset.range Q).filter (fun a => Nat.Coprime a Q), ee ((a : ℝ) / Q))
      = (moebius Q : ℂ) := by
  have h := ramanujan_eq_complex Q (1 : ℤ)
  have hL : ramanujan Q (1 : ℤ)
      = ∑ a ∈ (Finset.range Q).filter (fun a => Nat.Coprime a Q), ee ((a : ℝ) / Q) := by
    rw [ramanujan]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    norm_num
  rw [hL] at h
  have hdiv : (∑ d ∈ Q.divisors, (moebius d : ℂ) *
      (if (((Q / d : ℕ) : ℤ) ∣ (1 : ℤ)) then (((Q / d : ℕ)) : ℂ) else 0))
      = (moebius Q : ℂ) := by
    refine (Finset.sum_eq_single Q ?_ ?_).trans ?_
    · intro d hd hdne
      have hdvd : d ∣ Q := (Nat.mem_divisors.mp hd).1
      have h1 : (Q / d : ℕ) ≠ 1 := by
        intro h1
        exact hdne (by rw [← Nat.mul_div_cancel' hdvd, h1, mul_one])
      have hnd : ¬ ((Q / d : ℕ) : ℤ) ∣ (1 : ℤ) := by
        intro hh
        exact h1 (Nat.dvd_one.mp (by exact_mod_cast hh))
      rw [if_neg hnd, mul_zero]
    · intro hmem
      exact absurd (Nat.mem_divisors.mpr ⟨dvd_refl Q, hQ.ne'⟩) hmem
    · rw [Nat.div_self hQ]
      simp
  rw [hdiv] at h
  exact h

/-- The Gauss sum of the trivial character is `μ(Q)`. -/
private lemma tauConj_one (Q : ℕ) [NeZero Q] :
    tauConj (1 : DirichletCharacter ℂ Q) = (moebius Q : ℂ) := by
  have hQ : 0 < Q := NeZero.pos Q
  have hpt : ∀ a : ZMod Q,
      starRingEnd ℂ ((1 : DirichletCharacter ℂ Q) a) * ee ((a.val : ℝ) / Q)
        = (if IsUnit a then ee ((a.val : ℝ) / Q) else 0) := by
    intro a
    by_cases ha : IsUnit a
    · rw [if_pos ha, MulChar.one_apply ha, map_one, one_mul]
    · rw [if_neg ha]
      have hz : ((1 : DirichletCharacter ℂ Q) a) = 0 := MulChar.map_nonunit _ ha
      rw [hz]
      simp
  rw [tauConj, Finset.sum_congr rfl (fun a _ => hpt a),
    zmod_sum_ite_isUnit (Q := Q) (f := fun n => ee ((n : ℝ) / Q))]
  exact ramanujan_one_eq_moebius Q hQ

/-- The twisted Ramanujan sum of the trivial character is `c_Q(N)`. -/
private lemma cChi_one (Q : ℕ) [NeZero Q] (N : ℤ) :
    cChi (1 : DirichletCharacter ℂ Q) N = ramanujan Q N := by
  have hpt : ∀ a : ZMod Q,
      (1 : DirichletCharacter ℂ Q) a * ee ((a.val : ℝ) * N / Q)
        = (if IsUnit a then ee ((a.val : ℝ) * N / Q) else 0) := by
    intro a
    by_cases ha : IsUnit a
    · rw [if_pos ha, MulChar.one_apply ha, one_mul]
    · rw [if_neg ha, MulChar.map_nonunit _ ha, zero_mul]
  rw [cChi, ramanujan, Finset.sum_congr rfl (fun a _ => hpt a),
    zmod_sum_ite_isUnit (Q := Q) (f := fun n => ee ((n : ℝ) * N / Q))]

/-- The modulus-`Q` term at the pair of trivial characters is `μ(Q)^2 c_Q(N) / φ(Q)^2`. -/
private lemma Aq_chi1_chi1 (N : ℤ) (Q : ℕ) [NeZero Q] :
    Aq chi1 chi1 N Q = (moebius Q : ℂ) ^ 2 * ramanujan Q N / (Nat.totient Q : ℂ) ^ 2 := by
  rw [Aq]
  split_ifs with h
  · simp only [chi1, DirichletCharacter.changeLevel_one, one_mul]
    rw [tauConj_one, cChi_one]
    ring
  · exact absurd ⟨one_dvd Q, one_dvd Q⟩ h

/-- The Ramanujan sum is real. -/
private lemma ramanujan_im_zero (N q : ℕ) : (ramanujan q (N : ℤ)).im = 0 := by
  rw [ramanujan_eq_real, Complex.im_sum]
  refine Finset.sum_eq_zero (fun d _ => ?_)
  by_cases h : (q / d : ℕ) ∣ N
  · rw [if_pos h, ← Complex.ofReal_mul, Complex.ofReal_im]
  · rw [if_neg h]
    simp

/-- Hence it is the image of its real part. -/
private lemma ramanujan_eq_re (N q : ℕ) :
    ramanujan q (N : ℤ) = ((ramanujan q (N : ℤ)).re : ℂ) := by
  refine Complex.ext ?_ ?_
  · simp
  · simp [ramanujan_im_zero]


/-! ## Private helpers: the two leaves -/

/-- The tail of the singular series beyond `⌊X ^ ϑ⌋`: `≤ K X ^ (-(3/4) ϑ) d(N)`, uniformly in
`X ≥ 2`, `1 ≤ N`.  From `|c_q(N)| ≤ Σ_{e ∣ (q, N)} e`, the Rankin factor `(q/R) ^ (3/4)` on
`q > R`, `φ(em) ≥ φ(e) φ(m)` and `n / φ(n) ≤ K n ^ (1/16)`. -/
private lemma singular_tail_cut (ϑ : ℝ) (hϑ0 : 0 < ϑ) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 2 ≤ X → ∀ N : ℕ, 1 ≤ N →
      |∑ k ∈ Finset.Icc 1 ⌊(X : ℝ) ^ ϑ⌋₊,
          ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 / (Nat.totient k : ℝ) ^ 2 *
            (ramanujan k (N : ℤ)).re - singular N| ≤
        K * (X : ℝ) ^ (-(3 / 4) * ϑ) * (N.divisors.card : ℝ) := by
  obtain ⟨K1, hK1pos, hK1⟩ := totient_rpow_bound (t := 1 / 16) (by norm_num)
  set G : ℕ → ℝ := fun k => (k : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient k : ℝ) ^ 2 with hG
  have hG0 : ∀ k, 0 ≤ G k := fun k => by rw [hG]; positivity
  have hGsum : Summable G := by
    have hbase : Summable (fun m : ℕ => 1 / (m : ℝ) ^ (9 / 8 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    refine Summable.of_nonneg_of_le hG0 (fun m => ?_) (hbase.mul_left K1)
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      simp [hG]
    · have hKm := hK1 m h (3 / 4)
      rw [show G m = (m : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient m : ℝ) ^ 2 from rfl]
      calc (m : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient m : ℝ) ^ 2
          ≤ K1 * (m : ℝ) ^ ((3 : ℝ) / 4 - 2 + 2 * (1 / 16)) := hKm
        _ = K1 * (1 / (m : ℝ) ^ (9 / 8 : ℝ)) := by
            rw [show ((3 : ℝ) / 4 - 2 + 2 * (1 / 16)) = -(9 / 8) by norm_num,
              Real.rpow_neg (Nat.cast_nonneg m), one_div]
  set S : ℝ := ∑' m : ℕ, G m with hS
  have hS1 : 1 ≤ S := by
    have h := hGsum.sum_le_tsum (Finset.range 2) (fun m _ => hG0 m)
    have e : ∑ m ∈ Finset.range 2, G m = 1 := by
      simp [Finset.sum_range_succ, hG]
    rw [hS, ← e]
    exact h
  refine ⟨S * K1 * (K1 + 1) + 1, by positivity, ?_⟩
  intro X hX N hN
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hX)
  have hX0 : (0 : ℝ) < X := by linarith
  set R : ℝ := (X : ℝ) ^ ϑ with hR
  have hR0 : 0 < R := Real.rpow_pos_of_pos hX0 ϑ
  set M : ℕ := ⌊R⌋₊ with hM
  have hRlt : ∀ k : ℕ, M < k → R < (k : ℝ) := by
    intro k hk
    have h1 : ((M : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
      have h2 : M + 1 ≤ k := hk
      exact_mod_cast h2
    have h3 : R < (M : ℝ) + 1 := by
      have := Nat.lt_floor_add_one R
      simpa [hM, Nat.cast_add, Nat.cast_one] using this
    linarith
  set f : ℕ → ℝ := fun k => ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
      (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re with hf
  set g : ℕ → ℝ := fun k => if k ≤ M then f k else 0 with hgg
  set hh : ℕ → ℝ := fun k => if k ≤ M then 0 else f k with hhh
  have hgs : Summable g := by
    apply summable_of_ne_finset_zero (s := Finset.range (M + 1))
    intro k hk
    have hk' : ¬ k ≤ M := by rw [Finset.mem_range] at hk; omega
    simp only [hgg, ite_eq_right hk']
  have hgt : ∑' k, g k = ∑ k ∈ Finset.Icc 1 M, f k := by
    rw [tsum_eq_sum (s := Finset.range (M + 1))]
    · have hset : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp)]
      have hg0 : g 0 = 0 := by simp [hgg, hf]
      rw [hg0, zero_add]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' : k ≤ M := (Finset.mem_Icc.mp hk).2
      simp only [hgg, ite_eq_left hk']
    · intro k hk
      have hk' : ¬ k ≤ M := by rw [Finset.mem_range] at hk; omega
      simp only [hgg, ite_eq_right hk']
  -- pointwise majorant
  have hpt : ∀ k : ℕ, |hh k| ≤
      R ^ (-(3 / 4) : ℝ) * (G k * ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) := by
    intro k
    have hscr : (0 : ℝ) ≤ ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0) :=
      Finset.sum_nonneg (fun e _ => by split_ifs <;> positivity)
    by_cases hk : k ≤ M
    · simp only [hhh, ite_eq_left hk, abs_zero]
      exact mul_nonneg (Real.rpow_nonneg hR0.le _) (mul_nonneg (hG0 k) hscr)
    · simp only [hhh, ite_eq_right hk]
      have hkM : M < k := by omega
      have hk1 : 1 ≤ k := by omega
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hφ : (0 : ℝ) < (Nat.totient k : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk1
      have hφ2 : (0 : ℝ) < (Nat.totient k : ℝ) ^ 2 := by positivity
      have hmu : ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 ≤ 1 := by
        refine (sq_le_one_iff_abs_le_one _).mpr ?_
        have h := abs_moebius_le_one (n := k)
        rw [abs_le] at h
        rw [abs_le]
        constructor
        · exact_mod_cast h.1
        · exact_mod_cast h.2
      have hc := cN_abs_le_dvd N k hN
      have hfabs : |f k| ≤
          (∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) / (Nat.totient k : ℝ) ^ 2 := by
        have e1 : |f k| = ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 *
            |(ramanujan k (N : ℤ)).re| / (Nat.totient k : ℝ) ^ 2 := by
          rw [hf, abs_mul, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hφ2.le]
          ring
        rw [e1]
        calc ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 * |(ramanujan k (N : ℤ)).re| /
              (Nat.totient k : ℝ) ^ 2
            ≤ 1 * (∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) /
              (Nat.totient k : ℝ) ^ 2 := by
              apply div_le_div_of_nonneg_right _ hφ2.le
              exact mul_le_mul hmu hc (abs_nonneg _) (by norm_num)
          _ = (∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) /
              (Nat.totient k : ℝ) ^ 2 := by rw [one_mul]
      have hkey : 1 ≤ R ^ (-(3 / 4) : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [Real.rpow_neg hR0.le, inv_mul_eq_div, one_le_div (by positivity)]
        exact Real.rpow_le_rpow hR0.le (le_of_lt (hRlt k hkM)) (by norm_num)
      calc |f k| ≤ (∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) /
            (Nat.totient k : ℝ) ^ 2 := hfabs
        _ = 1 * ((∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) /
            (Nat.totient k : ℝ) ^ 2) := (one_mul _).symm
        _ ≤ (R ^ (-(3 / 4) : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 4)) *
            ((∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) /
            (Nat.totient k : ℝ) ^ 2) := by
              apply mul_le_mul_of_nonneg_right hkey
              positivity
        _ = R ^ (-(3 / 4) : ℝ) * (G k *
            ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) := by
              rw [show G k = (k : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient k : ℝ) ^ 2 from rfl]
              field_simp
              try ring
  -- per-divisor sums
  have hdiv : ∀ e ∈ N.divisors, ∀ M₀ : ℕ,
      ∑ k ∈ (Finset.range M₀).filter (fun k => e ∣ k), G k ≤
        (e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2 * S := by
    intro e he M₀
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    have heR : (0 : ℝ) < e := by exact_mod_cast he1
    have hφe : (0 : ℝ) < (Nat.totient e : ℝ) := by exact_mod_cast Nat.totient_pos.mpr he1
    have hGe : ∀ m : ℕ, G (e * m) ≤
        ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) * G m := by
      intro m
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        simp [hG]
      · have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hφm : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
        have hsup : (Nat.totient e : ℝ) * (Nat.totient m : ℝ) ≤ (Nat.totient (e * m) : ℝ) := by
          exact_mod_cast Nat.totient_super_multiplicative e m
        have hsup2 : ((Nat.totient e : ℝ) * (Nat.totient m : ℝ)) ^ 2 ≤
            (Nat.totient (e * m) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hsup 2
        have hnum : ((e : ℝ) ^ ((3 : ℝ) / 4)) * ((m : ℝ) ^ ((3 : ℝ) / 4)) =
            ((e * m : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [Nat.cast_mul, ← Real.mul_rpow heR.le hmR.le]
        have hstep : G (e * m) ≤ ((e : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((3 : ℝ) / 4)) /
            ((Nat.totient e : ℝ) * (Nat.totient m : ℝ)) ^ 2 := by
          rw [hG, hnum]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsup2
        have hsplit : ((e : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((3 : ℝ) / 4)) /
            ((Nat.totient e : ℝ) * (Nat.totient m : ℝ)) ^ 2 =
            ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) *
              ((m : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient m : ℝ) ^ 2) := by
          field_simp
          try ring
        rw [hsplit] at hstep
        exact hstep
    have hsub : (Finset.range M₀).filter (fun k => e ∣ k) ⊆
        (Finset.range M₀).image (fun m => e * m) := by
      intro k hk
      obtain ⟨hkM, hdk⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_range] at hkM
      refine Finset.mem_image.mpr ⟨k / e, ?_, Nat.mul_div_cancel' hdk⟩
      rw [Finset.mem_range]
      exact lt_of_le_of_lt (Nat.div_le_self k e) hkM
    have hinj : Set.InjOn (fun m => e * m) ↑(Finset.range M₀) := by
      intro x _ y _ hxy
      exact Nat.eq_of_mul_eq_mul_left he1 hxy
    calc ∑ k ∈ (Finset.range M₀).filter (fun k => e ∣ k), G k
        ≤ ∑ k ∈ (Finset.range M₀).image (fun m => e * m), G k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hG0 k)
      _ = ∑ m ∈ Finset.range M₀, G (e * m) := Finset.sum_image hinj
      _ ≤ ∑ m ∈ Finset.range M₀, ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) * G m :=
          Finset.sum_le_sum (fun m _ => hGe m)
      _ = ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) * ∑ m ∈ Finset.range M₀, G m :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) * S :=
          mul_le_mul_of_nonneg_left (hGsum.sum_le_tsum _ (fun m _ => hG0 m)) (by positivity)
  have hswap : ∀ M₀ : ℕ, ∑ k ∈ Finset.range M₀,
      (G k * ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) =
      ∑ e ∈ N.divisors, (e : ℝ) *
        ∑ k ∈ (Finset.range M₀).filter (fun k => e ∣ k), G k := by
    intro M₀
    calc ∑ k ∈ Finset.range M₀, (G k * ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0))
        = ∑ k ∈ Finset.range M₀,
            ∑ e ∈ N.divisors, (G k * (if e ∣ k then (e : ℝ) else 0)) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ e ∈ N.divisors,
            ∑ k ∈ Finset.range M₀, (G k * (if e ∣ k then (e : ℝ) else 0)) :=
          Finset.sum_comm
      _ = ∑ e ∈ N.divisors, (e : ℝ) *
            ∑ k ∈ (Finset.range M₀).filter (fun k => e ∣ k), G k := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          by_cases h : e ∣ k
          · rw [if_pos h, if_pos h]; ring
          · rw [if_neg h, if_neg h, mul_zero]
  have hEbound : ∀ e ∈ N.divisors,
      (e : ℝ) * ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) ≤ K1 * 1 := by
    intro e he
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    have h := hK1 e he1 (7 / 4)
    have hpow : (e : ℝ) ^ ((7 : ℝ) / 4 - 2 + 2 * (1 / 16)) ≤ 1 := by
      rw [show ((7 : ℝ) / 4 - 2 + 2 * (1 / 16)) = -(1 / 8) by norm_num, Real.rpow_neg
        (Nat.cast_nonneg e)]
      rw [inv_le_one₀ (by positivity)]
      exact Real.one_le_rpow (by exact_mod_cast he1) (by norm_num)
    have e1 : (e : ℝ) * ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2) =
        (e : ℝ) ^ ((7 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2 := by
      have heR : (0 : ℝ) < e := by exact_mod_cast he1
      rw [show ((7 : ℝ) / 4) = 1 + (3 : ℝ) / 4 by norm_num, Real.rpow_add heR,
        Real.rpow_one]
      ring
    rw [e1]
    calc (e : ℝ) ^ ((7 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2 ≤ K1 * (e : ℝ) ^ ((7 : ℝ) / 4 - 2 + 2 * (1 / 16)) := h
      _ ≤ K1 * 1 := mul_le_mul_of_nonneg_left hpow hK1pos.le
  have hpartial : ∀ M₀ : ℕ, ∑ k ∈ Finset.range M₀, |hh k| ≤
      R ^ (-(3 / 4) : ℝ) * (S * (K1 * (N.divisors.card : ℝ))) := by
    intro M₀
    calc ∑ k ∈ Finset.range M₀, |hh k|
        ≤ ∑ k ∈ Finset.range M₀,
            R ^ (-(3 / 4) : ℝ) * (G k * ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) :=
          Finset.sum_le_sum (fun k _ => hpt k)
      _ = R ^ (-(3 / 4) : ℝ) * ∑ k ∈ Finset.range M₀,
            (G k * ∑ e ∈ N.divisors, (if e ∣ k then (e : ℝ) else 0)) := by
          rw [Finset.mul_sum]
      _ = R ^ (-(3 / 4) : ℝ) * ∑ e ∈ N.divisors, (e : ℝ) *
            ∑ k ∈ (Finset.range M₀).filter (fun k => e ∣ k), G k := by
          rw [hswap M₀]
      _ ≤ R ^ (-(3 / 4) : ℝ) * ∑ e ∈ N.divisors, (e : ℝ) *
            ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2 * S) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hR0.le _)
          refine Finset.sum_le_sum (fun e he => ?_)
          exact mul_le_mul_of_nonneg_left (hdiv e he M₀) (by positivity)
      _ = R ^ (-(3 / 4) : ℝ) * (S * ∑ e ∈ N.divisors,
            (e : ℝ) * ((e : ℝ) ^ ((3 : ℝ) / 4) / (Nat.totient e : ℝ) ^ 2)) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          ring
      _ ≤ R ^ (-(3 / 4) : ℝ) * (S * ∑ e ∈ N.divisors, K1 * 1) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hR0.le _)
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact Finset.sum_le_sum (fun e he => hEbound e he)
      _ = R ^ (-(3 / 4) : ℝ) * (S * (K1 * (N.divisors.card : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hsabs : Summable (fun k => |hh k|) :=
    summable_of_sum_range_le (fun k => abs_nonneg _) hpartial
  have hhs : Summable hh := hsabs.of_abs
  have htail : |∑' k, hh k| ≤ R ^ (-(3 / 4) : ℝ) * (S * (K1 * (N.divisors.card : ℝ))) := by
    have h1 := norm_tsum_le_tsum_norm (f := hh) (by simpa [Real.norm_eq_abs] using hsabs)
    simp only [Real.norm_eq_abs] at h1
    exact h1.trans (Real.tsum_le_of_sum_range_le (fun k => abs_nonneg _) hpartial)
  have hfgh : ∀ k, f k = g k + hh k := by
    intro k
    by_cases hk : k ≤ M
    · simp only [hgg, hhh, ite_eq_left hk, add_zero]
    · simp only [hgg, hhh, ite_eq_right hk, zero_add]
  have hsum : ∑' k, f k = ∑ k ∈ Finset.Icc 1 M, f k + ∑' k, hh k := by
    rw [show (∑' k, f k) = ∑' k, (g k + hh k) from congrArg tsum (funext hfgh),
      hgs.tsum_add hhs, hgt]
  have hAsing : singular N = ∑' k, f k := rfl
  have hkey : ∑ k ∈ Finset.Icc 1 M, f k - singular N = -(∑' k, hh k) := by
    rw [hAsing, hsum]; ring
  rw [hkey, abs_neg]
  have hRpow : R ^ (-(3 / 4) : ℝ) = (X : ℝ) ^ (-(3 / 4) * ϑ) := by
    rw [hR, ← Real.rpow_mul hX0.le]
    congr 1
    ring
  calc |∑' k, hh k| ≤ R ^ (-(3 / 4) : ℝ) * (S * (K1 * (N.divisors.card : ℝ))) := htail
    _ = (S * K1) * ((X : ℝ) ^ (-(3 / 4) * ϑ) * (N.divisors.card : ℝ)) := by
        rw [hRpow]; ring
    _ ≤ (S * K1 * (K1 + 1) + 1) * ((X : ℝ) ^ (-(3 / 4) * ϑ) * (N.divisors.card : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _
          (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _) (Nat.cast_nonneg _))
        have hSK : 0 ≤ S * K1 := mul_nonneg (tsum_nonneg hG0) hK1pos.le
        calc S * K1 = S * K1 * 1 := by ring
          _ ≤ S * K1 * (K1 + 1) := mul_le_mul_of_nonneg_left (by linarith) hSK
          _ ≤ S * K1 * (K1 + 1) + 1 := by linarith
    _ = (S * K1 * (K1 + 1) + 1) * (X : ℝ) ^ (-(3 / 4) * ϑ) * (N.divisors.card : ℝ) := by
        ring

/-! ## Private helpers for `leaf_pole_integral_S10`: totient bounds

Route A (see `results/BhowmikGrimmelt2026-S10_prop75poles-NOTES-20261205T0830Z.md`) needs
`n / phi(n)^2 <= 2` and `1 / phi(m)^2 <= 2 / m`. -/

/-- `n ≤ 2 φ(n)²`, the elementary `n / φ(n)² ≤ 2`, in `ℕ`. -/
private theorem totient_sq_two (n : ℕ) (hn : 1 ≤ n) : n ≤ 2 * Nat.totient n ^ 2 := by
  have hpt : ∀ p ∈ n.primeFactors.erase 2, p ≤ (p - 1) ^ 2 := by
    intro p hp
    have hne : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hmem : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hmem
    have h3 : 3 ≤ p := by have := hpp.two_le; omega
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    subst hq
    have hq2 : 2 ≤ q := by omega
    simp only [Nat.add_sub_cancel]
    nlinarith
  have hprod : ∏ p ∈ n.primeFactors.erase 2, p
      ≤ ∏ p ∈ n.primeFactors.erase 2, (p - 1) ^ 2 :=
    Finset.prod_le_prod' (fun p hp => hpt p hp)
  have hmain : ∏ p ∈ n.primeFactors, p ≤ 2 * ∏ p ∈ n.primeFactors, (p - 1) ^ 2 := by
    by_cases h2 : 2 ∈ n.primeFactors
    · conv_lhs => rw [show n.primeFactors = insert 2 (n.primeFactors.erase 2) from
        (Finset.insert_erase h2).symm]
      conv_rhs => rw [show n.primeFactors = insert 2 (n.primeFactors.erase 2) from
        (Finset.insert_erase h2).symm]
      rw [Finset.prod_insert (Finset.notMem_erase 2 _),
        Finset.prod_insert (Finset.notMem_erase 2 _)]
      simp only [Nat.reduceSub, one_pow, one_mul]
      linarith [hprod]
    · rw [Finset.erase_eq_of_notMem h2] at hprod
      have h0 : (0:ℕ) ≤ ∏ p ∈ n.primeFactors, (p - 1) ^ 2 := Nat.zero_le _
      linarith
  rw [Finset.prod_pow] at hmain
  have hid := Nat.totient_mul_prod_primeFactors n
  set A := ∏ p ∈ n.primeFactors, p with hA
  set B := ∏ p ∈ n.primeFactors, (p - 1) with hB
  have hBpos : 0 < B := by
    rw [hB]
    refine Finset.prod_pos (fun p hp => ?_)
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hAle : A ≤ n := by
    rw [hA]; exact Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  have hsq : (Nat.totient n * A) ^ 2 = (n * B) ^ 2 := by rw [hid]
  have hA2 : A ^ 2 ≤ 2 * n * B ^ 2 := by
    have h1 : A ^ 2 = A * A := by ring
    rw [h1]
    calc A * A ≤ (2 * B ^ 2) * n := Nat.mul_le_mul hmain hAle
      _ = 2 * n * B ^ 2 := by ring
  have key : n ^ 2 * B ^ 2 ≤ (2 * n * Nat.totient n ^ 2) * B ^ 2 := by
    calc n ^ 2 * B ^ 2 = (n * B) ^ 2 := by ring
      _ = (Nat.totient n * A) ^ 2 := by rw [hsq]
      _ = Nat.totient n ^ 2 * A ^ 2 := by ring
      _ ≤ Nat.totient n ^ 2 * (2 * n * B ^ 2) := Nat.mul_le_mul_left _ hA2
      _ = (2 * n * Nat.totient n ^ 2) * B ^ 2 := by ring
  have hB2 : 0 < B ^ 2 := pow_pos hBpos 2
  have h1 : n ^ 2 ≤ 2 * n * Nat.totient n ^ 2 := Nat.le_of_mul_le_mul_right key hB2
  have hnpos : 0 < n := by omega
  have h2 : n * n ≤ n * (2 * Nat.totient n ^ 2) := by
    calc n * n = n ^ 2 := by ring
      _ ≤ 2 * n * Nat.totient n ^ 2 := h1
      _ = n * (2 * Nat.totient n ^ 2) := by ring
  exact Nat.le_of_mul_le_mul_left h2 hnpos

/-- `n ≤ 2 φ(n)²` in `ℝ`. -/
private theorem totient_sq_two_real (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ≤ 2 * (Nat.totient n : ℝ) ^ 2 := by
  have h := totient_sq_two n hn
  have h1 : ((n : ℝ)) ≤ ((2 * Nat.totient n ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h1 ⊢
  linarith

/-- `n / φ(n)² ≤ 2`. -/
private theorem mul_div_totient_sq_le (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) / (Nat.totient m : ℝ) ^ 2 ≤ 2 := by
  have h := totient_sq_two_real m hm
  have hφ : (0 : ℝ) < (Nat.totient m : ℝ) := by
    have := Nat.totient_pos.mpr hm
    exact_mod_cast this
  rw [div_le_iff₀ (pow_pos hφ 2)]
  linarith

/-- `1 / φ(m)² ≤ 2 / m`. -/
private theorem inv_totient_sq_le (m : ℕ) (hm : 1 ≤ m) :
    1 / (Nat.totient m : ℝ) ^ 2 ≤ 2 / m := by
  have h := totient_sq_two_real m hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hφ : (0 : ℝ) < (Nat.totient m : ℝ) := by
    have := Nat.totient_pos.mpr hm
    exact_mod_cast this
  rw [div_le_div_iff₀ (pow_pos hφ 2) hm0, one_mul]
  exact h

/-! ## Private helpers for `leaf_pole_integral_S10`

Pointwise, `I_q^φ(N; 1, 1) = B_φ(1,1)·N + O(T_q)` with a constant uniform in `N` and `T ≥ 1`:
Lemma 7.6 at `ρ₁ = ρ₂ = 1` for `T ≤ N`, and an `L¹·L^∞` bound on the support box of `φ` for
`T ≥ N`.  Then the divisor-sum bound
`Σ_{q < M} (q+1)·‖A_q(N; χ₀, χ₀)‖ ≤ C·M^{1/8}·(1 + log M)·d(N)`. -/

/-- `φ` vanishes off `[1/5, 4/5]`. -/
private lemma phi_eq_zero_of_le {ϕ : ℝ → ℝ} (hϕ : IsPhi ϕ) {x : ℝ}
    (hx : x ≤ 1 / 5 ∨ 4 / 5 ≤ x) : ϕ x = 0 := by
  refine image_eq_zero_of_notMem_tsupport ?_
  intro hmem
  have h := hϕ.supp hmem
  rw [Set.mem_Ioo] at h
  rcases hx with hx | hx <;> linarith [h.1, h.2]

/-- A uniform bound for `φ`. -/
private lemma exists_abs_phi_bound {ϕ : ℝ → ℝ} (hϕ : IsPhi ϕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |ϕ x| ≤ C := by
  obtain ⟨C, hC⟩ := hϕ.compact.exists_bound_of_continuous hϕ.smooth.continuous
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  simp only [Real.norm_eq_abs] at hC
  exact (hC x).trans (le_max_left _ _)

/-- A uniform bound for `G`. -/
private lemma exists_abs_G_bound {G : ℝ → ℝ} (hG : IsMajorWeight G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |G x| ≤ C := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := G)
    hG.smooth.continuous.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (-2 : ℝ) 2
  · simp only [Real.norm_eq_abs] at hB
    exact (hB x hx).trans (le_max_left _ _)
  · have h0 : G x = 0 := by
      by_contra h
      exact hx (hG.supp (Function.mem_support.mpr h))
    rw [h0, abs_zero]
    exact le_max_right _ _

/-! ## Private helpers added in pass 20261216: small-`N` (`N ≤ 4`) bound on `charExpS10` -/

private lemma SigPhiS10_norm_le_S10 (ϕ G : ℝ → ℝ) (hG : IsMajorWeight G)
    {N : ℕ} {T : ℝ} (hT : 0 < T) {r₁ r₂ : ℕ}
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    {Cφ CG : ℝ} (hCφ : ∀ x, |ϕ x| ≤ Cφ) (hCG : ∀ x, |G x| ≤ CG) :
    ‖SigPhiS10 ϕ G N T χ₁ χ₂‖ ≤
      (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2 * Cφ ^ 2 * CG / T := by
  have hGT : ∀ x : ℝ, |GT G T x| ≤ CG / T := by
    intro x
    rw [GT, abs_mul, abs_inv, abs_of_pos hT]
    calc T⁻¹ * |G (x / T)| ≤ T⁻¹ * CG :=
          mul_le_mul_of_nonneg_left (hCG _) (by positivity)
      _ = CG / T := by field_simp
  unfold SigPhiS10
  refine (norm_sum_le _ _).trans ?_
  have hstep1 : ∀ n₁ ∈ Finset.range (N + 1),
      ‖∑ n₂ ∈ Finset.range (N + 1),
        ((vonMangoldt n₁ * vonMangoldt n₂ * ϕ (n₁ / N) * ϕ (n₂ / N) *
          GT G T ((N : ℝ) - n₁ - n₂) : ℝ) : ℂ) * χ₁ n₁ * χ₂ n₂‖
      ≤ (vonMangoldt n₁ * Cφ) *
          (∑ n₂ ∈ Finset.range (N + 1), vonMangoldt n₂ * Cφ) * (CG / T) := by
    intro n₁ _
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n₂ ∈ Finset.range (N + 1),
          ‖((vonMangoldt n₁ * vonMangoldt n₂ * ϕ (n₁ / N) * ϕ (n₂ / N) *
            GT G T ((N : ℝ) - n₁ - n₂) : ℝ) : ℂ) * χ₁ n₁ * χ₂ n₂‖
        ≤ ∑ n₂ ∈ Finset.range (N + 1),
            (vonMangoldt n₁ * Cφ) * (vonMangoldt n₂ * Cφ) * (CG / T) := by
          apply Finset.sum_le_sum; intro n₂ _
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          have hχ1 : ‖χ₁ n₁‖ ≤ 1 := DirichletCharacter.norm_le_one χ₁ _
          have hχ2 : ‖χ₂ n₂‖ ≤ 1 := DirichletCharacter.norm_le_one χ₂ _
          have h1 := hCφ (n₁ / (N : ℝ))
          have h2 := hCφ (n₂ / (N : ℝ))
          have h3 := hGT ((N : ℝ) - n₁ - n₂)
          have hΛ1 : 0 ≤ vonMangoldt n₁ := vonMangoldt_nonneg
          have hΛ2 : 0 ≤ vonMangoldt n₂ := vonMangoldt_nonneg
          have hCφ0 : 0 ≤ Cφ := le_trans (abs_nonneg _) h1
          have hCG0 : 0 ≤ CG / T := le_trans (abs_nonneg _) h3
          calc |vonMangoldt n₁ * vonMangoldt n₂| * |ϕ (n₁ / (N : ℝ))| *
                |ϕ (n₂ / (N : ℝ))| * |GT G T ((N : ℝ) - n₁ - n₂)| * ‖χ₁ n₁‖ * ‖χ₂ n₂‖
              ≤ vonMangoldt n₁ * vonMangoldt n₂ * Cφ * Cφ * (CG / T) * 1 * 1 := by
                rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg, abs_of_nonneg vonMangoldt_nonneg]
                gcongr
                all_goals first | assumption | positivity | norm_num
          _ = (vonMangoldt n₁ * Cφ) * (vonMangoldt n₂ * Cφ) * (CG / T) := by ring
      _ = (vonMangoldt n₁ * Cφ) *
            (∑ n₂ ∈ Finset.range (N + 1), vonMangoldt n₂ * Cφ) * (CG / T) := by
          rw [Finset.mul_sum, Finset.sum_mul]
  calc ∑ n₁ ∈ Finset.range (N + 1),
        ‖∑ n₂ ∈ Finset.range (N + 1),
          ((vonMangoldt n₁ * vonMangoldt n₂ * ϕ (n₁ / N) * ϕ (n₂ / N) *
            GT G T ((N : ℝ) - n₁ - n₂) : ℝ) : ℂ) * χ₁ n₁ * χ₂ n₂‖
      ≤ ∑ n₁ ∈ Finset.range (N + 1),
          (vonMangoldt n₁ * Cφ) *
            (∑ n₂ ∈ Finset.range (N + 1), vonMangoldt n₂ * Cφ) * (CG / T) :=
        Finset.sum_le_sum hstep1
    _ = (∑ n₁ ∈ Finset.range (N + 1), vonMangoldt n₁ * Cφ) *
          (∑ n₂ ∈ Finset.range (N + 1), vonMangoldt n₂ * Cφ) * (CG / T) := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2 * Cφ ^ 2 * CG / T := by
        rw [← Finset.sum_mul]
        ring

private lemma charExpS10_small_le_S10 (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → ∀ N : ℕ, N ≤ 4 →
      ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
          (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ≤
        C * (X : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_abs_phi_bound hϕ
  obtain ⟨CG, hCG0, hCG⟩ := exists_abs_G_bound hG
  refine ⟨625 * Cφ ^ 2 * CG, by positivity, fun X hX N hN => ?_⟩
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  set R : ℝ := (X : ℝ) ^ ϑ with hR
  set M : ℕ := ⌊R⌋₊ with hM
  set Tf : ℕ → ℝ := fun q => R ^ (-(1 / 4) : ℝ) * (X : ℝ) * q / R with hTf
  have hR0 : 0 < R := by rw [hR]; exact Real.rpow_pos_of_pos hX0 ϑ
  have hMle : (M : ℝ) ≤ R := by rw [hM]; exact Nat.floor_le hR0.le
  have hcoef : R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R = (X : ℝ) ^ (1 - 5 * ϑ / 4) := by
    have e1 : R ^ (-(1 / 4) : ℝ) = (X : ℝ) ^ (ϑ * (-(1 / 4))) := by
      rw [hR]; exact (Real.rpow_mul hX0.le ϑ (-(1 / 4))).symm
    have e2 : (X : ℝ) / R = (X : ℝ) ^ (1 - ϑ) := by
      rw [hR, Real.rpow_sub hX0, Real.rpow_one]
    have e3 : R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R = R ^ (-(1 / 4) : ℝ) * ((X : ℝ) / R) := by ring
    rw [e3, e1, e2, ← Real.rpow_add hX0]
    congr 1
    ring
  have hbase : (1 : ℝ) ≤ (X : ℝ) ^ (1 - 5 * ϑ / 4) :=
    Real.one_le_rpow hX1 (by linarith)
  have hT_ge : ∀ q : ℕ, 1 ≤ Tf (q + 1) := by
    intro q
    change 1 ≤ R ^ (-(1 / 4) : ℝ) * (X : ℝ) * ((q + 1 : ℕ) : ℝ) / R
    have heq : R ^ (-(1 / 4) : ℝ) * (X : ℝ) * ((q + 1 : ℕ) : ℝ) / R
        = (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) * ((q + 1 : ℕ) : ℝ) := by ring
    rw [heq, hcoef]
    have hq : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le q)
    have hbase0 : (0 : ℝ) ≤ (X : ℝ) ^ (1 - 5 * ϑ / 4) :=
      le_trans (by norm_num) hbase
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (X : ℝ) ^ (1 - 5 * ϑ / 4) * ((q + 1 : ℕ) : ℝ) :=
          mul_le_mul hbase hq (by norm_num) hbase0
  have hT_inv : ∀ q : ℕ, (Tf (q + 1))⁻¹ ≤ (X : ℝ) ^ (5 * ϑ / 4 - 1) := by
    intro q
    have h1 := hT_ge q
    have hpos : (0 : ℝ) < Tf (q + 1) := by linarith
    change (R ^ (-(1 / 4) : ℝ) * (X : ℝ) * ((q + 1 : ℕ) : ℝ) / R)⁻¹ ≤
      (X : ℝ) ^ (5 * ϑ / 4 - 1)
    have heq : R ^ (-(1 / 4) : ℝ) * (X : ℝ) * ((q + 1 : ℕ) : ℝ) / R
        = (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) * ((q + 1 : ℕ) : ℝ) := by ring
    rw [heq, hcoef]
    have hq : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le q)
    have hc0 : (0 : ℝ) < (X : ℝ) ^ (1 - 5 * ϑ / 4) := lt_of_lt_of_le zero_lt_one hbase
    rw [show (5 * ϑ / 4 - 1) = -(1 - 5 * ϑ / 4) by ring, Real.rpow_neg hX0.le]
    apply inv_anti₀ (by positivity)
    calc (X : ℝ) ^ (1 - 5 * ϑ / 4) = (X : ℝ) ^ (1 - 5 * ϑ / 4) * 1 := by ring
      _ ≤ (X : ℝ) ^ (1 - 5 * ϑ / 4) * ((q + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hq hc0.le
  have hsumΛ : (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2 ≤ 625 := by
    have h1 := sum_vonMangoldt_range_le_S10 N
    have h0 : 0 ≤ ∑ n ∈ Finset.range (N + 1), vonMangoldt n :=
      Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)
    have hN' : ((N : ℝ) + 1) ^ 2 ≤ 25 := by
      have hNr : (N : ℝ) ≤ 4 := by exact_mod_cast hN
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    have h2 : (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2 ≤
        (((N : ℝ) + 1) ^ 2) ^ 2 :=
      pow_le_pow_left₀ h0 h1 2
    calc (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2
        ≤ (((N : ℝ) + 1) ^ 2) ^ 2 := h2
      _ = ((N : ℝ) + 1) ^ 4 := by ring
      _ ≤ 5 ^ 4 := by
          apply pow_le_pow_left₀ (by positivity)
          have hNr : (N : ℝ) ≤ 4 := by exact_mod_cast hN
          linarith
      _ ≤ 625 := by norm_num
  -- bound the character sum by `M^(5/2)`
  have hchar : (∑ r1 ∈ Finset.range M, ∑ r2 ∈ Finset.range M,
      ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
        if χ1.IsPrimitive ∧ χ2.IsPrimitive then
          ∑ q ∈ Finset.range M, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0)
      ≤ (M : ℝ) ^ ((5 : ℝ) / 2) :=
    sum_norm_Aq_chars_triple_le_S10 (N : ℤ) M
  unfold charExpS10
  refine (norm_sum_le _ _).trans ?_
  have hstep : ∀ r1 ∈ Finset.range ⌊R⌋₊,
      ‖∑ r2 ∈ Finset.range ⌊R⌋₊,
        ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
          if χ1.IsPrimitive ∧ χ2.IsPrimitive then
            ∑ q ∈ Finset.range ⌊R⌋₊, Aq χ1 χ2 N (q + 1) * SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2
          else 0‖
      ≤ 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) *
          ∑ r2 ∈ Finset.range ⌊R⌋₊,
            ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
              if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                ∑ q ∈ Finset.range ⌊R⌋₊, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0 := by
    intro r1 _
    refine (norm_sum_le _ _).trans ?_
    have hinner : ∀ r2 ∈ Finset.range ⌊R⌋₊,
        ‖∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
            if χ1.IsPrimitive ∧ χ2.IsPrimitive then
              ∑ q ∈ Finset.range ⌊R⌋₊, Aq χ1 χ2 N (q + 1) * SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2
            else 0‖
        ≤ (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) *
            ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
              if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                ∑ q ∈ Finset.range ⌊R⌋₊, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0 := by
      intro r2 _
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun χ1 _ => ?_)
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun χ2 _ => ?_)
      split_ifs with hp
      · refine (norm_sum_le _ _).trans ?_
        have hq : ∀ q ∈ Finset.range ⌊R⌋₊,
            ‖Aq χ1 χ2 N (q + 1) * SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2‖
              ≤ (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) *
                  ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ := by
          intro q _
          haveI : NeZero (q + 1) := ⟨Nat.succ_ne_zero q⟩
          rw [norm_mul]
          have hΛb := SigPhiS10_norm_le_S10 ϕ G hG (N := N) (T := Tf (q + 1))
            (by have := hT_ge q; linarith) χ1 χ2 hCφ hCG
          have hCφ0' : 0 ≤ Cφ ^ 2 := sq_nonneg Cφ
          have hsig0 : 0 ≤ (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2 := sq_nonneg _
          have hCG0' : 0 ≤ CG := hCG0
          have h1 : ‖SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2‖ ≤
              (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) := by
            have h2 := hΛb.trans (mul_le_mul_of_nonneg_left (hT_inv q)
              (by positivity : (0 : ℝ) ≤ (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2 * Cφ ^ 2 * CG))
            calc ‖SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2‖
                ≤ (∑ n ∈ Finset.range (N + 1), vonMangoldt n) ^ 2 * Cφ ^ 2 * CG *
                    (X : ℝ) ^ (5 * ϑ / 4 - 1) := h2
              _ ≤ 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) := by
                  have hx0 : (0 : ℝ) ≤ (X : ℝ) ^ (5 * ϑ / 4 - 1) := Real.rpow_nonneg hX0.le _
                  have := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hsumΛ (sq_nonneg Cφ)) hCG0'
                  nlinarith [mul_nonneg hCG0' hx0, sq_nonneg Cφ, hCG0']
          calc ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ *
                ‖SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2‖
              ≤ ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ *
                  (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) :=
                mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
            _ = 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) *
                  ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ := by ring
        calc ∑ q ∈ Finset.range ⌊R⌋₊,
              ‖Aq χ1 χ2 N (q + 1) * SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2‖
            ≤ ∑ q ∈ Finset.range ⌊R⌋₊,
                (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) *
                  ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ := Finset.sum_le_sum hq
          _ = (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) *
                ∑ q ∈ Finset.range ⌊R⌋₊, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ := by
              rw [Finset.mul_sum]
      · simp
    calc ∑ r2 ∈ Finset.range ⌊R⌋₊,
          ‖∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
            if χ1.IsPrimitive ∧ χ2.IsPrimitive then
              ∑ q ∈ Finset.range ⌊R⌋₊, Aq χ1 χ2 N (q + 1) * SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2
            else 0‖
        ≤ ∑ r2 ∈ Finset.range ⌊R⌋₊,
            (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) *
              ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
                if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                  ∑ q ∈ Finset.range ⌊R⌋₊, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0 :=
          Finset.sum_le_sum hinner
      _ = (625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1)) *
            ∑ r2 ∈ Finset.range ⌊R⌋₊,
              ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
                if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                  ∑ q ∈ Finset.range ⌊R⌋₊, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0 := by
          rw [Finset.mul_sum]
  calc ∑ r1 ∈ Finset.range ⌊R⌋₊,
        ‖∑ r2 ∈ Finset.range ⌊R⌋₊,
          ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
            if χ1.IsPrimitive ∧ χ2.IsPrimitive then
              ∑ q ∈ Finset.range ⌊R⌋₊, Aq χ1 χ2 N (q + 1) * SigPhiS10 ϕ G N (Tf (q + 1)) χ1 χ2
            else 0‖
      ≤ ∑ r1 ∈ Finset.range ⌊R⌋₊,
          625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) *
            ∑ r2 ∈ Finset.range ⌊R⌋₊,
              ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
                if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                  ∑ q ∈ Finset.range ⌊R⌋₊, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0 :=
        Finset.sum_le_sum hstep
    _ = 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) *
          ∑ r1 ∈ Finset.range ⌊R⌋₊, ∑ r2 ∈ Finset.range ⌊R⌋₊,
            ∑ χ1 : DirichletCharacter ℂ (r1 + 1), ∑ χ2 : DirichletCharacter ℂ (r2 + 1),
              if χ1.IsPrimitive ∧ χ2.IsPrimitive then
                ∑ q ∈ Finset.range ⌊R⌋₊, ‖Aq χ1 χ2 (N : ℤ) (q + 1)‖ else 0 := by
        rw [Finset.mul_sum]
    _ ≤ 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) * (M : ℝ) ^ ((5 : ℝ) / 2) := by
        apply mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [hM] using hchar
    _ ≤ 625 * Cφ ^ 2 * CG * ((X : ℝ) ^ (5 * ϑ / 4 - 1) * (X : ℝ) ^ (5 * ϑ / 2)) := by
        have hM52 : (M : ℝ) ^ ((5 : ℝ) / 2) ≤ (X : ℝ) ^ (5 * ϑ / 2) := by
          have h1 : (M : ℝ) ^ ((5 : ℝ) / 2) ≤ R ^ ((5 : ℝ) / 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg M) hMle (by norm_num)
          have h2 : R ^ ((5 : ℝ) / 2) = (X : ℝ) ^ (5 * ϑ / 2) := by
            rw [hR, ← Real.rpow_mul hX0.le]
            congr 1
            ring
          exact h1.trans_eq h2
        have hcoef0 : 0 ≤ 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) := by positivity
        calc 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) * (M : ℝ) ^ ((5 : ℝ) / 2)
            ≤ 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (5 * ϑ / 4 - 1) * (X : ℝ) ^ (5 * ϑ / 2) :=
              mul_le_mul_of_nonneg_left hM52 hcoef0
          _ = 625 * Cφ ^ 2 * CG * ((X : ℝ) ^ (5 * ϑ / 4 - 1) * (X : ℝ) ^ (5 * ϑ / 2)) := by ring
    _ ≤ 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (2 / 3 : ℝ) := by
        have hexp : (X : ℝ) ^ (5 * ϑ / 4 - 1) * (X : ℝ) ^ (5 * ϑ / 2) ≤
            (X : ℝ) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add hX0]
          apply Real.rpow_le_rpow_of_exponent_le hX1
          linarith
        have hcoef0 : 0 ≤ 625 * Cφ ^ 2 * CG := by positivity
        calc 625 * Cφ ^ 2 * CG * ((X : ℝ) ^ (5 * ϑ / 4 - 1) * (X : ℝ) ^ (5 * ϑ / 2))
            ≤ 625 * Cφ ^ 2 * CG * (X : ℝ) ^ (2 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_left hexp hcoef0




private lemma charExpS10_small_sq_S10 (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X →
      (∑ N ∈ Finset.Icc 1 4,
        ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2) ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  obtain ⟨C, hC0, hC⟩ := charExpS10_small_le_S10 ϕ G hϕ hG ϑ hϑ0 hϑ
  refine ⟨4 * C ^ 2 / (Real.log 2) ^ 5, by positivity, fun X hX => ?_⟩
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
  have hlog5 : (Real.log 2) ^ 5 ≤ (Real.log X) ^ 5 :=
    pow_le_pow_left₀ hlog2.le hlogX 5
  have hpow : ∀ N ∈ Finset.Icc 1 4,
      ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
          (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2
        ≤ C ^ 2 * (X : ℝ) ^ (4 / 3 : ℝ) := by
    intro N hN
    have hN4 : N ≤ 4 := (Finset.mem_Icc.mp hN).2
    have h1 := hC X hX N hN4
    have h2 : (C * (X : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = C ^ 2 * (X : ℝ) ^ (4 / 3 : ℝ) := by
      rw [mul_pow, sq (C : ℝ)]
      congr 1
      rw [← Real.rpow_natCast ((X : ℝ) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hX0.le]
      norm_num
    calc ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
          (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2
        ≤ (C * (X : ℝ) ^ (2 / 3 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = C ^ 2 * (X : ℝ) ^ (4 / 3 : ℝ) := h2
  calc (∑ N ∈ Finset.Icc 1 4,
        ‖charExpS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2)
      ≤ ∑ _N ∈ Finset.Icc 1 4, (C ^ 2 * (X : ℝ) ^ (4 / 3 : ℝ)) :=
        Finset.sum_le_sum hpow
    _ = 4 * (C ^ 2 * (X : ℝ) ^ (4 / 3 : ℝ)) := by
        rw [Finset.sum_const]
        have hc : (Finset.Icc 1 4).card = 4 := by decide
        rw [hc, nsmul_eq_mul]
        norm_num
    _ = 4 * C ^ 2 * (X : ℝ) ^ (4 / 3 : ℝ) := by ring
    _ ≤ 4 * C ^ 2 * (X : ℝ) ^ (3 - ϑ) := by
        have hle : (4 / 3 : ℝ) ≤ 3 - ϑ := by linarith
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hX1 hle) (by positivity)
    _ ≤ (4 * C ^ 2 / (Real.log 2) ^ 5) * (X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5 := by
        have h1 : (1 : ℝ) ≤ (1 / (Real.log 2) ^ 5) * (Real.log X) ^ 5 := by
          rw [one_div, inv_mul_eq_div, one_le_div (pow_pos hlog2 5)]
          exact hlog5
        have hXa0 : (0 : ℝ) ≤ (X : ℝ) ^ (3 - ϑ) := Real.rpow_nonneg hX0.le _
        calc 4 * C ^ 2 * (X : ℝ) ^ (3 - ϑ)
            ≤ 4 * C ^ 2 * (X : ℝ) ^ (3 - ϑ) * 1 := by simp
          _ ≤ 4 * C ^ 2 * (X : ℝ) ^ (3 - ϑ) *
                ((1 / (Real.log 2) ^ 5) * (Real.log X) ^ 5) := by
              apply mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (4 * C ^ 2 / (Real.log 2) ^ 5) * (X : ℝ) ^ (3 - ϑ) *
                (Real.log X) ^ 5 := by ring
    _ ≤ (4 * C ^ 2 / (Real.log 2) ^ 5) *
          ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * (Real.log X) ^ 5 := by
        have hcoef : 0 ≤ 4 * C ^ 2 / (Real.log 2) ^ 5 := by positivity
        have hsum : (X : ℝ) ^ (3 - ϑ) ≤
            (X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ) := by
          have : 0 ≤ (X : ℝ) ^ (13 / 5 : ℝ) := Real.rpow_nonneg hX0.le _
          linarith
        have hlog0 : 0 ≤ (Real.log X) ^ 5 := by positivity
        calc (4 * C ^ 2 / (Real.log 2) ^ 5) * (X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5
            = (4 * C ^ 2 / (Real.log 2) ^ 5) *
                ((X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5) := by ring
          _ ≤ (4 * C ^ 2 / (Real.log 2) ^ 5) *
                (((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * (Real.log X) ^ 5) := by
              apply mul_le_mul_of_nonneg_left _ hcoef
              exact mul_le_mul_of_nonneg_right hsum hlog0
          _ = (4 * C ^ 2 / (Real.log 2) ^ 5) *
                ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * (Real.log X) ^ 5 := by ring

/-- `I_q^φ(N; ρ₁, ρ₂)` at `ρ₁ = ρ₂ = 1` is the plain double integral. -/
private lemma iphi_one_one_eq (ϕ G : ℝ → ℝ) (N T : ℝ) :
    Iphi ϕ G N T 1 1
      = ∫ u₁ in Set.Ioi (0 : ℝ), ∫ u₂ in Set.Ioi (0 : ℝ),
          ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ) := by
  unfold Iphi
  simp only [sub_self, Complex.cpow_zero, mul_one]

/-- On `Ioi 0`, an integral of a function vanishing off `(p, q)` is an interval integral. -/
private lemma setIntegral_Ioi_eq_interval {f : ℝ → ℂ} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (h : ∀ x, (x ≤ p ∨ q ≤ x) → f x = 0) :
    (∫ x in Set.Ioi (0 : ℝ), f x) = ∫ x in p..q, f x := by
  have h1 : (∫ x in Set.Ioi (0 : ℝ), f x) = ∫ x in Set.Ioc p q, f x :=
    MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun x hx => by
        rw [Set.mem_Ioc] at hx
        exact Set.mem_Ioi.mpr (lt_trans hp hx.1))
      (fun x hx => by
        rw [Set.mem_sdiff, Set.mem_Ioc, not_and_or] at hx
        obtain ⟨-, hx⟩ := hx
        exact h x (hx.elim (fun h' => Or.inl (le_of_not_gt h'))
          (fun h' => Or.inr (le_of_not_ge h'))))
  exact h1.trans (intervalIntegral.integral_of_le hpq).symm

/-- `Iphi` at `1, 1` as a double interval integral over the support box of `φ`. -/
private lemma iphi_double_interval (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) {N T : ℝ} (hN : 0 < N) :
    Iphi ϕ G N T 1 1
      = ∫ u₁ in (N / 5)..(4 * N / 5), ∫ u₂ in (N / 5)..(4 * N / 5),
          ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ) := by
  rw [iphi_one_one_eq]
  have h5 : (0 : ℝ) < N / 5 := by positivity
  have h54 : N / 5 ≤ 4 * N / 5 := by linarith
  have hq : ∀ x : ℝ, (x ≤ N / 5 ∨ 4 * N / 5 ≤ x) → x / N ≤ 1 / 5 ∨ 4 / 5 ≤ x / N := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (by rw [div_le_iff₀ hN]; linarith)
    · exact Or.inr (by rw [le_div_iff₀ hN]; linarith)
  have hz₂ : ∀ u₁ u₂ : ℝ, (u₂ ≤ N / 5 ∨ 4 * N / 5 ≤ u₂) →
      ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ) = 0 := by
    intro u₁ u₂ hu
    rw [phi_eq_zero_of_le hϕ (hq u₂ hu)]
    simp
  have hinner : ∀ u₁ : ℝ, (∫ u₂ in Set.Ioi (0 : ℝ),
        ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ))
      = ∫ u₂ in (N / 5)..(4 * N / 5),
          ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ) :=
    fun u₁ => setIntegral_Ioi_eq_interval h5 h54 (fun u₂ hu => hz₂ u₁ u₂ hu)
  calc ∫ u₁ in Set.Ioi (0 : ℝ), ∫ u₂ in Set.Ioi (0 : ℝ),
        ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ)
      = ∫ u₁ in Set.Ioi (0 : ℝ), ∫ u₂ in (N / 5)..(4 * N / 5),
          ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u₁ _ => hinner u₁)
    _ = ∫ u₁ in (N / 5)..(4 * N / 5), ∫ u₂ in (N / 5)..(4 * N / 5),
          ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ) := by
        refine setIntegral_Ioi_eq_interval h5 h54 (fun u₁ hu => ?_)
        have hz : ∀ u₂ : ℝ,
            ((ϕ (u₁ / N) * ϕ (u₂ / N) * GT G T (N - u₁ - u₂) : ℝ) : ℂ) = 0 := by
          intro u₂
          rw [phi_eq_zero_of_le hϕ (hq u₁ hu)]
          simp
        simp only [hz, intervalIntegral.integral_zero]

/-- A double interval integral of a uniformly bounded integrand. -/
private lemma norm_double_interval_le {F : ℝ → ℝ → ℂ} {C a b : ℝ} (hab : a ≤ b)
    (h : ∀ u₁ u₂, ‖F u₁ u₂‖ ≤ C) :
    ‖∫ u₁ in a..b, (∫ u₂ in a..b, F u₁ u₂)‖ ≤ C * (b - a) ^ 2 := by
  have hb0 : (0 : ℝ) ≤ b - a := by linarith
  have h1 : ∀ x ∈ Set.uIoc a b, ‖∫ u₂ in a..b, F x u₂‖ ≤ C * (b - a) := by
    intro x _
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y => F x y) (C := C) (a := a) (b := b) (fun y _ => h x y)
    rwa [abs_of_nonneg hb0] at h2
  calc ‖∫ u₁ in a..b, (∫ u₂ in a..b, F u₁ u₂)‖ ≤ (C * (b - a)) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x => ∫ u₂ in a..b, F x u₂)
          (C := C * (b - a)) (a := a) (b := b) h1
    _ = C * (b - a) ^ 2 := by rw [abs_of_nonneg hb0]; ring

/-- Lemma 7.6 at `ρ₁ = ρ₂ = 1`, `T ≤ N`: `I_q^φ(N; 1, 1) = N + O(T)`. -/
private lemma iphi_taylor (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (T : ℝ), 1 ≤ N → 1 ≤ T → T ≤ N →
      ‖Iphi ϕ G (N : ℝ) T 1 1 - (N : ℂ)‖ ≤ C * T := by
  obtain ⟨C, hC⟩ := (lemma76 ϕ G hϕ hG).2
  refine ⟨|C|, abs_nonneg C, fun N T hN hT hTN => ?_⟩
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have h := hC (N : ℝ) T hT hTN 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp)
  rw [show ((1 : ℂ) + 1 - 1) = 1 by norm_num, Complex.cpow_one, Bphi_one_one hϕ, one_mul,
    show (((1 : ℂ) + 1).re - 1) = 1 by norm_num, Real.rpow_one,
    show ((1 : ℂ) + 1).im = 0 by norm_num, abs_zero, add_zero, mul_one] at h
  rw [show C * (N : ℝ) * T / (N : ℝ) = C * T by field_simp] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))

/-- The crude bound `|I_q^φ(N; 1, 1)| ≤ C N²/T`, from `|G| ≤ C_G` and `φ` supported in
`(N/5, 4N/5)`. -/
private lemma iphi_crude (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (T : ℝ), 1 ≤ N → 0 < T →
      ‖Iphi ϕ G (N : ℝ) T 1 1‖ ≤ C * (N : ℝ) ^ 2 / T := by
  obtain ⟨Cϕ, hCϕ0, hCϕ⟩ := exists_abs_phi_bound hϕ
  obtain ⟨CG, hCG0, hCG⟩ := exists_abs_G_bound hG
  refine ⟨Cϕ ^ 2 * CG * 9 / 25, by positivity, fun N T hN hT => ?_⟩
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hCG0' : (0 : ℝ) ≤ CG / T := by positivity
  have hGTb : ∀ x : ℝ, |GT G T x| ≤ CG / T := by
    intro x
    have h1 : |G (x / T)| ≤ CG := hCG _
    rw [GT, abs_mul, abs_inv, abs_of_pos hT]
    calc T⁻¹ * |G (x / T)| ≤ T⁻¹ * CG := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = CG / T := by field_simp
  have hb : ∀ u₁ u₂ : ℝ,
      ‖((ϕ (u₁ / (N : ℝ)) * ϕ (u₂ / (N : ℝ)) * GT G T ((N : ℝ) - u₁ - u₂) : ℝ) : ℂ)‖
        ≤ Cϕ ^ 2 * CG / T := by
    intro u₁ u₂
    have h1 := hCϕ (u₁ / (N : ℝ))
    have h2 := hCϕ (u₂ / (N : ℝ))
    have h3 := hGTb ((N : ℝ) - u₁ - u₂)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
    calc |ϕ (u₁ / (N : ℝ))| * |ϕ (u₂ / (N : ℝ))| * |GT G T ((N : ℝ) - u₁ - u₂)|
        ≤ (Cϕ * Cϕ) * (CG / T) :=
          mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hCϕ0) h3 (abs_nonneg _) (by positivity)
      _ = Cϕ ^ 2 * CG / T := by ring
  have hmain := norm_double_interval_le (F := fun u₁ u₂ =>
      ((ϕ (u₁ / (N : ℝ)) * ϕ (u₂ / (N : ℝ)) * GT G T ((N : ℝ) - u₁ - u₂) : ℝ) : ℂ))
    (C := Cϕ ^ 2 * CG / T) (a := (N : ℝ) / 5) (b := 4 * (N : ℝ) / 5)
    (by linarith) hb
  rw [iphi_double_interval ϕ G hϕ hN0]
  have hb'a : 4 * (N : ℝ) / 5 - (N : ℝ) / 5 = 3 * (N : ℝ) / 5 := by ring
  calc ‖∫ u₁ in (N : ℝ) / 5..4 * (N : ℝ) / 5,
        ∫ u₂ in (N : ℝ) / 5..4 * (N : ℝ) / 5,
          ((ϕ (u₁ / (N : ℝ)) * ϕ (u₂ / (N : ℝ)) * GT G T ((N : ℝ) - u₁ - u₂) : ℝ) : ℂ)‖
      ≤ (Cϕ ^ 2 * CG / T) * (4 * (N : ℝ) / 5 - (N : ℝ) / 5) ^ 2 := hmain
    _ = Cϕ ^ 2 * CG * 9 / 25 * (N : ℝ) ^ 2 / T := by rw [hb'a]; ring

/-- The pointwise law with constant uniform in `N` and `T ≥ 1`. -/
private lemma iphi_err (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (T : ℝ), 1 ≤ N → 1 ≤ T →
      ‖Iphi ϕ G (N : ℝ) T 1 1 - (N : ℂ)‖ ≤ C * T := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := iphi_taylor ϕ G hϕ hG
  obtain ⟨C₂, hC₂0, hC₂⟩ := iphi_crude ϕ G hϕ hG
  refine ⟨max C₁ (C₂ + 1), by positivity, fun N T hN hT => ?_⟩
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  by_cases h : T ≤ (N : ℝ)
  · exact (hC₁ N T hN hT h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · push_neg at h
    have h1 : ‖Iphi ϕ G (N : ℝ) T 1 1 - (N : ℂ)‖ ≤ C₂ * (N : ℝ) ^ 2 / T + (N : ℝ) := by
      have hA := hC₂ N T hN (by linarith)
      have hB : ‖(N : ℂ)‖ = (N : ℝ) := by simp
      calc ‖Iphi ϕ G (N : ℝ) T 1 1 - (N : ℂ)‖
          ≤ ‖Iphi ϕ G (N : ℝ) T 1 1‖ + ‖(N : ℂ)‖ := norm_sub_le _ _
        _ = ‖Iphi ϕ G (N : ℝ) T 1 1‖ + (N : ℝ) := by rw [hB]
        _ ≤ C₂ * (N : ℝ) ^ 2 / T + (N : ℝ) := by linarith [hA]
    have h2 : C₂ * (N : ℝ) ^ 2 / T ≤ C₂ * (N : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : (0 : ℝ) ≤ C₂ * (N : ℝ) := mul_nonneg hC₂0 hN0.le
      have h3 : C₂ * (N : ℝ) * (N : ℝ) ≤ C₂ * (N : ℝ) * T :=
        mul_le_mul_of_nonneg_left (le_of_lt h) h1
      nlinarith [h3]
    have h3 : C₂ * (N : ℝ) ^ 2 / T + (N : ℝ) ≤ (C₂ + 1) * (N : ℝ) := by linarith
    refine h1.trans (h3.trans ?_)
    exact mul_le_mul (le_max_right _ _) (le_of_lt h) hN0.le
      (le_trans (by linarith : (0 : ℝ) ≤ C₂ + 1) (le_max_right _ _))

/-- The factors `e ∣ q+1` survive the shift `q ↦ q+1`. -/
private lemma sum_range_filter_succ_dvd (M e : ℕ) (G : ℕ → ℝ) :
    ∑ q ∈ (Finset.range M).filter (fun q => e ∣ q + 1), G (q + 1)
      = ∑ k ∈ (Finset.Icc 1 M).filter (fun k => e ∣ k), G k := by
  have hset : (Finset.Icc 1 M).filter (fun k => e ∣ k)
      = ((Finset.range M).filter (fun q => e ∣ q + 1)).image (fun q => q + 1) := by
    ext k
    constructor
    · intro hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨h1, h2⟩, m, rfl⟩ := hk
      rw [Finset.mem_image]
      exact ⟨e * m - 1, by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rw [show e * m - 1 + 1 = e * m by omega]
        exact ⟨m, rfl⟩,
        by omega⟩
    · intro hk
      rw [Finset.mem_image] at hk
      obtain ⟨q, hq, hqk⟩ := hk
      rw [Finset.mem_filter, Finset.mem_range] at hq
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hqk ▸ hq.2⟩
  rw [hset, Finset.sum_image (f := G) (g := fun q : ℕ => q + 1) (fun x _ y _ hxy => by
    have h' : x + 1 = y + 1 := hxy
    omega)]

/-- The multiples of `e` in `Icc 1 M` are `e·m` for `m ∈ Icc 1 (M/e)`. -/
private lemma sum_filter_dvd_Icc (M e : ℕ) (he : 1 ≤ e) (g : ℕ → ℝ) :
    ∑ k ∈ (Finset.Icc 1 M).filter (fun k => e ∣ k), g k
      = ∑ m ∈ Finset.Icc 1 (M / e), g (e * m) := by
  have he0 : 0 < e := he
  have hset : (Finset.Icc 1 M).filter (fun k => e ∣ k)
      = (Finset.Icc 1 (M / e)).image (fun m => e * m) := by
    ext k
    constructor
    · intro hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨h1, h2⟩, m, rfl⟩ := hk
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at h1
        · exact h
      rw [Finset.mem_image]
      refine ⟨m, ?_, rfl⟩
      rw [Finset.mem_Icc]
      exact ⟨hm1, by rw [Nat.le_div_iff_mul_le he0, Nat.mul_comm]; exact h2⟩
    · intro hk
      rw [Finset.mem_image] at hk
      obtain ⟨m, hm, rfl⟩ := hk
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
        (Nat.mul_le_mul_left e hm.2).trans (Nat.mul_div_le M e)⟩, ⟨m, rfl⟩⟩
  rw [hset, Finset.sum_image (f := g) (g := fun m : ℕ => e * m) (fun x _ y _ hxy => by
    have h' : e * x = e * y := hxy
    exact Nat.eq_of_mul_eq_mul_left he0 h')]

/-- `Σ_{m ∈ Icc 1 L} m^{-7/8} ≤ (1 + log L) L^{1/8}`. -/
private lemma sum_rpow_inv_le (L : ℕ) (hL : 1 ≤ L) :
    ∑ m ∈ Finset.Icc 1 L, (m : ℝ) ^ (-(7 / 8) : ℝ)
      ≤ (1 + Real.log L) * (L : ℝ) ^ (1 / 8 : ℝ) := by
  have hL0 : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hLp : (0 : ℝ) ≤ (L : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg hL0.le _
  have hterm : ∀ m ∈ Finset.Icc 1 L,
      (m : ℝ) ^ (-(7 / 8) : ℝ) = (m : ℝ) ^ (1 / 8 : ℝ) * (m : ℝ)⁻¹ := by
    intro m hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by
      have := (Finset.mem_Icc.mp hm).1
      exact_mod_cast this
    rw [show (-(7 / 8) : ℝ) = (1 / 8 : ℝ) - 1 by norm_num, Real.rpow_sub hm0, Real.rpow_one,
      div_eq_mul_inv]
  rw [Finset.sum_congr rfl hterm]
  calc ∑ m ∈ Finset.Icc 1 L, (m : ℝ) ^ (1 / 8 : ℝ) * (m : ℝ)⁻¹
      ≤ ∑ m ∈ Finset.Icc 1 L, (L : ℝ) ^ (1 / 8 : ℝ) * (m : ℝ)⁻¹ := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        have hm0 : (0 : ℝ) < (m : ℝ) := by
          have := (Finset.mem_Icc.mp hm).1
          exact_mod_cast this
        have hmL : (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hm0.le hmL (by norm_num))
          (by positivity)
    _ = (L : ℝ) ^ (1 / 8 : ℝ) * ∑ m ∈ Finset.Icc 1 L, (m : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
    _ = (L : ℝ) ^ (1 / 8 : ℝ) * LeanLab.HeathBrown1985.Hn L := by
        rw [LeanLab.HeathBrown1985.Hn]
    _ ≤ (L : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log L) :=
        mul_le_mul_of_nonneg_left (LeanLab.HeathBrown1985.Hn_le L) hLp
    _ = (1 + Real.log L) * (L : ℝ) ^ (1 / 8 : ℝ) := by ring
/-- The `q`-sum against `A_q(N; χ₀, χ₀)`, bounded by `M^{1/8}(1 + log M) d(N)`. -/
private lemma sum_norm_Aq_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N M : ℕ), 1 ≤ N →
      ∑ q ∈ Finset.range M, ((q + 1 : ℕ) : ℝ) * ‖Aq chi1 chi1 (N : ℤ) (q + 1)‖
        ≤ C * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ) * (N.divisors.card : ℝ) := by
  obtain ⟨K1, hK1pos, hK1⟩ := totient_rpow_bound (t := 1 / 16) (by norm_num)
  refine ⟨K1, hK1pos.le, fun N M hN => ?_⟩
  have hcoef : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) / (Nat.totient k : ℝ) ^ 2 ≤ K1 * (k : ℝ) ^ (-(7 / 8) : ℝ) := by
    intro k hk
    have h := hK1 k hk 1
    rwa [Real.rpow_one, show (1 : ℝ) - 2 + 2 * (1 / 16) = -(7 / 8) by norm_num] at h
  rcases Nat.eq_zero_or_pos M with hM0 | hM1
  · subst hM0
    have hz : (0 : ℝ) ^ (1 / 8 : ℝ) = 0 := Real.zero_rpow (show (1 / 8 : ℝ) ≠ 0 by norm_num)
    simp [hz]
  have hterm : ∀ q ∈ Finset.range M,
      ((q + 1 : ℕ) : ℝ) * ‖Aq chi1 chi1 (N : ℤ) (q + 1)‖
        ≤ ∑ e ∈ N.divisors,
            (if e ∣ q + 1 then (e : ℝ) * (((q + 1 : ℕ) : ℝ) / (Nat.totient (q + 1) : ℝ) ^ 2)
              else 0) := by
    intro q _
    haveI : NeZero (q + 1) := ⟨by omega⟩
    have hAq : ‖Aq chi1 chi1 (N : ℤ) (q + 1)‖
        ≤ (∑ e ∈ N.divisors, (if e ∣ q + 1 then (e : ℝ) else 0))
            / (Nat.totient (q + 1) : ℝ) ^ 2 := by
      rw [Aq_chi1_chi1]
      have hk0 : (0 : ℝ) < (Nat.totient (q + 1) : ℝ) := by
        have h := Nat.totient_pos.mpr (by omega : 0 < q + 1)
        exact_mod_cast h
      have hcast : ((ArithmeticFunction.moebius (q + 1) : ℤ) : ℂ)
          = ((((ArithmeticFunction.moebius (q + 1) : ℤ)) : ℝ) : ℂ) := by push_cast; ring
      have hmu : ‖((ArithmeticFunction.moebius (q + 1) : ℤ) : ℂ) ^ 2‖ ≤ 1 := by
        rw [norm_pow, hcast, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |((ArithmeticFunction.moebius (q + 1) : ℤ) : ℝ)| ≤ 1 := by
          have h2 := abs_moebius_le_one (n := q + 1)
          rw [← Int.cast_abs]
          exact_mod_cast h2
        have h3 : |((ArithmeticFunction.moebius (q + 1) : ℤ) : ℝ)| ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        simpa using h3
      have hram : ‖ramanujan (q + 1) (N : ℤ)‖
          ≤ ∑ e ∈ N.divisors, (if e ∣ q + 1 then (e : ℝ) else 0) := by
        rw [ramanujan_eq_re, Complex.norm_real, Real.norm_eq_abs]
        exact cN_abs_le_dvd N (q + 1) hN
      have hden : ‖(Nat.totient (q + 1) : ℂ) ^ 2‖ = (Nat.totient (q + 1) : ℝ) ^ 2 := by
        rw [norm_pow]
        congr 1
        rw [show ((Nat.totient (q + 1) : ℕ) : ℂ)
            = (((Nat.totient (q + 1) : ℕ) : ℝ) : ℂ) from by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [norm_div, hden]
      have hnum : ‖(ArithmeticFunction.moebius (q + 1) : ℂ) ^ 2 * ramanujan (q + 1) (N : ℤ)‖
          ≤ ∑ e ∈ N.divisors, (if e ∣ q + 1 then (e : ℝ) else 0) := by
        rw [norm_mul]
        simpa using mul_le_mul hmu hram (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      have hk0sq : (0 : ℝ) < (Nat.totient (q + 1) : ℝ) ^ 2 := by positivity
      exact div_le_div_of_nonneg_right hnum hk0sq.le
    have hk0 : (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by positivity
    refine (mul_le_mul_of_nonneg_left hAq hk0).trans (le_of_eq ?_)
    rw [show ((q + 1 : ℕ) : ℝ) * ((∑ e ∈ N.divisors, (if e ∣ q + 1 then (e : ℝ) else 0))
          / (Nat.totient (q + 1) : ℝ) ^ 2)
        = (∑ e ∈ N.divisors, (if e ∣ q + 1 then (e : ℝ) else 0))
          * (((q + 1 : ℕ) : ℝ) / (Nat.totient (q + 1) : ℝ) ^ 2) from by ring,
      Finset.sum_mul]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases h : e ∣ q + 1 <;> simp only [h, if_true, if_false] <;> ring
  have hswap : ∑ q ∈ Finset.range M,
        ∑ e ∈ N.divisors,
          (if e ∣ q + 1 then (e : ℝ) * (((q + 1 : ℕ) : ℝ) / (Nat.totient (q + 1) : ℝ) ^ 2)
            else 0)
      = ∑ e ∈ N.divisors, (e : ℝ) *
          ∑ k ∈ (Finset.Icc 1 M).filter (fun k => e ∣ k),
            (k : ℝ) / (Nat.totient k : ℝ) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [← Finset.sum_filter, Finset.mul_sum,
      ← sum_range_filter_succ_dvd M e (fun k => (e : ℝ) * ((k : ℝ) / (Nat.totient k : ℝ) ^ 2))]
  have hper : ∀ e ∈ N.divisors, (e : ℝ) *
      ∑ k ∈ (Finset.Icc 1 M).filter (fun k => e ∣ k), (k : ℝ) / (Nat.totient k : ℝ) ^ 2
      ≤ (e : ℝ) * (K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log M)) := by
    intro e he
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    have he0 : 0 < e := he1
    have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
    have hMm : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hMp : (0 : ℝ) ≤ (M : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg hMm _
    have hlogM : (0 : ℝ) ≤ 1 + Real.log M := by
      have h : (0 : ℝ) ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM1)
      linarith
    have hRhspos : (0 : ℝ) ≤ K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log M) := by
      have h2 : (0 : ℝ) ≤ (e : ℝ)⁻¹ := by positivity
      positivity
    refine mul_le_mul_of_nonneg_left ?_ heR.le
    by_cases hMe : e ≤ M
    · have hL1 : 1 ≤ M / e := by
        rw [Nat.le_div_iff_mul_le he0]; simpa using hMe
      have hL0 : (0 : ℝ) < ((M / e : ℕ) : ℝ) := by exact_mod_cast hL1
      have hMeR : ((M / e : ℕ) : ℝ) ≤ (M : ℝ) / (e : ℝ) := Nat.cast_div_le
      rw [sum_filter_dvd_Icc M e he1]
      calc ∑ m ∈ Finset.Icc 1 (M / e), ((e * m : ℕ) : ℝ) / (Nat.totient (e * m) : ℝ) ^ 2
          ≤ ∑ m ∈ Finset.Icc 1 (M / e),
              K1 * (((e * m : ℕ)) : ℝ) ^ (-(7 / 8) : ℝ) := by
            refine Finset.sum_le_sum (fun m hm => ?_)
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have h1 : 1 ≤ e * m :=
              Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
            exact hcoef (e * m) h1
        _ = K1 * (e : ℝ) ^ (-(7 / 8) : ℝ) *
              ∑ i ∈ Finset.Icc 1 (M / e), (i : ℝ) ^ (-(7 / 8) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun m _ => ?_)
            rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg e) (Nat.cast_nonneg m)]
            ring
        _ ≤ K1 * (e : ℝ) ^ (-(7 / 8) : ℝ) *
              ((1 + Real.log ((M / e : ℕ) : ℝ)) * ((M / e : ℕ) : ℝ) ^ (1 / 8 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (sum_rpow_inv_le (M / e) hL1) ?_
            positivity
        _ ≤ K1 * (e : ℝ) ^ (-(7 / 8) : ℝ) *
              ((1 + Real.log ((M / e : ℕ) : ℝ)) * ((M : ℝ) / (e : ℝ)) ^ (1 / 8 : ℝ)) := by
            have hlogMe : (0 : ℝ) ≤ 1 + Real.log ((M / e : ℕ) : ℝ) := by
              have h5 : (1 : ℝ) ≤ ((M / e : ℕ) : ℝ) := by exact_mod_cast hL1
              have h6 : (0 : ℝ) ≤ Real.log ((M / e : ℕ) : ℝ) := Real.log_nonneg h5
              linarith
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine mul_le_mul_of_nonneg_left ?_ hlogMe
            exact Real.rpow_le_rpow (by positivity) hMeR (by norm_num)
        _ = K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log ((M / e : ℕ) : ℝ)) := by
            have hdiv : ((M : ℝ) / (e : ℝ)) ^ (1 / 8 : ℝ)
                = (M : ℝ) ^ (1 / 8 : ℝ) / (e : ℝ) ^ (1 / 8 : ℝ) :=
              Real.div_rpow hMm heR.le (1 / 8)
            have hcomb : (e : ℝ) ^ (-(7 / 8) : ℝ) * ((e : ℝ) ^ (1 / 8 : ℝ))⁻¹ = (e : ℝ)⁻¹ := by
              rw [← Real.rpow_neg heR.le, ← Real.rpow_add heR,
                show (-(7 / 8) : ℝ) + (-(1 / 8)) = -1 by norm_num, Real.rpow_neg heR.le,
                Real.rpow_one]
            rw [hdiv, div_eq_mul_inv]
            calc K1 * (e : ℝ) ^ (-(7 / 8) : ℝ) *
                  ((1 + Real.log ((M / e : ℕ) : ℝ)) *
                    ((M : ℝ) ^ (1 / 8 : ℝ) * ((e : ℝ) ^ (1 / 8 : ℝ))⁻¹))
                = (K1 * ((1 + Real.log ((M / e : ℕ) : ℝ)) * (M : ℝ) ^ (1 / 8 : ℝ))) *
                    ((e : ℝ) ^ (-(7 / 8) : ℝ) * ((e : ℝ) ^ (1 / 8 : ℝ))⁻¹) := by ring
              _ = (K1 * ((1 + Real.log ((M / e : ℕ) : ℝ)) * (M : ℝ) ^ (1 / 8 : ℝ))) *
                    (e : ℝ)⁻¹ := by rw [hcomb]
              _ = K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ)
                    * (1 + Real.log ((M / e : ℕ) : ℝ)) := by ring
        _ ≤ K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log M) := by
            have h1 : Real.log ((M / e : ℕ) : ℝ) ≤ Real.log M := by
              refine Real.log_le_log hL0 ?_
              exact_mod_cast (Nat.div_le_self M e)
            have h2 : (0 : ℝ) ≤ K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ) := by
              have h3 : (0 : ℝ) ≤ (e : ℝ)⁻¹ := by positivity
              positivity
            exact mul_le_mul_of_nonneg_left (by linarith) h2
    · have hempty : (Finset.Icc 1 M).filter (fun k => e ∣ k) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr (fun k hk => ?_)
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk
        obtain ⟨⟨hk1, hk2⟩, m, rfl⟩ := hk
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at hk1
        · have h4 : e ≤ e * m := by
            have h5 : e * 1 ≤ e * m := Nat.mul_le_mul_left e h
            simpa using h5
          omega
      rw [hempty, Finset.sum_empty]
      exact hRhspos
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [hswap]
  refine (Finset.sum_le_sum hper).trans (le_of_eq ?_)
  calc ∑ e ∈ N.divisors,
        (e : ℝ) * (K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log M))
      = ∑ _e ∈ N.divisors, (K1 * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ)) := by
        refine Finset.sum_congr rfl (fun e he => ?_)
        have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
        have heR : (e : ℝ) ≠ 0 := by positivity
        rw [show (e : ℝ) * (K1 * (e : ℝ)⁻¹ * (M : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log M))
            = ((e : ℝ) * (e : ℝ)⁻¹) * (K1 * (M : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log M)) by ring,
          mul_inv_cancel₀ heR, one_mul]
        ring
    _ = K1 * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ) * (N.divisors.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        try ring

/-- LEAF: display 7.20 page 29, Lemma 7.6, at `ρ₁ = ρ₂ = 1`, with `B_φ(1, 1) = 1` from
display 7.1 page 26, inserted into the pole pole sum of page 28. Class MEDIUM. Pointwise
`I_q^φ(N; 1, 1) = N B_φ(1, 1) + O_A(N ^ (-A))` for `1 ≤ T_q ≤ N`; the error times
`Σ_{q ≤ R} |A_q(N; χ₀, χ₀)|` is small in mean square. -/
private theorem leaf_pole_integral_S10 (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖polePoleS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          (N : ℂ) * ∑ q ∈ Finset.range ⌊(X : ℝ) ^ ϑ⌋₊, Aq chi1 chi1 N (q + 1)‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  obtain ⟨CE, hCE0, hCE⟩ := iphi_err ϕ G hϕ hG
  obtain ⟨CA, hCA0, hCA⟩ := sum_norm_Aq_le
  refine ⟨(CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5, fun X hX => ?_⟩
  set Tf : ℕ → ℝ := fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * (X : ℝ) * q / (X : ℝ) ^ ϑ with hTf
  set R : ℝ := (X : ℝ) ^ ϑ with hR
  set M : ℕ := ⌊R⌋₊ with hM
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlX : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
  have hR0 : 0 < R := by rw [hR]; exact Real.rpow_pos_of_pos hX0 ϑ
  have hR1 : 1 ≤ R := by rw [hR]; exact Real.one_le_rpow hX1 hϑ0.le
  have hRX : R ≤ (X : ℝ) := by
    have h : R ≤ (X : ℝ) ^ (1 : ℝ) := by
      rw [hR]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    rwa [Real.rpow_one] at h
  have hM1 : 1 ≤ M := by rw [hM]; exact Nat.le_floor (by simpa using hR1)
  have hMR : (M : ℝ) ≤ R := by rw [hM]; exact Nat.floor_le hR0.le
  have hMRX : (M : ℝ) ≤ (X : ℝ) := le_trans hMR hRX
  have hTfk : ∀ q : ℕ, Tf q = R ^ (-(1 / 4) : ℝ) * (X : ℝ) * (q : ℝ) / R := by
    intro q; rw [hTf]
  have hTfmul : ∀ q : ℕ, Tf (q + 1) = (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) * ((q + 1 : ℕ) : ℝ) := by
    intro q; rw [hTfk]; push_cast; ring
  have hcval : R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R = (X : ℝ) ^ (1 - 5 * ϑ / 4) := by
    have e1 : R ^ (-(1 / 4) : ℝ) = (X : ℝ) ^ (ϑ * (-(1 / 4))) := by
      rw [hR]; exact (Real.rpow_mul hX0.le ϑ (-(1 / 4))).symm
    have e2 : (X : ℝ) / R = (X : ℝ) ^ (1 - ϑ) := by
      rw [hR, Real.rpow_sub hX0, Real.rpow_one]
    have e3 : R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R = R ^ (-(1 / 4) : ℝ) * ((X : ℝ) / R) := by ring
    rw [e3, e1, e2, ← Real.rpow_add hX0]
    congr 1
    ring
  have hbase : (1 : ℝ) ≤ R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R := by
    rw [hcval]; exact Real.one_le_rpow hX1 (by linarith)
  have hT1 : ∀ q : ℕ, 1 ≤ Tf (q + 1) := by
    intro q
    rw [hTfmul]
    have hq : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le q)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) * ((q + 1 : ℕ) : ℝ) :=
          mul_le_mul hbase hq (by norm_num) (le_trans (by norm_num) hbase)
  have hpoint : ∀ N ∈ Finset.Icc 1 X,
      polePoleS10 ϕ G N R Tf - (N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 N (q + 1)
        = ∑ q ∈ Finset.range M,
            Aq chi1 chi1 (N : ℤ) (q + 1) * (Iphi ϕ G (N : ℝ) (Tf (q + 1)) 1 1 - (N : ℂ)) := by
    intro N _
    rw [hM]
    unfold polePoleS10
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun q _ => by ring)
  have hNbound : ∀ N ∈ Finset.Icc 1 X,
      ‖polePoleS10 ϕ G N R Tf - (N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 N (q + 1)‖
        ≤ (CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
            (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ) * (N.divisors.card : ℝ)) := by
    intro N hN
    have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hN).1
    rw [hpoint N hN]
    calc ‖∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) *
          (Iphi ϕ G (N : ℝ) (Tf (q + 1)) 1 1 - (N : ℂ))‖
        ≤ ∑ q ∈ Finset.range M, ‖Aq chi1 chi1 (N : ℤ) (q + 1) *
            (Iphi ϕ G (N : ℝ) (Tf (q + 1)) 1 1 - (N : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ Finset.range M, ‖Aq chi1 chi1 (N : ℤ) (q + 1)‖ * (CE * Tf (q + 1)) := by
          refine Finset.sum_le_sum (fun q _ => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hCE N (Tf (q + 1)) hN1 (hT1 q)) (norm_nonneg _)
      _ = (CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
            ∑ q ∈ Finset.range M, ((q + 1 : ℕ) : ℝ) * ‖Aq chi1 chi1 (N : ℤ) (q + 1)‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          rw [hTfmul]; ring
      _ ≤ (CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
            (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ) * (N.divisors.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (hCA N M hN1) (by positivity)
  have hsum : ∑ N ∈ Finset.Icc 1 X,
      ‖polePoleS10 ϕ G N R Tf - (N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 N (q + 1)‖ ^ 2
      ≤ ((CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
          (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ))) ^ 2 *
        ∑ N ∈ Finset.Icc 1 X, ((N.divisors.card : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun N hN => ?_)
    have h1 := hNbound N hN
    have h2 : (0 : ℝ) ≤ ‖polePoleS10 ϕ G N R Tf -
        (N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 N (q + 1)‖ := norm_nonneg _
    calc ‖polePoleS10 ϕ G N R Tf - (N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 N (q + 1)‖ ^ 2
        ≤ ((CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
            (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ) * (N.divisors.card : ℝ))) ^ 2 :=
          pow_le_pow_left₀ h2 h1 2
      _ = ((CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
            (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ))) ^ 2 *
            ((N.divisors.card : ℝ)) ^ 2 := by ring
  have hd2 : ∑ N ∈ Finset.Icc 1 X, ((N.divisors.card : ℝ)) ^ 2
      ≤ (X : ℝ) * (1 + Real.log X) ^ 3 := by
    have h := LeanLab.HeathBrown1985.sum_sq_divisors_le X
    have hH : LeanLab.HeathBrown1985.Hn X ≤ 1 + Real.log X := LeanLab.HeathBrown1985.Hn_le X
    have hH0 : (0 : ℝ) ≤ LeanLab.HeathBrown1985.Hn X := LeanLab.HeathBrown1985.Hn_nonneg X
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH0 hH 3) (by positivity))
  have hstep1 : ∑ N ∈ Finset.Icc 1 X,
      ‖polePoleS10 ϕ G N R Tf - (N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 N (q + 1)‖ ^ 2
      ≤ ((CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
          (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ))) ^ 2 *
        ((X : ℝ) * (1 + Real.log X) ^ 3) :=
    hsum.trans (mul_le_mul_of_nonneg_left hd2 (by positivity))
  have hlogM : Real.log (M : ℝ) ≤ Real.log (X : ℝ) := by
    have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    exact Real.log_le_log hM0 hMRX
  have hM18 : ((M : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (M : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M)]
    congr 1
    push_cast
    ring
  have hR14 : R ^ (1 / 4 : ℝ) = (X : ℝ) ^ (ϑ / 4) := by
    rw [hR, ← Real.rpow_mul hX0.le]
    congr 1
    ring
  have hc2 : (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) ^ 2 = (X : ℝ) ^ (2 - 5 * ϑ / 2) := by
    rw [hcval, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    congr 1
    push_cast
    ring
  have hcomb : (X : ℝ) ^ (2 - 5 * ϑ / 2) * R ^ (1 / 4 : ℝ) * (X : ℝ)
      = (X : ℝ) ^ (3 - 9 * ϑ / 4) := by
    rw [hR14]
    calc (X : ℝ) ^ (2 - 5 * ϑ / 2) * (X : ℝ) ^ (ϑ / 4) * (X : ℝ)
        = (X : ℝ) ^ (2 - 5 * ϑ / 2) * ((X : ℝ) ^ (ϑ / 4) * (X : ℝ) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]
            ring
      _ = (X : ℝ) ^ (2 - 5 * ϑ / 2) * (X : ℝ) ^ (ϑ / 4 + 1) := by
            rw [← Real.rpow_add hX0]
      _ = (X : ℝ) ^ ((2 - 5 * ϑ / 2) + (ϑ / 4 + 1)) := by
            rw [← Real.rpow_add hX0]
      _ = (X : ℝ) ^ (3 - 9 * ϑ / 4) := by
            congr 1
            ring
  have hlogb : (1 + Real.log X) ^ 5 ≤ (1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5 := by
    have h1 : 1 + Real.log X ≤ (1 + (Real.log 2)⁻¹) * Real.log X := by
      have h2 : 1 ≤ (Real.log 2)⁻¹ * Real.log X := by
        rw [← div_eq_inv_mul, le_div_iff₀ hl2]; linarith
      nlinarith
    calc (1 + Real.log X) ^ 5 ≤ ((1 + (Real.log 2)⁻¹) * Real.log X) ^ 5 :=
          pow_le_pow_left₀ (by linarith) h1 5
      _ = (1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5 := by rw [mul_pow]
  have hstep2 : ((CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
          (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ))) ^ 2 *
        ((X : ℝ) * (1 + Real.log X) ^ 3)
      ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (3 - 9 * ϑ / 4) * (1 + Real.log X) ^ 5 := by
    have h0 : (0 : ℝ) ≤ (CE * CA) ^ 2 := by positivity
    have hA : (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) ^ 2 ≤ (X : ℝ) ^ (2 - 5 * ϑ / 2) := le_of_eq hc2
    have hlogM1 : (0 : ℝ) ≤ 1 + Real.log M := by
      have h : (0 : ℝ) ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM1)
      linarith
    have hB : (1 + Real.log M) ^ 2 ≤ (1 + Real.log X) ^ 2 :=
      pow_le_pow_left₀ hlogM1 (by linarith) 2
    have hC : ((M : ℝ) ^ (1 / 8 : ℝ)) ^ 2 ≤ R ^ (1 / 4 : ℝ) := by
      rw [hM18]
      exact Real.rpow_le_rpow (Nat.cast_nonneg M) hMR (by norm_num)
    have h1 : (CE * CA) ^ 2 * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) ^ 2
        ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (2 - 5 * ϑ / 2) := mul_le_mul_of_nonneg_left hA h0
    have h2 : (CE * CA) ^ 2 * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) ^ 2 * (1 + Real.log M) ^ 2
        ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (2 - 5 * ϑ / 2) * (1 + Real.log X) ^ 2 :=
      mul_le_mul h1 hB (by positivity) (by positivity)
    have h3 : (CE * CA) ^ 2 * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) ^ 2 * (1 + Real.log M) ^ 2
          * ((M : ℝ) ^ (1 / 8 : ℝ)) ^ 2
        ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (2 - 5 * ϑ / 2) * (1 + Real.log X) ^ 2 * R ^ (1 / 4 : ℝ) :=
      mul_le_mul h2 hC (by positivity) (by positivity)
    have h4 : (CE * CA) ^ 2 * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) ^ 2 * (1 + Real.log M) ^ 2
          * ((M : ℝ) ^ (1 / 8 : ℝ)) ^ 2 * ((X : ℝ) * (1 + Real.log X) ^ 3)
        ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (2 - 5 * ϑ / 2) * (1 + Real.log X) ^ 2 * R ^ (1 / 4 : ℝ)
          * ((X : ℝ) * (1 + Real.log X) ^ 3) :=
      mul_le_mul h3 (le_refl _) (by positivity) (by positivity)
    calc ((CE * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R)) *
          (CA * (1 + Real.log M) * (M : ℝ) ^ (1 / 8 : ℝ))) ^ 2 *
        ((X : ℝ) * (1 + Real.log X) ^ 3)
        = (CE * CA) ^ 2 * (R ^ (-(1 / 4) : ℝ) * (X : ℝ) / R) ^ 2 * (1 + Real.log M) ^ 2
          * ((M : ℝ) ^ (1 / 8 : ℝ)) ^ 2 * ((X : ℝ) * (1 + Real.log X) ^ 3) := by ring
      _ ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (2 - 5 * ϑ / 2) * (1 + Real.log X) ^ 2 * R ^ (1 / 4 : ℝ)
          * ((X : ℝ) * (1 + Real.log X) ^ 3) := h4
      _ = (CE * CA) ^ 2 * (X : ℝ) ^ (2 - 5 * ϑ / 2) * (1 + Real.log X) ^ 2 * R ^ (1 / 4 : ℝ)
          * ((X : ℝ) * (1 + Real.log X) ^ 3) := rfl
      _ = (CE * CA) ^ 2 * ((X : ℝ) ^ (2 - 5 * ϑ / 2) * R ^ (1 / 4 : ℝ) * (X : ℝ)) *
            ((1 + Real.log X) ^ 2 * (1 + Real.log X) ^ 3) := by ring
      _ = (CE * CA) ^ 2 * (X : ℝ) ^ (3 - 9 * ϑ / 4) * (1 + Real.log X) ^ 5 := by
          rw [hcomb, ← pow_add]
  have hstep3 : (CE * CA) ^ 2 * (X : ℝ) ^ (3 - 9 * ϑ / 4) * (1 + Real.log X) ^ 5
      ≤ (CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5 * (X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5 := by
    have h0 : (0 : ℝ) ≤ (CE * CA) ^ 2 := by positivity
    have h1 : (X : ℝ) ^ (3 - 9 * ϑ / 4) ≤ (X : ℝ) ^ (3 - ϑ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have ha : (CE * CA) ^ 2 * (X : ℝ) ^ (3 - 9 * ϑ / 4) ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (3 - ϑ) :=
      mul_le_mul_of_nonneg_left h1 h0
    have hb : (CE * CA) ^ 2 * (X : ℝ) ^ (3 - 9 * ϑ / 4) * (1 + Real.log X) ^ 5
        ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (3 - ϑ) *
            ((1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5) :=
      mul_le_mul ha hlogb (by positivity) (by positivity)
    calc (CE * CA) ^ 2 * (X : ℝ) ^ (3 - 9 * ϑ / 4) * (1 + Real.log X) ^ 5
        ≤ (CE * CA) ^ 2 * (X : ℝ) ^ (3 - ϑ) *
            ((1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5) := hb
      _ = (CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5 * (X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5 := by
          ring
  have hstep4 : (CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5 * (X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5
      ≤ (CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5 *
          ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * (Real.log X) ^ 5 := by
    have h0 : (0 : ℝ) ≤ (CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5 := by positivity
    have h1 : (X : ℝ) ^ (3 - ϑ) ≤ (X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ) :=
      le_add_of_nonneg_right (Real.rpow_nonneg hX0.le _)
    have h3 : (CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5 * (X : ℝ) ^ (3 - ϑ)
        ≤ (CE * CA) ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5 *
            ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 h0
    exact mul_le_mul h3 (le_refl _) (by positivity) (by positivity)
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))


/-- LEAF: the tail `q > R` of the singular series in the main term `N 𝔖(N)` of display 7.17
page 28, with `A_q(N; χ₀, χ₀) = μ(q)² c_q(N) / φ(q)²` from display 6.4 page 23 and the
singular series 2.9 page 6. Class MEDIUM. -/
private theorem leaf_singular_tail_S10 (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖(N : ℂ) * ∑ q ∈ Finset.range ⌊(X : ℝ) ^ ϑ⌋₊, Aq chi1 chi1 N (q + 1) -
          N * singular N‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  obtain ⟨K, hKpos, hK⟩ := singular_tail_cut ϑ hϑ0
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨K ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5, fun X hX => ?_⟩
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hX)
  have hX0 : (0 : ℝ) < X := by linarith
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hpX : ∀ a : ℝ, (0 : ℝ) ≤ (X : ℝ) ^ a := fun a => Real.rpow_nonneg (by positivity) a
  have hlX : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
  have hlX0 : 0 < Real.log X := lt_of_lt_of_le hl2 hlX
  have hlog1 : (1 : ℝ) ≤ 1 + Real.log X := by linarith
  set M : ℕ := ⌊(X : ℝ) ^ ϑ⌋₊ with hM
  set D : ℝ := K * (X : ℝ) ^ (-(3 / 4) * ϑ) with hD
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hIcc : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  -- the `A_q` sum is the cast of the real truncation of the singular series
  have hsumEq : ∀ N : ℕ, (∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1)) =
      (((∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
        (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) : ℝ) : ℂ) := by
    intro N
    have hterm : ∀ q : ℕ, Aq chi1 chi1 (N : ℤ) (q + 1) =
        ((((ArithmeticFunction.moebius (q + 1) : ℤ) : ℝ) ^ 2 / (Nat.totient (q + 1) : ℝ) ^ 2 *
          (ramanujan (q + 1) (N : ℤ)).re : ℝ) : ℂ) := by
      intro q
      rw [Aq_chi1_chi1, ramanujan_eq_re]
      push_cast
      simp only [Complex.ofReal_re]
      ring
    rw [Finset.sum_congr rfl (fun q _ => hterm q), ← Complex.ofReal_sum]
    congr 1
    have step : (∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
        (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) =
        ∑ q ∈ Finset.range M, ((ArithmeticFunction.moebius (q + 1) : ℤ) : ℝ) ^ 2 /
          (Nat.totient (q + 1) : ℝ) ^ 2 * (ramanujan (q + 1) (N : ℤ)).re := by
      rw [hIcc, Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl (fun q _ => by rw [add_comm])
    rw [step]
  -- pointwise bound
  have hpoint : ∀ N ∈ Finset.Icc 1 X,
      ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
        (N : ℂ) * (singular N : ℂ)‖ ≤ (N : ℝ) * D * (N.divisors.card : ℝ) := by
    intro N hN
    have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hN).1
    have hb := hK X hX N hN1
    rw [hsumEq N]
    have hcast : ((N : ℂ) * (((∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
          (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) : ℝ) : ℂ) -
          (N : ℂ) * ((singular N : ℝ) : ℂ)) =
        (((N : ℝ) * (∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
          (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) - (N : ℝ) * singular N : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs,
      show |(N : ℝ) * (∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
          (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) - (N : ℝ) * singular N| =
        (N : ℝ) * |(∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
          (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) - singular N| from by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]]
    rw [hD]
    calc (N : ℝ) * |(∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) ^ 2 /
          (Nat.totient k : ℝ) ^ 2 * (ramanujan k (N : ℤ)).re) - singular N|
        ≤ (N : ℝ) * (K * (X : ℝ) ^ (-(3 / 4) * ϑ) * (N.divisors.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (N : ℝ) * (K * (X : ℝ) ^ (-(3 / 4) * ϑ)) * (N.divisors.card : ℝ) := by ring
  -- summation
  have hsum_le : ∑ N ∈ Finset.Icc 1 X,
      ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
        (N : ℂ) * (singular N : ℂ)‖ ^ 2 ≤
      (K ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5) *
        ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
    have hd2 : ∑ N ∈ Finset.Icc 1 X, ((N.divisors.card : ℝ)) ^ 2 ≤
        (X : ℝ) * (1 + Real.log X) ^ 3 := by
      have h := LeanLab.HeathBrown1985.sum_sq_divisors_le X
      have hH : (LeanLab.HeathBrown1985.Hn X) ≤ 1 + Real.log X :=
        LeanLab.HeathBrown1985.Hn_le X
      have hH0 : (0 : ℝ) ≤ LeanLab.HeathBrown1985.Hn X := LeanLab.HeathBrown1985.Hn_nonneg X
      refine h.trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH0 hH 3) (by positivity)
    have hstep1 : ∑ N ∈ Finset.Icc 1 X,
        ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
          (N : ℂ) * (singular N : ℂ)‖ ^ 2 ≤
        ∑ N ∈ Finset.Icc 1 X, (((X : ℝ) * D) * (N.divisors.card : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum (fun N hN => ?_)
      have h1 := hpoint N hN
      have h2 : (0 : ℝ) ≤ ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
          (N : ℂ) * (singular N : ℂ)‖ := norm_nonneg _
      have hNle : (N : ℝ) ≤ X := by exact_mod_cast (Finset.mem_Icc.mp hN).2
      have hd0 : (0 : ℝ) ≤ (N.divisors.card : ℝ) := by positivity
      have h3 : (N : ℝ) * D * (N.divisors.card : ℝ) ≤ ((X : ℝ) * D) * (N.divisors.card : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hd0
        exact mul_le_mul_of_nonneg_right hNle hD0
      calc ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
            (N : ℂ) * (singular N : ℂ)‖ ^ 2
          ≤ ((N : ℝ) * D * (N.divisors.card : ℝ)) ^ 2 := by
            exact pow_le_pow_left₀ h2 h1 2
        _ ≤ (((X : ℝ) * D) * (N.divisors.card : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h3 2
    have hstep2 : ∑ N ∈ Finset.Icc 1 X, (((X : ℝ) * D) * (N.divisors.card : ℝ)) ^ 2 =
        (X : ℝ) ^ 2 * D ^ 2 * ∑ N ∈ Finset.Icc 1 X, ((N.divisors.card : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun N _ => ?_)
      ring
    -- the powers
    have hXD : (X : ℝ) ^ 2 * D ^ 2 = K ^ 2 * (X : ℝ) ^ (2 - 3 / 2 * ϑ) := by
      rw [hD]
      have h1 : ((X : ℝ) ^ (-(3 / 4) * ϑ)) ^ 2 = (X : ℝ) ^ (2 * (-(3 / 4) * ϑ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
        congr 1
        push_cast
        ring
      have h2 : (X : ℝ) ^ 2 * (X : ℝ) ^ (2 * (-(3 / 4) * ϑ)) =
          (X : ℝ) ^ (2 - 3 / 2 * ϑ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hX0]
        congr 1
        push_cast
        ring
      calc (X : ℝ) ^ 2 * (K * (X : ℝ) ^ (-(3 / 4) * ϑ)) ^ 2
          = (X : ℝ) ^ 2 * (K ^ 2 * ((X : ℝ) ^ (-(3 / 4) * ϑ)) ^ 2) := by ring
        _ = (X : ℝ) ^ 2 * (K ^ 2 * (X : ℝ) ^ (2 * (-(3 / 4) * ϑ))) := by rw [h1]
        _ = K ^ 2 * ((X : ℝ) ^ 2 * (X : ℝ) ^ (2 * (-(3 / 4) * ϑ))) := by ring
        _ = K ^ 2 * (X : ℝ) ^ (2 - 3 / 2 * ϑ) := by rw [h2]
    have hlogb : (1 + Real.log X) ^ 3 ≤ (1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5 := by
      have h1 : 1 + Real.log X ≤ (1 + (Real.log 2)⁻¹) * Real.log X := by
        have h2 : 1 ≤ (Real.log 2)⁻¹ * Real.log X := by
          rw [← div_eq_inv_mul, le_div_iff₀ hl2]
          linarith
        nlinarith
      have h3 : (1 + Real.log X) ^ 3 ≤ (1 + Real.log X) ^ 5 := by
        have : (1 + Real.log X) ^ 5 = (1 + Real.log X) ^ 3 * (1 + Real.log X) ^ 2 := by ring
        rw [this]
        have h4 : (1 : ℝ) ≤ (1 + Real.log X) ^ 2 := by nlinarith
        exact le_mul_of_one_le_right (by positivity) h4
      calc (1 + Real.log X) ^ 3 ≤ (1 + Real.log X) ^ 5 := h3
        _ ≤ ((1 + (Real.log 2)⁻¹) * Real.log X) ^ 5 := pow_le_pow_left₀ (by linarith) h1 5
        _ = (1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5 := by rw [mul_pow]
    have hXpow : (X : ℝ) ^ (2 - 3 / 2 * ϑ) * (X : ℝ) = (X : ℝ) ^ (3 - 3 / 2 * ϑ) := by
      rw [show (3 : ℝ) - 3 / 2 * ϑ = (2 - 3 / 2 * ϑ) + 1 by ring, Real.rpow_add hX0,
        Real.rpow_one]
    have hXpow2 : (X : ℝ) ^ (3 - 3 / 2 * ϑ) ≤ (X : ℝ) ^ (3 - ϑ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hXpow0 : (0 : ℝ) ≤ (X : ℝ) ^ (3 - 3 / 2 * ϑ) := by positivity
    calc ∑ N ∈ Finset.Icc 1 X,
        ‖(N : ℂ) * ∑ q ∈ Finset.range M, Aq chi1 chi1 (N : ℤ) (q + 1) -
          (N : ℂ) * (singular N : ℂ)‖ ^ 2
        ≤ ∑ N ∈ Finset.Icc 1 X, (((X : ℝ) * D) * (N.divisors.card : ℝ)) ^ 2 := hstep1
      _ = (X : ℝ) ^ 2 * D ^ 2 * ∑ N ∈ Finset.Icc 1 X, ((N.divisors.card : ℝ)) ^ 2 := hstep2
      _ ≤ (X : ℝ) ^ 2 * D ^ 2 * ((X : ℝ) * (1 + Real.log X) ^ 3) := by
          apply mul_le_mul_of_nonneg_left hd2
          exact mul_nonneg (by positivity) (by positivity)
      _ = K ^ 2 * ((X : ℝ) ^ (2 - 3 / 2 * ϑ) * (X : ℝ)) * (1 + Real.log X) ^ 3 := by
          rw [hXD]; ring
      _ = K ^ 2 * (X : ℝ) ^ (3 - 3 / 2 * ϑ) * (1 + Real.log X) ^ 3 := by rw [hXpow]
      _ ≤ K ^ 2 * (X : ℝ) ^ (3 - ϑ) * ((1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5) := by
          have h1 : K ^ 2 * (X : ℝ) ^ (3 - 3 / 2 * ϑ) ≤ K ^ 2 * (X : ℝ) ^ (3 - ϑ) :=
            mul_le_mul_of_nonneg_left hXpow2 (by positivity)
          have h2 : (0 : ℝ) ≤ (1 + Real.log X) ^ 3 := by positivity
          have h3 : (0 : ℝ) ≤ K ^ 2 * (X : ℝ) ^ (3 - ϑ) :=
            mul_nonneg (by positivity) (hpX _)
          calc K ^ 2 * (X : ℝ) ^ (3 - 3 / 2 * ϑ) * (1 + Real.log X) ^ 3
              ≤ (K ^ 2 * (X : ℝ) ^ (3 - ϑ)) * (1 + Real.log X) ^ 3 :=
                mul_le_mul_of_nonneg_right h1 h2
            _ ≤ (K ^ 2 * (X : ℝ) ^ (3 - ϑ)) *
                  ((1 + (Real.log 2)⁻¹) ^ 5 * (Real.log X) ^ 5) :=
                mul_le_mul_of_nonneg_left hlogb h3
      _ = (K ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5) * (X : ℝ) ^ (3 - ϑ) * (Real.log X) ^ 5 := by ring
      _ ≤ (K ^ 2 * (1 + (Real.log 2)⁻¹) ^ 5) *
            ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * (Real.log X) ^ 5 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_add_of_nonneg_right (hpX _)
  exact hsum_le

/-- Assembly of `leaf_pole_pole_S10` from the two pole lemmas, by
`P - N 𝔖 = (P - N Σ_q A_q) + (N Σ_q A_q - N 𝔖)`. -/
private theorem pole_pole_assembly_S10 (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖polePoleS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          N * singular N‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  obtain ⟨C₁, h₁⟩ := leaf_pole_integral_S10 ϕ G hϕ hG ϑ hϑ0 hϑ
  obtain ⟨C₂, h₂⟩ := leaf_singular_tail_S10 ϑ hϑ0 hϑ
  refine ⟨2 * (C₁ + C₂), fun X hX => ?_⟩
  set A : ℕ → ℂ := fun N => polePoleS10 ϕ G N ((X : ℝ) ^ ϑ)
      (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
        (N : ℂ) * ∑ q ∈ Finset.range ⌊(X : ℝ) ^ ϑ⌋₊, Aq chi1 chi1 N (q + 1) with hA
  set B : ℕ → ℂ := fun N => (N : ℂ) * ∑ q ∈ Finset.range ⌊(X : ℝ) ^ ϑ⌋₊, Aq chi1 chi1 N (q + 1) -
        (((N : ℝ) * singular N : ℝ) : ℂ) with hB
  have hAs : ∑ N ∈ Finset.Icc 1 X, ‖A N‖ ^ 2 ≤
      C₁ * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
    simpa [hA] using h₁ X hX
  have hBs : ∑ N ∈ Finset.Icc 1 X, ‖B N‖ ^ 2 ≤
      C₂ * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
    simpa [hB] using h₂ X hX
  have hkey : ∀ N : ℕ,
      polePoleS10 ϕ G N ((X : ℝ) ^ ϑ)
          (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) - N * singular N =
        A N + B N := by
    intro N
    rw [hA, hB]
    push_cast
    ring
  calc ∑ N ∈ Finset.Icc 1 X,
        ‖polePoleS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) - N * singular N‖ ^ 2
      = ∑ N ∈ Finset.Icc 1 X, ‖A N + B N‖ ^ 2 := by
        refine Finset.sum_congr rfl fun N _ => ?_
        rw [hkey N]
    _ ≤ ∑ N ∈ Finset.Icc 1 X, 2 * (‖A N‖ ^ 2 + ‖B N‖ ^ 2) := by
        refine Finset.sum_le_sum fun N _ => ?_
        nlinarith [norm_add_le (A N) (B N), norm_nonneg (A N), norm_nonneg (B N),
          norm_nonneg (A N + B N), sq_nonneg (‖A N‖ - ‖B N‖)]
    _ = 2 * (∑ N ∈ Finset.Icc 1 X, ‖A N‖ ^ 2 + ∑ N ∈ Finset.Icc 1 X, ‖B N‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * (C₁ * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 +
          C₂ * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5) := by
        nlinarith [hAs, hBs]
    _ = 2 * (C₁ + C₂) * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
        ring

/-- LEAF: the main term `N 𝔖(N)` of display 7.17, page 28, from the pole pole sum by display
7.20 page 29 at `ρ₁ = ρ₂ = 1` with `B_φ(1, 1) = 1` by 7.1, and the tail `q > R` of the
singular series. Class MEDIUM. -/
theorem leaf_pole_pole_S10 (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖polePoleS10 ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          N * singular N‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  exact pole_pole_assembly_S10 ϕ G hϕ hG ϑ hϑ0 hϑ

/-! ## Mechanical steps, PROVED -/

/-- `‖a + b + c + d‖ ^ 2 ≤ 4 (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2)`. PROVED. -/
theorem norm_add4_sq_le_S10 (a b c d : ℂ) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    calc ‖a + b + c + d‖ ≤ ‖a + b + c‖ + ‖d‖ := norm_add_le _ _
      _ ≤ ‖a + b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_add_le _ _
  have h0 : 0 ≤ ‖a + b + c + d‖ := norm_nonneg _
  have hsq : ‖a + b + c + d‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 := by
    rw [pow_two, pow_two]; exact mul_le_mul h h h0 (by positivity)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

/-- Abstract four term mean square addition: if each of `f₁, f₂, f₃, f₄` has mean square at
most `Cᵢ B X`, so does their sum with constant `4 (C₁ + C₂ + C₃ + C₄)`. PROVED. -/
theorem ms_add4_S10 (f₁ f₂ f₃ f₄ : ℕ → ℕ → ℂ) (B : ℕ → ℝ)
    (h₁ : ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∑ N ∈ Finset.Icc 1 X, ‖f₁ X N‖ ^ 2 ≤ C * B X)
    (h₂ : ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∑ N ∈ Finset.Icc 1 X, ‖f₂ X N‖ ^ 2 ≤ C * B X)
    (h₃ : ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∑ N ∈ Finset.Icc 1 X, ‖f₃ X N‖ ^ 2 ≤ C * B X)
    (h₄ : ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∑ N ∈ Finset.Icc 1 X, ‖f₄ X N‖ ^ 2 ≤ C * B X) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X, ‖f₁ X N + f₂ X N + f₃ X N + f₄ X N‖ ^ 2 ≤ C * B X := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  obtain ⟨C₃, h₃⟩ := h₃
  obtain ⟨C₄, h₄⟩ := h₄
  refine ⟨4 * (C₁ + C₂ + C₃ + C₄), fun X hX => ?_⟩
  calc ∑ N ∈ Finset.Icc 1 X, ‖f₁ X N + f₂ X N + f₃ X N + f₄ X N‖ ^ 2
      ≤ ∑ N ∈ Finset.Icc 1 X,
          4 * (‖f₁ X N‖ ^ 2 + ‖f₂ X N‖ ^ 2 + ‖f₃ X N‖ ^ 2 + ‖f₄ X N‖ ^ 2) :=
        Finset.sum_le_sum fun N _ => norm_add4_sq_le_S10 _ _ _ _
    _ = 4 * (∑ N ∈ Finset.Icc 1 X, ‖f₁ X N‖ ^ 2 + ∑ N ∈ Finset.Icc 1 X, ‖f₂ X N‖ ^ 2 +
          ∑ N ∈ Finset.Icc 1 X, ‖f₃ X N‖ ^ 2 + ∑ N ∈ Finset.Icc 1 X, ‖f₄ X N‖ ^ 2) := by
        rw [← Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
    _ ≤ 4 * (C₁ * B X + C₂ * B X + C₃ * B X + C₄ * B X) := by
        linarith [h₁ X hX, h₂ X hX, h₃ X hX, h₄ X hX]
    _ = 4 * (C₁ + C₂ + C₃ + C₄) * B X := by ring

/-- Assembly, without sorry: the four leaves give the merged estimate, exactly the statement
of the hypothesis `hmerged` of `leaf_main_iff_zero_pair_S10` and of the conclusion of
`merged_of_prop75_S10`. The pointwise identity is
`I - N 𝔖 - 𝓜 - 𝒵 = (I - E) + (E - E') + (E' - P - 𝓜 - 𝒵) + (P - N 𝔖)`. -/
theorem merged_split_S10 (ϕ G : ℝ → ℝ) (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ0 : 0 < ϑ) (hϑ : ϑ < 4 / 9) :
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖(∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
            bRhat G ((X : ℝ) ^ ϑ)
              (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) α *
            ee (-(N * α))) - N * singular N -
          Mterm ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ) -
          Zterm ϕ G N ((X : ℝ) ^ ϑ)
            (fun q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ)‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5 := by
  set Tf : ℕ → ℕ → ℝ := fun X q => ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ) * X * q / (X : ℝ) ^ ϑ
    with hTf
  set I : ℕ → ℕ → ℂ := fun X N => ∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
      bRhat G ((X : ℝ) ^ ϑ) (Tf X) α * ee (-(N * α)) with hI
  set B : ℕ → ℝ := fun X => ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5
    with hB
  have fix : ∀ (f : ℕ → ℕ → ℂ),
      (∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∑ N ∈ Finset.Icc 1 X, ‖f X N‖ ^ 2 ≤
        C * ((X : ℝ) ^ (3 - ϑ) + (X : ℝ) ^ (13 / 5 : ℝ)) * Real.log X ^ 5) →
      ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → ∑ N ∈ Finset.Icc 1 X, ‖f X N‖ ^ 2 ≤ C * B X := by
    rintro f ⟨C, hC⟩
    exact ⟨C, fun X hX => by simp only [hB]; rw [← mul_assoc]; exact hC X hX⟩
  have key := ms_add4_S10
    (fun X N => I X N - charExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X))
    (fun X N => charExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) - innerExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X))
    (fun X N => innerExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) -
      polePoleS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) - Mterm ϕ G N ((X : ℝ) ^ ϑ) (Tf X) -
      Zterm ϕ G N ((X : ℝ) ^ ϑ) (Tf X))
    (fun X N => polePoleS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) - N * singular N) B
    (fix _ (leaf_char_expansion_S10 ϕ G hϕ hG ϑ hϑ0 hϑ))
    (fix _ (leaf_inner_lemma74_S10 ϕ G hϕ hG ϑ hϑ0 hϑ))
    (fix _ (leaf_outer_lemma74_S10 ϕ G hϕ hG ϑ hϑ0 hϑ))
    (fix _ (leaf_pole_pole_S10 ϕ G hϕ hG ϑ hϑ0 hϑ))
  obtain ⟨C, hC⟩ := key
  refine ⟨C, fun X hX => ?_⟩
  have h := hC X hX
  rw [mul_assoc]
  calc _ = ∑ N ∈ Finset.Icc 1 X,
          ‖(I X N - charExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X)) +
            (charExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) - innerExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X)) +
            (innerExpS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) -
              polePoleS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) - Mterm ϕ G N ((X : ℝ) ^ ϑ) (Tf X) -
              Zterm ϕ G N ((X : ℝ) ^ ϑ) (Tf X)) +
            (polePoleS10 ϕ G N ((X : ℝ) ^ ϑ) (Tf X) - N * singular N)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun N _ => ?_
        congr 2; ring
    _ ≤ C * B X := h

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.norm_add4_sq_le_S10
#print axioms LeanLab.BhowmikGrimmelt2026.ms_add4_S10
#print axioms LeanLab.BhowmikGrimmelt2026.merged_split_S10
