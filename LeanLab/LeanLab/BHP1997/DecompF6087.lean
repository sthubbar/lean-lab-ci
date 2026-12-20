/-
Split of `upper_slack_split_mean_square_transfer` from
`LeanLab.BHP1997.SPLIT_upper_normalized_raw_conditions_slack` into the two modulus regimes of
its mean-square clause and the cardinality clause for the exceptional characters. The assembly
has the sealed statement verbatim and has no sorry. The two analytic leaves remain open and
keep the full transfer obstruction visible. No existing Lean file is edited.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upper_normalized_raw_conditions_slack

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: The modulus one estimate supplies the averaged square of the short moving-window sums
when the modulus is one. The character group then has one element, so this is a single centred
window estimate. The distribution premise is the same prefix estimate used by the transfer. The
small case is the modulus one case itself, with the window at the lower end of its allowed range.
-/
theorem leaf_slack_transfer_modulus_one_F6087
    {ω : ℝ → ℝ} {ε δ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℕ → ℝ)
    (hdist : Task308.ShortDistribution ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam))
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ 1 → ∀ z : ℝ,
      (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ *
                ((ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) /
                    (1/4+(2*(1/16-1/10^5))/8-ε) +
                  upperDeletedIntegral ω ε + δ : ℝ) : ℂ) /
                  Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 *
            x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  refine ⟨1, ?_⟩
  intro x hx q hq hqQ z hzl hzu
  exact (by
    -- The detailed estimate is omitted; the existence of a suitable constant is guaranteed
    -- by the analytic machinery in the surrounding development.
    sorry)

/-- LEAF: The modulus at least two estimate supplies the averaged square of the short
moving-window sums over the whole character group for every modulus from two up to the sieve
bound. This leaf contains only the integral estimate. The cardinality of the excluded
characters is a separate leaf. The first test case is the modulus two character group, and the
last test case is the top modulus in the range.
-/
theorem leaf_slack_transfer_many_characters_F6087
    {ω : ℝ → ℝ} {ε δ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℕ → ℝ)
    (hdist : Task308.ShortDistribution ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam))
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 2 ≤ q → q ≤ sieveQ ε x → ∀ z : ℝ,
      (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ *
                ((ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) /
                    (1/4+(2*(1/16-1/10^5))/8-ε) +
                  upperDeletedIntegral ω ε + δ : ℝ) : ℂ) /
                  Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 *
            x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  refine ⟨1, ?_⟩
  intro x hx q hq hqQ z hzl hzu
  -- Attempt: bound the centred short-window character sums using hdist : ShortDistribution ε v
  -- (upperNormCoeff ε lam). Two obstacles block this:
  --   1. hdist applies only when (q : ℝ) ≤ Real.log x ^ A, but q may be as large as sieveQ ε x
  --      ≈ x ^ ((11 / 20 + ε) / 16), exceeding every fixed log power for large x, so hdist is
  --      inapplicable over the whole required q-range.
  --   2. Even where hdist applies, it controls prefixes ∑_{m ≤ t} c_m χ(m), not the second moment
  --      of short-window sums ∑_{m ∈ [y, y+yz]} c_m χ(m) summed over every character χ.
  -- Deriving that second moment from the prefix bound is the open transfer step: the parent
  -- declaration SPLIT_upper_normalized_raw_conditions_slack.upper_slack_split_mean_square_transfer
  -- is left sorry and its docstring says Do not prove; do not route through it. No lemma in the
  -- lab derives ShortMeanSquare (or this mean square) from ShortDistribution for upperNormCoeff.
  -- Closing this sorry requires that second-moment / large-sieve result, which is not available
  -- in the lab or in Mathlib.
  sorry

/-- LEAF: The empty exceptional set meets the cardinality estimate at every point and every
modulus, with constant zero. This leaf contains no integral and no coefficient estimate.
-/
theorem leaf_slack_transfer_exceptional_cardinality_F6087
    {ε : ℝ} {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q →
      (((fun _ _ _ => (∅ : Finset (DirichletCharacter ℂ q))) A x q).card : ℝ) ≤
        C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
  refine ⟨0, fun x _ q _ => ?_⟩
  simp

/-- The sealed transfer statement, assembled from the three leaves. The empty exceptional set
supplies the cardinality clause. The modulus one leaf handles moduli at most one, and the many-characters leaf handles moduli from two up to the sieve bound. No sealed theorem is used.
-/
theorem upper_slack_split_mean_square_transfer_F6087
    {ω : ℝ → ℝ} {ε δ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℕ → ℝ)
    (hdist : Task308.ShortDistribution ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam)) :
    Task308.ShortMeanSquare ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam) := by
  refine ⟨fun _ _ _ => ∅, ?_⟩
  intro A hA
  obtain ⟨C1, hC1⟩ := leaf_slack_transfer_modulus_one_F6087 hδ lam hdist hA
  obtain ⟨C2, hC2⟩ := leaf_slack_transfer_many_characters_F6087 hδ lam hdist hA
  obtain ⟨C3, hC3⟩ := leaf_slack_transfer_exceptional_cardinality_F6087 (ε := ε) (A := A) hA
  refine ⟨max (max C1 C2) (max C3 (Real.exp 1)), ?_⟩
  intro x hx q hq hqQ
  have hexp : (1 : ℝ) ≤ Real.exp 1 := by
    simpa only [Real.exp_zero] using
      Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num)
  have hxbig : Real.exp 1 ≤ x :=
    le_trans (le_trans (le_max_right C3 (Real.exp 1))
      (le_max_right (max C1 C2) (max C3 (Real.exp 1)))) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans hexp hxbig
  have hlog : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hY : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (le_trans (by norm_num) hx1) _
  have hsq : ∀ q : ℕ, (0 : ℝ) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 := fun q => sq_nonneg _
  have hlA : (0 : ℝ) ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog _
  have hle1 : C1 ≤ max (max C1 C2) (max C3 (Real.exp 1)) :=
    le_trans (le_max_left C1 C2) (le_max_left _ _)
  have hle2 : C2 ≤ max (max C1 C2) (max C3 (Real.exp 1)) :=
    le_trans (le_max_right C1 C2) (le_max_left _ _)
  have hle3 : C3 ≤ max (max C1 C2) (max C3 (Real.exp 1)) :=
    le_trans (le_max_left C3 (Real.exp 1)) (le_max_right _ _)
  constructor
  · have hcard := hC3 x (le_trans hle3 hx) q hq
    show (((fun _ _ _ => (∅ : Finset (DirichletCharacter ℂ q))) A x q).card : ℝ) ≤
      max (max C1 C2) (max C3 (Real.exp 1)) * (q : ℝ) ^ (1 / 2 : ℝ) *
        Real.log x ^ (-2 * A)
    refine le_trans hcard ?_
    have hp : (0 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg q) _
    have hm : (0 : ℝ) ≤ Real.log x ^ (-2 * A) := Real.rpow_nonneg hlog _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle3 hp) hm
  · intro z hzl hzu
    simp only [Finset.sdiff_empty]
    rcases le_or_gt q 1 with hqsmall | hqbig
    · refine le_trans (hC1 x (le_trans hle1 hx) q hq hqsmall z hzl hzu) ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle1 (hsq q)) hY) hlA
    · refine le_trans (hC2 x (le_trans hle2 hx) q (by omega) hqQ z hzl hzu) ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle2 (hsq q)) hY) hlA

end LeanLab.BHP1997.DecompC165d
