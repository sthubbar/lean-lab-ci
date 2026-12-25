/-
Job P15, split of the leaf `psc_leaf_huxley_short` of
`PrimeShortIntervalCharacter_Leaves.lean`. Kumchev and Liu 2007, arXiv 0801.0130,
P0088, page 15, Section 4 first paragraph: Huxley's prime number theorem in short
intervals, von Mangoldt weighted, on the window of length `X^(7/12 + ε/2)`.

The leaf is reduced to four named lemmas about the Riemann zeta function, each one a
standard published step that a prover can take alone. Three are stated with `sorry`,
one is closed from the lab.

* `p15_zeta_explicit_formula`, HARD: the truncated explicit formula for `ψ`,
  Davenport, Multiplicative Number Theory, chapter 17.
* `p15_zeta_density_huxley`, HARD: Huxley's zero density estimate
  `N(σ, T) ≤ C T^((12/5)(1 - σ)) (log T)^A` on `1/2 ≤ σ ≤ 1`.
* `p15_zeta_vinogradov_korobov`, HARD: the Vinogradov Korobov zero free region.
* `p15_zeta_zero_count`, CLOSED 2026-12-25, no `sorry`: `N(T) ≤ C T log T`, from
  `psc_zeta_zero_count` of `HuxleyZetaWindow874.lean`.

Proved here, with no open step of their own:

* `p15_zeta_zero_free_uniform`: from the Vinogradov Korobov region, every zero up to
  height `X` has `β ≤ 1 - c (log X)^(-5/6)`.
* `psc_leaf_huxley_short_of_P15`: the statement of `psc_leaf_huxley_short`, word for
  word, from the four lemmas and the shared core `SPLIT_P15_common.lean`.

The zeros and their multiplicities are the lab's own `zetaZeros`, `zetaMult` and
`zetaZeros_finite` of `DERZ1997/Decomp1529a.lean`. The explicit formula lemma is the
existing open leaf `DERZ1997.Decomp1529b.explicit_formula_zeta` with its constant 1000
weakened to an unnamed constant.

Earlier lab work on this leaf, found by the survey for this job:

* `HuxleyWindow873.psc_leaf_huxley_short_of_psi` and `DecompF11632.lean` reduce the leaf
  to one cited statement, the short interval estimate for `ψ` with a logarithmic saving.
* `HuxleyZeroWindow874.psc_leaf_huxley_short_of_zero_bounds` and
  `HuxleyZetaWindow874.psc_leaf_huxley_short_of_zeta_bounds` prove the leaf from an
  explicit formula, a density bound above `7/12` and a Vinogradov Korobov region taken as
  hypotheses, the same route as here. The second file also proves the zero count,
  `psc_zeta_zero_count`. It imports `Perelli1996/Decomp582a.lean`, which failed to build
  on main at line 1024 after the restatement of `leaf_zero_density` on 2026-12-25. This
  branch carries the repair of that file, so the module is imported here.

What this file adds is the form the job asks for: the analytic inputs as named lemmas of
their own, each with a source, and an assembly that builds today.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.PrimeShortIntervalCharacter_Leaves
import LeanLab.KumchevLiu2007.SPLIT_P15_common
import LeanLab.DERZ1997.Decomp1529a
import LeanLab.KumchevLiu2007.HuxleyZetaWindow874

namespace LeanLab.KumchevLiu2007.Task556a

open Real Complex LeanLab.KumchevLiu2007
open LeanLab.DERZ1997.Decomp1529a (zetaZeros zetaMult zetaZeros_finite)
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-! ### The four standard inputs, open -/

/-- LEAF, class HARD. Truncated explicit formula for `ψ`. Davenport, Multiplicative Number
Theory, chapter 17, displays (9) and (10): for `x ≥ 2` and `2 ≤ T ≤ x`,
`|ψ(x) - x + Σ_{|γ| ≤ T} m(ρ) x^ρ/ρ| ≤ C (x log² x / T + log x)`,
the sum over the zeros of `ζ` in `0 < Re ρ < 1` with multiplicity.
Same statement as the open leaf `DERZ1997.Decomp1529b.explicit_formula_zeta`, whose
constant is 1000, here with an unnamed constant. -/
theorem p15_zeta_explicit_formula :
    ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 2 ≤ x → 2 ≤ T → T ≤ x →
      ‖(Chebyshev.psi x : ℂ) - x + ∑ ρ ∈ (zetaZeros_finite T).toFinset,
        (zetaMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
        C * (x * Real.log x ^ 2 / T + Real.log x) := by
  sorry

/-- LEAF, class HARD. Huxley's zero density estimate. Huxley, On the difference between
consecutive primes, Invent. Math. 15, 1972: for `T ≥ 2` and `1/2 ≤ σ ≤ 1` the zeros of
`ζ` with `Re ρ ≥ σ` and `|Im ρ| ≤ T`, counted with multiplicity, number at most
`C T^((12/5)(1 - σ)) (log T)^A`. The power `A` of the logarithm is not named here.
On `1/2 ≤ σ ≤ 3/4` this is Ingham's exponent `3/(2 - σ) ≤ 12/5`, on `3/4 ≤ σ ≤ 1` it is
Huxley's `3/(3σ - 1) ≤ 12/5`. CITED, not checked against the page, no copy in the lab. -/
theorem p15_zeta_density_huxley :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ T σ : ℝ, 2 ≤ T → 1 / 2 ≤ σ → σ ≤ 1 →
      (∑ ρ ∈ (zetaZeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re), (zetaMult ρ : ℝ)) ≤
        C * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ A := by
  sorry

/-- LEAF, class HARD. The Vinogradov Korobov zero free region. Vinogradov 1958 and
Korobov 1958; Titchmarsh, The theory of the Riemann zeta function, second edition,
section 6.19; Ivić, The Riemann zeta function, Theorem 6.1: there is `c > 0` such that
every zero `β + iγ` of `ζ` in the critical strip has
`β ≤ 1 - c / ((log(|γ| + 3))^(2/3) (log log(|γ| + 3))^(1/3))`.
For small `|γ|` the claim holds because `ζ` has no zero of height below 14. -/
theorem p15_zeta_vinogradov_korobov :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      ρ.re ≤ 1 - c / (Real.log (|ρ.im| + 3) ^ (2 / 3 : ℝ) *
        Real.log (Real.log (|ρ.im| + 3)) ^ (1 / 3 : ℝ)) := by
  sorry

/-- CLOSED 2026-12-25, no longer a LEAF. The zero count, upper bound of Riemann and
von Mangoldt. Davenport chapter 15: for `T ≥ 2` the zeros of `ζ` in `0 < Re ρ < 1` with
`|Im ρ| ≤ T`, counted with multiplicity, number at most `C T log T`. The proof is the
lab's `psc_zeta_zero_count` of `HuxleyZetaWindow874.lean`, which holds for every finite
set of such zeros, applied to the finite set of all of them. -/
theorem p15_zeta_zero_count :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (∑ ρ ∈ (zetaZeros_finite T).toFinset, (zetaMult ρ : ℝ)) ≤ C * T * Real.log T := by
  obtain ⟨K, hK, hbound⟩ := psc_zeta_zero_count
  refine ⟨K, hK, fun T hT => ?_⟩
  exact hbound T (zetaZeros_finite T).toFinset hT
    (fun ρ hρ => (zetaZeros_finite T).mem_toFinset.mp hρ)

/-! ### Proved from the inputs -/

/-- The zero free region in the form the short interval argument uses: every zero of `ζ`
in the critical strip of height at most `X`, `X ≥ 3`, has
`β ≤ 1 - c (log X)^(-5/6)`. From `p15_zeta_vinogradov_korobov` with
`log y ≤ 2 y^(1/2)`. No open step of its own. -/
theorem p15_zeta_zero_free_uniform :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, 3 ≤ X → ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re →
      ρ.re < 1 → |ρ.im| ≤ X → ρ.re ≤ 1 - c * Real.log X ^ (-(5 / 6) : ℝ) := by
  obtain ⟨c, hc, h⟩ := p15_zeta_vinogradov_korobov
  refine ⟨c / 4, by positivity, fun X hX ρ hz h0 h1 him => ?_⟩
  have hvk := h ρ hz h0 h1
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 : (3 : ℝ) ≤ |ρ.im| + 3 := by linarith [abs_nonneg ρ.im]
  set y := Real.log (|ρ.im| + 3) with hy
  have hy1 : 1 < y := by
    rw [hy, Real.lt_log_iff_exp_lt (by linarith)]
    exact lt_of_lt_of_le he3 h3
  have hL1 : 1 < Real.log X := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact lt_of_lt_of_le he3 hX
  set L := Real.log X with hL
  have hyX : y ≤ 2 * L := by
    have h2 : |ρ.im| + 3 ≤ X ^ 2 := by nlinarith
    calc y ≤ Real.log (X ^ 2) := Real.log_le_log (by linarith) h2
      _ = 2 * L := by
          rw [Real.log_pow, hL]
          norm_num
  have hlogy0 : 0 < Real.log y := Real.log_pos hy1
  have hlogy : Real.log y ≤ 2 * y ^ (1 / 2 : ℝ) := by
    have h2 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ y) (by norm_num : (0 : ℝ) < 1 / 2)
    have e : y ^ (1 / 2 : ℝ) / (1 / 2) = 2 * y ^ (1 / 2 : ℝ) := by ring
    linarith
  have hy0 : 0 < y := by linarith
  have hfac : Real.log y ^ (1 / 3 : ℝ) ≤ 2 * y ^ (1 / 6 : ℝ) := by
    calc Real.log y ^ (1 / 3 : ℝ) ≤ (2 * y ^ (1 / 2 : ℝ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hlogy0.le hlogy (by norm_num)
      _ = (2 : ℝ) ^ (1 / 3 : ℝ) * y ^ (1 / 6 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hy0.le _), ← Real.rpow_mul hy0.le]
          norm_num
      _ ≤ 2 * y ^ (1 / 6 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hy0.le _)
          calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  have hL0 : 0 < L := by linarith
  have hy56 : y ^ (5 / 6 : ℝ) ≤ 2 * L ^ (5 / 6 : ℝ) := by
    calc y ^ (5 / 6 : ℝ) ≤ (2 * L) ^ (5 / 6 : ℝ) := Real.rpow_le_rpow hy0.le hyX (by norm_num)
      _ = (2 : ℝ) ^ (5 / 6 : ℝ) * L ^ (5 / 6 : ℝ) := Real.mul_rpow (by norm_num) hL0.le
      _ ≤ 2 * L ^ (5 / 6 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL0.le _)
          calc (2 : ℝ) ^ (5 / 6 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  have hden0 : 0 < y ^ (2 / 3 : ℝ) * Real.log y ^ (1 / 3 : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos hy0 _) (Real.rpow_pos_of_pos hlogy0 _)
  have hden : y ^ (2 / 3 : ℝ) * Real.log y ^ (1 / 3 : ℝ) ≤ 4 * L ^ (5 / 6 : ℝ) := by
    calc y ^ (2 / 3 : ℝ) * Real.log y ^ (1 / 3 : ℝ)
        ≤ y ^ (2 / 3 : ℝ) * (2 * y ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left hfac (Real.rpow_nonneg hy0.le _)
      _ = 2 * y ^ (5 / 6 : ℝ) := by
          rw [show (5 / 6 : ℝ) = 2 / 3 + 1 / 6 by norm_num, Real.rpow_add hy0]
          ring
      _ ≤ 4 * L ^ (5 / 6 : ℝ) := by linarith
  have hfinal : c / 4 * L ^ (-(5 / 6) : ℝ) ≤
      c / (y ^ (2 / 3 : ℝ) * Real.log y ^ (1 / 3 : ℝ)) := by
    rw [Real.rpow_neg hL0.le]
    calc c / 4 * (L ^ (5 / 6 : ℝ))⁻¹ = c / (4 * L ^ (5 / 6 : ℝ)) := by
          rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, mul_comm]
      _ ≤ c / (y ^ (2 / 3 : ℝ) * Real.log y ^ (1 / 3 : ℝ)) :=
          div_le_div_of_nonneg_left hc.le hden0 hden
  linarith

/-- The leaf `psc_leaf_huxley_short`, same statement, proved from the four inputs above
and the shared core. Route: the window sum is `ψ(k₂) - ψ(k₁) - (k₂ - k₁)` at the integers
`k₁ = ⌈u⌉ - 1`, `k₂ = ⌈v⌉ - 1`; the explicit formula at both ends turns it into a sum
over zeros up to height `T`; `p15_short_interval_abstract` bounds that sum by the
density estimate and the zero free region and picks `T`. No open step of its own. -/
theorem psc_leaf_huxley_short_of_P15 (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hε1 : ε ≤ 11 / 36) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ u v : ℝ, X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        |∑ m ∈ (primeWindow X (windowY X ε)).filter
            (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
            ((ArithmeticFunction.vonMangoldt m : ℝ) - 1)| ≤
          C * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
  obtain ⟨Ce, hCe, hexp⟩ := p15_zeta_explicit_formula
  obtain ⟨Cc, hCc, hcnt⟩ := p15_zeta_zero_count
  obtain ⟨Cd, A, hCd, hA, hden⟩ := p15_zeta_density_huxley
  obtain ⟨c, hc, hzf⟩ := p15_zeta_zero_free_uniform
  obtain ⟨C, X0, hC, hX0, habs⟩ := P15.p15_short_interval_abstract B ε hB hε hε1
    (4 * Ce) Cc Cd A c (by positivity) hCc.le hCd.le hA hc
  obtain ⟨X1, hX1, hwin⟩ := psc_window_facts B ε hB hε hε1
  refine ⟨C, max X0 (max X1 16), hC, ?_, ?_⟩
  · exact le_trans (by linarith) (le_max_left X0 _)
  intro X hX u v hu huv hv
  have hXX0 : X0 ≤ X := (le_max_left _ _).trans hX
  have hXX1 : X1 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX16 : (16 : ℝ) ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  obtain ⟨hY1, hY4, hL1, -, -⟩ := hwin X hXX1
  have hYeq : windowY X ε = X ^ (7 / 12 + ε / 2) := rfl
  have hu0 : 0 < u := by linarith
  have hn12 : ⌈u⌉₊ ≤ ⌈v⌉₊ := Nat.ceil_mono huv
  have hn1pos : 0 < ⌈u⌉₊ := Nat.ceil_pos.mpr hu0
  obtain ⟨k1, hk1⟩ : ∃ k1, ⌈u⌉₊ = k1 + 1 := ⟨⌈u⌉₊ - 1, by omega⟩
  obtain ⟨k2, hk2⟩ : ∃ k2, ⌈v⌉₊ = k2 + 1 := ⟨⌈v⌉₊ - 1, by omega⟩
  have hk12 : k1 ≤ k2 := by omega
  have hk1u : u ≤ (k1 : ℝ) + 1 := by
    have h := Nat.le_ceil u
    rw [hk1] at h
    exact_mod_cast h
  have hk1u' : (k1 : ℝ) < u := by
    have h := Nat.ceil_lt_add_one hu0.le
    rw [hk1] at h
    push_cast at h
    linarith
  have hk2v : (k2 : ℝ) < v := by
    have h := Nat.ceil_lt_add_one (hu0.le.trans huv)
    rw [hk2] at h
    push_cast at h
    linarith
  have hk2v' : v ≤ (k2 : ℝ) + 1 := by
    have h := Nat.le_ceil v
    rw [hk2] at h
    exact_mod_cast h
  have hk12r : (k1 : ℝ) ≤ k2 := by exact_mod_cast hk12
  have hk1X : X / 2 ≤ (k1 : ℝ) := by linarith
  have hk2X : (k2 : ℝ) ≤ X := by linarith
  -- the window is an interval of integers
  have hF : (primeWindow X (windowY X ε)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v) =
      Finset.Ico (k1 + 1) (k2 + 1) := by
    rw [← hk1, ← hk2]
    apply P15.p15_window_eq_Ico
    intro m
    simp only [Finset.mem_filter, primeWindow, Finset.mem_range]
    constructor
    · rintro ⟨_, h⟩
      exact h
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, by linarith, by linarith⟩, h1, h2⟩
      exact Nat.lt_succ_of_le (Nat.le_floor (by linarith))
  have hsumΛ : ∑ m ∈ Finset.Ico (k1 + 1) (k2 + 1),
      ((ArithmeticFunction.vonMangoldt m : ℝ) - 1) =
      (Chebyshev.psi (k2 : ℝ) - Chebyshev.psi (k1 : ℝ)) - ((k2 : ℝ) - (k1 : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      P15.p15_psi_natCast k2, P15.p15_psi_natCast k1,
      Finset.sum_Ico_eq_sub _ (by omega : k1 + 1 ≤ k2 + 1),
      show k2 + 1 - (k1 + 1) = k2 - k1 by omega, Nat.cast_sub hk12]
  rw [hF, hsumΛ]
  set S : ℂ := ((Chebyshev.psi (k2 : ℝ) : ℝ) : ℂ) - ((Chebyshev.psi (k1 : ℝ) : ℝ) : ℂ) -
    ((((k2 : ℝ) : ℝ) : ℂ) - (((k1 : ℝ) : ℝ) : ℂ)) with hS
  have hSnorm : ‖S‖ = |(Chebyshev.psi (k2 : ℝ) - Chebyshev.psi (k1 : ℝ)) -
      ((k2 : ℝ) - (k1 : ℝ))| := by
    rw [hS, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  rw [← hSnorm, hYeq]
  have hLB : (1 : ℝ) ≤ Real.log X ^ B := Real.one_le_rpow hL1 hB.le
  refine habs X hXX0 1 le_rfl hLB S (k1 : ℝ) (k2 : ℝ) hk1X hk12r ?_ ?_
  · rw [← hYeq]
    linarith
  intro T hT2 hTX _
  refine ⟨(zetaZeros_finite T).toFinset, zetaMult, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨hz, h0, h1, him⟩ := (zetaZeros_finite T).mem_toFinset.mp hρ
    exact ⟨h0, hzf X (by linarith) ρ hz h0 h1 (him.trans (by linarith))⟩
  · rw [one_mul]
    exact hcnt T hT2
  · intro σ hσ1 hσ2
    rw [one_mul]
    exact hden T σ hT2 hσ1 hσ2
  · have hX0' : 0 < X := by linarith
    have hT0 : 0 < T := by linarith
    have hL0 : 0 ≤ Real.log X := by linarith
    -- the explicit formula error at one integer point `k ≤ X`
    have hone : ∀ k : ℕ, X / 2 ≤ (k : ℝ) → (k : ℝ) ≤ X →
        ‖(Chebyshev.psi (k : ℝ) : ℂ) - ((k : ℝ) : ℂ) + ∑ ρ ∈ (zetaZeros_finite T).toFinset,
          (zetaMult ρ : ℂ) * (((k : ℝ) : ℂ)) ^ ρ / ρ‖ ≤
          2 * Ce * (X * Real.log X ^ 2 / T) := by
      intro k hk hkX
      have hk2 : (2 : ℝ) ≤ k := by linarith
      have h := hexp (k : ℝ) T hk2 hT2 (by linarith)
      refine h.trans ?_
      have hlk0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
      have hlk : Real.log (k : ℝ) ≤ Real.log X := Real.log_le_log (by linarith) hkX
      have h1 : (k : ℝ) * Real.log (k : ℝ) ^ 2 / T ≤ X * Real.log X ^ 2 / T := by
        apply div_le_div_of_nonneg_right _ hT0.le
        exact mul_le_mul hkX (pow_le_pow_left₀ hlk0 hlk 2) (by positivity) hX0'.le
      have h2 : Real.log X ≤ X * Real.log X ^ 2 / T := by
        rw [le_div_iff₀ hT0]
        have h3 : Real.log X * T ≤ Real.log X * X :=
          mul_le_mul_of_nonneg_left (by linarith) hL0
        have h4 : X * Real.log X * 1 ≤ X * Real.log X * Real.log X :=
          mul_le_mul_of_nonneg_left hL1 (mul_nonneg hX0'.le hL0)
        nlinarith
      have h5 : (k : ℝ) * Real.log (k : ℝ) ^ 2 / T + Real.log (k : ℝ) ≤
          2 * (X * Real.log X ^ 2 / T) := by linarith
      calc Ce * ((k : ℝ) * Real.log (k : ℝ) ^ 2 / T + Real.log (k : ℝ))
          ≤ Ce * (2 * (X * Real.log X ^ 2 / T)) := mul_le_mul_of_nonneg_left h5 hCe.le
        _ = _ := by ring
    have e2 := hone k2 (hk1X.trans hk12r) hk2X
    have e1 := hone k1 hk1X (hk12r.trans hk2X)
    have hid : S + ∑ ρ ∈ (zetaZeros_finite T).toFinset, (zetaMult ρ : ℂ) *
        ((((k2 : ℝ) : ℂ)) ^ ρ / ρ - (((k1 : ℝ) : ℂ)) ^ ρ / ρ) =
        ((Chebyshev.psi (k2 : ℝ) : ℂ) - ((k2 : ℝ) : ℂ) + ∑ ρ ∈ (zetaZeros_finite T).toFinset,
          (zetaMult ρ : ℂ) * (((k2 : ℝ) : ℂ)) ^ ρ / ρ) -
        ((Chebyshev.psi (k1 : ℝ) : ℂ) - ((k1 : ℝ) : ℂ) + ∑ ρ ∈ (zetaZeros_finite T).toFinset,
          (zetaMult ρ : ℂ) * (((k1 : ℝ) : ℂ)) ^ ρ / ρ) := by
      rw [hS]
      simp only [mul_sub, Finset.sum_sub_distrib, mul_div_assoc]
      ring
    rw [hid]
    calc _ ≤ 2 * Ce * (X * Real.log X ^ 2 / T) + 2 * Ce * (X * Real.log X ^ 2 / T) :=
          (norm_sub_le _ _).trans (add_le_add e2 e1)
      _ = 4 * Ce * (X * Real.log X ^ 2 / T) := by ring

/-- The statement proved here is the statement of the leaf. -/
example : @psc_leaf_huxley_short = @psc_leaf_huxley_short_of_P15 := rfl

#print axioms p15_zeta_zero_count
#print axioms p15_zeta_zero_free_uniform
#print axioms psc_leaf_huxley_short_of_P15
#print axioms LeanLab.DERZ1997.Decomp1529a.zetaZeros_finite

end LeanLab.KumchevLiu2007.Task556a
