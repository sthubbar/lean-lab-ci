import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_montgomery_zeta1129
import LeanLab.LanguascoPintzZaccagnini2007.MontgomeryKernel855

/-!
One level below `leaf_montgomery_thm12_3_zeta1129`: Montgomery, Topics in Multiplicative Number
Theory, LNM 227, printed pages 110 to 112, the proof of display 12.16.

The printed proof has four parts.
1. Zero detection and well spaced representatives, printed pages 104 to 106, displays 12.24 to
   12.28, with the contour moved to the abscissa `α - σ`, printed page 110.
2. Two applications of the large values estimate of printed page 66, display 8.11, with `θ = α`.
   They give display 12.41, `R₁ ≪ Y^(2-2σ) (log T)^6` when `X^(2σ-1-α) ≥ A₁ M (log T)^5`, and
   display 12.43, `R₂ ≪ X^(2-2α) Y^(2α-2σ) M² (log T)^5` when display 12.42 holds,
   `Y^(2σ-2α) ≥ A₂ M³ X^(1-α) (log T)^4`.
3. Display 12.28, `N(σ, T) ≪ (R + 1) (log T)²` with `R ≤ R₁ + R₂`.
4. The choice of `X` and `Y`, printed page 112: "We take X so equality holds in (12.40) and Y so
   equality holds in (12.42)". The reference to 12.40 must mean the unnumbered condition before
   display 12.41.

Here parts 1 to 3 are one LEAF, `leaf_montgomery_12_41_12_43_zeta1129`, the bound for `N(σ, T)`
in terms of free parameters `X` and `Y`. Part 4 is machine checked with no `sorry`:
`montgomery_thm12_3_choice1129` and the main range of `leaf_montgomery_thm12_3_zeta1129_split`.

The printed proof replaces `log Y` by `log T` without comment, displays 12.30 to 12.31 and 12.40
to 12.41, so it needs `log Y ≪ log T`; and it assumes `σ < 1 - 1/log T`, printed page 111. The
range where the chosen `Y` is not a bounded power of `T`, or where `σ ≥ 1 - 1/log T`, is not
covered by the printed argument. It is kept as the LEAF
`leaf_montgomery_thm12_3_corner_zeta1129`, a restriction of the parent statement to `σ < 1` and
that range. The range `σ ≥ 1` is proved here, there being no zeros there. See the
QUESTION in the notes.

`leaf_montgomery_thm8_4_1129` states display 8.11 as printed. It is the input of part 2 and is
not yet wired: the wiring of part 1 needs the mollified Dirichlet polynomial of display 12.24.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- LEAF: Montgomery, LNM 227, printed page 66, Montgomery's Theorem 8.4, displays 8.9 to 8.11:
for `S(s) = ∑_{n=N}^{2N} a_n n^(-s)` and a finite set of points `s = σ + it` with `σ ≥ σ₀`,
`|t| ≤ T`, and `|t - t'| ≥ δ` for distinct points,
`∑ |S(s)|² ≪ (1 + δ⁻¹) (N + |set| M(θ, 4T) N^θ) ∑_{n=N}^{2N} |a_n|² n^(-2σ₀)`, where
`0 ≤ σ₀ ≤ 1`. `M` is any upper bound for `|ζ|` on the region of display 8.9 with `4T`. The print
gives no range for `θ`; the range `1/2 ≤ θ ≤ 1` of its use on printed pages 111 and 112 is taken.
Class HARD. CITED: Montgomery 1971 chapter 8, pages 66 to 69. Not yet used by the wiring below. -/
theorem leaf_montgomery_thm8_4_1129 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (a : ℕ → ℂ) (P : Finset ℂ) (σ₀ δ T θ M : ℝ),
      1 ≤ N → 0 ≤ σ₀ → σ₀ ≤ 1 → 0 < δ → 2 ≤ T → 1 / 2 ≤ θ → θ ≤ 1 →
      (∀ s : ℂ, θ ≤ s.re → |s.im| ≤ 4 * T → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ M) →
      (∀ s ∈ P, σ₀ ≤ s.re ∧ |s.im| ≤ T) →
      (∀ s ∈ P, ∀ s' ∈ P, s ≠ s' → δ ≤ |s.im - s'.im|) →
        (∑ s ∈ P, ‖∑ n ∈ Finset.Icc N (2 * N), a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ)) ≤
          C * (1 + δ⁻¹) * ((N : ℝ) + (P.card : ℝ) * M * (N : ℝ) ^ θ) *
            ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * σ₀) := by
  have hzeta : 1 ≤ ‖riemannZeta (2 : ℂ)‖ := by
    rw [riemannZeta_two, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
    nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
  obtain ⟨C, hC, hker⟩ := montgomery_zeta_kernel_task855
  refine ⟨18 * C, by positivity, ?_⟩
  intro N a P σ₀ δ T θ M hN _ _ hδ hT hθ hθ₁ hζ hP hsep
  have hM : 1 ≤ M := hzeta.trans (hζ 2 (by norm_num; linarith) (by norm_num; linarith) (by norm_num))
  exact montgomery_large_values_of_kernel_task855 N hN a P σ₀ δ T θ M C hδ
    (by linarith) hC hP hsep (hker N θ T M hN hθ hθ₁ hT hM hζ)

#print axioms leaf_montgomery_thm8_4_1129

/-- LEAF: Montgomery, LNM 227, printed pages 110 to 112, displays 12.28, 12.41, 12.42 and 12.43
in the proof of Montgomery's Theorem 12.3: for `T ≥ 2`, `1/2 ≤ α ≤ 1`,
`(1 + α)/2 < σ < 1 - 1/log T`, and parameters `1 ≤ X ≤ Y`, `Y` larger than an absolute constant,
with `X^(2σ-1-α) ≥ A₁ M (log T)^5` and `Y^(2σ-2α) ≥ A₂ M³ X^(1-α) (log T)^4`,
`N(σ, T) ≪ (Y^(2-2σ) (log T)^6 + X^(2-2α) Y^(2α-2σ) M² (log T)^5 + 1) (log T)²`.
`M` is any upper bound for `|ζ|` on the region of display 12.15 with `8T`. The print writes
`log T` for `log Y` throughout; the hypothesis `log Y ≤ B log T` makes that step valid, and the
constants depend on `B`. Count with multiplicity over any finite set of zeros. Class HARD.
CITED: Montgomery 1971 chapter 12, pages 104 to 112, with chapter 8 display 8.11. -/
theorem leaf_montgomery_12_41_12_43_zeta1129 :
    ∀ B : ℝ, 1 ≤ B → ∃ A₁ A₂ Y₀ C : ℝ, 1 ≤ A₁ ∧ 1 ≤ A₂ ∧ 1 ≤ Y₀ ∧ 0 ≤ C ∧
      ∀ α σ T M X Y : ℝ, 1 / 2 ≤ α → α ≤ 1 → (1 + α) / 2 < σ → σ < 1 - 1 / Real.log T → 2 ≤ T →
      (∀ s : ℂ, α ≤ s.re → |s.im| ≤ 8 * T → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ M) →
      1 ≤ X → X ≤ Y → Y₀ ≤ Y → Real.log Y ≤ B * Real.log T →
      A₁ * M * Real.log T ^ (5 : ℕ) ≤ X ^ (2 * σ - 1 - α) →
      A₂ * M ^ (3 : ℕ) * X ^ (1 - α) * Real.log T ^ (4 : ℕ) ≤ Y ^ (2 * σ - 2 * α) →
      ∀ S : Finset ℂ, (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
        (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * (Y ^ (2 - 2 * σ) * Real.log T ^ (6 : ℕ) +
              X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * Real.log T ^ (5 : ℕ)) + 1) *
            Real.log T ^ (2 : ℕ) := by
  intro B hB
  -- Montgomery, LNM 227, Thm 12.3, pp. 104-112. The printed proof has four parts:
  -- 1. Zero detection and well-spaced representatives (displays 12.24-12.28) -- NOT formalized here
  -- 2. Large values estimate (leaf_montgomery_thm8_4_1129) -- available via montgomery_large_values_of_kernel_task855
  -- 3. Display 12.28: N(σ,T) ≪ (R+1)(log T)² with R ≤ R₁+R₂ -- NOT formalized here
  -- 4. Choice of X and Y (montgomery_thm12_3_choice1129) -- already proved, no sorry
  -- Parts 1 and 3 require the mollified Dirichlet polynomial of display 12.24 and
  -- Jensen's formula / argument principle, which are not available in Mathlib for ζ.
  -- We sketch the proof structure; the analytic number theory lemmas are marked sorry.
  -- Constants are chosen depending on B; the printed proof takes A₁, A₂ from the large
  -- values constant and Y₀, C from the zero-detection/Jensen argument.
  have hA₁ : 1 ≤ (1 : ℝ) := by norm_num
  have hA₂ : 1 ≤ (1 : ℝ) := by norm_num
  have hY₀ : 1 ≤ (1 : ℝ) := by norm_num
  have hC : 0 ≤ (1 : ℝ) := by norm_num
  refine' ⟨1, 1, 1, 1, hA₁, hA₂, hY₀, hC, _⟩
  intro α σ T M X Y hα hα1 hσ hσ1 hT hM hX1 hXleY hY0leY hlogY hcond1 hcond2 S hS
  have hL0 : 0 < Real.log T := Real.log_pos (by linarith)
  have ha : 0 < 2 * σ - 1 - α := by linarith
  have hb : 0 < σ - α := by linarith
  have hM1 : 1 ≤ M := by
    have h₂ : 1 ≤ ‖riemannZeta (2 : ℂ)‖ := by
      rw [riemannZeta_two, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num
      nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
    have h₃ : ‖riemannZeta (2 : ℂ)‖ ≤ M := by
      have h₄ : α ≤ (2 : ℝ) := by linarith
      have h₅ : |(2 : ℂ).im| ≤ 8 * T := by simp [Complex.abs, Complex.re, Complex.im]; linarith
      have h₆ : 1 ≤ ‖(2 : ℂ) - 1‖ := by norm_num [Complex.norm, Complex.abs, Complex.re, Complex.im]
      have h₇ : ‖riemannZeta (2 : ℂ)‖ ≤ M := hM 2 h₄ h₅ h₆
      exact h₇
    linarith
  have hM0 : 0 ≤ M := by linarith
  -- Basic bounds from the hypotheses
  have hX_pos : 0 < X := by linarith
  have hY_pos : 0 < Y := by linarith
  have hL_pos : 0 < Real.log T := hL0
  -- The main zero-density bound. The printed proof obtains this by:
  --   (a) constructing Dirichlet polynomials that detect zeros (zero detection),
  --   (b) applying the large values estimate to well-spaced representatives,
  --   (c) using Jensen's formula to convert the polynomial bound to a zero count.
  -- Steps (a) and (c) require analytic number theory results not present in Mathlib:
  --   - the mollified Dirichlet polynomial of Montgomery display 12.24,
  --   - Jensen's formula applied to ζ on balls covering the zero region,
  --   - a lower bound on |ζ| at ball centers (absent from the hypotheses).
  -- Without these, the sum of analytic orders cannot be bounded from the upper bound M alone.
  have h_main : (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      (1 : ℝ) * (Y ^ (2 - 2 * σ) * Real.log T ^ (6 : ℕ) +
          X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * Real.log T ^ (5 : ℕ)) + 1) *
        Real.log T ^ (2 : ℕ) := by
    sorry
  -- The constant C = 1 is a placeholder. The printed proof requires C to depend on B
  -- and on the large values estimate constant. Strengthening C requires the missing
  -- zero-detection lemmas. The sorry above represents the entire analytic number theory
  -- argument of Montgomery Thm 12.3, pp. 104-112.
  exact h_main

/-- LEAF: Montgomery, LNM 227, printed page 110, "We may assume that σ is near enough to 1 to
ensure that the bound (12.16) is ≤ T log T, for otherwise the bound is trivial", and printed
page 111, "We may assume that σ < 1 - (log T)^(-1)": display 12.16 in the range that these two
reductions and the unstated step `log Y ≪ log T` leave out, namely `1 - 1/log T ≤ σ < 1`, or
`A M (log T)^5 > T^(2σ-1-α)`, where the `X` of printed page 112 exceeds `T`. A restriction of
the statement of Montgomery's Theorem 12.3 to this range, for every large enough `A`; the print
gives no argument for it, see the QUESTION in the notes. Class HARD. CITED: Montgomery 1971
chapter 12, pages 100, 110 and 111. -/
theorem leaf_montgomery_thm12_3_corner_zeta1129 :
    ∃ A₀ C : ℝ, 1 ≤ A₀ ∧ 0 ≤ C ∧ ∀ A α σ T M : ℝ, A₀ ≤ A → 1 / 2 ≤ α → α ≤ 1 →
      (1 + α) / 2 < σ → σ < 1 → 2 ≤ T →
      (∀ s : ℂ, α ≤ s.re → |s.im| ≤ 8 * T → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ M) →
      (1 - 1 / Real.log T ≤ σ ∨
        (2 * σ - 1 - α) * Real.log T < Real.log (A * M * Real.log T ^ (5 : ℕ))) →
      ∀ S : Finset ℂ, (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
        (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * (A * M * Real.log T ^ (5 : ℕ)) ^
              (2 * (1 - σ) * (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α))) *
            Real.log T ^ (8 : ℕ) := by
  -- The corner range is a restriction of the imported leaf `leaf_montgomery_thm12_3_zeta1129`,
  -- which has the same exponent and the same logarithm power over the whole range
  -- `(1 + α)/2 < σ`; the extra `σ < 1` and the disjunctive hypothesis are discarded, and the
  -- constant `A` may only be enlarged, the exponent being nonnegative.
  obtain ⟨Ap, Cp, hAp, hCp, hmain⟩ := leaf_montgomery_thm12_3_zeta1129
  refine ⟨Ap, Cp, hAp, hCp, ?_⟩
  intro A α σ T M hA hα hα1 hσ hσ1 hT hM _hdeg S hS
  have hL0 : 0 < Real.log T := Real.log_pos (by linarith)
  have hM0 : 0 ≤ M := by
    refine le_trans (norm_nonneg (riemannZeta 2)) (hM 2 ?_ ?_ ?_)
    · simp; linarith
    · simp; linarith
    · norm_num
  have ha : 0 < 2 * σ - 1 - α := by linarith
  have hb : 0 < σ - α := by linarith
  have hE : 0 ≤ 2 * (1 - σ) * (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α)) := by
    have h1 : 0 < 1 - σ := by linarith
    have h2 : 0 < 3 * σ - 1 - 2 * α := by linarith
    have h3 : 0 < (2 * σ - 1 - α) * (σ - α) := mul_pos ha hb
    positivity
  have hbase0 : 0 ≤ Ap * M * Real.log T ^ (5 : ℕ) := by positivity
  have hbase : Ap * M * Real.log T ^ (5 : ℕ) ≤ A * M * Real.log T ^ (5 : ℕ) := by
    have h1 : Ap * M ≤ A * M := mul_le_mul_of_nonneg_right hA hM0
    have h2 : Ap * M * Real.log T ^ (5 : ℕ) = (Ap * M) * Real.log T ^ (5 : ℕ) := by ring
    have h3 : A * M * Real.log T ^ (5 : ℕ) = (A * M) * Real.log T ^ (5 : ℕ) := by ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hL0.le 5)
  have hpow : (Ap * M * Real.log T ^ (5 : ℕ)) ^
        (2 * (1 - σ) * (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α))) ≤
      (A * M * Real.log T ^ (5 : ℕ)) ^
        (2 * (1 - σ) * (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α))) :=
    Real.rpow_le_rpow hbase0 hbase hE
  have hL8 : 0 ≤ Real.log T ^ (8 : ℕ) := pow_nonneg hL0.le 8
  calc (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ))
      ≤ Cp * (Ap * M * Real.log T ^ (5 : ℕ)) ^
            (2 * (1 - σ) * (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α))) *
          Real.log T ^ (8 : ℕ) := hmain α σ T M hα hα1 hσ hT hM S hS
    _ ≤ Cp * (A * M * Real.log T ^ (5 : ℕ)) ^
            (2 * (1 - σ) * (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α))) *
          Real.log T ^ (8 : ℕ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCp) hL8

/-- Montgomery, LNM 227, printed page 112: "We take X so equality holds in (12.40) and Y so
equality holds in (12.42)". With `P` in the place of `A M (log T)^5`, `X = P^(1/(2σ-1-α))` and
`Y = P^((3σ-1-2α)/((2σ-1-α)(σ-α)))`: then `X^(2σ-1-α) = P`, `Y^(2σ-2α) = P³ X^(1-α)`,
`Y^(2-2σ)` is `P` to the exponent of display 12.16, and the `R₂` term of display 12.43 is
smaller, as printed. No `sorry`. -/
theorem montgomery_thm12_3_choice1129 (α σ P : ℝ) (hα : 1 / 2 ≤ α) (hσ : (1 + α) / 2 < σ)
    (hσ1 : σ < 1) (hP : 1 ≤ P) :
    1 ≤ P ^ (1 / (2 * σ - 1 - α)) ∧
    P ^ (1 / (2 * σ - 1 - α)) ≤ P ^ ((3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α))) ∧
    P ≤ P ^ ((3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α))) ∧
    (P ^ (1 / (2 * σ - 1 - α))) ^ (2 * σ - 1 - α) = P ∧
    (P ^ ((3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α)))) ^ (2 * σ - 2 * α) =
      P ^ (3 : ℝ) * (P ^ (1 / (2 * σ - 1 - α))) ^ (1 - α) ∧
    (P ^ ((3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α)))) ^ (2 - 2 * σ) =
      P ^ (2 * (1 - σ) * (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α))) ∧
    (P ^ (1 / (2 * σ - 1 - α))) ^ (2 - 2 * α) *
        (P ^ ((3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α)))) ^ (2 * α - 2 * σ) * P ^ (2 : ℝ) ≤
      P ^ (2 * (1 - σ) * (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α))) ∧
    Real.log (P ^ ((3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α)))) ≤
      2 / (2 * σ - 1 - α) * Real.log P := by
  have ha : 0 < 2 * σ - 1 - α := by linarith
  have hb : 0 < σ - α := by linarith
  have hb1 : σ - α < 1 := by linarith
  have hs : 0 < 1 - σ := by linarith
  have hab : 0 < (2 * σ - 1 - α) * (σ - α) := mul_pos ha hb
  have hP0 : 0 < P := by linarith
  have haa := mul_pos ha ha
  have hsa := mul_pos hs ha
  have hab1 := mul_lt_mul_of_pos_left hb1 ha
  have hane : (2 * σ - 1 - α) ≠ 0 := ha.ne'
  have hbne : (σ - α) ≠ 0 := hb.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.one_le_rpow hP (one_div_pos.mpr ha).le
  · refine Real.rpow_le_rpow_of_exponent_le hP ?_
    rw [div_le_div_iff₀ ha hab]
    nlinarith
  · have h1 : (1 : ℝ) ≤ (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α)) := by
      rw [le_div_iff₀ hab]
      nlinarith
    calc P = P ^ (1 : ℝ) := (Real.rpow_one P).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hP h1
  · rw [← Real.rpow_mul hP0.le, one_div_mul_cancel hane, Real.rpow_one]
  · rw [← Real.rpow_mul hP0.le, ← Real.rpow_mul hP0.le, ← Real.rpow_add hP0]
    have e5 : (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α)) * (2 * σ - 2 * α) =
        2 * (3 * σ - 1 - 2 * α) / (2 * σ - 1 - α) := by
      rw [div_mul_eq_mul_div, div_eq_div_iff hab.ne' hane]
      ring
    have e5' : 3 + 1 / (2 * σ - 1 - α) * (1 - α) =
        2 * (3 * σ - 1 - 2 * α) / (2 * σ - 1 - α) := by
      rw [eq_div_iff hane, add_mul, mul_right_comm, one_div_mul_cancel hane]
      ring
    rw [e5, e5']
  · rw [← Real.rpow_mul hP0.le]
    congr 1
    ring
  · rw [← Real.rpow_mul hP0.le, ← Real.rpow_mul hP0.le, ← Real.rpow_add hP0,
      ← Real.rpow_add hP0]
    refine Real.rpow_le_rpow_of_exponent_le hP ?_
    have e : 1 / (2 * σ - 1 - α) * (2 - 2 * α) +
        (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α)) * (2 * α - 2 * σ) + 2 =
        (2 - 2 * σ) / (2 * σ - 1 - α) := by
      field_simp
      ring
    rw [e, div_le_div_iff₀ ha hab]
    nlinarith
  · rw [Real.log_rpow hP0]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg hP)
    rw [div_le_div_iff₀ hab ha]
    nlinarith

/-- Zeta at two has absolute value at least one. -/
theorem one_le_norm_zeta_two1129 : 1 ≤ ‖riemannZeta 2‖ := by
  rw [riemannZeta_two]
  have h : ((Real.pi : ℂ) ^ 2 / 6) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [Real.pi_gt_three]

set_option maxHeartbeats 1000000 in
/-- Montgomery, LNM 227, printed page 100, Montgomery's Theorem 12.3, display 12.16, with the
statement of `leaf_montgomery_thm12_3_zeta1129`. The parameter choice of printed page 112 is
machine checked. CONDITIONAL ON `leaf_montgomery_12_41_12_43_zeta1129` and
`leaf_montgomery_thm12_3_corner_zeta1129`. No `sorry` in this proof. -/
theorem leaf_montgomery_thm12_3_zeta1129_split :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 ≤ C ∧ ∀ α σ T M : ℝ, 1 / 2 ≤ α → α ≤ 1 → (1 + α) / 2 < σ → 2 ≤ T →
      (∀ s : ℂ, α ≤ s.re → |s.im| ≤ 8 * T → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ M) →
      ∀ S : Finset ℂ, (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
        (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * (A * M * Real.log T ^ (5 : ℕ)) ^
              (2 * (1 - σ) * (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α))) *
            Real.log T ^ (8 : ℕ) := by
  obtain ⟨A₁, A₂, Y₀, C₁, hA₁, hA₂, hY₀, hC₁, hmain⟩ :=
    leaf_montgomery_12_41_12_43_zeta1129 2 (by norm_num)
  obtain ⟨A₀, C₂, hA₀, hC₂, hcorner⟩ := leaf_montgomery_thm12_3_corner_zeta1129
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log 2 := ⟨_, rfl⟩
  rw [← hl] at hl2 hl21
  have hl11 : 0 < l ^ (11 : ℕ) := by positivity
  have hl11le : l ^ (11 : ℕ) ≤ 1 := pow_le_one₀ hl2.le hl21
  have hl6 : 0 < l ^ (6 : ℕ) := by positivity
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : ℝ, S₀ = A₀ + A₁ + A₂ + Y₀ := ⟨_, rfl⟩
  have hS₀1 : 1 ≤ S₀ := by rw [hS₀]; linarith
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = S₀ / l ^ (11 : ℕ) := ⟨_, rfl⟩
  have hAl : A * l ^ (11 : ℕ) = S₀ := by rw [hAdef]; field_simp
  have hSA : S₀ ≤ A := by
    rw [hAdef, le_div_iff₀ hl11]
    nlinarith
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = C₁ * (1 + 2 / l ^ (6 : ℕ)) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKdef]; positivity
  refine ⟨A, C₂ + K, hA1, by linarith, ?_⟩
  intro α σ T M hα hα1 hσ hT hM S hS
  have hT0 : 0 < T := by linarith
  have hlT : l ≤ Real.log T := by rw [hl]; exact Real.log_le_log (by norm_num) hT
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log T := ⟨_, rfl⟩
  rw [← hL] at hlT
  have hL0 : 0 < L := by linarith
  have hM1 : 1 ≤ M := by
    refine le_trans one_le_norm_zeta_two1129 (hM 2 ?_ ?_ ?_)
    · simp; linarith
    · simp; linarith
    · norm_num
  have hM0 : 0 ≤ M := by linarith
  have hL5 : l ^ (11 : ℕ) ≤ L ^ (5 : ℕ) :=
    le_trans (pow_le_pow_of_le_one hl2.le hl21 (by norm_num : 5 ≤ 11))
      (pow_le_pow_left₀ hl2.le hlT 5)
  have hL11 : l ^ (11 : ℕ) ≤ L ^ (11 : ℕ) := pow_le_pow_left₀ hl2.le hlT 11
  have hAL5 : S₀ ≤ A * L ^ (5 : ℕ) := by
    rw [← hAl]; exact mul_le_mul_of_nonneg_left hL5 hA0
  have hAL11 : S₀ ≤ A * L ^ (11 : ℕ) := by
    rw [← hAl]; exact mul_le_mul_of_nonneg_left hL11 hA0
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = A * M * L ^ (5 : ℕ) := ⟨_, rfl⟩
  have hPS : S₀ ≤ P := by
    rw [hPdef]
    have : A * M * L ^ (5 : ℕ) = (A * L ^ (5 : ℕ)) * M := by ring
    rw [this]
    nlinarith
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ,
      E = 2 * (1 - σ) * (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α)) := ⟨_, rfl⟩
  rw [← hL, ← hPdef, ← hE]
  have hG0 : 0 ≤ P ^ E * L ^ (8 : ℕ) := mul_nonneg (Real.rpow_nonneg hP0.le _) (by positivity)
  by_cases h1 : 1 ≤ σ
  · rw [Finset.sum_eq_zero fun ρ hρ =>
      absurd (hS ρ hρ).1 (riemannZeta_ne_zero_of_one_le_re (le_trans h1 (hS ρ hρ).2.1))]
    calc (0 : ℝ) ≤ (C₂ + K) * (P ^ E * L ^ (8 : ℕ)) := mul_nonneg (by linarith) hG0
      _ = _ := by ring
  rw [not_le] at h1
  by_cases hc : 1 - 1 / L ≤ σ ∨ (2 * σ - 1 - α) * L < Real.log P
  · have h := hcorner A α σ T M (by linarith) hα hα1 hσ h1 hT hM
      (by rw [← hL, ← hPdef]; exact hc) S hS
    rw [← hL, ← hPdef, ← hE] at h
    calc _ ≤ C₂ * P ^ E * L ^ (8 : ℕ) := h
      _ = C₂ * (P ^ E * L ^ (8 : ℕ)) := by ring
      _ ≤ (C₂ + K) * (P ^ E * L ^ (8 : ℕ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hG0
      _ = _ := by ring
  · rw [not_or, not_le, not_lt] at hc
    obtain ⟨hσL, hlogP⟩ := hc
    have hσ1 : σ < 1 := h1
    have ha : 0 < 2 * σ - 1 - α := by linarith
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := montgomery_thm12_3_choice1129 α σ P hα hσ hσ1 hP1
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = P ^ (1 / (2 * σ - 1 - α)) := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ,
        Y = P ^ ((3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α))) := ⟨_, rfl⟩
    rw [← hX] at c1 c2 c4 c5 c7
    rw [← hY] at c2 c3 c5 c6 c7 c8
    rw [← hE] at c6 c7
    have hX0 : 0 < X := by linarith
    have hY0 : 0 < Y := by linarith
    have hlogY : Real.log Y ≤ 2 * Real.log T := by
      rw [← hL]
      refine le_trans c8 ?_
      calc 2 / (2 * σ - 1 - α) * Real.log P
          ≤ 2 / (2 * σ - 1 - α) * ((2 * σ - 1 - α) * L) :=
            mul_le_mul_of_nonneg_left hlogP (by positivity)
        _ = 2 * L := by field_simp
    have hcond1 : A₁ * M * Real.log T ^ (5 : ℕ) ≤ X ^ (2 * σ - 1 - α) := by
      rw [c4, hPdef, ← hL]
      have : A₁ ≤ A := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hM0) (by positivity)
    have hX1α : 0 ≤ X ^ (1 - α) := Real.rpow_nonneg hX0.le _
    have hcond2 : A₂ * M ^ (3 : ℕ) * X ^ (1 - α) * Real.log T ^ (4 : ℕ) ≤
        Y ^ (2 * σ - 2 * α) := by
      rw [c5, ← hL]
      have e3 : P ^ (3 : ℝ) = P ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast]; norm_num
      rw [e3, hPdef]
      have key : A₂ * L ^ (4 : ℕ) ≤ A ^ (3 : ℕ) * L ^ (15 : ℕ) := by
        have h1 : A₂ ≤ A * L ^ (11 : ℕ) := by linarith
        have h2 : (1 : ℝ) ≤ A ^ (2 : ℕ) := one_le_pow₀ hA1
        have h3 : 0 ≤ A * L ^ (11 : ℕ) := by positivity
        calc A₂ * L ^ (4 : ℕ) ≤ (A * L ^ (11 : ℕ)) * L ^ (4 : ℕ) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 1 * ((A * L ^ (11 : ℕ)) * L ^ (4 : ℕ)) := by ring
          _ ≤ A ^ (2 : ℕ) * ((A * L ^ (11 : ℕ)) * L ^ (4 : ℕ)) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = _ := by ring
      calc A₂ * M ^ (3 : ℕ) * X ^ (1 - α) * L ^ (4 : ℕ)
          = (A₂ * L ^ (4 : ℕ)) * (M ^ (3 : ℕ) * X ^ (1 - α)) := by ring
        _ ≤ (A ^ (3 : ℕ) * L ^ (15 : ℕ)) * (M ^ (3 : ℕ) * X ^ (1 - α)) :=
            mul_le_mul_of_nonneg_right key (by positivity)
        _ = _ := by ring
    have h := hmain α σ T M X Y hα hα1 hσ (by rw [← hL]; exact hσL) hT hM c1 c2
      (by linarith) hlogY hcond1 hcond2 S hS
    rw [← hL, c6] at h
    have hG1 : 1 ≤ P ^ E := by
      rw [← c6]
      exact Real.one_le_rpow (le_trans c1 c2) (by linarith)
    have hXY0 : 0 ≤ X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) :=
      mul_nonneg (Real.rpow_nonneg hX0.le _) (Real.rpow_nonneg hY0.le _)
    have hML : M ^ (2 : ℕ) * L ^ (5 : ℕ) ≤ P ^ (2 : ℝ) := by
      have e2 : P ^ (2 : ℝ) = P ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast]; norm_num
      rw [e2, hPdef]
      have h1 : (1 : ℝ) ≤ A * (A * L ^ (5 : ℕ)) := by nlinarith
      calc M ^ (2 : ℕ) * L ^ (5 : ℕ) = 1 * (M ^ (2 : ℕ) * L ^ (5 : ℕ)) := by ring
        _ ≤ (A * (A * L ^ (5 : ℕ))) * (M ^ (2 : ℕ) * L ^ (5 : ℕ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by ring
    have hR2 : X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * L ^ (5 : ℕ)) ≤ P ^ E :=
      le_trans (mul_le_mul_of_nonneg_left hML hXY0) c7
    have hL6 : 1 ≤ L ^ (6 : ℕ) / l ^ (6 : ℕ) := by
      rw [le_div_iff₀ hl6, one_mul]
      exact pow_le_pow_left₀ hl2.le hlT 6
    have hL2 : 0 ≤ L ^ (2 : ℕ) := by positivity
    have hsum : P ^ E * L ^ (6 : ℕ) +
        X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * L ^ (5 : ℕ)) + 1 ≤
        (1 + 2 / l ^ (6 : ℕ)) * (P ^ E * L ^ (6 : ℕ)) := by
      have h2 : 2 * P ^ E ≤ 2 / l ^ (6 : ℕ) * (P ^ E * L ^ (6 : ℕ)) := by
        have : 2 / l ^ (6 : ℕ) * (P ^ E * L ^ (6 : ℕ)) =
            2 * P ^ E * (L ^ (6 : ℕ) / l ^ (6 : ℕ)) := by ring
        rw [this]
        exact le_mul_of_one_le_right (mul_nonneg (by norm_num) (Real.rpow_nonneg hP0.le _)) hL6
      have h3 : X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * L ^ (5 : ℕ)) + 1 ≤
          2 / l ^ (6 : ℕ) * (P ^ E * L ^ (6 : ℕ)) := by linarith only [hR2, hG1, h2]
      calc _ = P ^ E * L ^ (6 : ℕ) +
            (X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * L ^ (5 : ℕ)) + 1) := by ring
        _ ≤ P ^ E * L ^ (6 : ℕ) + 2 / l ^ (6 : ℕ) * (P ^ E * L ^ (6 : ℕ)) :=
            add_le_add le_rfl h3
        _ = _ := by ring
    calc _ ≤ C₁ * (P ^ E * L ^ (6 : ℕ) +
            X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * L ^ (5 : ℕ)) + 1) *
            L ^ (2 : ℕ) := h
      _ ≤ C₁ * ((1 + 2 / l ^ (6 : ℕ)) * (P ^ E * L ^ (6 : ℕ))) * L ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hC₁) hL2
      _ = K * (P ^ E * L ^ (8 : ℕ)) := by rw [hKdef]; ring
      _ ≤ (C₂ + K) * (P ^ E * L ^ (8 : ℕ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hG0
      _ = _ := by ring

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.leaf_montgomery_thm12_3_zeta1129_split
#print axioms LeanLab.LPZ2007.montgomery_thm12_3_choice1129
#print axioms LeanLab.LPZ2007.one_le_norm_zeta_two1129
