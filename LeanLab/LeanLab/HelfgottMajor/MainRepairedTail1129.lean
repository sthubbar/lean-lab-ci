import LeanLab.HelfgottMajor.Prep1122A33Uncond
import LeanLab.HelfgottMajor.Prep1121TailWire
import LeanLab.HelfgottMajor.Prep1121TailReal
import LeanLab.HelfgottMajor.MainFrontierTail1122

/-!
ROUTE BURST S3, burst fable-20261129, step tailrepoint, 2026-11-29.
P0014, Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, Theorem 1.1, page 3,
proof on pages 56 and 57, with Lemma 4.5, pages 40 to 42, displays 4.33 to 4.35.

RE-POINTED ROUTE. Every earlier chain to Theorem 1.1 in this folder passes through the sealed
step `SplitGaussian123.tail_mass_of_corollary`, or its bound half
`MainTail123.tail_mass_bound_leaf`. That step is BLOCKED: its printed proof pairs rho with
1 minus rho, which needs chi real, and drops the boundary term of the partial summation after
display 4.28 on page 38. It is not known false, and no derivation of it from Corollary 3.2 and
the zero count of display 4.26 is known; that stays a QUESTION.

This file reaches the conclusion of Theorem 1.1 WITHOUT that step. The zeros above height
T = 10^8 / q are bounded by the two REPAIRED and PROVED forms of Lemma 4.5 already on main:
`Prep1121TailRepair.tail_mass_bound_repaired`, for every primitive chi, twice the integral of
display 4.35 plus the boundary term; and `Prep1121TailReal.tail_mass_bound_repaired_real`, for
chi real, the integral of display 4.35 plus the boundary term. At T = 10^8 / q the boundary
term is evaluated with display 4.86 on page 56, and the price is only the first constant of
Theorem 1.1: 5.281e-22 becomes 1.83e-21 for every primitive chi, and 9.2e-22 for chi real.
Every other constant of Theorem 1.1 is unchanged. So the statements here are NOT
`Decomp123.Theorem11`; they are the same statement with a weaker first constant, and they are
what the paper's method proves once the two gaps of Lemma 4.5 are closed honestly.

Inputs that remain for `theorem_1_1_repaired_of_book`, both named and both cited: BookZeroCount,
P0014 page 38 display 4.26 in the one sided form of the book, page 431 display 16.21; and
HelfgottInput, the verified zeros, P0014 page 56. Display 4.20 of page 36, Pomerance 2011
Theorem 1, and Lemma 4.1 in the lab's corrected form are PROVED on main and are wired in; the
intermediate `theorem_1_1_repaired_of_named` still takes them as arguments. The sealed residue step `SplitGaussian123.residue_log_derivative_bound`, which
has no zero hypothesis and is open as stated, is not used either: the residue enters through
`MainPV123.residue_main_conj_bound_of_zeros_of_PV`, which carries the zero hypothesis of
Lemma 4.2, pages 35 to 37.

No open step is written in this file. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.MainRepairedTail1129
open Real LeanLab.HelfgottArcs LeanLab.HelfgottMajor.SplitGaussian123

/-- PROVED. P0014 pages 43 and 44, the triangle inequality and arithmetic that combine Lemmas
4.1, 4.4 and 4.5 into display 4.43, with the bound on the zeros above T left as a free budget
H times x. Same proof as `Lemma41Corrected123.assembly_of_components_corrected`, which is the
case where H is the printed bound of display 4.35 with 4.36 and 4.41. -/
theorem assembly_of_components_budget (x : ℝ) (hx : 1 ≤ x) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T H : ℝ)
    (hformula : ∃ R : ℂ, ‖R‖ ≤ 3 * log q + 13.347 * |δ| + 16.695 + log x ∧
      ‖Schi etaHeart χ δ x - (if q = 1 then fhat etaHeart (-δ) * x else 0) +
        lowZeros χ δ x T + highZeros χ δ x T + R‖ ≤
        (log q + 6.01) * (1 + 6 * |δ|) / sqrt x)
    (hL : ‖lowZeros χ δ x T‖ ≤
      (2.337 * sqrt T * log (q * T) + 21.817 * sqrt T +
        2.85 * log q + 74.38 - 2) * sqrt x)
    (hH : ‖highZeros χ δ x T‖ ≤ H * x) :
    ‖Schi etaHeart χ δ x - (if q = 1 then fhat etaHeart (-δ) * x else 0)‖ ≤
      (H +
        (2.337 * sqrt T * log (q * T) + 21.817 * sqrt T + 2.85 * log q + 74.38) /
          sqrt x + (3 * log q + 14 * |δ| + 17) / x +
        (log q + 6) * (1 + 6 * |δ|) / (x * sqrt x)) * x := by
  obtain ⟨R, hR, hE⟩ := hformula
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < sqrt x := sqrt_pos.mpr hx0
  have hbudget := contour_residue_budget (q : ℝ) |δ| x hx (abs_nonneg δ)
  have hlogx : log x ≤ 2 * sqrt x := by
    have h := log_le_sub_one_of_pos hs0
    rw [log_sqrt hx0.le] at h
    linarith
  have htri : ‖Schi etaHeart χ δ x -
      (if q = 1 then fhat etaHeart (-δ) * x else 0)‖ ≤
      ‖Schi etaHeart χ δ x - (if q = 1 then fhat etaHeart (-δ) * x else 0) +
        lowZeros χ δ x T + highZeros χ δ x T + R‖ +
        ‖lowZeros χ δ x T‖ + ‖highZeros χ δ x T‖ + ‖R‖ := by
    calc
      _ = ‖(Schi etaHeart χ δ x - (if q = 1 then fhat etaHeart (-δ) * x else 0) +
          lowZeros χ δ x T + highZeros χ δ x T + R) -
          lowZeros χ δ x T - highZeros χ δ x T - R‖ := by congr 1; abel
      _ ≤ _ := (norm_sub_le _ _).trans (by
        gcongr
        exact (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _))
  have heq :
      (H +
        (2.337 * sqrt T * log (q * T) + 21.817 * sqrt T + 2.85 * log q + 74.38) /
          sqrt x + (3 * log q + 14 * |δ| + 17) / x +
        (log q + 6) * (1 + 6 * |δ|) / (x * sqrt x)) * x =
      H * x +
        (2.337 * sqrt T * log (q * T) + 21.817 * sqrt T + 2.85 * log q + 74.38) *
          sqrt x + (3 * log q + 14 * |δ| + 17) +
        (log q + 6) * (1 + 6 * |δ|) / sqrt x := by
    generalize hroot : sqrt x = s
    have hxx : x = s ^ 2 := by rw [← hroot, sq_sqrt hx0.le]
    have hsne : s ≠ 0 := by rw [← hroot]; exact hs0.ne'
    rw [hxx]
    field_simp [hsne]
  rw [heq]
  linarith

/-- PROVED. P0014 page 56, display 4.86 and the first error line, for the repaired Lemma 4.5.
At the height T = 10^8 / q of display 4.86: 4.226 times the two tail integrals of display 4.35
is at most 5.281e-22, by `Decomp123.tail_bound` with displays 4.36 and 4.41; and 4.226 times
the envelope of display 4.34 at T times the one sided count error of the book, display 16.21,
which stands in for g of displays 4.25 and 4.26 in the boundary term of display 4.27 that the
paper drops after display 4.28 on page 38, is at most 1.924e-22. -/
theorem repaired_tail_numeric (q : ℕ) [NeZero q] (hq : (q : ℝ) ≤ 300000) (δ : ℝ)
    (hδ : |δ| ≤ 1200000 / (q : ℝ)) :
    4.226 * (TailIntegral123.expTailIntegral q (1e8 / (q : ℝ)) +
        TailIntegral123.gaussianTailIntegral q δ (1e8 / (q : ℝ))) ≤ 5.281e-22 ∧
    4.226 * Prep1121TailRepair.tailEnv δ (1e8 / (q : ℝ)) *
        ZeroCount1623.bookError q (1e8 / (q : ℝ)) ≤ 1.924e-22 := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
  have hq0 : (0 : ℝ) < q := by linarith
  obtain ⟨hT3, hT⟩ := Decomp123.height_conditions hq1 hq hδ
  have hT100 : (100 : ℝ) ≤ 1e8 / (q : ℝ) := (le_max_right _ _).trans hT
  have hqT : (q : ℝ) * (1e8 / (q : ℝ)) = 1e8 := by field_simp
  have hL0 : 0 ≤ log (1e8 / (2 * π)) := log_nonneg (by
    rw [le_div_iff₀ (by positivity)]
    linarith [pi_lt_four])
  have hLlt := LeanLab.HelfgottMajor.L_lt
  constructor
  · -- displays 4.36 and 4.41, then the first error line of page 56
    have he := TailIntegral123.exp_integral_bound q (1e8 / (q : ℝ)) hT100
    have hg : TailIntegral123.gaussianTailIntegral q δ (1e8 / (q : ℝ)) ≤
        0.18787 * |δ| * log (q * (1e8 / (q : ℝ)) / (2 * π)) *
          exp (-0.1065 * ((1e8 / (q : ℝ)) / (π * |δ|)) ^ 2) := by
      by_cases hd : δ = 0
      · simp [hd, TailIntegral123.gaussianTailIntegral]
      · exact TailIntegral123.gaussian_integral_bound q δ (1e8 / (q : ℝ)) hd hT
    have ht := Decomp123.tail_bound hq1 hq hδ
    rw [hqT] at he hg ht
    have hpos1 := mul_nonneg hL0 (exp_pos (-0.1598 * (1e8 / (q : ℝ)))).le
    have hpos2 := mul_nonneg hL0 (mul_nonneg (abs_nonneg δ)
      (exp_pos (-0.1065 * ((1e8 / (q : ℝ)) / (π * |δ|)) ^ 2)).le)
    nlinarith [he, hg, ht, hpos1, hpos2]
  · -- the boundary term
    have hE := LeanLab.HelfgottMajor.A1 hT3
    have hE' : exp (-0.1598 * (1e8 / (q : ℝ))) ≤ 7.3551e-24 := by linarith
    have hEnv : Prep1121TailRepair.tailEnv δ (1e8 / (q : ℝ)) ≤ 7.3552e-24 := by
      unfold Prep1121TailRepair.tailEnv
      by_cases hd : δ = 0
      · rw [if_pos hd]; linarith
      · rw [if_neg hd]
        have hG := LeanLab.HelfgottMajor.A2 (Decomp123.ratio_condition hq1 hδ hd)
        linarith
    have hlog8 : log (8 : ℝ) = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have h2pi : log (2 * π) ≤ log 8 :=
      Real.log_le_log (by positivity) (by linarith [pi_lt_four])
    have hsplit : log (1e8 : ℝ) = log (1e8 / (2 * π)) + log (2 * π) := by
      rw [Real.log_div (by norm_num) (by positivity)]; ring
    have hlog0 : 0 ≤ log (1e8 : ℝ) := log_nonneg (by norm_num)
    have hBook : ZeroCount1623.bookError q (1e8 / (q : ℝ)) ≤ 6.1884 := by
      unfold ZeroCount1623.bookError
      rw [hqT]
      linarith [Real.log_two_lt_d9]
    have hBook0 : 0 ≤ ZeroCount1623.bookError q (1e8 / (q : ℝ)) := by
      unfold ZeroCount1623.bookError
      rw [hqT]
      linarith
    have hprod := mul_le_mul hEnv hBook hBook0 (by norm_num : (0 : ℝ) ≤ 7.3552e-24)
    have hnum : (4.226 : ℝ) * (7.3552e-24 * 6.1884) ≤ 1.924e-22 := by norm_num
    calc
      4.226 * Prep1121TailRepair.tailEnv δ (1e8 / (q : ℝ)) *
          ZeroCount1623.bookError q (1e8 / (q : ℝ)) =
          4.226 * (Prep1121TailRepair.tailEnv δ (1e8 / (q : ℝ)) *
            ZeroCount1623.bookError q (1e8 / (q : ℝ))) := by ring
      _ ≤ 4.226 * (7.3552e-24 * 6.1884) := mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ ≤ _ := hnum

/-- PROVED, CONDITIONAL ON the named inputs hPV, hB and hG and on Lemma 4.1 corrected, h41.
P0014 Theorem 1.1, page 3, proof on pages 56 and 57, with the bound on the zeros above the
height 10^8 / q of display 4.86 left as a free budget: if their sum has norm at most H x and
H is at most C, the conclusion of Theorem 1.1 holds with first constant C. The other three
terms are handled exactly as in `Decomp123.error_bound`. -/
theorem major_shape_of_high_budget
    (hPV : MainHyps123.PolyaVinogradov420)
    (hB : MainHyps123.BookZeroCount)
    (h41 : type_of% @Lemma41Leaf123.lemma_4_1_gaussian_corrected)
    (hG : HelfgottInput) (x : ℝ) (hx : 10 ^ 8 ≤ x) (q : ℕ) [NeZero q]
    (hq : q ≤ 300000) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ : ℝ)
    (hδ : |δ| ≤ 4 * 300000 / q) (H C : ℝ)
    (hH : ‖highZeros χ δ x (1e8 / (q : ℝ))‖ ≤ H * x) (hHC : H ≤ C) :
    MajorShape etaHeart χ δ x (C + 1 / sqrt x * (650400 / sqrt q + 112)) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
  have hq' : (q : ℝ) ≤ 300000 := by exact_mod_cast hq
  have hδ' : |δ| ≤ 1200000 / (q : ℝ) := by norm_num at hδ ⊢; exact hδ
  have hx' : (1e8 : ℝ) ≤ x := by norm_num at hx ⊢; exact hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hz := Decomp123.verified_zeros hG q hq χ hχ
  have hT := (Decomp123.height_conditions hq1 hq' hδ').2
  have hform := MainAssemblyParts123.explicit_formula_remainder_corrected_of_parts h41
    (fun χ hχ hz => MainPV123.residue_main_conj_bound_of_zeros_of_PV hPV χ hχ hz)
    x hx1 q χ hχ δ (1e8 / (q : ℝ)) hT hz
  have hlow := MainBook123.low_zero_bound_slack_of_book hB x hx1 q χ hχ δ (1e8 / (q : ℝ)) hT hz
  have hp := assembly_of_components_budget x hx1 q χ δ (1e8 / (q : ℝ)) H hform hlow hH
  obtain ⟨h1, h2, h3⟩ := Decomp123.coefficient_bounds hq1 hq' hδ'
  have h1' := div_le_div_of_nonneg_right h1 (sqrt_nonneg x)
  have h2' := div_le_div_of_nonneg_right h2 (by linarith : 0 ≤ x)
  have h3' := div_le_div_of_nonneg_right h3 (by positivity : 0 ≤ x * sqrt x)
  have ha := Decomp123.absorb_remainders hq1 hx'
  unfold MajorShape
  exact hp.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

/-- PROVED, CONDITIONAL ON hPV, hB, hG and h41. P0014 Theorem 1.1, page 3, for every primitive
chi, with the REPAIRED Lemma 4.5: first constant 1.83e-21 in place of 5.281e-22, every other
constant as printed. The zeros above 10^8 / q are bounded by
`Prep1121TailWire.tail_mass_integral_repaired`, with no pairing and with the boundary term,
so neither `SplitGaussian123.tail_mass_of_corollary` nor `MainTail123.tail_mass_bound_leaf`
is used. Corollary 3.2 at k equal to 0 enters through `Prep1122A33Uncond.corollary_3_2_k0`. -/
theorem theorem_1_1_repaired_of_named
    (hPV : MainHyps123.PolyaVinogradov420)
    (hB : MainHyps123.BookZeroCount)
    (h41 : type_of% @Lemma41Leaf123.lemma_4_1_gaussian_corrected)
    (hG : HelfgottInput) (x : ℝ) (hx : 10 ^ 8 ≤ x) (q : ℕ) [NeZero q]
    (hq : q ≤ 300000) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ : ℝ)
    (hδ : |δ| ≤ 4 * 300000 / q) :
    MajorShape etaHeart χ δ x (1.83e-21 + 1 / sqrt x * (650400 / sqrt q + 112)) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
  have hq' : (q : ℝ) ≤ 300000 := by exact_mod_cast hq
  have hδ' : |δ| ≤ 1200000 / (q : ℝ) := by norm_num at hδ ⊢; exact hδ
  have hx1 : (1 : ℝ) ≤ x := by
    have hx' : (1e8 : ℝ) ≤ x := by norm_num at hx ⊢; exact hx
    linarith
  have hT := (Decomp123.height_conditions hq1 hq' hδ').2
  have hH := Prep1121TailWire.tail_mass_integral_repaired hB q χ hχ δ x (1e8 / (q : ℝ)) hx1 hT
    (fun s h0 h1 hτ => Prep1122A33Uncond.corollary_3_2_k0 δ s h0 h1 hτ)
  obtain ⟨hn1, hn2⟩ := repaired_tail_numeric q hq' δ hδ'
  exact major_shape_of_high_budget hPV hB h41 hG x hx q hq χ hχ δ hδ _ _ hH (by linarith)

/-- PROVED, CONDITIONAL ON hPV, hB, hG and h41. P0014 Theorem 1.1, page 3, for primitive REAL
chi, stated as chi squared equal to 1, with the pairing of display 4.33 on page 41, which is
valid for real chi, and the boundary term of display 4.27, dropped after display 4.28, kept:
first constant 9.2e-22 in place of 5.281e-22, every other constant as printed. The zeros above 10^8 / q are bounded by
`Prep1121TailReal.tail_mass_bound_repaired_real`. -/
theorem theorem_1_1_repaired_real_of_named
    (hPV : MainHyps123.PolyaVinogradov420)
    (hB : MainHyps123.BookZeroCount)
    (h41 : type_of% @Lemma41Leaf123.lemma_4_1_gaussian_corrected)
    (hG : HelfgottInput) (x : ℝ) (hx : 10 ^ 8 ≤ x) (q : ℕ) [NeZero q]
    (hq : q ≤ 300000) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hreal : χ ^ 2 = 1) (δ : ℝ)
    (hδ : |δ| ≤ 4 * 300000 / q) :
    MajorShape etaHeart χ δ x (9.2e-22 + 1 / sqrt x * (650400 / sqrt q + 112)) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
  have hq' : (q : ℝ) ≤ 300000 := by exact_mod_cast hq
  have hδ' : |δ| ≤ 1200000 / (q : ℝ) := by norm_num at hδ ⊢; exact hδ
  have hx1 : (1 : ℝ) ≤ x := by
    have hx' : (1e8 : ℝ) ≤ x := by norm_num at hx ⊢; exact hx
    linarith
  have hT := (Decomp123.height_conditions hq1 hq' hδ').2
  obtain ⟨hs, hb⟩ := Prep1121TailReal.tail_mass_bound_repaired_real hB q χ hχ hreal δ
    (1e8 / (q : ℝ)) hT (fun s h0 h1 hτ => Prep1122A33Uncond.corollary_3_2_k0 δ s h0 h1 hτ)
  have hH := high_zero_bound_of_mass χ δ x (1e8 / (q : ℝ)) _ hx1 hs hb
  obtain ⟨hn1, hn2⟩ := repaired_tail_numeric q hq' δ hδ'
  exact major_shape_of_high_budget hPV hB h41 hG x hx q hq χ hχ δ hδ _ _ hH (by linarith)

/-- PROVED, CONDITIONAL ON hB and hG ONLY. P0014 Theorem 1.1, page 3, for every primitive chi,
with the repaired first constant 1.83e-21. The two named inputs left are the cited zero count
BookZeroCount, P0014 page 38 display 4.26 in the one sided form of the book, page 431 display
16.21, and HelfgottInput, the verified zeros of page 56. Display 4.20 comes PROVED from
`PVTailWire1122.polya_vinogradov_4_20`, Lemma 4.1 corrected comes PROVED from
`Lemma41Frontier1122.lemma_4_1_gaussian_corrected_frontier`, and Corollary 3.2 at k equal to 0
comes PROVED from `Prep1122A33Uncond.corollary_3_2_k0`. No form of the blocked Lemma 4.5 step
and no form of the sealed residue step is used. -/
theorem theorem_1_1_repaired_of_book
    (hB : MainHyps123.BookZeroCount)
    (hG : HelfgottInput) (x : ℝ) (hx : 10 ^ 8 ≤ x) (q : ℕ) [NeZero q]
    (hq : q ≤ 300000) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ : ℝ)
    (hδ : |δ| ≤ 4 * 300000 / q) :
    MajorShape etaHeart χ δ x (1.83e-21 + 1 / sqrt x * (650400 / sqrt q + 112)) :=
  theorem_1_1_repaired_of_named
    (fun _ _ χ hχ hq => PVTailWire1122.polya_vinogradov_4_20 χ hχ hq)
    hB
    Lemma41Frontier1122.lemma_4_1_gaussian_corrected_frontier
    hG x hx q hq χ hχ δ hδ

/-- PROVED, CONDITIONAL ON hB and hG ONLY. P0014 Theorem 1.1, page 3, for primitive REAL chi,
with the first constant 9.2e-22, through the same proved chain as
`theorem_1_1_repaired_of_book`. -/
theorem theorem_1_1_repaired_real_of_book
    (hB : MainHyps123.BookZeroCount)
    (hG : HelfgottInput) (x : ℝ) (hx : 10 ^ 8 ≤ x) (q : ℕ) [NeZero q]
    (hq : q ≤ 300000) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hreal : χ ^ 2 = 1) (δ : ℝ)
    (hδ : |δ| ≤ 4 * 300000 / q) :
    MajorShape etaHeart χ δ x (9.2e-22 + 1 / sqrt x * (650400 / sqrt q + 112)) :=
  theorem_1_1_repaired_real_of_named
    (fun _ _ χ hχ hq => PVTailWire1122.polya_vinogradov_4_20 χ hχ hq)
    hB
    Lemma41Frontier1122.lemma_4_1_gaussian_corrected_frontier
    hG x hx q hq χ hχ hreal δ hδ

/-- The repaired Theorem 1.1 for every primitive chi with the zero count taken from the sealed
open LEAF `ZeroCount1623.book_zero_count`. By `theorem_1_1_repaired_of_book` that LEAF is the
ONLY open declaration it rests on; see ClosureAudit1129. -/
theorem theorem_1_1_repaired_frontier
    (hG : HelfgottInput) (x : ℝ) (hx : 10 ^ 8 ≤ x) (q : ℕ) [NeZero q]
    (hq : q ≤ 300000) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ : ℝ)
    (hδ : |δ| ≤ 4 * 300000 / q) :
    MajorShape etaHeart χ δ x (1.83e-21 + 1 / sqrt x * (650400 / sqrt q + 112)) :=
  theorem_1_1_repaired_of_book MainHyps123.book_zero_count_named_match
    hG x hx q hq χ hχ δ hδ

/-- The repaired Theorem 1.1 for primitive real chi, zero count from the sealed open LEAF. -/
theorem theorem_1_1_repaired_real_frontier
    (hG : HelfgottInput) (x : ℝ) (hx : 10 ^ 8 ≤ x) (q : ℕ) [NeZero q]
    (hq : q ≤ 300000) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hreal : χ ^ 2 = 1) (δ : ℝ)
    (hδ : |δ| ≤ 4 * 300000 / q) :
    MajorShape etaHeart χ δ x (9.2e-22 + 1 / sqrt x * (650400 / sqrt q + 112)) :=
  theorem_1_1_repaired_real_of_book MainHyps123.book_zero_count_named_match
    hG x hx q hq χ hχ hreal δ hδ

end LeanLab.HelfgottMajor.MainRepairedTail1129

#print axioms LeanLab.HelfgottMajor.MainRepairedTail1129.assembly_of_components_budget
#print axioms LeanLab.HelfgottMajor.MainRepairedTail1129.repaired_tail_numeric
#print axioms LeanLab.HelfgottMajor.MainRepairedTail1129.major_shape_of_high_budget
#print axioms LeanLab.HelfgottMajor.MainRepairedTail1129.theorem_1_1_repaired_of_named
#print axioms LeanLab.HelfgottMajor.MainRepairedTail1129.theorem_1_1_repaired_real_of_named
#print axioms LeanLab.HelfgottMajor.MainRepairedTail1129.theorem_1_1_repaired_of_book
#print axioms LeanLab.HelfgottMajor.MainRepairedTail1129.theorem_1_1_repaired_real_of_book
#print axioms LeanLab.HelfgottMajor.MainRepairedTail1129.theorem_1_1_repaired_frontier
#print axioms LeanLab.HelfgottMajor.MainRepairedTail1129.theorem_1_1_repaired_real_frontier
