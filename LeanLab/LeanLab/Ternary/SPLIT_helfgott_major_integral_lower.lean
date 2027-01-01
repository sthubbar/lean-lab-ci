/-
Split of the sealed major arc lower bound for the ternary Goldbach Fourier
integral into five smaller leaves. The sealed statement stays untouched in
Decomp420b.lean; this file derives the same bound from the leaves below.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Ternary.Decomp420b

namespace LeanLab.Ternary.Task420
open Finset MeasureTheory

/-- LEAF. Equation (7.24) of the major arc analysis, in sum form. The integral
of the real part of the Fourier integrand over the major arcs is a principal
main term plus an error: there are reals `P` and `E` with the identity and the
two budget bounds, namely `P` at least `1.058298 / κ` times `xOf N ^ 2` and
`|E|` at most `7.881e-7` times `xOf N ^ 2`. This is the analytic core of the
argument: the character expansion on the arcs, the principal character main
term and the accumulated arc errors. One identity and one pair of estimates. -/
theorem major_main_error_split (N : ℕ) (ho : Odd N)
    (hN : (10 : ℝ) ^ (27 : ℕ) ≤ N) :
    ∃ P E : ℝ,
      (∫ α in Set.Ioc (0 : ℝ) 1 ∩ helfgottMajorArcs (LeanLab.Helfgott2013.xOf N),
        (helfgottIntegrand N α).re) = P + E ∧
        1.058298 / LeanLab.Helfgott2013.κ * LeanLab.Helfgott2013.xOf N ^ 2 ≤ P ∧
          |E| ≤ 7.881e-7 * LeanLab.Helfgott2013.xOf N ^ 2 := by
  sorry

/-- LEAF. The real part of the integral over the major arcs is the integral of
the real part of the integrand. One identity between complex and real
integration. This is the step that lets the arc analysis run on real-valued
integrands. -/
theorem integral_re_eq (N : ℕ)
    (hfi : IntegrableOn (helfgottIntegrand N)
      (Set.Ioc (0 : ℝ) 1 ∩ helfgottMajorArcs (LeanLab.Helfgott2013.xOf N))) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ helfgottMajorArcs (LeanLab.Helfgott2013.xOf N),
      helfgottIntegrand N α).re =
      ∫ α in Set.Ioc (0 : ℝ) 1 ∩ helfgottMajorArcs (LeanLab.Helfgott2013.xOf N),
        (helfgottIntegrand N α).re := by
  simpa using (integral_re hfi).symm

/-- LEAF. The Fourier integrand is integrable on the major arc measurable set.
One integrability estimate, inherited from the circle integral of the absolutely
summable coefficient sequences. This is what the real-part identity needs. -/
theorem integrableOn_helfgottIntegrand_major (N : ℕ)
    (hN : (10 : ℝ) ^ (27 : ℕ) ≤ N) :
    IntegrableOn (helfgottIntegrand N)
      (Set.Ioc (0 : ℝ) 1 ∩ helfgottMajorArcs (LeanLab.Helfgott2013.xOf N)) := by
  exact (helfgott_fourier_identity N hN).1.mono_set Set.inter_subset_left

/-- LEAF. Adding the main term lower bound and the error bound: the sum `P + E`
is at least `1.058298 / κ - 7.881e-7` times `xOf N ^ 2`. One inequality between
real numbers, no arcs. This is the transfer step from the two budget bounds to
a single lower bound. -/
theorem major_split_lower (N : ℕ) {P E : ℝ}
    (hP : 1.058298 / LeanLab.Helfgott2013.κ * LeanLab.Helfgott2013.xOf N ^ 2 ≤ P)
    (hE : |E| ≤ 7.881e-7 * LeanLab.Helfgott2013.xOf N ^ 2) :
    (1.058298 / LeanLab.Helfgott2013.κ - 7.881e-7) * LeanLab.Helfgott2013.xOf N ^ 2 ≤
      P + E := by
  have hE' : -(7.881e-7 * LeanLab.Helfgott2013.xOf N ^ 2) ≤ E := (abs_le.mp hE).1
  have h1 : 1.058298 / LeanLab.Helfgott2013.κ * LeanLab.Helfgott2013.xOf N ^ 2 -
      7.881e-7 * LeanLab.Helfgott2013.xOf N ^ 2 ≤ P + E := by linarith
  have h2 : (1.058298 / LeanLab.Helfgott2013.κ - 7.881e-7) *
      LeanLab.Helfgott2013.xOf N ^ 2 =
      1.058298 / LeanLab.Helfgott2013.κ * LeanLab.Helfgott2013.xOf N ^ 2 -
        7.881e-7 * LeanLab.Helfgott2013.xOf N ^ 2 := by ring
  linarith

/-- LEAF. The printed budget arithmetic: the bound `1.058259` times `xOf N ^ 2`
divided by `κ` sits below `1.058298 / κ - 7.881e-7` times `xOf N ^ 2`. One pure
inequality between real numbers, the final constant check. -/
theorem scaled_major_total (N : ℕ) :
    1.058259 * LeanLab.Helfgott2013.xOf N ^ 2 / LeanLab.Helfgott2013.κ ≤
      (1.058298 / LeanLab.Helfgott2013.κ - 7.881e-7) * LeanLab.Helfgott2013.xOf N ^ 2 := by
  have hm : (1.058259 : ℝ) / LeanLab.Helfgott2013.κ ≤
      1.058298 / LeanLab.Helfgott2013.κ - 7.881e-7 := by
    unfold LeanLab.Helfgott2013.κ
    norm_num
  have h := mul_le_mul_of_nonneg_right hm (sq_nonneg (LeanLab.Helfgott2013.xOf N))
  have e : 1.058259 * LeanLab.Helfgott2013.xOf N ^ 2 / LeanLab.Helfgott2013.κ =
      1.058259 / LeanLab.Helfgott2013.κ * LeanLab.Helfgott2013.xOf N ^ 2 := by ring
  rw [e]
  exact h

/-- The sealed major arc lower bound, assembled from the five leaves with no
remaining open goal. The statement is character for character the sealed one in
Decomp420b.lean; the proof routes through the arc split, the real-part identity
and the budget arithmetic. -/
theorem helfgott_major_integral_lower_split (N : ℕ) (ho : Odd N)
    (hN : (10 : ℝ) ^ (27 : ℕ) ≤ N) :
    1.058259 * LeanLab.Helfgott2013.xOf N ^ 2 / LeanLab.Helfgott2013.κ ≤
      (∫ α in Set.Ioc (0 : ℝ) 1 ∩ helfgottMajorArcs (LeanLab.Helfgott2013.xOf N),
        helfgottIntegrand N α).re := by
  have hfi := integrableOn_helfgottIntegrand_major N hN
  rw [integral_re_eq N hfi]
  obtain ⟨P, E, hsplit, hP, hE⟩ := major_main_error_split N ho hN
  rw [hsplit]
  exact (scaled_major_total N).trans (major_split_lower N hP hE)

end LeanLab.Ternary.Task420
