/-
BURST 2026-11-22, session S111, burst-20261122. SPLIT of the edge LEAFs
SecondDyadicCases1122.case1_edge, SecondDyadicCases1122.case2_edge and
SecondDyadicCase3Split1122.case3_edge, Lemma 3.4 Cases 1 to 3 of Kumchev and Liu
2007, P0088, arXiv 0801.0130, pages 11 to 12, on the stretch t in [Y - 2H, Y] of
the second sum of display 52, page 15, in window form.

AUDIT of the S81 obstruction. The obstruction is not real. S81 bounded the
short sum by its number of terms times the maximum coefficient, which loses the
maximum of tau. The l1 route works: for t in [Y - 2H, Y] every m in the short
sum lies in the window, so sqrt of Y - 2H < m < sqrt Y, an interval of length at
most 2H Y^(-1/2). The coefficient of m has modulus at most the number of block
primes p dividing m, at most 2 since p > Y^(1/6) and m < Y^(1/2), times tau of
m / p, at most tau of m. With tau of m at most twice the number of divisors up to
the square root, the sum of tau over an interval of length l ending below N is
at most 2 l times 1 + log N plus 2 sqrt N. Here N is about Y^(1/2) and
l is about H Y^(-1/2), so the squared short sum is at most a constant times
H^2 Y^(-1) log^2 X plus Y^(1/2). Since H is at most Y L^(-4B), the first is at
most H L^(-4B) log^2 X; since Y = X^(7/12 + eps/2) and H is at least
X^(7/18 + eps) L^(-4B) with 7/18 > 7/24, the second is at most H L^(-A) for large
X. So each edge holds for B0 about A/4 + 1, uniformly in M, D and alpha; no Shiu
type input is needed, and the window filter, which is a formalization artifact
of the window form, is harmless on the edge. Not treated in the paper, whose
short sums on page 10 carry no window filter.

This file PROVES each of the three edge LEAFs, checked by type_of%, from one
new LEAF edge_pointwise, the pointwise bound of the squared short sum on the
edge stretch described above, class MEDIUM, elementary, by the hyperbola bound
for tau over a short interval; and the integral reduction edge_integral_le,
PROVED.

S154, step second-dyadic-edges-p2: edge_pointwise is PROVED from coef_norm_le, PROVED, and
the LEAF tau_edge_sum MEDIUM of the new file SecondDyadicEdgePoint1123.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SecondDyadicCases1122
import LeanLab.KumchevLiu2007.SecondDyadicCase3Split1122
import LeanLab.KumchevLiu2007.SecondDyadicEdgePoint1123

namespace LeanLab.KumchevLiu2007.SecondDyadicEdges1123

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- PROVED from edge_pointwise. Exact statement of SecondDyadicCases1122.case1_edge. -/
theorem case1_edge : type_of% @SecondDyadicCases1122.case1_edge := fun A hA => by
  obtain ⟨B0, hB0, h⟩ := edge_all A hA
  refine ⟨B0, hB0, fun B hB ε hε hε' => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε hε'
  exact ⟨C, X0, hC, hX0, fun X H hX hlo hhi α _ _ _ _ _ _ M _ _ _ D _ _ =>
    k X H hX hlo hhi α M D⟩

/-- PROVED from edge_pointwise. Exact statement of SecondDyadicCases1122.case2_edge. -/
theorem case2_edge : type_of% @SecondDyadicCases1122.case2_edge := fun A hA => by
  obtain ⟨B0, hB0, h⟩ := edge_all A hA
  refine ⟨B0, hB0, fun B hB ε hε hε' => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε hε'
  exact ⟨C, X0, hC, hX0, fun X H hX hlo hhi α _ _ _ _ _ _ M _ _ _ D _ _ =>
    k X H hX hlo hhi α M D⟩

/-- PROVED from edge_pointwise. Exact statement of SecondDyadicCase3Split1122.case3_edge. -/
theorem case3_edge : type_of% @SecondDyadicCase3Split1122.case3_edge := fun A hA => by
  obtain ⟨B0, hB0, h⟩ := edge_all A hA
  refine ⟨B0, hB0, fun B hB ε hε hε' => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε hε'
  exact ⟨C, X0, hC, hX0, fun X H hX hlo hhi α _ _ _ _ _ _ M _ _ _ D _ =>
    k X H hX hlo hhi α M D⟩

example : type_of% @SecondDyadicCases1122.case1_edge := case1_edge
example : type_of% @SecondDyadicCases1122.case2_edge := case2_edge
example : type_of% @SecondDyadicCase3Split1122.case3_edge := case3_edge

end LeanLab.KumchevLiu2007.SecondDyadicEdges1123

#print axioms LeanLab.KumchevLiu2007.SecondDyadicEdges1123.edge_integral_le
#print axioms LeanLab.KumchevLiu2007.SecondDyadicEdges1123.H_nonneg
#print axioms LeanLab.KumchevLiu2007.SecondDyadicEdges1123.edge_all
#print axioms LeanLab.KumchevLiu2007.SecondDyadicEdges1123.case1_edge
#print axioms LeanLab.KumchevLiu2007.SecondDyadicEdges1123.case2_edge
#print axioms LeanLab.KumchevLiu2007.SecondDyadicEdges1123.case3_edge
