/-
BURST 2026-11-22, session S154, burst-20261122, STEP second-dyadic-edges-p2. SPLIT of the
MEDIUM LEAF SecondDyadicEdges1123.edge_pointwise, P0088 Kumchev and Liu 2007, Lemma 3.4
Cases 1 to 3, pages 11 to 12, the edge stretch t in [Y - 2H, Y] of the second sum of
display 52, page 15, in window form.
One PROVED step and one smaller LEAF:
* coef_norm_le, PROVED, the coefficient of m has modulus at most 2 tau of m: at most two block primes
  p at least Y^(1/6 + eps/2) divide m below Y^(1/2), and the inner Moebius sum over divisors
  of m/p has at most tau of m terms of modulus at most one.
* tau_edge_sum, LEAF MEDIUM, the squared sum of tau of m over the short edge interval is at most
  C H L^(-A), by the hyperbola bound for tau over an interval of length at most 2H Y^(-1/2)
  below Y^(1/2) and the H range of Theorem 1.
SecondDyadicEdges1123.edge_pointwise is PROVED from them, with the triangle inequality and
|e(m^2 alpha)| = 1.
S1 burst-20261127: tau_edge_sum is PROVED, from the hyperbola bound tau_sum_le and
edge_tau_core, with B0 = (A + 2)/4 and C = 136. This file has no sorry left.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SecondDyadicCases1122
import LeanLab.KumchevLiu2007.SecondDyadicCase3Split1122
import LeanLab.KumchevLiu2007.SecondDyadicEdgeCore870

#print axioms LeanLab.KumchevLiu2007.SecondDyadicEdgePoint1123.three_primes_le
#print axioms LeanLab.KumchevLiu2007.SecondDyadicEdgePoint1123.coef_norm_le
#print axioms LeanLab.KumchevLiu2007.SecondDyadicEdgePoint1123.edge_tau_core
#print axioms LeanLab.KumchevLiu2007.SecondDyadicEdgePoint1123.tau_edge_sum
