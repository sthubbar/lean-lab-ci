/-
P0069, Baker Harman Pintz 1997, pages 33 to 41, Diagram 1. Design queue Q2, run
20261209 architect. The discarded regions Gamma and Delta 1 to Delta 4 of the lower
minorant a0, stated in the coordinates alpha1, alpha2 of p1 equal to x to the alpha1 and
p2 equal to x to the alpha2, page 33, and the depth 4 discard data for
MinorantDefs1208.lowerMinorant along the standard decomposition path
p1 p2 n3 to p1 p2 p3 n4 to p1 p2 p3 p4 n5 of Lemmas 18, 22 and 23.
Definitions and elementary pilot lemmas only, no sorry.
Faithfulness notes. The paper discards only those C4 over these regions for which 4.2 is
unavailable, page 38 and page 41; the depth 4 data here discard every standard path C4
over the regions, a superset, so a0 stays a minorant but the loss may exceed the printed
four dimensional integrals 0.0003, 0.002, 0.002 and 0.0003 of page 41. The lower cutoff
of each further Buchstab step is not printed; it is the parameter w here. The discarded
C6, page 33, are not described by any printed region and stay a parameter.
The quadrilateral is printed T on page 39 and named Gamma on pages 33 and 41.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.MinorantDefs1208

namespace LeanLab.BHP1997.Regions1209
open Classical
open LeanLab.BHP1997.Task308
open LeanLab.BHP1997.MinorantDefs1208

/-- P0069 page 37, the display defining the small triangle Delta 1:
alpha1 at most 0.3, alpha1 plus 3 alpha2 at least 0.82, alpha2 at most 0.18.
AI wrote the Lean code. Binary Goldbach is open. -/
def delta1Region (a1 a2 : ℝ) : Prop :=
  a1 ≤ 0.3 ∧ 0.82 ≤ a1 + 3 * a2 ∧ a2 ≤ 0.18

/-- P0069 page 38, the display defining the triangle Delta 2:
alpha1 plus 4 alpha2 at least 0.82, alpha2 at most alpha1, alpha1 plus alpha2 at most
0.36. AI wrote the Lean code. Binary Goldbach is open. -/
def delta2Region (a1 a2 : ℝ) : Prop :=
  0.82 ≤ a1 + 4 * a2 ∧ a2 ≤ a1 ∧ a1 + a2 ≤ 0.36

/-- P0069 page 38, the display defining the triangle Delta 3:
alpha2 at most 0.18, alpha1 at most 0.36, alpha1 plus 3 alpha2 at least 0.82.
Within region 4.28 the paper discards over Delta 3 minus Delta 1.
AI wrote the Lean code. Binary Goldbach is open. -/
def delta3Region (a1 a2 : ℝ) : Prop :=
  a2 ≤ 0.18 ∧ a1 ≤ 0.36 ∧ 0.82 ≤ a1 + 3 * a2

/-- P0069 page 39, the display defining the quadrilateral printed T and called Gamma on
pages 33 and 41: alpha2 at most alpha1 at most 0.36, alpha1 plus 2 alpha2 at most 1,
alpha1 plus alpha2 at least 0.64. AI wrote the Lean code. Binary Goldbach is open. -/
def gammaRegion (a1 a2 : ℝ) : Prop :=
  a2 ≤ a1 ∧ a1 ≤ 0.36 ∧ a1 + 2 * a2 ≤ 1 ∧ 0.64 ≤ a1 + a2

/-- P0069 page 41, the display defining the triangle Delta 4:
alpha2 at most 0.18, alpha1 at most 0.5, alpha1 plus 2 alpha2 at least 0.82.
AI wrote the Lean code. Binary Goldbach is open. -/
def delta4Region (a1 a2 : ℝ) : Prop :=
  a2 ≤ 0.18 ∧ a1 ≤ 0.5 ∧ 0.82 ≤ a1 + 2 * a2

/-- P0069 pages 33 and 41, Diagram 1, the union of the discarded regions Gamma and
Delta 1 to Delta 4 in the alpha1, alpha2 plane.
AI wrote the Lean code. Binary Goldbach is open. -/
def discardPlane (a1 a2 : ℝ) : Prop :=
  gammaRegion a1 a2 ∨ delta1Region a1 a2 ∨ delta2Region a1 a2 ∨
    delta3Region a1 a2 ∨ delta4Region a1 a2

/-- P0069 page 37, Delta 1 is contained in Delta 3, as printed under the display of
Delta 1. Pilot, PROVED. AI wrote the Lean code. Binary Goldbach is open. -/
theorem delta1_sub_delta3 {a1 a2 : ℝ} (h : delta1Region a1 a2) : delta3Region a1 a2 := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h3, by linarith [show (0.3 : ℝ) ≤ 0.36 by norm_num], h2⟩

/-- P0069 pages 33 to 41, so Delta 1 may be dropped from the union.
Pilot, PROVED. AI wrote the Lean code. Binary Goldbach is open. -/
theorem discardPlane_iff (a1 a2 : ℝ) : discardPlane a1 a2 ↔
    gammaRegion a1 a2 ∨ delta2Region a1 a2 ∨ delta3Region a1 a2 ∨ delta4Region a1 a2 := by
  unfold discardPlane
  constructor
  · rintro (h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl (delta1_sub_delta3 h)))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- P0069 page 32, display 4.24, and page 33, the order region of a standard path C4 in
exponents a0 to a3 of p1, p2, p3, p4: 11/90 at most alpha2 below alpha1 at most 1/2,
from the term c k of 3, and w at most a3 below a2 below a1 with a2 at least w, from two
further Buchstab steps with lower cutoff x to the power w.
AI wrote the Lean code. Binary Goldbach is open. -/
def standardOrder4 (w : ℝ) (a : Fin 4 → ℝ) : Prop :=
  11 / 90 ≤ a 1 ∧ a 1 < a 0 ∧ a 0 ≤ 1 / 2 ∧ w ≤ a 2 ∧ a 2 < a 1 ∧ w ≤ a 3 ∧ a 3 < a 2

/-- P0069 pages 33 to 41, the depth 4 discard region D4 for lowerMinorant: a standard
path C4 whose p1, p2 lie in the discarded plane Gamma or Delta j.
AI wrote the Lean code. Binary Goldbach is open. -/
def lowerDiscard4 (w : ℝ) (a : Fin 4 → ℝ) : Prop :=
  standardOrder4 w a ∧ discardPlane (a 0) (a 1)

/-- P0069 page 32, display 4.25 with j equal to 4, the cutoffs z4 of the standard path:
the cutoff of n i is n i itself for i at most 3, so that psi of n i and n i is the
indicator that n i is a prime or 1, and the cutoff of n5 is p4.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def lowerCut4 (n : Fin 5 → ℕ) (i : Fin 5) : ℝ :=
  if i = 4 then (n 3 : ℝ) else (n i : ℝ)

/-- P0069 pages 32 to 41, the lower minorant a0 with the printed depth 4 discard data
fixed and the unprinted C6 discard data D6, z6 still a parameter.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def lowerMinorantPrinted (w : ℝ) (D6 : (Fin 6 → ℝ) → Prop)
    (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  lowerMinorant (lowerDiscard4 w) lowerCut4 D6 z6 x k

/-- P0069 pages 32 and 33, a0 at most the prime indicator on 2 at most k at most x for
the printed discard data. Pilot, PROVED from MinorantDefs1208.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem lowerMinorantPrinted_le_primeWeight (w : ℝ) (D6 : (Fin 6 → ℝ) → Prop)
    (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) {x : ℝ} {k : ℕ} (hk2 : 2 ≤ k) (hkx : (k : ℝ) ≤ x) :
    lowerMinorantPrinted w D6 z6 x k ≤ Decomp132.primeWeight k :=
  lowerMinorant_le_primeWeight (lowerDiscard4 w) lowerCut4 D6 z6 hk2 hkx

/-- P0069 pages 32 and 33, divisor bound for a0 with the printed discard data.
Pilot, PROVED from MinorantDefs1208. AI wrote the Lean code. Binary Goldbach is open. -/
theorem lowerMinorantPrinted_abs_le (w : ℝ) (D6 : (Fin 6 → ℝ) → Prop)
    (z6 : (Fin 7 → ℕ) → Fin 7 → ℝ) (x : ℝ) (k : ℕ) :
    |lowerMinorantPrinted w D6 z6 x k| ≤
      1 + (k.divisors.card : ℝ) ^ (4 + 1) + (k.divisors.card : ℝ) ^ (6 + 1) :=
  lowerMinorant_abs_le (lowerDiscard4 w) lowerCut4 D6 z6 x k

end LeanLab.BHP1997.Regions1209
