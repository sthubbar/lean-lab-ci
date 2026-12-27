/-
P0069 pages 48 and 53. The upper coefficient definitions are separate from the grid certificates.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SieveConditionsC165

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex DecompC165b

/-- Page 48, Lemma 33. The R, P1 and P2 alternatives for an ordered pair.
The R boundary at n equal to c1 is also covered by case 5.13 for small epsilon.
This paper Prop requires Claude review before merge. -/
def upperPairRegion (ε m n : ℝ) : Prop :=
  n ≤ m ∧ m ≤ 1/2 ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ n ∧
    n ≤ (36*(2*(1/16-1/10^5))-2)/11-ε ∧
    ((2*n-(2*(1/16-1/10^5))+ε ≤ m ∧
        m ≤ (36*(2*(1/16-1/10^5))-2)/11-ε) ∨
      |4*m+3*n-2| ≤ 2*(1/16-1/10^5)-ε ∨
      |4*m+n-2| ≤ 2*(1/16-1/10^5)-ε)

/-- Page 53. Twelve legal prime groupings for Lemma 33, leaving the residual factor in L.
This paper Prop requires Claude review before merge. -/
def upperPrimeCovered (ε a b c : ℝ) : Prop :=
  upperPairRegion ε a b ∨ upperPairRegion ε b a ∨
  upperPairRegion ε a c ∨ upperPairRegion ε c a ∨
  upperPairRegion ε b c ∨ upperPairRegion ε c b ∨
  upperPairRegion ε (a+b) c ∨ upperPairRegion ε c (a+b) ∨
  upperPairRegion ε (a+c) b ∨ upperPairRegion ε b (a+c) ∨
  upperPairRegion ε (b+c) a ∨ upperPairRegion ε a (b+c)

/-- P0069 Baker Harman Pintz 1997, Section 5, page 53. The sifting indicator psi(n, w): it is 1 when n has no prime factor below w. -/
noncomputable def upperRough (n : ℕ) (w : ℝ) : ℝ :=
  if ∀ p ∈ n.primeFactors, w ≤ (p : ℝ) then 1 else 0

/-- P0069 Baker Harman Pintz 1997, Section 5, page 53. The sifting indicator psi is nonnegative; used when terms are deleted from k_m. -/
theorem upperRough_nonneg (n : ℕ) (w : ℝ) : 0 ≤ upperRough n w := by
  unfold upperRough; split_ifs <;> norm_num

/-- P0069 Baker Harman Pintz 1997, Section 5, page 53, and Section 5 page 50. The exponent c1 = (1 + 7 theta2)/15 - eps with theta2 = 2(1/16 - 1/10^5). -/
noncomputable def upperC1 (ε : ℝ) : ℝ := (1+7*(2*(1/16-1/10^5)))/15-ε
/-- P0069 Baker Harman Pintz 1997, Section 5, page 53. The exponent c4 = 1/4 + theta2/8 - eps with theta2 = 2(1/16 - 1/10^5). -/
noncomputable def upperC4 (ε : ℝ) : ℝ := 1/4+(2*(1/16-1/10^5))/8-ε

/-- P0069 Baker Harman Pintz 1997, Section 5, page 53. The first term g_m = psi(m, Y^c1) of the four-term display. -/
noncomputable def upperG (ε Y : ℝ) (m : ℕ) : ℝ := upperRough m (Y ^ upperC1 ε)

/-- P0069 Baker Harman Pintz 1997, Section 5, page 53. The second term h_m: sum over p1 n2 = m, Y^c1 <= p1 < Y^c4, of psi(n2, Y^c1). -/
noncomputable def upperH (ε Y : ℝ) (m : ℕ) : ℝ :=
  ∑ p1 ∈ m.primeFactors.filter
      (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε),
    upperRough (m / p1 : ℕ) (Y ^ upperC1 ε)

/-- P0069 Baker Harman Pintz 1997, Section 5, page 53. The third term j_m: sum over p1 p2 n3 = m, Y^c1 <= p2 < p1 < Y^c4, of psi(n3, Y^c1). -/
noncomputable def upperJ (ε Y : ℝ) (m : ℕ) : ℝ :=
  ∑ p1 ∈ m.primeFactors.filter
      (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε),
    ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
        (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
      upperRough (m / p1 / p2 : ℕ) (Y ^ upperC1 ε)

/-- P0069 Baker Harman Pintz 1997, Section 5, page 53. The fourth term k_m: sum over p1 p2 p3 n4 = m, Y^c1 <= p3 < p2 < p1 < Y^c4, of psi(n4, p3). -/
noncomputable def upperK (ε Y : ℝ) (m : ℕ) : ℝ :=
  ∑ p1 ∈ m.primeFactors.filter
      (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε),
    ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
        (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
      ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
          (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
        upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ)

/-- P0069 Baker Harman Pintz 1997, Section 5, page 53. The part of k_m that is kept: the terms where Lemma 33 applies to an arrangement
of the exponents beta_i = log p_i / log Y, in the lab's conservative form upperPrimeCovered.
The other terms of k_m are the deleted set E of page 53, matching upperDeletedIntegrand. -/
noncomputable def upperKept (ε Y : ℝ) (m : ℕ) : ℝ :=
  ∑ p1 ∈ m.primeFactors.filter
      (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε),
    ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
        (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
      ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
          (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
        if upperPrimeCovered ε (Real.log p1 / Real.log Y) (Real.log p2 / Real.log Y)
            (Real.log p3 / Real.log Y) then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0

/-- P0069 Baker Harman Pintz 1997, Section 5, page 53. The paper's raw coefficient b1(m) = g_m - h_m + j_m - kept part of k_m. -/
noncomputable def upperRawWeight (ε Y : ℝ) (m : ℕ) : ℝ :=
  upperG ε Y m - upperH ε Y m + upperJ ε Y m - upperKept ε Y m

/-- P0069, page 53 with Audit1624 and U-1624. The coefficient used for b1 in the lab: the raw
page 53 weight times a normalizing factor lam, on J, for Y = x^(11/20+eps) >= 2, and zero
elsewhere. -/
noncomputable def upperNormCoeff (ε : ℝ) (lam : ℝ → ℕ → ℝ) (x : ℝ) (m : ℕ) : ℝ :=
  if 2 ≤ x ^ (11 / 20 + ε) ∧ m ∈ rightInterval ε x then
    lam x m * upperRawWeight ε (x ^ (11 / 20 + ε)) m
  else 0

end LeanLab.BHP1997.DecompC165d
