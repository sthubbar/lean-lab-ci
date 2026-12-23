/-
P0059, Kadiri and Lumley 2014, arXiv 1407.7902v1, page 5 display 2.21. ROUTE BURST S1
burst-20261209, unit S1-01. The computable part of the certificate for the factor F of display
2.21: rational coefficient lists, lowest degree first, their sum, product, power and
antiderivative, the shifted Legendre coefficients of Mathlib's definition, and the Boolean
certificate certOK. Kept apart from the proofs in EnvelopeFCert.lean so that the kernel checks in
EnvelopeFRowsA.lean to EnvelopeFRowsD.lean import no more than rational arithmetic.
AI wrote this Lean code. Goldbach is open.
-/
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic

namespace LeanLab.KadiriLumley2014.Task92.FCert

/-- Rational value of a rational coefficient list, Horner form. -/
def qev : List ℚ → ℚ → ℚ
  | [], _ => 0
  | a :: l, x => a + x * qev l x

/-- Coefficientwise sum. -/
def ladd : List ℚ → List ℚ → List ℚ
  | [], r => r
  | a :: l, [] => a :: l
  | a :: l, b :: r => (a + b) :: ladd l r

/-- Scalar multiple. -/
def lsmul (c : ℚ) (l : List ℚ) : List ℚ := l.map (c * ·)

/-- Product of coefficient lists. -/
def lmul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: l, r => ladd (lsmul a r) (0 :: lmul l r)

/-- Power of a coefficient list. -/
def lpow (l : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => lmul (lpow l n) l

/-- Antiderivative helper: coefficients a_i / (k + i + 1). -/
def lantiAux : ℕ → List ℚ → List ℚ
  | _, [] => []
  | k, a :: l => a / (k + 1) :: lantiAux (k + 1) l

/-- The antiderivative vanishing at 0. -/
def lanti (l : List ℚ) : List ℚ := 0 :: lantiAux 0 l

/-- The coefficient list of the shifted Legendre polynomial, Mathlib's definition. -/
def legC (m : ℕ) : List ℚ :=
  (List.range (m + 1)).map
    (fun k => (((-1 : ℤ) ^ k * m.choose k * (m + k).choose m : ℤ) : ℚ))

/-- Sum of f 0, ..., f (n - 1), computed by recursion. -/
def rsum (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => rsum f n + f n

/-- The integrand of display 2.21 in the Rodrigues normalization, as a coefficient list:
(1 + delta t)^(m+1) times the shifted Legendre polynomial. -/
def qList (m : ℕ) (δ : ℚ) : List ℚ := lmul (lpow [1, δ] (m + 1)) (legC m)

/-- The certificate bound: exact antiderivative differences over the gaps plus the coefficient
bound times the bracket widths, times (2m+1)!/m!. -/
def certBound (m : ℕ) (δ : ℚ) (cl : List ℚ) : ℚ :=
  let q := qList m δ
  let Ql := lanti q
  let M := qev (q.map abs) 1
  let c : ℕ → ℚ := fun j => cl.getD j 0
  ((2 * m + 1).factorial / m.factorial : ℚ) *
    (rsum (fun i => |qev Ql (c (2 * i + 1)) - qev Ql (c (2 * i))|) (m + 1) +
      rsum (fun i => M * (c (2 * i + 2) - c (2 * i + 1))) m)

/-- The checkable certificate: endpoints 0 and 1, monotone points, and a sign change of the
shifted Legendre polynomial across each of the m brackets, and the bound at most E. -/
def certOK (m : ℕ) (δ : ℚ) (cl : List ℚ) (E : ℚ) : Bool :=
  let c : ℕ → ℚ := fun j => cl.getD j 0
  decide (c 0 = 0) && decide (c (2 * m + 1) = 1) &&
    (List.range (2 * m + 1)).all (fun j => decide (c j ≤ c (j + 1))) &&
    (List.range m).all (fun i =>
      decide (qev (legC m) (c (2 * i + 1)) * qev (legC m) (c (2 * i + 2)) < 0)) &&
    decide (certBound m δ cl ≤ E)

end LeanLab.KadiriLumley2014.Task92.FCert
