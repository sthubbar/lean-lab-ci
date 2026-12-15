/-
P0045 pages 1 to 4, circle method notation and statements.
These declarations moved from Statements to support the existing proofs.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

open Finset Real MeasureTheory
open scoped ArithmeticFunction.vonMangoldt

noncomputable section
namespace LeanLab.LPZ2007

/-! ### Section 1, p.1-2: notation and counting functions -/

/-- `L = log_2 X`, Section 1 p.1. -/
def Lg (X : ℝ) : ℝ := Real.logb 2 X

/-- `L' = L - √L`, Section 1 p.2. -/
def Lp (X : ℝ) : ℝ := Lg X - √(Lg X)

/-- `N ∈ J(X) = [2X/3, X]`, Section 1 p.1. -/
def InJ (X : ℝ) (N : ℕ) : Prop := 2 * X / 3 ≤ N ∧ (N : ℝ) ≤ X

/-- Exponent tuples `(ν_1, ..., ν_k) ∈ [1, M]^k`. -/
def tuples (k M : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Icc 1 M

/-- `2^{ν_1} + ... + 2^{ν_k}`. -/
def pow2sum {k : ℕ} (ν : Fin k → ℕ) : ℕ := ∑ i, 2 ^ ν i

open Classical in
/-- `r''_k(N) = |{(p1, p2, ν) ∈ 𝔓² × [1, L]^k : N = p1 + p2 + 2^{ν1} + ... + 2^{νk}}|`, p.1.
Primes summing to at most `N` are at most `N`, so ranging them over `[0, N]` loses nothing. -/
def rpp (k : ℕ) (X : ℝ) (N : ℕ) : ℕ :=
  #{x ∈ (range (N + 1) ×ˢ range (N + 1)) ×ˢ tuples k ⌊Lg X⌋₊ |
      x.1.1.Prime ∧ x.1.2.Prime ∧ N = x.1.1 + x.1.2 + pow2sum x.2}

open Classical in
/-- `r(N) = |{(p1, p2) ∈ 𝔓² : N = p1 + p2}|`, p.2. -/
def rg (N : ℕ) : ℕ :=
  #{x ∈ range (N + 1) ×ˢ range (N + 1) | x.1.Prime ∧ x.2.Prime ∧ x.1 + x.2 = N}

/-- `t_k(N) = |{ν ∈ [1, L]^k : N = 2^{ν1} + ... + 2^{νk}}|`, p.2. -/
def tk (k : ℕ) (X : ℝ) (N : ℕ) : ℕ := #{ν ∈ tuples k ⌊Lg X⌋₊ | pow2sum ν = N}

/-- `t'_k(N)`, the same with `ν ∈ [1, L']^k`, p.2. -/
def tk' (k : ℕ) (X : ℝ) (N : ℕ) : ℕ := #{ν ∈ tuples k ⌊Lp X⌋₊ | pow2sum ν = N}

/-- `R''_k(N) = Σ_{m1, m2 ≤ X, ν ∈ [1,L]^k, m1 + m2 + 2^{ν1} + ... + 2^{νk} = N} Λ(m1) Λ(m2)`,
p.2. `Λ(0) = 0`, so starting `m` at `1` loses nothing. -/
def Rpp (k : ℕ) (X : ℝ) (N : ℕ) : ℝ :=
  ∑ m1 ∈ Icc 1 ⌊X⌋₊, ∑ m2 ∈ Icc 1 ⌊X⌋₊, ∑ ν ∈ tuples k ⌊Lg X⌋₊,
    if m1 + m2 + pow2sum ν = N then Λ m1 * Λ m2 else 0

/-- `R(N) = Σ_{m1, m2 ≤ X, m1 + m2 = N} Λ(m1) Λ(m2)`, p.2. -/
def Rg (X : ℝ) (N : ℕ) : ℝ :=
  ∑ m1 ∈ Icc 1 ⌊X⌋₊, ∑ m2 ∈ Icc 1 ⌊X⌋₊, if m1 + m2 = N then Λ m1 * Λ m2 else 0

/-- `𝔖(n) = ∏_{p ∤ n} (1 - 1/(p-1)²) ∏_{p | n} p/(p-1)`, p.2. -/
def sing (n : ℕ) : ℝ :=
  ∏' p : Nat.Primes, if (p : ℕ) ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2

/-- `2c0 = 2 ∏_{p > 2} (1 - 1/(p-1)²)`, the twin-prime constant, (2) p.2. -/
def twoC0 : ℝ :=
  2 * ∏' p : Nat.Primes, if (p : ℕ) = 2 then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2

/-- (2) p.2: for even `n`, `𝔖(n) = 2c0 ∏_{p | n, p > 2} (p-1)/(p-2)`. We add `n ≠ 0`. -/
def Eq2 : Prop :=
  ∀ n : ℕ, Even n → n ≠ 0 →
    sing n = twoC0 * ∏ p ∈ n.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)

-- (2) is PROVED as `eq2_proof` in `LeanLab/LPZ2007/Elementary.lean`.

/-! ### Section 2, p.3: exponential sums and arcs -/

/-- `e(x) = exp(2πix)`. -/
def e (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

/-- `S(α) = Σ_{1 ≤ m ≤ X} Λ(m) e(mα)`, p.3. -/
def Sx (X α : ℝ) : ℂ := ∑ m ∈ Icc 1 ⌊X⌋₊, (Λ m : ℂ) * e (m * α)

/-- `G(α) = Σ_{1 ≤ m ≤ L'} e(2^m α)`, p.3. -/
def Gx (X α : ℝ) : ℂ := ∑ m ∈ Icc 1 ⌊Lp X⌋₊, e (2 ^ m * α)

/-- The major arcs `𝔐 = ∪_{q ≤ P} ∪_{a ≤ q, (a,q) = 1} [a/q - 1/(qQ), a/q + 1/(qQ)]`,
`Q = X/P`, p.3. -/
def majorArcs (X P : ℝ) : Set ℝ :=
  {α | ∃ q a : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ P ∧ 1 ≤ a ∧ a ≤ q ∧ Nat.Coprime a q ∧
    (a : ℝ) / q - 1 / (q * (X / P)) ≤ α ∧ α ≤ (a : ℝ) / q + 1 / (q * (X / P))}

/-- The minor arcs `𝔪 = [Q^{-1}, 1 + Q^{-1}] \ 𝔐`, p.3. -/
def minorArcs (X P : ℝ) : Set ℝ := Set.Icc (P / X) (1 + P / X) \ majorArcs X P

/-- The range `P ∈ [X^0.4, X^0.41]` of p.3. -/
def PRange (X P : ℝ) : Prop := X ^ (0.4 : ℝ) ≤ P ∧ P ≤ X ^ (0.41 : ℝ)

/-- `R_𝔐(n) = ∫_𝔐 S²(α) e(-nα) dα`, (4) p.3. -/
def RM (X P : ℝ) (n : ℕ) : ℂ := ∫ α in majorArcs X P, Sx X α ^ 2 * e (-(n * α))

/-- `R''_𝔐(N) = ∫_𝔐 S²(α) G^k(α) e(-Nα) dα`, (5) p.4. -/
def RMpp (k : ℕ) (X P : ℝ) (N : ℕ) : ℂ :=
  ∫ α in majorArcs X P, Sx X α ^ 2 * Gx X α ^ k * e (-(N * α))

/-- `R''_𝔪(N) = ∫_𝔪 S²(α) G^k(α) e(-Nα) dα`, (6) p.4. -/
def Rmpp (k : ℕ) (X P : ℝ) (N : ℕ) : ℂ :=
  ∫ α in minorArcs X P, Sx X α ^ 2 * Gx X α ^ k * e (-(N * α))

/-- (3) with (5), (6), p.3-4: `R''_k(N) = R''_𝔐(N) + R''_𝔪(N) + O(N L^{k-1/2} log log N)`
for even `N ∈ J(X)`, every admissible `P`. The real part of the right side is used. -/
def Eq3 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ B X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ P : ℝ, PRange X P →
    ∀ N : ℕ, Even N → InJ X N →
      |Rpp k X N - (RMpp k X P N + Rmpp k X P N).re| ≤
        B * N * Lg X ^ ((k : ℝ) - 1 / 2) * Real.log (Real.log N)

/-! ### Section 3, p.4: minor arcs -/

/-- Section 3 p.4: for `α ∈ 𝔪`, `S(α) ≪ X^{4/5} L^4`, from Lemma 6.3. -/
def MinorBound : Prop :=
  ∃ B X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ P : ℝ, PRange X P → ∀ α ∈ minorArcs X P,
    ‖Sx X α‖ ≤ B * X ^ (4 / 5 : ℝ) * Lg X ^ 4

open Classical in
/-- Section 3 p.4: `Σ_{N ∈ J(X)} |R''_𝔪(N)|² ≪ X^{13/5} L^{2k+9}`. -/
def MinorL2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ B X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ P : ℝ, PRange X P →
    ∑ N ∈ (Icc 1 ⌊X⌋₊).filter (fun N : ℕ => 2 * X / 3 ≤ (N : ℝ)), ‖Rmpp k X P N‖ ^ 2 ≤
      B * X ^ (13 / 5 : ℝ) * Lg X ^ (2 * k + 9)

open Classical in
/-- The exceptional set of (7). -/
def Exc7 (k : ℕ) (X P : ℝ) : Finset ℕ :=
  (Icc 1 ⌊X⌋₊).filter (fun N : ℕ => Even N ∧ InJ X N ∧ N * Lg X ^ ((k : ℝ) - 1 / 2) ≤ ‖Rmpp k X P N‖)

/-- (7) p.4: `|{N ∈ J(X) : N even, |R''_𝔪(N)| ≥ N L^{k-1/2}}| ≪ X^{3/5} L^{10}`. -/
def Eq7 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ B X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ P : ℝ, PRange X P →
    ((Exc7 k X P).card : ℝ) ≤ B * X ^ (3 / 5 : ℝ) * Lg X ^ 10

theorem card_tuples (k M : ℕ) : #(tuples k M) = M ^ k := by
  simp [tuples, Fintype.card_piFinset]

end LeanLab.LPZ2007

end
