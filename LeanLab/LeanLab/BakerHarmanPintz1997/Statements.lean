/-
P0069 R. C. Baker, G. Harman, J. Pintz, The exceptional set for Goldbach's problem in short
intervals, chapter 1, pages 1-54, of Sieve Methods, Exponential Sums, and their Applications in
Number Theory, LMS Lecture Note Series 237, Cambridge 1997. Scan without text layer; every
formula below was read on page images rendered at 130 dpi, the constants checked again at 300 dpi.
Book page `p` is PDF page `p + 13` of the scanned volume.

* Theorem 1, p. 1: for `θ ≥ 11/160` almost all even numbers in `[x, x + x^θ]` are Goldbach
  numbers, fewer than `x^θ / log^A x` exceptions. CITED, sorry.
* The choice `θ₁ = 11/20 + ε`, `θ₂ = 2(1/16 - 10⁻⁵)`, statement (1.2), Theorem 2, Theorem 3,
  Theorem 4, Lemmas 1 to 16, 19, 20, 22, 24, 26, 29, 30, 32 to 35: CITED, sorry, as Lean `Prop`s.
  Lemmas 17, 18, 21, 23, 25, 27, 28 describe steps of the decomposition procedure and are not
  stated in Lean; their exponent checks are PROVED below where they are pure arithmetic.
* PROVED here: the exponent arithmetic of Sections 1, 3, 4, 5. The deductions, Theorem 1 from
  (1.2), Theorem 1 to the lab's exceptional set, Theorem 3 (III) from Theorem 3 (II) and Baker and
  Harman's lower bound, and Lemma 31, are in `LeanLab.BakerHarmanPintz1997.Deductions`.

AI-written Lean code, Claude, 2026-10-18, run 20261018T1603Z-12862.
Checked only by the Lean kernel. Binary Goldbach is OPEN; Theorem 1 says exceptions, if any,
are rare in short intervals.
-/
import Mathlib
import LeanLab.Common.Goldbach
import LeanLab.ExceptionalSet.Statements
import LeanLab.LanguascoPerelli1996.Statements
import LeanLab.PerelliPintz1992.Statements
import LeanLab.BakerHarmanPintz1997.Parameter219
import LeanLab.BHP1997.Decomp132b

import LeanLab.BakerHarmanPintz1997.StatementsHelpers_k7q2
namespace LeanLab.BakerHarmanPintz1997
open Real Filter Topology ArithmeticFunction

attribute [local instance] Classical.propDecidable

/-! ### Conventions -/

/-- `E(x,H)` of the lab, `LanguascoPerelli1996.EH`: even `n ∈ [x, x+H]` not a sum of two primes. -/
noncomputable abbrev EH (x H : ℝ) : ℕ := LeanLab.LanguascoPerelli1996.EH x H

/-- `𝓛 = log x`. -/
noncomputable def L (x : ℝ) : ℝ := Real.log x

/-- The divisor function `τ(n)` as a real number. -/
noncomputable def tau (n : ℕ) : ℝ := (ArithmeticFunction.sigma 0 n : ℝ)

/-- `𝔖(N)` for even `N = 2n`, reused from `PerelliPintz1992.S2k`:
`𝔖(2n) = 2 ∏_{p>2} (1 - 1/(p-1)²) ∏_{p ∣ n, p>2} (p-1)/(p-2)`, p. 6. -/
noncomputable def SS (N : ℕ) : ℝ := LeanLab.PerelliPintz1992.S2k (N / 2)

/-- `δ_χ`, `1` for the principal character and `0` otherwise, p. 3. -/
noncomputable def delta {q : ℕ} (χ : DirichletCharacter ℂ q) : ℝ := if χ = 1 then 1 else 0

/-- `(n, P(z)) = 1`: no prime `p < z` divides `n`. -/
def Rough (n : ℕ) (z : ℝ) : Prop := ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬ p ∣ n

/-- `ψ(n,z)`, (4.6), p. 25. -/
noncomputable def psi (n : ℕ) (z : ℝ) : ℂ := if Rough n z then 1 else 0

/-- `f ≫ g` for functions of `x`: `c g(x) ≤ f(x)` for large `x`, some `c > 0`. -/
def GG (f g : ℝ → ℝ) : Prop := ∃ c : ℝ, 0 < c ∧ ∃ X1 : ℝ, ∀ x : ℝ, X1 ≤ x → c * g x ≤ f x

/-- `f ≪ g` for functions of `x`. -/
def LL (f g : ℝ → ℝ) : Prop := GG g f

/-- Eventually in `x`. -/
def Ev (P : ℝ → Prop) : Prop := ∃ X1 : ℝ, ∀ x : ℝ, X1 ≤ x → P x

/-! ### Section 1, pages 1-4 -/

/-- "Almost all even numbers in `[x, x + x^θ]` are Goldbach numbers", p. 1: for every `A > 0`
and `x > C₁(A,θ)` there are fewer than `x^θ / log^A x` exceptions. -/
def AlmostAllShort (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ X0 : ℝ, ∀ x : ℝ, X0 ≤ x → (EH x (x ^ θ) : ℝ) < x ^ θ / Real.log x ^ A

/-- **Theorem 1**, p. 1: for `θ ≥ 11/160` almost all even numbers in `[x, x + x^θ]` are Goldbach
numbers. -/
def Theorem1 : Prop := ∀ θ : ℝ, 11 / 160 ≤ θ → AlmostAllShort θ

/-- CITED. Baker, Harman, Pintz 1997, Theorem 1. -/
theorem theorem1 : Theorem1 := by sorry

/-- Ramachandra [26], condition 1.1 as quoted on page 1.
CONDITIONAL ON the cited theorem1 through the exponent comparison. -/
theorem ramachandra : ∀ θ : ℝ, 3 / 5 < θ → AlmostAllShort θ := by
  intro θ hθ
  exact theorem1 θ (by linarith)

/-- Li [18], θ greater than 7/81 as quoted on page 1.
CONDITIONAL ON the cited theorem1 through the exponent comparison. -/
theorem li : ∀ θ : ℝ, 7 / 81 < θ → AlmostAllShort θ := by
  intro θ hθ
  exact theorem1 θ (by linarith)

/-- `θ₁ = 11/20 + ε`, p. 1. -/
noncomputable def theta1 (ε : ℝ) : ℝ := 11 / 20 + ε

/-- `θ₂ = 2(1/16 - 10⁻⁵)`, p. 1. -/
noncomputable def theta2 : ℝ := 2 * (1 / 16 - 1 / 10 ^ 5)

/-- `Y = x^{θ₁}`, p. 1. -/
noncomputable def Yof (ε x : ℝ) : ℝ := x ^ theta1 ε

/-- `S(n)` of (1.2) for `N = 2n`, counted: pairs `k + m = N`, `k ∈ I = (x - 2Y, x]`,
`m ∈ J = (Y, 2Y]`, both prime. -/
noncomputable def Scount (ε x : ℝ) (N : ℕ) : ℕ :=
  ((Finset.Ioc ⌊x - 2 * Yof ε x⌋₊ ⌊x⌋₊).filter (fun k => k ≤ N ∧ k.Prime ∧ (N - k).Prime ∧
    Yof ε x < ((N - k : ℕ) : ℝ) ∧ ((N - k : ℕ) : ℝ) ≤ 2 * Yof ε x)).card

/-- (1.2), p. 1: `S(n) > 0` for almost all even `2n ∈ K = [x, x + x^{θ₁θ₂}]`. -/
def Prop12 (ε : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
    ((((Finset.Icc ⌈x⌉₊ ⌊x + x ^ (theta1 ε * theta2)⌋₊).filter
      (fun N => Even N ∧ Scount ε x N = 0)).card : ℕ) : ℝ) <
      x ^ (theta1 ε * theta2) / Real.log x ^ A

/-- CITED. (1.2) for `ε` small, the content of Sections 2 to 5. -/
theorem prop12 : ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 → Prop12 ε := by sorry

/-- `H = Y^{θ₂}`, p. 3. -/
noncomputable def Hof (ε x : ℝ) : ℝ := Yof ε x ^ theta2

/-- `Q = [H^{1/2}/2]`, p. 3. -/
noncomputable def Qof (ε x : ℝ) : ℕ := ⌊Hof ε x ^ (1 / 2 : ℝ) / 2⌋₊

/-- The interval `I = (x - 2Y, x]` as a set of integers. -/
noncomputable def Iset (ε x : ℝ) : Finset ℕ := Finset.Ioc ⌊x - 2 * Yof ε x⌋₊ ⌊x⌋₊

/-- The interval `J = (Y, 2Y]` as a set of integers. -/
noncomputable def Jset (ε x : ℝ) : Finset ℕ := Finset.Ioc ⌊Yof ε x⌋₊ ⌊2 * Yof ε x⌋₊

/-- `J_y = [y, y + yz]` as a set of integers. -/
noncomputable def Jy (y z : ℝ) : Finset ℕ := Finset.Icc ⌈y⌉₊ ⌊y + y * z⌋₊

/-- `Σ_{k+m=N, k ∈ I, m ∈ J} a(k) b(m)`. -/
noncomputable def convIJ (ε x : ℝ) (a b : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ (Iset ε x).filter (fun k => k ≤ N ∧ N - k ∈ Jset ε x), a k * b (N - k)

/-- **Theorem 2**, p. 3. Sequences `a(k)`, `k ∈ I`, and `b(m)`, `m ∈ J`, depending on `x`,
with constants `u, v`, satisfying (i) to (iv) for every `A > 0`, give (1.6),
`Σ_{k+m=2n} a(k)b(m) = uv Y/(𝓛𝓛') 𝔖(2n)(1 + O(𝓛⁻¹))`, for almost all even `2n ∈ [x, x+x^{θ₁θ₂}]`.
`E_q` is a set of `O(q^{1/2}𝓛^{-2A})` characters mod `q`. In (1.9) the paper prints `β(m)` and
`n ∈ J_y`; we read `b(m)`, `m ∈ J_y`. -/
def Theorem2 (ε : ℝ) : Prop :=
  ∀ (a b : ℝ → ℕ → ℝ) (u v B : ℝ)
    (Ex : ℝ → ∀ q : ℕ, Finset (DirichletCharacter ℂ q)),
  -- `u, v > 0`: not printed on p. 3, but (1.6) with relative error `1 + O(𝓛⁻¹)` is degenerate
  -- for `uv = 0`, where it would force the convolution to vanish exactly; every use in the
  -- paper has `u, v` near 1, (1.5). Added by audit U-1009, run 20261019T0503Z-10740.
  0 < u → 0 < v →
  -- (i), (1.7)
  (∀ A : ℝ, 0 < A → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → ∀ t : ℝ, t ≤ x →
    ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ L x ^ A → ∀ χ : DirichletCharacter ℂ q,
      ‖∑ k ∈ (Iset ε x).filter (fun k : ℕ => (k : ℝ) ≤ t),
        ((a x k : ℂ) * χ (k : ZMod q) - ((delta χ * u / L x : ℝ) : ℂ))‖ ≤
        C * Yof ε x / L x ^ A) →
  -- (ii)
  (∃ C : ℝ, ∀ x k, |a x k| ≤ C * tau k ^ B) → (∃ C : ℝ, ∀ x m, |b x m| ≤ C * tau m ^ B) →
  (∀ A : ℝ, 0 < A → Ev fun x => ∀ k, a x k ≠ 0 → Rough k (L x ^ A)) →
  -- (iii), (1.8), with `𝓛' = log Y`
  (∀ A : ℝ, 0 < A → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → ∀ t : ℝ, t ≤ 2 * Yof ε x →
    ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ L x ^ A → ∀ χ : DirichletCharacter ℂ q,
      ‖∑ m ∈ (Jset ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        ((b x m : ℂ) * χ (m : ZMod q) - ((delta χ * v / Real.log (Yof ε x) : ℝ) : ℂ))‖ ≤
        C * Yof ε x / L x ^ A) →
  -- (iv), (1.9), and the size of `E_q`
  (∀ A : ℝ, 0 < A → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
    (∀ q : ℕ, ((Ex x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) / L x ^ (2 * A)) ∧
    ∀ (q : ℕ) [NeZero q], q ≤ Qof ε x → ∀ z : ℝ, q * Qof ε x / (6 * Yof ε x) ≤ z →
      z ≤ 6 * q * Qof ε x / Yof ε x →
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ∉ Ex x q),
        ∫ y in (Yof ε x / 2)..(3 * Yof ε x),
          ‖∑ m ∈ Jy y z, ((b x m : ℂ) * χ (m : ZMod q) -
            ((delta χ * v / Real.log (Yof ε x) : ℝ) : ℂ))‖ ^ 2 ≤
        C * ((q : ℝ) * Qof ε x) ^ 2 * Yof ε x / L x ^ A) →
  -- conclusion: (1.6) for almost all `2n` in `[x, x + x^{θ₁θ₂}]`
  ∃ C : ℝ, ∀ A : ℝ, 0 < A → ∃ X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
    ((((Finset.Icc ⌈x⌉₊ ⌊x + x ^ (theta1 ε * theta2)⌋₊).filter (fun N => Even N ∧
      C * |u * v * Yof ε x / (L x * Real.log (Yof ε x)) * SS N| / L x <
        |convIJ ε x (a x) (b x) N - u * v * Yof ε x / (L x * Real.log (Yof ε x)) * SS N|)).card
        : ℕ) : ℝ) < x ^ (theta1 ε * theta2) / L x ^ A

/-- CITED. Theorem 2, proved in Section 2. -/
theorem theorem2 : ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 → Theorem2 ε := by sorry

/-- `π(x; q, a)`, primes `p ≤ x` with `p ≡ a mod q`. -/
noncomputable def piAP (x : ℝ) (q a : ℕ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % q = a % q)).card

/-- **Theorem 3 (I) as printed**, p. 4: for `x^{0.55+ε} ≤ M ≤ x𝓛⁻¹`, `q ≤ 𝓛^A`, `(a,q) = 1`,
`x > C₃(A)`, `0.99M/𝓛 < π(x;q,a) - π(x-M;q,a) < 1.01M/𝓛`. The paper writes `N > C₃(A)` for
`x > C₃(A)`. FALSE as printed, the factor `1/φ(q)` is missing: see
`Theorem3ILiteral.not_theorem3I_literal`, PROVED, audit U-1009. -/
def Theorem3I_literal : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : ℝ, 0 < A → ∃ C3 : ℝ, ∀ x : ℝ, C3 < x → ∀ M : ℝ,
    x ^ (0.55 + ε) ≤ M → M ≤ x / L x → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ L x ^ A → Nat.Coprime a q →
      0.99 * M / L x < (piAP x q a : ℝ) - piAP (x - M) q a ∧
      (piAP x q a : ℝ) - piAP (x - M) q a < 1.01 * M / L x

/-- **Theorem 3 (I)**, p. 4, with the evident `φ(q)`: the paper's proof picks out the class
`a mod q` "using characters in standard fashion", which gives the main term `M/(φ(q)𝓛)`.
Audit U-1009, run 20261019T0503Z-10740. -/
def Theorem3I : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : ℝ, 0 < A → ∃ C3 : ℝ, ∀ x : ℝ, C3 < x → ∀ M : ℝ,
    x ^ (0.55 + ε) ≤ M → M ≤ x / L x → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ L x ^ A → Nat.Coprime a q →
      0.99 * M / (Nat.totient q * L x) < (piAP x q a : ℝ) - piAP (x - M) q a ∧
      (piAP x q a : ℝ) - piAP (x - M) q a < 1.01 * M / (Nat.totient q * L x)

/-- CITED. Theorem 3 (I), read with `φ(q)`. -/
theorem theorem3I : Theorem3I := by sorry

/-- `λ₀ = 1/16 - 10⁻⁵`, p. 4. -/
noncomputable def lam0 : ℝ := 1 / 16 - 1 / 10 ^ 5

/-- `π(h) - π(h - h^λ) > 0.05 h^λ / log h`. -/
def GapGood (lam : ℝ) (h : ℕ) : Prop :=
  0.05 * (h : ℝ) ^ lam / Real.log h <
    (Nat.primeCounting h : ℝ) - Nat.primeCounting ⌊(h : ℝ) - (h : ℝ) ^ lam⌋₊

/-- The exceptional `h ≤ Y` of Theorem 3 (II). -/
noncomputable def gapExc (lam Y : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊Y⌋₊).filter (fun h => ¬ GapGood lam h)).card

/-- Theorem 3 (II), p. 4, literally: for `λ ≥ 1/16 - 10⁻⁵`, all integers `h ≤ Y` but
`O(Y𝓛^{-A})` satisfy `π(h) - π(h - h^λ) > 0.05h^λ/log h`. No upper bound on `λ` is printed;
see `Deductions.not_theorem3II_literal`, it fails for `λ = 2`. -/
def Theorem3II_literal : Prop :=
  ∀ lam : ℝ, lam0 ≤ lam → ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y →
    (gapExc lam Y : ℝ) ≤ C * Y / Real.log Y ^ A

/-- **Theorem 3 (II)** with the evident range `λ ≤ 1`. -/
def Theorem3II : Prop :=
  ∀ lam : ℝ, lam0 ≤ lam → lam ≤ 1 → ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y →
    (gapExc lam Y : ℝ) ≤ C * Y / Real.log Y ^ A

/-- Theorem 3 (II) at `λ = λ₀` only. Audit U-1009, run 20261019T0503Z-10740: the paper's
proof, the sequence `b₀` of Section 5, is built for `λ₀`; that the same constant `0.05` holds for
every `λ ∈ [λ₀, 1]` is not shown on p. 4, and intervals for larger `λ` contain the `λ₀` ones but
need the larger bound `0.05h^λ/log h`, so it does not follow by monotonicity. Theorem 3 (III) uses
only `λ₀`, see `Deductions.theorem3III_of_at`. -/
def Theorem3IIAt : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y → (gapExc lam0 Y : ℝ) ≤ C * Y / Real.log Y ^ A

theorem theorem3IIAt_of (h : Theorem3II) : Theorem3IIAt :=
  fun A hA => h lam0 le_rfl (by unfold lam0; norm_num) A hA

/-- CITED. Theorem 3 (II) at `λ = λ₀`, from the sequence `b₀` of Section 5. This replaces the
earlier cited `theorem3II` for every `λ ∈ [λ₀, 1]`, audit U-1009; `Theorem3II` is kept as a def. -/
theorem theorem3IIAt : Theorem3IIAt := by sorry

/-- `μ = 0.0335`, p. 4. -/
noncomputable def mu : ℝ := 0.0335

/-- **Theorem 3 (III)**, p. 4: for `x > C₄` the interval `[x, x + x^μ]` contains a Goldbach
number, `μ = 0.0335`. -/
def Theorem3III : Prop :=
  ∃ C4 : ℝ, ∀ x : ℝ, C4 < x → ∃ n : ℕ, x ≤ n ∧ (n : ℝ) ≤ x + x ^ mu ∧ Even n ∧ IsGoldbachSum n

/-- Baker and Harman [2], quoted p. 5: `π(x) - π(x-y) ≫ y/log x` for `x^{0.535} ≤ y ≤ x`. -/
def BakerHarmanLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X0 : ℝ, ∀ x : ℝ, X0 ≤ x → ∀ y : ℝ, x ^ (0.535 : ℝ) ≤ y → y ≤ x →
    c * y / Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) - Nat.primeCounting ⌊x - y⌋₊

/-- CITED. Baker and Harman, Proc. LMS 72, 1996. -/
theorem bakerHarman : BakerHarmanLower := by sorry

/-! ### Section 3, Dirichlet polynomials, pages 11-24 -/

/-- A Dirichlet polynomial `Σ_{n ∈ supp} a(n) χ(n) n^{-s}`. -/
structure DP where
  coef : ℕ → ℂ
  supp : Finset ℕ

/-- Its value at `s` for a character `χ`. -/
noncomputable def DP.eval (P : DP) {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑ n ∈ P.supp, P.coef n * χ (n : ZMod q) * (n : ℂ) ^ (-s)

/-- Length `F`, `n ≍ F`: `c₁F < n < c₂F` on the support, p. 11. -/
def DP.HasLen (P : DP) (F c1 c2 : ℝ) : Prop := ∀ n ∈ P.supp, c1 * F < n ∧ (n : ℝ) < c2 * F

/-- (3.1): `abs a(n) ≤ τ(n)^B`. -/
def DP.Coef31 (P : DP) (B : ℝ) : Prop := ∀ n ∈ P.supp, ‖P.coef n‖ ≤ tau n ^ B

/-- `G(F) = Σ abs a(n)² / n`, Lemma 1. -/
noncomputable def DP.G (P : DP) : ℝ := ∑ n ∈ P.supp, ‖P.coef n‖ ^ 2 / n

/-- A set `𝒮` of pairs `(t, χ)`, `χ mod q`, together with `T`. -/
structure Cfg where
  q : ℕ
  T : ℝ
  S : Finset (ℝ × DirichletCharacter ℂ q)

/-- Well-spaced, p. 11: `t ∈ [-T,T]` and `abs (t - t') ≥ 1` for distinct `(t,χ), (t',χ)`. -/
def Cfg.WellSpaced (c : Cfg) : Prop :=
  ∀ e ∈ c.S, |e.1| ≤ c.T ∧ ∀ e' ∈ c.S, e.2 = e'.2 → e ≠ e' → 1 ≤ |e.1 - e'.1|

/-- The standing ranges of Section 3: `𝒮` well-spaced, `1 ≤ q ≤ x`, `2 < T ≤ x/4`. -/
def Cfg.Std (c : Cfg) (x : ℝ) : Prop :=
  c.WellSpaced ∧ 1 ≤ c.q ∧ (c.q : ℝ) ≤ x ∧ 2 < c.T ∧ c.T ≤ x / 4

/-- `1/2 + it`. -/
noncomputable def half (t : ℝ) : ℂ := 1 / 2 + t * Complex.I

/-- `‖F‖_p = (Σ_{(t,χ) ∈ 𝒮} abs F(1/2+it,χ)^p)^{1/p}`. -/
noncomputable def pnorm (P : DP) (c : Cfg) (p : ℝ) : ℝ :=
  (∑ e ∈ c.S, ‖P.eval e.2 (half e.1)‖ ^ p) ^ (1 / p)

/-- `‖F₁ ⋯ F_r‖₁` for a product of polynomials. -/
noncomputable def norm1prod (Ps : List DP) (c : Cfg) : ℝ :=
  ∑ e ∈ c.S, ‖(Ps.map (fun P => P.eval e.2 (half e.1))).prod‖

/-- (3.2) for a family of polynomials of length `F(x)` on a family of sets `𝒮(x)`:
`‖F‖_∞ ≪ F^{1/2}𝓛^{-A}` for all `A > 0`. -/
def Cond32 (P : ℝ → DP) (F : ℝ → ℝ) (𝒮 : ℝ → Set Cfg) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → ∀ c ∈ 𝒮 x, ∀ e ∈ c.S,
    ‖(P x).eval e.2 (half e.1)‖ ≤ C * F x ^ (1 / 2 : ℝ) / L x ^ A

/-- (3.9) with `X = x`: `‖Π Fᵢ‖₁ ≪ X^{1/2}𝓛^{-A}` for all `A > 0`. -/
def Concl39 (Ps : ℝ → List DP) (𝒮 : ℝ → Set Cfg) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → ∀ c ∈ 𝒮 x,
    norm1prod (Ps x) c ≤ C * x ^ (1 / 2 : ℝ) / L x ^ A

/-- Every polynomial of the family has length `F i x` and satisfies (3.1). -/
def FamOK (Ps : ℝ → List DP) (Fs : List (ℝ → ℝ)) (B c1 c2 : ℝ) : Prop :=
  ∀ x, (Ps x).length = Fs.length ∧ ∀ i (h1 : i < (Ps x).length) (h2 : i < Fs.length),
    ((Ps x).get ⟨i, h1⟩).HasLen ((Fs.get ⟨i, h2⟩) x) c1 c2 ∧ ((Ps x).get ⟨i, h1⟩).Coef31 B

/-- **Lemma 1**, p. 11, (3.3) and (3.4). -/
def Lemma1 : Prop :=
  ∀ B c1 c2 : ℝ, 0 < c1 → c1 < c2 → ∃ K : ℝ, ∀ x F : ℝ, 2 ≤ F → F ≤ x →
    ∀ P : DP, P.HasLen F c1 c2 → P.Coef31 B → ∀ c : Cfg, c.Std x →
      pnorm P c 2 ^ 2 ≤ K * L x * (c.q * c.T + F) * P.G ∧
      ∀ V : ℝ, 0 < V → (∀ e ∈ c.S, V ≤ ‖P.eval e.2 (half e.1)‖) →
        (c.S.card : ℝ) ≤ K * L x ^ 2 * (P.G * F / V ^ 2 + P.G ^ 3 * F * c.q * c.T / V ^ 6)

/-- CITED. Lemma 1, from Montgomery [21] and Huxley [14]. -/
theorem lemma1 : Lemma1 := by sorry

/-- `γ(θ) = min(4θ - 2, (20θ - 9)/11, (72θ - 37)/11)`, (3.8). -/
noncomputable def gam (θ : ℝ) : ℝ := min (4 * θ - 2) (min ((20 * θ - 9) / 11) ((72 * θ - 37) / 11))

/-- **Theorem 4**, p. 12, with `X = x`. `MNL = X`, `M = X^{α₁}`, `N = X^{α₂}`, (3.1) for all three,
(3.2) for `L`, `qT = X^{1-θ}`, `1/2 + ε < θ < 7/12`, (3.6), (3.7); then (3.9). -/
def Theorem4 : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
  ∀ θ α1 α2 : ℝ, 1 / 2 + ε < θ → θ < 7 / 12 → |α1 - α2| < 2 * θ - 1 - ε →
    1 - (α1 + α2) < gam θ - ε →
  ∀ (B c1 c2 : ℝ) (M N Lp : ℝ → DP) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    FamOK (fun x => [M x, N x, Lp x])
      [fun x => x ^ α1, fun x => x ^ α2, fun x => x ^ (1 - α1 - α2)] B c1 c2 →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) * c.T = x ^ (1 - θ)) →
    Cond32 Lp (fun x => x ^ (1 - α1 - α2)) 𝒮 →
    Concl39 (fun x => [M x, N x, Lp x]) 𝒮

/-- CITED. Theorem 4, Section 3. -/
theorem theorem4 : Theorem4 := by sorry

/-- **Lemma 2**, p. 15: `qT ≤ M^γ`, `1 ≤ γ < B` with `B` of (3.1), `2 ≤ M ≤ x` for large `x` as on p. 11, (3.1), (3.2) give `‖M‖_β ≪ M^{1/2}𝓛^{-A}` when
`β ≥ 4γ - 2h + ε` (3.18) and `2h - ε < β < 6h - ε` (3.19), `h` a fixed integer. -/
def Lemma2 : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
  ∀ (γ β : ℝ) (h : ℕ), 1 ≤ γ → 4 * γ - 2 * h + ε ≤ β → 2 * h - ε < β → β < 6 * h - ε →
  ∀ (B c1 c2 : ℝ) (M : ℝ → DP) (F : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    FamOK (fun x => [M x]) [F] B c1 c2 → γ < B →
    Ev (fun x => 2 ≤ F x ∧ F x ≤ x) →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) * c.T ≤ F x ^ γ) →
    Cond32 M F 𝒮 →
    ∀ A : ℝ, 0 < A → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → ∀ c ∈ 𝒮 x,
      pnorm (M x) c β ≤ C * F x ^ (1 / 2 : ℝ) / L x ^ A

/-- CITED. Lemma 2, after Harman [8], Lemma 4. -/
theorem lemma2 : Lemma2 := by sorry

/-- The cases (i) to (iv) of Lemma 3, on the lengths `L, N, R` as functions of `x`, `B₀ε` in (iv). -/
def Lemma3Cases (ε B0 : ℝ) (Ll Nl Rl : ℝ → ℝ) : Prop :=
  (GG Nl (fun x => x ^ (0.1125 : ℝ)) ∧ GG Rl (fun x => x ^ (0.225 : ℝ)) ∧
    GG Ll (fun x => x ^ (9 / 70 : ℝ))) ∨
  (GG Nl (fun x => x ^ (0.225 : ℝ)) ∧ GG Rl (fun x => x ^ (0.15 : ℝ)) ∧
    GG Ll (fun x => x ^ (0.1 : ℝ))) ∨
  (GG Nl (fun x => x ^ (0.15 : ℝ)) ∧ GG (fun x => Rl x ^ 2 * Ll x) (fun x => x ^ (0.45 : ℝ)) ∧
    GG Ll (fun x => x ^ (0.18 : ℝ))) ∨
  (LL Nl (fun x => x ^ (0.15 : ℝ)) ∧ LL Rl (fun x => x ^ (0.15 : ℝ)) ∧
    GG (fun x => Nl x * Rl x) (fun x => x ^ (9 / 35 : ℝ)) ∧
    GG (fun x => Ll x * Nl x * Rl x) (fun x => x ^ (63 / 130 + B0 * ε)))

/-- **Lemma 3**, p. 16. `LMNR = X`, (3.1) for all four, `qT ≤ X^{0.45-ε/2}` (3.23), `M ≥ qT`
(3.24), (3.2) for `L, N, R`; each of (i) to (iv) gives `‖LMNR‖₁ ≪ X^{1/2} log^{-A} X`. -/
def Lemma3 : Prop :=
  ∃ ε0 B0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
  ∀ (B c1 c2 : ℝ) (Lp M N R : ℝ → DP) (Ll Ml Nl Rl : ℝ → ℝ) (𝒮 : ℝ → Set Cfg),
    0 < c1 → c1 < c2 →
    FamOK (fun x => [Lp x, M x, N x, R x]) [Ll, Ml, Nl, Rl] B c1 c2 →
    (∀ x, Ll x * Ml x * Nl x * Rl x = x) →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) * c.T ≤ x ^ (0.45 - ε / 2) ∧ (c.q : ℝ) * c.T ≤ Ml x) →
    Cond32 Lp Ll 𝒮 → Cond32 N Nl 𝒮 → Cond32 R Rl 𝒮 →
    Lemma3Cases ε B0 Ll Nl Rl →
    Concl39 (fun x => [Lp x, M x, N x, R x]) 𝒮

/-- CITED. Lemma 3. -/
theorem lemma3 : Lemma3 := by sorry

/-- **Lemma 4**, p. 18. `MNL = X`, (3.1), (3.2) for `L`, (3.23), `max(M,N) ≤ X^{0.46+ε/2}`,
`L ≤ X^{8/35}` (3.30); then (3.9). -/
def Lemma4 : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
  ∀ (B c1 c2 : ℝ) (M N Lp : ℝ → DP) (Ml Nl Ll : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    FamOK (fun x => [M x, N x, Lp x]) [Ml, Nl, Ll] B c1 c2 →
    (∀ x, Ml x * Nl x * Ll x = x) →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) * c.T ≤ x ^ (0.45 - ε / 2)) →
    Cond32 Lp Ll 𝒮 →
    (∀ x, max (Ml x) (Nl x) ≤ x ^ (0.46 + ε / 2) ∧ Ll x ≤ x ^ (8 / 35 : ℝ)) →
    Concl39 (fun x => [M x, N x, Lp x]) 𝒮

/-- CITED. Lemma 4, a variant of Heath-Brown and Iwaniec [12], Lemma 2. -/
theorem lemma4 : Lemma4 := by sorry

/-- `χ ∈ E_q`, p. 19: `L(s,χ)` has a zero `β + iγ` with `β ≥ 1 - ε/𝓛^{4/5}`, `abs γ ≤ x`. -/
def InE (ε x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  ∃ hq : NeZero q, ∃ ρ : ℂ, @DirichletCharacter.LFunction q hq χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
    1 - ε / L x ^ (4 / 5 : ℝ) ≤ ρ.re ∧ |ρ.im| ≤ x

/-- `Σ_{m ≍ M, (m, P(z)) = 1} χ(m) m^{-s}`, the polynomial of Lemma 5. -/
noncomputable def roughPoly (lo hi z : ℝ) : DP where
  coef := fun _ => 1
  supp := (Finset.Ioo ⌊lo⌋₊ ⌈hi⌉₊).filter (fun m => Rough m z)

/-- **Lemma 5**, p. 20. If `min{abs t : (t,χ) ∈ 𝒮} ≫ 𝓛^A δ_χ` for all `A`, (3.33) `χ ∉ E_q`, and
`z ≥ exp(𝓛^{9/10})` (3.32), `2 ≤ M ≤ x` for large `x` as on p. 11, then `M(s,χ) = Σ_{m ≍ M, (m,P(z))=1} χ(m)m^{-s}` satisfies (3.2).
The paper refers to (3.31) for `z`; (3.32) is meant. -/
def Lemma5 : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
  ∀ (c1 c2 : ℝ) (Ml z : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    Ev (fun x => 2 ≤ Ml x ∧ Ml x ≤ x) → (∀ x, Real.exp (L x ^ (9 / 10 : ℝ)) ≤ z x) →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ ∀ e ∈ c.S, ¬ InE ε x e.2) →
    (∀ A : ℝ, 0 < A → Ev fun x => ∀ c ∈ 𝒮 x, ∀ e ∈ c.S, e.2 = 1 → L x ^ A ≤ |e.1|) →
    Cond32 (fun x => roughPoly (c1 * Ml x) (c2 * Ml x) (z x)) Ml 𝒮

/-- CITED. Lemma 5, from Prachar [25] and Montgomery [21], Theorem 12.1. -/
theorem lemma5 : Lemma5 := by sorry

/-- **Lemma 6**, p. 21. For `x^ε ≤ N ≤ x`, `N ≤ N₁ ≤ 2N`, `q ≤ 𝓛^A`, `abs t ≤ x`,
`Σ_{N<n≤N₁} χ(n) n^{-1/2-it} ≪ N^{1/2-η} + N^{1/2}/(1 + abs t)`, `η = η(ε) > 0`. -/
def Lemma6 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    ∀ N N1 : ℝ, x ^ ε ≤ N → N ≤ x → N ≤ N1 → N1 ≤ 2 * N →
    ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ L x ^ A → ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ x →
      ‖∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊N1⌋₊, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))‖ ≤
        C * (N ^ (1 / 2 - η) + N ^ (1 / 2 : ℝ) / (1 + |t|))

section P6Helpers
open Finset
open PortedVanDerCorput
open LogPhase219
open DerivativeTest219

private theorem p6_eK_log_eq_cpow {x : ℝ} (hx : 0 < x) (t : ℝ) :
    eK ((-t / (2 * Real.pi)) * Real.log x) =
      (x : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le]
  unfold eK
  have heq : 2 * Real.pi * ((-t / (2 * Real.pi)) * Real.log x) = -t * Real.log x := by
    field_simp
  rw [heq]
  congr 1
  push_cast
  ring

private theorem p6_norm_sum_eK_neg {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ‖∑ i ∈ s, eK (-f i)‖ = ‖∑ i ∈ s, eK (f i)‖ := by
  simp_rw [eK_neg]
  rw [← map_sum, Complex.norm_conj]

private theorem p6_norm_sum_eK_abs {ι : Type*} (s : Finset ι) (f : ι → ℝ) (t : ℝ) :
    ‖∑ i ∈ s, eK (t * f i)‖ = ‖∑ i ∈ s, eK (|t| * f i)‖ := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg (lt_of_not_ge ht)]
    simpa only [neg_mul] using (p6_norm_sum_eK_neg s (fun i => t * f i)).symm

private theorem p6_progression_reindex (f : ℝ → ℂ) {N u : ℝ} (hN : 0 < N) (hNu : N ≤ u)
    (q : ℕ) [NeZero q] (r : ZMod q) :
    (∑ n ∈ (Ioc ⌊N⌋₊ ⌊u⌋₊).filter (fun n : ℕ => (n : ZMod q) = r), f n) =
      ∑ m ∈ Icc (⌊(N - (r.val : ℝ)) / q⌋ + 1 : ℤ) ⌊(u - (r.val : ℝ)) / q⌋,
        f ((q : ℝ) * m + r.val) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hu : 0 ≤ u := (hN.trans_le hNu).le
  have hrepr : ∀ n : ℕ, (n : ZMod q) = r → ∃ m : ℤ, (n : ℤ) = (r.val : ℤ) + q * m := by
    intro n hn
    exact (ZMod.intCast_eq_iff q n r).mp (by simpa only [Int.cast_natCast] using hn)
  have hmem : ∀ (n : ℕ) (m : ℤ), (n : ℤ) = (r.val : ℤ) + q * m →
      (n ∈ Ioc ⌊N⌋₊ ⌊u⌋₊ ↔
        m ∈ Icc (⌊(N - (r.val : ℝ)) / q⌋ + 1 : ℤ) ⌊(u - (r.val : ℝ)) / q⌋) := by
    intro n m hnm
    have hreal : (n : ℝ) = (r.val : ℝ) + (q : ℝ) * m := by exact_mod_cast hnm
    simp only [mem_Ioc, mem_Icc, Nat.floor_lt hN.le, Nat.le_floor_iff hu,
      Int.add_one_le_iff, Int.floor_lt, Int.le_floor]
    rw [div_lt_iff₀ hq, le_div_iff₀ hq]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  symm
  apply sum_bij (fun (m : ℤ) _ => ((r.val : ℤ) + q * m).toNat)
  · intro m hm
    have hlo : (N - (r.val : ℝ)) / q < (m : ℝ) :=
      Int.floor_lt.mp (by have := (mem_Icc.mp hm).1; omega)
    have hpos : (0 : ℝ) < (r.val : ℝ) + (q : ℝ) * m := by
      have := (div_lt_iff₀ hq).mp hlo
      linarith
    have hz : 0 ≤ (r.val : ℤ) + q * m := by exact_mod_cast hpos.le
    have hn : (((r.val : ℤ) + q * m).toNat : ℤ) = (r.val : ℤ) + q * m := Int.toNat_of_nonneg hz
    apply mem_filter.mpr
    refine ⟨(hmem _ _ hn).mpr hm, ?_⟩
    have hr := (ZMod.intCast_eq_iff q (((r.val : ℤ) + q * m).toNat : ℤ) r).mpr ⟨m, hn⟩
    simpa only [Int.cast_natCast] using hr
  · intro m hm k hk heq
    have hmlo : (N - (r.val : ℝ)) / q < (m : ℝ) :=
      Int.floor_lt.mp (by have := (mem_Icc.mp hm).1; omega)
    have hklo : (N - (r.val : ℝ)) / q < (k : ℝ) :=
      Int.floor_lt.mp (by have := (mem_Icc.mp hk).1; omega)
    have hmpos : 0 ≤ (r.val : ℤ) + q * m := by
      have := (div_lt_iff₀ hq).mp hmlo
      have : (0 : ℝ) ≤ (r.val : ℝ) + (q : ℝ) * m := by linarith
      exact_mod_cast this
    have hkpos : 0 ≤ (r.val : ℤ) + q * k := by
      have := (div_lt_iff₀ hq).mp hklo
      have : (0 : ℝ) ≤ (r.val : ℝ) + (q : ℝ) * k := by linarith
      exact_mod_cast this
    have heq' := congrArg (fun n : ℕ => (n : ℤ)) heq
    rw [Int.toNat_of_nonneg hmpos, Int.toNat_of_nonneg hkpos] at heq'
    have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
    exact (mul_left_cancel₀ hqz) (by linarith)
  · intro n hn
    obtain ⟨m, hm⟩ := hrepr n (mem_filter.mp hn).2
    refine ⟨m, (hmem _ _ hm).mp (mem_filter.mp hn).1, ?_⟩
    rw [← hm, Int.toNat_natCast]
  · intro m hm
    have hlo : (N - (r.val : ℝ)) / q < (m : ℝ) :=
      Int.floor_lt.mp (by have := (mem_Icc.mp hm).1; omega)
    have hz : 0 ≤ (r.val : ℤ) + q * m := by
      have := (div_lt_iff₀ hq).mp hlo
      have : (0 : ℝ) ≤ (r.val : ℝ) + (q : ℝ) * m := by linarith
      exact_mod_cast this
    congr 1
    have hcast : (((r.val : ℤ) + q * m).toNat : ℝ) = ((r.val : ℤ) + q * m : ℤ) := by
      exact_mod_cast Int.toNat_of_nonneg hz
    rw [hcast]
    push_cast
    ring

private theorem p6_norm_progression_eq_logarithmic {N u t : ℝ} (hN : 0 < N) (hNu : N ≤ u)
    (q : ℕ) [NeZero q] (r : ZMod q) :
    ‖∑ n ∈ (Ioc ⌊N⌋₊ ⌊u⌋₊).filter (fun n : ℕ => (n : ZMod q) = r),
      (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ =
    ‖∑ m ∈ Icc (⌊(N - (r.val : ℝ)) / q⌋ + 1 : ℤ) ⌊(u - (r.val : ℝ)) / q⌋,
      eK ((|t| / (2 * Real.pi)) * (-Real.log ((q : ℝ) * m + r.val)))‖ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have heq := p6_progression_reindex (fun z : ℝ => (z : ℂ) ^ (-(t : ℂ) * Complex.I)) hN hNu q r
  simp only [Complex.ofReal_natCast] at heq
  rw [heq]
  have hphase : (∑ m ∈ Icc (⌊(N - (r.val : ℝ)) / q⌋ + 1 : ℤ) ⌊(u - (r.val : ℝ)) / q⌋,
      (((q : ℝ) * m + r.val : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I)) =
      ∑ m ∈ Icc (⌊(N - (r.val : ℝ)) / q⌋ + 1 : ℤ) ⌊(u - (r.val : ℝ)) / q⌋,
        eK ((t / (2 * Real.pi)) * (-Real.log ((q : ℝ) * m + r.val))) := by
    apply sum_congr rfl
    intro m hm
    have hlo : (N - (r.val : ℝ)) / q < (m : ℝ) :=
      Int.floor_lt.mp (by have := (mem_Icc.mp hm).1; omega)
    have hx : 0 < (q : ℝ) * m + r.val := by
      have := (div_lt_iff₀ hq).mp hlo
      linarith
    rw [← p6_eK_log_eq_cpow hx t]
    congr 1
    ring
  rw [hphase, p6_norm_sum_eK_abs]
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

private theorem p6_progression_trivial_bound {N u t : ℝ} (hN : 0 < N) (hNu : N ≤ u) (hu : u ≤ 2 * N)
    (q : ℕ) [NeZero q] (r : ZMod q) :
    ‖∑ n ∈ (Ioc ⌊N⌋₊ ⌊u⌋₊).filter (fun n : ℕ => (n : ZMod q) = r),
      (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ 2 * N := by
  let S := (Ioc ⌊N⌋₊ ⌊u⌋₊).filter (fun n : ℕ => (n : ZMod q) = r)
  have hterm : ∀ n ∈ S, ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
    intro n hn
    have hnpos : 0 < n := by have := (mem_Ioc.mp (mem_filter.mp hn).1).1; omega
    have hx : 0 < (n : ℝ) := by exact_mod_cast hnpos
    have hh := p6_eK_log_eq_cpow hx t
    simp only [Complex.ofReal_natCast] at hh
    rw [← hh, eK_norm]
  calc
    _ ≤ ∑ n ∈ S, ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ := norm_sum_le _ _
    _ = (S.card : ℝ) := by simp only [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ((Ioc ⌊N⌋₊ ⌊u⌋₊).card : ℝ) := by exact_mod_cast card_filter_le _ _
    _ ≤ (⌊u⌋₊ : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le ⌊u⌋₊ ⌊N⌋₊
    _ ≤ u := Nat.floor_le (hN.trans_le hNu).le
    _ ≤ _ := hu

private theorem p6_logarithmic_first_derivative (p q : ℤ) {a T r N : ℝ}
    (ha : 0 < a) (hT : 0 < T) (hN : 0 < N) (haN : a ≤ N) (hsmall : T * a ≤ N / 2)
    (hleft : N ≤ a * p + r) (hright : a * q + r ≤ 2 * N) :
    ‖∑ n ∈ Icc p q, eK (T * (-Real.log (a * n + r)))‖ ≤ 4 * N / (T * a) := by
  let δ : ℝ := T * a / (4 * N)
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ : δ ≤ 1 / 2 := by dsimp [δ]; apply (div_le_iff₀ (by positivity)).mpr; nlinarith
  have hTa : T * a / N ≤ 1 / 2 := (div_le_iff₀ hN).mpr (by linarith [hsmall])
  let g : ℤ → ℝ := fun n => T * (-Real.log (a * n + r))
  have hinc : ∀ n ∈ Icc p q, -1 + δ ≤ g (n + 1) - g n ∧ g (n + 1) - g n ≤ -δ := by
    intro n hn
    have hnp : (p : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
    have hnq : (n : ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hn).2
    have hlo : N ≤ a * (n : ℝ) + r := by nlinarith
    have hhi : a * (n : ℝ) + r + [a].sum ≤ 4 * N := by simp; nlinarith
    have hb := log_backwardDifferences_bounds [a] (by simp [ha]) (k := 0) (by simp) hN hlo hhi
    simp only [List.prod_cons, List.prod_nil, mul_one, Nat.factorial_zero, Nat.cast_one,
      Nat.zero_add, pow_one] at hb
    have heq : g (n + 1) - g n = -T * backwardDifferences [a] (fun z => -Real.log z) (a * n + r) := by
      dsimp [g, backwardDifferences]
      push_cast
      rw [show a * ((n : ℝ) + 1) + r = a * n + r + a by ring]
      ring
    rw [heq]
    dsimp [δ] at hδ ⊢
    have hb1 : T * a / (4 * N) ≤ T * backwardDifferences [a] (fun z => -Real.log z) (a * n + r) := by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hb.1 hT.le
    have hb2 : T * backwardDifferences [a] (fun z => -Real.log z) (a * n + r) ≤ T * a / N := by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hb.2 hT.le
    constructor <;> nlinarith [hb1, hb2]
  have hm : ∀ n ∈ Ico p q, g (n + 1) - g n ≤ g (n + 1 + 1) - g (n + 1) := by
    intro n hn
    have hnp : (p : ℝ) ≤ n := by exact_mod_cast (mem_Ico.mp hn).1
    have hnq : (n : ℝ) ≤ q := by exact_mod_cast (mem_Ico.mp hn).2.le
    have hlo : N ≤ a * (n : ℝ) + r := by nlinarith
    have hhi : a * ((n : ℝ) + 2 + ([] : List ℝ).sum) + r ≤ 4 * N := by simp; nlinarith
    have hb := log_phase_second_difference_bounds [] (by simp) ha hT.le hN hlo hhi
    simp only [backwardDifferences, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, List.length_nil, Nat.zero_add, Nat.factorial_one, Nat.cast_one] at hb
    have hh : 0 ≤ T * (a * a) / (4 * N) ^ 2 := by positivity
    dsimp [g]
    push_cast
    linarith [hb.1]
  by_cases hpq : p ≤ q
  · have hb := kusmin_landau_int g p q hpq (m := -1) hδ0 hδ
      (by intro n hn; simpa using (hinc n hn).1)
      (by intro n hn; simpa using (hinc n hn).2) hm
    have hid : 1 / δ = 4 * N / (T * a) := by dsimp [δ]; field_simp
    simpa only [g, hid] using hb
  · rw [Icc_eq_empty_of_lt (by omega), sum_empty, norm_zero]
    positivity

private theorem p6_logarithmic_second_derivative (p q : ℤ) {a T r N : ℝ}
    (ha : 1 ≤ a) (hT : 0 < T) (hN : 1 ≤ N) (haN : a ≤ N)
    (hleft : N ≤ a * p + r) (hright : a * q + r ≤ 2 * N) :
    ‖∑ n ∈ Icc p q, eK (T * (-Real.log (a * n + r)))‖ ≤
      64 * a * Real.sqrt T + 32 * N / (a * Real.sqrt T) := by
  have ha0 : 0 < a := by linarith
  have hN0 : 0 < N := by linarith
  let lam : ℝ := T * a ^ 2 / (4 * N) ^ 2
  have hlam : 0 < lam := by dsimp [lam]; positivity
  let g : ℤ → ℝ := fun n => T * (-Real.log (a * n + r))
  have hdiff : ∀ n ∈ Ico p q,
      lam ≤ (g (n + 1 + 1) - g (n + 1)) - (g (n + 1) - g n) ∧
      (g (n + 1 + 1) - g (n + 1)) - (g (n + 1) - g n) ≤ 16 * lam := by
    intro n hn
    have hnp : (p : ℝ) ≤ n := by exact_mod_cast (mem_Ico.mp hn).1
    have hnq : (n : ℝ) ≤ q := by exact_mod_cast (mem_Ico.mp hn).2.le
    have hlo : N ≤ a * (n : ℝ) + r := by nlinarith
    have hhi : a * ((n : ℝ) + 2 + ([] : List ℝ).sum) + r ≤ 4 * N := by simp; nlinarith
    have hb := log_phase_second_difference_bounds [] (by simp) ha0 hT.le hN0 hlo hhi
    simp only [backwardDifferences, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, List.length_nil, Nat.zero_add, Nat.factorial_one, Nat.cast_one] at hb
    have hid : 16 * lam = T * (a * a) / N ^ 2 := by dsimp [lam]; field_simp <;> ring
    dsimp [g]
    push_cast
    constructor
    · simpa only [lam, pow_two] using hb.1
    · rw [hid]
      exact hb.2
  have hsqrt : Real.sqrt lam = Real.sqrt T * a / (4 * N) := by
    dsimp [lam]
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hT.le,
      Real.sqrt_sq ha0.le, Real.sqrt_sq (by positivity)]
  by_cases hpq : p ≤ q
  · have hb := second_derivative_int g p q hpq hlam (by norm_num : (1 : ℝ) ≤ 16)
      (fun n hn => (hdiff n hn).1) (fun n hn => (hdiff n hn).2)
    have hdiff0 : (0 : ℝ) ≤ (q : ℝ) - p := by exact_mod_cast sub_nonneg.mpr hpq
    have hlen : (q : ℝ) - p + 1 ≤ 2 * N := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) hdiff0]
    calc
      _ ≤ 8 * (16 * ((q : ℝ) - p + 1) * Real.sqrt lam + 1 / Real.sqrt lam) := hb
      _ ≤ 8 * (16 * (2 * N) * Real.sqrt lam + 1 / Real.sqrt lam) := by gcongr
      _ = _ := by rw [hsqrt]; field_simp <;> ring
  · rw [Icc_eq_empty_of_lt (by omega), sum_empty, norm_zero]
    positivity

private theorem p6_abel_bound (w : ℕ → ℝ) (z : ℕ → ℂ) (n : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hw : ∀ k, 0 ≤ w k) (hanti : Antitone w)
    (hsum : ∀ k, k ≤ n → ‖∑ i ∈ range k, z i‖ ≤ B) :
    ‖∑ i ∈ range n, w i • z i‖ ≤ w 0 * B := by
  cases n with
  | zero => simpa using mul_nonneg (hw 0) hB
  | succ n =>
    rw [sum_range_by_parts w z (n + 1)]
    simp only [Nat.add_sub_cancel]
    calc
      _ ≤ ‖w n • ∑ i ∈ range (n + 1), z i‖ +
          ‖∑ i ∈ range n, (w (i + 1) - w i) • ∑ j ∈ range (i + 1), z j‖ := norm_sub_le _ _
      _ ≤ w n * B + ∑ i ∈ range n, ‖(w (i + 1) - w i) • ∑ j ∈ range (i + 1), z j‖ := by
        apply add_le_add
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw n)]
          exact mul_le_mul_of_nonneg_left (hsum (n + 1) (le_refl _)) (hw n)
        · exact norm_sum_le _ _
      _ ≤ w n * B + ∑ i ∈ range n, (w i - w (i + 1)) * B := by
        apply add_le_add le_rfl
        apply sum_le_sum
        intro i hi
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hanti (Nat.le_succ i))), neg_sub]
        exact mul_le_mul_of_nonneg_left (hsum (i + 1) (by have := mem_range.mp hi; omega)) (sub_nonneg.mpr (hanti (Nat.le_succ i)))
      _ = w 0 * B := by rw [← sum_mul, sum_range_sub']; ring

private theorem p6_weighted_progression {N N1 η C t : ℝ} {q : ℕ} [NeZero q]
    (hN : 0 < N) (hNN1 : N ≤ N1) (hN1 : N1 ≤ 2 * N) (hC : 0 ≤ C)
    (r : ZMod q)
    (hsum : ∀ u : ℝ, N ≤ u → u ≤ 2 * N →
      ‖∑ n ∈ (Ioc ⌊N⌋₊ ⌊u⌋₊).filter (fun n : ℕ => (n : ZMod q) = r),
        (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ C * N ^ (1 - 2 * η)) :
    ‖∑ n ∈ (Ioc ⌊N⌋₊ ⌊N1⌋₊).filter (fun n : ℕ => (n : ZMod q) = r),
      (n : ℂ) ^ (-(half t))‖ ≤ C * N ^ (1 / 2 - 2 * η) := by
  let a : ℕ := ⌊N⌋₊
  let b : ℕ := ⌊N1⌋₊
  have hab : a ≤ b := Nat.floor_mono hNN1
  let f : ℕ → ℂ := fun n => if (n : ZMod q) = r then (n : ℂ) ^ (-(t : ℂ) * Complex.I) else 0
  let w : ℕ → ℝ := fun i => ((a + 1 + i : ℕ) : ℝ) ^ (-1 / 2 : ℝ)
  have hshift : ∀ (v : ℕ → ℂ) (k : ℕ),
      (∑ i ∈ range k, v (a + 1 + i)) = ∑ n ∈ Ioc a (a + k), v n := by
    intro v k
    rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have hB : 0 ≤ C * N ^ (1 - 2 * η) := mul_nonneg hC (Real.rpow_nonneg hN.le _)
  have hpartial : ∀ k, k ≤ b - a → ‖∑ i ∈ range k, f (a + 1 + i)‖ ≤ C * N ^ (1 - 2 * η) := by
    intro k hk
    by_cases hk0 : k = 0
    · simpa [hk0] using hB
    have hNk : N ≤ ((a + k : ℕ) : ℝ) := by
      have hf := Nat.lt_floor_add_one N
      have ha : a + 1 ≤ a + k := by omega
      exact le_trans hf.le (by exact_mod_cast ha)
    have hbk : a + k ≤ b := by omega
    have hupper : ((a + k : ℕ) : ℝ) ≤ 2 * N := by
      have hf := Nat.floor_le (hN.le.trans hNN1)
      exact (show ((a + k : ℕ) : ℝ) ≤ (b : ℝ) by exact_mod_cast hbk).trans (hf.trans hN1)
    have hh := hsum ((a + k : ℕ) : ℝ) hNk hupper
    rw [Nat.floor_natCast] at hh
    rw [hshift f k]
    simpa only [a, sum_filter, f] using hh
  have hw0 : ∀ i, 0 ≤ w i := fun i => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hanti : Antitone w := by
    intro i j hij
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Nat.add_le_add_left hij (a + 1)) (by norm_num)
  have habel := p6_abel_bound w (fun i => f (a + 1 + i)) (b - a) hB hw0 hanti hpartial
  have hweight : w 0 ≤ N ^ (-1 / 2 : ℝ) := by
    dsimp [w]
    exact Real.rpow_le_rpow_of_nonpos hN (by simpa [a] using (Nat.lt_floor_add_one N).le) (by norm_num)
  have hfactor : N ^ (-1 / 2 : ℝ) * (C * N ^ (1 - 2 * η)) = C * N ^ (1 / 2 - 2 * η) := by
    rw [show N ^ (-1 / 2 : ℝ) * (C * N ^ (1 - 2 * η)) =
      C * (N ^ (-1 / 2 : ℝ) * N ^ (1 - 2 * η)) by ring,
      ← Real.rpow_add hN]
    congr 2
    ring
  have hterm : ∀ n : ℕ, 0 < n →
      ((n : ℝ) ^ (-1 / 2 : ℝ)) • f n =
        if (n : ZMod q) = r then (n : ℂ) ^ (-(half t)) else 0 := by
    intro n hn
    dsimp [f]
    split_ifs
    · rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
      push_cast
      rw [← Complex.cpow_add]
      · congr 1
        unfold half
        push_cast
        ring
      · exact_mod_cast (Nat.ne_of_gt hn)
    · simp
  have hident : (∑ i ∈ range (b - a), w i • f (a + 1 + i)) =
      ∑ n ∈ (Ioc a b).filter (fun n : ℕ => (n : ZMod q) = r), (n : ℂ) ^ (-(half t)) := by
    change (∑ i ∈ range (b - a), (fun n : ℕ => ((n : ℝ) ^ (-1 / 2 : ℝ)) • f n) (a + 1 + i)) = _
    rw [hshift (fun n : ℕ => ((n : ℝ) ^ (-1 / 2 : ℝ)) • f n) (b - a), Nat.add_sub_of_le hab, sum_filter]
    apply sum_congr rfl
    intro n hn
    exact hterm n (lt_of_le_of_lt (Nat.zero_le a) (mem_Ioc.mp hn).1)
  rw [hident] at habel
  exact habel.trans ((mul_le_mul_of_nonneg_right hweight hB).trans_eq hfactor)

private theorem p6_character_of_progressions {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (f : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ r : ZMod q, ‖∑ n ∈ S.filter (fun n : ℕ => (n : ZMod q) = r), f n‖ ≤ B) :
    ‖∑ n ∈ S, χ (n : ZMod q) * f n‖ ≤ (q : ℝ) * B := by
  rw [← sum_fiberwise S (fun n : ℕ => (n : ZMod q)) (fun n => χ (n : ZMod q) * f n)]
  have hfiber : ∀ r : ZMod q,
      (∑ n ∈ S.filter (fun n : ℕ => (n : ZMod q) = r), χ (n : ZMod q) * f n) =
        χ r * ∑ n ∈ S.filter (fun n : ℕ => (n : ZMod q) = r), f n := by
    intro r
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    rw [(mem_filter.mp hn).2]
  simp_rw [hfiber]
  calc
    _ ≤ ∑ r : ZMod q, ‖χ r * ∑ n ∈ S.filter (fun n : ℕ => (n : ZMod q) = r), f n‖ := norm_sum_le _ _
    _ ≤ ∑ _r : ZMod q, B := sum_le_sum fun r _ => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (χ.norm_le_one r) (norm_nonneg _)).trans (by simpa using h r)
    _ = (q : ℝ) * B := by simp [ZMod.card]

private theorem p6_logarithmic_absorption {ε η A : ℝ} (hε : 0 < ε) (hη : 0 < η) (hA : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x N : ℝ, 2 ≤ x → x ^ ε ≤ N → L x ^ A ≤ K * N ^ η := by
  let δ : ℝ := ε * η / A
  have hδ : 0 < δ := div_pos (mul_pos hε hη) hA
  refine ⟨(1 / δ) ^ A, Real.rpow_nonneg (by positivity) _, ?_⟩
  intro x N hx hN
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hbound := Real.rpow_le_rpow hlog (Real.log_le_rpow_div hx0.le hδ) hA.le
  have hid : (x ^ δ / δ) ^ A = (1 / δ) ^ A * x ^ (ε * η) := by
    rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hx0.le _) (inv_nonneg.mpr hδ.le),
      ← Real.rpow_mul hx0.le]
    have he : δ * A = ε * η := by dsimp [δ]; field_simp
    rw [he, one_div]
    ring
  rw [hid] at hbound
  have hpow : x ^ (ε * η) ≤ N ^ η := by
    rw [Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) hN hη.le
  exact hbound.trans (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by positivity) _))

private theorem p6_high_frequency_lower_bound {x N t ε : ℝ} (hx : 0 < x) (hN : 0 < N)
    (hlower : x ^ ε ≤ N) (hsmall : N ≤ |t| ^ (1 / 2 : ℝ) * x ^ (ε / 4)) :
    N ^ (3 / 2 : ℝ) ≤ |t| := by
  have hquarter : x ^ (ε / 4) ≤ N ^ (1 / 4 : ℝ) := by
    rw [show ε / 4 = ε * (1 / 4) by ring, Real.rpow_mul hx.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) hlower (by norm_num)
  have hs : N ≤ |t| ^ (1 / 2 : ℝ) * N ^ (1 / 4 : ℝ) :=
    hsmall.trans (mul_le_mul_of_nonneg_left hquarter (Real.rpow_nonneg (abs_nonneg _) _))
  have hsquare := Real.rpow_le_rpow hN.le hs (by norm_num : (0 : ℝ) ≤ 2)
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hN.le _),
    ← Real.rpow_mul (abs_nonneg t), ← Real.rpow_mul hN.le] at hsquare
  norm_num at hsquare
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hN (1 / 2 : ℝ))).mp
  rw [← Real.rpow_add hN]
  norm_num
  simpa [mul_comm] using hsquare

private theorem p6_derivative_order_crossing {N B r U : ℝ} {J : ℕ}
    (hN : 0 < N) (hB : 0 ≤ B) (hU : 0 ≤ U) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hrN : 1 / N ≤ r) (hstart : U ≤ B * r ^ 2) (hend : B * r ^ J < U) :
    ∃ j : ℕ, 3 ≤ j ∧ j ≤ J ∧ U / N ≤ B * r ^ j ∧ B * r ^ j < U := by
  let hp : ∃ j : ℕ, B * r ^ j < U := ⟨J, hend⟩
  let j := Nat.find hp
  have hj : B * r ^ j < U := Nat.find_spec hp
  have hjJ : j ≤ J := Nat.find_min' hp hend
  have hj3 : 3 ≤ j := by
    by_contra hn
    have hle : j ≤ 2 := by omega
    have hpow : r ^ 2 ≤ r ^ j := pow_le_pow_of_le_one hr0 hr1 hle
    have hh := mul_le_mul_of_nonneg_left hpow hB
    linarith
  have hj0 : 0 < j := by omega
  have hprev : U ≤ B * r ^ (j - 1) :=
    le_of_not_gt (Nat.find_min hp (by omega))
  have hproduct : U / N ≤ B * r ^ j := by
    calc
      U / N = U * (1 / N) := by ring
      _ ≤ (B * r ^ (j - 1)) * r := mul_le_mul hprev hrN (by positivity)
        (mul_nonneg hB (pow_nonneg hr0 _))
      _ = B * r ^ j := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hj0]
  exact ⟨j, hj3, hjJ, hproduct, hj⟩

private theorem p6_derivative_order_from_linear_frequency {N a t R : ℝ} {J : ℕ}
    (hN : 1 < N) (ha : 1 ≤ a) (hasmall : a ≤ N ^ (1 / 4 : ℝ))
    (htlow : N ≤ t) (hthigh : t ≤ N ^ R)
    (hJ : R + 1 / 2 < 3 * (J : ℝ) / 4) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ J ∧ N ^ (-3 / 2 : ℝ) ≤ t * (a / N) ^ j ∧
      t * (a / N) ^ j < N ^ (-1 / 2 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have ha0 : 0 < a := by linarith
  have ht0 : 0 ≤ t := by linarith
  let r : ℝ := a / N
  have hr0 : 0 < r := div_pos ha0 hN0
  have hrN : 1 / N ≤ r := div_le_div_of_nonneg_right ha hN0.le
  have hrsmall : r ≤ N ^ (-3 / 4 : ℝ) := by
    apply (div_le_iff₀ hN0).mpr
    have heq : N ^ (-3 / 4 : ℝ) * N = N ^ (1 / 4 : ℝ) := by
      nth_rw 2 [← Real.rpow_one N]
      rw [← Real.rpow_add hN0]
      norm_num
    rw [heq]
    exact hasmall
  have hr1 : r ≤ 1 := hrsmall.trans (Real.rpow_le_one_of_one_le_of_nonpos hN.le (by norm_num))
  have hstart : N ^ (-1 / 2 : ℝ) ≤ (t / r) * r ^ 2 := by
    have hprod : 1 ≤ t * r := by
      have hh := mul_le_mul htlow hrN (by positivity) ht0
      have heq : N * (1 / N) = 1 := by field_simp
      rwa [heq] at hh
    have heq : (t / r) * r ^ 2 = t * r := by field_simp
    rw [heq]
    exact (Real.rpow_le_one_of_one_le_of_nonpos hN.le (by norm_num)).trans hprod
  have hend : (t / r) * r ^ (J + 1) < N ^ (-1 / 2 : ℝ) := by
    have heq : (t / r) * r ^ (J + 1) = t * r ^ J := by rw [pow_succ]; field_simp
    rw [heq]
    have hp := pow_le_pow_left₀ hr0.le hrsmall J
    have hh := mul_le_mul hthigh hp (by positivity) (Real.rpow_nonneg hN0.le _)
    have hid : N ^ R * (N ^ (-3 / 4 : ℝ)) ^ J = N ^ (R - 3 * (J : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
      congr 1
      ring
    rw [hid] at hh
    exact hh.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hN (by linarith))
  obtain ⟨j, hj3, hjJ, hjlow, hjhigh⟩ := p6_derivative_order_crossing hN0 (div_nonneg ht0 hr0.le)
    (Real.rpow_nonneg hN0.le _) hr0.le hr1 hrN hstart hend
  have heq : (t / r) * r ^ j = t * r ^ (j - 1) := by
    have hj : j = (j - 1) + 1 := by omega
    conv_lhs => rw [hj, pow_succ]
    field_simp
  have hid : N ^ (-1 / 2 : ℝ) / N = N ^ (-3 / 2 : ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN0]
    norm_num
  rw [heq, hid] at hjlow
  rw [heq] at hjhigh
  exact ⟨j - 1, by omega, by omega, hjlow, hjhigh⟩

private theorem p6_character_sum_small_frequency {N N1 t : ℝ} {q : ℕ} [NeZero q]
    (hN : 0 < N) (hNN1 : N ≤ N1) (hN1 : N1 ≤ 2 * N)
    (ht : 0 < |t|) (hqN : (q : ℝ) ≤ N) (hsmall : |t| * q ≤ Real.pi * N)
    (χ : DirichletCharacter ℂ q) :
    ‖∑ n ∈ Ioc ⌊N⌋₊ ⌊N1⌋₊, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))‖ ≤
      8 * Real.pi * N ^ (1 / 2 : ℝ) / |t| := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let T : ℝ := |t| / (2 * Real.pi)
  have hT : 0 < T := by dsimp [T]; positivity
  have hsmall' : T * (q : ℝ) ≤ N / 2 := by
    have heq : T * (q : ℝ) = (|t| * q) / (2 * Real.pi) := by dsimp [T]; ring
    rw [heq]
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    nlinarith
  let B : ℝ := 4 * N / (T * q)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hprog : ∀ r : ZMod q,
      ‖∑ n ∈ (Ioc ⌊N⌋₊ ⌊N1⌋₊).filter (fun n : ℕ => (n : ZMod q) = r),
        (n : ℂ) ^ (-(half t))‖ ≤ B * N ^ (-1 / 2 : ℝ) := by
    intro r
    have hb := p6_weighted_progression (η := 1 / 2) (C := B) hN hNN1 hN1 hB r (by
      intro u hNu hu
      rw [p6_norm_progression_eq_logarithmic hN hNu q r]
      let p : ℤ := ⌊(N - (r.val : ℝ)) / q⌋ + 1
      let v : ℤ := ⌊(u - (r.val : ℝ)) / q⌋
      have hleft : N ≤ (q : ℝ) * p + r.val := by
        have hh := Int.lt_floor_add_one ((N - (r.val : ℝ)) / q)
        have hh' : (N - (r.val : ℝ)) / q < (p : ℝ) := by simpa only [p, Int.cast_add, Int.cast_one] using hh
        have := (div_lt_iff₀ hq0).mp hh'
        linarith
      have hright : (q : ℝ) * v + r.val ≤ 2 * N := by
        have hh := Int.floor_le ((u - (r.val : ℝ)) / q)
        have := (le_div_iff₀ hq0).mp hh
        linarith
      have hh := p6_logarithmic_first_derivative p v hq0 hT hN hqN hsmall' hleft hright
      simpa only [show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, Real.rpow_zero, mul_one] using hh)
    simpa only [show (1 / 2 : ℝ) - 2 * (1 / 2) = -1 / 2 by norm_num] using hb
  have hb := p6_character_of_progressions χ (Ioc ⌊N⌋₊ ⌊N1⌋₊)
    (fun n => (n : ℂ) ^ (-(half t))) (mul_nonneg hB (Real.rpow_nonneg hN.le _)) hprog
  have hid : (q : ℝ) * (B * N ^ (-1 / 2 : ℝ)) = 8 * Real.pi * N ^ (1 / 2 : ℝ) / |t| := by
    have hp : N * N ^ (-1 / 2 : ℝ) = N ^ (1 / 2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one N]
      rw [← Real.rpow_add hN]
      norm_num
    calc
      _ = (4 / T) * (N * N ^ (-1 / 2 : ℝ)) := by dsimp [B]; field_simp <;> ring
      _ = (4 / T) * N ^ (1 / 2 : ℝ) := by rw [hp]
      _ = _ := by dsimp [T]; field_simp <;> ring
  exact hb.trans_eq hid

private theorem p6_character_sum_second_derivative {N N1 t : ℝ} {q : ℕ} [NeZero q]
    (hN1 : 1 ≤ N) (hNN1 : N ≤ N1) (hNupper : N1 ≤ 2 * N)
    (ht : 0 < |t|) (hqN : (q : ℝ) ≤ N) (χ : DirichletCharacter ℂ q) :
    ‖∑ n ∈ Ioc ⌊N⌋₊ ⌊N1⌋₊, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))‖ ≤
      64 * (q : ℝ) ^ 2 * Real.sqrt (|t| / (2 * Real.pi)) * N ^ (-1 / 2 : ℝ) +
        32 * N ^ (1 / 2 : ℝ) / Real.sqrt (|t| / (2 * Real.pi)) := by
  have hN : 0 < N := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  let T : ℝ := |t| / (2 * Real.pi)
  have hT : 0 < T := by dsimp [T]; positivity
  have hsqrt : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  let B : ℝ := 64 * q * Real.sqrt T + 32 * N / (q * Real.sqrt T)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hprog : ∀ r : ZMod q,
      ‖∑ n ∈ (Ioc ⌊N⌋₊ ⌊N1⌋₊).filter (fun n : ℕ => (n : ZMod q) = r),
        (n : ℂ) ^ (-(half t))‖ ≤ B * N ^ (-1 / 2 : ℝ) := by
    intro r
    have hb := p6_weighted_progression (η := 1 / 2) (C := B) hN hNN1 hNupper hB r (by
      intro u hNu hu
      rw [p6_norm_progression_eq_logarithmic hN hNu q r]
      let p : ℤ := ⌊(N - (r.val : ℝ)) / q⌋ + 1
      let v : ℤ := ⌊(u - (r.val : ℝ)) / q⌋
      have hleft : N ≤ (q : ℝ) * p + r.val := by
        have hh := Int.lt_floor_add_one ((N - (r.val : ℝ)) / q)
        have hh' : (N - (r.val : ℝ)) / q < (p : ℝ) := by simpa only [p, Int.cast_add, Int.cast_one] using hh
        have := (div_lt_iff₀ hq0).mp hh'
        linarith
      have hright : (q : ℝ) * v + r.val ≤ 2 * N := by
        have hh := Int.floor_le ((u - (r.val : ℝ)) / q)
        have := (le_div_iff₀ hq0).mp hh
        linarith
      have hh := p6_logarithmic_second_derivative p v hq1 hT hN1 hqN hleft hright
      simpa only [show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, Real.rpow_zero, mul_one] using hh)
    simpa only [show (1 / 2 : ℝ) - 2 * (1 / 2) = -1 / 2 by norm_num] using hb
  have hb := p6_character_of_progressions χ (Ioc ⌊N⌋₊ ⌊N1⌋₊)
    (fun n => (n : ℂ) ^ (-(half t))) (mul_nonneg hB (Real.rpow_nonneg hN.le _)) hprog
  have hid : (q : ℝ) * (B * N ^ (-1 / 2 : ℝ)) =
      64 * (q : ℝ) ^ 2 * Real.sqrt T * N ^ (-1 / 2 : ℝ) + 32 * N ^ (1 / 2 : ℝ) / Real.sqrt T := by
    have hp : N * N ^ (-1 / 2 : ℝ) = N ^ (1 / 2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one N]
      rw [← Real.rpow_add hN]
      norm_num
    calc
      _ = 64 * (q : ℝ) ^ 2 * Real.sqrt T * N ^ (-1 / 2 : ℝ) +
          32 * (N * N ^ (-1 / 2 : ℝ)) / Real.sqrt T := by dsimp [B]; field_simp <;> ring
      _ = _ := by rw [hp]
  exact hb.trans_eq hid

private theorem p6_character_sum_trivial {N N1 t : ℝ} {q : ℕ} [NeZero q]
    (hN : 0 < N) (hNN1 : N ≤ N1) (hN1 : N1 ≤ 2 * N) (χ : DirichletCharacter ℂ q) :
    ‖∑ n ∈ Ioc ⌊N⌋₊ ⌊N1⌋₊, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))‖ ≤
      2 * N ^ (1 / 2 : ℝ) := by
  have hterm : ∀ n ∈ Ioc ⌊N⌋₊ ⌊N1⌋₊,
      ‖χ (n : ZMod q) * (n : ℂ) ^ (-(half t))‖ ≤ N ^ (-1 / 2 : ℝ) := by
    intro n hn
    have hnN : N < (n : ℝ) := (Nat.floor_lt hN.le).mp (mem_Ioc.mp hn).1
    have hn0 : 0 < (n : ℝ) := hN.trans hnN
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
    have hre : (-(half t)).re = (-1 / 2 : ℝ) := by norm_num [half]
    rw [hre]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hn0.le _) (χ.norm_le_one _)).trans
      (Real.rpow_le_rpow_of_nonpos hN hnN.le (by norm_num))
  have hcard : ((Ioc ⌊N⌋₊ ⌊N1⌋₊).card : ℝ) ≤ 2 * N := by
    calc
      _ ≤ (⌊N1⌋₊ : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le ⌊N1⌋₊ ⌊N⌋₊
      _ ≤ N1 := Nat.floor_le (hN.trans_le hNN1).le
      _ ≤ _ := hN1
  calc
    _ ≤ ∑ n ∈ Ioc ⌊N⌋₊ ⌊N1⌋₊, ‖χ (n : ZMod q) * (n : ℂ) ^ (-(half t))‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc ⌊N⌋₊ ⌊N1⌋₊, N ^ (-1 / 2 : ℝ) := sum_le_sum hterm
    _ = ((Ioc ⌊N⌋₊ ⌊N1⌋₊).card : ℝ) * N ^ (-1 / 2 : ℝ) := by simp
    _ ≤ 2 * N * N ^ (-1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hN.le _)
    _ = _ := by
      rw [mul_assoc]
      nth_rw 1 [← Real.rpow_one N]
      rw [← Real.rpow_add hN]
      norm_num

set_option maxHeartbeats 2000000 in
private theorem p6_fgm_branch :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : ℝ, 2 ≤ x → ∀ N N1 : ℝ, x ^ ε ≤ N → N ≤ x → N ≤ N1 → N1 ≤ 2 * N →
    ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ L x ^ A → ∀ χ : DirichletCharacter ℂ q,
    ∀ t : ℝ, |t| ≤ x → |t| ^ (1 / 2 : ℝ) * x ^ (ε / 4) < N →
      ‖∑ n ∈ Ioc ⌊N⌋₊ ⌊N1⌋₊, χ (n : ZMod q) * (n : ℂ) ^ (-(half t))‖ ≤
        C * (N ^ (1 / 2 - η) + N ^ (1 / 2 : ℝ) / (1 + |t|)) := by
  intro ε hε
  let η : ℝ := min (ε / 8) (1 / 4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηε : η ≤ ε / 8 := min_le_left _ _
  have hηquarter : η ≤ 1 / 4 := min_le_right _ _
  refine ⟨η, hη, ?_⟩
  intro A hA
  obtain ⟨K, hK, hmod⟩ := p6_logarithmic_absorption hε (by positivity : 0 < ε / 16) hA
  obtain ⟨Kq, hKq, hmodq⟩ := p6_logarithmic_absorption hε (by norm_num : (0 : ℝ) < 1 / 8) hA
  obtain ⟨Xq, hXq, hqsmall⟩ := Parameter219.constant_mul_rpow_le_eventually Kq (1 / 8) (1 / 4) (by norm_num)
  let X : ℝ := max 16 Xq
  have hX : 0 < X := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let C : ℝ := 16 * Real.pi + 64 * K ^ 2 + 32 + 4 + 2 * X ^ η
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro x hx N N1 hNlower hNx hNN1 hN1 q _ hq χ t ht hsplit
  have hx0 : 0 < x := by linarith
  have hN1' : 1 < N := (Real.one_lt_rpow (by linarith : 1 < x) hε).trans_le hNlower
  have hN0 : 0 < N := by linarith
  have hmain : 0 ≤ N ^ (1 / 2 - η) := Real.rpow_nonneg hN0.le _
  have htail : 0 ≤ N ^ (1 / 2 : ℝ) / (1 + |t|) := by positivity
  have htriv := p6_character_sum_trivial (t := t) hN0 hNN1 hN1 χ
  have hC4 : 4 ≤ C := by dsimp [C]; nlinarith [Real.pi_pos, sq_nonneg K, Real.rpow_nonneg hX.le η]
  have hCpi : 16 * Real.pi ≤ C := by dsimp [C]; nlinarith [sq_nonneg K, Real.rpow_nonneg hX.le η]
  have hCmain : 64 * K ^ 2 + 32 ≤ C := by dsimp [C]; nlinarith [Real.pi_pos, Real.rpow_nonneg hX.le η]
  by_cases ht1 : |t| ≤ 1
  · have hb : 2 * N ^ (1 / 2 : ℝ) ≤ 4 * (N ^ (1 / 2 : ℝ) / (1 + |t|)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 1 + |t|)]
      nlinarith [Real.rpow_nonneg hN0.le (1 / 2 : ℝ)]
    exact (htriv.trans hb).trans (mul_le_mul hC4 (le_add_of_nonneg_left hmain) htail hC)
  have htpos : 0 < |t| := by linarith
  by_cases hsmallN : N < X
  · have hpow : N ^ η ≤ X ^ η := Real.rpow_le_rpow hN0.le hsmallN.le hη.le
    have hid : 2 * N ^ (1 / 2 : ℝ) = 2 * N ^ η * N ^ (1 / 2 - η) := by
      rw [mul_assoc, ← Real.rpow_add hN0]
      congr 1
      ring
    have hCX : 2 * X ^ η ≤ C := by dsimp [C]; nlinarith [Real.pi_pos, sq_nonneg K]
    calc
      _ ≤ 2 * N ^ (1 / 2 : ℝ) := htriv
      _ = 2 * N ^ η * N ^ (1 / 2 - η) := hid
      _ ≤ (2 * X ^ η) * N ^ (1 / 2 - η) := by gcongr
      _ ≤ C * (N ^ (1 / 2 - η) + N ^ (1 / 2 : ℝ) / (1 + |t|)) :=
        mul_le_mul hCX (le_add_of_nonneg_right htail) hmain hC
  have hlarge : X ≤ N := le_of_not_gt hsmallN
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hlarge
  have hNXq : Xq ≤ N := (le_max_right _ _).trans hlarge
  have hqquarter : (q : ℝ) ≤ N ^ (1 / 4 : ℝ) :=
    hq.trans ((hmodq x N hx hNlower).trans (hqsmall N hNXq))
  have hqN : (q : ℝ) ≤ N := hqquarter.trans (by
    calc N ^ (1 / 4 : ℝ) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1'.le (by norm_num)
         _ = _ := Real.rpow_one N)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  by_cases hlow : |t| * q ≤ Real.pi * N
  · have hb := p6_character_sum_small_frequency hN0 hNN1 hN1 htpos hqN hlow χ
    have htail' : 8 * Real.pi * N ^ (1 / 2 : ℝ) / |t| ≤
        (16 * Real.pi) * (N ^ (1 / 2 : ℝ) / (1 + |t|)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ htpos (by positivity : 0 < 1 + |t|)]
      nlinarith [mul_pos Real.pi_pos (Real.rpow_pos_of_pos hN0 (1 / 2 : ℝ))]
    exact (hb.trans htail').trans (mul_le_mul hCpi (le_add_of_nonneg_left hmain) htail hC)
  let T : ℝ := |t| / (2 * Real.pi)
  have hT : 0 < T := by dsimp [T]; positivity
  have hTle : T ≤ |t| := div_le_self (abs_nonneg t) (by nlinarith [Real.pi_gt_three])
  have hrootup : Real.sqrt T * N ^ (-1 / 2 : ℝ) ≤ N ^ (1 / 2 - ε / 4) := by
    have hsqrt : Real.sqrt T ≤ |t| ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow hT.le hTle (by norm_num)
    have hpow : N ^ (ε / 4) ≤ x ^ (ε / 4) := Real.rpow_le_rpow hN0.le hNx (by positivity)
    have hprod : Real.sqrt T * N ^ (ε / 4) ≤ N :=
      (mul_le_mul hsqrt hpow (Real.rpow_nonneg hN0.le _) (Real.rpow_nonneg (abs_nonneg t) _)).trans hsplit.le
    have hsqrt' : Real.sqrt T ≤ N ^ (1 - ε / 4) := by
      have hh := (le_div_iff₀ (Real.rpow_pos_of_pos hN0 (ε / 4))).mpr hprod
      have hid : N / N ^ (ε / 4) = N ^ (1 - ε / 4) := by
        nth_rw 1 [← Real.rpow_one N]
        rw [← Real.rpow_sub hN0]
      exact hh.trans_eq hid
    calc
      _ ≤ N ^ (1 - ε / 4) * N ^ (-1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hsqrt' (Real.rpow_nonneg hN0.le _)
      _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring
  have hqpow : (q : ℝ) ^ 2 ≤ K ^ 2 * N ^ (ε / 8) := by
    have hqK := hq.trans (hmod x N hx hNlower)
    have hh := pow_le_pow_left₀ hq0.le hqK 2
    have hid : (N ^ (ε / 16)) ^ 2 = N ^ (ε / 8) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      congr 1
      ring
    simpa only [mul_pow, hid] using hh
  have hfirst : 64 * (q : ℝ) ^ 2 * Real.sqrt T * N ^ (-1 / 2 : ℝ) ≤
      64 * K ^ 2 * N ^ (1 / 2 - ε / 8) := by
    calc
      _ = 64 * (q : ℝ) ^ 2 * (Real.sqrt T * N ^ (-1 / 2 : ℝ)) := by ring
      _ ≤ 64 * (K ^ 2 * N ^ (ε / 8)) * N ^ (1 / 2 - ε / 4) := by gcongr
      _ = _ := by
        rw [show 64 * (K ^ 2 * N ^ (ε / 8)) * N ^ (1 / 2 - ε / 4) =
          (64 * K ^ 2) * (N ^ (ε / 8) * N ^ (1 / 2 - ε / 4)) by ring,
          ← Real.rpow_add hN0]
        congr 2
        ring
  have hNquarter : 2 ≤ N ^ (1 / 4 : ℝ) := by
    have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h16]
    exact Real.rpow_le_rpow (by norm_num) hN16 (by norm_num)
  have hTq : N / 2 < T * (q : ℝ) := by
    dsimp [T]
    rw [div_mul_eq_mul_div]
    apply (lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    nlinarith [lt_of_not_ge hlow]
  have hTlower : N ^ (1 / 2 : ℝ) ≤ T := by
    apply le_of_lt
    apply (mul_lt_mul_iff_left₀ hq0).mp
    calc
      N ^ (1 / 2 : ℝ) * q ≤ N ^ (1 / 2 : ℝ) * N ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hqquarter (Real.rpow_nonneg hN0.le _)
      _ = N ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hN0]; norm_num
      _ ≤ N / 2 := by
        have hh := mul_le_mul_of_nonneg_right hNquarter (Real.rpow_nonneg hN0.le (3 / 4 : ℝ))
        rw [← Real.rpow_add hN0] at hh
        norm_num at hh
        linarith
      _ < T * q := hTq
  have hrootlo : N ^ (1 / 4 : ℝ) ≤ Real.sqrt T := by
    rw [Real.sqrt_eq_rpow]
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg hN0.le _) hTlower (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul hN0.le] at hh
    norm_num at hh ⊢
    exact hh
  have hsecond : 32 * N ^ (1 / 2 : ℝ) / Real.sqrt T ≤ 32 * N ^ (1 / 4 : ℝ) := by
    have hh := div_le_div_of_nonneg_left (Real.rpow_nonneg hN0.le (1 / 2 : ℝ))
      (Real.rpow_pos_of_pos hN0 (1 / 4 : ℝ)) hrootlo
    have hid : N ^ (1 / 2 : ℝ) / N ^ (1 / 4 : ℝ) = N ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_sub hN0]
      norm_num
    rw [hid] at hh
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 32)
  have hfirstpow : N ^ (1 / 2 - ε / 8) ≤ N ^ (1 / 2 - η) :=
    Real.rpow_le_rpow_of_exponent_le hN1'.le (by linarith)
  have hsecondpow : N ^ (1 / 4 : ℝ) ≤ N ^ (1 / 2 - η) :=
    Real.rpow_le_rpow_of_exponent_le hN1'.le (by linarith)
  have hb := p6_character_sum_second_derivative hN1'.le hNN1 hN1 htpos hqN χ
  calc
    _ ≤ 64 * (q : ℝ) ^ 2 * Real.sqrt T * N ^ (-1 / 2 : ℝ) +
        32 * N ^ (1 / 2 : ℝ) / Real.sqrt T := hb
    _ ≤ 64 * K ^ 2 * N ^ (1 / 2 - ε / 8) + 32 * N ^ (1 / 4 : ℝ) := add_le_add hfirst hsecond
    _ ≤ (64 * K ^ 2 + 32) * N ^ (1 / 2 - η) := by
      nlinarith [mul_le_mul_of_nonneg_left hfirstpow (by positivity : 0 ≤ 64 * K ^ 2)]
    _ ≤ C * (N ^ (1 / 2 - η) + N ^ (1 / 2 : ℝ) / (1 + |t|)) :=
      mul_le_mul hCmain (le_add_of_nonneg_right htail) hmain hC

private theorem p6_titchmarsh_branch :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : ℝ, 2 ≤ x → ∀ N : ℝ, x ^ ε ≤ N → N ≤ x →
    ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ L x ^ A →
    ∀ t : ℝ, |t| ≤ x → N ≤ |t| ^ (1 / 2 : ℝ) * x ^ (ε / 4) →
    ∀ r : ZMod q, ∀ u : ℝ, N ≤ u → u ≤ 2 * N →
      ‖∑ n ∈ (Ioc ⌊N⌋₊ ⌊u⌋₊).filter (fun n : ℕ => (n : ZMod q) = r),
        (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ C * N ^ (1 - 2 * η) := by
  intro ε hε
  let R : ℝ := 1 / ε
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (4 * (R + 1))
  have hJrange : R + 1 / 2 < 3 * (J : ℝ) / 4 := by linarith
  obtain ⟨σ, X₀, hσ, hX₀, hbound⟩ := Parameter219.logarithmic_bounded_order J
  refine ⟨σ / 2, by positivity, ?_⟩
  intro A hA
  obtain ⟨K, hK, hmod⟩ := p6_logarithmic_absorption hε (by norm_num : (0 : ℝ) < 1 / 8) hA
  obtain ⟨Xq, hXq, hqsmall⟩ := Parameter219.constant_mul_rpow_le_eventually K (1 / 8) (1 / 4) (by norm_num)
  obtain ⟨Xt, hXt, hfreq⟩ := Parameter219.constant_mul_rpow_le_eventually (2 * Real.pi) 1 (3 / 2) (by norm_num)
  let X : ℝ := max X₀ (max Xq Xt)
  have hX : 1 ≤ X := hX₀.trans (le_max_left _ _)
  refine ⟨16 + 2 * X ^ σ, by positivity, ?_⟩
  intro x hx N hNlower hNx q _ hq t ht hsmall r u hNu hu
  have hx0 : 0 < x := by linarith
  have hN1 : 1 < N := (Real.one_lt_rpow (by linarith : 1 < x) hε).trans_le hNlower
  have hN0 : 0 < N := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hexp : 1 - 2 * (σ / 2) = 1 - σ := by ring
  rw [hexp]
  by_cases hlarge : X ≤ N
  · have hNX₀ : X₀ ≤ N := (le_max_left _ _).trans hlarge
    have hNXq : Xq ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hlarge)
    have hNXt : Xt ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hlarge)
    have hqpow : (q : ℝ) ≤ N ^ (1 / 4 : ℝ) :=
      hq.trans ((hmod x N hx hNlower).trans (hqsmall N hNXq))
    have hqN : (q : ℝ) ≤ N := hqpow.trans (by
      calc N ^ (1 / 4 : ℝ) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
           _ = N := Real.rpow_one N)
    have hfreq0 : N ^ (3 / 2 : ℝ) ≤ |t| := p6_high_frequency_lower_bound hx0 hN0 hNlower hsmall
    have hfreq1 : 2 * Real.pi * N ≤ |t| := by
      have hh := hfreq N hNXt
      rw [Real.rpow_one] at hh
      exact hh.trans hfreq0
    let T : ℝ := |t| / (2 * Real.pi)
    have hpi : 0 < 2 * Real.pi := by positivity
    have hNT : N ≤ T := (le_div_iff₀ hpi).mpr (by nlinarith [hfreq1])
    have hT : 0 < T := hN0.trans_le hNT
    have hxN : x ≤ N ^ R := by
      have hh := Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) hNlower (le_of_lt (one_div_pos.mpr hε))
      have heq : (x ^ ε) ^ (1 / ε) = x := by
        rw [← Real.rpow_mul hx0.le, mul_one_div_cancel hε.ne', Real.rpow_one]
      rw [heq] at hh
      exact hh
    have hTupper : T ≤ N ^ R :=
      (div_le_self (abs_nonneg t) (by nlinarith [Real.pi_gt_three])).trans (ht.trans hxN)
    obtain ⟨j, hj2, hjJ, hjlo, hjhi⟩ := p6_derivative_order_from_linear_frequency hN1 hq1 hqpow hNT hTupper hJrange
    let p : ℤ := ⌊(N - (r.val : ℝ)) / q⌋ + 1
    let v : ℤ := ⌊(u - (r.val : ℝ)) / q⌋
    have hleft : N ≤ (q : ℝ) * p + r.val := by
      have hh := Int.lt_floor_add_one ((N - (r.val : ℝ)) / q)
      have hh' : (N - (r.val : ℝ)) / q < (p : ℝ) := by simpa only [p, Int.cast_add, Int.cast_one] using hh
      have := (div_lt_iff₀ hq0).mp hh'
      linarith
    have hright : (q : ℝ) * v + r.val ≤ 2 * N := by
      have hh := Int.floor_le ((u - (r.val : ℝ)) / q)
      have hh' : (v : ℝ) ≤ (u - (r.val : ℝ)) / q := hh
      have := (le_div_iff₀ hq0).mp hh'
      linarith
    have hd : (j - 2) + 2 = j := by omega
    have hb := hbound N hNX₀ q T r.val hq1 hqN hT (j - 2) (by omega)
      (by simpa only [hd] using hjlo) (by simpa only [hd] using hjhi.le) p v hleft hright
    rw [p6_norm_progression_eq_logarithmic hN0 hNu q r]
    exact hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * X ^ σ))
      (Real.rpow_nonneg hN0.le _))
  · have hNX : N ≤ X := (lt_of_not_ge hlarge).le
    have hpower : N ^ σ ≤ X ^ σ := Real.rpow_le_rpow hN0.le hNX hσ.le
    have hid : 2 * N = 2 * N ^ σ * N ^ (1 - σ) := by
      rw [mul_assoc, ← Real.rpow_add hN0]
      norm_num
    calc
      _ ≤ 2 * N := p6_progression_trivial_bound hN0 hNu hu q r
      _ = 2 * N ^ σ * N ^ (1 - σ) := hid
      _ ≤ (16 + 2 * X ^ σ) * N ^ (1 - σ) := by
        gcongr
        linarith

private theorem p6_lemma6_decomposed : Lemma6 := by
  intro ε hε
  obtain ⟨η₁, hη₁, hlarge⟩ := p6_fgm_branch ε hε
  obtain ⟨η₂, hη₂, hsmall⟩ := p6_titchmarsh_branch ε hε
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, ?_⟩
  intro A hA
  obtain ⟨C₁, hC₁, hlarge⟩ := hlarge A hA
  obtain ⟨C₂, hC₂, hsmall⟩ := hsmall A hA
  obtain ⟨K, hK, hmod⟩ := p6_logarithmic_absorption hε hη₂ hA
  refine ⟨C₁ + C₂ * K, ?_⟩
  intro x hx N N1 hNlower hNx hNN1 hN1 q _ hq χ t ht
  have hxone : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hNone : 1 ≤ N := (Real.one_le_rpow hxone hε.le).trans hNlower
  have hN0 : 0 < N := by linarith
  have hfirst : N ^ (1 / 2 - η₁) ≤ N ^ (1 / 2 - min η₁ η₂) :=
    Real.rpow_le_rpow_of_exponent_le hNone (by linarith [min_le_left η₁ η₂])
  have hsecond : N ^ (1 / 2 - η₂) ≤ N ^ (1 / 2 - min η₁ η₂) :=
    Real.rpow_le_rpow_of_exponent_le hNone (by linarith [min_le_right η₁ η₂])
  have htail : 0 ≤ N ^ (1 / 2 : ℝ) / (1 + |t|) := by positivity
  by_cases hsplit : |t| ^ (1 / 2 : ℝ) * x ^ (ε / 4) < N
  · have hh := hlarge x hx N N1 hNlower hNx hNN1 hN1 q hq χ t ht hsplit
    refine hh.trans ?_
    calc
      _ ≤ C₁ * (N ^ (1 / 2 - min η₁ η₂) + N ^ (1 / 2 : ℝ) / (1 + |t|)) :=
        mul_le_mul_of_nonneg_left (add_le_add hfirst le_rfl) hC₁
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hC₂ hK))
        (add_nonneg (Real.rpow_nonneg hN0.le _) htail)
  · have hprog := fun r => p6_weighted_progression hN0 hNN1 hN1 hC₂ r
      (hsmall x hx N hNlower hNx q hq t ht (le_of_not_gt hsplit) r)
    have hh := p6_character_of_progressions χ (Ioc ⌊N⌋₊ ⌊N1⌋₊)
      (fun n => (n : ℂ) ^ (-(half t)))
      (mul_nonneg hC₂ (Real.rpow_nonneg hN0.le _)) hprog
    have hqbound : (q : ℝ) ≤ K * N ^ η₂ := hq.trans (hmod x N hx hNlower)
    have hid : (K * N ^ η₂) * (C₂ * N ^ (1 / 2 - 2 * η₂)) =
        C₂ * K * N ^ (1 / 2 - η₂) := by
      rw [show (K * N ^ η₂) * (C₂ * N ^ (1 / 2 - 2 * η₂)) =
        C₂ * K * (N ^ η₂ * N ^ (1 / 2 - 2 * η₂)) by ring,
        ← Real.rpow_add hN0]
      congr 2
      ring
    calc
      _ ≤ (q : ℝ) * (C₂ * N ^ (1 / 2 - 2 * η₂)) := hh
      _ ≤ (K * N ^ η₂) * (C₂ * N ^ (1 / 2 - 2 * η₂)) :=
        mul_le_mul_of_nonneg_right hqbound (mul_nonneg hC₂ (Real.rpow_nonneg hN0.le _))
      _ = C₂ * K * N ^ (1 / 2 - η₂) := hid
      _ ≤ C₂ * K * N ^ (1 / 2 - min η₁ η₂) :=
        mul_le_mul_of_nonneg_left hsecond (mul_nonneg hC₂ hK)
      _ ≤ (C₁ + C₂ * K) * (N ^ (1 / 2 - min η₁ η₂) + N ^ (1 / 2 : ℝ) / (1 + |t|)) :=
        mul_le_mul (le_add_of_nonneg_left hC₁) (le_add_of_nonneg_right htail)
          (Real.rpow_nonneg hN0.le _) (add_nonneg hC₁ (mul_nonneg hC₂ hK))

end P6Helpers

/-- CITED. Lemma 6, Fujii, Gallagher, Montgomery [6] and Titchmarsh [30]. -/
theorem lemma6 : Lemma6 := p6_lemma6_decomposed

/-- **Lemma 7**, p. 22: `Σ_χ ∫_{-T}^{T} abs L(1/2+it,χ)⁴ dt ≪ qT𝓛^B` for `q ≤ x`, `T ≤ x`. -/
def Lemma7 : Prop :=
  ∃ B C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ x → ∀ T : ℝ, 0 ≤ T → T ≤ x →
    ∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T, ‖DirichletCharacter.LFunction χ (half t)‖ ^ 4 ≤
      C * q * T * L x ^ B

/-- CITED. Lemma 7, Ramachandra [26]. -/
theorem lemma7 : Lemma7 := by
  obtain ⟨B, C, _hB, _hC, h7⟩ := LeanLab.BHP1997.DecompC165a.all_character_fourth_moment
  refine ⟨B, C, ?_⟩
  intro x hx q _ hqx T hT0 hTx
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h := h7 x T q hx hT0 hTx hq hqx
  simpa only [L, half, LeanLab.BHP1997.Thm4.half] using h

/-- **Lemma 8**, p. 22: `L(σ+it,χ) ≪ (q(abs t + 1))^{1+ε-σ} + 1/abs (σ+it-1)`. No range of `σ` is
printed; the bound fails for fixed `σ > 1 + ε` as `abs t → ∞`, where `abs L ≥ ζ(2σ)/ζ(σ)`. It is
used for `1/2 ≤ σ ≤ 1 + 𝓛⁻¹`; we state it for `1/2 ≤ σ ≤ 1`. -/
def Lemma8 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ t : ℝ),
    1 / 2 ≤ σ → σ ≤ 1 → (σ : ℂ) + t * Complex.I ≠ 1 →
    ‖DirichletCharacter.LFunction χ (σ + t * Complex.I)‖ ≤
      C * (((q : ℝ) * (|t| + 1)) ^ (1 + ε - σ) + 1 / ‖(σ : ℂ) + t * Complex.I - 1‖)

/-- CITED. Lemma 8, Rademacher [28]. -/
theorem lemma8 : Lemma8 := by
  intro ε hε
  obtain ⟨C, _hC, hconv⟩ := LeanLab.BHP1997.Decomp530a.convexity_from_edges ε hε
  refine ⟨C, ?_⟩
  intro q _ χ σ t hσ0 hσ1 hne
  have hq : (1 : ℕ) ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h := hconv q hq χ σ t (by linarith) hσ1 hne
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hbase : (1 : ℝ) ≤ (q : ℝ) * (|t| + 1) := by
    have ht : (0 : ℝ) ≤ |t| := abs_nonneg t
    nlinarith
  have hexp : (1 - σ) / 2 + ε ≤ 1 + ε - σ := by linarith
  have hr : ((q : ℝ) * (|t| + 1)) ^ ((1 - σ) / 2 + ε) ≤
      ((q : ℝ) * (|t| + 1)) ^ (1 + ε - σ) :=
    Real.rpow_le_rpow_of_exponent_le hbase hexp
  calc ‖DirichletCharacter.LFunction χ (σ + t * Complex.I)‖
      = ‖χ.LFunction ((σ : ℂ) + t * Complex.I)‖ := rfl
    _ ≤ C * (((q : ℝ) * (|t| + 1)) ^ ((1 - σ) / 2 + ε) +
          1 / ‖(σ : ℂ) + t * Complex.I - 1‖) := h
    _ ≤ C * (((q : ℝ) * (|t| + 1)) ^ (1 + ε - σ) +
          1 / ‖(σ : ℂ) + t * Complex.I - 1‖) := by gcongr

/-- **Lemma 9**, p. 22: for `N(s,χ) = Σ_{n ≤ N} χ(n) n^{-s}`, `2 ≤ T ≤ x`, `q ≤ x`, `N ≤ x`,
`‖N‖₄⁴ ≪ qT𝓛^B + 𝓛⁴ abs 𝒮 (q²/T² + N²/T⁴) + N² Σ_{(t,χ) ∈ 𝒮} δ_χ (1 + abs t)⁻⁴`. -/
def Lemma9 : Prop :=
  ∃ B K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ N : ℕ, (N : ℝ) ≤ x → ∀ c : Cfg, c.WellSpaced → 1 ≤ c.q →
    (c.q : ℝ) ≤ x → 2 ≤ c.T → c.T ≤ x →
    pnorm ⟨fun _ => 1, Finset.Icc 1 N⟩ c 4 ^ 4 ≤
      K * (c.q * c.T * L x ^ B + L x ^ 4 * c.S.card * (c.q ^ 2 / c.T ^ 2 + (N : ℝ) ^ 2 / c.T ^ 4) +
        (N : ℝ) ^ 2 * ∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4)

private theorem pnorm4_eq_sum_bhpz9 (N : ℕ) (c : Cfg) :
    pnorm (⟨fun _ => (1 : ℂ), Finset.Icc 1 N⟩ : DP) c 4 ^ 4 =
      ∑ e ∈ c.S, ‖LeanLab.BHP1997.MeanValue132.partialSum (N : ℝ) e.2 e.1‖ ^ 4 := by
  unfold pnorm
  set S4 : ℝ := ∑ e ∈ c.S,
    ‖(⟨fun _ => (1 : ℂ), Finset.Icc 1 N⟩ : DP).eval e.2 (half e.1)‖ ^ (4 : ℝ) with hS4
  have hS4nonneg : 0 ≤ S4 := by
    rw [hS4]
    apply Finset.sum_nonneg
    intro e he
    exact Real.rpow_nonneg (norm_nonneg _) 4
  calc
    (S4 ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (S4 ^ (1 / 4 : ℝ)) ^ (4 : ℝ) := by
      rw [Real.rpow_ofNat]
    _ = S4 ^ ((1 / 4 : ℝ) * 4) := by rw [← Real.rpow_mul hS4nonneg]
    _ = ∑ e ∈ c.S, ‖LeanLab.BHP1997.MeanValue132.partialSum (N : ℝ) e.2 e.1‖ ^ 4 := by
      rw [show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one, hS4]
      apply Finset.sum_congr rfl
      intro e he
      rw [Real.rpow_ofNat]
      have hhalf : LeanLab.BHP1997.Thm4.half e.1 = half e.1 := by
        unfold half LeanLab.BHP1997.Thm4.half
        rfl
      unfold DP.eval LeanLab.BHP1997.MeanValue132.partialSum
      have hsum : (∑ n ∈ Finset.Icc 1 N,
          (fun _ : ℕ => (1 : ℂ)) n * e.2 (n : ZMod c.q) * (n : ℂ) ^ (-(half e.1))) =
          ∑ n ∈ Finset.Icc 1 ⌊(N : ℝ)⌋₊,
            e.2 (n : ZMod c.q) / (n : ℂ) ^ LeanLab.BHP1997.Thm4.half e.1 := by
        rw [Nat.floor_natCast]
        apply Finset.sum_congr rfl
        intro n hn
        simp only [Pi.one_apply, one_mul]
        rw [← hhalf, Complex.cpow_neg, div_eq_mul_inv]
      rw [hsum]

private theorem card_wellSpaced_le_bhpz9 (c : Cfg) (hT : 0 ≤ c.T) (hq : 1 ≤ c.q)
    (h : c.WellSpaced) : (c.S.card : ℝ) ≤ (c.q : ℝ) * (2 * c.T + 1) := by
  letI : NeZero c.q := ⟨by omega⟩
  let encode : (ℝ × DirichletCharacter ℂ c.q) → (DirichletCharacter ℂ c.q × ℕ) :=
    fun e => (e.2, ⌊e.1 + c.T⌋₊)
  have hinj : Set.InjOn encode c.S := by
    intro e he f hf heq
    have hχ : e.2 = f.2 := congrArg Prod.fst heq
    have hfloor : ⌊e.1 + c.T⌋₊ = ⌊f.1 + c.T⌋₊ := congrArg Prod.snd heq
    have heT := (abs_le.mp (h e he).1)
    have hfT := (abs_le.mp (h f hf).1)
    have helo : (⌊e.1 + c.T⌋₊ : ℝ) ≤ e.1 + c.T := Nat.floor_le (by linarith)
    have hflo : (⌊f.1 + c.T⌋₊ : ℝ) ≤ f.1 + c.T := Nat.floor_le (by linarith)
    have hehi := Nat.lt_floor_add_one (e.1 + c.T)
    have hfhi := Nat.lt_floor_add_one (f.1 + c.T)
    by_contra hne
    have hsep := (h e he).2 f hf hχ hne
    rw [hfloor] at helo hehi
    have hclose : |e.1 - f.1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hsub : c.S.image encode ⊆
      (Finset.univ : Finset (DirichletCharacter ℂ c.q)) ×ˢ Finset.range (⌊2 * c.T⌋₊ + 1) := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    have hbound : ⌊f.1 + c.T⌋₊ ≤ ⌊2 * c.T⌋₊ :=
      Nat.floor_mono (by have := (abs_le.mp (h f hf).1).2; linarith)
    exact Nat.lt_succ_of_le hbound
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ, Finset.card_range] at hcard
  have hchars : Fintype.card (DirichletCharacter ℂ c.q) = Nat.totient c.q := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ c.q
  rw [hchars] at hcard
  have hcardR : (c.S.card : ℝ) ≤ (Nat.totient c.q : ℝ) * (⌊2 * c.T⌋₊ + 1) := by
    exact_mod_cast hcard
  have hphi : (Nat.totient c.q : ℝ) ≤ (c.q : ℝ) := by exact_mod_cast Nat.totient_le c.q
  have hfloor : (⌊2 * c.T⌋₊ : ℝ) ≤ 2 * c.T := Nat.floor_le (by positivity)
  refine hcardR.trans ?_
  exact mul_le_mul hphi (by linarith) (by positivity) (by positivity)

/-- CITED. Lemma 9, Titchmarsh [30], Theorem 3.19, with Lemma 7. -/
theorem lemma9 : Lemma9 := by
  obtain ⟨B, C, hB, hC, hbound⟩ := LeanLab.BHP1997.Decomp132b.lemma9
  let K : ℝ := max C (3 / (Real.log 2) ^ B)
  refine ⟨B, K, ?_⟩
  intro x hx N hNx c hW hq hqx hT hTx
  have hx0 : 0 < x := by linarith
  have hLpos : 0 < L x := by unfold L; exact Real.log_pos (by linarith)
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2B : 0 < (Real.log 2) ^ B := Real.rpow_pos_of_pos hlog2pos B
  have hKpos : 0 < K := lt_of_lt_of_le hC (le_max_left C _)
  have hqR : (0 : ℝ) < (c.q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℕ) < 1) hq)
  have hTR : (0 : ℝ) < c.T := by linarith
  have hmain_nonneg : 0 ≤ L x ^ 4 * (c.S.card : ℝ) *
      ((c.q : ℝ) ^ 2 / c.T ^ 2 + (N : ℝ) ^ 2 / c.T ^ 4) +
      (N : ℝ) ^ 2 * ∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4 := by
    apply add_nonneg
    · apply mul_nonneg
      · exact mul_nonneg (pow_nonneg hLpos.le 4) (Nat.cast_nonneg _)
      · positivity
    · apply mul_nonneg (sq_nonneg _)
      apply Finset.sum_nonneg
      intro e he
      unfold delta
      split_ifs <;> positivity
  have htotal_nonneg : 0 ≤ (c.q : ℝ) * c.T * L x ^ B +
      L x ^ 4 * (c.S.card : ℝ) *
        ((c.q : ℝ) ^ 2 / c.T ^ 2 + (N : ℝ) ^ 2 / c.T ^ 4) +
      (N : ℝ) ^ 2 * ∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4 := by
    exact add_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg hqR.le hTR.le) (Real.rpow_nonneg hLpos.le B))
        (mul_nonneg (mul_nonneg (pow_nonneg hLpos.le 4) (Nat.cast_nonneg _)) (by positivity)))
      (mul_nonneg (sq_nonneg _) (by
        apply Finset.sum_nonneg
        intro e he
        unfold delta
        split_ifs <;> positivity))
  by_cases hN2 : (2 : ℝ) ≤ (N : ℝ)
  · have hWbhp : LeanLab.BHP1997.Thm4.WellSpaced c.S := by
      intro p hp p' hp' hne heq
      exact (hW p hp).2 p' hp' heq hne
    have htbd : ∀ p ∈ c.S, |p.1| ≤ c.T := fun p hp => (hW p hp).1
    have h9 := hbound x (N : ℝ) c.T c.q c.S hx hN2 hNx hT hTx hq hqx hWbhp htbd
    rw [← pnorm4_eq_sum_bhpz9 N c] at h9
    have hsumdelta : (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) =
        ∑ e ∈ c.S, (if e.2 = 1 then 1 / (1 + |e.1|) ^ 4 else 0) := by
      apply Finset.sum_congr rfl
      intro e he
      unfold delta
      by_cases hχ : e.2 = 1 <;> simp [hχ]
    have hrem_eq : LeanLab.BHP1997.MeanValue132.remainder x (N : ℝ) c.T c.S =
        L x ^ 4 * (c.S.card : ℝ) *
          ((c.q : ℝ) ^ 2 / c.T ^ 2 + (N : ℝ) ^ 2 / c.T ^ 4) +
          (N : ℝ) ^ 2 * ∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4 := by
      unfold LeanLab.BHP1997.MeanValue132.remainder L
      rw [hsumdelta]
    rw [hrem_eq, ← add_assoc] at h9
    have hKle : C ≤ K := le_max_left C _
    exact h9.trans (mul_le_mul_of_nonneg_right hKle htotal_nonneg)
  · have hNlt2 : (N : ℝ) < 2 := lt_of_not_ge hN2
    have hNcases : N = 0 ∨ N = 1 := by
      have : N < 2 := by exact_mod_cast hNlt2
      omega
    have hcardR : (c.S.card : ℝ) ≤ (c.q : ℝ) * (2 * c.T + 1) :=
      card_wellSpaced_le_bhpz9 c hTR.le hq hW
    have hlogx_ge : Real.log 2 ≤ L x := by
      unfold L
      exact Real.log_le_log (by norm_num) (by linarith)
    have hLB : (Real.log 2) ^ B ≤ L x ^ B :=
      Real.rpow_le_rpow hlog2pos.le hlogx_ge hB
    have hmain_lower : (Real.log 2) ^ B * ((c.q : ℝ) * c.T) ≤ (c.q : ℝ) * c.T * L x ^ B := by
      have hqT : 0 ≤ (c.q : ℝ) * c.T := mul_nonneg hqR.le hTR.le
      have := mul_le_mul_of_nonneg_left hLB hqT
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    have hcard_bound : (c.S.card : ℝ) ≤
        K * ((c.q : ℝ) * c.T * L x ^ B +
          L x ^ 4 * (c.S.card : ℝ) *
            ((c.q : ℝ) ^ 2 / c.T ^ 2 + (N : ℝ) ^ 2 / c.T ^ 4) +
          (N : ℝ) ^ 2 * ∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) := by
      have h1 : (c.S.card : ℝ) ≤ 3 * ((c.q : ℝ) * c.T) := by
        have h2 : (c.q : ℝ) * (2 * c.T + 1) ≤ 3 * ((c.q : ℝ) * c.T) := by
          have := mul_le_mul_of_nonneg_left (show 2 * c.T + 1 ≤ 3 * c.T by linarith) hqR.le
          linarith
        exact hcardR.trans h2
      have h2 : 3 * ((c.q : ℝ) * c.T) ≤
          (3 / (Real.log 2) ^ B) * ((c.q : ℝ) * c.T * L x ^ B) := by
        have : 3 * ((c.q : ℝ) * c.T) =
            (3 / (Real.log 2) ^ B) * ((Real.log 2) ^ B * ((c.q : ℝ) * c.T)) := by
          field_simp [ne_of_gt hlog2B]
        rw [this]
        exact mul_le_mul_of_nonneg_left hmain_lower (by positivity)
      have h3 : (3 / (Real.log 2) ^ B) ≤ K := le_max_right C _
      calc (c.S.card : ℝ) ≤ 3 * ((c.q : ℝ) * c.T) := h1
        _ ≤ (3 / (Real.log 2) ^ B) * ((c.q : ℝ) * c.T * L x ^ B) := h2
        _ ≤ K * ((c.q : ℝ) * c.T * L x ^ B) := by
            exact mul_le_mul_of_nonneg_right h3 (mul_nonneg (mul_nonneg hqR.le hTR.le) (Real.rpow_nonneg hLpos.le B))
        _ ≤ K * ((c.q : ℝ) * c.T * L x ^ B +
            L x ^ 4 * (c.S.card : ℝ) *
              ((c.q : ℝ) ^ 2 / c.T ^ 2 + (N : ℝ) ^ 2 / c.T ^ 4) +
            (N : ℝ) ^ 2 * ∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) := by
            apply mul_le_mul_of_nonneg_left _ hKpos.le
            linarith
    rcases hNcases with rfl | rfl
    · have hzero : pnorm (⟨fun _ => (1 : ℂ), Finset.Icc 1 0⟩ : DP) c 4 ^ 4 = 0 := by
        simp [pnorm, DP.eval]
      rw [hzero]
      exact mul_nonneg hKpos.le htotal_nonneg
    · have hle_card : pnorm (⟨fun _ => (1 : ℂ), Finset.Icc 1 1⟩ : DP) c 4 ^ 4 ≤ (c.S.card : ℝ) := by
        rw [pnorm4_eq_sum_bhpz9 1 c]
        calc ∑ e ∈ c.S, ‖LeanLab.BHP1997.MeanValue132.partialSum ((1 : ℕ) : ℝ) e.2 e.1‖ ^ 4
            ≤ ∑ _e ∈ c.S, (1 : ℝ) := by
              apply Finset.sum_le_sum
              intro e he
              have hps : LeanLab.BHP1997.MeanValue132.partialSum ((1 : ℕ) : ℝ) e.2 e.1 =
                  e.2 (1 : ZMod c.q) := by
                unfold LeanLab.BHP1997.MeanValue132.partialSum
                rw [Nat.floor_natCast]
                simp [Complex.one_cpow]
              rw [hps]
              have hnorm : ‖e.2 (1 : ZMod c.q)‖ ≤ 1 := e.2.norm_le_one _
              calc ‖e.2 (1 : ZMod c.q)‖ ^ 4 ≤ 1 ^ 4 :=
                    pow_le_pow_left₀ (norm_nonneg _) hnorm 4
                _ = 1 := by norm_num
          _ = (c.S.card : ℝ) := by simp
      exact hle_card.trans hcard_bound


/-- `T₀ = exp(𝓛^{1/3})`, p. 23. -/
noncomputable def T0 (x : ℝ) : ℝ := Real.exp (L x ^ (1 / 3 : ℝ))

/-- `T₁ = x^{0.45 - 2ε/3}`, p. 23. -/
noncomputable def T1 (ε x : ℝ) : ℝ := x ^ (0.45 - 2 * ε / 3)

/-- **Lemma 10**, p. 23. `LMN = x`, `M, N` with (3.1), `L(s,χ) = Σ_{l ≍ L} χ(l) l^{-s}`,
`q ≤ 𝓛^A`, `abs t ∈ [T/2, T]` for `(t, χ₀) ∈ 𝒮`, `T₀ ≤ T ≤ T₁` (3.37), and (3.38) or (3.39);
then (3.9). -/
def Lemma10 : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
  ∀ (A0 B c1 c2 : ℝ) (M N : ℝ → DP) (Ml Nl Ll : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    FamOK (fun x => [M x, N x]) [Ml, Nl] B c1 c2 →
    (∀ x, Ml x * Nl x * Ll x = x) →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0 ∧ T0 x ≤ c.T ∧ c.T ≤ T1 ε x ∧
      ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1| ∧ |e.1| ≤ c.T) →
    (∀ x, max (Ml x) (x ^ (0.45 : ℝ)) * max (Nl x) (x ^ (0.225 : ℝ)) ≤ x ^ (0.775 + ε / 8) ∨
      max (Ml x) (Nl x) ≤ x ^ (0.46 + ε / 8)) →
    Concl39 (fun x => [M x, N x, (⟨fun _ => 1, Finset.Ioo ⌊c1 * Ll x⌋₊ ⌈c2 * Ll x⌉₊⟩ : DP)]) 𝒮

/-- CITED. Lemma 10 as printed. FALSE as encoded, refuted by `lemma10_false`: never use this
declaration. The repaired form is `Lemma10Repaired` in DecompJ381. Nothing imports this theorem. -/
theorem lemma10 : Lemma10 := by sorry

/-! ### Section 4, sieving the interval `I`, pages 24-42 -/

/-- `y₁ = x exp(-3 log^{1/3} x)`, p. 24. -/
noncomputable def y1 (x : ℝ) : ℝ := x * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ))

/-- Repaired (4.2), U-1617. Plain math twin: for all `A > 0`, all `χ mod q`, `q ≤ 𝓛^A` and all
`y` with `2 ≤ y ≤ y₁`, `Σ_{x-y<k≤x} c_k χ(k) = (y/y₁) Σ_{k ∈ I₁} c_k χ(k) + O(y𝓛^{-A} + x^{0.55+11ε/12})`,
`I₁ = (x - y₁, x]`. Source: P0069 p. 25, display (4.5), used at `y` and at `y₁`, the form that also
gives the windows of (1.7), p. 3. The old form compared the sum over `I`, width `2Y`, with `Y/y₁`
times the sum over `I₁`; it is `Holds42Old` in Audit1617, refuted there by `lemma11Old_false`. The
case `y = 2Y` is the sum over `I` with the factor `2Y/y₁`, see `holds42_interval`. Vacuity instance
`holds42_zero_instance`. -/
def Holds42 (ε : ℝ) (c : ℝ → ℕ → ℂ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ L x ^ A →
    ∀ χ : DirichletCharacter ℂ q, ∀ y : ℝ, 2 ≤ y → y ≤ y1 x →
      ‖∑ k ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊, c x k * χ (k : ZMod q) -
        ((y / y1 x : ℝ) : ℂ) * ∑ k ∈ Finset.Ioc ⌊x - y1 x⌋₊ ⌊x⌋₊, c x k * χ (k : ZMod q)‖ ≤
      C * (y / L x ^ A + x ^ (0.55 + 11 * ε / 12))

/-- **Lemma 11**, p. 24, repaired by U-1617. If `F(s,χ) = Σ_{k ~ x} c_k χ(k) k^{-s}` satisfies (3.1)
and (4.1), `∫_{T₀}^{T₁} abs F(1/2 ± it,χ) dt ≪ x^{1/2}𝓛^{-A}`, then (4.5) in the form `Holds42`.
We read `k ~ x` as `x/2 < k ≤ 2x`. Both signs of `t` are required: the Perron proof on p. 25 runs
over `T₀ ≤ abs(Im s) ≤ T₁`, and for complex `c` the sign `-t` is not `+t` at the conjugate character.
Vacuity instance: `plateau_mean` in Audit1617, a family of positive density. -/
def Lemma11 : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 → ∀ (B : ℝ) (c : ℝ → ℕ → ℂ),
    (∀ x k, ‖c x k‖ ≤ tau k ^ B) →
    (∀ A : ℝ, 0 < A → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ L x ^ A →
      ∀ χ : DirichletCharacter ℂ q,
        (∫ t in (T0 x)..(T1 ε x),
          ‖(⟨c x, Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊⟩ : DP).eval χ (half t)‖ ≤
          C * x ^ (1 / 2 : ℝ) / L x ^ A) ∧
        (∫ t in (T0 x)..(T1 ε x),
          ‖(⟨c x, Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊⟩ : DP).eval χ (half (-t))‖ ≤
          C * x ^ (1 / 2 : ℝ) / L x ^ A)) →
    Holds42 ε c

set_option maxHeartbeats 2000000 in
private theorem prove_lemma11_k7q2 : Lemma11 := by
  refine ⟨1 / 8, by norm_num, ?_⟩
  intro ε hε hε8 B c hc hmean
  intro A hA
  have hc_raw : ∀ x k, ‖c x k‖ ≤ ((fun n : ℕ => (ArithmeticFunction.sigma 0 n : ℝ))) k ^ B := by
    simpa only [tau] using hc
  obtain ⟨Cpre, Xpre, hCpre, hpre⟩ := perron_prefix_error_k7q2 B ε hε hε8 c hc_raw
  obtain ⟨Clow, Xlow, hlow⟩ := low_height_window_bound_k7q2 c B hc_raw A hA
  obtain ⟨Cmean, Xmean, hmeanA⟩ := hmean A hA
  obtain ⟨Xev, hXev⟩ := Filter.eventually_atTop.mp
    (eventually_low_height_le_power_k7q2 (α := 0.45 - 2 * ε / 3) (by linarith))
  let CL : ℝ := |Clow|
  let CM : ℝ := |Cmean|
  have hCL : 0 ≤ CL := abs_nonneg Clow
  have hCM : 0 ≤ CM := abs_nonneg Cmean
  let C : ℝ := 2 * CL + 8 * CM + 4 * Cpre
  have hC : 0 ≤ C := by dsimp [C]; linarith [hCL, hCM, hCpre]
  refine ⟨C, max (max (max Xpre Xlow) (max Xmean Xev)) 3, ?_⟩
  intro x hx q hq hqx χ y hy2 hyy1
  haveI : NeZero q := hq
  have hCtop : max (max (max Xpre Xlow) (max Xmean Xev)) 3 ≤ x := hx
  have hCmid : max (max Xpre Xlow) (max Xmean Xev) ≤ x := (le_max_left _ _).trans hCtop
  have hCleft : max Xpre Xlow ≤ x := (le_max_left _ _).trans hCmid
  have hCright : max Xmean Xev ≤ x := (le_max_right _ _).trans hCmid
  have hxpre : Xpre ≤ x := (le_max_left _ _).trans hCleft
  have hxlow : Xlow ≤ x := (le_max_right _ _).trans hCleft
  have hxmean : Xmean ≤ x := (le_max_left _ _).trans hCright
  have hxev : Xev ≤ x := (le_max_right _ _).trans hCright
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hCtop
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hLpowpos : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hLpos A
  let T0x : ℝ := Real.exp ((Real.log x) ^ (1 / 3 : ℝ))
  let T1x : ℝ := x ^ (0.45 - 2 * ε / 3)
  let y1x : ℝ := y1 x
  let r : ℂ := ((y / y1x : ℝ) : ℂ)
  let S : Finset ℕ := Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊
  let F : ℝ → ℂ := fun t => ∑ n ∈ S, c x n * χ (n : ZMod q) * (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))
  let N : ℂ := 1 / (2 * Real.pi)
  let D : ℝ → ℂ := fun u => ∑ k ∈ S, c x k * χ (k : ZMod q) * (if (k : ℝ) ≤ u then (1 : ℂ) else 0)
  let I : ℝ → ℂ := fun u => N * (∫ t in (-T1x)..T1x, F t * (u : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))
  let Q : ℂ := N * (∫ t in (-T0x)..T0x, F t * (x : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1))
  let J : ℝ → ℝ → ℂ := fun T w => N * (∫ t in (-T)..T,
      F t * (((x : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) - ((x - w : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))
  have hypos : 0 < y := by linarith
  have hy1pos : 0 < y1x := by
    dsimp [y1x, y1]
    exact mul_pos hx0 (Real.exp_pos _)
  have hy1eq : y1x = LeanLab.BHP1997.Decomp312c.referenceWidth x := by
    dsimp [y1x, y1, LeanLab.BHP1997.Decomp312c.referenceWidth]
  have hy1half : y1x ≤ x / 2 := by
    rw [hy1eq]
    exact (LeanLab.BHP1997.Decomp312c.referenceWidth_lt_half_x hx3).le
  have hyhalf : y ≤ x / 2 := hyy1.trans hy1half
  have hxmypos : 0 < x - y := by linarith
  have hxmy1pos : 0 < x - y1x := by linarith
  have hT0pos : 0 < T0x := Real.exp_pos _
  have hT1pos : 0 < T1x := Real.rpow_pos_of_pos hx0 _
  have hTle : T0x ≤ T1x := hXev x hxev
  have hFcont : Continuous F := by
    simpa only [F, S] using eval_continuous_k7q2 c x (by linarith : 2 ≤ x) χ
  have hconv : ∀ w : ℝ, 0 ≤ w → w ≤ x / 2 →
      (∑ k ∈ Finset.Ioc ⌊x - w⌋₊ ⌊x⌋₊, c x k * χ (k : ZMod q)) = D x - D (x - w) := by
    intro w hw0 hw2
    have h := sum_range_convert_complex_k7q2 (x := x) (y := w) hx3 hw0 hw2
      (fun k => c x k * χ (k : ZMod q))
    dsimp [D, S]
    rw [h]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
  let p : ℝ := 0.55 + 11 * ε / 12
  have hpre_u : ∀ u : ℝ, x / 2 ≤ u → u ≤ x → ‖D u - I u‖ ≤ Cpre * x ^ p := by
    intro u hu0 hu1
    exact hpre x hxpre q χ u hu0 hu1
  have he0 : ‖D x - I x‖ ≤ Cpre * x ^ p := hpre_u x (by linarith) le_rfl
  have he1 : ‖D (x - y) - I (x - y)‖ ≤ Cpre * x ^ p :=
    hpre_u (x - y) (by linarith) (by linarith)
  have he2 : ‖D (x - y1x) - I (x - y1x)‖ ≤ Cpre * x ^ p :=
    hpre_u (x - y1x) (by linarith) (by linarith)
  have hxppos : 0 ≤ x ^ p := Real.rpow_nonneg hx0.le _
  have hrnorm : ‖r‖ = y / y1x := by
    dsimp [r]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hypos.le hy1pos.le)]
  have hrle : ‖r‖ ≤ 1 := by
    rw [hrnorm]
    exact (div_le_one hy1pos).mpr hyy1
  have hr_mul : r * (y1x : ℂ) = (y : ℂ) := by
    dsimp [r]
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp [hy1pos.ne']
  let E0 : ℂ := D x - I x
  let E1 : ℂ := D (x - y) - I (x - y)
  let E2 : ℂ := D (x - y1x) - I (x - y1x)
  have hE0 : ‖E0‖ ≤ Cpre * x ^ p := he0
  have hE1 : ‖E1‖ ≤ Cpre * x ^ p := he1
  have hE2 : ‖E2‖ ≤ Cpre * x ^ p := he2
  have hErr : ‖(E0 - E1) - r * (E0 - E2)‖ ≤ 4 * Cpre * x ^ p := by
    have h01 : ‖E0 - E1‖ ≤ 2 * Cpre * x ^ p := by
      calc ‖E0 - E1‖ ≤ ‖E0‖ + ‖E1‖ := norm_sub_le _ _
        _ ≤ Cpre * x ^ p + Cpre * x ^ p := add_le_add hE0 hE1
        _ = 2 * Cpre * x ^ p := by ring
    have h02 : ‖E0 - E2‖ ≤ 2 * Cpre * x ^ p := by
      calc ‖E0 - E2‖ ≤ ‖E0‖ + ‖E2‖ := norm_sub_le _ _
        _ ≤ Cpre * x ^ p + Cpre * x ^ p := add_le_add hE0 hE2
        _ = 2 * Cpre * x ^ p := by ring
    calc ‖(E0 - E1) - r * (E0 - E2)‖
        ≤ ‖E0 - E1‖ + ‖r * (E0 - E2)‖ := norm_sub_le _ _
      _ = ‖E0 - E1‖ + ‖r‖ * ‖E0 - E2‖ := by rw [norm_mul]
      _ ≤ 2 * Cpre * x ^ p + 1 * (2 * Cpre * x ^ p) := by
          apply add_le_add h01
          exact mul_le_mul hrle h02 (norm_nonneg _) zero_le_one
      _ = 4 * Cpre * x ^ p := by ring
  have hMV := hmeanA x hxmean q hqx χ
  obtain ⟨hMVplus0, hMVminus0⟩ := hMV
  let M : ℝ := CM * x ^ (1 / 2 : ℝ) / Real.log x ^ A
  have hfac : 0 ≤ x ^ (1 / 2 : ℝ) / Real.log x ^ A :=
    div_nonneg (Real.rpow_nonneg hx0.le _) hLpowpos.le
  have hplus : (∫ t in T0x..T1x, ‖F t‖) ≤ M := by
    have h1 : (∫ t in T0x..T1x, ‖F t‖) ≤ Cmean * x ^ (1 / 2 : ℝ) / Real.log x ^ A := by
      simpa only [F, S, T0x, T1x, T0, T1, L, DP.eval, half] using hMVplus0
    have h2 : Cmean * x ^ (1 / 2 : ℝ) / Real.log x ^ A ≤ CM * x ^ (1 / 2 : ℝ) / Real.log x ^ A :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self Cmean) (Real.rpow_nonneg hx0.le _))
        hLpowpos.le
    exact h1.trans h2
  have hminus : (∫ t in T0x..T1x, ‖F (-t)‖) ≤ M := by
    have h1 : (∫ t in T0x..T1x, ‖F (-t)‖) ≤ Cmean * x ^ (1 / 2 : ℝ) / Real.log x ^ A := by
      simpa only [F, S, T0x, T1x, T0, T1, L, DP.eval, half] using hMVminus0
    have h2 : Cmean * x ^ (1 / 2 : ℝ) / Real.log x ^ A ≤ CM * x ^ (1 / 2 : ℝ) / Real.log x ^ A :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self Cmean) (Real.rpow_nonneg hx0.le _))
        hLpowpos.le
    exact h1.trans h2
  have hrat : (x / 2) ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) ≤ 2 := by
    have hx2pos : 0 < x / 2 := by linarith
    have hsqrt : (x / 2) ^ (-(1 / 2 : ℝ)) * (x / 2) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hx2pos]
      norm_num
    have hxhalf : x ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) * (x / 2) ^ (1 / 2 : ℝ) := by
      conv_lhs => rw [show x = 2 * (x / 2) by ring]
      rw [Real.mul_rpow (by norm_num) hx2pos.le]
    calc (x / 2) ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ)
        = (2 : ℝ) ^ (1 / 2 : ℝ) * ((x / 2) ^ (-(1 / 2 : ℝ)) * (x / 2) ^ (1 / 2 : ℝ)) := by
            rw [hxhalf]; ring
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) := by rw [hsqrt, mul_one]
      _ ≤ 2 := by
          calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one _
  have hhigh_y0 := high_height_window_bound_k7q2 F hFcont hx0 hypos.le hyhalf hT0pos hT1pos hTle hplus hminus
  have hhigh_y : ‖J T1x y - J T0x y‖ ≤ 4 * CM * y * (Real.log x ^ A)⁻¹ := by
    have hMexpr : M = CM * x ^ (1 / 2 : ℝ) * (Real.log x ^ A)⁻¹ := by
      dsimp [M]; rw [div_eq_mul_inv]
    have h0 : ‖J T1x y - J T0x y‖ ≤ 2 * ((x / 2) ^ (-(1 / 2 : ℝ)) * y) * M := hhigh_y0
    rw [hMexpr] at h0
    have hnonAB : 0 ≤ (x / 2) ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hx0.le _)
    have hstep : (x / 2) ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) * y * CM ≤ 2 * y * CM :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrat hypos.le) hCM
    calc ‖J T1x y - J T0x y‖
        ≤ 2 * ((x / 2) ^ (-(1 / 2 : ℝ)) * y) * (CM * x ^ (1 / 2 : ℝ) * (Real.log x ^ A)⁻¹) := h0
      _ = (2 * ((x / 2) ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) * y * CM)) * (Real.log x ^ A)⁻¹ := by ring
      _ ≤ (2 * (2 * y * CM)) * (Real.log x ^ A)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hLpowpos.le)
          exact mul_le_mul_of_nonneg_left hstep (by norm_num)
      _ = 4 * CM * y * (Real.log x ^ A)⁻¹ := by ring
  have hhigh_y10 := high_height_window_bound_k7q2 F hFcont hx0 hy1pos.le hy1half hT0pos hT1pos hTle hplus hminus
  have hhigh_y1 : ‖J T1x y1x - J T0x y1x‖ ≤ 4 * CM * y1x * (Real.log x ^ A)⁻¹ := by
    have hMexpr : M = CM * x ^ (1 / 2 : ℝ) * (Real.log x ^ A)⁻¹ := by
      dsimp [M]; rw [div_eq_mul_inv]
    have h0 : ‖J T1x y1x - J T0x y1x‖ ≤ 2 * ((x / 2) ^ (-(1 / 2 : ℝ)) * y1x) * M := hhigh_y10
    rw [hMexpr] at h0
    have hstep : (x / 2) ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) * y1x * CM ≤ 2 * y1x * CM :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrat hy1pos.le) hCM
    calc ‖J T1x y1x - J T0x y1x‖
        ≤ 2 * ((x / 2) ^ (-(1 / 2 : ℝ)) * y1x) * (CM * x ^ (1 / 2 : ℝ) * (Real.log x ^ A)⁻¹) := h0
      _ = (2 * ((x / 2) ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) * y1x * CM)) * (Real.log x ^ A)⁻¹ := by ring
      _ ≤ (2 * (2 * y1x * CM)) * (Real.log x ^ A)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hLpowpos.le)
          exact mul_le_mul_of_nonneg_left hstep (by norm_num)
      _ = 4 * CM * y1x * (Real.log x ^ A)⁻¹ := by ring
  have hHigh : ‖(J T1x y - J T0x y) - r * (J T1x y1x - J T0x y1x)‖ ≤ 8 * CM * y * (Real.log x ^ A)⁻¹ := by
    have hnormr : ‖r‖ = y / y1x := hrnorm
    calc ‖(J T1x y - J T0x y) - r * (J T1x y1x - J T0x y1x)‖
        ≤ ‖J T1x y - J T0x y‖ + ‖r * (J T1x y1x - J T0x y1x)‖ := norm_sub_le _ _
      _ = ‖J T1x y - J T0x y‖ + ‖r‖ * ‖J T1x y1x - J T0x y1x‖ := by rw [norm_mul]
      _ ≤ 4 * CM * y * (Real.log x ^ A)⁻¹ + (y / y1x) * (4 * CM * y1x * (Real.log x ^ A)⁻¹) := by
          apply add_le_add hhigh_y
          rw [hnormr]
          exact mul_le_mul_of_nonneg_left hhigh_y1 (div_nonneg hypos.le hy1pos.le)
      _ = 8 * CM * y * (Real.log x ^ A)⁻¹ := by
          have hc : (y / y1x) * (4 * CM * y1x * (Real.log x ^ A)⁻¹) =
              4 * CM * y * (Real.log x ^ A)⁻¹ := by
            field_simp [hy1pos.ne'] <;> ring
          rw [hc]
          ring
  have hyy1_raw : y ≤ ((fun x : ℝ => x * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ))) x) := by
    simpa only [y1] using hyy1
  have hy1_raw : y1x ≤ ((fun x : ℝ => x * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ))) x) := by
    rw [show y1x = ((fun x : ℝ => x * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ))) x) by dsimp [y1x, y1]]
  have hlow_y := hlow x hxlow q χ y hypos hyy1_raw
  have hlow_y1 := hlow x hxlow q χ y1x hy1pos hy1_raw
  have hlow_y_abs : ‖J T0x y - (y : ℂ) * Q‖ ≤ CL * y * Real.log x ^ (-A) := by
    have h0 : ‖J T0x y - (y : ℂ) * Q‖ ≤ Clow * y * Real.log x ^ (-A) := hlow_y
    have h1 : Clow * y * Real.log x ^ (-A) ≤ CL * y * Real.log x ^ (-A) := by
      have hyL : 0 ≤ y * Real.log x ^ (-A) := mul_nonneg hypos.le (Real.rpow_nonneg hLpos.le _)
      have h2 : Clow * (y * Real.log x ^ (-A)) ≤ CL * (y * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right (le_abs_self Clow) hyL
      calc Clow * y * Real.log x ^ (-A) = Clow * (y * Real.log x ^ (-A)) := by ring
        _ ≤ CL * (y * Real.log x ^ (-A)) := h2
        _ = CL * y * Real.log x ^ (-A) := by ring
    exact h0.trans h1
  have hlow_y1_abs : ‖J T0x y1x - (y1x : ℂ) * Q‖ ≤ CL * y1x * Real.log x ^ (-A) := by
    have h0 : ‖J T0x y1x - (y1x : ℂ) * Q‖ ≤ Clow * y1x * Real.log x ^ (-A) := hlow_y1
    have h1 : Clow * y1x * Real.log x ^ (-A) ≤ CL * y1x * Real.log x ^ (-A) := by
      have hyL : 0 ≤ y1x * Real.log x ^ (-A) := mul_nonneg hy1pos.le (Real.rpow_nonneg hLpos.le _)
      have h2 : Clow * (y1x * Real.log x ^ (-A)) ≤ CL * (y1x * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right (le_abs_self Clow) hyL
      calc Clow * y1x * Real.log x ^ (-A) = Clow * (y1x * Real.log x ^ (-A)) := by ring
        _ ≤ CL * (y1x * Real.log x ^ (-A)) := h2
        _ = CL * y1x * Real.log x ^ (-A) := by ring
    exact h0.trans h1
  have hLow : ‖J T0x y - r * J T0x y1x‖ ≤ 2 * CL * y * (Real.log x ^ A)⁻¹ := by
    have hzero : (y : ℂ) * Q - r * ((y1x : ℂ) * Q) = 0 := by
      have h1 : r * ((y1x : ℂ) * Q) = (y : ℂ) * Q := by
        calc r * ((y1x : ℂ) * Q) = (r * (y1x : ℂ)) * Q := (mul_assoc _ _ _).symm
          _ = (y : ℂ) * Q := by rw [hr_mul]
      rw [h1, sub_self]
    have hid : J T0x y - r * J T0x y1x =
        (J T0x y - (y : ℂ) * Q) - r * (J T0x y1x - (y1x : ℂ) * Q) := by
      calc J T0x y - r * J T0x y1x
          = (J T0x y - (y : ℂ) * Q) - r * (J T0x y1x - (y1x : ℂ) * Q) +
              ((y : ℂ) * Q - r * ((y1x : ℂ) * Q)) := by ring
        _ = (J T0x y - (y : ℂ) * Q) - r * (J T0x y1x - (y1x : ℂ) * Q) := by
            rw [hzero]; ring
    rw [hid]
    calc ‖(J T0x y - (y : ℂ) * Q) - r * (J T0x y1x - (y1x : ℂ) * Q)‖
        ≤ ‖J T0x y - (y : ℂ) * Q‖ + ‖r * (J T0x y1x - (y1x : ℂ) * Q)‖ := norm_sub_le _ _
      _ = ‖J T0x y - (y : ℂ) * Q‖ + ‖r‖ * ‖J T0x y1x - (y1x : ℂ) * Q‖ := by rw [norm_mul]
      _ ≤ CL * y * Real.log x ^ (-A) + (y / y1x) * (CL * y1x * Real.log x ^ (-A)) := by
          apply add_le_add hlow_y_abs
          rw [hrnorm]
          exact mul_le_mul_of_nonneg_left hlow_y1_abs (div_nonneg hypos.le hy1pos.le)
      _ = 2 * CL * y * Real.log x ^ (-A) := by field_simp [hy1pos.ne'] <;> ring
      _ = 2 * CL * y * (Real.log x ^ A)⁻¹ := by
          rw [← Real.rpow_neg hLpos.le A]
  have hJ_y : I x - I (x - y) = J T1x y :=
    integral_window_diff_k7q2 F hFcont (u := x) (v := x - y) (T := T1x) hx0 hxmypos hT1pos
  have hJ_y1 : I x - I (x - y1x) = J T1x y1x :=
    integral_window_diff_k7q2 F hFcont (u := x) (v := x - y1x) (T := T1x) hx0 hxmy1pos hT1pos
  have hconv_y : (∑ k ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊, c x k * χ (k : ZMod q)) = D x - D (x - y) :=
    hconv y hypos.le hyhalf
  have hconv_y1 : (∑ k ∈ Finset.Ioc ⌊x - y1x⌋₊ ⌊x⌋₊, c x k * χ (k : ZMod q)) = D x - D (x - y1x) :=
    hconv y1x hy1pos.le hy1half
  have hWy : (∑ k ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊, c x k * χ (k : ZMod q)) =
      (E0 - E1) + J T1x y := by
    rw [hconv_y]
    dsimp [E0, E1]
    rw [show D x - D (x - y) = (D x - I x) - (D (x - y) - I (x - y)) + (I x - I (x - y)) by ring]
    rw [hJ_y]
  have hWy1 : (∑ k ∈ Finset.Ioc ⌊x - y1x⌋₊ ⌊x⌋₊, c x k * χ (k : ZMod q)) =
      (E0 - E2) + J T1x y1x := by
    rw [hconv_y1]
    dsimp [E0, E2]
    rw [show D x - D (x - y1x) = (D x - I x) - (D (x - y1x) - I (x - y1x)) + (I x - I (x - y1x)) by ring]
    rw [hJ_y1]
  have hTarget : (∑ k ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊, c x k * χ (k : ZMod q)) -
        ((y / y1 x : ℝ) : ℂ) * ∑ k ∈ Finset.Ioc ⌊x - y1 x⌋₊ ⌊x⌋₊, c x k * χ (k : ZMod q) =
      ((E0 - E1) - r * (E0 - E2)) +
        ((J T1x y - J T0x y) - r * (J T1x y1x - J T0x y1x)) +
        (J T0x y - r * J T0x y1x) := by
    change (∑ k ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊, c x k * χ (k : ZMod q)) -
        ((y / y1x : ℝ) : ℂ) * ∑ k ∈ Finset.Ioc ⌊x - y1x⌋₊ ⌊x⌋₊, c x k * χ (k : ZMod q) =
      ((E0 - E1) - r * (E0 - E2)) +
        ((J T1x y - J T0x y) - r * (J T1x y1x - J T0x y1x)) +
        (J T0x y - r * J T0x y1x)
    have hrdef : r = ((y / y1x : ℝ) : ℂ) := rfl
    rw [hWy, hWy1, ← hrdef]
    ring
  have htriangle : ‖(∑ k ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊, c x k * χ (k : ZMod q)) -
        ((y / y1 x : ℝ) : ℂ) * ∑ k ∈ Finset.Ioc ⌊x - y1 x⌋₊ ⌊x⌋₊, c x k * χ (k : ZMod q)‖
      ≤ 4 * Cpre * x ^ p + 8 * CM * y * (Real.log x ^ A)⁻¹ + 2 * CL * y * (Real.log x ^ A)⁻¹ := by
    rw [hTarget]
    calc ‖((E0 - E1) - r * (E0 - E2)) +
          ((J T1x y - J T0x y) - r * (J T1x y1x - J T0x y1x)) +
          (J T0x y - r * J T0x y1x)‖
        ≤ ‖((E0 - E1) - r * (E0 - E2)) +
            ((J T1x y - J T0x y) - r * (J T1x y1x - J T0x y1x))‖ +
            ‖J T0x y - r * J T0x y1x‖ := norm_add_le _ _
      _ ≤ ‖(E0 - E1) - r * (E0 - E2)‖ +
            ‖(J T1x y - J T0x y) - r * (J T1x y1x - J T0x y1x)‖ +
            ‖J T0x y - r * J T0x y1x‖ := by
          have h := norm_add_le ((E0 - E1) - r * (E0 - E2))
            ((J T1x y - J T0x y) - r * (J T1x y1x - J T0x y1x))
          nlinarith
      _ ≤ 4 * Cpre * x ^ p + 8 * CM * y * (Real.log x ^ A)⁻¹ + 2 * CL * y * (Real.log x ^ A)⁻¹ := by
          linarith [hErr, hHigh, hLow]
  have hyinv_nonneg : 0 ≤ y * (Real.log x ^ A)⁻¹ := mul_nonneg hypos.le (inv_nonneg.mpr hLpowpos.le)
  have hfin : 4 * Cpre * x ^ p + 8 * CM * y * (Real.log x ^ A)⁻¹ + 2 * CL * y * (Real.log x ^ A)⁻¹ ≤
      C * (y / Real.log x ^ A + x ^ p) := by
    dsimp [C]
    have h2m : 0 ≤ 2 * CL + 8 * CM := by linarith [hCL, hCM]
    have ha : 0 ≤ y / Real.log x ^ A := div_nonneg hypos.le hLpowpos.le
    have hrew : 8 * CM * y * (Real.log x ^ A)⁻¹ + 2 * CL * y * (Real.log x ^ A)⁻¹ =
        (2 * CL + 8 * CM) * (y / Real.log x ^ A) := by
      rw [div_eq_mul_inv]
      ring
    have hLHS : 4 * Cpre * x ^ p + 8 * CM * y * (Real.log x ^ A)⁻¹ + 2 * CL * y * (Real.log x ^ A)⁻¹ =
        4 * Cpre * x ^ p + (2 * CL + 8 * CM) * (y / Real.log x ^ A) := by
      calc 4 * Cpre * x ^ p + 8 * CM * y * (Real.log x ^ A)⁻¹ + 2 * CL * y * (Real.log x ^ A)⁻¹
          = 4 * Cpre * x ^ p + (8 * CM * y * (Real.log x ^ A)⁻¹ + 2 * CL * y * (Real.log x ^ A)⁻¹) := by ring
        _ = 4 * Cpre * x ^ p + (2 * CL + 8 * CM) * (y / Real.log x ^ A) := by rw [hrew]
    rw [hLHS]
    have hdiff : (2 * CL + 8 * CM + 4 * Cpre) * (y / Real.log x ^ A + x ^ p) -
        (4 * Cpre * x ^ p + (2 * CL + 8 * CM) * (y / Real.log x ^ A)) =
        4 * Cpre * (y / Real.log x ^ A) + (2 * CL + 8 * CM) * x ^ p := by ring
    have hnon : 0 ≤ 4 * Cpre * (y / Real.log x ^ A) + (2 * CL + 8 * CM) * x ^ p :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCpre) ha) (mul_nonneg h2m hxppos)
    linarith
  have hmain := htriangle.trans hfin
  simpa only [L] using hmain

/-- CITED. Lemma 11, after Heath-Brown [10]. -/
theorem lemma11 : Lemma11 := by exact prove_lemma11_k7q2

/-- `w = exp(log^{9/10} x)`, p. 25. -/
noncomputable def wof (x : ℝ) : ℝ := Real.exp (Real.log x ^ (9 / 10 : ℝ))

/-- `c_k = Σ_{mnl = k, m ~ M, n ~ N} a_m b_n ψ(l, z)`, (4.7), (4.17); `u ~ U` is `U < u ≤ 2U`. -/
noncomputable def conv2 (a b : ℕ → ℂ) (M N z : ℝ) (k : ℕ) : ℂ :=
  ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
    if m * n ∣ k then a m * b n * psi (k / (m * n)) z else 0

/-- "(4.2) holds for `c_k = Σ_{mnl=k} a_m b_n ψ(l,z)`" for all `a, b` with (3.1) and all
`M, N, z` with the condition `cond`. -/
def Sieve42 (ε : ℝ) (cond : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop) : Prop :=
  ∀ (B : ℝ) (a b : ℝ → ℕ → ℂ) (M N z : ℝ → ℝ),
    (∀ x n, ‖a x n‖ ≤ tau n ^ B) → (∀ x n, ‖b x n‖ ≤ tau n ^ B) → cond M N z →
    Holds42 ε (fun x k => conv2 (a x) (b x) (M x) (N x) (z x) k)

/-- **Lemma 12**, p. 26: `z = w`, and (4.8) `max(x^{0.45}, M) max(x^{0.225}, N) ≤ x^{0.775}` or
(4.9) `max(M,N) ≤ x^{0.46+ε/8}`. -/
def Lemma12 : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 → Sieve42 ε fun M N z => ∀ x, z x = wof x ∧
    (max (x ^ (0.45 : ℝ)) (M x) * max (x ^ (0.225 : ℝ)) (N x) ≤ x ^ (0.775 : ℝ) ∨
      max (M x) (N x) ≤ x ^ (0.46 + ε / 8))

/-- **Lemma 13**, p. 28: `x^{0.4} ≤ M ≤ x^{0.46}`, `N ≤ x^{0.46}`, `z ≪ x/MN` (4.18). -/
def Lemma13 : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 → Sieve42 ε fun M N z =>
    Ev (fun x => x ^ (0.4 : ℝ) ≤ M x ∧ M x ≤ x ^ (0.46 : ℝ) ∧ N x ≤ x ^ (0.46 : ℝ)) ∧
    LL z (fun x => x / (M x * N x))

/-- **Lemma 14**, p. 30: `x^{0.46} < M ≤ x^{0.5}`, `MN ≤ x^{0.775}`, `zM² ≤ x^{1.1}` (4.22). -/
def Cond422 : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun M N z =>
  Ev fun x => x ^ (0.46 : ℝ) < M x ∧ M x ≤ x ^ (0.5 : ℝ) ∧ M x * N x ≤ x ^ (0.775 : ℝ) ∧
    z x * M x ^ 2 ≤ x ^ (1.1 : ℝ)

def Lemma14 : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 → Sieve42 ε Cond422

/-- **Lemma 15**, p. 30: `z = x^{0.1}`, `M ≤ N ≤ x^{0.4}`. -/
def Lemma15 : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 → Sieve42 ε fun M N z =>
    Ev fun x => z x = x ^ (0.1 : ℝ) ∧ M x ≤ N x ∧ N x ≤ x ^ (0.4 : ℝ)

/-- **Lemma 16**, p. 31: Lemma 14 holds under (4.23): `M ∈ [x^{α/10}, x^{(α+1)/10}]`,
`α ∈ {0,1,2,3,4}`, `x^{0.1} < z ≪ (x^{1.1}/M²)^{1/(9-2α)}`, `MN ≤ x^{0.775} z^{α-4}`. -/
def Lemma16 : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 → ∀ α : ℕ, α ≤ 4 → Sieve42 ε fun M N z =>
    Ev (fun x => x ^ ((α : ℝ) / 10) ≤ M x ∧ M x ≤ x ^ (((α : ℝ) + 1) / 10) ∧
      x ^ (0.1 : ℝ) < z x ∧ M x * N x ≤ x ^ (0.775 : ℝ) * z x ^ ((α : ℝ) - 4)) ∧
    LL z (fun x => (x ^ (1.1 : ℝ) / M x ^ 2) ^ (1 / (9 - 2 * (α : ℝ))))

/-- **Lemma 19**, p. 35: Lemma 14 holds if `N ≥ x^{0.18}`, `x^{0.3} ≤ M ≤ x^{0.36}`,
`MN ≤ x^{0.54}`, `MNz ≤ x^{0.775}`. -/
def Lemma19 : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 → Sieve42 ε fun M N z =>
    Ev fun x => x ^ (0.18 : ℝ) ≤ N x ∧ x ^ (0.3 : ℝ) ≤ M x ∧ M x ≤ x ^ (0.36 : ℝ) ∧
      M x * N x ≤ x ^ (0.54 : ℝ) ∧ M x * N x * z x ≤ x ^ (0.775 : ℝ)

/-- **Lemma 20**, p. 35: Lemma 14 holds if `N ≥ x^{0.15}`, `MNz² ≤ x^{0.82}`,
`x^{0.3} ≤ M ≤ x^{0.36}`, `MN ≤ x^{0.54}`. -/
def Lemma20 : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 → Sieve42 ε fun M N z =>
    Ev fun x => x ^ (0.15 : ℝ) ≤ N x ∧ M x * N x * z x ^ 2 ≤ x ^ (0.82 : ℝ) ∧
      x ^ (0.3 : ℝ) ≤ M x ∧ M x ≤ x ^ (0.36 : ℝ) ∧ M x * N x ≤ x ^ (0.54 : ℝ)

/-- CITED. Lemmas 12 to 16, 19, 20. -/
theorem lemma12 : Lemma12 := by sorry
theorem lemma13 : Lemma13 := by sorry
theorem lemma14 : Lemma14 := by sorry
theorem lemma15 : Lemma15 := by sorry
theorem lemma16 : Lemma16 := by sorry
theorem lemma19 : Lemma19 := by sorry
theorem lemma20 : Lemma20 := by sorry

/-- `c_k = Σ_{p₁ ~ M, p₂ ~ N, p₁p₂n₃ = k} ψ(n₃, p₂)`, Lemma 22, p. 36. The paper prints `p₂ ~ M`;
the conditions on `N` and the proof, `p₁p₂ = (p₁ · p₁p₂²)^{1/2}`, need `p₂ ~ N`. -/
noncomputable def conv3 (M N : ℝ) (k : ℕ) : ℂ :=
  ∑ p1 ∈ (Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).filter Nat.Prime,
    ∑ p2 ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter Nat.Prime,
      if p1 * p2 ∣ k then psi (k / (p1 * p2)) p2 else 0

/-- "(4.2) holds for `conv3 M N`" for every `M, N` with `cond`. -/
def Prime42 (ε : ℝ) (cond : (ℝ → ℝ) → (ℝ → ℝ) → Prop) : Prop :=
  ∀ M N : ℝ → ℝ, cond M N → Holds42 ε (fun x k => conv3 (M x) (N x) k)

/-- **Lemma 22**, p. 36, (4.26) or (4.27). -/
def Lemma22 : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 → Prime42 ε fun M N =>
    Ev fun x => x ^ (0.23 : ℝ) ≤ M x ∧ M x ≤ x ^ (0.3 : ℝ) ∧ x ^ (0.46 : ℝ) ≤ M x * N x ∧
      ((M x * N x ^ 2 ≤ x ^ (0.7 : ℝ) ∧ x ^ (0.18 : ℝ) ≤ N x) ∨ M x * N x ^ 3 ≤ x ^ (0.82 : ℝ))

/-- **Lemma 24**, p. 38: Lemma 22 under (4.30) `M ≥ x^{0.3}`, `N ≥ x^{0.3}`, `MN ≤ x^{0.64}`,
or (4.31) `x^{0.36} ≤ M ≤ x^{0.4}`, `N ≥ x^{0.3}`. -/
def Lemma24 : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 → Prime42 ε fun M N =>
    Ev fun x => (x ^ (0.3 : ℝ) ≤ M x ∧ x ^ (0.3 : ℝ) ≤ N x ∧ M x * N x ≤ x ^ (0.64 : ℝ)) ∨
      (x ^ (0.36 : ℝ) ≤ M x ∧ M x ≤ x ^ (0.4 : ℝ) ∧ x ^ (0.3 : ℝ) ≤ N x)

/-- **Lemma 26**, p. 40: Lemma 22 with `x^{0.46} ≤ M ≤ x^{0.5}`, `N ≥ x^{0.15}`, `MN² ≤ x^{0.82}`. -/
def Lemma26 : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 → Prime42 ε fun M N =>
    Ev fun x => x ^ (0.46 : ℝ) ≤ M x ∧ M x ≤ x ^ (0.5 : ℝ) ∧ x ^ (0.15 : ℝ) ≤ N x ∧
      M x * N x ^ 2 ≤ x ^ (0.82 : ℝ)

/-- CITED. Lemmas 22, 24, 26. -/
theorem lemma22 : Lemma22 := by sorry
theorem lemma24 : Lemma24 := by sorry
theorem lemma26 : Lemma26 := by sorry

/-! ### Section 5, sieving the interval `J`, pages 43-53 -/

/-- `T₂ = Y/(qQ)`, Lemma 29. -/
noncomputable def T2 (ε x : ℝ) (q : ℕ) : ℝ := Yof ε x / (q * Qof ε x)

/-- (5.1) and (5.2), p. 43, for `G(s,χ)` given as a function of `x, χ, s`, uniformly in
`1 ≤ q ≤ Q`; `F = E_q^c \ {χ₀}`. -/
def Holds512 (ε : ℝ) (G : ℝ → (q : ℕ) → DirichletCharacter ℂ q → ℂ → ℂ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → ∀ (q : ℕ) [NeZero q], q ≤ Qof ε x →
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => ¬ InE ε x χ ∧ χ ≠ 1),
      ∫ t in (-Yof ε x)..(Yof ε x), ‖G x q χ (half t)‖ ^ 2 / (T2 ε x q ^ 2 + t ^ 2) ≤
        C * Yof ε x / T2 ε x q ^ 2 / L x ^ A) ∧
    (∫ t in (Set.Icc (-Yof ε x) (Yof ε x) \ Set.Icc (-T0 x) (T0 x)),
      ‖G x q (1 : DirichletCharacter ℂ q) (half t)‖ ^ 2 / (T2 ε x q ^ 2 + t ^ 2) ≤
        C * Yof ε x / T2 ε x q ^ 2 / L x ^ A)

/-- `G(s,χ) = Σ_{c₁Y < m < c₂Y} b_m χ(m) m^{-s}`. -/
noncomputable def Gof (ε c1 c2 : ℝ) (b : ℝ → ℕ → ℂ) (x : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (⟨b x, Finset.Ioo ⌊c1 * Yof ε x⌋₊ ⌈c2 * Yof ε x⌉₊⟩ : DP).eval χ s

/-- `W(y,z) = (1/2πi) ∫_{1/2-iT₀}^{1/2+iT₀} G(s,χ₀)((y+yz)^s - y^s)/s ds`, p. 43. -/
noncomputable def Wfun (ε c1 c2 : ℝ) (b : ℝ → ℕ → ℂ) (x y z : ℝ) (q : ℕ) : ℂ :=
  (1 / (2 * π) : ℂ) * ∫ t in (-T0 x)..(T0 x),
    Gof ε c1 c2 b x (1 : DirichletCharacter ℂ q) (half t) *
      (((y + y * z : ℝ) : ℂ) ^ (half t) - (y : ℂ) ^ (half t)) / half t

/-- **Lemma 29**, p. 43. `G` of length `Y` with (3.1), (5.1), (5.2) give
`‖Σ_{m ∈ J_y} b(m)χ(m) - δ_χ W(y,z)‖²_{E_q^c} ≪ (qQ)²Y𝓛^{-A}`. The printed `‖·‖_E` integrates
over `[Y/2, 3Y/2]` while (1.9) and the proof on p. 44 use `[Y/2, 3Y]`; we state `[Y/2, 3Y/2]`. -/
def Lemma29 : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 → ∀ (B c1 c2 : ℝ) (b : ℝ → ℕ → ℂ),
    0 < c1 → c1 < c2 → (∀ x n, ‖b x n‖ ≤ tau n ^ B) → Holds512 ε (fun x q χ s => Gof ε c1 c2 b x (q := q) χ s) →
    ∀ A : ℝ, 0 < A → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → ∀ (q : ℕ) [NeZero q], q ≤ Qof ε x →
      ∀ z : ℝ, q * Qof ε x / (6 * Yof ε x) ≤ z → z ≤ 6 * q * Qof ε x / Yof ε x →
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => ¬ InE ε x χ),
        ∫ y in (Yof ε x / 2)..(3 * Yof ε x / 2),
          ‖∑ m ∈ (Jy y z).filter (fun m : ℕ => c1 * Yof ε x < m ∧ (m : ℝ) < c2 * Yof ε x),
              b x m * χ (m : ZMod q) - (delta χ : ℂ) * Wfun ε c1 c2 b x y z q‖ ^ 2 ≤
        C * ((q : ℝ) * Qof ε x) ^ 2 * Yof ε x / L x ^ A

/-- CITED. Lemma 29. -/
theorem lemma29 : Lemma29 := by sorry

/-- `b_m = Σ_{n ~ N, nl = m} a_n ψ(l, z)`. -/
noncomputable def conv1 (a : ℕ → ℂ) (N z : ℝ) (m : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, if n ∣ m then a n * psi (m / n) z else 0

/-- **Lemma 30**, p. 44: `b_m = Σ_{n~N, nl=m} a_n ψ(l,w)`, (3.1), `N ≪ Y^{1/2 + θ₂/4 - ε}` (5.5),
give (5.1) and (5.2). -/
def Lemma30 : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 → ∀ (B c1 c2 : ℝ) (a : ℝ → ℕ → ℂ) (N : ℝ → ℝ),
    0 < c1 → c1 < c2 → (∀ x n, ‖a x n‖ ≤ tau n ^ B) →
    LL N (fun x => Yof ε x ^ (1 / 2 + theta2 / 4 - ε)) →
    Holds512 ε (fun x q χ s => Gof ε c1 c2 (fun x m => conv1 (a x) (N x) (wof x) m) x (q := q) χ s)

/-- CITED. Lemma 30. -/
theorem lemma30 : Lemma30 := by sorry

/-- **Lemma 32**, p. 46, with `X = Y`: `φ, j` as in Lemma 31, `qTY^ε = Y^{1-φ}`, `Y = MN`,
`Y^ε ≤ N ≤ Y^{φ + (1-φ)/(2j-1) - ε}`, (3.1) for `M, N`, (3.2) for `M`; then `‖MN‖₂² ≪ Y𝓛^{-A}`. -/
def Lemma32 : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
  ∀ (φ : ℝ) (j : ℕ), 4 ≤ j → 1 / (2 * j + 2) < φ → φ ≤ 1 / (2 * j) →
  ∀ (B c1 c2 : ℝ) (M N : ℝ → DP) (Ml Nl : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    FamOK (fun x => [M x, N x]) [Ml, Nl] B c1 c2 →
    (∀ x, Ml x * Nl x = Yof ε x ∧ Yof ε x ^ ε ≤ Nl x ∧
      Nl x ≤ Yof ε x ^ (φ + (1 - φ) / (2 * j - 1) - ε)) →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) * c.T * Yof ε x ^ ε = Yof ε x ^ (1 - φ)) →
    Cond32 M Ml 𝒮 →
    ∀ A : ℝ, 0 < A → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → ∀ c ∈ 𝒮 x,
      (∑ e ∈ c.S, ‖(M x).eval e.2 (half e.1) * (N x).eval e.2 (half e.1)‖ ^ 2) ≤
        C * Yof ε x / L x ^ A

/-- CITED. Lemma 32. -/
theorem lemma32 : Lemma32 := by sorry

/-- `c₁ = (1 + 7θ₂)/15 - ε`, p. 47. -/
noncomputable def cc1 (ε : ℝ) : ℝ := (1 + 7 * theta2) / 15 - ε
/-- `c₂ = (36θ₂ - 2)/11 - ε`, p. 47. -/
noncomputable def cc2 (ε : ℝ) : ℝ := (36 * theta2 - 2) / 11 - ε
/-- `c₃ = (1 + 22θ₂)/60 - 2ε`, p. 50. -/
noncomputable def cc3 (ε : ℝ) : ℝ := (1 + 22 * theta2) / 60 - 2 * ε
/-- `c₄ = 1/4 + θ₂/8 - ε`, p. 53. -/
noncomputable def cc4 (ε : ℝ) : ℝ := 1 / 4 + theta2 / 8 - ε

/-- The region of Lemma 33, p. 48: (5.13), the triangle `R`, the parallelograms `P₁, P₂`. -/
def Region33 (ε β1 β2 : ℝ) : Prop :=
  0 ≤ β2 ∧ β2 ≤ β1 ∧ β1 ≤ 1 / 2 ∧
  ((ε ≤ β2 ∧ β2 ≤ cc1 ε) ∨
   (cc1 ε < β2 ∧ 2 * β2 - theta2 + ε ≤ β1 ∧ β1 ≤ cc2 ε) ∨
   (|4 * β1 + 3 * β2 - 2| ≤ theta2 - ε ∧ cc1 ε ≤ β2 ∧ β2 ≤ cc2 ε) ∨
   (|4 * β1 + β2 - 2| ≤ theta2 - ε ∧ cc1 ε ≤ β2 ∧ β2 ≤ cc2 ε))

/-- (3.2) on the `(t, χ)` of (5.1), (5.2): `χ ∈ F` and `abs t ≤ Y`, or `χ = χ₀`, `T₀ ≤ abs t ≤ Y`. -/
def Cond32Sec5 (ε : ℝ) (P : ℝ → DP) (F : ℝ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → ∀ (q : ℕ) [NeZero q], q ≤ Qof ε x →
    ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ Yof ε x →
      ((¬ InE ε x χ ∧ χ ≠ 1) ∨ (χ = 1 ∧ T0 x ≤ |t|)) →
      ‖(P x).eval χ (half t)‖ ≤ C * F x ^ (1 / 2 : ℝ) / L x ^ A

/-- **Lemma 33**, p. 48. `LMN = Y`, `M = Y^{β₁}`, `N = Y^{β₂}`, `0 ≤ β₂ ≤ β₁ ≤ 1/2`, (3.1) for all,
(3.2) for `M, N`, `(β₁,β₂)` in the region; then (5.1), (5.2) with `G = LMN`. The paper writes
`M = X^{β₁}`, `N = X^{β₂}`; with `LMN = Y` we read `Y`. -/
def Lemma33 : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 → ∀ β1 β2 : ℝ, Region33 ε β1 β2 →
  ∀ (B c1 c2 : ℝ) (Lp M N : ℝ → DP), 0 < c1 → c1 < c2 →
    FamOK (fun x => [Lp x, M x, N x]) [fun x => Yof ε x ^ (1 - β1 - β2),
      fun x => Yof ε x ^ β1, fun x => Yof ε x ^ β2] B c1 c2 →
    Cond32Sec5 ε M (fun x => Yof ε x ^ β1) → Cond32Sec5 ε N (fun x => Yof ε x ^ β2) →
    Holds512 ε (fun x _ χ s => (Lp x).eval χ s * (M x).eval χ s * (N x).eval χ s)

/-- CITED. Lemma 33. -/
theorem lemma33 : Lemma33 := by sorry

/-- **Lemma 34**, p. 49: `b_m = Σ_{nl = m, n ≤ Y^{1/2+θ₂/4-2ε}} a_n ψ(l, Y^{c₁})` with (3.1)
gives (5.1), (5.2). -/
def Lemma34 : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 → ∀ (B c1 c2 : ℝ) (a : ℝ → ℕ → ℂ),
    0 < c1 → c1 < c2 → (∀ x n, ‖a x n‖ ≤ tau n ^ B) →
    Holds512 ε (fun x q χ s => Gof ε c1 c2 (fun x m =>
      ∑ n ∈ Finset.Icc 1 ⌊Yof ε x ^ (1 / 2 + theta2 / 4 - 2 * ε)⌋₊,
        if n ∣ m then a x n * psi (m / n) (Yof ε x ^ cc1 ε) else 0) x (q := q) χ s)

/-- CITED. Lemma 34. -/
theorem lemma34 : Lemma34 := by sorry

/-- The quadrilaterals `Q₁`, `Q₂` of Lemma 35, p. 50. -/
def Quad35 (ε β1 β2 : ℝ) : Prop :=
  (cc1 ε ≤ β2 ∧ β2 ≤ β1 ∧ 4 * β1 + 7 * β2 ≤ 2 + theta2 - ε ∧
    1 / 2 - (theta2 + 3 * cc1 ε) / 4 + ε ≤ β1 + β2) ∨
  (cc1 ε ≤ β2 ∧ β2 ≤ min β1 (cc2 ε) ∧ 4 * β1 + 5 * β2 ≤ 2 + cc1 ε ∧
    1 / 2 - (theta2 + cc1 ε) / 4 + ε ≤ β1 + β2)

/-- **Lemma 35**, p. 50: `b_m = Σ_{p₁p₂n₃ = m} ψ(n₃,p₂)`, `p₁ ~ Y^{β₁}`, `p₂ ~ Y^{β₂}`,
`(β₁,β₂) ∈ Q₁ ∪ Q₂`, gives (5.1), (5.2). The paper writes `x^{β}`; Section 5 measures in `Y`. -/
def Lemma35 : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 → ∀ β1 β2 : ℝ, Quad35 ε β1 β2 →
  ∀ c1 c2 : ℝ, 0 < c1 → c1 < c2 →
    Holds512 ε (fun x q χ s =>
      Gof ε c1 c2 (fun x m => conv3 (Yof ε x ^ β1) (Yof ε x ^ β2) m) x (q := q) χ s)

/-- CITED. Lemma 35. -/
theorem lemma35 : Lemma35 := by sorry

/-! ### PROVED: exponent arithmetic, Section 1 -/

/-- Remark, p. 1: `7/81 = 0.08641...`, `11/160 = 0.06875`. -/
theorem remark_values : (0.08641 : ℝ) < 7 / 81 ∧ (7 / 81 : ℝ) < 0.08642 ∧
    (11 / 160 : ℝ) = 0.06875 := by norm_num

theorem theta2_eq : theta2 = 2 * lam0 := by unfold theta2 lam0; ring

theorem theta2_val : theta2 = 1 / 8 - 1 / 50000 := by unfold theta2; norm_num

/-- `θ₁θ₂` at `ε = 0` is `11/160 - 11/10⁶`. -/
theorem theta12_zero : theta1 0 * theta2 = 11 / 160 - 11 / 10 ^ 6 := by
  rw [theta2_val]; unfold theta1; norm_num

/-- `θ₁θ₂ ≤ 11/160` for `0 ≤ ε ≤ 1/20000`, so (1.2) gives Theorem 1, p. 2. -/
theorem theta12_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 20000) : theta1 ε * theta2 ≤ 11 / 160 := by
  rw [theta2_val]; unfold theta1; nlinarith

theorem theta12_pos {ε : ℝ} (h0 : 0 ≤ ε) : 0 < theta1 ε * theta2 := by
  rw [theta2_val]; unfold theta1; nlinarith

/-- `θ₁θ₂ < 7/81`, Li's exponent, for the same `ε`. -/
theorem theta12_lt_li {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 20000) : theta1 ε * theta2 < 7 / 81 := by
  have := theta12_le h0 h1; linarith

/-- Perelli and Pintz [23] need `θ₁ ≥ 7/12 + ε`, `θ₂ ≥ 1/3 + ε`; both choices here are smaller. -/
theorem below_PP {ε : ℝ} (h1 : ε < 1 / 30) : theta1 ε < 7 / 12 ∧ theta2 < 1 / 3 := by
  rw [theta2_val]; unfold theta1; constructor <;> linarith

/-- (1.5) and the final constants: `u₀ > 0.99`, `u₁ < 1.01`, `v₀ > 0.05`, `v₁ < 2.2`, with
`u₀ ≤ u₁`, `v₀ ≤ v₁`, give `u₀v₁ + u₁v₀ - u₁v₁ > 0`, p. 2. -/
theorem uv_pos {u0 u1 v0 v1 : ℝ} (hu0 : 0.99 < u0) (hu1 : u1 < 1.01) (hv0 : 0.05 < v0)
    (hv1 : v1 < 2.2) (hu : u0 ≤ u1) (hv : v0 ≤ v1) : 0 < u0 * v1 + u1 * v0 - u1 * v1 := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u0 - 0.99) (by linarith : (0 : ℝ) ≤ v1),
    mul_nonneg (sub_nonneg.mpr hv) (by linarith : (0 : ℝ) ≤ 1.01 - u1)]

/-- p. 41: the discarded integrals `< 0.0003, 0.002, 0.002, 0.0003` and `< 0.0001` give
`u₀ > 0.9953`. -/
theorem u0_bound {i2 i3 i4 iG i6 : ℝ} (h2 : i2 < 0.0003) (h3 : i3 < 0.002) (h4 : i4 < 0.002)
    (hG : iG < 0.0003) (h6 : i6 < 0.0001) : 0.9953 < 1 - (i2 + i3 + i4 + iG + i6) := by
  linarith

/-- The printed constants satisfy (1.5): `0.9953 > 0.99`, `1.0001 < 1.01`. -/
theorem constants_15 : (0.99 : ℝ) < 0.9953 ∧ (1.0001 : ℝ) < 1.01 := by norm_num

/-- The margin of p. 2 with the final constants: `u₀ > 0.9953`, `u₁ < 1.0001`, `v₀ > 0.05`,
`v₁ < 2.2`. -/
theorem uv_pos_final {u0 u1 v0 v1 : ℝ} (hu0 : 0.9953 < u0) (hu1 : u1 < 1.0001) (hv0 : 0.05 < v0)
    (hv1 : v1 < 2.2) (hu : u0 ≤ u1) (hv : v0 ≤ v1) : 0 < u0 * v1 + u1 * v0 - u1 * v1 :=
  uv_pos (by linarith) (by linarith) hv0 hv1 hu hv

/-- p. 5: `0.0335 > 0.535/16`, and also `> 0.535 λ₀`. -/
theorem mu_gt : 0.535 / 16 < mu ∧ 0.535 * lam0 < mu := by
  unfold mu lam0; norm_num

/-- p. 6: the singular series as printed has `∏_p (1 - 1/(p-1)²)` over all `p`; its factor at
`p = 2` is `0`, so the product must run over `p > 2`, as in `SS`. -/
theorem printed_SS_factor_two : (1 : ℝ) - 1 / ((2 : ℝ) - 1) ^ 2 = 0 := by norm_num

/-! ### PROVED: exponent arithmetic, Section 3 -/

/-- `f(σ) = min(1 - 2σ, 4 - 6σ)`, p. 13. -/
noncomputable def fsig (σ : ℝ) : ℝ := min (1 - 2 * σ) (4 - 6 * σ)

theorem fsig_three_quarters : fsig (3 / 4) = -1 / 2 := by unfold fsig; norm_num

/-- (3.13), p. 13: `αf(σ) + σ - 1/2 ≤ αf(3/4) + 3/4 - 1/2 = (1 - 2α)/4` for `α ∈ [1/6, 1/2]`. -/
theorem ineq313 {α σ : ℝ} (h1 : 1 / 6 ≤ α) (h2 : α ≤ 1 / 2) :
    α * fsig σ + σ - 1 / 2 ≤ (1 - 2 * α) / 4 := by
  unfold fsig
  rcases le_total σ (3 / 4) with h | h
  · have : min (1 - 2 * σ) (4 - 6 * σ) = 1 - 2 * σ := min_eq_left (by linarith)
    rw [this]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * α) (by linarith : (0 : ℝ) ≤ 3 / 4 - σ)]
  · have : min (1 - 2 * σ) (4 - 6 * σ) = 4 - 6 * σ := min_eq_right (by linarith)
    rw [this]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 6 * α - 1) (by linarith : (0 : ℝ) ≤ σ - 3 / 4)]

theorem ineq313_value (α : ℝ) : α * fsig (3 / 4) + 3 / 4 - 1 / 2 = (1 - 2 * α) / 4 := by
  rw [fsig_three_quarters]; ring

/-- `γ(θ) > 0` only for `θ > 37/72`, the last term of (3.8). -/
theorem gam_pos_iff {θ : ℝ} (h : 1 / 2 < θ) : 0 < gam θ ↔ 37 / 72 < θ := by
  unfold gam
  constructor
  · intro h0
    have := min_le_right (4 * θ - 2) (min ((20 * θ - 9) / 11) ((72 * θ - 37) / 11))
    have := min_le_right ((20 * θ - 9) / 11) ((72 * θ - 37) / 11)
    linarith
  · intro h0
    apply lt_min (by linarith) (lt_min (by linarith) (by linarith))

/-- Section 5 uses Theorem 4 with `θ = 1/2 + θ₂/4`; for `θ₂ ≤ 1/7`,
`γ(1/2 + θ₂/4) = (18θ₂ - 1)/11`, p. 48. -/
theorem gam_sec5 {t : ℝ} (h : t ≤ 1 / 7) : gam (1 / 2 + t / 4) = (18 * t - 1) / 11 := by
  unfold gam
  have e1 : (72 * (1 / 2 + t / 4) - 37) / 11 = (18 * t - 1) / 11 := by ring
  rw [min_eq_right (by linarith : (72 * (1 / 2 + t / 4) - 37) / 11 ≤ (20 * (1 / 2 + t / 4) - 9) / 11),
    e1, min_eq_right (by linarith)]

/-- Hence (3.7) in Lemma 33 reads `β₁ < c₂ + ε`, `c₂ = (36θ₂ - 2)/11 - ε`, p. 48. -/
theorem c2_from_gam {ε : ℝ} : 2 * gam (1 / 2 + theta2 / 4) = cc2 ε + ε := by
  rw [gam_sec5 (by rw [theta2_val]; norm_num)]; unfold cc2; ring

/-- In Lemma 33, `θ = 1/2 + θ₂/4` lies in `(1/2 + ε, 7/12)` for small `ε`. -/
theorem theta_sec5_range {ε : ℝ} (h : ε < 1 / 40) :
    1 / 2 + ε < 1 / 2 + theta2 / 4 ∧ 1 / 2 + theta2 / 4 < 7 / 12 := by
  rw [theta2_val]; constructor <;> linarith

/-- `α₁, α₂` for the triangle `R`, p. 48: with `N²L, LM, M` and `X = Y²`,
`α₁ = (1 + β₂ - β₁)/2`, `α₂ = (1 - β₂)/2`, `α₁ - α₂ = (2β₂ - β₁)/2`, `1 - α₁ - α₂ = β₁/2`. -/
theorem alphas_R (β1 β2 : ℝ) :
    (2 * β2 + (1 - β1 - β2)) / 2 = (1 + β2 - β1) / 2 ∧ ((1 - β1 - β2) + β1) / 2 = (1 - β2) / 2 ∧
    (2 * β2 + (1 - β1 - β2)) / 2 - ((1 - β1 - β2) + β1) / 2 = (2 * β2 - β1) / 2 ∧
    1 - (2 * β2 + (1 - β1 - β2)) / 2 - ((1 - β1 - β2) + β1) / 2 = β1 / 2 := by
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- `α₁, α₂` for `P₁`, p. 48: with `M²N, L², N`, `α₁ = (2β₁+β₂)/2`, `α₂ = 1 - β₁ - β₂`,
`α₁ - α₂ = (4β₁ + 3β₂ - 2)/2`, `1 - α₁ - α₂ = β₂/2`. -/
theorem alphas_P1 (β1 β2 : ℝ) :
    (2 * β1 + β2) / 2 - (1 - β1 - β2) = (4 * β1 + 3 * β2 - 2) / 2 ∧
    1 - (2 * β1 + β2) / 2 - (1 - β1 - β2) = β2 / 2 := by
  refine ⟨by ring, by ring⟩

/-- `qT₂ ≍ Y^{1 - θ₂/2} = X^{1-θ}` with `X = Y²`, `θ = 1/2 + θ₂/4`, p. 48. -/
theorem qT2_exponent (t : ℝ) : 2 * (1 - (1 / 2 + t / 4)) = 1 - t / 2 := by ring

/-- In the triangle `R`: `2c₁ ≥ c₂ - θ₂ + ε` for `0 < ε ≤ 1/20`, p. 48. -/
theorem R_check {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 20) : cc2 ε - theta2 + ε ≤ 2 * cc1 ε := by
  unfold cc1 cc2; rw [theta2_val]; linarith

/-- The Hölder exponents of Lemma 3: `Σ 1/βⱼ = 1/2` in (i) with `β₂ = 8`, (ii), (iv)(a). -/
theorem holder_lemma3 :
    (1 / 8 + 1 / 8 + 1 / 4 : ℝ) = 1 / 2 ∧ (1 / 4 + 1 / 12 + 1 / 6 : ℝ) = 1 / 2 ∧
    (1 / 10 + 1 / 4 + 1 / (20 / 3) : ℝ) = 1 / 2 ∧ (1 / 2 + 1 / 6 + 1 / 4 + 1 / 12 : ℝ) = 1 := by
  norm_num

/-- p. 16 prints `4β₂ = 8` in case (i); then `β₂ = 2` and `1/8 + 1/2 + 1/4 ≠ 1/2`, so the
intended value is `β₂ = 8`, the `β` of the Lemma 2 application there. -/
theorem printed_beta2_misprint : ∀ b2 : ℝ, 4 * b2 = 8 → 1 / 8 + 1 / b2 + 1 / 4 ≠ (1 / 2 : ℝ) := by
  intro b2 h; have : b2 = 2 := by linarith
  subst this; norm_num

/-- The conditions (3.18), (3.19) of Lemma 2. -/
def L2cond (ε γ β : ℝ) (h : ℕ) : Prop :=
  4 * γ - 2 * h + ε ≤ β ∧ 2 * h - ε < β ∧ β < 6 * h - ε

/-- The four applications of Lemma 2 in Lemma 3 meet (3.18), (3.19) for `0 < ε ≤ 1/10`:
(i) `β = 8, γ = 7/2 - ε, h = 3`; (ii) `β = 12, γ = 9/2 - ε, h = 3`; (iii) `β = 6, γ = 5/2 - ε,
h = 2`; (iv)(a) `β = 20/3, γ = 28/9, h = 3`. -/
theorem lemma2_apps {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 10) :
    L2cond ε (7 / 2 - ε) 8 3 ∧ L2cond ε (9 / 2 - ε) 12 3 ∧ L2cond ε (5 / 2 - ε) 6 2 ∧
    L2cond ε (28 / 9) (20 / 3) 3 := by
  unfold L2cond; push_cast
  refine ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩⟩

/-- `γ = 0.45/(9/35 - 0.1125) = 28/9`, Lemma 3 (iv)(a), p. 17. -/
theorem gamma_iva : (0.45 : ℝ) / (9 / 35 - 0.1125) = 28 / 9 := by norm_num

/-- The `γ` of (i), (ii), (iii) match the thresholds: `(9/70)(7/2) = 0.1(9/2) = 0.18(5/2) = 0.45`. -/
theorem gamma_thresholds :
    (9 / 70 : ℝ) * (7 / 2) = 0.45 ∧ (0.1 : ℝ) * (9 / 2) = 0.45 ∧ (0.18 : ℝ) * (5 / 2) = 0.45 := by
  norm_num

/-- (3.27): `N ≫ (qT)^{2/β₁}` with `qT = X^{0.45}` gives the printed thresholds,
`0.9/8 = 0.1125`, `0.9/4 = 0.225`, `0.9/6 = 0.15`. -/
theorem thresholds_327 :
    (0.45 : ℝ) * 2 / 8 = 0.1125 ∧ (0.45 : ℝ) * 2 / 4 = 0.225 ∧ (0.45 : ℝ) * 2 / 6 = 0.15 := by
  norm_num

/-- In Lemma 3 (iv)(b), `S(α,α) = 2α/(1.8 - 6α) + (c - 2α)/(1.8 - 4(c - 2α))`; at `α = 2c/7`
both denominators equal `1.8 - 12c/7` and `S = c/(1.8 - 12c/7)`, p. 17. -/
theorem S_at_min {c : ℝ} (hD : 1.8 - 12 * c / 7 ≠ 0) :
    2 * (2 * c / 7) / (1.8 - 6 * (2 * c / 7)) +
      (c - 2 * (2 * c / 7)) / (1.8 - 4 * (c - 2 * (2 * c / 7))) = c / (1.8 - 12 * c / 7) := by
  have e1 : (1.8 : ℝ) - 6 * (2 * c / 7) = 1.8 - 12 * c / 7 := by ring
  have e2 : (1.8 : ℝ) - 4 * (c - 2 * (2 * c / 7)) = 1.8 - 12 * c / 7 := by ring
  rw [e1, e2, ← add_div]; congr 1; ring

/-- The minimum is `1/2` at `c = 63/130`, p. 17. -/
theorem S_min_value : (63 / 130 : ℝ) / (1.8 - 12 * (63 / 130) / 7) = 1 / 2 := by norm_num

/-- (3.29), p. 17, in full: for `α₁ ∈ (0, 0.45)`, `α₂, α₃ ∈ (0, 0.3)`,
`S = α₁/(1.8 - 4α₁) + α₂/(1.8 - 6α₂) + α₃/(1.8 - 6α₃) ≥ c/(1.8 - 12c/7)`, `c = α₁ + α₂ + α₃`,
not only on `α₂ = α₃`. -/
theorem S_core {b p r : ℝ} (hb : 0 < b) (hp : 0 < p) (hr : 0 < r) :
    ((1.8 - b) / 4 + (1.8 - p) / 6 + (1.8 - r) / 6) / ((6 * b + 4 * p + 4 * r) / 14) ≤
      (1.8 - b) / 4 / b + (1.8 - p) / 6 / p + (1.8 - r) / 6 / r := by
  have hW : 0 < 6 * b + 4 * p + 4 * r := by linarith
  rw [div_le_iff₀ (by positivity)]
  have e : ((1.8 - b) / 4 / b + (1.8 - p) / 6 / p + (1.8 - r) / 6 / r) *
      ((6 * b + 4 * p + 4 * r) / 14) - ((1.8 - b) / 4 + (1.8 - p) / 6 + (1.8 - r) / 6) =
      (1.8 * (b - p) ^ 2 * r + 1.8 * (b - r) ^ 2 * p + 1.2 * (p - r) ^ 2 * b) / (b * p * r) / 14 := by
    field_simp; ring
  have : 0 ≤ (1.8 * (b - p) ^ 2 * r + 1.8 * (b - r) ^ 2 * p + 1.2 * (p - r) ^ 2 * b) /
      (b * p * r) / 14 := by positivity
  linarith

theorem S_lower {a1 a2 a3 : ℝ} (h1 : 0 < a1) (h1' : a1 < 0.45) (h2 : 0 < a2) (h2' : a2 < 0.3)
    (h3 : 0 < a3) (h3' : a3 < 0.3) :
    (a1 + a2 + a3) / (1.8 - 12 * (a1 + a2 + a3) / 7) ≤
      a1 / (1.8 - 4 * a1) + a2 / (1.8 - 6 * a2) + a3 / (1.8 - 6 * a3) := by
  have key := S_core (b := 1.8 - 4 * a1) (p := 1.8 - 6 * a2) (r := 1.8 - 6 * a3)
    (by linarith) (by linarith) (by linarith)
  have e1 : (a1 + a2 + a3) / (1.8 - 12 * (a1 + a2 + a3) / 7) =
      ((1.8 - (1.8 - 4 * a1)) / 4 + (1.8 - (1.8 - 6 * a2)) / 6 + (1.8 - (1.8 - 6 * a3)) / 6) /
        ((6 * (1.8 - 4 * a1) + 4 * (1.8 - 6 * a2) + 4 * (1.8 - 6 * a3)) / 14) := by ring
  have e2 : a1 / (1.8 - 4 * a1) + a2 / (1.8 - 6 * a2) + a3 / (1.8 - 6 * a3) =
      (1.8 - (1.8 - 4 * a1)) / 4 / (1.8 - 4 * a1) + (1.8 - (1.8 - 6 * a2)) / 6 / (1.8 - 6 * a2) +
        (1.8 - (1.8 - 6 * a3)) / 6 / (1.8 - 6 * a3) := by ring
  rw [e1, e2]; exact key

/-- Hence `S ≥ 1/2` once `c ≥ 63/130`, the condition `LNR ≫ X^{63/130 + Bε}` of Lemma 3 (iv). -/
theorem S_ge_half {a1 a2 a3 : ℝ} (h1 : 0 < a1) (h1' : a1 < 0.45) (h2 : 0 < a2) (h2' : a2 < 0.3)
    (h3 : 0 < a3) (h3' : a3 < 0.3) (hc : 63 / 130 ≤ a1 + a2 + a3) :
    1 / 2 ≤ a1 / (1.8 - 4 * a1) + a2 / (1.8 - 6 * a2) + a3 / (1.8 - 6 * a3) := by
  refine le_trans ?_ (S_lower h1 h1' h2 h2' h3 h3')
  have hD : 0 < 1.8 - 12 * (a1 + a2 + a3) / 7 := by linarith
  rw [le_div_iff₀ hD]; linarith

/-- The ranges of case (iv)(b), `0.18 < α₁ < 0.225`, `0.1 < α₂, α₃ < 0.15`, lie inside those of
`S_lower`. -/
theorem ivb_ranges {a1 a2 a3 : ℝ} (h1 : 0.18 < a1) (h1' : a1 < 0.225) (h2 : 0.1 < a2)
    (h2' : a2 < 0.15) (h3 : 0.1 < a3) (h3' : a3 < 0.15) :
    0 < a1 ∧ a1 < 0.45 ∧ 0 < a2 ∧ a2 < 0.3 ∧ 0 < a3 ∧ a3 < 0.3 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Lemma 4, p. 18: `X^{1/16}L^{7/16}` with `L ≤ X^{8/35}` is `X^{13/80}`;
`(3/4)(0.45) + 13/80 = 1/2`; `1/16 - (1/24)(3/10) = 1/20` and `0.45 + 1/20 = 1/2`. -/
theorem lemma4_exponents :
    (1 / 16 + 7 / 16 * (8 / 35) : ℝ) = 13 / 80 ∧ (3 / 4 * 0.45 + 13 / 80 : ℝ) = 1 / 2 ∧
    (1 / 16 - 1 / 24 * (3 / 10) : ℝ) = 1 / 20 ∧ (0.45 + 1 / 20 : ℝ) = 1 / 2 := by norm_num

/-- Lemma 10, p. 24: `L^{3A}qT < x^{16/35}` needs `0.45 < 16/35`. -/
theorem lemma10_exponent : (0.45 : ℝ) < 16 / 35 := by norm_num

/-! ### PROVED: exponent arithmetic, Section 4 -/

/-- Lemma 13, p. 29: `Np/M < x^{0.9+0.375}/M³ ≤ x^{0.1}` for `M ≥ x^{0.4}`; `p³M² ≤ x^{2.7}M^{-4}`
with `x^{2.7 - 1.6} = x^{1.1}`. -/
theorem lemma13_exponents : (0.9 + 0.375 - 3 * 0.4 : ℝ) < 0.1 ∧ (3 * 0.9 - 4 * 0.4 : ℝ) = 1.1 := by
  norm_num

/-- Lemma 14, p. 30: `x^{1.1}/M² < x^{0.18}` for `M > x^{0.46}`. -/
theorem lemma14_exponent : (1.1 - 2 * 0.46 : ℝ) = 0.18 := by norm_num

/-- Lemma 17 (c), p. 34: `n₁n₂n₃ ≤ x^{0.775 × 0.6} < x^{0.5}`, `n₄n₅ < x^{0.775 - 0.3} < x^{0.5}`. -/
theorem lemma17_exponents : (0.775 * 0.6 : ℝ) < 0.5 ∧ (0.775 - 0.3 : ℝ) < 0.5 := by norm_num

/-- Lemma 22, p. 36: `x^{1.1 - 0.1 - 1.64/3} > x^{0.45}`. -/
theorem lemma22_exponent : (0.45 : ℝ) < 1.1 - 0.1 - 1.64 / 3 := by norm_num

/-- Lemma 26, p. 40: `2 - 0.5 - 0.82 - 0.225 ≥ 0.45`. -/
theorem lemma26_exponent : (2 - 0.5 - 0.82 - 0.225 : ℝ) = 0.455 ∧ (0.45 : ℝ) < 0.455 := by
  norm_num

/-- Lemma 28, p. 42: `0.4 × 4/3 + 0.175 < 0.75`. -/
theorem lemma28_exponent : (0.4 * (4 / 3) + 0.175 : ℝ) < 0.75 := by norm_num

/-! ### PROVED: exponent arithmetic, Section 5 -/

/-- `c₁ - 4c₃ = -θ₂ + 7ε`, the left end of the chain after (5.16), p. 51. -/
theorem c1_minus_4c3 (ε : ℝ) : cc1 ε - 4 * cc3 ε = -theta2 + 7 * ε := by
  unfold cc1 cc3; ring

/-- The chain of p. 51: `-θ₂ + ε ≤ 2 - 4c₃ + c₁ - 2` and
`2 - θ₂ + 8ε + 1/6 + c₃/3 - 2 < θ₂ - ε` for `0 ≤ ε ≤ 1/1000`. -/
theorem chain_516 {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 1000) :
    -theta2 + ε ≤ 2 - 4 * cc3 ε + cc1 ε - 2 ∧
    2 - theta2 + 8 * ε + 1 / 6 + cc3 ε / 3 - 2 < theta2 - ε := by
  unfold cc1 cc3; rw [theta2_val]; constructor <;> linarith

/-- The chain needs `θ₂ > 31/338`, about `0.0917`, far below `θ₂ ≈ 1/8`. -/
theorem chain_threshold : (31 / 338 : ℝ) < theta2 := by rw [theta2_val]; norm_num

/-- `c₃ ≤ c₁`, so `p₁p₂ ≤ Y^{1/2 + c₃ - c₁} ≤ Y^{1/2}`, p. 51. -/
theorem c3_le_c1 {ε : ℝ} (h0 : 0 ≤ ε) : cc3 ε ≤ cc1 ε := by
  unfold cc1 cc3; rw [theta2_val]; linarith

/-- Numerical values: `c₁ ≈ 0.12499`, `c₂ ≈ 0.22721`, `c₄ ≈ 0.26562`, at `ε = 0`. -/
theorem cc_values :
    cc1 0 = (1 + 7 * (1 / 8 - 1 / 50000)) / 15 ∧ cc2 0 = (36 * (1 / 8 - 1 / 50000) - 2) / 11 ∧
    (0.1249 : ℝ) < cc1 0 ∧ cc1 0 < 0.125 ∧ (0.2271 : ℝ) < cc2 0 ∧ cc2 0 < 0.2273 := by
  unfold cc1 cc2; rw [theta2_val]; norm_num

end LeanLab.BakerHarmanPintz1997

open LeanLab.BakerHarmanPintz1997 in
section
#print axioms remark_values
#print axioms theta2_eq
#print axioms theta2_val
#print axioms theta12_zero
#print axioms theta12_le
#print axioms theta12_pos
#print axioms theta12_lt_li
#print axioms below_PP
#print axioms uv_pos
#print axioms u0_bound
#print axioms constants_15
#print axioms uv_pos_final
#print axioms mu_gt
#print axioms printed_SS_factor_two
#print axioms lemma6
#print axioms fsig_three_quarters
#print axioms ineq313
#print axioms ineq313_value
#print axioms gam_pos_iff
#print axioms gam_sec5
#print axioms c2_from_gam
#print axioms theta_sec5_range
#print axioms alphas_R
#print axioms alphas_P1
#print axioms qT2_exponent
#print axioms R_check
#print axioms holder_lemma3
#print axioms printed_beta2_misprint
#print axioms lemma2_apps
#print axioms gamma_iva
#print axioms gamma_thresholds
#print axioms thresholds_327
#print axioms S_at_min
#print axioms S_min_value
#print axioms S_core
#print axioms S_lower
#print axioms S_ge_half
#print axioms ivb_ranges
#print axioms lemma4_exponents
#print axioms lemma10_exponent
#print axioms lemma13_exponents
#print axioms lemma14_exponent
#print axioms lemma17_exponents
#print axioms lemma22_exponent
#print axioms lemma26_exponent
#print axioms lemma28_exponent
#print axioms c1_minus_4c3
#print axioms chain_516
#print axioms chain_threshold
#print axioms c3_le_c1
#print axioms cc_values
end

#print axioms LeanLab.BakerHarmanPintz1997.ramachandra
#print axioms LeanLab.BakerHarmanPintz1997.li
