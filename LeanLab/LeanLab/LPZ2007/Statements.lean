/-
P0045 A. Languasco, J. Pintz, A. Zaccagnini, "On the sum of two primes and k powers of two",
Bull. London Math. Soc. 39 (2007), 771-780. READ AS THE AUTHORS' LAST PREPRINT, not the journal
version: /home/claude/work/papers/P0045.pdf, 12 pages, pdftotext plus rendered pages 1-6, 9, 10.
Every constant below is the PREPRINT's and must be rechecked against the journal.
AI-written Lean code, Claude, 2026-10-18. Checked only by the Lean kernel.
Binary Goldbach is OPEN. Nothing here is Goldbach: `R''_k(N) > 0` says `N` is two prime POWERS
plus `k` powers of two, and the main theorem is an almost-all statement with exceptions.

Encoding choices, stated honestly:
* `L = log_2 X` is `Lg X`; `L' = L - √L` is `Lp X`; `ν ∈ [1, L]` is `1 ≤ ν ≤ ⌊L⌋₊`.
* `J(X) = [2X/3, X]` is `InJ X`.
* `≪`, `O(·)` and "sufficiently large" are explicit existential constants `B`, `X0`.
* `ξ(d) = min{μ : 2^μ ≡ 1 mod d}` is read with `μ ≥ 1`, as `orderOf (2 : ZMod d)`; with `μ = 0`
  allowed every `ξ(d)` would be `0`. For odd `d` both readings with `μ ≥ 1` agree.
* `Σ'` over odd squarefree `d` is a `tsum` over `ℕ` with the other terms set to `0`.
* The major arcs need a parameter `P ∈ [X^0.4, X^0.41]` chosen by Lemma 4.1; statements that
  the paper proves for that `P` say `∃ P`, statements valid for every such `P` say `∀ P`.
* Lemma 4.1 and Corollary 4.2: the "generalised exceptional characters" are not defined fully in
  the paper. We quantify existentially over the finite family of moduli, characters, zeros,
  conductors and generalised singular series. This is WEAKER than the paper, which names the
  family; it is implied by the paper.
* Lemma 6.2 as printed has no lower bound on `r` and no `X` large; it is then false for `r = 1`,
  see QUESTION Q2 in STATEMENTS.md. We cite the form its proof gives: `r ≥ r0(ε)`, `X ≥ X0(ε)`.
* The Theorem as printed, on `[1, X]` with `L = log_2 X`, is kept as a `def` only, QUESTION Q1.
  The cited form is Section 5's: even `N ∈ J(X)`.
* QUESTION Q3: (17) drops the factor `2c0` of `S(n) = 2c0 Σ_{d|n} μ²(d) f(d)`. The cited
  `MainJ` keeps the preprint's `C(k,N)` literally, a `def` only since VERIFY U-0999;
  `MainJ_twoC0` is the corrected reading, cited through Repaired.lean.
-/
import Mathlib
import LeanLab.Common.Goldbach
import LeanLab.Linnik.Statements
import LeanLab.PNTPort.Vinogradov.MinorArcs
import LeanLab.LPZ2007.Conductor637
import LeanLab.SchnirelmannGoldbach.S1.Final
import LeanLab.Romanov.SingProd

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


/-! ### Eq3 proof, P0045 display 3, inlined to break import cycle -/

namespace Eq3Inlining

open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open LeanLab.LPZ2007

theorem card_tuples (k M : ℕ) : #(tuples k M) = M ^ k := by
  simp [tuples, Fintype.card_piFinset]

theorem measurableSet_majorArcs (X P : ℝ) : MeasurableSet (majorArcs X P) := by
  have : majorArcs X P = ⋃ q : ℕ, ⋃ a : ℕ,
      {_α : ℝ | 1 ≤ q ∧ (q : ℝ) ≤ P ∧ 1 ≤ a ∧ a ≤ q ∧ Nat.Coprime a q} ∩
        Set.Icc ((a : ℝ) / q - 1 / (q * (X / P))) ((a : ℝ) / q + 1 / (q * (X / P))) := by
    ext α
    simp only [majorArcs, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · rintro ⟨q, a, h1, h2, h3, h4, h5, h6, h7⟩; exact ⟨q, a, ⟨h1, h2, h3, h4, h5⟩, h6, h7⟩
    · rintro ⟨q, a, ⟨h1, h2, h3, h4, h5⟩, h6, h7⟩; exact ⟨q, a, h1, h2, h3, h4, h5, h6, h7⟩
  rw [this]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a =>
    (MeasurableSet.const _).inter measurableSet_Icc

theorem measurableSet_minorArcs (X P : ℝ) : MeasurableSet (minorArcs X P) :=
  measurableSet_Icc.diff (measurableSet_majorArcs X P)

theorem minorArcs_subset (X P : ℝ) : minorArcs X P ⊆ Set.Icc (P / X) (P / X + 1) := by
  intro x hx
  have := hx.1
  rw [Set.mem_Icc] at this ⊢
  constructor <;> linarith [this.1, this.2]

/-- `S(α)² G(α)^k`. -/
def Fk (k : ℕ) (X : ℝ) (α : ℝ) : ℂ := Sx X α ^ 2 * Gx X α ^ k

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [Complex.norm_exp]
  simp

theorem continuous_e : Continuous e := by
  unfold e; fun_prop

theorem continuous_Sx (X : ℝ) : Continuous (Sx X) := by
  unfold Sx
  exact continuous_finsetSum _ fun m _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))

theorem continuous_Gx (X : ℝ) : Continuous (Gx X) := by
  unfold Gx
  exact continuous_finsetSum _ fun m _ => continuous_e.comp (continuous_const.mul continuous_id)

theorem norm_Sx_le (X α : ℝ) : ‖Sx X α‖ ≤ ∑ m ∈ Icc 1 ⌊X⌋₊, Λ m := by
  unfold Sx
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

theorem norm_Gx_le (X α : ℝ) : ‖Gx X α‖ ≤ ⌊Lp X⌋₊ := by
  unfold Gx
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_e, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  simp

theorem continuous_Fk (k : ℕ) (X : ℝ) : Continuous (Fk k X) := by
  unfold Fk
  exact ((continuous_Sx X).pow 2).mul ((continuous_Gx X).pow k)


theorem one_le_Lg {X : ℝ} (hX : 2 ≤ X) : 1 ≤ Lg X := by
  unfold Lg
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
  simpa using hX


noncomputable section

theorem e_add (u v : ℝ) : e u * e v = e (u + v) := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- `∫_a^{a+1} e(nx) dx = [n = 0]`. -/
theorem int_e (a : ℝ) (n : ℤ) : ∫ x in a..a + 1, e (n * x) = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp [e]
  · have hc : (2 * π * Complex.I * n : ℂ) ≠ 0 := by
      have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast h
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, Complex.I_ne_zero, h1]
    have hf : (fun x : ℝ => e (n * x)) = fun x : ℝ => Complex.exp ((2 * π * Complex.I * n) * x) := by
      funext x; unfold e; congr 1; push_cast; ring
    rw [hf, integral_exp_mul_complex hc]
    have hper : Complex.exp ((2 * π * Complex.I * n) * ((a + 1 : ℝ) : ℂ)) =
        Complex.exp ((2 * π * Complex.I * n) * (a : ℂ)) := by
      have : (2 * π * Complex.I * n) * ((a + 1 : ℝ) : ℂ) =
          (2 * π * Complex.I * n) * (a : ℂ) + n * (2 * π * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, zero_div]

theorem continuous_ce (c : ℂ) (n : ℤ) : Continuous fun x : ℝ => c * e (n * x) :=
  continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))

/-- `G(α)^k` as a sum over `ν ∈ [1, L']^k`. -/
theorem Gx_pow (X α : ℝ) (k : ℕ) :
    Gx X α ^ k = ∑ ν ∈ tuples k ⌊Lp X⌋₊, e (pow2sum ν * α) := by
  unfold Gx tuples
  rw [← Fin.prod_const, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  unfold e pow2sum
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul, Finset.mul_sum]

/-- `S(α)²` as a double sum. -/
theorem Sx_sq (X α : ℝ) :
    Sx X α ^ 2 = ∑ m1 ∈ Icc 1 ⌊X⌋₊, ∑ m2 ∈ Icc 1 ⌊X⌋₊,
      ((Λ m1 : ℂ) * (Λ m2 : ℂ)) * e ((m1 + m2 : ℕ) * α) := by
  unfold Sx
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m1 _ => Finset.sum_congr rfl fun m2 _ => ?_
  rw [show ((Λ m1 : ℂ) * e (m1 * α)) * ((Λ m2 : ℂ) * e (m2 * α)) =
      ((Λ m1 : ℂ) * (Λ m2 : ℂ)) * (e (m1 * α) * e (m2 * α)) by ring, e_add]
  congr 2; push_cast; ring

/-- `R'_k(N)`: the count of `R''_k(N)` with `ν ∈ [1, L']^k`, `L' = L − √L`. -/
def Rpp' (k : ℕ) (X : ℝ) (N : ℕ) : ℝ :=
  ∑ m1 ∈ Icc 1 ⌊X⌋₊, ∑ m2 ∈ Icc 1 ⌊X⌋₊, ∑ ν ∈ tuples k ⌊Lp X⌋₊,
    if m1 + m2 + pow2sum ν = N then Λ m1 * Λ m2 else 0

/-- The integrand expanded. -/
theorem Fk_mul_e (k : ℕ) (X : ℝ) (N : ℕ) (x : ℝ) :
    Fk k X x * e (-(N * x)) = ∑ m1 ∈ Icc 1 ⌊X⌋₊, ∑ m2 ∈ Icc 1 ⌊X⌋₊, ∑ ν ∈ tuples k ⌊Lp X⌋₊,
      ((Λ m1 : ℂ) * (Λ m2 : ℂ)) * e ((((m1 + m2 + pow2sum ν : ℕ) : ℤ) - N : ℤ) * x) := by
  unfold Fk
  rw [Sx_sq, Gx_pow, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m1 _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m2 _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [mul_assoc, mul_assoc, e_add, e_add]
  congr 2
  push_cast
  ring

/-- **The circle method identity**: `∫_a^{a+1} S² G^k e(−Nα) dα = R'_k(N)`. -/
theorem circle_identity (k : ℕ) (X : ℝ) (N : ℕ) (a : ℝ) :
    ∫ x in a..a + 1, Fk k X x * e (-(N * x)) = (Rpp' k X N : ℂ) := by
  simp_rw [Fk_mul_e]
  rw [intervalIntegral.integral_finsetSum fun m1 _ => (continuous_finsetSum _ fun m2 _ =>
    continuous_finsetSum _ fun ν _ => continuous_ce _ _).intervalIntegrable _ _]
  unfold Rpp'
  simp only [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m1 _ => ?_
  rw [intervalIntegral.integral_finsetSum fun m2 _ => (continuous_finsetSum _ fun ν _ =>
    continuous_ce _ _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun m2 _ => ?_
  rw [intervalIntegral.integral_finsetSum fun ν _ => (continuous_ce _ _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [intervalIntegral.integral_const_mul, int_e]
  by_cases h : m1 + m2 + pow2sum ν = N
  · rw [if_pos (by rw [h]; ring), if_pos h, mul_one]; push_cast; ring
  · rw [if_neg (by intro h'; apply h; omega), if_neg h, mul_zero]; push_cast; ring

/-! ### Major and minor arcs fill `[P/X, 1 + P/X]` -/

theorem majorArcs_subset {X P : ℝ} (hP : 0 < P) (hPX : P * (P + 1) ≤ X) :
    majorArcs X P ⊆ Set.Icc (P / X) (P / X + 1) := by
  intro α hα
  obtain ⟨q, a, hq1, hqP, ha1, haq, _, hlo, hhi⟩ := hα
  have hX : 0 < X := by nlinarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq0 : (0 : ℝ) < q := by linarith
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have haq' : (a : ℝ) ≤ q := by exact_mod_cast haq
  have hQ : (1 : ℝ) / (q * (X / P)) = P / (q * X) := by field_simp
  rw [hQ] at hlo hhi
  have hdiv : (a : ℝ) / q ≤ 1 := (div_le_one hq0).2 haq'
  have hPq : P / (q * X) ≤ P / X := by
    apply div_le_div_of_nonneg_left hP.le hX; nlinarith
  constructor
  · -- `a/q − P/(qX) ≥ 1/q − P/(qX) ≥ P/X` since `X ≥ P(q + 1)`
    have h1 : 1 / q ≤ (a : ℝ) / q := by gcongr
    have h2 : P / X ≤ 1 / q - P / (q * X) := by
      rw [div_le_iff₀ hX, sub_mul, div_mul_eq_mul_div, one_mul,
        show P / (q * X) * X = P / q by field_simp, ← sub_div, le_div_iff₀ hq0]
      nlinarith
    linarith
  · linarith

theorem prange_ok {X P : ℝ} (hX : 64 ≤ X) (hP : PRange X P) : 0 < P ∧ P * (P + 1) ≤ X := by
  obtain ⟨hlo, hhi⟩ := hP
  have hX0 : 0 < X := by linarith
  have hP1 : 1 ≤ P := le_trans (Real.one_le_rpow (by linarith) (by norm_num)) hlo
  refine ⟨by linarith, ?_⟩
  have hsq : P ^ 2 ≤ X ^ (0.82 : ℝ) := by
    calc P ^ 2 ≤ (X ^ (0.41 : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) hhi 2
      _ = X ^ (0.82 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
  have h18 : 2 ≤ X ^ (0.18 : ℝ) := by
    have h64 : (64 : ℝ) ^ (0.18 : ℝ) ≤ X ^ (0.18 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hX (by norm_num)
    have : (64 : ℝ) ^ (0.18 : ℝ) = 2 ^ (1.08 : ℝ) := by
      rw [show (64 : ℝ) = 2 ^ (6 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have h2 : (2 : ℝ) ≤ 2 ^ (1.08 : ℝ) := by
      calc (2 : ℝ) = 2 ^ (1 : ℝ) := by norm_num
        _ ≤ 2 ^ (1.08 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    linarith
  have hsplit : X = X ^ (0.82 : ℝ) * X ^ (0.18 : ℝ) := by
    rw [← Real.rpow_add hX0]; norm_num
  have h82 : 0 ≤ X ^ (0.82 : ℝ) := by positivity
  nlinarith

/-- **`R''_𝔐(N) + R''_𝔪(N) = R'_k(N)`** when the major arcs lie in `[P/X, 1 + P/X]`. -/
theorem split_identity (k : ℕ) {X P : ℝ} (hP : 0 < P) (hPX : P * (P + 1) ≤ X) (N : ℕ) :
    RMpp k X P N + Rmpp k X P N = (Rpp' k X N : ℂ) := by
  rw [← circle_identity k X N (P / X), intervalIntegral.integral_of_le (by linarith)]
  have hM := measurableSet_majorArcs X P
  have hint : IntegrableOn (fun x => Fk k X x * e (-(N * x))) (Set.Ioc (P / X) (P / X + 1)) :=
    ((continuous_Fk k X).mul (continuous_e.comp (by fun_prop))).integrableOn_Ioc
  rw [← integral_inter_add_sdiff hM hint]
  have hsub := majorArcs_subset hP hPX
  have h1 : (Set.Ioc (P / X) (P / X + 1) ∩ majorArcs X P : Set ℝ) =ᵐ[volume]
      (Set.Icc (P / X) (P / X + 1) ∩ majorArcs X P : Set ℝ) :=
    (Ioc_ae_eq_Icc).inter (ae_eq_refl _)
  rw [Set.inter_eq_right.mpr hsub] at h1
  have h2 : (Set.Ioc (P / X) (P / X + 1) \ majorArcs X P : Set ℝ) =ᵐ[volume]
      (Set.Icc (P / X) (P / X + 1) \ majorArcs X P : Set ℝ) :=
    (Ioc_ae_eq_Icc).diff (ae_eq_refl _)
  have hm : minorArcs X P = Set.Icc (P / X) (P / X + 1) \ majorArcs X P := by
    unfold minorArcs; congr 1; ext x; simp only [Set.mem_Icc]; constructor <;>
      rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [← hm] at h2
  rw [setIntegral_congr_set h1, setIntegral_congr_set h2]
  rfl

/-! ### (3) from the tail bound -/

/-- The arithmetic part of (3): the `ν` with some `ν_i ∈ (L', L]` contribute
`≪ N L^{k−1/2} log log N`, for even `N ∈ J(X)`. -/
def TailBound : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ B X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ N : ℕ, Even N → InJ X N →
    |Rpp k X N - Rpp' k X N| ≤ B * N * Lg X ^ ((k : ℝ) - 1 / 2) * Real.log (Real.log N)

/-- **(3) from the tail bound**, PROVED unconditional as an implication: `TailBound → Eq3`. -/
theorem eq3_of_tail (h : TailBound) : Eq3 := by
  intro k hk
  obtain ⟨B, X0, hB⟩ := h k hk
  refine ⟨B, max X0 64, fun X hX P hP N hN hJ => ?_⟩
  obtain ⟨hP0, hPX⟩ := prange_ok (le_trans (le_max_right _ _) hX) hP
  rw [split_identity k hP0 hPX N, Complex.ofReal_re]
  exact hB X (le_trans (le_max_left _ _) hX) N hN hJ


/-! ### The tail bound from the Goldbach upper bound `R(n) ≪ n log log n` -/

/-- The classical upper bound quoted on p.3 of P0045, in the weak form used: every `R_X(n)`
with `n ≤ N` is `≤ C N log log N`, for `N ≥ 16`. It follows from the sieve bound
`R(n) ≪ 𝔖(n) n` and `𝔖(n) ≪ log log n`. Cited, not proved here. -/
def RgUpper : Prop :=
  ∃ C : ℝ, ∀ X : ℝ, ∀ n N : ℕ, n ≤ N → 16 ≤ N → Rg X n ≤ C * N * Real.log (Real.log N)

/-- `a^{n+1} − b^{n+1} ≤ (n+1)(a − b) a^n` for `0 ≤ b ≤ a`. -/
theorem pow_sub_pow_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (n : ℕ) :
    a ^ (n + 1) - b ^ (n + 1) ≤ (n + 1) * (a - b) * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : 0 ≤ a := le_trans hb hab
    have hbn : b ^ (n + 1) ≤ a ^ (n + 1) := pow_le_pow_left₀ hb hab _
    have e1 : a ^ (n + 1 + 1) - b ^ (n + 1 + 1) =
        a * (a ^ (n + 1) - b ^ (n + 1)) + b ^ (n + 1) * (a - b) := by ring
    rw [e1]
    have i1 : a * (a ^ (n + 1) - b ^ (n + 1)) ≤ a * ((n + 1) * (a - b) * a ^ n) :=
      mul_le_mul_of_nonneg_left ih ha
    have i2 : b ^ (n + 1) * (a - b) ≤ a ^ (n + 1) * (a - b) :=
      mul_le_mul_of_nonneg_right hbn (by linarith)
    push_cast
    have : a * ((n + 1) * (a - b) * a ^ n) + a ^ (n + 1) * (a - b) =
        ((n : ℝ) + 1 + 1) * (a - b) * a ^ (n + 1) := by ring
    linarith

/-- `R''_k − R'_k` is the sum over the `ν` with some `ν_i > ⌊L'⌋` of the inner counts. -/
theorem Rpp_sub (k : ℕ) (X : ℝ) (N : ℕ) (hsub : tuples k ⌊Lp X⌋₊ ⊆ tuples k ⌊Lg X⌋₊) :
    Rpp k X N - Rpp' k X N = ∑ ν ∈ tuples k ⌊Lg X⌋₊ \ tuples k ⌊Lp X⌋₊,
      ∑ m1 ∈ Icc 1 ⌊X⌋₊, ∑ m2 ∈ Icc 1 ⌊X⌋₊,
        if m1 + m2 + pow2sum ν = N then Λ m1 * Λ m2 else 0 := by
  have swap : ∀ T : Finset (Fin k → ℕ),
      (∑ m1 ∈ Icc 1 ⌊X⌋₊, ∑ m2 ∈ Icc 1 ⌊X⌋₊, ∑ ν ∈ T,
        if m1 + m2 + pow2sum ν = N then Λ m1 * Λ m2 else (0 : ℝ)) =
      ∑ ν ∈ T, ∑ m1 ∈ Icc 1 ⌊X⌋₊, ∑ m2 ∈ Icc 1 ⌊X⌋₊,
        if m1 + m2 + pow2sum ν = N then Λ m1 * Λ m2 else 0 := by
    intro T
    exact (Finset.sum_congr rfl fun m1 _ => Finset.sum_comm).trans Finset.sum_comm
  unfold Rpp Rpp'
  rw [swap, swap, ← Finset.sum_sdiff hsub]
  ring

/-- **The tail bound from `RgUpper`**, PROVED unconditional as an implication. -/
theorem tail_of_rgUpper (h : RgUpper) : TailBound := by
  obtain ⟨C, hC⟩ := h
  intro k hk
  set C' := max C 0 with hC'
  refine ⟨2 * k * C', 24, fun X hX N _ hJ => ?_⟩
  have hX1 : 1 < X := by linarith
  have hL1 : 1 ≤ Lg X := one_le_Lg (by linarith)
  set L := Lg X with hLdef
  have hN16 : 16 ≤ N := by
    have := hJ.1
    have : (16 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hNr : (16 : ℝ) ≤ N := by exact_mod_cast hN16
  have hll : 0 ≤ Real.log (Real.log N) := by
    apply Real.log_nonneg
    have : Real.log 16 ≤ Real.log N := Real.log_le_log (by norm_num) hNr
    have h16 : (1 : ℝ) < Real.log 16 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      have := Real.log_two_gt_d9; push_cast; linarith
    linarith
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set Mx : ℕ := ⌊L⌋₊ with hMx
  set Mp : ℕ := ⌊Lp X⌋₊ with hMp
  have hLp0 : 0 ≤ Lp X := by
    unfold Lp; rw [← hLdef]
    have : Real.sqrt L ≤ L := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    linarith
  have hLpL : Lp X ≤ L := by unfold Lp; rw [← hLdef]; linarith [Real.sqrt_nonneg L]
  have hMpMx : Mp ≤ Mx := Nat.floor_le_floor hLpL
  have hsub : tuples k Mp ⊆ tuples k Mx := by
    intro ν hν
    simp only [tuples, Fintype.mem_piFinset, mem_Icc] at hν ⊢
    exact fun i => ⟨(hν i).1, (hν i).2.trans hMpMx⟩
  -- each inner count is at most `C' N log log N` and nonnegative
  have hinner : ∀ ν : Fin k → ℕ,
      0 ≤ ∑ m1 ∈ Icc 1 ⌊X⌋₊, ∑ m2 ∈ Icc 1 ⌊X⌋₊,
        (if m1 + m2 + pow2sum ν = N then Λ m1 * Λ m2 else (0 : ℝ)) ∧
      ∑ m1 ∈ Icc 1 ⌊X⌋₊, ∑ m2 ∈ Icc 1 ⌊X⌋₊,
        (if m1 + m2 + pow2sum ν = N then Λ m1 * Λ m2 else (0 : ℝ)) ≤
          C' * N * Real.log (Real.log N) := by
    intro ν
    have hnn : 0 ≤ ∑ m1 ∈ Icc 1 ⌊X⌋₊, ∑ m2 ∈ Icc 1 ⌊X⌋₊,
        (if m1 + m2 + pow2sum ν = N then Λ m1 * Λ m2 else (0 : ℝ)) := by
      refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
      split_ifs
      · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
      · exact le_refl 0
    refine ⟨hnn, ?_⟩
    by_cases hp : pow2sum ν ≤ N
    · have heq : ∑ m1 ∈ Icc 1 ⌊X⌋₊, ∑ m2 ∈ Icc 1 ⌊X⌋₊,
          (if m1 + m2 + pow2sum ν = N then Λ m1 * Λ m2 else (0 : ℝ)) = Rg X (N - pow2sum ν) := by
        unfold Rg
        refine Finset.sum_congr rfl fun m1 _ => Finset.sum_congr rfl fun m2 _ => ?_
        have : (m1 + m2 + pow2sum ν = N) ↔ (m1 + m2 = N - pow2sum ν) := by omega
        simp only [this]
      rw [heq]
      calc Rg X (N - pow2sum ν) ≤ C * N * Real.log (Real.log N) := hC X _ N (Nat.sub_le _ _) hN16
        _ ≤ C' * N * Real.log (Real.log N) := by
            gcongr
            exact le_max_left _ _
    · have hz : ∑ m1 ∈ Icc 1 ⌊X⌋₊, ∑ m2 ∈ Icc 1 ⌊X⌋₊,
          (if m1 + m2 + pow2sum ν = N then Λ m1 * Λ m2 else (0 : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun m1 _ => Finset.sum_eq_zero fun m2 _ => ?_
        rw [if_neg (by omega)]
      rw [hz]; positivity
  rw [Rpp_sub k X N hsub]
  have hS0 : 0 ≤ ∑ ν ∈ tuples k Mx \ tuples k Mp, ∑ m1 ∈ Icc 1 ⌊X⌋₊, ∑ m2 ∈ Icc 1 ⌊X⌋₊,
      (if m1 + m2 + pow2sum ν = N then Λ m1 * Λ m2 else (0 : ℝ)) :=
    Finset.sum_nonneg fun ν _ => (hinner ν).1
  rw [abs_of_nonneg hS0]
  have hS1 := Finset.sum_le_card_nsmul (tuples k Mx \ tuples k Mp) _ _ (fun ν _ => (hinner ν).2)
  rw [nsmul_eq_mul, Finset.card_sdiff_of_subset hsub, card_tuples, card_tuples] at hS1
  -- the count of `ν`
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hMxL : (Mx : ℝ) ≤ L := Nat.floor_le (by linarith)
  have hMpL : Lp X < (Mp : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdiff : (Mx : ℝ) - Mp ≤ Real.sqrt L + 1 := by
    have : Lp X = L - Real.sqrt L := by unfold Lp; rw [← hLdef]
    linarith
  have hsqrt1 : 1 ≤ Real.sqrt L := by rw [Real.one_le_sqrt]; exact hL1
  have hcount : ((Mx ^ (j + 1) - Mp ^ (j + 1) : ℕ) : ℝ) ≤ 2 * (j + 1) * L ^ ((((j + 1 : ℕ) : ℝ)) - 1 / 2) := by
    rw [Nat.cast_sub (Nat.pow_le_pow_left hMpMx _)]
    push_cast
    have h1 := pow_sub_pow_le (Nat.cast_nonneg Mp) (by exact_mod_cast hMpMx : (Mp : ℝ) ≤ Mx) j
    have h2 : (Mx : ℝ) ^ j ≤ L ^ j := pow_le_pow_left₀ (Nat.cast_nonneg _) hMxL j
    have hL0 : 0 < L := by linarith
    have h3 : L ^ (((j : ℝ) + 1) - 1 / 2) = Real.sqrt L * L ^ j := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hL0]; congr 1; ring
    rw [h3]
    have hMxMp : 0 ≤ (Mx : ℝ) - Mp := by
      have : (Mp : ℝ) ≤ Mx := by exact_mod_cast hMpMx
      linarith
    calc (Mx : ℝ) ^ (j + 1) - (Mp : ℝ) ^ (j + 1) ≤ (j + 1) * ((Mx : ℝ) - Mp) * (Mx : ℝ) ^ j := h1
      _ ≤ (j + 1) * (Real.sqrt L + 1) * L ^ j := by gcongr
      _ ≤ (j + 1) * (2 * Real.sqrt L) * L ^ j := by gcongr; linarith
      _ = 2 * (j + 1) * (Real.sqrt L * L ^ j) := by ring
  have hpos : 0 ≤ C' * N * Real.log (Real.log N) := by positivity
  calc _ ≤ ((Mx ^ (j + 1) - Mp ^ (j + 1) : ℕ) : ℝ) * (C' * N * Real.log (Real.log N)) := hS1
    _ ≤ (2 * (j + 1) * L ^ ((((j + 1 : ℕ) : ℝ)) - 1 / 2)) * (C' * N * Real.log (Real.log N)) :=
        mul_le_mul_of_nonneg_right hcount hpos
    _ = 2 * ((j + 1 : ℕ) : ℝ) * C' * N * L ^ ((((j + 1 : ℕ) : ℝ)) - 1 / 2) *
          Real.log (Real.log N) := by push_cast; ring

/-- (3) CONDITIONAL ON the Goldbach upper bound `RgUpper` only. -/
theorem eq3_of_rgUpper (h : RgUpper) : Eq3 :=
  eq3_of_tail (tail_of_rgUpper h)

/-- `T(n) = Σ_{m<n} Λ(m) Λ(n − m)`. -/
def T (n : ℕ) : ℝ := ∑ m ∈ range n, Λ m * Λ (n - m)

theorem vm_nonneg (j : ℕ) : 0 ≤ Λ j := ArithmeticFunction.vonMangoldt_nonneg

theorem vm_le_log {j n : ℕ} (hj : j ≤ n) : Λ j ≤ Real.log n := by
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h; simp only [ArithmeticFunction.map_zero]; exact Real.log_natCast_nonneg n
  · exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hj))

theorem Rg_le_T (X : ℝ) (n : ℕ) : Rg X n ≤ T n := by
  unfold Rg T
  have hg : ∀ m1 ∈ Icc 1 ⌊X⌋₊, (∑ m2 ∈ Icc 1 ⌊X⌋₊,
      if m1 + m2 = n then Λ m1 * Λ m2 else (0 : ℝ)) ≤
        if m1 < n then Λ m1 * Λ (n - m1) else 0 := by
    intro m1 _
    split_ifs with hlt
    · calc _ ≤ ∑ m2 ∈ Icc 1 ⌊X⌋₊, if m2 = n - m1 then Λ m1 * Λ (n - m1) else (0 : ℝ) := by
            refine sum_le_sum fun m2 _ => ?_
            by_cases h : m1 + m2 = n
            · rw [if_pos h, if_pos (by omega), show m2 = n - m1 by omega]
            · rw [if_neg h]
              split_ifs
              · exact mul_nonneg (vm_nonneg _) (vm_nonneg _)
              · exact le_refl 0
        _ ≤ Λ m1 * Λ (n - m1) := by
            rw [sum_ite_eq']
            split_ifs
            · exact le_refl _
            · exact mul_nonneg (vm_nonneg _) (vm_nonneg _)
    · apply le_of_eq
      refine sum_eq_zero fun m2 hm2 => ?_
      simp only [mem_Icc] at hm2
      rw [if_neg (by omega)]
  calc _ ≤ ∑ m1 ∈ Icc 1 ⌊X⌋₊, (if m1 < n then Λ m1 * Λ (n - m1) else 0) := sum_le_sum hg
    _ = ∑ m1 ∈ (Icc 1 ⌊X⌋₊).filter (· < n), Λ m1 * Λ (n - m1) := (sum_filter _ _).symm
    _ ≤ ∑ m ∈ range n, Λ m * Λ (n - m) :=
        sum_le_sum_of_subset_of_nonneg (fun m hm => by simp only [mem_filter] at hm; simp [hm.2])
          (fun _ _ _ => mul_nonneg (vm_nonneg _) (vm_nonneg _))

theorem sum_range_succ_eq_Icc {β : Type*} [AddCommMonoid β] (f : ℕ → β) (h0 : f 0 = 0) (n : ℕ) :
    ∑ m ∈ range (n + 1), f m = ∑ m ∈ Icc 1 n, f m := by
  rw [Finset.range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_eq_sum_Ico_succ_bot (by omega), h0, zero_add]

/-- The non-prime part `Σ_{1 ≤ j ≤ n, j not prime} Λ(j)` as `ψ(n) − θ(n)`. -/
theorem sum_notPrime_eq (n : ℕ) :
    ∑ j ∈ range (n + 1), (if ¬ j.Prime then Λ j else 0) = Chebyshev.psi n - Chebyshev.theta n := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter,
    sum_range_succ_eq_Icc _ (by simp), ← Finset.Icc_add_one_left_eq_Ioc, zero_add]

theorem T_le (n : ℕ) : T n ≤ Real.log n ^ 2 * (SchnirelmannGoldbach.r n : ℝ) +
    2 * Real.log n * (Chebyshev.psi n - Chebyshev.theta n) := by
  set G : ℕ → ℝ := fun j => if ¬ j.Prime then Λ j else 0 with hG
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hpt : ∀ m ∈ range n, Λ m * Λ (n - m) ≤
      (if m.Prime ∧ (n - m).Prime then Real.log n ^ 2 else 0) + Real.log n * G m +
        Real.log n * G (n - m) := by
    intro m hm
    have hmn : m ≤ n := (mem_range.1 hm).le
    have h1 := vm_le_log hmn
    have h2 := vm_le_log (Nat.sub_le n m)
    have hG0 : ∀ j, 0 ≤ G j := fun j => by simp only [hG]; split_ifs <;> simp
    by_cases hp : m.Prime
    · by_cases hq : (n - m).Prime
      · rw [if_pos ⟨hp, hq⟩, sq]
        have := mul_le_mul h1 h2 (vm_nonneg _) hlog
        nlinarith [hG0 m, hG0 (n - m)]
      · rw [if_neg (fun h => hq h.2)]
        have hGq : G (n - m) = Λ (n - m) := by simp only [hG]; rw [if_pos hq]
        rw [hGq]
        have := mul_le_mul_of_nonneg_right h1 (vm_nonneg (n - m))
        nlinarith [hG0 m]
    · rw [if_neg (fun h => hp h.1)]
      have hGp : G m = Λ m := by simp only [hG]; rw [if_pos hp]
      rw [hGp]
      have := mul_le_mul_of_nonneg_left h2 (vm_nonneg m)
      nlinarith [hG0 (n - m)]
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  -- prime pairs
  have hpairs : ∑ m ∈ range n, (if m.Prime ∧ (n - m).Prime then Real.log n ^ 2 else 0) =
      Real.log n ^ 2 * (SchnirelmannGoldbach.r n : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  -- the two prime power sums
  have hG1 : ∑ m ∈ range n, G m ≤ Chebyshev.psi n - Chebyshev.theta n := by
    rw [← sum_notPrime_eq, sum_range_succ]
    have : 0 ≤ G n := by simp only [hG]; split_ifs <;> simp
    linarith
  have hG2 : ∑ m ∈ range n, G (n - m) ≤ Chebyshev.psi n - Chebyshev.theta n := by
    have hrefl := Finset.sum_range_reflect (fun j => G (j + 1)) n
    have hcongr : ∑ j ∈ range n, G (n - 1 - j + 1) = ∑ m ∈ range n, G (n - m) :=
      sum_congr rfl fun j hj => by
        have := mem_range.1 hj
        congr 1; omega
    rw [hcongr] at hrefl
    rw [hrefl, ← sum_notPrime_eq, sum_range_succ']
    have h0 : (if ¬ Nat.Prime 0 then Λ 0 else (0 : ℝ)) = 0 := by simp
    rw [h0, add_zero]
  calc T n ≤ _ := hsum
    _ ≤ Real.log n ^ 2 * (SchnirelmannGoldbach.r n : ℝ) +
          Real.log n * (Chebyshev.psi n - Chebyshev.theta n) +
          Real.log n * (Chebyshev.psi n - Chebyshev.theta n) := by
        rw [hpairs]
        gcongr
    _ = _ := by ring

/-- `log log N ≥ 1` for `N ≥ 16`. -/
theorem loglog_ge_one {N : ℕ} (hN : 16 ≤ N) : 1 ≤ Real.log (Real.log N) := by
  have hNr : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have h16 : Real.exp 1 < Real.log 16 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9
    have := Real.exp_one_lt_d9
    push_cast; linarith
  have hl : Real.exp 1 ≤ Real.log N := le_trans h16.le (Real.log_le_log (by norm_num) hNr)
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) hl

/-- **The quoted Goldbach upper bound, PROVED unconditional**: `R_X(n) ≤ C N log log N` for
`n ≤ N`, `N ≥ 16`. -/
theorem rgUpper : RgUpper := by
  obtain ⟨C, hC⟩ := SchnirelmannGoldbach.S1u_holds
  refine ⟨|C| * (Real.exp 13 * (Real.log 5 + 1)) + 64, fun X n N hn hN => ?_⟩
  have hNr : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hll1 := loglog_ge_one hN
  set LL := Real.log (Real.log N) with hLL
  have hRg := Rg_le_T X n
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    have : T 0 = 0 := by simp [T]
    rw [this] at hRg
    have : 0 ≤ (|C| * (Real.exp 13 * (Real.log 5 + 1)) + 64) * N * LL := by
      have : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
      have : 0 ≤ LL := by linarith
      positivity
    linarith
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hpos
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hnr
  have hlognN : Real.log n ≤ Real.log N := Real.log_le_log (by linarith) hnN
  -- the sieve part
  have hS := hC N (by omega) n (by simp only [mem_Icc]; omega)
  set sp := SchnirelmannGoldbach.singProd n with hsp
  have hr0 : (0 : ℝ) ≤ (SchnirelmannGoldbach.r n : ℝ) := Nat.cast_nonneg _
  have hpart1 : Real.log n ^ 2 * (SchnirelmannGoldbach.r n : ℝ) ≤ |C| * N * sp := by
    have hsp0 : 0 ≤ sp := by
      rw [hsp]; unfold SchnirelmannGoldbach.singProd
      exact prod_nonneg fun p _ => by positivity
    calc Real.log n ^ 2 * (SchnirelmannGoldbach.r n : ℝ)
        ≤ Real.log N ^ 2 * (SchnirelmannGoldbach.r n : ℝ) := by gcongr
      _ ≤ Real.log N ^ 2 * (C * N / Real.log N ^ 2 * sp) := by gcongr
      _ = C * N * sp := by field_simp
      _ ≤ |C| * N * sp := by gcongr; exact le_abs_self C
  -- the singular product
  set y : ℕ := max (Nat.log 2 N) 2 with hy
  have hω : n.primeFactors.card ≤ y := by
    have h1 : n.primeFactors.card ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by norm_num) (Romanov.two_pow_card_le n (by omega))
    exact h1.trans ((Nat.log_mono_right hn).trans (le_max_left _ _))
  have hsp_le : sp ≤ Real.exp 13 * Real.log y := Romanov.singProd_le_log n y (le_max_right _ _) hω
  have hy_le : (y : ℝ) ≤ 5 * Real.log N := by
    have hl2 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
      have hp : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
      have : Real.log ((2 : ℝ) ^ Nat.log 2 N) ≤ Real.log N :=
        Real.log_le_log (by positivity) (by exact_mod_cast hp)
      rwa [Real.log_pow] at this
    have hlog2 := Real.log_two_gt_d9
    have hlog16 : 2 ≤ Real.log N := by
      have : Real.log 16 ≤ Real.log N := Real.log_le_log (by norm_num) hNr
      have : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
      linarith
    have hNl : (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := by
      by_contra hcon
      push_neg at hcon
      nlinarith
    rw [hy]
    push_cast
    rcases le_total (Nat.log 2 N) 2 with h | h
    · rw [max_eq_right (by exact_mod_cast h)]; linarith
    · rw [max_eq_left (by exact_mod_cast h)]; linarith
  have hlogy : Real.log y ≤ (Real.log 5 + 1) * LL := by
    have hy0 : (0 : ℝ) < y := by
      have : 2 ≤ y := le_max_right _ _
      exact_mod_cast (show 0 < y by omega)
    have h1 : Real.log y ≤ Real.log (5 * Real.log N) := Real.log_le_log hy0 hy_le
    rw [Real.log_mul (by norm_num) hlogN.ne'] at h1
    have h5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    nlinarith
  -- the prime power part
  have hpt := Chebyshev.psi_sub_theta_le (x := (n : ℝ)) hnr
  have hlog4 : Real.log N ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have := Real.log_le_rpow_div hN0.le (show (0 : ℝ) < 1 / 4 by norm_num)
    linarith [show (N : ℝ) ^ (1 / 4 : ℝ) / (1 / 4) = 4 * (N : ℝ) ^ (1 / 4 : ℝ) by ring]
  have hq : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt N := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hsqrtN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hpart2 : 2 * Real.log n * (Chebyshev.psi n - Chebyshev.theta n) ≤ 64 * N * LL := by
    have hsn : Real.sqrt n ≤ Real.sqrt N := Real.sqrt_le_sqrt hnN
    have hpt' : Chebyshev.psi n - Chebyshev.theta n ≤ 2 * Real.sqrt N * Real.log N := by
      calc _ ≤ 2 * Real.sqrt n * Real.log n := hpt
        _ ≤ 2 * Real.sqrt N * Real.log N := by gcongr
    have hl2 : Real.log N ^ 2 ≤ 16 * Real.sqrt N := by
      calc Real.log N ^ 2 ≤ (4 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hlogN.le hlog4 2
        _ = 16 * Real.sqrt N := by rw [mul_pow, hq]; norm_num
    have hd0 : 0 ≤ Chebyshev.psi n - Chebyshev.theta n := by
      have := Chebyshev.theta_le_psi (n : ℝ); linarith
    calc 2 * Real.log n * (Chebyshev.psi n - Chebyshev.theta n)
        ≤ 2 * Real.log N * (2 * Real.sqrt N * Real.log N) := by gcongr
      _ = 4 * Real.sqrt N * Real.log N ^ 2 := by ring
      _ ≤ 4 * Real.sqrt N * (16 * Real.sqrt N) := by gcongr
      _ = 64 * N := by rw [show 4 * Real.sqrt N * (16 * Real.sqrt N) = 64 * (Real.sqrt N * Real.sqrt N) by ring, hsqrtN]
      _ ≤ 64 * N * LL := by nlinarith
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have hspLL : sp ≤ Real.exp 13 * ((Real.log 5 + 1) * LL) :=
    hsp_le.trans (mul_le_mul_of_nonneg_left hlogy (Real.exp_pos 13).le)
  calc Rg X n ≤ T n := hRg
    _ ≤ _ := T_le n
    _ ≤ |C| * N * sp + 64 * N * LL := add_le_add hpart1 hpart2
    _ ≤ |C| * N * (Real.exp 13 * ((Real.log 5 + 1) * LL)) + 64 * N * LL := by gcongr
    _ = (|C| * (Real.exp 13 * (Real.log 5 + 1)) + 64) * N * LL := by ring

end

end Eq3Inlining

/-- (3), p.3, cited. -/
theorem eq3 : Eq3 := Eq3Inlining.eq3_of_rgUpper Eq3Inlining.rgUpper

/-! ### Section 3, p.4: minor arcs -/

/-- Section 3 p.4: for `α ∈ 𝔪`, `S(α) ≪ X^{4/5} L^4`, from Lemma 6.3. -/
def MinorBound : Prop :=
  ∃ B X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ P : ℝ, PRange X P → ∀ α ∈ minorArcs X P,
    ‖Sx X α‖ ≤ B * X ^ (4 / 5 : ℝ) * Lg X ^ 4

/-- Section 3 p.4, cited. -/
theorem minorBound : MinorBound := by sorry

open Classical in
/-- Section 3 p.4: `Σ_{N ∈ J(X)} |R''_𝔪(N)|² ≪ X^{13/5} L^{2k+9}`. -/
def MinorL2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ B X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ P : ℝ, PRange X P →
    ∑ N ∈ (Icc 1 ⌊X⌋₊).filter (fun N : ℕ => 2 * X / 3 ≤ (N : ℝ)), ‖Rmpp k X P N‖ ^ 2 ≤
      B * X ^ (13 / 5 : ℝ) * Lg X ^ (2 * k + 9)

/-- Section 3 p.4, cited. -/
theorem minorL2 : MinorL2 := by sorry

open Classical in
/-- The exceptional set of (7). -/
def Exc7 (k : ℕ) (X P : ℝ) : Finset ℕ :=
  (Icc 1 ⌊X⌋₊).filter (fun N : ℕ => Even N ∧ InJ X N ∧ N * Lg X ^ ((k : ℝ) - 1 / 2) ≤ ‖Rmpp k X P N‖)

/-- (7) p.4: `|{N ∈ J(X) : N even, |R''_𝔪(N)| ≥ N L^{k-1/2}}| ≪ X^{3/5} L^{10}`. -/
def Eq7 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ B X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ P : ℝ, PRange X P →
    ((Exc7 k X P).card : ℝ) ≤ B * X ^ (3 / 5 : ℝ) * Lg X ^ 10

/-- (7) p.4, cited. -/
theorem eq7 : Eq7 := by sorry

/-! ### Section 4, p.4-8: major arcs -/

/-- `L(s, χ)`, with the junk value `0` for modulus `0`. -/
def Lfun {r : ℕ} (χ : DirichletCharacter ℂ r) (s : ℂ) : ℂ :=
  if h : r = 0 then 0 else haveI : NeZero r := ⟨h⟩; DirichletCharacter.LFunction χ s

/-- Zeros in the domain (8) p.4 of `L(s, χ)`, `χ` primitive mod `r ≤ P`:
`ρ = 1 - δ + iγ`, `δ ≤ H / log X`, `|γ| ≤ T`. As a set, so without multiplicity. -/
def EZero (X H T P : ℝ) : Set (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) :=
  {z | 1 ≤ z.1 ∧ (z.1 : ℝ) ≤ P ∧ z.2.1.IsPrimitive ∧ Lfun z.2.1 z.2.2 = 0 ∧
    1 - H / Real.log X ≤ z.2.2.re ∧ |z.2.2.im| ≤ T}

/-- Jutila as quoted p.5: `0 ≤ K ≤ C0 e^{4H}` if `T ≤ P ≤ √X`. Counted without multiplicity,
so weaker than the quote; `H, T ≥ 1` and `X` large added. Jutila's paper not read. -/
def JutilaBound : Prop :=
  ∃ C0 : ℝ, ∀ H T : ℝ, 1 ≤ H → 1 ≤ T → ∃ X0 : ℝ, ∀ X P : ℝ, X0 ≤ X → T ≤ P → P ≤ √X →
    (EZero X H T P).Finite ∧ ((EZero X H T P).ncard : ℝ) ≤ C0 * Real.exp (4 * H)

/- Jutila 1977, as quoted p.5, cited. -/
/- CODEX task48 preserves the exact JutilaBound Prop above.
Old cited declaration: `theorem jutila : JutilaBound := by sorry`. -/
theorem jutila : JutilaBound := by sorry

/-- Pintz 1976 and Goldfeld-Schinzel 1975 as quoted p.5: if `L(1 - δ, χ) = 0` for real
`δ > 0` and real `χ` mod `r`, then `δ ≫ r^{-1/2}`. -/
def RealZeroBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 1 ≤ r → ∀ χ : DirichletCharacter ℂ r, (∀ a, (χ a).im = 0) →
    ∀ δ : ℝ, 0 < δ → Lfun χ (1 - δ) = 0 → c * (r : ℝ) ^ (-(1 / 2 : ℝ)) ≤ δ

/- Pintz, Goldfeld-Schinzel as quoted p.5, cited. -/
/- CODEX task48 preserves the exact RealZeroBound Prop above.
Old cited declaration: `theorem realZeroBound : RealZeroBound := by sorry`. -/

/-- `A(ρ_i)`, p.5: `1` for the pole `ρ_0 = 1`, `-1` for the exceptional zeros. -/
def Aw {K : ℕ} (i : Fin (K + 1)) : ℂ := if i = 0 then 1 else -1

/-- Lemma 4.1 (Explicit Formula), p.5, which is Theorem 10 of Pintz [18], with the paper's
choice `ϑ = 0.41`, `P ∈ [X^{0.4}, X^{0.41}]`. Index `0` is the pole `ρ_0 = 1` of `ζ`, the
primitive character mod 1. The family, the conductors `cond(χ_i χ_j)` and the generalised
singular series `𝔖(χ_i, χ_j, n)` are existential, see the header. -/
def Lemma41 : Prop :=
  ∃ c ε0 B H0 T0 : ℝ, 0 < c ∧ 0 < ε0 ∧ ∃ Cε : ℝ → ℕ, (∀ ε, 1 ≤ Cε ε) ∧ ∀ H T : ℝ, H0 ≤ H → T0 ≤ T →
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∃ P : ℝ, PRange X P ∧
    ∃ (K : ℕ) (r : Fin (K + 1) → ℕ) (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i))
      (ρ : Fin (K + 1) → ℂ) (cond : Fin (K + 1) → Fin (K + 1) → ℕ)
      (Sg : Fin (K + 1) → Fin (K + 1) → ℕ → ℂ),
      r 0 = 1 ∧ ρ 0 = 1 ∧ (∀ i, i ≠ 0 → (⟨r i, χ i, ρ i⟩ : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) ∈
        EZero X H T P) ∧
      (∀ n, Sg 0 0 n = sing n) ∧ (∀ i j n, ‖Sg i j n‖ ≤ sing n) ∧
      (∀ ε : ℝ, 0 < ε → ε < ε0 → ∀ i j n,
        ¬ (r i ∣ Cε ε * n ∧ r j ∣ Cε ε * n ∧ (cond i j : ℝ) < ε ^ (-3 : ℤ)) → ‖Sg i j n‖ ≤ ε) ∧
      ∀ n : ℕ, Even n → InJ X n →
        ‖RM X P n - ∑ i, ∑ j, Sg i j n * Aw i * Aw j *
            (Complex.Gamma (ρ i) * Complex.Gamma (ρ j) / Complex.Gamma (ρ i + ρ j)) *
            (n : ℂ) ^ (ρ i + ρ j - 1)‖ ≤ B * (X * Real.exp (-c * H) + X / √T)

/- Lemma 4.1 p.5, Pintz [18] Theorem 10, cited. -/
/- CODEX task48 preserves the exact Lemma41 Prop above.
Old cited declaration: `theorem lemma41 : Lemma41 := by sorry`. -/
theorem lemma41 : Lemma41 := by sorry

/-- `q'`, the product of the odd prime factors of `q` without multiplicity, p.6. -/
def oddRad (q : ℕ) : ℕ := ∏ p ∈ q.primeFactors.filter (2 < ·), p

/-- Corollary 4.2 p.6. For `η` small there are `C*(η)`, `C1(η)` and a family of at most
`C1(η)` exceptional moduli `r_i` with `r_i' ≫ L²` such that for even `n ∈ J(X)`:
`r_i ∤ C*(η) n` for all `i` gives `|R_𝔐(n) - n𝔖(n)| ≤ η n 𝔖(n)`; and always
`R_𝔐(n) ≪ n𝔖(n)`. The moduli are existential, see the header. -/
def Cor42 : Prop :=
  ∃ η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 → ∃ (Cstar C1 : ℕ) (c B X0 : ℝ), 1 ≤ Cstar ∧ 0 < c ∧
    ∀ X : ℝ, X0 ≤ X → ∃ P : ℝ, PRange X P ∧ ∃ rs : Finset ℕ, rs.card ≤ C1 ∧
      (∀ r ∈ rs, c * Lg X ^ 2 ≤ oddRad r) ∧
      (∀ n : ℕ, Even n → InJ X n → (∀ r ∈ rs, ¬ r ∣ Cstar * n) →
        ‖RM X P n - n * sing n‖ ≤ η * n * sing n) ∧
      (∀ n : ℕ, Even n → InJ X n → ‖RM X P n‖ ≤ B * n * sing n)

/- Corollary 4.2 p.6, cited. -/
/- CODEX task48 preserves the exact Cor42 Prop above.
Old cited declaration: `theorem cor42 : Cor42 := by sorry`. -/
theorem cor42 : Cor42 := by sorry

/-- Davenport Ch. 5 as quoted p.6: a real primitive character mod `r` has `r = A r'`,
`A ∈ {1, 4, 8}`. -/
def RealPrimitiveModulus : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive → (∀ a, (χ a).im = 0) →
    r = oddRad r ∨ r = 4 * oddRad r ∨ r = 8 * oddRad r

/- Davenport as quoted p.6, cited. -/
/- CODEX task48 preserves the exact RealPrimitiveModulus Prop above.
Old cited declaration: `theorem realPrimitiveModulus : RealPrimitiveModulus := by
  simpa only [RealPrimitiveModulus, oddRad, Conductor637.oddPart] using
    Conductor637.classification`. -/
theorem realPrimitiveModulus : RealPrimitiveModulus := by
  simpa only [RealPrimitiveModulus, oddRad, Conductor637.oddPart] using
    Conductor637.classification

/-- Iwaniec's zero-free region as quoted p.6: for non-real primitive `χ` mod `r`, `L(s, χ)` has
no zero with `ℜs > 1 - 1/B`, `B = 4·10^4 (log(2r') + (ℓ log(2ℓ))^{3/4})`, `ℓ = log(r(|t|+2))`. -/
def iwB (r : ℕ) (t : ℝ) : ℝ :=
  let ℓ := Real.log (r * (|t| + 2))
  4 * 10 ^ 4 * (Real.log (2 * oddRad r) + (ℓ * Real.log (2 * ℓ)) ^ (3 / 4 : ℝ))

def IwaniecZeroFree : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive → (∃ a, (χ a).im ≠ 0) →
    ∀ s : ℂ, 1 - 1 / iwB r s.im < s.re → Lfun χ s ≠ 0

/- Iwaniec 1974 as quoted p.6, cited; Iwaniec's paper not read. -/
/- CODEX task48 preserves the exact IwaniecZeroFree Prop above.
Old cited declaration: `theorem iwaniec : IwaniecZeroFree := by sorry`. -/
theorem iwaniec : IwaniecZeroFree := by sorry

/-! ### Section 4 p.7-8 and Section 6 p.9: the arithmetic of `C(k, N)` -/

/-- `f(d) = ∏_{p | d, p > 2} (p - 2)^{-1}`, p.7 and Lemma 6.1 p.9. -/
def fd (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors.filter (2 < ·), 1 / ((p : ℝ) - 2)

/-- `ξ(d) = min{μ ≥ 1 : 2^μ ≡ 1 mod d}`, p.8, as the order of `2` mod `d`. -/
def xi (d : ℕ) : ℕ := orderOf (2 : ZMod d)

/-- `d` odd and squarefree, the range of `Σ'`. -/
def OddSqf (d : ℕ) : Prop := Odd d ∧ Squarefree d

open Classical in
/-- The term `f(d)/ξ(d)` of (26), zero off odd squarefree `d`. -/
def romanovTerm (d : ℕ) : ℝ := if OddSqf d then fd d / xi d else 0

/-- `j(d, k, N) = Σ_{1 ≤ ν_i ≤ ξ(d), d | N - 2^{ν1} - ... - 2^{νk}} 1`, (18) p.8. -/
def jd (d k N : ℕ) : ℕ := #{ν ∈ tuples k (xi d) | (d : ℤ) ∣ (N : ℤ) - pow2sum ν}

open Classical in
/-- `C(k, N) = Σ'_{d ≥ 1} f(d) j(d, k, N) / ξ(d)^k`, (23) p.8. -/
def Ckn (k N : ℕ) : ℝ := ∑' d : ℕ, if OddSqf d then fd d * jd d k N / (xi d : ℝ) ^ k else 0

/-- Lemma 6.1 p.9, Romanov [21]: `Σ'_{d ≥ 1} f(d)/ξ(d)` converges. -/
def Lemma61 : Prop := Summable romanovTerm

/- Lemma 6.1 p.9, cited. -/
/- CODEX task48 moved this exact name to Lemma61Port.lean with a proof.
Old cited declaration: `theorem lemma61 : Lemma61 := by sorry`. -/

/-- Khalfallah-Pintz [7] Corollary 1, quoted p.9: the series (26) is at most `1.9378`. -/
def KPBound : Prop := ∑' d, romanovTerm d ≤ 1.9378

/- Khalfallah-Pintz as quoted p.9, cited. -/
/- CODEX task48 preserves the exact KPBound Prop above.
Old cited declaration: `theorem kpBound : KPBound := by sorry`. -/
theorem kpBound : KPBound := by sorry

open Classical in
/-- Montgomery [15] §17 p.152 as used p.10: `Σ'_{d ≤ D} f(d) ≪ log D`. -/
def MontgomerySum : Prop :=
  ∃ C : ℝ, ∀ D : ℕ, 2 ≤ D → ∑ d ∈ (Icc 1 D).filter OddSqf, fd d ≤ C * Real.log D

/- Montgomery as used p.10, cited. -/
/- CODEX task48 moved this exact name to MontgomerySumProof.lean with a proof.
Old cited declaration: `theorem montgomerySum : MontgomerySum := by sorry`. -/

open Classical in
/-- `A(m, r) = Σ_{ν ∈ [1, L'], 2^ν < m, r | m - 2^ν} 𝔖(m - 2^ν)`, (13) p.7. -/
def Amr (X : ℝ) (m r : ℕ) : ℝ :=
  ∑ ν ∈ (Icc 1 ⌊Lp X⌋₊).filter (fun ν => 2 ^ ν < m ∧ r ∣ m - 2 ^ ν), sing (m - 2 ^ ν)

/-- Lemma 6.2 p.9 AS PRINTED: `m ∈ [X/2, X]`, `r` odd, `ε > 0` give `A(m, r) ≤ εL`.
Kept as a `def` only: QUESTION Q2, false for `r = 1`. -/
def Lemma62Literal : Prop :=
  ∀ X : ℝ, ∀ m : ℕ, X / 2 ≤ m → (m : ℝ) ≤ X → ∀ r : ℕ, Odd r → ∀ ε : ℝ, 0 < ε →
    Amr X m r ≤ ε * Lg X

/-- Lemma 6.2 p.9 in the form its proof (27)-(30) gives and Section 4 uses with `r ≫ L²`:
for every `ε > 0` there are `r0, X0` with `A(m, r) ≤ εL` for odd `r ≥ r0`, `X ≥ X0`. -/
def Lemma62 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r0 : ℕ, ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ m : ℕ, X / 2 ≤ m → (m : ℝ) ≤ X →
    ∀ r : ℕ, Odd r → r0 ≤ r → Amr X m r ≤ ε * Lg X

/- Lemma 6.2 p.9, repaired form, cited. -/
/- CODEX task48 moved this exact name to Lemma62Port.lean with a proof.
Old cited declaration: `theorem lemma62 : Lemma62 := by sorry`. -/

/-- Lemma 6.3 p.10, Vaughan [22] Theorem 3.1: for `q ≤ X`, `(a, q) = 1`, `|α - a/q| < q^{-2}`,
`S(α) ≪ (X/√q + √(Xq) + X^{4/5}) log^4 X`. We add `X ≥ 2`. -/
def Lemma63 : Prop :=
  ∃ B : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ α : ℝ, ∀ a q : ℕ, 1 ≤ q → (q : ℝ) ≤ X → Nat.Coprime a q →
    |α - a / q| < 1 / (q : ℝ) ^ 2 →
      ‖Sx X α‖ ≤ B * (X / √q + √(X * q) + X ^ (4 / 5 : ℝ)) * Real.log X ^ 4

/-- Lemma 6.3 p.10, proved from the lab Vaughan bound with constant 24300. -/
theorem lemma63 : Lemma63 := by
  refine ⟨24300, fun X hX α a q hq hqX hcop happrox => ?_⟩
  let N := ⌊X⌋₊
  have hX0 : 0 < X := by linarith
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0.le
  have hqN : q ≤ N := Nat.le_floor hqX
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hNr : (1 : ℝ) ≤ N := by
    exact_mod_cast (hq.trans hqN)
  have hcop' : IsCoprime (a : ℤ) (q : ℤ) := by
    rwa [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
  have happrox' : |α - (a : ℤ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
    simpa only [NNRat.cast_divNat, Int.cast_natCast] using happrox.le
  have hv := LeanLab.PNTPort.Vinogradov.vinogradov_minor hq hcop' happrox' hqN
  have hS : Sx X α = LeanLab.PNTPort.Vinogradov.S N α := by
    unfold Sx LeanLab.PNTPort.Vinogradov.S
    apply sum_congr rfl
    intro m _
    congr 1
    unfold e LeanLab.PNTPort.LargeSieve.e
    congr 1
    push_cast
    ring
  rw [hS]
  have hlX : 0 ≤ log X := log_nonneg (by linarith)
  have hlog : 1 + log N ≤ 3 * log X := by
    have h1 := log_le_log (by linarith : (0 : ℝ) < N) hNX
    have h2 := log_le_log (by norm_num : (0 : ℝ) < 2) hX
    linarith [Real.log_two_gt_d9]
  have hpow : (1 + log N) ^ 4 ≤ 81 * log X ^ 4 := by
    calc (1 + log N) ^ 4 ≤ (3 * log X) ^ 4 :=
        pow_le_pow_left₀ (by linarith [log_nonneg hNr]) hlog 4
      _ = 81 * log X ^ 4 := by ring
  have ht1 : (N : ℝ) / √q ≤ X / √q := by
    exact div_le_div_of_nonneg_right hNX (sqrt_nonneg _)
  have ht2 : (N : ℝ) ^ (4 / 5 : ℝ) ≤ X ^ (4 / 5 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hNX (by norm_num)
  have ht3 : √((N : ℝ) * q) ≤ √(X * q) :=
    sqrt_le_sqrt (mul_le_mul_of_nonneg_right hNX hqr.le)
  have hbase : (N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √((N : ℝ) * q) ≤
      X / √q + √(X * q) + X ^ (4 / 5 : ℝ) := by linarith
  calc ‖LeanLab.PNTPort.Vinogradov.S N α‖ ≤
      300 * ((N : ℝ) / √q + (N : ℝ) ^ (4 / 5 : ℝ) + √((N : ℝ) * q)) *
        (1 + log N) ^ 4 := hv
    _ ≤ 300 * (X / √q + √(X * q) + X ^ (4 / 5 : ℝ)) * (81 * log X ^ 4) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hbase (by norm_num)
      · exact hpow
      · positivity
      · positivity
    _ = 24300 * (X / √q + √(X * q) + X ^ (4 / 5 : ℝ)) * log X ^ 4 := by ring


/-- (25) p.8: `R''_𝔐(N) = C(k, N) N L^k (1 + O(η))` for every even `N ∈ J(X)`, without
exceptions, with the `P` of Lemma 4.1. Preprint constant, see QUESTION Q3. -/
def Eq25 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ B η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
    ∃ P : ℝ, PRange X P ∧ ∀ N : ℕ, Even N → InJ X N →
      ‖RMpp k X P N - Ckn k N * N * Lg X ^ k‖ ≤ B * η * N * Lg X ^ k

/- (25) p.8 as printed is NOT cited any more: VERIFY U-0999, run 20261019T0202Z-9877, agreed
with F-0038 that the printed constant lacks `2c0`, so `Eq25` is false if F-0038 holds and a
`sorry` for it made the module inconsistent. The cited input is `eq25_twoC0` in Repaired.lean.
Old line, kept as text: `theorem eq25 : Eq25 := by sorry`. -/

/-! ### The Theorem, p.2, and Section 5, p.9 -/

open Classical in
/-- Even `N ∈ J(X)` violating `|R''_k(N) - C(k,N) N L^k| ≤ η N L^k`. -/
def ExcJ (k : ℕ) (X η : ℝ) : Finset ℕ :=
  (Icc 1 ⌊X⌋₊).filter (fun N : ℕ => Even N ∧ InJ X N ∧
    η * N * Lg X ^ k < |Rpp k X N - Ckn k N * N * Lg X ^ k|)

/-- Section 5 p.9, the form the proof gives: for `k ≥ 1` there is `B` with, for every `η > 0`
and `X > X0(k, η)`, at most `B X^{3/5} (log X)^{10}` even `N ∈ J(X)` with
`|R''_k(N) - C(k,N) N L^k| > η N L^k`. -/
def MainJ : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ B : ℝ, 0 < B ∧ ∀ η : ℝ, 0 < η → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
    ((ExcJ k X η).card : ℝ) ≤ B * X ^ (3 / 5 : ℝ) * Real.log X ^ 10

/- The paper's Theorem p.2 and Section 5 p.9, on `J(X)`, preprint constant `C(k, N)`, is NOT
cited any more: false if F-0038 holds, see the note at (25). The repaired Theorem is
`lpz_main_J_twoC0` in Repaired.lean, CONDITIONAL ON `eq3`, `eq7`, `eq25_twoC0`.
Old line, kept as text: `theorem lpz_main_J : MainJ := by sorry`. -/

open Classical in
/-- The Theorem p.2 AS PRINTED: all even `N ∈ [1, X]`, `L = log_2 X`. A `def` only,
QUESTION Q1: for `N ≈ X^{1/2}` the size is `N (log_2 N)^k`, not `N L^k`. -/
def MainLiteral : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ B : ℝ, 0 < B ∧ ∀ η : ℝ, 0 < η → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
    (((Icc 1 ⌊X⌋₊).filter (fun N : ℕ => Even N ∧
      η * N * Lg X ^ k < |Rpp k X N - Ckn k N * N * Lg X ^ k|)).card : ℝ) ≤
        B * X ^ (3 / 5 : ℝ) * Real.log X ^ 10

open Classical in
/-- The Theorem p.2 read through its dyadic remark p.3: all even `N ∈ [1, X]` with
`log_2 N` in place of `L`. A `def`; it should follow from `MainJ` by the dyadic argument. -/
def MainDyadic : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ B : ℝ, 0 < B ∧ ∀ η : ℝ, 0 < η → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
    (((Icc 1 ⌊X⌋₊).filter (fun N : ℕ => Even N ∧
      η * N * Lg (N : ℝ) ^ k < |Rpp k X N - Ckn k N * N * Lg (N : ℝ) ^ k|)).card : ℝ) ≤
        B * X ^ (3 / 5 : ℝ) * Real.log X ^ 10

open Classical in
/-- `MainJ` with the factor `2c0` that QUESTION Q3 says (17) dropped. A `def` only. -/
def MainJ_twoC0 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ B : ℝ, 0 < B ∧ ∀ η : ℝ, 0 < η → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
    (((Icc 1 ⌊X⌋₊).filter (fun N : ℕ => Even N ∧ InJ X N ∧
      η * N * Lg X ^ k < |Rpp k X N - twoC0 * Ckn k N * N * Lg X ^ k|)).card : ℝ) ≤
        B * X ^ (3 / 5 : ℝ) * Real.log X ^ 10

/-- Gallagher [2] as quoted p.1: for `k ≥ 2` and even `N ≥ N_k`,
`r''_k(N) = 2 N log_2^k N / log² N (1 + O(log² k / k))`, `O` absolute. Gallagher not read. -/
def GallagherAsymp : Prop :=
  ∃ A : ℝ, ∀ k : ℕ, 2 ≤ k → ∃ Nk : ℕ, ∀ N : ℕ, Even N → Nk ≤ N →
    |(rpp k N N : ℝ) - 2 * N * Lg (N : ℝ) ^ k / Real.log N ^ 2| ≤
      A * (Real.log k ^ 2 / k) * (2 * N * Lg (N : ℝ) ^ k / Real.log N ^ 2)

/- Gallagher 1975 as quoted p.1, cited. -/
/- CODEX task48 preserves the exact GallagherAsymp Prop above.
Old cited declaration: `theorem gallagherAsymp : GallagherAsymp := by sorry`. -/
theorem gallagherAsymp : GallagherAsymp := by sorry

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.lemma63

#print axioms LeanLab.LPZ2007.realPrimitiveModulus
