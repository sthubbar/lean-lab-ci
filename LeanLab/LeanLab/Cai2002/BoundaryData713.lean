/-
Existing series and invariant data for Nathanson chapter 9, pages 259 to 266.
Split1122bBoundary8 also uses these shared declarations.
Every declaration moved here keeps its original statement.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Prove1122bDerivEven8

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- O(s), the sum of the series 13 of BJS page 6 over odd n: F(s) = 1 + O(s). -/
def oSumB8 (s : ℝ) : ℝ := ∑' n : ℕ, if Odd n then bjsF306 n s else 0

/-- E(s), the sum of the series 14 of BJS page 6 over even n: f(s) = 1 - E(s). -/
def eSumB8 (s : ℝ) : ℝ := ∑' n : ℕ, if Even n then bjsF306 n s else 0

/-- The invariant of Q = F - f = O + E with adjoint function s - 1:
I(s) = s (s - 1) Q(s) - the integral of t Q(t) over [s - 1, s]. -/
def qInvB8 (s : ℝ) : ℝ :=
  s * (s - 1) * (oSumB8 s + eSumB8 s) - ∫ t in (s - 1)..s, t * (oSumB8 t + eSumB8 t)

/-- P = F + f = 2 + O - E. -/
def pSumB8 (s : ℝ) : ℝ := 2 + oSumB8 s - eSumB8 s

/-- The adjoint system of (s P(s))' = P(s - 1): s q'(s) = - q(s + 1) for s > 0, normalized by
s q(s) → 1 as s → ∞. -/
def IsAdjB8 (q : ℝ → ℝ) : Prop :=
  (∀ s : ℝ, 0 < s → HasDerivAt q (-q (s + 1) / s) s) ∧
    Filter.Tendsto (fun s => s * q s) Filter.atTop (nhds 1)

/-- The invariant of P with adjoint q: J(s) = s q(s) P(s) + the integral of P(t) q(t + 1)
over [s - 1, s]. -/
def jInvB8 (q : ℝ → ℝ) (s : ℝ) : ℝ :=
  s * q s * pSumB8 s + ∫ t in (s - 1)..s, pSumB8 t * q (t + 1)

/-- The constant K(q) = q(3) (1 + log 2) + the integral over [2, 3] of
(1 + log (t - 1)) q(t + 1) / t, which J(3) equals divided by A = F(3) 3. -/
def kConstB8 (q : ℝ → ℝ) : ℝ :=
  q 3 * (1 + log 2) + ∫ t in (2 : ℝ)..3, (1 + log (t - 1)) * q (t + 1) / t

/-- The series 13 and 14 converge where used, from the PROVED bound 18 with Lemma 8,
key_l8306 with c_n = 0.9607, and leaf306_fn_nonneg; a geometric comparison. -/
theorem parity_summableB8 (P : ℕ → Prop) [DecidablePred P] (s : ℝ)
    (hP : ∀ n, P n → (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s)) (hs : 0 ≤ s) :
    Summable (fun n : ℕ => if P n then bjsF306 n s else 0) := by
  rw [← summable_nat_add_iff 1]
  have hh := hSieve_nonneg306 s hs
  set C := 2 * exp 2 * LeanLab.ChenExplicit.hSieve s with hC
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 0.9607) (by norm_num)).mul_left C)
  · split_ifs with h
    · exact leaf306_fn_nonneg _ s (hP _ h)
    · exact le_rfl
  · split_ifs with h
    · have := key_l8306 (k + 1) (by omega) s (hP _ h)
      rw [show k + 1 - 1 = k by omega] at this
      rw [hC]
      linarith
    · positivity

end LeanLab.Cai2002
