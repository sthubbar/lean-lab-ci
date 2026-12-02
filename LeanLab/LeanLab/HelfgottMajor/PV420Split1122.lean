import LeanLab.HelfgottMajor.PVLemmas1122
import Mathlib
import LeanLab.PNTPort.BV.PolyaVinogradov
import LeanLab.HelfgottMajor.PolyaVinogradov123
import LeanLab.HelfgottMajor.PVEvenTrunc1122

/-!
Route burst S58, burst-20261122, tag pv420-split.
Split of the CITED-LEFT leaf `PolyaVinogradov123.polya_vinogradov_4_20`, P0014 page 36
display 4.20, which Helfgott cites from Pomerance 2011, Remarks on the Polya-Vinogradov
inequality, Integers 11A, Article 19, Theorem 1.

Source situation. The Integers PDF returned 403 and the de Gruyter copy is paywalled; arXiv
1009.5779 is an unrelated physics paper. Pomerance's talk slides pvtalk.pdf, slide 13, state the
theorem with no proof. Frolenkov, arXiv 1107.0381, Section 3 and Section 5, quotes Pomerance's
ingredients: Lemma 3 of [Pomerance], the bound for the sum of |sin jx|/j; the bound of
[Pomerance, Section 4] for the sum of |cos mα - cos mβ|/m; and [Pomerance, display 10], the
Gauss sum identity split by parity; together with |τ(χ)| = √q. The split below follows those
quoted displays. Pomerance's S(χ) is the maximum over all M, N of the norm of the sum of χ(a)
for M ≤ a ≤ M + N, per slide 8, so initial segments are the special case M = 1.

Proved here, from Mathlib and the lab's PNTPort files: the Gauss sum identity in exponential
form, its even and odd forms which are Pomerance display 10, |τ(χ)| = √q, and the assembly.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.PV420Split1122

open Real Finset

-- The five Gauss sum lemmas of Pomerance display 10, `gauss_twist`, `norm_gauss`,
-- `sum_reflect`, `gauss_twist_even` and `gauss_twist_odd`, are declared in
-- `PVGaussTask718` under this same namespace with unchanged names, statements and proofs,
-- and are imported above; they are not repeated here.

/-- LEAF: Pomerance 2011 Lemma 3, quoted as Lemma 1 of Frolenkov arXiv 1107.0381:
for all real x and positive integers n, the sum over 1 ≤ j ≤ n of |sin jx|/j is below
2/π log n + 2/π times γ + log 2 + 3/n. Class MEDIUM. -/
theorem pomerance_lemma3 (x : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Icc 1 n, |sin (j * x)| / j <
      2 / π * log n + 2 / π * (eulerMascheroniConstant + log 2 + 3 / n) := by
  exact LeanLab.HelfgottMajor.PVLemmas1122.pomerance_lemma3 x n hn

/-- LEAF: Pomerance 2011 Section 4, quoted as Lemma 2 of Frolenkov arXiv 1107.0381:
for all real α, β and positive integers n, the sum over 1 ≤ m ≤ n of |cos mα - cos mβ|/m is
below log n + γ + log 2 + 3/n. Class MEDIUM. -/
theorem pomerance_sec4 (α β : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Icc 1 n, |cos (m * α) - cos (m * β)| / m <
      log n + eulerMascheroniConstant + log 2 + 3 / n := by
  exact LeanLab.HelfgottMajor.PVLemmas1122.pomerance_sec4 α β n hn

/-- LEAF: Pomerance 2011, proof of Theorem 1 for even χ: the Polya Fourier expansion of the
interval indicator with explicit truncation error, Frolenkov display 12 style, reduced through
display 10 and |τ(χ)| = √q to the sum of |sin|/j, bounded by Lemma 3, then the choice of the
truncation parameter. The quoted inputs are hypotheses. Conclusion: Pomerance's S(χ) bound for
χ(-1) = 1, all intervals M ≤ a ≤ N. Class HARD. -/
theorem pomerance_even_case {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1)
    (hL3 : ∀ (x : ℝ) (n : ℕ), 1 ≤ n → ∑ j ∈ Icc 1 n, |sin (j * x)| / j <
      2 / π * log n + 2 / π * (eulerMascheroniConstant + log 2 + 3 / n))
    (hG : ∀ n : ZMod q, χ⁻¹ n * gaussSum χ ZMod.stdAddChar = ∑ x : ZMod q, χ x *
      ((ZMod.stdAddChar (n * x) + ZMod.stdAddChar (-(n * x))) / 2))
    (hτ : ‖gaussSum χ ZMod.stdAddChar‖ = sqrt q)
    (heven : χ (-1) = 1) (M N : ℕ) :
    ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ ≤
      2 / π ^ 2 * sqrt q * log q + 4 / π ^ 2 * sqrt q * log (log q) + 3 / 2 * sqrt q := by
  -- Pomerance's truncation step for even χ, proved in PVEvenTrunc1122 from the cotangent
  -- identity, the head bound and the tail bound.
  have htr : ∃ H : ℕ, 1 ≤ H ∧ ∀ K : ℕ,
      ‖∑ m ∈ range K, χ (m : ZMod q)‖ ≤
        sqrt q / π * ∑ j ∈ Icc 1 H, |sin (j * (2 * π * K / q))| / j +
        (1 / π ^ 2 * sqrt q * log q + 2 / π ^ 2 * sqrt q * log (log q) + 3 / 4 * sqrt q -
          2 / π ^ 2 * sqrt q * (log H + eulerMascheroniConstant + log 2 + 3 / H)) :=
    LeanLab.HelfgottMajor.PVEvenTrunc1122.even_truncated χ hχ hq heven
  -- Lemma 3 applied to the truncated sum: each initial segment is at most half the bound.
  have hinit : ∀ K : ℕ,
      ‖∑ m ∈ range K, χ (m : ZMod q)‖ ≤
        1 / π ^ 2 * sqrt q * log q + 2 / π ^ 2 * sqrt q * log (log q) + 3 / 4 * sqrt q := by
    intro K
    obtain ⟨H, hH, hK⟩ := htr
    have h1 := hK K
    have h2 := (hL3 (2 * π * K / q) H hH).le
    have hc : 0 ≤ sqrt q / π := div_nonneg (sqrt_nonneg _) pi_pos.le
    have h3 := mul_le_mul_of_nonneg_left h2 hc
    have e : sqrt q / π * (2 / π * log H + 2 / π * (eulerMascheroniConstant + log 2 + 3 / H)) =
        2 / π ^ 2 * sqrt q * (log H + eulerMascheroniConstant + log 2 + 3 / H) := by
      field_simp
      ring
    linarith
  -- An interval sum is the difference of two initial segments (Frolenkov display 1).
  have hsplit : ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ ≤
      ‖∑ m ∈ range (N + 1), χ (m : ZMod q)‖ + ‖∑ m ∈ range M, χ (m : ZMod q)‖ := by
    by_cases h : M ≤ N + 1
    · have hI : Icc M N = Ico M (N + 1) := by ext x; simp
      have hsub : ∑ m ∈ Icc M N, χ (m : ZMod q) =
          ∑ m ∈ range (N + 1), χ (m : ZMod q) - ∑ m ∈ range M, χ (m : ZMod q) := by
        rw [← Finset.sum_Ico_eq_sub _ h, hI]
      rw [hsub]
      exact norm_sub_le _ _
    · have hz : Icc M N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hz, sum_empty, norm_zero]
      positivity
  have e2 : 2 * (1 / π ^ 2 * sqrt q * log q + 2 / π ^ 2 * sqrt q * log (log q) +
        3 / 4 * sqrt q) =
      2 / π ^ 2 * sqrt q * log q + 4 / π ^ 2 * sqrt q * log (log q) + 3 / 2 * sqrt q := by
    ring
  have a := hinit (N + 1)
  have b := hinit M
  linarith

/-- LEAF: Pomerance 2011, proof of Theorem 1 for odd χ: the same Polya Fourier expansion with
explicit truncation error, reduced through display 10 and |τ(χ)| = √q to the sum of
|cos mα - cos mβ|/m, bounded by Section 4, then the choice of the truncation parameter.
The quoted inputs are hypotheses. Conclusion: Pomerance's S(χ) bound for χ(-1) ≠ 1, all
intervals M ≤ a ≤ N. Class HARD. -/
theorem pomerance_odd_case {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1)
    (hS4 : ∀ (α β : ℝ) (n : ℕ), 1 ≤ n → ∑ m ∈ Icc 1 n, |cos (m * α) - cos (m * β)| / m <
      log n + eulerMascheroniConstant + log 2 + 3 / n)
    (hG : ∀ n : ZMod q, χ⁻¹ n * gaussSum χ ZMod.stdAddChar = ∑ x : ZMod q, χ x *
      ((ZMod.stdAddChar (n * x) - ZMod.stdAddChar (-(n * x))) / 2))
    (hτ : ‖gaussSum χ ZMod.stdAddChar‖ = sqrt q)
    (hodd : χ (-1) ≠ 1) (M N : ℕ) :
    ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ ≤
      1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q := by
  sorry

/-- Assembly: exactly the sealed statement `PolyaVinogradov123.polya_vinogradov_4_20`, from the
LEAFs and the two proved Gauss sum facts. Initial segments are the intervals with M = 1. -/
theorem polya_vinogradov_4_20 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) :
    (⨆ n : ℕ, ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖) ≤
      if χ (-1) = 1 then
        2 / π ^ 2 * sqrt q * log q + 4 / π ^ 2 * sqrt q * log (log q) + 3 / 2 * sqrt q
      else
        1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q := by
  refine ciSup_le fun n => ?_
  split_ifs with h
  · exact pomerance_even_case χ hχ hq pomerance_lemma3 (gauss_twist_even hχ h) (norm_gauss hχ) h 1 n
  · exact pomerance_odd_case χ hχ hq pomerance_sec4 (gauss_twist_odd hχ h) (norm_gauss hχ) h 1 n

example : type_of% @polya_vinogradov_4_20 =
    type_of% @LeanLab.HelfgottMajor.PolyaVinogradov123.polya_vinogradov_4_20 := rfl

end LeanLab.HelfgottMajor.PV420Split1122

#print axioms LeanLab.HelfgottMajor.PV420Split1122.gauss_twist
#print axioms LeanLab.HelfgottMajor.PV420Split1122.norm_gauss
#print axioms LeanLab.HelfgottMajor.PV420Split1122.sum_reflect
#print axioms LeanLab.HelfgottMajor.PV420Split1122.gauss_twist_even
#print axioms LeanLab.HelfgottMajor.PV420Split1122.gauss_twist_odd
#print axioms LeanLab.HelfgottMajor.PV420Split1122.polya_vinogradov_4_20

namespace LeanLab.HelfgottMajor.PVLemmas1122
example : type_of% @pomerance_lemma3 =
    type_of% @LeanLab.HelfgottMajor.PV420Split1122.pomerance_lemma3 := rfl
end LeanLab.HelfgottMajor.PVLemmas1122

namespace LeanLab.HelfgottMajor.PVLemmas1122
example : type_of% @pomerance_sec4 =
    type_of% @LeanLab.HelfgottMajor.PV420Split1122.pomerance_sec4 := rfl
end LeanLab.HelfgottMajor.PVLemmas1122
