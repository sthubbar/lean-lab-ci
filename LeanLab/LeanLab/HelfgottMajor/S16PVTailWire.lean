import Mathlib
import LeanLab.HelfgottMajor.PV420Split1122
import LeanLab.HelfgottMajor.PVEvenWire1122
import LeanLab.HelfgottMajor.PVOddChainWire1122
import LeanLab.HelfgottMajor.PVCotTail1122
import LeanLab.HelfgottMajor.PVOddLarge1122
import LeanLab.HelfgottMajor.PolyaVinogradov123

/-!
Route burst S16, FABLE RESET BURST fable-20261129, tag frontier-rewire.
Repair copy of `PVTailWire1122.lean`, content of origin/main dccd9f163, same as commit d8ede3937,
under the new namespace `S16PVTailWire`. P0014 page 36 display 4.20, the Polya Vinogradov bound
of Pomerance 2011 Theorem 1, quoted through Frolenkov arXiv 1107.0381.

Why a copy: on main dccd9f163 the existing `PVTailWire1122` cannot build, because its import
`PV420Wire1122` imports `PVLemmasWire1122`, which opens the namespace `PVLemmas1122` and uses
`PV420Split1122` and `PolyaVinogradov123` without importing them. Those names used to arrive
through `PVCosLower1122`, whose import of `PVLemmas1122` was removed when the LEAFs of
`PVLemmas1122` and `PV420Split1122` were closed in place. Existing files cannot be edited.

Two adaptations, nothing else changes:
1. the imports name the five modules actually used, and not `PV420Wire1122`;
2. Lemma 3 and Section 4 of Pomerance are taken from `PV420Split1122.pomerance_lemma3` and
   `PV420Split1122.pomerance_sec4`, which main dccd9f163 proves in place, instead of the twins
   in the unbuildable `PVLemmasWire1122`.
No new sorry; what remains open under this file is the set of smaller LEAFs of `PVTailAbel1122`,
`PVCotTail1122` and `PVOddLarge1122`, exactly as for `PVTailWire1122`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16PVTailWire

open Real Finset
open LeanLab.HelfgottMajor.PVEvenTrunc1122 (norm_gauss_inv cot_head)
open LeanLab.HelfgottMajor.PVCases1122 (interval_le_two_initial even_initial)

/-- Assembly: exactly `PVCases1122.even_truncated`, from the PROVED twin of `cot_identity`, the PROVED `cot_head`
and `PVCotTail1122.cot_tail`, the S75 split of the HARD LEAF `PVEvenTrunc1122.cot_tail`. -/
theorem even_truncated {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) (heven : χ (-1) = 1) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ K : ℕ,
      ‖∑ m ∈ range K, χ (m : ZMod q)‖ ≤
        sqrt q / π * ∑ j ∈ Icc 1 H, |sin (j * (2 * π * K / q))| / j +
        (1 / π ^ 2 * sqrt q * log q + 2 / π ^ 2 * sqrt q * log (log q) + 3 / 4 * sqrt q -
          2 / π ^ 2 * sqrt q * (log H + eulerMascheroniConstant + log 2 + 3 / H)) := by
  obtain ⟨H, hH, hHq, htail⟩ := LeanLab.HelfgottMajor.PVCotTail1122.cot_tail χ hχ hq heven
  refine ⟨H, hH, fun K => ?_⟩
  have h1 := LeanLab.HelfgottMajor.PVEvenWire1122.initial_le_cot_sum χ hχ hq heven K
  have h2 := cot_head χ hχ hq heven H hH hHq K
  have h3 := htail K
  have hsplit := (sum_filter_add_sum_filter_not univ
    (fun h : ZMod q => h.val ≤ H ∨ q - H ≤ h.val)
    (fun h : ZMod q => χ⁻¹ h *
        ((cot (π * (h.val : ℝ) / q) * sin (2 * π * K * (h.val : ℝ) / q) : ℝ) : ℂ)))
  have htri := norm_add_le
    (∑ h ∈ univ.filter (fun h : ZMod q => h.val ≤ H ∨ q - H ≤ h.val), χ⁻¹ h *
        ((cot (π * (h.val : ℝ) / q) * sin (2 * π * K * (h.val : ℝ) / q) : ℝ) : ℂ))
    (∑ h ∈ univ.filter (fun h : ZMod q => ¬ (h.val ≤ H ∨ q - H ≤ h.val)), χ⁻¹ h *
        ((cot (π * (h.val : ℝ) / q) * sin (2 * π * K * (h.val : ℝ) / q) : ℝ) : ℂ))
  rw [hsplit] at htri
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hd : 0 < 2 * sqrt (q : ℝ) := by positivity
  have hdiv := div_le_div_of_nonneg_right htri hd.le
  rw [add_div] at hdiv
  linarith

example : type_of% @even_truncated =
    type_of% @LeanLab.HelfgottMajor.PVCases1122.even_truncated := rfl


/-- Assembly: exactly `PV420Split1122.pomerance_even_case`, from `interval_le_two_initial`,
`even_initial` and the wired `even_truncated` above. -/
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
  have htr := even_truncated χ hχ hq heven
  have a := even_initial χ hL3 htr (N + 1)
  have b := even_initial χ hL3 htr M
  have c := interval_le_two_initial χ M N
  have e : 2 * (1 / π ^ 2 * sqrt q * log q + 2 / π ^ 2 * sqrt q * log (log q) + 3 / 4 * sqrt q) =
      2 / π ^ 2 * sqrt q * log q + 4 / π ^ 2 * sqrt q * log (log q) + 3 / 2 * sqrt q := by ring
  linarith

example : type_of% @pomerance_even_case =
    type_of% @LeanLab.HelfgottMajor.PV420Split1122.pomerance_even_case := rfl

/-- Assembly: exactly `PVCases1122.odd_truncated`. For q ≤ 1000, H = (q-1)/2 with
`odd_full_bound` and `remainder_ge_one`; for q > 1000, `PVOddLarge1122.odd_truncated_large`, the S75 split of the HARD LEAF. -/
theorem odd_truncated {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq7 : 7 ≤ q) (hodd : χ (-1) ≠ 1) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ M N : ℕ,
      ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ ≤
        sqrt q / π * ∑ m ∈ Icc 1 H,
          |cos (m * (2 * π * M / q)) - cos (m * (2 * π * (N + 1) / q))| / m +
        (1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q -
          sqrt q / π * (log H + eulerMascheroniConstant + log 2 + 3 / H)) := by
  by_cases hQ : q ≤ 1000
  · refine ⟨(q - 1) / 2, by omega, fun M N => ?_⟩
    have a := LeanLab.HelfgottMajor.PVOddChainWire1122.odd_full_bound χ hχ hq7 hodd M N
    have b := LeanLab.HelfgottMajor.PVOddTrunc1122.remainder_ge_one hq7 hQ
    linarith
  · exact LeanLab.HelfgottMajor.PVOddLarge1122.odd_truncated_large χ hχ (by omega) hodd

example : type_of% @odd_truncated =
    type_of% @LeanLab.HelfgottMajor.PVCases1122.odd_truncated := rfl


/-- Assembly: exactly `PV420Split1122.pomerance_odd_case`, P0014 page 36 display 4.20 odd case,
from `PVCases1122.odd_from_truncated`, the wired `odd_truncated` above for q at least 7, and
the PROVED `odd_small` below 7. Rests only on `PVOddLarge1122.odd_truncated_large`. -/
theorem pomerance_odd_case {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1)
    (hS4 : ∀ (α β : ℝ) (n : ℕ), 1 ≤ n → ∑ m ∈ Icc 1 n, |cos (m * α) - cos (m * β)| / m <
      log n + eulerMascheroniConstant + log 2 + 3 / n)
    (hG : ∀ n : ZMod q, χ⁻¹ n * gaussSum χ ZMod.stdAddChar = ∑ x : ZMod q, χ x *
      ((ZMod.stdAddChar (n * x) - ZMod.stdAddChar (-(n * x))) / 2))
    (hτ : ‖gaussSum χ ZMod.stdAddChar‖ = sqrt q)
    (hodd : χ (-1) ≠ 1) (M N : ℕ) :
    ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ ≤
      1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q :=
  if h7 : 7 ≤ q then
    LeanLab.HelfgottMajor.PVCases1122.odd_from_truncated χ hS4
      (odd_truncated χ hχ h7 hodd) M N
  else LeanLab.HelfgottMajor.PVOddSmall1122.odd_small χ hχ hq (by omega) hodd M N

example : type_of% @pomerance_odd_case =
    type_of% @LeanLab.HelfgottMajor.PV420Split1122.pomerance_odd_case := rfl


open Real Finset

/-- P0014 page 36 display 4.20, exactly the sealed `PolyaVinogradov123.polya_vinogradov_4_20`,
resting on the S75 splits `PVCotTail1122.cot_tail` and `PVOddLarge1122.odd_truncated_large`. -/
theorem polya_vinogradov_4_20 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) :
    (⨆ n : ℕ, ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖) ≤
      if χ (-1) = 1 then
        2 / π ^ 2 * sqrt q * log q + 4 / π ^ 2 * sqrt q * log (log q) + 3 / 2 * sqrt q
      else
        1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q := by
  refine ciSup_le fun n => ?_
  split_ifs with h
  · exact pomerance_even_case χ hχ hq
      LeanLab.HelfgottMajor.PV420Split1122.pomerance_lemma3
      (LeanLab.HelfgottMajor.PV420Split1122.gauss_twist_even hχ h)
      (LeanLab.HelfgottMajor.PV420Split1122.norm_gauss hχ) h 1 n
  · exact pomerance_odd_case χ hχ hq
      LeanLab.HelfgottMajor.PV420Split1122.pomerance_sec4
      (LeanLab.HelfgottMajor.PV420Split1122.gauss_twist_odd hχ h)
      (LeanLab.HelfgottMajor.PV420Split1122.norm_gauss hχ) h 1 n

example : type_of% @polya_vinogradov_4_20 =
    type_of% @LeanLab.HelfgottMajor.PolyaVinogradov123.polya_vinogradov_4_20 := rfl

/-- Pomerance 2011, Integers 11A, Article 19, Theorem 1, page 3, for every interval [M, N] of
natural numbers. Repair copy of `PomeranceThm1_1122.pomerance_theorem_1`, file
PomeranceThm1_1122.lean of origin/main dccd9f163, whose import `PVTailWire1122` does not build
there. Rests on the LEAFs of `PVTailAbel1122`, `PVCotTail1122` and `PVOddLarge1122`. -/
theorem pomerance_theorem_1 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 1 < q) (M N : ℕ) :
    ‖∑ m ∈ Icc M N, χ (m : ZMod q)‖ ≤
      if χ (-1) = 1 then
        2 / π ^ 2 * sqrt q * log q + 4 / π ^ 2 * sqrt q * log (log q) + 3 / 2 * sqrt q
      else
        1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q := by
  split_ifs with h
  · exact pomerance_even_case χ hχ (by omega)
      LeanLab.HelfgottMajor.PV420Split1122.pomerance_lemma3
      (LeanLab.HelfgottMajor.PV420Split1122.gauss_twist_even hχ h)
      (LeanLab.HelfgottMajor.PV420Split1122.norm_gauss hχ) h M N
  · exact pomerance_odd_case χ hχ (by omega)
      LeanLab.HelfgottMajor.PV420Split1122.pomerance_sec4
      (LeanLab.HelfgottMajor.PV420Split1122.gauss_twist_odd hχ h)
      (LeanLab.HelfgottMajor.PV420Split1122.norm_gauss hχ) h M N

end LeanLab.HelfgottMajor.S16PVTailWire

#print axioms LeanLab.HelfgottMajor.S16PVTailWire.even_truncated
#print axioms LeanLab.HelfgottMajor.S16PVTailWire.pomerance_even_case
#print axioms LeanLab.HelfgottMajor.S16PVTailWire.odd_truncated
#print axioms LeanLab.HelfgottMajor.S16PVTailWire.pomerance_odd_case
#print axioms LeanLab.HelfgottMajor.S16PVTailWire.polya_vinogradov_4_20
#print axioms LeanLab.HelfgottMajor.S16PVTailWire.pomerance_theorem_1
