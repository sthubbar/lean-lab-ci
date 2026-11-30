/-
CLOUD S5, burst fable-20261129, BHP1997, unit em0-cutclosed, layer 5, stacked on em0-cutsize,
em0-plancherel, em0-kernelcut and em0-fulltail.
WIRING of the cut route under display 5.1 of page 43, P0069 Baker Harman Pintz 1997.

`Fable1129EM0Cut.leaf_prefix51_rawLower_of_full` derives the prefix form of display 5.1 for the
raw b0 from five sorried leaves. Four of them now have closed twins. This file re-runs the two
assembly bodies with the closed twins and takes the one remaining leaf, the full sum form of
page 52, as an explicit hypothesis.

* `window_cut_cost_closed`, PROVED: the one character cut cost, same statement as
  `Fable1129EM0Cut.window_cut_cost`.
* `leaf_prefix51_rawLower_of_full51`, PROVED: the full sum display 5.1 statement implies the
  prefix statement `Fable1129EM0Count.leaf_prefix51_rawLower`.
* `leaf_prefix51_rawLower_closed`: the corollary with the exact type of
  `Fable1129EM0Count.leaf_prefix51_rawLower`, CONDITIONAL ON the one open leaf
  `Fable1129EM0Cut.leaf_full51_rawLower`.

No sorry, no new definition, no new leaf. AI wrote the Lean code. Binary Goldbach is open;
nothing here changes that.
-/
import LeanLab.BHP1997.Fable1129EM0Plancherel
import LeanLab.BHP1997.Fable1129EM0KernelCut
import LeanLab.BHP1997.Fable1129EM0CutSize
import LeanLab.BHP1997.Fable1129EM0FullTail

namespace LeanLab.BHP1997.Fable1129EM0CutClosed
open Classical Complex DecompC165b LowerShortC165
open LeanLab.BHP1997.Fable1129EM0Count LeanLab.BHP1997.Fable1129EM0Cut
open scoped BigOperators
open MeasureTheory

/-- The cost of a sharp cut under display 5.1 of page 43, one character, a lab step that
P0069 Baker Harman Pintz 1997 does not have: the statement of
`Fable1129EM0Cut.window_cut_cost`, here with the closed Plancherel identity and the closed
kernel cut bound. PROVED. -/
theorem window_cut_cost_closed (q : ℕ) (χ : DirichletCharacter ℂ q) (c : ℕ → ℝ) (s : Finset ℕ)
    {N B T Y : ℝ} (hN : 0 < N) (hB : 0 ≤ B) (hT : 0 < T) (hY : 0 ≤ Y)
    (hs : ∀ m ∈ s, N < (m : ℝ) ∧ (m : ℝ) ≤ 2 * N) (hc : ∀ m ∈ s, |c m| ≤ B) (i : ℕ) :
    (∫ t in (-Y)..Y, ‖∑ m ∈ s.filter (fun m => m ≤ i), (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) ≤
      (∫ t : ℝ, ‖∑ m ∈ s, (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) +
      Real.pi * B ^ 2 * (48 * N / T ^ 3 + 2 / (N * T)) := by
  have hs0 : ∀ m ∈ s, m ≠ 0 := by
    intro m hm h
    have h1 := (hs m hm).1
    rw [h] at h1
    simp at h1
    linarith
  have hs0' : ∀ m ∈ s.filter (fun m => m ≤ i), m ≠ 0 :=
    fun m hm => hs0 m (Finset.mem_filter.mp hm).1
  have hint := prefix_integrable (s.filter (fun m => m ≤ i)) hs0' q χ c hT
  have h1 : (∫ t in (-Y)..Y, ‖∑ m ∈ s.filter (fun m => m ≤ i), (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) ≤
      ∫ t : ℝ, ‖∑ m ∈ s.filter (fun m => m ≤ i), (c m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hint (Filter.Eventually.of_forall fun t =>
      div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [Fable1129EM0Plancherel.leaf_plancherel_cauchy_closed (s.filter (fun m => m ≤ i)) hs0' q χ c hT] at h1
  rw [Fable1129EM0Plancherel.leaf_plancherel_cauchy_closed s hs0 q χ c hT]
  have h2 := mul_le_mul_of_nonneg_left (Fable1129EM0KernelCut.leaf_kernel_cut_closed q χ c s hN hB hT hs hc i)
    (div_pos Real.pi_pos hT).le
  have e : Real.pi / T * (T * (B ^ 2 * (48 * N / T ^ 3 + 2 / (N * T)))) =
      Real.pi * B ^ 2 * (48 * N / T ^ 3 + 2 / (N * T)) := by
    field_simp
  rw [mul_add, e] at h2
  exact h1.trans h2

example : type_of% @window_cut_cost_closed = type_of% @window_cut_cost := rfl

/-- Display 5.1 of page 43, P0069 Baker Harman Pintz 1997, over every prefix of the raw b0,
from the full sum form of page 52 as an explicit hypothesis. The cut cost, the tail and the
size arithmetic are the closed twins. PROVED. -/
theorem leaf_prefix51_rawLower_of_full51
    (hfull : type_of% @Fable1129EM0Cut.leaf_full51_rawLower) :
    type_of% @Fable1129EM0Count.leaf_prefix51_rawLower := by
  intro h4 h9 ε hε hε8 A' hA'
  obtain ⟨C1, hC1⟩ := @hfull h4 h9 ε hε hε8 A' hA'
  obtain ⟨C3, hC3⟩ := Fable1129EM0CutSize.leaf_cut_size_closed hε hε8 A' hA'
  refine ⟨max (max C1 C3) (max 1 (|C1| + |C3|)), fun x hx q hq1 hq2 i _ => ?_⟩
  have hx1 : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx3 : C3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxx : (1 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hCC : |C1| + |C3| ≤ max (max C1 C3) (max 1 (|C1| + |C3|)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have habs : C1 + C3 ≤ |C1| + |C3| := add_le_add (le_abs_self _) (le_abs_self _)
  have hY1 : (1 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hxx (by linarith)
  have hY : 0 < x ^ (11 / 20 + ε) := by linarith
  have hQ : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hq1.trans hq2
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hT : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) :=
    div_pos hY (mul_pos (by linarith) (by linarith))
  have hX : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A') :=
    mul_nonneg (div_nonneg hY.le (sq_nonneg _)) (Real.rpow_nonneg (Real.log_nonneg hxx) _)
  obtain ⟨B, hB0, hBb, hsz⟩ := hC3 x hx3 q hq1 hq2
  have hfull := hC1 x hx1 q hq1 hq2
  have hs : ∀ m ∈ rightInterval ε x,
      x ^ (11 / 20 + ε) < (m : ℝ) ∧ (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := by
    intro m hm
    have h := Finset.mem_Ioc.mp hm
    exact ⟨(Nat.floor_lt hY.le).mp h.1,
      (Nat.le_floor_iff (by linarith)).mp h.2⟩
  have hcost : 0 ≤ Real.pi * B ^ 2 * (48 * x ^ (11 / 20 + ε) /
        (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 3 +
      2 / (x ^ (11 / 20 + ε) * (x ^ (11 / 20 + ε) / (q * sieveQ ε x)))) := by
    have := Real.pi_pos
    positivity
  have hpt := fun χ : DirichletCharacter ℂ q =>
    window_cut_cost_closed q χ (rawLower ε x) (rightInterval ε x) hY hB0 hT hY.le hs hBb i
  have htail := Fable1129EM0FullTail.leaf_full_tail_closed q hq1 (rawLower ε x) (rightInterval ε x) hY1 hY1 hB0 hT hs hBb
    (((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter (· ≠ 1))
  have hcard : ((((Finset.univ : Finset (DirichletCharacter ℂ q)) \ excSet ε x q).filter
      (· ≠ 1)).card : ℝ) ≤ (Fintype.card (DirichletCharacter ℂ q) : ℝ) := by
    exact_mod_cast Finset.card_le_univ _
  have hcc := mul_le_mul_of_nonneg_right hcard hcost
  have hS := Finset.sum_le_sum (fun χ (_ : χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \
    excSet ε x q).filter (· ≠ 1)) => hpt χ)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hS
  rw [Finset.sum_sub_distrib] at htail
  have hfin : (C1 + C3) * ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A')) ≤ max (max C1 C3) (max 1 (|C1| + |C3|)) *
      ((x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A')) := mul_le_mul_of_nonneg_right (by linarith) hX
  linarith

/-- `Fable1129EM0Count.leaf_prefix51_rawLower` with its exact type. No sorry of its own;
CONDITIONAL ON the one open leaf `Fable1129EM0Cut.leaf_full51_rawLower`, the page 52 sentence
of P0069 Baker Harman Pintz 1997. -/
theorem leaf_prefix51_rawLower_closed : type_of% @Fable1129EM0Count.leaf_prefix51_rawLower :=
  leaf_prefix51_rawLower_of_full51 @Fable1129EM0Cut.leaf_full51_rawLower

example : type_of% @leaf_prefix51_rawLower_closed =
    type_of% @Fable1129EM0Count.leaf_prefix51_rawLower := rfl

end LeanLab.BHP1997.Fable1129EM0CutClosed
