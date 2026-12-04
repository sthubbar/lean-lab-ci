/-
AI wrote the Lean code. FREE-nv-7 task6019, 2026-12-04.
Source: Song 2020, https://arxiv.org/pdf/2012.06322, Section 3, Lemma 3.
SPLIT of `State1562.song_lemma3`, statement `Lemma3 (7 / 8)`.

The assembly route is `State1562.lemma3_of_arc_estimates648`, already proved with no
sorry: it derives `Lemma3 (7 / 8)` from a major arc asymptotic and a minor arc
supremum bound on a measurable arc family. This file splits exactly those two analytic
inputs into two LEAF lemmas over the explicit arc family `majorArcSetF6019`, and the
assembly `song_lemma3_F6019` has statement `Lemma3 (7 / 8)` character for character
and no sorry. Binary Goldbach is open.
-/
import LeanLab.Song2020.State1562

namespace LeanLab.Song2020.DecompF6019

open LeanLab.Song2020 LeanLab.Song2020.State1562

noncomputable section

/-- The major arc set for the split: the measurable set where the cosine of
`2 * pi * n * α` is nonnegative. A non-Prop definition, so the seal is unaffected. -/
def majorArcSetF6019 (n : ℕ) (y : ℝ) : Set ℝ :=
  {α | 0 ≤ Real.cos (2 * Real.pi * (n : ℝ) * α)}

/-- The major arc set is measurable: a continuous function of α compared with a constant. -/
theorem majorArcSetF6019_measurable (n : ℕ) (y : ℝ) :
    MeasurableSet (majorArcSetF6019 n y) := by
  unfold majorArcSetF6019
  have hcos : Measurable (fun α : ℝ => Real.cos (2 * Real.pi * (n : ℝ) * α)) := by
    fun_prop
  exact measurableSet_le measurable_const hcos

/-- LEAF: the major arc asymptotic. Step one of the circle method argument: on the
major arc set, the cubic integral of g times e of minus n alpha equals the main term
plus an error at most A times y squared over log to the fourth n, for odd n and
n to the 7/8 at most y at most n/3. This is strictly easier than the target because
it is restricted to one measurable subset of the unit interval. -/
theorem major_arc_asymptotic_F6019 :
    ∃ A : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, Odd n → N₀ ≤ n → ∀ y : ℝ,
      (n : ℝ) ^ ((7 : ℝ) / 8) ≤ y → y ≤ (n : ℝ) / 3 →
      ‖(∫ α in majorArcSetF6019 n y ∩ Set.Ioc (0 : ℝ) 1,
        gS n y α ^ 3 * eC (-(n * α))) - (mainTerm n y : ℂ)‖ ≤
        A * (y ^ 2 / Real.log n ^ 4) := by
  sorry

/-- LEAF: the minor arc supremum bound. Step two of the circle method argument: off
the major arc set, the prime exponential sum g is at most B times y over log to the
fourth n, uniformly in alpha, for odd n and n to the 7/8 at most y at most n/3.
This is strictly easier than the target because it bounds g itself, not its cubic
integral, and only off one measurable subset. -/
theorem minor_arc_bound_F6019 :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ N₀ : ℕ, ∀ n : ℕ, Odd n → N₀ ≤ n → ∀ y : ℝ,
      (n : ℝ) ^ ((7 : ℝ) / 8) ≤ y → y ≤ (n : ℝ) / 3 →
      ∀ α ∈ (majorArcSetF6019 n y)ᶜ ∩ Set.Ioc (0 : ℝ) 1,
        ‖gS n y α‖ ≤ B * (y / Real.log n ^ 4) := by
  sorry

/-- Assembly of `song_lemma3` from the two leaves. The statement after the name is the
exact target copied character for character. The proof is the already proved
`lemma3_of_arc_estimates648` fed with the two leaves; no sorry. -/
theorem song_lemma3_F6019 : Lemma3 (7 / 8) := by
  obtain ⟨A, NA, hA⟩ := major_arc_asymptotic_F6019
  obtain ⟨B, hB0, NB, hB⟩ := minor_arc_bound_F6019
  exact lemma3_of_arc_estimates648 majorArcSetF6019
    (fun n y => majorArcSetF6019_measurable n y) A B hB0 (max NA NB)
    (fun n hn hnN y hy hy3 => hA n hn (le_trans (le_max_left NA NB) hnN) y hy hy3)
    (fun n hn hnN y hy hy3 => hB n hn (le_trans (le_max_right NA NB) hnN) y hy hy3)

end

end LeanLab.Song2020.DecompF6019

#print axioms LeanLab.Song2020.DecompF6019.majorArcSetF6019_measurable
#print axioms LeanLab.Song2020.DecompF6019.major_arc_asymptotic_F6019
#print axioms LeanLab.Song2020.DecompF6019.minor_arc_bound_F6019
#print axioms LeanLab.Song2020.DecompF6019.song_lemma3_F6019
