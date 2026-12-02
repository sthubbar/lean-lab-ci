import LeanLab.ExceptionalSet.Feed1122LeafOddMoment
import LeanLab.ExceptionalSet.Lemma9Proved1129
import LeanLab.ExceptionalSet.SPLIT_lemma9

/-!
Brudern and Perelli 1998, page 367 display 30 and page 369.
https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task752

open LeanLab.ExceptionalSet.U1539

/-- Display 30 on the sealed closed window. -/
theorem leaf_odd_moment_proved : type_of% @leaf_odd_moment_of_leaves := by
  classical
  intro γ h1 h2
  obtain ⟨δ₀, hδ₀, hm⟩ :=
    Task736.parity_moment_closed_of_lemma10 KaracubaSplit.lemma10_proved γ h1 h2
  refine ⟨δ₀, hδ₀, fun δ hδ hδsmall => ?_⟩
  obtain ⟨κ₀, hκ₀, hm⟩ := hm δ hδ hδsmall
  refine ⟨κ₀, hκ₀, fun κ hκ hκsmall => ?_⟩
  obtain ⟨B, hB, N₀, hm⟩ := hm κ hκ hκsmall
  refine ⟨B, hB, N₀, fun N hN => ?_⟩
  have hmoment := hm N hN 1 (Or.inr rfl)
  have hparity (n : ℕ) : Even (nu γ n + 1) ↔ ¬ Even (nu γ n) := Int.even_add_one
  simpa only [hparity, sub_add_cancel] using hmoment


/-- The good part of display 30 on the sealed closed window. -/
theorem leaf_odd_good_moment_proved : type_of% @leaf_odd_good_moment := by
  classical
  intro γ h1 h2
  obtain ⟨δ₀, hδ₀, hm⟩ := leaf_odd_moment_proved γ h1 h2
  refine ⟨δ₀, hδ₀, fun δ hδ hδsmall => ?_⟩
  obtain ⟨κ₀, hκ₀, hm⟩ := hm δ hδ hδsmall
  refine ⟨κ₀, hκ₀, fun κ hκ hκsmall => ?_⟩
  obtain ⟨B, hB, N₀, hm⟩ := hm κ hκ hκsmall
  refine ⟨B, hB, N₀, fun N hN => ?_⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => sq_nonneg _)).trans (hm N hN)


/-- The localization assertion from Lemma 9 with the height bound omitted. -/
theorem leaf_gap_core_proved : type_of% @leaf_gap_core := by
  intro γ h1 h2
  obtain ⟨δ₀, hδ₀, hloc⟩ := KaracubaSplit.lemma9_proved γ h1 h2
  refine ⟨δ₀, hδ₀, fun δ hδ hδsmall => ?_⟩
  obtain ⟨κ, hκ, N₀, hloc⟩ := hloc δ hδ hδsmall
  refine ⟨κ, hκ, N₀, fun N hN α hα hlarge => ?_⟩
  obtain ⟨h, _, hgap⟩ := hloc N hN α hα hlarge
  exact ⟨h, hgap⟩

end LeanLab.ExceptionalSet.Task752
