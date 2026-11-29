import LeanLab.ExceptionalSet.SPLIT_lemma8

/-! Finite exceptional sets for the plateau identity in P0082 on pages 364 and 365.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.Task737

open U1539 BrudernPerelli1998 Finset
open scoped Classical symmDiff

/-- At a common threshold the two exceptional sets differ only on the fractional boundary. -/
theorem major_threshold_disagreement (γ δ κ T : ℝ) (N : ℕ)
    (hpos : 0 < calE γ κ N ^ (-(1 / 8 : ℝ))) (hlt : calE γ κ N ^ (-(1 / 8 : ℝ)) < 1) :
    let X := F γ N
    let P := X ^ (6 * δ)
    let Δ := calE γ κ N ^ (-(1 / 8 : ℝ))
    let W := UpJ200.DecompJ200.window γ N
    (W.filter fun n : ℕ => (∫ α in majorArcs P X,
      Sp P X α ^ 2 * (Kfun Δ α : ℂ) * eC (-(α * F γ n))).re < T) ∆
      (W.filter fun n : ℕ => (R1 P X (nu γ n) + R1 P X (nu γ n + 1)).re < T) ⊆
      W.filter fun n : ℕ => Int.fract (F γ n) < Δ ∨ 1 - Δ < Int.fract (F γ n) := by
  intro X P Δ W n hn
  rw [mem_symmDiff] at hn
  by_contra hout
  have hnW : n ∈ W := hn.elim
    (fun h => (mem_filter.mp h.1).1) (fun h => (mem_filter.mp h.1).1)
  have hoff : ¬ (Int.fract (F γ n) < Δ ∨ 1 - Δ < Int.fract (F γ n)) :=
    fun h => hout (mem_filter.mpr ⟨hnW, h⟩)
  obtain ⟨hl, hr⟩ := not_or.mp hoff
  have hid := leaf_major_identity γ δ κ N n hpos hlt (le_of_not_gt hl) (le_of_not_gt hr)
  rcases hn with ⟨hi, hc⟩ | ⟨hc, hi⟩
  · exact hc (mem_filter.mpr ⟨hnW, hid ▸ (mem_filter.mp hi).2⟩)
  · exact hi (mem_filter.mpr ⟨hnW, hid.symm ▸ (mem_filter.mp hc).2⟩)

end LeanLab.ExceptionalSet.Task737
