/-
Kumchev and Liu 2007, arXiv 0801.0130.
Liu and Zhan 1997, On a theorem of Hua, Archiv der Mathematik 69.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.QuadraticEnergy674

namespace LeanLab.KumchevLiu2007.BlockSplit628

open scoped BigOperators

/-- Liu and Zhan 1997 page 382 after display 13, used in P0088 page 10
Lemma 3.2. Write a finite symmetric pair sum on the positive indices
as the diagonal plus twice the sum over positive differences. -/
theorem type_two_symmetric_shift_split (K : ℕ) (F : ℕ → ℕ → ℝ)
    (hF : ∀ a b, F a b = F b a) (hF0 : ∀ n, F 0 n = 0) :
    (∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc 1 K, F a b) =
      (∑ n ∈ Finset.Icc 1 K, F n n) +
        2 * ∑ r ∈ Finset.Icc 1 K, ∑ n ∈ Finset.Icc 1 K,
          if n + r ≤ K then F (n + r) n else 0 := by
  let S := Finset.Icc 1 K
  let T := Finset.range (K + 1)
  have hST : S ⊆ T := by
    intro n hn
    exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).2; omega)
  have hZ (n : ℕ) (ht : n ∈ T) (hs : n ∉ S) : n = 0 := by
    have hT := Finset.mem_range.mp ht
    simp only [S, Finset.mem_Icc, not_and_or] at hs
    omega
  have hPairs : (∑ a ∈ S, ∑ b ∈ S, F a b) = ∑ a ∈ T, ∑ b ∈ T, F a b := by
    calc
      _ = ∑ a ∈ S, ∑ b ∈ T, F a b := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_subset hST ?_)
        intro b hb hbs
        rw [hZ b hb hbs, hF]
        exact hF0 _
      _ = _ := by
        refine Finset.sum_subset hST ?_
        intro a ha has
        simp [hZ a ha has, hF0]
  have hDiag : (∑ a ∈ T, F a a) = ∑ a ∈ S, F a a := by
    symm
    exact Finset.sum_subset hST fun a ha has => by rw [hZ a ha has, hF0]
  have hRS : S ⊆ Finset.Icc 1 (K + 1) := Finset.Icc_subset_Icc_right (by omega)
  have hOuter :
      (∑ r ∈ Finset.Icc 1 (K + 1), ∑ n ∈ Finset.range (K + 1 - r), F n (n + r)) =
        ∑ r ∈ S, ∑ n ∈ Finset.range (K + 1 - r), F n (n + r) := by
    symm
    refine Finset.sum_subset hRS ?_
    intro r hr hrs
    have h := Finset.mem_Icc.mp hr
    have h' : r = K + 1 := by
      by_contra hneq
      exact hrs (Finset.mem_Icc.mpr ⟨h.1, by omega⟩)
    simp [h']
  have hInner (r : ℕ) (hr : r ∈ S) :
      (∑ n ∈ Finset.range (K + 1 - r), F n (n + r)) =
        ∑ n ∈ S, if n + r ≤ K then F (n + r) n else 0 := by
    rw [← Finset.sum_filter]
    have hSub : S.filter (fun n => n + r ≤ K) ⊆ Finset.range (K + 1 - r) := by
      intro n hn
      have hh := (Finset.mem_filter.mp hn).2
      exact Finset.mem_range.mpr (by omega)
    calc
      _ = ∑ n ∈ S.filter (fun n => n + r ≤ K), F n (n + r) := by
        symm
        refine Finset.sum_subset hSub ?_
        intro n hn hns
        have hh := Finset.mem_range.mp hn
        have hn0 : n = 0 := by
          by_contra hne
          exact hns (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        rw [hn0, hF0]
      _ = _ := Finset.sum_congr rfl (fun n _ => hF n (n + r))
  rw [hPairs]
  unfold T
  rw [Task674.sum_symmetric_pairs_by_gap F (K + 1) hF, hDiag, hOuter]
  rw [Finset.sum_congr rfl hInner]

end LeanLab.KumchevLiu2007.BlockSplit628
