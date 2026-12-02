/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Eq33RouteD

namespace LeanLab.KumchevLiu2007.BlockSplit628

open scoped BigOperators Classical

/-- P0088 page 12 Case 3 of display 42. Convert the two ordered
divisor sums into a rectangle of factors and retain the divisibility
condition in the n sum. This permits the same cuts for every n. -/
theorem case_three_swap (T R S : Finset ℕ) (hT : ∀ n ∈ T, n ≠ 0)
    (hR : ∀ e ∈ R, 0 < e) (F : ℕ → ℕ → ℕ → ℂ) :
    (∑ e ∈ R, ∑ f ∈ S, ∑ n ∈ T.filter (fun n => e ∣ n ∧ f ∣ n / e), F n e f) =
      ∑ n ∈ T, ∑ e ∈ n.divisors.filter (fun e => e ∈ R),
        ∑ f ∈ (n / e).divisors.filter (fun f => f ∈ S), F n e f := by
  calc
    _ = ∑ e ∈ R, ∑ n ∈ T, ∑ f ∈ S, if e ∣ n ∧ f ∣ n / e then F n e f else 0 := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun e _ => Finset.sum_comm)
    _ = ∑ n ∈ T, ∑ e ∈ R, ∑ f ∈ S, if e ∣ n ∧ f ∣ n / e then F n e f else 0 :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hR' : n.divisors.filter (fun e => e ∈ R) = R.filter (fun e => e ∣ n) := by
        ext e
        simp only [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨fun ⟨⟨hd, _⟩, he⟩ => ⟨he, hd⟩, fun ⟨he, hd⟩ => ⟨⟨hd, hT n hn⟩, he⟩⟩
      rw [hR', Finset.sum_filter]
      refine Finset.sum_congr rfl fun e he => ?_
      by_cases he' : e ∣ n
      · simp only [he', true_and, ite_true]
        have hne : 0 < n / e := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (hT n hn)) he') (hR e he)
        have hEq : (n / e).divisors.filter (fun f => f ∈ S) = S.filter (fun f => f ∣ n / e) := by
          ext f
          simp only [Finset.mem_filter, Nat.mem_divisors]
          exact ⟨fun ⟨⟨hd, _⟩, hf⟩ => ⟨hf, hd⟩, fun ⟨hf, hd⟩ => ⟨⟨hd, hne.ne'⟩, hf⟩⟩
        rw [hEq, Finset.sum_filter]
      · simp [he']

end LeanLab.KumchevLiu2007.BlockSplit628
