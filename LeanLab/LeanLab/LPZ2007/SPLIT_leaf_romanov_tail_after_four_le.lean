import LeanLab.LPZ2007.SPLIT_kpBound

open Finset Real MeasureTheory
open Classical
open scoped ArithmeticFunction.vonMangoldt

noncomputable section
namespace LeanLab.LPZ2007

private lemma romanov_tail_four_split_five_z8r3k :
    (∑' d : ℕ, if 4 < xi d then romanovTerm d else 0) =
      (∑ d ∈ (2 ^ 5 - 1).divisors.filter (fun d => OddSqf d ∧ xi d = 5),
        fd d / 5) +
        ∑' d : ℕ, if 5 < xi d then romanovTerm d else 0 := by
  let A (e : ℕ) := ∑ d ∈ (2 ^ e - 1).divisors.filter (fun d => OddSqf d ∧ xi d = e),
    fd d / e
  have h4 := romanov_period_decomposition780 4
  have h5 := romanov_period_decomposition780 5
  have hIcc : Icc (1 : ℕ) 5 = insert 5 (Icc (1 : ℕ) 4) := by decide
  have hsum : (∑ e ∈ Icc (1 : ℕ) 5, A e) = (∑ e ∈ Icc (1 : ℕ) 4, A e) + A 5 := by
    rw [hIcc, Finset.sum_insert (by decide)]
    ring
  change (∑' d : ℕ, if 4 < xi d then romanovTerm d else 0) = A 5 +
      ∑' d : ℕ, if 5 < xi d then romanovTerm d else 0
  rw [hsum] at h5
  linarith

/-- LEAF: Step 1 of the proof: separate the exact period five row from the
remaining terms whose period is greater than five. -/
theorem leaf_romanov_period_five_split_e1649e6c :
    (∑' d : ℕ, if 4 < xi d then romanovTerm d else 0) ≤
      (∑ d ∈ (2 ^ 5 - 1).divisors.filter (fun d => OddSqf d ∧ xi d = 5),
        fd d / 5) +
        ∑' d : ℕ, if 5 < xi d then romanovTerm d else 0 := by
  exact le_of_eq romanov_tail_four_split_five_z8r3k

private lemma romanov_period_five_sum_z8r3k :
    (∑ d ∈ (2 ^ 5 - 1).divisors.filter (fun d => OddSqf d ∧ xi d = 5),
      fd d / 5) = 1 / 145 := by
  have horder {d e : ℕ} (he : 0 < e) (hpow : (2 : ZMod d) ^ e = 1)
      (hmin : ∀ j : Fin e, 0 < j.val → (2 : ZMod d) ^ j.val ≠ 1) : xi d = e := by
    unfold xi
    rw [orderOf_eq_iff he]
    exact ⟨hpow, fun m hm hpos => hmin ⟨m, hm⟩ hpos⟩
  have hx1 : xi 1 = 1 := xi_one
  have hx31 : xi 31 = 5 := horder (by decide) (by decide) (by decide)
  have ho1 : OddSqf 1 := oddSqf_one
  have ho31 : OddSqf 31 := ⟨by decide, (by decide : Nat.Prime 31).squarefree⟩
  have hf1 : fd 1 = 1 := fd_one
  have hf (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) : fd p = 1 / ((p : ℝ) - 2) := by
    simp [fd, hp.primeFactors, filter_singleton, hp2]
  have hf31 : fd 31 = 1 / 29 := by
    convert hf 31 (by decide) (by decide) using 1 <;> norm_num
  have hd31 : (31 : ℕ).divisors = {1, 31} := by decide
  rw [show (2 ^ 5 - 1 : ℕ) = 31 by decide, hd31]
  norm_num [Finset.sum_insert, filter_insert, filter_singleton,
    ho1, ho31, hx1, hx31, hf1, hf31]

/-- LEAF: Step 2 of the proof: evaluate the finite period five row as 1/145,
with the modulus 31 supplying its only nonzero term. -/
theorem leaf_romanov_period_five_sum_e1649e6c :
    (∑ d ∈ (2 ^ 5 - 1).divisors.filter (fun d => OddSqf d ∧ xi d = 5),
      fd d / 5) = 1 / 145 := by
  exact romanov_period_five_sum_z8r3k

/-- LEAF: Step 3 of the proof: bound the remaining mass with period greater
than five by 85943/435000. -/
theorem leaf_romanov_tail_after_five_le_e1649e6c :
    (∑' d : ℕ, if 5 < xi d then romanovTerm d else 0) ≤ 85943 / 435000 := by
  sorry

/-- CONDITIONAL ON the three LEAF sorries above. Assembly of the three
leaves into the bound after period four. -/
theorem leaf_romanov_tail_after_four_le_split :
    (∑' d : ℕ, if 4 < xi d then romanovTerm d else 0) ≤ 3067 / 15000 := by
  calc
    _ ≤ (∑ d ∈ (2 ^ 5 - 1).divisors.filter (fun d => OddSqf d ∧ xi d = 5),
        fd d / 5) + ∑' d : ℕ, if 5 < xi d then romanovTerm d else 0 :=
      leaf_romanov_period_five_split_e1649e6c
    _ = 1 / 145 + ∑' d : ℕ, if 5 < xi d then romanovTerm d else 0 := by
      rw [leaf_romanov_period_five_sum_e1649e6c]
    _ ≤ 1 / 145 + 85943 / 435000 := by
      linarith [leaf_romanov_tail_after_five_le_e1649e6c]
    _ = 3067 / 15000 := by norm_num

end LeanLab.LPZ2007
