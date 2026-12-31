import LeanLab.LPZ2007.SPLIT_kpBound
import LeanLab.LPZ2007.Lemma61Port

open Finset Real MeasureTheory
open Classical
open scoped ArithmeticFunction.vonMangoldt

noncomputable section
namespace LeanLab.LPZ2007

/-- Helper reserved for this chat: the exact-period class is supported on the
divisors of `2^e - 1`, hence is finitely supported and summable. -/
private lemma romanov_period_summable_r7t3 (e : ℕ) (he : 1 ≤ e) :
    Summable (fun d : ℕ => if OddSqf d ∧ xi d = e then romanovTerm d else 0) := by
  let D := (2 ^ e - 1).divisors.filter (fun d => OddSqf d ∧ xi d = e)
  refine summable_of_ne_finset_zero (s := D) fun d hd => ?_
  by_cases h : OddSqf d ∧ xi d = e
  · exfalso
    apply hd
    obtain ⟨ho, hx⟩ := h
    obtain ⟨_, _, hdiv⟩ := Lemma61Port.xi_spec_sqf ho
    rw [hx] at hdiv
    have hne : 2 ^ e - 1 ≠ 0 := by
      have : 1 < 2 ^ e := Nat.one_lt_pow (by omega) (by decide)
      omega
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, hne⟩, ho, hx⟩
  · simp [h]

/-- Helper reserved for this chat: the sum over one exact period equals the
finite divisor sum. -/
private lemma romanov_period_tsum_eq_r7t3 (e : ℕ) (he : 1 ≤ e) :
    (∑' d : ℕ, if OddSqf d ∧ xi d = e then romanovTerm d else 0) =
      ∑ d ∈ (2 ^ e - 1).divisors.filter (fun d => OddSqf d ∧ xi d = e),
        fd d / e := by
  let D := (2 ^ e - 1).divisors.filter (fun d => OddSqf d ∧ xi d = e)
  rw [tsum_eq_sum (s := D) (fun d hd => ?_)]
  · refine sum_congr rfl fun d hd => ?_
    obtain ⟨ho, hx⟩ := (mem_filter.mp hd).2
    simp [romanovTerm, ho, hx]
  · by_cases h : OddSqf d ∧ xi d = e
    · exfalso
      apply hd
      obtain ⟨ho, hx⟩ := h
      obtain ⟨_, _, hdiv⟩ := Lemma61Port.xi_spec_sqf ho
      rw [hx] at hdiv
      have hne : 2 ^ e - 1 ≠ 0 := by
        have : 1 < 2 ^ e := Nat.one_lt_pow (by omega) (by decide)
        omega
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, hne⟩, ho, hx⟩
    · simp [h]

/-- LEAF: Step 1 of the proof, the convergence of the Romanov series
`∑' d, romanovTerm d`, which allows the terms to be regrouped by period. -/
theorem leaf_romanov_summable : Summable romanovTerm := by
  simpa [Lemma61] using Lemma61Port.lemma61_proved

/-- LEAF: Step 2 of the proof, identifying the finite divisor sum at each
period `e` in `1` to `4` with the corresponding class sum over all natural
numbers whose period is exactly `e`. -/
theorem leaf_romanov_finite_period_eq :
    (∑ e ∈ Icc (1 : ℕ) 4,
      ∑ d ∈ (2 ^ e - 1).divisors.filter (fun d => OddSqf d ∧ xi d = e),
        fd d / e) =
    ∑ e ∈ Icc (1 : ℕ) 4,
      ∑' d : ℕ, if OddSqf d ∧ xi d = e then romanovTerm d else 0 := by
  refine Finset.sum_congr rfl fun e he => ?_
  exact (romanov_period_tsum_eq_r7t3 e (mem_Icc.mp he).1).symm

/-- LEAF: Step 3 of the proof, splitting the sum of terms whose period is at
most four into the four exact-period classes. -/
theorem leaf_romanov_low_period_sum :
    (∑' d : ℕ, if xi d ≤ 4 then romanovTerm d else 0) =
      ∑ e ∈ Icc (1 : ℕ) 4,
        ∑' d : ℕ, if OddSqf d ∧ xi d = e then romanovTerm d else 0 := by
  have hsum_e : ∀ e ∈ Icc (1 : ℕ) 4,
      Summable (fun d : ℕ => if OddSqf d ∧ xi d = e then romanovTerm d else 0) :=
    fun e he => romanov_period_summable_r7t3 e (mem_Icc.mp he).1
  rw [← Summable.tsum_finsetSum hsum_e]
  refine tsum_congr fun d => ?_
  by_cases ho : OddSqf d
  · have hpos : 1 ≤ xi d := (Lemma61Port.xi_spec_sqf ho).1
    by_cases hle : xi d ≤ 4
    · rw [ite_eq_left hle]
      rw [Finset.sum_eq_single (xi d)]
      · simp [ho]
      · intro b hb hne
        have hxb : xi d ≠ b := fun h => hne h.symm
        simp [ho, hxb]
      · intro hnot
        exact absurd (mem_Icc.mpr ⟨hpos, hle⟩) hnot
    · rw [ite_eq_right hle]
      refine symm (Finset.sum_eq_zero fun e he => ?_)
      have hxe : xi d ≠ e := by
        have := (mem_Icc.mp he).2
        omega
      simp [ho, hxe]
  · have hz : romanovTerm d = 0 := by simp [romanovTerm, ho]
    simp [ho, hz]

/-- LEAF: Step 4 of the proof, splitting the convergent Romanov series into
the terms with period at most four and the tail with period greater than
four. -/
theorem leaf_romanov_tsum_split_at_four (hsum : Summable romanovTerm) :
    (∑' d : ℕ, romanovTerm d) =
      (∑' d : ℕ, if xi d ≤ 4 then romanovTerm d else 0) +
        ∑' d : ℕ, if 4 < xi d then romanovTerm d else 0 := by
  have h₁ : Summable (fun d : ℕ => if xi d ≤ 4 then romanovTerm d else 0) := by
    apply (hsum.indicator {d : ℕ | xi d ≤ 4}).congr
    intro d
    by_cases h : xi d ≤ 4 <;> simp [h, Set.indicator_of_mem, Set.indicator_of_notMem]
  have h₂ : Summable (fun d : ℕ => if 4 < xi d then romanovTerm d else 0) := by
    apply (hsum.indicator {d : ℕ | 4 < xi d}).congr
    intro d
    by_cases h : 4 < xi d <;> simp [h, Set.indicator_of_mem, Set.indicator_of_notMem]
  rw [← h₁.tsum_add h₂]
  exact tsum_congr fun d => by by_cases hd : xi d ≤ 4 <;> simp [hd, lt_of_not_ge]

/-- Assembly of the four leaves into the period decomposition identity. -/
theorem leaf_romanov_period_decomposition_split :
    (∑' d : ℕ, romanovTerm d) =
      (∑ e ∈ Icc (1 : ℕ) 4,
        ∑ d ∈ (2 ^ e - 1).divisors.filter (fun d => OddSqf d ∧ xi d = e),
          fd d / e) +
        ∑' d : ℕ, if 4 < xi d then romanovTerm d else 0 := by
  have hsum : Summable romanovTerm := leaf_romanov_summable
  rw [leaf_romanov_tsum_split_at_four hsum, leaf_romanov_low_period_sum,
    ← leaf_romanov_finite_period_eq]

end LeanLab.LPZ2007
