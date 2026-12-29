import LeanLab.GoldbachAverage.Decomp124b

/-!
Split of `thin_rich_approximation` in `GoldbachAverage.Decomp124b`.
The rich even integers are separated by whether four divides them. Each part gets its own
prime set with the same sparse counting bound and a missed-rich bound on that part, and the
assembly fills the rest by the union of the two prime sets.
-/

noncomputable section
namespace LeanLab.GoldbachAverage.Decomp124b
open Classical Filter Set
open Decomp124 State124

/-- LEAF. Missed-rich estimate on the rich even integers divisible by four.
For positive gamma and delta there are a positive constant kappa and a set of primes P
with eventual prime count at most kappa times the square root of x and with the number
of rich even integers up to x divisible by four that lack a representation from P at
most delta times x. -/
theorem thin_rich_class_div4 (γ δ : ℝ) (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ (κ : ℝ) (P : Set ℕ), 0 < κ ∧ (∀ p ∈ P, Nat.Prime p) ∧
      ∀ᶠ x : ℝ in atTop,
        (count P x : ℝ) ≤ κ * Real.sqrt x ∧
        (((Finset.range (⌊x⌋₊ + 1)).filter fun n =>
            n ∈ richEven γ ∧ 4 ∣ n ∧
              ¬ ∃ p ∈ P, ∃ q ∈ P, p + q = n).card : ℝ) ≤ δ * x := by
  sorry

/-- LEAF. Missed-rich estimate on the rich even integers not divisible by four.
For positive gamma and delta there are a positive constant kappa and a set of primes P
with eventual prime count at most kappa times the square root of x and with the number
of rich even integers up to x not divisible by four that lack a representation from P
at most delta times x. -/
theorem thin_rich_class_not_div4 (γ δ : ℝ) (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ (κ : ℝ) (P : Set ℕ), 0 < κ ∧ (∀ p ∈ P, Nat.Prime p) ∧
      ∀ᶠ x : ℝ in atTop,
        (count P x : ℝ) ≤ κ * Real.sqrt x ∧
        (((Finset.range (⌊x⌋₊ + 1)).filter fun n =>
            n ∈ richEven γ ∧ ¬ 4 ∣ n ∧
              ¬ ∃ p ∈ P, ∃ q ∈ P, p + q = n).card : ℝ) ≤ δ * x := by
  sorry

/-- Assembly. Take the union of the two prime sets and add the two constants. The union
still satisfies the square root counting bound with the sum of the constants. Any rich
even integer missed by the union is divisible by four and missed by the first set, or not
divisible by four and missed by the second set, so the missed-rich count is at most the
sum of the two class counts. Applying both leaves at delta over two gives delta times x. -/
theorem thin_rich_approximation_split (γ δ : ℝ) (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ (κ : ℝ) (P : Set ℕ), 0 < κ ∧ (∀ p ∈ P, Nat.Prime p) ∧
      ∀ᶠ x : ℝ in atTop,
        (count P x : ℝ) ≤ κ * Real.sqrt x ∧ (missedRich P γ x : ℝ) ≤ δ * x := by
  classical
  obtain ⟨κ₁, P₁, hκ₁, hP₁, hev₁⟩ :=
    thin_rich_class_div4 γ (δ / 2) hγ (by positivity)
  obtain ⟨κ₂, P₂, hκ₂, hP₂, hev₂⟩ :=
    thin_rich_class_not_div4 γ (δ / 2) hγ (by positivity)
  refine ⟨κ₁ + κ₂, P₁ ∪ P₂, add_pos hκ₁ hκ₂, ?_, ?_⟩
  · intro p hp
    rcases hp with hp | hp
    · exact hP₁ p hp
    · exact hP₂ p hp
  filter_upwards [hev₁, hev₂] with x hx₁ hx₂
  constructor
  · have hc : count (P₁ ∪ P₂) x ≤ count P₁ x + count P₂ x := by
      letI : DecidablePred (fun p : ℕ => p ∈ P₁ ∪ P₂) :=
        fun _ => Classical.propDecidable _
      unfold count
      refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
      intro p hp
      obtain ⟨hpR, hpU⟩ := Finset.mem_filter.mp hp
      rcases (Set.mem_union p P₁ P₂).mp hpU with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpR, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpR, h2⟩)
    have hcr : (count (P₁ ∪ P₂) x : ℝ) ≤
        (count P₁ x : ℝ) + (count P₂ x : ℝ) := by
      exact_mod_cast hc
    calc
      (count (P₁ ∪ P₂) x : ℝ) ≤ (count P₁ x : ℝ) + (count P₂ x : ℝ) := hcr
      _ ≤ κ₁ * Real.sqrt x + κ₂ * Real.sqrt x := add_le_add hx₁.1 hx₂.1
      _ = (κ₁ + κ₂) * Real.sqrt x := by ring
  · let C1 := (Finset.range (⌊x⌋₊ + 1)).filter (fun n =>
      n ∈ richEven γ ∧ 4 ∣ n ∧ ¬ ∃ p ∈ P₁, ∃ q ∈ P₁, p + q = n)
    let C2 := (Finset.range (⌊x⌋₊ + 1)).filter (fun n =>
      n ∈ richEven γ ∧ ¬ 4 ∣ n ∧ ¬ ∃ p ∈ P₂, ∃ q ∈ P₂, p + q = n)
    have hsub : (Finset.range (⌊x⌋₊ + 1)).filter (fun n =>
        n ∈ richEven γ ∧ ¬ ∃ p ∈ P₁ ∪ P₂, ∃ q ∈ P₁ ∪ P₂, p + q = n) ⊆
        C1 ∪ C2 := by
      intro n hn
      obtain ⟨hnR, hnrich, hnno⟩ := Finset.mem_filter.mp hn
      by_cases h4 : 4 ∣ n
      · refine Finset.mem_union.mpr (Or.inl ?_)
        refine Finset.mem_filter.mpr ⟨hnR, hnrich, h4, ?_⟩
        rintro ⟨p, hp, q, hq, hpq⟩
        exact hnno ⟨p, Set.mem_union_left P₂ hp,
          q, Set.mem_union_left P₂ hq, hpq⟩
      · refine Finset.mem_union.mpr (Or.inr ?_)
        refine Finset.mem_filter.mpr ⟨hnR, hnrich, h4, ?_⟩
        rintro ⟨p, hp, q, hq, hpq⟩
        exact hnno ⟨p, Set.mem_union_right P₁ hp,
          q, Set.mem_union_right P₁ hq, hpq⟩
    have hcard : missedRich (P₁ ∪ P₂) γ x ≤ C1.card + C2.card := by
      unfold missedRich
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le C1 C2)
    have hcast : (missedRich (P₁ ∪ P₂) γ x : ℝ) ≤
        (C1.card : ℝ) + (C2.card : ℝ) := by
      exact_mod_cast hcard
    have hc1 : (C1.card : ℝ) ≤ (δ / 2) * x := by
      simpa only [C1] using hx₁.2
    have hc2 : (C2.card : ℝ) ≤ (δ / 2) * x := by
      simpa only [C2] using hx₂.2
    calc
      (missedRich (P₁ ∪ P₂) γ x : ℝ) ≤ (C1.card : ℝ) + (C2.card : ℝ) := hcast
      _ ≤ (δ / 2) * x + (δ / 2) * x := add_le_add hc1 hc2
      _ = δ * x := by ring

end LeanLab.GoldbachAverage.Decomp124b
