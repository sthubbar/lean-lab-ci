import Lean

/-!
The ordered pole pair count in Pintz, arXiv 1804.05561 version 1,
page 5 display 1.23, page 12 Lemma 4.9 and page 36 display 10.23.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

/-- The strict lower cutoffs A and B leave exactly n - (A + B + 1)
ordered pairs with sum n, provided n is at most X.
Natural subtraction includes the empty range. -/
theorem pintz_pole_pair_count851 {X n A B : Nat} (hnX : n ≤ X) :
    (List.range (X + 1)).countP
      (fun k => decide (A < k ∧ B < n - k ∧ n - k ≤ X)) =
        n - (A + B + 1) := by
  let keep (k : Nat) := decide (A < k ∧ B < n - k ∧ n - k ≤ X)
  change (List.range (X + 1)).countP keep = _
  rw [List.countP_eq_length_filter]
  by_cases h : A + 1 ≤ n - B
  · let lo := A + 1
    let hi := n - B
    have hhi : hi ≤ X + 1 := by dsimp [hi]; omega
    have hparts : List.range (X + 1) =
        (List.range lo ++ List.range' lo (hi - lo)) ++ List.range' hi (X + 1 - hi) := by
      have hlo : lo + (hi - lo) = hi := Nat.add_sub_of_le h
      have htop : hi + (X + 1 - hi) = X + 1 := Nat.add_sub_of_le hhi
      have hprefix : List.range lo ++ List.range' lo (hi - lo) = List.range' 0 hi := by
        rw [List.range_eq_range' (n := lo)]
        simpa only [Nat.zero_add, hlo] using
          (List.range'_append_1 (s := 0) (m := lo) (n := hi - lo))
      rw [hprefix, List.range_eq_range']
      symm
      simpa only [Nat.zero_add, htop] using
        (List.range'_append_1 (s := 0) (m := hi) (n := X + 1 - hi))
    have hleft : (List.range lo).filter keep = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro k hk
      have hk' := List.mem_range.mp hk
      simp [keep, lo] at *
      omega
    have hmid : (List.range' lo (hi - lo)).filter keep = List.range' lo (hi - lo) := by
      apply List.filter_eq_self.mpr
      intro k hk
      obtain ⟨i, hi', rfl⟩ := List.mem_range'.mp hk
      simp [keep, lo, hi] at *
      omega
    have hright : (List.range' hi (X + 1 - hi)).filter keep = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro k hk
      obtain ⟨i, hi', rfl⟩ := List.mem_range'.mp hk
      simp [keep, hi] at *
      omega
    simp only [hparts, List.filter_append, hleft, hmid, hright, List.nil_append,
      List.append_nil, List.length_range']
    dsimp [hi, lo]
    omega
  · have hempty : (List.range (X + 1)).filter keep = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro k _
      simp [keep]
      omega
    rw [hempty, List.length_nil]
    omega

/-- The pole count differs from the uncut main term n by at most twice the
integer cutoff plus one, including when no pair survives the cutoff. -/
theorem pintz_pole_pair_deficit851 {X n Y : Nat} (hnX : n ≤ X) :
    n - (List.range (X + 1)).countP
      (fun k => decide (Y < k ∧ Y < n - k ∧ n - k ≤ X)) ≤ 2 * Y + 1 := by
  rw [pintz_pole_pair_count851 hnX]
  omega

/-- The right endpoint admitted by display 4.8 adds one pair to the
strict count of display 1.23 when n is greater than twice the integer
cutoff Y. If n is at most twice Y, both counts vanish. -/
theorem pintz_pole_pair_endpoint851 {X n Y : Nat} (hnX : n ≤ X) (hY : 0 < Y) :
    (List.range (X + 1)).countP
      (fun k => decide (Y < k ∧ Y ≤ n - k ∧ n - k ≤ X)) =
    (List.range (X + 1)).countP
      (fun k => decide (Y < k ∧ Y < n - k ∧ n - k ≤ X)) +
        (if 2 * Y < n then 1 else 0) := by
  have hrepl : (List.range (X + 1)).countP
      (fun k => decide (Y < k ∧ Y ≤ n - k ∧ n - k ≤ X)) =
    (List.range (X + 1)).countP
      (fun k => decide (Y < k ∧ Y - 1 < n - k ∧ n - k ≤ X)) := by
    apply List.countP_congr
    intro k _
    simp only [decide_eq_true_eq]
    omega
  rw [hrepl, pintz_pole_pair_count851 hnX, pintz_pole_pair_count851 hnX]
  split <;> omega

end LeanLab.LPZ2007
