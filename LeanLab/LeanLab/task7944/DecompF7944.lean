/-
Repair of the branch `free-nv-9/task7944`, unit REPAIR/free-nv-9~task7944.

The branch, commits e5c42cb2b11 and fbd64cafc66 on merge base 93a0436c949,
added the new file LeanLab/LeanLab/DtRS1998/DecompF7944.lean with the split
of `leaf_chunk74_2` from `DecompF6813.lean` into four consecutive
half-million coverage leaves. Its lane gate line was GATE lmerge
20261211T0044Zw CONFLICT free-nv-9/task7944 from FREE: check PASS, seal PASS,
sorry 0 to 4, lean-lab-ci run 48603103432 success. The work is landed here in
the task folder instead, following the landing shape of task6872: every
statement below is carried over character for character from that file and
the namespace and declaration names are unchanged, so the full names the
lane recorded stay the same.

The branch left the four quarter leaves open. Here each of the four is
closed by one Certificate294.offset_window kernel window over its own half
million range, the same instrument Table2Band200Windows0.lean uses for the
first four windows of the banded list, with the shift and width witnessed
for this range in DtRS1998/SPLIT_cover_upper.lean (lo = x0 + 69,
W = 1133321, below B2 = 31700 * 31700). The assembly `leaf_chunk74_2_F7944`
is then proved from four proved leaves, so it is not thin and carries no
sorryAx. `#print axioms` gives propext, Classical.choice and Quot.sound for
all five theorems.

Main 349680da54bf is merged with no conflict and every existing file is
main's version verbatim.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6813

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- PROVED: first half-million quarter of the target range, 744000000 through 744499998: every even x in it has a prime small complement x + d in the banded list. One kernel window step of the cover argument. -/
theorem leaf_chunk74_2_q0 : ∀ x : ℕ, 744000000 ≤ x → x ≤ 744499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 744000000) (x1 := 744499998) (lo := 744000069) (W := 1133321)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- PROVED: second half-million quarter of the target range, 744500000 through 744999998: every even x in it has a prime small complement x + d in the banded list. One kernel window step of the cover argument. -/
theorem leaf_chunk74_2_q1 : ∀ x : ℕ, 744500000 ≤ x → x ≤ 744999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 744500000) (x1 := 744999998) (lo := 744500069) (W := 1133321)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- PROVED: third half-million quarter of the target range, 745000000 through 745499998: every even x in it has a prime small complement x + d in the banded list. One kernel window step of the cover argument. -/
theorem leaf_chunk74_2_q2 : ∀ x : ℕ, 745000000 ≤ x → x ≤ 745499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 745000000) (x1 := 745499998) (lo := 745000069) (W := 1133321)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- PROVED: fourth half-million quarter of the target range, 745500000 through 745999998: every even x in it has a prime small complement x + d in the banded list. One kernel window step of the cover argument. -/
theorem leaf_chunk74_2_q3 : ∀ x : ℕ, 745500000 ≤ x → x ≤ 745999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 745500000) (x1 := 745999998) (lo := 745500069) (W := 1133321)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Assembly of the split of leaf_chunk74_2: the four half-million quarter leaves cover the whole target interval by four consecutive range comparisons, so every even x from 744000000 through 745999998 has a prime small complement in the banded list. -/
theorem leaf_chunk74_2_F7944 : ∀ x : ℕ, 744000000 ≤ x → x ≤ 745999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 744499998
  · exact leaf_chunk74_2_q0 x hx0 h1 he
  · by_cases h2 : x ≤ 744999998
    · exact leaf_chunk74_2_q1 x (by omega) h2 he
    · by_cases h3 : x ≤ 745499998
      · exact leaf_chunk74_2_q2 x (by omega) h3 he
      · exact leaf_chunk74_2_q3 x (by omega) hx1 he

end LeanLab.DtRS1998.Table2Band200
