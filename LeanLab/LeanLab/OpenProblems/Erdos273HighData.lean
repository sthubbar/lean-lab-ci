import LeanLab.OpenProblems.Erdos273Quotient
import LeanLab.OpenProblems.Erdos273Candidates
import LeanLab.OpenProblems.Erdos273WindowProofs

/-!
# Kernel covering checks for the 420 upper-period candidates

AI wrote this Lean code. Erdős problem 273 and binary Goldbach are open.
The middle and top divisor-count split provides 101 of these exclusions.
The remaining 319 use the quotient checker.
https://github.com/veljjanoski/erdos273
-/

namespace LeanLab.OpenProblems.Erdos273HighData

open LeanLab.OpenProblems.Erdos273
open LeanLab.OpenProblems.Novelty1615
open LeanLab.OpenProblems.Novelty1615.Feed1122Split

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def high : List ℕ := badList.drop 408

private def checkPeriod (L : ℕ) : Bool :=
  decide (L ∈ midList ∨ L ∈ topList) || Erdos273Quotient.certificate L

private theorem all_of_chunks {α : Type} (p : α → Bool) (size count : ℕ) (xs : List α)
    (hlen : xs.length ≤ count * size)
    (h : ∀ k < count, ((xs.drop (k * size)).take size).all p = true) :
    xs.all p = true := by
  induction count generalizing xs with
  | zero =>
    have hz : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    simp [hz]
  | succ n ih =>
    have hfirst : (xs.take size).all p = true := by simpa using h 0 (Nat.zero_lt_succ n)
    have hlen' : (xs.drop size).length ≤ n * size := by
      rw [List.length_drop]
      rw [Nat.succ_mul] at hlen
      omega
    have htail := ih (xs.drop size) hlen' (fun k hk => by
      simpa [List.drop_drop, Nat.succ_mul, Nat.add_comm] using h (k + 1) (Nat.succ_lt_succ hk))
    rw [← List.take_append_drop size xs, List.all_append, hfirst, htail]
    rfl

private theorem group_0 : ((high.drop (0 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_1 : ((high.drop (1 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_2 : ((high.drop (2 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_3 : ((high.drop (3 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_4 : ((high.drop (4 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_5 : ((high.drop (5 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_6 : ((high.drop (6 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_7 : ((high.drop (7 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_8 : ((high.drop (8 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_9 : ((high.drop (9 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_10 : ((high.drop (10 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_11 : ((high.drop (11 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_12 : ((high.drop (12 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_13 : ((high.drop (13 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_14 : ((high.drop (14 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_15 : ((high.drop (15 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_16 : ((high.drop (16 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_17 : ((high.drop (17 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_18 : ((high.drop (18 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_19 : ((high.drop (19 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_20 : ((high.drop (20 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_21 : ((high.drop (21 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_22 : ((high.drop (22 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_23 : ((high.drop (23 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_24 : ((high.drop (24 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_25 : ((high.drop (25 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_26 : ((high.drop (26 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_27 : ((high.drop (27 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_28 : ((high.drop (28 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_29 : ((high.drop (29 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_30 : ((high.drop (30 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_31 : ((high.drop (31 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_32 : ((high.drop (32 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_33 : ((high.drop (33 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_34 : ((high.drop (34 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_35 : ((high.drop (35 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_36 : ((high.drop (36 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_37 : ((high.drop (37 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_38 : ((high.drop (38 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_39 : ((high.drop (39 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_40 : ((high.drop (40 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_41 : ((high.drop (41 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_42 : ((high.drop (42 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_43 : ((high.drop (43 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_44 : ((high.drop (44 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_45 : ((high.drop (45 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_46 : ((high.drop (46 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_47 : ((high.drop (47 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_48 : ((high.drop (48 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_49 : ((high.drop (49 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_50 : ((high.drop (50 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_51 : ((high.drop (51 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_52 : ((high.drop (52 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_53 : ((high.drop (53 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_54 : ((high.drop (54 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_55 : ((high.drop (55 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_56 : ((high.drop (56 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_57 : ((high.drop (57 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_58 : ((high.drop (58 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_59 : ((high.drop (59 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_60 : ((high.drop (60 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_61 : ((high.drop (61 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_62 : ((high.drop (62 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_63 : ((high.drop (63 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_64 : ((high.drop (64 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_65 : ((high.drop (65 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_66 : ((high.drop (66 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_67 : ((high.drop (67 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_68 : ((high.drop (68 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_69 : ((high.drop (69 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_70 : ((high.drop (70 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_71 : ((high.drop (71 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_72 : ((high.drop (72 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_73 : ((high.drop (73 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_74 : ((high.drop (74 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_75 : ((high.drop (75 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_76 : ((high.drop (76 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_77 : ((high.drop (77 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_78 : ((high.drop (78 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_79 : ((high.drop (79 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_80 : ((high.drop (80 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_81 : ((high.drop (81 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_82 : ((high.drop (82 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_83 : ((high.drop (83 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_84 : ((high.drop (84 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_85 : ((high.drop (85 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_86 : ((high.drop (86 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_87 : ((high.drop (87 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_88 : ((high.drop (88 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_89 : ((high.drop (89 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_90 : ((high.drop (90 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_91 : ((high.drop (91 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_92 : ((high.drop (92 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_93 : ((high.drop (93 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_94 : ((high.drop (94 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_95 : ((high.drop (95 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_96 : ((high.drop (96 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_97 : ((high.drop (97 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_98 : ((high.drop (98 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_99 : ((high.drop (99 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_100 : ((high.drop (100 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_101 : ((high.drop (101 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_102 : ((high.drop (102 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_103 : ((high.drop (103 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem group_104 : ((high.drop (104 * 4)).take 4).all checkPeriod = true := by
  decide +kernel

private theorem high_checked : high.all checkPeriod = true := by
  apply all_of_chunks _ 4 105 high (by decide +kernel)
  intro k hk
  interval_cases k
  · exact group_0
  · exact group_1
  · exact group_2
  · exact group_3
  · exact group_4
  · exact group_5
  · exact group_6
  · exact group_7
  · exact group_8
  · exact group_9
  · exact group_10
  · exact group_11
  · exact group_12
  · exact group_13
  · exact group_14
  · exact group_15
  · exact group_16
  · exact group_17
  · exact group_18
  · exact group_19
  · exact group_20
  · exact group_21
  · exact group_22
  · exact group_23
  · exact group_24
  · exact group_25
  · exact group_26
  · exact group_27
  · exact group_28
  · exact group_29
  · exact group_30
  · exact group_31
  · exact group_32
  · exact group_33
  · exact group_34
  · exact group_35
  · exact group_36
  · exact group_37
  · exact group_38
  · exact group_39
  · exact group_40
  · exact group_41
  · exact group_42
  · exact group_43
  · exact group_44
  · exact group_45
  · exact group_46
  · exact group_47
  · exact group_48
  · exact group_49
  · exact group_50
  · exact group_51
  · exact group_52
  · exact group_53
  · exact group_54
  · exact group_55
  · exact group_56
  · exact group_57
  · exact group_58
  · exact group_59
  · exact group_60
  · exact group_61
  · exact group_62
  · exact group_63
  · exact group_64
  · exact group_65
  · exact group_66
  · exact group_67
  · exact group_68
  · exact group_69
  · exact group_70
  · exact group_71
  · exact group_72
  · exact group_73
  · exact group_74
  · exact group_75
  · exact group_76
  · exact group_77
  · exact group_78
  · exact group_79
  · exact group_80
  · exact group_81
  · exact group_82
  · exact group_83
  · exact group_84
  · exact group_85
  · exact group_86
  · exact group_87
  · exact group_88
  · exact group_89
  · exact group_90
  · exact group_91
  · exact group_92
  · exact group_93
  · exact group_94
  · exact group_95
  · exact group_96
  · exact group_97
  · exact group_98
  · exact group_99
  · exact group_100
  · exact group_101
  · exact group_102
  · exact group_103
  · exact group_104

private theorem initial_below : ∀ L ∈ badList.take 408, L < 4000000 := by decide +kernel

/-- No admissible covering has an LCM in the upper part of the reciprocal candidate list. -/
theorem no_cover_high (S : Finset (ℕ × ℤ)) (hS : Covers S)
    (hi : Set.InjOn Prod.fst (S : Set (ℕ × ℤ)))
    (hp : ∀ s ∈ S, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ s.1 = p - 1)
    (hb : S.lcm Prod.fst ∈ badList) (h4 : 4000000 ≤ S.lcm Prod.fst) : False := by
  have hhigh : S.lcm Prod.fst ∈ high := by
    rw [← List.take_append_drop 408 badList, List.mem_append] at hb
    exact hb.resolve_left (fun hh => (Nat.not_lt_of_ge h4) (initial_below _ hh))
  have hc := List.all_eq_true.mp high_checked _ hhigh
  simp only [checkPeriod, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with (hm | ht) | hc
  · exact no_cover_at_midList hS hi hp hm
  · exact no_cover_at_topList hS hi hp ht
  · exact Erdos273Quotient.no_cover_of_certificate _ (by omega) hc S hS hi hp
      (fun _ hs => Finset.dvd_lcm hs)

#print axioms no_cover_high

end LeanLab.OpenProblems.Erdos273HighData
