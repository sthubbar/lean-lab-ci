import LeanLab.OpenProblems.Feed1122SPLIT_leaf_card_lt_of_lcm_ltSplit
import Batteries.Tactic.OpenPrivate

/-!
# Reuse of the checked window residue exclusions

AI wrote the Lean code. Erdős problem 273 and binary Goldbach are open.
-/

namespace LeanLab.OpenProblems.Novelty1615

open LeanLab.OpenProblems.Erdos273

open private no_cover_1965600 no_cover_2162160 no_cover_2217600 no_cover_2227680 no_cover_2494800 no_cover_2570400
  no_cover_2751840 no_cover_2827440 no_cover_2882880 no_cover_2948400 no_cover_3160080 no_cover_3276000
  no_cover_3326400 no_cover_3341520 no_cover_3598560 no_cover_3603600 no_cover_3734640 no_cover_3769920
  no_cover_3825360 no_cover_3855600 no_cover_3880800 no_cover_3931200 no_cover_3991680 no_cover_4158000
  no_cover_4213440 no_cover_4233600 no_cover_4241160 no_cover_4309200 no_cover_4324320 no_cover_4435200
  no_cover_4455360 no_cover_4520880 no_cover_4586400
  from LeanLab.OpenProblems.Feed1122SPLIT_leaf_card_lt_of_lcm_ltSplit in
/-- The checked window cases rule out every covering at a listed period. -/
theorem no_cover_at_midList {S : Finset (ℕ × ℤ)} (hS : Covers S)
    (hi : Set.InjOn Prod.fst (S : Set (ℕ × ℤ)))
    (hp : ∀ s ∈ S, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ s.1 = p - 1)
    (hL : S.lcm Prod.fst ∈ midList) :
    False := by
  have hcases := hL
  simp only [midList, Finset.mem_insert, Finset.mem_singleton] at hcases
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32
  · exact no_cover_1965600 S hS hi hp h0
  · exact no_cover_2162160 S hS hi hp h1
  · exact no_cover_2217600 S hS hi hp h2
  · exact no_cover_2227680 S hS hi hp h3
  · exact no_cover_2494800 S hS hi hp h4
  · exact no_cover_2570400 S hS hi hp h5
  · exact no_cover_2751840 S hS hi hp h6
  · exact no_cover_2827440 S hS hi hp h7
  · exact no_cover_2882880 S hS hi hp h8
  · exact no_cover_2948400 S hS hi hp h9
  · exact no_cover_3160080 S hS hi hp h10
  · exact no_cover_3276000 S hS hi hp h11
  · exact no_cover_3326400 S hS hi hp h12
  · exact no_cover_3341520 S hS hi hp h13
  · exact no_cover_3598560 S hS hi hp h14
  · exact no_cover_3603600 S hS hi hp h15
  · exact no_cover_3734640 S hS hi hp h16
  · exact no_cover_3769920 S hS hi hp h17
  · exact no_cover_3825360 S hS hi hp h18
  · exact no_cover_3855600 S hS hi hp h19
  · exact no_cover_3880800 S hS hi hp h20
  · exact no_cover_3931200 S hS hi hp h21
  · exact no_cover_3991680 S hS hi hp h22
  · exact no_cover_4158000 S hS hi hp h23
  · exact no_cover_4213440 S hS hi hp h24
  · exact no_cover_4233600 S hS hi hp h25
  · exact no_cover_4241160 S hS hi hp h26
  · exact no_cover_4309200 S hS hi hp h27
  · exact no_cover_4324320 S hS hi hp h28
  · exact no_cover_4435200 S hS hi hp h29
  · exact no_cover_4455360 S hS hi hp h30
  · exact no_cover_4520880 S hS hi hp h31
  · exact no_cover_4586400 S hS hi hp h32

#print axioms no_cover_at_midList

open private no_cover_4656960 no_cover_4712400 no_cover_4717440 no_cover_4804800 no_cover_4883760 no_cover_4914000
  no_cover_4979520 no_cover_4989600 no_cover_5045040 no_cover_5100480 no_cover_5140800 no_cover_5155920
  no_cover_5241600 no_cover_5250960 no_cover_5266800 no_cover_5322240 no_cover_5397840 no_cover_5405400
  no_cover_5443200 no_cover_5503680 no_cover_5544000 no_cover_5569200 no_cover_5654880 no_cover_5745600
  no_cover_5765760 no_cover_5821200 no_cover_5896800 no_cover_5911920 no_cover_5987520 no_cover_5997600
  no_cover_6006000 no_cover_6027840 no_cover_6048000 no_cover_6098400 no_cover_6126120 no_cover_6153840
  no_cover_6168960 no_cover_6177600 no_cover_6209280 no_cover_6224400 no_cover_6289920 no_cover_6320160
  no_cover_6350400 no_cover_6375600 no_cover_6426000 no_cover_6431040 no_cover_6486480 no_cover_6511680
  no_cover_6552000 no_cover_6597360 no_cover_6652800 no_cover_6683040 no_cover_6846840 no_cover_6854400
  no_cover_6874560 no_cover_6879600 no_cover_6894720 no_cover_6955200 no_cover_6985440 no_cover_7001280
  no_cover_7030800 no_cover_7068600 no_cover_7076160 no_cover_7197120 no_cover_7207200 no_cover_7257600
  no_cover_7272720 no_cover_7318080 no_cover_7338240 no_cover_7373520 no_cover_7413120 no_cover_7454160
  no_cover_7469280 no_cover_7484400 no_cover_7534800 no_cover_7539840 no_cover_7567560 no_cover_7600320
  no_cover_7620480 no_cover_7650720 no_cover_7660800 no_cover_7687680 no_cover_7711200 no_cover_7761600
  no_cover_7796880 no_cover_7817040 no_cover_7862400 no_cover_7882560 no_cover_7900200 no_cover_7927920
  no_cover_7983360
  from LeanLab.OpenProblems.Feed1122SPLIT_leaf_card_lt_of_lcm_ltSplit in
/-- The checked window cases rule out every covering at a listed period. -/
theorem no_cover_at_topList {S : Finset (ℕ × ℤ)} (hS : Covers S)
    (hi : Set.InjOn Prod.fst (S : Set (ℕ × ℤ)))
    (hp : ∀ s ∈ S, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ s.1 = p - 1)
    (hL : S.lcm Prod.fst ∈ topList) :
    False := by
  have hcases := hL
  simp only [topList, Finset.mem_insert, Finset.mem_singleton] at hcases
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32 | h33 | h34 | h35 | h36 | h37 | h38 | h39 | h40 | h41 | h42 | h43 | h44 | h45 | h46 | h47 | h48 | h49 | h50 | h51 | h52 | h53 | h54 | h55 | h56 | h57 | h58 | h59 | h60 | h61 | h62 | h63 | h64 | h65 | h66 | h67 | h68 | h69 | h70 | h71 | h72 | h73 | h74 | h75 | h76 | h77 | h78 | h79 | h80 | h81 | h82 | h83 | h84 | h85 | h86 | h87 | h88 | h89 | h90
  · exact no_cover_4656960 S hS hi hp h0
  · exact no_cover_4712400 S hS hi hp h1
  · exact no_cover_4717440 S hS hi hp h2
  · exact no_cover_4804800 S hS hi hp h3
  · exact no_cover_4883760 S hS hi hp h4
  · exact no_cover_4914000 S hS hi hp h5
  · exact no_cover_4979520 S hS hi hp h6
  · exact no_cover_4989600 S hS hi hp h7
  · exact no_cover_5045040 S hS hi hp h8
  · exact no_cover_5100480 S hS hi hp h9
  · exact no_cover_5140800 S hS hi hp h10
  · exact no_cover_5155920 S hS hi hp h11
  · exact no_cover_5241600 S hS hi hp h12
  · exact no_cover_5250960 S hS hi hp h13
  · exact no_cover_5266800 S hS hi hp h14
  · exact no_cover_5322240 S hS hi hp h15
  · exact no_cover_5397840 S hS hi hp h16
  · exact no_cover_5405400 S hS hi hp h17
  · exact no_cover_5443200 S hS hi hp h18
  · exact no_cover_5503680 S hS hi hp h19
  · exact no_cover_5544000 S hS hi hp h20
  · exact no_cover_5569200 S hS hi hp h21
  · exact no_cover_5654880 S hS hi hp h22
  · exact no_cover_5745600 S hS hi hp h23
  · exact no_cover_5765760 S hS hi hp h24
  · exact no_cover_5821200 S hS hi hp h25
  · exact no_cover_5896800 S hS hi hp h26
  · exact no_cover_5911920 S hS hi hp h27
  · exact no_cover_5987520 S hS hi hp h28
  · exact no_cover_5997600 S hS hi hp h29
  · exact no_cover_6006000 S hS hi hp h30
  · exact no_cover_6027840 S hS hi hp h31
  · exact no_cover_6048000 S hS hi hp h32
  · exact no_cover_6098400 S hS hi hp h33
  · exact no_cover_6126120 S hS hi hp h34
  · exact no_cover_6153840 S hS hi hp h35
  · exact no_cover_6168960 S hS hi hp h36
  · exact no_cover_6177600 S hS hi hp h37
  · exact no_cover_6209280 S hS hi hp h38
  · exact no_cover_6224400 S hS hi hp h39
  · exact no_cover_6289920 S hS hi hp h40
  · exact no_cover_6320160 S hS hi hp h41
  · exact no_cover_6350400 S hS hi hp h42
  · exact no_cover_6375600 S hS hi hp h43
  · exact no_cover_6426000 S hS hi hp h44
  · exact no_cover_6431040 S hS hi hp h45
  · exact no_cover_6486480 S hS hi hp h46
  · exact no_cover_6511680 S hS hi hp h47
  · exact no_cover_6552000 S hS hi hp h48
  · exact no_cover_6597360 S hS hi hp h49
  · exact no_cover_6652800 S hS hi hp h50
  · exact no_cover_6683040 S hS hi hp h51
  · exact no_cover_6846840 S hS hi hp h52
  · exact no_cover_6854400 S hS hi hp h53
  · exact no_cover_6874560 S hS hi hp h54
  · exact no_cover_6879600 S hS hi hp h55
  · exact no_cover_6894720 S hS hi hp h56
  · exact no_cover_6955200 S hS hi hp h57
  · exact no_cover_6985440 S hS hi hp h58
  · exact no_cover_7001280 S hS hi hp h59
  · exact no_cover_7030800 S hS hi hp h60
  · exact no_cover_7068600 S hS hi hp h61
  · exact no_cover_7076160 S hS hi hp h62
  · exact no_cover_7197120 S hS hi hp h63
  · exact no_cover_7207200 S hS hi hp h64
  · exact no_cover_7257600 S hS hi hp h65
  · exact no_cover_7272720 S hS hi hp h66
  · exact no_cover_7318080 S hS hi hp h67
  · exact no_cover_7338240 S hS hi hp h68
  · exact no_cover_7373520 S hS hi hp h69
  · exact no_cover_7413120 S hS hi hp h70
  · exact no_cover_7454160 S hS hi hp h71
  · exact no_cover_7469280 S hS hi hp h72
  · exact no_cover_7484400 S hS hi hp h73
  · exact no_cover_7534800 S hS hi hp h74
  · exact no_cover_7539840 S hS hi hp h75
  · exact no_cover_7567560 S hS hi hp h76
  · exact no_cover_7600320 S hS hi hp h77
  · exact no_cover_7620480 S hS hi hp h78
  · exact no_cover_7650720 S hS hi hp h79
  · exact no_cover_7660800 S hS hi hp h80
  · exact no_cover_7687680 S hS hi hp h81
  · exact no_cover_7711200 S hS hi hp h82
  · exact no_cover_7761600 S hS hi hp h83
  · exact no_cover_7796880 S hS hi hp h84
  · exact no_cover_7817040 S hS hi hp h85
  · exact no_cover_7862400 S hS hi hp h86
  · exact no_cover_7882560 S hS hi hp h87
  · exact no_cover_7900200 S hS hi hp h88
  · exact no_cover_7927920 S hS hi hp h89
  · exact no_cover_7983360 S hS hi hp h90

#print axioms no_cover_at_topList

end LeanLab.OpenProblems.Novelty1615
