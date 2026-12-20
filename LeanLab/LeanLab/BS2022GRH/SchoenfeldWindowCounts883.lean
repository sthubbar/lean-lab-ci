/- AI wrote this Lean code for CODEX task883. Goldbach is open.
Sum the verified prime count blocks for Schoenfeld 1976 p. 340. -/
import LeanLab.BS2022GRH.SchoenfeldWindowCountsEarly883
import LeanLab.BS2022GRH.SchoenfeldWindowCountsMiddle883
import LeanLab.BS2022GRH.SchoenfeldWindowCountsLate883
import LeanLab.BS2022GRH.SchoenfeldCount883

namespace LeanLab.BS2022GRH.SchoenfeldWindowCounts883

open Finset

private def primePrefixCount (n : ℕ) : ℕ := (Nat.primesBelow n).card

attribute [local irreducible] primePrefixCount

private theorem prime_prefix_add {a b : ℕ} (hab : a ≤ b) :
    primePrefixCount a + ((Ico a b).filter Nat.Prime).card = primePrefixCount b := by
  unfold primePrefixCount
  simp only [Nat.primesBelow, ← Nat.Ico_zero_eq_range, card_filter]
  exact Finset.sum_Ico_consecutive _ (Nat.zero_le _) hab

private theorem extend_prime_prefix {a b count extra : ℕ} (hab : a ≤ b)
    (hbefore : primePrefixCount a = count)
    (hinterval : ((Ico a b).filter Nat.Prime).card = extra) :
    primePrefixCount b = count + extra := by
  rw [← prime_prefix_add hab, hbefore, hinterval]

theorem primesBelow_1e8_card : (Nat.primesBelow 100000000).card = 5761455 := by
  have h5 : primePrefixCount 5000000 = 348513 := by
    unfold primePrefixCount
    exact (Nat.primesBelow_card_eq_primeCounting' 5000000).trans
      SchoenfeldCount883.primeCounting_lt_five_million
  have h6 : primePrefixCount 6000000 = 412849 :=
    extend_prime_prefix (by decide) h5 blockCount_5
  have h7 : primePrefixCount 7000000 = 476648 :=
    extend_prime_prefix (by decide) h6 blockCount_6
  have h8 : primePrefixCount 8000000 = 539777 :=
    extend_prime_prefix (by decide) h7 blockCount_7
  have h9 : primePrefixCount 9000000 = 602489 :=
    extend_prime_prefix (by decide) h8 blockCount_8
  have h10 : primePrefixCount 10000000 = 664579 :=
    extend_prime_prefix (by decide) h9 blockCount_9
  have h11 : primePrefixCount 11000000 = 726517 :=
    extend_prime_prefix (by decide) h10 blockCount_10
  have h12 : primePrefixCount 12000000 = 788060 :=
    extend_prime_prefix (by decide) h11 blockCount_11
  have h13 : primePrefixCount 13000000 = 849252 :=
    extend_prime_prefix (by decide) h12 blockCount_12
  have h14 : primePrefixCount 14000000 = 910077 :=
    extend_prime_prefix (by decide) h13 blockCount_13
  have h15 : primePrefixCount 15000000 = 970704 :=
    extend_prime_prefix (by decide) h14 blockCount_14
  have h16 : primePrefixCount 16000000 = 1031130 :=
    extend_prime_prefix (by decide) h15 blockCount_15
  have h17 : primePrefixCount 17000000 = 1091314 :=
    extend_prime_prefix (by decide) h16 blockCount_16
  have h18 : primePrefixCount 18000000 = 1151367 :=
    extend_prime_prefix (by decide) h17 blockCount_17
  have h19 : primePrefixCount 19000000 = 1211050 :=
    extend_prime_prefix (by decide) h18 blockCount_18
  have h20 : primePrefixCount 20000000 = 1270607 :=
    extend_prime_prefix (by decide) h19 blockCount_19
  have h21 : primePrefixCount 21000000 = 1329943 :=
    extend_prime_prefix (by decide) h20 blockCount_20
  have h22 : primePrefixCount 22000000 = 1389261 :=
    extend_prime_prefix (by decide) h21 blockCount_21
  have h23 : primePrefixCount 23000000 = 1448221 :=
    extend_prime_prefix (by decide) h22 blockCount_22
  have h24 : primePrefixCount 24000000 = 1507122 :=
    extend_prime_prefix (by decide) h23 blockCount_23
  have h25 : primePrefixCount 25000000 = 1565927 :=
    extend_prime_prefix (by decide) h24 blockCount_24
  have h26 : primePrefixCount 26000000 = 1624527 :=
    extend_prime_prefix (by decide) h25 blockCount_25
  have h27 : primePrefixCount 27000000 = 1683065 :=
    extend_prime_prefix (by decide) h26 blockCount_26
  have h28 : primePrefixCount 28000000 = 1741430 :=
    extend_prime_prefix (by decide) h27 blockCount_27
  have h29 : primePrefixCount 29000000 = 1799676 :=
    extend_prime_prefix (by decide) h28 blockCount_28
  have h30 : primePrefixCount 30000000 = 1857859 :=
    extend_prime_prefix (by decide) h29 blockCount_29
  have h31 : primePrefixCount 31000000 = 1915979 :=
    extend_prime_prefix (by decide) h30 blockCount_30
  have h32 : primePrefixCount 32000000 = 1973815 :=
    extend_prime_prefix (by decide) h31 blockCount_31
  have h33 : primePrefixCount 33000000 = 2031667 :=
    extend_prime_prefix (by decide) h32 blockCount_32
  have h34 : primePrefixCount 34000000 = 2089379 :=
    extend_prime_prefix (by decide) h33 blockCount_33
  have h35 : primePrefixCount 35000000 = 2146775 :=
    extend_prime_prefix (by decide) h34 blockCount_34
  have h36 : primePrefixCount 36000000 = 2204262 :=
    extend_prime_prefix (by decide) h35 blockCount_35
  have h37 : primePrefixCount 37000000 = 2261623 :=
    extend_prime_prefix (by decide) h36 blockCount_36
  have h38 : primePrefixCount 38000000 = 2318966 :=
    extend_prime_prefix (by decide) h37 blockCount_37
  have h39 : primePrefixCount 39000000 = 2376402 :=
    extend_prime_prefix (by decide) h38 blockCount_38
  have h40 : primePrefixCount 40000000 = 2433654 :=
    extend_prime_prefix (by decide) h39 blockCount_39
  have h41 : primePrefixCount 41000000 = 2490756 :=
    extend_prime_prefix (by decide) h40 blockCount_40
  have h42 : primePrefixCount 42000000 = 2547620 :=
    extend_prime_prefix (by decide) h41 blockCount_41
  have h43 : primePrefixCount 43000000 = 2604535 :=
    extend_prime_prefix (by decide) h42 blockCount_42
  have h44 : primePrefixCount 44000000 = 2661384 :=
    extend_prime_prefix (by decide) h43 blockCount_43
  have h45 : primePrefixCount 45000000 = 2718160 :=
    extend_prime_prefix (by decide) h44 blockCount_44
  have h46 : primePrefixCount 46000000 = 2775053 :=
    extend_prime_prefix (by decide) h45 blockCount_45
  have h47 : primePrefixCount 47000000 = 2831693 :=
    extend_prime_prefix (by decide) h46 blockCount_46
  have h48 : primePrefixCount 48000000 = 2888144 :=
    extend_prime_prefix (by decide) h47 blockCount_47
  have h49 : primePrefixCount 49000000 = 2944531 :=
    extend_prime_prefix (by decide) h48 blockCount_48
  have h50 : primePrefixCount 50000000 = 3001134 :=
    extend_prime_prefix (by decide) h49 blockCount_49
  have h51 : primePrefixCount 51000000 = 3057494 :=
    extend_prime_prefix (by decide) h50 blockCount_50
  have h52 : primePrefixCount 52000000 = 3113843 :=
    extend_prime_prefix (by decide) h51 blockCount_51
  have h53 : primePrefixCount 53000000 = 3170052 :=
    extend_prime_prefix (by decide) h52 blockCount_52
  have h54 : primePrefixCount 54000000 = 3226203 :=
    extend_prime_prefix (by decide) h53 blockCount_53
  have h55 : primePrefixCount 55000000 = 3282200 :=
    extend_prime_prefix (by decide) h54 blockCount_54
  have h56 : primePrefixCount 56000000 = 3338330 :=
    extend_prime_prefix (by decide) h55 blockCount_55
  have h57 : primePrefixCount 57000000 = 3394435 :=
    extend_prime_prefix (by decide) h56 blockCount_56
  have h58 : primePrefixCount 58000000 = 3450336 :=
    extend_prime_prefix (by decide) h57 blockCount_57
  have h59 : primePrefixCount 59000000 = 3506314 :=
    extend_prime_prefix (by decide) h58 blockCount_58
  have h60 : primePrefixCount 60000000 = 3562115 :=
    extend_prime_prefix (by decide) h59 blockCount_59
  have h61 : primePrefixCount 61000000 = 3618045 :=
    extend_prime_prefix (by decide) h60 blockCount_60
  have h62 : primePrefixCount 62000000 = 3673600 :=
    extend_prime_prefix (by decide) h61 blockCount_61
  have h63 : primePrefixCount 63000000 = 3729306 :=
    extend_prime_prefix (by decide) h62 blockCount_62
  have h64 : primePrefixCount 64000000 = 3785086 :=
    extend_prime_prefix (by decide) h63 blockCount_63
  have h65 : primePrefixCount 65000000 = 3840554 :=
    extend_prime_prefix (by decide) h64 blockCount_64
  have h66 : primePrefixCount 66000000 = 3896123 :=
    extend_prime_prefix (by decide) h65 blockCount_65
  have h67 : primePrefixCount 67000000 = 3951767 :=
    extend_prime_prefix (by decide) h66 blockCount_66
  have h68 : primePrefixCount 68000000 = 4007342 :=
    extend_prime_prefix (by decide) h67 blockCount_67
  have h69 : primePrefixCount 69000000 = 4062674 :=
    extend_prime_prefix (by decide) h68 blockCount_68
  have h70 : primePrefixCount 70000000 = 4118064 :=
    extend_prime_prefix (by decide) h69 blockCount_69
  have h71 : primePrefixCount 71000000 = 4173373 :=
    extend_prime_prefix (by decide) h70 blockCount_70
  have h72 : primePrefixCount 72000000 = 4228658 :=
    extend_prime_prefix (by decide) h71 blockCount_71
  have h73 : primePrefixCount 73000000 = 4284089 :=
    extend_prime_prefix (by decide) h72 blockCount_72
  have h74 : primePrefixCount 74000000 = 4339254 :=
    extend_prime_prefix (by decide) h73 blockCount_73
  have h75 : primePrefixCount 75000000 = 4394304 :=
    extend_prime_prefix (by decide) h74 blockCount_74
  have h76 : primePrefixCount 76000000 = 4449611 :=
    extend_prime_prefix (by decide) h75 blockCount_75
  have h77 : primePrefixCount 77000000 = 4504535 :=
    extend_prime_prefix (by decide) h76 blockCount_76
  have h78 : primePrefixCount 78000000 = 4559544 :=
    extend_prime_prefix (by decide) h77 blockCount_77
  have h79 : primePrefixCount 79000000 = 4614444 :=
    extend_prime_prefix (by decide) h78 blockCount_78
  have h80 : primePrefixCount 80000000 = 4669382 :=
    extend_prime_prefix (by decide) h79 blockCount_79
  have h81 : primePrefixCount 81000000 = 4724409 :=
    extend_prime_prefix (by decide) h80 blockCount_80
  have h82 : primePrefixCount 82000000 = 4779430 :=
    extend_prime_prefix (by decide) h81 blockCount_81
  have h83 : primePrefixCount 83000000 = 4834317 :=
    extend_prime_prefix (by decide) h82 blockCount_82
  have h84 : primePrefixCount 84000000 = 4889139 :=
    extend_prime_prefix (by decide) h83 blockCount_83
  have h85 : primePrefixCount 85000000 = 4943731 :=
    extend_prime_prefix (by decide) h84 blockCount_84
  have h86 : primePrefixCount 86000000 = 4998470 :=
    extend_prime_prefix (by decide) h85 blockCount_85
  have h87 : primePrefixCount 87000000 = 5053180 :=
    extend_prime_prefix (by decide) h86 blockCount_86
  have h88 : primePrefixCount 88000000 = 5107832 :=
    extend_prime_prefix (by decide) h87 blockCount_87
  have h89 : primePrefixCount 89000000 = 5162565 :=
    extend_prime_prefix (by decide) h88 blockCount_88
  have h90 : primePrefixCount 90000000 = 5216954 :=
    extend_prime_prefix (by decide) h89 blockCount_89
  have h91 : primePrefixCount 91000000 = 5271659 :=
    extend_prime_prefix (by decide) h90 blockCount_90
  have h92 : primePrefixCount 92000000 = 5326237 :=
    extend_prime_prefix (by decide) h91 blockCount_91
  have h93 : primePrefixCount 93000000 = 5380681 :=
    extend_prime_prefix (by decide) h92 blockCount_92
  have h94 : primePrefixCount 94000000 = 5435104 :=
    extend_prime_prefix (by decide) h93 blockCount_93
  have h95 : primePrefixCount 95000000 = 5489749 :=
    extend_prime_prefix (by decide) h94 blockCount_94
  have h96 : primePrefixCount 96000000 = 5544201 :=
    extend_prime_prefix (by decide) h95 blockCount_95
  have h97 : primePrefixCount 97000000 = 5598565 :=
    extend_prime_prefix (by decide) h96 blockCount_96
  have h98 : primePrefixCount 98000000 = 5652996 :=
    extend_prime_prefix (by decide) h97 blockCount_97
  have h99 : primePrefixCount 99000000 = 5707123 :=
    extend_prime_prefix (by decide) h98 blockCount_98
  have h100 : primePrefixCount 100000000 = 5761455 :=
    extend_prime_prefix (by decide) h99 blockCount_99
  unfold primePrefixCount at h100
  exact h100

#print axioms prime_prefix_add
#print axioms extend_prime_prefix
#print axioms primesBelow_1e8_card

end LeanLab.BS2022GRH.SchoenfeldWindowCounts883
