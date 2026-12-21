/- AI wrote this Lean code for CODEX task883. Goldbach is open.
Exact prime count blocks for the endpoint computation in Schoenfeld 1976 p. 340. -/
import LeanLab.BS2022GRH.SchoenfeldBitCount883

namespace LeanLab.BS2022GRH.SchoenfeldWindowCounts883

open Finset SchoenfeldBitCount883

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem blockCount_5 : ((Ico 5000000 6000000).filter Nat.Prime).card = 64336 := by
  have hcount : windowCount 5000000 1000000 = 64336 := by decide +kernel
  exact (windowCount_correct 5000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_5

theorem blockCount_6 : ((Ico 6000000 7000000).filter Nat.Prime).card = 63799 := by
  have hcount : windowCount 6000000 1000000 = 63799 := by decide +kernel
  exact (windowCount_correct 6000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_6

theorem blockCount_7 : ((Ico 7000000 8000000).filter Nat.Prime).card = 63129 := by
  have hcount : windowCount 7000000 1000000 = 63129 := by decide +kernel
  exact (windowCount_correct 7000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_7

theorem blockCount_8 : ((Ico 8000000 9000000).filter Nat.Prime).card = 62712 := by
  have hcount : windowCount 8000000 1000000 = 62712 := by decide +kernel
  exact (windowCount_correct 8000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_8

theorem blockCount_9 : ((Ico 9000000 10000000).filter Nat.Prime).card = 62090 := by
  have hcount : windowCount 9000000 1000000 = 62090 := by decide +kernel
  exact (windowCount_correct 9000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_9

theorem blockCount_10 : ((Ico 10000000 11000000).filter Nat.Prime).card = 61938 := by
  have hcount : windowCount 10000000 1000000 = 61938 := by decide +kernel
  exact (windowCount_correct 10000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_10

theorem blockCount_11 : ((Ico 11000000 12000000).filter Nat.Prime).card = 61543 := by
  have hcount : windowCount 11000000 1000000 = 61543 := by decide +kernel
  exact (windowCount_correct 11000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_11

theorem blockCount_12 : ((Ico 12000000 13000000).filter Nat.Prime).card = 61192 := by
  have hcount : windowCount 12000000 1000000 = 61192 := by decide +kernel
  exact (windowCount_correct 12000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_12

theorem blockCount_13 : ((Ico 13000000 14000000).filter Nat.Prime).card = 60825 := by
  have hcount : windowCount 13000000 1000000 = 60825 := by decide +kernel
  exact (windowCount_correct 13000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_13

theorem blockCount_14 : ((Ico 14000000 15000000).filter Nat.Prime).card = 60627 := by
  have hcount : windowCount 14000000 1000000 = 60627 := by decide +kernel
  exact (windowCount_correct 14000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_14

theorem blockCount_15 : ((Ico 15000000 16000000).filter Nat.Prime).card = 60426 := by
  have hcount : windowCount 15000000 1000000 = 60426 := by decide +kernel
  exact (windowCount_correct 15000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_15

theorem blockCount_16 : ((Ico 16000000 17000000).filter Nat.Prime).card = 60184 := by
  have hcount : windowCount 16000000 1000000 = 60184 := by decide +kernel
  exact (windowCount_correct 16000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_16

theorem blockCount_17 : ((Ico 17000000 18000000).filter Nat.Prime).card = 60053 := by
  have hcount : windowCount 17000000 1000000 = 60053 := by decide +kernel
  exact (windowCount_correct 17000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_17

theorem blockCount_18 : ((Ico 18000000 19000000).filter Nat.Prime).card = 59683 := by
  have hcount : windowCount 18000000 1000000 = 59683 := by decide +kernel
  exact (windowCount_correct 18000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_18

theorem blockCount_19 : ((Ico 19000000 20000000).filter Nat.Prime).card = 59557 := by
  have hcount : windowCount 19000000 1000000 = 59557 := by decide +kernel
  exact (windowCount_correct 19000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_19

theorem blockCount_20 : ((Ico 20000000 21000000).filter Nat.Prime).card = 59336 := by
  have hcount : windowCount 20000000 1000000 = 59336 := by decide +kernel
  exact (windowCount_correct 20000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_20

theorem blockCount_21 : ((Ico 21000000 22000000).filter Nat.Prime).card = 59318 := by
  have hcount : windowCount 21000000 1000000 = 59318 := by decide +kernel
  exact (windowCount_correct 21000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_21

theorem blockCount_22 : ((Ico 22000000 23000000).filter Nat.Prime).card = 58960 := by
  have hcount : windowCount 22000000 1000000 = 58960 := by decide +kernel
  exact (windowCount_correct 22000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_22

theorem blockCount_23 : ((Ico 23000000 24000000).filter Nat.Prime).card = 58901 := by
  have hcount : windowCount 23000000 1000000 = 58901 := by decide +kernel
  exact (windowCount_correct 23000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_23

theorem blockCount_24 : ((Ico 24000000 25000000).filter Nat.Prime).card = 58805 := by
  have hcount : windowCount 24000000 1000000 = 58805 := by decide +kernel
  exact (windowCount_correct 24000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_24

theorem blockCount_25 : ((Ico 25000000 26000000).filter Nat.Prime).card = 58600 := by
  have hcount : windowCount 25000000 1000000 = 58600 := by decide +kernel
  exact (windowCount_correct 25000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_25

theorem blockCount_26 : ((Ico 26000000 27000000).filter Nat.Prime).card = 58538 := by
  have hcount : windowCount 26000000 1000000 = 58538 := by decide +kernel
  exact (windowCount_correct 26000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_26

theorem blockCount_27 : ((Ico 27000000 28000000).filter Nat.Prime).card = 58365 := by
  have hcount : windowCount 27000000 1000000 = 58365 := by decide +kernel
  exact (windowCount_correct 27000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_27

theorem blockCount_28 : ((Ico 28000000 29000000).filter Nat.Prime).card = 58246 := by
  have hcount : windowCount 28000000 1000000 = 58246 := by decide +kernel
  exact (windowCount_correct 28000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_28

theorem blockCount_29 : ((Ico 29000000 30000000).filter Nat.Prime).card = 58183 := by
  have hcount : windowCount 29000000 1000000 = 58183 := by decide +kernel
  exact (windowCount_correct 29000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_29

theorem blockCount_30 : ((Ico 30000000 31000000).filter Nat.Prime).card = 58120 := by
  have hcount : windowCount 30000000 1000000 = 58120 := by decide +kernel
  exact (windowCount_correct 30000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_30

theorem blockCount_31 : ((Ico 31000000 32000000).filter Nat.Prime).card = 57836 := by
  have hcount : windowCount 31000000 1000000 = 57836 := by decide +kernel
  exact (windowCount_correct 31000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_31

theorem blockCount_32 : ((Ico 32000000 33000000).filter Nat.Prime).card = 57852 := by
  have hcount : windowCount 32000000 1000000 = 57852 := by decide +kernel
  exact (windowCount_correct 32000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_32

theorem blockCount_33 : ((Ico 33000000 34000000).filter Nat.Prime).card = 57712 := by
  have hcount : windowCount 33000000 1000000 = 57712 := by decide +kernel
  exact (windowCount_correct 33000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_33

theorem blockCount_34 : ((Ico 34000000 35000000).filter Nat.Prime).card = 57396 := by
  have hcount : windowCount 34000000 1000000 = 57396 := by decide +kernel
  exact (windowCount_correct 34000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_34

theorem blockCount_35 : ((Ico 35000000 36000000).filter Nat.Prime).card = 57487 := by
  have hcount : windowCount 35000000 1000000 = 57487 := by decide +kernel
  exact (windowCount_correct 35000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_35

theorem blockCount_36 : ((Ico 36000000 37000000).filter Nat.Prime).card = 57361 := by
  have hcount : windowCount 36000000 1000000 = 57361 := by decide +kernel
  exact (windowCount_correct 36000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_36

theorem blockCount_37 : ((Ico 37000000 38000000).filter Nat.Prime).card = 57343 := by
  have hcount : windowCount 37000000 1000000 = 57343 := by decide +kernel
  exact (windowCount_correct 37000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_37

theorem blockCount_38 : ((Ico 38000000 39000000).filter Nat.Prime).card = 57436 := by
  have hcount : windowCount 38000000 1000000 = 57436 := by decide +kernel
  exact (windowCount_correct 38000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_38

theorem blockCount_39 : ((Ico 39000000 40000000).filter Nat.Prime).card = 57252 := by
  have hcount : windowCount 39000000 1000000 = 57252 := by decide +kernel
  exact (windowCount_correct 39000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_39

end LeanLab.BS2022GRH.SchoenfeldWindowCounts883
