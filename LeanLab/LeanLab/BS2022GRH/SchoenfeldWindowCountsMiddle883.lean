/- AI wrote this Lean code for CODEX task883. Goldbach is open.
Exact prime count blocks for the endpoint computation in Schoenfeld 1976 p. 340. -/
import LeanLab.BS2022GRH.SchoenfeldBitCount883

namespace LeanLab.BS2022GRH.SchoenfeldWindowCounts883

open Finset SchoenfeldBitCount883

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem blockCount_40 : ((Ico 40000000 41000000).filter Nat.Prime).card = 57102 := by
  have hcount : windowCount 40000000 1000000 = 57102 := by decide +kernel
  exact (windowCount_correct 40000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_40

theorem blockCount_41 : ((Ico 41000000 42000000).filter Nat.Prime).card = 56864 := by
  have hcount : windowCount 41000000 1000000 = 56864 := by decide +kernel
  exact (windowCount_correct 41000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_41

theorem blockCount_42 : ((Ico 42000000 43000000).filter Nat.Prime).card = 56915 := by
  have hcount : windowCount 42000000 1000000 = 56915 := by decide +kernel
  exact (windowCount_correct 42000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_42

theorem blockCount_43 : ((Ico 43000000 44000000).filter Nat.Prime).card = 56849 := by
  have hcount : windowCount 43000000 1000000 = 56849 := by decide +kernel
  exact (windowCount_correct 43000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_43

theorem blockCount_44 : ((Ico 44000000 45000000).filter Nat.Prime).card = 56776 := by
  have hcount : windowCount 44000000 1000000 = 56776 := by decide +kernel
  exact (windowCount_correct 44000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_44

theorem blockCount_45 : ((Ico 45000000 46000000).filter Nat.Prime).card = 56893 := by
  have hcount : windowCount 45000000 1000000 = 56893 := by decide +kernel
  exact (windowCount_correct 45000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_45

theorem blockCount_46 : ((Ico 46000000 47000000).filter Nat.Prime).card = 56640 := by
  have hcount : windowCount 46000000 1000000 = 56640 := by decide +kernel
  exact (windowCount_correct 46000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_46

theorem blockCount_47 : ((Ico 47000000 48000000).filter Nat.Prime).card = 56451 := by
  have hcount : windowCount 47000000 1000000 = 56451 := by decide +kernel
  exact (windowCount_correct 47000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_47

theorem blockCount_48 : ((Ico 48000000 49000000).filter Nat.Prime).card = 56387 := by
  have hcount : windowCount 48000000 1000000 = 56387 := by decide +kernel
  exact (windowCount_correct 48000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_48

theorem blockCount_49 : ((Ico 49000000 50000000).filter Nat.Prime).card = 56603 := by
  have hcount : windowCount 49000000 1000000 = 56603 := by decide +kernel
  exact (windowCount_correct 49000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_49

theorem blockCount_50 : ((Ico 50000000 51000000).filter Nat.Prime).card = 56360 := by
  have hcount : windowCount 50000000 1000000 = 56360 := by decide +kernel
  exact (windowCount_correct 50000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_50

theorem blockCount_51 : ((Ico 51000000 52000000).filter Nat.Prime).card = 56349 := by
  have hcount : windowCount 51000000 1000000 = 56349 := by decide +kernel
  exact (windowCount_correct 51000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_51

theorem blockCount_52 : ((Ico 52000000 53000000).filter Nat.Prime).card = 56209 := by
  have hcount : windowCount 52000000 1000000 = 56209 := by decide +kernel
  exact (windowCount_correct 52000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_52

theorem blockCount_53 : ((Ico 53000000 54000000).filter Nat.Prime).card = 56151 := by
  have hcount : windowCount 53000000 1000000 = 56151 := by decide +kernel
  exact (windowCount_correct 53000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_53

theorem blockCount_54 : ((Ico 54000000 55000000).filter Nat.Prime).card = 55997 := by
  have hcount : windowCount 54000000 1000000 = 55997 := by decide +kernel
  exact (windowCount_correct 54000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_54

theorem blockCount_55 : ((Ico 55000000 56000000).filter Nat.Prime).card = 56130 := by
  have hcount : windowCount 55000000 1000000 = 56130 := by decide +kernel
  exact (windowCount_correct 55000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_55

theorem blockCount_56 : ((Ico 56000000 57000000).filter Nat.Prime).card = 56105 := by
  have hcount : windowCount 56000000 1000000 = 56105 := by decide +kernel
  exact (windowCount_correct 56000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_56

theorem blockCount_57 : ((Ico 57000000 58000000).filter Nat.Prime).card = 55901 := by
  have hcount : windowCount 57000000 1000000 = 55901 := by decide +kernel
  exact (windowCount_correct 57000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_57

theorem blockCount_58 : ((Ico 58000000 59000000).filter Nat.Prime).card = 55978 := by
  have hcount : windowCount 58000000 1000000 = 55978 := by decide +kernel
  exact (windowCount_correct 58000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_58

theorem blockCount_59 : ((Ico 59000000 60000000).filter Nat.Prime).card = 55801 := by
  have hcount : windowCount 59000000 1000000 = 55801 := by decide +kernel
  exact (windowCount_correct 59000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_59

theorem blockCount_60 : ((Ico 60000000 61000000).filter Nat.Prime).card = 55930 := by
  have hcount : windowCount 60000000 1000000 = 55930 := by decide +kernel
  exact (windowCount_correct 60000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_60

theorem blockCount_61 : ((Ico 61000000 62000000).filter Nat.Prime).card = 55555 := by
  have hcount : windowCount 61000000 1000000 = 55555 := by decide +kernel
  exact (windowCount_correct 61000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_61

theorem blockCount_62 : ((Ico 62000000 63000000).filter Nat.Prime).card = 55706 := by
  have hcount : windowCount 62000000 1000000 = 55706 := by decide +kernel
  exact (windowCount_correct 62000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_62

theorem blockCount_63 : ((Ico 63000000 64000000).filter Nat.Prime).card = 55780 := by
  have hcount : windowCount 63000000 1000000 = 55780 := by decide +kernel
  exact (windowCount_correct 63000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_63

theorem blockCount_64 : ((Ico 64000000 65000000).filter Nat.Prime).card = 55468 := by
  have hcount : windowCount 64000000 1000000 = 55468 := by decide +kernel
  exact (windowCount_correct 64000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_64

theorem blockCount_65 : ((Ico 65000000 66000000).filter Nat.Prime).card = 55569 := by
  have hcount : windowCount 65000000 1000000 = 55569 := by decide +kernel
  exact (windowCount_correct 65000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_65

theorem blockCount_66 : ((Ico 66000000 67000000).filter Nat.Prime).card = 55644 := by
  have hcount : windowCount 66000000 1000000 = 55644 := by decide +kernel
  exact (windowCount_correct 66000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_66

theorem blockCount_67 : ((Ico 67000000 68000000).filter Nat.Prime).card = 55575 := by
  have hcount : windowCount 67000000 1000000 = 55575 := by decide +kernel
  exact (windowCount_correct 67000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_67

theorem blockCount_68 : ((Ico 68000000 69000000).filter Nat.Prime).card = 55332 := by
  have hcount : windowCount 68000000 1000000 = 55332 := by decide +kernel
  exact (windowCount_correct 68000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_68

theorem blockCount_69 : ((Ico 69000000 70000000).filter Nat.Prime).card = 55390 := by
  have hcount : windowCount 69000000 1000000 = 55390 := by decide +kernel
  exact (windowCount_correct 69000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_69

end LeanLab.BS2022GRH.SchoenfeldWindowCounts883
