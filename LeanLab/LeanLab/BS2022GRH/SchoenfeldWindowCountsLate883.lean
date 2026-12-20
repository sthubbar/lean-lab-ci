/- AI wrote this Lean code for CODEX task883. Goldbach is open.
Exact prime count blocks for the endpoint computation in Schoenfeld 1976 p. 340. -/
import LeanLab.BS2022GRH.SchoenfeldBitCount883

namespace LeanLab.BS2022GRH.SchoenfeldWindowCounts883

open Finset SchoenfeldBitCount883

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem blockCount_70 : ((Ico 70000000 71000000).filter Nat.Prime).card = 55309 := by
  have hcount : windowCount 70000000 1000000 = 55309 := by decide +kernel
  exact (windowCount_correct 70000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_70

theorem blockCount_71 : ((Ico 71000000 72000000).filter Nat.Prime).card = 55285 := by
  have hcount : windowCount 71000000 1000000 = 55285 := by decide +kernel
  exact (windowCount_correct 71000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_71

theorem blockCount_72 : ((Ico 72000000 73000000).filter Nat.Prime).card = 55431 := by
  have hcount : windowCount 72000000 1000000 = 55431 := by decide +kernel
  exact (windowCount_correct 72000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_72

theorem blockCount_73 : ((Ico 73000000 74000000).filter Nat.Prime).card = 55165 := by
  have hcount : windowCount 73000000 1000000 = 55165 := by decide +kernel
  exact (windowCount_correct 73000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_73

theorem blockCount_74 : ((Ico 74000000 75000000).filter Nat.Prime).card = 55050 := by
  have hcount : windowCount 74000000 1000000 = 55050 := by decide +kernel
  exact (windowCount_correct 74000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_74

theorem blockCount_75 : ((Ico 75000000 76000000).filter Nat.Prime).card = 55307 := by
  have hcount : windowCount 75000000 1000000 = 55307 := by decide +kernel
  exact (windowCount_correct 75000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_75

theorem blockCount_76 : ((Ico 76000000 77000000).filter Nat.Prime).card = 54924 := by
  have hcount : windowCount 76000000 1000000 = 54924 := by decide +kernel
  exact (windowCount_correct 76000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_76

theorem blockCount_77 : ((Ico 77000000 78000000).filter Nat.Prime).card = 55009 := by
  have hcount : windowCount 77000000 1000000 = 55009 := by decide +kernel
  exact (windowCount_correct 77000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_77

theorem blockCount_78 : ((Ico 78000000 79000000).filter Nat.Prime).card = 54900 := by
  have hcount : windowCount 78000000 1000000 = 54900 := by decide +kernel
  exact (windowCount_correct 78000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_78

theorem blockCount_79 : ((Ico 79000000 80000000).filter Nat.Prime).card = 54938 := by
  have hcount : windowCount 79000000 1000000 = 54938 := by decide +kernel
  exact (windowCount_correct 79000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_79

theorem blockCount_80 : ((Ico 80000000 81000000).filter Nat.Prime).card = 55027 := by
  have hcount : windowCount 80000000 1000000 = 55027 := by decide +kernel
  exact (windowCount_correct 80000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_80

theorem blockCount_81 : ((Ico 81000000 82000000).filter Nat.Prime).card = 55021 := by
  have hcount : windowCount 81000000 1000000 = 55021 := by decide +kernel
  exact (windowCount_correct 81000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_81

theorem blockCount_82 : ((Ico 82000000 83000000).filter Nat.Prime).card = 54887 := by
  have hcount : windowCount 82000000 1000000 = 54887 := by decide +kernel
  exact (windowCount_correct 82000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_82

theorem blockCount_83 : ((Ico 83000000 84000000).filter Nat.Prime).card = 54822 := by
  have hcount : windowCount 83000000 1000000 = 54822 := by decide +kernel
  exact (windowCount_correct 83000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_83

theorem blockCount_84 : ((Ico 84000000 85000000).filter Nat.Prime).card = 54592 := by
  have hcount : windowCount 84000000 1000000 = 54592 := by decide +kernel
  exact (windowCount_correct 84000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_84

theorem blockCount_85 : ((Ico 85000000 86000000).filter Nat.Prime).card = 54739 := by
  have hcount : windowCount 85000000 1000000 = 54739 := by decide +kernel
  exact (windowCount_correct 85000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_85

theorem blockCount_86 : ((Ico 86000000 87000000).filter Nat.Prime).card = 54710 := by
  have hcount : windowCount 86000000 1000000 = 54710 := by decide +kernel
  exact (windowCount_correct 86000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_86

theorem blockCount_87 : ((Ico 87000000 88000000).filter Nat.Prime).card = 54652 := by
  have hcount : windowCount 87000000 1000000 = 54652 := by decide +kernel
  exact (windowCount_correct 87000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_87

theorem blockCount_88 : ((Ico 88000000 89000000).filter Nat.Prime).card = 54733 := by
  have hcount : windowCount 88000000 1000000 = 54733 := by decide +kernel
  exact (windowCount_correct 88000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_88

theorem blockCount_89 : ((Ico 89000000 90000000).filter Nat.Prime).card = 54389 := by
  have hcount : windowCount 89000000 1000000 = 54389 := by decide +kernel
  exact (windowCount_correct 89000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_89

theorem blockCount_90 : ((Ico 90000000 91000000).filter Nat.Prime).card = 54705 := by
  have hcount : windowCount 90000000 1000000 = 54705 := by decide +kernel
  exact (windowCount_correct 90000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_90

theorem blockCount_91 : ((Ico 91000000 92000000).filter Nat.Prime).card = 54578 := by
  have hcount : windowCount 91000000 1000000 = 54578 := by decide +kernel
  exact (windowCount_correct 91000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_91

theorem blockCount_92 : ((Ico 92000000 93000000).filter Nat.Prime).card = 54444 := by
  have hcount : windowCount 92000000 1000000 = 54444 := by decide +kernel
  exact (windowCount_correct 92000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_92

theorem blockCount_93 : ((Ico 93000000 94000000).filter Nat.Prime).card = 54423 := by
  have hcount : windowCount 93000000 1000000 = 54423 := by decide +kernel
  exact (windowCount_correct 93000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_93

theorem blockCount_94 : ((Ico 94000000 95000000).filter Nat.Prime).card = 54645 := by
  have hcount : windowCount 94000000 1000000 = 54645 := by decide +kernel
  exact (windowCount_correct 94000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_94

theorem blockCount_95 : ((Ico 95000000 96000000).filter Nat.Prime).card = 54452 := by
  have hcount : windowCount 95000000 1000000 = 54452 := by decide +kernel
  exact (windowCount_correct 95000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_95

theorem blockCount_96 : ((Ico 96000000 97000000).filter Nat.Prime).card = 54364 := by
  have hcount : windowCount 96000000 1000000 = 54364 := by decide +kernel
  exact (windowCount_correct 96000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_96

theorem blockCount_97 : ((Ico 97000000 98000000).filter Nat.Prime).card = 54431 := by
  have hcount : windowCount 97000000 1000000 = 54431 := by decide +kernel
  exact (windowCount_correct 97000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_97

theorem blockCount_98 : ((Ico 98000000 99000000).filter Nat.Prime).card = 54127 := by
  have hcount : windowCount 98000000 1000000 = 54127 := by decide +kernel
  exact (windowCount_correct 98000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_98

theorem blockCount_99 : ((Ico 99000000 100000000).filter Nat.Prime).card = 54332 := by
  have hcount : windowCount 99000000 1000000 = 54332 := by decide +kernel
  exact (windowCount_correct 99000000 1000000 (by decide) (by decide) (by decide)).symm.trans hcount

#print axioms blockCount_99

end LeanLab.BS2022GRH.SchoenfeldWindowCounts883
