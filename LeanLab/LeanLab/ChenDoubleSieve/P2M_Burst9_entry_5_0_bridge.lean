/-
Bridge for P2M port 20261213, entry_5_0. The Prove2Me proof states the entry over mirrored definitions
`LL_Burst9MatrixC1.*`; a direct `exact` makes the kernel unfold the Xi1 branch and time out, so each mirrored
definition is rewritten to the lab definition one step at a time instead.
AI wrote the port wrapper.
-/
import LeanLab.ChenDoubleSieve.Table1Algebra
import LeanLab.ChenDoubleSieve.P2M_Burst9_entry_5_0
open LeanLab.ChenDoubleSieve
noncomputable section
namespace LeanLab.P2M.B9_entry_5_0_bridge
open Real
theorem ind_eq : LL_Burst9MatrixC1.ind = Wu04Functional.ind := rfl
theorem sigma_eq : LL_Burst9MatrixC1.sigma = Wu04Integral.sigma := rfl
theorem sigma0_eq : LL_Burst9MatrixC1.sigma0 = Wu04Integral.sigma0 := by
  funext t; unfold LL_Burst9MatrixC1.sigma0 Wu04Integral.sigma0; rw [sigma_eq]
theorem Xi1_eq : LL_Burst9MatrixC1.Xi1 = Wu04Functional.Xi1 := by
  funext s sp t; unfold LL_Burst9MatrixC1.Xi1 Wu04Functional.Xi1; rw [sigma0_eq, ind_eq]
theorem grid_eq : LL_Burst9MatrixC1.grid = Wu04Functional.grid := rfl
theorem tableSp_eq : LL_Burst9MatrixC1.tableSp = Wu04Functional.tableSp := rfl
theorem cand_eq : LL_Burst9MatrixC1.candidateMatrixQ = Wu04Table.candidateMatrixQ := rfl
theorem hk (t : ℝ) : LL_Burst9MatrixC1.tableKernel 5 t = Wu04Table.tableKernel 5 t := by
  unfold LL_Burst9MatrixC1.tableKernel Wu04Table.tableKernel
  rw [dif_neg (by decide), dif_neg (by decide), Xi1_eq, grid_eq, tableSp_eq]
theorem im50 : LL_Burst9MatrixC1.integralMatrix 5 0 = Wu04Table.integralMatrix 5 0 := by
  unfold LL_Burst9MatrixC1.integralMatrix Wu04Table.integralMatrix
  simp only [hk, grid_eq]
theorem bridge : (Wu04Table.candidateMatrixQ 5 0 : ℝ) ≤ Wu04Table.integralMatrix 5 0 := by
  have h := LeanLab.P2M.B9_entry_5_0.solution
  rw [im50, cand_eq] at h
  exact h
end LeanLab.P2M.B9_entry_5_0_bridge
