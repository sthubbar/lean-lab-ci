import Mathlib
import LeanLab.P2M.Defs.Def_LL_Burst9MatrixR3_Xi1
import LeanLab.P2M.Defs.Def_LL_Burst9MatrixR3_Xi2
import LeanLab.P2M.Defs.Def_LL_Burst9MatrixR3_tableParams
import LeanLab.P2M.Defs.Def_LL_Burst9MatrixR3_grid
import LeanLab.P2M.Defs.Def_LL_Burst9MatrixR3_tableSp

namespace LL_Burst9MatrixR3

noncomputable section

open Finset

def tableKernel (i : Fin 9) (t : ℝ) : ℝ :=
  if hi : i.val < 4 then Xi2 (tableParams ⟨i.val, hi⟩) t
  else Xi1 (grid ⟨i.val + 1, by omega⟩)
    (tableSp ⟨i.val - 4, by omega⟩) t

end

end LL_Burst9MatrixR3