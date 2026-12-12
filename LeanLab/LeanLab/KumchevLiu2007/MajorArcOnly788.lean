/-
P0088 pages 7 and 8 displays 28 and 33 and page 16 display 55.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.DQMajorArcBlockDecisions
import LeanLab.KumchevLiu2007.RoughBlockClean788

namespace LeanLab.KumchevLiu2007.BlockSplit628

/-- P0088 page 8 display 33 on translated blocks.
CONDITIONAL ON the major arc block estimate from page 7 display 28. -/
theorem weighted_block_mean_square_of_major (hM : DQMajorArcBlock.MajorArcBlockHyp)
    (A : ℝ) (hA : 0 < A) : type_of% (Task628.weighted_block_mean_square A hA) :=
  DQMajorArcBlock.weighted_block_mean_square_of_hyps hM rough_block_bulk_clean A hA

/-- P0088 Theorem 1 on the written range of page 16 after display 55.
CONDITIONAL ON the major arc block estimate from page 7 display 28. -/
theorem thm1_written_of_major (hM : DQMajorArcBlock.MajorArcBlockHyp) :
    Task129W.kumchev_liu_thm1_written :=
  DQMajorArcBlock.thm1_written_of_hyps hM rough_block_bulk_clean

end LeanLab.KumchevLiu2007.BlockSplit628
