/-
P0088 pages 5 to 7 displays 16 to 28 and page 15.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Eq33RouteE
import LeanLab.KumchevLiu2007.Decomp556b

namespace LeanLab.KumchevLiu2007.BlockSplit628

open LeanLab.KumchevLiu2007

/-- P0088 pages 5 to 7 displays 16 through 28 in the sealed transcription.
On the nonempty length range, the transcribed prime character input is
inconsistent. Above the length range the conclusion is vacuous. -/
theorem major_arc_transference_vacuous : type_of% @Task556b.major_arc_transference := by
  intro A B ε hA hB hε hprime _
  by_cases hεhi : ε ≤ 11 / 36
  · exact False.elim (Eq33RouteE.prime_short_interval_character_statement_fails B ε
      (by linarith) hε hεhi hprime)
  · refine ⟨1, 2, by norm_num, by norm_num, ?_⟩
    intro X H hX hlo hhi _
    exact False.elim (hεhi (Task556a.written_range_epsilon_le (by linarith) hlo hhi))

end LeanLab.KumchevLiu2007.BlockSplit628
