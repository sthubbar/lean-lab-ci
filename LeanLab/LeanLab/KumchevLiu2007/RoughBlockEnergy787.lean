/-
Kumchev and Liu 2007, arXiv 0801.0130, pages 7 and 8 and page 15 display 52.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.FirstRoughBlock787
import LeanLab.KumchevLiu2007.DQThm1CharWiring
import LeanLab.KumchevLiu2007.DQMajorArcBlockDecisions
import LeanLab.KumchevLiu2007.GallagherTransfer768

namespace LeanLab.KumchevLiu2007.BlockSplit628

/-- Page 15 display 52 in the lab block range. The second sum over one
dyadic prime block includes the terminal interval of the square window. -/
theorem second_dyadic_block_clean : type_of% @Prep1121DKLRoughCut.second_dyadic_block :=
  block_prime_cofactor_dyadic_with_edge

/-- Page 15 display 52 in the lab block range. Sum the dyadic prime blocks
and absorb the square of their number into the logarithmic saving. -/
theorem second_sum_block_clean : type_of% @Prep1121KLRough.second_sum_block :=
  second_sum_block_of_dyadic

/-- Page 7 hypothesis A2.3 and page 15 display 52 in the lab block range.
Combine the two proved square-window bounds to control the actual rough sum. -/
theorem rough_block_bulk_clean : type_of% @Task628.rough_block_bulk :=
  DQThm1Char.rough_block_bulk_of_sums first_sum_block_clean second_sum_block_clean

/-- Pages 7 and 8 and page 15 display 52 in the lab block range. Add the
initial interval of the square window to the bulk minor arc bound. -/
theorem rough_block_energy_clean : type_of% @Task628.rough_block_energy :=
  DQMajorArcBlock.rough_block_energy_of_bulk rough_block_bulk_clean

/-- Page 16 Theorem 1 on the written range. Use the proved minor arc
bound and the major arc transfer. CONDITIONAL ON A12Corr and A22Corr. -/
theorem thm1_written_of_two_character_inputs : type_of% @DQThm1Char.thm1_written_of_char_inputs :=
  fun hp hr => DQMajorArcBlock.thm1_written_of_hyps
    (Task768.major_block_of_character_inputs hp hr) rough_block_bulk_clean

end LeanLab.KumchevLiu2007.BlockSplit628
