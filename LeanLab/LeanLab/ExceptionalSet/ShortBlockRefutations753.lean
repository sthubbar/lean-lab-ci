import LeanLab.ExceptionalSet.KarLemma2Full753
import LeanLab.ExceptionalSet.FALSE_leaf_polynomial_block_sum
import LeanLab.ExceptionalSet.FALSE_leaf_small_block_sum_bound

/-! The exact negations of the short block auxiliary statements.
AI wrote the Lean code. -/

namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit.Small753

/-- The quadratic witness refutes the sealed polynomial block statement.
The Weyl premise is supplied by the full Lemma 2 proof. -/
theorem not_leaf_polynomial_block_sum753 : ¬ type_of% @leaf_polynomial_block_sum :=
  fun h => (leaf_polynomial_block_sum_iff_not_lemma2.mp h) karLemma2_proved753

/-- The quadratic witness refutes the sealed bound for all short derivative blocks. -/
theorem not_leaf_small_block_sum_bound753 : ¬ type_of% @leaf_small_block_sum_bound :=
  fun h => (leaf_small_block_sum_bound_iff_not_lemma2.mp h) karLemma2_proved753

#print axioms not_leaf_polynomial_block_sum753
#print axioms not_leaf_small_block_sum_bound753

end LeanLab.ExceptionalSet.U1539.KaracubaSplit.Small753
