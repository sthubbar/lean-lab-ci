/-
P0088 page 10 Lemma 3.2 with arbitrary fixed divisor powers.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeTwoDivisorEnergy870
import LeanLab.KumchevLiu2007.Prep1122KLLemma31Cases

namespace LeanLab.KumchevLiu2007.Task791

open Filter Finset MeasureTheory BlockSplit628
open scoped BigOperators Interval Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 10 Lemma 3.2 with both fixed divisor powers.
Regrouping the products gives the exact sealed quadratic Type II estimate. -/
theorem lemma32_clean : type_of% @Prep1122KLLemma31Cases.lemma32 :=
  Prep1122KLLemma31Cases.lemma32

end LeanLab.KumchevLiu2007.Task791
