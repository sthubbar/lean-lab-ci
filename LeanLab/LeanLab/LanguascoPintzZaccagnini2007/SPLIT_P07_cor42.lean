import LeanLab.LanguascoPintzZaccagnini2007.Assembly481

/-!
Job P07. Split of `cor42_published131`, P0045 page 6, Corollary 4.2 on J(X) = [2X/3, X].

A full proof is out of reach: the corollary rests on three published theorems that Mathlib does
not have. The split is into exactly those three, each already a named leaf with sorry in this
folder, so this file adds no sorry and repeats none.

1. `pintz_explicit_formula481 : Lemma41Statement481`, Decomp481a.lean. Lemma 4.1 of P0045,
   which is Pintz, ELAZ 2004, Theorem 10: the explicit formula for the binary major arc integral.
2. `jutila_density481 : JutilaStatement481`, Decomp481a.lean. Jutila 1977, the density bound
   after display 8 of P0045: boundedly many zeros in the box, counted with multiplicity.
3. `iwaniec_zero_free481 : IwaniecStatement481`, Decomp481b.lean. Iwaniec 1974, Theorem 2: the
   zero free region for nonreal primitive characters in terms of the odd radical.

Everything else on the way is proved in Decomp481b.lean and Decomp481c.lean:
`davenport_classification481`, `real_zero_bound481`, `indexed_zero_count481`,
`gamma_pair_bound481`, `explicit_formula_reduction481` and `exceptional_radical481`.

`cor42_of_three_leaves_P07` below is the split as an implication with the three theorems as
hypotheses; it has no sorry in its closure. `cor42_published131_P07` feeds it the three leaves,
and DecompJ218.lean sets `cor42_published131` equal to it. So the target has no sorry of its own
and is CONDITIONAL on leaves 1 to 3. It is not PROVED.

To make this import order possible, the definitions the leaves need were moved word for word from
DecompJ218.lean to DecompJ218Head.lean, and Decomp481a.lean now imports that head file.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

/-- P0045 page 6, Corollary 4.2 on J(X), from the three published inputs as hypotheses.
The real zero bound of Pintz and of Goldfeld and Schinzel is supplied by the proved
`real_zero_bound481`. CONDITIONAL ON `Lemma41Statement481`, `JutilaStatement481` and
`IwaniecStatement481`; no sorry in its closure. -/
theorem cor42_of_three_leaves_P07 (hexp : Lemma41Statement481) (hjut : JutilaStatement481)
    (hiw : IwaniecStatement481) : Cor42OnWindow131 evenJ131 := by
  intro η hη
  obtain ⟨K₁, Cstar, A, H, T, hC, hA, hH, hT, Xf, hf⟩ :=
    explicit_formula_reduction481 hexp hjut indexed_zero_count481 gamma_pair_bound481 η hη
  obtain ⟨c, hc, Xr, hr⟩ := exceptional_radical481 davenport_classification481
    real_zero_bound481 hiw H T hH hT
  refine ⟨K₁, Cstar, c, A, hC, hc, hA, max Xf Xr, ?_⟩
  intro X hX
  obtain ⟨P, E, hP, hcard, hsource, hgood, hall⟩ :=
    hf X ((le_max_left _ _).trans hX)
  refine ⟨P, E, hP, ⟨hcard, ?_⟩, hgood, hall⟩
  intro r hmem
  obtain ⟨z, hz, hzr⟩ := hsource r hmem
  simpa only [hzr] using hr X ((le_max_right _ _).trans hX) P hP z hz

/-- The statement of `cor42_published131`, from the three cited leaves. No sorry of its own.
CONDITIONAL on `pintz_explicit_formula481`, `jutila_density481` and `iwaniec_zero_free481`,
all three still open. -/
theorem cor42_published131_P07 : Cor42OnWindow131 evenJ131 :=
  cor42_of_three_leaves_P07 pintz_explicit_formula481 jutila_density481 iwaniec_zero_free481

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.cor42_of_three_leaves_P07
#print axioms LeanLab.LPZ2007.cor42_published131_P07
