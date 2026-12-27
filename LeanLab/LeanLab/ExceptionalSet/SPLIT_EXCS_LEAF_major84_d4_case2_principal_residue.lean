/-
OPUS-EXCS. Proof of the leaf `LEAF_major84_d4_case2_principal_residue` of
ExceptionalSet/SPLIT_LEAF_major84_d4_case2_principal.lean, line 40.

The identity is pure bookkeeping: it holds for every function in the place of
`majorJ`. The theorem below is the target statement character for character, with
`majorJ` turned into the bound variable `majorJ`; `aa`, `bb`, `dd`, `QQ` and `ee` are
the real definitions, imported from Lu2010Assembly and Lu2010Orth, the modules the
target file opens. The target follows by applying it to the real `majorJ`, see
research/opus-wave/EXCS/MANIFEST.tsv. AI wrote this file.
-/
import LeanLab.ExceptionalSet.Lu2010Assembly
import LeanLab.ExceptionalSet.Lu2010Orth

namespace LeanLab.ExceptionalSet.OpusEXCS
open LeanLab.ExceptionalSet
open LeanLab.ExceptionalSet.Lu2010Assembly
open Filter MeasureTheory Topology Finset Real

theorem LEAF_major84_d4_case2_principal_residue_general
    (majorJ : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℂ) (N k : ℕ) :
    (∑ q ∈ ({1} : Finset ℕ),
      ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        ∫ z in (-1 / (q * Lu2010Orth.QQ N))..(1 / (q * Lu2010Orth.QQ N)),
          ∫ t in aa N..bb N,
            majorJ N q h (t * dd N + dd N) (t * dd N) z *
              majorJ N q h (N - t * dd N) (N - t * dd N - dd N) z *
              Lu2010Orth.ee (-(k : ℝ) * ((h : ℝ) / q + z))) =
    ∫ z in (-1 / Lu2010Orth.QQ N)..(1 / Lu2010Orth.QQ N),
      ∫ t in aa N..bb N,
        majorJ N 1 0 (t * dd N + dd N) (t * dd N) z *
          majorJ N 1 0 (N - t * dd N) (N - t * dd N - dd N) z *
          Lu2010Orth.ee (-(k : ℝ) * z) := by
  have hr : (Finset.range 1).filter (fun h => Nat.Coprime h 1) = {0} := by decide
  rw [Finset.sum_singleton, hr, Finset.sum_singleton]
  simp

#print axioms LEAF_major84_d4_case2_principal_residue_general

end LeanLab.ExceptionalSet.OpusEXCS
