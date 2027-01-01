/-
Finite arithmetic for the g window at modulus three.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.NormNum

namespace LeanLab.BHP1997.GWindowTask973

def windowScale : ℕ := 3000000000000

def roughPrimes : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31]

def lowerEndpoint (d : ℕ) : ℕ := max windowScale (d * windowScale / 54)

def upperEndpoint (d : ℕ) : ℕ := 2 * windowScale - d

def progressionWeight (Y d L U M r : ℕ) : ℤ :=
  let a := (L - r) / M
  let b := (U - r) / M
  ((b - a : ℕ) : ℤ) *
    (27 * (2 * (r : ℤ) + (M : ℤ) * ((a : ℤ) + b + 1)) - (d : ℤ) * Y)

def siftedProgressionWeight (Y d L U : ℕ) : List ℕ → ℕ → ℕ → ℤ
  | [], M, r => progressionWeight Y d L U M r
  | p :: ps, M, r =>
      if hp : M.Coprime p then
        siftedProgressionWeight Y d L U ps M r -
          siftedProgressionWeight Y d L U ps (M * p) (Nat.chineseRemainder hp r 0) -
          if d % p = 0 then 0 else
            siftedProgressionWeight Y d L U ps (M * p) (Nat.chineseRemainder hp r (p - d % p))
      else 0

def contribution (d : ℕ) : ℤ :=
  let Y := 3000000000000
  let ps := [5, 7, 11, 13, 17, 19, 23, 29, 31]
  let sumOver := siftedProgressionWeight Y d (max Y (d * Y / 54)) (2 * Y - d) ps 6
  if d % 3 = 0 then sumOver 1 + sumOver 5
  else if d % 3 = 1 then -sumOver 1 else -sumOver 5

def exactNumerator : ℤ :=
  ((List.range 54).map fun k => (if k = 0 then 1 else 2) * contribution (2 * k)).sum

def permittedCount (d : ℕ) (ps : List ℕ) : ℤ :=
  (ps.map fun (p : ℕ) => (p : ℤ) - (if d % p = 0 then 1 else 2)).prod

def pairResidueCount (d : ℕ) : ℤ :=
  (if d % 3 = 0 then 2 else -1) *
    (roughPrimes.map fun (p : ℕ) => (p : ℤ) - if d % p = 0 then 1 else 2).prod

def weightedPairLength (d : ℕ) : ℤ :=
  let L := lowerEndpoint d
  let U := upperEndpoint d
  (U - L : ℕ) * (27 * ((U : ℤ) + L + 1) - (d : ℤ) * windowScale)

def expectedNumerator : ℤ :=
  ((List.range 54).map fun k =>
    (if k = 0 then 1 else 2) * pairResidueCount (2 * k) * weightedPairLength (2 * k)).sum

end LeanLab.BHP1997.GWindowTask973
