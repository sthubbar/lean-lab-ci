import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux13GridPart0_k7q2
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux13GridPart1_k7q2
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux13GridPart2_k7q2
/-!
# Helper module for Feed1122BandZeroFree: conductor thirteen grid checks (tag k7q2)
-/
namespace LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux13
set_option maxHeartbeats 40000000
set_option Elab.async false
set_option maxRecDepth 200000

lemma grid_check_thirteen_k7q2 (i : Fin 29) (j : Fin 11) :
    let gadd := fun z w : ℚ × ℚ => (z.1 + w.1, z.2 + w.2)
    let gsub := fun z w : ℚ × ℚ => (z.1 - w.1, z.2 - w.2)
    let gmul := fun z w : ℚ × ℚ => (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
    let gscale := fun (r : ℚ) (z : ℚ × ℚ) => (r * z.1, r * z.2)
    let gpow : ℚ × ℚ → ℕ → ℚ × ℚ := fun z n => Nat.rec (1, 0) (fun _ acc => gmul z acc) n
    let ginv := fun z : ℚ × ℚ => (z.1 / (z.1 ^ 2 + z.2 ^ 2), -z.2 / (z.1 ^ 2 + z.2 ^ 2))
    let gdiv := fun z w : ℚ × ℚ => gmul z (ginv w)
    let gnorm2 := fun z : ℚ × ℚ => z.1 ^ 2 + z.2 ^ 2
    let gabs1 := fun z : ℚ × ℚ => |z.1| + |z.2|
    let logC : ℕ → ℚ := fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0
    let sum6 : (ℕ → ℚ × ℚ) → ℚ × ℚ := fun f => (Finset.Icc 1 (13 - 1)).sum f
    let Rcoef : ℚ → ℚ → ℕ → ℕ → ℚ × ℚ := fun σ t a j =>
      let M := 4 * 13 + a; let s : ℚ × ℚ := (σ, t); let inv := gdiv (1, 0) (gsub s (1, 0));
      if j = 0 then gadd (gadd (gscale ((M : ℚ) / (13 : ℚ)) inv) ((1 / 2, 0) : ℚ × ℚ))
        (gscale (((13 : ℚ) / (12 * (M : ℚ)))) s)
      else if j = 1 then gadd (gscale (-((M : ℚ) / (13 : ℚ))) (gmul inv inv))
        ((((13 : ℚ) / (12 * (M : ℚ))), 0) : ℚ × ℚ)
      else gscale ((if j % 2 = 0 then ((M : ℚ) / (13 : ℚ)) else -((M : ℚ) / (13 : ℚ))))
        (gpow inv (j + 1))
    let Tcoef : (ℕ → ℚ × ℚ) → ℚ → ℚ → ℕ → ℕ → ℚ × ℚ := fun B σ t k a =>
      gadd (if k ≤ 8 then (Finset.range 4).sum (fun n =>
          gscale (((-1 : ℚ) ^ k) * (logC (13 * n + a)) ^ k / ((Nat.factorial k : ℚ))) (B (13 * n + a)))
        else (0, 0))
        (gmul (B (4 * 13 + a)) ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum fun j =>
          gscale ((((-1 : ℚ) ^ (k - j)) * (logC (4 * 13 + a)) ^ (k - j)) / ((Nat.factorial (k - j) : ℚ)))
            (Rcoef σ t a j)))
    let Acoef : (ℕ → ℚ × ℚ) → (ℕ → ℚ × ℚ) → ℚ → ℚ → ℕ → ℚ × ℚ := fun w B σ t k =>
      sum6 fun a => gmul (w a) (Tcoef B σ t k a)
    let smax := min 1 ((cellSig13_k7q2 i.val) + (cellDs13_k7q2 i.val))
    let tmax := min ((cellT13_k7q2 i.val) + (cellDt13_k7q2 i.val)) ((132 : ℚ) / 100)
    let Eb := (smax ^ 2 + smax + 1 / 2 + tmax ^ 2) / 12 * (13 : ℚ) * ((539917 : ℚ) / 20000000) * (cellCsigma13_k7q2 i.val)
    let derivsum := (Finset.range 16).sum fun m => gabs1 (Acoef (wOf13_k7q2 j.val) (Btab13_k7q2 i.val) (cellSig13_k7q2 i.val) (cellT13_k7q2 i.val) (m + 1)) * (cellRc13_k7q2 i.val) ^ (m + 1)
    let rhs := Eb + (cellEp13_k7q2 i.val) + derivsum + 1 / 10000
    let TC := fun z : ℚ × ℚ => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
    decide (gnorm2 (Acoef (wOf13_k7q2 j.val) (Btab13_k7q2 i.val) (cellSig13_k7q2 i.val) (cellT13_k7q2 i.val) 0) ≥ rhs ^ 2) = true := by
  by_cases h0 : i.val < 10
  · exact grid_check_thirteen_part0_k7q2 i j h0
  · by_cases h1 : i.val < 19
    · exact grid_check_thirteen_part1_k7q2 i j (by omega) h1
    · exact grid_check_thirteen_part2_k7q2 i j (by omega)

end LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux13
