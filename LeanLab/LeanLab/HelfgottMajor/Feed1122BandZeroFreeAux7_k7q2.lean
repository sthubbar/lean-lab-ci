import LeanLab.HelfgottMajor.Feed1122BandZeroFreeGeneric_z4q7
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux7Data_t316
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAuxN_k7q2
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux7Base_k7q2
/-!
# Helper module for Feed1122BandZeroFree: conductor seven zero-free window (tag t316)
Self-contained proof of `LFunction_ne_zero_window_seven_k7q2` for primitive characters mod 7
on `0 < Re s < 1`, `1 < Im s <= 2 pi e / 7`. AI wrote this Lean code. Binary Goldbach is open.
-/
namespace LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux7K
open LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
open Complex Set Filter Topology
open MeasureTheory HurwitzZeta
open scoped ComplexConjugate
open LeanLab.HelfgottMajor.ZeroCount1623
set_option maxHeartbeats 40000000
set_option Elab.async false
set_option maxRecDepth 200000

lemma grid_checks_seven_8_all_k7q2 :
    let gadd := fun z w : ℚ×ℚ => (z.1+w.1,z.2+w.2); let gsub := fun z w : ℚ×ℚ => (z.1-w.1,z.2-w.2); let gmul := fun z w : ℚ×ℚ => (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1); let gscale := fun (r:ℚ) (z:ℚ×ℚ) => (r*z.1,r*z.2); let gpow : ℚ×ℚ → ℕ → ℚ×ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n; let ginv := fun z : ℚ×ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2)); let gdiv := fun z w : ℚ×ℚ => gmul z (ginv w); let gnorm2 := fun z : ℚ×ℚ => z.1^2 + z.2^2; let gabs1 := fun z : ℚ×ℚ => |z.1| + |z.2|; let round6 := fun x : ℚ => (⌊(10:ℚ)^6 * x⌋ : ℚ)/10^6; let gRound := fun z : ℚ×ℚ => (round6 z.1, round6 z.2); let logC : ℕ → ℚ := fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0; let baseT : ℕ → ℚ → ℚ → ℚ×ℚ := fun n σ t => let l : ℚ := logC n / 32; let z : ℚ×ℚ := (-σ*l, -t*l); (Finset.range 10).sum (fun j => gscale ((j.factorial:ℚ)⁻¹) (gpow z j)); let sum3 : (ℕ → ℚ×ℚ) → ℚ×ℚ := fun f => gadd (gadd (f 0) (f 1)) (f 2); let sumQ : ℕ → (ℕ → ℚ×ℚ) → ℚ×ℚ := fun q f => (Finset.Icc 1 q).sum f;  let Rcoef : ℕ → ℚ → ℚ → ℕ → ℕ → ℚ×ℚ := fun q σ t a j => let M := 3*q + a; let s : ℚ×ℚ := (σ,t); let inv := gdiv (1,0) (gsub s (1,0)); if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s) else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ) else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1)); let Tcoef : ℕ → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℕ → ℚ×ℚ := fun q B σ t k a => gadd (if k ≤ 8 then sum3 (fun n => gscale (((-1 : ℚ)^k) * (logC (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a))) else (0,0)) (gmul (B (3*q+a)) ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum fun j => gscale ((((-1 : ℚ)^(k-j)) * (logC (3*q+a))^(k-j)) / ((Nat.factorial (k-j) : ℚ))) (Rcoef q σ t a j))); let Acoef : ℕ → (ℕ → ℚ×ℚ) → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℚ×ℚ := fun q w B σ t k => sumQ q fun a => gmul (w a) (Tcoef q B σ t k a); let hrhs : ℕ → (ℕ → ℚ×ℚ) → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ := fun q w B σ t Tb Cσ sumU => let smax := min 1 (σ + 1/16); let tmax := min (t + 7/200) Tb; let Eb := (smax^2 + smax + 1/2 + tmax^2)/12 * (q : ℚ) * sumU * Cσ; let derivsum := (Finset.range 16).sum fun j => gabs1 (Acoef q w B σ t (j + 1)) * (72/1000)^(j + 1); Eb + 1/20 + (q : ℚ) * (19/1000) + derivsum + 1/100; let checkCase := fun q w B σ t Tb Cσ sumU => decide (gnorm2 (Acoef q w B σ t 0) ≥ (hrhs q w B σ t Tb Cσ sumU)^2);
    let sigOf : ℕ → ℚ := fun i => if i < 17 then (9/16:ℚ) else if i < 34 then (11/16:ℚ) else if i < 51 then (13/16:ℚ) else (15/16:ℚ)
    let tOf : ℕ → ℚ := fun i => if i % 17 = 0 then (((207:ℚ)/(200)) : ℚ) else if i % 17 = 1 then (((221:ℚ)/(200)) : ℚ) else if i % 17 = 2 then (((47:ℚ)/(40)) : ℚ) else if i % 17 = 3 then (((249:ℚ)/(200)) : ℚ) else if i % 17 = 4 then (((263:ℚ)/(200)) : ℚ) else if i % 17 = 5 then (((277:ℚ)/(200)) : ℚ) else if i % 17 = 6 then (((291:ℚ)/(200)) : ℚ) else if i % 17 = 7 then (((61:ℚ)/(40)) : ℚ) else if i % 17 = 8 then (((319:ℚ)/(200)) : ℚ) else if i % 17 = 9 then (((333:ℚ)/(200)) : ℚ) else if i % 17 = 10 then (((347:ℚ)/(200)) : ℚ) else if i % 17 = 11 then (((361:ℚ)/(200)) : ℚ) else if i % 17 = 12 then (((15:ℚ)/(8)) : ℚ) else if i % 17 = 13 then (((389:ℚ)/(200)) : ℚ) else if i % 17 = 14 then (((403:ℚ)/(200)) : ℚ) else if i % 17 = 15 then (((417:ℚ)/(200)) : ℚ) else if i % 17 = 16 then (((431:ℚ)/(200)) : ℚ) else 0
    let csigOf : ℕ → ℚ := fun i => if i < 17 then (2/3:ℚ) else if i < 34 then (8/13:ℚ) else if i < 51 then (4/7:ℚ) else (8/15:ℚ)
    ∀ (i : Fin 68) (j : Fin 5), (j.val < 4 ∨ i.val % 17 < 14) →
      checkCase 7 (wOf7_k7q2 j.val) (Btab7_8_k7q2 i.val) (sigOf i.val) (tOf i.val) (244/100)
        (csigOf i.val) (14171/250000) = true
    := by
  intro gadd gsub gmul gscale gpow ginv gdiv gnorm2 gabs1 round6 gRound logC baseT sum3 sumQ Rcoef Tcoef Acoef hrhs checkCase sigOf tOf csigOf i j hok
  by_cases h0 : i.val < 17
  · exact grid_checks_seven_8_part0_k7q2 i j (by omega) h0 hok
  · by_cases h1 : i.val < 34
    · exact grid_checks_seven_8_part1_k7q2 i j (by omega) h1 hok
    · by_cases h2 : i.val < 51
      · exact grid_checks_seven_8_part2_k7q2 i j (by omega) h2 hok
      · exact grid_checks_seven_8_part3_k7q2 i j (by omega) (by omega) hok

lemma Btab7_8_one_k7q2 (i : Fin 68) : Btab7_8_k7q2 i.val 1 = (1, 0) := by
  fin_cases i <;> decide +kernel

lemma Btab7_M_one_k7q2 (i : Fin 12) : Btab7_M_t316 i.val 1 = (1, 0) := by
  fin_cases i <;> decide +kernel

lemma Btab7_T_one_k7q2 (i : Fin 16) : Btab7_T_t316 i.val 1 = (1, 0) := by
  fin_cases i <;> decide +kernel

lemma Btab7_Z3a_one_k7q2 (i : Fin 6) : Btab7_Z3a_t316 i.val 1 = (1, 0) := by
  fin_cases i <;> decide +kernel

lemma Btab7_Z3b_one_k7q2 (i : Fin 12) : Btab7_Z3b_t316 i.val 1 = (1, 0) := by
  fin_cases i <;> decide +kernel

lemma LFunction_ne_zero_of_N3_cell_k7q2 (χ : DirichletCharacter ℂ 7) (j : Fin 5)
    (hrow : ∀ a ∈ (Finset.Icc 1 7 : Finset ℕ),
      ‖χ a - (((wOf7_k7q2 j.val a).1 : ℂ) + ((wOf7_k7q2 j.val a).2 : ℂ) * Complex.I)‖ ≤ 1 / 100000000)
    (s : ℂ) (hsre0 : 1 / 2 ≤ s.re) (hsre1 : s.re ≤ 1)
    (hsim0 : 1 < s.im) (hsimTb : s.im ≤ (244 / 100 : ℝ))
    (σ t Cσ : ℚ) (B : ℕ → ℚ × ℚ)
    (hσ0 : (1 / 2 : ℚ) ≤ σ) (hσ1 : σ ≤ 1) (ht1 : (1 : ℚ) ≤ t) (ht6 : t ≤ 57 / 10)
    (hσc0 : (σ : ℝ) - 1 / 16 ≤ s.re) (hσc1 : s.re ≤ (σ : ℝ) + 1 / 16)
    (htc0 : (t : ℝ) - 7 / 200 ≤ s.im) (htc1 : s.im ≤ (t : ℝ) + 7 / 200)
    (hCσ : 1 / (s.re + 1) ≤ (Cσ : ℝ))
    (hB : ∀ n : ℕ, 2 ≤ n → n ≤ 64 →
      ‖(n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) -
        (((B n).1 : ℂ) + ((B n).2 : ℂ) * Complex.I)‖ ≤ 1 / 1000)
    (hB1 : B 1 = (1, 0))
    (hcheck :
      let gadd := fun z w : ℚ×ℚ => (z.1+w.1,z.2+w.2); let gsub := fun z w : ℚ×ℚ => (z.1-w.1,z.2-w.2); let gmul := fun z w : ℚ×ℚ => (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1); let gscale := fun (r:ℚ) (z:ℚ×ℚ) => (r*z.1,r*z.2); let gpow : ℚ×ℚ → ℕ → ℚ×ℚ := fun z n => Nat.rec (1,0) (fun _ acc => gmul z acc) n; let ginv := fun z : ℚ×ℚ => (z.1/(z.1^2+z.2^2), -z.2/(z.1^2+z.2^2)); let gdiv := fun z w : ℚ×ℚ => gmul z (ginv w); let gnorm2 := fun z : ℚ×ℚ => z.1^2 + z.2^2; let gabs1 := fun z : ℚ×ℚ => |z.1| + |z.2|; let round6 := fun x : ℚ => (⌊(10:ℚ)^6 * x⌋ : ℚ)/10^6; let gRound := fun z : ℚ×ℚ => (round6 z.1, round6 z.2); let logC : ℕ → ℚ := fun n : ℕ => if n = 1 then ((0:ℚ)/(1)) else if n = 2 then ((34657359:ℚ)/(50000000)) else if n = 3 then ((1098612287:ℚ)/(1000000000)) else if n = 4 then ((34657359:ℚ)/(25000000)) else if n = 5 then ((160943791:ℚ)/(100000000)) else if n = 6 then ((1791759467:ℚ)/(1000000000)) else if n = 7 then ((1945910147:ℚ)/(1000000000)) else if n = 8 then ((103972077:ℚ)/(50000000)) else if n = 9 then ((87888983:ℚ)/(40000000)) else if n = 10 then ((230258509:ℚ)/(100000000)) else if n = 11 then ((239789527:ℚ)/(100000000)) else if n = 12 then ((2484906647:ℚ)/(1000000000)) else if n = 13 then ((512989871:ℚ)/(200000000)) else if n = 14 then ((2639057327:ℚ)/(1000000000)) else if n = 15 then ((1354025099:ℚ)/(500000000)) else if n = 16 then ((34657359:ℚ)/(12500000)) else if n = 17 then ((2833213341:ℚ)/(1000000000)) else if n = 18 then ((578074351:ℚ)/(200000000)) else if n = 19 then ((46006859:ℚ)/(15625000)) else if n = 20 then ((299573227:ℚ)/(100000000)) else if n = 21 then ((1522261217:ℚ)/(500000000)) else if n = 22 then ((61820849:ℚ)/(20000000)) else if n = 23 then ((3135494213:ℚ)/(1000000000)) else if n = 24 then ((3178053827:ℚ)/(1000000000)) else if n = 25 then ((1609437911:ℚ)/(500000000)) else if n = 26 then ((651619307:ℚ)/(200000000)) else if n = 27 then ((3295836863:ℚ)/(1000000000)) else if n = 28 then ((3332204507:ℚ)/(1000000000)) else if n = 29 then ((3367295827:ℚ)/(1000000000)) else if n = 30 then ((1700598689:ℚ)/(500000000)) else if n = 31 then ((3433987201:ℚ)/(1000000000)) else if n = 32 then ((34657359:ℚ)/(10000000)) else if n = 33 then ((1748253779:ℚ)/(500000000)) else if n = 34 then ((3526360521:ℚ)/(1000000000)) else if n = 35 then ((1777674029:ℚ)/(500000000)) else if n = 36 then ((716703787:ℚ)/(200000000)) else if n = 37 then ((3610917909:ℚ)/(1000000000)) else if n = 38 then ((909396539:ℚ)/(250000000)) else if n = 39 then ((1831780821:ℚ)/(500000000)) else if n = 40 then ((73777589:ℚ)/(20000000)) else if n = 41 then ((3713572063:ℚ)/(1000000000)) else if n = 42 then ((1868834807:ℚ)/(500000000)) else if n = 43 then ((235075007:ℚ)/(62500000)) else if n = 44 then ((378418963:ℚ)/(100000000)) else if n = 45 then ((1903331243:ℚ)/(500000000)) else if n = 46 then ((3828641393:ℚ)/(1000000000)) else if n = 47 then ((1925073799:ℚ)/(500000000)) else if n = 48 then ((3871201007:ℚ)/(1000000000)) else if n = 49 then ((1945910147:ℚ)/(500000000)) else if n = 50 then ((1956011501:ℚ)/(500000000)) else if n = 51 then ((3931825629:ℚ)/(1000000000)) else if n = 52 then ((790248743:ℚ)/(200000000)) else if n = 53 then ((397029191:ℚ)/(100000000)) else if n = 54 then ((3988984043:ℚ)/(1000000000)) else if n = 55 then ((4007333181:ℚ)/(1000000000)) else if n = 56 then ((4025351687:ℚ)/(1000000000)) else if n = 57 then ((15793169:ℚ)/(3906250)) else if n = 58 then ((4060443007:ℚ)/(1000000000)) else if n = 59 then ((25484609:ℚ)/(6250000)) else if n = 60 then ((2047172279:ℚ)/(500000000)) else if n = 61 then ((205543693:ℚ)/(50000000)) else if n = 62 then ((4127134381:ℚ)/(1000000000)) else if n = 63 then ((4143134723:ℚ)/(1000000000)) else if n = 64 then ((103972077:ℚ)/(25000000)) else 0; let baseT : ℕ → ℚ → ℚ → ℚ×ℚ := fun n σ t => let l : ℚ := logC n / 32; let z : ℚ×ℚ := (-σ*l, -t*l); (Finset.range 10).sum (fun j => gscale ((j.factorial:ℚ)⁻¹) (gpow z j)); let sum3 : (ℕ → ℚ×ℚ) → ℚ×ℚ := fun f => gadd (gadd (f 0) (f 1)) (f 2); let sumQ : ℕ → (ℕ → ℚ×ℚ) → ℚ×ℚ := fun q f => (Finset.Icc 1 q).sum f;  let Rcoef : ℕ → ℚ → ℚ → ℕ → ℕ → ℚ×ℚ := fun q σ t a j => let M := 3*q + a; let s : ℚ×ℚ := (σ,t); let inv := gdiv (1,0) (gsub s (1,0)); if j = 0 then gadd (gadd (gscale ((M : ℚ)/(q : ℚ)) inv) ((1/2,0) : ℚ×ℚ)) (gscale (((q : ℚ)/(12 * (M : ℚ)))) s) else if j = 1 then gadd (gscale (-((M : ℚ)/(q : ℚ))) (gmul inv inv)) ((((q : ℚ)/(12 * (M : ℚ))), 0) : ℚ×ℚ) else gscale ((if j % 2 = 0 then ((M : ℚ)/(q : ℚ)) else -((M : ℚ)/(q : ℚ)))) (gpow inv (j + 1)); let Tcoef : ℕ → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℕ → ℚ×ℚ := fun q B σ t k a => gadd (if k ≤ 8 then sum3 (fun n => gscale (((-1 : ℚ)^k) * (logC (q*n + a))^k / ((Nat.factorial k : ℚ))) (B (q*n + a))) else (0,0)) (gmul (B (3*q+a)) ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum fun j => gscale ((((-1 : ℚ)^(k-j)) * (logC (3*q+a))^(k-j)) / ((Nat.factorial (k-j) : ℚ))) (Rcoef q σ t a j))); let Acoef : ℕ → (ℕ → ℚ×ℚ) → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℕ → ℚ×ℚ := fun q w B σ t k => sumQ q fun a => gmul (w a) (Tcoef q B σ t k a); let hrhs : ℕ → (ℕ → ℚ×ℚ) → (ℕ → ℚ×ℚ) → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ := fun q w B σ t Tb Cσ sumU => let smax := min 1 (σ + 1/16); let tmax := min (t + 7/200) Tb; let Eb := (smax^2 + smax + 1/2 + tmax^2)/12 * (q : ℚ) * sumU * Cσ; let derivsum := (Finset.range 16).sum fun j => gabs1 (Acoef q w B σ t (j + 1)) * (72/1000)^(j + 1); Eb + 1/20 + (q : ℚ) * (19/1000) + derivsum + 1/100; let checkCase := fun q w B σ t Tb Cσ sumU => decide (gnorm2 (Acoef q w B σ t 0) ≥ (hrhs q w B σ t Tb Cσ sumU)^2);
      checkCase 7 (wOf7_k7q2 j.val) B σ t (244 / 100) Cσ (14171 / 250000) = true) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  intro hLzero
  have hs1 : s ≠ 1 := by intro h; have hi := congrArg Complex.im h; simp at hi; linarith
  have hsim57 : s.im ≤ 57 / 10 := by linarith
  have hcell : ‖s - ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 72 / 1000 :=
    norm_cell_le_z4q7 s σ t hσc0 hσc1 htc0 htc1
  have hsimTb' : s.im ≤ ((244 / 100 : ℚ) : ℝ) := by
    norm_num at hsimTb ⊢
    exact hsimTb
  have hgrid := grid_point_bound_z4q7 7 (by norm_num) (by norm_num)
    σ t (244 / 100) Cσ (14171 / 250000) B (wOf7_k7q2 j.val) s
    hsre0 hsre1 (le_of_lt hsim0) hsimTb' hsim57 hσ0 hσ1 ht1 ht6
    hσc0 hσc1 htc0 htc1 hcell hB hB1 (wOf7_norm_le_one_k7q2 j) (by norm_num) hCσ hcheck
  have hdiff := weight_approx_diff_le_k7q2 3 (by norm_num) χ (wOf7_k7q2 j.val) hrow s
    hsre0 hsre1 (le_of_lt hsim0) hsim57
  have hsumU : (7 : ℝ) ^ (-s.re) *
      (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)) ≤
      (7 : ℝ) * ((14171 / 250000 : ℚ) : ℝ) := by
    have hq := q_rpow_sum_eq_N_k7q2 (q := 7) 3 χ s.re
    have hq' : (7 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)) =
        (7 : ℝ) * (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), ‖χ a‖ * ((3 * 7 + a : ℕ) : ℝ) ^ (-s.re - 1)) := by
      simpa using hq
    rw [hq']
    exact mul_le_mul_of_nonneg_left (sum_norm_rpow_le_seven_N3_k7q2 χ s.re hsre0) (by positivity)
  have hEb := EM2_error_le_Eb_z4q7 (q := 7) χ s hsre0 hsre1 (le_of_lt hsim0)
    σ t (244 / 100) Cσ (14171 / 250000) hsimTb' hσc1 htc1 hCσ (by norm_num) hsumU
  have hEM := LFunction_sub_Tactual_bound_z4q7 (q := 7) χ (by linarith) hs1
  let Ta : ℕ → ℂ := fun a =>
    (Finset.range 3).sum (fun n => (((7 * n + a : ℕ) : ℂ) ^ (-s))) +
    (((3 * 7 + a : ℕ) : ℂ) ^ (-s)) *
      ((((3 * 7 + a : ℕ) : ℂ) / (7 : ℂ)) * (s - 1)⁻¹ + 1 / 2 +
        (7 : ℂ) * s / (12 * (((3 * 7 + a : ℕ) : ℂ))))
  have htri1 : ‖((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => (((wOf7_k7q2 j.val a).1 : ℂ) +
      ((wOf7_k7q2 j.val a).2 : ℂ) * Complex.I) * Ta a)‖ ≤
      ‖((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => χ a * Ta a)‖ +
      ‖((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => χ a * Ta a) -
        ((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => (((wOf7_k7q2 j.val a).1 : ℂ) +
          ((wOf7_k7q2 j.val a).2 : ℂ) * Complex.I) * Ta a)‖ := by
    calc
      ‖((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => (((wOf7_k7q2 j.val a).1 : ℂ) +
          ((wOf7_k7q2 j.val a).2 : ℂ) * Complex.I) * Ta a)‖
        = ‖((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => χ a * Ta a) -
            (((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => χ a * Ta a) -
              ((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => (((wOf7_k7q2 j.val a).1 : ℂ) +
                ((wOf7_k7q2 j.val a).2 : ℂ) * Complex.I) * Ta a))‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  have htri2 : ‖((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => χ a * Ta a)‖ ≤
      ‖DirichletCharacter.LFunction χ s‖ +
      ‖DirichletCharacter.LFunction χ s - ((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => χ a * Ta a)‖ := by
    calc
      ‖((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => χ a * Ta a)‖
        = ‖DirichletCharacter.LFunction χ s -
            (DirichletCharacter.LFunction χ s - ((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => χ a * Ta a))‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  rw [hLzero] at hEM
  simp only [zero_sub, norm_neg] at hEM
  change ‖((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => χ a * Ta a) -
      ((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => (((wOf7_k7q2 j.val a).1 : ℂ) +
        ((wOf7_k7q2 j.val a).2 : ℂ) * Complex.I) * Ta a)‖ ≤ 1 / 100000 at hdiff
  change ‖((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => (((wOf7_k7q2 j.val a).1 : ℂ) +
      ((wOf7_k7q2 j.val a).2 : ℂ) * Complex.I) * Ta a)‖ ≥ _ at hgrid
  push_cast at hgrid hEb
  linarith [htri1, hdiff, hEM, hgrid, hEb]

lemma LFunction_ne_zero_of_N8_cell_k7q2 (χ : DirichletCharacter ℂ 7)
    (hrow : ∀ a ∈ (Finset.Icc 1 7 : Finset ℕ),
      ‖χ a - (((wOf7_k7q2 4 a).1 : ℂ) + ((wOf7_k7q2 4 a).2 : ℂ) * Complex.I)‖ ≤ 1 / 100000000)
    (s : ℂ) (hsre0 : 1 / 2 ≤ s.re) (hsre1 : s.re ≤ 1)
    (hsim0 : 1 < s.im) (hsimTb : s.im ≤ (244 / 100 : ℝ))
    (σ t dσ dt rc ep Cσ : ℚ) (B : ℕ → ℚ × ℚ)
    (hσ0 : (1 / 2 : ℚ) ≤ σ) (hσ1 : σ ≤ 1) (ht1 : (1 : ℚ) ≤ t) (ht6 : t ≤ 57 / 10)
    (hrc0 : 0 ≤ rc) (hrc72 : rc ≤ 72 / 1000) (hsq : dσ ^ 2 + dt ^ 2 ≤ rc ^ 2)
    (hσc0 : (σ : ℝ) - (dσ : ℝ) ≤ s.re) (hσc1 : s.re ≤ (σ : ℝ) + (dσ : ℝ))
    (htc0 : (t : ℝ) - (dt : ℝ) ≤ s.im) (htc1 : s.im ≤ (t : ℝ) + (dt : ℝ))
    (hCσ : 1 / (s.re + 1) ≤ (Cσ : ℝ))
    (hB : ∀ n : ℕ, 2 ≤ n → n ≤ 64 →
      ‖(n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) -
        (((B n).1 : ℂ) + ((B n).2 : ℂ) * Complex.I)‖ ≤ 1 / 50000)
    (hB1 : B 1 = (1, 0))
    (hep : (rc ≤ 38 / 1000 ∧ ep = 1 / 200) ∨ (rc ≤ 72 / 1000 ∧ ep = 42 / 1000))
    (hcheck :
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
      let sum6 : (ℕ → ℚ × ℚ) → ℚ × ℚ := fun f => (Finset.Icc 1 6).sum f
      let Rcoef : ℚ → ℚ → ℕ → ℕ → ℚ × ℚ := fun σ t a j =>
        let M := 8 * 7 + a; let s : ℚ × ℚ := (σ, t); let inv := gdiv (1, 0) (gsub s (1, 0));
        if j = 0 then gadd (gadd (gscale ((M : ℚ) / (7 : ℚ)) inv) ((1 / 2, 0) : ℚ × ℚ))
          (gscale (((7 : ℚ) / (12 * (M : ℚ)))) s)
        else if j = 1 then gadd (gscale (-((M : ℚ) / (7 : ℚ))) (gmul inv inv))
          ((((7 : ℚ) / (12 * (M : ℚ))), 0) : ℚ × ℚ)
        else gscale ((if j % 2 = 0 then ((M : ℚ) / (7 : ℚ)) else -((M : ℚ) / (7 : ℚ))))
          (gpow inv (j + 1))
      let Tcoef : (ℕ → ℚ × ℚ) → ℚ → ℚ → ℕ → ℕ → ℚ × ℚ := fun B σ t k a =>
        gadd (if k ≤ 8 then (Finset.range 8).sum (fun n =>
            gscale (((-1 : ℚ) ^ k) * (logC (7 * n + a)) ^ k / ((Nat.factorial k : ℚ))) (B (7 * n + a)))
          else (0, 0))
          (gmul (B (8 * 7 + a)) ((Finset.Icc (if k ≤ 8 then 0 else k - 8) (min k 8)).sum fun j =>
            gscale ((((-1 : ℚ) ^ (k - j)) * (logC (8 * 7 + a)) ^ (k - j)) / ((Nat.factorial (k - j) : ℚ)))
              (Rcoef σ t a j)))
      let Acoef : (ℕ → ℚ × ℚ) → (ℕ → ℚ × ℚ) → ℚ → ℚ → ℕ → ℚ × ℚ := fun w B σ t k =>
        sum6 fun a => gmul (w a) (Tcoef B σ t k a)
      let smax := min 1 (σ + dσ)
      let tmax := min (t + dt) (244 / 100 : ℚ)
      let Eb := (smax ^ 2 + smax + 1 / 2 + tmax ^ 2) / 12 * (7 : ℚ) * (2619 / 200000 : ℚ) * Cσ
      let derivsum := (Finset.range 16).sum fun j => gabs1 (Acoef (wOf7_k7q2 4) B σ t (j + 1)) * rc ^ (j + 1)
      let rhs := Eb + ep + derivsum + 1 / 10000
      decide (gnorm2 (Acoef (wOf7_k7q2 4) B σ t 0) ≥ rhs ^ 2) = true) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  intro hLzero
  have hs1 : s ≠ 1 := by intro h; have hi := congrArg Complex.im h; simp at hi; linarith
  have hsim57 : s.im ≤ 57 / 10 := by linarith
  have hcell : ‖s - ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (rc : ℝ) :=
    norm_cell_le_gen_k7q2 s σ t dσ dt rc hrc0 hsq hσc0 hσc1 htc0 htc1
  have hsimTb' : s.im ≤ ((244 / 100 : ℚ) : ℝ) := by
    norm_num at hsimTb ⊢
    exact hsimTb
  have hwnorm6 : ∀ a ∈ Finset.Icc 1 6,
      ‖(((wOf7_k7q2 4 a).1 : ℂ) + ((wOf7_k7q2 4 a).2 : ℂ) * Complex.I)‖ ≤ 1 := by
    intro a ha; obtain ⟨ha1, ha6⟩ := Finset.mem_Icc.mp ha
    exact wOf7_norm_le_one_k7q2 4 a (Finset.mem_Icc.mpr ⟨ha1, by omega⟩)
  have hw7 : wOf7_k7q2 4 7 = (0, 0) := by decide
  have hgrid := grid_point_bound_N8_k7q2 σ t dσ dt rc ep (244 / 100) Cσ (2619 / 200000)
    B (wOf7_k7q2 4) s hsre0 hsre1 (le_of_lt hsim0) hsimTb' hsim57 hσ0 hσ1 ht1 ht6
    hrc0 hrc72 hcell hB hB1 hwnorm6 hw7 hep hcheck
  have hdiff := weight_approx_diff_le_k7q2 8 (by norm_num) χ (wOf7_k7q2 4) hrow s
    hsre0 hsre1 (le_of_lt hsim0) hsim57
  have hsumU : (7 : ℝ) ^ (-s.re) *
      (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), ‖χ a‖ * ((8 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)) ≤
      (7 : ℝ) * ((2619 / 200000 : ℚ) : ℝ) := by
    have hq := q_rpow_sum_eq_N_k7q2 (q := 7) 8 χ s.re
    have hq' : (7 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), ‖χ a‖ * ((8 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)) =
        (7 : ℝ) * (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), ‖χ a‖ * ((8 * 7 + a : ℕ) : ℝ) ^ (-s.re - 1)) := by
      simpa using hq
    rw [hq']
    exact mul_le_mul_of_nonneg_left (sum_norm_rpow_le_seven_N8_k7q2 χ s.re hsre0) (by positivity)
  have hEb := EM2_error_le_Eb_N8_k7q2 χ s hsre0 hsre1 (le_of_lt hsim0)
    σ t dσ dt (244 / 100) Cσ (2619 / 200000) hsimTb' hσc1 htc1 hCσ (by norm_num) hsumU
  have hEM0 := LFunction_EM2_bound_z4q7 χ (by linarith) hs1 8
  let Ta : ℕ → ℂ := fun a =>
    (Finset.range 8).sum (fun n => (((7 * n + a : ℕ) : ℂ) ^ (-s))) +
    (((8 * 7 + a : ℕ) : ℂ) ^ (-s)) *
      ((((8 * 7 + a : ℕ) : ℂ) / (7 : ℂ)) * (s - 1)⁻¹ + 1 / 2 +
        (7 : ℂ) * s / (12 * (((8 * 7 + a : ℕ) : ℂ))))
  have hmain_eq : (7 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), χ a *
      ((∑ n ∈ Finset.range 8, ((n : ℂ) + (a : ℂ) / 7) ^ (-s)) +
        ((8 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) + ((8 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
        s * ((8 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12) =
      ((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => χ a * Ta a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hsingle := EM2_single_eq_N_k7q2 8 7 (by norm_num) a (Finset.mem_Icc.mp ha).1 s hs1
    calc
      (7 : ℂ) ^ (-s) * (χ a * ((∑ n ∈ Finset.range 8, ((n : ℂ) + (a : ℂ) / 7) ^ (-s)) +
          ((8 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) + ((8 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
          s * ((8 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12))
        = χ a * ((7 : ℂ) ^ (-s) * ((∑ n ∈ Finset.range 8, ((n : ℂ) + (a : ℂ) / 7) ^ (-s)) +
          ((8 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) + ((8 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
          s * ((8 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)) := by ring
      _ = χ a * Ta a := congrArg (fun z => χ a * z) (by simpa [Ta] using hsingle)
  have hmain_eq' : ((7 : ℕ) : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), χ a *
      ((∑ n ∈ Finset.range 8, ((n : ℂ) + (a : ℂ) / ((7 : ℕ) : ℂ)) ^ (-s)) +
        (((8 : ℕ) : ℂ) + (a : ℂ) / ((7 : ℕ) : ℂ)) ^ (1 - s) / (s - 1) +
        (((8 : ℕ) : ℂ) + (a : ℂ) / ((7 : ℕ) : ℂ)) ^ (-s) / 2 +
        s * (((8 : ℕ) : ℂ) + (a : ℂ) / ((7 : ℕ) : ℂ)) ^ (-s - 1) / 12)
      = ((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => χ a * Ta a) := by
    simpa using hmain_eq
  rw [hmain_eq'] at hEM0
  have htri1 : ‖((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => (((wOf7_k7q2 4 a).1 : ℂ) +
      ((wOf7_k7q2 4 a).2 : ℂ) * Complex.I) * Ta a)‖ ≤
      ‖((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => χ a * Ta a)‖ +
      ‖((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => χ a * Ta a) -
        ((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => (((wOf7_k7q2 4 a).1 : ℂ) +
          ((wOf7_k7q2 4 a).2 : ℂ) * Complex.I) * Ta a)‖ := by
    calc
      ‖((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => (((wOf7_k7q2 4 a).1 : ℂ) +
          ((wOf7_k7q2 4 a).2 : ℂ) * Complex.I) * Ta a)‖
        = ‖((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => χ a * Ta a) -
            (((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => χ a * Ta a) -
              ((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => (((wOf7_k7q2 4 a).1 : ℂ) +
                ((wOf7_k7q2 4 a).2 : ℂ) * Complex.I) * Ta a))‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  have htri2 : ‖((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => χ a * Ta a)‖ ≤
      ‖DirichletCharacter.LFunction χ s‖ +
      ‖DirichletCharacter.LFunction χ s - ((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => χ a * Ta a)‖ := by
    calc
      ‖((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => χ a * Ta a)‖
        = ‖DirichletCharacter.LFunction χ s -
            (DirichletCharacter.LFunction χ s - ((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => χ a * Ta a))‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  rw [hLzero] at hEM0
  simp only [zero_sub, norm_neg] at hEM0
  change ‖((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => χ a * Ta a) -
      ((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => (((wOf7_k7q2 4 a).1 : ℂ) +
        ((wOf7_k7q2 4 a).2 : ℂ) * Complex.I) * Ta a)‖ ≤ 1 / 100000 at hdiff
  change ‖((Finset.Icc 1 7 : Finset ℕ)).sum (fun a => (((wOf7_k7q2 4 a).1 : ℂ) +
      ((wOf7_k7q2 4 a).2 : ℂ) * Complex.I) * Ta a)‖ ≥ _ at hgrid
  push_cast at hgrid hEb
  linarith [htri1, hdiff, hEM0, hgrid, hEb]

lemma find_sig4_k7q2 (x : ℝ) (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    let sig4 : ℕ → ℚ := fun si => if si = 0 then 9/16 else if si = 1 then 11/16 else if si = 2 then 13/16 else 15/16
    let csig4 : ℕ → ℚ := fun si => if si = 0 then 2/3 else if si = 1 then 8/13 else if si = 2 then 4/7 else 8/15
    ∃ si : Fin 4, ((sig4 si.val : ℚ) : ℝ) - 1 / 16 ≤ x ∧ x ≤ ((sig4 si.val : ℚ) : ℝ) + 1 / 16 ∧
      1 / (x + 1) ≤ ((csig4 si.val : ℚ) : ℝ) := by
  intro sig4 csig4
  by_cases h0 : x ≤ 5 / 8
  · refine ⟨0, by norm_num [sig4]; linarith, by norm_num [sig4]; linarith, ?_⟩
    rw [div_le_iff₀ (by linarith)]; norm_num [csig4]; linarith
  · by_cases h1 : x ≤ 3 / 4
    · refine ⟨1, by norm_num [sig4]; linarith, by norm_num [sig4]; linarith, ?_⟩
      rw [div_le_iff₀ (by linarith)]; norm_num [csig4]; linarith
    · by_cases h2 : x ≤ 7 / 8
      · refine ⟨2, by norm_num [sig4]; linarith, by norm_num [sig4]; linarith, ?_⟩
        rw [div_le_iff₀ (by linarith)]; norm_num [csig4]; linarith
      · refine ⟨3, by norm_num [sig4]; linarith, by norm_num [sig4]; linarith, ?_⟩
        rw [div_le_iff₀ (by linarith)]; norm_num [csig4]; linarith

lemma find_t17_k7q2 (y : ℝ) (hy0 : 1 ≤ y) (hy1 : y ≤ 219 / 100) :
    let t17 : ℕ → ℚ := fun m => if m = 0 then 207/200 else if m = 1 then 221/200 else if m = 2 then 47/40 else if m = 3 then 249/200 else if m = 4 then 263/200 else if m = 5 then 277/200 else if m = 6 then 291/200 else if m = 7 then 61/40 else if m = 8 then 319/200 else if m = 9 then 333/200 else if m = 10 then 347/200 else if m = 11 then 361/200 else if m = 12 then 15/8 else if m = 13 then 389/200 else if m = 14 then 403/200 else if m = 15 then 417/200 else 431/200
    ∃ m : Fin 17, ((t17 m.val : ℚ) : ℝ) - 7 / 200 ≤ y ∧ y ≤ ((t17 m.val : ℚ) : ℝ) + 7 / 200 ∧
      (y ≤ 198 / 100 → m.val < 14) := by
  intro t17
  by_cases h0 : y ≤ 107 / 100
  · exact ⟨0, by norm_num [t17]; linarith, by norm_num [t17]; linarith, fun _ => by decide⟩
  · by_cases h1 : y ≤ 114 / 100
    · exact ⟨1, by norm_num [t17]; linarith, by norm_num [t17]; linarith, fun _ => by decide⟩
    · by_cases h2 : y ≤ 121 / 100
      · exact ⟨2, by norm_num [t17]; linarith, by norm_num [t17]; linarith, fun _ => by decide⟩
      · by_cases h3 : y ≤ 128 / 100
        · exact ⟨3, by norm_num [t17]; linarith, by norm_num [t17]; linarith, fun _ => by decide⟩
        · by_cases h4 : y ≤ 135 / 100
          · exact ⟨4, by norm_num [t17]; linarith, by norm_num [t17]; linarith, fun _ => by decide⟩
          · by_cases h5 : y ≤ 142 / 100
            · exact ⟨5, by norm_num [t17]; linarith, by norm_num [t17]; linarith, fun _ => by decide⟩
            · by_cases h6 : y ≤ 149 / 100
              · exact ⟨6, by norm_num [t17]; linarith, by norm_num [t17]; linarith, fun _ => by decide⟩
              · by_cases h7 : y ≤ 156 / 100
                · exact ⟨7, by norm_num [t17]; linarith, by norm_num [t17]; linarith, fun _ => by decide⟩
                · by_cases h8 : y ≤ 163 / 100
                  · exact ⟨8, by norm_num [t17]; linarith, by norm_num [t17]; linarith, fun _ => by decide⟩
                  · by_cases h9 : y ≤ 170 / 100
                    · exact ⟨9, by norm_num [t17]; linarith, by norm_num [t17]; linarith, fun _ => by decide⟩
                    · by_cases h10 : y ≤ 177 / 100
                      · exact ⟨10, by norm_num [t17]; linarith, by norm_num [t17]; linarith, fun _ => by decide⟩
                      · by_cases h11 : y ≤ 184 / 100
                        · exact ⟨11, by norm_num [t17]; linarith, by norm_num [t17]; linarith, fun _ => by decide⟩
                        · by_cases h12 : y ≤ 191 / 100
                          · exact ⟨12, by norm_num [t17]; linarith, by norm_num [t17]; linarith, fun _ => by decide⟩
                          · by_cases h13 : y ≤ 198 / 100
                            · exact ⟨13, by norm_num [t17]; linarith, by norm_num [t17]; linarith, fun _ => by decide⟩
                            · by_cases h14 : y ≤ 205 / 100
                              · exact ⟨14, by norm_num [t17]; linarith, by norm_num [t17]; linarith, fun h => by linarith⟩
                              · by_cases h15 : y ≤ 212 / 100
                                · exact ⟨15, by norm_num [t17]; linarith, by norm_num [t17]; linarith, fun h => by linarith⟩
                                · exact ⟨16, by norm_num [t17]; linarith, by norm_num [t17]; linarith, fun h => by linarith⟩

lemma find_tT_k7q2 (y : ℝ) (hy0 : 219 / 100 ≤ y) (hy1 : y ≤ 244 / 100) :
    let tT : ℕ → ℚ := fun m => if m = 0 then 445/200 else if m = 1 then 459/200 else if m = 2 then 473/200 else 487/200
    ∃ m : Fin 4, ((tT m.val : ℚ) : ℝ) - 7 / 200 ≤ y ∧ y ≤ ((tT m.val : ℚ) : ℝ) + 7 / 200 ∧
      (y ≤ 226 / 100 → m.val = 0) := by
  intro tT
  by_cases h0 : y ≤ 226 / 100
  · exact ⟨0, by norm_num [tT]; linarith, by norm_num [tT]; linarith, fun _ => rfl⟩
  · by_cases h1 : y ≤ 233 / 100
    · exact ⟨1, by norm_num [tT]; linarith, by norm_num [tT]; linarith, fun h => by linarith⟩
    · by_cases h2 : y ≤ 240 / 100
      · exact ⟨2, by norm_num [tT]; linarith, by norm_num [tT]; linarith, fun h => by linarith⟩
      · exact ⟨3, by norm_num [tT]; linarith, by norm_num [tT]; linarith, fun h => by linarith⟩

lemma find_tM_k7q2 (y : ℝ) (hy0 : 198 / 100 ≤ y) (hy1 : y ≤ 219 / 100) :
    let tM : ℕ → ℚ := fun m => if m = 0 then 403/200 else if m = 1 then 417/200 else 431/200
    ∃ m : Fin 3, ((tM m.val : ℚ) : ℝ) - 7 / 200 ≤ y ∧ y ≤ ((tM m.val : ℚ) : ℝ) + 7 / 200 := by
  intro tM
  by_cases h0 : y ≤ 205 / 100
  · exact ⟨0, by norm_num [tM]; linarith, by norm_num [tM]; linarith⟩
  · by_cases h1 : y ≤ 212 / 100
    · exact ⟨1, by norm_num [tM]; linarith, by norm_num [tM]; linarith⟩
    · exact ⟨2, by norm_num [tM]; linarith, by norm_num [tM]; linarith⟩

lemma find_Z3a_k7q2 (x y : ℝ) (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 5 / 8)
    (hy0 : 226 / 100 ≤ y) (hy1 : y ≤ 238 / 100) :
    let sigOf : ℕ → ℚ := fun i => if i < 3 then (17/32:ℚ) else (19/32:ℚ)
    let tOf : ℕ → ℚ := fun i => if i % 3 = 0 then (228/100:ℚ) else if i % 3 = 1 then (232/100:ℚ) else (236/100:ℚ)
    let csigOf : ℕ → ℚ := fun i => if i < 3 then (2/3:ℚ) else (16/25:ℚ)
    ∃ i : Fin 6,
      ((sigOf i.val : ℚ) : ℝ) - (1 / 32 : ℚ) ≤ x ∧ x ≤ ((sigOf i.val : ℚ) : ℝ) + (1 / 32 : ℚ) ∧
      ((tOf i.val : ℚ) : ℝ) - (2 / 100 : ℚ) ≤ y ∧ y ≤ ((tOf i.val : ℚ) : ℝ) + (2 / 100 : ℚ) ∧
      1 / (x + 1) ≤ ((csigOf i.val : ℚ) : ℝ) := by
  intro sigOf tOf csigOf
  by_cases hs : x ≤ 9 / 16
  · by_cases ht0 : y ≤ 230 / 100
    · refine ⟨0, by norm_num [sigOf]; linarith, by norm_num [sigOf]; linarith,
        by norm_num [tOf]; linarith, by norm_num [tOf]; linarith, ?_⟩
      rw [div_le_iff₀ (by linarith)]; norm_num [csigOf]; linarith
    · by_cases ht1 : y ≤ 234 / 100
      · refine ⟨1, by norm_num [sigOf]; linarith, by norm_num [sigOf]; linarith,
          by norm_num [tOf]; linarith, by norm_num [tOf]; linarith, ?_⟩
        rw [div_le_iff₀ (by linarith)]; norm_num [csigOf]; linarith
      · refine ⟨2, by norm_num [sigOf]; linarith, by norm_num [sigOf]; linarith,
          by norm_num [tOf]; linarith, by norm_num [tOf]; linarith, ?_⟩
        rw [div_le_iff₀ (by linarith)]; norm_num [csigOf]; linarith
  · by_cases ht0 : y ≤ 230 / 100
    · refine ⟨3, by norm_num [sigOf]; linarith, by norm_num [sigOf]; linarith,
        by norm_num [tOf]; linarith, by norm_num [tOf]; linarith, ?_⟩
      rw [div_le_iff₀ (by linarith)]; norm_num [csigOf]; linarith
    · by_cases ht1 : y ≤ 234 / 100
      · refine ⟨4, by norm_num [sigOf]; linarith, by norm_num [sigOf]; linarith,
          by norm_num [tOf]; linarith, by norm_num [tOf]; linarith, ?_⟩
        rw [div_le_iff₀ (by linarith)]; norm_num [csigOf]; linarith
      · refine ⟨5, by norm_num [sigOf]; linarith, by norm_num [sigOf]; linarith,
          by norm_num [tOf]; linarith, by norm_num [tOf]; linarith, ?_⟩
        rw [div_le_iff₀ (by linarith)]; norm_num [csigOf]; linarith

lemma find_Z3b_k7q2 (x y : ℝ) (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 5 / 8)
    (hy0 : 238 / 100 ≤ y) (hy1 : y ≤ 244 / 100) :
    let sigOf : ℕ → ℚ := fun i => if i < 3 then (33/64:ℚ) else if i < 6 then (35/64:ℚ) else if i < 9 then (37/64:ℚ) else (39/64:ℚ)
    let tOf : ℕ → ℚ := fun i => if i % 3 = 0 then (239/100:ℚ) else if i % 3 = 1 then (241/100:ℚ) else (243/100:ℚ)
    let csigOf : ℕ → ℚ := fun i => if i < 3 then (2/3:ℚ) else if i < 6 then (32/49:ℚ) else if i < 9 then (16/25:ℚ) else (32/51:ℚ)
    ∃ i : Fin 12,
      ((sigOf i.val : ℚ) : ℝ) - (1 / 64 : ℚ) ≤ x ∧ x ≤ ((sigOf i.val : ℚ) : ℝ) + (1 / 64 : ℚ) ∧
      ((tOf i.val : ℚ) : ℝ) - (1 / 100 : ℚ) ≤ y ∧ y ≤ ((tOf i.val : ℚ) : ℝ) + (1 / 100 : ℚ) ∧
      1 / (x + 1) ≤ ((csigOf i.val : ℚ) : ℝ) := by
  intro sigOf tOf csigOf
  have ht : ∃ ti : Fin 3,
      (((if ti.val = 0 then (239/100:ℚ) else if ti.val = 1 then (241/100:ℚ) else (243/100:ℚ)) : ℚ) : ℝ) - (1/100 : ℚ) ≤ y ∧
      y ≤ (((if ti.val = 0 then (239/100:ℚ) else if ti.val = 1 then (241/100:ℚ) else (243/100:ℚ)) : ℚ) : ℝ) + (1/100 : ℚ) := by
    by_cases h0 : y ≤ 240 / 100
    · exact ⟨0, by norm_num; linarith, by norm_num; linarith⟩
    · by_cases h1 : y ≤ 242 / 100
      · exact ⟨1, by norm_num; linarith, by norm_num; linarith⟩
      · exact ⟨2, by norm_num; linarith, by norm_num; linarith⟩
  obtain ⟨ti, htlo, hthi⟩ := ht
  by_cases hs0 : x ≤ 17 / 32
  · refine ⟨⟨ti.val, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
    · have : sigOf ti.val = 33 / 64 := by dsimp [sigOf]; rw [if_pos (by omega)]
      rw [this]; norm_num; linarith
    · have : sigOf ti.val = 33 / 64 := by dsimp [sigOf]; rw [if_pos (by omega)]
      rw [this]; norm_num; linarith
    · fin_cases ti <;> simpa [tOf] using htlo
    · fin_cases ti <;> simpa [tOf] using hthi
    · have : csigOf ti.val = 2 / 3 := by dsimp [csigOf]; rw [if_pos (by omega)]
      rw [this, div_le_iff₀ (by linarith)]; norm_num; linarith
  · by_cases hs1 : x ≤ 9 / 16
    · refine ⟨⟨3 + ti.val, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
      · have : sigOf (3 + ti.val) = 35 / 64 := by
          dsimp [sigOf]; rw [if_neg (by omega), if_pos (by omega)]
        rw [this]; norm_num; linarith
      · have : sigOf (3 + ti.val) = 35 / 64 := by
          dsimp [sigOf]; rw [if_neg (by omega), if_pos (by omega)]
        rw [this]; norm_num; linarith
      · fin_cases ti <;> simpa [tOf] using htlo
      · fin_cases ti <;> simpa [tOf] using hthi
      · have : csigOf (3 + ti.val) = 32 / 49 := by
          dsimp [csigOf]; rw [if_neg (by omega), if_pos (by omega)]
        rw [this, div_le_iff₀ (by linarith)]; norm_num; linarith
    · by_cases hs2 : x ≤ 19 / 32
      · refine ⟨⟨6 + ti.val, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
        · have : sigOf (6 + ti.val) = 37 / 64 := by
            dsimp [sigOf]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          rw [this]; norm_num; linarith
        · have : sigOf (6 + ti.val) = 37 / 64 := by
            dsimp [sigOf]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          rw [this]; norm_num; linarith
        · fin_cases ti <;> simpa [tOf] using htlo
        · fin_cases ti <;> simpa [tOf] using hthi
        · have : csigOf (6 + ti.val) = 16 / 25 := by
            dsimp [csigOf]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          rw [this, div_le_iff₀ (by linarith)]; norm_num; linarith
      · refine ⟨⟨9 + ti.val, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
        · have : sigOf (9 + ti.val) = 39 / 64 := by
            dsimp [sigOf]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          rw [this]; norm_num; linarith
        · have : sigOf (9 + ti.val) = 39 / 64 := by
            dsimp [sigOf]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          rw [this]; norm_num; linarith
        · fin_cases ti <;> simpa [tOf] using htlo
        · fin_cases ti <;> simpa [tOf] using hthi
        · have : csigOf (9 + ti.val) = 32 / 51 := by
            dsimp [csigOf]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          rw [this, div_le_iff₀ (by linarith)]; norm_num; linarith

lemma LFunction_ne_zero_right_seven_k7q2 (χ : DirichletCharacter ℂ 7) (hχ : χ.IsPrimitive)
    {s : ℂ} (hsre0 : 1 / 2 ≤ s.re) (hsre1 : s.re ≤ 1) (hsim0 : 1 < s.im)
    (hsimT : s.im ≤ 2 * Real.pi * Real.exp 1 / (7 : ℝ)) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  have hTb : s.im ≤ (244 / 100 : ℝ) := hsimT.trans height_seven_le_k7q2
  obtain ⟨j, hrow⟩ := character_row_seven_k7q2 χ hχ
  by_cases hN3 : j.val < 4 ∨ s.im ≤ 198 / 100
  · obtain ⟨si, hσc0, hσc1, hCσ⟩ := find_sig4_k7q2 s.re hsre0 hsre1
    by_cases hlow : s.im ≤ 219 / 100
    · obtain ⟨ti, htc0, htc1, hti14⟩ := find_t17_k7q2 s.im (le_of_lt hsim0) hlow
      let idx : Fin 68 := ⟨si.val * 17 + ti.val, by omega⟩
      have hok : j.val < 4 ∨ idx.val % 17 < 14 := by
        rcases hN3 with hj4 | him198
        · exact Or.inl hj4
        · right; have hlt := hti14 him198
          change (si.val * 17 + ti.val) % 17 < 14
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ti.isLt]; exact hlt
      let sigOf : ℕ → ℚ := fun i => if i < 17 then (9/16:ℚ) else if i < 34 then (11/16:ℚ) else if i < 51 then (13/16:ℚ) else (15/16:ℚ)
      let tOf : ℕ → ℚ := fun i => if i % 17 = 0 then (((207:ℚ)/(200)) : ℚ) else if i % 17 = 1 then (((221:ℚ)/(200)) : ℚ) else if i % 17 = 2 then (((47:ℚ)/(40)) : ℚ) else if i % 17 = 3 then (((249:ℚ)/(200)) : ℚ) else if i % 17 = 4 then (((263:ℚ)/(200)) : ℚ) else if i % 17 = 5 then (((277:ℚ)/(200)) : ℚ) else if i % 17 = 6 then (((291:ℚ)/(200)) : ℚ) else if i % 17 = 7 then (((61:ℚ)/(40)) : ℚ) else if i % 17 = 8 then (((319:ℚ)/(200)) : ℚ) else if i % 17 = 9 then (((333:ℚ)/(200)) : ℚ) else if i % 17 = 10 then (((347:ℚ)/(200)) : ℚ) else if i % 17 = 11 then (((361:ℚ)/(200)) : ℚ) else if i % 17 = 12 then (((15:ℚ)/(8)) : ℚ) else if i % 17 = 13 then (((389:ℚ)/(200)) : ℚ) else if i % 17 = 14 then (((403:ℚ)/(200)) : ℚ) else if i % 17 = 15 then (((417:ℚ)/(200)) : ℚ) else if i % 17 = 16 then (((431:ℚ)/(200)) : ℚ) else 0
      let csigOf : ℕ → ℚ := fun i => if i < 17 then (2/3:ℚ) else if i < 34 then (8/13:ℚ) else if i < 51 then (4/7:ℚ) else (8/15:ℚ)
      have hsig_eq : sigOf idx.val = (if si.val = 0 then 9/16 else if si.val = 1 then 11/16 else if si.val = 2 then 13/16 else 15/16) := by
        have hlt := ti.isLt; fin_cases si <;> dsimp [sigOf, idx] <;> split_ifs <;> first | rfl | omega
      have hcsig_eq : csigOf idx.val = (if si.val = 0 then 2/3 else if si.val = 1 then 8/13 else if si.val = 2 then 4/7 else 8/15) := by
        have hlt := ti.isLt; fin_cases si <;> dsimp [csigOf, idx] <;> split_ifs <;> first | rfl | omega
      have ht_eq : tOf idx.val = (if ti.val = 0 then 207/200 else if ti.val = 1 then 221/200 else if ti.val = 2 then 47/40 else if ti.val = 3 then 249/200 else if ti.val = 4 then 263/200 else if ti.val = 5 then 277/200 else if ti.val = 6 then 291/200 else if ti.val = 7 then 61/40 else if ti.val = 8 then 319/200 else if ti.val = 9 then 333/200 else if ti.val = 10 then 347/200 else if ti.val = 11 then 361/200 else if ti.val = 12 then 15/8 else if ti.val = 13 then 389/200 else if ti.val = 14 then 403/200 else if ti.val = 15 then 417/200 else 431/200) := by
        have hmod : idx.val % 17 = ti.val := by
          change (si.val * 17 + ti.val) % 17 = ti.val
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ti.isLt]
        fin_cases ti <;> simp [tOf, hmod]
      have hcheck := grid_checks_seven_8_all_k7q2 idx j hok
      refine LFunction_ne_zero_of_N3_cell_k7q2 χ j hrow s hsre0 hsre1 hsim0 hTb
        (sigOf idx.val) (tOf idx.val) (csigOf idx.val) (Btab7_8_k7q2 idx.val)
        (by fin_cases si <;> rw [hsig_eq] <;> norm_num)
        (by fin_cases si <;> rw [hsig_eq] <;> norm_num)
        (by fin_cases ti <;> rw [ht_eq] <;> norm_num)
        (by fin_cases ti <;> rw [ht_eq] <;> norm_num)
        (by rw [hsig_eq]; exact hσc0) (by rw [hsig_eq]; exact hσc1)
        (by rw [ht_eq]; exact htc0) (by rw [ht_eq]; exact htc1)
        (by rw [hcsig_eq]; exact hCσ)
        (fun n hn2 hn64 => B_approx_seven_8_k7q2 idx n hn2 hn64)
        (Btab7_8_one_k7q2 idx) hcheck
    · push_neg at hlow
      have hj4 : j.val < 4 := by
        rcases hN3 with h | h
        · exact h
        · linarith
      obtain ⟨ti, htc0, htc1, _⟩ := find_tT_k7q2 s.im (le_of_lt hlow) hTb
      let idx : Fin 16 := ⟨si.val * 4 + ti.val, by omega⟩
      let j4 : Fin 4 := ⟨j.val, hj4⟩
      let sigOf : ℕ → ℚ := fun i => if i < 4 then (9/16:ℚ) else if i < 8 then (11/16:ℚ) else if i < 12 then (13/16:ℚ) else (15/16:ℚ)
      let tOf : ℕ → ℚ := fun i => if i % 4 = 0 then (445/200:ℚ) else if i % 4 = 1 then (459/200:ℚ) else if i % 4 = 2 then (473/200:ℚ) else (487/200:ℚ)
      let csigOf : ℕ → ℚ := fun i => if i < 4 then (2/3:ℚ) else if i < 8 then (8/13:ℚ) else if i < 12 then (4/7:ℚ) else (8/15:ℚ)
      have hsig_eq : sigOf idx.val = (if si.val = 0 then 9/16 else if si.val = 1 then 11/16 else if si.val = 2 then 13/16 else 15/16) := by
        have hlt := ti.isLt; fin_cases si <;> dsimp [sigOf, idx] <;> split_ifs <;> first | rfl | omega
      have hcsig_eq : csigOf idx.val = (if si.val = 0 then 2/3 else if si.val = 1 then 8/13 else if si.val = 2 then 4/7 else 8/15) := by
        have hlt := ti.isLt; fin_cases si <;> dsimp [csigOf, idx] <;> split_ifs <;> first | rfl | omega
      have ht_eq : tOf idx.val = (if ti.val = 0 then 445/200 else if ti.val = 1 then 459/200 else if ti.val = 2 then 473/200 else 487/200) := by
        have hmod : idx.val % 4 = ti.val := by
          change (si.val * 4 + ti.val) % 4 = ti.val
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ti.isLt]
        fin_cases ti <;> simp [tOf, hmod]
      refine LFunction_ne_zero_of_N3_cell_k7q2 χ j hrow s hsre0 hsre1 hsim0 hTb
        (sigOf idx.val) (tOf idx.val) (csigOf idx.val) (Btab7_T_t316 idx.val)
        (by fin_cases si <;> rw [hsig_eq] <;> norm_num)
        (by fin_cases si <;> rw [hsig_eq] <;> norm_num)
        (by fin_cases ti <;> rw [ht_eq] <;> norm_num)
        (by fin_cases ti <;> rw [ht_eq] <;> norm_num)
        (by rw [hsig_eq]; exact hσc0) (by rw [hsig_eq]; exact hσc1)
        (by rw [ht_eq]; exact htc0) (by rw [ht_eq]; exact htc1)
        (by rw [hcsig_eq]; exact hCσ)
        (fun n hn2 hn64 => (B_approx_7T_all_k7q2 idx n hn2 hn64).trans (by norm_num))
        (Btab7_T_one_k7q2 idx)
        (grid_checks_seven_T_N3_k7q2 idx j4)
  · push_neg at hN3
    obtain ⟨hjge4, him198⟩ := hN3
    have hj4 : j.val = 4 := by omega
    have hrow4 : ∀ a ∈ (Finset.Icc 1 7 : Finset ℕ),
        ‖χ a - (((wOf7_k7q2 4 a).1 : ℂ) + ((wOf7_k7q2 4 a).2 : ℂ) * Complex.I)‖ ≤ 1 / 100000000 := by
      simpa [hj4] using hrow
    by_cases him219 : s.im ≤ 219 / 100
    · obtain ⟨si, hσc0, hσc1, hCσ⟩ := find_sig4_k7q2 s.re hsre0 hsre1
      obtain ⟨ti, htc0, htc1⟩ := find_tM_k7q2 s.im (le_of_lt him198) him219
      let idx : Fin 12 := ⟨si.val * 3 + ti.val, by omega⟩
      let sigOf : ℕ → ℚ := fun i => if i < 3 then (9/16:ℚ) else if i < 6 then (11/16:ℚ) else if i < 9 then (13/16:ℚ) else (15/16:ℚ)
      let tOf : ℕ → ℚ := fun i => if i % 3 = 0 then (403/200:ℚ) else if i % 3 = 1 then (417/200:ℚ) else (431/200:ℚ)
      let csigOf : ℕ → ℚ := fun i => if i < 3 then (2/3:ℚ) else if i < 6 then (8/13:ℚ) else if i < 9 then (4/7:ℚ) else (8/15:ℚ)
      have hsig_eq : sigOf idx.val = (if si.val = 0 then 9/16 else if si.val = 1 then 11/16 else if si.val = 2 then 13/16 else 15/16) := by
        have hlt := ti.isLt; fin_cases si <;> dsimp [sigOf, idx] <;> split_ifs <;> first | rfl | omega
      have hcsig_eq : csigOf idx.val = (if si.val = 0 then 2/3 else if si.val = 1 then 8/13 else if si.val = 2 then 4/7 else 8/15) := by
        have hlt := ti.isLt; fin_cases si <;> dsimp [csigOf, idx] <;> split_ifs <;> first | rfl | omega
      have ht_eq : tOf idx.val = (if ti.val = 0 then 403/200 else if ti.val = 1 then 417/200 else 431/200) := by
        have hmod : idx.val % 3 = ti.val := by
          change (si.val * 3 + ti.val) % 3 = ti.val
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ti.isLt]
        fin_cases ti <;> simp [tOf, hmod]
      refine LFunction_ne_zero_of_N8_cell_k7q2 χ hrow4 s hsre0 hsre1 hsim0 hTb
        (sigOf idx.val) (tOf idx.val) (1/16) (7/200) (72/1000) (42/1000) (csigOf idx.val)
        (Btab7_M_t316 idx.val)
        (by fin_cases si <;> rw [hsig_eq] <;> norm_num)
        (by fin_cases si <;> rw [hsig_eq] <;> norm_num)
        (by fin_cases ti <;> rw [ht_eq] <;> norm_num)
        (by fin_cases ti <;> rw [ht_eq] <;> norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (by rw [hsig_eq]; norm_num at hσc0 ⊢; exact hσc0)
        (by rw [hsig_eq]; norm_num at hσc1 ⊢; exact hσc1)
        (by rw [ht_eq]; norm_num at htc0 ⊢; exact htc0)
        (by rw [ht_eq]; norm_num at htc1 ⊢; exact htc1)
        (by rw [hcsig_eq]; exact hCσ)
        (fun n hn2 hn64 => B_approx_7M_all_k7q2 idx n hn2 hn64)
        (Btab7_M_one_k7q2 idx)
        (Or.inr ⟨by norm_num, rfl⟩)
        (grid_checks_seven_M_N8_k7q2 idx)
    · push_neg at him219
      by_cases hT_ok : 5 / 8 < s.re ∨ s.im ≤ 226 / 100
      · obtain ⟨si, hσc0, hσc1, hCσ⟩ := find_sig4_k7q2 s.re hsre0 hsre1
        obtain ⟨ti, htc0, htc1, hti0⟩ := find_tT_k7q2 s.im (le_of_lt him219) hTb
        let idx : Fin 16 := ⟨si.val * 4 + ti.val, by omega⟩
        have hok : 4 ≤ idx.val ∨ idx.val = 0 := by
          rcases hT_ok with hre | him
          · left
            have hsi : si.val ≠ 0 := by
              intro h0; rw [h0] at hσc1; norm_num at hσc1; linarith
            change 4 ≤ si.val * 4 + ti.val; omega
          · have ht0 := hti0 him
            by_cases hsi : si.val = 0
            · right; change si.val * 4 + ti.val = 0; omega
            · left; change 4 ≤ si.val * 4 + ti.val; omega
        let sigOf : ℕ → ℚ := fun i => if i < 4 then (9/16:ℚ) else if i < 8 then (11/16:ℚ) else if i < 12 then (13/16:ℚ) else (15/16:ℚ)
        let tOf : ℕ → ℚ := fun i => if i % 4 = 0 then (445/200:ℚ) else if i % 4 = 1 then (459/200:ℚ) else if i % 4 = 2 then (473/200:ℚ) else (487/200:ℚ)
        let csigOf : ℕ → ℚ := fun i => if i < 4 then (2/3:ℚ) else if i < 8 then (8/13:ℚ) else if i < 12 then (4/7:ℚ) else (8/15:ℚ)
        have hsig_eq : sigOf idx.val = (if si.val = 0 then 9/16 else if si.val = 1 then 11/16 else if si.val = 2 then 13/16 else 15/16) := by
          have hlt := ti.isLt; fin_cases si <;> dsimp [sigOf, idx] <;> split_ifs <;> first | rfl | omega
        have hcsig_eq : csigOf idx.val = (if si.val = 0 then 2/3 else if si.val = 1 then 8/13 else if si.val = 2 then 4/7 else 8/15) := by
          have hlt := ti.isLt; fin_cases si <;> dsimp [csigOf, idx] <;> split_ifs <;> first | rfl | omega
        have ht_eq : tOf idx.val = (if ti.val = 0 then 445/200 else if ti.val = 1 then 459/200 else if ti.val = 2 then 473/200 else 487/200) := by
          have hmod : idx.val % 4 = ti.val := by
            change (si.val * 4 + ti.val) % 4 = ti.val
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ti.isLt]
          fin_cases ti <;> simp [tOf, hmod]
        refine LFunction_ne_zero_of_N8_cell_k7q2 χ hrow4 s hsre0 hsre1 hsim0 hTb
          (sigOf idx.val) (tOf idx.val) (1/16) (7/200) (72/1000) (42/1000) (csigOf idx.val)
          (Btab7_T_t316 idx.val)
          (by fin_cases si <;> rw [hsig_eq] <;> norm_num)
          (by fin_cases si <;> rw [hsig_eq] <;> norm_num)
          (by fin_cases ti <;> rw [ht_eq] <;> norm_num)
          (by fin_cases ti <;> rw [ht_eq] <;> norm_num)
          (by norm_num) (by norm_num) (by norm_num)
          (by rw [hsig_eq]; norm_num at hσc0 ⊢; exact hσc0)
          (by rw [hsig_eq]; norm_num at hσc1 ⊢; exact hσc1)
          (by rw [ht_eq]; norm_num at htc0 ⊢; exact htc0)
          (by rw [ht_eq]; norm_num at htc1 ⊢; exact htc1)
          (by rw [hcsig_eq]; exact hCσ)
          (fun n hn2 hn64 => B_approx_7T_all_k7q2 idx n hn2 hn64)
          (Btab7_T_one_k7q2 idx)
          (Or.inr ⟨by norm_num, rfl⟩)
          (grid_checks_seven_T_N8_k7q2 idx hok)
      · push_neg at hT_ok
        obtain ⟨hre58, him226⟩ := hT_ok
        by_cases him238 : s.im ≤ 238 / 100
        · obtain ⟨idx, hσc0, hσc1, htc0, htc1, hCσ⟩ :=
            find_Z3a_k7q2 s.re s.im hsre0 hre58 (le_of_lt him226) him238
          let sigOf : ℕ → ℚ := fun i => if i < 3 then (17/32:ℚ) else (19/32:ℚ)
          let tOf : ℕ → ℚ := fun i => if i % 3 = 0 then (228/100:ℚ) else if i % 3 = 1 then (232/100:ℚ) else (236/100:ℚ)
          let csigOf : ℕ → ℚ := fun i => if i < 3 then (2/3:ℚ) else (16/25:ℚ)
          refine LFunction_ne_zero_of_N8_cell_k7q2 χ hrow4 s hsre0 hsre1 hsim0 hTb
            (sigOf idx.val) (tOf idx.val) (1/32) (2/100) (38/1000) (1/200) (csigOf idx.val)
            (Btab7_Z3a_t316 idx.val)
            (by dsimp [sigOf]; split_ifs <;> norm_num)
            (by dsimp [sigOf]; split_ifs <;> norm_num)
            (by dsimp [tOf]; split_ifs <;> norm_num)
            (by dsimp [tOf]; split_ifs <;> norm_num)
            (by norm_num) (by norm_num) (by norm_num)
            hσc0 hσc1 htc0 htc1 hCσ
            (fun n hn2 hn64 => B_approx_7Z3a_all_k7q2 idx n hn2 hn64)
            (Btab7_Z3a_one_k7q2 idx)
            (Or.inl ⟨by norm_num, rfl⟩)
            (grid_checks_seven_Z3a_N8_k7q2 idx)
        · push_neg at him238
          obtain ⟨idx, hσc0, hσc1, htc0, htc1, hCσ⟩ :=
            find_Z3b_k7q2 s.re s.im hsre0 hre58 (le_of_lt him238) hTb
          let sigOf : ℕ → ℚ := fun i => if i < 3 then (33/64:ℚ) else if i < 6 then (35/64:ℚ) else if i < 9 then (37/64:ℚ) else (39/64:ℚ)
          let tOf : ℕ → ℚ := fun i => if i % 3 = 0 then (239/100:ℚ) else if i % 3 = 1 then (241/100:ℚ) else (243/100:ℚ)
          let csigOf : ℕ → ℚ := fun i => if i < 3 then (2/3:ℚ) else if i < 6 then (32/49:ℚ) else if i < 9 then (16/25:ℚ) else (32/51:ℚ)
          refine LFunction_ne_zero_of_N8_cell_k7q2 χ hrow4 s hsre0 hsre1 hsim0 hTb
            (sigOf idx.val) (tOf idx.val) (1/64) (1/100) (19/1000) (1/200) (csigOf idx.val)
            (Btab7_Z3b_t316 idx.val)
            (by dsimp [sigOf]; split_ifs <;> norm_num)
            (by dsimp [sigOf]; split_ifs <;> norm_num)
            (by dsimp [tOf]; split_ifs <;> norm_num)
            (by dsimp [tOf]; split_ifs <;> norm_num)
            (by norm_num) (by norm_num) (by norm_num)
            hσc0 hσc1 htc0 htc1 hCσ
            (fun n hn2 hn64 => B_approx_7Z3b_all_k7q2 idx n hn2 hn64)
            (Btab7_Z3b_one_k7q2 idx)
            (Or.inl ⟨by norm_num, rfl⟩)
            (grid_checks_seven_Z3b_N8_k7q2 idx)

lemma LFunction_ne_zero_window_seven_k7q2 (χ : DirichletCharacter ℂ 7) (hχ : χ.IsPrimitive)
    {s : ℂ} (hsre0 : 0 < s.re) (hsre1 : s.re < 1) (hsim0 : 1 < s.im)
    (hsimT : s.im ≤ 2 * Real.pi * Real.exp 1 / (7 : ℝ)) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  by_cases hhalf : 1 / 2 ≤ s.re
  · exact LFunction_ne_zero_right_seven_k7q2 χ hχ hhalf (le_of_lt hsre1) hsim0 hsimT
  · push_neg at hhalf
    intro hL
    have hrefl := LFunction_one_sub_conj_eq_zero_z4q7 χ hχ (by decide : (7 : ℕ) ≠ 1) hL hsre0 hsre1
    let z : ℂ := 1 - (starRingEnd ℂ) s
    have hzre : z.re = 1 - s.re := by simp [z]
    have hzim : z.im = s.im := by simp [z]
    exact LFunction_ne_zero_right_seven_k7q2 χ hχ (by rw [hzre]; linarith) (by rw [hzre]; linarith)
      (by rw [hzim]; exact hsim0) (by rw [hzim]; exact hsimT) hrefl

lemma band_window_zero_free_level_seven_aux_k7q2 (χ : DirichletCharacter ℂ q) [NeZero q]
    (hχ : χ.IsPrimitive) (hq : q = 7) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  subst hq
  intro ρ hρ
  by_contra hle
  have hgt : 1 < ρ.im := not_le.mp hle
  rw [stripZeros] at hρ
  obtain ⟨hL, hre0, hre1, himabs⟩ := hρ
  have hleT : ρ.im ≤ 2 * Real.pi * Real.exp 1 / (7 : ℝ) := (abs_le.mp himabs).2
  exact LFunction_ne_zero_window_seven_k7q2 χ hχ hre0 hre1 hgt hleT hL

end LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux7K

