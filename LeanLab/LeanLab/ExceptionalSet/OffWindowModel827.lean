import LeanLab.ExceptionalSet.NegativeArc739

/-!
The signed model coefficient in Pintz and Althöfer page 8 display 4.14.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.PintzAlthofer2026Model

open AddCircle Finset MeasureTheory
open LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwModelNegative (cut_arc_coeff_int)
open LeanLab.ExceptionalSet.PintzAlthofer2026Beta (vTrunc)
open LeanLab.Routes.R5060 (bS bS_apply)

/-- The model coefficient formula on page 8 display 4.14 for every integer frequency.
The real Ramanujan factor uses the absolute frequency. The beta integral keeps its sign. -/
theorem fourierCoeff_Vfun_int {X P : ℝ} (hX : 0 < X) (h2P : 2 * P ≤ X)
    (Q : ℕ) (n : ℤ) :
    fourierCoeff (Vfun X P Q) n =
      vTrunc X P Q (fun q => ((bS n.natAbs q : ℝ) : ℂ)) (n : ℝ) := by
  let arc (q a : ℕ) (z : AddCircle (1 : ℝ)) :=
    hArc X (P / (q * X)) (z - (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)))
  let weight (q : ℕ) : ℂ :=
    (((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 : ℝ) : ℂ)
  let term (q a : ℕ) (z : AddCircle (1 : ℝ)) := weight q * arc q a z
  let reduced (q : ℕ) := (range q).filter (fun a => Nat.Coprime a q)
  have hint (q a : ℕ) : Integrable (term q a) haarAddCircle :=
    (memLp_term hX _ _ _).integrable one_le_two
  have hmodel : Vfun X P Q = ∑ q ∈ Icc 1 Q, ∑ a ∈ reduced q, term q a := by
    ext z
    simp only [Vfun, Finset.sum_apply, reduced, term, weight, arc]
  rw [hmodel, fourierCoeff.sum _ _ (fun q _ => integrable_finsetSum' _ fun a _ => hint q a),
    Finset.sum_apply, vTrunc]
  refine sum_congr rfl fun q hq => ?_
  have hq1 := (mem_Icc.mp hq).1
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hB : P / ((q : ℝ) * X) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hphase :
      ∑ a ∈ reduced q, fourier (-n) (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) =
        (LeanLab.HeathBrown1985.ramanujan q n.natAbs : ℂ) := by
    dsimp only [reduced]
    by_cases hn : 0 ≤ n
    · simpa only [Int.natAbs_of_nonneg hn] using ramanujan_neg hq1 n.natAbs
    · have habs := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hn)
      have hconj := congrArg (starRingEnd ℂ) (ramanujan_neg hq1 n.natAbs)
      simpa only [map_sum, Complex.conj_ofReal, ← _root_.fourier_neg, neg_neg, habs] using hconj
  rw [fourierCoeff.sum _ _ (fun a _ => hint q a), Finset.sum_apply]
  have hterm (a : ℕ) :
      fourierCoeff (term q a) n =
        weight q * (fourier (-n) (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) *
          ∫ β in Set.Ioc (-(P / (q * X))) (P / (q * X)),
            PintzAlthofer2026Beta.mInt X (n : ℝ) β) := by
    dsimp only [term, arc]
    rw [fourierCoeff.const_mul, fourierCoeff_translate, cut_arc_coeff_int _ _ hB]
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← Finset.sum_mul, hphase, bS_apply hq1]
  dsimp only [weight]
  push_cast
  ring

end LeanLab.ExceptionalSet.PintzAlthofer2026Model
