import LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Integral
import LeanLab.ExceptionalSet.UpJ200.Lemma2MV.Lemma55Termwise
import LeanLab.ExceptionalSet.UpJ200.Lemma2MV.Singular616
import LeanLab.HardyLittlewood1923.PrimitiveGauss

/-! The coefficient factorization in P0015 page 365 display 6.16 tilde.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.Task737

open Finset DirichletCharacter U1539 UpJ200.Lemma2MV UpJ200.Lemma2MVSplit
open UpJ200.Lemma3MV617Integral LeanLab.Perelli1996

/-- The square weight at r times k is a fixed coefficient times the ordinary coefficient at k. -/
theorem exceptional_square_factor (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r)
    (hp : χ.IsPrimitive) (hχ : χ ^ 2 = 1) (n k : ℕ) :
    excWeight χ (r * k) n =
      ((r : ℂ) * χ (-1) * ramanujan r (-(n : ℤ)) / (r.totient : ℂ) ^ 2) *
        (if k.Coprime r then (LeanLab.HeathBrown1985.gm n k : ℂ) else 0) := by
  classical
  rcases eq_or_ne k 0 with rfl | hkn
  · simp [excWeight, tauInd, LeanLab.HeathBrown1985.gm_zero]
  have hr := NeZero.pos r
  have hk := Nat.pos_of_ne_zero hkn
  have hq := Nat.mul_pos hr hk
  haveI : NeZero (r * k) := ⟨hq.ne'⟩
  have hd : r ∣ r * k := dvd_mul_right r k
  have hτ : tauInd χ (r * k) =
      ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ (k : ZMod r) *
        gaussSum χ ZMod.stdAddChar := by
    rw [tauInd, dif_pos ⟨hd, hq.ne'⟩, ← rem66_cchi_one_eq_gaussSum,
      mv_lemma52 r (r * k) χ hd hq hp, Nat.mul_div_cancel_left _ hr, rem66_cchi_one_eq_gaussSum]
  by_cases hc : k.Coprime r
  · rw [ite_eq_left hc]
    have hi : χ⁻¹ = χ := (inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hχ))
    have hs := LeanLab.HardyLittlewood1923.Task52.primitive_gauss_product hp
    rw [hi, ← pow_two] at hs
    have hx : χ (k : ZMod r) ^ 2 = 1 := by
      have he := congrArg (fun ψ : DirichletCharacter ℂ r => ψ (k : ZMod r)) hχ
      simpa only [χ.pow_apply' two_ne_zero, MulChar.one_apply ((ZMod.isUnit_iff_coprime k r).mpr hc)] using he
    have hram (j : ℕ) (hj : 0 < j) :
        ramanujan j (-(n : ℤ)) = Ramanujan103.ramanujanSum j n := by
      have heq : ramanujan j (-(n : ℤ)) = RamanujanInt400.ramanujanSumInt j (-(n : ℤ)) := by
        unfold ramanujan RamanujanInt400.ramanujanSumInt
        apply sum_congr rfl
        intro a _
        unfold eC Kernel.e
        congr 1
        push_cast
        ring
      rw [heq, RamanujanInt400.ramanujanSumInt_eq_natAbs j _ hj]
      simp
    have hmul : ramanujan (r*k) (-(n : ℤ)) =
        ramanujan r (-(n : ℤ)) * ramanujan k (-(n : ℤ)) := by
      rw [hram _ hq, hram _ hr, hram _ hk, Ramanujan103.ramanujanSum_mul r k n hr hk hc.symm]
    have hgm : (((ArithmeticFunction.moebius k : ℤ) : ℂ) ^ 2 / (k.totient : ℂ)^2) *
        ramanujan k (-(n : ℤ)) = (LeanLab.HeathBrown1985.gm n k : ℂ) := by
      simpa only [ramanujan, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_intCast,
        Complex.ofReal_natCast] using sing616_weight_eq k n
    rw [excWeight, hτ, mul_pow, mul_pow, hx, mul_one, hs, Nat.totient_mul hc.symm, hmul, ← hgm]
    push_cast
    ring
  · have hzero : χ (k : ZMod r) = 0 :=
      MulChar.map_nonunit _ (fun h => hc ((ZMod.isUnit_iff_coprime k r).mp h))
    simp [excWeight, hτ, hc, hzero]

end LeanLab.ExceptionalSet.Task737
