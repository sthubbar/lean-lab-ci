import LeanLab.ExceptionalSet.UpJ200.Lemma3MV617Integral
import LeanLab.ExceptionalSet.UpJ200.Lemma2MV.Lemma55Termwise

/-! The two absolute weight bounds in P0015 page 365 display 6.19.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.Task737

open Finset DirichletCharacter U1539 UpJ200.Lemma2MVSplit UpJ200.Lemma3MV617Integral

/-- Both exceptional weights are bounded by the same totient envelope. -/
theorem exceptional_weights : ∃ C : ℝ, 0 < C ∧
    ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r), χ.IsPrimitive → χ ^ 2 = 1 →
      ∀ q n : ℕ, 1 ≤ q → r ∣ q → 1 ≤ n →
        ‖excWeight χ q n‖ + ‖crossWeight χ q n‖ ≤
          C * ((r : ℝ) * (1 / ((q.totient : ℝ) * ((q / Int.gcd (n : ℤ) q).totient : ℝ)))) := by
  refine ⟨2, by norm_num, fun r _ χ hχ _ q n hq hrq _ => ?_⟩
  haveI : NeZero q := ⟨by omega⟩
  let ψ := changeLevel hrq χ
  let k := q / Nat.gcd q n
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left q n))
    (Nat.gcd_pos_of_pos_left _ hq)
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hkφ : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr hk
  have hc : ψ.conductor = r := (conductor_changeLevel χ hrq).trans hχ
  have bound (ξ : DirichletCharacter ℂ q) (m : ℤ) :
      ‖rem66_cchi ξ m‖ ≤ Real.sqrt ξ.conductor *
        ((q.totient : ℝ) / ((q / Nat.gcd q m.natAbs).totient : ℝ)) := by
    refine (mv_cchi_bound mv_lemma52 q ξ hq m).trans ?_
    split_ifs <;> first | exact le_rfl | positivity
  have ht : ‖tauInd χ q‖ ≤ Real.sqrt r := by
    rw [tauInd, dif_pos ⟨hrq, NeZero.ne q⟩, ← rem66_cchi_one_eq_gaussSum]
    simpa [ψ, hc, hφ.ne'] using bound ψ 1
  have ht' : ‖tauInd χ q‖ ^ 2 ≤ r := (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq (Real.sq_sqrt (by positivity))
  have htw : ‖ramanujanInd χ q n‖ ≤ Real.sqrt r * ((q.totient : ℝ) / k.totient) := by
    have heq : ramanujanInd χ q n = rem66_cchi ψ (-(n : ℤ)) := by
      simp [ramanujanInd, hrq, rem66_cchi, ψ, mul_neg, neg_div]
    rw [heq]
    simpa [hc, k] using bound ψ (-(n : ℤ))
  have hram : ‖ramanujan q (-(n : ℤ))‖ ≤ (q.totient : ℝ) / k.totient := by
    have heq : ramanujan q (-(n : ℤ)) = rem66_cchi (1 : DirichletCharacter ℂ q) (-(n : ℤ)) := by
      rw [ramanujan, rem66_cchi, sum_filter]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : Nat.Coprime a q
      · simp [ha, MulChar.one_apply ((ZMod.isUnit_iff_coprime a q).mpr ha)]
      · simp [ha, MulChar.map_nonunit _ (fun hu => ha ((ZMod.isUnit_iff_coprime a q).mp hu))]
    rw [heq]
    simpa [conductor_one, k] using bound (1 : DirichletCharacter ℂ q) (-(n : ℤ))
  have hμ : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hx : ‖excWeight χ q n‖ ≤ (r : ℝ) / ((q.totient : ℝ) * k.totient) := by
    simp only [excWeight, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    calc _ ≤ (r : ℝ) / (q.totient : ℝ) ^ 2 * ((q.totient : ℝ) / k.totient) := by gcongr
         _ = _ := by field_simp
  have hy : ‖crossWeight χ q n‖ ≤ (r : ℝ) / ((q.totient : ℝ) * k.totient) := by
    simp only [crossWeight, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    calc _ ≤ 1 * (Real.sqrt r * ((q.totient : ℝ) / k.totient)) * Real.sqrt r /
              (q.totient : ℝ) ^ 2 := by gcongr
         _ = (Real.sqrt r ^ 2) / ((q.totient : ℝ) * k.totient) := by field_simp
         _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  have hg : Int.gcd (n : ℤ) q = Nat.gcd q n := by rw [Int.gcd_natCast_natCast, Nat.gcd_comm]
  rw [hg]
  change _ ≤ 2 * ((r : ℝ) * (1 / ((q.totient : ℝ) * k.totient)))
  rw [mul_one_div, two_mul]
  exact add_le_add hx hy

end LeanLab.ExceptionalSet.Task737
