import LeanLab.ExceptionalSet.ExceptionalSquareFactor737
import LeanLab.ExceptionalSet.RestrictedSeries737

/-! The exceptional square series in P0015 page 365 display 6.16 tilde.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.Task737

open Finset DirichletCharacter U1539 UpJ200.DQDisplay21P0082 UpJ200.Lemma2MVSplit
open UpJ200.Lemma3MV617Integral LeanLab.Perelli1996

/-- The exceptional square series converges absolutely to the twisted singular series. -/
theorem exceptional_square_series : ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r),
    χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → ∀ n : ℕ, 1 ≤ n →
      Summable (fun q : ℕ => ‖excWeight χ q n‖) ∧
        HasSum (fun q : ℕ => excWeight χ q n) ((twistedSing χ (n : ℤ) : ℝ) : ℂ) := by
  classical
  intro r hr χ hp hχ _ n hn
  letI : NeZero r := hr
  let A := (r : ℂ) * χ (-1) * ramanujan r (-(n : ℤ)) / (r.totient : ℂ) ^ 2
  have hseries := (Complex.hasSum_ofReal.mpr (restricted_singular_series n r hn)).mul_left A
  have hj : Function.Injective (fun k : ℕ => r * k) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (NeZero.pos r) h
  have hz (q : ℕ) (hq : q ∉ Set.range (fun k : ℕ => r * k)) : excWeight χ q n = 0 := by
    have hd : ¬ r ∣ q := fun ⟨k, h⟩ => hq ⟨k, h.symm⟩
    simp [excWeight, tauInd, hd]
  have hsum := (hj.hasSum_iff hz).mp (hseries.congr_fun (fun k => by
    change excWeight χ (r * k) n =
      A * ((if k.Coprime r then LeanLab.HeathBrown1985.gm n k else 0 : ℝ) : ℂ)
    rw [exceptional_square_factor r χ hp hχ n k]
    dsimp only [A]
    congr 1
    split <;> simp_all only [if_pos, if_neg, Complex.ofReal_zero]))
  refine ⟨hsum.summable.norm, ?_⟩
  convert hsum using 1
  have heq : ramanujan r (-(n : ℤ)) = RamanujanInt400.ramanujanSumInt r (-(n : ℤ)) := by
    unfold ramanujan RamanujanInt400.ramanujanSumInt
    apply sum_congr rfl
    intro a _
    unfold eC Kernel.e
    congr 1
    push_cast
    ring
  have hreal : ((χ (-1)).re : ℂ) = χ (-1) := by
    rcases χ.even_or_odd with (h : χ (-1) = 1) | (h : χ (-1) = -1) <;> simp [h]
  have hφ : (r.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos r)).ne'
  simp only [A, twistedSing, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_intCast, Int.gcd_natCast_natCast, heq,
    RamanujanInt400.ramanujanSumInt_formula r _ (NeZero.pos r), hreal,
    Int.natAbs_neg, Int.natAbs_natCast, Nat.gcd_comm n r]
  field_simp
  <;> ring

end LeanLab.ExceptionalSet.Task737
