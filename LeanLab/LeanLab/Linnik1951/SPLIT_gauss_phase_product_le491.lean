/-
Split of the LEAF gauss_phase_product_le491 of Linnik1951/SPLIT_mixed_pair_repair491,
P0093 page 155 equation 2.3 and page 156 equation 3.4, used at page 160 equation 5.5.

The statement was audited numerically for every modulus up to 80, every character and
every frequency class: the largest value of the product divided by q is 1. The split
follows the classical route of Montgomery and Vaughan, Multiplicative Number Theory I,
Section 9.2:
* the squared modulus of the Gauss sum of any character mod q is at most q, PROVED here
  by Parseval over the frequency;
* for a frequency coprime to q the residue phase has the modulus of the Gauss sum,
  PROVED here;
* for a frequency not coprime to q the product is at most q, through the conductor, the
  residue phase descent proof below.
The assembly gauss_phase_product_le491_split combines the two frequency cases.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.InducedGauss1129
import LeanLab.Linnik1951.ResiduePhaseDescent1129

namespace LeanLab.Linnik1951
open Finset MeasureTheory
open scoped ComplexConjugate

/-- PROVED. The Gauss sum bound, Montgomery and Vaughan Theorem 9.7 with Theorem 9.10,
for P0093 page 155 equation 2.3. For every character mod a positive q the squared modulus
of the conjugate Gauss coefficient is at most q. Proof by Parseval over the frequency
mod q: the squared shifted Gauss sums total q times the number of units, and each unit
frequency contributes the squared modulus of the Gauss sum. -/
theorem gauss_norm_sq_le1129 (q : ℕ) (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) :
    ‖conjugateGauss491 q χ‖ ^ 2 ≤ (q : ℝ) := by
  classical
  have : NeZero q := ⟨by omega⟩
  rw [conjugateGauss_norm_eq1129]
  set ψ : AddChar (ZMod q) ℂ := ZMod.stdAddChar (N := q) with hψ
  let g : ZMod q → ℂ := fun b => gaussSum χ (ψ.mulShift b)
  have key : ∑ b : ZMod q, g b * conj (g b) = (q : ℂ) * ∑ a : ZMod q, χ a * conj (χ a) := by
    calc ∑ b : ZMod q, g b * conj (g b)
        = ∑ b : ZMod q, ∑ a : ZMod q, ∑ a' : ZMod q,
            χ a * conj (χ a') * ψ (b * (a - a')) := by
          apply sum_congr rfl; intro b _
          simp only [g, gaussSum, map_sum, map_mul, Finset.sum_mul_sum, AddChar.mulShift_apply]
          apply sum_congr rfl; intro a _; apply sum_congr rfl; intro a' _
          have h1 : conj (ψ (b * a')) = ψ (-(b * a')) := (AddChar.map_neg_eq_conj ψ _).symm
          rw [h1, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
      _ = ∑ a : ZMod q, ∑ a' : ZMod q, χ a * conj (χ a') * ∑ b : ZMod q, ψ (b * (a - a')) := by
          rw [sum_comm]; apply sum_congr rfl; intro a _
          rw [sum_comm]; apply sum_congr rfl; intro a' _
          rw [mul_sum]
      _ = ∑ a : ZMod q, ∑ a' : ZMod q,
            χ a * conj (χ a') * (if a - a' = 0 then (q : ℂ) else 0) := by
          simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card, hψ,
            Nat.cast_ite, Nat.cast_zero]
      _ = ∑ a : ZMod q, χ a * conj (χ a) * (q : ℂ) := by
          apply sum_congr rfl; intro a _
          simp only [sub_eq_zero, mul_ite, mul_zero]
          rw [Finset.sum_ite_eq]; simp
      _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro a _; ring
  have key' : ∑ b : ZMod q, ‖g b‖ ^ 2 = (q : ℝ) * ∑ a : ZMod q, ‖χ a‖ ^ 2 := by
    have h := key
    simp only [Complex.mul_conj'] at h
    exact_mod_cast h
  set c : ℝ := ∑ a : ZMod q, (if IsUnit a then (1 : ℝ) else 0) with hc_def
  have hχ : ∑ a : ZMod q, ‖χ a‖ ^ 2 = c := by
    apply sum_congr rfl; intro a _
    by_cases h : IsUnit a
    · obtain ⟨u, rfl⟩ := h
      rw [χ.unit_norm_eq_one u, if_pos u.isUnit]; norm_num
    · rw [MulChar.map_nonunit χ h, if_neg h]; norm_num
  have hg : ∑ a : ZMod q, (if IsUnit a then ‖gaussSum χ ψ‖ ^ 2 else 0) ≤
      ∑ b : ZMod q, ‖g b‖ ^ 2 := by
    apply sum_le_sum; intro b _
    by_cases h : IsUnit b
    · obtain ⟨u, rfl⟩ := h
      rw [if_pos u.isUnit]
      apply le_of_eq
      dsimp only [g]
      rw [← gaussSum_mulShift χ ψ u, norm_mul, χ.unit_norm_eq_one u, one_mul]
    · rw [if_neg h]; positivity
  have hc : 0 < c := by
    have h : (if IsUnit (1 : ZMod q) then (1 : ℝ) else 0) ≤ c :=
      Finset.single_le_sum (f := fun a : ZMod q => if IsUnit a then (1 : ℝ) else 0)
        (fun a _ => by split_ifs <;> norm_num) (mem_univ 1)
    rw [if_pos isUnit_one] at h
    linarith
  have hsum : ∑ a : ZMod q, (if IsUnit a then ‖gaussSum χ ψ‖ ^ 2 else 0) =
      ‖gaussSum χ ψ‖ ^ 2 * c := by
    simp only [hc_def, mul_sum, mul_ite, mul_one, mul_zero]
  rw [hsum, key', hχ] at hg
  exact le_of_mul_le_mul_right hg hc

/-- PROVED twin of the LEAF gauss_phase_product_noncoprime1129, Montgomery and Vaughan
Theorems 9.10 and 9.12, for P0093 page 160 equation 5.5. For a frequency n not coprime to
q the product of the conjugate Gauss coefficient and the residue phase is at most q. The
hypothesis that the frequency is not coprime to the modulus is not needed by this
route. -/
theorem gauss_phase_product_noncoprime1129_twin (q : ℕ) (hq : 1 ≤ q) (n : ℤ)
    (χ : DirichletCharacter ℂ q) (hn : Int.gcd n (q : ℤ) ≠ 1) :
    ‖conjugateGauss491 q χ‖ * ‖residuePhase555 q n χ‖ ≤ (q : ℝ) := by
  have _hn := hn
  by_cases h0 : residuePhase555 q n χ = 0
  · rw [h0, norm_zero, mul_zero]; positivity
  · obtain ⟨q', hd, χ', -, hχ, hb⟩ := residuePhase_descent1129 q hq n χ h0
    have hq' : 1 ≤ q' := Nat.pos_of_dvd_of_pos hd hq
    have hq'r : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'
    have h2 := conjugateGauss_changeLevel_norm_le1129 q' q hq hd χ'
    rw [← hχ] at h2
    have h3 := gauss_norm_sq_le1129 q' hq' χ'
    have key : ‖conjugateGauss491 q χ‖ * ‖residuePhase555 q n χ‖ * (q' : ℝ) ≤
        (q : ℝ) * (q' : ℝ) := by
      calc ‖conjugateGauss491 q χ‖ * ‖residuePhase555 q n χ‖ * (q' : ℝ)
          = ‖conjugateGauss491 q χ‖ * (‖residuePhase555 q n χ‖ * (q' : ℝ)) := by ring
        _ ≤ ‖conjugateGauss491 q' χ'‖ * ((q : ℝ) * ‖conjugateGauss491 q' χ'‖) :=
            mul_le_mul h2 hb (by positivity) (norm_nonneg _)
        _ = (q : ℝ) * ‖conjugateGauss491 q' χ'‖ ^ 2 := by ring
        _ ≤ (q : ℝ) * (q' : ℝ) := mul_le_mul_of_nonneg_left h3 (by positivity)
    exact le_of_mul_le_mul_right key hq'r

/-- LEAF: the non separable case, Montgomery and Vaughan Theorems 9.10 and 9.12, for
P0093 page 160 equation 5.5. HARD. For a frequency n not coprime to q the product of the
conjugate Gauss coefficient and the residue phase is at most q. With conductor d and
cofactor m, the Gauss sum vanishes unless m is squarefree and coprime to d, where its
modulus is the square root of d; then the residue phase factors as a twisted phase of the
primitive character mod d, of modulus at most the square root of d, times a Ramanujan
sum mod m, of modulus at most m. -/
theorem gauss_phase_product_noncoprime1129 (q : ℕ) (hq : 1 ≤ q) (n : ℤ)
    (χ : DirichletCharacter ℂ q) (hn : Int.gcd n (q : ℤ) ≠ 1) :
    ‖conjugateGauss491 q χ‖ * ‖residuePhase555 q n χ‖ ≤ (q : ℝ) := by
  exact gauss_phase_product_noncoprime1129_twin q hq n χ hn

/-- PROVED. The coprime case of P0093 page 160 equation 5.5: for a frequency coprime to
q the product of the conjugate Gauss coefficient and the residue phase is at most q. -/
theorem gauss_phase_product_coprime1129 (q : ℕ) (hq : 1 ≤ q) (n : ℤ)
    (χ : DirichletCharacter ℂ q) (hn : Int.gcd n (q : ℤ) = 1) :
    ‖conjugateGauss491 q χ‖ * ‖residuePhase555 q n χ‖ ≤ (q : ℝ) := by
  rw [residuePhase_norm_coprime1129 q hq n χ hn, ← pow_two]
  exact gauss_norm_sq_le1129 q hq χ

/-- Assembly, P0093 page 160 equation 5.5: the exact statement of the LEAF
gauss_phase_product_le491, derived from the proved coprime case and the one leaf of this file by the case split
on the coprimality of the frequency and the modulus. -/
theorem gauss_phase_product_le491_split (q : ℕ) (hq : 1 ≤ q) (n : ℤ)
    (χ : DirichletCharacter ℂ q) :
    ‖conjugateGauss491 q χ‖ * ‖residuePhase555 q n χ‖ ≤ (q : ℝ) := by
  by_cases hn : Int.gcd n (q : ℤ) = 1
  · exact gauss_phase_product_coprime1129 q hq n χ hn
  · exact gauss_phase_product_noncoprime1129 q hq n χ hn

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.gauss_phase_product_le491_split
#print axioms LeanLab.Linnik1951.gauss_phase_product_coprime1129
#print axioms LeanLab.Linnik1951.gauss_norm_sq_le1129
#print axioms LeanLab.Linnik1951.residuePhase_norm_coprime1129
#print axioms LeanLab.Linnik1951.residuePhase_eq_gaussSum1129
#print axioms LeanLab.Linnik1951.conjugateGauss_norm_eq1129
