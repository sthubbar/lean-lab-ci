/-
Twin proof of the LEAF gauss_phase_product_noncoprime1129 of
Linnik1951/SPLIT_gauss_phase_product_le491, P0093 page 160 equation 5.5, and with it a
twin proof of the LEAF gauss_phase_product_le491 of Linnik1951/SPLIT_mixed_pair_repair491.

The leaf was audited first. It is the parent inequality restricted to frequencies not
coprime to the modulus, and it is true: the earlier floating point audit over every
modulus up to 80 found no violation, and the proof below confirms it. The route follows
Montgomery and Vaughan, Multiplicative Number Theory I, Section 9.2, theorem numbers
cited from memory and unchecked:
* descent, residuePhase_descent1129 in ResiduePhaseDescent1129: a nonzero residue phase
  at the frequency n forces the character to be induced from the modulus
  q' = q / gcd(n, q), and the modulus of the phase times q' is at most q times the modulus
  of the Gauss coefficient mod q';
* induction, conjugateGauss_changeLevel_norm_le1129 in InducedGauss1129: the Gauss
  coefficient of a character induced from q' to q has modulus at most the modulus of the
  Gauss coefficient mod q';
* the Gauss sum bound gauss_norm_sq_le1129 at the modulus q', proved by the earlier
  worker in SPLIT_gauss_phase_product_le491.
Fully proved, with no new definitions. The two example lines at the end check by type_of% that
the twins have exactly the statements of the two leaves.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.InducedGauss1129
import LeanLab.Linnik1951.ResiduePhaseDescent1129
import LeanLab.Linnik1951.SPLIT_mixed_pair_repair491

namespace LeanLab.Linnik1951
open Finset MeasureTheory
open scoped ComplexConjugate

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

/-- PROVED twin of the LEAF gauss_phase_product_le491 of SPLIT_mixed_pair_repair491,
P0093 page 160, the Gauss sum factor of equation 5.5. For every character mod a positive
q and every integer n, the conjugate Gauss coefficient times the residue phase at n has
modulus at most q. Case split on the coprimality of the frequency and the modulus: the
coprime case is gauss_phase_product_coprime1129, the other case is the twin above. -/
theorem gauss_phase_product_le491_twin1129 (q : ℕ) (hq : 1 ≤ q) (n : ℤ)
    (χ : DirichletCharacter ℂ q) :
    ‖conjugateGauss491 q χ‖ * ‖residuePhase555 q n χ‖ ≤ (q : ℝ) := by
  by_cases hn : Int.gcd n (q : ℤ) = 1
  · exact gauss_phase_product_coprime1129 q hq n χ hn
  · exact gauss_phase_product_noncoprime1129_twin q hq n χ hn

/-- Statement check: the first twin has exactly the type of the leaf. -/
example : type_of% @gauss_phase_product_noncoprime1129 :=
  @gauss_phase_product_noncoprime1129_twin

/-- Statement check: the second twin has exactly the type of the grandparent leaf. -/
example : type_of% @gauss_phase_product_le491 := @gauss_phase_product_le491_twin1129

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.gauss_phase_product_noncoprime1129_twin
#print axioms LeanLab.Linnik1951.gauss_phase_product_le491_twin1129
