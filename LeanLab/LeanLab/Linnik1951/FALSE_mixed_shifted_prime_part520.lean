/-
P0093 page 156 equation 3.4 and pages 160 and 161, equations 6.1 through 6.3. A record
about the split SPLIT_mixed_shifted_bound520: its leaf mixed_shifted_prime_part520 is
false under its own hypothesis. The leaf takes GRH and bounds, for every modulus q
from one to the one tenth power of N and every residual n at most N, the reduced
residue sum of the arc integrals of the full prime series against one translated prime
series by C N ln^6 N over the square root of q N^(1/7).

At modulus one the only reduced residue is zero, the translation is trivial, and the
sum is exactly the principal square integral principalIntegral491 N 1 n. At residual N
that integral is close to the damped logarithmic convolution by
principal_convolution491, and the convolution is at least N over log squared N, far
above the claimed bound of size N^(13/14) ln^6 N. The Mellin estimate needed by
principal_convolution491 comes from GRH by mellin_bound696.

What is proved here, exactly: GRH implies the negation of the conclusion of the leaf;
hence the statement of the leaf, as a whole, implies the negation of GRH. Nothing here
says GRH is false and nothing here says the leaf statement is refuted outright: if GRH
fails the leaf holds vacuously. The leaf can be proved only by refuting GRH. The
statement of the split is not changed here. AI wrote the Lean code. Binary Goldbach is
open.
-/
import LeanLab.Linnik1951.FALSE_principal_integral_large_residual491
import LeanLab.Linnik1951.MixedSupply696

namespace LeanLab.Linnik1951
open Finset MeasureTheory

/-- At modulus one the principal character prime series is the full prime series, in
the spelling used by the split SPLIT_mixed_shifted_bound520. -/
theorem principal_unit_series_up520 (N : ℕ) (z : ℝ) :
    characterPrime280 (1 : DirichletCharacter ℂ 1) N z = primeFourier111_up111 N z := by
  unfold characterPrime280 primeFourier111_up111
  apply tsum_congr
  intro p
  have hp : (1 : DirichletCharacter ℂ 1) (p : ℕ) = 1 :=
    MulChar.one_apply (by rw [Subsingleton.elim ((p : ℕ) : ZMod 1) 1]; exact isUnit_one)
  simp only [hp, one_mul]

/-- At modulus one the reduced residue sum of the leaf mixed_shifted_prime_part520 has
the single term a equal to zero, and that term is the principal square integral. -/
theorem mixed_shifted_prime_sum_unit520 (N : ℕ) (n : ℤ) :
    (∑ a ∈ (range 1).filter (fun a => Nat.Coprime a 1),
      ∫ z in -(1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..
          (1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
        primeFourier111_up111 N z * primeFourier111_up111 N ((a : ℝ) / ((1 : ℕ) : ℝ) + z) *
          Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / ((1 : ℕ) : ℝ) + z) : ℝ) : ℂ) *
            Complex.I)) = principalIntegral491 N 1 n := by
  have hfilter : (range 1).filter (fun a => Nat.Coprime a 1) = {0} := by decide
  rw [hfilter, Finset.sum_singleton]
  unfold principalIntegral491
  apply intervalIntegral.integral_congr
  intro z _
  have hz : ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) + z = z := by simp
  simp only [hz, principal_unit_series_up520, pow_two]

/-- The bound of the leaf at modulus one is at most the two printed error sizes of
principal_convolution491 at modulus one, once the logarithm of N is at least one. -/
theorem mixed_shifted_bound_le_error_sizes520 (C : ℝ) (hC : 0 < C) (N : ℕ) (hN : 3 ≤ N) :
    C * (N : ℝ) * Real.log N ^ 6 /
        Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) ≤
      C * (N : ℝ) * Real.log N ^ 13 *
        (1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) +
          1 / Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hL1 : (1 : ℝ) ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNp]
    have := Real.exp_one_lt_d9
    linarith
  have hp : (0 : ℝ) < ((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ) := by
    have := Real.rpow_pos_of_pos hNp (1 / 7 : ℝ)
    simpa using this
  have hs : (0 : ℝ) < Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) :=
    Real.sqrt_pos.mpr hp
  have ht : (0 : ℝ) ≤ 1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) := by positivity
  have hpow : Real.log N ^ 6 ≤ Real.log N ^ 13 :=
    pow_le_pow_right₀ hL1 (by norm_num)
  have hinv : (0 : ℝ) ≤ 1 / Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) := by
    positivity
  have hCN : (0 : ℝ) ≤ C * (N : ℝ) := by positivity
  have h13 : (0 : ℝ) ≤ Real.log N ^ 13 := by positivity
  calc C * (N : ℝ) * Real.log N ^ 6 / Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))
      = C * (N : ℝ) * Real.log N ^ 6 *
          (1 / Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) := by ring
    _ ≤ C * (N : ℝ) * Real.log N ^ 13 *
          (1 / Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCN) hinv
    _ ≤ C * (N : ℝ) * Real.log N ^ 13 *
          (1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) +
            1 / Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hCN h13)

/-- P0093 page 156 equation 3.4 with pages 160 and 161. FALSE under its hypothesis:
under GRH the conclusion of the leaf mixed_shifted_prime_part520 fails. The body after
the negation is the conclusion of that leaf, word for word. Witness modulus one,
residual N, all large N. -/
theorem mixed_shifted_prime_part_false520 (hG : LeanLab.DERZ1997.GRH) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → ∀ n : ℤ, n ≤ N →
      ‖∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        ∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          primeFourier111_up111 N z * primeFourier111_up111 N ((a : ℝ) / q + z) *
            Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q + z) : ℝ) : ℂ) * Complex.I)‖ ≤
        C * (N : ℝ) * Real.log N ^ 6 /
          Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) := by
  rintro ⟨C, hC, N0, h⟩
  have hone : ∀ N : ℕ, 3 < N → ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    simpa using Real.one_le_rpow hN1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
  refine principal_integral_alone_false_along491 hG (mellin_bound696 hG) (fun _ => 1) 3
    (fun N hN => ⟨le_rfl, hone N hN⟩) ⟨C, hC, N0, ?_⟩
  intro N hN hN3
  have hb := h N hN 1 le_rfl (hone N hN3) (N : ℤ) le_rfl
  rw [mixed_shifted_prime_sum_unit520] at hb
  exact hb.trans (mixed_shifted_bound_le_error_sizes520 C hC N (by omega))

/-- The same record in contrapositive form: the full statement of the leaf
mixed_shifted_prime_part520, GRH hypothesis included, implies the negation of GRH. So
the leaf can be closed only by refuting GRH. -/
theorem mixed_shifted_prime_part_implies_not_grh520
    (hleaf : LeanLab.DERZ1997.GRH →
      ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → ∀ n : ℤ, n ≤ N →
        ‖∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          ∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
            primeFourier111_up111 N z * primeFourier111_up111 N ((a : ℝ) / q + z) *
              Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q + z) : ℝ) : ℂ) * Complex.I)‖ ≤
          C * (N : ℝ) * Real.log N ^ 6 /
            Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) :
    ¬ LeanLab.DERZ1997.GRH :=
  fun hG => mixed_shifted_prime_part_false520 hG (hleaf hG)

end LeanLab.Linnik1951
