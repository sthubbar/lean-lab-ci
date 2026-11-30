/-
P0093 page 156 equation 3.4 and pages 160 and 161, equations 5.3, 5.5 and 6.1 through
6.3. A record about the split SPLIT_mixed_bound520: its two analytic leaves
mixed_shifted_bound520 and mixed_diagonal_bound520 are each false under their own
hypothesis GRH. Each bounds one of the two pieces of the mixed integral separately by
C N ln^6 N over the square root of q N^(1/7), for every modulus q from one to the one
tenth power of N and every residual n at most N.

At modulus one the only reduced residue is zero, the signed Ramanujan sum is one,
principalPrime520 is the principal character prime series, and each piece is exactly
the principal square integral principalIntegral491 N 1 n. At residual N that integral
is close to the damped logarithmic convolution by principal_convolution491, at least
N over log squared N, far above the claimed bound of size N^(13/14) ln^6 N. The two
pieces cancel in the mixed integral, which is why the assembled mixed_bound520 of
Decomp520a is true and proved by another route, while the two leaves are not.

What is proved here, exactly: GRH implies the negation of the conclusion of each leaf;
hence each leaf statement implies the negation of GRH. Nothing here says GRH is false
and neither leaf is refuted outright: if GRH fails they hold vacuously. The statements
of the split are not changed here. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.FALSE_principal_integral_large_residual491
import LeanLab.Linnik1951.MixedSupply696
import LeanLab.Linnik1951.SPLIT_mixed_bound520

namespace LeanLab.Linnik1951
open Finset MeasureTheory

/-- At modulus one the principal character prime series is the full prime series. -/
theorem principal_unit_series_leaves520 (N : ℕ) (z : ℝ) :
    characterPrime280 (1 : DirichletCharacter ℂ 1) N z = primeFourier111_up111 N z := by
  unfold characterPrime280 primeFourier111_up111
  apply tsum_congr
  intro p
  have hp : (1 : DirichletCharacter ℂ 1) (p : ℕ) = 1 :=
    MulChar.one_apply (by rw [Subsingleton.elim ((p : ℕ) : ZMod 1) 1]; exact isUnit_one)
  simp only [hp, one_mul]

/-- At modulus one the reduced residue sum of the leaf mixed_shifted_bound520 has the
single term a equal to zero, and that term is the principal square integral. -/
theorem mixed_shifted_sum_unit_leaves520 (N : ℕ) (hN : 1 ≤ N) (n : ℤ) :
    (∑ a ∈ (range 1).filter (fun a => Nat.Coprime a 1),
      ∫ z in -(1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..
          (1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
        principalPrime520 N 1 z * primeFourier111_up111 N ((a : ℝ) / ((1 : ℕ) : ℝ) + z) *
          Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / ((1 : ℕ) : ℝ) + z) : ℝ) : ℂ) *
            Complex.I)) = principalIntegral491 N 1 n := by
  have hfilter : (range 1).filter (fun a => Nat.Coprime a 1) = {0} := by decide
  rw [hfilter, Finset.sum_singleton]
  unfold principalIntegral491
  apply intervalIntegral.integral_congr
  intro z _
  have hz : ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) + z = z := by simp
  simp only [hz, principal_character696 N 1 hN z, ← principal_unit_series_leaves520, pow_two]

/-- At modulus one the signed Ramanujan sum is one. -/
theorem signedRamanujan_unit_leaves520 (n : ℤ) : signedRamanujan520 1 n = 1 := by
  unfold signedRamanujan520
  have hfilter : (range 1).filter (fun a => Nat.Coprime a 1) = {0} := by decide
  rw [hfilter, Finset.sum_singleton]
  simp

/-- The bound of both leaves at modulus one is at most the two printed error sizes of
principal_convolution491 at modulus one, once the logarithm of N is at least one. -/
theorem mixed_leaf_bound_le_error_sizes520 (C : ℝ) (hC : 0 < C) (N : ℕ) (hN : 3 ≤ N) :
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
under GRH the conclusion of the leaf mixed_shifted_bound520 fails. The body after the
negation is the conclusion of that leaf, word for word. Witness modulus one, residual
N, all large N. -/
theorem mixed_shifted_bound_false520 (hG : LeanLab.DERZ1997.GRH) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → ∀ n : ℤ, n ≤ N →
      ‖∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        ∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          principalPrime520 N q z * primeFourier111_up111 N ((a : ℝ) / q + z) *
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
  rw [mixed_shifted_sum_unit_leaves520 N (by omega)] at hb
  exact hb.trans (mixed_leaf_bound_le_error_sizes520 C hC N (by omega))

/-- P0093 page 156 equation 3.4 with pages 160 and 161. FALSE under its hypothesis:
under GRH the conclusion of the leaf mixed_diagonal_bound520 fails. The body after the
negation is the conclusion of that leaf, word for word. Witness modulus one, residual
N, all large N. -/
theorem mixed_diagonal_bound_false520 (hG : LeanLab.DERZ1997.GRH) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → ∀ n : ℤ, n ≤ N →
      ‖signedRamanujan520 q n *
        ∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          principalPrime520 N q z ^ 2 *
            Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ ≤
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
  have hint : (∫ z in -(1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..
        (1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
      principalPrime520 N 1 z ^ 2 *
        Complex.exp (((2 * Real.pi * (((N : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I)) =
      principalIntegral491 N 1 (N : ℤ) := by
    unfold principalIntegral491
    apply intervalIntegral.integral_congr
    intro z _
    simp only [principal_character696 N 1 (by omega) z]
  rw [signedRamanujan_unit_leaves520, one_mul, hint] at hb
  exact hb.trans (mixed_leaf_bound_le_error_sizes520 C hC N (by omega))

/-- Contrapositive form: the statement of the leaf mixed_shifted_bound520 implies the
negation of GRH. -/
theorem mixed_shifted_bound_implies_not_grh520
    (hleaf : LeanLab.DERZ1997.GRH →
      ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → ∀ n : ℤ, n ≤ N →
        ‖∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          ∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
            principalPrime520 N q z * primeFourier111_up111 N ((a : ℝ) / q + z) *
              Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q + z) : ℝ) : ℂ) * Complex.I)‖ ≤
          C * (N : ℝ) * Real.log N ^ 6 /
            Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) :
    ¬ LeanLab.DERZ1997.GRH :=
  fun hG => mixed_shifted_bound_false520 hG (hleaf hG)

/-- Contrapositive form: the statement of the leaf mixed_diagonal_bound520 implies the
negation of GRH. -/
theorem mixed_diagonal_bound_implies_not_grh520
    (hleaf : LeanLab.DERZ1997.GRH →
      ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → ∀ n : ℤ, n ≤ N →
        ‖signedRamanujan520 q n *
          ∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
            principalPrime520 N q z ^ 2 *
              Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ ≤
          C * (N : ℝ) * Real.log N ^ 6 /
            Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) :
    ¬ LeanLab.DERZ1997.GRH :=
  fun hG => mixed_diagonal_bound_false520 hG (hleaf hG)

end LeanLab.Linnik1951
