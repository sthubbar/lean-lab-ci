/-
FALSE. Refutation of the leaf local_arc_core_unit_mean_value1622 of
SPLIT_local_arc_core_unit_integral1622.lean, under the name the route burst asks for.
AI wrote the Lean code. Binary Goldbach is open.

The leaf has no hypotheses and claims a positive c such that, for every N at least two,
the integral over the interval of half width one over N about the origin of the squared
modulus of the damped prime Fourier series is at most c times N times the thirteenth power
of the logarithm of N divided by N to the one seventh.

The lower bound that kills it is already on main: core_mass and zero_arc_lower in
FALSE_core_single_residue_square_mean1622.lean, by the Chebyshev bound of Mathlib, give
for large N that the same integral is at least N over 13824 times the cube of the
logarithm of N. The theorem not_core_unit_mean_value1622 of that file is the negation of
the leaf statement copied by hand. This file adds four things.

One. not_local_arc_core_unit_mean_value1622, the negation with the statement restated
character for character, under the name of the leaf.

Two. not_local_arc_core_unit_mean_value1622_leaf, the negation of the type of the leaf
itself, read by type_of% after importing the leaf file. The kernel then certifies that
the refuted statement is the statement of the leaf and not a near copy. The open proof of the
leaf is not used: only its type is read, as the axiom print shows.

Three. core_unit_mean_value_no_log_four1129, a sharper refutation: not even the bound c
times N over the fourth power of the logarithm of N holds. So no power saving and no
saving beyond three logarithms is possible in any repair of the leaf.

Four. core_unit_mean_value_trivial1129, the true bound in the other direction: the
integral is at most 128 N for every N at least one. Together with core_mass the true
order of the core square mean lies between N over the cube of the logarithm and N.

No prime number theorem, no GRH and no Mellin input is used.
-/
import LeanLab.Linnik1951.FALSE_core_single_residue_square_mean1622
import LeanLab.Linnik1951.SPLIT_local_arc_core_unit_integral1622

namespace LeanLab.Linnik1951

open MeasureTheory Filter LeanLab.Linnik1951.Audit1622 LeanLab.Linnik1951.FALSEcore1622
open scoped Topology

/-- FALSE. The leaf local_arc_core_unit_mean_value1622 of
SPLIT_local_arc_core_unit_integral1622.lean, split annotation of P0093 pages 159 to 161,
fails: its statement is restated character for character and negated. The core square
mean about the origin is at least of order N over the cube of the logarithm of N, by the
Chebyshev bound, while the leaf allows only N to the six sevenths times a power of the
logarithm. -/
theorem not_local_arc_core_unit_mean_value1622 : ¬ (
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N →
      (∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), ‖primeFourier111 N z‖ ^ 2) ≤
        c * (N : ℝ) * Real.log N ^ 13 * (1 / (N : ℝ) ^ (1 / 7 : ℝ))) :=
  not_core_unit_mean_value1622

/-- FALSE. The same refutation against the type of the leaf itself, read by type_of%, so
that the kernel certifies the statement refuted is the statement of the leaf
local_arc_core_unit_mean_value1622. Only the type of the leaf is read. -/
theorem not_local_arc_core_unit_mean_value1622_leaf :
    ¬ (type_of% local_arc_core_unit_mean_value1622) :=
  not_local_arc_core_unit_mean_value1622

/-- Sharper refutation of the local square mean value on the core, split annotation of
P0093 pages 159 to 161: not even c times N over the fourth power of the logarithm of N
bounds the core square mean, because core_mass gives N over 13824 times the cube of the
logarithm for large N. -/
theorem core_unit_mean_value_no_log_four1129 : ¬ (
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N →
      (∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), ‖primeFourier111 N z‖ ^ 2) ≤
        c * (N : ℝ) / Real.log N ^ 4) := by
  rintro ⟨c, hc, h⟩
  have hlog : ∀ᶠ N : ℕ in atTop, 13824 * c < Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  obtain ⟨N, ⟨⟨hl1, hmass⟩, hN2⟩, hbig⟩ :=
    (((core_mass 0 windowLower_zero).and (eventually_ge_atTop 2)).and hlog).exists
  simp only [zero_add] at hmass
  have hup := hmass.trans (h N hN2)
  set ℓ := Real.log N with hℓ
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hℓ0 : 0 < ℓ := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hup
  have hpos : 0 < (N : ℝ) * ℓ ^ 3 := by positivity
  have e1 : (N : ℝ) * ℓ ^ 4 = (N : ℝ) * ℓ ^ 3 * ℓ := by ring
  have e2 : c * (N : ℝ) * (13824 * ℓ ^ 3) = (N : ℝ) * ℓ ^ 3 * (13824 * c) := by ring
  rw [e1, e2] at hup
  have := le_of_mul_le_mul_left hup hpos
  linarith

/-- The trivial bound for the damped prime Fourier series of P0093 page 154: its modulus
is at most the full damped sum over the naturals, which is at most 8 N. -/
theorem prime_fourier_norm_le1129 (N : ℕ) (hN : 1 ≤ N) (z : ℝ) :
    ‖primeFourier111 N z‖ ≤ 8 * (N : ℝ) := by
  obtain ⟨hEs, hEt⟩ := half_damping_tsum N hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : Summable (fun p : Nat.Primes => Real.exp (-((p : ℕ) : ℝ) / (2 * N))) :=
    hEs.comp_injective Nat.Primes.coe_nat_injective
  have hle : ∀ p : Nat.Primes,
      ‖(Real.exp (-((p : ℕ) : ℝ) / N) : ℂ) *
        Complex.exp ((-(2 * Real.pi * z * (p : ℕ)) : ℝ) * Complex.I)‖ ≤
      Real.exp (-((p : ℕ) : ℝ) / (2 * N)) := by
    intro p
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h0 : (0 : ℝ) ≤ ((p : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left h0 hNp (by linarith)
  have h1 : ‖primeFourier111 N z‖ ≤
      ∑' p : Nat.Primes, Real.exp (-((p : ℕ) : ℝ) / (2 * N)) :=
    tsum_of_norm_bounded hp.hasSum hle
  have h2 : (∑' p : Nat.Primes, Real.exp (-((p : ℕ) : ℝ) / (2 * N))) ≤
      ∑' n : ℕ, Real.exp (-(n : ℝ) / (2 * N)) :=
    tsum_comp_le_tsum_of_inj hEs (fun n => (Real.exp_pos _).le) Nat.Primes.coe_nat_injective
  linarith

/-- The trivial bound for the local square mean value on the core, split annotation of
P0093 pages 159 to 161: for every N at least one the integral over the interval of half
width one over N about the origin of the squared modulus of the damped prime Fourier
series is at most 128 N. This is the true bound that replaces the false leaf
local_arc_core_unit_mean_value1622; it has no saving. -/
theorem core_unit_mean_value_trivial1129 (N : ℕ) (hN : 1 ≤ N) :
    (∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), ‖primeFourier111 N z‖ ^ 2) ≤ 128 * (N : ℝ) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb : ∀ x ∈ Set.uIoc (-(1 / (N : ℝ))) (1 / (N : ℝ)),
      ‖‖primeFourier111 N x‖ ^ 2‖ ≤ (8 * (N : ℝ)) ^ 2 := by
    intro x _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (prime_fourier_norm_le1129 N hN x) 2
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have habs : |1 / (N : ℝ) - -(1 / (N : ℝ))| = 2 / (N : ℝ) := by
    rw [show 1 / (N : ℝ) - -(1 / (N : ℝ)) = 2 / (N : ℝ) by ring]
    exact abs_of_pos (by positivity)
  rw [habs] at h
  have e : (8 * (N : ℝ)) ^ 2 * (2 / (N : ℝ)) = 128 * (N : ℝ) := by
    field_simp
    ring
  rw [e] at h
  exact (Real.le_norm_self _).trans h

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.not_local_arc_core_unit_mean_value1622
#print axioms LeanLab.Linnik1951.not_local_arc_core_unit_mean_value1622_leaf
#print axioms LeanLab.Linnik1951.core_unit_mean_value_no_log_four1129
#print axioms LeanLab.Linnik1951.prime_fourier_norm_le1129
#print axioms LeanLab.Linnik1951.core_unit_mean_value_trivial1129
