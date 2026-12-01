/-
FALSE_localArc_core_small_residual_modulus1622. AI wrote the Lean code. Binary Goldbach is
open.

Fable reset burst 2026-11-29, session S17, unit sweepA. Conditional refutation of the leaf
localArc_core_small_residual_modulus1622 of SPLIT_local_arc_small_residual1622.lean, from
the same LEAF as the unit modulus case, unit_core_zero_lower1129 of
FALSE_localArc_core_small_residual_unit1622.lean. No new open step is added here.

Witness: modulus 2, residual 0. The only reduced residue is 1, the main term vanishes, and
the leaf bounds the core integral of the square of the prime series around one half by
N^(13/14) log^13 N. By the half shift identity prime_half_shift453, P0093 page 155
equation 2.3 at denominator two, the prime series at one half plus z is minus the series
at z plus twice the term of the prime two. So the core integral around one half differs
from the core integral around the origin by at most 40, and the lower bound of order
N over log squared N of the LEAF transfers.

Proved here, standard axioms only:
1. prime_fourier_norm_le_sw1129: the prime series has modulus at most 4 N.
2. half_core_ge_sw1129: the core integral around one half at the residual zero is at least
   the core integral around the origin minus 40.
3. exceeds_abs_sw1129: the size comparison with an additive constant.
4. not_core_small_residual_modulus_body_of_lower_sw1129: the conclusion body of the leaf,
   copied verbatim, is refuted from the statement of the LEAF.
The last theorem applies the leaf as imported, so the kernel checks the leaf body.
Until the LEAF is proved the leaf is a QUESTION, expected false, and not a FINDING.
-/
import LeanLab.Linnik1951.FALSE_localArc_core_small_residual_unit1622
import LeanLab.Linnik1951.HalfPhase453

namespace LeanLab.Linnik1951

open Filter

/-- The damped prime series has modulus at most 4 N: the triangle inequality and the
geometric series over all natural numbers. P0093 page 154. -/
theorem prime_fourier_norm_le_sw1129 (N : ℕ) (hN : 1 ≤ N) (z : ℝ) :
    ‖primeFourier111 N z‖ ≤ 4 * (N : ℝ) := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNp : (0 : ℝ) < (N : ℝ) := by linarith
  have hs := prime_fourier_summable111 N hN z
  have hd := damping_summable111 N hN
  have hr0 : 0 ≤ Real.exp (-1 / (N : ℝ)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-1 / (N : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hNp)
  have hgeo : (∑' n : ℕ, Real.exp (-(n : ℝ) / N)) = (1 - Real.exp (-1 / (N : ℝ)))⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    congr 1
    funext n
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hden : (1 - Real.exp (-1 / (N : ℝ)))⁻¹ ≤ 4 * (N : ℝ) := by
    have h := exponential_denominator111 (2 * (N : ℝ)) (by linarith)
    have he : (-2 / (2 * (N : ℝ))) = -1 / (N : ℝ) := by
      field_simp
    rw [he, one_div] at h
    linarith
  have hcomp : (∑' p : Nat.Primes, Real.exp (-((p : ℕ) : ℝ) / N)) ≤
      ∑' n : ℕ, Real.exp (-(n : ℝ) / N) := by
    have h := tsum_comp_le_tsum_of_inj hd (fun n => (Real.exp_pos _).le)
      Nat.Primes.coe_nat_injective
    exact h
  unfold primeFourier111
  calc ‖∑' p : Nat.Primes, (Real.exp (-((p : ℕ) : ℝ) / N) : ℂ) *
          Complex.exp ((-(2 * Real.pi * z * (p : ℕ)) : ℝ) * Complex.I)‖
      ≤ ∑' p : Nat.Primes, ‖(Real.exp (-((p : ℕ) : ℝ) / N) : ℂ) *
          Complex.exp ((-(2 * Real.pi * z * (p : ℕ)) : ℝ) * Complex.I)‖ :=
        norm_tsum_le_tsum_norm hs.norm
    _ = ∑' p : Nat.Primes, Real.exp (-((p : ℕ) : ℝ) / N) := by
        congr 1
        funext p
        simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ ≤ ∑' n : ℕ, Real.exp (-(n : ℝ) / N) := hcomp
    _ ≤ 4 * (N : ℝ) := by rw [hgeo]; exact hden

/-- At the modulus 2 the resolved core sum over the reduced residues is the core integral
around one half: the only reduced residue is 1. -/
theorem two_sum_sw1129 (N q : ℕ) (hq2 : q = 2) (n : ℤ) :
    (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), ∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), primeFourier111 N ((a : ℝ) / q + z) ^ 2 * Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q + z) : ℝ) : ℂ) * Complex.I)) =
      ∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
        primeFourier111 N ((1 : ℝ) / 2 + z) ^ 2 *
          Complex.exp (((2 * Real.pi * (n : ℝ) * ((1 : ℝ) / 2 + z) : ℝ) : ℂ) * Complex.I) := by
  subst hq2
  have hf : (Finset.range 2).filter (fun a => Nat.Coprime a 2) = {1} := by decide
  rw [hf, Finset.sum_singleton]
  simp only [Nat.cast_one, Nat.cast_ofNat]

/-- The core integral around one half at the residual zero is at least the core integral
around the origin minus 40, by the half shift identity prime_half_shift453 and the bound
4 N for the prime series. P0093 page 155 equation 2.3 at denominator two. -/
theorem half_core_ge_sw1129 (N : ℕ) (hN : 1 ≤ N) :
    ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
        primeFourier111 N z ^ 2 *
          Complex.exp (((2 * Real.pi * (((0 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I))‖ - 40 ≤
      ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
        primeFourier111 N ((1 : ℝ) / 2 + z) ^ 2 *
          Complex.exp (((2 * Real.pi * (((0 : ℤ)) : ℝ) * ((1 : ℝ) / 2 + z) : ℝ) : ℂ) *
            Complex.I))‖ := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNp : (0 : ℝ) < (N : ℝ) := by linarith
  have hP1 : ∀ z : ℝ,
      Complex.exp (((2 * Real.pi * (((0 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I) = 1 := by
    intro z
    simp
  simp only [hP1, mul_one]
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = Real.exp (-(2 : ℝ) / N) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; exact Real.exp_pos _
  have hw1 : w ≤ 1 := by
    rw [hw]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hNp.le)
  have hshift : ∀ z : ℝ, primeFourier111 N ((1 : ℝ) / 2 + z) =
      2 * (w : ℂ) * Complex.exp ((-(2 * Real.pi * z * 2) : ℝ) * Complex.I) -
        primeFourier111 N z := by
    intro z
    have h := prime_half_shift453 N hN z
    rw [add_comm z (1 / 2), ← hw] at h
    exact eq_sub_of_add_eq h
  have hE : ∀ z : ℝ, ‖Complex.exp ((-(2 * Real.pi * z * 2) : ℝ) * Complex.I)‖ = 1 :=
    fun z => Complex.norm_exp_ofReal_mul_I _
  have hcS : Continuous (primeFourier111 N) := continuous_prime_fourier111 N hN
  have hcE : Continuous
      (fun z : ℝ => Complex.exp ((-(2 * Real.pi * z * 2) : ℝ) * Complex.I)) := by
    fun_prop
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℂ, R = fun z : ℝ =>
      4 * (w : ℂ) ^ 2 * Complex.exp ((-(2 * Real.pi * z * 2) : ℝ) * Complex.I) ^ 2 -
        4 * (w : ℂ) * Complex.exp ((-(2 * Real.pi * z * 2) : ℝ) * Complex.I) *
          primeFourier111 N z := ⟨_, rfl⟩
  have hRz : ∀ z : ℝ, R z =
      4 * (w : ℂ) ^ 2 * Complex.exp ((-(2 * Real.pi * z * 2) : ℝ) * Complex.I) ^ 2 -
        4 * (w : ℂ) * Complex.exp ((-(2 * Real.pi * z * 2) : ℝ) * Complex.I) *
          primeFourier111 N z := fun z => by rw [hR]
  have hcR : Continuous R := by
    rw [hR]
    exact (continuous_const.mul (hcE.pow 2)).sub ((continuous_const.mul hcE).mul hcS)
  have hid : ∀ z : ℝ, primeFourier111 N ((1 : ℝ) / 2 + z) ^ 2 =
      primeFourier111 N z ^ 2 + R z := by
    intro z
    rw [hRz z, hshift z]
    ring
  have hRn : ∀ z : ℝ, ‖R z‖ ≤ 4 + 16 * (N : ℝ) := by
    intro z
    rw [hRz z]
    have hS := prime_fourier_norm_le_sw1129 N hN z
    have hn0 := norm_nonneg (primeFourier111 N z)
    have h4 : ‖(4 : ℂ)‖ = 4 := by simp
    have hwn : ‖(w : ℂ)‖ = w := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw0]
    have h1 : ‖4 * (w : ℂ) ^ 2 *
        Complex.exp ((-(2 * Real.pi * z * 2) : ℝ) * Complex.I) ^ 2‖ = 4 * w ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, hE z, h4, hwn]
      ring
    have h2 : ‖4 * (w : ℂ) * Complex.exp ((-(2 * Real.pi * z * 2) : ℝ) * Complex.I) *
        primeFourier111 N z‖ = 4 * w * ‖primeFourier111 N z‖ := by
      rw [norm_mul, norm_mul, norm_mul, hE z, h4, hwn]
      ring
    have h3 : w ^ 2 ≤ 1 := pow_le_one₀ hw0.le hw1
    have h5 : w * ‖primeFourier111 N z‖ ≤ 1 * (4 * (N : ℝ)) :=
      mul_le_mul hw1 hS hn0 (by norm_num)
    refine le_trans (norm_sub_le _ _) ?_
    rw [h1, h2]
    linarith
  have hint : (∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), primeFourier111 N ((1 : ℝ) / 2 + z) ^ 2) =
      (∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), primeFourier111 N z ^ 2) +
        ∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), R z := by
    simp only [hid]
    exact intervalIntegral.integral_add ((hcS.pow 2).intervalIntegrable _ _)
      (hcR.intervalIntegrable _ _)
  have hRint : ‖∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), R z‖ ≤
      (4 + 16 * (N : ℝ)) * |1 / (N : ℝ) - -(1 / (N : ℝ))| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun z _ => hRn z)
  have hlen : 1 / (N : ℝ) - -(1 / (N : ℝ)) = 2 / (N : ℝ) := by ring
  rw [hlen, abs_of_pos (by positivity)] at hRint
  have h40 : (4 + 16 * (N : ℝ)) * (2 / (N : ℝ)) ≤ 40 := by
    rw [mul_div_assoc', div_le_iff₀ hNp]
    linarith
  have htri := norm_sub_le
    (∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), primeFourier111 N ((1 : ℝ) / 2 + z) ^ 2)
    (∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), R z)
  have hsub : (∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), primeFourier111 N ((1 : ℝ) / 2 + z) ^ 2) -
      (∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), R z) =
        ∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), primeFourier111 N z ^ 2 := by
    rw [hint]
    ring
  rw [hsub] at htri
  linarith

/-- Size comparison with an additive constant: a lower bound c0 N over log squared N minus
K for a sequence X exceeds the error size of the local expansion at the unit modulus for
some N beyond any threshold. -/
theorem exceeds_abs_sw1129 (X : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hlow : ∃ c0 : ℝ, 0 < c0 ∧ ∃ N1 : ℕ, ∀ N : ℕ, N1 < N →
      c0 * (N : ℝ) / Real.log N ^ 2 - K ≤ X N)
    (c : ℝ) (hc : 0 < c) (N0 : ℕ) :
    ∃ N : ℕ, N0 < N ∧ (1 : ℝ) < (N : ℝ) ∧
      c * (N : ℝ) * Real.log N ^ 13 *
          (1 / (N : ℝ) ^ (1 / 7 : ℝ) +
            1 / Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) < X N := by
  obtain ⟨c0, hc0, N1, hl⟩ := hlow
  have hpos : 0 < (2 * c + K) / c0 := div_pos (by linarith) hc0
  obtain ⟨N, ⟨⟨hfacts, hN0⟩, hN1⟩, hbig⟩ :=
    ((((FALSEshoulder1622.eventual_facts17 ((2 * c + K) / c0) hpos).and
      (eventually_gt_atTop N0)).and (eventually_gt_atTop N1)).and
        (eventually_ge_atTop 3)).exists
  obtain ⟨hfin, hσ1, hNgt1⟩ := hfacts
  refine ⟨N, hN0, hNgt1, ?_⟩
  have hlo := hl N hN1
  have hB := FALSEshoulder1622.shoulder_bound_q1_le c hc N hNgt1
  have hNr : (0 : ℝ) < (N : ℝ) := by linarith
  have hℓ1 : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNr]
    have h3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hbig
    have he := Real.exp_one_lt_d9
    linarith
  have hσpos : (0 : ℝ) < (N : ℝ) ^ (1 / 14 : ℝ) := by linarith
  have hσN : (N : ℝ) ^ (1 / 14 : ℝ) ≤ (N : ℝ) := by
    calc (N : ℝ) ^ (1 / 14 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNgt1.le (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hℓ2 : (0 : ℝ) < Real.log (N : ℝ) ^ 2 := by positivity
  have h2c : (0 : ℝ) ≤ 2 * c + K := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ,
      A = (N : ℝ) * Real.log (N : ℝ) ^ 13 / (N : ℝ) ^ (1 / 14 : ℝ) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    rw [hA, le_div_iff₀ hσpos, one_mul]
    calc (N : ℝ) ^ (1 / 14 : ℝ) ≤ (N : ℝ) := hσN
      _ = (N : ℝ) * 1 := (mul_one _).symm
      _ ≤ (N : ℝ) * Real.log (N : ℝ) ^ 13 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hℓ1) hNr.le
  have hKA : K ≤ K * A := le_mul_of_one_le_right hK hA1
  have hBA : 2 * c * (N : ℝ) * Real.log (N : ℝ) ^ 13 / (N : ℝ) ^ (1 / 14 : ℝ) =
      2 * c * A := by
    rw [hA]
    ring
  have hfinal : (2 * c + K) * A < c0 * (N : ℝ) / Real.log (N : ℝ) ^ 2 := by
    have eA : (2 * c + K) * A =
        (2 * c + K) * (N : ℝ) * Real.log (N : ℝ) ^ 13 / (N : ℝ) ^ (1 / 14 : ℝ) := by
      rw [hA]
      ring
    rw [eA, div_lt_div_iff₀ hσpos hℓ2]
    have h2 : (2 * c + K) / c0 * Real.log (N : ℝ) ^ 17 < (N : ℝ) ^ (1 / 14 : ℝ) := hfin
    rw [div_mul_eq_mul_div, div_lt_iff₀ hc0] at h2
    have h3 : Real.log (N : ℝ) ^ 15 ≤ Real.log (N : ℝ) ^ 17 :=
      pow_le_pow_right₀ hℓ1 (by norm_num)
    have h4 : (N : ℝ) * ((2 * c + K) * Real.log (N : ℝ) ^ 15) ≤
        (N : ℝ) * ((2 * c + K) * Real.log (N : ℝ) ^ 17) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 h2c) hNr.le
    have h5 : (N : ℝ) * ((2 * c + K) * Real.log (N : ℝ) ^ 17) <
        (N : ℝ) * ((N : ℝ) ^ (1 / 14 : ℝ) * c0) := mul_lt_mul_of_pos_left h2 hNr
    have e : (2 * c + K) * (N : ℝ) * Real.log (N : ℝ) ^ 13 * Real.log (N : ℝ) ^ 2 =
        (N : ℝ) * ((2 * c + K) * Real.log (N : ℝ) ^ 15) := by ring
    have e2 : c0 * (N : ℝ) * (N : ℝ) ^ (1 / 14 : ℝ) =
        (N : ℝ) * ((N : ℝ) ^ (1 / 14 : ℝ) * c0) := by ring
    rw [e, e2]
    linarith
  have hBK : (2 * c + K) * A = 2 * c * A + K * A := by ring
  linarith

/-- The modulus 2 is at most N to the one tenth once N is at least 1024. -/
theorem two_le_tenth_sw1129 (N : ℕ) (hN : 1024 ≤ N) :
    ((2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
  have h1024 : (1024 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have e : (1024 : ℝ) ^ (1 / 10 : ℝ) = 2 := by
    rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [Nat.cast_ofNat]
  calc (2 : ℝ) = (1024 : ℝ) ^ (1 / 10 : ℝ) := e.symm
    _ ≤ (N : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by norm_num) h1024 (by norm_num)

/-- FALSE given the LEAF. The conclusion body of localArc_core_small_residual_modulus1622,
copied verbatim, is refuted from the statement of the LEAF unit_core_zero_lower1129, at the
modulus 2 and the residual 0, where the target main term vanishes. No GRH is used. -/
theorem not_core_small_residual_modulus_body_of_lower_sw1129
    (hL : type_of% @unit_core_zero_lower1129) : ¬ (
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → 2 ≤ q → ∀ n : ℤ,
        n ≤ 3 →
        n ≤ N →
        ‖(∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), ∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)), primeFourier111 N ((a : ℝ) / q + z) ^ 2 * Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q + z) : ℝ) : ℂ) * Complex.I)) - (((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 : ℝ) : ℂ) * LeanLab.Perelli1996.Ramanujan103.ramanujanSum q n.toNat * ((Real.exp (-(n.toNat : ℝ) / N) * logConvolution1622 n.toNat : ℝ) : ℂ)‖ ≤
          c * (N : ℝ) * Real.log N ^ 13 * (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))) := by
  rintro ⟨c, hc, N0, h⟩
  obtain ⟨c0, hc0, N1, hl⟩ := hL
  have hlow : ∃ c0' : ℝ, 0 < c0' ∧ ∃ N1' : ℕ, ∀ N : ℕ, N1' < N →
      c0' * (N : ℝ) / Real.log N ^ 2 - 40 ≤
        ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
          primeFourier111 N ((1 : ℝ) / 2 + z) ^ 2 *
            Complex.exp (((2 * Real.pi * (((0 : ℤ)) : ℝ) * ((1 : ℝ) / 2 + z) : ℝ) : ℂ) *
              Complex.I))‖ := by
    refine ⟨c0, hc0, max N1 1, fun N hN => ?_⟩
    have hN1 : N1 < N := lt_of_le_of_lt (le_max_left _ _) hN
    have hN1' : 1 ≤ N := le_of_lt (lt_of_le_of_lt (le_max_right N1 1) hN)
    exact le_trans (sub_le_sub_right (hl N hN1) 40) (half_core_ge_sw1129 N hN1')
  obtain ⟨N, hN0, hN1, hbig⟩ := exceeds_abs_sw1129
    (fun N : ℕ => ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
          primeFourier111 N ((1 : ℝ) / 2 + z) ^ 2 *
            Complex.exp (((2 * Real.pi * (((0 : ℤ)) : ℝ) * ((1 : ℝ) / 2 + z) : ℝ) : ℂ) *
              Complex.I))‖) 40 (by norm_num) hlow c hc (max N0 1024)
  have hNN0 : N0 < N := lt_of_le_of_lt (le_max_left _ _) hN0
  have hN1024 : 1024 ≤ N := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hN0)
  have hle := h N hNN0 2 (by norm_num) (two_le_tenth_sw1129 N hN1024) le_rfl (0 : ℤ)
    (by norm_num) (by positivity)
  rw [smallResidual_convolution_empty1622 (show (0 : ℤ).toNat ≤ 3 by simp)] at hle
  simp only [mul_zero, Complex.ofReal_zero, sub_zero] at hle
  rw [two_sum_sw1129 N 2 rfl 0] at hle
  have hNr : (0 : ℝ) < (N : ℝ) := by linarith
  have hτ : (0 : ℝ) < (N : ℝ) ^ (1 / 7 : ℝ) := Real.rpow_pos_of_pos hNr _
  have hℓ0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1.le
  have hspos : 0 < Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) := by
    rw [Nat.cast_one, one_mul]
    exact Real.sqrt_pos.mpr hτ
  have hcast : ((1 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ) := by norm_num
  have hs : Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) ≤
      Real.sqrt (((2 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hcast hτ.le)
  have hdiv : 1 / Real.sqrt (((2 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) ≤
      1 / Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) :=
    one_div_le_one_div_of_le hspos hs
  have hcoef : 0 ≤ c * (N : ℝ) * Real.log (N : ℝ) ^ 13 :=
    mul_nonneg (mul_nonneg hc.le hNr.le) (pow_nonneg hℓ0 13)
  have hB : c * (N : ℝ) * Real.log (N : ℝ) ^ 13 *
        (1 / (N : ℝ) ^ (1 / 7 : ℝ) +
          1 / Real.sqrt (((2 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) ≤
      c * (N : ℝ) * Real.log (N : ℝ) ^ 13 *
        (1 / (N : ℝ) ^ (1 / 7 : ℝ) +
          1 / Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) :=
    mul_le_mul_of_nonneg_left (by linarith) hcoef
  have hbig' : c * (N : ℝ) * Real.log (N : ℝ) ^ 13 *
        (1 / (N : ℝ) ^ (1 / 7 : ℝ) +
          1 / Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) <
      ‖(∫ z in -(1 / (N : ℝ))..(1 / (N : ℝ)),
          primeFourier111 N ((1 : ℝ) / 2 + z) ^ 2 *
            Complex.exp (((2 * Real.pi * (((0 : ℤ)) : ℝ) * ((1 : ℝ) / 2 + z) : ℝ) : ℂ) *
              Complex.I))‖ := hbig
  linarith

/-- The leaf localArc_core_small_residual_modulus1622 itself gives False from the LEAF,
for any proofs of its two hypotheses. The leaf is used as imported, so the kernel checks
that the refuted body is the body of the leaf. -/
theorem core_small_residual_modulus_false_of_lower_sw1129 (hG : LeanLab.DERZ1997.GRH)
    (hM : MellinBound280) (hL : type_of% @unit_core_zero_lower1129) : False :=
  not_core_small_residual_modulus_body_of_lower_sw1129 hL
    (localArc_core_small_residual_modulus1622 hG hM)

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.prime_fourier_norm_le_sw1129
#print axioms LeanLab.Linnik1951.two_sum_sw1129
#print axioms LeanLab.Linnik1951.half_core_ge_sw1129
#print axioms LeanLab.Linnik1951.exceeds_abs_sw1129
#print axioms LeanLab.Linnik1951.two_le_tenth_sw1129
#print axioms LeanLab.Linnik1951.not_core_small_residual_modulus_body_of_lower_sw1129
#print axioms LeanLab.Linnik1951.core_small_residual_modulus_false_of_lower_sw1129
