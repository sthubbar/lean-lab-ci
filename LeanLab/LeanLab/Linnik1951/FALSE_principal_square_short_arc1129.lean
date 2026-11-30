/-
Fable reset burst 2026-11-29, session S12. FALSE under GRH: four off route leaves of the
520 split of P0093 page 160, display 5.5.
principal_square_short_arc520 of SPLIT_mixed_diagonal_bound520, and mixed_diagonal_bound520,
mixed_shifted_bound520 of SPLIT_mixed_bound520 and mixed_shifted_prime_part520 of
SPLIT_mixed_shifted_bound520, each has the form GRH implies a bound. At the modulus q equal
to 1 and the frequency n equal to N all four integrals are the centred arc integral
principalIntegral520 N 1 N. The proved principal_convolution520_w1121, P0093 pages 160 and
161 equations 6.1 to 6.3, puts that integral within C N ln^13 N over N^(1/14) of
e^(-1) times the exact convolution, and the convolution is at least N minus 3 over ln squared N.
The four bounds are at most C N ln^6 N over N^(1/14), which is smaller for large N.
So each leaf conclusion is refuted under GRH: each leaf, as stated, is equivalent to the
negation of GRH. The QUESTIONS of notes/burst-20261122, P1122-0030 to P1122-0032, are
settled in Lean. The same witness refutes principal_integral_amplitude491 of
SPLIT_principal_convolution491, whose extra hypothesis MellinBound280 is supplied under GRH
by the proved mellin_bound696. No definition, no sorry, no existing file edited.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.SPLIT_mixed_diagonal_bound520
import LeanLab.Linnik1951.SPLIT_mixed_shifted_bound520
import LeanLab.Linnik1951.Prep1121RouteWiring
import LeanLab.Linnik1951.SPLIT_principal_convolution491
import LeanLab.Linnik1951.MixedSupply696
import LeanLab.Linnik1951.SPLIT_principal_integral_amplitude491

namespace LeanLab.Linnik1951

open Finset MeasureTheory

/-- P0093 page 161 after equation 6.3. Each term of the exact convolution at n is at
least one over ln squared n, so the convolution is at least n minus 3 over ln squared n. -/
theorem logConvolution_lower1129 (N : ℕ) (hN : 4 ≤ N) :
    ((N : ℝ) - 3) / Real.log N ^ 2 ≤ logConvolution520 N := by
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hlN : 0 < Real.log N := Real.log_pos (by linarith)
  unfold logConvolution520
  have hcard : ((Icc 2 (N - 2)).card : ℝ) = (N : ℝ) - 3 := by
    rw [Nat.card_Icc]
    have : N - 2 + 1 - 2 = N - 3 := by omega
    rw [this, Nat.cast_sub (by omega)]
    norm_num
  have hterm : ∀ m ∈ Icc 2 (N - 2),
      1 / Real.log N ^ 2 ≤ 1 / (Real.log m * Real.log (N - m : ℕ)) := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm1
    have hdr : (2 : ℝ) ≤ ((N - m : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ N - m by omega)
    have hmN : (m : ℝ) ≤ N := by exact_mod_cast (show m ≤ N by omega)
    have hdN : ((N - m : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.sub_le N m)
    have h1 : 0 < Real.log m := Real.log_pos (by linarith)
    have h2 : 0 < Real.log (N - m : ℕ) := Real.log_pos (by linarith)
    have h1N : Real.log m ≤ Real.log N := Real.log_le_log (by linarith) hmN
    have h2N : Real.log (N - m : ℕ) ≤ Real.log N := Real.log_le_log (by linarith) hdN
    apply one_div_le_one_div_of_le (mul_pos h1 h2)
    calc Real.log m * Real.log (N - m : ℕ) ≤ Real.log N * Real.log N :=
          mul_le_mul h1N h2N h2.le hlN.le
      _ = Real.log N ^ 2 := by ring
  have hsum := Finset.card_nsmul_le_sum (Icc 2 (N - 2))
    (fun m => 1 / (Real.log m * Real.log (N - m : ℕ))) (1 / Real.log N ^ 2) hterm
  rw [nsmul_eq_mul, hcard] at hsum
  calc ((N : ℝ) - 3) / Real.log N ^ 2 = ((N : ℝ) - 3) * (1 / Real.log N ^ 2) := by ring
    _ ≤ _ := hsum

/-- The real arithmetic of the refutation. A lower bound of size N over ln squared N,
an upper bound of size N ln^13 N over s and the smallness of ln^15 N against s are
incompatible once N is at least 6. -/
theorem short_arc_contra1129 {N L s Lc I C C3 : ℝ} (hN : 6 ≤ N) (hL1 : 1 ≤ L)
    (hs1 : 1 ≤ s) (hC : 0 < C) (hC3 : 0 < C3)
    (hLc : (N - 3) / L ^ 2 ≤ Lc)
    (hup : I ≤ C * N * L ^ 13 * (1 / s))
    (hlow : Real.exp (-1) * Lc - C3 * N * L ^ 13 * (1 / s ^ 2 + 1 / s) ≤ I)
    (hsmall : (C + 2 * C3) * L ^ 15 ≤ 1 / (4 * Real.exp 1) * s) : False := by
  have hs0 : 0 < s := by linarith
  have hNp : 0 < N := by linarith
  have hL0 : 0 < L := by linarith
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hb : 1 / s ^ 2 ≤ 1 / s := one_div_le_one_div_of_le hs0 (by nlinarith)
  have step1 : Real.exp (-1) * Lc ≤ (C + 2 * C3) * N * L ^ 13 * (1 / s) := by
    calc Real.exp (-1) * Lc ≤ I + C3 * N * L ^ 13 * (1 / s ^ 2 + 1 / s) := by linarith
      _ ≤ C * N * L ^ 13 * (1 / s) + C3 * N * L ^ 13 * (1 / s + 1 / s) := by gcongr
      _ = (C + 2 * C3) * N * L ^ 13 * (1 / s) := by ring
  have step2 : N - 3 ≤ Lc * L ^ 2 := (div_le_iff₀ (pow_pos hL0 2)).mp hLc
  have step3 : Real.exp (-1) * (N - 3) ≤ (Real.exp 1)⁻¹ * (N / 4) := by
    calc Real.exp (-1) * (N - 3) ≤ Real.exp (-1) * (Lc * L ^ 2) :=
          mul_le_mul_of_nonneg_left step2 (Real.exp_pos _).le
      _ = (Real.exp (-1) * Lc) * L ^ 2 := by ring
      _ ≤ ((C + 2 * C3) * N * L ^ 13 * (1 / s)) * L ^ 2 :=
          mul_le_mul_of_nonneg_right step1 (by positivity)
      _ = ((C + 2 * C3) * L ^ 15) * (N * (1 / s)) := by ring
      _ ≤ (1 / (4 * Real.exp 1) * s) * (N * (1 / s)) :=
          mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = (Real.exp 1)⁻¹ * (N / 4) := by field_simp
  rw [Real.exp_neg] at step3
  have h4 := le_of_mul_le_mul_left step3 (inv_pos.mpr he)
  linarith

/-- Under GRH the centred arc integral at q equal to 1 and n equal to N is pinned near
e^(-1) times the convolution: for every C the bound C N ln^13 N over N^(1/14) fails
for some large N. This is the common core of the four refutations below. -/
theorem principal_arc_large1129 (hG : LeanLab.DERZ1997.GRH) (C : ℝ) (hC : 0 < C)
    (N1 : ℕ) : ∃ N : ℕ, N1 < N ∧ 1 ≤ Real.log N ∧
      C * (N : ℝ) * Real.log N ^ 13 * (1 / (N : ℝ) ^ (1 / 14 : ℝ)) <
        ‖principalIntegral520 N 1 N‖ := by
  obtain ⟨C3, hC3, N3, hconv⟩ := principal_convolution520_w1121 hG
  obtain ⟨N4, hsm⟩ := polylog_small_split111 15 (c := 1 / 14) (A := C + 2 * C3)
    (ε := 1 / (4 * Real.exp 1)) (by norm_num) (by positivity)
  obtain ⟨L0, hL0⟩ := exists_nat_gt (Real.exp 1)
  set N := max (max N1 N3) (max N4 (max L0 6)) + 1 with hNdef
  have hN1 : N1 < N := by omega
  have hN3 : N3 < N := by omega
  have hN4 : N4 < N := by omega
  have hNL : L0 < N := by omega
  have hN6 : 6 ≤ N := by omega
  have hNr : (6 : ℝ) ≤ N := by exact_mod_cast hN6
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hlog : 1 ≤ Real.log N := by
    have hh := Real.log_le_log (Real.exp_pos 1)
      (hL0.trans (by exact_mod_cast hNL : (L0 : ℝ) < N)).le
    rwa [Real.log_exp] at hh
  refine ⟨N, hN1, hlog, ?_⟩
  by_contra hcon
  push Not at hcon
  have hq1 : ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
    rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith) (by norm_num)
  have hc := hconv N hN3 1 le_rfl hq1 (N : ℤ) le_rfl
  simp only [Nat.cast_one, one_mul, Int.cast_natCast, Int.toNat_natCast] at hc
  have hexp : Real.exp (-(N : ℝ) / N) = Real.exp (-1) := by
    congr 1; rw [neg_div, div_self (by linarith)]
  rw [hexp] at hc
  set τ : ℝ := (N : ℝ) ^ (1 / 7 : ℝ) with hτ
  have hτ0 : 0 ≤ τ := Real.rpow_nonneg hN0 _
  have hsq : Real.sqrt τ = (N : ℝ) ^ (1 / 14 : ℝ) := by
    rw [hτ, Real.sqrt_eq_rpow, ← Real.rpow_mul hN0]; norm_num
  have hs1 : 1 ≤ Real.sqrt τ := by
    rw [hsq]; exact Real.one_le_rpow (by linarith) (by norm_num)
  have hτs : τ = Real.sqrt τ ^ 2 := (Real.sq_sqrt hτ0).symm
  have hLc := logConvolution_lower1129 N (by omega)
  have hLc0 : 0 ≤ logConvolution520 N :=
    le_trans (div_nonneg (by linarith) (by positivity)) hLc
  have hlow : Real.exp (-1) * logConvolution520 N -
      C3 * N * Real.log N ^ 13 * (1 / Real.sqrt τ ^ 2 + 1 / Real.sqrt τ) ≤
        ‖principalIntegral520 N 1 N‖ := by
    have hn := norm_sub_norm_le
      (((Real.exp (-1) * logConvolution520 N : ℝ) : ℂ)) (principalIntegral520 N 1 N)
    rw [norm_sub_rev] at hn
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hLc0)] at hn
    rw [← hτs]
    linarith
  have hup : ‖principalIntegral520 N 1 N‖ ≤
      C * N * Real.log N ^ 13 * (1 / Real.sqrt τ) := by rw [hsq]; exact hcon
  have hsmall : (C + 2 * C3) * Real.log N ^ 15 ≤ 1 / (4 * Real.exp 1) * Real.sqrt τ := by
    rw [hsq]; exact hsm N hN4
  exact short_arc_contra1129 hNr hlog hs1 hC hC3 hLc hup hlow hsmall

/-- At q equal to 1 the principal series is the full prime series. -/
theorem principalPrime_one1129 (N : ℕ) (z : ℝ) :
    principalPrime520 N 1 z = primeFourier111_up111 N z := by
  simp [principalPrime520]

/-- At q equal to 1 the only reduced residue is 0. -/
theorem coprime_range_one1129 :
    (range 1).filter (fun a => Nat.Coprime a 1) = {0} := by decide

/-- A bound C N ln^j N over N^(1/14) with j at most 13, or over N^(1/7), is at most
the bound of principal_arc_large1129 once ln N is at least 1. -/
theorem bound_le_core1129 {C N L x y : ℝ} {j : ℕ} (hC : 0 < C) (hN : 0 ≤ N) (hL : 1 ≤ L)
    (hj : j ≤ 13) (hx : 0 < x) (hxy : x ≤ y) :
    C * N * L ^ j / y ≤ C * N * L ^ 13 * (1 / x) := by
  rw [div_eq_mul_one_div]
  have hLj : L ^ j ≤ L ^ 13 := pow_le_pow_right₀ hL hj
  have hyx : 1 / y ≤ 1 / x := one_div_le_one_div_of_le hx hxy
  have hL0 : 0 ≤ L := by linarith
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hy1 : 0 ≤ 1 / y := by positivity
  gcongr

/-- FALSE under GRH. The negation of the conclusion of principal_square_short_arc520,
verbatim, at every C. Witness q equal to 1 and n equal to N for N large. -/
theorem not_principal_square_short_arc520 (hG : LeanLab.DERZ1997.GRH) :
    ¬ (∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → ∀ n : ℤ, n ≤ N →
      ‖principalIntegral520 N q n‖ ≤
        C * (N : ℝ) * Real.log N ^ 3 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) := by
  rintro ⟨C, hC, N0, h⟩
  obtain ⟨N, hN, hlog, hbig⟩ := principal_arc_large1129 hG C hC N0
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hle := h N hN 1 le_rfl
    (by rw [Nat.cast_one]; exact Real.one_le_rpow hNr (by norm_num)) N le_rfl
  rw [Nat.cast_one, one_mul] at hle
  have hcmp := bound_le_core1129 (N := (N : ℝ)) (L := Real.log N) (j := 3) hC (by linarith) hlog (by norm_num)
    (Real.rpow_pos_of_pos (by linarith) (1 / 14 : ℝ))
    (Real.rpow_le_rpow_of_exponent_le hNr (by norm_num : (1 / 14 : ℝ) ≤ 1 / 7))
  linarith

/-- At q equal to 1 the square root of q times N^(1/7) is N^(1/14). -/
theorem sqrt_one_tau1129 (N : ℕ) :
    Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) = (N : ℝ) ^ (1 / 14 : ℝ) := by
  rw [Nat.cast_one, one_mul, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

/-- FALSE under GRH. The negation of the conclusion of mixed_diagonal_bound520, verbatim.
At q equal to 1 the signed Ramanujan sum is 1 and the integral is principalIntegral520. -/
theorem not_mixed_diagonal_bound520 (hG : LeanLab.DERZ1997.GRH) :
    ¬ (∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → ∀ n : ℤ, n ≤ N →
      ‖signedRamanujan520 q n *
        ∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          principalPrime520 N q z ^ 2 *
            Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ ≤
        C * (N : ℝ) * Real.log N ^ 6 /
          Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) := by
  rintro ⟨C, hC, N0, h⟩
  obtain ⟨N, hN, hlog, hbig⟩ := principal_arc_large1129 hG C hC N0
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hle := h N hN 1 le_rfl
    (by rw [Nat.cast_one]; exact Real.one_le_rpow hNr (by norm_num)) N le_rfl
  have hR : signedRamanujan520 1 (N : ℤ) = 1 := by
    simp [signedRamanujan520]
  rw [hR, one_mul, sqrt_one_tau1129] at hle
  change ‖principalIntegral520 N 1 N‖ ≤ _ at hle
  have hcmp := bound_le_core1129 (N := (N : ℝ)) (L := Real.log N) (x := (N : ℝ) ^ (1 / 14 : ℝ))
    (y := (N : ℝ) ^ (1 / 14 : ℝ)) (j := 6) hC (by linarith) hlog (by norm_num)
    (Real.rpow_pos_of_pos (by linarith) (1 / 14 : ℝ)) le_rfl
  linarith

/-- At q equal to 1 the shifted sums of mixed_shifted_bound520 and
mixed_shifted_prime_part520 are principalIntegral520. -/
theorem shifted_one_eq1129 (N : ℕ) (n : ℤ) (F : ℝ → ℂ)
    (hF : ∀ z, F z = primeFourier111_up111 N z) :
    (∑ a ∈ (range 1).filter (fun a => Nat.Coprime a 1),
        ∫ z in -(1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..(1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          F z * primeFourier111_up111 N ((a : ℝ) / (1 : ℕ) + z) *
            Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / (1 : ℕ) + z) : ℝ) : ℂ) * Complex.I)) =
      principalIntegral520 N 1 n := by
  rw [coprime_range_one1129, Finset.sum_singleton]
  unfold principalIntegral520
  congr 1
  funext z
  rw [hF, principalPrime_one1129]
  simp only [Nat.cast_zero, zero_div, zero_add]
  ring

/-- FALSE under GRH. The negation of the conclusion of mixed_shifted_bound520, verbatim. -/
theorem not_mixed_shifted_bound520 (hG : LeanLab.DERZ1997.GRH) :
    ¬ (∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → ∀ n : ℤ, n ≤ N →
      ‖∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        ∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          principalPrime520 N q z * primeFourier111_up111 N ((a : ℝ) / q + z) *
            Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q + z) : ℝ) : ℂ) * Complex.I)‖ ≤
        C * (N : ℝ) * Real.log N ^ 6 /
          Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) := by
  rintro ⟨C, hC, N0, h⟩
  obtain ⟨N, hN, hlog, hbig⟩ := principal_arc_large1129 hG C hC N0
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hle := h N hN 1 le_rfl
    (by rw [Nat.cast_one]; exact Real.one_le_rpow hNr (by norm_num)) N le_rfl
  rw [shifted_one_eq1129 N N _ (principalPrime_one1129 N), sqrt_one_tau1129] at hle
  have hcmp := bound_le_core1129 (N := (N : ℝ)) (L := Real.log N) (x := (N : ℝ) ^ (1 / 14 : ℝ))
    (y := (N : ℝ) ^ (1 / 14 : ℝ)) (j := 6) hC (by linarith) hlog (by norm_num)
    (Real.rpow_pos_of_pos (by linarith) (1 / 14 : ℝ)) le_rfl
  linarith

/-- FALSE under GRH. The negation of the conclusion of mixed_shifted_prime_part520, verbatim. -/
theorem not_mixed_shifted_prime_part520 (hG : LeanLab.DERZ1997.GRH) :
    ¬ (∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → ∀ n : ℤ, n ≤ N →
      ‖∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        ∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          primeFourier111_up111 N z * primeFourier111_up111 N ((a : ℝ) / q + z) *
            Complex.exp (((2 * Real.pi * (n : ℝ) * ((a : ℝ) / q + z) : ℝ) : ℂ) * Complex.I)‖ ≤
        C * (N : ℝ) * Real.log N ^ 6 /
          Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) := by
  rintro ⟨C, hC, N0, h⟩
  obtain ⟨N, hN, hlog, hbig⟩ := principal_arc_large1129 hG C hC N0
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hle := h N hN 1 le_rfl
    (by rw [Nat.cast_one]; exact Real.one_le_rpow hNr (by norm_num)) N le_rfl
  rw [shifted_one_eq1129 N N _ (fun _ => rfl), sqrt_one_tau1129] at hle
  have hcmp := bound_le_core1129 (N := (N : ℝ)) (L := Real.log N) (x := (N : ℝ) ^ (1 / 14 : ℝ))
    (y := (N : ℝ) ^ (1 / 14 : ℝ)) (j := 6) hC (by linarith) hlog (by norm_num)
    (Real.rpow_pos_of_pos (by linarith) (1 / 14 : ℝ)) le_rfl
  linarith

/-- The leaf principal_square_short_arc520, as stated, refutes GRH. Its type is read with
type_of%, so the statement below confirms that the negated Prop above is the leaf
conclusion, and the proof never touches the open proof term of the leaf. -/
theorem principal_square_short_arc520_refutes_grh1129 :
    type_of% @principal_square_short_arc520 → ¬ LeanLab.DERZ1997.GRH :=
  fun h hG => not_principal_square_short_arc520 hG (h hG)

/-- The leaf mixed_diagonal_bound520, as stated, refutes GRH. -/
theorem mixed_diagonal_bound520_refutes_grh1129 :
    type_of% @mixed_diagonal_bound520 → ¬ LeanLab.DERZ1997.GRH :=
  fun h hG => not_mixed_diagonal_bound520 hG (h hG)

/-- The leaf mixed_shifted_bound520, as stated, refutes GRH. -/
theorem mixed_shifted_bound520_refutes_grh1129 :
    type_of% @mixed_shifted_bound520 → ¬ LeanLab.DERZ1997.GRH :=
  fun h hG => not_mixed_shifted_bound520 hG (h hG)

/-- The leaf mixed_shifted_prime_part520, as stated, refutes GRH. -/
theorem mixed_shifted_prime_part520_refutes_grh1129 :
    type_of% @mixed_shifted_prime_part520 → ¬ LeanLab.DERZ1997.GRH :=
  fun h hG => not_mixed_shifted_prime_part520 hG (h hG)

/-- The trivial character of modulus 1 takes the value 1 at every natural number. -/
theorem one_character_one1129 (n : ℕ) : (1 : DirichletCharacter ℂ 1) n = 1 :=
  MulChar.one_apply (isUnit_of_subsingleton _)

/-- At modulus 1 the principal character series is the full prime series, so the 491
principal integral is principalIntegral520 at q equal to 1. -/
theorem principalIntegral491_one1129 (N : ℕ) (n : ℤ) :
    principalIntegral491 N 1 n = principalIntegral520 N 1 n := by
  unfold principalIntegral491 principalIntegral520
  congr 1
  funext z
  rw [principalPrime_one1129]
  congr 2
  unfold characterPrime280 primeFourier111_up111
  congr 1
  funext p
  rw [one_character_one1129, one_mul]

/-- FALSE under GRH. The negation of the conclusion of principal_integral_amplitude491,
verbatim, under GRH and MellinBound280. Witness q equal to 1 and n equal to N. -/
theorem not_principal_integral_amplitude491 (hG : LeanLab.DERZ1997.GRH)
    (_hM : MellinBound280) :
    ¬ (∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → ∀ n : ℤ, n ≤ N →
        ‖principalIntegral491 N q n‖ ≤
          C * (N : ℝ) * Real.log N ^ 13 *
            (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) +
              1 / Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))) := by
  rintro ⟨C, hC, N0, h⟩
  obtain ⟨N, hN, hlog, hbig⟩ := principal_arc_large1129 hG (2 * C) (by positivity) N0
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hle := h N hN 1 le_rfl
    (by rw [Nat.cast_one]; exact Real.one_le_rpow hNr (by norm_num)) N le_rfl
  rw [sqrt_one_tau1129, Nat.cast_one, one_mul, principalIntegral491_one1129] at hle
  have h14 : 0 < (N : ℝ) ^ (1 / 14 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have h7 : 1 / (N : ℝ) ^ (1 / 7 : ℝ) ≤ 1 / (N : ℝ) ^ (1 / 14 : ℝ) :=
    one_div_le_one_div_of_le h14
      (Real.rpow_le_rpow_of_exponent_le hNr (by norm_num : (1 / 14 : ℝ) ≤ 1 / 7))
  have hL : 0 ≤ Real.log N := by linarith
  have hcmp : C * (N : ℝ) * Real.log N ^ 13 *
      (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / (N : ℝ) ^ (1 / 14 : ℝ)) ≤
      2 * C * (N : ℝ) * Real.log N ^ 13 * (1 / (N : ℝ) ^ (1 / 14 : ℝ)) := by
    calc _ ≤ C * (N : ℝ) * Real.log N ^ 13 * (2 * (1 / (N : ℝ) ^ (1 / 14 : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  linarith

/-- The leaf principal_integral_amplitude491, as stated, refutes GRH, since GRH gives
MellinBound280 by the proved mellin_bound696. -/
theorem principal_integral_amplitude491_refutes_grh1129 :
    type_of% @principal_integral_amplitude491 → ¬ LeanLab.DERZ1997.GRH :=
  fun h hG => not_principal_integral_amplitude491 hG (mellin_bound696 hG)
    (h hG (mellin_bound696 hG))

/-- For q at least 1 the two printed arc error sizes are each at most 1 over N^(1/14). -/
theorem arc_terms_le1129 (N q : ℕ) (hN : 1 ≤ N) (hq : 1 ≤ q) :
    1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) + 1 / Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) ≤
      2 * (1 / (N : ℝ) ^ (1 / 14 : ℝ)) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hN0 : (0 : ℝ) ≤ N := by linarith
  set τ : ℝ := (N : ℝ) ^ (1 / 7 : ℝ) with hτ
  have hτ1 : 1 ≤ τ := Real.one_le_rpow hNr (by norm_num)
  have hsq : Real.sqrt τ = (N : ℝ) ^ (1 / 14 : ℝ) := by
    rw [hτ, Real.sqrt_eq_rpow, ← Real.rpow_mul hN0]; norm_num
  have hs1 : 1 ≤ Real.sqrt τ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hτ1
  have hτs : τ = Real.sqrt τ ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hsτ : Real.sqrt τ ≤ τ := by nlinarith
  have hqτ : τ ≤ (q : ℝ) * τ := by nlinarith
  have h1 : 1 / ((q : ℝ) * τ) ≤ 1 / Real.sqrt τ :=
    one_div_le_one_div_of_le (by linarith) (hsτ.trans hqτ)
  have h2 : 1 / Real.sqrt ((q : ℝ) * τ) ≤ 1 / Real.sqrt τ :=
    one_div_le_one_div_of_le (by linarith) (Real.sqrt_le_sqrt hqτ)
  rw [← hsq]
  linarith

/-- The 491 principal integral is principalIntegral520 at every positive modulus,
by principal_character696, P0093 page 155 equation 2.3. -/
theorem principalIntegral491_eq1129 (N q : ℕ) [NeZero q] (hN : 1 ≤ N) (n : ℤ) :
    principalIntegral491 N q n = principalIntegral520 N q n := by
  unfold principalIntegral491 principalIntegral520
  congr 1
  funext z
  rw [principal_character696 N q hN z]

/-- The core of the refutations at a fixed modulus q: under GRH, for every C there is a
large N with q at most N^(1/20) at which the centred arc integral at frequency N exceeds
C N ln^13 N over N^(1/14). -/
theorem principal_arc_large_q1129 (hG : LeanLab.DERZ1997.GRH) (C : ℝ) (hC : 0 < C)
    (q : ℕ) (hq : 1 ≤ q) (N1 : ℕ) : ∃ N : ℕ, N1 < N ∧ 1 ≤ Real.log N ∧
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) ∧
      C * (N : ℝ) * Real.log N ^ 13 * (1 / (N : ℝ) ^ (1 / 14 : ℝ)) <
        ‖principalIntegral520 N q N‖ := by
  obtain ⟨C3, hC3, N3, hconv⟩ := principal_convolution520_w1121 hG
  obtain ⟨N4, hsm⟩ := polylog_small_split111 15 (c := 1 / 14) (A := C + 2 * (2 * C3))
    (ε := 1 / (4 * Real.exp 1)) (by norm_num) (by positivity)
  obtain ⟨L0, hL0⟩ := exists_nat_gt (Real.exp 1)
  set N := max (max N1 N3) (max N4 (max L0 (max 6 (q ^ 20)))) + 1 with hNdef
  have hN1 : N1 < N := by omega
  have hN3 : N3 < N := by omega
  have hN4 : N4 < N := by omega
  have hNL : L0 < N := by omega
  have hN6 : 6 ≤ N := by omega
  have hNq : q ^ 20 ≤ N := by omega
  have hNr : (6 : ℝ) ≤ N := by exact_mod_cast hN6
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hlog : 1 ≤ Real.log N := by
    have hh := Real.log_le_log (Real.exp_pos 1)
      (hL0.trans (by exact_mod_cast hNL : (L0 : ℝ) < N)).le
    rwa [Real.log_exp] at hh
  have hq20 : (q : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := by
    have hqr : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hpow : ((q : ℝ) ^ (20 : ℕ)) ^ (1 / 20 : ℝ) = q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hqr]; norm_num
    rw [← hpow]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hNq) (by norm_num)
  have hq10 : (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
    hq20.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  refine ⟨N, hN1, hlog, hq20, ?_⟩
  by_contra hcon
  push Not at hcon
  have hc := hconv N hN3 q hq hq10 (N : ℤ) le_rfl
  simp only [Int.cast_natCast, Int.toNat_natCast] at hc
  have hexp : Real.exp (-(N : ℝ) / N) = Real.exp (-1) := by
    congr 1; rw [neg_div, div_self (by linarith)]
  rw [hexp] at hc
  have harc := arc_terms_le1129 N q (by omega) hq
  set s : ℝ := (N : ℝ) ^ (1 / 14 : ℝ) with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow (by linarith) (by norm_num)
  have hLc := logConvolution_lower1129 N (by omega)
  have hLc0 : 0 ≤ logConvolution520 N :=
    le_trans (div_nonneg (by linarith) (by positivity)) hLc
  have hX : 0 ≤ C3 * N * Real.log N ^ 13 := by positivity
  have hlow : Real.exp (-1) * logConvolution520 N -
      (2 * C3) * N * Real.log N ^ 13 * (1 / s ^ 2 + 1 / s) ≤
        ‖principalIntegral520 N q N‖ := by
    have hn := norm_sub_norm_le
      (((Real.exp (-1) * logConvolution520 N : ℝ) : ℂ)) (principalIntegral520 N q N)
    rw [norm_sub_rev] at hn
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hLc0)] at hn
    have he1 : C3 * N * Real.log N ^ 13 *
        (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) + 1 / Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))
        ≤ C3 * N * Real.log N ^ 13 * (2 * (1 / s)) :=
      mul_le_mul_of_nonneg_left harc hX
    have he2 : C3 * N * Real.log N ^ 13 * (2 * (1 / s)) ≤
        (2 * C3) * N * Real.log N ^ 13 * (1 / s ^ 2 + 1 / s) := by
      have : 0 ≤ 1 / s ^ 2 := by positivity
      nlinarith
    linarith
  have hsmall : (C + 2 * (2 * C3)) * Real.log N ^ 15 ≤ 1 / (4 * Real.exp 1) * s :=
    hsm N hN4
  exact short_arc_contra1129 hNr hlog hs1 hC (by positivity) hLc hcon hlow hsmall

/-- FALSE under GRH. The negation of the conclusion of
principal_integral_intermediate_modulus_large_residual491, verbatim, under GRH and
MellinBound280. Witness q equal to 2 and n equal to N for N large. -/
theorem not_principal_integral_intermediate_modulus_large_residual491
    (hG : LeanLab.DERZ1997.GRH) (_hM : MellinBound280) :
    ¬ (∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
        2 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) → ∀ n : ℤ, 4 ≤ n → n ≤ N →
        ‖principalIntegral491 N q n‖ ≤
          C * (N : ℝ) * Real.log N ^ 13 *
            (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) +
              1 / Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))) := by
  rintro ⟨C, hC, N0, h⟩
  obtain ⟨N, hN, hlog, hq20, hbig⟩ :=
    principal_arc_large_q1129 hG (2 * C) (by positivity) 2 (by norm_num) (max N0 4)
  have hN0 : N0 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hN4 : 4 < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hq10 : ((2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
    hq20.trans (Real.rpow_le_rpow_of_exponent_le hNr (by norm_num))
  have hle := h N hN0 2 (by norm_num) hq10 le_rfl hq20 (N : ℤ) (by exact_mod_cast hN4.le) le_rfl
  rw [principalIntegral491_eq1129 N 2 (by omega)] at hle
  have harc := arc_terms_le1129 N 2 (by omega) (by norm_num)
  have hX : 0 ≤ C * (N : ℝ) * Real.log N ^ 13 := by positivity
  have hcmp := mul_le_mul_of_nonneg_left harc hX
  have : C * (N : ℝ) * Real.log N ^ 13 * (2 * (1 / (N : ℝ) ^ (1 / 14 : ℝ))) =
      2 * C * (N : ℝ) * Real.log N ^ 13 * (1 / (N : ℝ) ^ (1 / 14 : ℝ)) := by ring
  linarith

/-- The leaf principal_integral_intermediate_modulus_large_residual491, as stated,
refutes GRH, since GRH gives MellinBound280 by the proved mellin_bound696. -/
theorem principal_integral_intermediate_modulus_large_residual491_refutes_grh1129 :
    type_of% @principal_integral_intermediate_modulus_large_residual491 →
      ¬ LeanLab.DERZ1997.GRH :=
  fun h hG => not_principal_integral_intermediate_modulus_large_residual491 hG
    (mellin_bound696 hG) (h hG (mellin_bound696 hG))

/-- The core with the modulus inside: under GRH, for every C there is a large N, at least
2^20, at which every modulus q from 1 to N^(1/10) has the centred arc integral at frequency
N above C N ln^13 N over N^(1/14). -/
theorem principal_arc_large_all1129 (hG : LeanLab.DERZ1997.GRH) (C : ℝ) (hC : 0 < C)
    (N1 : ℕ) : ∃ N : ℕ, N1 < N ∧ 2 ^ 20 ≤ N ∧ 1 ≤ Real.log N ∧
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
        C * (N : ℝ) * Real.log N ^ 13 * (1 / (N : ℝ) ^ (1 / 14 : ℝ)) <
          ‖principalIntegral520 N q N‖ := by
  obtain ⟨C3, hC3, N3, hconv⟩ := principal_convolution520_w1121 hG
  obtain ⟨N4, hsm⟩ := polylog_small_split111 15 (c := 1 / 14) (A := C + 2 * (2 * C3))
    (ε := 1 / (4 * Real.exp 1)) (by norm_num) (by positivity)
  obtain ⟨L0, hL0⟩ := exists_nat_gt (Real.exp 1)
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = max (max N1 N3) (max N4 (max L0 (2 ^ 20))) + 1 :=
    ⟨_, rfl⟩
  have hN1 : N1 < N := by omega
  have hN3 : N3 < N := by omega
  have hN4 : N4 < N := by omega
  have hNL : L0 < N := by omega
  have hN20 : 2 ^ 20 ≤ N := by omega
  have hN6 : 6 ≤ N := by omega
  have hNr : (6 : ℝ) ≤ N := by exact_mod_cast hN6
  have hlog : 1 ≤ Real.log N := by
    have hh := Real.log_le_log (Real.exp_pos 1)
      (hL0.trans (by exact_mod_cast hNL : (L0 : ℝ) < N)).le
    rwa [Real.log_exp] at hh
  refine ⟨N, hN1, hN20, hlog, fun q hq hq10 => ?_⟩
  by_contra hcon
  push Not at hcon
  have hc := hconv N hN3 q hq hq10 (N : ℤ) le_rfl
  simp only [Int.cast_natCast, Int.toNat_natCast] at hc
  have hexp : Real.exp (-(N : ℝ) / N) = Real.exp (-1) := by
    congr 1; rw [neg_div, div_self (by linarith)]
  rw [hexp] at hc
  have harc := arc_terms_le1129 N q (by omega) hq
  set s : ℝ := (N : ℝ) ^ (1 / 14 : ℝ) with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow (by linarith) (by norm_num)
  have hLc := logConvolution_lower1129 N (by omega)
  have hLc0 : 0 ≤ logConvolution520 N :=
    le_trans (div_nonneg (by linarith) (by positivity)) hLc
  have hX : 0 ≤ C3 * N * Real.log N ^ 13 := by positivity
  have hlow : Real.exp (-1) * logConvolution520 N -
      (2 * C3) * N * Real.log N ^ 13 * (1 / s ^ 2 + 1 / s) ≤
        ‖principalIntegral520 N q N‖ := by
    have hn := norm_sub_norm_le
      (((Real.exp (-1) * logConvolution520 N : ℝ) : ℂ)) (principalIntegral520 N q N)
    rw [norm_sub_rev] at hn
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hLc0)] at hn
    have he1 : C3 * N * Real.log N ^ 13 *
        (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) + 1 / Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))
        ≤ C3 * N * Real.log N ^ 13 * (2 * (1 / s)) :=
      mul_le_mul_of_nonneg_left harc hX
    have he2 : C3 * N * Real.log N ^ 13 * (2 * (1 / s)) ≤
        (2 * C3) * N * Real.log N ^ 13 * (1 / s ^ 2 + 1 / s) := by
      have h0 : 0 ≤ 1 / s ^ 2 := by positivity
      calc C3 * N * Real.log N ^ 13 * (2 * (1 / s)) ≤
            C3 * N * Real.log N ^ 13 * (2 * (1 / s ^ 2 + 1 / s)) :=
          mul_le_mul_of_nonneg_left (by linarith) hX
        _ = (2 * C3) * N * Real.log N ^ 13 * (1 / s ^ 2 + 1 / s) := by ring
    linarith
  have hsmall : (C + 2 * (2 * C3)) * Real.log N ^ 15 ≤ 1 / (4 * Real.exp 1) * s :=
    hsm N hN4
  exact short_arc_contra1129 hNr hlog hs1 hC (by positivity) hLc hcon hlow hsmall

/-- FALSE under GRH. The negation of the conclusion of
principal_integral_large_modulus_large_residual491, verbatim, under GRH and MellinBound280.
Witness q equal to the ceiling of N^(1/20) and n equal to N for N large. -/
theorem not_principal_integral_large_modulus_large_residual491
    (hG : LeanLab.DERZ1997.GRH) (_hM : MellinBound280) :
    ¬ (∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) →
        2 ≤ q → (N : ℝ) ^ (1 / 20 : ℝ) ≤ (q : ℝ) → ∀ n : ℤ, 4 ≤ n → n ≤ N →
        ‖principalIntegral491 N q n‖ ≤
          C * (N : ℝ) * Real.log N ^ 13 *
            (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) +
              1 / Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))) := by
  rintro ⟨C, hC, N0, h⟩
  obtain ⟨N, hN, hN20, hlog, hbig⟩ :=
    principal_arc_large_all1129 hG (2 * C) (by positivity) N0
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : (0 : ℝ) ≤ N := by linarith
  set x : ℝ := (N : ℝ) ^ (1 / 20 : ℝ) with hx
  have hx2 : 2 ≤ x := by
    have hpow : (((2 : ℕ) : ℝ) ^ (20 : ℕ)) ^ (1 / 20 : ℝ) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hx, ← hpow]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN20) (by norm_num)
  have hxx : x ^ 2 = (N : ℝ) ^ (1 / 10 : ℝ) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hN0]; norm_num
  set q : ℕ := ⌈x⌉₊ with hqdef
  have hxq : x ≤ q := Nat.le_ceil x
  have hqx : (q : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hq2 : 2 ≤ q := by
    have : (2 : ℝ) ≤ q := hx2.trans hxq
    exact_mod_cast this
  have hq10 : (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by rw [← hxx]; nlinarith
  have hle := h N hN q (by omega) hq10 hq2 hxq (N : ℤ)
    (by have : 4 ≤ N := by omega
        exact_mod_cast this) le_rfl
  have : NeZero q := ⟨by omega⟩
  rw [principalIntegral491_eq1129 N q (by omega)] at hle
  have harc := arc_terms_le1129 N q (by omega) (by omega)
  have hX : 0 ≤ C * (N : ℝ) * Real.log N ^ 13 := by positivity
  have hcmp := mul_le_mul_of_nonneg_left harc hX
  have hbq := hbig q (by omega) hq10
  have : C * (N : ℝ) * Real.log N ^ 13 * (2 * (1 / (N : ℝ) ^ (1 / 14 : ℝ))) =
      2 * C * (N : ℝ) * Real.log N ^ 13 * (1 / (N : ℝ) ^ (1 / 14 : ℝ)) := by ring
  linarith

/-- The leaf principal_integral_large_modulus_large_residual491, as stated, refutes GRH,
since GRH gives MellinBound280 by the proved mellin_bound696. -/
theorem principal_integral_large_modulus_large_residual491_refutes_grh1129 :
    type_of% @principal_integral_large_modulus_large_residual491 →
      ¬ LeanLab.DERZ1997.GRH :=
  fun h hG => not_principal_integral_large_modulus_large_residual491 hG
    (mellin_bound696 hG) (h hG (mellin_bound696 hG))

/-- FALSE under GRH. The negation of the conclusion of
principal_integral_unit_modulus_large_residual491, verbatim, under GRH and MellinBound280.
Witness q equal to 1 and n equal to N for N large. -/
theorem not_principal_integral_unit_modulus_large_residual491
    (hG : LeanLab.DERZ1997.GRH) (_hM : MellinBound280) :
    ¬ (∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, q = 1 → ∀ n : ℤ, 4 ≤ n → n ≤ N →
        ‖principalIntegral491 N q n‖ ≤
          C * (N : ℝ) * Real.log N ^ 13 *
            (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) +
              1 / Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))) := by
  rintro ⟨C, hC, N0, h⟩
  obtain ⟨N, hN, hlog, hbig⟩ := principal_arc_large1129 hG (2 * C) (by positivity) (max N0 4)
  have hN0 : N0 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hN4 : 4 < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hle := h N hN0 1 rfl (N : ℤ) (by exact_mod_cast hN4.le) le_rfl
  rw [principalIntegral491_one1129] at hle
  have harc := arc_terms_le1129 N 1 (by omega) le_rfl
  have hX : 0 ≤ C * (N : ℝ) * Real.log N ^ 13 := by positivity
  have hcmp := mul_le_mul_of_nonneg_left harc hX
  have : C * (N : ℝ) * Real.log N ^ 13 * (2 * (1 / (N : ℝ) ^ (1 / 14 : ℝ))) =
      2 * C * (N : ℝ) * Real.log N ^ 13 * (1 / (N : ℝ) ^ (1 / 14 : ℝ)) := by ring
  linarith

/-- The leaf principal_integral_unit_modulus_large_residual491, as stated, refutes GRH,
since GRH gives MellinBound280 by the proved mellin_bound696. -/
theorem principal_integral_unit_modulus_large_residual491_refutes_grh1129 :
    type_of% @principal_integral_unit_modulus_large_residual491 →
      ¬ LeanLab.DERZ1997.GRH :=
  fun h hG => not_principal_integral_unit_modulus_large_residual491 hG
    (mellin_bound696 hG) (h hG (mellin_bound696 hG))

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.not_principal_square_short_arc520
#print axioms LeanLab.Linnik1951.not_mixed_diagonal_bound520
#print axioms LeanLab.Linnik1951.not_mixed_shifted_bound520
#print axioms LeanLab.Linnik1951.not_mixed_shifted_prime_part520
#print axioms LeanLab.Linnik1951.principal_square_short_arc520_refutes_grh1129
#print axioms LeanLab.Linnik1951.mixed_diagonal_bound520_refutes_grh1129
#print axioms LeanLab.Linnik1951.mixed_shifted_bound520_refutes_grh1129
#print axioms LeanLab.Linnik1951.mixed_shifted_prime_part520_refutes_grh1129
#print axioms LeanLab.Linnik1951.not_principal_integral_amplitude491
#print axioms LeanLab.Linnik1951.principal_integral_amplitude491_refutes_grh1129
#print axioms LeanLab.Linnik1951.not_principal_integral_intermediate_modulus_large_residual491
#print axioms LeanLab.Linnik1951.principal_integral_intermediate_modulus_large_residual491_refutes_grh1129
#print axioms LeanLab.Linnik1951.not_principal_integral_large_modulus_large_residual491
#print axioms LeanLab.Linnik1951.principal_integral_large_modulus_large_residual491_refutes_grh1129
#print axioms LeanLab.Linnik1951.not_principal_integral_unit_modulus_large_residual491
#print axioms LeanLab.Linnik1951.principal_integral_unit_modulus_large_residual491_refutes_grh1129
