import LeanLab.Teravainen2016.SPLIT_leaf_P06_linear_major_prefix

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

/-- LEAF. Pointwise mass estimate: each aggregate linear major-arc point norm is bounded
by a divisor-count term plus a reciprocal-totient model term. -/
theorem leaf_P06_linear_major_quadratic_mass_pointwise_p06q9w4
    (K b : ℤ) (hK : 0 < K) (hb : 0 ≤ b)
    (X n : ℕ) (hn : X ≤ n) (hlog : 10 ≤ Real.log X) (ρ : ℝ)
    (g : ℕ → ℂ)
    (hgb : ∀ ℓ : ℕ, ‖g ℓ‖ ≤ ((Nat.divisors ℓ).card : ℝ) ^ 5 * Real.log ℓ ^ 2) :
    let u := (K * (n : ℤ) + b).toNat
    let v := (K * (n : ℤ) + b - 1).toNat
    (∑ d ∈ linArcModuli K X ρ, ‖linArcPoint K b X g d n‖) ≤
      (u.divisors.card : ℝ) * (v.divisors.card : ℝ) ^ 6 * Real.log X ^ 2 +
      (K : ℝ) * (∑ ℓ ∈ Icc 1 X, ‖g ℓ‖ / (ℓ : ℝ)) *
        ∑ d ∈ linArcModuli K X ρ, 1 / (d.totient : ℝ) := by
  sorry

/-- LEAF. Divisor-moment estimate: the fourteenth divisor moment of the two shifted
linear forms summed over a window of length X is bounded by a constant times
X times a power of log X. -/
theorem leaf_P06_linear_major_quadratic_mass_divisor_moment_p06q9w4 (B : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∃ M : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ K b : ℤ, 0 < K → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ B →
      ∀ s : ℤ, 0 ≤ s → s ≤ 1 →
        ∑ j ∈ range X,
          ((((K * (↑(X + j) : ℤ) + b - s).toNat).divisors.card : ℝ) ^ 14) ≤
          E * X * Real.log X ^ M := by
  sorry

/-- LEAF. Modulus product estimate: the product of the coefficient weight sum and the
reciprocal-totient sum over the linear major-arc moduli is bounded by a constant times
a power of log X. -/
theorem leaf_P06_linear_major_quadratic_mass_modulus_bound_p06q9w4 (B : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∃ M : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ K b : ℤ, 0 < K → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ B →
      ∀ ρ : ℝ, ρ ≤ 1 → ∀ g : ℕ → ℂ,
      (∀ ℓ : ℕ, ‖g ℓ‖ ≤ ((Nat.divisors ℓ).card : ℝ) ^ 5 * Real.log ℓ ^ 2) →
        (K : ℝ) * (∑ ℓ ∈ Icc 1 X, ‖g ℓ‖ / (ℓ : ℝ)) *
          ∑ d ∈ linArcModuli K X ρ, 1 / (d.totient : ℝ) ≤ E * Real.log X ^ M := by
  sorry

/-- ASSEMBLY. Combine the pointwise mass bound, the divisor-moment estimate and the
modulus product estimate to obtain the quadratic mass bound. -/
theorem leaf_P06_linear_major_quadratic_mass_split (B : ℕ) :
    ∃ M : ℕ, ∃ E : ℝ, 0 ≤ E ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ K b : ℤ, 0 < K → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ B →
      ∀ ρ : ℝ, ρ ≤ 1 → ∀ g : ℕ → ℂ,
      (∀ ℓ : ℕ, ‖g ℓ‖ ≤ ((Nat.divisors ℓ).card : ℝ) ^ 5 * Real.log ℓ ^ 2) →
      ∑ j ∈ range X, (∑ d ∈ linArcModuli K X ρ, ‖linArcPoint K b X g d (X + j)‖) ^ 2 ≤
        E * X * Real.log X ^ M := by
  obtain ⟨E1, hE1, M1, X1, h1⟩ := leaf_P06_linear_major_quadratic_mass_divisor_moment_p06q9w4 B
  obtain ⟨E2, hE2, M2, X2, h2⟩ := leaf_P06_linear_major_quadratic_mass_modulus_bound_p06q9w4 B
  refine ⟨max (M1 + 4) (2 * M2), 4 * E1 + 2 * E2 ^ 2,
    add_nonneg (mul_nonneg (by norm_num) hE1) (mul_nonneg (by norm_num) (sq_nonneg E2)),
    max (max X1 X2) (Nat.ceil (Real.exp 10)), ?_⟩
  intro X hX K b hK hb hbK hKlog ρ hρ g hgb
  have hX12 : max X1 X2 ≤ X := (le_max_left _ _).trans hX
  have hX1 : X1 ≤ X := (le_max_left _ _).trans hX12
  have hX2 : X2 ≤ X := (le_max_right _ _).trans hX12
  have hXexp : Real.exp 10 ≤ (X : ℝ) :=
    (Nat.le_ceil (Real.exp 10)).trans
      (by exact_mod_cast (le_max_right (max X1 X2) (Nat.ceil (Real.exp 10))).trans hX)
  have hlog10 : 10 ≤ Real.log X := by
    rw [← Real.log_exp 10]
    exact Real.log_le_log (Real.exp_pos _) hXexp
  have hlog : 1 ≤ Real.log X := by linarith
  let L := Real.log X
  have hL0 : 0 ≤ L := by simpa only [L] using (le_trans (by norm_num) hlog)
  let f (s : ℤ) (j : ℕ) : ℕ := (K * (↑(X + j) : ℤ) + b - s).toNat
  let S := linArcModuli K X ρ
  let G := ∑ ℓ ∈ Icc 1 X, ‖g ℓ‖ / (ℓ : ℝ)
  let R := ∑ d ∈ S, (1 : ℝ) / (d.totient : ℝ)
  have hmod : (K : ℝ) * G * R ≤ E2 * L ^ M2 := by
    simpa only [G, R, S, L] using h2 X hX2 K b hK hb hbK hKlog ρ hρ g hgb
  have hmom0 : ∑ j ∈ range X, ((f 0 j).divisors.card : ℝ) ^ 14 ≤ E1 * X * L ^ M1 := by
    have h := h1 X hX1 K b hK hb hbK hKlog 0 (by norm_num) (by norm_num)
    simpa only [f, L] using h
  have hmom1 : ∑ j ∈ range X, ((f 1 j).divisors.card : ℝ) ^ 14 ≤ E1 * X * L ^ M1 := by
    have h := h1 X hX1 K b hK hb hbK hKlog 1 (by norm_num) (by norm_num)
    simpa only [f, L] using h
  let A (j : ℕ) := (∑ d ∈ S, ‖linArcPoint K b X g d (X + j)‖)
  have hAj (j : ℕ) :
      A j ^ 2 ≤ 2 * ((((f 0 j).divisors.card : ℝ) ^ 14 +
        ((f 1 j).divisors.card : ℝ) ^ 14) * L ^ 4) + 2 * (E2 * L ^ M2) ^ 2 := by
    let a : ℝ := ((f 0 j).divisors.card : ℝ)
    let b' : ℝ := ((f 1 j).divisors.card : ℝ)
    have ha : 0 ≤ a := Nat.cast_nonneg _
    have hb' : 0 ≤ b' := Nat.cast_nonneg _
    have hpt := leaf_P06_linear_major_quadratic_mass_pointwise_p06q9w4 K b hK hb X (X + j)
      (Nat.le_add_right X j) hlog10 ρ g hgb
    have hA : A j ≤ a * b' ^ 6 * L ^ 2 + E2 * L ^ M2 := by
      have hpt2 : A j ≤ a * b' ^ 6 * L ^ 2 + (K : ℝ) * G * R := by
        dsimp only [A, a, b', f, L, G, R, S] at hpt ⊢
        simpa only [sub_zero] using hpt
      exact hpt2.trans (by linarith only [hmod])
    have hAB : (a * b' ^ 6) ^ 2 ≤ a ^ 14 + b' ^ 14 := by
      rcases le_total a b' with h | h
      · have h' := mul_le_mul_of_nonneg_right h (pow_nonneg hb' 6)
        refine (pow_le_pow_left₀ (by positivity) h' 2).trans ?_
        rw [show (b' * b' ^ 6) ^ 2 = b' ^ 14 by ring]
        exact le_add_of_nonneg_left (pow_nonneg ha _)
      · have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb' h 6) ha
        refine (pow_le_pow_left₀ (by positivity) h' 2).trans ?_
        rw [show (a * a ^ 6) ^ 2 = a ^ 14 by ring]
        exact le_add_of_nonneg_right (pow_nonneg hb' _)
    have hAn : 0 ≤ A j := sum_nonneg fun _ _ => norm_nonneg _
    calc
      A j ^ 2 ≤ (a * b' ^ 6 * L ^ 2 + E2 * L ^ M2) ^ 2 := pow_le_pow_left₀ hAn hA 2
      _ ≤ 2 * (a * b' ^ 6) ^ 2 * L ^ 4 + 2 * (E2 * L ^ M2) ^ 2 := by
        nlinarith only [sq_nonneg ((a * b' ^ 6) * L ^ 2 - E2 * L ^ M2)]
      _ ≤ 2 * (a ^ 14 + b' ^ 14) * L ^ 4 + 2 * (E2 * L ^ M2) ^ 2 := by
        have hb : 2 * (a * b' ^ 6) ^ 2 * L ^ 4 ≤ 2 * (a ^ 14 + b' ^ 14) * L ^ 4 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hAB (by norm_num : (0 : ℝ) ≤ 2))
            (pow_nonneg hL0 4)
        linarith only [hb]
      _ = 2 * (((a ^ 14 + b' ^ 14) * L ^ 4)) + 2 * (E2 * L ^ M2) ^ 2 := by ring
      _ = 2 * ((((f 0 j).divisors.card : ℝ) ^ 14 +
        ((f 1 j).divisors.card : ℝ) ^ 14) * L ^ 4) + 2 * (E2 * L ^ M2) ^ 2 := by
        dsimp only [a, b']
  change ∑ j ∈ range X, A j ^ 2 ≤
    (4 * E1 + 2 * E2 ^ 2) * X * L ^ max (M1 + 4) (2 * M2)
  calc
    ∑ j ∈ range X, A j ^ 2
      ≤ ∑ j ∈ range X, (2 * ((((f 0 j).divisors.card : ℝ) ^ 14 +
          ((f 1 j).divisors.card : ℝ) ^ 14) * L ^ 4) + 2 * (E2 * L ^ M2) ^ 2) :=
        sum_le_sum fun j _ => hAj j
    _ = 2 * ((∑ j ∈ range X, ((f 0 j).divisors.card : ℝ) ^ 14) +
          ∑ j ∈ range X, ((f 1 j).divisors.card : ℝ) ^ 14) * L ^ 4 +
          (X : ℝ) * (2 * (E2 * L ^ M2) ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, ← sum_mul, sum_add_distrib, ← mul_sum]
        rw [sum_const, card_range, nsmul_eq_mul]
        ring
    _ ≤ (4 * E1 + 2 * E2 ^ 2) * X * L ^ max (M1 + 4) (2 * M2) := by
        have hL1 : 1 ≤ L := by simpa only [L] using hlog
        have hXnn : (0 : ℝ) ≤ X := Nat.cast_nonneg X
        have hpow1 : L ^ (M1 + 4) ≤ L ^ max (M1 + 4) (2 * M2) :=
          pow_le_pow_right₀ hL1 (le_max_left _ _)
        have hpow2 : L ^ (2 * M2) ≤ L ^ max (M1 + 4) (2 * M2) :=
          pow_le_pow_right₀ hL1 (le_max_right _ _)
        have h1' : 4 * E1 * X * L ^ (M1 + 4) ≤
            4 * E1 * X * L ^ max (M1 + 4) (2 * M2) := by
          gcongr
        have h2' : X * (2 * E2 ^ 2 * L ^ (2 * M2)) ≤
            (2 * E2 ^ 2) * X * L ^ max (M1 + 4) (2 * M2) := by
          have hcomm : X * (2 * E2 ^ 2 * L ^ (2 * M2)) =
              (2 * E2 ^ 2) * X * L ^ (2 * M2) := by ring
          rw [hcomm]
          exact mul_le_mul_of_nonneg_left hpow2
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg E2)) hXnn)
        have hstep : 2 * ((∑ j ∈ range X, ((f 0 j).divisors.card : ℝ) ^ 14) +
            ∑ j ∈ range X, ((f 1 j).divisors.card : ℝ) ^ 14) * L ^ 4 ≤
            4 * E1 * X * L ^ (M1 + 4) := by
          calc
            2 * ((∑ j ∈ range X, ((f 0 j).divisors.card : ℝ) ^ 14) +
                ∑ j ∈ range X, ((f 1 j).divisors.card : ℝ) ^ 14) * L ^ 4
              ≤ 2 * ((E1 * X * L ^ M1) + (E1 * X * L ^ M1)) * L ^ 4 := by gcongr
            _ = 4 * E1 * X * L ^ (M1 + 4) := by rw [pow_add]; ring
        have hsquare : (X : ℝ) * (2 * (E2 * L ^ M2) ^ 2) =
            X * (2 * E2 ^ 2 * L ^ (2 * M2)) := by
          rw [mul_pow, ← pow_mul, Nat.mul_comm M2 2]
          ring
        rw [hsquare]
        have hrhs : (4 * E1 + 2 * E2 ^ 2) * X * L ^ max (M1 + 4) (2 * M2) =
            4 * E1 * X * L ^ max (M1 + 4) (2 * M2) +
              (2 * E2 ^ 2) * X * L ^ max (M1 + 4) (2 * M2) := by ring
        rw [hrhs]
        exact add_le_add (hstep.trans h1') h2'

end P06
end LeanLab.Teravainen2016
