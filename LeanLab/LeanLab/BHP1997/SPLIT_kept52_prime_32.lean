/-
Split of kept52_prime_32 into three leaves: the principal-character value on
primes, the character-free prime sum bound, and the small divisor-prime sum.
No existing statement is changed and no new definition is introduced.
-/
import LeanLab.BHP1997.SPLIT_leaf_divisor_prime_sum
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory
open Filter

/-- LEAF: Rewrite the principal character value at each prime in a finite set
of primes, separating the primes dividing the modulus from the remaining primes. -/
theorem leaf_principal_prime_sum {q : ℕ} (hq : 1 ≤ q) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (t : ℝ) :
    ∑ p ∈ S, (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t =
      ∑ p ∈ S.filter (fun p : ℕ => ¬ p ∣ q), (1 : ℂ) / (p : ℂ) ^ Thm4.half t := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases hdiv : p ∣ q
  · have hnonunit : ¬ IsUnit (p : ZMod q) :=
      fun hu => (ZMod.isUnit_prime_iff_not_dvd (hS p hp)).mp hu hdiv
    simp [hdiv, MulChar.map_nonunit _ hnonunit]
  · rw [ite_eq_left hdiv, MulChar.one_apply (ZMod.isUnit_prime_of_not_dvd (hS p hp) hdiv)]

/-- The primes in the window u < p <= v sit among the primes up to floor v. -/
lemma full_prime_window_subset_primesLE_t13681 {u v : ℝ} :
    (Finset.range (⌊v⌋₊ + 1)).filter
        (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v) ⊆
      Nat.primesLE ⌊v⌋₊ := by
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hp'.2.2.2, hp'.2.1⟩

/-- The window prime count is at most the prime counting function at floor v. -/
lemma full_prime_window_card_le_t13681 {u v : ℝ} :
    (((Finset.range (⌊v⌋₊ + 1)).filter
        (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v)).card : ℝ) ≤
      (Nat.primeCounting ⌊v⌋₊ : ℝ) := by
  have hcard := Finset.card_le_card (full_prime_window_subset_primesLE_t13681 (u := u) (v := v))
  rw [Nat.primesLE_card_eq_primeCounting] at hcard
  exact Nat.cast_le.mpr hcard

/-- Each summand has size at most P to the minus one half, so the window sum is
at most the window count times that size. -/
lemma full_prime_sum_norm_le_card_t13681 {P u v t : ℝ}
    (hP : 0 < P) (hPu : P ≤ u) :
    ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
          (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
        (1 : ℂ) / (p : ℂ) ^ Thm4.half t‖ ≤
      (((Finset.range (⌊v⌋₊ + 1)).filter
          (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v)).card : ℝ) *
        P ^ (-1 / 2 : ℝ) := by
  set S := (Finset.range (⌊v⌋₊ + 1)).filter
      (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v)
  have hu : 0 < u := hP.trans_le hPu
  calc
    ‖∑ p ∈ S, (1 : ℂ) / (p : ℂ) ^ Thm4.half t‖
        ≤ ∑ p ∈ S, ‖(1 : ℂ) / (p : ℂ) ^ Thm4.half t‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ S, P ^ (-1 / 2 : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpS := Finset.mem_filter.mp hp
      have hup : u ≤ (p : ℝ) := le_of_lt hpS.2.2.1
      exact (leaf_divisor_prime_norm_bound hpS.2.1 hu hup).trans
        (Real.rpow_le_rpow_of_nonpos hP (hPu.trans hup) (by norm_num))
    _ = (S.card : ℝ) * P ^ (-1 / 2 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]

/-- Chebyshev's explicit bound on the prime counting function at twice P. -/
lemma full_prime_chebyshev_count_t13681 {P v : ℝ} (hP : 1 < P) (hv : v ≤ 2 * P) :
    (Nat.primeCounting ⌊v⌋₊ : ℝ) ≤
      4 * Real.log 4 * P / Real.log (2 * P) + Real.sqrt (2 * P) := by
  have h2P : 1 < 2 * P := by linarith
  have hfloor : ⌊v⌋₊ ≤ ⌊2 * P⌋₊ := Nat.floor_mono hv
  have hmono : (Nat.primeCounting ⌊v⌋₊ : ℝ) ≤ (Nat.primeCounting ⌊2 * P⌋₊ : ℝ) :=
    Nat.cast_le.mpr (Nat.monotone_primeCounting hfloor)
  have hπ := Chebyshev.pi_le_log4_mul_div h2P
  have hlog : Real.log √(2 * P) = Real.log (2 * P) / 2 := by
    rw [Real.log_sqrt (by linarith : 0 ≤ 2 * P)]
  have hrew : Real.log 4 * (2 * P) / Real.log √(2 * P) =
      4 * Real.log 4 * P / Real.log (2 * P) := by
    rw [hlog]
    field_simp
    ring
  have hπ' : (Nat.primeCounting ⌊2 * P⌋₊ : ℝ) ≤
      Real.log 4 * (2 * P) / Real.log √(2 * P) + √(2 * P) := hπ
  rw [hrew] at hπ'
  exact hmono.trans hπ'

/-- LEAF: Bound the character-free prime sum over u < p <= v by the
square-root main term with the requested logarithmic saving. -/
theorem leaf_full_prime_sum {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : ℂ) / (p : ℂ) ^ Thm4.half t‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  intro A' hA'
  by_cases hA1 : A' ≤ 1
  · -- Chebyshev triangle bound, enough when A' is at most 1.
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hgrowth := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 64 by norm_num)).bound
      (show (0 : ℝ) < 1 by norm_num)
    obtain ⟨C1, hC1⟩ := eventually_atTop.mp hgrowth
    refine ⟨4 * Real.log 4 * 64 + 4, max C1 (Real.exp 64), ?_⟩
    intro x hx P u v hPlo hPhi hPu huv hv2 t htlo hthi
    have hxC1 : C1 ≤ x := (le_max_left C1 (Real.exp 64)).trans hx
    have hxexp : Real.exp 64 ≤ x := (le_max_right C1 (Real.exp 64)).trans hx
    have hx1 : 1 ≤ x := by
      have : (1 : ℝ) ≤ Real.exp 64 := Real.one_le_exp (by norm_num)
      exact this.trans hxexp
    have hxpos : 0 < x := zero_lt_one.trans_le hx1
    have hlogx : 64 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos 64) hxexp
      simpa [Real.log_exp] using this
    have hlogxpos : 0 < Real.log x := by linarith
    have hlogx1 : 1 ≤ Real.log x := by linarith
    have hPlow : x ^ (1 / 32 : ℝ) / 2 ≤ P := leaf_P_lower_bound hε hε8 hx1 hPlo
    have hx32 : 0 < x ^ (1 / 32 : ℝ) := Real.rpow_pos_of_pos hxpos _
    have hPpos : 0 < P := (div_pos hx32 two_pos).trans_le hPlow
    have hPgt1 : 1 < P := by
      have hpow : (Real.exp 2) ^ (32 : ℕ) ≤ x := by
        have h64 : Real.exp 64 = (Real.exp 2) ^ (32 : ℕ) := by
          rw [← Real.exp_nat_mul]; norm_num
        rwa [← h64]
      have hbase : Real.exp 2 ≤ x ^ (1 / 32 : ℝ) := by
        have := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 32)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (Real.exp_pos 2).le] at this
      have hexp2 : (2 : ℝ) < Real.exp 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ)
          linarith
        have : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      have : (2 : ℝ) < P := by
        have : (2 : ℝ) ≤ x ^ (1 / 32 : ℝ) / 2 := by linarith
        linarith
      linarith
    have h2P1 : 1 < 2 * P := by linarith
    have hcard := full_prime_window_card_le_t13681 (u := u) (v := v)
    have hcount := full_prime_chebyshev_count_t13681 hPgt1 hv2
    have hnorm := full_prime_sum_norm_le_card_t13681 (t := t) hPpos hPu
    have hbound :
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : ℂ) / (p : ℂ) ^ Thm4.half t‖ ≤
          (4 * Real.log 4 * P / Real.log (2 * P) + Real.sqrt (2 * P)) *
            P ^ (-1 / 2 : ℝ) := by
      refine hnorm.trans ?_
      refine mul_le_mul_of_nonneg_right (hcard.trans hcount) (Real.rpow_nonneg hPpos.le _)
    have hlogP : (1 / 64 : ℝ) * Real.log x ≤ Real.log (2 * P) := by
      have hPge : x ^ (1 / 32 : ℝ) / 2 ≤ P := hPlow
      have h2Pge : x ^ (1 / 32 : ℝ) ≤ 2 * P := by linarith
      have hlog2P : Real.log (x ^ (1 / 32 : ℝ)) ≤ Real.log (2 * P) :=
        Real.log_le_log (Real.rpow_pos_of_pos hxpos _) h2Pge
      have hlogpow : Real.log (x ^ (1 / 32 : ℝ)) = (1 / 32 : ℝ) * Real.log x :=
        Real.log_rpow hxpos _
      have hhalf : (1 / 64 : ℝ) * Real.log x ≤ (1 / 32 : ℝ) * Real.log x := by
        nlinarith
      rw [hlogpow] at hlog2P
      linarith
    have hlog2Ppos : 0 < Real.log (2 * P) := Real.log_pos h2P1
    have hinv : 1 / Real.log (2 * P) ≤ 64 / Real.log x := by
      have h := hlogP
      rw [div_le_div_iff₀ hlog2Ppos hlogxpos]
      nlinarith
    have hPsqrt : P * P ^ (-1 / 2 : ℝ) = P ^ (1 / 2 : ℝ) := by
      calc
        P * P ^ (-1 / 2 : ℝ) = P ^ (1 : ℝ) * P ^ (-1 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = P ^ (1 + -1 / 2 : ℝ) := by rw [← Real.rpow_add hPpos]
        _ = P ^ (1 / 2 : ℝ) := by norm_num
    have hsqrt : Real.sqrt (2 * P) * P ^ (-1 / 2 : ℝ) = Real.sqrt 2 := by
      have hP0 : 0 ≤ P := hPpos.le
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow,
        Real.sqrt_eq_rpow]
      rw [mul_assoc, ← Real.rpow_add hPpos]
      norm_num
    have hmain :
        (4 * Real.log 4 * P / Real.log (2 * P) + Real.sqrt (2 * P)) *
            P ^ (-1 / 2 : ℝ) =
          4 * Real.log 4 * (P * P ^ (-1 / 2 : ℝ)) / Real.log (2 * P) +
            Real.sqrt (2 * P) * P ^ (-1 / 2 : ℝ) := by
      field_simp
      ring
    have hterm1 :
        4 * Real.log 4 * P ^ (1 / 2 : ℝ) / Real.log (2 * P) ≤
          4 * Real.log 4 * 64 * P ^ (1 / 2 : ℝ) / Real.log x := by
      have hhalf : 0 ≤ P ^ (1 / 2 : ℝ) := Real.rpow_nonneg hPpos.le _
      have hmul : 0 ≤ 4 * Real.log 4 * P ^ (1 / 2 : ℝ) := by positivity
      calc
        4 * Real.log 4 * P ^ (1 / 2 : ℝ) / Real.log (2 * P)
            = (4 * Real.log 4 * P ^ (1 / 2 : ℝ)) * (1 / Real.log (2 * P)) := by ring
        _ ≤ (4 * Real.log 4 * P ^ (1 / 2 : ℝ)) * (64 / Real.log x) :=
          mul_le_mul_of_nonneg_left hinv hmul
        _ = 4 * Real.log 4 * 64 * P ^ (1 / 2 : ℝ) / Real.log x := by ring
    have hgrowthx := hC1 x hxC1
    simp only [Real.norm_eq_abs] at hgrowthx
    have hlog_le : Real.log x ≤ x ^ (1 / 64 : ℝ) := by
      have habs : |Real.log x| ≤ |x ^ (1 / 64 : ℝ)| := by
        simpa [one_mul] using hgrowthx
      rwa [abs_of_nonneg hlogxpos.le, abs_of_nonneg (Real.rpow_nonneg hxpos.le _)] at habs
    have hPhalf : x ^ (1 / 64 : ℝ) / Real.sqrt 2 ≤ P ^ (1 / 2 : ℝ) := by
      have hPge : x ^ (1 / 32 : ℝ) / 2 ≤ P := hPlow
      have hsqrtP : Real.sqrt (x ^ (1 / 32 : ℝ) / 2) ≤ Real.sqrt P :=
        Real.sqrt_le_sqrt hPge
      have hL : Real.sqrt (x ^ (1 / 32 : ℝ) / 2) =
          x ^ (1 / 64 : ℝ) / Real.sqrt 2 := by
        rw [Real.sqrt_div (Real.rpow_nonneg hxpos.le _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hxpos.le]
        norm_num
      rw [← Real.sqrt_eq_rpow, ← hL]
      exact hsqrtP
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      have : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      simpa using this
    have hterm2 : Real.sqrt 2 ≤ 2 * P ^ (1 / 2 : ℝ) / Real.log x := by
      have hden : 0 < Real.log x := hlogxpos
      rw [le_div_iff₀ hden]
      have h1 : Real.sqrt 2 * Real.log x ≤ Real.sqrt 2 * x ^ (1 / 64 : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg _)
      have h2 : Real.sqrt 2 * x ^ (1 / 64 : ℝ) ≤ 2 * P ^ (1 / 2 : ℝ) := by
        have : x ^ (1 / 64 : ℝ) ≤ Real.sqrt 2 * P ^ (1 / 2 : ℝ) := by
          have := hPhalf
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))] at this
          rwa [mul_comm] at this
        nlinarith [Real.sqrt_nonneg 2, hsqrt2]
      linarith
    have hpowA : Real.log x ^ (-1 : ℝ) ≤ Real.log x ^ (-A') :=
      Real.rpow_le_rpow_of_exponent_le hlogx1 (neg_le_neg hA1)
    have hloginv : Real.log x ^ (-1 : ℝ) = 1 / Real.log x := by
      rw [Real.rpow_neg hlogxpos.le, Real.rpow_one, one_div]
    have hKpos : 0 ≤ (4 * Real.log 4 * 64 + 4) := by positivity
    have hhalfnn : 0 ≤ P ^ (1 / 2 : ℝ) := Real.rpow_nonneg hPpos.le _
    calc
      ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
            (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
          (1 : ℂ) / (p : ℂ) ^ Thm4.half t‖
          ≤ (4 * Real.log 4 * P / Real.log (2 * P) + Real.sqrt (2 * P)) *
              P ^ (-1 / 2 : ℝ) := hbound
      _ = 4 * Real.log 4 * P ^ (1 / 2 : ℝ) / Real.log (2 * P) + Real.sqrt 2 := by
        rw [hmain, hPsqrt, hsqrt]
      _ ≤ 4 * Real.log 4 * 64 * P ^ (1 / 2 : ℝ) / Real.log x +
            2 * P ^ (1 / 2 : ℝ) / Real.log x := add_le_add hterm1 hterm2
      _ = (4 * Real.log 4 * 64 + 2) * P ^ (1 / 2 : ℝ) / Real.log x := by ring
      _ ≤ (4 * Real.log 4 * 64 + 4) * P ^ (1 / 2 : ℝ) / Real.log x := by
        refine div_le_div_of_nonneg_right ?_ hlogxpos.le
        nlinarith
      _ = (4 * Real.log 4 * 64 + 4) * P ^ (1 / 2 : ℝ) * Real.log x ^ (-1 : ℝ) := by
        rw [hloginv]; ring
      _ ≤ (4 * Real.log 4 * 64 + 4) * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
        refine mul_le_mul_of_nonneg_left hpowA ?_
        positivity
  · -- A' > 1 needs cancellation in the twisted prime sum.
    sorry

/-- LEAF: Bound the sum over primes in u < p <= v that divide the modulus
by the square-root main term with the requested logarithmic saving. -/
theorem leaf_divisor_prime_sum {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ ((Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v)).filter (fun p : ℕ => p ∣ q),
            (1 : ℂ) / (p : ℂ) ^ Thm4.half t‖ ≤
          C * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  exact leaf_divisor_prime_sum_split hε hε8

/-- The exact statement of kept52_prime_32, proved from the three leaves. -/
theorem kept52_prime_32_split {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  intro A' hA'
  obtain ⟨K0, C0, hfull⟩ := leaf_full_prime_sum hε hε8 A' hA'
  obtain ⟨Cdiv, hdiv⟩ := leaf_divisor_prime_sum hε hε8 A' hA'
  refine ⟨K0 + Cdiv, max C0 Cdiv, ?_⟩
  intro x hx q hq hqQ P u v hPlo hPhi hPu huv hv2 t htlo hthi
  have hxC0 : C0 ≤ x := le_trans (le_max_left C0 Cdiv) hx
  have hxCdiv : Cdiv ≤ x := le_trans (le_max_right C0 Cdiv) hx
  let S : Finset ℕ := (Finset.range (⌊v⌋₊ + 1)).filter
        (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v)
  let f : ℕ → ℂ := fun p => (1 : ℂ) / (p : ℂ) ^ Thm4.half t
  have hSprime : ∀ p ∈ S, p.Prime := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  have hid := leaf_principal_prime_sum hq S hSprime t
  have hid' : (∑ p ∈ S, (1 : DirichletCharacter ℂ q) (p : ZMod q) /
      (p : ℂ) ^ Thm4.half t) =
      ∑ p ∈ S.filter (fun p : ℕ => ¬ p ∣ q), f p := by
    simpa [f] using hid
  have hdecomp : (∑ p ∈ S.filter (fun p : ℕ => ¬ p ∣ q), f p) =
      (∑ p ∈ S, f p) - ∑ p ∈ S.filter (fun p : ℕ => p ∣ q), f p := by
    have hsum := Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => p ∣ q) f
    rw [← hsum]
    abel
  have hnorm_split :
      ‖∑ p ∈ S.filter (fun p : ℕ => ¬ p ∣ q), f p‖ ≤
        ‖∑ p ∈ S, f p‖ + ‖∑ p ∈ S.filter (fun p : ℕ => p ∣ q), f p‖ := by
    rw [hdecomp]
    exact norm_sub_le _ _
  have hb_full : ‖∑ p ∈ S, f p‖ ≤
      K0 * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
    simpa [S, f] using hfull x hxC0 P u v hPlo hPhi hPu huv hv2 t htlo hthi
  have hb_div :
      ‖∑ p ∈ S.filter (fun p : ℕ => p ∣ q), f p‖ ≤
        Cdiv * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
    simpa [S, f] using hdiv x hxCdiv q hq hqQ P u v hPlo hPhi hPu huv hv2 t htlo hthi
  change ‖∑ p ∈ S, (1 : DirichletCharacter ℂ q) (p : ZMod q) /
      (p : ℂ) ^ Thm4.half t‖ ≤
    (K0 + Cdiv) * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A')
  calc
    ‖∑ p ∈ S, (1 : DirichletCharacter ℂ q) (p : ZMod q) /
        (p : ℂ) ^ Thm4.half t‖
        = ‖∑ p ∈ S.filter (fun p : ℕ => ¬ p ∣ q), f p‖ := by rw [hid']
    _ ≤ ‖∑ p ∈ S, f p‖ + ‖∑ p ∈ S.filter (fun p : ℕ => p ∣ q), f p‖ := hnorm_split
    _ ≤ K0 * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') +
          Cdiv * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := add_le_add hb_full hb_div
    _ = (K0 + Cdiv) * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by ring

end LeanLab.BHP1997.DecompC165d
