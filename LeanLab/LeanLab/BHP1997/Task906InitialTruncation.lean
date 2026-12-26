/-
P0069 pages 26 and 32. The truncation in the proof of Lemma 12 does not agree
eventually with the exact first term of display 4.24 at its power cutoff.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Rough308

namespace LeanLab.BHP1997.Task906InitialTruncation

open Classical Task308
open scoped BigOperators

/-- P0069 page 26 and page 32 display 4.24.
At arbitrarily large prime ninth powers, truncation at the Lemma 12 level
gives one while the exact first term gives zero. The index is the scale
itself, where the taper is one. -/
theorem exists_initial_truncation_disagreement (ε X : ℝ) (hε : 0 < ε)
    (hε10 : ε ≤ 1 / 10) :
    ∃ x : ℝ, ∃ k : ℕ, X ≤ x ∧ (k : ℝ) = x ∧
      (∀ P : ℕ,
        (∑ d ∈ k.divisors.filter (fun d : ℕ => d ∣ P ∧ (d : ℝ) ≤ x ^ (ε / 12)),
          (ArithmeticFunction.moebius d : ℝ)) = 1) ∧
      roughIndicator k ⌈x ^ (11 / 90 : ℝ)⌉₊ = 0 := by
  obtain ⟨p, hpX, hp⟩ := Nat.exists_infinite_primes ⌈X⌉₊
  let x : ℝ := (p : ℝ) ^ (9 : ℕ)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hx1 : (1 : ℝ) ≤ x := one_le_pow₀ hp1.le
  have hpx : (p : ℝ) ≤ x := le_self_pow₀ hp1.le (by decide)
  have hpower (u : ℝ) : x ^ u = (p : ℝ) ^ ((9 : ℝ) * u) := by
    calc
      x ^ u = ((p : ℝ) ^ ((9 : ℕ) : ℝ)) ^ u := by rw [Real.rpow_natCast]
      _ = (p : ℝ) ^ (((9 : ℕ) : ℝ) * u) := (Real.rpow_mul (Nat.cast_nonneg p) _ _).symm
      _ = _ := by norm_num
  have hgamma : x ^ (ε / 12) < (p : ℝ) := by
    rw [hpower]
    calc
      _ < (p : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
      _ = _ := Real.rpow_one _
  have hcut : (p : ℝ) < x ^ (11 / 90 : ℝ) := by
    rw [hpower]
    calc
      _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < _ := Real.rpow_lt_rpow_of_exponent_lt hp1 (by norm_num)
  refine ⟨x, p ^ 9, (Nat.le_ceil X).trans ((Nat.cast_le.mpr hpX).trans hpx), by simp [x], ?_, ?_⟩
  · intro P
    have hfilter : (p ^ (9 : ℕ)).divisors.filter
        (fun d : ℕ => d ∣ P ∧
          (d : ℝ) ≤ x ^ (ε / 12)) = {1} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hd, _, hsize⟩
        obtain ⟨j, _, rfl⟩ := (Nat.mem_divisors_prime_pow hp 9).mp hd
        by_cases hj : j = 0
        · simp [hj]
        · exfalso
          have hpd : (p : ℝ) ≤ ((p ^ j : ℕ) : ℝ) := by
            rw [Nat.cast_pow]
            exact le_self_pow₀ hp1.le hj
          exact (hgamma.not_ge (hpd.trans hsize))
      · rintro rfl
        exact ⟨Nat.one_mem_divisors.mpr (pow_ne_zero _ hp.ne_zero), one_dvd _,
          by simpa using Real.one_le_rpow hx1 (by positivity : 0 ≤ ε / 12)⟩
    simp [hfilter]
  · have hbad : roughIndicator (p ^ 9) ⌈x ^ (11 / 90 : ℝ)⌉₊ ≠ 1 := by
      intro h
      exact (rough_indicator_support _ _).mp h p hp (Nat.lt_ceil.mpr hcut)
        (dvd_pow_self p (by decide))
    unfold roughIndicator at *
    split_ifs at hbad ⊢ <;> simp_all

open Filter

/-- P0069 pages 25 and 32. For each fixed positive power cutoff, the
additional basic Section 4 sieve is redundant once the scale is large. -/
theorem eventually_mul_rough_at_basic_cutoff (α : ℝ) (hα : 0 < α) :
    ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
      roughIndicator k ⌈x ^ α⌉₊ *
        roughIndicator k ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ =
      roughIndicator k ⌈x ^ α⌉₊ := by
  have ht : Tendsto (fun x : ℝ => Real.log x ^ (1 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually_ge_atTop α⁻¹, eventually_gt_atTop (1 : ℝ)] with x hx hx1 k
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hsize := (inv_le_iff_one_le_mul₀ hα).mp hx
  have hcut : ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ ⌈x ^ α⌉₊ := by
    apply Nat.ceil_mono
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hx1)]
    apply Real.exp_le_exp.mpr
    calc
      Real.log x ^ (9 / 10 : ℝ) = Real.log x ^ (9 / 10 : ℝ) * 1 := (mul_one _).symm
      _ ≤ Real.log x ^ (9 / 10 : ℝ) * (Real.log x ^ (1 / 10 : ℝ) * α) :=
        mul_le_mul_of_nonneg_left hsize (Real.rpow_nonneg hlog.le _)
      _ = Real.log x * α := by
        rw [← mul_assoc, ← Real.rpow_add hlog, show (9 / 10 : ℝ) + 1 / 10 = 1 by norm_num,
          Real.rpow_one]
  by_cases hk : k = 1 ∨ ⌈x ^ α⌉₊ ≤ k.minFac
  · have hw : k = 1 ∨ ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ k.minFac :=
      Or.imp_right (fun h => hcut.trans h) hk
    unfold roughIndicator
    rw [if_pos hk, if_pos hw, mul_one]
  · unfold roughIndicator
    rw [if_neg hk, zero_mul]

/-- P0069 page 32 display 4.24. The initial rough term on the dyadic
window has at most eight prime factors counted with multiplicity. -/
theorem initial_rough_prime_factors_length_le_eight {x : ℝ} {k : ℕ}
    (hx : (2 : ℝ) ^ (10 : ℕ) < x) (hk : k ≠ 0) (hkx : (k : ℝ) ≤ 2 * x)
    (hrough : roughIndicator k ⌈x ^ (11 / 90 : ℝ)⌉₊ = 1) :
    k.primeFactorsList.length ≤ 8 := by
  let z := ⌈x ^ (11 / 90 : ℝ)⌉₊
  have hx₁ : 1 < x := (by norm_num : (1 : ℝ) < 2 ^ (10 : ℕ)).trans hx
  have hx₀ : 0 < x := zero_lt_one.trans hx₁
  have hbase : (1 : ℝ) ≤ x ^ (11 / 90 : ℝ) :=
    Real.one_le_rpow hx₁.le (by norm_num)
  have hz₁ : 1 ≤ z := by
    exact_mod_cast hbase.trans (Nat.le_ceil _)
  have hp (p : ℕ) (hp : p ∈ k.primeFactorsList) : z ≤ p :=
    le_of_not_gt fun h =>
      (rough_indicator_support k z).mp hrough p (Nat.prime_of_mem_primeFactorsList hp) h
        (Nat.dvd_of_mem_primeFactorsList hp)
  have hz_prod := List.pow_length_le_prod k.primeFactorsList z hp
  rw [Nat.prod_primeFactorsList hk] at hz_prod
  by_contra! hlen
  have hz₉ : z ^ (9 : ℕ) ≤ k :=
    (pow_le_pow_right' hz₁ (by omega)).trans hz_prod
  have hcut₉ : (x ^ (11 / 90 : ℝ)) ^ (9 : ℕ) ≤ (k : ℝ) := by
    have hz₉' : (z : ℝ) ^ (9 : ℕ) ≤ (k : ℝ) := by exact_mod_cast hz₉
    exact (pow_le_pow_left₀ (Real.rpow_nonneg hx₀.le _) (Nat.le_ceil _) 9).trans hz₉'
  have hx_root : (2 : ℝ) < x ^ (1 / 10 : ℝ) := by
    have h := Real.rpow_lt_rpow (by positivity : (0 : ℝ) ≤ 2 ^ (10 : ℕ)) hx
      (by norm_num : (0 : ℝ) < 1 / 10)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
    norm_num at h
    exact h
  have heq : (x ^ (11 / 90 : ℝ)) ^ (9 : ℕ) = x * x ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx₀.le,
      show (11 / 90 : ℝ) * ↑(9 : ℕ) = 1 + 1 / 10 by norm_num,
      Real.rpow_add hx₀, Real.rpow_one]
  rw [heq] at hcut₉
  linarith [mul_lt_mul_of_pos_left hx_root hx₀]

end LeanLab.BHP1997.Task906InitialTruncation
