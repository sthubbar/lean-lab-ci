/-
Pass 2 split of edge_sieve_upper from Feed1122Decomp379c.
MMS https://arxiv.org/abs/1610.02017v2, page 12 second paragraph, the sentence
"By a simple sieve upper bound" for the two edge pieces of length eta x to the theta.
The majorant of equation 5.1 on page 11 is at most a fixed multiple,
proved here, of the indicator of
x to the 1/10 rough numbers, and those are counted in short intervals and classes
modulo W by an upper bound sieve. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Ternary.Feed1122Decomp379c
import LeanLab.PNTSieve.BrunTitchmarshAP

namespace LeanLab.Ternary.MMS.Task379
open Finset

/-- The rough indicator of MMS page 11 is at most one. Derived from its definition. -/
theorem edge_rough_le_one (n : ℕ) (y : ℝ) : Task361.roughIndicator n y ≤ 1 := by
  classical
  unfold Task361.roughIndicator
  split_ifs <;> norm_num

/-- The rough indicator of MMS page 11 takes only the values zero and one. -/
theorem edge_rough_eq_zero_or_one (n : ℕ) (y : ℝ) :
    Task361.roughIndicator n y = 0 ∨ Task361.roughIndicator n y = 1 := by
  classical
  unfold Task361.roughIndicator
  split_ifs <;> simp

/-- A vanishing rough indicator has a small prime factor. MMS page 11 definition. -/
theorem edge_rough_zero_exists {n : ℕ} {y : ℝ} (h : Task361.roughIndicator n y = 0) :
    ∃ q : ℕ, q.Prime ∧ (q : ℝ) < y ∧ q ∣ n := by
  classical
  unfold Task361.roughIndicator at h
  split_ifs at h with hh
  · norm_num at h
  · push_neg at hh
    exact hh

/-- A small prime factor makes the rough indicator vanish. MMS page 11 definition. -/
theorem edge_rough_zero_of {n : ℕ} {y : ℝ} {q : ℕ} (hq : q.Prime) (hqy : (q : ℝ) < y)
    (hqn : q ∣ n) : Task361.roughIndicator n y = 0 := by
  classical
  unfold Task361.roughIndicator
  rw [if_neg]
  intro h
  exact h q hq hqy hqn

/-- The triple sum of MMS page 11 equation 5.1 is at most the cube of the number of
admissible primes. Derived counting step for the pointwise size of rho plus. -/
theorem edge_triple_sum_le (x : ℝ) (n : ℕ) (P : Finset ℕ)
    (hP : ∀ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ x ^ (1 / 10 : ℝ) < p₁ ∧
          p₁ < p₂ ∧ p₂ < p₃ ∧ (p₃ : ℝ) < x ^ (1 / 4 : ℝ) ∧ p₁ * p₂ * p₃ ∣ n →
          p₁ ∈ P ∧ p₂ ∈ P ∧ p₃ ∈ P) :
    (∑ p₁ ∈ range (n + 1), ∑ p₂ ∈ range (n + 1), ∑ p₃ ∈ range (n + 1),
      if p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ x ^ (1 / 10 : ℝ) < p₁ ∧
          p₁ < p₂ ∧ p₂ < p₃ ∧ (p₃ : ℝ) < x ^ (1 / 4 : ℝ) ∧ p₁ * p₂ * p₃ ∣ n then
        Task361.roughIndicator (n / (p₁ * p₂ * p₃)) p₁ else 0) ≤ (P.card : ℝ) ^ 3 := by
  classical
  set a : ℕ → ℝ := fun p => if p ∈ P then 1 else 0 with ha
  have ha0 : ∀ p, 0 ≤ a p := fun p => by simp only [ha]; split_ifs <;> norm_num
  have hsa : ∑ p ∈ range (n + 1), a p ≤ P.card := by
    simp only [ha]
    rw [sum_boole]
    exact_mod_cast card_le_card (fun p hp => (mem_filter.mp hp).2)
  calc _ ≤ ∑ p₁ ∈ range (n + 1), ∑ p₂ ∈ range (n + 1), ∑ p₃ ∈ range (n + 1),
        a p₁ * a p₂ * a p₃ := by
        apply sum_le_sum; intro p₁ _
        apply sum_le_sum; intro p₂ _
        apply sum_le_sum; intro p₃ _
        split_ifs with hc
        · obtain ⟨h1, h2, h3⟩ := hP p₁ p₂ p₃ hc
          simp only [ha, if_pos h1, if_pos h2, if_pos h3]
          norm_num
          exact edge_rough_le_one _ _
        · exact mul_nonneg (mul_nonneg (ha0 _) (ha0 _)) (ha0 _)
    _ = (∑ p ∈ range (n + 1), a p) * (∑ p ∈ range (n + 1), a p) *
          (∑ p ∈ range (n + 1), a p) := by
        simp only [sum_mul, mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ (P.card : ℝ) * P.card * P.card := by
        have h0 : 0 ≤ ∑ p ∈ range (n + 1), a p := sum_nonneg (fun p _ => ha0 p)
        gcongr
    _ = (P.card : ℝ) ^ 3 := by ring

/-- Proved, MMS page 11 equation 5.1, the pointwise size of the majorant rho plus.
Every term of equation 5.1 is supported on integers free of primes below x to the 1/10,
since p1 exceeds x to the 1/10 and the cofactor is p1 rough. An integer up to 2 x has at
most ten distinct prime factors above x to the 1/10 once x to the 1/10 exceeds 2, so at
most 1000 ordered triples occur, and the majorant is at most 1 plus 1000. -/
theorem harmanMajorant_le_rough :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ n : ℕ, 0 < n → (n : ℝ) ≤ 2 * x →
      Task361.harmanMajorant x n ≤ 1001 * Task361.roughIndicator n (x ^ (1 / 10 : ℝ)) := by
  classical
  refine ⟨1025, fun x hx n hn hn2 => ?_⟩
  have hx0 : 0 < x := by linarith
  set y := x ^ (1 / 10 : ℝ) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hy10 : y ^ (10 : ℕ) = x := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hy2 : 2 < y := by
    by_contra h
    push_neg at h
    have : y ^ (10 : ℕ) ≤ 2 ^ (10 : ℕ) := pow_le_pow_left₀ hy0.le h 10
    rw [hy10] at this
    norm_num at this
    linarith
  have hyz : y ≤ x ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rcases edge_rough_eq_zero_or_one n y with h0 | h1
  · obtain ⟨q, hq, hqy, hqn⟩ := edge_rough_zero_exists h0
    rw [h0, mul_zero]
    apply le_of_eq
    unfold Task361.harmanMajorant
    rw [edge_rough_zero_of hq (hqy.trans_le hyz) hqn, zero_add]
    apply sum_eq_zero; intro p₁ _
    apply sum_eq_zero; intro p₂ _
    apply sum_eq_zero; intro p₃ _
    split_ifs with hc
    · obtain ⟨h1, h2, h3, h4, h5, h6, -, h8⟩ := hc
      have hq1 : (q : ℝ) < p₁ := hqy.trans h4
      have hq2 : (q : ℝ) < p₂ := hq1.trans (by exact_mod_cast h5)
      have hq3 : (q : ℝ) < p₃ := hq2.trans (by exact_mod_cast h6)
      have cop : ∀ p : ℕ, p.Prime → (q : ℝ) < p → Nat.Coprime q p := fun p hp hlt =>
        (Nat.coprime_primes hq hp).mpr (fun he => by rw [he] at hlt; exact lt_irrefl _ hlt)
      have hcop : Nat.Coprime q (p₁ * p₂ * p₃) :=
        Nat.Coprime.mul_right (Nat.Coprime.mul_right (cop _ h1 hq1) (cop _ h2 hq2))
          (cop _ h3 hq3)
      have hqd : q ∣ n / (p₁ * p₂ * p₃) := by
        apply hcop.dvd_of_dvd_mul_left
        rw [Nat.mul_div_cancel' h8]
        exact hqn
      exact edge_rough_zero_of hq hq1 hqd
    · rfl
  · rw [h1, mul_one]
    set P : Finset ℕ := n.primeFactors.filter (fun p : ℕ => y < (p : ℝ)) with hP
    have hPmem : ∀ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ x ^ (1 / 10 : ℝ) < p₁ ∧
          p₁ < p₂ ∧ p₂ < p₃ ∧ (p₃ : ℝ) < x ^ (1 / 4 : ℝ) ∧ p₁ * p₂ * p₃ ∣ n →
          p₁ ∈ P ∧ p₂ ∈ P ∧ p₃ ∈ P := by
      rintro p₁ p₂ p₃ ⟨h1, h2, h3, h4, h5, h6, -, h8⟩
      have hn0 : n ≠ 0 := hn.ne'
      have d1 : p₁ ∣ n := (Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans h8)
      have d2 : p₂ ∣ n := (Dvd.intro_left _ rfl).trans ((Dvd.intro _ rfl).trans h8)
      have d3 : p₃ ∣ n := (Dvd.intro_left _ rfl).trans h8
      have l2 : y < (p₂ : ℝ) := h4.trans (by exact_mod_cast h5)
      have l3 : y < (p₃ : ℝ) := l2.trans (by exact_mod_cast h6)
      refine ⟨?_, ?_, ?_⟩ <;> simp only [hP, mem_filter, Nat.mem_primeFactors]
      · exact ⟨⟨h1, d1, hn0⟩, h4⟩
      · exact ⟨⟨h2, d2, hn0⟩, l2⟩
      · exact ⟨⟨h3, d3, hn0⟩, l3⟩
    have htrip := edge_triple_sum_le x n P hPmem
    have hprod : ∏ p ∈ P, p ∣ n :=
      (Finset.prod_dvd_prod_of_subset P n.primeFactors id (filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd n)
    have hprodle : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ n := by
      exact_mod_cast Nat.le_of_dvd hn hprod
    have hyk : y ^ P.card ≤ ((∏ p ∈ P, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, ← prod_const]
      apply Finset.prod_le_prod₀ (fun _ _ => hy0.le)
      intro p hp
      exact (mem_filter.mp hp).2.le
    have hk : P.card ≤ 10 := by
      by_contra hk
      push_neg at hk
      have : y ^ (11 : ℕ) ≤ y ^ P.card := pow_le_pow_right₀ (by linarith) hk
      have h11 : y ^ (11 : ℕ) = x * y := by rw [← hy10]; ring
      nlinarith
    have hk' : (P.card : ℝ) ^ 3 ≤ 1000 := by
      have : (P.card : ℝ) ≤ 10 := by exact_mod_cast hk
      have h0 : (0 : ℝ) ≤ P.card := by positivity
      calc (P.card : ℝ) ^ 3 ≤ 10 ^ 3 := pow_le_pow_left₀ h0 this 3
        _ = 1000 := by norm_num
    unfold Task361.harmanMajorant
    have := edge_rough_le_one n (x ^ (1 / 4 : ℝ))
    linarith

/-! ### Sieve input for `edge_rough_sieve`

The leaf is a Selberg upper bound sieve in a progression.  The sieve is the lab's
`selberg_bound_simple` (`LeanLab.PNTSieve.SelbergSieve`), applied to the sifted set of
integers of the interval lying in the class `c mod W`, sifted by the primes below
`x ^ (1/10) / 2`.  A `x ^ (1/10)`-rough integer has no prime factor below `x ^ (1/10)`,
in particular none below `x ^ (1/10) / 2`, so the rough numbers form a subset of the
sifted set. -/

open scoped ArithmeticFunction.zeta ArithmeticFunction.omega

private lemma wheel_pos (x : ℝ) : 0 < wheel x := by
  unfold wheel
  exact Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.pos)

/-- The wheel modulus is at most `log x`: it is the primorial of `0.1 log log x`. -/
private lemma wheel_le_log {x : ℝ} (hx1 : 1 ≤ x) (hlog2 : 2 ≤ Real.log x) :
    (wheel x : ℝ) ≤ Real.log x := by
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by linarith
  have hll : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlog1
  have hW : (wheel x : ℝ) = (primorial ⌊(0.1 : ℝ) * Real.log (Real.log x)⌋₊ : ℝ) := rfl
  rw [hW]
  have hstep1 : (primorial ⌊(0.1 : ℝ) * Real.log (Real.log x)⌋₊ : ℝ)
      ≤ (4 : ℝ) ^ ((⌊(0.1 : ℝ) * Real.log (Real.log x)⌋₊ : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast primorial_le_four_pow ⌊(0.1 : ℝ) * Real.log (Real.log x)⌋₊
  refine hstep1.trans ?_
  have hfl : ((⌊(0.1 : ℝ) * Real.log (Real.log x)⌋₊ : ℕ) : ℝ)
      ≤ (0.1 : ℝ) * Real.log (Real.log x) := Nat.floor_le (mul_nonneg (by norm_num) hll)
  have hstep2 : (4 : ℝ) ^ ((⌊(0.1 : ℝ) * Real.log (Real.log x)⌋₊ : ℕ) : ℝ)
      ≤ (4 : ℝ) ^ ((0.1 : ℝ) * Real.log (Real.log x)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
  refine hstep2.trans ?_
  have hexp : (4 : ℝ) ^ ((0.1 : ℝ) * Real.log (Real.log x))
      = (Real.log x) ^ ((0.1 : ℝ) * Real.log 4) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
      Real.rpow_def_of_pos (by linarith : (0 : ℝ) < Real.log x)]
    congr 1
    ring
  rw [hexp]
  have hlog4 : (0.1 : ℝ) * Real.log 4 ≤ 1 / 2 := by
    have h2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith
  refine (Real.rpow_le_rpow_of_exponent_le hlog1 hlog4).trans ?_
  rw [← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_iff.mpr ⟨Real.log_nonneg hx1, ?_⟩
  nlinarith [hlog1, sq_nonneg (Real.log x - 1)]

/-- Polynomial growth beats the fifth power of the logarithm. -/
private lemma log_pow_five_le {θ ε x : ℝ} (hθ : 11 / 20 < θ) (hε : 0 < ε) (hx1 : 1 ≤ x)
    (hx : (1280000 / ε) ^ (5 : ℕ) ≤ x) :
    (Real.log x) ^ 5 ≤ (5 / 2) * ε * x ^ (θ - 1 / 10) := by
  have hx0 : 0 < x := by linarith
  have hpos : (0 : ℝ) < 1280000 / ε := by positivity
  have hkey : 1280000 / ε ≤ x ^ (1 / 5 : ℝ) := by
    have h1 : ((1280000 / ε) ^ (5 : ℕ) : ℝ) ^ (1 / 5 : ℝ) ≤ x ^ (1 / 5 : ℝ) :=
      Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (1280000 / ε) ^ (5:ℕ)) hx (by norm_num)
    have h2 : ((1280000 / ε) ^ (5 : ℕ) : ℝ) ^ (1 / 5 : ℝ) = 1280000 / ε := by
      rw [← Real.rpow_natCast (1280000 / ε) 5, ← Real.rpow_mul hpos.le]
      have he : (↑(5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 := by norm_num
      rw [he, Real.rpow_one]
    linarith [h1, h2]
  have hlog : Real.log x ≤ 20 * x ^ (1 / 20 : ℝ) := by
    have h := Real.log_le_rpow_div (x := x) (ε := (1 / 20 : ℝ)) hx0.le (by norm_num)
    calc Real.log x ≤ x ^ (1 / 20 : ℝ) / (1 / 20) := h
      _ = 20 * x ^ (1 / 20 : ℝ) := by ring
  have hlognn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h5 : (Real.log x) ^ 5 ≤ (20 * x ^ (1 / 20 : ℝ)) ^ 5 := pow_le_pow_left₀ hlognn hlog 5
  have h20 : (20 * x ^ (1 / 20 : ℝ)) ^ 5 = 3200000 * x ^ (1 / 4 : ℝ) := by
    rw [mul_pow]
    have hc : (x ^ (1 / 20 : ℝ)) ^ 5 = x ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (x ^ (1 / 20 : ℝ)) 5, ← Real.rpow_mul hx0.le]
      have he : (1 / 20 : ℝ) * (↑(5 : ℕ) : ℝ) = 1 / 4 := by norm_num
      rw [he]
    rw [hc]
    norm_num
  have hmid : 3200000 * x ^ (1 / 4 : ℝ)
      ≤ ((5 / 2) * ε * x ^ (1 / 5 : ℝ)) * x ^ (1 / 4 : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (3200000 : ℝ) = (5 / 2) * ε * (1280000 / ε) := by field_simp; ring
      _ ≤ (5 / 2) * ε * x ^ (1 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
  calc (Real.log x) ^ 5 ≤ 3200000 * x ^ (1 / 4 : ℝ) := h5.trans_eq h20
    _ ≤ ((5 / 2) * ε * x ^ (1 / 5 : ℝ)) * x ^ (1 / 4 : ℝ) := hmid
    _ = (5 / 2) * ε * (x ^ (1 / 5 : ℝ) * x ^ (1 / 4 : ℝ)) := by ring
    _ = (5 / 2) * ε * x ^ (1 / 5 + 1 / 4 : ℝ) := by
        rw [Real.rpow_add hx0]
    _ ≤ (5 / 2) * ε * x ^ (θ - 1 / 10) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
        linarith

/-- Selberg upper bound sieve for the rough numbers of a short interval in one class
modulo the wheel: the count is at most a constant times `ε x^θ / (φ(W) log x)`. -/
private lemma rough_sieve_core (θ ε x : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1)
    (hε : 0 < ε) (hε1 : ε < 1) (hx : 1048576 ≤ x) (hlog2 : 2 ≤ Real.log x)
    (hlog20 : 20 * Real.log 2 ≤ Real.log x)
    (hbig : (Real.log x) ^ 5 ≤ (5 / 2) * ε * x ^ (θ - 1 / 10)) :
    ∀ c : ℕ, Nat.Coprime c (wheel x) → ∀ a : ℝ, x - x ^ θ / 3 ≤ a →
      a + ε * x ^ θ ≤ x + x ^ θ →
      ∑ n ∈ (ints a (a + ε * x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]),
          Task361.roughIndicator n (x ^ (1 / 10 : ℝ)) ≤
        100 * (ε * x ^ θ / ((wheel x).totient * Real.log x)) := by
  intro c hc a ha ha'
  classical
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hxθ0 : 0 < x ^ θ := Real.rpow_pos_of_pos hx0 θ
  have hxθx : x ^ θ ≤ x := by
    calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hθ1.le
      _ = x := Real.rpow_one x
  set y : ℝ := x ^ (1 / 10 : ℝ) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hyx : y ≤ x := by
    rw [hy]
    calc x ^ (1 / 10 : ℝ) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  have hy2 : 2 ≤ y := by
    have h1024 : (1024 : ℝ) ≤ x := by linarith
    have h1 : (1024 : ℝ) ^ (1 / 10 : ℝ) ≤ y :=
      Real.rpow_le_rpow (by norm_num) h1024 (by norm_num)
    have h2 : (1024 : ℝ) ^ (1 / 10 : ℝ) = 2 := by
      rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have he : (↑(10 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 := by norm_num
      rw [he, Real.rpow_one]
    linarith
  set z : ℝ := y / 2 with hzdef
  have hz1 : 1 ≤ z := by rw [hzdef]; linarith
  have hz0 : 0 < z := by linarith
  have hzy : z < y := by rw [hzdef]; linarith
  set W : ℕ := wheel x with hW
  have hW0 : 0 < W := by rw [hW]; exact wheel_pos x
  have hWtot0 : (0 : ℝ) < (W.totient : ℝ) := by
    have h : 0 < W.totient := by rw [Nat.totient_pos]; exact hW0
    exact_mod_cast h
  have hWLtot : (W.totient : ℝ) ≤ Real.log x := by
    have h1 : (W.totient : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.totient_le W
    have h2 : (W : ℝ) ≤ Real.log x := by rw [hW]; exact wheel_le_log hx1 hlog2
    linarith
  have hlogx1 : 1 ≤ Real.log x := by linarith
  have hlogx0 : 0 < Real.log x := by linarith
  have hlogz : Real.log x / 20 ≤ Real.log z := by
    have hylog : Real.log y = (1 / 10) * Real.log x := by
      rw [hy, Real.log_rpow hx0]
    have hzlog : Real.log z = Real.log y - Real.log 2 := by
      rw [hzdef, Real.log_div (ne_of_gt hy0) (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hzlog, hylog]
    linarith
  have hlogzpos : 0 < Real.log z := by linarith
  have hL0 : 0 < ε * x ^ θ := mul_pos hε hxθ0
  have ha0 : 0 < a := by
    have h1 : x / 2 ≤ a := by nlinarith [hxθx, hx0]
    linarith
  -- the sieve problem
  set s : SelbergSieve := LeanLab.PNTSieve.BrunTitchmarshAP.apSieve a (ε * x ^ θ) z W c hz1 with hs
  set P : ℕ := ∏ p ∈ LeanLab.PNTSieve.BrunTitchmarshAP.coprimePrimes W z, p with hPdef
  have hsupp : s.support = ints a (a + ε * x ^ θ) := by rw [hs]; rfl
  have hsift : BoundingSieve.siftedSum (s := s.toBoundingSieve) =
      ((s.support.filter (fun n => Nat.Coprime P n ∧ n % W = c % W)).card : ℝ) := by
    unfold BoundingSieve.siftedSum
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [hs, P, LeanLab.PNTSieve.BrunTitchmarshAP.apSieve]
    by_cases h1 : Nat.Coprime P n <;> by_cases h2 : n % W = c % W <;> simp_all
  -- rough numbers of the class survive the sieve
  have hle : ∑ n ∈ (ints a (a + ε * x ^ θ)).filter (fun n => n ≡ c [MOD W]),
      Task361.roughIndicator n y ≤ BoundingSieve.siftedSum (s := s.toBoundingSieve) := by
    rw [hsift]
    have h01 : ∀ n : ℕ,
        Task361.roughIndicator n y = if Task361.roughIndicator n y = 1 then (1 : ℝ) else 0 := by
      intro n
      rcases edge_rough_eq_zero_or_one n y with h | h <;> simp [h]
    have hsum_eq : ∑ n ∈ (ints a (a + ε * x ^ θ)).filter (fun n => n ≡ c [MOD W]),
          Task361.roughIndicator n y
        = ∑ n ∈ (ints a (a + ε * x ^ θ)).filter (fun n => n ≡ c [MOD W]),
          (if Task361.roughIndicator n y = 1 then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl (fun n _ => h01 n)
    rw [hsum_eq, Finset.sum_boole]
    have hsub : (((ints a (a + ε * x ^ θ)).filter (fun n => n ≡ c [MOD W])).filter
          (fun n => Task361.roughIndicator n y = 1))
        ⊆ s.support.filter (fun n => Nat.Coprime P n ∧ n % W = c % W) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      obtain ⟨hn1, hn2⟩ := hn
      rw [Finset.mem_filter] at hn1
      obtain ⟨hnmem, hnmod⟩ := hn1
      refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
      · rw [hsupp]; exact hnmem
      · refine Nat.Coprime.prod_left (fun p hp => ?_)
        have hpp : p.Prime := LeanLab.PNTSieve.BrunTitchmarshAP.coprimePrimes_prime hp
        refine hpp.coprime_iff_not_dvd.mpr (fun hpn => ?_)
        have hpz : p ≤ ⌊z⌋₊ := by
          have h := (Finset.mem_filter.mp hp).1
          rw [Finset.mem_range] at h
          omega
        have hply : (p : ℝ) < y := by
          have h1 : (p : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast hpz
          have h2 : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le hz0.le
          linarith
        have hz0' : Task361.roughIndicator n y = 0 := edge_rough_zero_of hpp hply hpn
        rw [hz0'] at hn2
        exact absurd hn2 (by norm_num)
      · exact hnmod
    exact_mod_cast Finset.card_le_card hsub
  -- the Selberg bound
  have hsel := LeanLab.PNTSieve.SelbergSieve.selberg_bound_simple s
  have hnu : s.nu = (ArithmeticFunction.zeta : ArithmeticFunction ℝ).pdiv ArithmeticFunction.id := rfl
  have hbs := LeanLab.PNTSieve.Sieve.boundingSum_ge_sum_filter s
    (fun m => 1 ≤ m ∧ Nat.Coprime m W ∧ m ≤ ⌊Real.sqrt z⌋₊)
    (by
      intro m hm p hp hpm
      have hm1 : 1 ≤ m := hm.1
      replace hm := hm.2
      have hpm' : p ≤ m := Nat.le_of_dvd hm1 hpm
      have hmz : (m : ℝ) ≤ z := by
        have h : (m : ℝ) ≤ ⌊Real.sqrt z⌋₊ := by exact_mod_cast hm.2
        exact h.trans ((Nat.floor_le (Real.sqrt_nonneg z)).trans
          (LeanLab.PNTSieve.Sieve.sqrt_le_self z hz1))
      have hpz : p ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast (show (p : ℝ) ≤ z by
        exact (by exact_mod_cast hpm' : (p : ℝ) ≤ m).trans hmz))
      have hpq : ¬ p ∣ W := by
        intro h
        exact (Nat.Prime.coprime_iff_not_dvd hp).mp
          (Nat.Coprime.coprime_dvd_left hpm hm.1) h
      exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hpq⟩))
    (by rw [hnu]
        exact LeanLab.PNTSieve.Sieve.CompletelyMultiplicative.pdiv
          LeanLab.PNTSieve.Sieve.CompletelyMultiplicative.zeta
          LeanLab.PNTSieve.Sieve.CompletelyMultiplicative.id)
    (by
      intro n
      rw [hnu]
      apply div_nonneg
      · by_cases h : n = 0 <;> simp [h]
      · simp)
    (by
      intro p hpp _
      rw [hnu]
      simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply, Nat.cast_ite, CharP.cast_eq_zero, Nat.cast_one,
        ArithmeticFunction.id_apply]
      rw [ite_eq_right, one_div]
      · apply inv_lt_one_of_one_lt₀
        norm_cast
        exact hpp.one_lt
      · exact hpp.ne_zero)
  have hfilt : ∑ m ∈ (Icc 1 ⌊Real.sqrt z⌋₊).filter
        (fun m => 1 ≤ m ∧ Nat.Coprime m W ∧ m ≤ ⌊Real.sqrt z⌋₊), s.nu m =
      ∑ m ∈ (Icc 1 ⌊Real.sqrt z⌋₊).filter (fun m => Nat.Coprime m W), (1 : ℝ) / m := by
    apply Finset.sum_congr
    · ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, _, h3, _⟩; exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h1, h3, h2⟩
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [hnu]
      simp only [one_div, ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply_ne (show m ≠ 0 by omega), Nat.cast_one,
        ArithmeticFunction.id_apply]
  have hharm := LeanLab.PNTPort.BVMax.coprime_harm_ge W ⌊Real.sqrt z⌋₊ hW0
  have hlogsq : Real.log z / 2 ≤ Real.log ((⌊Real.sqrt z⌋₊ : ℝ) + 1) := by
    rw [← Real.log_sqrt hz0.le]
    exact Real.log_le_log (Real.sqrt_pos.mpr hz0) (Nat.lt_floor_add_one _).le
  have hS : (W.totient : ℝ) / W * (Real.log z / 2) ≤
      LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s := by
    have h1 : (W.totient : ℝ) / W * (Real.log z / 2) ≤
        (W.totient : ℝ) / W * Real.log ((⌊Real.sqrt z⌋₊ : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hlogsq (by positivity)
    have h2 : ∑ m ∈ (Icc 1 ⌊Real.sqrt z⌋₊).filter (fun m => Nat.Coprime m W), (1 : ℝ) / m ≤
        LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s := by
      have h := hbs
      rw [ge_iff_le] at h
      rw [show s.level = z from rfl, Finset.sum_filter] at h
      refine le_trans ?_ h
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum (fun m hm => ?_)
      rw [Finset.mem_Icc] at hm
      obtain ⟨hm1, hm2⟩ := hm
      have hnu1 : s.nu m = 1 / (m : ℝ) := by
        rw [hnu]
        simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
          ArithmeticFunction.zeta_apply_ne (by omega : m ≠ 0), ArithmeticFunction.id_apply]
        norm_num
      by_cases hc1 : Nat.Coprime m W
      · rw [if_pos hc1,
          if_pos (show 1 ≤ m ∧ Nat.Coprime m W ∧ m ≤ ⌊Real.sqrt z⌋₊ from ⟨hm1, hc1, hm2⟩), hnu1]
      · rw [if_neg hc1]
        by_cases hc2 : 1 ≤ m ∧ Nat.Coprime m W ∧ m ≤ ⌊Real.sqrt z⌋₊
        · rw [if_pos hc2]
          exact absurd hc2.2.1 hc1
        · rw [if_neg hc2]
    linarith
  have hSpos : 0 < (W.totient : ℝ) / W * (Real.log z / 2) := by
    have hWle : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW0
    positivity
  have hmain : s.totalMass / LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s ≤
      2 * (ε * x ^ θ) / ((W.totient : ℝ) * Real.log z) := by
    have hX : s.totalMass = (ε * x ^ θ) / W := rfl
    rw [hX]
    calc (ε * x ^ θ) / W / LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s
        ≤ (ε * x ^ θ) / W / ((W.totient : ℝ) / W * (Real.log z / 2)) :=
          div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (ε * x ^ θ) / W) hSpos hS
      _ = 2 * (ε * x ^ θ) / ((W.totient : ℝ) * Real.log z) := by
          field_simp
  -- the remainders
  have herr := LeanLab.PNTSieve.Sieve.rem_sum_le_of_const_dvd s 3
    (fun d hd => LeanLab.PNTSieve.BrunTitchmarshAP.abs_rem_le a (ε * x ^ θ) z W c ha0 hL0 hz1 hW0 hd)
  have hl : s.level = z := rfl
  rw [hl] at herr
  have hsel' : BoundingSieve.siftedSum (s := s.toBoundingSieve) ≤
      s.totalMass / LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s +
        3 * z * (1 + Real.log z) ^ 3 := hsel.trans (add_le_add le_rfl herr)
  -- arithmetic
  have hden1 : 0 < (W.totient : ℝ) * Real.log z := mul_pos hWtot0 hlogzpos
  have hden2 : 0 < (W.totient : ℝ) * Real.log x := mul_pos hWtot0 hlogx0
  have hstep1 : 2 * (ε * x ^ θ) / ((W.totient : ℝ) * Real.log z) ≤
      40 * (ε * x ^ θ / ((W.totient : ℝ) * Real.log x)) := by
    have hle' : Real.log x ≤ 20 * Real.log z := by linarith
    rw [show 40 * (ε * x ^ θ / ((W.totient : ℝ) * Real.log x))
        = (40 * (ε * x ^ θ)) / ((W.totient : ℝ) * Real.log x) by ring,
      div_le_div_iff₀ hden1 hden2]
    have hmul := mul_le_mul_of_nonneg_left hle'
      (by positivity : (0 : ℝ) ≤ 2 * (ε * x ^ θ) * (W.totient : ℝ))
    nlinarith [hmul]
  have hstep2 : 3 * z * (1 + Real.log z) ^ 3 ≤
      60 * (ε * x ^ θ / ((W.totient : ℝ) * Real.log x)) := by
    have hzle : z ≤ x ^ (1 / 10 : ℝ) := by rw [hzdef]; linarith
    have hzx : z ≤ x := hzle.trans hyx
    have hlogzle : Real.log z ≤ Real.log x := Real.log_le_log hz0 hzx
    have h1 : (1 + Real.log z) ^ 3 ≤ (2 * Real.log x) ^ 3 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      linarith
    have hmul : 3 * z * (1 + Real.log z) ^ 3 ≤
        3 * x ^ (1 / 10 : ℝ) * (2 * Real.log x) ^ 3 :=
      mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    have h24 : 3 * x ^ (1 / 10 : ℝ) * (2 * Real.log x) ^ 3 =
        24 * x ^ (1 / 10 : ℝ) * (Real.log x) ^ 3 := by ring
    rw [h24] at hmul
    refine hmul.trans ?_
    rw [show 60 * (ε * x ^ θ / ((W.totient : ℝ) * Real.log x))
        = (60 * (ε * x ^ θ)) / ((W.totient : ℝ) * Real.log x) by ring,
      le_div_iff₀ hden2]
    have key1 : 24 * x ^ (1 / 10 : ℝ) * (Real.log x) ^ 3 * ((W.totient : ℝ) * Real.log x)
        ≤ 24 * x ^ (1 / 10 : ℝ) * (Real.log x) ^ 5 := by
      have h1' : (W.totient : ℝ) * Real.log x ≤ Real.log x * Real.log x :=
        mul_le_mul_of_nonneg_right hWLtot hlogx0.le
      calc 24 * x ^ (1 / 10 : ℝ) * (Real.log x) ^ 3 * ((W.totient : ℝ) * Real.log x)
          ≤ (24 * x ^ (1 / 10 : ℝ) * (Real.log x) ^ 3) * (Real.log x * Real.log x) :=
            mul_le_mul_of_nonneg_left h1' (by positivity)
        _ = 24 * x ^ (1 / 10 : ℝ) * (Real.log x) ^ 5 := by ring
    have hxpow : x ^ (θ - 1 / 10) * x ^ (1 / 10 : ℝ) = x ^ θ := by
      rw [← Real.rpow_add hx0]
      ring_nf
    have key2 : 24 * x ^ (1 / 10 : ℝ) * (Real.log x) ^ 5 ≤ 60 * (ε * x ^ θ) := by
      have hmul2 := mul_le_mul_of_nonneg_left hbig
        (by positivity : (0 : ℝ) ≤ 24 * x ^ (1 / 10 : ℝ))
      refine hmul2.trans ?_
      rw [← hxpow]
      refine le_of_eq ?_
      ring
    exact key1.trans key2
  calc ∑ n ∈ (ints a (a + ε * x ^ θ)).filter (fun n => n ≡ c [MOD W]),
        Task361.roughIndicator n y
      ≤ BoundingSieve.siftedSum (s := s.toBoundingSieve) := hle
    _ ≤ s.totalMass / LeanLab.PNTSieve.SelbergSieve.selbergBoundingSum s +
          3 * z * (1 + Real.log z) ^ 3 := hsel'
    _ ≤ 2 * (ε * x ^ θ) / ((W.totient : ℝ) * Real.log z) +
          3 * z * (1 + Real.log z) ^ 3 := by linarith
    _ ≤ 40 * (ε * x ^ θ / ((W.totient : ℝ) * Real.log x)) +
          60 * (ε * x ^ θ / ((W.totient : ℝ) * Real.log x)) := by linarith
    _ = 100 * (ε * x ^ θ / ((W.totient : ℝ) * Real.log x)) := by ring

/-- LEAF: MMS page 12 second paragraph, the simple sieve upper bound itself, HARD.
Integers in a subinterval of length eps x to the theta of x minus x to the theta over 3,
x plus x to the theta, in a class c modulo W coprime to W, and free of primes below
x to the 1/10, number O of eps x to the theta over phi W log x, uniformly in eps.
This is the Selberg or Brun upper bound sieve with sifting range w to x to the 1/10,
sieve level a small power of x, together with the Mertens product estimate. -/
theorem edge_rough_sieve (θ : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ c : ℕ, Nat.Coprime c (wheel x) → ∀ a : ℝ, x - x ^ θ / 3 ≤ a →
        a + ε * x ^ θ ≤ x + x ^ θ →
        ∑ n ∈ (ints a (a + ε * x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]),
            Task361.roughIndicator n (x ^ (1 / 10 : ℝ)) ≤
          C * ε * x ^ θ / ((wheel x).totient * Real.log x) := by
  refine ⟨100, by norm_num, fun ε hε hε1 => ?_⟩
  refine ⟨max (max 1048576 ((1280000 / ε) ^ (5 : ℕ))) 4, fun x hx => ?_⟩
  intro c hc a ha ha'
  have hx1 : (1048576 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : ((1280000 / ε) ^ (5 : ℕ) : ℝ) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : (1 : ℝ) ≤ x := by linarith
  have hlog20 : 20 * Real.log 2 ≤ Real.log x := by
    have h1048576 : Real.log (1048576 : ℝ) = 20 * Real.log 2 := by
      rw [show (1048576 : ℝ) = (2 : ℝ) ^ (20 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1048576) hx1
    rwa [h1048576] at h
  have hlog2 : 2 ≤ Real.log x := by
    have h2 : (2 : ℝ) ≤ 20 * Real.log 2 := by nlinarith [Real.log_two_gt_d9]
    linarith
  have hbig := log_pow_five_le (θ := θ) (ε := ε) (x := x) hθ hε hx3 hx2
  have hcore := rough_sieve_core θ ε x hθ hθ1 hε hε1 hx1 hlog2 hlog20 hbig c hc a ha ha'
  calc ∑ n ∈ (ints a (a + ε * x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]),
        Task361.roughIndicator n (x ^ (1 / 10 : ℝ))
      ≤ 100 * (ε * x ^ θ / ((wheel x).totient * Real.log x)) := hcore
    _ = 100 * ε * x ^ θ / ((wheel x).totient * Real.log x) := by ring

/-- The edge sieve bound of MMS page 12 from the LEAF above and the proved pointwise bound.
CONDITIONAL ON edge_rough_sieve. -/
theorem edge_sieve_upper_of_leaves (θ : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ c : ℕ, Nat.Coprime c (wheel x) →
        ∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]),
            Task361.harmanMajorant x n * (1 - edgeCutoff ε θ x n) ≤
          C * ε * x ^ θ / ((wheel x).totient * Real.log x) := by
  obtain ⟨XA, hA⟩ := harmanMajorant_le_rough
  obtain ⟨C, hC, hB⟩ := edge_rough_sieve θ hθ hθ1
  refine ⟨2002 * C, by positivity, fun ε hε hε1 => ?_⟩
  obtain ⟨XB, hXB⟩ := hB ε hε hε1
  refine ⟨max (max XA XB) 1, fun x hx c hc => ?_⟩
  have hxA : XA ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxB : XB ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos hx0 _
  have hxθx : x ^ θ ≤ x := by
    calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hθ1.le
      _ = x := Real.rpow_one x
  set δ := ε * x ^ θ with hδ
  have hδ0 : 0 < δ := mul_pos hε hxθ
  have hδ1 : δ ≤ x ^ θ := by
    rw [hδ]; nlinarith
  set S := (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]) with hS
  set ρ := fun n : ℕ => Task361.roughIndicator n (x ^ (1 / 10 : ℝ)) with hρ
  have hmem : ∀ n ∈ S, x - x ^ θ / 3 ≤ n ∧ (n : ℝ) ≤ x + x ^ θ := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp (mem_filter.mp hn).1
    exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast hlo),
      (show (n : ℝ) ≤ (⌊x + x ^ θ⌋₊ : ℝ) by exact_mod_cast hhi).trans
        (Nat.floor_le (by linarith))⟩
  set T₁ := (ints (x - x ^ θ / 3) (x - x ^ θ / 3 + δ)).filter
    (fun n => n ≡ c [MOD wheel x]) with hT₁
  set T₂ := (ints (x + x ^ θ - δ) (x + x ^ θ - δ + δ)).filter
    (fun n => n ≡ c [MOD wheel x]) with hT₂
  have hB₁ := hXB x hxB c hc (x - x ^ θ / 3) le_rfl (by linarith)
  have hB₂ := hXB x hxB c hc (x + x ^ θ - δ) (by linarith) (by linarith)
  have hsub₁ : S.filter (fun n : ℕ => (n : ℝ) < x - x ^ θ / 3 + δ) ⊆ T₁ := by
    intro n hn
    obtain ⟨hnS, hn1⟩ := mem_filter.mp hn
    obtain ⟨hnI, hnc⟩ := mem_filter.mp hnS
    refine mem_filter.mpr ⟨?_, hnc⟩
    obtain ⟨hlo, -⟩ := mem_Icc.mp hnI
    exact mem_Icc.mpr ⟨hlo, Nat.le_floor hn1.le⟩
  have hsub₂ : S.filter (fun n : ℕ => x + x ^ θ - δ < (n : ℝ)) ⊆ T₂ := by
    intro n hn
    obtain ⟨hnS, hn1⟩ := mem_filter.mp hn
    obtain ⟨hnI, hnc⟩ := mem_filter.mp hnS
    refine mem_filter.mpr ⟨?_, hnc⟩
    obtain ⟨-, hhi⟩ := mem_Icc.mp hnI
    refine mem_Icc.mpr ⟨Nat.ceil_le.mpr hn1.le, ?_⟩
    simpa using hhi
  have hρ0 : ∀ n, 0 ≤ ρ n := fun n => Task361.roughIndicator_nonneg _ _
  have hpt : ∀ n ∈ S, Task361.harmanMajorant x n * (1 - edgeCutoff ε θ x n) ≤
      1001 * ((if (n : ℝ) < x - x ^ θ / 3 + δ then ρ n else 0) +
        (if x + x ^ θ - δ < (n : ℝ) then ρ n else 0)) := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := hmem n hn
    have hn0 : 0 < n := by
      have : (0 : ℝ) < n := by linarith
      exact_mod_cast this
    have hA' := hA x hxA n hn0 (by linarith)
    have hg0 := edgeCutoff_nonneg ε θ x n
    have hg1 := edgeCutoff_le_one ε θ x n
    have hM0 := Task361.harmanMajorant_nonneg x n
    have hρn := hρ0 n
    split_ifs with h1 h2 h2
    · nlinarith
    · nlinarith
    · nlinarith
    · push_neg at h1 h2
      have e1 : 1 ≤ ((n : ℝ) - (x - x ^ θ / 3)) / (ε * x ^ θ) :=
        (one_le_div hδ0).mpr (by linarith)
      have e2 : 1 ≤ (x + x ^ θ - (n : ℝ)) / (ε * x ^ θ) :=
        (one_le_div hδ0).mpr (by linarith)
      have hg : edgeCutoff ε θ x n = 1 := by
        unfold edgeCutoff
        rw [Real.smoothTransition.one_of_one_le e1, Real.smoothTransition.one_of_one_le e2]
        norm_num
      rw [hg]; norm_num
  have hsum : ∑ n ∈ S, Task361.harmanMajorant x n * (1 - edgeCutoff ε θ x n) ≤
      1001 * (∑ n ∈ T₁, ρ n + ∑ n ∈ T₂, ρ n) := by
    refine (sum_le_sum hpt).trans ?_
    rw [← mul_sum, sum_add_distrib, ← sum_filter, ← sum_filter]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact add_le_add (sum_le_sum_of_subset_of_nonneg hsub₁ (fun n _ _ => hρ0 n))
      (sum_le_sum_of_subset_of_nonneg hsub₂ (fun n _ _ => hρ0 n))
  have hB₂' : ∑ n ∈ T₂, ρ n ≤ C * ε * x ^ θ / ((wheel x).totient * Real.log x) := by
    exact hB₂
  have hB₁' : ∑ n ∈ T₁, ρ n ≤ C * ε * x ^ θ / ((wheel x).totient * Real.log x) := by
    exact hB₁
  calc _ ≤ 1001 * (∑ n ∈ T₁, ρ n + ∑ n ∈ T₂, ρ n) := hsum
    _ ≤ 1001 * (C * ε * x ^ θ / ((wheel x).totient * Real.log x) +
          C * ε * x ^ θ / ((wheel x).totient * Real.log x)) := by gcongr
    _ = 2002 * C * ε * x ^ θ / ((wheel x).totient * Real.log x) := by ring

end LeanLab.Ternary.MMS.Task379
