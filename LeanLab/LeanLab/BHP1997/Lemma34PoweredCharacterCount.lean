/-
Baker, Harman and Pintz 1997, pages 11 and 12, displays 3.1, 3.3 and 3.10.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Lemma34CharacterCount
import LeanLab.BHP1997.DecompC165c
import LeanLab.BHP1997.CriticalLine605

namespace LeanLab.BHP1997

open Gallagher605 Decomp513a DecompC165c

/-- A convolution power counts characters whose critical-line polynomial
exceeds a uniform threshold at some height. The diagonal is bounded by the
harmonic divisor moment of the convolution coefficients. -/
theorem lemma34_large_character_count_power (B c₁ c₂ : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : c₁ < c₂) (g : ℕ) (hg : 0 < g) :
    ∃ K C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (a : ℕ → ℂ),
      Thm4.CoeffBound a B → ∀ ⦃P T V : ℝ⦄, 2 ≤ P → 0 ≤ T → 0 ≤ V →
      ∃ D : Finset (DirichletCharacter ℂ q),
        (∀ χ, χ ∉ D → ∀ t : ℝ, |t| ≤ T →
          ‖Thm4.dirPoly a c₁ c₂ P χ (Thm4.half t)‖ < V) ∧
        (D.card : ℝ) * V ^ (2 * g) ≤
          C * ((q : ℝ) * (T + 1) + c₂ ^ g * P ^ g) * (1 + Real.log P) ^ K := by
  classical
  let c₁' := c₁ ^ g
  let c₂' := c₂ ^ g
  let B' := (g : ℝ) * (max B 0 + 1)
  have hc₁' : 0 < c₁' := pow_pos hc₁ g
  have hc₂' : c₁' < c₂' := pow_lt_pow_left₀ hc₂ hc₁.le hg.ne'
  have hc₂0 : 0 < c₂' := hc₁'.trans hc₂'
  let k := ⌈2 * B'⌉₊
  let K : ℕ := 2 ^ k + 2
  let R := 1 + |Real.log c₂'| + g
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨K, 4 * Real.pi ^ 3 * (2 * R ^ K), by positivity, ?_⟩
  intro q _ a ha P T V hP hT hV
  let F := P ^ g
  let N := ⌊c₂' * F⌋₊
  let coeff := (truncatedCoeffs a c₁ c₂ P ^ g).coeff
  let b (n : ℕ) : ℂ :=
    if c₁' * F < n ∧ (n : ℝ) < c₂' * F then coeff n / (n : ℂ) ^ (1 / 2 : ℂ) else 0
  have hP0 : 0 < P := by linarith
  have hF : 0 < F := pow_pos hP0 g
  have hlogP : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have hcoeff : Thm4.CoeffBound coeff B' :=
    truncated_power_bound ha hc₁.le hP0.le g
  have hpoly (χ : DirichletCharacter ℂ q) (t : ℝ) :
      characterPolynomial χ b N t = Thm4.dirPoly a c₁ c₂ P χ (Thm4.half t) ^ g := by
    rw [dirPoly_pow a hc₁ hc₂ hP0 χ (Thm4.half t) g hg]
    change characterPolynomial χ b N t = Thm4.dirPoly coeff c₁' c₂' F χ (Thm4.half t)
    unfold characterPolynomial Thm4.dirPoly
    simp only [b, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hset : (Finset.Icc 1 N).filter (fun n : ℕ => c₁' * F < n ∧ (n : ℝ) < c₂' * F) =
        (Finset.range (N + 1)).filter (fun n : ℕ => c₁' * F < n ∧ (n : ℝ) < c₂' * F) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hn⟩, h⟩
        exact ⟨Nat.lt_succ_of_le hn, h⟩
      · rintro ⟨hn, h⟩
        have hn0 : 0 < (n : ℝ) := (mul_pos hc₁' hF).trans h.1
        have hn' : 0 < n := by exact_mod_cast hn0
        exact ⟨⟨hn', Nat.le_of_lt_succ hn⟩, h⟩
    rw [← hset]
    apply Finset.sum_congr rfl
    intro n hn
    have hn1 : 0 < (n : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    exact critical_line_term n hn1 (coeff n) (χ n) t
  obtain ⟨D, hsmall, hcount⟩ := lemma34_large_character_count q N b hT (pow_nonneg hV g)
  refine ⟨D, ?_, ?_⟩
  · intro χ hχ t ht
    by_contra! hV'
    have hs := hsmall χ hχ t ht
    rw [hpoly, norm_pow] at hs
    exact hs.not_ge (pow_le_pow_left₀ hV hV' g)
  have hN : (N : ℝ) ≤ c₂' * F := Nat.floor_le (mul_nonneg hc₂0.le hF.le)
  have hlogN (n : ℕ) (hn : n ∈ Finset.Icc 1 N) : Real.log n ≤ Real.log c₂' + g * Real.log P := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn' : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have h := Real.log_le_log (by linarith : 0 < (n : ℝ)) (hn'.trans hN)
    have hlogF : Real.log F = (g : ℝ) * Real.log P := Real.log_pow P g
    rwa [Real.log_mul hc₂0.ne' hF.ne', hlogF] at h
  let M := R * (1 + Real.log P)
  have hM : 1 ≤ M := by
    dsimp [M, R]
    have h := mul_nonneg (show 0 ≤ |Real.log c₂'| + (g : ℝ) by positivity) hlogP
    nlinarith [abs_nonneg (Real.log c₂'), Nat.cast_nonneg (α := ℝ) g]
  have hweight (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      ((q : ℝ) * (T + 1) + n) * (1 + Real.log n ^ 2) ≤
        ((q : ℝ) * (T + 1) + c₂' * F) * (2 * M ^ 2) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn' : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hnL : Real.log n ≤ M := by
      have h := hlogN n hn
      dsimp [M, R]
      nlinarith [le_abs_self (Real.log c₂'), mul_nonneg (abs_nonneg (Real.log c₂')) hlogP]
    have hs := pow_le_pow_left₀ (Real.log_nonneg hn1) hnL 2
    exact mul_le_mul (by linarith [hn'.trans hN]) (by nlinarith) (by positivity) (by positivity)
  have hb (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      ‖b n‖ ^ 2 ≤ ((n.divisors.card : ℕ) : ℝ) ^ k / n := by
    have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
    by_cases hw : c₁' * F < (n : ℝ) ∧ (n : ℝ) < c₂' * F
    · simp only [b, ite_eq_left hw]
      rw [critical_line_coefficient_norm_sq n (by exact_mod_cast hn0) (coeff n)]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      calc
        _ ≤ ((((n.divisors.card : ℕ) : ℝ) ^ B') ^ 2) :=
          pow_le_pow_left₀ (norm_nonneg _) (hcoeff n) 2
        _ = ((n.divisors.card : ℕ) : ℝ) ^ (B' * (2 : ℕ)) :=
          (Real.rpow_mul_natCast (by positivity) B' 2).symm
        _ = ((n.divisors.card : ℕ) : ℝ) ^ (2 * B') := by
          congr 1
          norm_num
          ring
        _ ≤ _ := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn0.ne'⟩)
            (Nat.le_ceil _)
    · simp only [b, ite_eq_right hw, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
  have hmoment : 1 + Real.log (N : ℝ) ≤ M := by
    by_cases hN0 : N = 0
    · simpa [hN0] using hM
    · have hn := hlogN N (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hN0, le_rfl⟩)
      dsimp [M, R]
      nlinarith [le_abs_self (Real.log c₂'), mul_nonneg (abs_nonneg (Real.log c₂')) hlogP]
  have hmoment0 : 0 ≤ 1 + Real.log (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · norm_num [h]
    · linarith [Real.log_nonneg (by exact_mod_cast h : (1 : ℝ) ≤ N)]
  have hsum : (∑ n ∈ Finset.Icc 1 N,
      ((q : ℝ) * (T + 1) + n) * (1 + Real.log n ^ 2) * ‖b n‖ ^ 2) ≤
      (((q : ℝ) * (T + 1) + c₂' * F) * (2 * M ^ 2)) * M ^ (2 ^ k) := by
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 N,
          (((q : ℝ) * (T + 1) + c₂' * F) * (2 * M ^ 2)) *
            (((n.divisors.card : ℕ) : ℝ) ^ k / n) := by
        apply Finset.sum_le_sum
        intro n hn
        exact mul_le_mul (hweight n hn) (hb n hn) (sq_nonneg _) (by positivity)
      _ = (((q : ℝ) * (T + 1) + c₂' * F) * (2 * M ^ 2)) *
            EnergyLogC165.harmonicDivisorMoment k N := by
        rw [EnergyLogC165.harmonicDivisorMoment, Finset.mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (EnergyLogC165.harmonicDivisorMoment_le k N).trans
          (pow_le_pow_left₀ hmoment0 hmoment _)
  rw [Nat.mul_comm 2 g, pow_mul]
  refine hcount.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_)
  have hpow : M ^ 2 * M ^ (2 ^ k) = M ^ K := by
    rw [← pow_add, Nat.add_comm 2]
  have hfactor : M ^ K = R ^ K * (1 + Real.log P) ^ K := mul_pow _ _ _
  rw [Real.rpow_natCast]
  change _ = 4 * Real.pi ^ 3 * (2 * R ^ K) * ((q : ℝ) * (T + 1) + c₂' * F) *
    (1 + Real.log P) ^ K
  calc
    _ = 4 * Real.pi ^ 3 * (((q : ℝ) * (T + 1) + c₂' * F) *
        (2 * (M ^ 2 * M ^ (2 ^ k)))) := by ring
    _ = _ := by rw [hpow, hfactor]; ring

/-- When the chosen convolution power is at least the conductor times
the height, the peak count loses only a fixed power of the log of the
original length. This supplies a power saving in the modulus outside
a small exceptional set. -/
theorem lemma34_prime_polynomial_large_modulus (B c₁ c₂ : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : c₁ < c₂) (g : ℕ) (hg : 0 < g) :
    ∃ K C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (a : ℕ → ℂ),
      Thm4.CoeffBound a B → ∀ ⦃P T : ℝ⦄, 2 ≤ P → 0 ≤ T →
      (q : ℝ) * (T + 1) ≤ P ^ g →
      ∃ D : Finset (DirichletCharacter ℂ q),
        (D.card : ℝ) ≤ C * (q : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log P) ^ K ∧
        ∀ χ, χ ∉ D → ∀ t : ℝ, |t| ≤ T →
          ‖Thm4.dirPoly a c₁ c₂ P χ (Thm4.half t)‖ <
            Real.sqrt P * (q : ℝ) ^ (-(1 / (16 * (g : ℝ)))) := by
  obtain ⟨K, C₀, hC₀, hcount⟩ := lemma34_large_character_count_power B c₁ c₂ hc₁ hc₂ g hg
  have hc₂0 : 0 < c₂ := hc₁.trans hc₂
  refine ⟨K, C₀ * (1 + c₂ ^ g), by positivity, ?_⟩
  intro q _ a ha P T hP hT hsize
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hP0 : 0 < P := by linarith
  have hgR : 0 < (g : ℝ) := by exact_mod_cast hg
  let s : ℝ := -(1 / (16 * (g : ℝ)))
  let V := Real.sqrt P * (q : ℝ) ^ s
  have hV : 0 < V := by dsimp [V]; positivity
  obtain ⟨D, hD, hbound⟩ := hcount q a ha hP hT hV.le
  refine ⟨D, ?_, hD⟩
  have hVpow : V ^ (2 * g) = P ^ g * (q : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have hqExp : s * ((2 * g : ℕ) : ℝ) = -(1 / 8 : ℝ) := by
      dsimp [s]
      push_cast
      field_simp
      norm_num
    dsimp [V]
    rw [mul_pow, ← Real.rpow_mul_natCast hq.le, hqExp, pow_mul, Real.sq_sqrt hP0.le]
  rw [hVpow] at hbound
  have hbase : 0 ≤ (1 + Real.log P) ^ K :=
    Real.rpow_nonneg (by linarith [Real.log_nonneg (by linarith : 1 ≤ P)]) _
  have hQp : 0 < (q : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hq _
  have hscale : (q : ℝ) ^ (1 / 8 : ℝ) * (q : ℝ) ^ (-(1 / 8 : ℝ)) = 1 := by
    rw [← Real.rpow_add hq]
    norm_num
  apply (mul_le_mul_iff_left₀ (pow_pos hP0 g)).mp
  calc
    (D.card : ℝ) * P ^ g =
        ((D.card : ℝ) * (P ^ g * (q : ℝ) ^ (-(1 / 8 : ℝ)))) *
          (q : ℝ) ^ (1 / 8 : ℝ) := by
      have h := congrArg (fun r : ℝ => r * (P ^ g * (D.card : ℝ))) hscale
      linear_combination -h
    _ ≤ (C₀ * ((q : ℝ) * (T + 1) + c₂ ^ g * P ^ g) * (1 + Real.log P) ^ K) *
        (q : ℝ) ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_right hbound hQp.le
    _ ≤ (C₀ * ((1 + c₂ ^ g) * P ^ g) * (1 + Real.log P) ^ K) *
        (q : ℝ) ^ (1 / 8 : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hQp.le
      apply mul_le_mul_of_nonneg_right _ hbase
      exact mul_le_mul_of_nonneg_left (by linarith) hC₀.le
    _ = _ := by ring

end LeanLab.BHP1997
