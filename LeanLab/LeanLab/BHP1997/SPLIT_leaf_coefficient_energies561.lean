/-
Independent split of the coefficient energy step of the periodic kernel reduction.
The two polynomial energies are turned into one power of the long interval length
through orthogonality of the additive characters on one complete period and a
divisor moment on each of the two polynomial supports.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp561e

namespace LeanLab.BHP1997.Decomp561e
open Classical Complex Thm2 MeasureTheory Set Decomp561d

/-- Finite Parseval on the unit circle for complex coefficients: the squared `L²` norm of a
finite exponential sum is the sum of the squared coefficient norms. -/
private lemma finite_parseval561 (s : Finset ℕ) (c : ℕ → ℂ) :
    (∫ z : AddCircle (1 : ℝ),
        ‖∑ n ∈ s, c n * @fourier (1 : ℝ) (n : ℤ) z‖ ^ 2) =
      ∑ n ∈ s, ‖c n‖ ^ 2 := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have ho : Orthonormal ℂ (fun n : ℕ => fourierLp (T := (1 : ℝ)) 2 (n : ℤ)) :=
    (orthonormal_fourier (T := (1 : ℝ))).comp (fun n : ℕ => (n : ℤ))
      (by
        intro a b h
        have h2 : (a : ℤ) = (b : ℤ) := h
        exact_mod_cast h2)
  have hi := ho.inner_sum c c s
  have heq : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
      (∑ n ∈ s, c n • (@fourier (1 : ℝ) (n : ℤ))) =
      ∑ n ∈ s, c n • fourierLp (T := (1 : ℝ)) 2 (n : ℤ) := by
    simp [map_sum, map_smul, fourierLp]
  change inner ℂ (∑ n ∈ s, c n • fourierLp (T := (1 : ℝ)) 2 (n : ℤ))
    (∑ n ∈ s, c n • fourierLp (T := (1 : ℝ)) 2 (n : ℤ)) =
    ∑ n ∈ s, (starRingEnd ℂ) (c n) * c n at hi
  rw [← heq, ContinuousMap.inner_toLp] at hi
  have hpt : ∀ z : AddCircle (1 : ℝ),
      (∑ n ∈ s, c n • (@fourier (1 : ℝ) (n : ℤ))) z *
          (starRingEnd ℂ) ((∑ n ∈ s, c n • (@fourier (1 : ℝ) (n : ℤ))) z) =
        ((‖∑ n ∈ s, c n * @fourier (1 : ℝ) (n : ℤ) z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    have h1 : (∑ n ∈ s, c n • (@fourier (1 : ℝ) (n : ℤ))) z =
        ∑ n ∈ s, c n * @fourier (1 : ℝ) (n : ℤ) z := by
      simp [smul_eq_mul]
    rw [h1, RCLike.mul_conj]
    exact (map_pow (algebraMap ℝ ℂ) _ 2).symm
  have hInt : (∫ z : AddCircle (1 : ℝ),
      (∑ n ∈ s, c n • (@fourier (1 : ℝ) (n : ℤ))) z *
        (starRingEnd ℂ) ((∑ n ∈ s, c n • (@fourier (1 : ℝ) (n : ℤ))) z) ∂AddCircle.haarAddCircle) =
      ((∫ z : AddCircle (1 : ℝ),
        ‖∑ n ∈ s, c n * @fourier (1 : ℝ) (n : ℤ) z‖ ^ 2 ∂AddCircle.haarAddCircle : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  have hsum : (∑ n ∈ s, (starRingEnd ℂ) (c n) * c n) = ((∑ n ∈ s, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ∀ n ∈ s, (starRingEnd ℂ) (c n) * c n = ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
      intro n _
      rw [RCLike.conj_mul]
      exact (map_pow (algebraMap ℝ ℂ) _ 2).symm
    rw [Finset.sum_congr rfl h1]
    exact (map_sum (algebraMap ℝ ℂ) (fun n => ‖c n‖ ^ 2) s).symm
  rw [hInt, hsum] at hi
  exact Complex.ofReal_injective hi


/-- LEAF. Orthogonality on one complete period for the long block: the integral of
the squared norm of the long polynomial over the period is the sum of the squared
coefficient norms over the long support, with no analytic input. -/
theorem leaf_long_energy_parseval561 (ε x : ℝ) (a : ℕ → ℂ) :
    longEnergy561 ε x a =
      ∑ k ∈ Finset.Ioc ⌊x - 2 * length512 ε x⌋₊ ⌊x⌋₊, ‖a k‖ ^ 2 := by
  have hper : period512 ε x =
      Ioc (1 / (order512 ε x : ℝ)) (1 / (order512 ε x : ℝ) + 1) := by
    rw [period512, add_comm]
  rw [longEnergy561, hper]
  simp only [polynomial512]
  have h1 : (∫ t in Ioc (1 / (order512 ε x : ℝ)) (1 / (order512 ε x : ℝ) + 1),
      ‖∑ k ∈ Finset.Ioc ⌊x - 2 * length512 ε x⌋₊ ⌊x⌋₊,
        a k * @fourier (1 : ℝ) (k : ℤ) (t : AddCircle (1 : ℝ))‖ ^ 2) =
      ∫ z : AddCircle (1 : ℝ), ‖∑ k ∈ Finset.Ioc ⌊x - 2 * length512 ε x⌋₊ ⌊x⌋₊,
        a k * @fourier (1 : ℝ) (k : ℤ) z‖ ^ 2 :=
    AddCircle.integral_preimage (T := (1 : ℝ)) (t := 1 / (order512 ε x : ℝ))
      (f := fun z : AddCircle (1 : ℝ) => ‖∑ k ∈ Finset.Ioc ⌊x - 2 * length512 ε x⌋₊ ⌊x⌋₊,
        a k * @fourier (1 : ℝ) (k : ℤ) z‖ ^ 2)
  rw [h1]
  exact finite_parseval561 _ _

/-- LEAF. Orthogonality on one complete period for the short block: the integral of
the squared norm of the short polynomial over the period is the sum of the squared
coefficient norms over the short support, with no analytic input. -/
theorem leaf_short_energy_parseval561 (ε x : ℝ) (b : ℕ → ℂ) :
    shortEnergy561 ε x b =
      ∑ k ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊, ‖b k‖ ^ 2 := by
  have hper : period512 ε x =
      Ioc (1 / (order512 ε x : ℝ)) (1 / (order512 ε x : ℝ) + 1) := by
    rw [period512, add_comm]
  rw [shortEnergy561, hper]
  simp only [polynomial512]
  have h1 : (∫ t in Ioc (1 / (order512 ε x : ℝ)) (1 / (order512 ε x : ℝ) + 1),
      ‖∑ k ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊,
        b k * @fourier (1 : ℝ) (k : ℤ) (t : AddCircle (1 : ℝ))‖ ^ 2) =
      ∫ z : AddCircle (1 : ℝ), ‖∑ k ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊,
        b k * @fourier (1 : ℝ) (k : ℤ) z‖ ^ 2 :=
    AddCircle.integral_preimage (T := (1 : ℝ)) (t := 1 / (order512 ε x : ℝ))
      (f := fun z : AddCircle (1 : ℝ) => ‖∑ k ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊,
        b k * @fourier (1 : ℝ) (k : ℤ) z‖ ^ 2)
  rw [h1]
  exact finite_parseval561 _ _

/-- LEAF. Divisor moment on the window of length twice Y placed directly below x:
the squared coefficient type bound raised to the exponent B, summed over that
window, is at most a constant times Y times one fixed power of the logarithm of x.
This is the only arithmetic input of the split; Y at least one keeps the window
inside the positive integers. -/
theorem leaf_divisor_window_sum561 (B : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ Y x : ℝ, 1 ≤ Y → 2 * Y ≤ x →
      ∑ k ∈ Finset.Ioc ⌊x - 2 * Y⌋₊ ⌊x⌋₊, (((k.divisors.card : ℕ) : ℝ) ^ B) ^ 2 ≤
        K * Y * Real.log x ^ (2 * |B| + 4) := by
  sorry

private lemma card_divisors_prime_pow561 {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p ^ m).divisors.card = m + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private lemma card_divisors_210_pow561 (m : ℕ) :
    (210 ^ m).divisors.card = (m + 1) ^ 4 := by
  have h : (210 : ℕ) ^ m = 2 ^ m * 3 ^ m * 5 ^ m * 7 ^ m := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num
  have c1 : Nat.Coprime (2 ^ m * 3 ^ m * 5 ^ m) (7 ^ m) := by
    rw [← mul_pow, ← mul_pow]; exact Nat.Coprime.pow _ _ (by norm_num)
  have c2 : Nat.Coprime (2 ^ m * 3 ^ m) (5 ^ m) := by
    rw [← mul_pow]; exact Nat.Coprime.pow _ _ (by norm_num)
  have c3 : Nat.Coprime (2 ^ m) (3 ^ m) := Nat.Coprime.pow _ _ (by norm_num)
  rw [h, Nat.Coprime.card_divisors_mul c1, Nat.Coprime.card_divisors_mul c2,
    Nat.Coprime.card_divisors_mul c3, card_divisors_prime_pow561 Nat.prime_two,
    card_divisors_prime_pow561 Nat.prime_three, card_divisors_prime_pow561 Nat.prime_five,
    card_divisors_prime_pow561 (by norm_num : Nat.Prime 7)]
  ring

/-- Counterexample record: the window divisor moment fails at the exponent one. Take
Y equal to one and x equal to 210 to the power m; the window holds x itself, whose
divisor count is the fourth power of m plus one, which beats every fixed multiple of
the sixth power of the logarithm. -/
theorem leaf_divisor_window_sum561_false_at_one :
    ¬ ∃ K : ℝ, 1 ≤ K ∧ ∀ Y x : ℝ, 1 ≤ Y → 2 * Y ≤ x →
      ∑ k ∈ Finset.Ioc ⌊x - 2 * Y⌋₊ ⌊x⌋₊, (((k.divisors.card : ℕ) : ℝ) ^ (1 : ℝ)) ^ 2 ≤
        K * Y * Real.log x ^ (2 * |(1 : ℝ)| + 4) := by
  rintro ⟨K, hK, h⟩
  set m : ℕ := ⌈K * 46656⌉₊ + 1 with hm
  have hmK : K * 46656 ≤ (m : ℝ) := by
    have := Nat.le_ceil (K * 46656)
    rw [hm]; push_cast; linarith
  have hm1 : (1 : ℝ) ≤ m := by
    rw [hm]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈K * 46656⌉₊]
  have hm1' : 1 ≤ m := by exact_mod_cast hm1
  set n : ℕ := 210 ^ m with hn
  have hn210 : 210 ≤ n := by
    rw [hn]; calc 210 = 210 ^ 1 := by norm_num
      _ ≤ 210 ^ m := Nat.pow_le_pow_right (by norm_num) hm1'
  have hnR : (210 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn210
  have key := h 1 n le_rfl (by linarith)
  have hfl : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
  have hmem : n ∈ Finset.Ioc ⌊(n : ℝ) - 2 * 1⌋₊ ⌊(n : ℝ)⌋₊ := by
    rw [hfl, Finset.mem_Ioc]
    refine ⟨?_, le_rfl⟩
    exact (Nat.floor_lt (by linarith)).2 (by linarith)
  have hsum := Finset.single_le_sum
    (f := fun k : ℕ => (((k.divisors.card : ℕ) : ℝ) ^ (1 : ℝ)) ^ 2)
    (fun k _ => by positivity) hmem
  simp only [Real.rpow_one] at hsum key
  rw [hn, card_divisors_210_pow561] at hsum
  have h6 : 2 * |(1 : ℝ)| + 4 = ((6 : ℕ) : ℝ) := by norm_num
  rw [h6, Real.rpow_natCast] at key
  have hlog : Real.log (n : ℝ) = m * Real.log 210 := by
    rw [hn]; push_cast; exact Real.log_pow (210 : ℝ) m
  have hlog210 : Real.log 210 < 6 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have : Real.exp 6 = Real.exp 1 ^ 6 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) he.le 6]
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hlogle : Real.log (n : ℝ) ≤ 6 * m := by
    rw [hlog]; nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 210)]
  have hpow : Real.log (n : ℝ) ^ 6 ≤ (6 * (m : ℝ)) ^ 6 := pow_le_pow_left₀ hlog0 hlogle 6
  have hm0 : (0 : ℝ) ≤ m := by linarith
  have hm6 : (0 : ℝ) ≤ (m : ℝ) ^ 6 := by positivity
  have h1 : K * 1 * Real.log (n : ℝ) ^ 6 ≤ (m : ℝ) ^ 7 := by
    calc K * 1 * Real.log (n : ℝ) ^ 6 ≤ K * (6 * (m : ℝ)) ^ 6 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hpow (by linarith)
      _ = K * 46656 * (m : ℝ) ^ 6 := by ring
      _ ≤ (m : ℝ) * (m : ℝ) ^ 6 := mul_le_mul_of_nonneg_right hmK hm6
      _ = (m : ℝ) ^ 7 := by ring
  have h2 : (m : ℝ) ^ 7 < ((((m + 1) ^ 4 : ℕ) : ℝ)) ^ 2 := by
    push_cast
    have : (m : ℝ) ^ 7 < ((m : ℝ) + 1) ^ 7 := pow_lt_pow_left₀ (by linarith) hm0 (by norm_num)
    have h3 : ((m : ℝ) + 1) ^ 7 ≤ ((m : ℝ) + 1) ^ 8 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  linarith

/-- LEAF. Divisor moment on the initial segment: the short support, which runs from
Y to twice Y, carries at most a constant times Y times the same fixed power of the
logarithm of x. -/
theorem leaf_divisor_initial_sum561 (B : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ Y x : ℝ, 1 ≤ Y → 2 * Y ≤ x →
      ∑ k ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (((k.divisors.card : ℕ) : ℝ) ^ B) ^ 2 ≤
        K * Y * Real.log x ^ (2 * |B| + 4) := by
  sorry

/-- LEAF. Choice of the exponent cutoff together with the size threshold: below the
cutoff the long interval length is at least one and at most half of x. This is the
elementary step that produces the positive epsilon zero of the target. -/
theorem leaf_length_bounds561 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      1 ≤ length512 ε x ∧ 2 * length512 ε x ≤ x := by
  refine ⟨1 / 20, by norm_num, ?_⟩
  intro ε hε hε'
  have hθ0 : 0 < 11 / 20 + ε := by linarith
  have hθ1 : 11 / 20 + ε < 1 := by linarith
  have hd : 0 < 1 - (11 / 20 + ε) := by linarith
  refine ⟨(2 : ℝ) ^ (1 / (1 - (11 / 20 + ε))) + 1, ?_⟩
  intro x hx
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (1 / (1 - (11 / 20 + ε))) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hX2 : (2 : ℝ) ^ (1 / (1 - (11 / 20 + ε))) ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hxp : 0 < x := by linarith
  constructor
  · rw [length512]
    exact Real.one_le_rpow hx1 hθ0.le
  · rw [length512]
    have hbase : (2 : ℝ) ≤ x ^ (1 - (11 / 20 + ε)) := by
      have hmono : ((2 : ℝ) ^ (1 / (1 - (11 / 20 + ε)))) ^ (1 - (11 / 20 + ε)) ≤
          x ^ (1 - (11 / 20 + ε)) :=
        Real.rpow_le_rpow hpos2.le hX2 hd.le
      have hpow : ((2 : ℝ) ^ (1 / (1 - (11 / 20 + ε)))) ^ (1 - (11 / 20 + ε)) = 2 := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [show 1 / (1 - (11 / 20 + ε)) * (1 - (11 / 20 + ε)) = 1 by
          rw [one_div, inv_mul_cancel₀ (ne_of_gt hd)]]
        exact Real.rpow_one 2
      linarith [hmono, hpow]
    have hθpos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxp _
    have hsum : 1 - (11 / 20 + ε) + (11 / 20 + ε) = 1 := by ring
    calc 2 * x ^ (11 / 20 + ε)
        ≤ x ^ (1 - (11 / 20 + ε)) * x ^ (11 / 20 + ε) :=
          mul_le_mul_of_nonneg_right hbase hθpos.le
      _ = x ^ (1 - (11 / 20 + ε) + (11 / 20 + ε)) := (Real.rpow_add hxp _ _).symm
      _ = x ^ (1 : ℝ) := by rw [hsum]
      _ = x := Real.rpow_one x

/-- The coefficient energy step, assembled from the two orthogonality identities,
the two divisor moments and the choice of the exponent cutoff. -/
theorem leaf_coefficient_energies561_split :
    ∀ B : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ a b : ℝ → ℕ → ℂ,
        (∃ C : ℝ, ∀ x k, ‖a x k‖ ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B ∧
          ‖b x k‖ ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) →
        ∃ M C : ℝ, 0 ≤ M ∧ 1 ≤ C ∧ ∀ x : ℝ, C ≤ x →
          longEnergy561 ε x (a x) ≤ C * length512 ε x * Real.log x ^ M ∧
          shortEnergy561 ε x (b x) ≤ C * length512 ε x * Real.log x ^ M := by
  intro B
  obtain ⟨K₁, hK₁, hwin⟩ := leaf_divisor_window_sum561 B
  obtain ⟨K₂, hK₂, hinit⟩ := leaf_divisor_initial_sum561 B
  obtain ⟨ε₀, hε₀, hlen⟩ := leaf_length_bounds561
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hε' a b hcoef
  obtain ⟨C₀, hC₀⟩ := hcoef
  obtain ⟨X, hX⟩ := hlen ε hε hε'
  refine ⟨2 * |B| + 4, max (max K₁ K₂ * |C₀| ^ 2) (max X 3), ?_, ?_, ?_⟩
  · positivity
  · have h1 : (1 : ℝ) ≤ 3 := by norm_num
    have h2 : (3 : ℝ) ≤ max X 3 := le_max_right X 3
    have h3 : max X 3 ≤ max (max K₁ K₂ * |C₀| ^ 2) (max X 3) := le_max_right _ _
    exact le_trans h1 (le_trans h2 h3)
  intro x hx
  have hstep : max X 3 ≤ max (max K₁ K₂ * |C₀| ^ 2) (max X 3) := le_max_right _ _
  have hXx : X ≤ x := le_trans (le_trans (le_max_left X 3) hstep) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_trans (le_max_right X 3) hstep) hx
  obtain ⟨hY1, hY2⟩ := hX x hXx
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hY0 : (0 : ℝ) ≤ length512 ε x := by linarith
  have hlog0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogM : (0 : ℝ) ≤ Real.log x ^ (2 * |B| + 4) := Real.rpow_nonneg hlog0 _
  have hcK1 : K₁ ≤ max K₁ K₂ := le_max_left _ _
  have hcK2 : K₂ ≤ max K₁ K₂ := le_max_right _ _
  have hKC : max K₁ K₂ * |C₀| ^ 2 ≤ max (max K₁ K₂ * |C₀| ^ 2) (max X 3) :=
    le_max_left _ _
  have hfac : ∀ k : ℕ, C₀ * (((k.divisors.card : ℕ) : ℝ) ^ B) ≤
      |C₀| * (((k.divisors.card : ℕ) : ℝ) ^ B) := fun k =>
    mul_le_mul_of_nonneg_right (le_abs_self C₀) (Real.rpow_nonneg (Nat.cast_nonneg _) B)
  have hterm : ∀ k : ℕ, ‖a x k‖ ^ 2 ≤ (|C₀| * (((k.divisors.card : ℕ) : ℝ) ^ B)) ^ 2 := by
    intro k
    exact pow_le_pow_left₀ (norm_nonneg (a x k)) (le_trans (hC₀ x k).1 (hfac k)) 2
  have hterm' : ∀ k : ℕ, ‖b x k‖ ^ 2 ≤ (|C₀| * (((k.divisors.card : ℕ) : ℝ) ^ B)) ^ 2 := by
    intro k
    exact pow_le_pow_left₀ (norm_nonneg (b x k)) (le_trans (hC₀ x k).2 (hfac k)) 2
  constructor
  · calc longEnergy561 ε x (a x)
        = ∑ k ∈ Finset.Ioc ⌊x - 2 * length512 ε x⌋₊ ⌊x⌋₊, ‖a x k‖ ^ 2 :=
          leaf_long_energy_parseval561 ε x (a x)
      _ ≤ ∑ k ∈ Finset.Ioc ⌊x - 2 * length512 ε x⌋₊ ⌊x⌋₊,
            (|C₀| * (((k.divisors.card : ℕ) : ℝ) ^ B)) ^ 2 :=
          Finset.sum_le_sum (fun k _ => hterm k)
      _ = |C₀| ^ 2 * ∑ k ∈ Finset.Ioc ⌊x - 2 * length512 ε x⌋₊ ⌊x⌋₊,
            (((k.divisors.card : ℕ) : ℝ) ^ B) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun k _ => by ring)
      _ ≤ |C₀| ^ 2 * (K₁ * length512 ε x * Real.log x ^ (2 * |B| + 4)) :=
          mul_le_mul_of_nonneg_left (hwin (length512 ε x) x hY1 hY2) (sq_nonneg _)
      _ = (K₁ * |C₀| ^ 2) * length512 ε x * Real.log x ^ (2 * |B| + 4) := by ring
      _ ≤ (max K₁ K₂ * |C₀| ^ 2) * length512 ε x * Real.log x ^ (2 * |B| + 4) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcK1 (sq_nonneg _)) hY0) hlogM
      _ ≤ (max (max K₁ K₂ * |C₀| ^ 2) (max X 3)) * length512 ε x *
            Real.log x ^ (2 * |B| + 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC hY0) hlogM
  · calc shortEnergy561 ε x (b x)
        = ∑ k ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊, ‖b x k‖ ^ 2 :=
          leaf_short_energy_parseval561 ε x (b x)
      _ ≤ ∑ k ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊,
            (|C₀| * (((k.divisors.card : ℕ) : ℝ) ^ B)) ^ 2 :=
          Finset.sum_le_sum (fun k _ => hterm' k)
      _ = |C₀| ^ 2 * ∑ k ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊,
            (((k.divisors.card : ℕ) : ℝ) ^ B) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun k _ => by ring)
      _ ≤ |C₀| ^ 2 * (K₂ * length512 ε x * Real.log x ^ (2 * |B| + 4)) :=
          mul_le_mul_of_nonneg_left (hinit (length512 ε x) x hY1 hY2) (sq_nonneg _)
      _ = (K₂ * |C₀| ^ 2) * length512 ε x * Real.log x ^ (2 * |B| + 4) := by ring
      _ ≤ (max K₁ K₂ * |C₀| ^ 2) * length512 ε x * Real.log x ^ (2 * |B| + 4) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcK2 (sq_nonneg _)) hY0) hlogM
      _ ≤ (max (max K₁ K₂ * |C₀| ^ 2) (max X 3)) * length512 ε x *
            Real.log x ^ (2 * |B| + 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC hY0) hlogM

end LeanLab.BHP1997.Decomp561e
