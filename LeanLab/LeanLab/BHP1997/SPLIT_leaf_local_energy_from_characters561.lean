/-
Split of the rational arc local energy leaf for BHP1997 Decomp561d.
Three leaves: the short variable coefficient moment, the rational arc term
bound and the Farey window covering. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp561d
import LeanLab.BHP1997.Route512Moment

namespace LeanLab.BHP1997.Decomp561d
open Classical Complex Thm2 MeasureTheory Set
open scoped ComplexConjugate

private theorem divisor_pow_sum_le_c431x6178 (k N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, ((d.divisors.card : ℕ) : ℝ) ^ k
      ≤ (N : ℝ) * (1 + Real.log N) ^ (2 ^ k) := by
  have h := LeanLab.BHP1997.Route512.harmonic_divisor_pow_sum512m k N
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hN)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun d hd => ?_)
  rw [Finset.mem_Icc] at hd
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd.1
  have hdN : (d:ℝ) ≤ N := by exact_mod_cast hd.2
  have hp : (0:ℝ) ≤ ((d.divisors.card : ℕ) : ℝ) ^ k := by positivity
  rw [mul_div_assoc', le_div_iff₀ hd0]
  nlinarith

/-- LEAF. The short variable coefficient moment. From the divisor bound on b,
the sum over the short support Ioc floor Y floor 2Y of the squared coefficients
is at most a constant times Y times a fixed power of log Y. OPEN. -/
theorem leaf_short_variable_moment561 (B : ℝ) :
    ∃ c C : ℝ, ∀ Y : ℝ, C ≤ Y →
      ∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, ((m.divisors.card : ℕ) : ℝ) ^ (2 * B) ≤
        C * Y * Real.log Y ^ c := by
  set k : ℕ := ⌈2 * B⌉₊ with hk
  refine ⟨((2 ^ k : ℕ) : ℝ), max 3 (2 * 3 ^ (2 ^ k)), fun Y hY => ?_⟩
  have hY3 : (3:ℝ) ≤ Y := le_trans (le_max_left _ _) hY
  have hC2 : (2:ℝ) * 3 ^ (2 ^ k) ≤ max 3 (2 * 3 ^ (2 ^ k)) := le_max_right _ _
  have hY0 : (0:ℝ) < Y := by linarith
  have hlogY : (1:ℝ) ≤ Real.log Y := by
    rw [Real.le_log_iff_exp_le hY0]
    have := Real.exp_one_lt_d9
    linarith
  set N : ℕ := ⌊2 * Y⌋₊ with hN
  have hN1 : 1 ≤ N := by
    rw [hN]; apply Nat.le_floor; push_cast; linarith
  have hNle : (N:ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN1
  have hlogN : Real.log N ≤ Real.log 2 + Real.log Y := by
    rw [← Real.log_mul (by norm_num) hY0.ne']
    exact Real.log_le_log hN0 hNle
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hterm : ∀ m ∈ Finset.Ioc ⌊Y⌋₊ N,
      ((m.divisors.card : ℕ) : ℝ) ^ (2 * B) ≤ ((m.divisors.card : ℕ) : ℝ) ^ k := by
    intro m hm
    have hm0 : m ≠ 0 := by
      rw [Finset.mem_Ioc] at hm; omega
    have h1 : (1:ℝ) ≤ ((m.divisors.card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm0⟩
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil _)
  have hsub : Finset.Ioc ⌊Y⌋₊ N ⊆ Finset.Icc 1 N := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    rw [Finset.mem_Icc]
    omega
  have hpow : (1 + Real.log N) ^ (2 ^ k) ≤ (3 * Real.log Y) ^ (2 ^ k) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hLp : (0:ℝ) ≤ Real.log Y ^ (2 ^ k) := by positivity
  calc ∑ m ∈ Finset.Ioc ⌊Y⌋₊ N, ((m.divisors.card : ℕ) : ℝ) ^ (2 * B)
      ≤ ∑ m ∈ Finset.Ioc ⌊Y⌋₊ N, ((m.divisors.card : ℕ) : ℝ) ^ k := Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ Finset.Icc 1 N, ((m.divisors.card : ℕ) : ℝ) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)
    _ ≤ (N : ℝ) * (1 + Real.log N) ^ (2 ^ k) := divisor_pow_sum_le_c431x6178 k N
    _ ≤ (2 * Y) * (3 * Real.log Y) ^ (2 ^ k) :=
        mul_le_mul hNle hpow (by positivity) (by linarith)
    _ = (2 * 3 ^ (2 ^ k)) * (Y * Real.log Y ^ (2 ^ k)) := by rw [mul_pow]; ring
    _ ≤ max 3 (2 * 3 ^ (2 ^ k)) * (Y * Real.log Y ^ (2 ^ k)) :=
        mul_le_mul_of_nonneg_right hC2 (mul_nonneg hY0.le hLp)
    _ = max 3 (2 * 3 ^ (2 ^ k)) * Y * Real.log Y ^ (((2 ^ k : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast]; ring

private theorem principal_small_real_c431x6178 (cn v φ q Y P w : ℝ) (hcn : 0 ≤ cn) (hcv : cn ≤ |v|)
    (hφ : 1 ≤ φ) (hq : 0 ≤ q) (hqP : q ≤ P) (hP : 0 < P) (hY : 0 ≤ Y)
    (hwP : 1 ≤ w * P) :
    2 * (cn ^ 2 / φ ^ 2) * (q * Y / (2 * P ^ 2)) ≤ v ^ 2 * Y * w := by
  have hcv2 : cn ^ 2 ≤ v ^ 2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ hcn hcv 2
  have hφ2 : (1:ℝ) ≤ φ ^ 2 := by nlinarith
  have h1 : cn ^ 2 / φ ^ 2 ≤ v ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hφ2)]
  have h2 : q * Y / (2 * P ^ 2) ≤ Y * w / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : q ≤ w * P ^ 2 := by nlinarith [mul_nonneg hP.le (sub_nonneg.mpr hwP)]
    nlinarith [mul_le_mul_of_nonneg_right h3 hY]
  have h0 : 0 ≤ q * Y / (2 * P ^ 2) := div_nonneg (mul_nonneg hq hY) (by positivity)
  have := mul_le_mul h1 h2 h0 (sq_nonneg v)
  linarith

private theorem principal_large_real_c431x6178 (cn v φ q lg l Y P w cJ : ℝ) (hcn : 0 ≤ cn) (hcv : cn ≤ |v|)
    (hφ : 0 < φ) (hqφ : q ≤ φ * lg) (hlg : lg ≤ 3 * l) (hP : 0 < P) (hPq : P ≤ q)
    (hcJ0 : 0 ≤ cJ) (hcJ : cJ ≤ 2 * Y) (hw : 0 ≤ w) (hlw : l ^ 2 ≤ w * P ^ 2) :
    2 * (cn ^ 2 / φ ^ 2) * cJ ≤ 36 * v ^ 2 * Y * w := by
  have hcv2 : cn ^ 2 ≤ v ^ 2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ hcn hcv 2
  have hPφ : P ≤ 3 * l * φ := by nlinarith [mul_le_mul_of_nonneg_left hlg hφ.le]
  have h1 : P ^ 2 ≤ (3 * l * φ) ^ 2 := pow_le_pow_left₀ hP.le hPφ 2
  have h2 : 1 ≤ 9 * w * φ ^ 2 := by
    have h3 : 1 * P ^ 2 ≤ (9 * w * φ ^ 2) * P ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hlw (sq_nonneg φ)]
    exact le_of_mul_le_mul_right h3 (pow_pos hP 2)
  have h4 : cn ^ 2 / φ ^ 2 ≤ 9 * v ^ 2 * w := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg v)]
  have h5 : 0 ≤ 9 * v ^ 2 * w := by positivity
  have := mul_le_mul h4 hcJ hcJ0 h5
  linarith

private theorem exceptional_real_c431x6178 (cn v φ q lg l Y w cJ cE C5 e4 S S2 lc : ℝ)
    (hcn : 0 ≤ cn) (hcv : cn ≤ |v|) (hφ : 0 < φ) (hq : 0 < q) (hqφ : q ≤ φ * lg)
    (hlg : lg ≤ 3 * l) (hcJ0 : 0 ≤ cJ) (hcJ : cJ ≤ 2 * Y) (hY : 0 ≤ Y)
    (hE : cE ^ 2 ≤ C5 ^ 2 * q * e4) (he4 : 0 ≤ e4) (hS : 0 ≤ S) (hS2 : S2 ≤ S * Y * lc)
    (hS20 : 0 ≤ S2) (hlc : 1 ≤ lc) (hw : l ^ 2 * e4 * lc ≤ w) :
    4 * (q / φ ^ 2) * cE ^ 2 * (2 * S2 + 2 * cJ * cn ^ 2) ≤
      36 * C5 ^ 2 * (2 * S + 4 * v ^ 2) * Y * w := by
  have hcv2 : cn ^ 2 ≤ v ^ 2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ hcn hcv 2
  have hr : q / φ ≤ 3 * l := by
    rw [div_le_iff₀ hφ]; nlinarith [mul_le_mul_of_nonneg_left hlg hφ.le]
  have hr0 : 0 ≤ q / φ := div_nonneg hq.le hφ.le
  have hr2 : (q / φ) ^ 2 ≤ 9 * l ^ 2 := by
    have := pow_le_pow_left₀ hr0 hr 2; linarith
  have hin : 2 * S2 + 2 * cJ * cn ^ 2 ≤ (2 * S + 4 * v ^ 2) * Y * lc := by
    have h1 : cJ * cn ^ 2 ≤ 2 * Y * v ^ 2 := mul_le_mul hcJ hcv2 (sq_nonneg _) (by linarith)
    have h2 : Y * v ^ 2 ≤ Y * v ^ 2 * lc :=
      le_mul_of_one_le_right (mul_nonneg hY (sq_nonneg _)) hlc
    linarith
  have hin0 : 0 ≤ 2 * S2 + 2 * cJ * cn ^ 2 := by
    have := mul_nonneg hcJ0 (sq_nonneg cn); linarith
  have hqφ0 : 0 ≤ 4 * (q / φ ^ 2) := by
    have := div_nonneg hq.le (sq_nonneg φ); linarith
  have hC5e : 0 ≤ C5 ^ 2 * e4 := mul_nonneg (sq_nonneg _) he4
  have hout : 4 * (q / φ ^ 2) * cE ^ 2 ≤ 36 * l ^ 2 * C5 ^ 2 * e4 := by
    have h1 : 4 * (q / φ ^ 2) * cE ^ 2 ≤ 4 * (q / φ ^ 2) * (C5 ^ 2 * q * e4) :=
      mul_le_mul_of_nonneg_left hE hqφ0
    have h2 : 4 * (q / φ ^ 2) * (C5 ^ 2 * q * e4) = (q / φ) ^ 2 * (4 * (C5 ^ 2 * e4)) := by
      field_simp
    have h3 : (q / φ) ^ 2 * (4 * (C5 ^ 2 * e4)) ≤ (9 * l ^ 2) * (4 * (C5 ^ 2 * e4)) :=
      mul_le_mul_of_nonneg_right hr2 (by linarith)
    linarith
  have hout0 : 0 ≤ 36 * l ^ 2 * C5 ^ 2 * e4 := by
    have := mul_nonneg (sq_nonneg l) hC5e; linarith
  have hK0 : 0 ≤ 36 * C5 ^ 2 * (2 * S + 4 * v ^ 2) * Y := by
    have h1 : 0 ≤ 2 * S + 4 * v ^ 2 := by have := sq_nonneg v; linarith
    have := mul_nonneg (mul_nonneg (sq_nonneg C5) h1) hY; linarith
  calc 4 * (q / φ ^ 2) * cE ^ 2 * (2 * S2 + 2 * cJ * cn ^ 2)
      ≤ (36 * l ^ 2 * C5 ^ 2 * e4) * ((2 * S + 4 * v ^ 2) * Y * lc) :=
        mul_le_mul hout hin hin0 hout0
    _ = 36 * C5 ^ 2 * (2 * S + 4 * v ^ 2) * Y * (l ^ 2 * e4 * lc) := by ring
    _ ≤ 36 * C5 ^ 2 * (2 * S + 4 * v ^ 2) * Y * w := mul_le_mul_of_nonneg_left hw hK0

private theorem complement_real_c431x6178 (φ q lg l Y w CE Cch eA : ℝ)
    (hφ : 0 < φ) (hq : 0 < q) (hqφ : q ≤ φ * lg) (hlg : lg ≤ 3 * l) (hY : 0 ≤ Y)
    (hCE : CE ≤ Cch * Y * eA) (heA : 0 ≤ eA) (hw : l * eA ≤ w) :
    4 * (q / φ) * CE ≤ 12 * |Cch| * Y * w := by
  have hr : q / φ ≤ 3 * l := by
    rw [div_le_iff₀ hφ]; nlinarith [mul_le_mul_of_nonneg_left hlg hφ.le]
  have hr0 : 0 ≤ q / φ := div_nonneg hq.le hφ.le
  have hYe : 0 ≤ Y * eA := mul_nonneg hY heA
  have h1 : CE ≤ |Cch| * (Y * eA) := by
    have := mul_le_mul_of_nonneg_right (le_abs_self Cch) hYe; linarith
  have h10 : 0 ≤ |Cch| * (Y * eA) := mul_nonneg (abs_nonneg _) hYe
  have h2 : 4 * (q / φ) * CE ≤ 4 * (q / φ) * (|Cch| * (Y * eA)) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : (q / φ) * (|Cch| * (Y * eA)) ≤ (3 * l) * (|Cch| * (Y * eA)) :=
    mul_le_mul_of_nonneg_right hr h10
  have h4 : (|Cch| * Y) * (l * eA) ≤ (|Cch| * Y) * w :=
    mul_le_mul_of_nonneg_left hw (mul_nonneg (abs_nonneg _) hY)
  linarith

private theorem prod_le_card_succ_mul_prod_pred_c431x6178 :
    ∀ (k : ℕ) (s : Finset ℕ), s.card = k → (∀ p ∈ s, 2 ≤ p) →
      ∏ p ∈ s, p ≤ (k + 1) * ∏ p ∈ s, (p - 1) := by
  intro k
  induction k with
  | zero =>
    intro s hs _
    rw [Finset.card_eq_zero] at hs
    subst hs
    simp
  | succ k ih =>
    intro s hs h2
    have hne : s.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨m, hmem, hmax⟩ : ∃ m, m ∈ s ∧ ∀ p ∈ s, p ≤ m :=
      ⟨s.max' hne, Finset.max'_mem s hne, fun p hp => Finset.le_max' s p hp⟩
    have hsub : s ⊆ Finset.Icc 2 m := by
      intro p hp
      rw [Finset.mem_Icc]
      exact ⟨h2 p hp, hmax p hp⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc, hs] at hcard
    have hm2 : 2 ≤ m := h2 m hmem
    have hmk : k + 2 ≤ m := by omega
    have hec : (s.erase m).card = k := by
      rw [Finset.card_erase_of_mem hmem, hs]; rfl
    have ih' := ih (s.erase m) hec (fun p hp => h2 p (Finset.mem_of_mem_erase hp))
    rw [← Finset.mul_prod_erase s (fun p => p) hmem,
      ← Finset.mul_prod_erase s (fun p => p - 1) hmem]
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    calc (d + 1) * ∏ p ∈ s.erase (d + 1), p
        ≤ (d + 1) * ((k + 1) * ∏ p ∈ s.erase (d + 1), (p - 1)) :=
          Nat.mul_le_mul_left _ ih'
      _ = ((d + 1) * (k + 1)) * ∏ p ∈ s.erase (d + 1), (p - 1) := by ring
      _ ≤ ((k + 1 + 1) * d) * ∏ p ∈ s.erase (d + 1), (p - 1) := by
          apply Nat.mul_le_mul_right
          nlinarith
      _ = (k + 1 + 1) * (d * ∏ p ∈ s.erase (d + 1), (p - 1)) := by ring

private theorem totient_ratio_c431x6178 (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) ≤ (q.totient : ℝ) * (1 + Real.logb 2 q) := by
  have hkey := prod_le_card_succ_mul_prod_pred_c431x6178 q.primeFactors.card q.primeFactors rfl
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have htot := Nat.totient_mul_prod_primeFactors q
  have hPpos : 0 < ∏ p ∈ q.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hnat : q ≤ q.totient * (q.primeFactors.card + 1) := by
    apply Nat.le_of_mul_le_mul_right _ hPpos
    calc q * ∏ p ∈ q.primeFactors, p
        ≤ q * ((q.primeFactors.card + 1) * ∏ p ∈ q.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ hkey
      _ = (q.primeFactors.card + 1) * (q * ∏ p ∈ q.primeFactors, (p - 1)) := by ring
      _ = (q.primeFactors.card + 1) * (q.totient * ∏ p ∈ q.primeFactors, p) := by rw [htot]
      _ = q.totient * (q.primeFactors.card + 1) * ∏ p ∈ q.primeFactors, p := by ring
  have hpow : 2 ^ q.primeFactors.card ≤ q := by
    calc 2 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p :=
          Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hlog : (q.primeFactors.card : ℝ) ≤ Real.logb 2 q := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hq), Real.rpow_natCast]
    exact_mod_cast hpow
  have hnatR : (q : ℝ) ≤ (q.totient : ℝ) * ((q.primeFactors.card : ℝ) + 1) := by
    exact_mod_cast hnat
  calc (q : ℝ) ≤ (q.totient : ℝ) * ((q.primeFactors.card : ℝ) + 1) := hnatR
    _ ≤ (q.totient : ℝ) * (1 + Real.logb 2 q) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        linarith

/-- LEAF. The rational arc term bound. With the exceptional cardinality, the
coefficient energy and the complementary character energy bounds, every
modulus at most the Farey order has its principal, exceptional and
complementary character arc contribution bounded by a uniform constant times
length times a fixed power of log x. OPEN. -/
theorem leaf_arc_sum_fixed561 (ε D L A c x v S C5 Cch : ℝ) (b : ℕ → ℂ)
    (E : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hε : 0 < ε) (he : ε < 1 / 100) (hD : L / 2 + 2 ≤ D) (hL : 0 < L) (hc : 0 ≤ c)
    (hA1 : 2 + c + L ≤ 4 * A) (hA2 : L + 1 ≤ A) (hx1 : 1 < x) (hl : 2 ≤ Real.log x)
    (hS : 0 ≤ S)
    (hS2 : ∑ m ∈ support561 (length512 ε x), ‖b m‖ ^ 2 ≤
      S * length512 ε x * Real.log x ^ c)
    (h5 : ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      ((E q).card : ℝ) ≤ C5 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A))
    (hch : ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      characterEnergy561 (length512 ε x) ((q : ℝ) * order512 ε x) b v q (E q) ≤
        Cch * length512 ε x * Real.log x ^ (-A)) :
    ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      2 * (‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ^ 2 / (q.totient : ℝ) ^ 2) *
          (if q ≤ ⌊Real.log x ^ (2 * D)⌋₊ then
            (q : ℝ) * length512 ε x / (2 * Real.log x ^ (4 * D))
           else ((support561 (length512 ε x)).card : ℝ)) +
        4 * ((q : ℝ) / (q.totient : ℝ) ^ 2) * ((E q).card : ℝ) ^ 2 *
          (2 * ∑ m ∈ support561 (length512 ε x), ‖b m‖ ^ 2 +
            2 * ((support561 (length512 ε x)).card : ℝ) *
              ‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ^ 2) +
        4 * ((q : ℝ) / (q.totient : ℝ)) *
          characterEnergy561 (length512 ε x) ((q : ℝ) * order512 ε x) b v q (E q)
        ≤ (36 * v ^ 2 + 36 * C5 ^ 2 * (2 * S + 4 * v ^ 2) + 12 * |Cch|) *
            length512 ε x * Real.log x ^ (-L) := by
  intro q hq1 hqQ
  have hx0 : 0 < x := by linarith
  have hθ : (order512 ε x : ℝ) ≤ x := by
    unfold order512 length512
    refine le_trans (Nat.floor_le (by positivity)) ?_
    rw [← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le]
    refine le_trans (half_le_self (Real.rpow_nonneg hx0.le _)) ?_
    exact (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num; nlinarith)).trans_eq
      (Real.rpow_one x)
  have hlogY : Real.log (length512 ε x) = (11 / 20 + ε) * Real.log x := by
    unfold length512; exact Real.log_rpow hx0 _
  have hY1 : 1 ≤ length512 ε x := by
    unfold length512; exact Real.one_le_rpow hx1.le (by linarith)
  have hch' := hch q hq1 hqQ
  have hE := h5 q hq1 hqQ
  generalize characterEnergy561 (length512 ε x) ((q : ℝ) * order512 ε x) b v q (E q)
    = CE at hch' ⊢
  have hcJ : ((support561 (length512 ε x)).card : ℝ) ≤ 2 * length512 ε x := by
    unfold support561; rw [Nat.card_Ioc]
    refine le_trans ?_ (Nat.floor_le (by linarith))
    exact_mod_cast Nat.sub_le _ _
  have hS20 : 0 ≤ ∑ m ∈ support561 (length512 ε x), ‖b m‖ ^ 2 :=
    Finset.sum_nonneg (fun m _ => sq_nonneg _)
  generalize ∑ m ∈ support561 (length512 ε x), ‖b m‖ ^ 2 = S2 at hS2 hS20 ⊢
  have hcJ0 : (0:ℝ) ≤ ((support561 (length512 ε x)).card : ℝ) := Nat.cast_nonneg _
  generalize ((support561 (length512 ε x)).card : ℝ) = cJ at hcJ hcJ0 ⊢
  have hlogY1 : 1 ≤ Real.log (length512 ε x) := by rw [hlogY]; nlinarith
  have hcn0 : 0 ≤ ‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ := norm_nonneg _
  have hcnv : ‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ≤ |v| := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact div_le_self (abs_nonneg _) (le_trans hlogY1 (le_abs_self _))
  generalize ‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ = cn at hcn0 hcnv ⊢
  have hY0 : 0 ≤ length512 ε x := by linarith
  generalize length512 ε x = Y at *
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq1
  have hφ1 : (1:ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφ0 : (0:ℝ) < (q.totient : ℝ) := by linarith
  have hqφ := totient_ratio_c431x6178 q hq1
  have hqx : (q:ℝ) ≤ x := le_trans (by exact_mod_cast hqQ) hθ
  have hl0 : 0 < Real.log x := by linarith
  have hl1 : 1 ≤ Real.log x := by linarith
  have hlg : 1 + Real.logb 2 q ≤ 3 * Real.log x := by
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlq : Real.log q ≤ Real.log x := Real.log_le_log hq0 hqx
    have : Real.logb 2 q ≤ 2 * Real.log x := by
      unfold Real.logb
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_pos hl0 (sub_pos.mpr h2)]
    linarith
  generalize (1 + Real.logb 2 q) = lg at hqφ hlg
  generalize (q.totient : ℝ) = φ at *
  have hw0 : 0 ≤ Real.log x ^ (-L) := Real.rpow_nonneg hl0.le _
  have hP0 : 0 < Real.log x ^ (2 * D) := Real.rpow_pos_of_pos hl0 _
  have hP4 : Real.log x ^ (4 * D) = (Real.log x ^ (2 * D)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le]; congr 1; push_cast; ring
  have hwP : 1 ≤ Real.log x ^ (-L) * Real.log x ^ (2 * D) := by
    rw [← Real.rpow_add hl0]; exact Real.one_le_rpow hl1 (by linarith)
  have hlw : Real.log x ^ 2 ≤ Real.log x ^ (-L) * (Real.log x ^ (2 * D)) ^ 2 := by
    rw [← hP4, ← Real.rpow_add hl0]
    calc Real.log x ^ 2 = Real.log x ^ (2:ℝ) := (Real.rpow_two _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
  have he40 : 0 ≤ Real.log x ^ (-4 * A) := Real.rpow_nonneg hl0.le _
  have he4sq : (Real.log x ^ (-2 * A)) ^ 2 = Real.log x ^ (-4 * A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le]; congr 1; push_cast; ring
  have hlc : 1 ≤ Real.log x ^ c := Real.one_le_rpow hl1 hc
  have hw2 : Real.log x ^ 2 * Real.log x ^ (-4 * A) * Real.log x ^ c ≤ Real.log x ^ (-L) := by
    calc Real.log x ^ 2 * Real.log x ^ (-4 * A) * Real.log x ^ c
        = Real.log x ^ ((2:ℝ) + -4 * A + c) := by
          rw [Real.rpow_add hl0, Real.rpow_add hl0, Real.rpow_two]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
  have heA0 : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hl0.le _
  have hw3 : Real.log x * Real.log x ^ (-A) ≤ Real.log x ^ (-L) := by
    calc Real.log x * Real.log x ^ (-A) = Real.log x ^ ((1:ℝ) + -A) := by
          rw [Real.rpow_add hl0, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
  have hE2 : ((E q).card : ℝ) ^ 2 ≤ C5 ^ 2 * q * Real.log x ^ (-4 * A) := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hE 2
    rw [mul_pow, mul_pow, he4sq] at this
    have hs : ((q:ℝ) ^ (1 / 2 : ℝ)) ^ 2 = q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
    rw [hs] at this; exact this
  have T2 := exceptional_real_c431x6178 cn v φ q lg (Real.log x) Y (Real.log x ^ (-L)) cJ
    ((E q).card : ℝ) C5 (Real.log x ^ (-4 * A)) S S2 (Real.log x ^ c)
    hcn0 hcnv hφ0 hq0 hqφ hlg hcJ0 hcJ hY0 hE2 he40 hS hS2 hS20 hlc hw2
  have T3 := complement_real_c431x6178 φ q lg (Real.log x) Y (Real.log x ^ (-L)) CE Cch
    (Real.log x ^ (-A)) hφ0 hq0 hqφ hlg hY0 hch' heA0 hw3
  have hvYw : 0 ≤ v ^ 2 * Y * Real.log x ^ (-L) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hY0) hw0
  by_cases hsmall : q ≤ ⌊Real.log x ^ (2 * D)⌋₊
  · rw [ite_eq_left hsmall]
    have hqP : (q:ℝ) ≤ Real.log x ^ (2 * D) :=
      le_trans (by exact_mod_cast hsmall) (Nat.floor_le hP0.le)
    have T1 := principal_small_real_c431x6178 cn v φ q Y (Real.log x ^ (2 * D)) (Real.log x ^ (-L))
      hcn0 hcnv hφ1 hq0.le hqP hP0 hY0 hwP
    rw [hP4]; linarith
  · rw [ite_eq_right hsmall]
    have hPq : Real.log x ^ (2 * D) ≤ q := (Nat.lt_of_floor_lt (not_le.mp hsmall)).le
    have T1 := principal_large_real_c431x6178 cn v φ q lg (Real.log x) Y (Real.log x ^ (2 * D))
      (Real.log x ^ (-L)) cJ hcn0 hcnv hφ0 hqφ hlg hP0 hPq hcJ0 hcJ hw0 hlw
    linarith


/-- LEAF. The Farey window covering. Under the elementary size conditions on
x and the Farey order, a uniform bound on the rational arc term for every
modulus at most the Farey order bounds the local minor energy by twice that
bound. This is the rational arc covering and nonunit residue bookkeeping step.
OPEN. -/
theorem leaf_window_bound561 (ε D x : ℝ) (b : ℕ → ℂ) (v : ℝ)
    (E : (q : ℕ) → Finset (DirichletCharacter ℂ q)) (ζ Bd : ℝ)
    (hx : 1 < x) (hQ : 2 ≤ order512 ε x)
    (hQD : ⌊Real.log x ^ (2 * D)⌋₊ + 1 < order512 ε x)
    (harc : ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
      2 * (‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ^ 2 / (q.totient : ℝ) ^ 2) *
          (if q ≤ ⌊Real.log x ^ (2 * D)⌋₊ then
            (q : ℝ) * length512 ε x / (2 * Real.log x ^ (4 * D))
           else ((support561 (length512 ε x)).card : ℝ)) +
        4 * ((q : ℝ) / (q.totient : ℝ) ^ 2) * ((E q).card : ℝ) ^ 2 *
          (2 * ∑ m ∈ support561 (length512 ε x), ‖b m‖ ^ 2 +
            2 * ((support561 (length512 ε x)).card : ℝ) *
              ‖(v : ℂ) / (Real.log (length512 ε x) : ℂ)‖ ^ 2) +
        4 * ((q : ℝ) / (q.totient : ℝ)) *
          characterEnergy561 (length512 ε x) ((q : ℝ) * order512 ε x) b v q (E q)
        ≤ Bd) :
    localMinorEnergy512 ε D x b ζ ≤ 2 * Bd := by
  sorry

/-- Displays 2.11 to 2.15 of the source. Conditional on the three
leaves above, the local minor arc energy has arbitrary logarithmic saving.
The assembly chains the coefficient moment, the rational arc term bound and
the Farey window covering. -/
theorem leaf_local_energy_from_characters561_split :
    ∀ B : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
  ∀ (a b : ℝ → ℕ → ℂ) (u v : ℝ) (E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)),
    let θ₁ : ℝ := 11 / 20 + ε
    let θ₂ : ℝ := 2 * (1 / 16 - 1 / 10 ^ 5)
    let Y : ℝ → ℝ := fun x => x ^ θ₁
    let Q : ℝ → ℕ := fun x => ⌊(Y x ^ θ₂) ^ (1 / 2 : ℝ) / 2⌋₊
    let I : ℝ → Finset ℕ := fun x => Finset.Ioc ⌊x - 2 * Y x⌋₊ ⌊x⌋₊
    let J : ℝ → Finset ℕ := fun x => Finset.Ioc ⌊Y x⌋₊ ⌊2 * Y x⌋₊
    (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, t ≤ x →
        ‖∑ k ∈ (I x).filter (fun k : ℕ => (k : ℝ) ≤ t),
          (a x k * χ (k : ZMod q) - delta χ * u / Real.log x)‖ ≤ C * Y x * Real.log x ^ (-A)) →
    (∃ C : ℝ, ∀ x k, ‖a x k‖ ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B ∧
      ‖b x k‖ ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B) →
    (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ k : ℕ,
      Nat.gcd k (primorialBelow (Real.log x ^ A)) ≠ 1 → a x k = 0) →
    (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, t ≤ 2 * Y x →
        ‖∑ m ∈ (J x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (b x m * χ (m : ZMod q) - delta χ * v / Real.log (Y x))‖ ≤
            C * Y x * Real.log x ^ (-A)) →
    (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ Q x →
      ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
      ∀ z : ℝ, (q * Q x : ℝ) / (6 * Y x) ≤ z → z ≤ 6 * q * Q x / Y x →
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
          ∫ y in (Y x / 2)..(3 * Y x),
            ‖∑ m ∈ (J x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (b x m * χ (m : ZMod q) - delta χ * v / Real.log (Y x))‖ ^ 2 ≤
          C * ((q : ℝ) * Q x) ^ 2 * Y x * Real.log x ^ (-A)) →
    (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ q : ℕ, 1 ≤ q → q ≤ order512 ε x →
        characterEnergy561 (length512 ε x) ((q : ℝ) * order512 ε x) (b x) v q (E A x q) ≤
          C * length512 ε x * Real.log x ^ (-A)) →
    (∀ L : ℝ, 0 < L → ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
      ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ ζ : ℝ,
        localMinorEnergy512 ε D x (b x) ζ ≤
          C * length512 ε x * Real.log x ^ (-L)) := by
  intro B
  obtain ⟨c1, C1, hmom⟩ := leaf_short_variable_moment561 B
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro ε hε he a b u v E
  dsimp only
  intro h1 h2 h3 h4 h5 hchar L hL
  obtain ⟨C2, hC2⟩ := h2
  refine ⟨L / 2 + 2, fun D hD => ?_⟩
  have hA : 0 < L + 3 + |c1| := by have := abs_nonneg c1; linarith
  obtain ⟨C5, hC5⟩ := h5 _ hA
  obtain ⟨Cch, hCch⟩ := hchar _ hA
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)) * (1 / 2) :=
    ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact mul_pos (mul_pos (by linarith) (by norm_num)) (by norm_num)
  have ev1 : ∀ᶠ x : ℝ in Filter.atTop, 6 * Real.log x ^ (2 * D) ≤ x ^ θ := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 * D) hθ0).bound (show (0:ℝ) < 1 / 6 by norm_num)
    filter_upwards [h, Filter.eventually_ge_atTop (1:ℝ)] with x hx hx2
    have hx0 : 0 < x := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx2) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
    linarith
  have ev2 : ∀ᶠ x : ℝ in Filter.atTop, C1 ≤ x ^ (11 / 20 + ε : ℝ) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (ev1.and ev2)
  let K : ℝ := 36 * v ^ 2 + 36 * C5 ^ 2 * (2 * (C2 ^ 2 * |C1|) + 4 * v ^ 2) + 12 * |Cch|
  refine ⟨max X0 (max (Real.exp 2) (max C5 (max Cch (2 * K)))), fun x hx ζ => ?_⟩
  have hx' := hx
  simp only [max_le_iff] at hx'
  obtain ⟨hxX0, hxe, hx5, hxch, hxK⟩ := hx'
  obtain ⟨hev1, hev2⟩ := hX0 x hxX0
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe
  have hx1 : 1 < x := by
    have := Real.add_one_lt_exp (show (2:ℝ) ≠ 0 by norm_num); linarith
  have hl : 2 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxe
  have hlogY : Real.log (length512 ε x) = (11 / 20 + ε) * Real.log x := by
    unfold length512; exact Real.log_rpow hx0 _
  have hY1 : 1 ≤ length512 ε x := by
    unfold length512; exact Real.one_le_rpow hx1.le (by linarith)
  have hY0 : 0 ≤ length512 ε x := by linarith
  have hlogY1 : 1 ≤ Real.log (length512 ε x) := by rw [hlogY]; nlinarith
  have hlogYle : Real.log (length512 ε x) ≤ Real.log x := by rw [hlogY]; nlinarith
  have hS2 : ∑ m ∈ support561 (length512 ε x), ‖b x m‖ ^ 2 ≤
      C2 ^ 2 * |C1| * length512 ε x * Real.log x ^ |c1| := by
    have hm := hmom (length512 ε x) hev2
    have a1 : Real.log (length512 ε x) ^ c1 ≤ Real.log x ^ |c1| :=
      (Real.rpow_le_rpow_of_exponent_le hlogY1 (le_abs_self c1)).trans
        (Real.rpow_le_rpow (by linarith) hlogYle (abs_nonneg _))
    have a0 : 0 ≤ Real.log (length512 ε x) ^ c1 := Real.rpow_nonneg (by linarith) _
    have a2 : C1 * length512 ε x * Real.log (length512 ε x) ^ c1 ≤
        |C1| * length512 ε x * Real.log x ^ |c1| :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C1) hY0) a0).trans
        (mul_le_mul_of_nonneg_left a1 (mul_nonneg (abs_nonneg _) hY0))
    calc ∑ m ∈ support561 (length512 ε x), ‖b x m‖ ^ 2
        ≤ ∑ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊,
            C2 ^ 2 * ((m.divisors.card : ℕ) : ℝ) ^ (2 * B) := by
          refine Finset.sum_le_sum (fun m _ => ?_)
          have := pow_le_pow_left₀ (norm_nonneg _) (hC2 x m).2 2
          rw [mul_pow] at this
          have e : (((m.divisors.card : ℕ) : ℝ) ^ B) ^ 2 =
              ((m.divisors.card : ℕ) : ℝ) ^ (2 * B) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
            congr 1; push_cast; ring
          rw [e] at this; exact this
      _ = C2 ^ 2 * ∑ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊,
            ((m.divisors.card : ℕ) : ℝ) ^ (2 * B) := (Finset.mul_sum _ _ _).symm
      _ ≤ C2 ^ 2 * (C1 * length512 ε x * Real.log (length512 ε x) ^ c1) :=
          mul_le_mul_of_nonneg_left hm (sq_nonneg _)
      _ ≤ C2 ^ 2 * (|C1| * length512 ε x * Real.log x ^ |c1|) :=
          mul_le_mul_of_nonneg_left a2 (sq_nonneg _)
      _ = _ := by ring
  have harc := leaf_arc_sum_fixed561 ε D L (L + 3 + |c1|) |c1| x v (C2 ^ 2 * |C1|) C5 Cch (b x)
    (E (L + 3 + |c1|) x) hε he hD hL (abs_nonneg _) (by linarith [abs_nonneg c1])
    (by linarith [abs_nonneg c1]) hx1 hl (mul_nonneg (sq_nonneg _) (abs_nonneg _)) hS2
    (fun q hq1 hqQ => (hC5 x hx5 q hq1 hqQ).1) (fun q hq1 hqQ => hCch x hxch q hq1 hqQ)
  have hQeq : order512 ε x = ⌊x ^ θ / 2⌋₊ := by
    unfold order512 length512
    rw [hθ, Real.rpow_mul hx0.le, Real.rpow_mul hx0.le]
  have hP1 : 1 ≤ Real.log x ^ (2 * D) := Real.one_le_rpow (by linarith) (by linarith)
  have hQD : ⌊Real.log x ^ (2 * D)⌋₊ + 1 < order512 ε x := by
    rw [hQeq, Nat.lt_iff_add_one_le]
    apply Nat.le_floor
    push_cast
    have := Nat.floor_le (le_trans zero_le_one hP1)
    linarith
  have hQ2 : 2 ≤ order512 ε x := by omega
  have hwin := leaf_window_bound561 ε D x (b x) v (E (L + 3 + |c1|) x) ζ _ hx1 hQ2 hQD harc
  refine hwin.trans ?_
  have hYw : 0 ≤ length512 ε x * Real.log x ^ (-L) :=
    mul_nonneg hY0 (Real.rpow_nonneg (by linarith) _)
  have hKle : 2 * K ≤ max X0 (max (Real.exp 2) (max C5 (max Cch (2 * K)))) :=
    (le_max_right Cch (2 * K)).trans ((le_max_right C5 _).trans
      ((le_max_right (Real.exp 2) _).trans (le_max_right X0 _)))
  have := mul_le_mul_of_nonneg_right hKle hYw
  linarith

end LeanLab.BHP1997.Decomp561d
