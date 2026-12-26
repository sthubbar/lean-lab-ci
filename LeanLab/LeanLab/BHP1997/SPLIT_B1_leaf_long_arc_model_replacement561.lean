/- Job B1 unit 5: proof of leaf_long_arc_model_replacement561. AI wrote the Lean code. -/
/-
Finding: the target statement leaf_long_arc_model_replacement561 is false as written.
Its right side lacks a factor of the block length Y = length512 ε x: the trivial size of
the arc integral is width times Y times the mass of the short block, and the
hypotheses only save a power of log x against Y.  The counterexample takes u = 0,
the long coefficients a single spike at k = x when x is a prime p, the short
coefficients a single spike at m = floor of 5Y/4 plus one, D = 0, q = r = 1 and
N = p + 1.  The arc integral then has norm at least 2 / (5 π Y) while the claimed
bound is C₀ times log p to the power -4 divided by Y.  Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_long_coefficient561

namespace LeanLab.BHP1997.Decomp561n
open Classical Complex Thm2 MeasureTheory Set Decomp561d Decomp561e Decomp561m

private lemma b1_eventually_log_pow_le_rpow {k C c : ℝ} (hk : 0 ≤ k) (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, C * Real.log x ^ k ≤ x ^ c := by
  set r : ℝ := c / (2 * (k + 1)) with hr
  have hk1 : 0 < k + 1 := by linarith
  have hrpos : 0 < r := by rw [hr]; positivity
  have hrk : r * k < c := by
    rw [hr, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, (1 : ℝ) ≤ x := Filter.eventually_ge_atTop 1
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, C / r ^ k ≤ x ^ (c - r * k) :=
    (tendsto_rpow_atTop (by linarith : 0 < c - r * k)).eventually_ge_atTop (C / r ^ k)
  filter_upwards [h1, h2] with x hx1 hx2
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog : Real.log x ≤ x ^ r / r := Real.log_le_rpow_div hx0.le hrpos
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hdiv : (0 : ℝ) ≤ x ^ r / r := by positivity
  have hpow : Real.log x ^ k ≤ (x ^ r / r) ^ k := Real.rpow_le_rpow hlog0 hlog hk
  have hstep : (x ^ r / r) ^ k = x ^ (r * k) * r ^ (-k) := by
    have hxr : (0 : ℝ) ≤ x ^ r := Real.rpow_nonneg hx0.le r
    rw [Real.div_rpow hxr hrpos.le, Real.rpow_mul hx0.le, Real.rpow_neg hrpos.le]
    field_simp
  have hmul : x ^ (c - r * k) * x ^ (r * k) = x ^ c := by
    rw [← Real.rpow_add hx0]
    ring_nf
  calc C * Real.log x ^ k ≤ C * ((x ^ r / r) ^ k) := by
        exact mul_le_mul_of_nonneg_left hpow hC.le
    _ = C * (x ^ (r * k) * r ^ (-k)) := by rw [hstep]
    _ = (C / r ^ k) * x ^ (r * k) := by
        rw [Real.rpow_neg hrpos.le]
        field_simp
    _ ≤ x ^ (c - r * k) * x ^ (r * k) := by
        refine mul_le_mul_of_nonneg_right hx2 (Real.rpow_nonneg hx0.le _)
    _ = x ^ c := hmul

private lemma b1_prime_dvd_primorial {p : ℕ} (hp : p.Prime) {z : ℝ} (h : p ∣ primorialBelow z) :
    (p : ℝ) < z := by
  unfold primorialBelow at h
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
  rw [Finset.mem_filter] at hq
  have := (Nat.prime_dvd_prime_iff_eq hp hq.2.1).mp hpq
  subst this
  exact hq.2.2

private lemma b1_sin_lower {L : ℝ} (hL : 8 ≤ L) :
    1 / 2 ≤ |Real.sin (2 * Real.pi * (⌊5 / 4 * L⌋₊ : ℝ) * (1 / L))| := by
  set n : ℝ := (⌊5 / 4 * L⌋₊ : ℝ)
  have hL0 : 0 < L := by linarith
  have hn1 : n ≤ 5 / 4 * L := Nat.floor_le (by positivity)
  have hn2 : 5 / 4 * L < n + 1 := Nat.lt_floor_add_one _
  set δ : ℝ := 5 * Real.pi / 2 - 2 * Real.pi * n * (1 / L)
  have hδ0 : 0 ≤ δ := by
    have : n * (1 / L) ≤ 5 / 4 := by
      rw [mul_one_div, div_le_iff₀ hL0]; linarith
    have hp := Real.pi_pos
    simp only [δ]; nlinarith
  have hδ1 : δ ≤ 1 := by
    have : 5 / 4 - 1 / L ≤ n * (1 / L) := by
      rw [mul_one_div, le_div_iff₀ hL0]; field_simp; linarith
    have h1L : 1 / L ≤ 1 / 8 := by
      rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
    have hp := Real.pi_lt_d2
    have hp0 := Real.pi_pos
    simp only [δ]; nlinarith
  have hy : 2 * Real.pi * n * (1 / L) = (Real.pi / 2 - δ) + 2 * Real.pi := by
    simp only [δ]; ring
  rw [hy, Real.sin_add_two_pi, Real.sin_pi_div_two_sub]
  have hc := Real.one_sub_sq_div_two_le_cos (x := δ)
  have : 1 / 2 ≤ Real.cos δ := by nlinarith
  rw [abs_of_nonneg (by linarith)]
  exact this

private lemma b1_fourier_integral (n : ℕ) (hn : 0 < n) (W : ℝ) :
    ‖∫ s in (-W)..W, @fourier 1 (n : ℤ) ((s : ℝ) : AddCircle (1 : ℝ))‖ =
      |Real.sin (2 * Real.pi * n * W)| / (Real.pi * n) := by
  have hc : (2 * (Real.pi : ℂ) * I * (n : ℂ)) ≠ 0 := by
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [hp, this, I_ne_zero]
  have hfun : (fun s : ℝ => @fourier 1 (n : ℤ) ((s : ℝ) : AddCircle (1 : ℝ))) =
      fun s : ℝ => Complex.exp ((2 * (Real.pi : ℂ) * I * (n : ℂ)) * s) := by
    funext s
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [hfun, integral_exp_mul_complex hc]
  have h1 : (2 * (Real.pi : ℂ) * I * (n : ℂ)) * (W : ℂ) =
      ((2 * Real.pi * n * W : ℝ) : ℂ) * I := by push_cast; ring
  have h2 : (2 * (Real.pi : ℂ) * I * (n : ℂ)) * ((-W : ℝ) : ℂ) =
      (-(2 * Real.pi * n * W : ℝ) : ℂ) * I := by push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
  set y : ℝ := 2 * Real.pi * n * W
  have h3 : (Complex.cos (y : ℂ) + Complex.sin (y : ℂ) * I -
      (Complex.cos (-(y : ℂ)) + Complex.sin (-(y : ℂ)) * I)) /
        (2 * (Real.pi : ℂ) * I * (n : ℂ)) = ((Real.sin y / (Real.pi * n) : ℝ) : ℂ) := by
    rw [Complex.cos_neg, Complex.sin_neg]
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    push_cast
    rw [← Complex.ofReal_sin]
    field_simp
    ring
  rw [h3, Complex.norm_real, Real.norm_eq_abs, abs_div]
  congr 1
  rw [abs_of_pos (by positivity)]

theorem leaf_long_arc_model_replacement561_b1_false : ¬ (
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (a b : ℝ → ℕ → ℂ) (u : ℝ),
      let θ₁ : ℝ := 11 / 20 + ε
      let Y : ℝ → ℝ := fun x => x ^ θ₁
      let I : ℝ → Finset ℕ := fun x => Finset.Ioc ⌊x - 2 * Y x⌋₊ ⌊x⌋₊
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
        ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, t ≤ x →
          ‖∑ k ∈ (I x).filter (fun k : ℕ => (k : ℝ) ≤ t),
            (a x k * χ (k : ZMod q) - delta χ * u / Real.log x)‖ ≤ C * Y x * Real.log x ^ (-A)) →
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ k : ℕ,
        Nat.gcd k (primorialBelow (Real.log x ^ A)) ≠ 1 → a x k = 0) →
      ∀ A : ℝ, 0 < A → ∃ C₀ : ℝ, ∀ x : ℝ, C₀ ≤ x → ∀ D : ℝ, 0 ≤ D →
        ∀ N ∈ frequencies512 ε x, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ (2 * D) →
        ∀ r ∈ (Finset.Icc 1 q).filter (fun r => Nat.Coprime r q),
        ‖(∫ s in (-(Real.log x ^ (4 * D) / (q * length512 ε x)))..
              (Real.log x ^ (4 * D) / (q * length512 ε x)),
            integrand512 ε x (a x) (b x) N ((r : ℝ) / q + s)) -
          (u / Real.log x) * ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) *
            ∫ s in (-(Real.log x ^ (4 * D) / (q * length512 ε x)))..
              (Real.log x ^ (4 * D) / (q * length512 ε x)),
              polynomial512 (Finset.Ioc ⌊x - 2 * length512 ε x⌋₊ ⌊x⌋₊) (fun _ => 1) s *
              polynomial512 (Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊) (b x)
                ((r : ℝ) / q + s) *
              @fourier 1 (-(N : ℤ)) ((((r : ℝ) / q + s) : ℝ) : AddCircle (1 : ℝ))‖ ≤
          C₀ * Real.log x ^ (-(A + 6 * D + 3)) *
            (Real.log x ^ (4 * D) / ((q : ℝ) * length512 ε x)) *
            ∑ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊, ‖b x m‖) := by
  rintro ⟨ε₀, hε₀, h⟩
  set ε : ℝ := ε₀ / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hεlt : ε < ε₀ := by linarith
  let a : ℝ → ℕ → ℂ := fun x k => if k = ⌊x⌋₊ ∧ Nat.Prime k then 1 else 0
  let b : ℝ → ℕ → ℂ := fun x m => if m = ⌊5 / 4 * length512 ε x⌋₊ + 1 then 1 else 0
  refine absurd (h ε hε hεlt a b 0 ?_ ?_ 1 one_pos) ?_
  · intro A hA
    obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
      (b1_eventually_log_pow_le_rpow (C := 1) (c := 11 / 20 + ε) hA.le one_pos (by positivity))
    refine ⟨max X (Real.exp 1), ?_⟩
    intro x hx q hq hqA χ t ht
    beta_reduce
    have hxX : X ≤ x := le_trans (le_max_left _ _) hx
    have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
    have hlog1 : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hx0]; exact hxe
    have hlogA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos (by linarith) A
    have hle := hX x hxX
    rw [one_mul] at hle
    have hC1 : 1 ≤ max X (Real.exp 1) :=
      le_trans (by linarith [Real.add_one_le_exp (1:ℝ)]) (le_max_right _ _)
    have hsum : ‖∑ k ∈ (Finset.Ioc ⌊x - 2 * x ^ (11 / 20 + ε)⌋₊ ⌊x⌋₊).filter
        (fun k : ℕ => (k : ℝ) ≤ t),
        (a x k * χ (k : ZMod q) - delta χ * ((0:ℝ):ℂ) / (Real.log x : ℂ))‖ ≤ 1 := by
      simp only [Complex.ofReal_zero, mul_zero, zero_div, sub_zero]
      refine le_trans (norm_sum_le _ _) ?_
      refine le_trans (Finset.sum_le_sum (g := fun k => if k = ⌊x⌋₊ then (1:ℝ) else 0) ?_) ?_
      · intro k _
        rw [norm_mul]
        have hχ : ‖χ (k : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
        by_cases hk : k = ⌊x⌋₊ ∧ Nat.Prime k
        · simp only [a, if_pos hk, if_pos hk.1, norm_one, one_mul]; exact hχ
        · simp only [a, if_neg hk, norm_zero, zero_mul]; split_ifs <;> norm_num
      · rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
    have hR : 1 ≤ max X (Real.exp 1) * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
      rw [Real.rpow_neg (by linarith), mul_assoc]
      have h1 : 1 ≤ x ^ (11 / 20 + ε) * (Real.log x ^ A)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hlogA, one_mul]; exact hle
      nlinarith
    exact le_trans hsum hR
  · intro A hA
    obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
      (b1_eventually_log_pow_le_rpow (C := 2) (c := 1) hA.le two_pos one_pos)
    refine ⟨max X 2, ?_⟩
    intro x hx k hk
    have hxX : X ≤ x := le_trans (le_max_left _ _) hx
    have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
    have hle := hX x hxX
    rw [Real.rpow_one] at hle
    simp only [a]
    rw [if_neg]
    rintro ⟨rfl, hpk⟩
    have hdvd : ⌊x⌋₊ ∣ primorialBelow (Real.log x ^ A) := by
      by_contra hnd
      exact hk ((Nat.Prime.coprime_iff_not_dvd hpk).mpr hnd)
    have hlt := b1_prime_dvd_primorial hpk hdvd
    have hfl : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith
  · rintro ⟨C₀, hC₀⟩
    set M : ℝ := max C₀ (Real.exp (8 * (|C₀| + 1))) with hMdef
    obtain ⟨p, hpT, hp⟩ := Nat.exists_infinite_primes (⌈M⌉₊ + 64)
    have hpR : M + 64 ≤ (p : ℝ) := by
      have h1 := Nat.le_ceil M
      have h2 : ((⌈M⌉₊ + 64 : ℕ) : ℝ) ≤ p := by exact_mod_cast hpT
      push_cast at h2; linarith
    have hMC : C₀ ≤ M := le_max_left _ _
    have hMe : Real.exp (8 * (|C₀| + 1)) ≤ M := le_max_right _ _
    have hpC : C₀ ≤ (p:ℝ) := by linarith
    have hpe : Real.exp (8 * (|C₀| + 1)) ≤ (p:ℝ) := by linarith
    have hp64 : (64:ℝ) ≤ p := by linarith [Real.exp_pos (8 * (|C₀| + 1))]
    have hp0 : (0:ℝ) < p := by linarith
    have hlogp : 8 * (|C₀| + 1) ≤ Real.log p := by
      rw [Real.le_log_iff_exp_le hp0]; exact hpe
    have hL8 : 8 ≤ length512 ε (p:ℝ) := by
      unfold length512
      have h1 : (p:ℝ) ^ (1 / 2 : ℝ) ≤ (p:ℝ) ^ (11 / 20 + ε) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 : (8:ℝ) ≤ (p:ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by linarith)]; linarith
      linarith
    set L := length512 ε (p:ℝ) with hLdef
    set n : ℕ := ⌊5 / 4 * L⌋₊ with hndef
    have hn1 : (n:ℝ) ≤ 5 / 4 * L := Nat.floor_le (by positivity)
    have hn2 : 5 / 4 * L < (n:ℝ) + 1 := Nat.lt_floor_add_one _
    have hnpos : 0 < n := by
      have : ((1:ℕ):ℝ) ≤ 5 / 4 * L := by push_cast; linarith
      exact Nat.le_floor this
    have hodd : p ≠ 2 := by
      intro h2
      rw [h2] at hp64; norm_num at hp64
    have hfloor : ⌊(p:ℝ)⌋₊ = p := Nat.floor_natCast p
    have hN : p + 1 ∈ frequencies512 ε p := by
      unfold frequencies512
      rw [Finset.mem_filter, Finset.mem_Icc, Nat.ceil_natCast]
      refine ⟨⟨by omega, ?_⟩, (hp.odd_of_ne_two hodd).add_one⟩
      apply Nat.le_floor
      have : (1:ℝ) ≤ (p:ℝ) ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5))) :=
        Real.one_le_rpow (by linarith) (by positivity)
      push_cast; linarith
    have hq1 : ((1:ℕ):ℝ) ≤ Real.log p ^ (2 * (0:ℝ)) := by simp
    have hr : 1 ∈ (Finset.Icc 1 1).filter (fun r => Nat.Coprime r 1) := by simp
    have key := hC₀ p hpC 0 le_rfl (p+1) hN 1 le_rfl hq1 1 hr
    have hpI : p ∈ Finset.Ioc ⌊(p:ℝ) - 2 * L⌋₊ ⌊(p:ℝ)⌋₊ := by
      rw [Finset.mem_Ioc, hfloor]
      refine ⟨?_, le_rfl⟩
      rw [Nat.floor_lt' hp.ne_zero]
      linarith
    have hmJ : n + 1 ∈ Finset.Ioc ⌊L⌋₊ ⌊2 * L⌋₊ := by
      rw [Finset.mem_Ioc]
      refine ⟨?_, ?_⟩
      · have : ⌊L⌋₊ ≤ n := Nat.floor_le_floor (by linarith)
        omega
      · apply Nat.le_floor
        push_cast; linarith
    have hS1 : ∀ t : ℝ, polynomial512 (Finset.Ioc ⌊(p:ℝ) - 2 * L⌋₊ ⌊(p:ℝ)⌋₊) (a p) t =
        @fourier 1 (p : ℤ) (t : AddCircle (1 : ℝ)) := by
      intro t
      unfold polynomial512
      rw [Finset.sum_eq_single p]
      · simp [a, hfloor, hp]
      · intro k _ hk; simp [a, hfloor, hk]
      · intro h; exact absurd hpI h
    have hS2 : ∀ t : ℝ, polynomial512 (Finset.Ioc ⌊L⌋₊ ⌊2 * L⌋₊) (b p) t =
        @fourier 1 ((n + 1 : ℕ) : ℤ) (t : AddCircle (1 : ℝ)) := by
      intro t
      unfold polynomial512
      rw [Finset.sum_eq_single (n + 1)]
      · simp [b, ← hLdef, ← hndef]
      · intro k _ hk; simp [b, ← hLdef, ← hndef, hk]
      · intro h; exact absurd hmJ h
    have hbsum : ∑ m ∈ Finset.Ioc ⌊L⌋₊ ⌊2 * L⌋₊, ‖b p m‖ = 1 := by
      rw [Finset.sum_eq_single (n + 1)]
      · simp [b, ← hLdef, ← hndef]
      · intro k _ hk; simp [b, ← hLdef, ← hndef, hk]
      · intro h; exact absurd hmJ h
    have hint : ∀ s : ℝ, integrand512 ε p (a p) (b p) (p + 1) (((1:ℕ):ℝ) / ((1:ℕ):ℝ) + s) =
        @fourier 1 (n : ℤ) (s : AddCircle (1 : ℝ)) := by
      intro s
      unfold integrand512
      rw [← hLdef, hS1, hS2, ← fourier_add, ← fourier_add]
      have hz : (p : ℤ) + ((n + 1 : ℕ) : ℤ) + -((p + 1 : ℕ) : ℤ) = (n : ℤ) := by push_cast; ring
      rw [hz]
      congr 1
      rw [Nat.cast_one, div_one, AddCircle.coe_add, AddCircle.coe_period, zero_add]
    simp only [hint] at key
    simp only [← hLdef, hbsum, Complex.ofReal_zero, zero_div, zero_mul, sub_zero, mul_zero,
      Real.rpow_zero, Nat.cast_one, one_mul, mul_one, add_zero] at key
    rw [b1_fourier_integral n hnpos] at key
    have hs : 1 / 2 ≤ |Real.sin (2 * Real.pi * (n : ℝ) * (1 / L))| := b1_sin_lower hL8
    have hlog0 : 0 ≤ Real.log p := by linarith [abs_nonneg C₀]
    have hlog1 : 1 ≤ Real.log p := by linarith [abs_nonneg C₀]
    have hrp : Real.log p ^ (-(1 + 3) : ℝ) = (Real.log p ^ (4:ℕ))⁻¹ := by
      rw [Real.rpow_neg hlog0, show ((1:ℝ) + 3) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    rw [hrp] at key
    set G := Real.log (p:ℝ) ^ (4:ℕ) with hG
    have hG1 : Real.log p ≤ G := le_self_pow₀ hlog1 (by norm_num)
    have hGpos : 0 < G := by linarith
    have hL0 : 0 < L := by linarith
    have hnR : (0:ℝ) < n := by exact_mod_cast hnpos
    have hpi := Real.pi_pos
    have hpi2 := Real.pi_lt_d2
    have hlow : 2 / (5 * Real.pi) * (1 / L) ≤
        |Real.sin (2 * Real.pi * ↑n * (1 / L))| / (Real.pi * ↑n) := by
      rw [le_div_iff₀ (by positivity)]
      calc 2 / (5 * Real.pi) * (1 / L) * (Real.pi * n) = (2 * n) / (5 * L) := by
            field_simp
        _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
        _ ≤ _ := hs
    have hup : C₀ * G⁻¹ * (1 / L) ≤ 1 / 8 * (1 / L) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← div_eq_mul_inv, div_le_iff₀ hGpos]
      have := le_abs_self C₀
      linarith
    have hconst : 1 / 8 * (1 / L) < 2 / (5 * Real.pi) * (1 / L) := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    linarith

end LeanLab.BHP1997.Decomp561n
