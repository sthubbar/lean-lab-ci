/-
Fable reset burst 2026-11-29, session S17, step coremodel1129-p3.
Split of the LEAF prime_fourier_core_model1129p2 of SPLIT_unit_core_lower1129, the prime
number theorem model of the damped prime series on the core, P0093 page 160 display 5.5
and page 161 equations 6.1 to 6.3 at the unit modulus.

Audit verdict on the sign: with w = 1/N + 2 pi i z the series of primeFourier111 is the sum
over primes of exp(-p w), and the model N / log N over 1 + 2 pi i N z is 1 over w log N.
The sign of the leaf is right.

The leaf is reduced to two steps. First the summation by parts identity: the damped prime
series is 1 - r times the power series of the prime counting function at r = exp(-w).
Second the real damped prime number theorem bound: the sum of |pi(n) - n / log N| exp(-n/N)
is o of N squared over log N. The assembly prime_fourier_core_model_of_parts1129p3 is
proved here with both steps as explicit hypotheses: the arc algebra and the bounds on
1 - exp(-w) and on 1 over exp(w) - 1 minus 1 over w.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.SPLIT_unit_core_lower1129

namespace LeanLab.Linnik1951

/-- The prime counting function is at most the identity. -/
theorem primeCounting_le_self1129p3 (n : ℕ) : Nat.primeCounting n ≤ n := by
  unfold Nat.primeCounting Nat.primeCounting'
  induction n with
  | zero => simp [Nat.count_succ, Nat.not_prime_zero]
  | succ k ih =>
    rw [Nat.count_succ]
    split_ifs <;> omega

/-- LEAF: summation by parts for the damped prime series, P0093 page 160 display 5.5 read
with partial summation. With r = exp(-w), w = 1/N + 2 pi i z, the series over primes of
r to the p is 1 - r times the series over n of pi(n) r to the n. Class MEDIUM. -/
theorem prime_fourier_abel1129p3 (N : ℕ) (hN : 1 ≤ N) (z : ℝ) :
    primeFourier111 N z =
      (1 - Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I))) *
        ∑' n : ℕ, ((Nat.primeCounting n : ℝ) : ℂ) *
          Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I)) ^ n := by
  sorry

/-- LEAF: the damped prime number theorem bound, the real input of P0093 page 161
equations 6.1 to 6.3 on the core with the prime number theorem in place of GRH. The sum
over n of the modulus of pi(n) minus n over log N, weighted by exp of minus n over N, is
o of N squared over log N. Cited to the prime number theorem as proved in the lab,
theta_div_tendsto_one_p2 of LZPowersOfTwo Burst8PNT. Class HARD. -/
theorem damped_pnt_sum1129p3 :
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∑' n : ℕ, |(Nat.primeCounting n : ℝ) - (n : ℝ) / Real.log N| *
          Real.exp (-(1 / (N : ℝ))) ^ n ≤
        ε * ((N : ℝ) ^ 2 / Real.log N) := by
  sorry

/-- PROVED assembly, both steps as explicit hypotheses. From the summation by parts
identity and the damped prime number theorem bound, the prime series on the core is the
model N over log N times 1 over 1 plus 2 pi i N z up to o of N over log N. -/
theorem prime_fourier_core_model_of_parts1129p3
    (hA : ∀ (N : ℕ) (_ : 1 ≤ N) (z : ℝ), primeFourier111 N z =
      (1 - Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I))) *
        ∑' n : ℕ, ((Nat.primeCounting n : ℝ) : ℂ) *
          Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I)) ^ n)
    (hB : ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∑' n : ℕ, |(Nat.primeCounting n : ℝ) - (n : ℝ) / Real.log N| *
          Real.exp (-(1 / (N : ℝ))) ^ n ≤
        ε * ((N : ℝ) ^ 2 / Real.log N)) :
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ z : ℝ, |z| ≤ 1 / (N : ℝ) →
      ‖primeFourier111 N z -
          (((N : ℝ) / Real.log N : ℝ) : ℂ) /
            (1 + ((2 * Real.pi * N * z : ℝ) : ℂ) * Complex.I)‖ ≤
        ε * ((N : ℝ) / Real.log N) := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := hB (ε / 32) (by positivity)
  refine ⟨max N1 (max 16 ⌈4 / ε⌉₊), fun N hN z hz => ?_⟩
  have hNN1 : N1 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hN16' : 16 < N :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN
  have hN16 : (16 : ℝ) < N := by exact_mod_cast hN16'
  have hNε : 4 / ε ≤ (N : ℝ) := by
    have h1 : ⌈4 / ε⌉₊ < N :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1.le)
  have hNpos : (0 : ℝ) < N := by linarith
  have hNone : 1 ≤ N := by omega
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hT := hN1 N hNN1
  have hS := hA N hNone z
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log N := ⟨_, rfl⟩
  rw [← hL] at hT ⊢
  have hLpos : 0 < L := by rw [hL]; exact Real.log_pos (by linarith)
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
  obtain ⟨w, hw⟩ : ∃ w : ℂ,
      w = ((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I := ⟨_, rfl⟩
  rw [← hw] at hS
  have hπ3 := Real.pi_gt_three
  have hπ315 := Real.pi_lt_d2
  have hwre : w.re = 1 / (N : ℝ) := by rw [hw]; simp
  have hNw : (N : ℂ) * w = 1 + ((2 * Real.pi * N * z : ℝ) : ℂ) * Complex.I := by
    rw [hw]; push_cast
    rw [mul_add, mul_one_div_cancel hN0]; ring
  have hw_ne : w ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [hwre] at this
    simp at this
    omega
  have hwn : ‖w‖ ≤ 8 / N := by
    rw [hw]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ)), Real.norm_eq_abs,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have h1 : 2 * Real.pi * |z| ≤ 2 * Real.pi * (1 / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    have h2 : 2 * Real.pi * (1 / (N : ℝ)) ≤ 7 * (1 / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : 8 / (N : ℝ) = 1 / (N : ℝ) + 7 * (1 / (N : ℝ)) := by ring
    linarith
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hw12 : ‖w‖ ≤ 1 / 2 := by
    refine hwn.trans ?_
    rw [div_le_iff₀ hNpos]; linarith
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r = Complex.exp (-w) := ⟨_, rfl⟩
  rw [← hr] at hS
  obtain ⟨e, he⟩ : ∃ e : ℂ, e = Complex.exp w := ⟨_, rfl⟩
  have hre : r * e = 1 := by
    rw [hr, he, ← Complex.exp_add]; simp
  have hrn : ‖r‖ = Real.exp (-(1 / (N : ℝ))) := by
    rw [hr, Complex.norm_exp, Complex.neg_re, hwre]
  have hr1 : ‖r‖ < 1 := by
    have : 0 < 1 / (N : ℝ) := by positivity
    rw [hrn]
    exact (Real.exp_lt_exp.mpr (by linarith)).trans_eq Real.exp_zero
  have hr_ne : 1 - r ≠ 0 := by
    intro h
    have h1 : r = 1 := (sub_eq_zero.mp h).symm
    rw [h1, norm_one] at hr1
    exact lt_irrefl _ hr1
  -- bounds on 1 - r and on e - 1
  have h1r : ‖1 - r‖ ≤ 2 * ‖w‖ := by
    rw [norm_sub_rev, hr]
    have := Complex.norm_exp_sub_one_le (x := -w) (by rw [norm_neg]; linarith)
    rwa [norm_neg] at this
  have he2 : ‖e - 1 - w‖ ≤ ‖w‖ ^ 2 := by
    rw [he]; exact Complex.norm_exp_sub_one_sub_id_le (by linarith)
  have he1 : ‖w‖ / 2 ≤ ‖e - 1‖ := by
    have h1 := norm_sub_le (e - 1) (e - 1 - w)
    rw [sub_sub_cancel] at h1
    nlinarith
  have he_ne : e - 1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at he1
    linarith
  have hrr : r / (1 - r) = 1 / (e - 1) := by
    rw [div_eq_div_iff hr_ne he_ne]
    linear_combination hre
  have hQ : ‖r / (1 - r) - 1 / w‖ ≤ 2 := by
    rw [hrr, div_sub_div _ _ he_ne hw_ne, norm_div, norm_mul,
      div_le_iff₀ (mul_pos (lt_of_lt_of_le (by positivity) he1) hwpos)]
    have h1 : ‖1 * w - (e - 1) * 1‖ = ‖e - 1 - w‖ := by
      rw [← norm_neg]; congr 1; ring
    rw [h1]
    nlinarith [mul_nonneg (sub_nonneg.mpr he1) hwpos.le]
  -- the two power series
  have hs2n : Summable (fun n : ℕ => ‖(n : ℂ) * r ^ n‖) := by
    simpa using summable_norm_pow_mul_geometric_of_norm_lt_one 1 hr1
  have hs2 : Summable (fun n : ℕ => (n : ℂ) * r ^ n) := hs2n.of_norm
  have hs1n : Summable (fun n : ℕ => ‖((Nat.primeCounting n : ℝ) : ℂ) * r ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs2n
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg (by positivity)]
    exact_mod_cast primeCounting_le_self1129p3 n
  have hs1 : Summable (fun n : ℕ => ((Nat.primeCounting n : ℝ) : ℂ) * r ^ n) := hs1n.of_norm
  have hsum2 : ∑' n : ℕ, (n : ℂ) * r ^ n = r / (1 - r) ^ 2 :=
    tsum_coe_mul_geometric_of_norm_lt_one hr1
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℂ, d = fun n : ℕ =>
      ((((Nat.primeCounting n : ℝ) - (n : ℝ) / L : ℝ)) : ℂ) * r ^ n := ⟨_, rfl⟩
  have hdn : ∀ n, d n = ((Nat.primeCounting n : ℝ) : ℂ) * r ^ n -
      (1 / (L : ℂ)) * ((n : ℂ) * r ^ n) := by
    intro n; rw [hd]; push_cast; ring
  have hdsum : ∑' n, d n = (∑' n : ℕ, ((Nat.primeCounting n : ℝ) : ℂ) * r ^ n) -
      (1 / (L : ℂ)) * (r / (1 - r) ^ 2) := by
    rw [tsum_congr hdn, Summable.tsum_sub hs1 (hs2.mul_left _), tsum_mul_left, hsum2]
  have hdnorm : ∀ n, ‖d n‖ = |(Nat.primeCounting n : ℝ) - (n : ℝ) / L| *
      Real.exp (-(1 / (N : ℝ))) ^ n := by
    intro n
    rw [hd]
    show ‖((((Nat.primeCounting n : ℝ) - (n : ℝ) / L : ℝ)) : ℂ) * r ^ n‖ = _
    rw [norm_mul, norm_pow, hrn, Complex.norm_real, Real.norm_eq_abs]
  have hdsn : Summable (fun n => ‖d n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (hs1n.add (hs2n.mul_left ‖(1 / (L : ℂ))‖))
    rw [hdn n]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul (1 / (L : ℂ))]
  have hD : ‖∑' n, d n‖ ≤ ε / 32 * ((N : ℝ) ^ 2 / L) := by
    refine (norm_tsum_le_tsum_norm hdsn).trans ?_
    rw [tsum_congr hdnorm]
    exact hT
  -- the model and the identity
  have hM : (((N : ℝ) / L : ℝ) : ℂ) / (1 + ((2 * Real.pi * N * z : ℝ) : ℂ) * Complex.I) =
      (1 / w) / (L : ℂ) := by
    rw [← hNw]; push_cast; field_simp
  have hid : primeFourier111 N z -
      (((N : ℝ) / L : ℝ) : ℂ) / (1 + ((2 * Real.pi * N * z : ℝ) : ℂ) * Complex.I) =
      (1 - r) * (∑' n, d n) + (r / (1 - r) - 1 / w) / (L : ℂ) := by
    rw [hM, hS, hdsum]
    field_simp
    ring
  rw [hid]
  have hLn : ‖(L : ℂ)‖ = L := by
    rw [Complex.norm_real, Real.norm_of_nonneg hLpos.le]
  have hB1 : ‖(1 - r) * ∑' n, d n‖ ≤ (2 * (8 / N)) * (ε / 32 * ((N : ℝ) ^ 2 / L)) := by
    rw [norm_mul]
    exact mul_le_mul (h1r.trans (by linarith)) hD (norm_nonneg _) (by positivity)
  have hB2 : ‖(r / (1 - r) - 1 / w) / (L : ℂ)‖ ≤ 2 / L := by
    rw [norm_div, hLn]
    exact div_le_div_of_nonneg_right hQ hLpos.le
  have hB3 : (2 * (8 / (N : ℝ))) * (ε / 32 * ((N : ℝ) ^ 2 / L)) = ε / 2 * ((N : ℝ) / L) := by
    field_simp
    ring
  have hB4 : 2 / L ≤ ε / 2 * ((N : ℝ) / L) := by
    rw [show ε / 2 * ((N : ℝ) / L) = (ε / 2 * N) / L by ring]
    refine div_le_div_of_nonneg_right ?_ hLpos.le
    rw [div_le_iff₀ hε] at hNε
    linarith
  calc ‖(1 - r) * (∑' n, d n) + (r / (1 - r) - 1 / w) / (L : ℂ)‖
      ≤ ‖(1 - r) * ∑' n, d n‖ + ‖(r / (1 - r) - 1 / w) / (L : ℂ)‖ := norm_add_le _ _
    _ ≤ ε / 2 * ((N : ℝ) / L) + ε / 2 * ((N : ℝ) / L) := by linarith
    _ = ε * ((N : ℝ) / L) := by ring

/-- Twin of the leaf prime_fourier_core_model1129p2 with its exact statement, read by
type_of%. It depends on the two LEAFs of this file and on nothing else open. -/
theorem prime_fourier_core_model_twin1129p3 : type_of% @prime_fourier_core_model1129p2 :=
  prime_fourier_core_model_of_parts1129p3 prime_fourier_abel1129p3 damped_pnt_sum1129p3

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.primeCounting_le_self1129p3
#print axioms LeanLab.Linnik1951.prime_fourier_core_model_of_parts1129p3
#print axioms LeanLab.Linnik1951.prime_fourier_abel1129p3
#print axioms LeanLab.Linnik1951.damped_pnt_sum1129p3
#print axioms LeanLab.Linnik1951.prime_fourier_core_model_twin1129p3
