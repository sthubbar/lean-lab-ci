/-
Split of the HARD cited LEAF `leaf_wu_huxley_psi_short`, Split118WuR1Large.lean: the prime number
theorem in short intervals with a logarithmic saving,
|psi(X + H) - psi(X) - H| <= K H / log^C X for X^(7/12 + eta) <= H <= X,
M. N. Huxley, On the difference between consecutive primes, Invent. Math. 15 (1972), 164 to 170,
the input of J. Wu 1993, Quart. J. Math. Oxford 44, display 3.3, page 117, and of Cai 2002
display 4.13. ROUTE BURST burst-20261211, session S3, KEEP GOING on target Cai2002, part p1 of
claude/Cai2002-S3-b1211.

The split follows Ingham's method as Huxley uses it on page 164: the truncated explicit formula
at a height T = X^(5/12 - eta/2), the difference ((X + H)^rho - X^rho)/rho bounded by H X^(beta - 1),
and the sum of X^(beta - 1) over the zeros up to T made small by Huxley's zero density estimate
together with the Vinogradov Korobov zero free region.

The zeros are written out in place, the set {rho | zeta(rho) = 0, 0 < Re rho < 1, |Im rho| <= T},
with multiplicity `analyticOrderNatAt riemannZeta rho`, so no simplicity of zeros is assumed.

* PROVED `wuHux_zeros_finite`: that set is finite, from Mathlib's
  `IsCompact.inter_riemannZetaZeros_finite`.
* LEAF `leaf_wuHux_explicit_formula`, class HARD, CITED: the truncated explicit formula,
  Davenport, Multiplicative Number Theory, chapter 17, displays 9 and 10, with T <= X.
* LEAF `leaf_wuHux_zero_count`, class HARD, CITED: N(T) << T log T, Davenport chapter 15.
* LEAF `leaf_wuHux_density`, class HARD, CITED: the Ingham Huxley zero density estimate
  N(sigma, T) << T^(12 (1 - sigma)/5) log^B T for 1/2 <= sigma <= 1, Huxley 1972 for
  3/4 <= sigma <= 1 and Ingham 1940 below, Ivic, The Riemann Zeta Function, Theorem 11.1.
* LEAF `leaf_wuHux_zero_free`, class HARD, CITED: the Vinogradov Korobov zero free region,
  beta <= 1 - c / (log^(2/3) (|gamma| + 3) (log log (|gamma| + 3))^(1/3)), Ford 2002 explicit.
* LEAF `leaf_wuHux_zero_sum`, class MEDIUM: Ingham's partial summation in sigma, the sum of
  X^(beta - 1) over the zeros up to T <= X^(5/12 - eta) is at most K / log^C X, from the three
  LEAFs above.
* PROVED `wuHux_cpow_diff`: |((X + H)^rho - X^rho)/rho| <= H X^(beta - 1), the integral of
  t^(rho - 1) over (X, X + H]; a workflow subagent wrote the proof, checked by the kernel here.
* PROVED `wu_huxley_psi_short_of_zeros`: the exact statement of `leaf_wu_huxley_psi_short` from
  `leaf_wuHux_explicit_formula`, `leaf_wuHux_zero_sum` and `wuHux_cpow_diff`, CONDITIONAL ON the
  first two.

No new definition. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR1Large

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- The nontrivial zeros of zeta with |Im rho| <= T form a finite set: they lie in the compact
rectangle [0, 1] x [-T, T], and Mathlib's `IsCompact.inter_riemannZetaZeros_finite` applies. -/
theorem wuHux_zeros_finite (T : ℝ) :
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}.Finite := by
  have hf := (IsCompact.reProdIm (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))
    (isCompact_Icc : IsCompact (Set.Icc (-T) T))).inter_riemannZetaZeros_finite
  apply hf.subset
  intro z hz
  refine ⟨?_, hz.1⟩
  exact ⟨⟨hz.2.1.le, hz.2.2.1.le⟩, abs_le.mp hz.2.2.2⟩

/-- LEAF: the truncated explicit formula for psi, Davenport, Multiplicative Number Theory,
chapter 17, displays 9 and 10, the form used by Huxley 1972 page 164: for 2 <= T <= X,
psi(X) = X - sum over the zeros rho with |gamma| <= T of X^rho / rho + O(X log^2 X / T), the zeros
counted with multiplicity. The terms log 2 pi, log (1 - X^(-2)) / 2, the jump of psi at an
integer X and the zeros with |gamma| = T are absorbed, since X / T >= 1. Class HARD, a CITED
wall; WAITING COPY of Davenport chapter 17. -/
theorem leaf_wuHux_explicit_formula :
    ∃ K : ℝ, 0 < K ∧ ∀ X T : ℝ, 2 ≤ X → 2 ≤ T → T ≤ X →
      ‖(Chebyshev.psi X : ℂ) - (X : ℂ) + ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
          (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ‖ ≤
        K * X * Real.log X ^ 2 / T := by
  sorry

/-- LEAF: the Riemann von Mangoldt bound N(T) << T log T for the number of nontrivial zeros
with |gamma| <= T, counted with multiplicity, Davenport, Multiplicative Number Theory, chapter 15,
display 1. Class HARD, a CITED wall; WAITING COPY of Davenport chapter 15. -/
theorem leaf_wuHux_zero_count :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 2 ≤ T →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T * Real.log T := by
  sorry

/-- LEAF: the Ingham Huxley zero density estimate N(sigma, T) << T^(12 (1 - sigma)/5) log^B T
uniformly for 1/2 <= sigma <= 1, where N(sigma, T) counts the zeros with beta >= sigma and
|gamma| <= T with multiplicity and B is a fixed power: Huxley 1972, Invent. Math. 15, 164 to 170,
gives T^(3 (1 - sigma)/(3 sigma - 1)) log^B T for 3/4 <= sigma <= 1, and Ingham 1940 gives
T^(3 (1 - sigma)/(2 - sigma)) log^5 T, at most the 12/5 exponent for sigma <= 3/4; the combined
form is Ivic, The Riemann Zeta Function, Theorem 11.1. Class HARD, a CITED wall; WAITING COPY of
Huxley 1972. -/
theorem leaf_wuHux_density :
    ∃ K B : ℝ, 0 < K ∧ ∀ T σ : ℝ, 2 ≤ T → 1 / 2 ≤ σ → σ ≤ 1 →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B := by
  sorry

/-- LEAF: the Vinogradov Korobov zero free region, I. M. Vinogradov 1958 and N. M. Korobov 1958,
in the explicit form of K. Ford, Proc. London Math. Soc. 85 (2002), 565 to 633: every nontrivial
zero rho = beta + i gamma has beta <= 1 - c / ((log (|gamma| + 3))^(2/3) (log log (|gamma| + 3))^(1/3)).
For |gamma| < 3 there are no zeros at all, and |gamma| + 3 >= |gamma| only weakens Ford's bound.
Class HARD, a CITED wall; WAITING COPY of Ford 2002. -/
theorem leaf_wuHux_zero_free :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      ρ.re ≤ 1 - c / (Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3)) := by
  sorry

/-- LEAF: Ingham's partial summation in sigma, the step of Huxley 1972 page 164 that turns the
density estimate into the short interval theorem. For T <= X^(5/12 - eta) the zeros with
beta < 1/2 give at most X^(-1/2) N(T) by `leaf_wuHux_zero_count`; for beta >= 1/2 write
X^(beta - 1) = X^(-1/2) + log X times the integral of X^(sigma - 1) over [1/2, beta], so their sum is
X^(-1/2) N(1/2, T) + log X times the integral of X^(sigma - 1) N(sigma, T) over [1/2, 1 - delta(T)],
delta(T) the width of `leaf_wuHux_zero_free` at height T; by `leaf_wuHux_density`,
X^(sigma - 1) T^(12 (1 - sigma)/5) <= X^(-12 eta (1 - sigma)/5) <= exp(-c' (log X)^(1/3) (log log X)^(-1/3)),
smaller than any power of log X. Class MEDIUM. -/
theorem leaf_wuHux_zero_sum :
    ∀ η C : ℝ, 0 < η → 0 < C → ∃ K : ℝ, 0 < K ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      ∀ T : ℝ, 2 ≤ T → T ≤ X ^ (5 / 12 - η) →
        ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
            (analyticOrderNatAt riemannZeta ρ : ℝ) * X ^ (ρ.re - 1) ≤
          K / Real.log X ^ C := by
  sorry

/-- Huxley 1972 page 164, the zero terms of the explicit formula at X + H and at X:
(X + H)^rho / rho - X^rho / rho is the integral of t^(rho - 1) over (X, X + H], and
|t^(rho - 1)| = t^(beta - 1) <= X^(beta - 1) there since beta < 1. PROVED; a workflow subagent
wrote the proof and the Lean kernel checked it here. -/
theorem wuHux_cpow_diff (X H : ℝ) (ρ : ℂ) (hX : 0 < X) (hH : 0 ≤ H) (hρ0 : 0 < ρ.re)
    (hρ1 : ρ.re < 1) :
    ‖((X + H : ℝ) : ℂ) ^ ρ / ρ - (X : ℂ) ^ ρ / ρ‖ ≤ H * X ^ (ρ.re - 1) := by
  have hr : -1 < (ρ - 1).re := by simp; linarith
  have hint := integral_cpow (a := X) (b := X + H) (r := ρ - 1) (Or.inl hr)
  simp only [sub_add_cancel] at hint
  have heq : ((X + H : ℝ) : ℂ) ^ ρ / ρ - (X : ℂ) ^ ρ / ρ
      = ∫ x in X..(X + H), (x : ℂ) ^ (ρ - 1) := by
    rw [hint, sub_div]
  rw [heq]
  have hb : ∀ x ∈ Set.uIoc X (X + H), ‖(x : ℂ) ^ (ρ - 1)‖ ≤ X ^ (ρ.re - 1) := by
    intro x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    have hx0 : 0 < x := lt_trans hX hx.1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp only [Complex.sub_re, Complex.one_re]
    exact Real.rpow_le_rpow_of_nonpos hX hx.1.le (by linarith)
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  calc _ ≤ X ^ (ρ.re - 1) * |X + H - X| := this
    _ = H * X ^ (ρ.re - 1) := by
      rw [add_sub_cancel_left, abs_of_nonneg hH, mul_comm]

/-- The exact statement of `leaf_wu_huxley_psi_short`, Huxley 1972, from the explicit formula at
X + H and at X with the same height T = X^(5/12 - eta'/2), eta' = min eta (1/6): the zero terms
differ by at most H times the sum of X^(beta - 1), which `leaf_wuHux_zero_sum` makes at most
K / log^C X, and the two error terms are O(X log^2 X / T) = O(H X^(-eta'/2) log^2 X), smaller than
H / log^C X for X large. CONDITIONAL ON `leaf_wuHux_explicit_formula` and `leaf_wuHux_zero_sum`. -/
theorem wu_huxley_psi_short_of_zeros : type_of% leaf_wu_huxley_psi_short := by
  intro η C hη hC
  obtain ⟨K1, hK1, EF⟩ := leaf_wuHux_explicit_formula
  set η' := min η (1 / 6) with hη'
  have hη'0 : 0 < η' := lt_min hη (by norm_num)
  have hη'η : η' ≤ η := min_le_left _ _
  have hη'6 : η' ≤ 1 / 6 := min_le_right _ _
  obtain ⟨K5, hK5, X5, ZS⟩ := leaf_wuHux_zero_sum (η' / 2) C (by positivity) hC
  have hlo := (isLittleO_log_rpow_rpow_atTop (C + 2) (show (0 : ℝ) < η' / 2 by positivity)).bound
    (show (0 : ℝ) < 1 / (12 * K1) by positivity)
  have hT2 : ∀ᶠ X : ℝ in atTop, (2 : ℝ) ≤ X ^ (5 / 12 - η' / 2) :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 5 / 12 - η' / 2 by linarith)).eventually_ge_atTop 2
  obtain ⟨x0, hx0⟩ := eventually_atTop.1
    ((hlo.and hT2).and ((eventually_ge_atTop (3 : ℝ)).and (eventually_ge_atTop X5)))
  refine ⟨K5 + 1, by positivity, x0, fun X hX H hH1 hH2 => ?_⟩
  obtain ⟨⟨hbig, hT2X⟩, hX3, hX5⟩ := hx0 X hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hXe : 0 < X ^ (η' / 2) := Real.rpow_pos_of_pos hX0 _
  have hlx : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]; linarith [Real.exp_one_lt_d9]
  have hlx0 : 0 < Real.log X := by linarith
  have hbig' : 12 * K1 * Real.log X ^ (C + 2) ≤ X ^ (η' / 2) := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlx0.le _), Real.norm_of_nonneg hXe.le] at hbig
    have := mul_le_mul_of_nonneg_left hbig (show (0 : ℝ) ≤ 12 * K1 by positivity)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
  set T := X ^ (5 / 12 - η' / 2) with hTdef
  have hT0 : 0 < T := by linarith
  have hTX : T ≤ X := by
    calc T ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = X := Real.rpow_one X
  have hH0 : 0 ≤ H := le_trans (Real.rpow_nonneg hX0.le _) hH1
  -- X / T is at most H X^(-eta'/2)
  have hXT : X / T ≤ H / X ^ (η' / 2) := by
    have e1 : X ^ ((7 / 12 + η') - η' / 2) = X / T := by
      rw [show (7 / 12 + η') - η' / 2 = 1 - (5 / 12 - η' / 2) by ring, Real.rpow_sub hX0,
        Real.rpow_one]
    rw [Real.rpow_sub hX0] at e1
    rw [← e1]
    have hHle : X ^ (7 / 12 + η') ≤ H :=
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans hH1
    exact div_le_div_of_nonneg_right hHle hXe.le
  set L := Real.log X with hLdef
  have hLC : 0 < L ^ C := Real.rpow_pos_of_pos hlx0 C
  have hL2 : L ^ (C + 2) = L ^ C * L ^ 2 := by
    rw [Real.rpow_add hlx0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  -- the two error terms
  have herr : 9 * K1 * X * L ^ 2 / T ≤ H / L ^ C := by
    have hk : 9 * K1 * L ^ 2 * L ^ C ≤ X ^ (η' / 2) := by
      have : 9 * K1 * L ^ 2 * L ^ C = 9 * K1 * L ^ (C + 2) := by rw [hL2]; ring
      rw [this]
      have : 0 ≤ K1 * L ^ (C + 2) := by positivity
      linarith
    calc 9 * K1 * X * L ^ 2 / T = 9 * K1 * L ^ 2 * (X / T) := by ring
      _ ≤ 9 * K1 * L ^ 2 * (H / X ^ (η' / 2)) :=
          mul_le_mul_of_nonneg_left hXT (by positivity)
      _ ≤ H / L ^ C := by
          rw [mul_div_assoc', div_le_div_iff₀ hXe hLC]
          have := mul_le_mul_of_nonneg_left hk hH0
          nlinarith
  have hlXH0 : 0 ≤ Real.log (X + H) := Real.log_nonneg (by linarith)
  have hlXH : Real.log (X + H) ≤ 2 * L := by
    have := Real.log_le_log (by linarith) (show X + H ≤ 2 * X by linarith)
    rw [Real.log_mul (by norm_num) hX0.ne'] at this
    linarith [Real.log_two_lt_d9]
  have E1 := EF (X + H) T (by linarith) hT2X (by linarith)
  have E0 := EF X T (by linarith) hT2X hTX
  have hZ := ZS X hX5 T hT2X le_rfl
  have hE1 : K1 * (X + H) * Real.log (X + H) ^ 2 / T ≤ 8 * K1 * X * L ^ 2 / T := by
    apply div_le_div_of_nonneg_right _ hT0.le
    have h1 : Real.log (X + H) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ hlXH0 hlXH 2
    have h2 : K1 * (X + H) ≤ K1 * (2 * X) := mul_le_mul_of_nonneg_left (by linarith) hK1.le
    calc K1 * (X + H) * Real.log (X + H) ^ 2 ≤ K1 * (2 * X) * (2 * L) ^ 2 :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 8 * K1 * X * L ^ 2 := by ring
  -- the zero terms
  set S1 := ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
    (analyticOrderNatAt riemannZeta ρ : ℂ) * ((X + H : ℝ) : ℂ) ^ ρ / ρ with hS1
  set S0 := ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
    (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ with hS0
  have hS : ‖S1 - S0‖ ≤ H * (K5 / L ^ C) := by
    rw [hS1, hS0, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hZ hH0)
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro ρ hρ
    obtain ⟨-, h0, h1, -⟩ := (Set.Finite.mem_toFinset _).1 hρ
    rw [show (analyticOrderNatAt riemannZeta ρ : ℂ) * ((X + H : ℝ) : ℂ) ^ ρ / ρ -
        (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ =
        (analyticOrderNatAt riemannZeta ρ : ℂ) * (((X + H : ℝ) : ℂ) ^ ρ / ρ - (X : ℂ) ^ ρ / ρ)
        by ring, norm_mul, Complex.norm_natCast]
    calc (analyticOrderNatAt riemannZeta ρ : ℝ) * ‖((X + H : ℝ) : ℂ) ^ ρ / ρ - (X : ℂ) ^ ρ / ρ‖
        ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * (H * X ^ (ρ.re - 1)) :=
          mul_le_mul_of_nonneg_left (wuHux_cpow_diff X H ρ hX0 hH0 h0 h1)
            (Nat.cast_nonneg _)
      _ = H * ((analyticOrderNatAt riemannZeta ρ : ℝ) * X ^ (ρ.re - 1)) := by ring
  have hid : ((Chebyshev.psi (X + H) - Chebyshev.psi X - H : ℝ) : ℂ) =
      ((Chebyshev.psi (X + H) : ℂ) - ((X + H : ℝ) : ℂ) + S1) -
        ((Chebyshev.psi X : ℂ) - (X : ℂ) + S0) - (S1 - S0) := by
    push_cast; ring
  have hn : |Chebyshev.psi (X + H) - Chebyshev.psi X - H| =
      ‖((Chebyshev.psi (X + H) - Chebyshev.psi X - H : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hn, hid]
  calc _ ≤ ‖(Chebyshev.psi (X + H) : ℂ) - ((X + H : ℝ) : ℂ) + S1‖ +
        ‖(Chebyshev.psi X : ℂ) - (X : ℂ) + S0‖ + ‖S1 - S0‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ 8 * K1 * X * L ^ 2 / T + K1 * X * L ^ 2 / T + H * (K5 / L ^ C) :=
        add_le_add (add_le_add (E1.trans hE1) E0) hS
    _ = 9 * K1 * X * L ^ 2 / T + H * (K5 / L ^ C) := by ring
    _ ≤ H / L ^ C + H * (K5 / L ^ C) := by linarith
    _ = (K5 + 1) * H / L ^ C := by ring

#print axioms wuHux_zeros_finite
#print axioms wuHux_cpow_diff
#print axioms wu_huxley_psi_short_of_zeros

end LeanLab.Cai2002
