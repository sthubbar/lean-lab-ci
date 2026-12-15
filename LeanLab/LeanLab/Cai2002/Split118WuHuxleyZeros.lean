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
* PROVED here `leaf_wuHux_explicit_formula`: the truncated explicit formula, Davenport,
  Multiplicative Number Theory, chapter 17, displays 9 and 10, with T <= X, from the importable
  `Split118WuHuxleyExpl.psi_explicit_formula_truncated` and the band count `wuHux_band_count`.
* PROVED here `leaf_wuHux_zero_count`: N(T) << T log T, Davenport chapter 15, display 1, is
  now proved from the in-tree window count `PNTPort.ExplicitPsi1.fiber_count`, so the
  import of `PNTPort.ExplicitPsi1.ZeroSum` is the one new import of this file.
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
import LeanLab.PNTPort.ExplicitPsi1.ZeroSum
import LeanLab.Cai2002.Split118WuHuxleyExpl

open Filter Finset Real
noncomputable section
set_option maxHeartbeats 1000000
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

/-- Zeros of zeta in the unit band just above `T` number `O(log T)` with multiplicity, from the
in-tree window count `PNTPort.ExplicitPsi1.fiber_count`. Splitting at the integer `ceil T` puts the
band inside two consecutive unit windows `n - 1 < |Im| <= n`. -/
private theorem wuHux_band_count (C2 : ℝ) (hC2 : 0 ≤ C2)
    (hfib : ∀ n : ℕ, 5 ≤ n → ∀ s : Finset ℂ,
      (∀ ρ ∈ s, riemannZeta ρ = 0 ∧ (n : ℝ) - 1 < |ρ.im| ∧ |ρ.im| ≤ (n : ℝ)) →
        ∑ ρ ∈ s, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ 4 * C2 * Real.log n)
    (T : ℝ) (hT : 5 ≤ T) (s : Finset ℂ)
    (hs : ∀ ρ ∈ s, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im| ∧ |ρ.im| ≤ T + 1) :
    ∑ ρ ∈ s, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ 32 * C2 * Real.log T := by
  classical
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  set n : ℕ := Nat.ceil T with hndef
  have hnT : T ≤ (n : ℝ) := by rw [hndef]; exact Nat.le_ceil T
  have hTn : (n : ℝ) < T + 1 := by
    rw [hndef]; exact Nat.ceil_lt_add_one (by linarith)
  have hn5 : 5 ≤ n := by
    have h : (5 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast h
  set s1 : Finset ℂ := s.filter (fun ρ => |ρ.im| ≤ (n : ℝ)) with hs1
  set s2 : Finset ℂ := s.filter (fun ρ => ¬ (|ρ.im| ≤ (n : ℝ))) with hs2
  have hsplit := Finset.sum_filter_add_sum_filter_not s (fun ρ => |ρ.im| ≤ (n : ℝ))
    (fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ))
  have hb1 : ∑ ρ ∈ s1, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ 4 * C2 * Real.log n := by
    rw [hs1]
    refine hfib n hn5 _ ?_
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨hρs, hρn⟩ := hρ
    obtain ⟨hz, h0, h1, hlt, -⟩ := hs ρ hρs
    exact ⟨hz, by linarith, hρn⟩
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hb2 : ∑ ρ ∈ s2, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ 4 * C2 * Real.log (n + 1) := by
    rw [← hcast, hs2]
    refine hfib (n + 1) (by omega) _ ?_
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨hρs, hρn⟩ := hρ
    push_neg at hρn
    obtain ⟨hz, h0, h1, -, hle⟩ := hs ρ hρs
    refine ⟨hz, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  have hn2 : (n : ℝ) ≤ 2 * T := by linarith
  have hn12 : ((n : ℝ) + 1) ≤ 2 * T := by linarith
  have hlog1 : Real.log (n : ℝ) ≤ 2 * Real.log T := by
    have h0 : (0 : ℝ) < (n : ℝ) := by linarith
    have h1 : Real.log (n : ℝ) ≤ Real.log (2 * T) := Real.log_le_log h0 hn2
    have h2 : Real.log (2 * T) = Real.log 2 + Real.log T :=
      Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlog2 : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log T := by
    have h0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * T) := Real.log_le_log h0 hn12
    have h2 : Real.log (2 * T) = Real.log 2 + Real.log T :=
      Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
    linarith
  calc ∑ ρ ∈ s, (analyticOrderNatAt riemannZeta ρ : ℝ)
      = ∑ ρ ∈ s1, (analyticOrderNatAt riemannZeta ρ : ℝ)
        + ∑ ρ ∈ s2, (analyticOrderNatAt riemannZeta ρ : ℝ) := hsplit.symm
    _ ≤ 4 * C2 * Real.log n + 4 * C2 * Real.log (n + 1) := add_le_add hb1 hb2
    _ ≤ 32 * C2 * Real.log T := by nlinarith [hlog1, hlog2, hC2]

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

/-- PROVED here: the truncated explicit formula for psi, Davenport, Multiplicative Number Theory,
chapter 17, displays 9 and 10, the form used by Huxley 1972 page 164: for 2 <= T <= X,
psi(X) = X - sum over the zeros rho with |gamma| <= T of X^rho / rho + O(X log^2 X / T), the zeros
counted with multiplicity. The proof applies `psi_explicit_formula_truncated` at the good height
T' in [max T 5, max T 5 + 1] of `PNTPort.ZetaZeros.good_height_full`, whose zero sum differs from
the one at T only on the unit band above T, counted by `wuHux_band_count`; an integer X is moved by
one shift delta to a non-integer X + delta and delta is sent to zero. The statement is unchanged. -/
theorem leaf_wuHux_explicit_formula :
    ∃ K : ℝ, 0 < K ∧ ∀ X T : ℝ, 2 ≤ X → 2 ≤ T → T ≤ X →
      ‖(Chebyshev.psi X : ℂ) - (X : ℂ) + ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
          (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ‖ ≤
        K * X * Real.log X ^ 2 / T := by
  obtain ⟨A, hA, hform⟩ := psi_explicit_formula_truncated
  obtain ⟨C1, hC1, hgood⟩ := LeanLab.PNTPort.ZetaZeros.good_height_full
  obtain ⟨C2, hC2, hfib⟩ := LeanLab.PNTPort.ExplicitPsi1.fiber_count
  classical
  set B6 : ℝ := ∑ ρ ∈ (wuHux_zeros_finite 6).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)
    with hB6def
  have hB6 : 0 ≤ B6 := by rw [hB6def]; exact Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨800 * A * (1 + C1) + 800 * B6 + 8000 * C2 + 400, by positivity, ?_⟩
  intro X T hX hT hTX
  have hX0 : 0 < X := by linarith
  have hT0 : 0 < T := by linarith
  -- the good height just above T
  set T0 : ℝ := max T 5 with hT0def
  have hT05 : 5 ≤ T0 := le_max_right _ _
  have hTT0 : T ≤ T0 := le_max_left _ _
  obtain ⟨T', hT'mem, hT'gh⟩ := hgood T0 hT05
  obtain ⟨hT'1, hT'2⟩ := hT'mem
  have hT'5 : 5 ≤ T' := le_trans hT05 hT'1
  have hT'0 : 0 < T' := by linarith
  have hTT' : T ≤ T' := le_trans hTT0 hT'1
  have hT'le : T' ≤ 4 * T := by
    have hT0le : T0 ≤ T + 5 := by rw [hT0def]; exact max_le (by linarith) (by linarith)
    linarith
  -- the strip hypothesis at the positive height
  have hstripPos : ∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2,
      riemannZeta ((σ : ℂ) + Complex.I * (T' : ℂ)) ≠ 0 ∧
        ‖deriv riemannZeta ((σ : ℂ) + Complex.I * (T' : ℂ)) /
          riemannZeta ((σ : ℂ) + Complex.I * (T' : ℂ))‖ ≤ C1 * Real.log T' ^ 2 := by
    intro σ hσ
    obtain ⟨hne, hb⟩ := hT'gh σ hσ
    have h0 : 0 ≤ Real.log T0 := Real.log_nonneg (by linarith)
    have hle : Real.log T0 ≤ Real.log T' := Real.log_le_log (by linarith) hT'1
    have hsq : Real.log T0 ^ 2 ≤ Real.log T' ^ 2 := by nlinarith
    exact ⟨hne, le_trans hb (mul_le_mul_of_nonneg_left hsq hC1.le)⟩
  -- and at the negative one, by conjugation
  have hstrip : ∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ y ∈ ({T', -T'} : Set ℝ),
      riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I) ≠ 0 ∧
        ‖deriv riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I) /
          riemannZeta ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C1 * Real.log T' ^ 2 := by
    intro σ hσ y hy
    rcases hy with hy1 | hy1
    · rw [hy1]
      obtain ⟨hne, hb⟩ := hstripPos σ hσ
      have he : ((σ : ℂ) + (T' : ℂ) * Complex.I) = ((σ : ℂ) + Complex.I * (T' : ℂ)) := by
        rw [mul_comm]
      rw [he]; exact ⟨hne, hb⟩
    · rw [hy1]
      obtain ⟨hne, hb⟩ := hstripPos σ hσ
      have he : ((σ : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I) =
          (starRingEnd ℂ) ((σ : ℂ) + Complex.I * (T' : ℂ)) := by
        apply Complex.ext <;> simp
      refine ⟨?_, ?_⟩
      · intro h
        rw [he, riemannZeta_conj] at h
        exact hne (by
          have hz := congrArg (starRingEnd ℂ) h
          simpa using hz)
      · have hc := logDerivZeta_conj ((σ : ℂ) + Complex.I * (T' : ℂ))
        simp only [Pi.div_apply] at hc ⊢
        rw [he, hc, Complex.norm_conj]
        exact hb
  -- the zeros up to T sit inside the zeros up to T'
  have hsub : (wuHux_zeros_finite T).toFinset ⊆ (wuHux_zeros_finite T').toFinset := by
    refine Set.Finite.toFinset_mono ?_
    intro ρ hρ
    simp only [Set.mem_setOf_eq] at hρ ⊢
    exact ⟨hρ.1, hρ.2.1, hρ.2.2.1, le_trans hρ.2.2.2 hTT'⟩
  -- each extra zero costs at most x / T, and there are at most 32 C2 log T of them (or B6)
  have hdisc : ∀ x : ℝ, 2 ≤ x →
      ‖∑ ρ ∈ (wuHux_zeros_finite T').toFinset \ (wuHux_zeros_finite T).toFinset,
          (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
        (B6 + 32 * C2 * Real.log T) * (x / T) := by
    intro x hx
    have hx1 : 1 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    set Sd : Finset ℂ := (wuHux_zeros_finite T').toFinset \ (wuHux_zeros_finite T).toFinset
      with hSddef
    have hmemT' : ∀ ρ ∈ Sd,
        riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T' := by
      intro ρ hρ
      rw [hSddef] at hρ
      have h1 := (Finset.mem_sdiff.mp hρ).1
      simpa only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] using h1
    have hmem : ∀ ρ ∈ Sd, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im| := by
      intro ρ hρ
      obtain ⟨hz, h0, h1, -⟩ := hmemT' ρ hρ
      rw [hSddef] at hρ
      have h2 := (Finset.mem_sdiff.mp hρ).2
      refine ⟨hz, h0, h1, ?_⟩
      by_contra hcon
      exact h2 (by
        simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
        exact ⟨hz, h0, h1, le_of_not_gt hcon⟩)
    have hterm : ∀ ρ ∈ Sd,
        ‖(analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖
          ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * (x / T) := by
      intro ρ hρ
      obtain ⟨hz, h0, h1, hlt⟩ := hmem ρ hρ
      have hρnorm : T < ‖ρ‖ := lt_of_lt_of_le hlt (Complex.abs_im_le_norm ρ)
      have hρpos : (0 : ℝ) < ‖ρ‖ := lt_trans hT0 hρnorm
      have hxpow : x ^ ρ.re ≤ x := by
        have h2 := Real.rpow_le_rpow_of_exponent_le hx1 (le_of_lt h1)
        simpa using h2
      have hm0 : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) := by positivity
      have hxp : (0 : ℝ) ≤ x ^ ρ.re := by positivity
      rw [norm_div, norm_mul, Complex.norm_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (show (0 : ℝ) < x by linarith)]
      have hxle : x ≤ (x / T) * ‖ρ‖ := by
        have h1 : x / T * T ≤ x / T * ‖ρ‖ :=
          mul_le_mul_of_nonneg_left (le_of_lt hρnorm) (by positivity)
        have h2 : x / T * T = x := by field_simp
        linarith
      rw [div_le_iff₀ hρpos]
      nlinarith [hxpow, hxle, hm0, mul_le_mul_of_nonneg_left hxle hm0,
        mul_le_mul_of_nonneg_left hxpow hm0]
    have hcounteq : ∑ ρ ∈ Sd, (analyticOrderNatAt riemannZeta ρ : ℝ)
        ≤ B6 + 32 * C2 * Real.log T := by
      rcases le_or_gt 5 T with h5 | h5
      · have hT0eq : T0 = T := by rw [hT0def]; exact max_eq_left (by linarith)
        have hband := wuHux_band_count C2 hC2.le hfib T h5 Sd (by
          intro ρ hρ
          obtain ⟨hz, h0, h1, hle⟩ := hmemT' ρ hρ
          exact ⟨hz, h0, h1, (hmem ρ hρ).2.2.2, by linarith [hle, hT'2, hT0eq]⟩)
        linarith [hB6]
      · have hT0eq : T0 = 5 := by rw [hT0def]; exact max_eq_right (by linarith)
        have hsub6 : Sd ⊆ (wuHux_zeros_finite 6).toFinset := by
          intro ρ hρ
          obtain ⟨hz, h0, h1, hle⟩ := hmemT' ρ hρ
          simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
          exact ⟨hz, h0, h1, by linarith [hle, hT'2, hT0eq]⟩
        have hmono := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ)) hsub6
          (fun _ _ _ => by positivity)
        rw [hB6def]
        have hlog2 : 0 ≤ 32 * C2 * Real.log T := by
          have hlt : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
          positivity
        linarith
    calc ‖∑ ρ ∈ Sd, (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖
        ≤ ∑ ρ ∈ Sd, ‖(analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Sd, (analyticOrderNatAt riemannZeta ρ : ℝ) * (x / T) := Finset.sum_le_sum hterm
      _ = (∑ ρ ∈ Sd, (analyticOrderNatAt riemannZeta ρ : ℝ)) * (x / T) := by rw [Finset.sum_mul]
      _ ≤ (B6 + 32 * C2 * Real.log T) * (x / T) :=
          mul_le_mul_of_nonneg_right hcounteq (by positivity)
  -- the heart, for non-integer x
  have key : ∀ x : ℝ, 2 ≤ x → T ≤ x → (∀ k : ℕ, (k : ℝ) ≠ x) →
      ‖(Chebyshev.psi x : ℂ) - (x : ℂ) + ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
          (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖
        ≤ (100 * A * (1 + C1) + 100 * B6 + 1000 * C2 + 50) * x * Real.log x ^ 2 / T := by
    intro x hx hTx hxni
    have hx0 : 0 < x := by linarith
    have hlx : 0 < Real.log x := Real.log_pos (by linarith)
    have hmain := hform hx hT'5 hC1.le hxni hstrip (wuHux_zeros_finite T')
    have hb1 : ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
        ∑ ρ ∈ (wuHux_zeros_finite T').toFinset,
          (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖
        ≤ A * (1 + C1) * (x * Real.log x ^ 2 / T' + Real.log x +
            x * Real.log T' ^ 2 / T') := by
      exact hmain
    -- the estimates, with the divisions cleared by field_simp
    have hmul1 : x * Real.log x ^ 2 / T' ≤ x * Real.log x ^ 2 / T := by
      have hnn : (0 : ℝ) ≤ x * Real.log x ^ 2 := by positivity
      field_simp
      nlinarith [hnn, hTT', hT'0, hT0]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log x := by
      have h3 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
      nlinarith [Real.log_two_gt_d9]
    have hmul2 : Real.log x ≤ 2 * (x * Real.log x ^ 2 / T) := by
      field_simp
      nlinarith [hlx, hlog2, hTx, hx0]
    have hlogT' : Real.log T' ≤ 3 * Real.log x := by
      have h1 : Real.log T' ≤ Real.log (4 * T) := Real.log_le_log hT'0 hT'le
      have h2 : Real.log (4 * T) = Real.log 4 + Real.log T :=
        Real.log_mul (by norm_num) (by linarith)
      have h3 : Real.log T ≤ Real.log x := Real.log_le_log hT0 hTx
      have h4 : Real.log 4 ≤ 2 * Real.log x := by
        have h5 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
        have h6 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
        rw [h5]; linarith
      rw [h2] at h1; linarith
    have hmul3 : x * Real.log T' ^ 2 / T' ≤ 20 * (x * Real.log x ^ 2 / T) := by
      have hlogT'0 : 0 ≤ Real.log T' := Real.log_nonneg (by linarith)
      have hsq : Real.log T' ^ 2 ≤ 9 * Real.log x ^ 2 := by nlinarith [hlogT', hlogT'0, hlx]
      have hstep1 : x * Real.log T' ^ 2 / T' ≤ x * Real.log T' ^ 2 / T :=
        div_le_div_of_nonneg_left (by positivity) hT0 hTT'
      have hstep2 : x * Real.log T' ^ 2 / T ≤ 9 * (x * Real.log x ^ 2 / T) := by
        rw [div_le_iff₀ hT0]
        have h4 : 9 * (x * Real.log x ^ 2 / T) * T = 9 * (x * Real.log x ^ 2) := by
          field_simp
        rw [h4]
        calc x * Real.log T' ^ 2 ≤ x * (9 * Real.log x ^ 2) :=
              mul_le_mul_of_nonneg_left hsq hx0.le
          _ = 9 * (x * Real.log x ^ 2) := by ring
      have hstep3 : 9 * (x * Real.log x ^ 2 / T) ≤ 20 * (x * Real.log x ^ 2 / T) := by
        have hnn : (0 : ℝ) ≤ x * Real.log x ^ 2 / T := by positivity
        linarith
      linarith [hstep1, hstep2, hstep3]
    have hmul4 : (B6 + 32 * C2 * Real.log T) * (x / T)
        ≤ (32 * B6 + 800 * C2) * (x * Real.log x ^ 2 / T) := by
      have hlogT : Real.log T ≤ Real.log x := Real.log_le_log hT0 hTx
      have hq : (1 / 4 : ℝ) ≤ Real.log x ^ 2 := by nlinarith [hlog2]
      have hin : B6 + 32 * C2 * Real.log T ≤ (32 * B6 + 800 * C2) * Real.log x ^ 2 := by
        have h1 : Real.log x ≤ 25 * Real.log x ^ 2 := by
          have h2 : (0 : ℝ) ≤ Real.log x := le_of_lt hlx
          have h3 : (0 : ℝ) ≤ 25 * Real.log x - 1 := by linarith [hlog2]
          nlinarith [mul_nonneg h2 h3]
        have h4 : (1 : ℝ) ≤ 32 * Real.log x ^ 2 := by linarith [hq]
        have hA : B6 ≤ 32 * B6 * Real.log x ^ 2 := by nlinarith [hB6, h4]
        have hC2' : (0 : ℝ) ≤ 32 * C2 := by linarith
        have hB1 : 32 * C2 * Real.log T ≤ 32 * C2 * Real.log x :=
          mul_le_mul_of_nonneg_left hlogT hC2'
        have hB2 : 32 * C2 * Real.log x ≤ 32 * C2 * (25 * Real.log x ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hC2'
        have hB3 : 32 * C2 * (25 * Real.log x ^ 2) = 800 * C2 * Real.log x ^ 2 := by ring
        linarith [hA, hB1, hB2, hB3]
      have hpos : (0 : ℝ) < x / T := by positivity
      calc (B6 + 32 * C2 * Real.log T) * (x / T)
          ≤ ((32 * B6 + 800 * C2) * Real.log x ^ 2) * (x / T) :=
            mul_le_mul_of_nonneg_right hin (le_of_lt hpos)
        _ = (32 * B6 + 800 * C2) * (x * Real.log x ^ 2 / T) := by ring
    have hcomb : x * Real.log x ^ 2 / T' + Real.log x + x * Real.log T' ^ 2 / T'
        ≤ 30 * (x * Real.log x ^ 2 / T) := by linarith
    -- reassemble
    have hsd := Finset.sum_sdiff hsub (f := fun ρ =>
      (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ)
    have hsplit : (∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
          (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ)
        + ∑ ρ ∈ (wuHux_zeros_finite T').toFinset \ (wuHux_zeros_finite T).toFinset,
            (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ
        = ∑ ρ ∈ (wuHux_zeros_finite T').toFinset,
            (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
      rw [add_comm]; exact hsd
    have hEq : (Chebyshev.psi x : ℂ) - (x : ℂ) + ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
          (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ
        = ((Chebyshev.psi x : ℂ) - (x : ℂ) + ∑ ρ ∈ (wuHux_zeros_finite T').toFinset,
              (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ)
          - ∑ ρ ∈ (wuHux_zeros_finite T').toFinset \ (wuHux_zeros_finite T).toFinset,
              (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
      rw [← hsplit]; ring
    have hfin := hdisc x hx
    have hnorm := norm_sub_le ((Chebyshev.psi x : ℂ) - (x : ℂ) +
        ∑ ρ ∈ (wuHux_zeros_finite T').toFinset,
          (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ)
      (∑ ρ ∈ (wuHux_zeros_finite T').toFinset \ (wuHux_zeros_finite T).toFinset,
        (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ)
    have hA1 : 0 ≤ A * (1 + C1) := by positivity
    have hmain2 : A * (1 + C1) * (x * Real.log x ^ 2 / T' + Real.log x +
        x * Real.log T' ^ 2 / T') ≤ A * (1 + C1) * (30 * (x * Real.log x ^ 2 / T)) :=
      mul_le_mul_of_nonneg_left hcomb hA1
    have hP0 : (0 : ℝ) ≤ x * Real.log x ^ 2 / T := by positivity
    have hKP : 30 * (A * (1 + C1)) + (32 * B6 + 800 * C2)
        ≤ 100 * A * (1 + C1) + 100 * B6 + 1000 * C2 + 50 := by
      have hA1' : 0 ≤ A * (1 + C1) := by positivity
      nlinarith [hA1', hB6, hC2.le]
    calc ‖(Chebyshev.psi x : ℂ) - (x : ℂ) + ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
          (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖
        = ‖((Chebyshev.psi x : ℂ) - (x : ℂ) + ∑ ρ ∈ (wuHux_zeros_finite T').toFinset,
              (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ)
            - ∑ ρ ∈ (wuHux_zeros_finite T').toFinset \ (wuHux_zeros_finite T).toFinset,
                (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ := by
          rw [hEq]
      _ ≤ ‖(Chebyshev.psi x : ℂ) - (x : ℂ) + ∑ ρ ∈ (wuHux_zeros_finite T').toFinset,
            (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖
          + ‖∑ ρ ∈ (wuHux_zeros_finite T').toFinset \ (wuHux_zeros_finite T).toFinset,
              (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ := hnorm
      _ ≤ A * (1 + C1) * (x * Real.log x ^ 2 / T' + Real.log x + x * Real.log T' ^ 2 / T')
            + (B6 + 32 * C2 * Real.log T) * (x / T) := add_le_add hb1 hfin
      _ ≤ A * (1 + C1) * (30 * (x * Real.log x ^ 2 / T))
            + (32 * B6 + 800 * C2) * (x * Real.log x ^ 2 / T) := add_le_add hmain2 hmul4
      _ = (30 * (A * (1 + C1)) + (32 * B6 + 800 * C2)) * (x * Real.log x ^ 2 / T) := by ring
      _ ≤ (100 * A * (1 + C1) + 100 * B6 + 1000 * C2 + 50) * (x * Real.log x ^ 2 / T) :=
          mul_le_mul_of_nonneg_right hKP hP0
      _ = (100 * A * (1 + C1) + 100 * B6 + 1000 * C2 + 50) * x * Real.log x ^ 2 / T := by
          ring
  by_cases hint : ∀ k : ℕ, (k : ℝ) ≠ X
  · have hP0 : (0 : ℝ) ≤ X * Real.log X ^ 2 / T := by positivity
    have hle : 100 * A * (1 + C1) + 100 * B6 + 1000 * C2 + 50
        ≤ 800 * A * (1 + C1) + 800 * B6 + 8000 * C2 + 400 := by
      have hA1 : 0 ≤ A * (1 + C1) := by positivity
      nlinarith [hA1, hB6, hC2.le]
    refine le_trans (key X hX hTX hint) ?_
    have hmul := mul_le_mul_of_nonneg_right hle hP0
    calc (100 * A * (1 + C1) + 100 * B6 + 1000 * C2 + 50) * X * Real.log X ^ 2 / T
        = (100 * A * (1 + C1) + 100 * B6 + 1000 * C2 + 50)
            * (X * Real.log X ^ 2 / T) := by ring
      _ ≤ (800 * A * (1 + C1) + 800 * B6 + 8000 * C2 + 400)
            * (X * Real.log X ^ 2 / T) := hmul
      _ = (800 * A * (1 + C1) + 800 * B6 + 8000 * C2 + 400) * X * Real.log X ^ 2 / T := by
          ring
  · -- an integer X: shift right by δ and let δ go to zero
    push_neg at hint
    obtain ⟨m, hm⟩ := hint
    set N : ℝ := ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
      (analyticOrderNatAt riemannZeta ρ : ℝ) with hNdef
    have hN0 : 0 ≤ N := by rw [hNdef]; exact Finset.sum_nonneg fun _ _ => by positivity
    have hgoalP : (0 : ℝ) ≤ X * Real.log X ^ 2 / T := by positivity
    have hstep : ∀ δ : ℝ, 0 < δ → δ < 1 →
        ‖(Chebyshev.psi X : ℂ) - (X : ℂ) + ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
            (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ‖
          ≤ 8 * (100 * A * (1 + C1) + 100 * B6 + 1000 * C2 + 50)
              * (X * Real.log X ^ 2 / T) + δ * (N + 1) := by
      intro δ hδ0 hδ1
      set y : ℝ := X + δ with hydef
      have hyX : X < y := by rw [hydef]; linarith
      have hy2 : 2 ≤ y := by rw [hydef]; linarith
      have hy1 : y < ((m : ℕ) : ℝ) + 1 := by rw [hydef, ← hm]; linarith
      have hyint : ∀ k : ℕ, (k : ℝ) ≠ y := by
        intro k hk
        have hkgt : m < k := by
          have hlt : ((m : ℕ) : ℝ) < (k : ℝ) := by rw [hm, hk]; exact hyX
          exact_mod_cast hlt
        have hklt : k < m + 1 := by
          have hlt : (k : ℝ) < ((m : ℕ) : ℝ) + 1 := by rw [hk]; exact hy1
          have hlt2 : (k : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast hlt2
        omega
      have hpsi : Chebyshev.psi y = Chebyshev.psi X := by
        rw [Chebyshev.psi_eq_psi_coe_floor y]
        have hfloor : ⌊y⌋₊ = m := by
          rw [Nat.floor_eq_iff (by linarith : (0 : ℝ) ≤ y)]
          exact ⟨by linarith [hyX, hm], hy1⟩
        rw [hfloor, hm]
      have hky := key y hy2 (le_trans hTX (le_of_lt hyX)) hyint
      have hdiscδ : ‖∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
            (analyticOrderNatAt riemannZeta ρ : ℂ) *
              (((y : ℂ) ^ ρ) - ((X : ℂ) ^ ρ)) / ρ‖ ≤ δ * N := by
        have hterm : ∀ ρ ∈ (wuHux_zeros_finite T).toFinset,
            ‖(analyticOrderNatAt riemannZeta ρ : ℂ) *
              (((y : ℂ) ^ ρ) - ((X : ℂ) ^ ρ)) / ρ‖
              ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * δ := by
          intro ρ hρ
          simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hρ
          obtain ⟨hz, h0, h1, -⟩ := hρ
          have hcd := wuHux_cpow_diff X δ ρ hX0 (le_of_lt hδ0) h0 h1
          have hyc : ((y : ℂ)) = (((X + δ : ℝ)) : ℂ) := by rw [hydef]
          have hnormy : ‖(((y : ℂ) ^ ρ) - ((X : ℂ) ^ ρ)) / ρ‖ ≤ δ := by
            rw [hyc] at hcd ⊢
            have hsub : (((((X + δ : ℝ)) : ℂ) ^ ρ) - ((X : ℂ) ^ ρ)) / ρ
                = ((X + δ : ℝ) : ℂ) ^ ρ / ρ - (X : ℂ) ^ ρ / ρ := by ring
            rw [hsub]
            refine hcd.trans ?_
            have h1le : X ^ (ρ.re - 1) ≤ 1 := by
              have hpow := Real.rpow_le_rpow_of_exponent_le
                (le_of_lt (by linarith : (1 : ℝ) < X)) (show ρ.re - 1 ≤ 0 by linarith)
              simpa using hpow
            nlinarith [h1le, hδ0.le]
          have hm0 : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) := by positivity
          have hnormm : ‖(analyticOrderNatAt riemannZeta ρ : ℂ) *
                (((y : ℂ) ^ ρ) - ((X : ℂ) ^ ρ)) / ρ‖
              = (analyticOrderNatAt riemannZeta ρ : ℝ) *
                  ‖(((y : ℂ) ^ ρ) - ((X : ℂ) ^ ρ)) / ρ‖ := by
            rw [norm_div, norm_mul, Complex.norm_natCast, mul_div_assoc, norm_div]
          rw [hnormm]
          exact mul_le_mul_of_nonneg_left hnormy hm0
        calc ‖∑ ρ ∈ (wuHux_zeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℂ) *
              (((y : ℂ) ^ ρ) - ((X : ℂ) ^ ρ)) / ρ‖
            ≤ ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
                ‖(analyticOrderNatAt riemannZeta ρ : ℂ) *
                  (((y : ℂ) ^ ρ) - ((X : ℂ) ^ ρ)) / ρ‖ := norm_sum_le _ _
          _ ≤ ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
                (analyticOrderNatAt riemannZeta ρ : ℝ) * δ := Finset.sum_le_sum hterm
          _ = N * δ := by rw [hNdef, Finset.sum_mul]
          _ = δ * N := by ring
      have hrecomb : (Chebyshev.psi X : ℂ) - (X : ℂ) + ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
            (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ
          = ((Chebyshev.psi y : ℂ) - (y : ℂ) + ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
              (analyticOrderNatAt riemannZeta ρ : ℂ) * (y : ℂ) ^ ρ / ρ)
            + ((y : ℂ) - (X : ℂ))
            - ∑ ρ ∈ (wuHux_zeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℂ) *
                (((y : ℂ) ^ ρ) - ((X : ℂ) ^ ρ)) / ρ := by
        rw [hpsi]
        have hD : ∑ ρ ∈ (wuHux_zeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℂ) *
              (((y : ℂ) ^ ρ) - ((X : ℂ) ^ ρ)) / ρ
            = (∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
                (analyticOrderNatAt riemannZeta ρ : ℂ) * (y : ℂ) ^ ρ / ρ)
              - ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
                  (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro ρ _
          ring
        rw [hD]
        ring
      rw [hrecomb]
      have hn1 := norm_add_le ((Chebyshev.psi y : ℂ) - (y : ℂ) +
        ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
          (analyticOrderNatAt riemannZeta ρ : ℂ) * (y : ℂ) ^ ρ / ρ) ((y : ℂ) - (X : ℂ))
      have hn2 := norm_sub_le (((Chebyshev.psi y : ℂ) - (y : ℂ) +
        ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
          (analyticOrderNatAt riemannZeta ρ : ℂ) * (y : ℂ) ^ ρ / ρ) + ((y : ℂ) - (X : ℂ)))
        (∑ ρ ∈ (wuHux_zeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℂ) *
          (((y : ℂ) ^ ρ) - ((X : ℂ) ^ ρ)) / ρ)
      have hXy : ‖(y : ℂ) - (X : ℂ)‖ = δ := by
        have he : (y : ℂ) - (X : ℂ) = (((δ : ℝ)) : ℂ) := by rw [hydef]; push_cast; ring
        rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
      have hyb : y * Real.log y ^ 2 / T ≤ 8 * (X * Real.log X ^ 2 / T) := by
        have h1 : y ≤ 2 * X := by rw [hydef]; linarith
        have h2 : Real.log y ≤ 2 * Real.log X := by
          have h3 : Real.log y ≤ Real.log (2 * X) := Real.log_le_log (by linarith) h1
          have h4 : Real.log (2 * X) = Real.log 2 + Real.log X :=
            Real.log_mul (by norm_num) (by linarith)
          have h5 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
          rw [h4] at h3; linarith
        have h7 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
        have h8 : (0 : ℝ) ≤ Real.log X ^ 2 := by positivity
        have h6 : Real.log y ^ 2 ≤ 4 * Real.log X ^ 2 := by nlinarith
        field_simp
        nlinarith [h1, h2, h6, h8, hX0, hT0, h7]
      have hky2 : ‖(Chebyshev.psi y : ℂ) - (y : ℂ) +
          ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
            (analyticOrderNatAt riemannZeta ρ : ℂ) * (y : ℂ) ^ ρ / ρ‖
          ≤ 8 * (100 * A * (1 + C1) + 100 * B6 + 1000 * C2 + 50)
              * (X * Real.log X ^ 2 / T) := by
        have hK : 0 ≤ 100 * A * (1 + C1) + 100 * B6 + 1000 * C2 + 50 := by positivity
        refine hky.trans ?_
        have hmul := mul_le_mul_of_nonneg_left hyb hK
        calc (100 * A * (1 + C1) + 100 * B6 + 1000 * C2 + 50) * y * Real.log y ^ 2 / T
            = (100 * A * (1 + C1) + 100 * B6 + 1000 * C2 + 50)
                * (y * Real.log y ^ 2 / T) := by ring
          _ ≤ (100 * A * (1 + C1) + 100 * B6 + 1000 * C2 + 50)
                * (8 * (X * Real.log X ^ 2 / T)) := hmul
          _ = 8 * (100 * A * (1 + C1) + 100 * B6 + 1000 * C2 + 50)
              * (X * Real.log X ^ 2 / T) := by ring
      nlinarith [hn1, hn2, hXy, hky2, hdiscδ, hN0, hδ0.le, hgoalP]
    -- let the shift go to zero
    refine le_of_forall_pos_le_add ?_
    intro ε hε
    have hexp : 8 * (100 * A * (1 + C1) + 100 * B6 + 1000 * C2 + 50)
        * (X * Real.log X ^ 2 / T)
        = (800 * A * (1 + C1) + 800 * B6 + 8000 * C2 + 400) * X * Real.log X ^ 2 / T := by
      ring
    obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ * (N + 1) < ε := by
      refine ⟨min (1 / 2) (ε / (2 * (N + 1 + 1))), ?_, ?_, ?_⟩
      · have h1 : 0 < ε / (2 * (N + 1 + 1)) := by positivity
        positivity
      · have h1 : min (1 / 2 : ℝ) (ε / (2 * (N + 1 + 1))) ≤ 1 / 2 := min_le_left _ _
        linarith
      · have hden : (0 : ℝ) < 2 * (N + 1 + 1) := by positivity
        have hle := min_le_right (1 / 2 : ℝ) (ε / (2 * (N + 1 + 1)))
        have h1 : ε / (2 * (N + 1 + 1)) * (N + 1) < ε := by
          field_simp
          nlinarith [hε.le, hN0]
        nlinarith [hle, h1, hN0, hε.le]
    linarith [hstep δ hδ0 hδ1, hδ2, hexp]

/-- LEAF: the Riemann von Mangoldt bound N(T) << T log T for the number of nontrivial zeros
with |gamma| <= T, counted with multiplicity, Davenport, Multiplicative Number Theory, chapter 15,
display 1. PROVED here, no cited input: `PNTPort.ExplicitPsi1.fiber_count` gives at most
4 C log n zeros with multiplicity on each band n - 1 < |Im rho| <= n, n at least 5, from Jensen
applied to zeta on the window of `PNTPort.ZetaZeros.Count`, and the bands up to the height, plus
the fixed bucket |Im rho| <= 32, sum to 4 C ceil T log ceil T, which is at most 16 C T log T.
The statement is unchanged and the import of `PNTPort.ExplicitPsi1.ZeroSum` is the one addition. -/
theorem leaf_wuHux_zero_count :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 2 ≤ T →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T * Real.log T := by
  obtain ⟨C, hC, hfib⟩ := LeanLab.PNTPort.ExplicitPsi1.fiber_count
  have hC4 : (0 : ℝ) < 4 * C := by positivity
  set small : Finset ℂ := (wuHux_zeros_finite 32).toFinset with hsmalldef
  set M : ℝ := ∑ ρ ∈ small, (analyticOrderNatAt riemannZeta ρ : ℝ) with hMdef
  have hM0 : 0 ≤ M := by
    rw [hMdef]; exact Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨M + 16 * C + 1, by positivity, ?_⟩
  intro T hT
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hTlog : 1 ≤ T * Real.log T := by
    have h2T : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    have h21 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    nlinarith
  -- the cumulative bound at integer heights, fiber by fiber above height 32
  have hstep : ∀ N : ℕ, 32 ≤ N →
      ∑ ρ ∈ (wuHux_zeros_finite (N : ℝ)).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        M + 4 * C * (N : ℝ) * Real.log N := by
    intro N hN
    have hNR : (32 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hsub : small ⊆ (wuHux_zeros_finite (N : ℝ)).toFinset := by
      rw [hsmalldef]
      refine Set.Finite.toFinset_mono ?_
      intro ρ hρ
      simp only [Set.mem_setOf_eq] at hρ ⊢
      exact ⟨hρ.1, hρ.2.1, hρ.2.2.1, le_trans hρ.2.2.2 hNR⟩
    set s : Finset ℂ := (wuHux_zeros_finite (N : ℝ)).toFinset \ small with hsdef
    have hmap : ∀ ρ ∈ s, Nat.ceil |ρ.im| ∈ Finset.Icc 33 N := by
      intro ρ hρ
      rw [hsdef, Finset.mem_sdiff] at hρ
      obtain ⟨hρN, hρnot⟩ := hρ
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hρN
      have him32 : 32 < |ρ.im| := by
        by_contra hle
        apply hρnot
        rw [hsmalldef]
        simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
        exact ⟨hρN.1, hρN.2.1, hρN.2.2.1, le_of_not_gt hle⟩
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · by_contra hlt
        have h32 : Nat.ceil |ρ.im| ≤ 32 := by omega
        have hle := (Nat.ceil_le.mp h32)
        norm_num at hle
        linarith
      · exact Nat.ceil_le.mpr hρN.2.2.2
    have hfiber : ∑ ρ ∈ s, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        4 * C * (N : ℝ) * Real.log N := by
      have hswap := Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 33 N)
        (g := fun ρ => Nat.ceil |ρ.im|)
        (f := fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ)) hmap
      rw [← hswap]
      have h1 : ∀ y ∈ Finset.Icc 33 N,
          ∑ ρ ∈ s.filter (fun ρ => Nat.ceil |ρ.im| = y),
            (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ 4 * C * Real.log (y : ℝ) := by
        intro y hy
        obtain ⟨hy33, hyN⟩ := Finset.mem_Icc.mp hy
        have hy5 : 5 ≤ y := by omega
        refine hfib y hy5 _ ?_
        intro ρ hρ
        obtain ⟨hρs, hρy⟩ := Finset.mem_filter.mp hρ
        rw [hsdef, Finset.mem_sdiff] at hρs
        obtain ⟨hρN, _⟩ := hρs
        simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hρN
        refine ⟨hρN.1, ?_, ?_⟩
        · have hlt := Nat.ceil_lt_add_one (abs_nonneg ρ.im)
          rw [hρy] at hlt
          have : (y : ℝ) < |ρ.im| + 1 := hlt
          linarith
        · have hle := Nat.le_ceil |ρ.im|
          rw [hρy] at hle
          exact hle
      refine le_trans (Finset.sum_le_sum h1) ?_
      have h2 : ∀ y ∈ Finset.Icc 33 N, 4 * C * Real.log (y : ℝ) ≤ 4 * C * Real.log N := by
        intro y hy
        obtain ⟨hy33, hyN⟩ := Finset.mem_Icc.mp hy
        have hy0 : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
        have hylog : Real.log (y : ℝ) ≤ Real.log N := Real.log_le_log hy0 (by exact_mod_cast hyN)
        exact mul_le_mul_of_nonneg_left hylog (by positivity)
      have h3 : ∑ y ∈ Finset.Icc 33 N, 4 * C * Real.log N
          = ((Finset.Icc 33 N).card : ℝ) * (4 * C * Real.log N) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have h4 : ((Finset.Icc 33 N).card : ℝ) ≤ (N : ℝ) := by
        have hc : (Finset.Icc 33 N).card ≤ N := by rw [Nat.card_Icc]; omega
        exact_mod_cast hc
      have h5 : ((Finset.Icc 33 N).card : ℝ) * (4 * C * Real.log N) ≤
          (N : ℝ) * (4 * C * Real.log N) := by
        exact mul_le_mul_of_nonneg_right h4 (by positivity)
      calc ∑ y ∈ Finset.Icc 33 N, 4 * C * Real.log (y : ℝ)
          ≤ ∑ y ∈ Finset.Icc 33 N, 4 * C * Real.log N := Finset.sum_le_sum h2
        _ = ((Finset.Icc 33 N).card : ℝ) * (4 * C * Real.log N) := h3
        _ ≤ (N : ℝ) * (4 * C * Real.log N) := h5
        _ = 4 * C * (N : ℝ) * Real.log N := by ring
    have hsplit := Finset.sum_sdiff (s₁ := small)
      (s₂ := (wuHux_zeros_finite (N : ℝ)).toFinset)
      (f := fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ)) hsub
    have hMeq : ∑ ρ ∈ small, (analyticOrderNatAt riemannZeta ρ : ℝ) = M := hMdef
    linarith
  rcases le_or_gt T 32 with hsmallT | hbigT
  · -- below the bucket: the sum is inside the fixed finset of height 32
    have hsubT : (wuHux_zeros_finite T).toFinset ⊆ small := by
      rw [hsmalldef]
      refine Set.Finite.toFinset_mono ?_
      intro ρ hρ
      simp only [Set.mem_setOf_eq] at hρ ⊢
      exact ⟨hρ.1, hρ.2.1, hρ.2.2.1, le_trans hρ.2.2.2 hsmallT⟩
    have hle : ∑ ρ ∈ (wuHux_zeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ M := by
      rw [hMdef]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubT (fun _ _ _ => by positivity)
    have hMle : M ≤ M * (T * Real.log T) := le_mul_of_one_le_right hM0 hTlog
    have hgoal : ∑ ρ ∈ (wuHux_zeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)
        ≤ (M + 16 * C + 1) * T * Real.log T := by
      have h2 : M * (T * Real.log T) ≤ (M + 16 * C + 1) * (T * Real.log T) :=
        mul_le_mul_of_nonneg_right (by linarith) (by nlinarith [hTlog])
      have h3 : (M + 16 * C + 1) * (T * Real.log T) = (M + 16 * C + 1) * T * Real.log T := by ring
      linarith
    exact hgoal
  · -- above the bucket: the fiber estimate at the integer height ceil T
    set N : ℕ := Nat.ceil T with hNdef
    have hN32 : 32 ≤ N := by
      have h1 : T ≤ (N : ℝ) := by rw [hNdef]; exact Nat.le_ceil T
      have : (32 : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast this
    have hTN : T ≤ (N : ℝ) := by rw [hNdef]; exact Nat.le_ceil T
    have hsubT : (wuHux_zeros_finite T).toFinset ⊆ (wuHux_zeros_finite (N : ℝ)).toFinset := by
      refine Set.Finite.toFinset_mono ?_
      intro ρ hρ
      simp only [Set.mem_setOf_eq] at hρ ⊢
      exact ⟨hρ.1, hρ.2.1, hρ.2.2.1, le_trans hρ.2.2.2 hTN⟩
    have hmono : ∑ ρ ∈ (wuHux_zeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)
        ≤ ∑ ρ ∈ (wuHux_zeros_finite (N : ℝ)).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubT (fun _ _ _ => by positivity)
    have hub := hstep N hN32
    have hN2 : (N : ℝ) ≤ 2 * T := by
      have hlt := Nat.ceil_lt_add_one (le_of_lt (by linarith : (0:ℝ) < T))
      have hlt' : (N : ℝ) < T + 1 := hlt
      linarith
    have hlogN : Real.log (N : ℝ) ≤ 2 * Real.log T := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have h1 : Real.log (N : ℝ) ≤ Real.log (2 * T) := Real.log_le_log hNpos hN2
      have h2 : Real.log (2 * T) = Real.log 2 + Real.log T :=
        Real.log_mul (by norm_num) (by linarith)
      have h3 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hmul : (N : ℝ) * Real.log N ≤ (2 * T) * (2 * Real.log T) :=
      mul_le_mul hN2 hlogN hlogN0 (by linarith)
    have h8 : 4 * C * (N : ℝ) * Real.log N ≤ 16 * C * (T * Real.log T) := by
      have := mul_le_mul_of_nonneg_left hmul (le_of_lt hC4)
      nlinarith [this]
    have hMle : M ≤ M * (T * Real.log T) := le_mul_of_one_le_right hM0 hTlog
    have hgoal : ∑ ρ ∈ (wuHux_zeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)
        ≤ (M + 16 * C + 1) * T * Real.log T := by
      have h1 : M + 4 * C * (N : ℝ) * Real.log N ≤ M * (T * Real.log T) + 16 * C * (T * Real.log T) := by
        linarith
      have h2 : M * (T * Real.log T) + 16 * C * (T * Real.log T)
          ≤ (M + 16 * C + 1) * T * Real.log T := by
        have hexp : (M + 16 * C + 1) * T * Real.log T
            = M * (T * Real.log T) + 16 * C * (T * Real.log T) + (T * Real.log T) := by ring
        rw [hexp]
        nlinarith [hTlog]
      linarith
    exact hgoal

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
