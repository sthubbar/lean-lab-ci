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
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import LeanLab.PNTPort.ZetaZeros.Sym
import LeanLab.PNTPort.ZetaZeros.GoodHeight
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

/-- Every `x ≥ 3` lies within `2/5` of a centre `3 + (4/5) j`. -/
private theorem cover_r (x : ℝ) (hx : 3 ≤ x) : ∃ j : ℕ, |x - (3 + 4 / 5 * (j : ℝ))| ≤ 2 / 5 := by
  set j0 : ℕ := Nat.floor ((x - 3) * (5 / 4)) with hj0
  have h1 : (j0 : ℝ) ≤ (x - 3) * (5 / 4) := Nat.floor_le (by positivity)
  have h2 : (x - 3) * (5 / 4) < (j0 : ℝ) + 1 := Nat.lt_floor_add_one _
  have hd0 : 0 ≤ x - 3 - 4 / 5 * (j0 : ℝ) := by linarith
  have hd1 : x - 3 - 4 / 5 * (j0 : ℝ) < 4 / 5 := by linarith
  rcases le_total (x - 3 - 4 / 5 * (j0 : ℝ)) (2 / 5) with hd | hd
  · refine ⟨j0, ?_⟩
    rw [abs_le]; constructor <;> linarith
  · refine ⟨j0 + 1, ?_⟩
    rw [abs_le]
    push_cast
    constructor <;> linarith

/-- Every `x ≤ -3` lies within `2/5` of a centre `-(3 + (4/5) j)`. -/
private theorem cover_l (x : ℝ) (hx : x ≤ -3) : ∃ j : ℕ, |x - (-(3 + 4 / 5 * (j : ℝ)))| ≤ 2 / 5 := by
  obtain ⟨j, hj⟩ := cover_r (-x) (by linarith)
  refine ⟨j, ?_⟩
  have h : x - (-(3 + 4 / 5 * (j : ℝ))) = -(-x - (3 + 4 / 5 * (j : ℝ))) := by ring
  rw [h, abs_neg]
  exact hj

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h0 : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

/-- LEAF: the Riemann von Mangoldt bound N(T) << T log T for the number of nontrivial zeros
with |gamma| <= T, counted with multiplicity, Davenport, Multiplicative Number Theory, chapter 15,
display 1. Class HARD, a CITED wall; WAITING COPY of Davenport chapter 15. -/
theorem leaf_wuHux_zero_count :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 2 ≤ T →
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K * T * Real.log T := by
  obtain ⟨C, hC, hW⟩ := LeanLab.PNTPort.ZetaZeros.zero_count
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set N0 : ℝ := ∑ ρ ∈ (wuHux_zeros_finite 3).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) with hN0
  have hN0nn : 0 ≤ N0 := by
    rw [hN0]; exact Finset.sum_nonneg (fun _ _ => by positivity)
  refine ⟨N0 / (2 * Real.log 2) + 8 * C + 1, by positivity, ?_⟩
  intro T hT
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hTlog : 2 * Real.log 2 ≤ T * Real.log T := by
    have h1 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    nlinarith
  have hTlognn : 0 ≤ T * Real.log T := by nlinarith [hTlog, hl2]
  have hA : 0 ≤ N0 / (2 * Real.log 2) := by positivity
  have hM : N0 / (2 * Real.log 2) * (2 * Real.log 2) = N0 := by field_simp
  have hG : N0 ≤ N0 / (2 * Real.log 2) * (T * Real.log T) := by
    calc N0 = N0 / (2 * Real.log 2) * (2 * Real.log 2) := hM.symm
      _ ≤ N0 / (2 * Real.log 2) * (T * Real.log T) := mul_le_mul_of_nonneg_left hTlog hA
  have hRHS : N0 / (2 * Real.log 2) * (T * Real.log T) ≤
      (N0 / (2 * Real.log 2) + 8 * C + 1) * (T * Real.log T) :=
    mul_le_mul_of_nonneg_right (by nlinarith [hC.le]) hTlognn
  have hclose : ∀ S : ℝ, S ≤ N0 / (2 * Real.log 2) * (T * Real.log T) →
      S ≤ (N0 / (2 * Real.log 2) + 8 * C + 1) * T * Real.log T := by
    intro S hS
    calc S ≤ N0 / (2 * Real.log 2) * (T * Real.log T) := hS
      _ ≤ (N0 / (2 * Real.log 2) + 8 * C + 1) * (T * Real.log T) := hRHS
      _ = (N0 / (2 * Real.log 2) + 8 * C + 1) * T * Real.log T := by ring
  rcases le_total T 3 with hT3 | hT3
  · have hsub : (wuHux_zeros_finite T).toFinset ⊆ (wuHux_zeros_finite 3).toFinset := by
      intro ρ hρ
      rw [Set.Finite.mem_toFinset] at hρ ⊢
      exact ⟨hρ.1, hρ.2.1, hρ.2.2.1, le_trans hρ.2.2.2 hT3⟩
    have h1 : ∑ ρ ∈ (wuHux_zeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ N0 := by
      rw [hN0]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
    exact hclose _ (le_trans h1 hG)
  · -- T > 3: tile the strip by windows
    set J : ℕ := Nat.floor ((T - 3) * (5 / 4)) with hJ
    have hJle : (J : ℝ) ≤ (T - 3) * (5 / 4) := Nat.floor_le (by positivity)
    have hJup : (T - 3) * (5 / 4) < (J : ℝ) + 1 := Nat.lt_floor_add_one _
    have hJ2T : (J : ℝ) + 2 ≤ 2 * T := by nlinarith
    have hpos : ∀ j : ℕ, (3 : ℝ) ≤ |3 + 4 / 5 * (j : ℝ)| := by
      intro j
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      rw [abs_of_nonneg (by linarith)]; linarith
    have hneg : ∀ j : ℕ, (3 : ℝ) ≤ |-(3 + 4 / 5 * (j : ℝ))| := by
      intro j
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
    let Fp : ℕ → Finset ℂ := fun j => (hW (3 + 4 / 5 * (j : ℝ)) (hpos j)).choose.toFinset
    let Fn : ℕ → Finset ℂ := fun j => (hW (-(3 + 4 / 5 * (j : ℝ))) (hneg j)).choose.toFinset
    have hFp : ∀ j, ∑ ρ ∈ Fp j, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        C * Real.log |3 + 4 / 5 * (j : ℝ)| :=
      fun j => (hW (3 + 4 / 5 * (j : ℝ)) (hpos j)).choose_spec
    have hFn : ∀ j, ∑ ρ ∈ Fn j, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        C * Real.log |-(3 + 4 / 5 * (j : ℝ))| :=
      fun j => (hW (-(3 + 4 / 5 * (j : ℝ))) (hneg j)).choose_spec
    -- each window sum is at most C * 2 log T
    have hlogwin : ∀ j : ℕ, j ≤ J + 1 → Real.log |3 + 4 / 5 * (j : ℝ)| ≤ 2 * Real.log T := by
      intro j hj
      have hj' : (j : ℝ) ≤ (J : ℝ) + 1 := by exact_mod_cast hj
      have hc : (3 : ℝ) + 4 / 5 * (j : ℝ) ≤ 2 * T := by nlinarith
      have hcpos : (0 : ℝ) < 3 + 4 / 5 * (j : ℝ) := by
        have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith
      rw [abs_of_nonneg (le_of_lt hcpos)]
      have h2 : Real.log (3 + 4 / 5 * (j : ℝ)) ≤ Real.log (2 * T) := Real.log_le_log hcpos hc
      have h3 : Real.log (2 * T) = Real.log 2 + Real.log T := Real.log_mul (by norm_num) (by linarith)
      have h4 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
      rw [h3] at h2; linarith
    have hlogwin' : ∀ j : ℕ, j ≤ J + 1 → Real.log |-(3 + 4 / 5 * (j : ℝ))| ≤ 2 * Real.log T := by
      intro j hj
      rw [abs_neg]; exact hlogwin j hj
    -- the covering
    have hcov : (wuHux_zeros_finite T).toFinset ⊆
        ((wuHux_zeros_finite 3).toFinset ∪ (Finset.range (J + 2)).biUnion Fp) ∪
          (Finset.range (J + 2)).biUnion Fn := by
      intro ρ hρ
      rw [Set.Finite.mem_toFinset] at hρ
      obtain ⟨hz, hre1, hre2, him⟩ := hρ
      rw [abs_le] at him
      obtain ⟨him1, him2⟩ := him
      have hcases : |ρ.im| ≤ 3 ∨ 3 ≤ |ρ.im| := le_total _ _
      rcases hcases with hs | hb
      · rw [Finset.mem_union, Finset.mem_union]
        left; left
        rw [Set.Finite.mem_toFinset]
        exact ⟨hz, hre1, hre2, hs⟩
      · rw [Finset.mem_union, Finset.mem_union]
        have hkey : ∀ (j : ℕ), (4 / 5) * (j : ℝ) ≤ T - 13 / 5 → j < J + 2 := by
          intro j hj
          have h6 : (j : ℝ) ≤ (T - 13 / 5) * (5 / 4) := by nlinarith [hj]
          have h7 : (T - 13 / 5) * (5 / 4) < (T - 3) * (5 / 4) + 1 := by linarith
          have h5 : (j : ℝ) < (J : ℝ) + 2 := by linarith [h6, h7, hJup]
          exact_mod_cast h5
        rcases le_total 0 ρ.im with hs0 | hs0
        · left; right
          have him3 : 3 ≤ ρ.im := by rw [abs_of_nonneg hs0] at hb; linarith
          obtain ⟨j, hj⟩ := cover_r ρ.im him3
          have hjle : (4 / 5) * (j : ℝ) ≤ T - 13 / 5 := by
            have h := (abs_le.mp hj).1; linarith
          have hjJ := hkey j hjle
          rw [Finset.mem_biUnion]
          exact ⟨j, Finset.mem_range.mpr hjJ,
            by rw [Set.Finite.mem_toFinset]; exact ⟨hz, hj⟩⟩
        · right
          have him3 : ρ.im ≤ -3 := by rw [abs_of_nonpos hs0] at hb; linarith
          obtain ⟨j, hj⟩ := cover_l ρ.im him3
          have hjle : (4 / 5) * (j : ℝ) ≤ T - 13 / 5 := by
            have h := (abs_le.mp hj).2; linarith
          have hjJ := hkey j hjle
          rw [Finset.mem_biUnion]
          exact ⟨j, Finset.mem_range.mpr hjJ,
            by rw [Set.Finite.mem_toFinset]; exact ⟨hz, hj⟩⟩
    -- assemble
    have hstep1 : ∑ ρ ∈ (wuHux_zeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        ∑ ρ ∈ ((wuHux_zeros_finite 3).toFinset ∪ (Finset.range (J + 2)).biUnion Fp) ∪
          (Finset.range (J + 2)).biUnion Fn, (analyticOrderNatAt riemannZeta ρ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov (fun x _ _ => by positivity)
    have hstep2 : ∑ ρ ∈ ((wuHux_zeros_finite 3).toFinset ∪ (Finset.range (J + 2)).biUnion Fp) ∪
          (Finset.range (J + 2)).biUnion Fn, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        (∑ ρ ∈ ((wuHux_zeros_finite 3).toFinset ∪ (Finset.range (J + 2)).biUnion Fp),
            (analyticOrderNatAt riemannZeta ρ : ℝ)) +
          ∑ ρ ∈ (Finset.range (J + 2)).biUnion Fn, (analyticOrderNatAt riemannZeta ρ : ℝ) :=
      sum_union_le_of_nonneg _ _ _ (fun _ => by positivity)
    have hstep3 : (∑ ρ ∈ ((wuHux_zeros_finite 3).toFinset ∪ (Finset.range (J + 2)).biUnion Fp),
            (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        N0 + ∑ j ∈ Finset.range (J + 2), ∑ ρ ∈ Fp j, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
      refine le_trans (sum_union_le_of_nonneg _ _ _ (fun _ => by positivity)) ?_
      have hb := LeanLab.PNTPort.ZetaZeros.sum_biUnion_le_of_nonneg (Finset.range (J + 2)) Fp
        (fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ)) (fun _ => by positivity)
      have hN : (∑ ρ ∈ (wuHux_zeros_finite 3).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) = N0 := by
        rw [hN0]
      rw [hN]
      linarith
    have hstep4 : ∑ j ∈ Finset.range (J + 2), ∑ ρ ∈ Fp j, (analyticOrderNatAt riemannZeta ρ : ℝ)
        ≤ 4 * C * T * Real.log T := by
      have h1 : ∀ j ∈ Finset.range (J + 2),
          ∑ ρ ∈ Fp j, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ C * (2 * Real.log T) := by
        intro j hj
        have hjJ : j ≤ J + 1 := by
          have : j < J + 2 := Finset.mem_range.mp hj; omega
        refine le_trans (hFp j) ?_
        have h := hlogwin j hjJ
        nlinarith [hC.le]
      refine le_trans (Finset.sum_le_sum h1) ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hcast : ((J + 2 : ℕ) : ℝ) = (J : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      have e1 : ((J : ℝ) + 2) * (C * (2 * Real.log T)) ≤
          (2 * T) * (C * (2 * Real.log T)) :=
        mul_le_mul_of_nonneg_right hJ2T (by positivity)
      have e2 : (2 * T) * (C * (2 * Real.log T)) = 4 * C * T * Real.log T := by ring
      linarith
    have hstep5 : ∑ j ∈ Finset.range (J + 2), ∑ ρ ∈ Fn j, (analyticOrderNatAt riemannZeta ρ : ℝ)
        ≤ 4 * C * T * Real.log T := by
      have h1 : ∀ j ∈ Finset.range (J + 2),
          ∑ ρ ∈ Fn j, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ C * (2 * Real.log T) := by
        intro j hj
        have hjJ : j ≤ J + 1 := by
          have : j < J + 2 := Finset.mem_range.mp hj; omega
        refine le_trans (hFn j) ?_
        have h := hlogwin' j hjJ
        nlinarith [hC.le]
      refine le_trans (Finset.sum_le_sum h1) ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hcast : ((J + 2 : ℕ) : ℝ) = (J : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      have e1 : ((J : ℝ) + 2) * (C * (2 * Real.log T)) ≤
          (2 * T) * (C * (2 * Real.log T)) :=
        mul_le_mul_of_nonneg_right hJ2T (by positivity)
      have e2 : (2 * T) * (C * (2 * Real.log T)) = 4 * C * T * Real.log T := by ring
      linarith
    have hb := LeanLab.PNTPort.ZetaZeros.sum_biUnion_le_of_nonneg (Finset.range (J + 2)) Fn
      (fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ)) (fun _ => by positivity)
    have htot : ∑ ρ ∈ (wuHux_zeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        N0 + 8 * C * (T * Real.log T) := by
      have hs0 : ∑ ρ ∈ (Finset.range (J + 2)).biUnion Fn,
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ 4 * C * T * Real.log T := le_trans hb hstep5
      have hs : ∑ ρ ∈ (Finset.range (J + 2)).biUnion Fn,
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ 4 * C * (T * Real.log T) := by
        have e : 4 * C * (T * Real.log T) = 4 * C * T * Real.log T := by ring
        linarith
      have hfp : ∑ j ∈ Finset.range (J + 2), ∑ ρ ∈ Fp j,
          (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ 4 * C * (T * Real.log T) := by
        have e : 4 * C * (T * Real.log T) = 4 * C * T * Real.log T := by ring
        linarith
      linarith [hstep1, hstep2, hstep3, hfp, hs]
    refine le_trans htot ?_
    calc N0 + 8 * C * (T * Real.log T)
        ≤ N0 / (2 * Real.log 2) * (T * Real.log T) + 8 * C * (T * Real.log T) := by linarith [hG]
      _ ≤ (N0 / (2 * Real.log 2) + 8 * C + 1) * (T * Real.log T) := by nlinarith [hTlognn]
      _ = (N0 / (2 * Real.log 2) + 8 * C + 1) * T * Real.log T := by ring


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

/-- Huxley 1972 page 164: the zeros with beta < 1/2 contribute at most X^(-1/2) N(T), since
X^(beta - 1) <= X^(-1/2) there for X >= 1. -/
private theorem wuHuxS_low_le (X T : ℝ) (hX : 1 ≤ X) :
    ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => ¬ (1 / 2 ≤ ρ.re)),
        (analyticOrderNatAt riemannZeta ρ : ℝ) * X ^ (ρ.re - 1) ≤
      X ^ (-(1 / 2 : ℝ)) *
        ∑ ρ ∈ (wuHux_zeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
  rw [Finset.mul_sum]
  calc _ ≤ ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => ¬ (1 / 2 ≤ ρ.re)),
        X ^ (-(1 / 2 : ℝ)) * (analyticOrderNatAt riemannZeta ρ : ℝ) := by
        apply sum_le_sum
        intro ρ hρ
        have hlt : ρ.re < 1 / 2 := lt_of_not_ge (mem_filter.mp hρ).2
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (Nat.cast_nonneg _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => mul_nonneg (Real.rpow_nonneg (by linarith) _) (Nat.cast_nonneg _))

/-- The integrand X^(sigma - 1) times the indicator of sigma <= b is interval integrable. -/
private lemma wuHuxS_indicator_intervalIntegrable (X b : ℝ) (hX : 0 < X) (a c : ℝ) :
    IntervalIntegrable (fun σ : ℝ => X ^ (σ - 1) * (if σ ≤ b then (1:ℝ) else 0))
      MeasureTheory.volume a c := by
  have hcont : Continuous (fun σ : ℝ => X ^ (σ - 1)) :=
    Continuous.rpow continuous_const (continuous_id.sub continuous_const)
      (fun _ => Or.inl hX.ne')
  have heq : (fun σ : ℝ => X ^ (σ - 1) * (if σ ≤ b then (1:ℝ) else 0)) =
      Set.indicator (Set.Iic b) (fun σ : ℝ => X ^ (σ - 1)) := by
    funext σ
    by_cases h : σ ≤ b
    · simp [Set.indicator, h]
    · simp [Set.indicator, h]
  rw [heq, intervalIntegrable_iff]
  exact ((intervalIntegrable_iff).1 (hcont.intervalIntegrable a c)).indicator measurableSet_Iic

/-- One zero: for 1/2 <= b <= 1, X^(b - 1) = X^(-1/2) + log X times the integral of
X^(sigma - 1) over [1/2, b], written over [1/2, 1] with the indicator of sigma <= b. -/
private lemma wuHuxS_term (X : ℝ) (hX : 0 < X) (b : ℝ) (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 1) :
    X ^ (b - 1) = X ^ (-(1 / 2 : ℝ)) +
      Real.log X * ∫ σ in (1 / 2 : ℝ)..1, X ^ (σ - 1) * (if σ ≤ b then (1:ℝ) else 0) := by
  have heq : (fun σ : ℝ => X ^ (σ - 1) * (if σ ≤ b then (1:ℝ) else 0)) =
      Set.indicator (Set.Iic b) (fun σ : ℝ => X ^ (σ - 1)) := by
    funext σ
    by_cases h : σ ≤ b
    · simp [Set.indicator, h]
    · simp [Set.indicator, h]
  have hI : (∫ σ in (1 / 2 : ℝ)..1, X ^ (σ - 1) * (if σ ≤ b then (1:ℝ) else 0)) =
      ∫ σ in (1 / 2 : ℝ)..b, X ^ (σ - 1) := by
    rw [heq, intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le hb1,
      MeasureTheory.setIntegral_indicator measurableSet_Iic]
    have hset : Set.Ioc (1 / 2 : ℝ) 1 ∩ Set.Iic b = Set.Ioc (1 / 2) b := by
      ext σ
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans hb2⟩, h3⟩
    rw [hset]
  have hderiv : ∀ σ ∈ Set.uIcc (1 / 2 : ℝ) b,
      HasDerivAt (fun σ : ℝ => X ^ (σ - 1)) (X ^ (σ - 1) * Real.log X) σ := by
    intro σ _
    have h1 := (Real.hasStrictDerivAt_const_rpow hX (σ - 1)).hasDerivAt
    have h2 : HasDerivAt (fun σ : ℝ => σ - 1) 1 σ := (hasDerivAt_id σ).sub_const 1
    have := h1.comp σ h2
    rw [mul_one] at this
    exact this
  have hcont : Continuous (fun σ : ℝ => X ^ (σ - 1) * Real.log X) :=
    (Continuous.rpow continuous_const (continuous_id.sub continuous_const)
      (fun _ => Or.inl hX.ne')).mul continuous_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const] at hFTC
  rw [hI, mul_comm (Real.log X), hFTC]
  have : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
  rw [this]
  ring

/-- The layer cake identity for any finite family of points with real part at most 1 and real
weights. -/
private theorem wuHuxS_layer_general (s : Finset ℂ) (m : ℂ → ℝ) (X : ℝ) (hX : 0 < X)
    (hs : ∀ ρ ∈ s, ρ.re ≤ 1) :
    ∑ ρ ∈ s.filter (fun ρ => 1 / 2 ≤ ρ.re), m ρ * X ^ (ρ.re - 1) =
      X ^ (-(1 / 2 : ℝ)) * ∑ ρ ∈ s.filter (fun ρ => 1 / 2 ≤ ρ.re), m ρ +
        Real.log X * ∫ σ in (1 / 2 : ℝ)..1, X ^ (σ - 1) *
          ∑ ρ ∈ s.filter (fun ρ => σ ≤ ρ.re), m ρ := by
  set t := s.filter (fun ρ => 1 / 2 ≤ ρ.re) with ht
  have hcongr : ∀ σ ∈ Set.uIcc (1 / 2 : ℝ) 1,
      X ^ (σ - 1) * ∑ ρ ∈ s.filter (fun ρ => σ ≤ ρ.re), m ρ =
        ∑ ρ ∈ t, m ρ * (X ^ (σ - 1) * (if σ ≤ ρ.re then (1:ℝ) else 0)) := by
    intro σ hσ
    rw [Set.uIcc_of_le (by norm_num)] at hσ
    rw [Finset.mul_sum, ht, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    by_cases h : σ ≤ ρ.re
    · have h' : 1 / 2 ≤ ρ.re := hσ.1.trans h
      rw [if_pos h, if_pos h', if_pos h]; ring
    · rw [if_neg h, if_neg h]
      split_ifs <;> simp
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_finsetSum (fun ρ _ =>
      (wuHuxS_indicator_intervalIntegrable X ρ.re hX _ _).const_mul (m ρ))]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ρ hρ => ?_)
  rw [ht, Finset.mem_filter] at hρ
  rw [wuHuxS_term X hX ρ.re hρ.2 (hs ρ hρ.1)]
  ring

/-- Ingham's partial summation, the layer cake form used by Huxley 1972 page 164: for each zero
with beta >= 1/2, X^(beta - 1) = X^(-1/2) + log X times the integral of X^(sigma - 1) over
[1/2, beta]; summing with multiplicity and exchanging the finite sum with the integral, the
indicator of sigma <= beta summed over the zeros is N(sigma) for sigma in [1/2, 1]. PROVED; a
workflow subagent wrote the proof of `wuHuxS_layer_general`, checked by the Lean kernel here. -/
private theorem wuHuxS_layer (X T : ℝ) (hX : 0 < X) :
    ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => 1 / 2 ≤ ρ.re),
        (analyticOrderNatAt riemannZeta ρ : ℝ) * X ^ (ρ.re - 1) =
      X ^ (-(1 / 2 : ℝ)) *
          ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => 1 / 2 ≤ ρ.re),
            (analyticOrderNatAt riemannZeta ρ : ℝ) +
        Real.log X * ∫ σ in (1 / 2 : ℝ)..1, X ^ (σ - 1) *
          ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
            (analyticOrderNatAt riemannZeta ρ : ℝ) :=
  wuHuxS_layer_general _ (fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ)) X hX
    (fun ρ hρ => ((Set.Finite.mem_toFinset _).1 hρ).2.2.1.le)

/-- Huxley 1972 page 164, the zero free region in the form used: by `leaf_wuHux_zero_free` every
zero up to height T has beta <= 1 - delta(T), delta(T) = c / (log^(2/3) (T + 3) (log log (T + 3))^(1/3)),
since the denominator increases with |gamma| <= T; so N(sigma) = 0 for sigma > 1 - delta(T). -/
private theorem wuHuxS_cutoff (c : ℝ) (hc : 0 < c)
    (hZF : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      ρ.re ≤ 1 - c / (Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3)))
    (T σ : ℝ)
    (hσ : 1 - c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3)) < σ) :
    ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
      (analyticOrderNatAt riemannZeta ρ : ℝ) = 0 := by
  apply Finset.sum_eq_zero
  intro ρ hρ
  exfalso
  obtain ⟨hρF, hσρ⟩ := mem_filter.mp hρ
  obtain ⟨hz, h0, h1, hT⟩ := (Set.Finite.mem_toFinset _).1 hρF
  have hb := hZF ρ hz h0 h1
  have h3 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  have hg3 : (3 : ℝ) ≤ |ρ.im| + 3 := by linarith [abs_nonneg ρ.im]
  have hgT : |ρ.im| + 3 ≤ T + 3 := by linarith
  have hl1 : 1 < Real.log (|ρ.im| + 3) :=
    lt_of_lt_of_le h3 (Real.log_le_log (by norm_num) hg3)
  have hl2 : Real.log (|ρ.im| + 3) ≤ Real.log (T + 3) := Real.log_le_log (by linarith) hgT
  have hll1 : 0 < Real.log (Real.log (|ρ.im| + 3)) := Real.log_pos hl1
  have hll2 : Real.log (Real.log (|ρ.im| + 3)) ≤ Real.log (Real.log (T + 3)) :=
    Real.log_le_log (by linarith) hl2
  have hd1 : 0 < Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
      Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3) := by positivity
  have hd2 : Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
      Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3) ≤
      Real.log (T + 3) ^ ((2 : ℝ) / 3) * Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3) :=
    mul_le_mul (Real.rpow_le_rpow (by linarith) hl2 (by norm_num))
      (Real.rpow_le_rpow hll1.le hll2 (by norm_num)) (Real.rpow_nonneg hll1.le _)
      (Real.rpow_nonneg (by linarith) _)
  have hq : c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3)) ≤
      c / (Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3)) :=
    div_le_div_of_nonneg_left hc.le hd1 hd2
  linarith

/-- Huxley 1972 page 164, the integral of X^(sigma - 1) N(sigma) over [1/2, 1]: with the
density bound N(sigma) <= K T^(12 (1 - sigma)/5) log^B T on [1/2, 1] and N(sigma) = 0 above
1 - delta, for X > 1 and T <= X^(5/12 - eta), the integrand is at most
K log^B T X^(-12 eta (1 - sigma)/5) <= K log^B T X^(-12 eta delta/5) on [1/2, 1 - delta] and zero
above, and the interval has length 1/2. PROVED; a workflow subagent wrote the proof, checked by the Lean kernel here. -/
private theorem wuHuxS_integral (N : ℝ → ℝ) (X T η K B δ : ℝ) (hX : 1 < X) (hT : 2 ≤ T)
    (hTX : T ≤ X ^ (5 / 12 - η)) (hη : 0 < η) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hN : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → N σ ≤ K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B)
    (hzero : ∀ σ : ℝ, 1 - δ < σ → N σ = 0) :
    ∫ σ in (1 / 2 : ℝ)..1, X ^ (σ - 1) * N σ ≤
      K * Real.log T ^ B * X ^ (-(12 / 5 * η * δ)) := by
  set M := K * Real.log T ^ B * X ^ (-(12 / 5 * η * δ)) with hMdef
  have hX0 : 0 < X := by linarith
  have hlogpos : 0 < Real.log T := Real.log_pos (by linarith)
  have hLB : 0 ≤ Real.log T ^ B := Real.rpow_nonneg hlogpos.le _
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hK hLB) (Real.rpow_nonneg hX0.le _)
  have hpt : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1, X ^ (σ - 1) * N σ ≤ M := by
    intro σ ⟨h1, h2⟩
    by_cases hs : 1 - δ < σ
    · rw [hzero σ hs, mul_zero]; exact hM
    · push Not at hs
      have hxs : 0 ≤ X ^ (σ - 1) := Real.rpow_nonneg hX0.le _
      have e1 : X ^ (σ - 1) * N σ ≤ X ^ (σ - 1) * (K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B) :=
        mul_le_mul_of_nonneg_left (hN σ h1 h2) hxs
      have hexp : 0 ≤ 12 / 5 * (1 - σ) := by nlinarith
      have e2 : T ^ (12 / 5 * (1 - σ)) ≤ X ^ ((5 / 12 - η) * (12 / 5 * (1 - σ))) := by
        rw [Real.rpow_mul hX0.le]
        exact Real.rpow_le_rpow (by linarith) hTX hexp
      have e3 : X ^ (σ - 1) * X ^ ((5 / 12 - η) * (12 / 5 * (1 - σ))) ≤ X ^ (-(12 / 5 * η * δ)) := by
        rw [← Real.rpow_add hX0]
        apply Real.rpow_le_rpow_of_exponent_le hX.le
        nlinarith
      calc X ^ (σ - 1) * N σ ≤ X ^ (σ - 1) * (K * T ^ (12 / 5 * (1 - σ)) * Real.log T ^ B) := e1
        _ = (K * Real.log T ^ B) * (X ^ (σ - 1) * T ^ (12 / 5 * (1 - σ))) := by ring
        _ ≤ (K * Real.log T ^ B) * (X ^ (σ - 1) * X ^ ((5 / 12 - η) * (12 / 5 * (1 - σ)))) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK hLB)
          exact mul_le_mul_of_nonneg_left e2 hxs
        _ ≤ (K * Real.log T ^ B) * X ^ (-(12 / 5 * η * δ)) :=
          mul_le_mul_of_nonneg_left e3 (mul_nonneg hK hLB)
  by_cases hint : IntervalIntegrable (fun σ => X ^ (σ - 1) * N σ) MeasureTheory.volume (1 / 2) 1
  · have := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1) hint
      (intervalIntegrable_const : IntervalIntegrable (fun _ => M) MeasureTheory.volume (1/2) 1) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  · rw [intervalIntegral.integral_undef hint]; exact hM

-- transplanted helpers (same as Split118WuHuxleyAsym.lean)
private lemma ev_log_le_const_mul_rpow (c s : ℝ) (hc : 0 < c) (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * x ^ s := by
  have h1 := ((isLittleO_log_rpow_atTop hs).const_mul_left (1 / c)).eventuallyLE
  filter_upwards [h1, eventually_gt_atTop (1 : ℝ), eventually_gt_atTop (0 : ℝ)] with x hx hx1 hx0
  have hc' : 0 < 1 / c := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_of_lt (Real.rpow_pos_of_pos hx0 s)),
    abs_mul, abs_of_nonneg (le_of_lt hc'), abs_of_pos (Real.log_pos hx1)] at hx
  calc Real.log x = (1 / c * Real.log x) / (1 / c) := by field_simp
    _ ≤ x ^ s / (1 / c) := by gcongr
    _ = c * x ^ s := by field_simp

/-- a constant is eventually below any positive power. -/
private lemma ev_const_le_rpow (a s : ℝ) (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, a ≤ x ^ s :=
  (tendsto_rpow_atTop hs).eventually_ge_atTop a

/-- The Vinogradov-Korobov denominator grows like (log X)^(5/6) up to a constant. -/
private lemma ev_denom_growth :
    ∀ᶠ X : ℝ in atTop,
      Real.log (4 * X) ^ ((2 : ℝ) / 3) * Real.log (Real.log (4 * X)) ^ ((1 : ℝ) / 3)
        ≤ 8 * Real.log X ^ ((5 : ℝ) / 6) := by
  obtain ⟨A1, hA1⟩ := Filter.eventually_atTop.1
    (ev_log_le_const_mul_rpow 1 ((1 : ℝ) / 2) one_pos (by norm_num))
  have h4 : Tendsto (fun X : ℝ => 4 * X) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 4)).2 tendsto_id
  have hlogbig : ∀ᶠ X : ℝ in atTop, (1 : ℝ) < Real.log (4 * X) :=
    (Real.tendsto_log_atTop.comp h4).eventually (eventually_gt_atTop 1)
  filter_upwards [eventually_ge_atTop (max (Real.exp A1) 16), eventually_gt_atTop (0 : ℝ), hlogbig]
    with X hX hX0 hlog4X1
  have hX16 : (16 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  have hXe : Real.exp A1 ≤ X := le_trans (le_max_left _ _) hX
  have hX1 : (1 : ℝ) < X := by linarith
  have hu4 : Real.log 4 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
  have hu16 : (0 : ℝ) < Real.log X := Real.log_pos hX1
  have hlog4X : Real.log (4 * X) = Real.log 4 + Real.log X :=
    Real.log_mul (by norm_num) (ne_of_gt hX0)
  have h2u : Real.log (4 * X) ≤ 2 * Real.log X := by rw [hlog4X]; linarith
  have hA1le : A1 ≤ 2 * Real.log X := by
    have : A1 ≤ Real.log X := by
      calc A1 = Real.log (Real.exp A1) := (Real.log_exp A1).symm
        _ ≤ Real.log X := Real.log_le_log (Real.exp_pos A1) hXe
    linarith
  have hlog2u : Real.log (2 * Real.log X) ≤ (2 * Real.log X) ^ ((1 : ℝ) / 2) := by
    have := hA1 (2 * Real.log X) hA1le
    simpa using this
  have hstep1 : Real.log (4 * X) ^ ((2 : ℝ) / 3) ≤ (2 * Real.log X) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow (le_of_lt (Real.log_pos (by linarith))) h2u (by norm_num)
  have hstep2 : Real.log (Real.log (4 * X)) ^ ((1 : ℝ) / 3)
      ≤ ((2 * Real.log X) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 3) := by
    refine Real.rpow_le_rpow ?_ ?_ (by norm_num)
    · exact le_of_lt (Real.log_pos (x := Real.log (4 * X)) hlog4X1)
    · have h1 : Real.log (Real.log (4 * X)) ≤ Real.log (2 * Real.log X) :=
        Real.log_le_log (by linarith : (0 : ℝ) < Real.log (4 * X)) h2u
      linarith [h1, hlog2u]
  have hpos1 : (0 : ℝ) < Real.log (4 * X) ^ ((2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hpos2 : (0 : ℝ) < Real.log (Real.log (4 * X)) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (Real.log_pos (x := Real.log (4 * X)) hlog4X1) _
  have hmul := mul_le_mul hstep1 hstep2 (le_of_lt hpos2) (by positivity)
  have hpow : Real.log X ^ ((2 : ℝ) / 3) * Real.log X ^ ((1 : ℝ) / 6)
      = Real.log X ^ ((5 : ℝ) / 6) := by
    rw [← Real.rpow_add hu16]
    norm_num
  have hpow2 : (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 6) = 2 ^ ((5 : ℝ) / 6) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hsimp1 : (2 * Real.log X) ^ ((2 : ℝ) / 3)
      = 2 ^ ((2 : ℝ) / 3) * Real.log X ^ ((2 : ℝ) / 3) :=
    Real.mul_rpow (by norm_num) (le_of_lt hu16)
  have hsimp2 : ((2 * Real.log X) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 3)
      = 2 ^ ((1 : ℝ) / 6) * Real.log X ^ ((1 : ℝ) / 6) := by
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.log X),
      Real.mul_rpow (by norm_num) (le_of_lt hu16)]
    norm_num
  rw [hsimp1, hsimp2] at hmul
  have hconst : (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 6) ≤ 8 := by
    rw [hpow2]
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (5 : ℝ) / 6 ≤ 3)
    have h8 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num [Real.rpow_natCast]
    calc (2 : ℝ) ^ ((5 : ℝ) / 6) ≤ 2 ^ (3 : ℝ) := h
      _ = 8 := h8
  calc Real.log (4 * X) ^ ((2 : ℝ) / 3) * Real.log (Real.log (4 * X)) ^ ((1 : ℝ) / 3)
      ≤ (2 ^ ((2 : ℝ) / 3) * Real.log X ^ ((2 : ℝ) / 3)) * (2 ^ ((1 : ℝ) / 6) * Real.log X ^ ((1 : ℝ) / 6)) := hmul
    _ = (2 ^ ((2 : ℝ) / 3) * 2 ^ ((1 : ℝ) / 6)) * (Real.log X ^ ((2 : ℝ) / 3) * Real.log X ^ ((1 : ℝ) / 6)) := by ring
    _ = 2 ^ ((5 : ℝ) / 6) * Real.log X ^ ((5 : ℝ) / 6) := by rw [hpow2, hpow]
    _ ≤ 8 * Real.log X ^ ((5 : ℝ) / 6) := by
        rw [← hpow2]
        exact mul_le_mul_of_nonneg_right hconst
          (le_of_lt (Real.rpow_pos_of_pos hu16 ((5 : ℝ) / 6)))

/-- An exponential of a sixth root beats any fixed power of the variable. -/
private lemma ev_const_mul_rpow_le_exp (cst N K1 : ℝ) (hcst : 0 < cst) (hK1 : 0 < K1) :
    ∀ᶠ u : ℝ in atTop, cst * u ^ N ≤ Real.exp (K1 * u ^ ((1 : ℝ) / 6)) := by
  set c1 : ℝ := K1 / (4 * (|N| + 1)) with hc1def
  have hc1 : 0 < c1 := by rw [hc1def]; positivity
  obtain ⟨A1, hA1⟩ := Filter.eventually_atTop.1
    (ev_log_le_const_mul_rpow c1 ((1 : ℝ) / 6) hc1 (by norm_num))
  obtain ⟨A2, hA2⟩ := Filter.eventually_atTop.1
    (ev_const_le_rpow ((K1 / 2)⁻¹ * |Real.log cst|) ((1 : ℝ) / 6) (by norm_num))
  filter_upwards [eventually_ge_atTop (max A1 (max A2 1)), eventually_gt_atTop (0 : ℝ)]
    with u hu hu0
  have hu1 : (1 : ℝ) ≤ u := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hu)
  have h1 : A1 ≤ u := le_trans (le_max_left _ _) hu
  have h2 : A2 ≤ u := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hu)
  have hlogu : Real.log u ≤ c1 * u ^ ((1 : ℝ) / 6) := hA1 u h1
  have hlogu0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hK2 : (0 : ℝ) < K1 / 2 := by linarith
  have hconst : Real.log cst ≤ (K1 / 2) * u ^ ((1 : ℝ) / 6) := by
    refine le_trans (le_abs_self _) ?_
    calc |Real.log cst| = (K1 / 2) * ((K1 / 2)⁻¹ * |Real.log cst|) := by field_simp
      _ ≤ (K1 / 2) * u ^ ((1 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_left (hA2 u h2) (le_of_lt hK2)
  have hN : N * Real.log u ≤ |N| * (c1 * u ^ ((1 : ℝ) / 6)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlogu (abs_nonneg N))
    exact mul_le_mul_of_nonneg_right (le_abs_self N) hlogu0
  have hc1le : |N| * c1 ≤ K1 / 4 := by
    have hb : (0 : ℝ) < 4 * (|N| + 1) := by positivity
    have h : |N| * c1 = |N| * K1 / (4 * (|N| + 1)) := by
      rw [hc1def]; field_simp
    rw [h, div_le_iff₀ hb]
    nlinarith [abs_nonneg N, hK1.le]
  have hN2 : N * Real.log u ≤ (K1 / 4) * u ^ ((1 : ℝ) / 6) := by
    refine le_trans hN ?_
    calc |N| * (c1 * u ^ ((1 : ℝ) / 6)) = (|N| * c1) * u ^ ((1 : ℝ) / 6) := by ring
      _ ≤ (K1 / 4) * u ^ ((1 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_right hc1le (le_of_lt (Real.rpow_pos_of_pos hu0 _))
  have hlogineq : Real.log (cst * u ^ N) ≤ K1 * u ^ ((1 : ℝ) / 6) := by
    rw [Real.log_mul (ne_of_gt hcst) (ne_of_gt (Real.rpow_pos_of_pos hu0 N)), Real.log_rpow hu0 N]
    nlinarith [hconst, hN2]
  exact (Real.log_le_iff_le_exp (mul_pos hcst (Real.rpow_pos_of_pos hu0 N))).1 hlogineq

private theorem wuHuxSum_count_term :
    ∀ η C K0 : ℝ, 0 < η → 0 < C → 0 < K0 →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ T : ℝ, 2 ≤ T → T ≤ X ^ (5 / 12 - η) →
        X ^ (-(1 / 2 : ℝ)) * (K0 * T * Real.log T) ≤ 1 / 3 * (1 / Real.log X ^ C) := by
  intro η C K0 hη hC hK0
  have hs : (0 : ℝ) < 1 / 12 + η / 2 := by linarith
  have hlit : (fun x : ℝ => Real.log x ^ (C + 1)) =o[Filter.atTop]
      (fun x : ℝ => x ^ (1 / 12 + η / 2)) :=
    isLittleO_log_rpow_rpow_atTop (C + 1) hs
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      3 * K0 * Real.log x ^ (C + 1) ≤ x ^ (1 / 12 + η / 2) := by
    have h1 := (hlit.const_mul_left (3 * K0)).eventuallyLE
    filter_upwards [h1, Filter.eventually_ge_atTop (2 : ℝ)] with x hx hx2
    have hxl : (0 : ℝ) < x := by linarith
    have hlx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
    have h2 : (0 : ℝ) ≤ 3 * K0 * Real.log x ^ (C + 1) :=
      le_of_lt (mul_pos (by linarith) (Real.rpow_pos_of_pos hlx (C + 1)))
    have h3 : (0 : ℝ) ≤ x ^ (1 / 12 + η / 2) :=
      le_of_lt (Real.rpow_pos_of_pos hxl _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2, abs_of_nonneg h3] at hx
    exact hx
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max X1 2, ?_⟩
  intro X hX T hT hTX
  have hX1le : X1 ≤ X := le_trans (le_max_left X1 2) hX
  have hX2 : 2 ≤ X := le_trans (le_max_right X1 2) hX
  have hX1pos : (1 : ℝ) ≤ X := by linarith
  have hXpos : (0 : ℝ) < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hTpos : 0 < T := by linarith
  have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hexpX : X ^ (5 / 12 - η) ≤ X := by
    have h := Real.rpow_le_rpow_of_exponent_le hX1pos
      (show 5 / 12 - η ≤ (1 : ℝ) by linarith)
    simpa using h
  have hTleX : T ≤ X := le_trans hTX hexpX
  have hlogTle : Real.log T ≤ Real.log X := Real.log_le_log hTpos hTleX
  have hprod : T * Real.log T ≤ X ^ (5 / 12 - η) * Real.log X :=
    mul_le_mul hTX hlogTle hlogT0 (le_of_lt (Real.rpow_pos_of_pos hXpos _))
  have hA : X ^ (-(1 / 2 : ℝ)) * (K0 * T * Real.log T) ≤
      K0 * X ^ (-(1 / 12) - η) * Real.log X := by
    have hsplit : X ^ (-(1 / 2 : ℝ)) * X ^ (5 / 12 - η) = X ^ (-(1 / 12) - η) := by
      rw [← Real.rpow_add hXpos]
      congr 1
      ring
    have h2 : X ^ (-(1 / 2 : ℝ)) * (T * Real.log T) ≤
        X ^ (-(1 / 2 : ℝ)) * (X ^ (5 / 12 - η) * Real.log X) :=
      mul_le_mul_of_nonneg_left hprod (le_of_lt (Real.rpow_pos_of_pos hXpos _))
    calc X ^ (-(1 / 2 : ℝ)) * (K0 * T * Real.log T)
        = K0 * (X ^ (-(1 / 2 : ℝ)) * (T * Real.log T)) := by ring
      _ ≤ K0 * (X ^ (-(1 / 2 : ℝ)) * (X ^ (5 / 12 - η) * Real.log X)) :=
          mul_le_mul_of_nonneg_left h2 (le_of_lt hK0)
      _ = K0 * X ^ (-(1 / 12) - η) * Real.log X := by
          rw [show X ^ (-(1 / 2 : ℝ)) * (X ^ (5 / 12 - η) * Real.log X)
              = (X ^ (-(1 / 2 : ℝ)) * X ^ (5 / 12 - η)) * Real.log X by ring, hsplit]
          ring
  have hkey : 3 * K0 * X ^ (-(1 / 12) - η) * Real.log X ^ (C + 1) ≤ 1 := by
    have hstep : 3 * K0 * Real.log X ^ (C + 1) ≤ X ^ (1 / 12 + η / 2) := hX1 X hX1le
    have hstep2 : 3 * K0 * Real.log X ^ (C + 1) ≤ X ^ (1 / 12 + η) :=
      le_trans hstep (Real.rpow_le_rpow_of_exponent_le hX1pos (by linarith))
    have hmul : X ^ (-(1 / 12) - η) * (3 * K0 * Real.log X ^ (C + 1)) ≤
        X ^ (-(1 / 12) - η) * X ^ (1 / 12 + η) :=
      mul_le_mul_of_nonneg_left hstep2 (le_of_lt (Real.rpow_pos_of_pos hXpos _))
    have hone : X ^ (-(1 / 12) - η) * X ^ (1 / 12 + η) = 1 := by
      rw [← Real.rpow_add hXpos, show -(1 / 12) - η + (1 / 12 + η) = (0 : ℝ) by ring,
        Real.rpow_zero]
    calc 3 * K0 * X ^ (-(1 / 12) - η) * Real.log X ^ (C + 1)
        = X ^ (-(1 / 12) - η) * (3 * K0 * Real.log X ^ (C + 1)) := by ring
      _ ≤ X ^ (-(1 / 12) - η) * X ^ (1 / 12 + η) := hmul
      _ = 1 := hone
  have hB : K0 * X ^ (-(1 / 12) - η) * Real.log X ≤ 1 / 3 * (1 / Real.log X ^ C) := by
    have hLC : 0 < Real.log X ^ C := Real.rpow_pos_of_pos hlogX C
    have hLC1 : Real.log X ^ C * Real.log X = Real.log X ^ (C + 1) := by
      have h := Real.rpow_add hlogX C (1 : ℝ)
      rw [Real.rpow_one] at h
      exact h.symm
    have h3pos : (0 : ℝ) < 3 * Real.log X ^ C := by linarith
    have hrewrite : (1 : ℝ) / 3 * (1 / Real.log X ^ C) = 1 / (3 * Real.log X ^ C) := by
      rw [div_mul_div_comm, one_mul]
    rw [hrewrite, le_div_iff₀ h3pos]
    calc K0 * X ^ (-(1 / 12) - η) * Real.log X * (3 * Real.log X ^ C)
        = 3 * K0 * X ^ (-(1 / 12) - η) * (Real.log X ^ C * Real.log X) := by ring
      _ = 3 * K0 * X ^ (-(1 / 12) - η) * Real.log X ^ (C + 1) := by rw [hLC1]
      _ ≤ 1 := hkey
  linarith [hA, hB]

private theorem wuHuxSum_half_term :
    ∀ η C K2 B : ℝ, 0 < η → 0 < C → 0 < K2 →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ T : ℝ, 2 ≤ T → T ≤ X ^ (5 / 12 - η) →
        X ^ (-(1 / 2 : ℝ)) * (K2 * T ^ (12 / 5 * (1 - 1 / 2 : ℝ)) * Real.log T ^ B) ≤
          1 / 3 * (1 / Real.log X ^ C) := by
  intro η C K2 B hη hC hK2
  set M : ℝ := max (Real.log 2 ^ B) 1 with hMdef
  have hMpos : (0 : ℝ) < M := by
    rw [hMdef]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM1 : (1 : ℝ) ≤ M := by rw [hMdef]; exact le_max_right _ _
  have hMlog : Real.log 2 ^ B ≤ M := by rw [hMdef]; exact le_max_left _ _
  have hs : (0 : ℝ) < 3 * η / 5 := by linarith
  have hlit1 : (fun x : ℝ => Real.log x ^ (B + C)) =o[Filter.atTop]
      (fun x : ℝ => x ^ (3 * η / 5)) := isLittleO_log_rpow_rpow_atTop (B + C) hs
  have hev1 : ∀ᶠ x : ℝ in Filter.atTop, 3 * K2 * M * Real.log x ^ (B + C) ≤ x ^ (3 * η / 5) := by
    have h1 := (hlit1.const_mul_left (3 * K2 * M)).eventuallyLE
    filter_upwards [h1, Filter.eventually_ge_atTop (2 : ℝ)] with x hx hx2
    have hxl : (0 : ℝ) < x := by linarith
    have hlx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
    have h2 : (0 : ℝ) ≤ 3 * K2 * M * Real.log x ^ (B + C) :=
      le_of_lt (mul_pos (mul_pos (by linarith) hMpos) (Real.rpow_pos_of_pos hlx (B + C)))
    have h3 : (0 : ℝ) ≤ x ^ (3 * η / 5) := le_of_lt (Real.rpow_pos_of_pos hxl _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2, abs_of_nonneg h3] at hx
    exact hx
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.1 hev1
  have hlit2 : (fun x : ℝ => Real.log x ^ C) =o[Filter.atTop]
      (fun x : ℝ => x ^ (3 * η / 5)) := isLittleO_log_rpow_rpow_atTop C hs
  have hev2 : ∀ᶠ x : ℝ in Filter.atTop, 3 * K2 * M * Real.log x ^ C ≤ x ^ (3 * η / 5) := by
    have h1 := (hlit2.const_mul_left (3 * K2 * M)).eventuallyLE
    filter_upwards [h1, Filter.eventually_ge_atTop (2 : ℝ)] with x hx hx2
    have hxl : (0 : ℝ) < x := by linarith
    have hlx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
    have h2 : (0 : ℝ) ≤ 3 * K2 * M * Real.log x ^ C :=
      le_of_lt (mul_pos (mul_pos (by linarith) hMpos) (Real.rpow_pos_of_pos hlx C))
    have h3 : (0 : ℝ) ≤ x ^ (3 * η / 5) := le_of_lt (Real.rpow_pos_of_pos hxl _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2, abs_of_nonneg h3] at hx
    exact hx
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.1 hev2
  refine ⟨max X1 (max X2 2), ?_⟩
  intro X hX T hT hTX
  have hX1le : X1 ≤ X := le_trans (le_max_left X1 (max X2 2)) hX
  have hX2le : X2 ≤ X := le_trans (le_max_left X2 2) (le_trans (le_max_right X1 (max X2 2)) hX)
  have hX2pos : (2 : ℝ) ≤ X :=
    le_trans (le_max_right X2 2) (le_trans (le_max_right X1 (max X2 2)) hX)
  have hX1pos : (1 : ℝ) ≤ X := by linarith
  have hX1gt : (1 : ℝ) < X := by linarith
  have hXpos : (0 : ℝ) < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos hX1gt
  have hTpos : 0 < T := by linarith
  have hT1 : (1 : ℝ) < T := by linarith
  have hlogTpos : 0 < Real.log T := Real.log_pos hT1
  have hlogT0 : 0 ≤ Real.log T := le_of_lt hlogTpos
  have hexpX : X ^ (5 / 12 - η) ≤ X := by
    have h := Real.rpow_le_rpow_of_exponent_le hX1pos
      (show 5 / 12 - η ≤ (1 : ℝ) by linarith)
    simpa using h
  have hTleX : T ≤ X := le_trans hTX hexpX
  have hlogTle : Real.log T ≤ Real.log X := Real.log_le_log hTpos hTleX
  have hTpow : T ^ ((6 : ℝ) / 5) ≤ X ^ (1 / 2 - 6 * η / 5) := by
    have h1 : T ^ ((6 : ℝ) / 5) ≤ (X ^ (5 / 12 - η)) ^ ((6 : ℝ) / 5) :=
      Real.rpow_le_rpow (by linarith) hTX (by norm_num)
    have h2 : (X ^ (5 / 12 - η)) ^ ((6 : ℝ) / 5) = X ^ (1 / 2 - 6 * η / 5) := by
      rw [← Real.rpow_mul (le_of_lt hXpos)]
      congr 1
      ring
    exact h1.trans_eq h2
  have hlogTBpos : (0 : ℝ) < Real.log T ^ B := Real.rpow_pos_of_pos hlogTpos B
  have hA : X ^ (-(1 / 2 : ℝ)) * (K2 * T ^ (12 / 5 * (1 - 1 / 2 : ℝ)) * Real.log T ^ B) ≤
      K2 * X ^ (-(6 * η / 5)) * Real.log T ^ B := by
    have hexp : (12 / 5 * (1 - 1 / 2 : ℝ)) = ((6 : ℝ) / 5) := by norm_num
    have hsplit : X ^ (-(1 / 2 : ℝ)) * X ^ (1 / 2 - 6 * η / 5) = X ^ (-(6 * η / 5)) := by
      rw [← Real.rpow_add hXpos]
      congr 1
      ring
    calc X ^ (-(1 / 2 : ℝ)) * (K2 * T ^ (12 / 5 * (1 - 1 / 2 : ℝ)) * Real.log T ^ B)
        = K2 * (X ^ (-(1 / 2 : ℝ)) * (T ^ (12 / 5 * (1 - 1 / 2 : ℝ)) * Real.log T ^ B)) := by
          ring
      _ = K2 * (X ^ (-(1 / 2 : ℝ)) * (T ^ ((6 : ℝ) / 5) * Real.log T ^ B)) := by rw [hexp]
      _ ≤ K2 * (X ^ (-(1 / 2 : ℝ)) * (X ^ (1 / 2 - 6 * η / 5) * Real.log T ^ B)) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hK2)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hTpow (le_of_lt hlogTBpos))
            (le_of_lt (Real.rpow_pos_of_pos hXpos (-(1 / 2 : ℝ))))
      _ = K2 * X ^ (-(6 * η / 5)) * Real.log T ^ B := by
          rw [show X ^ (-(1 / 2 : ℝ)) * (X ^ (1 / 2 - 6 * η / 5) * Real.log T ^ B)
              = (X ^ (-(1 / 2 : ℝ)) * X ^ (1 / 2 - 6 * η / 5)) * Real.log T ^ B by ring,
            hsplit]
          ring
  rcases le_total 0 B with hB | hB
  · have hlogTB : Real.log T ^ B ≤ Real.log X ^ B :=
      Real.rpow_le_rpow hlogT0 hlogTle hB
    have h3K : (0 : ℝ) < 3 * K2 := by linarith
    have hkey : 3 * K2 * X ^ (-(6 * η / 5)) * Real.log X ^ (B + C) ≤ 1 := by
      have hlogpos : (0 : ℝ) < Real.log X ^ (B + C) := Real.rpow_pos_of_pos hlogX (B + C)
      have hMstep : 3 * K2 * 1 ≤ 3 * K2 * M :=
        mul_le_mul_of_nonneg_left hM1 (le_of_lt h3K)
      have hle1 : 3 * K2 * Real.log X ^ (B + C) ≤ 3 * K2 * M * Real.log X ^ (B + C) := by
        calc 3 * K2 * Real.log X ^ (B + C) = (3 * K2 * 1) * Real.log X ^ (B + C) := by ring
          _ ≤ (3 * K2 * M) * Real.log X ^ (B + C) :=
              mul_le_mul_of_nonneg_right hMstep (le_of_lt hlogpos)
          _ = 3 * K2 * M * Real.log X ^ (B + C) := by ring
      have hstep2 : 3 * K2 * Real.log X ^ (B + C) ≤ X ^ (6 * η / 5) := by
        refine le_trans hle1 ?_
        exact le_trans (hX1 X hX1le)
          (Real.rpow_le_rpow_of_exponent_le hX1pos (by linarith))
      have hmul := mul_le_mul_of_nonneg_left hstep2 (le_of_lt (Real.rpow_pos_of_pos hXpos (-(6 * η / 5))))
      have hone : X ^ (-(6 * η / 5)) * X ^ (6 * η / 5) = 1 := by
        rw [← Real.rpow_add hXpos]
        norm_num
      calc 3 * K2 * X ^ (-(6 * η / 5)) * Real.log X ^ (B + C)
          = X ^ (-(6 * η / 5)) * (3 * K2 * Real.log X ^ (B + C)) := by ring
        _ ≤ X ^ (-(6 * η / 5)) * X ^ (6 * η / 5) := hmul
        _ = 1 := hone
    have hLC1 : Real.log X ^ B * Real.log X ^ C = Real.log X ^ (B + C) :=
      (Real.rpow_add hlogX B C).symm
    have hrest : K2 * X ^ (-(6 * η / 5)) * Real.log T ^ B ≤
        1 / 3 * (1 / Real.log X ^ C) := by
      refine le_trans (mul_le_mul_of_nonneg_left hlogTB (mul_nonneg (le_of_lt hK2)
        (le_of_lt (Real.rpow_pos_of_pos hXpos (-(6 * η / 5)))))) ?_
      have h3pos : (0 : ℝ) < 3 * Real.log X ^ C := by
        have h := Real.rpow_pos_of_pos hlogX C
        linarith
      have hrewrite : (1 : ℝ) / 3 * (1 / Real.log X ^ C) = 1 / (3 * Real.log X ^ C) := by
        rw [div_mul_div_comm, one_mul]
      rw [hrewrite, le_div_iff₀ h3pos]
      calc K2 * X ^ (-(6 * η / 5)) * Real.log X ^ B * (3 * Real.log X ^ C)
          = 3 * K2 * X ^ (-(6 * η / 5)) * (Real.log X ^ B * Real.log X ^ C) := by ring
        _ = 3 * K2 * X ^ (-(6 * η / 5)) * Real.log X ^ (B + C) := by rw [hLC1]
        _ ≤ 1 := hkey
    exact le_trans hA hrest
  · have hlog2T : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    have hlogTB : Real.log T ^ B ≤ Real.log 2 ^ B :=
      Real.rpow_le_rpow_of_nonpos (Real.log_pos (by norm_num)) hlog2T hB
    have hkey : 3 * K2 * M * X ^ (-(6 * η / 5)) * Real.log X ^ C ≤ 1 := by
      have hstep2 : 3 * K2 * M * Real.log X ^ C ≤ X ^ (3 * η / 5) := hX2 X hX2le
      have hmul := mul_le_mul_of_nonneg_left hstep2 (le_of_lt (Real.rpow_pos_of_pos hXpos (-(6 * η / 5))))
      have hX3 : X ^ (-(6 * η / 5)) * X ^ (3 * η / 5) = X ^ (-(3 * η / 5)) := by
        rw [← Real.rpow_add hXpos]
        congr 1
        ring
      have hle1 : X ^ (-(3 * η / 5)) ≤ 1 := by
        have h := Real.rpow_le_rpow_of_exponent_le hX1pos
          (show -(3 * η / 5) ≤ (0 : ℝ) by linarith)
        simpa using h
      calc 3 * K2 * M * X ^ (-(6 * η / 5)) * Real.log X ^ C
          = X ^ (-(6 * η / 5)) * (3 * K2 * M * Real.log X ^ C) := by ring
        _ ≤ X ^ (-(6 * η / 5)) * X ^ (3 * η / 5) := hmul
        _ = X ^ (-(3 * η / 5)) := hX3
        _ ≤ 1 := hle1
    have hrest : K2 * X ^ (-(6 * η / 5)) * Real.log T ^ B ≤
        1 / 3 * (1 / Real.log X ^ C) := by
      have hstep1 : K2 * X ^ (-(6 * η / 5)) * Real.log T ^ B ≤
          K2 * X ^ (-(6 * η / 5)) * Real.log 2 ^ B :=
        mul_le_mul_of_nonneg_left hlogTB
          (mul_nonneg (le_of_lt hK2) (le_of_lt (Real.rpow_pos_of_pos hXpos (-(6 * η / 5)))))
      refine le_trans hstep1 ?_
      have hstep2 : K2 * X ^ (-(6 * η / 5)) * Real.log 2 ^ B ≤ K2 * X ^ (-(6 * η / 5)) * M :=
        mul_le_mul_of_nonneg_left hMlog
          (mul_nonneg (le_of_lt hK2) (le_of_lt (Real.rpow_pos_of_pos hXpos (-(6 * η / 5)))))
      refine le_trans hstep2 ?_
      have h3pos : (0 : ℝ) < 3 * Real.log X ^ C := by
        have h := Real.rpow_pos_of_pos hlogX C
        linarith
      have hrewrite : (1 : ℝ) / 3 * (1 / Real.log X ^ C) = 1 / (3 * Real.log X ^ C) := by
        rw [div_mul_div_comm, one_mul]
      rw [hrewrite, le_div_iff₀ h3pos]
      calc K2 * X ^ (-(6 * η / 5)) * M * (3 * Real.log X ^ C)
          = 3 * K2 * M * X ^ (-(6 * η / 5)) * Real.log X ^ C := by ring
        _ ≤ 1 := hkey
    exact le_trans hA hrest

/-- log beats any constant against any positive power. -/

private theorem wuHuxSum_region_term :
    ∀ η C K2 B c : ℝ, 0 < η → 0 < C → 0 < K2 → 0 < c →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ T : ℝ, 2 ≤ T → T ≤ X ^ (5 / 12 - η) →
        Real.log X * (K2 * Real.log T ^ B * X ^ (-(12 / 5 * η *
          (c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
            Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3)))))) ≤
          1 / 3 * (1 / Real.log X ^ C) := by
  intro η C K2 B c hη hC hK2 hc
  set K0 : ℝ := 12 / 5 * η * c with hK0def
  have hK0pos : (0 : ℝ) < K0 := by rw [hK0def]; positivity
  have hK1pos : (0 : ℝ) < K0 / 8 := by positivity
  set M : ℝ := max (Real.log 2 ^ B) 1 with hMdef
  have hMpos : (0 : ℝ) < M := by rw [hMdef]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM1 : (1 : ℝ) ≤ M := by rw [hMdef]; exact le_max_right _ _
  have hMlog : Real.log 2 ^ B ≤ M := by rw [hMdef]; exact le_max_left _ _
  set N : ℝ := max (B + C + 1) (C + 1) with hNdef
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.1 ev_denom_growth
  have hev2 : ∀ᶠ X : ℝ in atTop,
      3 * K2 * M * Real.log X ^ N ≤ Real.exp ((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6)) :=
    Real.tendsto_log_atTop.eventually
      (ev_const_mul_rpow_le_exp (3 * K2 * M) N (K0 / 8) (by positivity) hK1pos)
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.1 hev2
  refine ⟨max (max X1 X2) (Real.exp (Real.exp 1)), ?_⟩
  intro X hX T hT hTX
  have hX1le : X1 ≤ X := le_trans (le_max_left X1 X2) (le_trans (le_max_left _ _) hX)
  have hX2le : X2 ≤ X := le_trans (le_max_right X1 X2) (le_trans (le_max_left _ _) hX)
  have hXe : Real.exp (Real.exp 1) ≤ X := le_trans (le_max_right _ _) hX
  have hexp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le (Real.exp_pos _) hXe
  have hX1pos : (1 : ℝ) ≤ X := by
    have h2 : Real.exp 1 < Real.exp (Real.exp 1) := Real.exp_lt_exp.mpr hexp1
    linarith
  have hX1gt : (1 : ℝ) < X := by
    have h2 : Real.exp 1 < Real.exp (Real.exp 1) := Real.exp_lt_exp.mpr hexp1
    linarith
  have hu : (0 : ℝ) < Real.log X := Real.log_pos hX1gt
  have hulog : Real.exp 1 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos (Real.exp 1)) hXe
    rwa [Real.log_exp] at h
  have hu1 : (1 : ℝ) ≤ Real.log X := le_trans (le_of_lt hexp1) hulog
  have hTpos : (0 : ℝ) < T := by linarith
  have hlogTpos : (0 : ℝ) < Real.log T := Real.log_pos (by linarith)
  have hlogT0 : (0 : ℝ) ≤ Real.log T := le_of_lt hlogTpos
  have hexpX : X ^ (5 / 12 - η) ≤ X := by
    have h := Real.rpow_le_rpow_of_exponent_le hX1pos (show 5 / 12 - η ≤ (1 : ℝ) by linarith)
    simpa using h
  have hTleX : T ≤ X := le_trans hTX hexpX
  have hlogTle : Real.log T ≤ Real.log X := Real.log_le_log hTpos hTleX
  have hT3 : T + 3 ≤ 4 * X := by nlinarith
  have hlogT3pos : (0 : ℝ) < Real.log (T + 3) := Real.log_pos (by linarith)
  have hlogT3ge1 : (1 : ℝ) < Real.log (T + 3) := by
    have h5 : (1 : ℝ) < Real.log 5 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 5)]
      linarith [Real.exp_one_lt_three]
    have h : Real.log 5 ≤ Real.log (T + 3) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlog4Xpos : (0 : ℝ) < Real.log (4 * X) := Real.log_pos (by nlinarith)
  have hlog4Xge1 : (1 : ℝ) < Real.log (4 * X) := by
    have h : Real.log (T + 3) ≤ Real.log (4 * X) := Real.log_le_log (by linarith) hT3
    linarith
  set A : ℝ := Real.log (T + 3) ^ ((2 : ℝ) / 3) with hAdef
  set Bv : ℝ := Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3) with hBdef
  set A' : ℝ := Real.log (4 * X) ^ ((2 : ℝ) / 3) with hA'def
  set Bv' : ℝ := Real.log (Real.log (4 * X)) ^ ((1 : ℝ) / 3) with hB'def
  have hApos : 0 < A := Real.rpow_pos_of_pos hlogT3pos _
  have hBvpos : 0 < Bv := Real.rpow_pos_of_pos (Real.log_pos hlogT3ge1) _
  have hA'pos : 0 < A' := Real.rpow_pos_of_pos hlog4Xpos _
  have hBv'pos : 0 < Bv' := Real.rpow_pos_of_pos (Real.log_pos hlog4Xge1) _
  have hAle : A ≤ A' := by
    rw [hAdef, hA'def]
    exact Real.rpow_le_rpow (le_of_lt hlogT3pos)
      (Real.log_le_log (by linarith) hT3) (by norm_num)
  have hBle : Bv ≤ Bv' := by
    rw [hBdef, hB'def]
    refine Real.rpow_le_rpow (le_of_lt (Real.log_pos hlogT3ge1)) ?_ (by norm_num)
    exact Real.log_le_log (by linarith) (Real.log_le_log (by linarith) hT3)
  have hABle : A * Bv ≤ A' * Bv' := mul_le_mul hAle hBle (le_of_lt hBvpos) (le_of_lt hA'pos)
  have hABpos : 0 < A * Bv := mul_pos hApos hBvpos
  have hA'B'pos : 0 < A' * Bv' := mul_pos hA'pos hBv'pos
  have hden : c / (A' * Bv') ≤ c / (A * Bv) :=
    div_le_div_of_nonneg_left hc.le hABpos hABle
  have hexp_le : -(12 / 5 * η * (c / (A * Bv))) ≤ -(K0 / (A' * Bv')) := by
    have h1 : (12 / 5) * η * (c / (A' * Bv')) ≤ (12 / 5) * η * (c / (A * Bv)) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    have h2 : K0 / (A' * Bv') = (12 / 5) * η * (c / (A' * Bv')) := by
      rw [hK0def]; field_simp
    rw [h2]; linarith
  have hXpow : X ^ (-(12 / 5 * η * (c / (A * Bv)))) ≤ X ^ (-(K0 / (A' * Bv'))) :=
    Real.rpow_le_rpow_of_exponent_le hX1pos hexp_le
  have hdenbound : A' * Bv' ≤ 8 * Real.log X ^ ((5 : ℝ) / 6) := hX1 X hX1le
  have hquot : K0 / (8 * Real.log X ^ ((5 : ℝ) / 6)) ≤ K0 / (A' * Bv') :=
    div_le_div_of_nonneg_left hK0pos.le hA'B'pos hdenbound
  have huSub : Real.log X / Real.log X ^ ((5 : ℝ) / 6) = Real.log X ^ ((1 : ℝ) / 6) := by
    have h := Real.rpow_sub hu (1 : ℝ) ((5 : ℝ) / 6)
    rw [Real.rpow_one] at h
    norm_num at h
    exact h.symm
  have hkey2 : K0 / (8 * Real.log X ^ ((5 : ℝ) / 6)) * Real.log X
      = K0 / 8 * Real.log X ^ ((1 : ℝ) / 6) := by
    have h1 : K0 / (8 * Real.log X ^ ((5 : ℝ) / 6)) * Real.log X
        = (K0 / 8) * (Real.log X / Real.log X ^ ((5 : ℝ) / 6)) := by
      rw [div_mul_div_comm]; ring
    rw [h1, huSub]
  have hexpbound : -(K0 / (A' * Bv')) * Real.log X ≤ -((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6)) := by
    have h1 : K0 / (8 * Real.log X ^ ((5 : ℝ) / 6)) * Real.log X
        ≤ K0 / (A' * Bv') * Real.log X :=
      mul_le_mul_of_nonneg_right hquot hu.le
    rw [hkey2] at h1
    linarith
  have hXbound : X ^ (-(12 / 5 * η * (c / (A * Bv))))
      ≤ Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) := by
    refine le_trans hXpow ?_
    rw [Real.rpow_def_of_pos hXpos]
    refine Real.exp_le_exp.mpr ?_
    rw [mul_comm]
    exact hexpbound
  have hExpPos : (0 : ℝ) < Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) := Real.exp_pos _
  rcases le_total 0 B with hB | hB
  · have hMbound : Real.log T ^ B ≤ M * Real.log X ^ B := by
      have h1 : Real.log T ^ B ≤ Real.log X ^ B := Real.rpow_le_rpow hlogT0 hlogTle hB
      have h2 : Real.log X ^ B ≤ M * Real.log X ^ B := by
        nlinarith [Real.rpow_pos_of_pos hu B, hM1]
      linarith
    have hcore : Real.log T ^ B * X ^ (-(12 / 5 * η * (c / (A * Bv))))
        ≤ (M * Real.log X ^ B) * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) :=
      mul_le_mul hMbound hXbound (by positivity) (by positivity)
    have hstep1 : 3 * K2 * M * Real.log X ^ (B + C + 1)
        ≤ Real.exp ((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6)) := by
      refine le_trans ?_ (hX2 X hX2le)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hu1 (le_max_left _ _)) (by positivity)
    have hstep3 : 3 * K2 * M * Real.log X ^ (B + C + 1)
        * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      simpa using hstep1
    have h1 : K2 * Real.log T ^ B * X ^ (-(12 / 5 * η * (c / (A * Bv))))
        ≤ K2 * (M * Real.log X ^ B) * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) := by
      calc K2 * Real.log T ^ B * X ^ (-(12 / 5 * η * (c / (A * Bv))))
          = K2 * (Real.log T ^ B * X ^ (-(12 / 5 * η * (c / (A * Bv))))) := by ring
        _ ≤ K2 * ((M * Real.log X ^ B)
              * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6)))) :=
            mul_le_mul_of_nonneg_left hcore (le_of_lt hK2)
        _ = K2 * (M * Real.log X ^ B)
              * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) := by ring
    have hfin : Real.log X * (K2 * (M * Real.log X ^ B)
          * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))))
        ≤ 1 / 3 * (1 / Real.log X ^ C) := by
      have hrew : (1 : ℝ) / 3 * (1 / Real.log X ^ C) = 1 / (3 * Real.log X ^ C) := by
        rw [div_mul_div_comm, one_mul]
      rw [hrew, le_div_iff₀ (by positivity : (0 : ℝ) < 3 * Real.log X ^ C)]
      have hid : Real.log X * (K2 * (M * Real.log X ^ B)
            * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6)))) * (3 * Real.log X ^ C)
          = 3 * K2 * M * Real.log X ^ (B + C + 1)
            * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) := by
        have hp : Real.log X ^ (B + C + 1)
            = Real.log X ^ B * Real.log X ^ C * Real.log X := by
          rw [show B + C + 1 = (B + C) + 1 by ring, Real.rpow_add hu, Real.rpow_one,
            Real.rpow_add hu]
        rw [hp]; ring
      rw [hid]
      exact hstep3
    calc Real.log X * (K2 * Real.log T ^ B * X ^ (-(12 / 5 * η * (c / (A * Bv)))))
        ≤ Real.log X * (K2 * (M * Real.log X ^ B)
            * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6)))) :=
          mul_le_mul_of_nonneg_left h1 hu.le
      _ ≤ 1 / 3 * (1 / Real.log X ^ C) := hfin
  · have hMbound : Real.log T ^ B ≤ M := by
      refine le_trans ?_ hMlog
      exact Real.rpow_le_rpow_of_nonpos (Real.log_pos (by norm_num : (1 : ℝ) < 2))
        (Real.log_le_log (by norm_num) hT) hB
    have hcore : Real.log T ^ B * X ^ (-(12 / 5 * η * (c / (A * Bv))))
        ≤ M * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) :=
      mul_le_mul hMbound hXbound (by positivity) (by positivity)
    have hstep1 : 3 * K2 * M * Real.log X ^ (C + 1)
        ≤ Real.exp ((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6)) := by
      refine le_trans ?_ (hX2 X hX2le)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hu1 (le_max_right _ _)) (by positivity)
    have hstep3 : 3 * K2 * M * Real.log X ^ (C + 1)
        * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      simpa using hstep1
    have h1 : K2 * Real.log T ^ B * X ^ (-(12 / 5 * η * (c / (A * Bv))))
        ≤ K2 * M * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) := by
      calc K2 * Real.log T ^ B * X ^ (-(12 / 5 * η * (c / (A * Bv))))
          = K2 * (Real.log T ^ B * X ^ (-(12 / 5 * η * (c / (A * Bv))))) := by ring
        _ ≤ K2 * (M * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6)))) :=
            mul_le_mul_of_nonneg_left hcore (le_of_lt hK2)
        _ = K2 * M * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) := by ring
    have hfin : Real.log X * (K2 * M
          * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))))
        ≤ 1 / 3 * (1 / Real.log X ^ C) := by
      have hrew : (1 : ℝ) / 3 * (1 / Real.log X ^ C) = 1 / (3 * Real.log X ^ C) := by
        rw [div_mul_div_comm, one_mul]
      rw [hrew, le_div_iff₀ (by positivity : (0 : ℝ) < 3 * Real.log X ^ C)]
      have hid : Real.log X * (K2 * M
            * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6)))) * (3 * Real.log X ^ C)
          = 3 * K2 * M * Real.log X ^ (C + 1)
            * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6))) := by
        have hp : Real.log X ^ (C + 1) = Real.log X ^ C * Real.log X := by
          rw [Real.rpow_add hu, Real.rpow_one]
        rw [hp]; ring
      rw [hid]
      exact hstep3
    calc Real.log X * (K2 * Real.log T ^ B * X ^ (-(12 / 5 * η * (c / (A * Bv)))))
        ≤ Real.log X * (K2 * M
            * Real.exp (-((K0 / 8) * Real.log X ^ ((1 : ℝ) / 6)))) :=
          mul_le_mul_of_nonneg_left h1 hu.le
      _ ≤ 1 / 3 * (1 / Real.log X ^ C) := hfin

/-- The asymptotic step of Huxley 1972 page 164: for X large, uniformly in
2 <= T <= X^(5/12 - eta), with delta(T) = c / (log^(2/3) (T + 3) (log log (T + 3))^(1/3)),
X^(-1/2) K0 T log T + X^(-1/2) K2 T^(6/5) log^B T + log X K2 log^B T X^(-12 eta delta(T)/5) is at
most 1 / log^C X. The first two terms are O(X^(-1/12) log X) and O(X^(-6 eta/5) log^|B| X); in
the third, T + 3 <= 2 X gives 12 eta delta(T) log X / 5 >= c' (log X)^(1/3) (log log X)^(-1/3),
which beats any power of log X. Class MEDIUM. -/
private theorem wuHuxSum_asymptotic :
    ∀ η C K0 K2 B c : ℝ, 0 < η → 0 < C → 0 < K0 → 0 < K2 → 0 < c →
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ T : ℝ, 2 ≤ T → T ≤ X ^ (5 / 12 - η) →
        X ^ (-(1 / 2 : ℝ)) * (K0 * T * Real.log T) +
          X ^ (-(1 / 2 : ℝ)) * (K2 * T ^ (12 / 5 * (1 - 1 / 2 : ℝ)) * Real.log T ^ B) +
          Real.log X * (K2 * Real.log T ^ B * X ^ (-(12 / 5 * η *
            (c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
              Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3)))))) ≤
          1 / Real.log X ^ C := by
  intro η C K0 K2 B c hη hC hK0 hK2 hc
  obtain ⟨X1, H1⟩ := wuHuxSum_count_term η C K0 hη hC hK0
  obtain ⟨X2, H2⟩ := wuHuxSum_half_term η C K2 B hη hC hK2
  obtain ⟨X3, H3⟩ := wuHuxSum_region_term η C K2 B c hη hC hK2 hc
  refine ⟨max (max X1 X2) X3, fun X hX T hT hTX => ?_⟩
  have e1 := H1 X ((le_max_left _ _).trans ((le_max_left _ _).trans hX)) T hT hTX
  have e2 := H2 X ((le_max_right _ _).trans ((le_max_left _ _).trans hX)) T hT hTX
  have e3 := H3 X ((le_max_right _ _).trans hX) T hT hTX
  linarith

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
  intro η C hη hC
  obtain ⟨K0, hK0, ZC⟩ := leaf_wuHux_zero_count
  obtain ⟨K2, B, hK2, DEN⟩ := leaf_wuHux_density
  obtain ⟨c, hc, ZF⟩ := leaf_wuHux_zero_free
  obtain ⟨X0, E⟩ := wuHuxSum_asymptotic η C K0 K2 B c hη hC hK0 hK2 hc
  refine ⟨1, one_pos, max X0 2, fun X hX T hT hTX => ?_⟩
  have hX0 : X0 ≤ X := (le_max_left _ _).trans hX
  have hX2 : (2 : ℝ) ≤ X := (le_max_right _ _).trans hX
  have hX1 : (1 : ℝ) < X := by linarith
  have hlx : 0 < Real.log X := Real.log_pos hX1
  have h3 : (1 : ℝ) < Real.log (T + 3) := by
    have : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
    exact lt_of_lt_of_le this (Real.log_le_log (by norm_num) (by linarith))
  have hll : 0 < Real.log (Real.log (T + 3)) := Real.log_pos h3
  have hδ : 0 < c / (Real.log (T + 3) ^ ((2 : ℝ) / 3) *
      Real.log (Real.log (T + 3)) ^ ((1 : ℝ) / 3)) := by positivity
  have hXh : 0 ≤ X ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hlow := (wuHuxS_low_le X T hX1.le).trans (mul_le_mul_of_nonneg_left (ZC T hT) hXh)
  have hhalf := mul_le_mul_of_nonneg_left (DEN T (1 / 2) hT le_rfl (by norm_num)) hXh
  have hint := wuHuxS_integral
    (fun σ => ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
      (analyticOrderNatAt riemannZeta ρ : ℝ)) X T η K2 B _ hX1 hT hTX hη hK2.le hδ
    (fun σ h1 h2 => DEN T σ hT h1 h2) (fun σ hσ => wuHuxS_cutoff c hc ZF T σ hσ)
  beta_reduce at hint
  have hint' := mul_le_mul_of_nonneg_left hint hlx.le
  have hE := E X hX0 T hT hTX
  rw [← Finset.sum_filter_add_sum_filter_not (wuHux_zeros_finite T).toFinset
    (fun ρ => 1 / 2 ≤ ρ.re), wuHuxS_layer X T (by linarith)]
  linarith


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
