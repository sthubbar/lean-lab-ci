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
import LeanLab.BhowmikGrimmelt2026.SPLIT_primitive_psi_zero_expansion508
import LeanLab.PNTPort.ExplicitPsi1.Edges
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



section ExplicitFormula508
open Complex Set Filter Topology MeasureTheory
open LeanLab.DERZ1997.Decomp1529b LeanLab.DERZ1997.Decomp1529a LeanLab.DERZ1997.Decomp1529b2
private theorem wuHux_logDeriv_all_gen :
    ∃ C : ℝ, 0 < C ∧ ∀ {T C₀ : ℝ}, 5 ≤ T → 0 ≤ C₀ →
      (∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ y ∈ ({T, -T} : Set ℝ),
        riemannZeta ((σ : ℂ) + y * I) ≠ 0 ∧
          ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖ ≤ C₀ * Real.log T ^ 2) →
      ∀ σ : ℝ, σ ≤ 3 → ∀ y ∈ ({T, -T} : Set ℝ),
        riemannZeta ((σ : ℂ) + y * I) ≠ 0 ∧
          ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖ ≤
            C * (1 + C₀) * Real.log T ^ 2 * (1 + |σ|) := by
  obtain ⟨A, hA, hleft⟩ := LeanLab.PNTPort.ExplicitPsi1.Trivial.logDeriv_left_region
  refine ⟨1 + ‖deriv riemannZeta ((3 / 2 : ℝ) : ℂ) / riemannZeta ((3 / 2 : ℝ) : ℂ)‖ + 3 * A + 2, by positivity,
    ?_⟩
  intro T C₀ hT hC₀ hstrip σ hσ y hy
  set M : ℝ := ‖deriv riemannZeta ((3 / 2 : ℝ) : ℂ) / riemannZeta ((3 / 2 : ℝ) : ℂ)‖ with hMdef
  set C : ℝ := 1 + M + 3 * A + 2 with hCdef
  have hM : 0 ≤ M := norm_nonneg _
  have hC : 0 < C := by rw [hCdef]; positivity
  have hT0 : 0 < T := by linarith
  have hyT : |y| = T := by rcases hy with rfl | rfl <;> simp [abs_of_pos hT0]
  have hy1 : 1 ≤ |y| := by rw [hyT]; linarith
  have hL1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    linarith [Real.exp_one_lt_d9]
  have hL2 : 1 ≤ Real.log T ^ 2 := by nlinarith
  have hLle : Real.log T ≤ Real.log T ^ 2 := by nlinarith
  have hσ1 : 1 ≤ 1 + |σ| := by linarith [abs_nonneg σ]
  have hC1 : 1 + C₀ ≤ 1 + C₀ := le_rfl
  have hCpos : 0 ≤ 1 + C₀ := by linarith
  have hCC1 : C₀ ≤ C * (1 + C₀) := by
    nlinarith [hC₀, mul_nonneg hC.le hCpos, abs_nonneg σ]
  by_cases hneg : σ < -1 / 2
  · obtain ⟨hne, hb⟩ := hleft σ y hneg.le hy1
    refine ⟨hne, ?_⟩
    have hlog : Real.log (|y| + 3) ≤ 2 * Real.log T := by
      have h3 : (|y| : ℝ) + 3 ≤ T ^ 2 := by rw [hyT]; nlinarith
      calc Real.log (|y| + 3) ≤ Real.log (T ^ 2) := Real.log_le_log (by positivity) h3
        _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
    have hlogA := mul_le_mul_of_nonneg_left hlog hA.le
    have hnegσ : -σ = |σ| := (abs_of_neg (by linarith)).symm
    have hCC : 3 * A + 1 ≤ C := by rw [hCdef]; nlinarith
    have hinner : A * Real.log (|y| + 3) - σ + A ≤
        (3 * A + 1) * Real.log T ^ 2 * (1 + |σ|) := by
      rw [sub_eq_add_neg, hnegσ]
      nlinarith [mul_nonneg hA.le (by positivity : (0:ℝ) ≤ Real.log T ^ 2 * |σ|),
        mul_nonneg hA.le (by positivity : (0:ℝ) ≤ Real.log T ^ 2), mul_nonneg hA.le (by linarith : (0:ℝ) ≤ Real.log T)]
    refine hb.trans (hinner.trans ?_)
    have hstep : (3 * A + 1) * Real.log T ^ 2 * (1 + |σ|) ≤
        C * (1 + C₀) * Real.log T ^ 2 * (1 + |σ|) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [hCpos, hCC]
    exact hstep
  · have hσlo : -1 / 2 ≤ σ := le_of_not_gt hneg
    by_cases hσhi : σ ≤ 2
    · obtain ⟨hne, hb⟩ := hstrip σ ⟨hσlo, hσhi⟩ y hy
      refine ⟨hne, ?_⟩
      calc ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖
          ≤ C₀ * Real.log T ^ 2 := hb
        _ ≤ C * (1 + C₀) * Real.log T ^ 2 * (1 + |σ|) := by
            have h1 : C₀ * Real.log T ^ 2 ≤ C * (1 + C₀) * Real.log T ^ 2 := by
              apply mul_le_mul_of_nonneg_right hCC1 (by positivity)
            nlinarith [h1, mul_nonneg (mul_nonneg hC.le hCpos)
              (by positivity : (0:ℝ) ≤ Real.log T ^ 2), mul_nonneg (abs_nonneg σ)
              (by positivity : (0:ℝ) ≤ C * (1 + C₀) * Real.log T ^ 2), sq_nonneg (Real.log T)]
    · have hσ2 : 2 < σ := lt_of_not_ge hσhi
      by_cases hσ3 : 3 / 2 ≤ σ
      · have hne : riemannZeta ((σ : ℂ) + y * I) ≠ 0 := by
          apply riemannZeta_ne_zero_of_one_lt_re
          simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, mul_zero, I_im, mul_one]
          linarith
        refine ⟨hne, ?_⟩
        have hb : ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖ ≤ M := by
          have hre : ((σ : ℂ) + y * I).re = σ := by simp
          exact LeanLab.PNTPort.ExplicitPsi1.Trivial.logDeriv_right_le (u := (σ : ℂ) + y * I)
            (by rw [hre]; linarith)
        refine hb.trans ?_
        have hMC : M ≤ C := by rw [hCdef]; nlinarith
        calc M ≤ C := hMC
          _ ≤ C * Real.log T ^ 2 := le_mul_of_one_le_right hC.le hL2
          _ ≤ C * (1 + C₀) * Real.log T ^ 2 := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              nlinarith [hCpos, hC.le]
          _ ≤ C * (1 + C₀) * Real.log T ^ 2 * (1 + |σ|) :=
              le_mul_of_one_le_right (by positivity) hσ1
      · exact absurd hσ2 (by linarith)

open LeanLab.Routes.Decomp1551a in
/-- The horizontal-edge integral bound of `Decomp1529b.perron_horizontal_bound197`, with the
separation hypothesis replaced by explicit `riemannZeta'/riemannZeta` bounds. -/
private theorem wuHux_horizontal_gen {x T B : ℝ} (hx : 2 ≤ x) (hT : 2 ≤ T) (hB : 0 ≤ B)
    (hln : ∀ σ : ℝ, σ ≤ 3 → ∀ y ∈ ({T, -T} : Set ℝ),
      riemannZeta ((σ : ℂ) + y * I) ≠ 0 ∧
        ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖ ≤
          B * Real.log T ^ 2 * (1 + |σ|)) :
    ∀ a : ℝ, a ≤ 0 → ∀ y ∈ ({T, -T} : Set ℝ),
      IntervalIntegrable (fun u : ℝ => fK x ((u : ℂ) + y * I)) volume a
          (1 + 1 / Real.log x) ∧
      ‖∫ u in a..(1 + 1 / Real.log x), fK x ((u : ℂ) + y * I)‖ ≤
        39 * B * (x * Real.log T ^ 2 / T) := by
  have hnegative {a : ℝ} (ha : a ≤ 0) :
      ∫ u in a..0, Real.exp (u / 2) * (1 - u) ≤ 6 := by
    have hd (u : ℝ) : HasDerivAt (fun v : ℝ => (6 - 2 * v) * Real.exp (v / 2))
        (Real.exp (u / 2) * (1 - u)) u := by
      have h1 : HasDerivAt (fun v : ℝ => 6 - 2 * v) (-2) u := by
        convert (hasDerivAt_const u (6 : ℝ)).sub ((hasDerivAt_id u).const_mul 2) using 1
        · funext v
          simp [id]
        · norm_num
      have h2 : HasDerivAt (fun v : ℝ => Real.exp (v / 2)) (Real.exp (u / 2) / 2) u := by
        convert ((hasDerivAt_id u).div_const 2).exp using 1
        · funext v
          simp [id, div_eq_mul_inv]
        · simp [id, div_eq_mul_inv]
      convert h1.mul h2 using 1 <;> ring
    have hi : IntervalIntegrable (fun u : ℝ => Real.exp (u / 2) * (1 - u)) volume a 0 :=
      (by fun_prop : Continuous (fun u : ℝ => Real.exp (u / 2) * (1 - u))).intervalIntegrable _ _
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hi
    rw [heq]
    have hp : 0 ≤ (6 - 2 * a) * Real.exp (a / 2) := mul_nonneg (by linarith) (Real.exp_pos _).le
    norm_num only [mul_zero, sub_zero, zero_div, Real.exp_zero, mul_one]
    linarith
  intro a ha y hy
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hLx : 1 / 2 ≤ Real.log x := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    have := Real.log_two_gt_d9
    linarith
  have hLx0 : 0 < Real.log x := by linarith
  let c : ℝ := 1 + 1 / Real.log x
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hc3 : c ≤ 3 := by
    have hh : 1 / Real.log x ≤ 2 := (div_le_iff₀ hLx0).mpr (by linarith)
    dsimp [c]
    linarith
  have hxc : x ^ c ≤ 3 * x := by
    have heq : x ^ c = x * Real.exp 1 := by
      dsimp [c]
      rw [Real.rpow_add hx0, Real.rpow_one, Real.rpow_def_of_pos hx0]
      congr 1
      rw [mul_one_div_cancel hLx0.ne']
    rw [heq]
    nlinarith [Real.exp_one_lt_three]
  let D : ℝ := B * Real.log T ^ 2 / T
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hyT : |y| = T := by rcases hy with rfl | rfl <;> simp [abs_of_pos hT0]
  have hy0 : y ≠ 0 := by intro hh; rw [hh, abs_zero] at hyT; linarith
  have hbound : ∀ u : ℝ, u ≤ 3 →
      riemannZeta ((u : ℂ) + y * I) ≠ 0 ∧
      ‖deriv riemannZeta ((u : ℂ) + y * I) / riemannZeta ((u : ℂ) + y * I)‖ ≤
        B * Real.log T ^ 2 * (1 + |u|) := by
    intro u hu
    exact hln u hu y hy
  have hpoint {u : ℝ} (hu : u ≤ 3) :
      ‖fK x ((u : ℂ) + y * I)‖ ≤ D * x ^ u * (1 + |u|) := by
    let z : ℂ := (u : ℂ) + y * I
    have hden : T ≤ ‖z‖ := by
      have hh := Complex.abs_im_le_norm z
      simpa [z, hyT] using hh
    have hn := (hbound u hu).2
    change ‖-logDeriv riemannZeta z * (x : ℂ) ^ z / z‖ ≤ _
    rw [norm_div, norm_mul, norm_neg, logDeriv_apply,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hre : z.re = u := by simp [z]
    rw [hre]
    calc
      _ ≤ (B * Real.log T ^ 2 * (1 + |u|)) * x ^ u / ‖z‖ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity)) (norm_nonneg _)
      _ ≤ (B * Real.log T ^ 2 * (1 + |u|)) * x ^ u / T :=
        div_le_div_of_nonneg_left (by positivity) hT0 hden
      _ = _ := by dsimp [D]; ring
  have hcont : ContinuousOn (fun u : ℝ => fK x ((u : ℂ) + y * I)) (Set.Icc a c) := by
    intro u hu
    have hzne := (hbound u (by linarith [hu.2])).1
    have hz0 : (u : ℂ) + y * I ≠ 0 := by
      intro hh
      have hi := congrArg Complex.im hh
      simp at hi
      exact hy0 hi
    have hz1 : (u : ℂ) + y * I ≠ 1 := by
      intro hh
      have hi := congrArg Complex.im hh
      simp at hi
      exact hy0 hi
    have hcA : ContinuousAt (fK x) ((u : ℂ) + y * I) :=
      (perron_integrand_analytic197 hx0 hz0 hz1 hzne).continuousAt
    have hcB : ContinuousAt (fun v : ℝ => (v : ℂ) + y * I) u := by fun_prop
    have hcC : ContinuousAt (fun v : ℝ => fK x ((v : ℂ) + y * I)) u :=
      ContinuousAt.comp (g := fK x) (f := fun v : ℝ => (v : ℂ) + y * I) hcA hcB
    exact hcC.continuousWithinAt
  have hac : a ≤ c := by linarith
  have hint : IntervalIntegrable (fun u : ℝ => fK x ((u : ℂ) + y * I)) volume a c :=
    hcont.intervalIntegrable_of_Icc hac
  refine ⟨hint, ?_⟩
  have hi0 : IntervalIntegrable (fun u : ℝ => fK x ((u : ℂ) + y * I)) volume a 0 :=
    (hcont.mono (Set.Icc_subset_Icc le_rfl hc0.le)).intervalIntegrable_of_Icc ha
  have h0i : IntervalIntegrable (fun u : ℝ => fK x ((u : ℂ) + y * I)) volume 0 c :=
    (hcont.mono (Set.Icc_subset_Icc ha le_rfl)).intervalIntegrable_of_Icc hc0.le
  have hneg : ‖∫ u in a..0, fK x ((u : ℂ) + y * I)‖ ≤ 6 * D := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun u : ℝ => fK x ((u : ℂ) + y * I))
      (g := fun u : ℝ => D * (Real.exp (u / 2) * (1 - u))) ha
      (Filter.Eventually.of_forall (fun u hu => by
        have hu0 : u ≤ 0 := hu.2
        have hxp : x ^ u ≤ Real.exp (u / 2) := by
          rw [Real.rpow_def_of_pos hx0]
          apply Real.exp_le_exp.mpr
          have hmul := mul_le_mul_of_nonpos_right hLx hu0
          nlinarith
        calc
          _ ≤ D * x ^ u * (1 + |u|) := hpoint (by linarith)
          _ = D * (x ^ u * (1 - u)) := by rw [abs_of_nonpos hu0]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxp (by linarith)) hD))
      ((by fun_prop : Continuous (fun u : ℝ => D * (Real.exp (u / 2) * (1 - u)))).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at hh
    exact hh.trans (by have := mul_le_mul_of_nonneg_left (hnegative ha) hD; nlinarith)
  have hpos : ‖∫ u in (0 : ℝ)..c, fK x ((u : ℂ) + y * I)‖ ≤ 36 * D * x := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := c) (C := 12 * D * x) (fun u hu => by
        rw [Set.uIoc_of_le hc0.le] at hu
        have hu0 : 0 ≤ u := hu.1.le
        have hpow : x ^ u ≤ 3 * x :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hu.2).trans hxc
        have hab : 1 + |u| ≤ 4 := by rw [abs_of_nonneg hu0]; linarith [hu.2]
        calc
          _ ≤ D * x ^ u * (1 + |u|) := hpoint (by linarith [hu.2])
          _ ≤ D * (3 * x) * 4 := mul_le_mul (mul_le_mul_of_nonneg_left hpow hD) hab
            (by positivity) (by positivity)
          _ = _ := by ring)
    rw [sub_zero, abs_of_pos hc0] at hh
    exact hh.trans (by have := mul_le_mul_of_nonneg_left hc3 (show 0 ≤ 12 * D * x by positivity); nlinarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi0 h0i]
  have hh := norm_add_le (∫ u in a..0, fK x ((u : ℂ) + y * I))
    (∫ u in (0 : ℝ)..c, fK x ((u : ℂ) + y * I))
  have hscale := mul_le_mul_of_nonneg_left hx hD
  have hsum : ‖(∫ u in a..0, fK x ((u : ℂ) + y * I)) +
      (∫ u in (0 : ℝ)..c, fK x ((u : ℂ) + y * I))‖ ≤ 39 * D * x :=
    hh.trans (by nlinarith)
  convert hsum using 1 <;> dsimp [D] <;> ring

open LeanLab.Routes.Decomp1551a in
/-- The contour shift of `Decomp1529b.contour_shift` with the separation hypothesis replaced by
explicit `riemannZeta'/riemannZeta` bounds on `[-1/2, 2] x {±iT}` (the shape produced by
`PNTPort.ExplicitPsi1.good_height_pm`), uniformly in `x` and `T`. -/
private theorem wuHux_contour_gen :
    ∃ C : ℝ, 0 < C ∧ ∀ {x T B : ℝ}, 2 ≤ x → 5 ≤ T → 0 ≤ B →
      (∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ y ∈ ({T, -T} : Set ℝ),
        riemannZeta ((σ : ℂ) + y * I) ≠ 0 ∧
          ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖ ≤ B * Real.log T ^ 2) →
      ∀ hfin : (zetaZeros T).Finite,
      ‖perronPsi x (1 + 1 / Real.log x) T -
          ((x : ℂ) - ∑ ρ ∈ hfin.toFinset, (zetaMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ
            - Real.log (2 * Real.pi) - (1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ)))‖ ≤
        C * (1 + B) * (x * Real.log T ^ 2 / T) := by
  obtain ⟨Cl, hClpos, hCl⟩ := wuHux_logDeriv_all_gen
  refine ⟨2 * (39 * Cl) + 2, by positivity, ?_⟩
  intro x T B hx hT hB hstrip hfin
  set B' : ℝ := Cl * (1 + B) with hB'def
  have hB'0 : 0 ≤ B' := by rw [hB'def]; positivity
  have hB' : ∀ σ : ℝ, σ ≤ 3 → ∀ y ∈ ({T, -T} : Set ℝ),
      riemannZeta ((σ : ℂ) + y * I) ≠ 0 ∧
        ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖ ≤
          B' * Real.log T ^ 2 * (1 + |σ|) := by
    intro σ hσ y hy
    exact hCl (C₀ := B) (by linarith) hB hstrip σ hσ y hy
  have hhor := wuHux_horizontal_gen (x := x) (T := T) (B := B') hx (by linarith) hB'0 hB'
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx1
  let c : ℝ := 1 + 1 / Real.log x
  have hc : 1 < c := by dsimp [c]; linarith [one_div_pos.mpr hlog]
  have hc3 : c ≤ 3 := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<2) hx
    have : 1/2 ≤ Real.log x := by linarith [Real.log_two_gt_d9]
    have : 1 / Real.log x ≤ 2 := (div_le_iff₀ hlog).mpr (by linarith)
    dsimp [c]; linarith
  let V (a : ℝ) : ℂ := ∫ t in -T..T, fK x ((a:ℂ)+t*I)
  let H (a b y : ℝ) : ℂ := ∫ u in a..b, fK x ((u:ℂ)+y*I)
  let r : ℂ := 1/(2*Real.pi)
  let s : ℂ := 1/(2*Real.pi*I)
  let Q : ℂ := (x:ℂ) - ∑ ρ ∈ hfin.toFinset, (zetaMult ρ:ℂ)*(x:ℂ)^ρ/ρ - Real.log (2*Real.pi)
  have hbound : ∀ u : ℝ, u ≤ 3 → ∀ y ∈ ({T,-T}:Set ℝ), riemannZeta ((u:ℂ)+y*I) ≠ 0 := by
    intro u hu y hy
    exact (hB' u hu y hy).1
  have hbd : ∀z ∈ RectangleBorder ⟨-1/2,-T⟩ ⟨c,T⟩, riemannZeta z ≠ 0 := by
    intro z hz
    have hzR := rectangleBorder_subset_rectangle _ _ hz
    have hmem := (LeanLab.PNTPort.ExplicitPsi1.mem_rect
      (by linarith : (-1/2:ℝ) ≤ c) hT0.le).mp hzR
    rcases LeanLab.PNTPort.ExplicitPsi1.border_cases hz with h | h | h | h
    · have he : z = (z.re:ℂ)+(-T:ℝ)*I := by apply Complex.ext <;> simp [h]
      rw [he]; exact hbound z.re (by linarith [hmem.1.2]) (-T) (by simp)
    · have he : z = (-1/2:ℂ)+z.im*I := by apply Complex.ext <;> simp [h]
      rw [he]; simpa using LeanLab.PNTPort.ZetaZeros.zeta_left_ne z.im
    · have he : z = (z.re:ℂ)+T*I := by apply Complex.ext <;> simp [h]
      rw [he]; exact hbound z.re (by linarith [hmem.1.2]) T (by simp)
    · exact riemannZeta_ne_zero_of_one_lt_re (by linarith)
  have hcentral : RectangleIntegral' (fK x) ⟨-1/2,-T⟩ ⟨c,T⟩ = Q := by
    have hrect := perron_rect_explicit197 hx0 hc hT0 hbd
    have hset : (LeanLab.PNTPort.ExplicitPsi1.zeros_rect_finite c T).toFinset =
        hfin.toFinset := by
      ext z
      simp only [Set.Finite.mem_toFinset]
      rw [perron_zeros_rect197 hc hT0.le]
    rw [hset] at hrect
    rw [hrect]
    dsimp [Q]
    simp only [zetaMult, mul_div_assoc]
    ring
  have hr : ‖r‖ ≤ 1 := by
    norm_num [r, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    simpa [mul_inv, mul_comm] using (inv_le_one₀ (by positivity : (0:ℝ) < 2 * Real.pi)).mpr
      (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
  have hs : ‖s‖ ≤ 1 := by
    have he : s = r / I := by dsimp [r,s]; field_simp
    rw [he, norm_div, norm_I, div_one]
    exact hr
  have hP : perronPsi x c T = r * V c := perronPsi_eq_logDeriv197 hc
  have hK : ∀ K : ℕ, 1 ≤ K →
      ‖perronPsi x c T - (Q + (TrivU x K:ℂ))‖ ≤
        ‖V (-2*(K:ℝ)-1/2)‖ + 2*(39*B')*(x*Real.log T^2/T) := by
    intro K hK
    let a : ℝ := -2*(K:ℝ)-1/2
    have ha : a ≤ 0 := by dsimp [a]; have := Nat.cast_nonneg (α:=ℝ) K; linarith
    have hi (y:ℝ) (hy:y∈({T,-T}:Set ℝ)) := (hhor a ha y hy).1
    have hi0 (y:ℝ) (hy:y∈({T,-T}:Set ℝ)) := (hhor (-1/2) (by norm_num) y hy).1
    have hadj (y:ℝ) (hy:y∈({T,-T}:Set ℝ)) : H a (-1/2) y + H (-1/2) c y = H a c y := by
      exact intervalIntegral.integral_add_adjacent_intervals ((hi y hy).trans (hi0 y hy).symm) (hi0 y hy)
    have hl := perron_rect_left197 hx0 hK hT0
    rw [perron_triv_sum197] at hl
    rw [perron_rect_decomp197] at hl hcentral
    change r*(V (-1/2)-V a)+s*(H a (-1/2) (-T)-H a (-1/2) T) = _ at hl
    change r*(V c-V (-1/2))+s*(H (-1/2) c (-T)-H (-1/2) c T) = Q at hcentral
    have heq : perronPsi x c T - (Q+(TrivU x K:ℂ)) =
        r*V a-s*(H a c (-T)-H a c T) := by
      rw [hP]
      linear_combination hcentral + hl - s*(hadj (-T) (by simp)) + s*(hadj T (by simp))
    rw [heq]
    calc
      _ ≤ ‖r*V a‖ + ‖s*(H a c (-T)-H a c T)‖ := norm_sub_le _ _
      _ ≤ ‖V a‖ + (‖H a c (-T)‖+‖H a c T‖) := by
        rw [norm_mul,norm_mul]
        exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hr)
          ((mul_le_of_le_one_left (norm_nonneg _) hs).trans (norm_sub_le _ _))
      _ ≤ _ := by
        have h1 := (hhor a ha (-T) (by simp)).2
        have h2 := (hhor a ha T (by simp)).2
        change ‖H a c (-T)‖ ≤ _ at h1
        change ‖H a c T‖ ≤ _ at h2
        linarith
  have hU : Tendsto (fun K:ℕ => (TrivU x K:ℂ)) atTop (nhds (TrivInf x:ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (trivU_tendsto x hx1)
  have hleft := perron_left_edge_limit197 hx1 hT0
  have hlim1 : Tendsto (fun K:ℕ => ‖perronPsi x c T - (Q+(TrivU x K:ℂ))‖) atTop
      (nhds ‖perronPsi x c T - (Q+(TrivInf x:ℂ))‖) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.add hU)).norm
  have hlim2 : Tendsto (fun K:ℕ => ‖V (-2*(K:ℝ)-1/2)‖ + 2*(39*B')*(x*Real.log T^2/T)) atTop
      (nhds (0 + 2*(39*B')*(x*Real.log T^2/T))) := by
    simpa only [norm_zero] using hleft.norm.add_const (2*(39*B')*(x*Real.log T^2/T))
  have hfinal : ‖perronPsi x c T - (Q+(TrivInf x:ℂ))‖ ≤ 0 + 2*(39*B')*(x*Real.log T^2/T) :=
    le_of_tendsto_of_tendsto hlim1 hlim2 (Filter.eventually_atTop.2 ⟨1,hK⟩)
  have hconst : 2 * (39 * B') * (x * Real.log T ^ 2 / T) ≤
      (2 * (39 * Cl) + 2) * (1 + B) * (x * Real.log T ^ 2 / T) := by
    have h0 : 0 ≤ x * Real.log T ^ 2 / T := by positivity
    have h1 : B' = Cl * (1 + B) := hB'def
    have h2 : 2 * (39 * B') ≤ (2 * (39 * Cl) + 2) * (1 + B) := by
      rw [h1]; nlinarith [hClpos.le, hB, mul_nonneg hClpos.le hB]
    exact mul_le_mul_of_nonneg_right h2 h0
  have hfin2 : ‖perronPsi x c T - (Q+(TrivInf x:ℂ))‖ ≤
      2 * (39 * B') * (x * Real.log T ^ 2 / T) := by
    simpa using hfinal
  exact (hfin2.trans hconst) |> fun h => by
    simpa [c,Q,TrivInf,zpow_neg,sub_eq_add_neg, mul_assoc] using h

/-- The sharp truncated explicit formula for `riemannZeta` at a good height, valid at **every** height
`5 <= T` (the `T <= x` restriction of `Decomp1529b2.explicit_formula_good266` is dropped: there it
only compared `log T` with `log x`). -/
private theorem wuHux_explicit_gen :
    ∃ A : ℝ, 0 < A ∧ ∀ {x T B : ℝ}, 2 ≤ x → 5 ≤ T → 0 ≤ B →
      (∀ n : ℕ, (n : ℝ) ≠ x) →
      (∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ y ∈ ({T, -T} : Set ℝ),
        riemannZeta ((σ : ℂ) + y * I) ≠ 0 ∧
          ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖ ≤ B * Real.log T ^ 2) →
      ∀ hfin : (zetaZeros T).Finite,
      ‖(Chebyshev.psi x : ℂ) - x +
          ∑ ρ ∈ hfin.toFinset, (zetaMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
        A * (1 + B) * (x * Real.log x ^ 2 / T + Real.log x + x * Real.log T ^ 2 / T) := by
  obtain ⟨C, hCpos, hcont⟩ := wuHux_contour_gen
  refine ⟨432 + 2 * C + 2 * (|Real.log (2 * Real.pi)| + 1) + 1, by positivity, ?_⟩
  intro x T B hx hT hB hxn hstrip hfin
  set K : ℝ := |Real.log (2 * Real.pi)| + 1 with hKdef
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  set a : ℝ := x * Real.log x ^ 2 / T with hadef
  set b : ℝ := Real.log x with hbdef
  set cc : ℝ := x * Real.log T ^ 2 / T with hccdef
  have ha0 : 0 ≤ a := by rw [hadef]; exact div_nonneg (by positivity) hT0.le
  have hb0 : 0 ≤ b := by rw [hbdef]; linarith [Real.log_pos (by linarith : (1:ℝ) < x)]
  have hc0 : 0 ≤ cc := by rw [hccdef]; exact div_nonneg (by positivity) hT0.le
  have hsum0 : 0 ≤ a + b + cc := by linarith
  have hbhalf : (1 / 2 : ℝ) ≤ b := by
    rw [hbdef]
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    linarith [Real.log_two_gt_d9]
  have hper := perron_error_arbitrary266 (x := x) (T := T) hx (by linarith) hxn
  have hcontb := hcont hx hT hB hstrip hfin
  have hw : 1 / 2 ≤ 1 - x ^ (-2 : ℤ) := by
    have hs : 2 ≤ x ^ 2 := by nlinarith
    have hi : (x ^ 2)⁻¹ ≤ (2 : ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hs
    simp only [zpow_neg, zpow_ofNat] at *
    norm_num at hi
    linarith
  have hw1 : 1 - x ^ (-2 : ℤ) ≤ 1 := by
    have : 0 ≤ x ^ (-2 : ℤ) := by positivity
    linarith
  have hcorr : |Real.log (1 - x ^ (-2 : ℤ))| ≤ 1 := by
    have hlo := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 - x ^ (-2 : ℤ))
    have hi : (1 - x ^ (-2 : ℤ))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hw
    have hhi := Real.log_nonpos (by linarith : 0 ≤ 1 - x ^ (-2 : ℤ)) hw1
    rw [abs_of_nonpos hhi]
    norm_num only [one_div, inv_inv] at hi
    linarith
  have hcorrection : ‖(Real.log (2 * Real.pi) : ℂ) +
      (1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ))‖ ≤ K := by
    rw [hKdef]
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖(1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ))‖ ≤ 1 / 2 := by
      have hval : ‖(1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ))‖ =
          (1 / 2) * |Real.log (1 - x ^ (-2 : ℤ))| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        norm_num
      rw [hval]
      nlinarith [hcorr]
    have h1 : ‖(Real.log (2 * Real.pi) : ℂ)‖ = |Real.log (2 * Real.pi)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h1]
    linarith
  set Z : ℂ := ∑ ρ ∈ hfin.toFinset, (zetaMult ρ : ℂ) * (x : ℂ) ^ ρ / ρ with hZdef
  have heq : (Chebyshev.psi x : ℂ) - x + Z =
      ((Chebyshev.psi x : ℂ) - perronPsi x (1 + 1 / Real.log x) T) +
        (perronPsi x (1 + 1 / Real.log x) T -
          ((x : ℂ) - Z - Real.log (2 * Real.pi) -
            (1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ)))) -
        ((Real.log (2 * Real.pi) : ℂ) + (1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ))) := by
    ring
  -- the arithmetic bookkeeping
  set A : ℝ := 432 + 2 * C + 2 * K + 1 with hAdef
  have hA432 : (432 : ℝ) ≤ A := by rw [hAdef]; nlinarith [hCpos.le, hK0]
  have hAC : C ≤ A := by rw [hAdef]; nlinarith [hCpos.le, hK0]
  have hA2K : 2 * K ≤ A := by rw [hAdef]; nlinarith [hCpos.le, hK0]
  have hA0 : 0 ≤ A := by linarith
  have hB0 : 0 ≤ 1 + B := by linarith
  have hAB : (1 / 2 : ℝ) ≤ (1 + B) * (a + b + cc) := by
    have h1 : (1 : ℝ) ≤ 1 + B := by linarith
    have h2 : (1 / 2 : ℝ) ≤ a + b + cc := by linarith
    calc (1 / 2 : ℝ) = 1 * (1 / 2) := by ring
      _ ≤ (1 + B) * (a + b + cc) := mul_le_mul h1 h2 (by norm_num) (by linarith)
  have htotal : 432 * (a + b) + C * (1 + B) * cc + K ≤ A * (1 + B) * (a + b + cc) := by
    have h1B : (1 : ℝ) ≤ 1 + B := by linarith
    have e1 : 432 * (a + b) ≤ 432 * (1 + B) * (a + b + cc) := by
      have h : a + b ≤ a + b + cc := by linarith
      have h2 : 432 * (a + b) ≤ 432 * (a + b + cc) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
      have h3 : 432 * (a + b + cc) ≤ 432 * (1 + B) * (a + b + cc) := by
        have h4 : (432 : ℝ) ≤ 432 * (1 + B) := by nlinarith
        calc 432 * (a + b + cc) ≤ (432 * (1 + B)) * (a + b + cc) :=
              mul_le_mul_of_nonneg_right h4 hsum0
          _ = 432 * (1 + B) * (a + b + cc) := by ring
      linarith
    have e2 : C * (1 + B) * cc ≤ C * (1 + B) * (a + b + cc) := by
      have h : cc ≤ a + b + cc := by linarith
      apply mul_le_mul_of_nonneg_left h
      positivity
    have e3 : K ≤ 2 * K * (1 + B) * (a + b + cc) := by
      have h2 : (1 : ℝ) ≤ 2 * (1 + B) * (a + b + cc) := by
        have h3 : (1 / 2 : ℝ) ≤ a + b + cc := by linarith
        nlinarith [hB0, h3]
      calc K ≤ K * 1 := le_of_eq (mul_one K).symm
        _ ≤ K * (2 * (1 + B) * (a + b + cc)) := mul_le_mul_of_nonneg_left h2 hK0
        _ = 2 * K * (1 + B) * (a + b + cc) := by ring
    have hsum : 432 * (1 + B) * (a + b + cc) + C * (1 + B) * (a + b + cc) +
        2 * K * (1 + B) * (a + b + cc) =
        (432 + C + 2 * K) * (1 + B) * (a + b + cc) := by ring
    have hle : (432 + C + 2 * K) * (1 + B) * (a + b + cc) ≤
        A * (1 + B) * (a + b + cc) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      apply mul_le_mul_of_nonneg_right _ hB0
      rw [hAdef]; linarith
    linarith [e1, e2, e3, hsum, hle]
  set T1 : ℂ := (Chebyshev.psi x : ℂ) - perronPsi x (1 + 1 / Real.log x) T with hT1
  set T2 : ℂ := perronPsi x (1 + 1 / Real.log x) T -
    ((x : ℂ) - Z - Real.log (2 * Real.pi) - (1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ))) with hT2
  set T3 : ℂ := (Real.log (2 * Real.pi) : ℂ) + (1 / 2 : ℂ) * Real.log (1 - x ^ (-2 : ℤ)) with hT3
  have hper1 : ‖T1‖ ≤ 432 * (a + b) := by
    have h1 : 432 * (x * Real.log x ^ 2 / T + Real.log x) = 432 * (a + b) := by
      rw [hadef, hbdef]
    rw [h1] at hper
    simpa [hT1] using hper
  have hcont1 : ‖T2‖ ≤ C * (1 + B) * cc := by
    have h2 : C * (1 + B) * (x * Real.log T ^ 2 / T) = C * (1 + B) * cc := by rw [hccdef]
    rw [h2] at hcontb
    simpa [hT2] using hcontb
  have hcorr1 : ‖T3‖ ≤ K := by simpa [hT3] using hcorrection
  have hgoal : A * (1 + B) * (x * Real.log x ^ 2 / T + Real.log x + x * Real.log T ^ 2 / T)
      = A * (1 + B) * (a + b + cc) := by rw [hadef, hbdef, hccdef]
  rw [heq, hgoal]
  have hstep : ‖T1 + T2 - T3‖ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ := by
    refine (norm_sub_le _ _).trans ?_
    exact add_le_add (norm_add_le _ _) le_rfl
  exact hstep.trans (by linarith [hper1, hcont1, hcorr1, htotal])

private lemma sum_union_le_pair {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h0 : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

private lemma zero_term_norm_le {X T : ℝ} (hX : 1 ≤ X) (hT : 0 < T) {ρ : ℂ}
    (hre : ρ.re < 1) (him : T ≤ |ρ.im|) (m : ℕ) :
    ‖(m : ℂ) * (X : ℂ) ^ ρ / ρ‖ ≤ (m : ℝ) * X / T := by
  have hXpos : 0 < X := by linarith
  have hρne : ρ ≠ 0 := by
    intro h
    rw [h] at him
    simp at him
    linarith
  rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hXpos ρ, Complex.norm_natCast]
  have hle : X ^ ρ.re ≤ X := by
    simpa using Real.rpow_le_rpow_of_exponent_le hX (le_of_lt hre)
  have h1 : (m : ℝ) * X ^ ρ.re / ‖ρ‖ ≤ (m : ℝ) * X / ‖ρ‖ := by
    gcongr
  have h2 : (m : ℝ) * X / ‖ρ‖ ≤ (m : ℝ) * X / T := by
    apply div_le_div_of_nonneg_left (by positivity)
    · exact hT
    · exact him.trans (Complex.abs_im_le_norm ρ)
  exact h1.trans h2

private lemma sum_extra_le (Cz : ℝ) (hCz : 0 < Cz)
    (hz : ∀ t : ℝ, 3 ≤ |t| → ∃ hfin : (LeanLab.PNTPort.ZetaZeros.ZA t).Finite,
      ∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ Cz * Real.log |t|)
    (T : ℝ) (hT : 5 ≤ T) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, riemannZeta ρ = 0 ∧ T < |ρ.im| ∧ |ρ.im| ≤ T + 1) :
    ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ 8 * Cz * Real.log T := by
  have h1 : 3 ≤ |T + 1 / 5| := by rw [abs_of_nonneg (by linarith)]; linarith
  have h2 : 3 ≤ |T + 3 / 5| := by rw [abs_of_nonneg (by linarith)]; linarith
  have h3 : 3 ≤ |-(T + 1 / 5)| := by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
  have h4 : 3 ≤ |-(T + 3 / 5)| := by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
  obtain ⟨hf1, hb1⟩ := hz (T + 1 / 5) h1
  obtain ⟨hf2, hb2⟩ := hz (T + 3 / 5) h2
  obtain ⟨hf3, hb3⟩ := hz (-(T + 1 / 5)) h3
  obtain ⟨hf4, hb4⟩ := hz (-(T + 3 / 5)) h4
  have hcov : ∀ ρ, ρ ∈ S → ρ ∈ (hf1.toFinset ∪ hf2.toFinset) ∪ (hf3.toFinset ∪ hf4.toFinset) := by
    intro ρ hρ
    obtain ⟨hz0, hgt, hle⟩ := hS ρ hρ
    simp only [Finset.mem_union]
    rcases lt_or_ge ρ.im 0 with hneg | hpos
    · rw [abs_of_neg hneg] at hgt hle
      rcases le_total (-ρ.im) (T + 3 / 5) with hA | hA
      · right; left
        rw [Set.Finite.mem_toFinset]
        refine ⟨hz0, ?_⟩
        rw [abs_le]; constructor <;> linarith
      · right; right
        rw [Set.Finite.mem_toFinset]
        refine ⟨hz0, ?_⟩
        rw [abs_le]; constructor <;> linarith
    · rw [abs_of_nonneg hpos] at hgt hle
      rcases le_total ρ.im (T + 3 / 5) with hA | hA
      · left; left
        rw [Set.Finite.mem_toFinset]
        refine ⟨hz0, ?_⟩
        rw [abs_le]; constructor <;> linarith
      · left; right
        rw [Set.Finite.mem_toFinset]
        refine ⟨hz0, ?_⟩
        rw [abs_le]; constructor <;> linarith
  have hsum_sub : ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
      ∑ ρ ∈ (hf1.toFinset ∪ hf2.toFinset) ∪ (hf3.toFinset ∪ hf4.toFinset),
        (analyticOrderNatAt riemannZeta ρ : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hcov (fun x _ _ => Nat.cast_nonneg _)
  have hU1 := sum_union_le_pair (hf1.toFinset ∪ hf2.toFinset) (hf3.toFinset ∪ hf4.toFinset)
    (fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ)) (fun x => Nat.cast_nonneg _)
  have hU2 := sum_union_le_pair hf1.toFinset hf2.toFinset
    (fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ)) (fun x => Nat.cast_nonneg _)
  have hU3 := sum_union_le_pair hf3.toFinset hf4.toFinset
    (fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ)) (fun x => Nat.cast_nonneg _)
  have hl1 : Real.log |T + 1 / 5| ≤ Real.log (T + 1) := by
    apply Real.log_le_log (abs_pos.mpr (by linarith)) ?_
    rw [abs_of_nonneg (by linarith)]; linarith
  have hl2 : Real.log |T + 3 / 5| ≤ Real.log (T + 1) := by
    apply Real.log_le_log (abs_pos.mpr (by linarith)) ?_
    rw [abs_of_nonneg (by linarith)]; linarith
  have hl3 : Real.log |-(T + 1 / 5)| ≤ Real.log (T + 1) := by
    apply Real.log_le_log (abs_pos.mpr (by linarith)) ?_
    rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
  have hl4 : Real.log |-(T + 3 / 5)| ≤ Real.log (T + 1) := by
    apply Real.log_le_log (abs_pos.mpr (by linarith)) ?_
    rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
  have hkey : Real.log (T + 1) ≤ 2 * Real.log T := by
    have h2T : T + 1 ≤ 2 * T := by linarith
    have h := Real.log_le_log (by linarith) h2T
    rw [Real.log_mul (by norm_num) (by linarith)] at h
    have hl2' : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have e1 : Cz * Real.log |T + 1 / 5| ≤ 2 * Cz * Real.log T := by
    have := mul_le_mul_of_nonneg_left (hl1.trans hkey) hCz.le
    linarith
  have e2 : Cz * Real.log |T + 3 / 5| ≤ 2 * Cz * Real.log T := by
    have := mul_le_mul_of_nonneg_left (hl2.trans hkey) hCz.le
    linarith
  have e3 : Cz * Real.log |-(T + 1 / 5)| ≤ 2 * Cz * Real.log T := by
    have := mul_le_mul_of_nonneg_left (hl3.trans hkey) hCz.le
    linarith
  have e4 : Cz * Real.log |-(T + 3 / 5)| ≤ 2 * Cz * Real.log T := by
    have := mul_le_mul_of_nonneg_left (hl4.trans hkey) hCz.le
    linarith
  linarith [hsum_sub, hU1, hU2, hU3, hb1, hb2, hb3, hb4, e1, e2, e3, e4]

private lemma coef_bound_6_8 (A Cg K0 Cz : ℝ) (hA : 0 < A) (hCg : 0 < Cg) (hK0 : 0 < K0)
    (hCz : 0 < Cz) :
    A * (1 + Cg) * 6 + 8 * Cz ≤ 1000 * (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1) := by
  have h0A : (0:ℝ) ≤ A + 1 := by linarith
  have h0Cg : (0:ℝ) ≤ 1 + Cg := by linarith
  have h0K : (0:ℝ) ≤ K0 + 1 := by linarith
  have h0C : (0:ℝ) ≤ Cz + 1 := by linarith
  have hA1n : (1:ℝ) ≤ A + 1 := by linarith
  have hCg1n : (1:ℝ) ≤ 1 + Cg := by linarith
  have hK01n : (1:ℝ) ≤ K0 + 1 := by linarith
  have hCz1n : (1:ℝ) ≤ Cz + 1 := by linarith
  have h12 : (1:ℝ) ≤ (A + 1) * (1 + Cg) := by
    have := mul_le_mul hA1n hCg1n (by norm_num : (0:ℝ) ≤ 1) h0A
    simpa using this
  have h123 : (1:ℝ) ≤ (A + 1) * (1 + Cg) * (K0 + 1) := by
    have h0 : (0:ℝ) ≤ (A + 1) * (1 + Cg) := by positivity
    have := mul_le_mul h12 hK01n (by norm_num : (0:ℝ) ≤ 1) h0
    simpa using this
  have h34 : (1:ℝ) ≤ (K0 + 1) * (Cz + 1) := by
    have := mul_le_mul hK01n hCz1n (by norm_num : (0:ℝ) ≤ 1) h0K
    simpa using this
  have hbig : (0:ℝ) ≤ (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1) := by positivity
  have ht1 : A * (1 + Cg) * 6 ≤ 6 * ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1)) := by
    have ha : A * (1 + Cg) ≤ (A + 1) * (1 + Cg) := by
      have hh := mul_le_mul_of_nonneg_right (by linarith : A ≤ A + 1) h0Cg
      simpa using hh
    have hb : (A + 1) * (1 + Cg) ≤ (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1) := by
      have hh := mul_le_mul_of_nonneg_left h34 (by positivity : (0:ℝ) ≤ (A + 1) * (1 + Cg))
      have e : (A + 1) * (1 + Cg) * ((K0 + 1) * (Cz + 1))
          = (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1) := by ring
      rw [e] at hh
      simpa using hh
    calc A * (1 + Cg) * 6 ≤ ((A + 1) * (1 + Cg)) * 6 := by linarith
      _ ≤ ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1)) * 6 :=
          mul_le_mul_of_nonneg_right hb (by norm_num)
      _ = 6 * ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1)) := by ring
  have ht2 : 8 * Cz ≤ 8 * ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1)) := by
    have ha : Cz ≤ Cz + 1 := by linarith
    have hb : (Cz + 1) ≤ (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1) := by
      have hh := mul_le_mul_of_nonneg_left h123 (by linarith : (0:ℝ) ≤ Cz + 1)
      have e : (Cz + 1) * ((A + 1) * (1 + Cg) * (K0 + 1))
          = (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1) := by ring
      rw [e] at hh
      simpa using hh
    calc 8 * Cz ≤ 8 * (Cz + 1) := by linarith
      _ ≤ 8 * ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1)) :=
          mul_le_mul_of_nonneg_left hb (by norm_num)
  have hlast : 6 * ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1)) +
      8 * ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1)) ≤
      1000 * (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1) := by
    have he : 6 * ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1)) +
        8 * ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1))
        = 14 * ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1)) := by ring
    rw [he]
    calc (14 : ℝ) * ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1))
        ≤ 1000 * ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1)) :=
          mul_le_mul_of_nonneg_right (by norm_num) hbig
      _ = 1000 * (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1) := by ring
  linarith [ht1, ht2, hlast]

private lemma coef_bound_100_75 (A Cg K0 Cz : ℝ) (hA : 0 < A) (hCg : 0 < Cg) (hK0 : 0 < K0)
    (hCz : 0 < Cz) :
    A * (1 + Cg) * 100 + 75 * K0 ≤ 1000 * (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1) := by
  have h0A : (0:ℝ) ≤ A + 1 := by linarith
  have h0Cg : (0:ℝ) ≤ 1 + Cg := by linarith
  have h0K : (0:ℝ) ≤ K0 + 1 := by linarith
  have h0C : (0:ℝ) ≤ Cz + 1 := by linarith
  have hA1n : (1:ℝ) ≤ A + 1 := by linarith
  have hCg1n : (1:ℝ) ≤ 1 + Cg := by linarith
  have hK01n : (1:ℝ) ≤ K0 + 1 := by linarith
  have hCz1n : (1:ℝ) ≤ Cz + 1 := by linarith
  have h12 : (1:ℝ) ≤ (A + 1) * (1 + Cg) := by
    have := mul_le_mul hA1n hCg1n (by norm_num : (0:ℝ) ≤ 1) h0A
    simpa using this
  have hbig : (0:ℝ) ≤ (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1) := by positivity
  have ht1 : A * (1 + Cg) * 100 ≤ 100 * ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1)) := by
    have ha : A * (1 + Cg) ≤ (A + 1) * (1 + Cg) := by
      have hh := mul_le_mul_of_nonneg_right (by linarith : A ≤ A + 1) h0Cg
      simpa using hh
    have hb : (A + 1) * (1 + Cg) ≤ (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1) := by
      have hh := mul_le_mul_of_nonneg_left hbig (by positivity : (0:ℝ) ≤ (A + 1) * (1 + Cg))
      -- (A+1)(1+Cg) ≤ (A+1)(1+Cg) * ((A+1)(1+Cg)(K0+1)(Cz+1)): too weak, redo with fresh
      have h34 : (1:ℝ) ≤ (K0 + 1) * (Cz + 1) := by
        have := mul_le_mul hK01n hCz1n (by norm_num : (0:ℝ) ≤ 1) h0K
        simpa using this
      have hh2 := mul_le_mul_of_nonneg_left h34 (by positivity : (0:ℝ) ≤ (A + 1) * (1 + Cg))
      have e : (A + 1) * (1 + Cg) * ((K0 + 1) * (Cz + 1))
          = (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1) := by ring
      rw [e] at hh2
      simpa using hh2
    calc A * (1 + Cg) * 100 ≤ ((A + 1) * (1 + Cg)) * 100 := by linarith
      _ ≤ ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1)) * 100 :=
          mul_le_mul_of_nonneg_right hb (by norm_num)
      _ = 100 * ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1)) := by ring
  have ht2 : 75 * K0 ≤ 75 * ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1)) := by
    have ha : K0 ≤ K0 + 1 := by linarith
    have hb : (K0 + 1) ≤ (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1) := by
      have hh := mul_le_mul_of_nonneg_left h12 (by linarith : (0:ℝ) ≤ K0 + 1)
      have hh2 : (K0 + 1) ≤ (K0 + 1) * ((A + 1) * (1 + Cg)) := by simpa using hh
      have hh3 := mul_le_mul_of_nonneg_left hCz1n
        (by positivity : (0:ℝ) ≤ (K0 + 1) * ((A + 1) * (1 + Cg)))
      have hh4 : (K0 + 1) * ((A + 1) * (1 + Cg)) ≤
          (K0 + 1) * ((A + 1) * (1 + Cg)) * (Cz + 1) := by simpa using hh3
      have e : (K0 + 1) * ((A + 1) * (1 + Cg)) * (Cz + 1)
          = (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1) := by ring
      rw [e] at hh4
      exact le_trans hh2 hh4
    calc 75 * K0 ≤ 75 * (K0 + 1) := by linarith
      _ ≤ 75 * ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1)) :=
          mul_le_mul_of_nonneg_left hb (by norm_num)
  have hlast : 100 * ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1)) +
      75 * ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1)) ≤
      1000 * (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1) := by
    have he : 100 * ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1)) +
        75 * ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1))
        = 175 * ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1)) := by ring
    rw [he]
    calc (175 : ℝ) * ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1))
        ≤ 1000 * ((A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1)) :=
          mul_le_mul_of_nonneg_right (by norm_num) hbig
      _ = 1000 * (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1) := by ring
  linarith [ht1, ht2, hlast]

private theorem explicit_bound_nonint :
    ∃ K : ℝ, 0 < K ∧ ∀ X T : ℝ, 2 ≤ X → 2 ≤ T → T ≤ X →
      (∀ n : ℕ, (n : ℝ) ≠ X) →
      ‖(Chebyshev.psi X : ℂ) - (X : ℂ) + ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
          (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ‖ ≤
        K * X * Real.log X ^ 2 / T := by
  obtain ⟨Cg, hCgpos, hgood⟩ := LeanLab.PNTPort.ExplicitPsi1.good_height_pm
  obtain ⟨A, hApos, hgen⟩ := wuHux_explicit_gen
  obtain ⟨Cz, hCzpos, hzcount⟩ := LeanLab.PNTPort.ZetaZeros.zero_count
  obtain ⟨K0, hK0pos, hzsum⟩ := leaf_wuHux_zero_count
  refine ⟨1000 * (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1), by positivity, ?_⟩
  intro X T hX2 hT2 hTX hnn
  have hTpos : (0 : ℝ) < T := by linarith
  have hXpos : (0 : ℝ) < X := by linarith
  have hlogX2 : (48 / 100 : ℝ) ≤ Real.log X ^ 2 := by
    have h := Real.log_two_gt_d9
    have h1 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
    have h2 : (0 : ℝ) ≤ Real.log 2 := by nlinarith [Real.log_two_gt_d9]
    nlinarith
  have hpXlog : 0 ≤ X * Real.log X ^ 2 := by nlinarith [sq_nonneg (Real.log X), hXpos]
  have hc_nonneg : 0 ≤ X * Real.log X ^ 2 / T := by positivity
  -- general pattern: a good height H ≥ 5 with strip bound Cg log² H and truncation set sH
  by_cases hT5 : 5 ≤ T
  · -- case T ≥ 5
    obtain ⟨T', hT'I, hstrip⟩ := hgood T hT5
    have hT'T : T ≤ T' := hT'I.1
    have hT'le : T' ≤ T + 1 := hT'I.2
    have hstrip' : ∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ y ∈ ({T', -T'} : Set ℝ),
        riemannZeta ((σ : ℂ) + y * I) ≠ 0 ∧
          ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖ ≤
            Cg * Real.log T' ^ 2 := by
      intro σ hσ y hy
      obtain ⟨hne, hb⟩ := hstrip σ hσ y hy
      refine ⟨hne, ?_⟩
      have hlT : Real.log T ≤ Real.log T' := Real.log_le_log (by linarith) hT'T
      have h0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
      exact le_trans hb (mul_le_mul_of_nonneg_left (by nlinarith) hCgpos.le)
    have hfin' : (zetaZeros T').Finite := by
      simpa [LeanLab.DERZ1997.Decomp1529a.zetaZeros] using wuHux_zeros_finite T'
    have hmain := hgen (x := X) (T := T') (B := Cg) (by linarith) (by linarith) hCgpos.le hnn hstrip' hfin'
    have hmain' : ‖(Chebyshev.psi X : ℂ) - (X : ℂ) +
        ∑ ρ ∈ hfin'.toFinset, (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ‖ ≤
        A * (1 + Cg) * (X * Real.log X ^ 2 / T' + Real.log X + X * Real.log T' ^ 2 / T') := by
      simpa only [zetaMult] using hmain
    set s : Finset ℂ := (wuHux_zeros_finite T).toFinset with hsedef
    have hsub : s ⊆ hfin'.toFinset := by
      intro ρ hρ
      rw [hsedef] at hρ
      rw [Set.Finite.mem_toFinset] at hρ
      rw [Set.Finite.mem_toFinset]
      exact ⟨hρ.1, hρ.2.1, hρ.2.2.1, le_trans hρ.2.2.2 hT'T⟩
    have hExtraSet : ∀ ρ ∈ hfin'.toFinset \ s, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        T < |ρ.im| ∧ |ρ.im| ≤ T + 1 := by
      intro ρ hρ
      rw [Finset.mem_sdiff] at hρ
      obtain ⟨h1, h2⟩ := hρ
      rw [Set.Finite.mem_toFinset] at h1
      have hnot : ¬ (|ρ.im| ≤ T) := by
        intro hle
        apply h2
        rw [hsedef]
        rw [Set.Finite.mem_toFinset]
        exact ⟨h1.1, h1.2.1, h1.2.2.1, hle⟩
      exact ⟨h1.1, h1.2.1, h1.2.2.1, lt_of_not_ge hnot, by linarith [h1.2.2.2]⟩
    have hExtraNorm : ‖∑ ρ ∈ hfin'.toFinset \ s,
        (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ‖ ≤
        (X / T) * (8 * Cz * Real.log T) := by
      calc ‖∑ ρ ∈ hfin'.toFinset \ s, (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ‖
          ≤ ∑ ρ ∈ hfin'.toFinset \ s, ‖(analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ‖ :=
            norm_sum_le _ _
        _ ≤ ∑ ρ ∈ hfin'.toFinset \ s, (analyticOrderNatAt riemannZeta ρ : ℝ) * X / T := by
            apply Finset.sum_le_sum
            intro ρ hρ
            obtain ⟨hz0, hre0, hre1, hgt, hle⟩ := hExtraSet ρ hρ
            exact zero_term_norm_le (by linarith) hTpos hre1 (le_of_lt hgt) _
        _ = (X / T) * ∑ ρ ∈ hfin'.toFinset \ s, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ρ _
            ring
        _ ≤ (X / T) * (8 * Cz * Real.log T) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact sum_extra_le Cz hCzpos hzcount T hT5 _ (fun ρ hρ =>
              let h := hExtraSet ρ hρ; ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩)
    have hsd := Finset.sum_sdiff hsub (f := fun ρ =>
      (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ)
    have htri : ‖(Chebyshev.psi X : ℂ) - (X : ℂ) + ∑ ρ ∈ s,
          (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ‖ ≤
        ‖(Chebyshev.psi X : ℂ) - (X : ℂ) + ∑ ρ ∈ hfin'.toFinset,
          (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ‖ +
        ‖∑ ρ ∈ hfin'.toFinset \ s,
          (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ‖ := by
      have heq : (Chebyshev.psi X : ℂ) - (X : ℂ) + ∑ ρ ∈ s,
            (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ
          = ((Chebyshev.psi X : ℂ) - (X : ℂ) + ∑ ρ ∈ hfin'.toFinset,
              (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ)
            - ∑ ρ ∈ hfin'.toFinset \ s,
              (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ := by
        rw [← hsd]; ring
      rw [heq]
      exact norm_sub_le _ _
    have h1 : X * Real.log X ^ 2 / T' ≤ X * Real.log X ^ 2 / T :=
      div_le_div_of_nonneg_left hpXlog hTpos hT'T
    have hlogX_ge1 : (1 : ℝ) ≤ Real.log X := by
      rw [Real.le_log_iff_exp_le hXpos]
      have h := Real.exp_one_lt_d9
      linarith
    have h2 : Real.log X ≤ X * Real.log X ^ 2 / T := by
      have hla : Real.log X ≤ Real.log X ^ 2 := by nlinarith
      have hlb : Real.log X ^ 2 ≤ X * Real.log X ^ 2 / T := by
        rw [le_div_iff₀ hTpos]
        have h0 : 0 ≤ Real.log X ^ 2 := by positivity
        nlinarith
      linarith
    have h3 : X * Real.log T' ^ 2 / T' ≤ 4 * (X * Real.log X ^ 2 / T) := by
      have hlT' : Real.log T' ≤ 2 * Real.log X := by
        have h1' : Real.log T' ≤ Real.log (2 * T) :=
          Real.log_le_log (by linarith) (by linarith)
        have h2' : Real.log (2 * T) = Real.log 2 + Real.log T :=
          Real.log_mul (by norm_num) (by linarith)
        have h3' : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
        have h4' : Real.log T ≤ Real.log X := Real.log_le_log (by linarith) hTX
        linarith
      have hsq : Real.log T' ^ 2 ≤ 4 * Real.log X ^ 2 := by
        have h0 : 0 ≤ Real.log T' := Real.log_nonneg (by linarith)
        nlinarith
      have hp4 : 0 ≤ X * (4 * Real.log X ^ 2) := by positivity
      have hnum : X * Real.log T' ^ 2 ≤ X * (4 * Real.log X ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hXpos.le
      calc X * Real.log T' ^ 2 / T' ≤ X * (4 * Real.log X ^ 2) / T' :=
            div_le_div_of_nonneg_right hnum (by linarith)
        _ ≤ X * (4 * Real.log X ^ 2) / T :=
            div_le_div_of_nonneg_left hp4 hTpos hT'T
        _ = 4 * (X * Real.log X ^ 2 / T) := by ring
    have h4 : X * Real.log T / T ≤ X * Real.log X ^ 2 / T := by
      have h1' : Real.log T ≤ Real.log X := Real.log_le_log (by linarith) hTX
      have h2' : Real.log X ≤ Real.log X ^ 2 := by nlinarith
      have h3' : X * Real.log T ≤ X * Real.log X ^ 2 := by nlinarith [hXpos]
      exact div_le_div_of_nonneg_right h3' hTpos.le
    have hA1 : A * (1 + Cg) * (X * Real.log X ^ 2 / T' + Real.log X + X * Real.log T' ^ 2 / T') ≤
        A * (1 + Cg) * (6 * (X * Real.log X ^ 2 / T)) := by
      have hsum : X * Real.log X ^ 2 / T' + Real.log X + X * Real.log T' ^ 2 / T' ≤
          6 * (X * Real.log X ^ 2 / T) := by linarith
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    have hB1 : (X / T) * (8 * Cz * Real.log T) ≤ 8 * Cz * (X * Real.log X ^ 2 / T) := by
      have hrew : (X / T) * (8 * Cz * Real.log T) = 8 * Cz * (X * Real.log T / T) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    have hcoef := coef_bound_6_8 A Cg K0 Cz hApos hCgpos hK0pos hCzpos
    have hK : A * (1 + Cg) * (6 * (X * Real.log X ^ 2 / T)) + 8 * Cz * (X * Real.log X ^ 2 / T) ≤
        1000 * (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1) * (X * Real.log X ^ 2 / T) := by
      have h := mul_le_mul_of_nonneg_right hcoef hc_nonneg
      linarith
    have hfin1 := le_trans htri (add_le_add hmain' hExtraNorm)
    calc ‖(Chebyshev.psi X : ℂ) - (X : ℂ) + ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
          (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ‖
        ≤ 1000 * (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1) * (X * Real.log X ^ 2 / T) := by
          have := le_trans hfin1 (add_le_add hA1 hB1)
          linarith
      _ = 1000 * (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1) * X * Real.log X ^ 2 / T := by ring
  · -- case T < 5
    have hTlt : T < 5 := lt_of_not_ge hT5
    obtain ⟨T5, hT5I, hstrip5⟩ := hgood 5 (le_refl 5)
    have hT5ge : 5 ≤ T5 := hT5I.1
    have hT5le : T5 ≤ 6 := by linarith [hT5I.2]
    have hTT5 : T ≤ T5 := by linarith
    have hT5pos : (0 : ℝ) < T5 := by linarith
    have hstrip5' : ∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ∀ y ∈ ({T5, -T5} : Set ℝ),
        riemannZeta ((σ : ℂ) + y * I) ≠ 0 ∧
          ‖deriv riemannZeta ((σ : ℂ) + y * I) / riemannZeta ((σ : ℂ) + y * I)‖ ≤
            Cg * Real.log T5 ^ 2 := by
      intro σ hσ y hy
      obtain ⟨hne, hb⟩ := hstrip5 σ hσ y hy
      refine ⟨hne, ?_⟩
      have hl : Real.log 5 ≤ Real.log T5 := Real.log_le_log (by norm_num) hT5ge
      have h0 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
      exact le_trans hb (mul_le_mul_of_nonneg_left (by nlinarith) hCgpos.le)
    have hfin5 : (zetaZeros T5).Finite := by
      simpa [LeanLab.DERZ1997.Decomp1529a.zetaZeros] using wuHux_zeros_finite T5
    have hmain5 := hgen (x := X) (T := T5) (B := Cg) (by linarith) hT5ge hCgpos.le hnn hstrip5' hfin5
    have hmain5' : ‖(Chebyshev.psi X : ℂ) - (X : ℂ) +
        ∑ ρ ∈ hfin5.toFinset, (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ‖ ≤
        A * (1 + Cg) * (X * Real.log X ^ 2 / T5 + Real.log X + X * Real.log T5 ^ 2 / T5) := by
      simpa only [zetaMult] using hmain5
    set s : Finset ℂ := (wuHux_zeros_finite T).toFinset with hsedef
    have hsub : s ⊆ hfin5.toFinset := by
      intro ρ hρ
      rw [hsedef] at hρ
      rw [Set.Finite.mem_toFinset] at hρ
      rw [Set.Finite.mem_toFinset]
      exact ⟨hρ.1, hρ.2.1, hρ.2.2.1, le_trans hρ.2.2.2 hTT5⟩
    have hExtraSet : ∀ ρ ∈ hfin5.toFinset \ s, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        T < |ρ.im| ∧ |ρ.im| ≤ T5 := by
      intro ρ hρ
      rw [Finset.mem_sdiff] at hρ
      obtain ⟨h1, h2⟩ := hρ
      rw [Set.Finite.mem_toFinset] at h1
      have hnot : ¬ (|ρ.im| ≤ T) := by
        intro hle
        apply h2
        rw [hsedef]
        rw [Set.Finite.mem_toFinset]
        exact ⟨h1.1, h1.2.1, h1.2.2.1, hle⟩
      exact ⟨h1.1, h1.2.1, h1.2.2.1, lt_of_not_ge hnot, h1.2.2.2⟩
    have hExtraSum : ∑ ρ ∈ hfin5.toFinset \ s, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
        K0 * 36 := by
      have h1 : ∑ ρ ∈ hfin5.toFinset \ s, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
          ∑ ρ ∈ hfin5.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro ρ hρ
          rw [Finset.mem_sdiff] at hρ
          exact hρ.1
        · intro x _ _; exact Nat.cast_nonneg _
      have h2 : ∑ ρ ∈ hfin5.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
          K0 * T5 * Real.log T5 := hzsum T5 (by linarith)
      have h3 : K0 * T5 * Real.log T5 ≤ K0 * 36 := by
        have hl6 : Real.log T5 ≤ 6 := by
          have h := Real.log_le_sub_one_of_pos hT5pos
          have h2 : T5 - 1 ≤ 6 := by linarith
          exact le_trans h h2
        have hl0 : (0 : ℝ) ≤ Real.log T5 := Real.log_nonneg (by linarith)
        have hprod : T5 * Real.log T5 ≤ 36 := by
          have hh := mul_le_mul hT5le hl6 hl0 (by norm_num : (0:ℝ) ≤ 6)
          have h66 : (6:ℝ) * 6 = 36 := by norm_num
          linarith [hh, h66]
        have hm := mul_le_mul_of_nonneg_left hprod hK0pos.le
        linarith
      linarith
    have hExtraNorm : ‖∑ ρ ∈ hfin5.toFinset \ s,
        (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ‖ ≤
        (X / T) * (K0 * 36) := by
      calc ‖∑ ρ ∈ hfin5.toFinset \ s, (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ‖
          ≤ ∑ ρ ∈ hfin5.toFinset \ s, ‖(analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ‖ :=
            norm_sum_le _ _
        _ ≤ ∑ ρ ∈ hfin5.toFinset \ s, (analyticOrderNatAt riemannZeta ρ : ℝ) * X / T := by
            apply Finset.sum_le_sum
            intro ρ hρ
            obtain ⟨hz0, hre0, hre1, hgt, hle⟩ := hExtraSet ρ hρ
            exact zero_term_norm_le (by linarith) hTpos hre1 (le_of_lt hgt) _
        _ = (X / T) * ∑ ρ ∈ hfin5.toFinset \ s, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ρ _
            ring
        _ ≤ (X / T) * (K0 * 36) := by
            apply mul_le_mul_of_nonneg_left hExtraSum (by positivity)
    have hsd := Finset.sum_sdiff hsub (f := fun ρ =>
      (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ)
    have htri : ‖(Chebyshev.psi X : ℂ) - (X : ℂ) + ∑ ρ ∈ s,
          (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ‖ ≤
        ‖(Chebyshev.psi X : ℂ) - (X : ℂ) + ∑ ρ ∈ hfin5.toFinset,
          (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ‖ +
        ‖∑ ρ ∈ hfin5.toFinset \ s,
          (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ‖ := by
      have heq : (Chebyshev.psi X : ℂ) - (X : ℂ) + ∑ ρ ∈ s,
            (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ
          = ((Chebyshev.psi X : ℂ) - (X : ℂ) + ∑ ρ ∈ hfin5.toFinset,
              (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ)
            - ∑ ρ ∈ hfin5.toFinset \ s,
              (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ := by
        rw [← hsd]; ring
      rw [heq]
      exact norm_sub_le _ _
    have hb1 : X * Real.log X ^ 2 / T5 ≤ (X * Real.log X ^ 2 / T) :=
      div_le_div_of_nonneg_left hpXlog hTpos hTT5
    have hxle : X ≤ 11 * (X * Real.log X ^ 2 / T) := by
      have h1 : (48 / 100 : ℝ) * X ≤ X * Real.log X ^ 2 := by
        have hh := mul_le_mul_of_nonneg_right hlogX2 hXpos.le
        simpa [mul_comm] using hh
      have h2 : X * Real.log X ^ 2 / 5 ≤ (X * Real.log X ^ 2 / T) := by
        have hT5 : T ≤ 5 := le_of_lt hTlt
        exact div_le_div_of_nonneg_left hpXlog hTpos hT5
      have h3 : (48 / 100 : ℝ) * X / 5 ≤ X * Real.log X ^ 2 / 5 :=
        div_le_div_of_nonneg_right h1 (by norm_num)
      linarith
    have hb2 : Real.log X ≤ 11 * (X * Real.log X ^ 2 / T) := by
      have h := Real.log_le_sub_one_of_pos hXpos
      linarith
    have hb3 : X * Real.log T5 ^ 2 / T5 ≤ 88 * (X * Real.log X ^ 2 / T) := by
      have hl6 : Real.log T5 ≤ 6 := by
        have h := Real.log_le_sub_one_of_pos hT5pos
        have h2 : T5 - 1 ≤ 6 := by linarith
        exact le_trans h h2
      have hl0 : (0 : ℝ) ≤ Real.log T5 := Real.log_nonneg (by linarith)
      have hsq : Real.log T5 ^ 2 ≤ 36 := by
        have h1 : Real.log T5 ^ 2 ≤ 6 ^ 2 := pow_le_pow_left₀ hl0 hl6 2
        norm_num at h1
        exact h1
      have hnum : X * Real.log T5 ^ 2 ≤ X * 36 := mul_le_mul_of_nonneg_left hsq hXpos.le
      calc X * Real.log T5 ^ 2 / T5 ≤ X * 36 / T5 :=
            div_le_div_of_nonneg_right hnum hT5pos.le
        _ ≤ X * 36 / 5 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hT5ge
        _ = (36 / 5) * X := by ring
        _ ≤ 8 * X := by linarith [hXpos]
        _ ≤ 8 * (11 * (X * Real.log X ^ 2 / T)) := by linarith
        _ = 88 * (X * Real.log X ^ 2 / T) := by ring
    have hb4 : (X / T) * (K0 * 36) ≤ 75 * K0 * (X * Real.log X ^ 2 / T) := by
      have hxt : X / T ≤ (25 / 12) * (X * Real.log X ^ 2 / T) := by
        have h1 : (48 / 100 : ℝ) * (X / T) ≤ (X * Real.log X ^ 2 / T) := by
          have hh : (48 / 100 : ℝ) * (X / T) = (48 / 100 : ℝ) * X / T := by ring
          rw [hh]
          have h2 : (48 / 100 : ℝ) * X ≤ X * Real.log X ^ 2 := by
            have hh := mul_le_mul_of_nonneg_right hlogX2 hXpos.le
            simpa [mul_comm] using hh
          exact le_trans (div_le_div_of_nonneg_right h2 hTpos.le) (le_of_eq rfl)
        linarith
      have hK0nn : (0 : ℝ) ≤ K0 := hK0pos.le
      calc (X / T) * (K0 * 36) = 36 * K0 * (X / T) := by ring
        _ ≤ 36 * K0 * ((25 / 12) * (X * Real.log X ^ 2 / T)) := by
            apply mul_le_mul_of_nonneg_left hxt (by positivity)
        _ = 75 * K0 * (X * Real.log X ^ 2 / T) := by ring
    have hA5 : A * (1 + Cg) * (X * Real.log X ^ 2 / T5 + Real.log X + X * Real.log T5 ^ 2 / T5) ≤
        A * (1 + Cg) * (100 * (X * Real.log X ^ 2 / T)) := by
      have hsum : X * Real.log X ^ 2 / T5 + Real.log X + X * Real.log T5 ^ 2 / T5 ≤ 100 * (X * Real.log X ^ 2 / T) := by
        linarith [hb1, hb2, hb3]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    have hcoef2 := coef_bound_100_75 A Cg K0 Cz hApos hCgpos hK0pos hCzpos
    have hfin1 := le_trans htri (add_le_add hmain5' hExtraNorm)
    calc ‖(Chebyshev.psi X : ℂ) - (X : ℂ) + ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
          (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ‖
        ≤ 1000 * (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1) * (X * Real.log X ^ 2 / T) := by
          have h1 : A * (1 + Cg) * (X * Real.log X ^ 2 / T5 + Real.log X +
              X * Real.log T5 ^ 2 / T5) ≤ A * (1 + Cg) * (100 * (X * Real.log X ^ 2 / T)) := hA5
          have h2 : (X / T) * (K0 * 36) ≤ 75 * K0 * (X * Real.log X ^ 2 / T) := hb4
          have h3 : A * (1 + Cg) * (100 * (X * Real.log X ^ 2 / T)) + 75 * K0 * (X * Real.log X ^ 2 / T) ≤
              1000 * (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1) * (X * Real.log X ^ 2 / T) := by
            have hm := mul_le_mul_of_nonneg_right hcoef2 hc_nonneg
            have e1 : (A * (1 + Cg) * 100 + 75 * K0) * (X * Real.log X ^ 2 / T) =
                A * (1 + Cg) * (100 * (X * Real.log X ^ 2 / T)) + 75 * K0 * (X * Real.log X ^ 2 / T) := by ring
            have e2 : (1000 * (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1)) * (X * Real.log X ^ 2 / T) =
                1000 * (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1) * (X * Real.log X ^ 2 / T) := by ring
            rw [← e1, ← e2]
            exact hm
          linarith [hfin1, h1, h2, h3]
      _ = 1000 * (A + 1) * (1 + Cg) * (K0 + 1) * (Cz + 1) * X * Real.log X ^ 2 / T := by ring

private theorem explicit_formula_full :
    ∃ K : ℝ, 0 < K ∧ ∀ X T : ℝ, 2 ≤ X → 2 ≤ T → T ≤ X →
      ‖(Chebyshev.psi X : ℂ) - (X : ℂ) + ∑ ρ ∈ (wuHux_zeros_finite T).toFinset,
          (analyticOrderNatAt riemannZeta ρ : ℂ) * (X : ℂ) ^ ρ / ρ‖ ≤
        K * X * Real.log X ^ 2 / T := by
  obtain ⟨K, hKpos, hK⟩ := explicit_bound_nonint
  refine ⟨K, hKpos, ?_⟩
  intro X T hX2 hT2 hTX
  by_cases hnat : ∃ n : ℕ, (n : ℝ) = X
  · obtain ⟨N, rfl⟩ := hnat
    have hNr2 : (2 : ℝ) ≤ (N : ℝ) := hX2
    have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
    set s : Finset ℂ := (wuHux_zeros_finite T).toFinset with hsedef
    have hpow : ∀ ρ : ℂ, ContinuousAt (fun y : ℝ => (y : ℂ) ^ ρ) (N : ℝ) := by
      intro ρ
      exact (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hN0)).comp
        Complex.continuous_ofReal.continuousAt
    have hsumcont : ContinuousAt (fun y : ℝ => ∑ ρ ∈ s,
        (analyticOrderNatAt riemannZeta ρ : ℂ) * (y : ℂ) ^ ρ / ρ) (N : ℝ) := by
      apply tendsto_finsetSum
      intro ρ hρ
      exact (continuousAt_const.mul (hpow ρ)).div_const ρ
    have hgcont : ContinuousAt (fun y : ℝ =>
        ‖(Chebyshev.psi (N : ℝ) : ℂ) - (y : ℂ) + ∑ ρ ∈ s,
          (analyticOrderNatAt riemannZeta ρ : ℂ) * (y : ℂ) ^ ρ / ρ‖) (N : ℝ) :=
      ((continuousAt_const.sub Complex.continuous_ofReal.continuousAt).add hsumcont).norm
    have hRcont : ContinuousAt (fun y : ℝ => K * y * Real.log y ^ 2 / T) (N : ℝ) := by
      fun_prop (disch := exact hN0.ne')
    refine le_of_tendsto_of_tendsto (b := 𝓝[>] (N : ℝ))
      (hgcont.tendsto.mono_left inf_le_left) (hRcont.tendsto.mono_left inf_le_left) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (N : ℝ) < N + 1 by linarith)] with y hy
    have hfloor : ⌊y⌋₊ = N :=
      (Nat.floor_eq_iff (by linarith [hy.1, Nat.cast_nonneg (α := ℝ) N])).mpr ⟨hy.1.le, hy.2⟩
    have hpsi : Chebyshev.psi y = Chebyshev.psi (N : ℝ) := by
      rw [Chebyshev.psi_eq_psi_coe_floor, hfloor]
    have hyint : ∀ m : ℕ, (m : ℝ) ≠ y := by
      intro m hm
      have hfl : ⌊y⌋₊ = m := by rw [← hm]; simp
      have hmN : m = N := by rw [← hfl, hfloor]
      subst hmN
      linarith [hy.1, hm]
    have hy2 : (2 : ℝ) ≤ y := by linarith [hy.1]
    have hyT : T ≤ y := by linarith [hTX, hy.1]
    have hbound := hK y T hy2 hT2 hyT hyint
    rw [hpsi] at hbound
    exact hbound
  · exact hK X T hX2 hT2 hTX (fun n hn => hnat ⟨n, hn⟩)
end ExplicitFormula508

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
  exact explicit_formula_full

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
  obtain ⟨C, d, hCpos, hdpos, hD⟩ :=
    LeanLab.Perelli1996.Decomp582a.leaf_zero_density_all_moduli
  refine ⟨C, d, hCpos, ?_⟩
  intro T σ hT hσ hσ1
  let Z : DirichletCharacter ℂ 1 → Finset ℂ :=
    fun _ => (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re)
  have hZ : ∀ χ ρ, ρ ∈ Z χ → DirichletCharacter.LFunction χ ρ = 0 ∧
      σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T := by
    intro χ ρ hρ
    obtain ⟨hρmem, hρσ⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hz, _, h1, him⟩ :=
      (Set.Finite.mem_toFinset (wuHux_zeros_finite T)).mp hρmem
    refine ⟨?_, hρσ, h1, him⟩
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hz
  have hb := hD 1 T σ hT hσ hσ1 Z hZ
  have huniv : (Finset.univ : Finset (DirichletCharacter ℂ 1)) = {1} := by
    ext χ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim χ 1
  have hsum : (∑ χ : DirichletCharacter ℂ 1,
      ∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) =
      ∑ ρ ∈ (wuHux_zeros_finite T).toFinset.filter (fun ρ => σ ≤ ρ.re),
        (analyticOrderNatAt riemannZeta ρ : ℝ) := by
    rw [show (Finset.univ : Finset (DirichletCharacter ℂ 1)) = {1} from huniv,
      Finset.sum_singleton]
    simp [Z, DirichletCharacter.LFunction_modOne_eq]
  rw [hsum] at hb
  have hexp : 12 * (1 - σ) / 5 = 12 / 5 * (1 - σ) := by ring
  simpa [hexp] using hb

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
