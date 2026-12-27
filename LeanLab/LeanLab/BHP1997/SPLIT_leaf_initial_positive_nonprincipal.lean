/-
Split of `leaf_initial_positive_nonprincipal` in
`LeanLab.BHP1997.SPLIT_leaf_upper_initial_mean_value`.
The positive-height integral for a nonprincipal character is separated into
four sample bounds: the lower and upper height bands, each on the two halves
of the dyadic index window. Each leaf is a single well-spaced sum bound, and
the assembly discretizes the integral by two well-spaced sets, splits each
set at the height threshold and splits the dyadic sum at the middle index,
with no remaining open step.
AI wrote the Lean code. Goldbach is open.
-/
-- These are the imports of the parent chain without the modules that hold only
-- theorems unused here, so the file builds without `SPLIT_leaf_section4Block_mean_value`.
import LeanLab.BHP1997.T131DiscardedSplit1208
import LeanLab.BHP1997.T131SixPrimeSifted1208
import LeanLab.BHP1997.Decomp528d
import LeanLab.BHP1997.Decomp488a
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.MellinInversion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic

namespace LeanLab.BHP1997.Recut884_T131DiscardedSplit1208

open Classical Filter MeasureTheory DecompC165b Decomp312c Decomp132
open Task308 MinorantDefs1208
open scoped BigOperators

set_option quotPrecheck false

set_option quotPrecheck false in local notation "bump" =>
  (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ))

/-- P0069 page 24, display 4.1. Abel summation removes the taper on an index window
of length at most `2 * x`. The tapered sum is at most a fixed multiple of any uniform
bound for the untapered prefix sums of the same window. -/
theorem tapered_window_le_prefix_t12910 :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 < x → ∀ a b : ℕ, ((b - a : ℕ) : ℝ) ≤ 2 * x →
      ∀ g : ℕ → ℂ, ∀ M : ℝ, 0 ≤ M →
        (∀ c : ℕ, a ≤ c → c ≤ b → ‖∑ k ∈ Finset.Ioc a c, g k‖ ≤ M) →
        ‖∑ k ∈ Finset.Ioc a b, (bump ((k : ℝ) / x) : ℂ) * g k‖ ≤ K * M := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (bump).hasCompactSupport ((bump).contDiff (n := 1)) one_ne_zero
  refine ⟨1 + 2 * L, by positivity, fun x hx a b hab g M hM hg => ?_⟩
  let w : ℕ → ℝ := fun i => bump (((a + 1 + i : ℕ) : ℝ) / x)
  let h : ℕ → ℂ := fun i => g (a + 1 + i)
  have hre : ∀ (f : ℕ → ℂ) (c : ℕ),
      (∑ k ∈ Finset.Ioc a c, f k) = ∑ i ∈ Finset.range (c - a), f (a + 1 + i) := by
    intro f c
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_add_right]
  have hpre : ∀ j ≤ b - a, ‖∑ i ∈ Finset.range j, h i‖ ≤ M := by
    intro j hj
    by_cases hab' : a ≤ b
    · have := hg (a + j) (Nat.le_add_right _ _) (by omega)
      rwa [hre, Nat.add_sub_cancel_left] at this
    · have hj0 : j = 0 := by omega
      simpa [hj0] using hM
  have hvar : (∑ i ∈ Finset.range (b - a - 1), |w (i + 1) - w i|) ≤ 2 * L := by
    have hstep : ∀ i, |w (i + 1) - w i| ≤ (L : ℝ) / x := by
      intro i
      have hd := hL.dist_le_mul (((a + 1 + (i + 1) : ℕ) : ℝ) / x) (((a + 1 + i : ℕ) : ℝ) / x)
      rw [Real.dist_eq, Real.dist_eq, ← sub_div] at hd
      have h1 : (((a + 1 + (i + 1) : ℕ) : ℝ)) - ((a + 1 + i : ℕ) : ℝ) = 1 := by
        push_cast; ring
      rw [h1, abs_of_pos (by positivity : (0 : ℝ) < 1 / x)] at hd
      simpa [w, div_eq_mul_inv] using hd
    refine (Finset.sum_le_sum fun i _ => hstep i).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn : ((b - a - 1 : ℕ) : ℝ) ≤ 2 * x :=
      le_trans (by exact_mod_cast Nat.sub_le (b - a) 1) hab
    calc
      _ ≤ 2 * x * ((L : ℝ) / x) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = 2 * L := by field_simp
  have hw1 : |w (b - a - 1)| ≤ 1 := by
    rw [abs_of_nonneg (bump).nonneg]
    exact (bump).le_one
  rw [hre]
  have he : (∑ i ∈ Finset.range (b - a), (w i : ℂ) * h i) =
      w (b - a - 1) • (∑ i ∈ Finset.range (b - a), h i) -
      ∑ i ∈ Finset.range (b - a - 1),
        (w (i + 1) - w i) • (∑ j ∈ Finset.range (i + 1), h j) := by
    simpa only [Complex.real_smul] using Finset.sum_range_by_parts w h (b - a)
  change ‖∑ i ∈ Finset.range (b - a), (w i : ℂ) * h i‖ ≤ _
  rw [he]
  calc
    _ ≤ ‖w (b - a - 1) • (∑ i ∈ Finset.range (b - a), h i)‖ +
        ‖∑ i ∈ Finset.range (b - a - 1),
          (w (i + 1) - w i) • (∑ j ∈ Finset.range (i + 1), h j)‖ := norm_sub_le _ _
    _ ≤ |w (b - a - 1)| * M + ∑ i ∈ Finset.range (b - a - 1), |w (i + 1) - w i| * M := by
      apply add_le_add
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hpre _ le_rfl) (abs_nonneg _)
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        have := Finset.mem_range.mp hi
        exact mul_le_mul_of_nonneg_left (hpre (i + 1) (by omega)) (abs_nonneg _)
    _ = (|w (b - a - 1)| + ∑ i ∈ Finset.range (b - a - 1), |w (i + 1) - w i|) * M := by
      rw [← Finset.sum_mul]; ring
    _ ≤ (1 + 2 * L) * M := mul_le_mul_of_nonneg_right (add_le_add hw1 hvar) hM

/-- P0069 page 24, display 4.1, and page 32, display 4.24. CONDITIONAL on the
untapered prefix estimate `hraw`. The tapered sample bound on a window follows from
the same sample bound for the largest untapered prefix of the rough polynomial. -/
theorem tapered_samples_of_raw_prefix_t12910 (lo hi : ℝ → ℝ) (a b : ℝ → ℕ)
    (hlen : ∀ x : ℝ, 1 ≤ x → ((b x - a x : ℕ) : ℝ) ≤ 2 * x)
    (hraw : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ ≠ 1 → ∀ S : Finset ℝ,
        (∀ t ∈ S, lo x ≤ t ∧ t ≤ hi x) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S, (Finset.range (b x - a x + 1)).sup' Finset.nonempty_range_add_one
          (fun j => ‖∑ k ∈ Finset.Ioc (a x) (a x + j),
            (lowerC1 x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖)) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ ≠ 1 → ∀ S : Finset ℝ,
        (∀ t ∈ S, lo x ≤ t ∧ t ≤ hi x) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          ‖∑ k ∈ Finset.Ioc (a x) (b x),
            ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
              (k : ℂ) ^ Thm4.half t‖) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  obtain ⟨K, hK, hKt⟩ := tapered_window_le_prefix_t12910
  intro A hA
  obtain ⟨C, X, hC⟩ := hraw A hA
  refine ⟨K * C, max X 1, fun x hx q hq hqA χ hχ S hS hsep => ?_⟩
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hR := hC x ((le_max_left _ _).trans hx) q hq hqA χ hχ S hS hsep
  calc
    _ ≤ ∑ t ∈ S, K * (Finset.range (b x - a x + 1)).sup' Finset.nonempty_range_add_one
          (fun j => ‖∑ k ∈ Finset.Ioc (a x) (a x + j),
            (lowerC1 x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖) := by
      refine Finset.sum_le_sum fun t _ => ?_
      let g : ℕ → ℂ := fun k => (lowerC1 x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t
      let P : ℕ → ℝ := fun j => ‖∑ k ∈ Finset.Ioc (a x) (a x + j), g k‖
      have hP : ∀ j ≤ b x - a x, P j ≤ (Finset.range (b x - a x + 1)).sup'
          Finset.nonempty_range_add_one P := fun j hj =>
        Finset.le_sup' P (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      have hM : 0 ≤ (Finset.range (b x - a x + 1)).sup' Finset.nonempty_range_add_one P :=
        (norm_nonneg _).trans (hP 0 (Nat.zero_le _))
      have hsum : (∑ k ∈ Finset.Ioc (a x) (b x),
            ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
              (k : ℂ) ^ Thm4.half t) =
          ∑ k ∈ Finset.Ioc (a x) (b x), (bump ((k : ℝ) / x) : ℂ) * g k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [g, Complex.ofReal_mul]
        ring
      rw [hsum]
      refine hKt x (by linarith) (a x) (b x) (hlen x hx1) g _ hM fun c hac hcb => ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hac
      exact hP j (by omega)
    _ = K * ∑ t ∈ S, (Finset.range (b x - a x + 1)).sup' Finset.nonempty_range_add_one
          (fun j => ‖∑ k ∈ Finset.Ioc (a x) (a x + j),
            (lowerC1 x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖) := by
      rw [Finset.mul_sum]
    _ ≤ K * (C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) :=
      mul_le_mul_of_nonneg_left hR hK.le
    _ = _ := by ring

/-- P0069 page 24. Each half of the dyadic index window has length at most `2 * x`. -/
theorem half_window_length_t12910 (x : ℝ) (hx : 1 ≤ x) :
    ((⌊x⌋₊ - ⌊x / 2⌋₊ : ℕ) : ℝ) ≤ 2 * x ∧ ((⌊2 * x⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) ≤ 2 * x := by
  have h1 := Nat.floor_le (by linarith : 0 ≤ x)
  have h2 := Nat.floor_le (by linarith : 0 ≤ 2 * x)
  constructor
  · have : ((⌊x⌋₊ - ⌊x / 2⌋₊ : ℕ) : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.sub_le _ _
    linarith
  · exact le_trans (by exact_mod_cast Nat.sub_le ⌊2 * x⌋₊ ⌊x⌋₊) h2

/-- LEAF: Step 1 of 4, the lower height band for the lower half of the dyadic
index window. For nonprincipal characters of modulus at most `(log x)^A`, the
sum over any well spaced finite set of heights between `exp((log x)^(1/3))`
and `x^(1/4)` of the norm of the tapered rough sum over `(x/2, x]` at positive
height is at most `C * x^(1/2) * (log x)^(-A)` once `x` is large. -/
theorem leaf_initial_positive_nonprincipal_low_first
    (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ ≠ 1 → ∀ S : Finset ℝ,
        (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
          t ≤ x ^ (1 / 4 : ℝ)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
            ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
              (k : ℂ) ^ Thm4.half t‖) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  refine tapered_samples_of_raw_prefix_t12910
    (fun x => Real.exp (Real.log x ^ (1 / 3 : ℝ))) (fun x => x ^ (1 / 4 : ℝ))
    (fun x => ⌊x / 2⌋₊) (fun x => ⌊x⌋₊)
    (fun x hx => (half_window_length_t12910 x hx).1) ?_
  intro A hA
  obtain ⟨ε₀, hε₀, hthm⟩ := h4 0
  sorry

/-- LEAF: Step 2 of 4, the lower height band for the upper half of the dyadic
index window. For nonprincipal characters of modulus at most `(log x)^A`, the
sum over any well spaced finite set of heights between `exp((log x)^(1/3))`
and `x^(1/4)` of the norm of the tapered rough sum over `(x, 2x]` at positive
height is at most `C * x^(1/2) * (log x)^(-A)` once `x` is large. -/
theorem leaf_initial_positive_nonprincipal_low_second
    (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ ≠ 1 → ∀ S : Finset ℝ,
        (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
          t ≤ x ^ (1 / 4 : ℝ)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
            ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
              (k : ℂ) ^ Thm4.half t‖) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  refine tapered_samples_of_raw_prefix_t12910
    (fun x => Real.exp (Real.log x ^ (1 / 3 : ℝ))) (fun x => x ^ (1 / 4 : ℝ))
    (fun x => ⌊x⌋₊) (fun x => ⌊2 * x⌋₊)
    (fun x hx => (half_window_length_t12910 x hx).2) ?_
  intro A hA
  obtain ⟨ε₀, hε₀, hthm⟩ := h4 0
  sorry

/-- LEAF: Step 3 of 4, the upper height band for the lower half of the dyadic
index window. For nonprincipal characters of modulus at most `(log x)^A`, the
sum over any well spaced finite set of heights between `x^(1/4)` and
`x^(0.45 - 2 * ε / 3)` of the norm of the tapered rough sum over `(x/2, x]`
at positive height is at most `C * x^(1/2) * (log x)^(-A)` once `x` is large. -/
theorem leaf_initial_positive_nonprincipal_high_first
    (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ ≠ 1 → ∀ S : Finset ℝ,
        (∀ t ∈ S, x ^ (1 / 4 : ℝ) ≤ t ∧
          t ≤ x ^ (0.45 - 2 * ε / 3)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
            ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
              (k : ℂ) ^ Thm4.half t‖) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  refine tapered_samples_of_raw_prefix_t12910
    (fun x => x ^ (1 / 4 : ℝ)) (fun x => x ^ (0.45 - 2 * ε / 3))
    (fun x => ⌊x / 2⌋₊) (fun x => ⌊x⌋₊)
    (fun x hx => (half_window_length_t12910 x hx).1) ?_
  intro A hA
  obtain ⟨ε₀, hε₀, hthm⟩ := h4 0
  sorry

/-- LEAF: Step 4 of 4, the upper height band for the upper half of the dyadic
index window. For nonprincipal characters of modulus at most `(log x)^A`, the
sum over any well spaced finite set of heights between `x^(1/4)` and
`x^(0.45 - 2 * ε / 3)` of the norm of the tapered rough sum over `(x, 2x]`
at positive height is at most `C * x^(1/2) * (log x)^(-A)` once `x` is large. -/
theorem leaf_initial_positive_nonprincipal_high_second
    (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ ≠ 1 → ∀ S : Finset ℝ,
        (∀ t ∈ S, x ^ (1 / 4 : ℝ) ≤ t ∧
          t ≤ x ^ (0.45 - 2 * ε / 3)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
            ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
              (k : ℂ) ^ Thm4.half t‖) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  refine tapered_samples_of_raw_prefix_t12910
    (fun x => x ^ (1 / 4 : ℝ)) (fun x => x ^ (0.45 - 2 * ε / 3))
    (fun x => ⌊x⌋₊) (fun x => ⌊2 * x⌋₊)
    (fun x hx => (half_window_length_t12910 x hx).2) ?_
  intro A hA
  obtain ⟨ε₀, hε₀, hthm⟩ := h4 0
  sorry

/-- Splitting a sum over an index interval `Ioc a c` at an intermediate
natural number `b`. -/
private lemma sum_Ioc_split_at (f : ℕ → ℂ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ k ∈ Finset.Ioc a c, f k) =
      (∑ k ∈ Finset.Ioc a b, f k) + (∑ k ∈ Finset.Ioc b c, f k) := by
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hab hbc,
    Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]

/-- P0069 page 11, well spaced sets, and page 24, display 4.1.
The integral of a continuous nonnegative function is at most the sum of its values over
two well spaced finite subsets of the interval. Same statement and proof as
`Decomp528a.leaf_section4Block_integral_le_two_wellspaced_sums`. -/
theorem integral_le_two_wellspaced_sums_t12910 (f : ℝ → ℝ) (hf : Continuous f)
    (hf0 : ∀ t, 0 ≤ f t) (a b : ℝ) :
    ∃ S₁ S₂ : Finset ℝ,
      (∀ t ∈ S₁, a ≤ t ∧ t ≤ b) ∧ (∀ t ∈ S₂, a ≤ t ∧ t ≤ b) ∧
      (∀ s ∈ S₁, ∀ t ∈ S₁, s ≠ t → 1 ≤ |s - t|) ∧
      (∀ s ∈ S₂, ∀ t ∈ S₂, s ≠ t → 1 ≤ |s - t|) ∧
      (∫ t in a..b, f t) ≤ ∑ t ∈ S₁, f t + ∑ t ∈ S₂, f t := by
  rcases le_or_gt b a with hba | hab
  · refine ⟨∅, ∅, by simp, by simp, by simp, by simp, ?_⟩
    simp only [Finset.sum_empty, add_zero]
    rw [intervalIntegral.integral_symm]
    have : 0 ≤ ∫ t in b..a, f t := intervalIntegral.integral_nonneg hba (fun t _ => hf0 t)
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈b - a⌉₊ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ i, g i = min (a + i) b := ⟨_, fun _ => rfl⟩
  have hgmono : ∀ i, g i ≤ g (i + 1) := by
    intro i
    rw [hg, hg]
    push_cast
    exact min_le_min_right _ (by linarith)
  have hgstep : ∀ i, g (i + 1) - g i ≤ 1 := by
    intro i
    rw [hg, hg]
    push_cast
    simp only [min_def]
    split_ifs <;> linarith
  have hex : ∀ i, ∃ t ∈ Set.Icc (g i) (g (i + 1)), IsMaxOn f (Set.Icc (g i) (g (i + 1))) t :=
    fun i => isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (hgmono i)) hf.continuousOn
  choose p hpmem hpmax using hex
  have hga : ∀ i, a ≤ g i := by
    intro i
    rw [hg]
    exact le_min (le_add_of_nonneg_right (Nat.cast_nonneg i)) hab.le
  have hgb : ∀ i, g i ≤ b := fun i => by rw [hg]; exact min_le_right _ _
  have hpab : ∀ i, a ≤ p i ∧ p i ≤ b :=
    fun i => ⟨(hga i).trans (hpmem i).1, (hpmem i).2.trans (hgb _)⟩
  have hgN : ∀ j, j < N → g j = a + j := by
    intro j hj
    have : (j : ℝ) < b - a := Nat.lt_ceil.mp (hN ▸ hj)
    rw [hg]
    exact min_eq_left (by linarith)
  have hsep : ∀ i j, i < j → j < N → (j : ℝ) - i - 1 ≤ p j - p i := by
    intro i j _ hjN
    have h1 := (hpmem j).1
    have h2 := (hpmem i).2
    rw [hgN j hjN] at h1
    have h3 : g (i + 1) ≤ a + ((i + 1 : ℕ) : ℝ) := by rw [hg]; exact min_le_left _ _
    push_cast at h3
    linarith
  have hspace : ∀ r : ℕ, ∀ i ∈ (Finset.range N).filter (fun i => i % 2 = r),
      ∀ j ∈ (Finset.range N).filter (fun i => i % 2 = r), i ≠ j → 1 ≤ |p i - p j| := by
    intro r i hi j hj hij
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · have h2 : i + 2 ≤ j := by omega
      have := hsep i j h hj.1
      have h2' : ((i : ℝ) + 2 ≤ j) := by exact_mod_cast h2
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · have h2 : j + 2 ≤ i := by omega
      have := hsep j i h hi.1
      have h2' : ((j : ℝ) + 2 ≤ i) := by exact_mod_cast h2
      exact le_trans (by linarith) (le_abs_self _)
  have hinj : ∀ r, Set.InjOn p ((Finset.range N).filter (fun i => i % 2 = r)) := by
    intro r i hi j hj hpij
    by_contra hne
    have := hspace r i hi j hj hne
    rw [hpij, sub_self, abs_zero] at this
    linarith
  have hmemab : ∀ r, ∀ t ∈ ((Finset.range N).filter (fun i => i % 2 = r)).image p,
      a ≤ t ∧ t ≤ b := by
    intro r t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
    exact hpab i
  have hsp : ∀ r, ∀ s ∈ ((Finset.range N).filter (fun i => i % 2 = r)).image p,
      ∀ t ∈ ((Finset.range N).filter (fun i => i % 2 = r)).image p, s ≠ t → 1 ≤ |s - t| := by
    intro r s hs t ht hst
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    exact hspace r i hi j hj (fun h => hst (h ▸ rfl))
  refine ⟨((Finset.range N).filter (fun i => i % 2 = 0)).image p,
    ((Finset.range N).filter (fun i => i % 2 = 1)).image p,
    hmemab 0, hmemab 1, hsp 0, hsp 1, ?_⟩
  rw [Finset.sum_image (hinj 0), Finset.sum_image (hinj 1)]
  have hsplit : ∑ i ∈ Finset.range N, f (p i) =
      ∑ i ∈ (Finset.range N).filter (fun i => i % 2 = 0), f (p i) +
      ∑ i ∈ (Finset.range N).filter (fun i => i % 2 = 1), f (p i) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun i => i % 2 = 0)]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← hsplit]
  have hg0 : g 0 = a := by rw [hg]; simp [hab.le]
  have hgNN : g N = b := by
    rw [hg]
    have := Nat.le_ceil (b - a)
    rw [← hN] at this
    exact min_eq_right (by linarith)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := f) (a := g) (n := N)
    (fun i _ => hf.intervalIntegrable (μ := MeasureTheory.volume) _ _)
  rw [hg0, hgNN] at hsum
  rw [← hsum]
  apply Finset.sum_le_sum
  intro i _
  calc ∫ t in g i..g (i + 1), f t ≤ ∫ _ in g i..g (i + 1), f (p i) :=
        intervalIntegral.integral_mono_on (hgmono i) (hf.intervalIntegrable _ _)
          intervalIntegrable_const (fun t ht => hpmax i ht)
    _ = (g (i + 1) - g i) * f (p i) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ 1 * f (p i) := mul_le_mul_of_nonneg_right (hgstep i) (hf0 _)
    _ = f (p i) := one_mul _

/-- Assembly of `leaf_initial_positive_nonprincipal` from the four sample
leaves. The integral is bounded by two well spaced sets of heights, each set
is split at `x^(1/4)`, the dyadic index interval is split at `⌊x⌋₊`, and the
four leaf bounds are added with the doubled constant. -/
theorem leaf_initial_positive_nonprincipal_split
    (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)), ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖) ≤ C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, X1, h1⟩ :=
    leaf_initial_positive_nonprincipal_low_first h4 ε hε hε10 A hA
  obtain ⟨C2, X2, h2⟩ :=
    leaf_initial_positive_nonprincipal_low_second h4 ε hε hε10 A hA
  obtain ⟨C3, X3, h3⟩ :=
    leaf_initial_positive_nonprincipal_high_first h4 ε hε hε10 A hA
  obtain ⟨C4, X4, h4b⟩ :=
    leaf_initial_positive_nonprincipal_high_second h4 ε hε hε10 A hA
  refine ⟨2 * (C1 + C2 + C3 + C4),
    max X1 (max X2 (max X3 (max X4 1))), ?_⟩
  intro x hx q hq hqA χ hχ
  have hx' : max X1 (max X2 (max X3 (max X4 1))) ≤ x := hx
  simp only [max_le_iff] at hx'
  obtain ⟨hX1, hX2, hX3, hX4, hx1⟩ := hx'
  let f : ℝ → ℝ := fun t : ℝ =>
    ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
        (k : ℂ) ^ Thm4.half t‖
  let F : ℝ := x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)
  have hc : Continuous f := by
    have hcont := Decomp312aSupplyAdd.integrand_continuous
      (fun (y : ℝ) (k : ℕ) => bump ((k : ℝ) / y) * lowerC1 y k) x 1 χ
    simpa only [f, one_mul] using hcont
  obtain ⟨S₁, S₂, hmem₁, hmem₂, hsep₁, hsep₂, hint⟩ :=
    integral_le_two_wellspaced_sums_t12910 f hc
      (fun t => norm_nonneg _) (Real.exp (Real.log x ^ (1 / 3 : ℝ)))
      (x ^ (0.45 - 2 * ε / 3))
  have hboundS : ∀ S : Finset ℝ,
      (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
        t ≤ x ^ (0.45 - 2 * ε / 3)) →
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
      (∑ t ∈ S, f t) ≤ (C1 + C2 + C3 + C4) * F := by
    intro S hS hsep
    let N1 : ℝ → ℂ := fun t =>
      ∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
        ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half t
    let N2 : ℝ → ℂ := fun t =>
      ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half t
    have hfloor1 : ⌊x / 2⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
    have hfloor2 : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_mono (by linarith)
    have hhn : ∀ t : ℝ, f t ≤ ‖N1 t‖ + ‖N2 t‖ := by
      intro t
      rw [show f t = ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half t‖ from rfl]
      rw [sum_Ioc_split_at
        (f := fun k => ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) *
          χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t) hfloor1 hfloor2]
      simpa only [N1, N2] using norm_add_le
        (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
          ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half t)
        (∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
          ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half t)
    have hpair : ∀ T : Finset ℝ,
        (∑ t ∈ T, f t) ≤ (∑ t ∈ T, ‖N1 t‖) + (∑ t ∈ T, ‖N2 t‖) := by
      intro T
      calc
        (∑ t ∈ T, f t) ≤ ∑ t ∈ T, (‖N1 t‖ + ‖N2 t‖) :=
          Finset.sum_le_sum fun t _ => hhn t
        _ = (∑ t ∈ T, ‖N1 t‖) + (∑ t ∈ T, ‖N2 t‖) := Finset.sum_add_distrib
    let Slo : Finset ℝ := S.filter (fun t : ℝ => t ≤ x ^ (1 / 4 : ℝ))
    let Shi : Finset ℝ := S.filter (fun t : ℝ => ¬ t ≤ x ^ (1 / 4 : ℝ))
    have hSlo_range : ∀ t ∈ Slo,
        Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧ t ≤ x ^ (1 / 4 : ℝ) := by
      intro t ht
      exact ⟨(hS t (Finset.mem_filter.mp ht).1).1, (Finset.mem_filter.mp ht).2⟩
    have hShi_range : ∀ t ∈ Shi,
        x ^ (1 / 4 : ℝ) ≤ t ∧ t ≤ x ^ (0.45 - 2 * ε / 3) := by
      intro t ht
      obtain ⟨htS, hnot⟩ := Finset.mem_filter.mp ht
      exact ⟨le_of_lt (not_le.mp hnot), (hS t htS).2⟩
    have hSlo_sep : ∀ s ∈ Slo, ∀ t ∈ Slo, s ≠ t → 1 ≤ |s - t| :=
      fun s hs t ht hne =>
        hsep s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1 hne
    have hShi_sep : ∀ s ∈ Shi, ∀ t ∈ Shi, s ≠ t → 1 ≤ |s - t| :=
      fun s hs t ht hne =>
        hsep s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1 hne
    have hSepS : (∑ t ∈ S, f t) = (∑ t ∈ Slo, f t) + (∑ t ∈ Shi, f t) :=
      (Finset.sum_filter_add_sum_filter_not S
        (fun t : ℝ => t ≤ x ^ (1 / 4 : ℝ)) f).symm
    have h1b : (∑ t ∈ Slo, ‖N1 t‖) ≤ C1 * F := by
      have hb := h1 x hX1 q hq hqA χ hχ Slo hSlo_range hSlo_sep
      simpa only [N1, F, mul_assoc] using hb
    have h2b : (∑ t ∈ Slo, ‖N2 t‖) ≤ C2 * F := by
      have hb := h2 x hX2 q hq hqA χ hχ Slo hSlo_range hSlo_sep
      simpa only [N2, F, mul_assoc] using hb
    have h3b : (∑ t ∈ Shi, ‖N1 t‖) ≤ C3 * F := by
      have hb := h3 x hX3 q hq hqA χ hχ Shi hShi_range hShi_sep
      simpa only [N1, F, mul_assoc] using hb
    have h4c : (∑ t ∈ Shi, ‖N2 t‖) ≤ C4 * F := by
      have hb := h4b x hX4 q hq hqA χ hχ Shi hShi_range hShi_sep
      simpa only [N2, F, mul_assoc] using hb
    rw [hSepS]
    calc
      (∑ t ∈ Slo, f t) + (∑ t ∈ Shi, f t)
          ≤ ((∑ t ∈ Slo, ‖N1 t‖) + (∑ t ∈ Slo, ‖N2 t‖)) +
            ((∑ t ∈ Shi, ‖N1 t‖) + (∑ t ∈ Shi, ‖N2 t‖)) :=
            add_le_add (hpair Slo) (hpair Shi)
      _ ≤ ((C1 * F + C2 * F) + (C3 * F + C4 * F)) :=
            add_le_add (add_le_add h1b h2b) (add_le_add h3b h4c)
      _ = (C1 + C2 + C3 + C4) * F := by ring
  have hS1 : (∑ t ∈ S₁, f t) ≤ (C1 + C2 + C3 + C4) * F :=
    hboundS S₁ hmem₁ hsep₁
  have hS2 : (∑ t ∈ S₂, f t) ≤ (C1 + C2 + C3 + C4) * F :=
    hboundS S₂ hmem₂ hsep₂
  calc
    (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
      f t) ≤ (∑ t ∈ S₁, f t) + (∑ t ∈ S₂, f t) := hint
    _ ≤ (C1 + C2 + C3 + C4) * F + (C1 + C2 + C3 + C4) * F :=
          add_le_add hS1 hS2
    _ = 2 * (C1 + C2 + C3 + C4) * x ^ (1 / 2 : ℝ) *
          Real.log x ^ (-A) := by
          simp only [F]
          ring

end LeanLab.BHP1997.Recut884_T131DiscardedSplit1208
