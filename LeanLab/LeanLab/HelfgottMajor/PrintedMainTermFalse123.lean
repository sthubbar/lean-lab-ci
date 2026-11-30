/-
P0014 Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, Theorem 1.1, page 3.

Right after Theorem 1.1 the paper normalizes the Fourier transform over the whole line and
says "Of course, η̂_♥(−δ) is just √(2π)e^{−2π²δ²}". The lab statement
`LeanLab.HelfgottMajor.Decomp123.Theorem11` uses instead `fhat etaHeart`, the transform of
the weight extended by zero to `t ≤ 0`, whose value at `δ = 0` is `√(π/2)`.

This file proves that the PRINTED reading of the main term is false: at `q = 1`, `δ = 0`
and every `x ≥ 10^13` the printed inequality of Theorem 1.1 fails, unconditionally.
The route is Chebyshev's explicit bound `ψ(y) ≤ log 4 · y + 2 √y log y` from Mathlib,
discrete Abel summation against the decreasing Gaussian weight, and a sum against integral
comparison. For `10^8 ≤ x` up to about `2.7 · 10^11` the printed error allowance
`650512/√x` exceeds `√(π/2)`, so there the two readings cannot be told apart; the
threshold `10^13` is where the proof below has room.

AI-written Lean code, Claude, 2026-11-29. Checked only by the Lean kernel.
Ternary Goldbach is a theorem, Helfgott 2013; binary Goldbach is OPEN.
-/
import Mathlib
import LeanLab.HelfgottArcs.Statements

namespace LeanLab.HelfgottMajor.PrintedMainTermFalse123

open LeanLab.HelfgottArcs MeasureTheory Set Finset Real
open scoped ArithmeticFunction

/-! ### The value of the lab main term at `δ = 0` -/

/-- P0014 page 3, the remark after Theorem 1.1, at `δ = 0`: for the weight on `(0, ∞)`
extended by zero the transform is `√(π/2)`, half the printed `√(2π)`. -/
theorem fhat_etaHeart_zero : fhat etaHeart 0 = ((√(π / 2) : ℝ) : ℂ) := by
  have hind : etaHeart = (Ioi (0 : ℝ)).indicator (fun t => exp (-(1 / 2) * t ^ 2)) := by
    funext t
    unfold etaHeart
    by_cases ht : 0 < t
    · rw [if_pos ht, indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht)]; ring_nf
    · rw [if_neg ht, indicator_of_notMem (show t ∉ Ioi (0:ℝ) from ht)]
  unfold fhat
  have he : ∀ y : ℝ, e (-(y * 0)) = 1 := by intro y; simp [e]
  simp only [he, one_mul]
  rw [integral_complex_ofReal, hind, integral_indicator measurableSet_Ioi,
    integral_gaussian_Ioi]
  congr 1
  rw [show π / (1 / 2) = 2 ^ 2 * (π / 2) by ring, sqrt_mul (by positivity),
    sqrt_sq (by norm_num)]
  ring

/-- `√(2π) = 2 √(π/2)`: the printed main term coefficient is twice the lab one. -/
theorem sqrt_two_pi_eq : √(2 * π) = 2 * √(π / 2) := by
  rw [show 2 * π = 2 ^ 2 * (π / 2) by ring, sqrt_mul (by positivity), sqrt_sq (by norm_num)]

theorem sqrt_two_pi_ge : (2.5 : ℝ) ≤ √(2 * π) := by
  apply le_sqrt_of_sq_le
  have := pi_gt_d2
  norm_num at this ⊢
  linarith

/-- The error allowance of Theorem 1.1 at `q = 1` is below `0.21` once `x ≥ 10^13`. -/
theorem allowance_le {x : ℝ} (hx : (1e13 : ℝ) ≤ x) :
    (5.281e-22 + 1 / √x * (650400 / √1 + 112) : ℝ) ≤ 0.21 := by
  have hs : (3.1e6 : ℝ) ≤ √x := by
    apply le_sqrt_of_sq_le
    norm_num at hx ⊢
    linarith
  have h1 : 1 / √x ≤ 1 / 3.1e6 := one_div_le_one_div_of_le (by norm_num) hs
  rw [sqrt_one]
  have h2 : 1 / √x * (650400 / 1 + 112) ≤ 1 / 3.1e6 * (650400 / 1 + 112) :=
    mul_le_mul_of_nonneg_right h1 (by norm_num)
  norm_num at h2 ⊢
  linarith

/-! ### Fallback: the lab conclusion and the printed conclusion are incompatible -/

/-- P0014 page 3. For `x ≥ 10^13` and a character mod 1, the lab conclusion of Theorem 1.1
at `δ = 0`, main term `fhat etaHeart 0 · x = √(π/2) x`, and the printed conclusion, main
term `√(2π) e^{−2π²δ²} x` at `δ = 0`, cannot both hold: the main terms differ by more than
`1.25 x` while twice the error allowance is below `0.42 x`. No prime number input. -/
theorem lab_and_printed_incompatible (x : ℝ) (hx : (1e13 : ℝ) ≤ x)
    (χ : DirichletCharacter ℂ 1)
    (hlab : MajorShape etaHeart χ 0 x (5.281e-22 + 1 / √x * (650400 / √1 + 112)))
    (hprinted : ‖Schi etaHeart χ 0 x
        - ((√(2 * π) * exp (-2 * π ^ 2 * (0 : ℝ) ^ 2) : ℝ) : ℂ) * (x : ℂ)‖
      ≤ (5.281e-22 + 1 / √x * (650400 / √1 + 112)) * x) : False := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hB := allowance_le hx
  unfold MajorShape at hlab
  rw [if_pos rfl, neg_zero, fhat_etaHeart_zero] at hlab
  have h0 : exp (-2 * π ^ 2 * (0 : ℝ) ^ 2) = 1 := by simp
  rw [h0, mul_one] at hprinted
  have htri : ‖((√(π / 2) : ℝ) : ℂ) * (x : ℂ) - ((√(2 * π) : ℝ) : ℂ) * (x : ℂ)‖
      ≤ ‖Schi etaHeart χ 0 x - ((√(π / 2) : ℝ) : ℂ) * (x : ℂ)‖
        + ‖Schi etaHeart χ 0 x - ((√(2 * π) : ℝ) : ℂ) * (x : ℂ)‖ := by
    rw [← norm_neg (Schi etaHeart χ 0 x - ((√(π / 2) : ℝ) : ℂ) * (x : ℂ))]
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    congr 1; ring
  have hval : ‖((√(π / 2) : ℝ) : ℂ) * (x : ℂ) - ((√(2 * π) : ℝ) : ℂ) * (x : ℂ)‖
      = √(π / 2) * x := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, sqrt_two_pi_eq, show √(π / 2) * x - 2 * √(π / 2) * x
        = -(√(π / 2) * x) by ring, abs_neg, abs_of_nonneg (by positivity)]
  have h25 := sqrt_two_pi_ge
  rw [sqrt_two_pi_eq] at h25
  have h125 : 1.25 * x ≤ √(π / 2) * x := mul_le_mul_of_nonneg_right (by linarith) hx0.le
  have hBx : (5.281e-22 + 1 / √x * (650400 / √1 + 112)) * x ≤ 0.21 * x :=
    mul_le_mul_of_nonneg_right hB hx0.le
  rw [hval] at htri
  linarith

/-! ### Chebyshev input -/

/-- Mathlib's `Chebyshev.psi_le`, made affine: `ψ(y) ≤ 1.8 y + 6750` for all `y ≥ 0`.
With `u = y^{1/4}`: `log y ≤ 4u`, so `2 √y log y ≤ 8u³ ≤ 0.41 u⁴ + 6750`. -/
theorem psi_le_affine (y : ℝ) (hy : 0 ≤ y) : Chebyshev.psi y ≤ 1.8 * y + 6750 := by
  by_cases h1 : y < 1
  · rw [Chebyshev.psi_eq_zero_of_lt_two (by linarith)]; linarith
  push Not at h1
  have h := Chebyshev.psi_le h1
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √y := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = √s := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by rw [hs]; exact one_le_sqrt.mpr h1
  have hu1 : 1 ≤ u := by rw [hu]; exact one_le_sqrt.mpr hs1
  have hss : s * s = y := by rw [hs]; exact mul_self_sqrt hy
  have huu : u * u = s := by rw [hu]; exact mul_self_sqrt (by linarith)
  have hy4 : y = u ^ 4 := by
    calc y = s * s := hss.symm
      _ = (u * u) * (u * u) := by rw [huu]
      _ = u ^ 4 := by ring
  have hlog : log y ≤ 4 * u := by
    rw [hy4, log_pow]
    have := log_le_sub_one_of_pos (show 0 < u by linarith)
    push_cast
    linarith
  have h4 : log 4 ≤ 1.39 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    have := log_two_lt_d9
    push_cast
    linarith
  rw [← hs] at h
  have a1 : log 4 * y ≤ 1.39 * y := mul_le_mul_of_nonneg_right h4 hy
  have a2 : 2 * s * log y ≤ 2 * s * (4 * u) :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  have a3 : 2 * s * (4 * u) = 8 * u ^ 3 := by rw [← huu]; ring
  have key : 8 * u ^ 3 ≤ 0.41 * u ^ 4 + 6750 := by
    nlinarith [mul_nonneg (sq_nonneg (u - 15)) (show 0 ≤ u ^ 2 + 10 * u + 75 by positivity),
      pow_nonneg (show 0 ≤ u by linarith) 4]
  linarith

/-- The partial sums of `Λ` are `ψ`. -/
theorem sum_range_vonMangoldt (N : ℕ) : ∑ n ∈ range (N + 1), Λ n = Chebyshev.psi (N : ℝ) := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  congr 1
  ext n
  simp

/-! ### Discrete Abel summation against an antitone weight -/

/-- Abel summation, inequality form: if all partial sums of `d` are nonnegative and `g` is
antitone, then `g N · Σ_{n ≤ N} d n ≤ Σ_{n ≤ N} d n g n`. -/
theorem abel_antitone (d g : ℕ → ℝ) (hg : Antitone g)
    (hD : ∀ N, 0 ≤ ∑ n ∈ range (N + 1), d n) (N : ℕ) :
    g N * ∑ n ∈ range (N + 1), d n ≤ ∑ n ∈ range (N + 1), d n * g n := by
  induction N with
  | zero => simp [mul_comm]
  | succ N ih =>
    rw [sum_range_succ _ (N + 1), sum_range_succ (fun n => d n * g n) (N + 1)]
    have h1 : g (N + 1) * ∑ n ∈ range (N + 1), d n ≤ g N * ∑ n ∈ range (N + 1), d n :=
      mul_le_mul_of_nonneg_right (hg (Nat.le_succ N)) (hD N)
    have h2 : g (N + 1) * (∑ n ∈ range (N + 1), d n + d (N + 1))
        = g (N + 1) * ∑ n ∈ range (N + 1), d n + d (N + 1) * g (N + 1) := by ring
    linarith

/-- Comparison of weighted sums through partial sums: if the partial sums of `a` are below
those of `b` and `g` is antitone and nonnegative, then `Σ a n g n ≤ Σ b n g n`. -/
theorem sum_mul_le_of_partial_le (a b g : ℕ → ℝ) (hg : Antitone g) (hg0 : ∀ n, 0 ≤ g n)
    (hab : ∀ N, ∑ n ∈ range (N + 1), a n ≤ ∑ n ∈ range (N + 1), b n) (N : ℕ) :
    ∑ n ∈ range (N + 1), a n * g n ≤ ∑ n ∈ range (N + 1), b n * g n := by
  have hD : ∀ M, 0 ≤ ∑ n ∈ range (M + 1), (b n - a n) := by
    intro M; rw [sum_sub_distrib]; linarith [hab M]
  have h := abel_antitone (fun n => b n - a n) g hg hD N
  have h0 : 0 ≤ g N * ∑ n ∈ range (N + 1), (b n - a n) := mul_nonneg (hg0 N) (hD N)
  have h1 : ∑ n ∈ range (N + 1), (b n - a n) * g n
      = ∑ n ∈ range (N + 1), b n * g n - ∑ n ∈ range (N + 1), a n * g n := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun n _ => by ring
  linarith

/-! ### The Gaussian sum against its integral -/

/-- Sum against integral for the decreasing Gaussian:
`Σ_{1 ≤ n ≤ N} e^{−(n/x)²/2} ≤ ∫_0^∞ e^{−(t/x)²/2} dt = x √(2π)/2`. -/
theorem sum_gauss_le (x : ℝ) (hx : 0 < x) (N : ℕ) :
    ∑ i ∈ range N, exp (-(((i + 1 : ℕ) : ℝ) / x) ^ 2 / 2) ≤ x * √(2 * π) / 2 := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1 / (2 * x ^ 2) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have hanti : AntitoneOn (fun t : ℝ => exp (-b * t ^ 2)) (Icc (0 : ℝ) (0 + (N : ℕ))) := by
    intro s hs t _ hst
    apply exp_le_exp.mpr
    have h2 : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs.1 hst 2
    nlinarith
  have h1 := hanti.sum_le_integral
  have h2 : ∫ t in (0 : ℝ)..(0 + (N : ℕ)), exp (-b * t ^ 2)
      ≤ ∫ t in Ioi (0 : ℝ), exp (-b * t ^ 2) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    exact setIntegral_mono_set (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr hb0)
      (Filter.Eventually.of_forall fun t => (exp_pos _).le) Ioc_subset_Ioi_self.eventuallyLE
  rw [integral_gaussian_Ioi] at h2
  have h3 : √(π / b) = x * √(2 * π) := by
    rw [show π / b = x ^ 2 * (2 * π) by rw [hb]; field_simp, sqrt_mul (sq_nonneg x),
      sqrt_sq hx.le]
  have h4 : ∀ i ∈ range N, exp (-(((i + 1 : ℕ) : ℝ) / x) ^ 2 / 2)
      = exp (-b * (0 + ((i + 1 : ℕ) : ℝ)) ^ 2) := by
    intro i _
    congr 1
    rw [hb]
    field_simp
    ring
  rw [sum_congr rfl h4]
  linarith

/-! ### The Gaussian prime sum is at most `0.9 √(2π) x + 6750` -/

/-- Partial sums of P0014 display 1.8 at `q = 1`, `δ = 0` with the Gaussian weight:
`Σ_{n ≤ N} Λ(n) e^{−(n/x)²/2} ≤ 6750 + 0.9 √(2π) x`, by Chebyshev and Abel summation. -/
theorem partial_sum_le (x : ℝ) (hx : 0 < x) (N : ℕ) :
    ∑ n ∈ range (N + 1), Λ n * exp (-((n : ℝ) / x) ^ 2 / 2) ≤ 6750 + 0.9 * (x * √(2 * π)) := by
  have hg : Antitone (fun n : ℕ => exp (-((n : ℝ) / x) ^ 2 / 2)) := by
    intro m n hmn
    apply exp_le_exp.mpr
    have hc : (m : ℝ) / x ≤ (n : ℝ) / x := by gcongr
    have h2 : ((m : ℝ) / x) ^ 2 ≤ ((n : ℝ) / x) ^ 2 := pow_le_pow_left₀ (by positivity) hc 2
    linarith
  have hb : ∀ M : ℕ, ∑ n ∈ range (M + 1), (if n = 0 then (6750 : ℝ) else 1.8)
      = 6750 + 1.8 * M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [sum_range_succ, ih, if_neg (Nat.succ_ne_zero M)]; push_cast; ring
  have hab : ∀ M : ℕ, ∑ n ∈ range (M + 1), Λ n
      ≤ ∑ n ∈ range (M + 1), (if n = 0 then (6750 : ℝ) else 1.8) := by
    intro M
    rw [sum_range_vonMangoldt, hb]
    linarith [psi_le_affine (M : ℝ) (Nat.cast_nonneg M)]
  have h := sum_mul_le_of_partial_le (fun n => Λ n) (fun n => if n = 0 then (6750 : ℝ) else 1.8)
    (fun n : ℕ => exp (-((n : ℝ) / x) ^ 2 / 2)) hg (fun n => (exp_pos _).le) hab N
  refine h.trans ?_
  rw [sum_range_succ']
  have h5 : ∑ k ∈ range N, (if k + 1 = 0 then (6750 : ℝ) else 1.8)
        * exp (-(((k + 1 : ℕ) : ℝ) / x) ^ 2 / 2)
      = 1.8 * ∑ k ∈ range N, exp (-(((k + 1 : ℕ) : ℝ) / x) ^ 2 / 2) := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [if_neg (Nat.succ_ne_zero k)]
  rw [h5]
  have h6 := sum_gauss_le x hx N
  have h7 : (if (0 : ℕ) = 0 then (6750 : ℝ) else 1.8) * exp (-(((0 : ℕ) : ℝ) / x) ^ 2 / 2)
      = 6750 := by simp
  rw [h7]
  linarith

/-- The full Gaussian prime sum with the lab weight: `Σ Λ(n) η_♥(n/x) ≤ 6750 + 0.9 √(2π) x`. -/
theorem tsum_le (x : ℝ) (hx : 0 < x) :
    ∑' n : ℕ, Λ n * etaHeart (n / x) ≤ 6750 + 0.9 * (x * √(2 * π)) := by
  have hterm : ∀ n : ℕ, Λ n * etaHeart (n / x) = Λ n * exp (-((n : ℝ) / x) ^ 2 / 2) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · unfold etaHeart
      rw [if_pos (by positivity)]
  have hnn : ∀ n : ℕ, 0 ≤ Λ n * etaHeart (n / x) := by
    intro n
    rw [hterm]
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (exp_pos _).le
  apply Real.tsum_le_of_sum_range_le hnn
  intro n
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ n))
    (fun i _ _ => hnn i)) ?_
  rw [sum_congr rfl fun i _ => hterm i]
  exact partial_sum_le x hx n

/-- P0014 display 1.8 at `q = 1`, `δ = 0`: the twisted sum is the real Gaussian prime sum. -/
theorem Schi_one_zero (x : ℝ) (χ : DirichletCharacter ℂ 1) :
    Schi etaHeart χ 0 x = ((∑' n : ℕ, Λ n * etaHeart (n / x) : ℝ) : ℂ) := by
  unfold Schi
  rw [Complex.ofReal_tsum]
  congr 1
  funext n
  have h1 : ((n : ℕ) : ZMod 1) = 1 := Subsingleton.elim _ _
  have h2 : e (0 * (n : ℝ) / x) = 1 := by simp [e]
  rw [h1, map_one, h2]
  push_cast
  ring

/-! ### The printed reading of Theorem 1.1 is false -/

/-- FALSE as printed. P0014 page 3, Theorem 1.1 with the main term read by the remark
"Of course, η̂_♥(−δ) is just √(2π)e^{−2π²δ²}": at `q = 1`, `δ = 0` and EVERY `x ≥ 10^13` the
printed inequality fails, unconditionally. The left side is the printed bound `|E| x`, the
right side is `|S − √(2π) e^{−2π²δ²} x|` at `δ = 0`. -/
theorem printed_bound_fails (x : ℝ) (hx : (1e13 : ℝ) ≤ x) (χ : DirichletCharacter ℂ 1) :
    (5.281e-22 + 1 / √x * (650400 / √1 + 112)) * x
      < ‖Schi etaHeart χ 0 x
          - ((√(2 * π) * exp (-2 * π ^ 2 * (0 : ℝ) ^ 2) : ℝ) : ℂ) * (x : ℂ)‖ := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hB := allowance_le hx
  have h0 : exp (-2 * π ^ 2 * (0 : ℝ) ^ 2) = 1 := by simp
  rw [h0, mul_one, Schi_one_zero, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  have hs := tsum_le x hx0
  have h25 : 2.5 * x ≤ √(2 * π) * x := mul_le_mul_of_nonneg_right sqrt_two_pi_ge hx0.le
  have hBx : (5.281e-22 + 1 / √x * (650400 / √1 + 112)) * x ≤ 0.21 * x :=
    mul_le_mul_of_nonneg_right hB hx0.le
  have habs := neg_le_abs (∑' n : ℕ, Λ n * etaHeart (n / x) - √(2 * π) * x)
  norm_num at hx
  linarith

/-- FALSE as printed. The conclusion of P0014 Theorem 1.1, page 3, with the printed main
term `I_{q=1} √(2π) e^{−2π²δ²} x`, does not hold for all `x ≥ 10^8`, primitive `χ mod q`,
`q ≤ 300000`, `|δ| ≤ 4r/q`. Counterexample: `q = 1`, `δ = 0`, `x = 10^13`. -/
theorem printed_theorem_1_1_false :
    ¬ (∀ x : ℝ, 10 ^ 8 ≤ x → ∀ (q : ℕ) [NeZero q], q ≤ 300000 →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ δ : ℝ, |δ| ≤ 4 * 300000 / q →
          ‖Schi etaHeart χ δ x
              - (if q = 1 then ((√(2 * π) * exp (-2 * π ^ 2 * δ ^ 2) : ℝ) : ℂ) * (x : ℂ)
                  else 0)‖
            ≤ (5.281e-22 + 1 / √x * (650400 / √q + 112)) * x) := by
  intro h
  have h1 := h 1e13 (by norm_num) 1 (by norm_num) 1
    DirichletCharacter.isPrimitive_one_level_one 0 (by norm_num)
  have h2 := printed_bound_fails 1e13 le_rfl 1
  rw [if_pos rfl, Nat.cast_one] at h1
  exact absurd h1 (not_le.mpr h2)

/-- The same with the GRH input of the lab statement kept as a hypothesis: the printed
reading of Theorem 1.1 would refute the verified input `HelfgottInput`. -/
theorem printed_theorem_1_1_refutes_input
    (h : HelfgottInput → ∀ x : ℝ, 10 ^ 8 ≤ x → ∀ (q : ℕ) [NeZero q], q ≤ 300000 →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ δ : ℝ, |δ| ≤ 4 * 300000 / q →
          ‖Schi etaHeart χ δ x
              - (if q = 1 then ((√(2 * π) * exp (-2 * π ^ 2 * δ ^ 2) : ℝ) : ℂ) * (x : ℂ)
                  else 0)‖
            ≤ (5.281e-22 + 1 / √x * (650400 / √q + 112)) * x) :
    ¬ HelfgottInput := fun hG => printed_theorem_1_1_false (h hG)

end LeanLab.HelfgottMajor.PrintedMainTermFalse123

#print axioms LeanLab.HelfgottMajor.PrintedMainTermFalse123.fhat_etaHeart_zero
#print axioms LeanLab.HelfgottMajor.PrintedMainTermFalse123.lab_and_printed_incompatible
#print axioms LeanLab.HelfgottMajor.PrintedMainTermFalse123.psi_le_affine
#print axioms LeanLab.HelfgottMajor.PrintedMainTermFalse123.tsum_le
#print axioms LeanLab.HelfgottMajor.PrintedMainTermFalse123.printed_bound_fails
#print axioms LeanLab.HelfgottMajor.PrintedMainTermFalse123.printed_theorem_1_1_false
#print axioms LeanLab.HelfgottMajor.PrintedMainTermFalse123.printed_theorem_1_1_refutes_input
