import LeanLab.PNTPort.Gallagher.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
Low frequency transfer for the semiprime coefficient of Kumchev and Liu 2007.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task913

open Complex Finset
open LeanLab.PNTPort.LargeSieve (e e_add norm_e)
open LeanLab.PNTPort.Gallagher (norm_e_sub_one)
open scoped BigOperators

/-- P0088 page 15, the low frequency part of the semiprime estimate.
Finite Abel summation bounds the twisted sum in terms of the largest
untwisted prefix and the variation of the logarithmic phase. -/
theorem logPhase_sum_le_of_prefix {N : ℕ} {c : ℕ → ℂ} {R : ℝ} (t : ℝ)
    (hprefix : ∀ k ≤ N, ‖∑ m ∈ range k, c m‖ ≤ R) :
    ‖∑ m ∈ range N, c m * e (Real.log m * t)‖ ≤
      R * (1 + 2 * Real.pi * |t| * Real.log (N - 1 : ℕ)) := by
  let g (m : ℕ) := e (Real.log m * t)
  have hR : 0 ≤ R := by simpa using hprefix 0 (Nat.zero_le _)
  have hparts : (∑ m ∈ range N, c m * g m) =
      (∑ m ∈ range N, c m) * g (N - 1) -
        ∑ i ∈ range (N - 1),
          (∑ j ∈ range (i + 1), c j) * (g (i + 1) - g i) := by
    simpa only [smul_eq_mul] using sum_range_by_parts' (n := N) (f := c) (g := g)
  have hstep (i : ℕ) : ‖g (i + 1) - g i‖ ≤
      2 * Real.pi * |t| * (Real.log (i + 1 : ℕ) - Real.log i) := by
    let d := Real.log (i + 1 : ℕ) - Real.log i
    have hd : 0 ≤ d := by
      by_cases hi : i = 0
      · simp [d, hi]
      exact sub_nonneg.mpr
        (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hi) (by exact_mod_cast Nat.le_succ i))
    have hphase : g (i + 1) = e (d * t) * g i := by
      dsimp [g]
      rw [← e_add]
      congr 1
      dsimp [d]
      ring
    rw [hphase, ← sub_one_mul, norm_mul, norm_e, mul_one, norm_e_sub_one]
    calc
      _ ≤ 2 * |Real.pi * (d * t)| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
      _ = _ := by
        rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hd]
        ring
  change ‖∑ m ∈ range N, c m * g m‖ ≤ _
  rw [hparts]
  calc
    _ ≤ ‖(∑ m ∈ range N, c m) * g (N - 1)‖ +
        ‖∑ i ∈ range (N - 1), (∑ j ∈ range (i + 1), c j) * (g (i + 1) - g i)‖ :=
      norm_sub_le _ _
    _ ≤ R + ∑ i ∈ range (N - 1),
        R * (2 * Real.pi * |t| * (Real.log (i + 1 : ℕ) - Real.log i)) := by
      apply add_le_add
      · rw [norm_mul, norm_e, mul_one]
        exact hprefix _ le_rfl
      · apply norm_sum_le_of_le
        intro i hi
        rw [norm_mul]
        have hiN := mem_range.mp hi
        exact mul_le_mul (hprefix _ (by omega)) (hstep i) (norm_nonneg _) hR
    _ = _ := by
      simp_rw [← mul_assoc, ← mul_sum]
      rw [sum_range_sub (fun i : ℕ => Real.log i)]
      simp only [Nat.cast_zero, Real.log_zero, sub_zero]
      ring



open MeasureTheory Set
open scoped Topology

/-- P0088 page 5 hypothesis A2.2 and page 15. CONDITIONAL on the explicit
prefix bound. It implies the low frequency integral bound for the same
coefficient and support. -/
theorem logSpectrum_low_integral_le_of_prefix {Y P : ℝ} {N : ℕ} {S : Finset ℕ}
    {c : ℕ → ℂ} (hY : 0 < Y) (hP : 0 < P) (hS : S ⊆ Finset.range N)
    (hprefix : ∀ k ≤ N, ‖∑ m ∈ S.filter (fun m => m < k), c m‖ ≤
      Real.sqrt Y / (2 * P ^ (34 : ℕ) *
        (1 + 2 * Real.pi * P ^ (64 : ℕ) * Real.log (N - 1 : ℕ)))) :
    (∫ t in Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)),
      ‖∑ m ∈ S, c m * e (Real.log m * t)‖ ^ 2) ≤ Y * P ^ (-4 : ℤ) := by
  classical
  let T := P ^ (64 : ℕ)
  let K := 1 + 2 * Real.pi * T * Real.log (N - 1 : ℕ)
  let R := Real.sqrt Y / (2 * P ^ (34 : ℕ) * K)
  let d (m : ℕ) := if m ∈ S then c m else 0
  let f (t : ℝ) := ‖∑ m ∈ S, c m * e (Real.log m * t)‖ ^ 2
  have hT : 0 < T := pow_pos hP _
  have hlog : 0 ≤ Real.log (N - 1 : ℕ) := by
    by_cases hzero : N - 1 = 0
    · simp [hzero]
    · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hzero)
  have hK : 0 < K := by dsimp [K]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hprefix' (k : ℕ) (hk : k ≤ N) : ‖∑ m ∈ range k, d m‖ ≤ R := by
    have hset : (range k).filter (fun m => m ∈ S) = S.filter (fun m => m < k) := by
      ext m
      simp [and_comm]
    simpa only [d, ← Finset.sum_filter, hset, R, K, T] using
      (show ‖∑ m ∈ (range k).filter (fun m => m ∈ S), c m‖ ≤ R from
        hset.symm ▸ hprefix k hk)
  have hpoint (t : ℝ) (ht : t ∈ Icc (-T) T) :
      f t ≤ (Real.sqrt Y / (2 * P ^ (34 : ℕ))) ^ 2 := by
    have hsum : (∑ m ∈ range N, d m * e (Real.log m * t)) =
        ∑ m ∈ S, c m * e (Real.log m * t) := by
      rw [← Finset.sum_subset hS (f := fun m => d m * e (Real.log m * t))
        (fun m _ hm => by simp [d, hm])]
      exact Finset.sum_congr rfl fun m hm => by simp [d, hm]
    have hnorm := logPhase_sum_le_of_prefix t hprefix'
    rw [hsum] at hnorm
    have hweight : 1 + 2 * Real.pi * |t| * Real.log (N - 1 : ℕ) ≤ K := by
      dsimp [K]
      gcongr
      exact abs_le.mpr ht
    have hbound : ‖∑ m ∈ S, c m * e (Real.log m * t)‖ ≤
        Real.sqrt Y / (2 * P ^ (34 : ℕ)) := calc
      _ ≤ R * (1 + 2 * Real.pi * |t| * Real.log (N - 1 : ℕ)) := hnorm
      _ ≤ R * K := mul_le_mul_of_nonneg_left hweight hR
      _ = _ := by dsimp [R]; field_simp
    exact pow_le_pow_left₀ (norm_nonneg _) hbound 2
  have hf : Continuous f := by
    unfold f e
    fun_prop
  have hle : -T ≤ T := by linarith
  have hint : (∫ t in -T..T, f t) ≤
      ∫ _ in -T..T, (Real.sqrt Y / (2 * P ^ (34 : ℕ))) ^ 2 :=
    intervalIntegral.integral_mono_on hle (hf.intervalIntegrable _ _) intervalIntegrable_const hpoint
  change (∫ t in Icc (-T) T, f t) ≤ _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  refine hint.trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
  calc
    _ = Y / (2 * P ^ (4 : ℕ)) := by
      dsimp [T]
      rw [div_pow, Real.sq_sqrt hY.le]
      field_simp
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left hY.le (pow_pos hP _)
      nlinarith [pow_pos hP 4]

/-- P0088 page 5 hypothesis A2.2 and page 15. At the paper scale a
uniform prefix bound with logarithmic saving of exponent 98B plus two
implies the low-band estimate for either type of character. -/
theorem logSpectrum_low_of_logSaving_prefix {X B ε : ℝ}
    (hX : Real.exp 1 < X) (hB : 0 < B) (hε : 0 < ε)
    (hlarge : 2 * (1 + 2 * Real.pi * (7 / 24 + ε / 4)) ≤ Real.log X)
    {S : Finset ℕ} (c : ℕ → ℂ)
    (hS : S ⊆ Finset.range (⌊Real.sqrt (X ^ (7 / 12 + ε / 2 : ℝ))⌋₊ + 1))
    (hprefix : ∀ k : ℕ,
      ‖∑ m ∈ S.filter (fun m => m < k), c m‖ ≤
        Real.sqrt (X ^ (7 / 12 + ε / 2 : ℝ)) * Real.log X ^ (-(98 * B + 2))) :
    let Y := X ^ (7 / 12 + ε / 2 : ℝ)
    let P := Real.log X ^ B
    (∫ t in Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)),
      ‖∑ m ∈ S, c m * e (Real.log m * t)‖ ^ 2) ≤ Y * P ^ (-4 : ℤ) := by
  intro Y P
  let θ : ℝ := 7 / 24 + ε / 4
  let A := 98 * B + 2
  have hθ : 0 < θ := by dsimp [θ]; linarith
  let L := Real.log X
  let M := Real.sqrt Y
  let N := ⌊M⌋₊ + 1
  let K := 1 + 2 * Real.pi * P ^ (64 : ℕ) * Real.log (N - 1 : ℕ)
  have hX0 : 0 < X := (Real.exp_pos _).trans hX
  have hX1 : 1 ≤ X := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hL1 : 1 ≤ L := by
    simpa [L, Real.log_exp] using (Real.log_lt_log (Real.exp_pos _) hX).le
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  have hP : 0 < P := zero_lt_one.trans_le hP1
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hM : M = X ^ θ := by
    dsimp [M, Y, θ]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]
    congr 1
    ring
  have hM1 : 1 ≤ M := by rw [hM]; exact Real.one_le_rpow hX1 hθ.le
  have hloge : Real.log M = θ * L := by rw [hM, Real.log_rpow hX0, mul_comm]
  have hN : N - 1 = ⌊M⌋₊ := Nat.add_sub_cancel _ _
  have hfloor1 : (1 : ℝ) ≤ (N - 1 : ℕ) := by
    have hn : (1 : ℕ) ≤ ⌊M⌋₊ := Nat.le_floor (by exact_mod_cast hM1)
    rw [hN]
    exact_mod_cast hn
  have hlog : Real.log (N - 1 : ℕ) ≤ θ * L := by
    rw [← hloge, hN]
    exact Real.log_le_log (by simpa only [hN] using zero_lt_one.trans_le hfloor1)
      (Nat.floor_le (Real.sqrt_nonneg _))
  have hlog0 : 0 ≤ Real.log (N - 1 : ℕ) := Real.log_nonneg hfloor1
  have hK : 0 < K := by dsimp [K]; positivity
  have hKle : K ≤ (1 + 2 * Real.pi * θ) * (P ^ (64 : ℕ) * L) := calc
    K ≤ 1 + 2 * Real.pi * P ^ (64 : ℕ) * (θ * L) := by
      dsimp only [K]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog (by positivity))
    _ ≤ P ^ (64 : ℕ) * L + 2 * Real.pi * P ^ (64 : ℕ) * (θ * L) :=
      add_le_add (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) hL1) le_rfl
    _ = _ := by ring
  have hP98 : P ^ (98 : ℕ) = L ^ (98 * B : ℝ) := by
    change (L ^ B) ^ (98 : ℕ) = _
    rw [← Real.rpow_mul_natCast hL.le]
    congr 1
    push_cast
    ring
  have hden : 2 * P ^ (34 : ℕ) * K ≤ L ^ A := calc
    _ ≤ 2 * P ^ (34 : ℕ) * ((1 + 2 * Real.pi * θ) * (P ^ (64 : ℕ) * L)) :=
      mul_le_mul_of_nonneg_left hKle (by positivity)
    _ = (2 * (1 + 2 * Real.pi * θ)) * (P ^ (98 : ℕ) * L) := by ring
    _ ≤ L * (P ^ (98 : ℕ) * L) := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = L ^ A := by
      rw [hP98, show A = 1 + (98 * B + 1) by dsimp [A]; ring,
        Real.rpow_add hL, Real.rpow_add hL, Real.rpow_one]
  refine logSpectrum_low_integral_le_of_prefix (c := c) hY hP hS (fun k _ => ?_)
  refine (hprefix k).trans ?_
  change M * L ^ (-A) ≤ M / (2 * P ^ (34 : ℕ) * K)
  rw [Real.rpow_neg hL.le, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden

end LeanLab.KumchevLiu2007.Task913
