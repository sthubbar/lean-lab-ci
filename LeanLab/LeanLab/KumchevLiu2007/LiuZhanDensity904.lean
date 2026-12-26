import LeanLab.KumchevLiu2007.ThetaZeroDensity749
import LeanLab.KumchevLiu2007.VonMangoldtZeroTransfer870
import LeanLab.KumchevLiu2007.SquareZeroIncrements870

/-!
Zero-density estimates for the short dyadic square window in Liu and Zhan
1997, Lemma 5.1, pages 388 and 389. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Task556a
open scoped BigOperators Classical

/-- The hybrid height q squared times T has a power margin in the short
range of Liu and Zhan 1997, Lemma 5.1, page 389. The cutoff T is y over
the square-window width times any fixed power of log y. -/
theorem liu_zhan_hybrid_height (B A : ℝ) :
    ∀ᶠ y : ℝ in atTop, ∀ (u : ℝ) (q : ℕ),
      y ^ (71 / 120 : ℝ) < u → (q : ℝ) ≤ Real.log y ^ (B + 1) →
      ((q : ℝ) ^ 2 * (y / u * Real.log y ^ A)) ^ (12 / 5 : ℝ) ≤
        y ^ (119 / 120 : ℝ) := by
  have hmargin := Split1122A12Corr.huxley_height_margin (A + 2 * (B + 1)) (1 / 60)
    (by norm_num) (by norm_num)
  filter_upwards [hmargin, eventually_gt_atTop (1 : ℝ)] with y hm hy
  intro u q hu hq
  have hy0 : 0 < y := by linarith
  have hlog := Real.log_pos hy
  let Y := windowY y (1 / 60)
  have hY : Y = y ^ (71 / 120 : ℝ) := by
    dsimp [Y, windowY]
    congr 1
    norm_num
  have hY0 : 0 < Y := hY.symm ▸ Real.rpow_pos_of_pos hy0 _
  have hYu : Y ≤ u := hY.symm ▸ hu.le
  have hu0 : 0 < u := hY0.trans_le hYu
  have hwidth := div_le_div_of_nonneg_left hy0.le hY0 hYu
  have hpow : (Real.log y ^ (B + 1)) ^ 2 * Real.log y ^ A =
      Real.log y ^ (A + 2 * (B + 1)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hlog.le, ← Real.rpow_add hlog]
    congr 1
    ring
  let Q := (q : ℝ) ^ 2 * (y / u * Real.log y ^ A)
  have hQ : Q ≤ y / Y * Real.log y ^ (A + 2 * (B + 1)) := calc
    Q = y / u * ((q : ℝ) ^ 2 * Real.log y ^ A) := by dsimp [Q]; ring
    _ ≤ y / Y * ((Real.log y ^ (B + 1)) ^ 2 * Real.log y ^ A) := by gcongr
    _ = _ := by rw [hpow]
  have hQ0 : 0 ≤ Q := by
    dsimp [Q]
    positivity
  have he : 1 - (1 / 60 : ℝ) / 2 = 119 / 120 := by norm_num
  rw [← he]
  exact hm y Q (by change y - Y - 1 ≤ y; linarith) hQ0 hQ

/-- The two terms in the weakened truncated explicit-formula error fit the
short square-window scale. See Montgomery and Vaughan, Theorems 12.5 and
12.10 on pages 400 and 403, and Liu and Zhan page 389. -/
theorem liu_zhan_remainder_scale (B : ℝ) :
    ∀ᶠ y : ℝ in atTop, ∀ u : ℝ, y ^ (71 / 120 : ℝ) < u →
      Real.log y + Real.sqrt y / (y / u * Real.log y ^ (2 * B + 2)) * Real.log y ^ 2 ≤
        2 * (u / (Real.sqrt y * Real.log y ^ (2 * B))) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2 * B + 1)
    (by norm_num : (0 : ℝ) < 11 / 120)).bound one_pos
  filter_upwards [hsmall, eventually_gt_atTop (1 : ℝ)] with y hsmall hy
  intro u hu
  have hy0 : 0 < y := by linarith
  have hu0 := (Real.rpow_pos_of_pos hy0 _).trans hu
  let L := Real.log y
  let s := Real.sqrt y
  have hL : 0 < L := Real.log_pos hy
  have hs : 0 < s := Real.sqrt_pos.mpr hy0
  have hp : 0 < L ^ (2 * B) := Real.rpow_pos_of_pos hL _
  have hsquare : s ^ 2 = y := Real.sq_sqrt hy0.le
  have hpower : s * y ^ (11 / 120 : ℝ) = y ^ (71 / 120 : ℝ) := by
    dsimp only [s]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy0]
    congr 1
    norm_num
  have hlog : L ^ (2 * B + 1) ≤ y ^ (11 / 120 : ℝ) := by
    simpa only [L, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)] using hsmall
  have hLfirst : L ≤ u / (s * L ^ (2 * B)) := by
    apply (le_div_iff₀ (mul_pos hs hp)).2
    calc
      L * (s * L ^ (2 * B)) = s * (L ^ (2 * B) * L) := by ring
      _ = s * L ^ (2 * B + 1) := by
        rw [← Real.rpow_add_one hL.ne']
      _ ≤ s * y ^ (11 / 120 : ℝ) := mul_le_mul_of_nonneg_left hlog hs.le
      _ ≤ u := hpower.trans_le hu.le
  have hLsecond : s / (y / u * L ^ (2 * B + 2)) * L ^ 2 =
      u / (s * L ^ (2 * B)) := by
    rw [Real.rpow_add hL, Real.rpow_two]
    calc
      _ = s * u / (y * L ^ (2 * B)) := by
        field_simp [hy0.ne', hu0.ne', hL.ne', hp.ne']
      _ = u / (s * L ^ (2 * B)) := by
        rw [← hsquare]
        field_simp [hs.ne', hp.ne']
  change L + s / (y / u * L ^ (2 * B + 2)) * L ^ 2 ≤ _
  rw [hLsecond]
  linarith

/-- Subtract the two centered prefixes on the square window in Liu and
Zhan 1997, Lemma 5.1, page 388. The real endpoints of the prefix estimate
have already been put in the square variable. The constant in the explicit
formula cancels, and the triangle inequality doubles the error. -/
theorem liu_zhan_window_error_of_prefix {y u R : ℝ}
    (hy : 0 < y) (hu : 0 ≤ u) (huy : u ≤ y)
    (a : ℕ → ℂ) (Z : Finset ℂ) (m : ℂ → ℕ) (b : ℂ)
    (hprefix : ∀ v ∈ Set.Icc y (3 * y),
      ‖(∑ n ∈ Finset.Ioc 0 ⌊Real.sqrt v⌋₊, a n) +
        (∑ ρ ∈ Z, (m ρ : ℂ) * ((v : ℂ) ^ (ρ / 2) / ρ)) - b‖ ≤ R) :
    ∀ t ∈ Set.Icc y (2 * y),
      ‖(∑ n ∈ (Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u), a n) +
        ∑ ρ ∈ Z, (m ρ : ℂ) * ((((t + u : ℝ) : ℂ) ^ (ρ / 2) -
          (t : ℂ) ^ (ρ / 2)) / ρ)‖ ≤ 2 * R := by
  intro t ht
  have ht0 : 0 ≤ t := hy.le.trans ht.1
  have htu0 : 0 ≤ t + u := add_nonneg ht0 hu
  have ht3 : t ≤ 3 * y := by linarith [ht.2]
  have htu3 : t + u ≤ 3 * y := by linarith [ht.2]
  have hab : ⌊Real.sqrt t⌋₊ ≤ ⌊Real.sqrt (t + u)⌋₊ :=
    Nat.floor_le_floor (Real.sqrt_le_sqrt (le_add_of_nonneg_right hu))
  have hset :
      (Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u) =
        Finset.Ioc ⌊Real.sqrt t⌋₊ ⌊Real.sqrt (t + u)⌋₊ := by
    ext n
    rw [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt (Real.sqrt_nonneg _),
      Nat.le_floor_iff (Real.sqrt_nonneg _), Real.sqrt_lt ht0 (Nat.cast_nonneg _),
      Real.le_sqrt (Nat.cast_nonneg _) htu0]
    refine ⟨And.right, fun hn => ⟨?_, hn⟩⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
      ((Real.le_sqrt_of_sq_le hn.2).trans (Real.sqrt_le_sqrt htu3))))
  let p (v : ℝ) := ∑ n ∈ Finset.Ioc 0 ⌊Real.sqrt v⌋₊, a n
  let z (v : ℝ) := ∑ ρ ∈ Z, (m ρ : ℂ) * ((v : ℂ) ^ (ρ / 2) / ρ)
  have hsum : (∑ n ∈ Finset.Ioc ⌊Real.sqrt t⌋₊ ⌊Real.sqrt (t + u)⌋₊, a n) =
      p (t + u) - p t := by
    dsimp only [p]
    rw [← Finset.sum_Ioc_consecutive a (Nat.zero_le _) hab]
    abel
  have hz : (∑ ρ ∈ Z, (m ρ : ℂ) * ((((t + u : ℝ) : ℂ) ^ (ρ / 2) -
      (t : ℂ) ^ (ρ / 2)) / ρ)) = z (t + u) - z t := by
    dsimp only [z]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    ring
  rw [hset, hsum, hz]
  have he : p (t + u) - p t + (z (t + u) - z t) =
      (p (t + u) + z (t + u) - b) - (p t + z t - b) := by ring
  rw [he]
  have hleft := hprefix (t + u) ⟨ht.1.trans (le_add_of_nonneg_right hu), htu3⟩
  have hright := hprefix t ⟨ht.1, ht3⟩
  exact (norm_sub_le _ _).trans ((add_le_add hleft hright).trans_eq (by ring))

/-- Blend the exponents from Huxley 1975 page 435 display 1.1 and Montgomery
1971 page 99 display 12.14. The factor D absorbs the constants and the
fourteenth power of the logarithm in the second estimate. -/
theorem liu_zhan_density_envelope {y Q D : ℝ} (N : ℝ → ℝ)
    (hy : 1 ≤ y) (hQ : 1 ≤ Q) (hbudget : Q ^ (12 / 5 : ℝ) ≤ y ^ (119 / 120 : ℝ))
    (hD : 0 ≤ D)
    (hlow : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 6),
      N σ ≤ D * Q ^ ((12 / 5) * (1 - σ) + (1 / 1000 : ℝ)))
    (hhigh : ∀ σ ∈ Set.Icc (5 / 6 : ℝ) 1,
      N σ ≤ D * Q ^ (2 * (1 - σ) / σ)) :
    ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1,
      N σ ≤ D * Real.exp ((249 / 250 : ℝ) * ((1 - σ) * Real.log y)) := by
  intro σ hσ
  have hQ0 : 0 ≤ Q := by linarith
  have hy0 : 0 < y := by linarith
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hgap : 0 ≤ 1 - σ := sub_nonneg.mpr hσ.2
  have hN : N σ ≤ D * Q ^ ((241 / 100 : ℝ) * (1 - σ)) := by
    by_cases hs : σ ≤ 5 / 6
    · refine (hlow σ ⟨hσ.1, hs⟩).trans ?_
      apply mul_le_mul_of_nonneg_left _ hD
      exact Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
    · have hs' : 5 / 6 ≤ σ := (lt_of_not_ge hs).le
      refine (hhigh σ ⟨hs', hσ.2⟩).trans ?_
      apply mul_le_mul_of_nonneg_left _ hD
      apply Real.rpow_le_rpow_of_exponent_le hQ
      have hratio : (2 : ℝ) / σ ≤ 241 / 100 :=
        (div_le_iff₀ hσ0).2 (by linarith)
      calc
        2 * (1 - σ) / σ = (2 / σ) * (1 - σ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hratio hgap
  refine hN.trans (mul_le_mul_of_nonneg_left ?_ hD)
  calc
    Q ^ ((241 / 100 : ℝ) * (1 - σ)) =
        (Q ^ (12 / 5 : ℝ)) ^ ((241 / 240 : ℝ) * (1 - σ)) := by
      rw [← Real.rpow_mul hQ0]
      congr 1
      ring
    _ ≤ (y ^ (119 / 120 : ℝ)) ^ ((241 / 240 : ℝ) * (1 - σ)) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hQ0 _) hbudget (by positivity)
    _ = Real.exp (((119 / 120 : ℝ) * (241 / 240)) * ((1 - σ) * Real.log y)) := by
      rw [← Real.rpow_mul hy0.le, Real.rpow_def_of_pos hy0]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hgap (Real.log_nonneg hy))

/-- At the hybrid height for Liu and Zhan Lemma 5.1, the global zero
count of order Q log Q is bounded by a power strictly below one half.
This is the low real-part contribution in Saffari and Vaughan 1977 page
23 display 6.16, evaluated at the square-variable scale. -/
theorem liu_zhan_total_count_budget (C : ℝ) (hC : 0 < C) :
    ∀ᶠ y : ℝ in atTop, ∀ Q : ℝ, 1 ≤ Q →
      Q ^ (12 / 5 : ℝ) ≤ y ^ (119 / 120 : ℝ) →
      Q ≤ y ∧ C * Q * Real.log Q ≤ y ^ (5 / 12 : ℝ) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop 1
    (by norm_num : (0 : ℝ) < 1 / 288)).bound (one_div_pos.mpr hC)
  filter_upwards [hsmall, eventually_gt_atTop (1 : ℝ)] with y hsmall hy
  intro Q hQ hb
  have hy0 : 0 < y := by linarith
  have hQ0 : 0 < Q := by linarith
  have hb' := Real.rpow_le_rpow (Real.rpow_nonneg hQ0.le _) hb
    (by norm_num : (0 : ℝ) ≤ 5 / 12)
  rw [← Real.rpow_mul hQ0.le, ← Real.rpow_mul hy0.le,
    show (12 / 5 : ℝ) * (5 / 12) = 1 by norm_num, Real.rpow_one,
    show (119 / 120 : ℝ) * (5 / 12) = 119 / 288 by norm_num] at hb'
  have hQy : Q ≤ y := hb'.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hy.le (by norm_num : (119 / 288 : ℝ) ≤ 1))
  refine ⟨hQy, ?_⟩
  have hlog : Real.log y ≤ 1 / C * y ^ (1 / 288 : ℝ) := by
    simpa only [Real.rpow_one, Real.norm_of_nonneg (Real.log_nonneg hy.le),
      Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)] using hsmall
  have hClog : C * Real.log Q ≤ y ^ (1 / 288 : ℝ) := calc
    _ ≤ C * (1 / C * y ^ (1 / 288 : ℝ)) :=
      mul_le_mul_of_nonneg_left ((Real.log_le_log hQ0 hQy).trans hlog) hC.le
    _ = _ := by field_simp
  calc
    C * Q * Real.log Q = Q * (C * Real.log Q) := by ring
    _ ≤ y ^ (119 / 288 : ℝ) * y ^ (1 / 288 : ℝ) :=
      mul_le_mul hb' hClog (mul_nonneg hC.le (Real.log_nonneg hQ))
        (Real.rpow_nonneg hy0.le _)
    _ = _ := by
      rw [← Real.rpow_add hy0]
      congr 1
      norm_num

/-- Local counts in height intervals of length one give a global count by
partitioning the ordinates. They also give a uniform local bound through
the entire finite height cut. Davenport chapter 16 page 102 display 3
supplies the logarithmic local count for the application. -/
theorem liu_zhan_local_and_total_count {q T A : ℝ} (hq : 1 ≤ q) (hT : 2 ≤ T)
    (hA : 0 ≤ A) (Z : Finset ℂ) (m : ℂ → ℕ)
    (hcut : ∀ ρ ∈ Z, |ρ.im| ≤ T)
    (hlocal : ∀ τ : ℝ,
      (∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ)) ≤
        A * Real.log (q * (|τ| + 2))) :
    (∀ τ : ℝ, (∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ)) ≤
      3 * A * Real.log (q * T)) ∧
      (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ 9 * A * T * Real.log (q * T) := by
  have hqT : 2 ≤ q * T := hT.trans (le_mul_of_one_le_left (by linarith) hq)
  have hlog0 : 0 ≤ Real.log (q * T) := Real.log_nonneg (by linarith)
  have hunit (τ : ℝ) :
      (∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ)) ≤
        3 * A * Real.log (q * T) := by
    by_cases ht : |τ| ≤ T + 1
    · have harg : q * (|τ| + 2) ≤ (q * T) ^ 3 := calc
        _ ≤ 3 * (q * T) := by
          rw [show 3 * (q * T) = q * (3 * T) by ring]
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ (q * T) ^ 3 := by nlinarith [sq_nonneg (q * T - 2)]
      have hlog := Real.log_le_log (by positivity : 0 < q * (|τ| + 2)) harg
      rw [Real.log_pow] at hlog
      push_cast at hlog
      exact (hlocal τ).trans ((mul_le_mul_of_nonneg_left hlog hA).trans_eq (by ring))
    · have hempty : Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro ρ hρ hh
        apply ht
        have hsum := abs_add_le (τ - ρ.im) ρ.im
        rw [sub_add_cancel, abs_sub_comm τ ρ.im] at hsum
        linarith [hcut ρ hρ]
      simp only [hempty, Finset.sum_empty]
      positivity
  refine ⟨hunit, ?_⟩
  let J := ⌊2 * T⌋₊ + 1
  let f (ρ : ℂ) := ⌊ρ.im + T⌋₊
  let center (j : ℕ) := (j : ℝ) - T + 1 / 2
  have hmap (ρ : ℂ) (hρ : ρ ∈ Z) : f ρ ∈ Finset.range J := by
    have h := (abs_le.mp (hcut ρ hρ)).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by linarith)))
  have hJ : (J : ℝ) ≤ 3 * T := by
    have h := Nat.floor_le (by positivity : 0 ≤ 2 * T)
    dsimp only [J]
    push_cast
    linarith
  have hfiber (j : ℕ) (ρ : ℂ) (hρ : ρ ∈ Z.filter (fun ρ => f ρ = j)) :
      ρ ∈ Z.filter (fun ρ => |ρ.im - center j| ≤ 1 / 2) := by
    obtain ⟨hρ, hj⟩ := Finset.mem_filter.mp hρ
    have htt : 0 ≤ ρ.im + T := by linarith [(abs_le.mp (hcut ρ hρ)).1]
    have h1 := Nat.floor_le htt
    have h2 := Nat.lt_floor_add_one (ρ.im + T)
    change ⌊ρ.im + T⌋₊ = j at hj
    rw [hj] at h1 h2
    refine Finset.mem_filter.mpr ⟨hρ, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
      dsimp only [center] <;> linarith
  calc
    _ = ∑ j ∈ Finset.range J, ∑ ρ ∈ Z.filter (fun ρ => f ρ = j), (m ρ : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to hmap (fun ρ => (m ρ : ℝ))).symm
    _ ≤ ∑ _ ∈ Finset.range J, 3 * A * Real.log (q * T) := by
      apply Finset.sum_le_sum
      intro j _
      exact (Finset.sum_le_sum_of_subset_of_nonneg (hfiber j) (by intros; positivity)).trans
        (hunit (center j))
    _ = (J : ℝ) * (3 * A * Real.log (q * T)) := by simp
    _ ≤ 3 * T * (3 * A * Real.log (q * T)) :=
      mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = _ := by ring

/-- Convert the density bound above one half to a cumulative bound for all
normalized gaps. The total count covers thresholds that reach below one
half. This is the counting step behind Saffari and Vaughan 1977 page 23
display 6.16, used at the square scale of Liu and Zhan Lemma 5.1. -/
theorem liu_zhan_normalized_gap_count {y D : ℝ} (hy : 1 < y) (hD : 1 ≤ D)
    (Z : Finset ℂ) (m : ℂ → ℕ)
    (htotal : (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ y ^ (5 / 12 : ℝ))
    (hcount : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1,
      (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ)) ≤
        D * Real.exp ((249 / 250 : ℝ) * ((1 - σ) * Real.log y))) :
    ∀ v : ℝ, 0 ≤ v →
      (∑ ρ ∈ Z.filter (fun ρ => (1 - ρ.re) * Real.log y ≤ v), (m ρ : ℝ)) ≤
        D * Real.exp ((249 / 250 : ℝ) * v) := by
  intro v hv
  let L := Real.log y
  have hL : 0 < L := Real.log_pos hy
  by_cases hvL : v ≤ L / 2
  · let σ := 1 - v / L
    have hs : σ ∈ Set.Icc (1 / 2 : ℝ) 1 := by
      refine ⟨?_, sub_le_self _ (div_nonneg hv hL.le)⟩
      have h : v / L ≤ 1 / 2 := (div_le_iff₀ hL).2 (by linarith)
      dsimp only [σ]
      linarith
    have hf : Z.filter (fun ρ => (1 - ρ.re) * L ≤ v) =
        Z.filter (fun ρ => σ ≤ ρ.re) := by
      ext ρ
      simp only [Finset.mem_filter, σ]
      constructor
      · rintro ⟨hz, h⟩
        exact ⟨hz, by linarith [(le_div_iff₀ hL).2 h]⟩
      · rintro ⟨hz, h⟩
        exact ⟨hz, (le_div_iff₀ hL).1 (by linarith)⟩
    have he : (1 - σ) * L = v := by
      dsimp only [σ]
      rw [sub_sub_cancel, div_mul_cancel₀ _ hL.ne']
    change (∑ ρ ∈ Z.filter (fun ρ => (1 - ρ.re) * L ≤ v), (m ρ : ℝ)) ≤ _
    rw [hf, ← he]
    exact hcount σ hs
  · calc
      _ ≤ ∑ ρ ∈ Z, (m ρ : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
      _ ≤ y ^ (5 / 12 : ℝ) := htotal
      _ ≤ Real.exp ((249 / 250 : ℝ) * v) := by
        rw [Real.rpow_def_of_pos (by linarith : 0 < y)]
        apply Real.exp_le_exp.mpr
        change L * (5 / 12 : ℝ) ≤ 249 / 250 * v
        linarith
      _ ≤ D * Real.exp ((249 / 250 : ℝ) * v) :=
        le_mul_of_one_le_left (Real.exp_pos _).le hD

/-- The weighted density step in Saffari and Vaughan 1977 page 23,
displays 6.16 to 6.18. Any logarithmic zero-free power below one gives
every fixed logarithmic saving. Prachar 1957 page 295 display 6.4
has an extra log-log factor, so the power is allowed to exceed three fourths. -/
theorem liu_zhan_zero_weight_saving (A d η c γ : ℝ)
    (hη : 0 < η) (hc : 0 < c) (hγ : γ < 1) :
    ∀ᶠ y : ℝ in atTop, ∀ (Z : Finset ℂ) (m : ℂ → ℕ),
      (∀ ρ ∈ Z, 0 ≤ ρ.re ∧ ρ.re ≤ 1 - c / Real.log y ^ γ) →
      (∀ v : ℝ, 0 ≤ v →
        (∑ ρ ∈ Z.filter (fun ρ => (1 - ρ.re) * Real.log y ≤ v), (m ρ : ℝ)) ≤
          Real.log y ^ d * Real.exp ((1 - η) * v)) →
      ∑ ρ ∈ Z, (m ρ : ℝ) * y ^ (ρ.re - 1) ≤ Real.log y ^ (-A) := by
  have hp := sub_pos.mpr hγ
  have hsmall :=
    (isLittleO_exp_neg_mul_rpow_atTop (mul_pos hη hc) (-(A + d + 1) / (1 - γ))).bound
      (show 0 < 1 / (2 * Real.exp 1) by positivity)
  have hlim := (tendsto_rpow_atTop hp).comp Real.tendsto_log_atTop
  filter_upwards [hlim.eventually hsmall, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ)] with y hs hlog hy
  intro Z m hstrip hcount
  let L := Real.log y
  let t := L ^ (1 - γ)
  let x (ρ : ℂ) := (1 - ρ.re) * L
  have hL : 0 < L := Real.log_pos hy
  have ht : 0 < t := Real.rpow_pos_of_pos hL _
  have hprod : L ^ γ * t = L := by
    dsimp only [t]
    rw [← Real.rpow_add hL, show γ + (1 - γ) = 1 by ring, Real.rpow_one]
  have hfree : c / L ^ γ * L = c * t := calc
    _ = c / L ^ γ * (L ^ γ * t) := congrArg _ hprod.symm
    _ = _ := by field_simp [ne_of_gt (Real.rpow_pos_of_pos hL γ)]
  have hx (ρ : ℂ) (hρ : ρ ∈ Z) : c * t ≤ x ρ ∧ x ρ ≤ L := by
    rw [← hfree]
    obtain ⟨hlo, hhi⟩ := hstrip ρ hρ
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) hL.le,
      mul_le_of_le_one_left hL.le (by linarith)⟩
  have hraw := Split1122A12Corr.weighted_zero_density_sum Z x (fun ρ => (m ρ : ℝ))
    (mul_nonneg hc.le ht.le) hL.le (Real.rpow_nonneg hL.le d) hη.le
    (fun _ _ => Nat.cast_nonneg _) hx hcount
  have hpow (ρ : ℂ) : y ^ (ρ.re - 1) = Real.exp (-x ρ) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < y)]
    congr 1
    dsimp only [x, L]
    ring
  simp only [hpow]
  apply hraw.trans
  change ‖Real.exp (-(η * c) * t)‖ ≤ 1 / (2 * Real.exp 1) *
    ‖t ^ (-(A + d + 1) / (1 - γ))‖ at hs
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)] at hs
  have htPow : t ^ (-(A + d + 1) / (1 - γ)) = L ^ (-(A + d + 1)) := by
    dsimp only [t]
    rw [← Real.rpow_mul hL.le]
    congr 1
    field_simp [hp.ne']
  rw [htPow] at hs
  rw [show 1 - η * (c * t) = 1 + (-(η * c) * t) by ring, Real.exp_add]
  change 1 ≤ L at hlog
  calc
    _ ≤ (2 * L) * L ^ d * (Real.exp 1 * (1 / (2 * Real.exp 1) * L ^ (-(A + d + 1)))) := by
      refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le)
        (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hL.le d)
    _ = L * L ^ d * L ^ (-(A + d + 1)) := by field_simp
    _ = L ^ (-A) := by
      conv_lhs => lhs; lhs; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL, ← Real.rpow_add hL]
      congr 1
      ring

/-- The weighted zero-mass bound at the hybrid height of Liu and Zhan
1997, Lemma 5.1, pages 388 and 389. For actual Dirichlet zeros the
application is conditional on the two density bounds, the total count
and the zero-free gap. Multiplicity is allowed at every point. -/
theorem liu_zhan_weighted_zero_mass (A B d c γ : ℝ)
    (hd : 0 ≤ d) (hc : 0 < c) (hγ : γ < 1) :
    ∀ᶠ y : ℝ in atTop, ∀ (u : ℝ) (q : ℕ),
      y ^ (71 / 120 : ℝ) < u → (q : ℝ) ≤ Real.log y ^ (B + 1) →
      let Q := (q : ℝ) ^ 2 * (y / u * Real.log y ^ (2 * B + 2))
      ∀ (Z : Finset ℂ) (m : ℂ → ℕ), 1 ≤ Q →
      (∀ ρ ∈ Z, 0 ≤ ρ.re ∧ ρ.re ≤ 1 - c / Real.log y ^ γ) →
      (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ y ^ (5 / 12 : ℝ) →
      (∀ σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 6),
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ)) ≤
          Real.log y ^ d * Q ^ ((12 / 5) * (1 - σ) + (1 / 1000 : ℝ))) →
      (∀ σ ∈ Set.Icc (5 / 6 : ℝ) 1,
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ)) ≤
          Real.log y ^ d * Q ^ (2 * (1 - σ) / σ)) →
      ∑ ρ ∈ Z, (m ρ : ℝ) * y ^ (ρ.re - 1) ≤ Real.log y ^ (-A) := by
  filter_upwards [liu_zhan_hybrid_height B (2 * B + 2),
    liu_zhan_zero_weight_saving A d (1 / 250) c γ (by norm_num) hc hγ,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (1 : ℝ)] with
      y hheight hweight hlog hy
  intro u q hu hq Q Z m hQ hstrip htotal hlow hhigh
  have hD : 1 ≤ Real.log y ^ d := Real.one_le_rpow hlog hd
  have hdensity := liu_zhan_density_envelope
    (fun σ => ∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ)) hy.le hQ
    (hheight u q hu hq) (zero_le_one.trans hD) hlow hhigh
  refine hweight Z m hstrip fun v hv => ?_
  rw [show (1 : ℝ) - 1 / 250 = 249 / 250 by norm_num]
  exact liu_zhan_normalized_gap_count hy hD Z m htotal hdensity v hv

/-- Apply the zero-moment estimate to the dyadic energy at the height of
Liu and Zhan 1997, Lemma 5.1, pages 388 and 389. The application to a prime
coefficient is conditional on the explicit-formula remainder, the local
and global zero counts, the two density bounds and the zero-free gap. -/
theorem liu_zhan_dyadic_energy_of_zero_data (B d r c γ C : ℝ)
    (hd : 0 ≤ d) (hr : 0 ≤ r) (hc : 0 < c) (hγ : γ < 1) (hC : 0 < C) :
    ∀ᶠ y : ℝ in atTop, ∀ (u : ℝ) (q : ℕ), y ^ (71 / 120 : ℝ) < u → u ≤ y →
      1 ≤ q → (q : ℝ) ≤ Real.log y ^ (B + 1) →
      let L := Real.log y
      let T := y / u * L ^ (2 * B + 2)
      let Q := (q : ℝ) ^ 2 * T
      ∀ (a : ℕ → ℂ) (Z : Finset ℂ) (m : ℂ → ℕ), 1 ≤ Q →
      (∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 - c / L ^ γ ∧ |ρ.im| ≤ T) →
      (∀ τ : ℝ, (∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ)) ≤ L ^ d) →
      (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ C * Q * Real.log Q →
      (∀ σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 6),
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ)) ≤
          L ^ d * Q ^ ((12 / 5) * (1 - σ) + (1 / 1000 : ℝ))) →
      (∀ σ ∈ Set.Icc (5 / 6 : ℝ) 1,
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ)) ≤
          L ^ d * Q ^ (2 * (1 - σ) / σ)) →
      (∀ t ∈ Set.Icc y (2 * y),
        ‖(∑ n ∈ (Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)).filter
            (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u), a n) +
          ∑ ρ ∈ Z, (m ρ : ℂ) * ((((t + u : ℝ) : ℂ) ^ (ρ / 2) - (t : ℂ) ^ (ρ / 2)) / ρ)‖ ≤
          r * (L + Real.sqrt y / T * L ^ 2)) →
      dyadicSquareEnergy y u a ≤ (8 * r ^ 2 + 768) * u ^ 2 / L ^ (4 * B) := by
  filter_upwards [liu_zhan_remainder_scale B, liu_zhan_hybrid_height B (2 * B + 2),
    liu_zhan_total_count_budget C hC, liu_zhan_weighted_zero_mass (4 * B + d + 1) B d c γ hd hc hγ,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (4 : ℝ)] with
      y hscale hheight hbudget hmass hlog hy
  intro u q hu huy hq1 hq L T Q a Z m hQ hstrip hunit htotal hlow hhigh happrox
  have hy0 : 0 < y := by linarith
  have hu0 := (Real.rpow_pos_of_pos hy0 _).trans hu
  have hL : 0 < L := Real.log_pos (by linarith)
  have hT0 : 0 ≤ T := by dsimp only [T]; positivity
  have hQy := hbudget Q hQ (hheight u q hu hq)
  have hTy : T ≤ y := by
    have hqpow : 1 ≤ (q : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hq1)
    exact (le_mul_of_one_le_left hT0 hqpow).trans hQy.1
  have hβ (ρ : ℂ) (hρ : ρ ∈ Z) : ρ.re ≤ 1 :=
    (hstrip ρ hρ).2.1.trans (sub_le_self _ (by positivity))
  have hcut (ρ : ℂ) (hρ : ρ ∈ Z) : 0 < ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T :=
    ⟨(hstrip ρ hρ).1, hβ ρ hρ, (hstrip ρ hρ).2.2⟩
  have hsum : (∑ ρ ∈ Z, (m ρ : ℝ) * (2 * y) ^ (ρ.re - 1)) ≤
      L ^ (-(4 * B + d + 1)) := by
    refine (Finset.sum_le_sum (fun ρ hρ => ?_)).trans
      (hmass u q hu hq Z m hQ (fun ρ hρ => ⟨(hstrip ρ hρ).1.le, (hstrip ρ hρ).2.1⟩)
        (htotal.trans hQy.2) hlow hhigh)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hy0 (by linarith) (sub_nonpos.mpr (hβ ρ hρ)))
      (Nat.cast_nonneg _)
  have hceil : (⌈2 * T⌉₊ + 1 : ℝ) ≤ y ^ 2 := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 2 * T by positivity)
    nlinarith [sq_nonneg (y - 4)]
  have hlogT : 1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ) ≤ 3 * L := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < ⌈2 * T⌉₊ + 1) hceil
    rw [Real.log_pow] at h
    change (_ : ℝ) ≤ (2 : ℝ) * L at h
    change 1 ≤ L at hlog
    linarith
  let R := 2 * r * (u / (Real.sqrt y * L ^ (2 * B)))
  have hscale' : r * (L + Real.sqrt y / T * L ^ 2) ≤ R := calc
    _ ≤ r * (2 * (u / (Real.sqrt y * L ^ (2 * B)))) :=
      mul_le_mul_of_nonneg_left (hscale u hu) hr
    _ = R := by dsimp only [R]; ring
  have henergy := dyadicSquareEnergy_le_zero_moment_and_remainder hy0 hu0.le huy
    (Real.rpow_nonneg hL.le d) a Z m hcut hunit (fun t ht => (happrox t ht).trans hscale')
  have hR : 2 * y * R ^ 2 = 8 * r ^ 2 * u ^ 2 / L ^ (4 * B) := by
    have hpow : (L ^ (2 * B)) ^ 2 = L ^ (4 * B) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hL.le]
      congr 1
      ring
    simp only [R, div_pow, mul_pow, Real.sq_sqrt hy0.le, hpow]
    field_simp [hy0.ne']
    ring
  have hfactor : L ^ d * L * L ^ (-(4 * B + d + 1)) = (L ^ (4 * B))⁻¹ := calc
    _ = L ^ d * L ^ (1 : ℝ) * L ^ (-(4 * B + d + 1)) := by rw [Real.rpow_one]
    _ = L ^ (-(4 * B)) := by
      rw [← Real.rpow_add hL, ← Real.rpow_add hL]
      congr 1
      ring
    _ = _ := Real.rpow_neg hL.le _
  refine henergy.trans ?_
  rw [hR]
  calc
    _ ≤ 8 * r ^ 2 * u ^ 2 / L ^ (4 * B) +
        256 * u ^ 2 * L ^ d * (3 * L) * L ^ (-(4 * B + d + 1)) := by
      gcongr
    _ = 8 * r ^ 2 * u ^ 2 / L ^ (4 * B) +
        768 * u ^ 2 * (L ^ d * L * L ^ (-(4 * B + d + 1))) := by ring
    _ = _ := by rw [hfactor, div_eq_mul_inv, div_eq_mul_inv]; ring

/-- The squared floor of a square root in the range from y to three y
loses at most four times the square root of y. This is the endpoint
rounding in the integer explicit formula at the square scale. -/
theorem liu_zhan_square_floor_displacement {y t : ℝ} (hy : 0 < y)
    (ht : t ∈ Set.Icc y (3 * y)) :
    t - 4 * Real.sqrt y ≤ ((⌊Real.sqrt t⌋₊ : ℕ) : ℝ) ^ 2 ∧
      ((⌊Real.sqrt t⌋₊ : ℕ) : ℝ) ^ 2 ≤ t := by
  let s := Real.sqrt t
  let k := (⌊s⌋₊ : ℝ)
  have ht0 := hy.le.trans ht.1
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  have hks : k ≤ s := Nat.floor_le hs0
  have hsk : s - k ≤ 1 := by
    have h := Nat.lt_floor_add_one s
    change s < k + 1 at h
    linarith
  have hst : s ^ 2 = t := Real.sq_sqrt ht0
  have hsy : s ≤ 2 * Real.sqrt y := by
    change Real.sqrt t ≤ _
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith [Real.sq_sqrt hy.le, ht.2]
  have hdiff : t - k ^ 2 ≤ 4 * Real.sqrt y := calc
    _ = (s - k) * (s + k) := by rw [← hst]; ring
    _ ≤ 1 * (4 * Real.sqrt y) := by
      apply mul_le_mul hsk (by linarith) (by positivity) (by norm_num)
    _ = _ := one_mul _
  change _ ≤ k ^ 2 ∧ k ^ 2 ≤ _
  exact ⟨by linarith, hst ▸ pow_le_pow_left₀ hk0 hks 2⟩

/-- Rounding the positive endpoint of a finite zero sum costs in mean
square at most the squared rounding width times the paired kernel
bound. The conclusion covers both endpoints of the dyadic square
window. Liu and Zhan 1997 Lemma 5.1 pages 388 and 389. -/
theorem liu_zhan_square_floor_zero_energy {y : ℝ} (hy : 400 ≤ y)
    (S : Finset ℂ) (c : ℂ → ℂ)
    (hρ : ∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re ≤ 1) :
    let u := 4 * Real.sqrt y
    let Y := 3 * y + u
    (∫ t in y..3 * y,
      ‖∑ ρ ∈ S, c ρ * (((t : ℂ) ^ (ρ / 2) -
        ((⌊Real.sqrt t⌋₊ : ℕ) : ℂ) ^ ρ) / ρ)‖ ^ 2) ≤
      u ^ 2 * ∑ ρ ∈ S, ∑ σ ∈ S, (‖c ρ‖ * ‖c σ‖) *
        (128 * Y ^ ((ρ.re + σ.re) / 2 - 1) / (1 + |ρ.im - σ.im|)) := by
  intro u Y
  let a (t : ℝ) := ((⌊Real.sqrt t⌋₊ : ℕ) : ℝ) ^ 2
  let f (t : ℝ) : ℂ := ∑ ρ ∈ S, c ρ * (t : ℂ) ^ (ρ / 2 - 1)
  let z (t : ℝ) : ℂ := ∑ ρ ∈ S, c ρ * ((t : ℂ) ^ (ρ / 2) / ρ)
  have hy0 : 0 < y := by linarith
  have hlo : y ≤ 3 * y := by linarith
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hu : u ≤ y / 5 := by
    have hs : 20 ≤ Real.sqrt y := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20)]
      exact Real.sqrt_le_sqrt (by norm_num; exact hy)
    dsimp only [u]
    nlinarith [Real.sq_sqrt hy0.le, mul_nonneg (Real.sqrt_nonneg y) (sub_nonneg.mpr hs)]
  have hY0 : 0 < Y := by dsimp only [Y]; linarith
  have hYlo : Y / 4 ≤ y - u := by dsimp only [Y]; linarith
  have hIcc : y - u ≤ Y := by dsimp only [Y]; linarith
  have ha (t : ℝ) (ht : t ∈ Set.Icc y (3 * y)) : t - u ≤ a t ∧ a t ≤ t :=
    liu_zhan_square_floor_displacement hy0 ht
  have hf : ContinuousOn f (Set.Icc (y - u) Y) := by
    refine continuousOn_finsetSum S fun ρ _ => continuousOn_const.mul (fun t ht => ?_)
    have ht0 : 0 < t := by linarith [ht.1]
    exact (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr ht0.ne')).continuousWithinAt
  have hz : Continuous z := by
    refine continuous_finsetSum S fun ρ hρmem => continuous_const.mul ((continuous_iff_continuousAt.mpr
      fun t => Complex.continuousAt_ofReal_cpow_const t _ (Or.inl ?_)).div_const ρ)
    have h := (hρ ρ hρmem).1
    have he : (ρ / 2 : ℂ).re = ρ.re / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
    rw [he]
    positivity
  have hrepr (t : ℝ) (ht : t ∈ Set.Icc y (3 * y)) :
      (∫ s in a t..t, f s) / 2 = z t - z (a t) := by
    obtain ⟨htlo, hta⟩ := ha t ht
    have ht0 : 0 < a t := by linarith [ht.1]
    have hsubset : Set.uIcc (a t) t ⊆ Set.Icc (y - u) Y := by
      rw [Set.uIcc_of_le hta]
      exact Set.Icc_subset_Icc (by linarith [ht.1]) (by dsimp only [Y]; linarith [ht.2])
    unfold f z
    rw [intervalIntegral.integral_finsetSum (f := fun ρ s => c ρ * (s : ℂ) ^ (ρ / 2 - 1))
      (fun ρ _ => (continuousOn_const.mul (fun s hs =>
        (Complex.continuousAt_ofReal_cpow_const s _ (Or.inr (by
          have := (hsubset hs).1
          linarith))).continuousWithinAt)).intervalIntegrable),
      div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ hρmem => ?_
    have hne : ρ ≠ 0 := by
      intro hh
      have := (hρ ρ hρmem).1
      simp [hh] at this
    have hi := square_zero_increment_integral ht0 (sub_nonneg.mpr hta) ρ hne
    rw [show a t + (t - a t) = t by ring] at hi
    rw [intervalIntegral.integral_const_mul, mul_assoc, ← div_eq_mul_inv, hi]
    ring
  have hma : Measurable a := by
    exact (Measurable.comp (measurable_of_countable (fun n : ℕ => (n : ℝ) ^ 2))
      Real.continuous_sqrt.measurable.nat_floor)
  have hI : IntervalIntegrable (fun t => ‖∫ s in a t..t, f s‖ ^ 2) volume y (3 * y) := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hlo]
    have heq (t : ℝ) (ht : t ∈ Set.Ioc y (3 * y)) :
        ‖∫ s in a t..t, f s‖ ^ 2 = 4 * ‖z t - z (a t)‖ ^ 2 := by
      have he : (∫ s in a t..t, f s) = (z t - z (a t)) * 2 :=
        (div_eq_iff (by norm_num)).1 (hrepr t ⟨ht.1.le, ht.2⟩)
      rw [he, norm_mul]
      norm_num
      ring
    apply IntegrableOn.congr_fun _ (fun t ht => (heq t ht).symm) measurableSet_Ioc
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
      (K := Set.Icc (y - u) Y) hz.continuousOn.norm
    have hconst : IntegrableOn (fun _ : ℝ => 4 * (2 * max M 0) ^ 2)
        (Set.Ioc y (3 * y)) := integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    refine hconst.mono' ((measurable_const.mul
      ((hz.measurable.sub (hz.measurable.comp hma)).norm.pow_const 2)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have hta := ha t ⟨ht.1.le, ht.2⟩
    have ht' : t ∈ Set.Icc (y - u) Y :=
      ⟨by linarith [ht.1], by dsimp only [Y]; linarith [ht.2]⟩
    have hat' : a t ∈ Set.Icc (y - u) Y := ⟨by linarith [ht.1, hta.1], hta.2.trans ht'.2⟩
    have hnorm := (norm_sub_le _ _).trans
      (add_le_add ((hM ⟨t, ht', rfl⟩).trans (le_max_left M 0))
        ((hM ⟨a t, hat', rfl⟩).trans (le_max_left M 0)))
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2) (by norm_num)
  have he := varying_interval_energy_le hlo hu0 f a id hf
    (fun t ht => ⟨(ha t ht).1, (ha t ht).2, le_add_of_nonneg_right hu0⟩) hI
  have hsum := square_zero_sum_energy_le hY0 (le_refl (0 : ℝ)) hY0.le S id c
    (fun ρ hρmem => ⟨(hρ ρ hρmem).1.le, (hρ ρ hρmem).2⟩)
  simp only [id_eq, add_zero] at hsum
  have hcontrol : (∫ s in (y - u)..Y, ‖f s‖ ^ 2) ≤
      ∑ ρ ∈ S, ∑ σ ∈ S, (‖c ρ‖ * ‖c σ‖) *
        (128 * Y ^ ((ρ.re + σ.re) / 2 - 1) / (1 + |ρ.im - σ.im|)) := by
    refine (intervalIntegral.integral_mono_interval hYlo hIcc le_rfl
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) ?_).trans hsum
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith : Y / 4 ≤ Y)]
    refine (continuousOn_finsetSum S fun ρ _ => continuousOn_const.mul fun t ht => ?_).norm.pow 2
    exact (Complex.continuousAt_ofReal_cpow_const t _
      (Or.inr (ne_of_gt ((by positivity : 0 < Y / 4).trans_le ht.1)))).continuousWithinAt
  have hpoint (t : ℝ) (ht : t ∈ Set.uIcc y (3 * y)) :
      ‖∑ ρ ∈ S, c ρ * (((t : ℂ) ^ (ρ / 2) -
        ((⌊Real.sqrt t⌋₊ : ℕ) : ℂ) ^ ρ) / ρ)‖ ^ 2 =
      ‖∫ s in a t..t, f s‖ ^ 2 / 4 := by
    rw [Set.uIcc_of_le hlo] at ht
    have hcast (ρ : ℂ) : (a t : ℂ) ^ (ρ / 2) = ((⌊Real.sqrt t⌋₊ : ℕ) : ℂ) ^ ρ := by
      let k := (⌊Real.sqrt t⌋₊ : ℝ)
      have hk : 0 ≤ k := Nat.cast_nonneg _
      have hpow : ((k ^ 2 : ℝ) : ℂ) ^ (ρ / 2) = (k : ℂ) ^ ρ := by
        rw [← Real.rpow_two, ← Complex.cpow_mul_ofReal_nonneg hk]
        congr 1
        push_cast
        ring
      simpa only [a, k, Complex.ofReal_natCast] using hpow
    rw [← show z t - z (a t) =
        ∑ ρ ∈ S, c ρ * (((t : ℂ) ^ (ρ / 2) -
          ((⌊Real.sqrt t⌋₊ : ℕ) : ℂ) ^ ρ) / ρ) by
      simp only [z, ← Finset.sum_sub_distrib, hcast, mul_sub, sub_div]]
    rw [← hrepr t ht, norm_div, div_pow]
    norm_num
  rw [intervalIntegral.integral_congr hpoint, intervalIntegral.integral_div]
  apply (div_le_div_of_nonneg_right (he.trans
     (mul_le_mul_of_nonneg_left hcontrol (by positivity))) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq
  ring

end LeanLab.KumchevLiu2007.BlockSplit628
