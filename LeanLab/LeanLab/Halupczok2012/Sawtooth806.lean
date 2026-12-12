import LeanLab.Halupczok2012.Decomp532a
import LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
import LeanLab.ExceptionalSet.ErdosTuranProof
import Mathlib
import LeanLab.Halupczok2012.Feed1122SawtoothSumBoundS136Dyadic

/-!
Halupczok page 337, the sawtooth step of the Voronoi divisor bound.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Feed1122SawtoothSumBoundS136Dyadic

open Finset MeasureTheory
open scoped Classical

/-- Halupczok page 337. A discrepancy bound on initial subintervals of the
unit interval also bounds the sum of centered fractional parts. -/
theorem sawtooth_sum_le_of_initial_counts (s : Finset ℕ) (f : ℕ → ℝ) {D : ℝ}
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |((s.filter (fun n => Int.fract (f n) < t)).card : ℝ) - t * s.card| ≤ D) :
    |∑ n ∈ s, (Int.fract (f n) - 1 / 2)| ≤ D := by
  let u (n : ℕ) := Int.fract (f n)
  let I := Set.Ioc (0 : ℝ) 1
  let g (n : ℕ) := (Set.Ioc (u n) 1).indicator (fun _ => (1 : ℝ))
  let F (t : ℝ) := (∑ n ∈ s, g n t) - t * s.card
  have hu0 (n : ℕ) : 0 ≤ u n := Int.fract_nonneg _
  have hu1 (n : ℕ) : u n ≤ 1 := (Int.fract_lt_one _).le
  have hgi (n : ℕ) : IntegrableOn (g n) I := by
    have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc (u n) 1) :=
      integrable_const _
    exact (hi.integrable_indicator measurableSet_Ioc).integrableOn
  have hlin : IntegrableOn (fun t : ℝ => t * s.card) I :=
    ((continuous_id.mul continuous_const).integrableOn_Icc (a := 0) (b := 1)).mono_set
      Set.Ioc_subset_Icc_self
  have hg (n : ℕ) : (∫ t in I, g n t) = 1 - u n := by
    unfold g
    rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left (hu0 n)), integral_const,
      measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith [hu1 n]), smul_eq_mul, mul_one]
  have hI : volume.real I = 1 := by
    dsimp [I]
    rw [Real.volume_real_Ioc_of_le (by norm_num), sub_zero]
  have hlinear : (∫ t in I, t * (s.card : ℝ)) = s.card / 2 := by
    dsimp only [I]
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_mul_const]
    norm_num [integral_id]
    ring
  have hF : (∫ t in I, F t) = -(∑ n ∈ s, (u n - 1 / 2)) := by
    unfold F
    rw [integral_sub (integrable_finsetSum _ fun n _ => hgi n) hlin,
      integral_finsetSum _ (fun n _ => hgi n), hlinear, ← sum_neg_distrib]
    simp_rw [hg, neg_sub, sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  have hpoint (t : ℝ) (ht : t ∈ I) : |F t| ≤ D := by
    have he : (∑ n ∈ s, g n t) = ((s.filter (fun n => u n < t)).card : ℝ) := by
      have hc : ((s.filter (fun n => u n < t)).card : ℝ) =
          ∑ _n ∈ s.filter (fun n => u n < t), (1 : ℝ) := by simp
      rw [hc, sum_filter]
      apply sum_congr rfl
      intro n _
      simp only [g, Set.indicator_apply, Set.mem_Ioc, and_iff_left ht.2]
    change |(∑ n ∈ s, g n t) - t * s.card| ≤ D
    rw [he]
    exact hD t (Set.Ioc_subset_Icc_self ht)
  have hbound :
      (∫ t in I, |F t|) ≤ ∫ _t in I, D := by
    refine setIntegral_mono_on
      ((integrable_finsetSum _ (fun n _ => hgi n)).sub hlin).abs
      (integrable_const D) measurableSet_Ioc hpoint
  rw [← abs_neg, ← hF]
  calc
    _ ≤ ∫ t in I, |F t| := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := volume.restrict I) F)
    _ ≤ _ := hbound
    _ = D := by
      rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ, ← measureReal_def, hI, one_mul]

/-- Halupczok page 337, the second derivative step of the Voronoi proof.
The discrete second difference is between the lower and upper second derivative
bounds when its two unit intervals are contained in the differentiation range. -/
theorem discrete_second_difference_bounds {f f' f'' : ℝ → ℝ} {a b t l u : ℝ}
    (ht₀ : a ≤ t) (ht₂ : t + 2 ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x ∧ HasDerivAt f' (f'' x) x ∧
      l ≤ f'' x ∧ f'' x ≤ u) :
    l ≤ (f (t + 2) - f (t + 1)) - (f (t + 1) - f t) ∧
      (f (t + 2) - f (t + 1)) - (f (t + 1) - f t) ≤ u := by
  have h1 (z : ℝ) (hz : z ∈ Set.Icc t (t + 1)) : z ∈ Set.Icc a b :=
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have h2 (z : ℝ) (hz : z ∈ Set.Icc t (t + 1)) : z + 1 ∈ Set.Icc a b :=
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  let g (z : ℝ) := f (z + 1) - f z
  have hg (z : ℝ) (hz : z ∈ Set.Icc t (t + 1)) : HasDerivAt g (f' (z + 1) - f' z) z :=
    (((hf (z + 1) (h2 z hz)).1.comp z ((hasDerivAt_id z).add_const 1)).sub
      (hf z (h1 z hz)).1).congr_deriv (by simp)
  obtain ⟨z, hz, hgz⟩ := exists_hasDerivAt_eq_slope g (fun z => f' (z + 1) - f' z)
    (show t < t + 1 by linarith) (fun z hz => (hg z hz).continuousAt.continuousWithinAt)
    (fun z hz => hg z (Set.Ioo_subset_Icc_self hz))
  have hsub : Set.Icc z (z + 1) ⊆ Set.Icc a b := fun w hw =>
    ⟨by linarith [hw.1, hz.1], by linarith [hw.2, hz.2]⟩
  obtain ⟨w, hw, hfw⟩ := exists_hasDerivAt_eq_slope f' f'' (show z < z + 1 by linarith)
    (fun w hw => (hf w (hsub hw)).2.1.continuousAt.continuousWithinAt)
    (fun w hw => (hf w (hsub (Set.Ioo_subset_Icc_self hw))).2.1)
  obtain ⟨hlo, hhi⟩ := (hf w (hsub (Set.Ioo_subset_Icc_self hw))).2.2
  have hg1 : t + 1 - t = 1 := by ring
  have hf1 : z + 1 - z = 1 := by ring
  rw [hg1, div_one] at hgz
  rw [hf1, div_one] at hfw
  have he : (f (t + 2) - f (t + 1)) - (f (t + 1) - f t) = f'' w := by
    rw [hfw, hgz]
    simp only [g]
    rw [show t + 1 + 1 = t + 2 by ring]
  rw [he]
  exact ⟨hlo, hhi⟩


/-- Halupczok page 337. The two weight sums used after the
second derivative estimate in the discrepancy inequality have square root
growth and a constant bound respectively. -/
theorem sawtooth_frequency_weight_sums (m : ℕ) :
    (∑ k ∈ Icc 1 m, 1 / Real.sqrt (k : ℝ)) ≤ 2 * Real.sqrt (m : ℝ) ∧
      (∑ k ∈ Icc 1 m, 1 / ((k : ℝ) * Real.sqrt (k : ℝ))) ≤ 3 := by
  have hsum (F : ℕ → ℝ) (j : ℕ) :
      ∑ k ∈ Icc 1 (j + 1), F k = (∑ k ∈ Icc 1 j, F k) + F (j + 1) := by
    have hI : Icc 1 (j + 1) = insert (j + 1) (Icc 1 j) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    rw [hI, sum_insert (by simp), add_comm]
  have hrootstep (j : ℕ) :
      1 / Real.sqrt ((j + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((j + 1 : ℕ) : ℝ) - Real.sqrt (j : ℝ)) := by
    let r := Real.sqrt ((j + 1 : ℕ) : ℝ)
    let s := Real.sqrt (j : ℝ)
    have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hsr : s ≤ r := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ j)
    have hsq : r ^ 2 - s ^ 2 = 1 := by
      dsimp only [r, s]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast
      ring
    apply (div_le_iff₀ hr).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hsr) (sub_nonneg.mpr hsr)]
  have hfirst : ∀ j : ℕ, (∑ k ∈ Icc 1 j, 1 / Real.sqrt (k : ℝ)) ≤ 2 * Real.sqrt (j : ℝ) := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [hsum]
      linarith [hrootstep j]
  have htail (j : ℕ) (hj : 1 ≤ j) :
      1 / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) ≤
        2 / Real.sqrt (j : ℝ) - 2 / Real.sqrt ((j + 1 : ℕ) : ℝ) := by
    let r := Real.sqrt ((j + 1 : ℕ) : ℝ)
    let s := Real.sqrt (j : ℝ)
    have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hj)
    have hsr : s ≤ r := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ j)
    have hrr : r ^ 2 = ((j + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    have hss : s ^ 2 = (j : ℝ) := Real.sq_sqrt (by positivity)
    have hsq : r ^ 2 - s ^ 2 = 1 := by
      rw [hrr, hss]
      push_cast
      ring
    change 1 / (((j + 1 : ℕ) : ℝ) * r) ≤ 2 / s - 2 / r
    have he : 2 / s - 2 / r = (2 * (r - s)) / (s * r) := by field_simp
    rw [← hrr, he]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hr₀ : 0 ≤ r ^ 2 := sq_nonneg _
    have h1 : s * (r + s) ≤ 2 * r ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hsr hr.le, mul_le_mul_of_nonneg_left hsr hs.le]
    have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hsr)
    rw [show (s * (r + s)) * (r - s) = s * (r ^ 2 - s ^ 2) by ring, hsq, mul_one] at h2
    nlinarith [mul_le_mul_of_nonneg_right h2 hr.le]
  have hsecond : ∀ j : ℕ, 1 ≤ j →
      (∑ k ∈ Icc 1 j, 1 / ((k : ℝ) * Real.sqrt (k : ℝ))) ≤ 3 - 2 / Real.sqrt (j : ℝ) := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj
      rcases Nat.eq_zero_or_pos j with rfl | hj'
      · norm_num
      · rw [hsum]
        linarith [ih hj', htail j hj']
  refine ⟨hfirst m, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · norm_num
  · exact (hsecond m hm).trans (by
      have : 0 ≤ 2 / Real.sqrt (m : ℝ) := by positivity
      linarith)


/-- Halupczok page 337, using the proved discrete van der Corput estimate.
The finite exponential sum on the half open interval obeys the second derivative
bound. The auxiliary value immediately after the right endpoint supplies the
last second difference without using any derivative beyond the interval. -/
theorem sawtooth_exponential_second_derivative {f f' f'' : ℝ → ℝ} {a b : ℕ} {lam : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam)
    (hf : ∀ t ∈ Set.Icc (a : ℝ) b, HasDerivAt f (f' t) t ∧ HasDerivAt f' (f'' t) t ∧
      lam ≤ f'' t ∧ f'' t ≤ 8 * lam) :
    ‖∑ n ∈ Finset.Ioc a b, LeanLab.BakerHarmanPintz1997.PortedVanDerCorput.eK (f n)‖ ≤
      8 * (8 * ((b : ℝ) - a) * Real.sqrt lam + 1 / Real.sqrt lam) := by
  let g (n : ℕ) : ℝ := if n ≤ b then f n else 2 * f b - f (b - 1 : ℕ) + lam
  have hbound (n : ℕ) (hn₁ : a < n) (hn₂ : n < b) :
      let d := (g (n + 1 + 1) - g (n + 1)) - (g (n + 1) - g n)
      lam ≤ d ∧ d ≤ 8 * lam := by
    have h1 : n + 1 ≤ b := hn₂
    simp only [g, ite_eq_left h1, ite_eq_left hn₂.le]
    by_cases h2 : n + 2 ≤ b
    · have ha : (a : ℝ) ≤ n := by exact_mod_cast hn₁.le
      have hb : (n : ℝ) + 2 ≤ b := by exact_mod_cast h2
      simpa only [ite_eq_left h2, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two] using
        discrete_second_difference_bounds ha hb hf
    · have he : n + 1 = b := by omega
      have hb : b - 1 = n := by omega
      simp only [he, hb, ite_eq_right (show ¬ b + 1 ≤ b by omega)]
      constructor <;> linarith
  have hb := LeanLab.BakerHarmanPintz1997.PortedVanDerCorput.vdC_second_derivative
    (f := g) hab hlam (by norm_num : (1 : ℝ) ≤ 8)
    (fun n hn₁ hn₂ => (hbound n hn₁ hn₂).1)
    (fun n hn₁ hn₂ => (hbound n hn₁ hn₂).2)
  have he :
      (∑ n ∈ Finset.Ioc a b, LeanLab.BakerHarmanPintz1997.PortedVanDerCorput.eK (g n)) =
      ∑ n ∈ Finset.Ioc a b, LeanLab.BakerHarmanPintz1997.PortedVanDerCorput.eK (f n) :=
    Finset.sum_congr rfl (fun n hn => by simp [g, (Finset.mem_Ioc.mp hn).2])
  rw [he] at hb
  exact hb

/-- LEAF: Halupczok page 337, the second derivative step of the Voronoi proof.
Erdos Turan applied to the discrete second derivative estimate gives the
sawtooth test with frequency cutoff of order lambda to the minus one third.
Class MEDIUM. -/
theorem psi_second_derivative_test_proved : type_of% psi_second_derivative_test := by
  refine ⟨300, by norm_num, ?_⟩
  intro f f' f'' lam a b hlam hab hf
  let P : ℝ := (b : ℝ) - a
  have hP : 0 ≤ P := sub_nonneg.mpr (by exact_mod_cast hab)
  have hInv : 0 ≤ lam ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hlam.le _
  rcases le_or_gt 1 lam with hlarge | hsmall
  · have hp : 1 ≤ lam ^ (1 / 3 : ℝ) := Real.one_le_rpow hlarge (by norm_num)
    have h := mul_le_mul_of_nonneg_left hp hP
    calc
      _ ≤ ∑ n ∈ Ioc a b, |Int.fract (f n) - 1 / 2| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Ioc a b, (1 / 2 : ℝ) :=
        sum_le_sum fun n _ => Feed1122SawtoothSumBound.abs_sawtooth_le (f n)
      _ = P * (1 / 2) := by rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub hab]
      _ ≤ _ := by dsimp [P] at *; nlinarith
  let U := lam ^ (-(1 / 3) : ℝ)
  let m := ⌊U⌋₊
  let S := Ioc a b
  have hU1 : 1 ≤ U := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hlam hsmall.le
      (by norm_num : (-(1 / 3) : ℝ) ≤ 0)
  have hU : 0 < U := by linarith
  have hM : 1 ≤ m := by rw [Nat.one_le_floor_iff]; exact hU1
  have hMle : (m : ℝ) ≤ U := Nat.floor_le hU.le
  have hMup : U ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one U).le
  have hcard : (S.card : ℝ) = P := by simp [S, P, Nat.cast_sub hab]
  have hrecip : 1 / ((m : ℝ) + 1) ≤ lam ^ (1 / 3 : ℝ) := calc
    _ ≤ 1 / U := one_div_le_one_div_of_le hU hMup
    _ = _ := by dsimp [U]; rw [Real.rpow_neg hlam.le, one_div, inv_inv]
  have hsqr : Real.sqrt lam * Real.sqrt (m : ℝ) ≤ lam ^ (1 / 3 : ℝ) := calc
    _ ≤ Real.sqrt lam * Real.sqrt U := by gcongr
    _ = _ := by
      dsimp [U]
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]
      norm_num
  have hinv : 1 / Real.sqrt lam = lam ^ (-(1 / 2) : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hlam.le, one_div]
  let E (k : ℕ) : ℝ := ‖∑ n ∈ S,
    LeanLab.BakerHarmanPintz1997.PortedVanDerCorput.eK ((k : ℝ) * f n)‖
  have hE (k : ℕ) (hk : k ∈ Icc 1 m) :
      E k ≤ 8 * (8 * P * Real.sqrt ((k : ℝ) * lam) + 1 / Real.sqrt ((k : ℝ) * lam)) := by
    have hk0 : 0 < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp hk).1
    dsimp only [E, P, S]
    apply sawtooth_exponential_second_derivative (f := fun t => (k : ℝ) * f t) (f' := fun t => (k : ℝ) * f' t)
      (f'' := fun t => (k : ℝ) * f'' t) hab (mul_pos hk0 hlam)
    intro t ht
    obtain ⟨h1, h2, h3, h4⟩ := hf t ht
    exact ⟨h1.const_mul _, h2.const_mul _, mul_le_mul_of_nonneg_left h3 hk0.le,
      (mul_le_mul_of_nonneg_left h4 hk0.le).trans_eq (by ring)⟩
  have hweighted :
      (∑ k ∈ Icc 1 m, (1 / (k : ℝ) - 1 / ((m : ℝ) + 1)) * E k) ≤
        128 * P * lam ^ (1 / 3 : ℝ) + 24 * lam ^ (-(1 / 2) : ℝ) := by
    calc
      _ ≤ ∑ k ∈ Icc 1 m, (1 / (k : ℝ)) *
          (8 * (8 * P * Real.sqrt ((k : ℝ) * lam) + 1 / Real.sqrt ((k : ℝ) * lam))) := by
        apply sum_le_sum
        intro k hk
        refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hE k hk) (by positivity))
        exact sub_le_self _ (by positivity)
      _ = ∑ k ∈ Icc 1 m,
          ((64 * P * Real.sqrt lam) * (1 / Real.sqrt (k : ℝ)) +
            (8 / Real.sqrt lam) * (1 / ((k : ℝ) * Real.sqrt (k : ℝ)))) := by
        apply sum_congr rfl
        intro k hk
        have hk0 : 0 < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp hk).1
        rw [Real.sqrt_mul hk0.le]
        have hkey : (k : ℝ) ≠ 0 := hk0.ne'
        have hkey' : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.2 hk0).ne'
        have hkey'' : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.2 hlam).ne'
        field_simp
        rw [Real.sq_sqrt hk0.le] <;> ring
      _ = (64 * P * Real.sqrt lam) * (∑ k ∈ Icc 1 m, 1 / Real.sqrt (k : ℝ)) +
          (8 / Real.sqrt lam) * (∑ k ∈ Icc 1 m, 1 / ((k : ℝ) * Real.sqrt (k : ℝ))) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ (64 * P * Real.sqrt lam) * (2 * Real.sqrt (m : ℝ)) + (8 / Real.sqrt lam) * 3 :=
        add_le_add (mul_le_mul_of_nonneg_left (sawtooth_frequency_weight_sums m).1 (by positivity))
          (mul_le_mul_of_nonneg_left (sawtooth_frequency_weight_sums m).2 (by positivity))
      _ = 128 * P * (Real.sqrt lam * Real.sqrt (m : ℝ)) + 24 * (1 / Real.sqrt lam) := by ring
      _ ≤ _ := by
        rw [hinv]
        gcongr
  have hET : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |((S.filter (fun n : ℕ => Int.fract (f n) < t)).card : ℝ) - t * S.card| ≤
        6 * P / ((m : ℝ) + 1) +
          4 / Real.pi * (128 * P * lam ^ (1 / 3 : ℝ) + 24 * lam ^ (-(1 / 2) : ℝ)) := by
    intro t ht
    have hs := LeanLab.ExceptionalSet.DQLemma4.erdosTuranDQ4_proved S (fun n => f n)
      0 t le_rfl ht.1 ht.2 m hM
    have he (x : ℝ) : LeanLab.ExceptionalSet.U1539.eC x =
        LeanLab.BakerHarmanPintz1997.PortedVanDerCorput.eK x := by
      unfold LeanLab.ExceptionalSet.U1539.eC LeanLab.BakerHarmanPintz1997.PortedVanDerCorput.eK
      congr 1
      push_cast
      ring
    simp only [Int.fract_nonneg, true_and, sub_zero, hcard, he] at hs ⊢
    exact hs.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hweighted (show 0 ≤ 4 / Real.pi by positivity)))
  have hmain := sawtooth_sum_le_of_initial_counts S (fun n => f n) hET
  refine hmain.trans ?_
  have hleft : 6 * P / ((m : ℝ) + 1) ≤ 6 * P * lam ^ (1 / 3 : ℝ) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hrecip (by positivity)
  have hπ : 4 / Real.pi ≤ 2 := (div_le_iff₀ Real.pi_pos).2 (by linarith [Real.pi_gt_three])
  have hmiddle := mul_le_mul_of_nonneg_right hπ
    (show 0 ≤ 128 * P * lam ^ (1 / 3 : ℝ) + 24 * lam ^ (-(1 / 2) : ℝ) from by positivity)
  have hMainNonneg : 0 ≤ P * lam ^ (1 / 3 : ℝ) := by positivity
  change _ ≤ 300 * (P * lam ^ (1 / 3 : ℝ) + lam ^ (-(1 / 2) : ℝ))
  linarith

/-- LEAF: Halupczok page 337. Apply the proved sawtooth test on a single
dyadic interval of the divisor sum. Class EASY. -/
theorem block_sawtooth_bound_proved : type_of% block_sawtooth_bound := by
  obtain ⟨C, hC, hT⟩ := psi_second_derivative_test_proved
  refine ⟨3 * C, 1, by positivity, fun x hx a b ha hb hbN => ?_⟩
  rcases le_or_gt b a with hab | hab
  · have : Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [this, sum_empty, abs_zero]; positivity
  have ha1 : 1 ≤ a := by omega
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha1
  have hx0 : 0 < x := by linarith
  set lam : ℝ := x / (4 * (a : ℝ) ^ 3) with hlam
  have hlampos : 0 < lam := by positivity
  have hderiv : ∀ t ∈ Set.Icc (a : ℝ) b,
      HasDerivAt (fun t => x / t) (-x * (t ^ 2)⁻¹) t ∧
      HasDerivAt (fun t => -x * (t ^ 2)⁻¹) (2 * x / t ^ 3) t ∧
      lam ≤ 2 * x / t ^ 3 ∧ 2 * x / t ^ 3 ≤ 8 * lam := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hapos ht.1
    have htb : t ≤ 2 * a := ht.2.trans (by exact_mod_cast hb)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := (hasDerivAt_inv ht0.ne').const_mul x
      convert h using 1
      · ext s; simp [div_eq_mul_inv]
      · ring
    · have h := ((hasDerivAt_pow 2 t).inv (by positivity)).const_mul (-x)
      convert h using 1
      field_simp
      ring
    · rw [hlam, div_le_div_iff₀ (by positivity) (by positivity)]
      have : t ^ 3 ≤ (2 * a) ^ 3 := pow_le_pow_left₀ ht0.le htb 3
      nlinarith
    · rw [hlam, div_le_iff₀ (by positivity)]
      have : (a : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hapos.le ht.1 3
      field_simp
      nlinarith
  have hmain := hT (fun t => x / t) (fun t => -x * (t ^ 2)⁻¹) (fun t => 2 * x / t ^ 3) lam a b
    hlampos hab.le hderiv
  -- first term
  have hba : ((b : ℝ) - a) ≤ a := by
    have : (b : ℝ) ≤ 2 * a := by exact_mod_cast hb
    linarith
  have h1 : (a : ℝ) * lam ^ (1 / 3 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
    have e : (a : ℝ) * lam ^ (1 / 3 : ℝ) = (x / 4) ^ (1 / 3 : ℝ) := by
      have : (a : ℝ) = ((a : ℝ) ^ 3) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hapos.le]; norm_num
      rw [this, ← Real.mul_rpow (by positivity) hlampos.le, hlam]
      congr 1
      field_simp
    rw [e]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hfirst : ((b : ℝ) - a) * lam ^ (1 / 3 : ℝ) ≤ x ^ (1 / 3 : ℝ) :=
    (mul_le_mul_of_nonneg_right hba (by positivity)).trans h1
  -- second term
  have hasq : (a : ℝ) ≤ Real.sqrt x := by
    have h1 : (a : ℝ) < b := by exact_mod_cast hab
    have h2 : (b : ℝ) ≤ Real.sqrt x :=
      (Nat.cast_le.mpr hbN).trans (Nat.floor_le (Real.sqrt_nonneg x))
    linarith
  have ha2 : (a : ℝ) ^ 2 ≤ x := by
    have := pow_le_pow_left₀ hapos.le hasq 2
    rwa [Real.sq_sqrt hx0.le] at this
  have hsecond : lam ^ (-(1 / 2) : ℝ) ≤ 2 * x ^ (1 / 3 : ℝ) := by
    have hinv : lam ^ (-(1 / 2) : ℝ) = (4 * (a : ℝ) ^ 3 / x) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_neg hlampos.le, ← Real.inv_rpow hlampos.le, hlam, inv_div]
    rw [hinv]
    have hle : 4 * (a : ℝ) ^ 3 / x ≤ (2 * x ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [div_le_iff₀ hx0]
      have hx13 : 1 ≤ x ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hcube : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
      -- a^3 ≤ x * a ≤ x * sqrt x ≤ x * x^(2/3)?  use a^6 ≤ x^3 ≤ x^4 ... via squares
      have ha6 : ((a : ℝ) ^ 3) ^ 2 ≤ (x * (x ^ (1 / 3 : ℝ)) ^ 2) ^ 2 := by
        have : ((a : ℝ) ^ 3) ^ 2 = ((a : ℝ) ^ 2) ^ 3 := by ring
        rw [this]
        have h3 : ((a : ℝ) ^ 2) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) ha2 3
        have : x ^ 3 ≤ (x * (x ^ (1 / 3 : ℝ)) ^ 2) ^ 2 := by
          have : (x * (x ^ (1 / 3 : ℝ)) ^ 2) ^ 2 = x ^ 3 * x ^ (1 / 3 : ℝ) := by
            calc (x * (x ^ (1 / 3 : ℝ)) ^ 2) ^ 2 = x ^ 2 * ((x ^ (1 / 3 : ℝ)) ^ 3 * x ^ (1 / 3 : ℝ)) := by ring
              _ = _ := by rw [hcube]; ring
          rw [this]
          nlinarith [pow_pos hx0 3]
        linarith
      have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2:ℕ) ≠ 0)).mp ha6
      nlinarith
    calc (4 * (a : ℝ) ^ 3 / x) ^ (1 / 2 : ℝ) ≤ ((2 * x ^ (1 / 3 : ℝ)) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hle (by norm_num)
      _ = 2 * x ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  calc _ ≤ _ := hmain
    _ ≤ C * (x ^ (1 / 3 : ℝ) + 2 * x ^ (1 / 3 : ℝ)) := by gcongr
    _ = 3 * C * x ^ (1 / 3 : ℝ) := by ring

/-- LEAF: Halupczok page 337. The full sawtooth tail follows from the
proved dyadic interval bound and the existing dyadic partition. Class EASY. -/
theorem tail_sawtooth_bound_proved : type_of% Feed1122SawtoothSumBound.tail_sawtooth_bound := by
  obtain ⟨C, X0, hC, hT⟩ := block_sawtooth_bound_proved
  refine ⟨3 * C, max X0 3, by positivity, fun x hx => ?_⟩
  have hx3 : (3 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 ≤ x := by linarith
  have hlog : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      ((Real.exp_one_lt_d9.le.trans (by norm_num)).trans hx3)
  set a0 := ⌊x ^ (1 / 3 : ℝ)⌋₊ with ha0def
  set N := ⌊Real.sqrt x⌋₊ with hNdef
  have hp : 0 ≤ x ^ (1 / 3 : ℝ) := by positivity
  have ha1 : 1 ≤ a0 := by
    rw [ha0def, Nat.one_le_floor_iff]
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hfilt : (Icc 1 N).filter (fun m => a0 < m) = Ioc a0 N := by
    ext m
    simp only [mem_filter, mem_Icc, mem_Ioc]
    omega
  rw [hfilt]
  set k := Nat.log 2 N + 1 with hk
  have hNk : N ≤ 2 ^ k * a0 := by
    have := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N).le
    calc N ≤ 2 ^ k := this
      _ = 2 ^ k * 1 := by ring
      _ ≤ 2 ^ k * a0 := Nat.mul_le_mul_left _ ha1
  have hB : 0 ≤ C * x ^ (1 / 3 : ℝ) := by positivity
  have hD := dyadic_sum_bound x (C * x ^ (1 / 3 : ℝ)) N
    (fun a b h1 h2 h3 => hT x ((le_max_left _ _).trans hx) a b h1 h2 h3) hB k a0 le_rfl ha1 hNk
  have hNx : (N : ℝ) ≤ x := by
    have h1 : (N : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
    have h2 : Real.sqrt x ≤ x := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  have hL := natLog_le_log x N (by linarith) hNx
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hkle : (k : ℝ) ≤ 3 * Real.log x := by
    rw [hk]
    push_cast
    have : (Nat.log 2 N : ℝ) ≤ 2 * Real.log x := by
      nlinarith [(Nat.cast_nonneg (Nat.log 2 N) : (0 : ℝ) ≤ _)]
    linarith
  calc
    _ ≤ (k : ℝ) * (C * x ^ (1 / 3 : ℝ)) := hD
    _ ≤ (3 * Real.log x) * (C * x ^ (1 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hkle hB
    _ = 3 * C * x ^ (1 / 3 : ℝ) * Real.log x := by ring


/-- Halupczok page 337. The whole Voronoi sawtooth sum is bounded
by the proved short head and the proved dyadic tail. -/
theorem sawtooth_sum_bound_proved :
    type_of% Feed1122SawtoothSumBound.sawtooth_sum_bound_of_leaves := by
  obtain ⟨C, X0, hC, hT⟩ := tail_sawtooth_bound_proved
  refine ⟨C + 1, max X0 3, by positivity, fun x hx => ?_⟩
  have hx3 : (3 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 ≤ x := by linarith
  have hlog : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      ((Real.exp_one_lt_d9.le.trans (by norm_num)).trans hx3)
  have hp : 0 ≤ x ^ (1 / 3 : ℝ) := by positivity
  have hsplit := sum_filter_add_sum_filter_not (Icc 1 ⌊Real.sqrt x⌋₊)
    (fun m => ⌊x ^ (1 / 3 : ℝ)⌋₊ < m) (fun m : ℕ => Int.fract (x / m) - 1 / 2)
  rw [← hsplit]
  have hT' := hT x ((le_max_left _ _).trans hx)
  have hH := Feed1122SawtoothSumBound.head_sawtooth_bound x hx0
  have hpl : x ^ (1 / 3 : ℝ) ≤ x ^ (1 / 3 : ℝ) * Real.log x := le_mul_of_one_le_right hp hlog
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ C * x ^ (1 / 3 : ℝ) * Real.log x + x ^ (1 / 3 : ℝ) / 2 := add_le_add hT' hH
    _ ≤ (C + 1) * x ^ (1 / 3 : ℝ) * Real.log x := by nlinarith

/-- LEAF: Voronoi 1903 page 243, cited on Halupczok page 337
below display 2.2. The exact divisor summatory estimate follows
from the proved hyperbola and sawtooth bounds. Class MEDIUM. -/
theorem voronoi_divisor_sum_asymptotic_proved :
    type_of% Decomp532a.voronoi_divisor_sum_asymptotic := by
  obtain ⟨CA, XA, hCA, hA⟩ := Feed1122VoronoiDivisorSumAsymptotic.divisor_sum_sawtooth_form
  obtain ⟨CB, XB, hCB, hB⟩ := sawtooth_sum_bound_proved
  refine ⟨CA + 2 * CB, max (max XA XB) 2, by positivity, le_max_right _ _, fun x hx => ?_⟩
  have hA' := hA x ((le_max_left _ _).trans ((le_max_left _ _).trans hx))
  have hB' := hB x ((le_max_right _ _).trans ((le_max_left _ _).trans hx))
  obtain ⟨a1, a2⟩ := abs_le.mp hA'
  obtain ⟨b1, b2⟩ := abs_le.mp hB'
  have he : (CA + 2 * CB) * x ^ (1 / 3 : ℝ) * Real.log x =
      CA * x ^ (1 / 3 : ℝ) * Real.log x + 2 * (CB * x ^ (1 / 3 : ℝ) * Real.log x) := by ring
  rw [he]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Halupczok page 337 below display 2.2. The bounded initial range
is included by enlarging the divisor summatory constant. -/
theorem voronoi_divisor_sum_proved : type_of% Decomp532a.voronoi_divisor_sum := by
  obtain ⟨C, X0, hC, _, hV⟩ := voronoi_divisor_sum_asymptotic_proved
  exact Decomp532a.divisor_sum_global_of_eventual C _ X0 hC.le hV

/-- LEAF: Halupczok page 337 display 2.2. The short interval bound
follows by differencing the proved divisor sum estimate. Class EASY. -/
theorem short_divisor_interval_proved : type_of% Decomp532a.short_divisor_interval := by
  obtain ⟨C, hC, hV⟩ := voronoi_divisor_sum_proved
  exact Decomp532a.short_divisor_interval_of_summatory C _ hC.le hV

/-- Halupczok page 337 display 2.2. The short divisor estimates give
the interval moment for the count of divisors below Q. -/
theorem divisor_interval_moment_proved :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N : ℝ) (Q : ℕ), 2 ≤ M → 0 ≤ N → N ≤ 2 * M →
      ∑ s ∈ Ioc ⌊M⌋₊ ⌊M + N⌋₊,
          (((Icc 1 Q).filter (fun u => u ∣ s)).card : ℝ) ^ 2 ≤
        C * (N + M ^ (1 / 3 : ℝ) * (Q : ℝ) ^ (2 / 3 : ℝ)) *
          (1 + Real.log M) * (1 + Real.log Q) ^ 2 := by
  obtain ⟨C, hC, hshort⟩ := short_divisor_interval_proved
  exact ⟨C, hC, fun M N Q hM hN hNM =>
    Decomp532a.interval_moment_of_short_bound C M N Q hM hN hC.le
      (fun u hu => hshort M N u hM hN hNM (mem_Icc.mp hu).1)⟩

/-- Halupczok pages 336 and 337. The translated divisor moment and
finite Cauchy Schwarz inequality give the squared progression
estimate for the full modulus range. -/
theorem complex_progression_bound_proved : type_of% Decomp532a.complex_progression_bound := by
  obtain ⟨C, hC, hMom⟩ := divisor_interval_moment_proved
  refine ⟨C, hC, ?_⟩
  intro X R Q a w hX hM hR hRM
  have hShift := Decomp532a.residue_moment_le_interval X R a Q hX hR (by linarith)
  have hCS := Decomp532a.complex_filter_cauchy (kRange X R) (Icc 1 Q)
    (fun (q n : ℕ) => (n : ℤ) ≡ a [ZMOD q]) w
  exact hCS.trans (mul_le_mul_of_nonneg_left (hShift.trans (hMom _ _ _ hM hR hRM))
    (sum_nonneg fun _ _ => sq_nonneg _))

end LeanLab.Halupczok2012.Feed1122SawtoothSumBoundS136Dyadic
