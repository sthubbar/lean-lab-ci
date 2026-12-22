import LeanLab.LanguascoPintzZaccagnini2007.PintzBetaAudit856
import LeanLab.LanguascoPintzZaccagnini2007.Decomp481c
import LeanLab.Common.CircleOrth
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
Pintz 2018 pages 12 and 13, Lemma 4.9, and page 36, display 10.23.
The derivative comparison is summed with its local reciprocal weights.
The edge integral argument follows SPLIT_Eq25_major_to_R3.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Filter MeasureTheory

/-- On the part of the beta kernel at least one from both endpoints, each derivative
term has its own reciprocal distance to the corresponding endpoint. -/
theorem pintz_beta_derivative900 {N x : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ N - x)
    (s t : ℂ) (hs : s.re ≤ 1) (ht : t.re ≤ 1) :
    ∃ d : ℂ, HasDerivAt (fun y : ℝ => (y : ℂ) ^ (s - 1) * ((N - y : ℝ) : ℂ) ^ (t - 1)) d x ∧
      ‖d‖ ≤ ‖s - 1‖ * x⁻¹ + ‖t - 1‖ * (N - x)⁻¹ := by
  have hdx (v : ℂ) {u : ℝ} (hu : 1 ≤ u) :
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ v) (v * (u : ℂ) ^ (v - 1)) u := by
    by_cases hv : v = 0
    · subst v
      simpa using hasDerivAt_const u (1 : ℂ)
    · exact hasDerivAt_ofReal_cpow_const (by linarith) hv
  have hpow (v : ℂ) (hv : v.re ≤ 1) {u : ℝ} (hu : 1 ≤ u) :
      ‖(u : ℂ) ^ (v - 1)‖ ≤ 1 ∧ ‖(u : ℂ) ^ (v - 1 - 1)‖ ≤ u⁻¹ := by
    have hu0 : 0 < u := by linarith
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    simp only [Complex.sub_re, Complex.one_re]
    refine ⟨Real.rpow_le_one_of_one_le_of_nonpos hu (by linarith), ?_⟩
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  have hdy := (hdx (t - 1) hy).scomp x ((hasDerivAt_const x N).sub (hasDerivAt_id x))
  simp only [zero_sub, neg_smul, one_smul, Function.comp_def] at hdy
  refine ⟨_, (hdx (s - 1) hx).mul hdy, (norm_add_le _ _).trans ?_⟩
  simp only [norm_mul, norm_neg]
  obtain ⟨hx0, hx1⟩ := hpow s hs hx
  obtain ⟨hy0, hy1⟩ := hpow t ht hy
  calc
    _ ≤ ‖s - 1‖ * x⁻¹ * 1 + 1 * (‖t - 1‖ * (N - x)⁻¹) := by gcongr
    _ = _ := by ring

/-- Right endpoint quadrature on unit cells retains each cell's derivative bound. -/
theorem pintz_unit_cell_quadrature900 (f : ℝ → ℂ) {a b : ℕ} (hab : a ≤ b) (L : ℕ → ℝ)
    (hL : ∀ k ∈ Ico a b, 0 ≤ L k)
    (hd : ∀ k ∈ Ico a b, ∀ x ∈ Set.Icc (k : ℝ) (k + 1),
      ∃ d : ℂ, HasDerivAt f d x ∧ ‖d‖ ≤ L k) :
    ‖(∑ k ∈ Ico a b, f (k + 1)) - ∫ x in (a : ℝ)..b, f x‖ ≤ ∑ k ∈ Ico a b, L k := by
  have hint (k : ℕ) (hk : k ∈ Ico a b) : IntervalIntegrable f volume (k : ℝ) (k + 1) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    exact fun x hx => (hd k hk x hx).choose_spec.1.continuousAt.continuousWithinAt
  have hid (k : ℕ) (hk : k ∈ Ico a b) :
      ‖f (k + 1) - ∫ x in (k : ℝ)..k + 1, f x‖ ≤ L k := by
    have he : f (k + 1) - ∫ x in (k : ℝ)..k + 1, f x =
        ∫ x in (k : ℝ)..k + 1, f (k + 1) - f x := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hint k hk), intervalIntegral.integral_const]
      simp
    rw [he]
    have hdiff (x : ℝ) (hx : x ∈ Set.Icc (k : ℝ) (k + 1)) :=
      (hd k hk x hx).choose_spec.1.differentiableAt
    have hbound (x : ℝ) (hx : x ∈ Set.Icc (k : ℝ) (k + 1)) : ‖deriv f x‖ ≤ L k := by
      rw [(hd k hk x hx).choose_spec.1.deriv]
      exact (hd k hk x hx).choose_spec.2
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (k : ℝ)) (b := k + 1) (C := L k) (f := fun x => f (k + 1) - f x) (by
        intro x hx
        rw [Set.uIoc_of_le (by linarith)] at hx
        have hp := (convex_Icc (k : ℝ) (k + 1)).norm_image_sub_le_of_norm_deriv_le hdiff hbound
          ⟨hx.1.le, hx.2⟩ ⟨by linarith, le_rfl⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.2])] at hp
        exact hp.trans (by nlinarith only [mul_nonneg (hL k hk) (sub_nonneg.mpr hx.1.le)]))
    simpa using hh
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k : ℕ => (k : ℝ)) hab
    (fun k hk => by simpa using hint k (mem_Ico.mpr hk)), ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
  simpa using hid k hk

/-- The sum of the local reciprocal bounds is controlled by the harmonic sum
at the target. Reflection reverses the unit cells. -/
theorem pintz_beta_reciprocals900 {a n : ℕ} (ha : 1 ≤ a) (s t : ℂ) :
    (∑ k ∈ Ico a (n - a),
      (‖s - 1‖ * (k : ℝ)⁻¹ + ‖t - 1‖ * ((n - 1 - k : ℕ) : ℝ)⁻¹)) ≤
      (‖s - 1‖ + ‖t - 1‖) * (1 + Real.log n) := by
  have hreflect : (∑ k ∈ Ico a (n - a), ((n - 1 - k : ℕ) : ℝ)⁻¹) =
      ∑ k ∈ Ico a (n - a), (k : ℝ)⁻¹ := by
    refine sum_bij' (fun k _ => n - 1 - k) (fun k _ => n - 1 - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_Ico] at hk ⊢
      omega
    · intro k hk
      simp only [mem_Ico] at hk ⊢
      omega
    · intro k hk
      simp only [mem_Ico] at hk
      omega
    · intro k hk
      simp only [mem_Ico] at hk
      omega
    · intro k _
      rfl
  have hsubset : Ico a (n - a) ⊆ Icc 1 n := by
    intro k hk
    simp only [mem_Ico] at hk
    exact mem_Icc.mpr ⟨ha.trans hk.1, by omega⟩
  have hcap : (∑ k ∈ Ico a (n - a), (k : ℝ)⁻¹) ≤ 1 + Real.log n := by
    refine (sum_le_sum_of_subset_of_nonneg hsubset (fun k _ _ => by positivity)).trans ?_
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log n
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hreflect, ← add_mul]
  exact mul_le_mul_of_nonneg_left hcap (by positivity)

/-- Pintz 2018 page 13, display 4.10.
The left omitted integral costs at most twice its length when the left
exponent has real part at least one half and both are at most one. -/
private theorem pintz_beta_edge_integral900 {a N : ℝ} (ha : 1 ≤ a) (haN : a + 1 ≤ N)
    (s t : ℂ) (hs : 1 / 2 ≤ s.re) (hs1 : s.re ≤ 1) (ht : t.re ≤ 1) :
    let f := fun x : ℝ => (x : ℂ) ^ (s - 1) * ((N - x : ℝ) : ℂ) ^ (t - 1)
    IntervalIntegrable f volume 0 a ∧ ‖∫ x in 0..a, f x‖ ≤ 2 * a := by
  intro f
  have hapos : 0 < a := by linarith
  have he : -1 < (s - 1).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  constructor
  · apply (intervalIntegral.intervalIntegrable_cpow' he).mul_continuousOn
    rw [Set.uIcc_of_le hapos.le]
    intro x hx
    have hxN : N - x ≠ 0 := by linarith [hx.2]
    exact ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hxN)).comp
      ((continuousAt_const.sub continuousAt_id) : ContinuousAt (fun y : ℝ => N - y) x)).continuousWithinAt
  · have hbound : ‖∫ x in 0..a, f x‖ ≤ ∫ x in 0..a, x ^ (s.re - 1) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hapos.le
      · apply Eventually.of_forall
        intro x hx
        have hy : 1 ≤ N - x := by linarith [hx.2]
        dsimp [f]
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
          Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < N - x)]
        simp only [Complex.sub_re, Complex.one_re]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _) (Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith))
      · exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    apply hbound.trans
    rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow (by linarith), sub_zero,
      div_le_iff₀ (by linarith)]
    have hp : a ^ s.re ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha hs1
    rw [Real.rpow_one] at hp
    nlinarith only [hp, mul_nonneg hapos.le (sub_nonneg.mpr hs)]

/-- Cutting the beta convolution at both edges costs four times the cutoff.
The right endpoint quadrature adds a harmonic factor times the sizes of the exponents. -/
theorem pintz_truncated_beta_convolution900 {a n : ℕ} (ha : 1 ≤ a) (han : 2 * a ≤ n)
    (s t : ℂ) (hs : 1 / 2 ≤ s.re) (hs1 : s.re ≤ 1) (ht : 1 / 2 ≤ t.re) (ht1 : t.re ≤ 1) :
    ‖(∑ k ∈ Ico a (n - a), ((k + 1 : ℕ) : ℂ) ^ (s - 1) *
      ((n : ℂ) - (k + 1 : ℕ)) ^ (t - 1)) -
        gammaPair481 s t n‖ ≤ (‖s - 1‖ + ‖t - 1‖) * (1 + Real.log n) + 4 * a := by
  let f (x : ℝ) := (x : ℂ) ^ (s - 1) * (((n : ℝ) - x : ℝ) : ℂ) ^ (t - 1)
  let g (x : ℝ) := (x : ℂ) ^ (t - 1) * (((n : ℝ) - x : ℝ) : ℂ) ^ (s - 1)
  have haR : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have hnaR : (a : ℝ) + 1 ≤ n := by exact_mod_cast (show a + 1 ≤ n by omega)
  have hna : a ≤ n - a := by omega
  have hcast : ((n - a : ℕ) : ℝ) = (n : ℝ) - a := Nat.cast_sub (by omega)
  let L (k : ℕ) := ‖s - 1‖ * (k : ℝ)⁻¹ + ‖t - 1‖ * ((n - 1 - k : ℕ) : ℝ)⁻¹
  have hd (k : ℕ) (hk : k ∈ Ico a (n - a)) (x : ℝ)
      (hx : x ∈ Set.Icc (k : ℝ) (k + 1)) :
      ∃ d : ℂ, HasDerivAt f d x ∧ ‖d‖ ≤ L k := by
    obtain ⟨hka, hkn⟩ := mem_Ico.mp hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast ha.trans hka
    have hkr : (1 : ℝ) ≤ (n - 1 - k : ℕ) := by
      exact_mod_cast (show 1 ≤ n - 1 - k by omega)
    have he : ((n - 1 - k : ℕ) : ℝ) = (n : ℝ) - (k + 1) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      ring
    have hyr : ((n - 1 - k : ℕ) : ℝ) ≤ (n : ℝ) - x := by rw [he]; linarith [hx.2]
    obtain ⟨d, hd, hb⟩ := pintz_beta_derivative900 (N := (n : ℝ))
      (hk1.trans hx.1) (hkr.trans hyr) s t hs1 ht1
    refine ⟨d, hd, hb.trans ?_⟩
    have hxinv : x⁻¹ ≤ (k : ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by linarith) hx.1
    have hyinv : ((n : ℝ) - x)⁻¹ ≤ ((n - 1 - k : ℕ) : ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by linarith) hyr
    exact add_le_add (mul_le_mul_of_nonneg_left hxinv (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hyinv (norm_nonneg _))
  have hquad := (pintz_unit_cell_quadrature900 f hna L (fun k _ => by dsimp [L]; positivity)
    hd).trans (pintz_beta_reciprocals900 (n := n) ha s t)
  rw [hcast] at hquad
  have hmidDeriv (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) ((n : ℝ) - a)) :
      DifferentiableAt ℝ f x := by
    have hlo : (1 : ℝ) ≤ x := haR.trans hx.1
    have hhi : (1 : ℝ) ≤ (n : ℝ) - x := by linarith [hx.2]
    exact (pintz_beta_derivative900 hlo hhi s t hs1 ht1).choose_spec.1.differentiableAt
  obtain ⟨hleft, hleftB⟩ := pintz_beta_edge_integral900 haR hnaR s t hs hs1 ht1
  obtain ⟨hother, hotherB⟩ := pintz_beta_edge_integral900 haR hnaR t s ht ht1 hs1
  change IntervalIntegrable f volume 0 a at hleft
  change ‖∫ x in 0..(a : ℝ), f x‖ ≤ 2 * a at hleftB
  change IntervalIntegrable g volume 0 a at hother
  change ‖∫ x in 0..(a : ℝ), g x‖ ≤ 2 * a at hotherB
  have hreflect (x : ℝ) : g (n - x) = f x := by simp [g, f, mul_comm]
  have hright : IntervalIntegrable f volume ((n : ℝ) - a) n := by
    simpa only [hreflect, sub_zero] using (hother.comp_sub_left (n : ℝ)).symm
  have hrightB : ‖∫ x in (n : ℝ)-a..n, f x‖ ≤ 2 * a := by
    simp_rw [← hreflect]
    simpa only [intervalIntegral.integral_comp_sub_left g, sub_self, sub_sub_cancel] using hotherB
  have hmid : IntervalIntegrable f volume (a : ℝ) (n - a) := by
    apply ContinuousOn.intervalIntegrable
    have hac : (a : ℝ) ≤ (n - a : ℕ) := by exact_mod_cast hna
    rw [Set.uIcc_of_le (hcast ▸ hac)]
    intro x hx
    exact (hmidDeriv x hx).continuousAt.continuousWithinAt
  have hsum := (intervalIntegral.integral_add_adjacent_intervals hleft hmid).symm
  have htotal := intervalIntegral.integral_add_adjacent_intervals (hleft.trans hmid) hright
  rw [hsum] at htotal
  have hgamma : (∫ x in 0..(n : ℝ), f x) = gammaPair481 s t n := by
    simpa only [f, Complex.ofReal_sub, Complex.ofReal_natCast] using
      pintz_gamma_pair_integral856 s t (by linarith) (by linarith) n (by omega)
  rw [← hgamma, ← htotal]
  have hident :
      (∑ k ∈ Ico a (n - a), ((k + 1 : ℕ) : ℂ) ^ (s - 1) * ((n : ℂ) - (k + 1 : ℕ)) ^ (t - 1)) =
        ∑ k ∈ Ico a (n - a), f (k+1) := by simp [f]
  rw [hident]
  generalize (∑ k ∈ Ico a (n-a), f (k+1)) = Z at *
  generalize (∫ x in 0..(a : ℝ), f x) = l at *
  generalize (∫ x in (a : ℝ)..(n : ℝ)-a, f x) = m at *
  generalize (∫ x in (n : ℝ)-a..n, f x) = r at *
  rw [show Z - (l + m + r) = (Z - m) - l - r by abel]
  linarith only [norm_sub_le ((Z-m)-l) r, norm_sub_le (Z-m) l, hquad, hleftB, hrightB]

/-- The strict truncation in Pintz display 1.7 and the Gamma term in display 10.23.
The bound covers targets both above and below twice the cutoff. -/
theorem pintz_strict_beta_convolution900 {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n)
    (s t : ℂ) (hs : 1 / 2 ≤ s.re) (hs1 : s.re ≤ 1) (ht : 1 / 2 ≤ t.re) (ht1 : t.re ≤ 1) :
    ‖(∑ k ∈ Ico (a + 1) (n - a), (k : ℂ) ^ (s - 1) * ((n : ℂ) - k) ^ (t - 1)) -
        gammaPair481 s t n‖ ≤ (‖s - 1‖ + ‖t - 1‖) * (1 + Real.log n) + 8 * a := by
  by_cases hbig : 2 * a < n
  · let f (k : ℕ) := (k : ℂ) ^ (s - 1) * ((n : ℂ) - k) ^ (t - 1)
    have h := pintz_truncated_beta_convolution900 ha hbig.le s t hs hs1 ht ht1
    change ‖(∑ k ∈ Ico a (n - a), f (k + 1)) - _‖ ≤ _ at h
    rw [sum_Ico_add' f a (n - a) 1, sum_Ico_succ_top (by omega : a + 1 ≤ n - a)] at h
    have hk : 1 ≤ n - a := by omega
    have hsub : (n : ℂ) - ↑(n - a : ℕ) = (a : ℂ) := by rw [Nat.cast_sub (by omega)]; ring
    have hterm : ‖f (n - a)‖ ≤ 1 := by
      dsimp [f]
      rw [hsub, norm_mul, Complex.norm_natCast_cpow_of_pos hk, Complex.norm_natCast_cpow_of_pos ha]
      simp only [Complex.sub_re, Complex.one_re]
      refine (mul_le_of_le_one_left (by positivity) ?_).trans ?_
      · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk) (by linarith)
      · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ha) (by linarith)
    let Z := ∑ k ∈ Ico (a + 1) (n - a), f k
    change ‖Z + f (n - a) - gammaPair481 s t n‖ ≤ _ at h
    change ‖Z - gammaPair481 s t n‖ ≤ _
    have he : Z - gammaPair481 s t n = (Z + f (n - a) - gammaPair481 s t n) - f (n - a) := by ring
    rw [he]
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
    exact (norm_sub_le _ _).trans (by linarith only [h, hterm, haR])
  · have hempty : Ico (a + 1) (n - a) = ∅ := Ico_eq_empty_of_le (by omega)
    rw [hempty, sum_empty, zero_sub, norm_neg]
    have hG := gamma_pair_bound481 hs ht hs1 ht1 hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hna : (n : ℝ) ≤ 2 * a := by exact_mod_cast (le_of_not_gt hbig)
    have hbound : Real.pi * (n : ℝ) ≤ 8 * a := by
      nlinarith only [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg n), hna]
    have hq : 0 ≤ (‖s - 1‖ + ‖t - 1‖) * (1 + Real.log n) :=
      mul_nonneg (by positivity) (by linarith [Real.log_nonneg hnR])
    exact hG.trans (hbound.trans (by linarith))

/-- Pintz display 10.23 has a uniform discrete beta estimate through height square root of X.
The harmonic derivative comparison allows the heights to rise with the scale. -/
theorem pintz_beta_tall_cutoff900 {X n : ℕ} (hn : 1 ≤ n) (hnX : n ≤ X)
    {ε : ℝ} (_hε : 0 < ε) (hε₁ : ε ≤ 1 / 4)
    (s t : ℂ) (hs : 1 / 2 ≤ s.re) (hs1 : s.re ≤ 1) (ht : 1 / 2 ≤ t.re) (ht1 : t.re ≤ 1)
    (hsi : |s.im| ≤ Real.sqrt X) (hti : |t.im| ≤ Real.sqrt X) :
    let a := ⌊(X : ℝ) ^ (1 - ε)⌋₊
    ‖(∑ k ∈ Ico (a + 1) (n - a), (k : ℂ) ^ (s - 1) * ((n : ℂ) - k) ^ (t - 1)) -
        gammaPair481 s t n‖ ≤ 28 * (X : ℝ) ^ (1 - ε) := by
  intro a
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast hn.trans hnX
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hX : (0 : ℝ) < X := by linarith
  have hu : 1 ≤ (X : ℝ) ^ (1 - ε) := Real.one_le_rpow hX₁ (by linarith)
  have ha : 1 ≤ a := Nat.le_floor (by simpa using hu)
  have haX : (a : ℝ) ≤ (X : ℝ) ^ (1 - ε) := Nat.floor_le (by positivity)
  have hsqrt : 1 ≤ Real.sqrt (X : ℝ) := by simpa using Real.sqrt_le_sqrt hX₁
  have hsize (z : ℂ) (hlo : 1 / 2 ≤ z.re) (hhi : z.re ≤ 1) (him : |z.im| ≤ Real.sqrt X) :
      ‖z - 1‖ ≤ 2 * Real.sqrt X := by
    have h := Complex.norm_le_abs_re_add_abs_im (z - 1)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      abs_of_nonpos (sub_nonpos.mpr hhi)] at h
    linarith
  have hlog : 1 + Real.log n ≤ 5 * (X : ℝ) ^ (1 / 4 : ℝ) := by
    have hle := Real.log_le_log (show (0 : ℝ) < n by linarith)
      (show (n : ℝ) ≤ X by exact_mod_cast hnX)
    have hlogX := Real.log_le_rpow_div hX.le (by norm_num : (0 : ℝ) < 1 / 4)
    have hpow := Real.one_le_rpow hX₁ (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    linarith
  have hprod : Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX]
    congr 1
    norm_num
  have hlarge := Real.rpow_le_rpow_of_exponent_le hX₁ (show (3 / 4 : ℝ) ≤ 1 - ε by linarith)
  refine (pintz_strict_beta_convolution900 ha hn s t hs hs1 ht ht1).trans ?_
  calc
    _ ≤ (4 * Real.sqrt (X : ℝ)) * (5 * (X : ℝ) ^ (1 / 4 : ℝ)) + 8 * a := by
      have hnorm : ‖s - 1‖ + ‖t - 1‖ ≤ 4 * Real.sqrt (X : ℝ) := by
        linarith [hsize s hs hs1 hsi, hsize t ht ht1 hti]
      exact add_le_add
        (mul_le_mul hnorm hlog (by linarith [Real.log_nonneg hnR]) (by positivity)) (le_refl _)
    _ = 20 * (X : ℝ) ^ (3 / 4 : ℝ) + 8 * a := by rw [← hprod]; ring
    _ ≤ _ := by linarith

open LeanLab.CircleOrth (ee ee_add integral_ee_int continuous_ee) in
/-- Full-period orthogonality gives the finite two-mode convolution in display 10.23.
The expansion follows Bhowmik and Grimmelt's finite convolution identity. -/
private theorem pintz_mode_convolution900 (s t : Finset ℕ) (a b : ℕ → ℂ) (m : ℕ) :
    (∫ α in (0 : ℝ)..1,
      (∑ n ∈ s, a n * ee (n * α)) * (∑ k ∈ t, b k * ee (k * α)) * ee (-(m * α))) =
      ∑ n ∈ s, ∑ k ∈ t, if n + k = m then a n * b k else 0 := by
  have hexpand (α : ℝ) :
      (∑ n ∈ s, a n * ee (n * α)) * (∑ k ∈ t, b k * ee (k * α)) * ee (-(m * α)) =
      ∑ n ∈ s, ∑ k ∈ t,
        (a n * b k) * ee ((((n : ℤ) + k - m : ℤ) : ℝ) * α) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro k hk
    calc
      _ = (a n * b k) * ((ee (n * α) * ee (k * α)) * ee (-(m * α))) := by ring
      _ = (a n * b k) * ee ((((n : ℤ) + k - m : ℤ) : ℝ) * α) := by
        rw [← ee_add, ← ee_add]
        congr 2
        push_cast
        ring
  simp_rw [hexpand]
  have hi (n k : ℕ) : IntervalIntegrable
      (fun α : ℝ => (a n * b k) * ee ((((n : ℤ) + k - m : ℤ) : ℝ) * α)) volume 0 1 :=
    (continuous_const.mul (continuous_ee.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum (s := s)
    (f := fun n α => ∑ k ∈ t, (a n * b k) * ee ((((n : ℤ) + k - m : ℤ) : ℝ) * α))
    (fun n _ => by
      convert IntervalIntegrable.sum t (fun k _ => hi n k) using 1
      ext α
      simp)]
  apply Finset.sum_congr rfl
  intro n hn
  rw [intervalIntegral.integral_finsetSum (fun k _ => hi n k)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [intervalIntegral.integral_const_mul, integral_ee_int]
  by_cases h : n + k = m
  · have hz : (n : ℤ) + k - m = 0 := by omega
    simp [h, hz]
  · have hz : (n : ℤ) + k - m ≠ 0 := by omega
    simp [h, hz]

/-- Pintz page 36, display 10.23. The full period integral of the two pole or zero
modes has a power-saving approximation uniformly up to the square-root height. -/
theorem pintz_tall_modes_full_period900 {X n : ℕ} (hn : 1 ≤ n) (hnX : n ≤ X)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1 / 4)
    (s t : ℂ) (hs : 1 / 2 ≤ s.re) (hs1 : s.re ≤ 1) (ht : 1 / 2 ≤ t.re) (ht1 : t.re ≤ 1)
    (hsi : |s.im| ≤ Real.sqrt X) (hti : |t.im| ≤ Real.sqrt X) :
    let a := ⌊(X : ℝ) ^ (1 - ε)⌋₊
    let I := Ico (a + 1) (X + 1)
    ‖(∫ α in (0 : ℝ)..1,
      (∑ k ∈ I, (k : ℂ) ^ (s - 1) * phase131 (k * α)) *
      (∑ k ∈ I, (k : ℂ) ^ (t - 1) * phase131 (k * α)) * phase131 (-(n * α))) -
      gammaPair481 s t n‖ ≤ 28 * (X : ℝ) ^ (1 - ε) := by
  intro a I
  have hphase (x : ℝ) : phase131 x = LeanLab.CircleOrth.ee x := rfl
  simp_rw [hphase]
  rw [pintz_mode_convolution900]
  have hsub : Ico (a + 1) (n - a) ⊆ I := Ico_subset_Ico_right (by omega)
  let F (k j : ℕ) := if k + j = n then (k : ℂ) ^ (s - 1) * (j : ℂ) ^ (t - 1) else 0
  have hsum : (∑ k ∈ I, ∑ j ∈ I, F k j) =
      ∑ k ∈ Ico (a + 1) (n - a), (k : ℂ) ^ (s - 1) * ((n : ℂ) - k) ^ (t - 1) := by
    rw [← sum_subset hsub (f := fun k => ∑ j ∈ I, F k j) (by
      intro k hk hbad
      apply sum_eq_zero
      intro j hj
      dsimp only [F]
      rw [ite_eq_right]
      simp only [I, mem_Ico] at hk hbad hj
      omega)]
    apply sum_congr rfl
    intro k hk
    have hh := mem_Ico.mp hk
    have hkn : k ≤ n := by omega
    have hmem : n - k ∈ I := mem_Ico.mpr ⟨by omega, by omega⟩
    rw [sum_eq_single_of_mem (n - k) hmem (fun j _ hj => by
      dsimp only [F]
      rw [ite_eq_right (by omega)])]
    simp only [F, Nat.add_sub_of_le hkn, ite_true, Nat.cast_sub hkn]
  change ‖(∑ k ∈ I, ∑ j ∈ I, F k j) - gammaPair481 s t n‖ ≤ _
  rw [hsum]
  exact pintz_beta_tall_cutoff900 hn hnX hε hε₁ s t hs hs1 ht ht1 hsi hti

#print axioms pintz_beta_derivative900
#print axioms pintz_unit_cell_quadrature900
#print axioms pintz_beta_reciprocals900
#print axioms pintz_beta_edge_integral900
#print axioms pintz_truncated_beta_convolution900
#print axioms pintz_strict_beta_convolution900
#print axioms pintz_beta_tall_cutoff900
#print axioms pintz_mode_convolution900
#print axioms pintz_tall_modes_full_period900

end LeanLab.LPZ2007
