/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.BlockMajorModels628
import LeanLab.KumchevLiu2007.SPLIT_prime_short_interval_character

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-! ### Transplanted display-22 prerequisites for the inner correction. -/

/-! ### Page 2 display 5, exact endpoints of the square root window -/

/-- Page 2 display 5: exact integer endpoints of the square root window. -/
private theorem sq_window_eq_Ico (Y : ℝ) :
    squareWindow Y = Finset.Ico ⌈Real.sqrt Y / 2⌉₊ ⌈Real.sqrt Y⌉₊ := by
  ext m
  simp only [squareWindow, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
    Nat.ceil_le, Nat.lt_ceil]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor h.2.le), h⟩

/-- Page 4 display 15: each closed major arc is measurable. -/
private theorem t2_measurableSet_arc (R : ℝ) (v : ℕ × ℕ) : MeasurableSet (arc R v) := by
  unfold arc
  exact measurableSet_le (by fun_prop) measurable_const

/-! ### Page 6 display 22 for T2 -/

private theorem windowY_ge_one {X ε : ℝ} (hX : 1 ≤ X) (hε : 0 < ε) : 1 ≤ windowY X ε :=
  Real.one_le_rpow hX (by linarith)

/-- PROVED. The split at Y |beta| = 1 behind display 22: a bound a Y^s in the
range Y |beta| at most one and b Y^s / (Y |beta|) beyond it give
(2a + 2b) Y^s / (1 + Y |beta|). -/
private theorem split_bound {N W Y β a b : ℝ} (hY : 0 < Y) (hW : 0 ≤ W) (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (h1 : Y * |β| ≤ 1 → N ≤ a * W) (h2 : 1 < Y * |β| → N ≤ b * W / (Y * |β|)) :
    N ≤ (2 * a + 2 * b) * W / (1 + Y * |β|) := by
  have hYb : 0 ≤ Y * |β| := mul_nonneg hY.le (abs_nonneg β)
  have hden : 0 < 1 + Y * |β| := by linarith
  rw [le_div_iff₀ hden]
  by_cases hc : Y * |β| ≤ 1
  · have := h1 hc
    nlinarith [mul_nonneg hb hW, mul_nonneg ha hW, mul_nonneg (mul_nonneg hb hW) hYb]
  · have hc' : 1 < Y * |β| := lt_of_not_ge hc
    have hpos : 0 < Y * |β| := by linarith
    have := h2 hc'
    rw [le_div_iff₀ hpos] at this
    nlinarith [mul_nonneg ha hW, mul_nonneg hb hW, mul_nonneg (mul_nonneg ha hW) hYb]

/-- PROVED. A trigonometric polynomial with coefficients w is bounded by the sum of
the norms of its coefficients. -/
private theorem trig_norm_le (S : Finset ℕ) (w : ℕ → ℂ) (k : ℕ → ℤ) (x : AddCircle (1 : ℝ)) :
    ‖∑ m ∈ S, w m * fourier (k m) x‖ ≤ ∑ m ∈ S, ‖w m‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  have h1 : ‖fourier (k m) x‖ = 1 := Circle.norm_coe _
  rw [norm_mul, h1, mul_one]

/-- Helper for display 54, page 16, proved 2026-11-12 PROVE PASS: the integral
term of f2 on page 15 is nonnegative and at most log of sqrt u over z0 divided by
log z0 times log sqrt u, since log t is at least log z0 and log of u over t is at
least log sqrt u on the range of integration. AI wrote the Lean code. -/
private theorem f2_integral_bound {a u : ℝ} (ha : 1 < a) (hab : a ≤ Real.sqrt u) :
    0 ≤ ∫ t in a..Real.sqrt u, 1 / (t * Real.log t * Real.log (u / t)) ∧
    ∫ t in a..Real.sqrt u, 1 / (t * Real.log t * Real.log (u / t)) ≤
      (1 / (Real.log a * Real.log (Real.sqrt u))) * Real.log (Real.sqrt u / a) := by
  have hb1 : 1 < Real.sqrt u := lt_of_lt_of_le ha hab
  have hu0 : 0 < u := by
    by_contra h; push Not at h; rw [Real.sqrt_eq_zero'.mpr h] at hb1; linarith
  have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0.le
  have hla : 0 < Real.log a := Real.log_pos ha
  have hlb : 0 < Real.log (Real.sqrt u) := Real.log_pos hb1
  have key : ∀ t ∈ Set.Icc a (Real.sqrt u), 0 < t ∧ Real.log a ≤ Real.log t ∧
      Real.log (Real.sqrt u) ≤ Real.log (u / t) := by
    intro t ⟨h1, h2⟩
    have ht : 0 < t := by linarith
    refine ⟨ht, Real.log_le_log (by linarith) h1, Real.log_le_log (by linarith) ?_⟩
    rw [le_div_iff₀ ht]; nlinarith
  have hcont : ContinuousOn (fun t => 1 / (t * Real.log t * Real.log (u / t)))
      (Set.uIcc a (Real.sqrt u)) := by
    rw [Set.uIcc_of_le hab]
    apply ContinuousOn.div continuousOn_const
    · apply ContinuousOn.mul (ContinuousOn.mul continuousOn_id ?_) ?_
      · exact Real.continuousOn_log.mono (fun t ht => by
          have := (key t ht).1; simp; linarith)
      · apply ContinuousOn.log (continuousOn_const.div continuousOn_id
          (fun t ht => ((key t ht).1).ne')) (fun t ht => ?_)
        exact div_ne_zero hu0.ne' (key t ht).1.ne'
    · intro t ht
      obtain ⟨h0, h1, h2⟩ := key t ht
      have : 0 < t * Real.log t * Real.log (u / t) := by
        have := lt_of_lt_of_le hla h1; have := lt_of_lt_of_le hlb h2; positivity
      exact this.ne'
  have hint : IntervalIntegrable (fun t => 1 / (t * Real.log t * Real.log (u / t)))
      MeasureTheory.volume a (Real.sqrt u) := hcont.intervalIntegrable
  refine ⟨intervalIntegral.integral_nonneg hab (fun t ht => ?_), ?_⟩
  · obtain ⟨h0, h1, h2⟩ := key t ht
    have := lt_of_lt_of_le hla h1; have := lt_of_lt_of_le hlb h2; positivity
  · rw [← integral_one_div_of_pos (by linarith) (by linarith), ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab hint
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hab]
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.div continuousOn_const continuousOn_id
      intro t ht; exact ((key t ht).1).ne'
    · intro t ht
      obtain ⟨h0, h1, h2⟩ := key t ht
      rw [one_div_mul_one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have : Real.log a * Real.log (Real.sqrt u) ≤ Real.log t * Real.log (u / t) :=
        mul_le_mul h1 h2 hlb.le (by linarith)
      nlinarith

/-- `‖e x - e y‖ ≤ 2π|x - y|`. -/
private lemma norm_e_sub_le (x y : ℝ) :
    ‖LeanLab.PNTPort.LargeSieve.e x - LeanLab.PNTPort.LargeSieve.e y‖ ≤ 2 * π * |x - y| := by
  have h1 : LeanLab.PNTPort.LargeSieve.e x - LeanLab.PNTPort.LargeSieve.e y =
      LeanLab.PNTPort.LargeSieve.e y * (LeanLab.PNTPort.LargeSieve.e (x - y) - 1) := by
    rw [mul_sub, mul_one, ← LeanLab.PNTPort.LargeSieve.e_add]
    congr 1
    ring_nf
  rw [h1, norm_mul, LeanLab.PNTPort.LargeSieve.norm_e, one_mul]
  have h2 : LeanLab.PNTPort.LargeSieve.e (x - y) - 1 =
      Complex.exp (I * ((2 * π * (x - y) : ℝ) : ℂ)) - 1 := rfl
  rw [h2, Complex.norm_exp_I_mul_ofReal_sub_one]
  have h3 : 2 * π * (x - y) / 2 = π * (x - y) := by ring
  rw [h3, Real.norm_eq_abs, abs_mul]
  have h4 : |(2 : ℝ)| = 2 := by norm_num
  rw [h4]
  have hs := Real.abs_sin_le_abs (x := π * (x - y))
  have hp : (0 : ℝ) ≤ π := pi_pos.le
  calc 2 * |Real.sin (π * (x - y))| ≤ 2 * |π * (x - y)| := by linarith
    _ = 2 * π * |x - y| := by rw [abs_mul, abs_of_nonneg hp]; ring

/-- `min (x, 1 - x) - |y| ≤ dist0 (x + t + y)` for `0 ≤ x ≤ 1` and an integer `t`.
Copied from `LeanLab.PNTPort.Vinogradov`, which this file does not import. -/
private lemma t2_dist0_ge {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (t : ℤ) :
    min x (1 - x) - |y| ≤ LeanLab.PNTPort.LargeSieve.dist0 (x + t + y) := by
  unfold LeanLab.PNTPort.LargeSieve.dist0
  set z : ℤ := round (x + t + y)
  have key : min x (1 - x) ≤ |x - ((z - t : ℤ) : ℝ)| := by
    rcases le_or_gt (z - t) 0 with h | h
    · have : ((z - t : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      exact (min_le_left _ _).trans (by linarith)
    · have h1 : (1 : ℤ) ≤ z - t := h
      have : (1 : ℝ) ≤ ((z - t : ℤ) : ℝ) := by exact_mod_cast h1
      rw [abs_of_nonpos (by linarith)]
      exact (min_le_right _ _).trans (by linarith)
  have e1 : x + t + y - z = (x - ((z - t : ℤ) : ℝ)) + y := by push_cast; ring
  rw [e1]
  have h2 : |x - ((z - t : ℤ) : ℝ)| ≤ |x - ((z - t : ℤ) : ℝ) + y| + |y| := by
    have := abs_add_le (x - ((z - t : ℤ) : ℝ) + y) (-y)
    rw [abs_neg, show x - ((z - t : ℤ) : ℝ) + y + -y = x - ((z - t : ℤ) : ℝ) by ring] at this
    exact this
  linarith

/-- On `(0, 2/3]` one has `2t ≤ ‖e t - 1‖`. -/
private lemma two_mul_le_norm_e_sub_one {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 2 / 3) :
    2 * t ≤ ‖LeanLab.PNTPort.LargeSieve.e t - 1‖ := by
  have hdist : t / 2 ≤ LeanLab.PNTPort.LargeSieve.dist0 t := by
    have hmin := t2_dist0_ge (x := t) (y := 0) (t := 0) h0.le
      (by linarith)
    simp only [abs_zero, sub_zero, add_zero, Int.cast_zero] at hmin
    rcases le_or_gt t (1 - t) with h | h
    · rw [min_eq_left h] at hmin; linarith
    · rw [min_eq_right h.le] at hmin; linarith
  have h4 := LeanLab.PNTPort.LargeSieve.four_dist0_le t
  linarith

private lemma inv_sub_inv_eq (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    y⁻¹ - x⁻¹ = (x - y) / (x * y) := by
  field_simp

/-- Kusmin-Landau: a sum `∑_{j<N} e(θ j)` whose first differences are increasing and
lie in `[δ, 4δ] ⊂ (0, 2/3]` is at most `6/δ`. -/
private theorem sum_e_le_of_mono_steps {θ : ℕ → ℝ} {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ j, j < N → 0 < θ (j + 1) - θ j)
    (hup : ∀ j, j < N → θ (j + 1) - θ j ≤ 2 / 3)
    (hlo : ∀ j, j < N → δ ≤ θ (j + 1) - θ j)
    (hhi : ∀ j, j < N → θ (j + 1) - θ j ≤ 4 * δ)
    (hmono : ∀ j, j + 1 < N → θ (j + 1) - θ j ≤ θ (j + 2) - θ (j + 1)) :
    ‖∑ j ∈ Finset.range N, LeanLab.PNTPort.LargeSieve.e (θ j)‖ ≤ 8 / δ := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    positivity
  set Δ : ℕ → ℝ := fun j => θ (j + 1) - θ j with hΔdef
  set z : ℕ → ℂ := fun j => LeanLab.PNTPort.LargeSieve.e (θ j) with hzdef
  set c : ℕ → ℂ := fun j => (LeanLab.PNTPort.LargeSieve.e (Δ j) - 1)⁻¹ with hcdef
  have hΔpos : ∀ j, j < N → 0 < Δ j := fun j hj => hpos j hj
  have hΔup : ∀ j, j < N → Δ j ≤ 2 / 3 := fun j hj => hup j hj
  have hΔlo : ∀ j, j < N → δ ≤ Δ j := fun j hj => hlo j hj
  have hΔhi : ∀ j, j < N → Δ j ≤ 4 * δ := fun j hj => hhi j hj
  have hΔmono : ∀ j, j + 1 < N → Δ j ≤ Δ (j + 1) := fun j hj => hmono j hj
  have hzn : ∀ j, ‖z j‖ = 1 := fun j => LeanLab.PNTPort.LargeSieve.norm_e (θ j)
  have hxlow : ∀ j, j < N → 2 * δ ≤ ‖LeanLab.PNTPort.LargeSieve.e (Δ j) - 1‖ := by
    intro j hj
    have h1 := two_mul_le_norm_e_sub_one (hΔpos j hj) (hΔup j hj)
    have h2 := hΔlo j hj
    linarith
  have hxne : ∀ j, j < N → LeanLab.PNTPort.LargeSieve.e (Δ j) - 1 ≠ 0 := by
    intro j hj h
    have h1 := hxlow j hj
    rw [h, norm_zero] at h1
    linarith
  have hkey : ∀ j, j < N → z j = c j * (z (j + 1) - z j) := by
    intro j hj
    have hstep : z (j + 1) = z j * LeanLab.PNTPort.LargeSieve.e (Δ j) := by
      show LeanLab.PNTPort.LargeSieve.e (θ (j + 1)) =
        LeanLab.PNTPort.LargeSieve.e (θ j) * LeanLab.PNTPort.LargeSieve.e (Δ j)
      rw [← LeanLab.PNTPort.LargeSieve.e_add]
      congr 1
      simp only [hΔdef]
      ring
    rw [hstep]
    show z j = (LeanLab.PNTPort.LargeSieve.e (Δ j) - 1)⁻¹ *
      (z j * LeanLab.PNTPort.LargeSieve.e (Δ j) - z j)
    rw [show z j * LeanLab.PNTPort.LargeSieve.e (Δ j) - z j
      = (LeanLab.PNTPort.LargeSieve.e (Δ j) - 1) * z j by ring,
      ← mul_assoc, inv_mul_cancel₀ (hxne j hj), one_mul]
  have htele : ∀ n : ℕ,
      ∑ j ∈ Finset.range (n + 1), c j * (z (j + 1) - z j) =
        c n * z (n + 1) - c 0 * z 0 -
          ∑ j ∈ Finset.range n, (c (j + 1) - c j) * z (j + 1) := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      ring
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring
  have hsum_eq : ∑ j ∈ Finset.range N, z j =
      c (N - 1) * z N - c 0 * z 0 -
        ∑ j ∈ Finset.range (N - 1), (c (j + 1) - c j) * z (j + 1) := by
    have h := htele (N - 1)
    rw [Nat.sub_add_cancel hN] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j hj => hkey j (Finset.mem_range.mp hj)
  have hcbd : ∀ j, j < N → ‖c j‖ ≤ 1 / (2 * δ) := by
    intro j hj
    have h1 := hxlow j hj
    have h2 : ‖c j‖ = (‖LeanLab.PNTPort.LargeSieve.e (Δ j) - 1‖)⁻¹ := by
      simp only [hcdef, norm_inv]
    rw [h2]
    have := inv_anti₀ (by linarith : (0 : ℝ) < 2 * δ) h1
    calc (‖LeanLab.PNTPort.LargeSieve.e (Δ j) - 1‖)⁻¹ ≤ (2 * δ)⁻¹ := this
      _ = 1 / (2 * δ) := by rw [one_div]
  have hcdiff : ∀ j, j + 1 < N →
      ‖(c (j + 1) - c j) * z (j + 1)‖ ≤
        (π / 2) / δ ^ 2 * (Δ (j + 1) - Δ j) := by
    intro j hj
    rw [norm_mul, hzn, mul_one]
    have hle : Δ j ≤ Δ (j + 1) := hΔmono j hj
    have halg : c (j + 1) - c j =
        (LeanLab.PNTPort.LargeSieve.e (Δ j) - LeanLab.PNTPort.LargeSieve.e (Δ (j + 1))) /
          ((LeanLab.PNTPort.LargeSieve.e (Δ j) - 1) *
            (LeanLab.PNTPort.LargeSieve.e (Δ (j + 1)) - 1)) := by
      simp only [hcdef]
      rw [inv_sub_inv_eq _ _ (hxne j (by omega)) (hxne (j + 1) hj)]
      ring_nf
    rw [halg, norm_div, norm_mul]
    have hn : ‖LeanLab.PNTPort.LargeSieve.e (Δ j) - LeanLab.PNTPort.LargeSieve.e (Δ (j + 1))‖
        ≤ 2 * π * (Δ (j + 1) - Δ j) := by
      have h := norm_e_sub_le (Δ j) (Δ (j + 1))
      have habs : |Δ j - Δ (j + 1)| = Δ (j + 1) - Δ j := by
        rw [abs_of_nonpos (by linarith)]
        ring
      rw [habs] at h
      exact h
    have hd1 := hxlow j (by omega)
    have hd2 := hxlow (j + 1) hj
    have hstep : ‖LeanLab.PNTPort.LargeSieve.e (Δ j) - LeanLab.PNTPort.LargeSieve.e (Δ (j + 1))‖ /
        (‖LeanLab.PNTPort.LargeSieve.e (Δ j) - 1‖ *
          ‖LeanLab.PNTPort.LargeSieve.e (Δ (j + 1)) - 1‖) ≤
        (2 * π * (Δ (j + 1) - Δ j)) / ((2 * δ) * (2 * δ)) := by
      apply div_le_div₀ (by positivity) hn (by positivity)
      exact mul_le_mul hd1 hd2 (by linarith) (by positivity)
    refine hstep.trans (le_of_eq ?_)
    field_simp
  have htelesc : ∑ j ∈ Finset.range (N - 1), (Δ (j + 1) - Δ j) = Δ (N - 1) - Δ 0 :=
    Finset.sum_range_sub Δ (N - 1)
  have htail : ∑ j ∈ Finset.range (N - 1), ‖(c (j + 1) - c j) * z (j + 1)‖ ≤
      (3 * π / 2) / δ := by
    have h1 : ∑ j ∈ Finset.range (N - 1), ‖(c (j + 1) - c j) * z (j + 1)‖ ≤
        ∑ j ∈ Finset.range (N - 1), (π / 2) / δ ^ 2 * (Δ (j + 1) - Δ j) :=
      Finset.sum_le_sum fun i hi => hcdiff i (by have := Finset.mem_range.mp hi; omega)
    have h2 : ∑ j ∈ Finset.range (N - 1), (π / 2) / δ ^ 2 * (Δ (j + 1) - Δ j) =
        (π / 2) / δ ^ 2 * (Δ (N - 1) - Δ 0) := by
      rw [← Finset.mul_sum, htelesc]
    have h3 : Δ (N - 1) - Δ 0 ≤ 3 * δ := by
      have h1 := hΔhi (N - 1) (by omega)
      have h2 := hΔlo 0 hN
      linarith
    have h4 : (π / 2) / δ ^ 2 * (Δ (N - 1) - Δ 0) ≤ (3 * π / 2) / δ := by
      have h1 : (π / 2) / δ ^ 2 * (Δ (N - 1) - Δ 0) ≤ (π / 2) / δ ^ 2 * (3 * δ) := by
        apply mul_le_mul_of_nonneg_left h3 (by positivity)
      have h2 : (π / 2) / δ ^ 2 * (3 * δ) = (3 * π / 2) / δ := by
        field_simp
      linarith
    linarith
  have hN1 : ‖c (N - 1)‖ ≤ 1 / (2 * δ) := hcbd (N - 1) (by omega)
  have h0b : ‖c 0‖ ≤ 1 / (2 * δ) := hcbd 0 hN
  have hzN : ‖z N‖ = 1 := hzn N
  have hz0 : ‖z 0‖ = 1 := hzn 0
  rw [hsum_eq]
  have htri : ‖c (N - 1) * z N - c 0 * z 0 -
      ∑ j ∈ Finset.range (N - 1), (c (j + 1) - c j) * z (j + 1)‖ ≤
      ‖c (N - 1)‖ + ‖c 0‖ + ∑ j ∈ Finset.range (N - 1), ‖(c (j + 1) - c j) * z (j + 1)‖ := by
    have ha : ‖c (N - 1) * z N - c 0 * z 0 -
        ∑ j ∈ Finset.range (N - 1), (c (j + 1) - c j) * z (j + 1)‖ ≤
        ‖c (N - 1) * z N - c 0 * z 0‖ +
          ‖∑ j ∈ Finset.range (N - 1), (c (j + 1) - c j) * z (j + 1)‖ := norm_sub_le _ _
    have hb : ‖c (N - 1) * z N - c 0 * z 0‖ ≤ ‖c (N - 1)‖ + ‖c 0‖ := by
      have := norm_sub_le (c (N - 1) * z N) (c 0 * z 0)
      rwa [norm_mul, norm_mul, hzN, hz0, mul_one, mul_one] at this
    have hc : ‖∑ j ∈ Finset.range (N - 1), (c (j + 1) - c j) * z (j + 1)‖ ≤
        ∑ j ∈ Finset.range (N - 1), ‖(c (j + 1) - c j) * z (j + 1)‖ := norm_sum_le _ _
    linarith
  have hfin : ‖c (N - 1)‖ + ‖c 0‖ +
      ∑ j ∈ Finset.range (N - 1), ‖(c (j + 1) - c j) * z (j + 1)‖ ≤ 8 / δ := by
    have h1 : 1 / (2 * δ) + 1 / (2 * δ) = 1 / δ := by field_simp; norm_num
    have h2 : 3 * π / 2 / δ ≤ 6 / δ := by
      apply div_le_div_of_nonneg_right _ hδ.le
      nlinarith [pi_lt_four]
    have hB : ∑ j ∈ Finset.range (N - 1), ‖(c (j + 1) - c j) * z (j + 1)‖ ≤ 6 / δ :=
      htail.trans h2
    have hC : 1 / δ + 6 / δ ≤ 8 / δ := by
      have h7 : (7 : ℝ) / δ ≤ 8 / δ := div_le_div_of_nonneg_right (by norm_num) hδ.le
      have he : 1 / δ + 6 / δ = (7 : ℝ) / δ := by field_simp; norm_num
      rw [he]
      exact h7
    linarith
  linarith

/-- Abel: a monotone nonnegative weight against a sequence whose partial sums are
bounded by `B` costs twice the last weight times `B`. -/
private theorem norm_sum_mono_weight_le {f : ℕ → ℂ} {w : ℕ → ℝ} {B : ℝ} {N : ℕ}
    (hw0 : ∀ j, 0 ≤ w j) (hmono : ∀ j, j < N → w j ≤ w (j + 1))
    (hB : ∀ k, k ≤ N → ‖∑ j ∈ Finset.range k, f j‖ ≤ B) :
    ‖∑ j ∈ Finset.range N, (w j : ℂ) * f j‖ ≤ 2 * w (N - 1) * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    have h1 := hw0 0
    nlinarith
  set A : ℕ → ℂ := fun k => ∑ j ∈ Finset.range k, f j with hA
  have hid : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), (w j : ℂ) * f j =
      (w n : ℂ) * A (n + 1) +
        ∑ j ∈ Finset.range n, ((w j : ℂ) - (w (j + 1) : ℂ)) * A (j + 1) := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, add_zero, hA]
      ring
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hf : f (m + 1) = A (m + 2) - A (m + 1) := by
        simp only [hA, Finset.sum_range_succ]
        ring
      rw [hf]
      ring
  have hid2 := hid (N - 1)
  rw [Nat.sub_add_cancel hN] at hid2
  rw [hid2]
  have h1 : ‖(w (N - 1) : ℂ) * A N‖ ≤ w (N - 1) * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 (N - 1))]
    exact mul_le_mul_of_nonneg_left (hB N le_rfl) (hw0 (N - 1))
  have h2 : ‖∑ j ∈ Finset.range (N - 1), ((w j : ℂ) - (w (j + 1) : ℂ)) * A (j + 1)‖ ≤
      (w (N - 1) - w 0) * B := by
    have hterm : ∀ j ∈ Finset.range (N - 1),
        ‖((w j : ℂ) - (w (j + 1) : ℂ)) * A (j + 1)‖ ≤ (w (j + 1) - w j) * B := by
      intro j hj
      have hjN : j < N := by
        have := Finset.mem_range.mp hj
        omega
      have hle := hmono j hjN
      have he : ((w j : ℂ) - (w (j + 1) : ℂ)) = ((w j - w (j + 1) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith : w j - w (j + 1) ≤ 0), neg_sub]
      exact mul_le_mul_of_nonneg_left (hB (j + 1) (by omega)) (by linarith)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
    rw [← Finset.sum_mul, Finset.sum_range_sub w (N - 1)]
  have h3 : (w (N - 1) - w 0) ≤ w (N - 1) := by
    have := hw0 0
    linarith
  have h4 : 0 ≤ w (N - 1) := hw0 _
  calc ‖(w (N - 1) : ℂ) * A N +
        ∑ j ∈ Finset.range (N - 1), ((w j : ℂ) - (w (j + 1) : ℂ)) * A (j + 1)‖
      ≤ ‖(w (N - 1) : ℂ) * A N‖ +
        ‖∑ j ∈ Finset.range (N - 1), ((w j : ℂ) - (w (j + 1) : ℂ)) * A (j + 1)‖ :=
        norm_add_le _ _
    _ ≤ w (N - 1) * B + (w (N - 1) - w 0) * B := add_le_add h1 h2
    _ ≤ 2 * w (N - 1) * B := by nlinarith

private lemma sqrt_lt_self' {u : ℝ} (h1 : 1 < u) : Real.sqrt u < u := by
  have hpos : 0 < Real.sqrt u := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (by linarith)
  nlinarith

private lemma hasDerivAt_f2antideriv {z0 u t : ℝ} (hz0 : 1 < z0) (hz0u : z0 ^ 2 ≤ u)
    (ht : t ∈ Set.uIcc z0 (Real.sqrt u)) :
    HasDerivAt (fun s => Real.log (Real.log s / (Real.log u - Real.log s)) / Real.log u)
      (1 / (t * Real.log t * Real.log (u / t))) t := by
  have hz0pos : 0 < z0 := by linarith
  have htsqrt : z0 ≤ Real.sqrt u := by
    calc z0 = Real.sqrt (z0 ^ 2) := (Real.sqrt_sq hz0pos.le).symm
      _ ≤ Real.sqrt u := Real.sqrt_le_sqrt hz0u
  have hu1 : 1 < u := by nlinarith
  have htI : z0 ≤ t ∧ t ≤ Real.sqrt u := by
    rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · exact ⟨htsqrt.trans h1, h2.trans htsqrt⟩
  obtain ⟨ht1, ht2⟩ := htI
  have htpos : 0 < t := by linarith
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
  have hloglt : Real.log t < Real.log u := by
    apply Real.log_lt_log htpos
    exact lt_of_le_of_lt ht2 (sqrt_lt_self' hu1)
  have hdiff : 0 < Real.log u - Real.log t := by linarith
  have hldiv : Real.log (u / t) = Real.log u - Real.log t :=
    Real.log_div (by linarith) (ne_of_gt htpos)
  have h1 : HasDerivAt (fun s => Real.log s) (1 / t) t := by
    simpa only [one_div] using Real.hasDerivAt_log (ne_of_gt htpos)
  have h2 : HasDerivAt (fun s => Real.log u - Real.log s) (-(1 / t)) t := by
    have h := (hasDerivAt_const (x := t) (c := Real.log u)).sub h1
    convert h using 1
    ring
  have h3 : HasDerivAt (fun s => Real.log s / (Real.log u - Real.log s))
      ((1 / t * (Real.log u - Real.log t) - Real.log t * (-(1 / t))) /
        (Real.log u - Real.log t) ^ 2) t :=
    h1.div h2 (ne_of_gt hdiff)
  have h4 : HasDerivAt (fun s => Real.log (Real.log s / (Real.log u - Real.log s)))
      (((1 / t * (Real.log u - Real.log t) - Real.log t * (-(1 / t))) /
        (Real.log u - Real.log t) ^ 2) / (Real.log t / (Real.log u - Real.log t))) t :=
    h3.log (by positivity)
  have h5 := h4.const_mul ((Real.log u)⁻¹)
  have hfun : (fun s => Real.log (Real.log s / (Real.log u - Real.log s)) / Real.log u)
      = fun y => (Real.log u)⁻¹ * Real.log (Real.log y / (Real.log u - Real.log y)) := by
    funext s
    ring
  rw [hfun]
  convert h5 using 1
  rw [hldiv]
  have hLu : Real.log u ≠ 0 := ne_of_gt (Real.log_pos hu1)
  field_simp
  ring

private theorem f2_integral_closed {z0 u : ℝ} (hz0 : 1 < z0) (hz0u : z0 ^ 2 ≤ u) :
    ∫ t in z0..Real.sqrt u, 1 / (t * Real.log t * Real.log (u / t))
      = Real.log ((Real.log u - Real.log z0) / Real.log z0) / Real.log u := by
  have hz0pos : 0 < z0 := by linarith
  have hu1 : 1 < u := by nlinarith
  have htsqrt : z0 ≤ Real.sqrt u := by
    calc z0 = Real.sqrt (z0 ^ 2) := (Real.sqrt_sq hz0pos.le).symm
      _ ≤ Real.sqrt u := Real.sqrt_le_sqrt hz0u
  have hint : IntervalIntegrable (fun t => 1 / (t * Real.log t * Real.log (u / t)))
      volume z0 (Real.sqrt u) := by
    have hlogc : ContinuousOn (fun t : ℝ => Real.log t) (Set.uIcc z0 (Real.sqrt u)) :=
      Real.continuousOn_log.mono (by
        intro t ht
        rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ne_of_gt (by linarith [htsqrt, hz0pos])
        · exact ne_of_gt (by linarith [htsqrt, hz0pos]))
    have hcont : ContinuousOn (fun t => 1 / (t * Real.log t * (Real.log u - Real.log t)))
        (Set.uIcc z0 (Real.sqrt u)) := by
      apply ContinuousOn.div continuousOn_const ?_ ?_
      · exact (continuousOn_id.mul hlogc).mul (continuousOn_const.sub hlogc)
      · intro t ht
        have htI : z0 ≤ t ∧ t ≤ Real.sqrt u := by
          rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1, h2⟩
          · exact ⟨htsqrt.trans h1, h2.trans htsqrt⟩
        have htpos : 0 < t := by linarith [htI.1]
        have hloglt : Real.log t < Real.log u :=
          Real.log_lt_log htpos (lt_of_le_of_lt htI.2 (sqrt_lt_self' hu1))
        have hlogt : 0 < Real.log t := Real.log_pos (by linarith [htI.1])
        have h3 : 0 < Real.log u - Real.log t := by linarith
        apply ne_of_gt
        have : 0 < t * Real.log t * (Real.log u - Real.log t) := by positivity
        exact this
    refine (hcont.congr ?_).intervalIntegrable
    intro t ht
    simp only
    rw [Real.log_div (ne_of_gt (by linarith [htsqrt, hz0pos])) (by
      have htI : z0 ≤ t ∧ t ≤ Real.sqrt u := by
        rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1, h2⟩
        · exact ⟨htsqrt.trans h1, h2.trans htsqrt⟩
      have : 0 < t := by linarith [htI.1]
      linarith)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_f2antideriv hz0 hz0u ht) hint]
  have hlogsqrt : Real.log (Real.sqrt u) = Real.log u / 2 := Real.log_sqrt (by linarith)
  have hLu : Real.log u ≠ 0 := ne_of_gt (Real.log_pos hu1)
  have ha : Real.log z0 ≠ 0 := ne_of_gt (Real.log_pos hz0)
  have htop : Real.log (Real.log (Real.sqrt u) / (Real.log u - Real.log (Real.sqrt u))) = 0 := by
    rw [hlogsqrt, show Real.log u - Real.log u / 2 = Real.log u / 2 by ring,
      div_self (by positivity)]
    simp
  have hA : Real.log (Real.log (Real.sqrt u) / (Real.log u - Real.log (Real.sqrt u))) /
      Real.log u = 0 := by rw [htop, zero_div]
  have hpos' : 0 < Real.log u - Real.log z0 := by
    have h3 : 0 < Real.log z0 := Real.log_pos hz0
    have hsq : Real.log (z0 ^ 2) ≤ Real.log u := Real.log_le_log (by positivity) hz0u
    rw [Real.log_pow] at hsq
    norm_num at hsq
    linarith
  have hG : Real.log (Real.log z0 / (Real.log u - Real.log z0)) / Real.log u =
      -(Real.log ((Real.log u - Real.log z0) / Real.log z0) / Real.log u) := by
    have hinv : Real.log z0 / (Real.log u - Real.log z0) =
        ((Real.log u - Real.log z0) / Real.log z0)⁻¹ := by
      field_simp
    rw [hinv, Real.log_inv]
    ring
  rw [hA, zero_sub, hG]
  ring

/-- The weight `f2` of P0088 page 15 in closed form. -/
private theorem f2Weight_eq {z0 u : ℝ} (hz0 : 1 < z0) (hz0u : z0 ^ 2 ≤ u) :
    f2Weight z0 u =
      (1 + Real.log ((Real.log u - Real.log z0) / Real.log z0)) / Real.log u := by
  have hu1 : 1 < u := by nlinarith
  have hLu : Real.log u ≠ 0 := ne_of_gt (Real.log_pos hu1)
  unfold f2Weight
  rw [f2_integral_closed hz0 hz0u]
  field_simp

/-- `(1 + log r)/(1 + r)` is increasing on `[1, 3/2]`. -/
private lemma mono_ratio_log :
    MonotoneOn (fun r : ℝ => (1 + Real.log r) / (1 + r)) (Set.Icc 1 (3 / 2)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · -- continuity
    have hlogc : ContinuousOn (fun r : ℝ => Real.log r) (Set.Icc (1:ℝ) (3/2)) :=
      Real.continuousOn_log.mono (by
        intro x hx
        exact ne_of_gt (by linarith [hx.1]))
    exact (continuousOn_const.add hlogc).div (by fun_prop) (by
      intro x hx
      linarith [hx.1])
  · -- differentiability on the interior
    intro x hx
    rw [interior_Icc] at hx
    obtain ⟨h1, h2⟩ := hx
    have hxpos : 0 < x := by linarith
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.div
    · exact (differentiableAt_const _).add (Real.differentiableAt_log (ne_of_gt hxpos))
    · exact differentiableAt_id.const_add 1
    · linarith
  · -- nonnegative derivative
    intro x hx
    rw [interior_Icc] at hx
    obtain ⟨h1, h2⟩ := hx
    have hxpos : 0 < x := by linarith
    have hdif2 : DifferentiableAt ℝ (fun r : ℝ => (1 + Real.log r)) x := by fun_prop
    have hdif3 : DifferentiableAt ℝ (fun r : ℝ => (1 + r)) x := by fun_prop
    have hden : (1 + x) ≠ 0 := by linarith
    have hderiv : deriv (fun r : ℝ => (1 + Real.log r) / (1 + r)) x
        = ((1 / x) * (1 + x) - (1 + Real.log x)) / (1 + x) ^ 2 := by
      change deriv ((fun r : ℝ => 1 + Real.log r) / (fun r : ℝ => 1 + r)) x = _
      rw [deriv_div hdif2 hdif3 hden]
      simp only [one_div]
      norm_num
    rw [hderiv]
    have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hxpos
    have hxle : x ≤ 3 / 2 := by linarith
    have hxge : 1 ≤ x := by linarith
    have hinv : 1 / x ≥ 2 / 3 := by
      rw [ge_iff_le, le_div_iff₀ hxpos]
      nlinarith
    have hkey : 0 ≤ (1 / x) * (1 + x) - (1 + Real.log x) := by nlinarith
    exact div_nonneg hkey (by positivity)

/-- The weight of `T2` is nondecreasing in the argument on the block window. -/
private theorem f2Weight_mono {z0 u v : ℝ} (hz0 : 1 < z0) (hu : z0 ^ 2 ≤ u) (huv : u ≤ v)
    (hv : Real.log v ≤ 5 / 2 * Real.log z0) : f2Weight z0 u ≤ f2Weight z0 v := by
  have hz0pos : 0 < z0 := by linarith
  have ha : 0 < Real.log z0 := Real.log_pos hz0
  have hu1 : 1 < u := by nlinarith
  have hv1 : 1 < v := by linarith
  have hz0v : z0 ^ 2 ≤ v := le_trans hu huv
  have hL1 : 2 * Real.log z0 ≤ Real.log u := by
    have hsq : Real.log (z0 ^ 2) ≤ Real.log u := Real.log_le_log (by positivity) hu
    rw [Real.log_pow] at hsq
    norm_num at hsq
    linarith
  have hL12 : Real.log u ≤ Real.log v := Real.log_le_log (by linarith) huv
  rw [f2Weight_eq hz0 hu, f2Weight_eq hz0 hz0v]
  have e1 : (1 + Real.log ((Real.log u - Real.log z0) / Real.log z0)) / Real.log u =
      (1 / Real.log z0) * ((1 + Real.log ((Real.log u - Real.log z0) / Real.log z0)) /
        (1 + ((Real.log u - Real.log z0) / Real.log z0))) := by
    have h1 : 1 + (Real.log u - Real.log z0) / Real.log z0 = Real.log u / Real.log z0 := by
      field_simp
      ring
    rw [h1]
    field_simp
  have e2 : (1 + Real.log ((Real.log v - Real.log z0) / Real.log z0)) / Real.log v =
      (1 / Real.log z0) * ((1 + Real.log ((Real.log v - Real.log z0) / Real.log z0)) /
        (1 + ((Real.log v - Real.log z0) / Real.log z0))) := by
    have h1 : 1 + (Real.log v - Real.log z0) / Real.log z0 = Real.log v / Real.log z0 := by
      field_simp
      ring
    rw [h1]
    field_simp
  rw [e1, e2]
  have hr1 : (1:ℝ) ≤ (Real.log u - Real.log z0) / Real.log z0 := by
    rw [le_div_iff₀ ha]
    linarith
  have hr2 : (Real.log v - Real.log z0) / Real.log z0 ≤ 3 / 2 := by
    rw [div_le_iff₀ ha]
    linarith
  have hrr : (Real.log u - Real.log z0) / Real.log z0 ≤ (Real.log v - Real.log z0) / Real.log z0 := by
    rw [div_le_div_iff_of_pos_right ha]
    linarith
  have hmem1 : (Real.log u - Real.log z0) / Real.log z0 ∈ Set.Icc (1:ℝ) (3/2) := ⟨hr1, hrr.trans hr2⟩
  have hmem2 : (Real.log v - Real.log z0) / Real.log z0 ∈ Set.Icc (1:ℝ) (3/2) :=
    ⟨hr1.trans hrr, hr2⟩
  have hmain := mono_ratio_log hmem1 hmem2 hrr
  have hpos : (0:ℝ) < 1 / Real.log z0 := by positivity
  exact mul_le_mul_of_nonneg_left hmain hpos.le

/-! ## T2_bound -/

/-- PROVED helper. P0088 page 6 display 22 for j = 2, the trivial bound. The weight f2 of
page 15 is bounded on the window of m between Y^(1/2)/2 and Y^(1/2), since its
integral term is at most log(log u^(1/2) / log z0) / log u, and the window holds at
most Y^(1/2) + 1 integers. -/
private theorem t2_trivial :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 → ∃ C X0 : ℝ, 0 < C ∧
      ∀ X : ℝ, X0 ≤ X → ∀ β : ℝ,
        ‖T2 (windowY X ε) (Real.log X ^ B) β‖ ≤ C * Real.sqrt (windowY X ε) := by
  intro B hB ε hε hε'
  set M := max (Real.exp (1 / B)) (max ((55 * B) ^ 2) 100) with hMdef
  have hM100 : 100 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM4 : 4 ≤ M := by linarith
  refine ⟨4, Real.exp M, by norm_num, ?_⟩
  intro X hX β
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  set L := Real.log X with hL
  have hLM : M ≤ L := by rw [← Real.log_exp M]; exact Real.log_le_log (Real.exp_pos _) hX
  have hL4 : 4 ≤ L := le_trans hM4 hLM
  have hLB : (55 * B) ^ 2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLM
  have hLe : Real.exp (1 / B) ≤ L := le_trans (le_max_left _ _) hLM
  have hLpos : 0 < L := by linarith
  set ℓ := Real.log L with hℓ
  have hℓB : 1 / B ≤ ℓ := by
    rw [← Real.log_exp (1 / B)]; exact Real.log_le_log (Real.exp_pos _) hLe
  have hBℓ : 1 ≤ B * ℓ := by
    rw [div_le_iff₀ hB] at hℓB; linarith
  have hℓpos : 0 < ℓ := by
    by_contra h; push Not at h; nlinarith
  have hsqL : 55 * B ≤ Real.sqrt L := by
    have := Real.sqrt_le_sqrt hLB
    rwa [Real.sqrt_sq (by positivity)] at this
  have hℓsq : ℓ ≤ 2 * Real.sqrt L := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hLpos)
    rw [Real.log_sqrt hLpos.le] at h1; linarith
  have hsqsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
  have hkey : 2 * B * ℓ ≤ 7 * L / 96 := by
    have h1 := mul_le_mul_of_nonneg_left hℓsq (by positivity : (0:ℝ) ≤ 2 * B)
    have h2 := mul_le_mul_of_nonneg_right hsqL (Real.sqrt_nonneg L)
    nlinarith
  set e := 7 / 12 + ε / 2 with he
  have he7 : 7 / 12 ≤ e := by linarith
  have hYdef : windowY X ε = X ^ e := rfl
  set Y := windowY X ε with hY
  have hYpos : 0 < Y := by rw [hYdef]; exact Real.rpow_pos_of_pos hXpos _
  have hlogY : Real.log Y = e * L := by rw [hYdef]; exact Real.log_rpow hXpos e
  set P := L ^ B with hP
  have hPpos : 0 < P := Real.rpow_pos_of_pos hLpos _
  have hlogP : Real.log P = B * ℓ := Real.log_rpow hLpos B
  set z0 := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) with hz0
  have hz0pos : 0 < z0 := by positivity
  have hlz : Real.log z0 = e * L / 4 - 2 * (B * ℓ) := by
    rw [hz0, Real.log_mul (by positivity) (by positivity), Real.log_rpow hYpos,
      Real.log_zpow, hlogY, hlogP]
    push_cast; ring
  have hlz8 : e * L / 8 ≤ Real.log z0 := by
    rw [hlz]; nlinarith [mul_le_mul_of_nonneg_right he7 hLpos.le]
  have hlz96 : 7 * L / 96 ≤ Real.log z0 := by
    nlinarith [mul_le_mul_of_nonneg_right he7 hLpos.le]
  have hlzpos : 0 < Real.log z0 := by linarith
  have hz1 : 1 < z0 := (Real.log_pos_iff hz0pos.le).mp hlzpos
  have hu : L ^ (-1 : ℝ) = L⁻¹ := Real.rpow_neg_one L
  have hsY : Real.log (Real.sqrt Y) = e * L / 2 := by
    rw [Real.log_sqrt hYpos.le, hlogY]
  have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have hL100 : 100 ≤ L := hM100.trans hLM
  have per : ∀ m ∈ squareWindow Y, |f2Weight z0 (m : ℝ)| ≤ 2 := by
    intro v hv
    obtain ⟨_, hm2lo, hm2hi⟩ := Finset.mem_filter.mp hv
    set m : ℝ := (v : ℝ) with hm
    have hsYpos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hYpos
    have hmpos : 0 < m := by linarith
    have hlmlo : e * L / 2 - Real.log 2 ≤ Real.log m := by
      have := Real.log_le_log (by positivity) hm2lo
      rwa [Real.log_div hsYpos.ne' (by norm_num), hsY] at this
    have hlmhi : Real.log m < e * L / 2 := by
      have := Real.log_lt_log hmpos hm2hi
      rwa [hsY] at this
    have hlm8 : 7 * L / 24 - 1 ≤ Real.log m := by
      nlinarith [mul_le_mul_of_nonneg_right he7 hLpos.le]
    have hlm1 : 1 ≤ Real.log m := by linarith
    have hlmpos : 0 < Real.log m := by linarith
    have hsm : Real.log (Real.sqrt m) = Real.log m / 2 := Real.log_sqrt hmpos.le
    have hsmpos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmpos
    have hzle : z0 ≤ Real.sqrt m := by
      rw [← Real.log_le_log_iff hz0pos hsmpos, hsm, hlz]; linarith
    obtain ⟨hJ0, hJ1⟩ := f2_integral_bound (u := m) hz1 hzle
    have hlz1 : 1 ≤ Real.log z0 := by linarith
    have hsmLog : 0 < Real.log (Real.sqrt m) := by rw [hsm]; positivity
    have hratio : Real.log (Real.sqrt m / z0) ≤ Real.log (Real.sqrt m) := by
      rw [Real.log_div hsmpos.ne' hz0pos.ne']
      linarith
    have hJ2 : (∫ t in z0..Real.sqrt m, 1 / (t * Real.log t * Real.log (m / t))) ≤
        1 / Real.log z0 := by
      refine hJ1.trans ?_
      have hid : (1 / (Real.log z0 * Real.log (Real.sqrt m))) *
          Real.log (Real.sqrt m / z0) =
          Real.log (Real.sqrt m / z0) / (Real.log z0 * Real.log (Real.sqrt m)) := by ring
      rw [hid, div_le_div_iff₀ (mul_pos hlzpos hsmLog) hlzpos]
      nlinarith only [mul_le_mul_of_nonneg_right hratio hlzpos.le]
    have hmInv : 1 / Real.log m ≤ 1 := by
      simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hlm1
    have hzInv : 1 / Real.log z0 ≤ 1 := by
      simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hlz1
    change |1 / Real.log m + ∫ t in z0..Real.sqrt m,
      1 / (t * Real.log t * Real.log (m / t))| ≤ 2
    rw [abs_of_nonneg (add_nonneg (by positivity) hJ0)]
    linarith only [hmInv, hzInv, hJ2]
  have hcard : ((squareWindow Y).card : ℝ) ≤ Real.sqrt Y + 1 := by
    have h : (squareWindow Y).card ≤ ⌊Real.sqrt Y⌋₊ + 1 := by
      unfold squareWindow
      exact (Finset.card_filter_le _ _).trans (by simp)
    have h2 : ((⌊Real.sqrt Y⌋₊ : ℕ) : ℝ) ≤ Real.sqrt Y := Nat.floor_le (Real.sqrt_nonneg _)
    have h3 : ((squareWindow Y).card : ℝ) ≤ ((⌊Real.sqrt Y⌋₊ : ℕ) : ℝ) + 1 := by exact_mod_cast h
    linarith
  have hY1 : 1 ≤ Y := Real.one_le_rpow (by linarith [Real.add_one_le_exp M] : 1 ≤ X) (by linarith : 0 ≤ e)
  have hR1 : 1 ≤ Real.sqrt Y := Real.one_le_sqrt.mpr hY1
  change ‖T2 Y P β‖ ≤ 4 * Real.sqrt Y
  refine (trig_norm_le (squareWindow Y) _ (fun m => ((m ^ 2 : ℕ) : ℤ)) _).trans ?_
  calc
    _ ≤ ∑ _m ∈ squareWindow Y, (2 : ℝ) := Finset.sum_le_sum fun m hm => by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using per m hm
    _ = 2 * ((squareWindow Y).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 4 * Real.sqrt Y := by linarith

set_option maxHeartbeats 4000000 in
/-- PROVED helper. P0088 page 6 display 22 for j = 2, the decay bound for 0 < |beta| at
most Y^(-1/2)/4: the Kuzmin Landau bound for the phase m^2 beta, whose
derivative 2 m beta is monotone with absolute value between Y^(1/2) |beta| and
1/2, and partial summation for the weight f2. -/
private theorem t2_decay :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 → ∃ C X0 : ℝ, 0 < C ∧
      ∀ X : ℝ, X0 ≤ X → ∀ β : ℝ, 0 < |β| →
        |β| ≤ 1 / (4 * Real.sqrt (windowY X ε)) →
        ‖T2 (windowY X ε) (Real.log X ^ B) β‖ ≤
          C / (Real.sqrt (windowY X ε) * |β|) := by
  intro B hB ε hε hε'
  refine ⟨32, Real.exp (max ((400 * (B + 1)) ^ 2) (Real.exp (Real.log 2 / B))),
    by norm_num, ?_⟩
  intro X hX β hβ hβd
  set L := Real.log X with hLdef
  have hX1 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hM1 : (400 * (B + 1)) ^ 2 ≤ L := by
    have h1 : Real.log (Real.exp (max ((400 * (B + 1)) ^ 2) (Real.exp (Real.log 2 / B)))) ≤
        Real.log X := Real.log_le_log (Real.exp_pos _) hX
    rw [Real.log_exp, ← hLdef] at h1
    exact le_trans (le_max_left _ _) h1
  have hM2 : Real.exp (Real.log 2 / B) ≤ L := by
    have h1 : Real.log (Real.exp (max ((400 * (B + 1)) ^ 2) (Real.exp (Real.log 2 / B)))) ≤
        Real.log X := Real.log_le_log (Real.exp_pos _) hX
    rw [Real.log_exp, ← hLdef] at h1
    exact le_trans (le_max_right _ _) h1
  have hB1 : (0:ℝ) < B + 1 := by linarith
  have hL1 : 1 ≤ L := by nlinarith
  have hL400 : 400 * (B + 1) ≤ Real.sqrt L := by
    rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ 400 * (B + 1))]
    exact Real.sqrt_le_sqrt hM1
  have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
  set ℓ := Real.log L with hℓdef
  have hℓ0 : 0 ≤ ℓ := by
    rw [hℓdef]
    exact Real.log_nonneg hL1
  have hℓ2 : ℓ ≤ 2 * Real.sqrt L := by
    have h1 := Real.log_le_sub_one_of_pos hsqL
    rw [Real.log_sqrt (by linarith)] at h1
    rw [hℓdef]
    linarith
  have hBℓ : Real.log 2 ≤ B * ℓ := by
    have h := Real.log_le_log (Real.exp_pos _) hM2
    rw [Real.log_exp, div_le_iff₀ hB, ← hℓdef] at h
    simpa only [mul_comm] using h
  set ex := 7 / 12 + ε / 2 with hexdef
  have hex7 : 7 / 12 ≤ ex := by rw [hexdef]; linarith
  have hexpos : 0 < ex := by rw [hexdef]; linarith
  set Y := X ^ ex with hYdef
  have hYdef' : windowY X ε = Y := rfl
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hX1 ex
  have hlogY : Real.log Y = ex * L := by
    rw [hYdef, Real.log_rpow hX1, ← hLdef]
  have hsqY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hYpos
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have hY2 : 2 ≤ Real.sqrt Y := by
    rw [← Real.log_le_log_iff (by norm_num : (0:ℝ) < 2) hsqY, Real.log_sqrt hYpos.le, hlogY]
    nlinarith [hM1, hex7, hlog2le]
  set P := L ^ B with hPdef
  have hPpos : 0 < P := Real.rpow_pos_of_pos (by linarith) B
  have hlogP : Real.log P = B * ℓ := by
    rw [hPdef, Real.log_rpow (by linarith), ← hℓdef]
  have hP2 : 2 ≤ P := by
    rw [← Real.log_le_log_iff (by norm_num : (0:ℝ) < 2) hPpos, hlogP]
    linarith
  set z0 := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) with hz0def
  have hz0pos : 0 < z0 := by
    rw [hz0def]
    exact mul_pos (Real.rpow_pos_of_pos hYpos _) (zpow_pos hPpos _)
  have hlogz0 : Real.log z0 = ex * L / 4 - 2 * (B * ℓ) := by
    rw [hz0def, Real.log_mul (Real.rpow_pos_of_pos hYpos _).ne' (zpow_pos hPpos _).ne',
      Real.log_rpow hYpos, Real.log_zpow, hlogY, hlogP]
    push_cast
    ring
  have hz0diff : 2 * (B * ℓ) ≤ ex * L / 40 := by
    have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
    have h4 : 160 * B ≤ ex * Real.sqrt L := by nlinarith [hL400, hex7, hB.le]
    have h5 : (160 * B) * Real.sqrt L ≤ ex * L := by
      have h6 : (160 * B) * Real.sqrt L ≤ ex * (Real.sqrt L * Real.sqrt L) := by
        calc (160 * B) * Real.sqrt L ≤ (ex * Real.sqrt L) * Real.sqrt L :=
              mul_le_mul_of_nonneg_right h4 hsqL.le
          _ = ex * (Real.sqrt L * Real.sqrt L) := by ring
      nlinarith [h6, hsq]
    have h6 : 2 * (B * ℓ) ≤ 4 * B * Real.sqrt L := by nlinarith [hℓ2, hB.le]
    have h7 : 4 * B * Real.sqrt L ≤ ex * L / 40 := by nlinarith [h5]
    linarith
  have hlogz0_ge : 1 ≤ Real.log z0 := by
    rw [hlogz0]
    nlinarith [hz0diff, hM1, hex7]
  have hz0gt1 : 1 < z0 := (Real.log_pos_iff hz0pos.le).mp (by linarith)
  have hlogz0pos : 0 < Real.log z0 := Real.log_pos hz0gt1
  -- the window of integers
  set L0 := ⌈Real.sqrt Y / 2⌉₊ with hL0def
  set U0 := ⌈Real.sqrt Y⌉₊ with hU0def
  set N := U0 - L0 with hNdef
  have hL0le : Real.sqrt Y / 2 ≤ (L0 : ℝ) := Nat.le_ceil _
  have hU0le : Real.sqrt Y ≤ (U0 : ℝ) := Nat.le_ceil _
  have hU0ub : (U0 : ℝ) < Real.sqrt Y + 1 := Nat.ceil_lt_add_one (by positivity)
  have hL0U0 : L0 ≤ U0 := Nat.ceil_mono (by linarith)
  have hNL0 : L0 + N = U0 := by
    rw [hNdef]
    exact Nat.add_sub_cancel' hL0U0
  have hNpos : 1 ≤ N := by
    have hlt : L0 < U0 := by
      by_contra hcon
      have hle : U0 ≤ L0 := Nat.le_of_not_lt hcon
      have heq : L0 = U0 := le_antisymm hL0U0 hle
      have h1 : (L0 : ℝ) < Real.sqrt Y / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : Real.sqrt Y ≤ (L0 : ℝ) := by rw [heq]; exact hU0le
      linarith
    omega
  have hL0ge1 : (1:ℝ) ≤ (L0 : ℝ) := by linarith
  have hmU : ∀ j < N, ((L0 + j : ℕ) : ℝ) ≤ (U0 : ℝ) - 1 := by
    intro j hj
    have h1 : L0 + j ≤ U0 - 1 := by omega
    have h2 : ((L0 + j : ℕ) : ℝ) ≤ ((U0 - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : ((U0 - 1 : ℕ) : ℝ) = (U0 : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ U0)]
      norm_num
    linarith
  have hm_ge : ∀ j < N, Real.sqrt Y / 2 ≤ ((L0 + j : ℕ) : ℝ) := by
    intro j hj
    have h2 : (L0 : ℝ) ≤ ((L0 + j : ℕ) : ℝ) := by push_cast; linarith
    linarith
  have hm_cast_pos : ∀ m : ℕ, L0 ≤ m → (0:ℝ) < (m : ℝ) := by
    intro m hm
    have h3 : (L0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  set w : ℕ → ℝ := fun j => f2Weight z0 ((L0 + j : ℕ) : ℝ) with hwdef
  have hmpos : ∀ m : ℕ, L0 ≤ m → 2 * Real.log z0 ≤ Real.log (m : ℝ) := by
    intro m hm
    have h2 : Real.log (Real.sqrt Y / 2) ≤ Real.log (m : ℝ) := by
      apply Real.log_le_log (by positivity)
      have h3 : (L0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have h4 : Real.log (Real.sqrt Y / 2) = ex * L / 2 - Real.log 2 := by
      rw [Real.log_div hsqY.ne' (by norm_num), Real.log_sqrt hYpos.le, hlogY]
    have h5 : 2 * Real.log z0 = ex * L / 2 - 4 * (B * ℓ) := by
      rw [hlogz0]; ring
    have h6 : Real.log 2 ≤ 4 * (B * ℓ) := by
      have h7 : 0 ≤ B * ℓ := mul_nonneg hB.le hℓ0
      linarith
    linarith
  have hz0le : ∀ m : ℕ, L0 ≤ m → z0 ^ 2 ≤ (m : ℝ) := by
    intro m hm
    have h1 : Real.log (z0 ^ 2) = 2 * Real.log z0 := by
      rw [Real.log_pow]; norm_num
    rw [← Real.log_le_log_iff (by positivity : (0:ℝ) < z0 ^ 2) (hm_cast_pos m hm), h1]
    exact hmpos m hm
  have hlogup : ∀ m : ℕ, L0 ≤ m → (m : ℝ) ≤ (U0 : ℝ) →
      Real.log (m : ℝ) ≤ 5 / 2 * Real.log z0 := by
    intro m hm hle
    have h1 : Real.log (m : ℝ) ≤ Real.log (U0 : ℝ) := Real.log_le_log (hm_cast_pos m hm) hle
    have h2 : Real.log (U0 : ℝ) ≤ Real.log (2 * Real.sqrt Y) := by
      apply Real.log_le_log (by positivity)
      have h4 : (U0 : ℝ) < Real.sqrt Y + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have h3 : Real.log (2 * Real.sqrt Y) = Real.log 2 + ex * L / 2 := by
      rw [Real.log_mul (by norm_num) hsqY.ne', Real.log_sqrt hYpos.le, hlogY]
    have h5 : 5 * (B * ℓ) ≤ ex * L / 16 := by nlinarith [hz0diff]
    have h6 : 1 ≤ ex * L / 16 := by nlinarith [hM1, hex7]
    nlinarith [h1, h2, h3, hlog2le, h5, h6]
  have hw_nonneg : ∀ j, 0 ≤ w j := by
    intro j
    simp only [hwdef]
    have hm1 : L0 ≤ L0 + j := Nat.le_add_right L0 j
    rw [f2Weight_eq hz0gt1 (hz0le _ hm1)]
    have hlogm : 0 < Real.log ((L0 + j : ℕ) : ℝ) := by
      have h := hmpos _ hm1
      linarith
    have hnum : 0 < 1 + Real.log ((Real.log ((L0 + j : ℕ) : ℝ) - Real.log z0) / Real.log z0) := by
      have hr : 1 ≤ (Real.log ((L0 + j : ℕ) : ℝ) - Real.log z0) / Real.log z0 := by
        rw [le_div_iff₀ hlogz0pos]
        linarith [hmpos _ hm1]
      have h2 := Real.log_nonneg hr
      linarith
    exact div_nonneg hnum.le hlogm.le
  have hw_mono : ∀ j, j < N → w j ≤ w (j + 1) := by
    intro j hj
    simp only [hwdef]
    have hz0m := hz0le (L0 + j) (Nat.le_add_right L0 j)
    have hle1 : ((L0 + j : ℕ) : ℝ) ≤ ((L0 + (j + 1) : ℕ) : ℝ) := by
      have h2 : L0 + j ≤ L0 + (j + 1) := by omega
      exact_mod_cast h2
    have hle2 : ((L0 + (j + 1) : ℕ) : ℝ) ≤ (U0 : ℝ) := by
      have h2 : L0 + (j + 1) ≤ U0 := by omega
      exact_mod_cast h2
    exact f2Weight_mono hz0gt1 hz0m hle1 (hlogup _ (by omega) hle2)
  have hw_two : w (N - 1) ≤ 2 := by
    simp only [hwdef]
    have hz0m := hz0le (L0 + (N - 1)) (Nat.le_add_right L0 (N - 1))
    have hle2 : ((L0 + (N - 1) : ℕ) : ℝ) ≤ (U0 : ℝ) := by
      have h2 : L0 + (N - 1) ≤ U0 := by omega
      exact_mod_cast h2
    rw [f2Weight_eq hz0gt1 hz0m]
    have hmup := hlogup (L0 + (N - 1)) (Nat.le_add_right L0 (N - 1)) hle2
    have hlogm : 2 ≤ Real.log ((L0 + (N - 1) : ℕ) : ℝ) := by
      have h := hmpos (L0 + (N - 1)) (Nat.le_add_right L0 (N - 1))
      linarith
    have hlogm0 : 0 < Real.log ((L0 + (N - 1) : ℕ) : ℝ) := by linarith
    have hr : Real.log ((L0 + (N - 1) : ℕ) : ℝ) - Real.log z0 ≤ Real.log z0 * (3 / 2) := by
      nlinarith [hmup]
    have hlogr : Real.log ((Real.log ((L0 + (N - 1) : ℕ) : ℝ) - Real.log z0) / Real.log z0) ≤ 1 := by
      have hpos : 0 < (Real.log ((L0 + (N - 1) : ℕ) : ℝ) - Real.log z0) / Real.log z0 := by
        apply div_pos _ hlogz0pos
        linarith [hmpos (L0 + (N - 1)) (Nat.le_add_right L0 (N - 1))]
      have hr2 : (Real.log ((L0 + (N - 1) : ℕ) : ℝ) - Real.log z0) / Real.log z0 ≤ 3 / 2 := by
        rw [div_le_iff₀ hlogz0pos]
        linarith
      have h1 := Real.log_le_sub_one_of_pos hpos
      linarith
    rw [div_le_iff₀ hlogm0]
    linarith
  -- reindex the sum
  have hT2 : T2 Y P β = ∑ j ∈ Finset.range N,
      (w j : ℂ) * fourier (((L0 + j) ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ)) := by
    rw [show T2 Y P β = ∑ m ∈ squareWindow Y, ((f2Weight z0 (m : ℝ) : ℝ) : ℂ) *
        fourier (((m ^ 2 : ℕ)) : ℤ) (β : AddCircle (1 : ℝ)) from by
      unfold T2
      rw [← hz0def]]
    rw [sq_window_eq_Ico, Finset.sum_Ico_eq_sum_range]
  have hβY : |β| ≤ 1 / (4 * Real.sqrt Y) := by
    rw [hYdef'] at hβd
    exact hβd
  -- the exponential sum bound (Kusmin-Landau)
  have hθdiff : ∀ j : ℕ, (((L0 + (j + 1) : ℕ) : ℝ))^2 * |β| -
      (((L0 + j : ℕ) : ℝ))^2 * |β| = (2 * (((L0 + j : ℕ) : ℝ)) + 1) * |β| := by
    intro j
    have h2 : L0 + (j + 1) = L0 + j + 1 := by omega
    rw [h2]
    push_cast
    ring
  have hKL : ∀ k ≤ N, ‖∑ j ∈ Finset.range k,
      LeanLab.PNTPort.LargeSieve.e ((((L0 + j : ℕ) : ℝ))^2 * |β|)‖ ≤
      8 / (Real.sqrt Y * |β|) := by
    intro k hk
    refine sum_e_le_of_mono_steps (θ := fun j => (((L0 + j : ℕ) : ℝ))^2 * |β|)
      (δ := Real.sqrt Y * |β|) (by positivity) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [hθdiff j]
      have h1 : (0:ℝ) < 2 * (((L0 + j : ℕ) : ℝ)) + 1 := by positivity
      exact mul_pos h1 hβ
    · intro j hj
      rw [hθdiff j]
      have hjN : j < N := lt_of_lt_of_le hj hk
      have hmU := hmU j hjN
      have h2 : 2 * (((L0 + j : ℕ) : ℝ)) + 1 ≤ 2 * Real.sqrt Y + 1 := by
        nlinarith [hmU, hU0ub]
      have h3 : (2 * Real.sqrt Y + 1) * |β| ≤ 2 / 3 := by
        have h4 : (2 * Real.sqrt Y + 1) * |β| ≤
            (2 * Real.sqrt Y + 1) * (1 / (4 * Real.sqrt Y)) :=
          mul_le_mul_of_nonneg_left hβY (by positivity)
        have h5 : (2 * Real.sqrt Y + 1) * (1 / (4 * Real.sqrt Y)) ≤ 2 / 3 := by
          rw [mul_one_div, div_le_iff₀ (by positivity : (0:ℝ) < 4 * Real.sqrt Y)]
          nlinarith [hY2]
        linarith
      exact (mul_le_mul_of_nonneg_right h2 hβ.le).trans h3
    · intro j hj
      rw [hθdiff j]
      have hjN : j < N := lt_of_lt_of_le hj hk
      have h1 : Real.sqrt Y ≤ 2 * (((L0 + j : ℕ) : ℝ)) + 1 := by
        have h2 := hm_ge j hjN
        linarith
      exact mul_le_mul_of_nonneg_right h1 hβ.le
    · intro j hj
      rw [hθdiff j]
      have hjN : j < N := lt_of_lt_of_le hj hk
      have hmU := hmU j hjN
      have h2 : 2 * (((L0 + j : ℕ) : ℝ)) + 1 ≤ 4 * Real.sqrt Y := by
        nlinarith [hmU, hU0ub, hY2]
      calc (2 * (((L0 + j : ℕ) : ℝ)) + 1) * |β| ≤ (4 * Real.sqrt Y) * |β| :=
            mul_le_mul_of_nonneg_right h2 hβ.le
        _ = 4 * (Real.sqrt Y * |β|) := by ring
    · intro j hj
      rw [hθdiff j, hθdiff (j + 1)]
      have h1 : 2 * (((L0 + j : ℕ) : ℝ)) + 1 ≤ 2 * (((L0 + (j + 1) : ℕ) : ℝ)) + 1 := by
        have hidx : ((L0 + (j + 1) : ℕ) : ℝ) = ((L0 + j : ℕ) : ℝ) + 1 := by
          have h2 : L0 + (j + 1) = L0 + j + 1 := by omega
          rw [h2]
          push_cast
          ring
        rw [hidx]
        linarith
      exact mul_le_mul_of_nonneg_right h1 hβ.le
  -- the weights times the phases
  have hterm : ∀ j, (w j : ℂ) * fourier (((L0 + j) ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ)) =
      (w j : ℂ) * LeanLab.PNTPort.LargeSieve.e ((((L0 + j : ℕ) : ℝ))^2 * β) := by
    intro j
    rw [Task556d.fourier_nat_eq_e]
    congr 1
    push_cast
    ring
  have hnorm_eq : ‖∑ j ∈ Finset.range N, (w j : ℂ) * LeanLab.PNTPort.LargeSieve.e ((((L0 + j : ℕ) : ℝ))^2 * β)‖
      = ‖∑ j ∈ Finset.range N, (w j : ℂ) * LeanLab.PNTPort.LargeSieve.e ((((L0 + j : ℕ) : ℝ))^2 * |β|)‖ := by
    have hβne : β ≠ 0 := by
      intro h0
      rw [h0] at hβ
      simp at hβ
    rcases lt_or_gt_of_ne hβne with hneg | hpos
    · have hconj : (∑ j ∈ Finset.range N, (w j : ℂ) * LeanLab.PNTPort.LargeSieve.e ((((L0 + j : ℕ) : ℝ))^2 * β))
          = (starRingEnd ℂ) (∑ j ∈ Finset.range N,
            (w j : ℂ) * LeanLab.PNTPort.LargeSieve.e ((((L0 + j : ℕ) : ℝ))^2 * |β|)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have harg : ((((L0 + j : ℕ) : ℝ))^2 * β) = -((((L0 + j : ℕ) : ℝ))^2 * |β|) := by
          rw [abs_of_neg hneg]
          ring
        rw [harg, LeanLab.PNTPort.LargeSieve.e_neg, map_mul, Complex.conj_ofReal]
      rw [hconj, RCLike.norm_conj]
    · rw [abs_of_pos hpos]
  have hAbel := norm_sum_mono_weight_le
    (f := fun j => LeanLab.PNTPort.LargeSieve.e ((((L0 + j : ℕ) : ℝ))^2 * |β|))
    (w := w) (B := 8 / (Real.sqrt Y * |β|)) (N := N) hw_nonneg hw_mono hKL
  rw [hYdef']
  change ‖T2 Y P β‖ ≤ 32 / (Real.sqrt Y * |β|)
  calc ‖T2 Y P β‖
      = ‖∑ j ∈ Finset.range N, (w j : ℂ) * LeanLab.PNTPort.LargeSieve.e ((((L0 + j : ℕ) : ℝ))^2 * β)‖ := by
        rw [hT2, Finset.sum_congr rfl fun j hj => hterm j]
    _ = ‖∑ j ∈ Finset.range N, (w j : ℂ) * LeanLab.PNTPort.LargeSieve.e ((((L0 + j : ℕ) : ℝ))^2 * |β|)‖ := hnorm_eq
    _ ≤ 2 * w (N - 1) * (8 / (Real.sqrt Y * |β|)) := hAbel
    _ ≤ 2 * 2 * (8 / (Real.sqrt Y * |β|)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [hw_two]
    _ = 32 / (Real.sqrt Y * |β|) := by ring

/-- The exact statement of T2_bound, from T2_trivial and
T2_decay. No sorry of its own. -/
private theorem t2_bound_prop : ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 → ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
    ∀ β : ℝ, |β| ≤ 1 / (4 * Real.sqrt (windowY X ε)) →
      ‖T2 (windowY X ε) (Real.log X ^ B) β‖ ≤
        C * Real.sqrt (windowY X ε) / (1 + windowY X ε * |β|) := by
  intro B hB ε hε hε'
  obtain ⟨C1, X1, hC1, k1⟩ := t2_trivial B hB ε hε hε'
  obtain ⟨C2, X2, hC2, k2⟩ := t2_decay B hB ε hε hε'
  refine ⟨2 * C1 + 2 * C2, max (max X1 X2) 1, by positivity, fun X hX β hβ => ?_⟩
  have hXa : X1 ≤ X := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hX
  have hXb : X2 ≤ X := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hX
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hY1 := windowY_ge_one hX1 hε
  have hY : 0 < windowY X ε := by linarith
  have hs : 0 < Real.sqrt (windowY X ε) := Real.sqrt_pos.mpr hY
  refine split_bound hY hs.le hC1.le hC2.le (fun _ => k1 X hXa β) (fun hc => ?_)
  have hb : 0 < |β| := by
    by_contra h0
    have : |β| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg β)
    rw [this, mul_zero] at hc
    linarith
  refine (k2 X hXb β hb hβ).trans (le_of_eq ?_)
  have hsq : Real.sqrt (windowY X ε) * Real.sqrt (windowY X ε) = windowY X ε :=
    Real.mul_self_sqrt hY.le
  have hb' : 0 < windowY X ε * |β| := by linarith
  rw [div_eq_div_iff (by positivity) hb'.ne']
  linear_combination (-(C2 * |β|)) * hsq

/-- LEAF: P0088 page 6 display 22 for j = 2, from display 21 for f2 by partial
summation and the Kuzmin Landau bound, phase derivative 2 beta m at most 1/2. -/
private theorem t2_bound : ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 → ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
    ∀ β : ℝ, |β| ≤ 1 / (4 * Real.sqrt (windowY X ε)) →
      ‖T2 (windowY X ε) (Real.log X ^ B) β‖ ≤
        C * Real.sqrt (windowY X ε) / (1 + windowY X ε * |β|) :=
  t2_bound_prop

/-! ### Display 25, transplanted as private helpers. -/

/-! ## The five pieces of display 25, all PROVED -/

/-- Two reduced fractions a/q and a'/q' with q' a = q a' are the same pair. -/
private lemma pair_eq_of_cross (q q' a' : ℕ) (a : ℤ) (hq : 1 ≤ q)
    (hcop : IsCoprime a (q : ℤ)) (hcop' : Nat.Coprime a' q')
    (h : (q' : ℤ) * a = q * a') : q' = q ∧ a = a' := by
  have h1 : (q : ℤ) ∣ q' := by
    have : (q : ℤ) ∣ (q' : ℤ) * a := ⟨a', h⟩
    exact hcop.symm.dvd_of_dvd_mul_right this
  have hc' : IsCoprime (q' : ℤ) (a' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop'.symm
  have h2 : (q' : ℤ) ∣ q := by
    have : (q' : ℤ) ∣ (q : ℤ) * a' := ⟨a, h.symm⟩
    exact hc'.dvd_of_dvd_mul_right this
  have hqq : q' = q := by
    have := Int.dvd_antisymm (by positivity) (by positivity) h2 h1
    exact_mod_cast this
  refine ⟨hqq, ?_⟩
  subst hqq
  have hq0 : (q' : ℤ) ≠ 0 := by positivity
  exact mul_left_cancel₀ hq0 h

/-- PROVED, was LEAF: P0088 page 5, below display 15, "Since the intervals M(q, a) are disjoint,
this defines S_j* on M". MEDIUM. For alpha in the period interval with |q alpha - a|
at most (H/P)^(-1), q at most P and a coprime to q, no other arc of M contains alpha
once H exceeds 2 P^2, so S1*(alpha) is the single term mu(q)/phi(q) T1(alpha - a/q). -/
private theorem S1star_on_arc (X Y H P α : ℝ) (q : ℕ) (a : ℤ) (hP : 1 ≤ P) (hH : 2 * P ^ 2 < H)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hq1 : 1 ≤ q) (hqP : (q : ℝ) ≤ P) (hcop : IsCoprime a (q : ℤ))
    (hqa : |(q : ℝ) * α - a| ≤ (H / P)⁻¹) :
    S1star X Y H P α = ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) *
      T1 X Y (α - (a : ℝ) / q) := by
  obtain ⟨hα0, hα1⟩ := hα
  have hP0 : 0 < P := by linarith
  have hH0 : 0 < H := by nlinarith
  have hRinv : (H / P)⁻¹ = P / H := by rw [inv_div]
  rw [hRinv] at hqa
  have hPH : P / H < 1 / (2 * P) := by
    rw [div_lt_div_iff₀ hH0 (by positivity)]; nlinarith
  have hhalf : 1 / (2 * P) ≤ 1 / 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have habs := abs_le.mp hqa
  have ha0 : 0 ≤ a := by
    have : (-1 : ℝ) < a := by nlinarith
    have : (-1 : ℤ) < a := by exact_mod_cast this
    omega
  have haq : a ≤ q := by
    have : (a : ℝ) < q + 1 := by nlinarith
    have : a < (q : ℤ) + 1 := by exact_mod_cast this
    omega
  have hcast : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
    have : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha0
    exact_mod_cast this
  have hcopN : Nat.Coprime a.toNat q := by
    have := Int.isCoprime_iff_gcd_eq_one.mp hcop
    have h2 : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha0
    rw [← h2] at hcop
    exact Nat.isCoprime_iff_coprime.mp hcop
  have hqfl : q ≤ ⌊P⌋₊ := Nat.le_floor hqP
  have hatq : a.toNat ≤ q := by omega
  have hmem : (q, a.toNat) ∈ arcPairs P := by
    simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_range]
    exact ⟨⟨⟨hq1, hqfl⟩, by omega⟩, hatq, hcopN⟩
  have harc : α ∈ arc (H / P) (q, a.toNat) := by
    show |(q : ℝ) * α - ((a.toNat : ℕ) : ℝ)| ≤ (H / P)⁻¹
    rw [hcast, hRinv]; exact hqa
  unfold S1star
  rw [Finset.sum_eq_single (q, a.toNat)]
  · rw [Set.indicator_of_mem harc]
    simp only
    rw [hcast]
  · intro v hv hne
    apply Set.indicator_of_notMem
    intro hv'
    apply hne
    obtain ⟨q', a'⟩ := v
    simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_range] at hv
    obtain ⟨⟨⟨hq'1, hq'P⟩, _⟩, _, hcop'⟩ := hv
    have hv'' : |(q' : ℝ) * α - (a' : ℝ)| ≤ P / H := by
      have := hv'; simp only [arc, Set.mem_ofPred_eq] at this; rwa [hRinv] at this
    have hq'R : (q' : ℝ) ≤ P := by
      have : (q' : ℝ) ≤ (⌊P⌋₊ : ℝ) := by exact_mod_cast hq'P
      exact this.trans (Nat.floor_le hP0.le)
    have hk : |(((q' : ℤ) * a - q * a' : ℤ) : ℝ)| < 1 := by
      push_cast
      have e : (q' : ℝ) * a - q * a' = (q' : ℝ) * (a - q * α) + q * (q' * α - a') := by ring
      rw [e]
      calc |(q' : ℝ) * (a - q * α) + q * (q' * α - a')|
          ≤ |(q' : ℝ) * (a - q * α)| + |(q : ℝ) * (q' * α - a')| := abs_add_le _ _
        _ = q' * |(a : ℝ) - q * α| + q * |(q' : ℝ) * α - a'| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ q'),
              abs_of_nonneg (by positivity : (0:ℝ) ≤ q)]
        _ ≤ P * (P / H) + P * (P / H) := by
            rw [abs_sub_comm]
            gcongr
        _ < 1 := by
            have : P * (P / H) + P * (P / H) = 2 * P ^ 2 / H := by ring
            rw [this, div_lt_one hH0]; exact hH
    have hk' : (q' : ℤ) * a - q * a' = 0 := by
      have : |((q' : ℤ) * a - q * a')| < 1 := by exact_mod_cast hk
      rw [abs_lt] at this; omega
    obtain ⟨h1, h2⟩ := pair_eq_of_cross q q' a' a hq1 hcop hcop' (by linarith)
    subst h1
    rw [h2]; simp
  · intro h; exact absurd hmem h

/-- Orthogonality: for `c` a unit mod `q`, the sum over characters of
`χ⁻¹ b * χ c` is `φ(q)` when `b = c` and `0` otherwise. -/
private lemma sum_inv_mul_char (q : ℕ) [NeZero q] {c : ZMod q} (hc : IsUnit c) (b : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, χ⁻¹ b * χ c = if b = c then (Nat.totient q : ℂ) else 0 := by
  by_cases hb : IsUnit b
  · have : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ b * χ c = χ (Ring.inverse b * c) := by
      intro χ; rw [MulChar.inv_apply, map_mul]
    simp_rw [this, DirichletCharacter.sum_characters_eq, Ring.inverse_mul_eq_iff_eq_mul _ _ _ hb,
      mul_one]
    by_cases h : b = c
    · simp [h]
    · simp [h, Ne.symm h]
  · have hbc : b ≠ c := fun h => hb (h ▸ hc)
    rw [show (if b = c then (Nat.totient q : ℂ) else 0) = 0 from by simp [hbc]]
    exact Finset.sum_eq_zero fun χ _ => by rw [MulChar.map_nonunit _ hb, zero_mul]

/-- PROVED, was LEAF: P0088 page 6 display 25, first step, "similarly to (18)", the orthogonality
of the characters modulo q. MEDIUM. For a and m coprime to q,
e(am/q) = sum over chi mod q of tau(chi^(-1)) chi(a) chi(m) / phi(q), where tau is the
Gauss sum with the additive character e(x/q). -/
private theorem char_expansion (q : ℕ) [NeZero q] (a : ℤ) (m : ℕ) (ha : IsCoprime a (q : ℤ))
    (hm : Nat.Coprime m q) :
    ∑ χ : DirichletCharacter ℂ q, gaussSum χ⁻¹ (ZMod.stdAddChar (N := q)) * χ (a : ZMod q) /
        (Nat.totient q : ℂ) * χ (m : ZMod q) =
      fourier (m : ℤ) ((((a : ℝ) / q : ℝ)) : AddCircle (1 : ℝ)) := by
  set c : ZMod q := (a : ZMod q) * (m : ZMod q) with hcdef
  have hua : IsUnit (a : ZMod q) :=
    (ZMod.coe_int_isUnit_iff_isCoprime a q).mpr ha.symm
  have hum : IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr hm
  have hc : IsUnit c := hua.mul hum
  have hφ : (Nat.totient q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  have step : ∀ χ : DirichletCharacter ℂ q,
      gaussSum χ⁻¹ (ZMod.stdAddChar (N := q)) * χ (a : ZMod q) / (Nat.totient q : ℂ) *
        χ (m : ZMod q) =
      ∑ b : ZMod q, (ZMod.stdAddChar (N := q) b / (Nat.totient q : ℂ)) * (χ⁻¹ b * χ c) := by
    intro χ
    rw [gaussSum, hcdef, map_mul]
    simp only [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [Finset.sum_congr rfl fun χ _ => step χ, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_inv_mul_char q hc]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [div_mul_cancel₀ _ hφ]
  have hc' : c = ((a * (m : ℤ) : ℤ) : ZMod q) := by rw [hcdef]; push_cast; rfl
  rw [hc', ZMod.stdAddChar_coe, fourier_coe_apply]
  congr 1
  push_cast
  field_simp


/-- The sum of all complex `n`-th roots of unity is `1` for `n = 1` and `0` for `n > 1`. -/
private lemma sum_nthRootsFinset_one (n : ℕ) (hn : 0 < n) :
    ∑ x ∈ Polynomial.nthRootsFinset n (1 : ℂ), x = if n = 1 then 1 else 0 := by
  have hn0 : n ≠ 0 := hn.ne'
  have : NeZero n := ⟨hn0⟩
  set ζ := Complex.exp (2 * π * I / n) with hζdef
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0
  have : ∑ x ∈ Polynomial.nthRootsFinset n (1 : ℂ), x = ∑ i ∈ Finset.range n, ζ ^ i := by
    symm
    refine Finset.sum_nbij (fun i => ζ ^ i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i _
      rw [Polynomial.mem_nthRootsFinset hn, ← pow_mul, mul_comm, pow_mul,
        hζ.pow_eq_one, one_pow]
    · intro i hi j hj hij
      exact hζ.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
    · intro x hx
      try rw [Finset.mem_coe] at hx
      rw [Polynomial.mem_nthRootsFinset hn] at hx
      obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
      exact ⟨i, by simpa using hi, rfl⟩
  rw [this]
  by_cases h1 : n = 1
  · subst h1; simp
  · rw [show (if n = 1 then (1:ℂ) else 0) = 0 from by simp [h1]]
    exact hζ.geom_sum_eq_zero (by omega)

/-- The sum of the primitive complex `n`-th roots of unity is `μ(n)`. -/
private lemma sum_primitiveRoots_eq_moebius (n : ℕ) (hn : 0 < n) :
    ∑ x ∈ primitiveRoots n ℂ, x = ((ArithmeticFunction.moebius n : ℤ) : ℂ) := by
  have key := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun n => ∑ x ∈ primitiveRoots n ℂ, x) (g := fun n => if n = 1 then (1 : ℂ) else 0)).mp
    (by
      intro n hn
      rw [← sum_nthRootsFinset_one n hn, IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,
        Finset.sum_biUnion]
      intro i _ j _ hij
      exact IsPrimitiveRoot.disjoint hij) n hn
  rw [← key, Finset.sum_eq_single (n, 1)]
  · simp
  · rintro ⟨d, e⟩ hde hne
    have he : e ≠ 1 := by
      rintro rfl
      rw [Nat.mem_divisorsAntidiagonal] at hde
      apply hne; simp at hde; simp [hde.1]
    simp [he]
  · intro h
    exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨by simp, hn.ne'⟩) h

/-- PROVED, was LEAF: P0088 page 6 display 25, the principal character term, which gives
mu(q)/phi(q) T1 as in the definition of S1* on page 5. MEDIUM. The Gauss sum of the
principal character mod q is the Ramanujan sum c_q(1), the sum of the primitive q-th
roots of unity, which is mu(q). -/
private theorem gaussSum_one_eq_moebius (q : ℕ) [NeZero q] :
    gaussSum (1 : DirichletCharacter ℂ q) (ZMod.stdAddChar (N := q)) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [← sum_primitiveRoots_eq_moebius q hq, gaussSum]
  have h1 : ∀ b : ZMod q, (1 : DirichletCharacter ℂ q) b * ZMod.stdAddChar b =
      if IsUnit b then ZMod.stdAddChar b else 0 := by
    intro b
    split_ifs with hb
    · rw [MulChar.one_apply hb, one_mul]
    · rw [MulChar.map_nonunit _ hb, zero_mul]
  simp_rw [h1]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun b => ZMod.stdAddChar b) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b hb
    rw [Finset.mem_filter] at hb
    rw [mem_primitiveRoots hq, Complex.isPrimitiveRoot_iff _ _ hq.ne']
    refine ⟨b.val, ZMod.val_lt b, ?_, ?_⟩
    · rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hb.2
    · rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]; congr 1; ring
  · intro b _ c _ h
    exact ZMod.injective_stdAddChar h
  · intro x hx
    try rw [Finset.mem_coe] at hx
    rw [mem_primitiveRoots hq, Complex.isPrimitiveRoot_iff _ _ hq.ne'] at hx
    obtain ⟨i, _, hi, rfl⟩ := hx
    refine ⟨(i : ZMod q), ?_, ?_⟩
    · try rw [Finset.mem_coe]
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (ZMod.isUnit_iff_coprime i q).mpr hi⟩
    · show ZMod.stdAddChar (i : ZMod q) = _
      rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]; congr 1; ring


/-- Orthogonality of the additive characters `a ↦ e(a x / q)` mod `q`. -/
private lemma stdAddChar_orth (q : ℕ) [NeZero q] (x y : ZMod q) :
    ∑ a : ZMod q, ZMod.stdAddChar (a * x) * (starRingEnd ℂ) (ZMod.stdAddChar (a * y)) =
      if x = y then (q : ℂ) else 0 := by
  have h : ∀ a : ZMod q, ZMod.stdAddChar (a * x) * (starRingEnd ℂ) (ZMod.stdAddChar (a * y))
      = ZMod.stdAddChar (a * (x - y)) := by
    intro a
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]; congr 1; ring
  simp_rw [h]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  simp only [sub_eq_zero]
  split_ifs <;> simp

/-- Parseval for the discrete Fourier transform on `ZMod q`. -/
private lemma parseval_zmod (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    ∑ a : ZMod q, (∑ x, f x * ZMod.stdAddChar (a * x)) *
        (starRingEnd ℂ) (∑ y, f y * ZMod.stdAddChar (a * y))
      = (q : ℂ) * ∑ x, f x * (starRingEnd ℂ) (f x) := by
  have key : ∀ x y : ZMod q, ∑ a : ZMod q, (f x * ZMod.stdAddChar (a * x)) *
      ((starRingEnd ℂ) (f y) * (starRingEnd ℂ) (ZMod.stdAddChar (a * y)))
      = f x * (starRingEnd ℂ) (f y) * (if x = y then (q : ℂ) else 0) := by
    intro x y
    rw [← stdAddChar_orth, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  calc ∑ a : ZMod q, (∑ x, f x * ZMod.stdAddChar (a * x)) *
        (starRingEnd ℂ) (∑ y, f y * ZMod.stdAddChar (a * y))
      = ∑ a : ZMod q, ∑ x, ∑ y, (f x * ZMod.stdAddChar (a * x)) *
          ((starRingEnd ℂ) (f y) * (starRingEnd ℂ) (ZMod.stdAddChar (a * y))) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul (starRingEnd ℂ)]
    _ = ∑ x, ∑ y, ∑ a : ZMod q, (f x * ZMod.stdAddChar (a * x)) *
          ((starRingEnd ℂ) (f y) * (starRingEnd ℂ) (ZMod.stdAddChar (a * y))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ x, ∑ y, f x * (starRingEnd ℂ) (f y) * (if x = y then (q : ℂ) else 0) := by
        simp_rw [key]
    _ = (q : ℂ) * ∑ x, f x * (starRingEnd ℂ) (f x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        ring

/-- PROVED, was LEAF: P0088 page 6 display 25, the bound |tau(chi)| at most q^(1/2) that turns
1/phi(q) times the Gauss sum into the factor q^(-1/2 + eta). HARD. It holds for every
character chi mod q, primitive or not: for chi induced by a primitive chi* mod q*,
tau(chi) = mu(q/q*) chi*(q/q*) tau(chi*) and |tau(chi*)| = q*^(1/2). -/
private theorem norm_gaussSum_le_sqrt (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖gaussSum χ (ZMod.stdAddChar (N := q))‖ ≤ Real.sqrt q := by
  set ψ := ZMod.stdAddChar (N := q)
  set τ := gaussSum χ ψ
  have hτa : ∀ a : ZMod q, gaussSum χ (ψ.mulShift a) = ∑ x, χ x * ψ (a * x) := fun a => by
    simp only [gaussSum, AddChar.mulShift_apply]
  have hR : ∑ a : ZMod q, ‖gaussSum χ (ψ.mulShift a)‖ ^ 2 = q * ∑ x, ‖χ x‖ ^ 2 := by
    have h := parseval_zmod q (fun x => χ x)
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
    exact_mod_cast h
  have hU : ∀ u : (ZMod q)ˣ, ‖gaussSum χ (ψ.mulShift (u : ZMod q))‖ = ‖τ‖ := by
    intro u
    have h := congrArg norm (gaussSum_mulShift χ ψ u)
    rw [norm_mul, DirichletCharacter.unit_norm_eq_one, one_mul] at h
    exact h
  let e : (ZMod q)ˣ ↪ ZMod q := ⟨((↑) : (ZMod q)ˣ → ZMod q), Units.val_injective⟩
  have hemb : ∑ u : (ZMod q)ˣ, ‖gaussSum χ (ψ.mulShift (u : ZMod q))‖ ^ 2
      ≤ ∑ a : ZMod q, ‖gaussSum χ (ψ.mulShift a)‖ ^ 2 := by
    calc ∑ u : (ZMod q)ˣ, ‖gaussSum χ (ψ.mulShift (u : ZMod q))‖ ^ 2
        = ∑ a ∈ Finset.univ.map e, ‖gaussSum χ (ψ.mulShift a)‖ ^ 2 :=
          by rw [Finset.sum_map]; rfl
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => by positivity)
  have hC : ∑ x : ZMod q, ‖χ x‖ ^ 2 = (Nat.totient q : ℝ) := by
    have e1 : ∑ x : ZMod q, ‖χ x‖ ^ 2 = ∑ x ∈ Finset.univ.map e, ‖χ x‖ ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      have : ¬ IsUnit x := by
        rintro ⟨u, rfl⟩; exact hx (Finset.mem_map.2 ⟨u, Finset.mem_univ _, rfl⟩)
      simp [χ.map_nonunit this]
    rw [e1, Finset.sum_map]
    simp [e, ZMod.card_units_eq_totient]
  have hsum : ∑ u : (ZMod q)ˣ, ‖gaussSum χ (ψ.mulShift (u : ZMod q))‖ ^ 2
      = (Nat.totient q : ℝ) * ‖τ‖ ^ 2 := by
    simp [hU, ZMod.card_units_eq_totient]
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have h1 : (Nat.totient q : ℝ) * ‖τ‖ ^ 2 ≤ (Nat.totient q : ℝ) * q := by
    rw [← hsum]; refine hemb.trans ?_; rw [hR, hC, mul_comm]
  have h2 : ‖τ‖ ^ 2 ≤ q := le_of_mul_le_mul_left h1 hφ
  calc ‖τ‖ = Real.sqrt (‖τ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt q := Real.sqrt_le_sqrt h2

/-- The unimodularity of the Fourier character. -/
private lemma psum_norm_fourier (n : ℤ) (x : AddCircle (1 : ℝ)) : ‖fourier n x‖ = 1 := by
  simp [fourier_apply]

/-- The step bound |e(beta) - 1| at most 2 pi |beta|. -/
private lemma psum_step (β : ℝ) :
    ‖fourier (1 : ℤ) (β : AddCircle (1 : ℝ)) - 1‖ ≤ 2 * π * |β| := by
  rw [fourier_coe_apply]
  have h : (2 * (π : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (β : ℂ) / ((1 : ℝ) : ℂ))
      = Complex.I * ((2 * π * β : ℝ) : ℂ) := by push_cast; ring
  rw [h]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]

/-- PROVED, was LEAF: P0088 page 6, the line after display 25, "Using partial summation, we
deduce from (25) and (A1.2)". MEDIUM. If every sum of the coefficients c over the
window primes' interval I1 cut to u at most m below v is at most K, then the sum of
c(m) e(m beta) over I1 is at most K (1 + 2 pi |beta| (Y + 1)). -/
private theorem partial_summation_window (X Y K β : ℝ) (hY : 0 ≤ Y) (c : ℕ → ℂ)
    (hK : ∀ u v : ℝ, X - Y ≤ u → u ≤ v → v ≤ X →
      ‖∑ m ∈ (primeWindow X Y).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v), c m‖ ≤ K) :
    ‖∑ m ∈ primeWindow X Y, c m * fourier (m : ℤ) (β : AddCircle (1 : ℝ))‖ ≤
      K * (1 + 2 * π * |β| * (Y + 1)) := by
  set W := primeWindow X Y with hW
  have memW : ∀ m, m ∈ W ↔ m < ⌊X⌋₊ + 1 ∧ X - Y ≤ (m : ℝ) ∧ (m : ℝ) < X := by
    intro m; simp [hW, primeWindow]
  -- K is nonnegative
  have hK0 : 0 ≤ K := by
    have := hK (X - Y) (X - Y) le_rfl le_rfl (by linarith)
    exact (norm_nonneg _).trans this
  set a : ℕ → ℂ := fun i => if i ∈ W then c i else 0 with ha
  set G : ℕ → ℂ := fun k => ∑ j ∈ Finset.range k, a j with hG
  have hGeq : ∀ k, G k = ∑ m ∈ W.filter (fun m => m < k), c m := by
    intro k
    simp only [hG, ha]
    rw [← Finset.sum_filter]
    congr 1
    ext m; simp [and_comm]
  have hGK : ∀ k, ‖G k‖ ≤ K := by
    intro k
    rw [hGeq]
    by_cases hk : (k : ℝ) ≤ X - Y
    · have : W.filter (fun m => m < k) = ∅ := by
        ext m
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hm hmk
        have := ((memW m).1 hm).2.1
        have : (m : ℝ) < k := by exact_mod_cast hmk
        linarith
      rw [this, Finset.sum_empty, norm_zero]; exact hK0
    · push Not at hk
      have := hK (X - Y) (min (k : ℝ) X) le_rfl (le_min hk.le (by linarith)) (min_le_right _ _)
      convert this using 3
      ext m
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hm, hmk⟩
        have h := (memW m).1 hm
        refine ⟨hm, h.2.1, lt_min (by exact_mod_cast hmk) h.2.2⟩
      · rintro ⟨hm, -, hmv⟩
        exact ⟨hm, by exact_mod_cast (lt_of_lt_of_le hmv (min_le_left _ _))⟩
  set N := ⌈X - Y⌉₊ with hN
  set L := ⌊X⌋₊ + 1 with hL
  have hWsub : ∀ m ∈ W, N ≤ m ∧ m < L := by
    intro m hm
    have h := (memW m).1 hm
    exact ⟨Nat.ceil_le.2 h.2.1, h.1⟩
  have hG0 : G N = 0 := by
    rw [hGeq]
    apply Finset.sum_eq_zero
    intro m hm
    simp only [Finset.mem_filter] at hm
    exact absurd (hWsub m hm.1).1 (by omega)
  set f : ℕ → ℂ := fun i => fourier (i : ℤ) (β : AddCircle (1 : ℝ)) with hf
  have hsum : ∑ m ∈ W, c m * fourier (m : ℤ) (β : AddCircle (1 : ℝ)) =
      ∑ i ∈ Finset.Ico N L, f i • a i := by
    simp only [hf, ha, smul_eq_mul, mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    have : (Finset.Ico N L).filter (fun i => i ∈ W) = W := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · exact fun h => h.2
      · intro hm; exact ⟨hWsub m hm, hm⟩
    rw [this]
    exact Finset.sum_congr rfl (fun m _ => mul_comm _ _)
  rw [hsum]
  by_cases hNL : N < L
  · rw [Finset.sum_Ico_by_parts f a hNL]
    have hGN : (∑ j ∈ Finset.range N, a j) = 0 := hG0
    rw [hGN, smul_zero, sub_zero]
    have hdiff : ∀ i, ‖f (i + 1) - f i‖ ≤ 2 * π * |β| := by
      intro i
      have : f (i + 1) - f i = f i * (fourier (1 : ℤ) (β : AddCircle (1 : ℝ)) - 1) := by
        simp only [hf]
        rw [mul_sub, mul_one, ← fourier_add]
        push_cast; ring_nf
      rw [this, norm_mul, hf]
      simp only
      rw [psum_norm_fourier, one_mul]
      exact psum_step β
    have hcount : ((Finset.Ico N (L - 1)).card : ℝ) ≤ Y + 1 := by
      rw [Nat.card_Ico]
      have h1 : (⌊X⌋₊ : ℝ) ≤ X ∨ ⌊X⌋₊ = 0 := by
        by_cases hX : 0 ≤ X
        · exact Or.inl (Nat.floor_le hX)
        · right; exact Nat.floor_of_nonpos (by linarith)
      have h2 : X - Y ≤ (N : ℝ) := Nat.le_ceil _
      have hL1 : L - 1 = ⌊X⌋₊ := by omega
      rw [hL1]
      rcases h1 with h1 | h1
      · rcases le_total N ⌊X⌋₊ with h | h
        · rw [Nat.cast_sub h]; linarith
        · rw [Nat.sub_eq_zero_of_le h]; simp; linarith
      · rw [h1]; simp; linarith
    calc ‖f (L - 1) • G L - ∑ i ∈ Finset.Ico N (L - 1), (f (i + 1) - f i) • G (i + 1)‖
        ≤ ‖f (L - 1) • G L‖ + ‖∑ i ∈ Finset.Ico N (L - 1), (f (i + 1) - f i) • G (i + 1)‖ :=
          norm_sub_le _ _
      _ ≤ K + ∑ i ∈ Finset.Ico N (L - 1), (2 * π * |β|) * K := by
          gcongr
          · rw [norm_smul, hf]; simp only; rw [psum_norm_fourier, one_mul]; exact hGK L
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [norm_smul]
            exact mul_le_mul (hdiff i) (hGK _) (norm_nonneg _) (by positivity)
      _ = K + ((Finset.Ico N (L - 1)).card : ℝ) * (2 * π * |β|) * K := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ K + (Y + 1) * (2 * π * |β|) * K := by gcongr
      _ = K * (1 + 2 * π * |β| * (Y + 1)) := by ring
  · push Not at hNL
    rw [Finset.Ico_eq_empty_of_le hNL, Finset.sum_empty, norm_zero]
    positivity

/-! ## Proved pieces -/

/-- PROVED. The size facts of the block range: for large X, with P = (log X)^B,
2 P^6 is below X^(7/18), 4 P is at most X, and 2 X^(7/9) is at most X. -/
private theorem block_large (B : ℝ) (_hB : 0 < B) : ∃ X1 : ℝ, ∀ X : ℝ, X1 ≤ X →
    2 * (Real.log X ^ B) ^ 6 < X ^ (7 / 18 : ℝ) ∧ 4 * Real.log X ^ B ≤ X ∧
      2 * X ^ (7 / 9 : ℝ) ≤ X ∧ 1 ≤ X := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (6 * B) (by norm_num : (0 : ℝ) < 7 / 18)).bound
    (by norm_num : (0 : ℝ) < 1 / 4)
  have h2 := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1)).bound
    (by norm_num : (0 : ℝ) < 1 / 4)
  have h3 := (isLittleO_log_rpow_rpow_atTop 0 (by norm_num : (0 : ℝ) < 2 / 9)).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp
    (((h1.and h2).and h3).and (Filter.eventually_ge_atTop (1 : ℝ)))
  refine ⟨X1, fun X hX => ?_⟩
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, hX1'⟩ := hX1 X hX
  have hX0 : 0 < X := by linarith
  have hL : 0 ≤ Real.log X := Real.log_nonneg hX1'
  have hp1 : 0 < X ^ (7 / 18 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have hp3 : 0 < X ^ (2 / 9 : ℝ) := Real.rpow_pos_of_pos hX0 _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _), Real.norm_of_nonneg hp1.le] at k1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _), Real.norm_of_nonneg (by positivity),
    Real.rpow_one] at k2
  rw [Real.rpow_zero, norm_one, Real.norm_of_nonneg hp3.le] at k3
  have h6 : (Real.log X ^ B) ^ 6 = Real.log X ^ (6 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL]; norm_num; ring_nf
  refine ⟨?_, by linarith, ?_, hX1'⟩
  · rw [h6]; linarith
  · have hsplit : X = X ^ (2 / 9 : ℝ) * X ^ (7 / 9 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have h79 : 0 ≤ X ^ (7 / 9 : ℝ) := (Real.rpow_pos_of_pos hX0 _).le
    calc 2 * X ^ (7 / 9 : ℝ) ≤ X ^ (2 / 9 : ℝ) * X ^ (7 / 9 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) h79
      _ = X := hsplit.symm

/-- Display 25 with a finite correction for primes that divide the modulus. -/
theorem inner_prime_discrepancy_of_prefix
    (X Y H P M E : ℝ) (hY1 : 1 ≤ Y) (hP1 : 1 ≤ P) (hM : 0 ≤ M)
    (hH : 2 * P ^ 2 < H) (hhi : H ≤ Y * P ^ (-4 : ℤ))
    (hA : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ P →
      ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ, X - Y ≤ u → u ≤ v → v ≤ X →
        ‖∑ m ∈ (primeWindow X Y).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
          ((if m.Prime then χ m else 0) -
            (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0))‖ ≤ M)
    (hE : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ P →
      (((primeWindow X Y).filter (fun m => m.Prime ∧ ¬m.Coprime q)).card : ℝ) ≤ E)
    (α : ℝ) (hα : α ∈ Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P) :
    ‖primeSum X Y α - S1star X Y H P α‖ ≤ M * ((1 + 4 * π) * P ^ 3) + E := by
  have hY : 0 < Y := by linarith
  have hP : 0 < P := by linarith
  obtain ⟨hαI, q, hq1, hqP, a, hcop, hclose⟩ := hα
  have : NeZero q := ⟨by omega⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hHpos : 0 < H := by nlinarith
  -- M0 lies in M, as in arcs_subset
  have hP2 : P ^ (-4 : ℤ) ≤ P ^ (-2 : ℤ) := zpow_le_zpow_right₀ hP1 (by norm_num)
  have hH2 : H ≤ Y * P ^ (-2 : ℤ) := hhi.trans (mul_le_mul_of_nonneg_left hP2 hY.le)
  have hinv : (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H / P)⁻¹ :=
    inv_anti₀ (div_pos hHpos hP) (div_le_div_of_nonneg_right hH2 hP.le)
  have hstar := S1star_on_arc X Y H P α q a hP1 hH hαI hq1 hqP hcop (hclose.trans hinv)
  have hw : (Y * P ^ (-2 : ℤ) / P)⁻¹ = P ^ 3 / Y := by
    rw [zpow_neg, zpow_two]; field_simp
  set β := α - (a : ℝ) / q with hβdef
  have hqβ : (q : ℝ) * |β| ≤ P ^ 3 / Y := by
    have e1 : (q : ℝ) * α - a = q * β := by rw [hβdef]; field_simp
    rw [e1, abs_mul, abs_of_pos hq0, hw] at hclose
    exact hclose
  have haU : IsUnit (a : ZMod q) := by
    obtain ⟨u, v, huv⟩ := hcop
    refine IsUnit.of_mul_eq_one (u : ZMod q) ?_
    have := congrArg (fun z : ℤ => (z : ZMod q)) huv
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      add_zero, Int.cast_one] at this
    rw [mul_comm]; exact this
  have hsplit : ∀ m : ℕ, fourier (m : ℤ) (α : AddCircle (1 : ℝ)) =
      fourier (m : ℤ) ((((a : ℝ) / q : ℝ)) : AddCircle (1 : ℝ)) *
        fourier (m : ℤ) (β : AddCircle (1 : ℝ)) := by
    intro m
    rw [fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
    congr 1
    rw [hβdef]; push_cast; ring
  -- the character expansion of display 25
  set ψ := (ZMod.stdAddChar (N := q)) with hψ
  let c : DirichletCharacter ℂ q → ℂ := fun χ =>
    gaussSum χ⁻¹ ψ * χ (a : ZMod q) / (Nat.totient q : ℂ)
  let d : DirichletCharacter ℂ q → ℕ → ℂ := fun χ m =>
    (if m.Prime then χ m else 0) -
      (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)
  have hc1 : c 1 = ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) := by
    simp only [c, inv_one, hψ, gaussSum_one_eq_moebius, MulChar.one_apply haU, mul_one]
  let good := (primeWindow X Y).filter (fun m => m.Prime ∧ m.Coprime q)
  let bad := (primeWindow X Y).filter (fun m => m.Prime ∧ ¬m.Coprime q)
  let phase (m : ℕ) := fourier (m : ℤ) (α : AddCircle (1 : ℝ))
  have hprime : primeSum X Y α = (∑ m ∈ good, phase m) + ∑ m ∈ bad, phase m := by
    unfold primeSum
    have hpart : (primeWindow X Y).filter Nat.Prime = good ∪ bad := by
      ext m
      simp only [good, bad, Finset.mem_filter, Finset.mem_union]
      tauto
    have hdisj : Disjoint good bad := Finset.disjoint_left.mpr fun m hg hb =>
      (Finset.mem_filter.mp hb).2.2 (Finset.mem_filter.mp hg).2.2
    rw [hpart, Finset.sum_union hdisj]
  have hbad : ‖∑ m ∈ bad, phase m‖ ≤ E := calc
    _ ≤ ∑ m ∈ bad, ‖phase m‖ := norm_sum_le _ _
    _ = (bad.card : ℝ) := by simp [phase, fourier_apply, Circle.norm_coe]
    _ ≤ E := hE q hq1 hqP
  have hid : (∑ m ∈ good, phase m) - S1star X Y H P α =
      ∑ χ : DirichletCharacter ℂ q, c χ *
        ∑ m ∈ primeWindow X Y, d χ m * fourier (m : ℤ) (β : AddCircle (1 : ℝ)) := by
    rw [hstar]
    unfold good phase T1
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hd : ∀ χ : DirichletCharacter ℂ q,
        c χ * (d χ m * fourier (m : ℤ) (β : AddCircle (1 : ℝ))) =
        (c χ * (if m.Prime then χ m else 0) -
          (if χ = 1 then c χ * ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) *
            fourier (m : ℤ) (β : AddCircle (1 : ℝ)) := by
      intro χ; simp only [d]; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun χ _ => hd χ), ← Finset.sum_mul, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hc1]
    by_cases hp : m.Prime
    · by_cases hc : m.Coprime q
      · have hce : ∑ χ : DirichletCharacter ℂ q, c χ * χ (m : ZMod q) =
            fourier (m : ℤ) ((((a : ℝ) / q : ℝ)) : AddCircle (1 : ℝ)) :=
          char_expansion q a m hcop hc
        simp only [hp, true_and, ite_true]
        split_ifs
        rw [hce, hsplit m]
        ring
      · have hzero (χ : DirichletCharacter ℂ q) : χ (m : ZMod q) = 0 :=
          MulChar.map_nonunit χ (fun h => hc ((ZMod.isUnit_iff_coprime _ _).mp h))
        simp only [hp, hc, hzero, and_false, ite_false, ite_true, mul_zero,
          Finset.sum_const_zero]
        ring
    · simp only [hp, false_and, ite_false, mul_zero, Finset.sum_const_zero]
      ring
  -- each W1 by partial summation and A12Corr
  have hW : ∀ χ : DirichletCharacter ℂ q,
      ‖∑ m ∈ primeWindow X Y, d χ m * fourier (m : ℤ) (β : AddCircle (1 : ℝ))‖ ≤
        M * (1 + 2 * π * |β| * (Y + 1)) := by
    intro χ
    refine partial_summation_window X Y _ β hY.le (d χ) ?_
    intro u v hu huv hv
    exact hA q hq1 hqP χ u v hu huv hv
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hcn : ∀ χ : DirichletCharacter ℂ q, ‖c χ‖ ≤ Real.sqrt q / (Nat.totient q : ℝ) := by
    intro χ
    simp only [c, norm_div, norm_mul, Complex.norm_natCast]
    have h1 := norm_gaussSum_le_sqrt q χ⁻¹
    have h2 := DirichletCharacter.norm_le_one χ (a : ZMod q)
    refine div_le_div_of_nonneg_right ?_ hφ.le
    calc ‖gaussSum χ⁻¹ ψ‖ * ‖χ (a : ZMod q)‖ ≤ Real.sqrt q * 1 :=
          mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt q := mul_one _
  have hcard : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = Nat.totient q := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hK0 : 0 ≤ M * (1 + 2 * π * |β| * (Y + 1)) := by
    have : 0 ≤ 1 + 2 * π * |β| * (Y + 1) := by
      have := abs_nonneg β; have := Real.pi_pos; positivity
    exact mul_nonneg (hM) this
  -- the final arithmetic of display 25 with |beta| at most P^3/(qY)
  have hs1 : 1 ≤ Real.sqrt q := Real.one_le_sqrt.2 (by exact_mod_cast hq1)
  have hss : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0.le
  have hsP : Real.sqrt q ≤ P := by
    have h := le_mul_of_one_le_right (Real.sqrt_nonneg (q : ℝ)) hs1
    rw [hss] at h
    linarith
  have hP3 : P ≤ P ^ 3 := le_self_pow₀ hP1 (by norm_num)
  have hsβ : Real.sqrt q * |β| ≤ P ^ 3 / Y := by
    calc Real.sqrt q * |β| ≤ Real.sqrt q * (Real.sqrt q * |β|) :=
          le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hs1
      _ = q * |β| := by rw [← mul_assoc, hss]
      _ ≤ P ^ 3 / Y := hqβ
  have hinner : Real.sqrt q * (1 + 2 * π * |β| * (Y + 1)) ≤ (1 + 4 * π) * P ^ 3 := by
    have h1 : Real.sqrt q * |β| * (Y + 1) ≤ 2 * P ^ 3 := by
      calc Real.sqrt q * |β| * (Y + 1) ≤ P ^ 3 / Y * (2 * Y) :=
            mul_le_mul hsβ (by linarith) (by positivity) (by positivity)
        _ = 2 * P ^ 3 := by field_simp
    have h2 : 2 * π * (Real.sqrt q * |β| * (Y + 1)) ≤ 2 * π * (2 * P ^ 3) :=
      mul_le_mul_of_nonneg_left h1 (by have := Real.pi_pos; positivity)
    have h3 : Real.sqrt q * (1 + 2 * π * |β| * (Y + 1)) =
        Real.sqrt q + 2 * π * (Real.sqrt q * |β| * (Y + 1)) := by ring
    rw [h3]
    nlinarith [h2, hsP, hP3]
  have hgood : ‖(∑ m ∈ good, phase m) - S1star X Y H P α‖ ≤
      M * ((1 + 4 * π) * P ^ 3) := by
    rw [hid]
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖c χ *
          ∑ m ∈ primeWindow X Y, d χ m * fourier (m : ℤ) (β : AddCircle (1 : ℝ))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _χ : DirichletCharacter ℂ q, Real.sqrt q / (Nat.totient q : ℝ) *
          (M * (1 + 2 * π * |β| * (Y + 1))) := by
        refine Finset.sum_le_sum fun χ _ => ?_
        rw [norm_mul]
        exact mul_le_mul (hcn χ) (hW χ) (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hφ.le)
      _ = Real.sqrt q * (M * (1 + 2 * π * |β| * (Y + 1))) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        field_simp
      _ = M * (Real.sqrt q * (1 + 2 * π * |β| * (Y + 1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinner hM
  rw [hprime, add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add hgood hbad)

/-- The exact statement of Prep1121DKLMajorCut.S1_sub_S1star_on_M0, from the five
pieces above and block_large, CONDITIONAL ON A12Corr. No sorry of its own. -/
private theorem S1_sub_S1star_on_M0_of_leaves (hA : ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
          ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
            ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
            ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ,
              X - windowY X ε ≤ u → u ≤ v → v ≤ X →
              ‖∑ m ∈ (primeWindow X (windowY X ε)).filter
                  (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
                ((if m.Prime then χ m else 0) -
                  (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0))‖ ≤
                C * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ)) :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α ∈ Set.Ioc (0 : ℝ) 1 ∩
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖primeSum X (windowY X ε) α - S1star X (windowY X ε) H (Real.log X ^ B) α‖ ≤
            C * windowY X ε * (Real.log X ^ B) ^ (-2 : ℝ) := by
  intro B hB ε hε hε'
  obtain ⟨CA, XA, hCA, hA'⟩ := hA B hB ε hε hε'
  obtain ⟨X1, hX1⟩ := block_large B hB
  refine ⟨CA * (1 + 4 * π), max (max XA X1) 3, by positivity, ?_⟩
  intro X H hX hlo hhi α hα
  have hXA : XA ≤ X := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hX
  have hXX1 : X1 ≤ X := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hX
  have hX3 : (3 : ℝ) ≤ X := (le_max_right _ _).trans hX
  obtain ⟨k6, k4, k79, -⟩ := hX1 X hXX1
  have hXpos : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    exact Real.exp_one_lt_three.le.trans hX3
  have hP1 : 1 ≤ Real.log X ^ B := Real.one_le_rpow hL1 hB.le
  have hY1 := windowY_ge_one (by linarith : (1 : ℝ) ≤ X) hε
  have hYX : windowY X ε ≤ X ^ (7 / 9 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hX718 : X ^ (7 / 18 : ℝ) ≤ X ^ (7 / 18 + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  set Y := windowY X ε with hYdef
  set P := Real.log X ^ B with hPdef
  have hP : 0 < P := by linarith
  have hY : 0 < Y := by linarith
  -- the block range gives H above 2 P^2
  have hP4 : P ^ (-4 : ℤ) = (P ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have hH : 2 * P ^ 2 < H := by
    have h1 : 2 * P ^ 2 = 2 * P ^ 6 * (P ^ 4)⁻¹ := by field_simp
    have h2 : 2 * P ^ 6 * (P ^ 4)⁻¹ < X ^ (7 / 18 + ε) * (P ^ 4)⁻¹ :=
      mul_lt_mul_of_pos_right (k6.trans_le hX718) (by positivity)
    rw [hP4] at hlo
    linarith
  have hnone (q : ℕ) (_hq : 1 ≤ q) (hqP : (q : ℝ) ≤ P) :
      (((primeWindow X Y).filter (fun m => m.Prime ∧ ¬m.Coprime q)).card : ℝ) ≤ 0 := by
    have hempty : (primeWindow X Y).filter (fun m => m.Prime ∧ ¬m.Coprime q) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      obtain ⟨hm, hp, hn⟩ := Finset.mem_filter.mp hm
      have hmX : X - Y ≤ (m : ℝ) := (Finset.mem_filter.mp hm).2.1
      have hqm : (q : ℝ) < m := by linarith
      apply hn
      apply (Nat.Prime.coprime_iff_not_dvd hp).mpr
      intro h
      have hpq : (m : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega : 0 < q) h
      linarith
    simp [hempty]
  have h := inner_prime_discrepancy_of_prefix X Y H P (CA * Y * P ^ (-5 : ℤ)) 0
    hY1 hP1 (by positivity) hH hhi (hA' X hXA) hnone α hα
  have hpow : P ^ (-5 : ℤ) * P ^ 3 = P ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, ← zpow_natCast,
      ← zpow_add₀ hP.ne']
    norm_num
  refine h.trans (le_of_eq ?_)
  calc
    _ = CA * (1 + 4 * π) * Y * (P ^ (-5 : ℤ) * P ^ 3) := by ring
    _ = _ := by rw [hpow]

/-! ### Corrected prime-character input, without the refuted level-q statement. -/

/-- The corrected prime defect, with the character on the prime weight only,
from the two short-interval inputs on their stated range. -/
private theorem corrected_prime_defect_small :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 11 / 36 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ,
          X - windowY X ε ≤ u → u ≤ v → v ≤ X →
          ‖∑ m ∈ (primeWindow X (windowY X ε)).filter
              (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
            ((if m.Prime then χ m else 0) -
              (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0))‖ ≤
            C * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
  intro B hB ε hε hε'
  obtain ⟨C1, X1, hC1, hX1, hnon⟩ :=
    leaf_nonprincipal_prime_character_sum B ε hB hε hε'
  obtain ⟨C2, X2, hC2, hX2, hprin⟩ :=
    leaf_principal_prime_count_level_one B ε hB hε hε'
  obtain ⟨XW, hXW6, hW⟩ := psc_window_facts B ε hB hε hε'
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    (psc_eventually_logpow_le 1 B 4 (by norm_num))
  refine ⟨C1 + C2, max (max X1 X2) (max XW (max R 3)), by positivity, ?_⟩
  intro X hX q hq1 hqP χ u v hu huv hv
  have hXC : max X1 X2 ≤ X := (le_max_left _ _).trans hX
  have hX1' : X1 ≤ X := (le_max_left _ _).trans hXC
  have hX2' : X2 ≤ X := (le_max_right _ _).trans hXC
  have hXW' : XW ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXR : R ≤ X :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hX3 : (3 : ℝ) ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  obtain ⟨hY1, hY4, hL1, -, -⟩ := hW X hXW'
  have hPow := hR X hXR
  rw [Real.rpow_one] at hPow
  have hqstart : (q : ℝ) < X - windowY X ε := by linarith
  set S := (primeWindow X (windowY X ε)).filter
    (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v) with hS
  have hE : 0 ≤ windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
    have hL : 0 < Real.log X := by linarith
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (zpow_pos (Real.rpow_pos_of_pos hL _) _).le
  by_cases hχ : χ = 1
  · subst χ
    have heq : (∑ m ∈ S, ((if m.Prime then (1 : DirichletCharacter ℂ q) m else 0) -
        (if (1 : DirichletCharacter ℂ q) = 1 then
          ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0))) =
        ∑ m ∈ S, ((if m.Prime then (1 : ℂ) else 0) -
          ((1 / Real.log (m : ℝ) : ℝ) : ℂ)) := by
      simp only [if_pos rfl]
      apply Finset.sum_congr rfl
      intro m hm
      by_cases hp : m.Prime
      · have hmwin := (Finset.mem_filter.mp hm).1
        have hmlow := (Finset.mem_filter.mp hmwin).2.1
        have hqm : (q : ℝ) < (m : ℝ) := hqstart.trans_le hmlow
        have hcop : Nat.Coprime m q := by
          refine (Nat.Prime.coprime_iff_not_dvd hp).2 ?_
          intro hd
          have hle := Nat.le_of_dvd (show 0 < q by omega) hd
          have hle' : (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast hle
          linarith
        have hunit : IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime _ _).2 hcop
        simp [hp, MulChar.one_apply hunit]
      · simp [hp]
    rw [heq]
    calc
      _ ≤ C2 * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) :=
        hprin X hX2' u v hu huv hv
      _ ≤ (C1 + C2) * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
        rw [show (C1 + C2) * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) =
          (C1 + C2) * (windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ)) by ring,
          show C2 * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) =
            C2 * (windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ)) by ring]
        gcongr
        linarith
  · have heq : (∑ m ∈ S, ((if m.Prime then χ m else 0) -
        (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0))) =
        ∑ m ∈ S, (if m.Prime then χ m else 0) := by
      simp only [if_neg hχ, sub_zero]
    rw [heq]
    calc
      _ ≤ C1 * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) :=
        hnon X hX1' q hq1 hqP χ hχ u v hu huv hv
      _ ≤ (C1 + C2) * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
        rw [show (C1 + C2) * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) =
          (C1 + C2) * (windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ)) by ring,
          show C1 * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) =
            C1 * (windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ)) by ring]
        gcongr
        linarith

/-! ### The inner square-model L1 estimate, transplanted as private helpers. -/

/-- Finite trigonometric polynomials are continuous. -/
private theorem trig_continuous (S : Finset ℕ) (w : ℕ → ℂ) (k : ℕ → ℤ) :
    Continuous (fun α : ℝ => ∑ m ∈ S, w m * fourier (k m) (α : AddCircle (1 : ℝ))) :=
  continuous_finsetSum _ fun _ _ =>
    continuous_const.mul ((fourier _).continuous.comp (AddCircle.continuous_mk' 1))

/-! ## The sum S(q, a) of display 8 -/

/-! Helpers for complete_gauss_coprime, proved by a workflow prover of session S37. -/

private theorem sum_range_zmod_gc (m : ℕ) [NeZero m] (f : ZMod m → ℂ) :
    ∑ a ∈ Finset.range m, f (a : ZMod m) = ∑ a : ZMod m, f a := by
  apply Finset.sum_bij (s := Finset.range m) (t := (Finset.univ : Finset (ZMod m))) (fun a _ => (a : ZMod m))
  · intro a ha; exact Finset.mem_univ _
  · intro a ha b hb hab
    have h := congrArg ZMod.val hab
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hb)] using h
  · intro a ha
    exact ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
  · intro a ha; rfl

private theorem card_two_kernel_gc (m : ℕ) [NeZero m] :
    (Finset.univ.filter (fun h : ZMod m => 2 * h = 0)).card ≤ 2 := by
  have hsub : Finset.univ.filter (fun h : ZMod m => 2 * h = 0) ⊆ {0, ((m/2 : ℕ) : ZMod m)} := by
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    have h1 : m ∣ 2 * h.val := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val]; exact hh
    have hlt := ZMod.val_lt h
    obtain ⟨k, hk⟩ := h1
    have hk2 : k < 2 := by
      by_contra hc
      push Not at hc
      nlinarith
    interval_cases k
    · have : h.val = 0 := by omega
      rw [ZMod.val_eq_zero] at this
      simp [this]
    · have : h.val = m / 2 := by omega
      have h2 : h = ((m/2 : ℕ) : ZMod m) := by
        rw [← this, ZMod.natCast_zmod_val]
      simp [h2]
  calc _ ≤ ({0, ((m/2 : ℕ) : ZMod m)} : Finset (ZMod m)).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-- PROVED. P0088 page 3 display 8 as used on page 6 displays 24 and 26, the complete
quadratic Gauss sum. For m at least one and c coprime to m the sum over y modulo m
of e(c y^2 / m) has modulus at most (2m)^(1/2), by Weyl differencing: the square
modulus is a sum over h of e(c h^2/m) times a complete linear sum that vanishes
unless m divides 2h. -/
private theorem complete_gauss_coprime (m c : ℕ) (hm : 1 ≤ m) (hc : Nat.Coprime c m) :
    ‖∑ y ∈ Finset.range m, U1534.ee (((c * y ^ 2 : ℕ) : ℝ) / (m : ℝ))‖ ≤
      Real.sqrt (2 * m) := by
  have : NeZero m := ⟨by omega⟩
  set ψ := (ZMod.stdAddChar (N := m)) with hψ
  have std_int (a : ℤ) : U1534.ee ((a : ℝ) / m) = ψ (a : ZMod m) := by
    rw [hψ, ZMod.stdAddChar_coe]
    unfold U1534.ee
    congr 1
    push_cast
    ring
  have std_nat (a : ℕ) : U1534.ee ((a : ℝ) / m) = ψ (a : ZMod m) := by
    simpa using std_int (a : ℤ)
  set c' : ZMod m := (c : ZMod m) with hc'
  have hG : ∑ y ∈ Finset.range m, U1534.ee (((c * y ^ 2 : ℕ) : ℝ) / (m : ℝ)) =
      ∑ x : ZMod m, ψ (c' * x ^ 2) := by
    simp_rw [std_nat]
    push_cast
    exact sum_range_zmod_gc m (fun a => ψ (c' * a ^ 2))
  rw [hG]
  set G := ∑ x : ZMod m, ψ (c' * x ^ 2) with hGdef
  have hconj : (starRingEnd ℂ) G = ∑ y : ZMod m, ψ (-(c' * y ^ 2)) := by
    rw [hGdef, map_sum]
    simp_rw [AddChar.map_neg_eq_conj]
  have hprod : G * (starRingEnd ℂ) G =
      ∑ h : ZMod m, ψ (c' * h ^ 2) * ∑ y : ZMod m, ψ (y * (2 * c' * h)) := by
    rw [hconj, hGdef, Finset.sum_mul_sum]
    simp_rw [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Equiv.sum_comp (Equiv.addRight y)]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    simp only [Equiv.coe_addRight]
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hprim := ZMod.isPrimitive_stdAddChar m
  have hprod2 : G * (starRingEnd ℂ) G =
      ∑ h : ZMod m, ψ (c' * h ^ 2) * (if 2 * h = 0 then (m : ℂ) else 0) := by
    rw [hprod]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [AddChar.sum_mulShift _ hprim, ZMod.card]
    have hu : IsUnit c' := (ZMod.isUnit_iff_coprime c m).mpr hc
    have : (2 * c' * h = 0) ↔ (2 * h = 0) := by
      rw [show 2 * c' * h = c' * (2 * h) by ring]
      exact hu.mul_right_eq_zero
    simp only [this]
    push_cast
    rfl
  have hnorm : ‖G‖ ^ 2 ≤ 2 * m := by
    have e1 : ‖G‖ ^ 2 = ‖G * (starRingEnd ℂ) G‖ := by
      rw [norm_mul, RCLike.norm_conj, sq]
    rw [e1, hprod2]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ h : ZMod m, ‖ψ (c' * h ^ 2) * (if 2 * h = 0 then (m : ℂ) else 0)‖
        = ∑ h : ZMod m, (if 2 * h = 0 then (m : ℝ) else 0) := by
          refine Finset.sum_congr rfl (fun h _ => ?_)
          rw [norm_mul, hψ, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
          split_ifs <;> simp
      _ = ((Finset.univ.filter (fun h : ZMod m => 2 * h = 0)).card : ℝ) * m := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * m := by
          have := card_two_kernel_gc m
          have h2 : ((Finset.univ.filter (fun h : ZMod m => 2 * h = 0)).card : ℝ) ≤ 2 := by
            exact_mod_cast this
          nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  exact Real.le_sqrt_of_sq_le hnorm

/-! Helpers for complete_gauss_gcd, proved by a workflow prover of session S37. -/

private lemma ee_add_nat_gcd (x : ℝ) (N : ℕ) : U1534.ee (x + N) = U1534.ee x := by
  unfold U1534.ee
  have : (2 * (Real.pi : ℂ) * Complex.I * ((x + N : ℝ) : ℂ)) =
      2 * Real.pi * Complex.I * (x : ℂ) + (N : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma ee_period_gcd (c' n k y : ℕ) (hn : 0 < n) :
    U1534.ee (((c' * (n * k + y) ^ 2 : ℕ) : ℝ) / (n : ℝ)) =
      U1534.ee (((c' * y ^ 2 : ℕ) : ℝ) / (n : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have : ((c' * (n * k + y) ^ 2 : ℕ) : ℝ) / (n : ℝ) =
      ((c' * y ^ 2 : ℕ) : ℝ) / (n : ℝ) + ((c' * (n * k ^ 2 + 2 * k * y) : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  rw [this, ee_add_nat_gcd]

private lemma sum_blocks_gcd (c' n : ℕ) (hn : 0 < n) (g : ℕ) :
    (∑ y ∈ Finset.range (n * g), U1534.ee (((c' * y ^ 2 : ℕ) : ℝ) / (n : ℝ))) =
      (g : ℂ) * ∑ y ∈ Finset.range n, U1534.ee (((c' * y ^ 2 : ℕ) : ℝ) / (n : ℝ)) := by
  induction g with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp_rw [ee_period_gcd c' n k _ hn]
    push_cast; ring

/-- PROVED. P0088 page 3 display 8 as used on page 6, the common factor step for the
complete quadratic sum. With g = (c, m), each term e(c y^2 / m) equals
e((c/g) y^2 / (m/g)), which has period m/g in y, so the sum over y modulo m is g
times the sum over y modulo m/g. -/
private theorem complete_gauss_gcd (m c : ℕ) (hm : 1 ≤ m) :
    (∑ y ∈ Finset.range m, U1534.ee (((c * y ^ 2 : ℕ) : ℝ) / (m : ℝ))) =
      (Nat.gcd c m : ℂ) * ∑ y ∈ Finset.range (m / Nat.gcd c m),
        U1534.ee ((((c / Nat.gcd c m) * y ^ 2 : ℕ) : ℝ) / ((m / Nat.gcd c m : ℕ) : ℝ)) := by
  set g := Nat.gcd c m with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ hm
  have hm' : m = (m / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right c m)).symm
  have hc' : c = (c / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left c m)).symm
  have hnpos : 0 < m / g := Nat.div_pos (Nat.gcd_le_right _ hm) hgpos
  rw [← sum_blocks_gcd (c / g) (m / g) hnpos g, ← hm']
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  have hg' : (g : ℝ) ≠ 0 := by exact_mod_cast hgpos.ne'
  conv_lhs => rw [hc', hm']
  push_cast
  field_simp

/-! Helpers for gaussS_moebius, proved by a workflow prover of session S37. -/

private theorem moebius_sum_divisors_complex (n : ℕ) (_hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← Int.cast_sum, h]
  split_ifs <;> simp

private theorem filter_dvd_range_eq (a q d : ℕ) (hd : d ∣ q) (hd0 : 0 < d) :
    ∑ x ∈ (Finset.range q).filter (fun x => d ∣ x), (fun x => U1534.ee (((a * x ^ 2 : ℕ) : ℝ) / (q : ℝ))) x
      = ∑ y ∈ Finset.range (q / d), U1534.ee ((((a * d) * y ^ 2 : ℕ) : ℝ) / ((q / d : ℕ) : ℝ)) := by
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left k hd0]
  symm
  refine Finset.sum_nbij' (fun y => d * y) (fun x => x / d) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy ⊢
    exact ⟨Nat.mul_lt_mul_of_pos_left hy hd0, dvd_mul_right _ _⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact Nat.div_lt_of_lt_mul hx.1
  · intro y _
    simp [Nat.mul_div_cancel_left y hd0]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    exact Nat.mul_div_cancel' hx.2
  · intro y hy
    simp only [Finset.mem_range] at hy
    have hk : 0 < k := by omega
    congr 1
    push_cast
    field_simp

/-- PROVED. P0088 page 3 display 8, the reduced sum S(q, a) by Moebius inversion of
the condition (x, q) = 1: the residues x = d y with d dividing q give
S(q, a) = sum over d dividing q of mu(d) times the complete sum over y modulo q/d
of e(a d y^2 / (q/d)). -/
private theorem gaussS_moebius (q a : ℕ) (hq : 1 ≤ q) :
    U1534.gaussS q a = ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      ∑ y ∈ Finset.range (q / d), U1534.ee ((((a * d) * y ^ 2 : ℕ) : ℝ) / ((q / d : ℕ) : ℝ)) := by
  unfold U1534.gaussS
  rw [Finset.sum_filter]
  have step : ∀ x ∈ Finset.range q,
      (if Nat.Coprime x q then U1534.ee (((a * x ^ 2 : ℕ) : ℝ) / (q : ℝ)) else 0)
        = ∑ d ∈ q.divisors, (if d ∣ x then ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
            U1534.ee (((a * x ^ 2 : ℕ) : ℝ) / (q : ℝ)) else 0) := by
    intro x _
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hfil : q.divisors.filter (fun d => d ∣ x) = (Nat.gcd x q).divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h3, h1⟩, Nat.gcd_pos_of_pos_right _ (by omega) |>.ne'⟩
      · rintro ⟨⟨h3, h1⟩, _⟩; exact ⟨⟨h1, by omega⟩, h3⟩
    rw [hfil, moebius_sum_divisors_complex _ (Nat.gcd_pos_of_pos_right _ (by omega))]
    unfold Nat.Coprime
    split_ifs <;> simp
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  have hd' := Nat.mem_divisors.mp hd
  exact filter_dvd_range_eq a q d hd'.1 (Nat.pos_of_mem_divisors hd)

/-- PROVED. P0088 page 3 display 8, the complete quadratic sum with any coefficient:
modulus at most (2 m (c, m))^(1/2), from complete_gauss_gcd and complete_gauss_coprime. -/
private theorem complete_gauss_le (m c : ℕ) (hm : 1 ≤ m) :
    ‖∑ y ∈ Finset.range m, U1534.ee (((c * y ^ 2 : ℕ) : ℝ) / (m : ℝ))‖ ≤
      Real.sqrt (2 * m * Nat.gcd c m) := by
  set g := Nat.gcd c m with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right c (by omega)
  have hgm : g ∣ m := Nat.gcd_dvd_right c m
  have hgc : g ∣ c := Nat.gcd_dvd_left c m
  have hm' : 1 ≤ m / g := (Nat.one_le_div_iff hg0).mpr (Nat.le_of_dvd (by omega) hgm)
  have hcop : Nat.Coprime (c / g) (m / g) := Nat.coprime_div_gcd_div_gcd hg0
  rw [complete_gauss_gcd m c hm, norm_mul, Complex.norm_natCast]
  have h1 := complete_gauss_coprime (m / g) (c / g) hm' hcop
  have hmg : ((m / g : ℕ) : ℝ) = (m : ℝ) / g := by
    rw [Nat.cast_div hgm (by exact_mod_cast hg0.ne')]
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg0
  calc (g : ℝ) * ‖_‖ ≤ g * Real.sqrt (2 * ((m / g : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 hgR.le
    _ = Real.sqrt (2 * m * g) := by
        rw [hmg, show (2 : ℝ) * m * g = (g : ℝ) ^ 2 * (2 * ((m : ℝ) / g)) by field_simp,
          Real.sqrt_mul (x := (g : ℝ) ^ 2) (by positivity), Real.sqrt_sq hgR.le]

/-- PROVED. The divisor bound with exponent 1/8. Copy of the proved
BHP1997.Decomp312c.card_divisors_le_rpow, which is private there. -/
private theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let r : ℝ := (2 : ℝ) ^ ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  let B : ℝ := 1 + 1 / (r - 1)
  have hB : 1 ≤ B := by
    dsimp [B]
    linarith [one_div_pos.mpr (sub_pos.mpr hr)]
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  obtain ⟨K, hK⟩ := exists_nat_ge ((2 : ℝ) ^ (1 / ε))
  have hlarge {p : ℕ} (hp : K ≤ p) : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
    calc
      _ = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hε), Real.rpow_one]
      _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity)
        (hK.trans (Nat.cast_le.mpr hp)) hε.le
  have hsmall (k : ℕ) : (k : ℝ) + 1 ≤ B * r ^ k := by
    have hk := k.cast_le_pow_div_sub hr
    have hpow : 1 ≤ r ^ k := one_le_pow₀ hr.le
    calc
      _ ≤ r ^ k / (r - 1) + r ^ k := add_le_add hk hpow
      _ = _ := by dsimp [B]; ring
  let c : ℕ → ℝ := fun p => if p < K then B else 1
  have hfactor (p k : ℕ) (hp : p.Prime) :
      (k : ℝ) + 1 ≤ c p * ((p : ℝ) ^ k) ^ ε := by
    have hpe : r ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num)
      (by exact_mod_cast hp.two_le) hε.le
    rw [← Real.rpow_pow_comm (Nat.cast_nonneg p)]
    by_cases hpK : p < K
    · dsimp [c]
      rw [if_pos hpK]
      exact (hsmall k).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hpe k) hB0.le)
    · dsimp [c]
      rw [if_neg hpK, one_mul]
      have hk : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
        exact_mod_cast (Nat.lt_two_pow_self (n := k)).succ_le
      exact hk.trans (pow_le_pow_left₀ (by norm_num) (hlarge (by omega)) k)
  refine ⟨B ^ K, pow_pos hB0 K, ?_⟩
  intro n
  by_cases hn : n = 0
  · subst n
    simp [Real.zero_rpow (ne_of_gt hε)]
  have hprod : (∏ p ∈ n.primeFactors, c p) ≤ B ^ K := by
    calc
      _ = ∏ p ∈ n.primeFactors.filter (fun p => p < K), B := by
        simp [c, Finset.prod_ite]
      _ = B ^ (n.primeFactors.filter (fun p => p < K)).card := by simp
      _ ≤ B ^ K := pow_le_pow_right₀ hB (by
        have hh := Finset.card_le_card (show n.primeFactors.filter (fun p => p < K) ⊆
            Finset.range K from fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
        simpa using hh)
  have hpower : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ ε) = (n : ℝ) ^ ε := by
    rw [Real.finsetProd_rpow _ _ (fun p hp => by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      exact_mod_cast (Nat.card_divisors hn)
    _ ≤ ∏ p ∈ n.primeFactors, c p * ((p : ℝ) ^ n.factorization p) ^ ε :=
      Finset.prod_le_prod₀ (fun p hp => by positivity)
        (fun p hp => hfactor p _ (Nat.prime_of_mem_primeFactors hp))
    _ = (∏ p ∈ n.primeFactors, c p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hpower]
    _ ≤ B ^ K * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hprod (by positivity)

/-- PROVED. P0088 page 3 display 8, the bound used on page 6: for a coprime to q,
|S(q, a)| is at most C q^(1/2 + eta) with eta = 1/8. From gaussS_moebius,
complete_gauss_le, (a d, q/d) = (d, q/d) at most d, and the divisor bound. -/
private theorem gaussS_norm_le : ∃ C : ℝ, 0 < C ∧ ∀ q a : ℕ, 1 ≤ q → Nat.Coprime a q →
    ‖U1534.gaussS q a‖ ≤ C * (q : ℝ) ^ (5 / 8 : ℝ) := by
  obtain ⟨Cd, hCd, hd⟩ := card_divisors_le_rpow (ε := 1 / 8) (by norm_num)
  refine ⟨Cd * Real.sqrt 2, by positivity, fun q a hq ha => ?_⟩
  rw [gaussS_moebius q a hq]
  have hterm : ∀ d ∈ q.divisors, ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      ∑ y ∈ Finset.range (q / d), U1534.ee ((((a * d) * y ^ 2 : ℕ) : ℝ) / ((q / d : ℕ) : ℝ))‖ ≤
        Real.sqrt (2 * q) := by
    intro d hd
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hqd : 1 ≤ q / d := (Nat.one_le_div_iff hd0).mpr (Nat.le_of_dvd (by omega) hdq)
    have hmu : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hcop : Nat.Coprime a (q / d) := Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hdq) ha
    have hgcd : Nat.gcd (a * d) (q / d) ≤ d := by
      rw [Nat.Coprime.gcd_mul_left_cancel d hcop]
      exact Nat.le_of_dvd hd0 (Nat.gcd_dvd_left _ _)
    have hprod : ((q / d : ℕ) : ℝ) * (Nat.gcd (a * d) (q / d) : ℝ) ≤ q := by
      have h : (q / d) * Nat.gcd (a * d) (q / d) ≤ q :=
        (Nat.mul_le_mul_left _ hgcd).trans (Nat.div_mul_cancel hdq).le
      exact_mod_cast h
    rw [norm_mul]
    calc ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ * ‖_‖
        ≤ 1 * Real.sqrt (2 * ((q / d : ℕ) : ℝ) * (Nat.gcd (a * d) (q / d) : ℝ)) :=
          mul_le_mul hmu (complete_gauss_le (q / d) (a * d) hqd) (norm_nonneg _) zero_le_one
      _ ≤ Real.sqrt (2 * q) := by
          rw [one_mul, mul_assoc]
          exact Real.sqrt_le_sqrt (by linarith)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  calc ‖∑ d ∈ q.divisors, _‖ ≤ ∑ d ∈ q.divisors, Real.sqrt (2 * q) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = (q.divisors.card : ℝ) * Real.sqrt (2 * q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Cd * (q : ℝ) ^ (1 / 8 : ℝ)) * Real.sqrt (2 * q) :=
        mul_le_mul_of_nonneg_right (hd q) (Real.sqrt_nonneg _)
    _ = Cd * Real.sqrt 2 * (q : ℝ) ^ (5 / 8 : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (q : ℝ)]
        have : (q : ℝ) ^ (1 / 8 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) = (q : ℝ) ^ (5 / 8 : ℝ) := by
          rw [← Real.rpow_add hq0]; norm_num
        rw [← this]; ring

/-! ## The arcs of displays 15 and 23 -/

/-- PROVED. P0088 page 4 display 15: the closed arc of width R^(-1) in q alpha is the
interval of half length R^(-1)/q about a/q. -/
private theorem arc_eq_Icc (R : ℝ) (v : ℕ × ℕ) (hq : 1 ≤ v.1) :
    arc R v = Set.Icc ((v.2 : ℝ) / v.1 - R⁻¹ / v.1) ((v.2 : ℝ) / v.1 + R⁻¹ / v.1) := by
  have hq0 : (0 : ℝ) < v.1 := by exact_mod_cast hq
  ext α
  simp only [arc, Set.mem_setOf_eq, Set.mem_Icc]
  have h : (v.1 : ℝ) * α - v.2 = v.1 * (α - v.2 / v.1) := by field_simp
  rw [h, abs_mul, abs_of_pos hq0, ← le_div_iff₀' hq0, abs_le]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- PROVED. P0088 page 4 display 15 and page 6 display 23: an arc about a/q and an arc
about a'/q', both fractions reduced, meet only when q = q' and a = a', once
q' r1 + q r2 < 1, since otherwise |a q' - a' q| is at least one. -/
private theorem arc_localize {q q' a : ℕ} {a' : ℤ} {α r1 r2 : ℝ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (ha : Nat.Coprime a q) (ha' : IsCoprime a' (q' : ℤ))
    (h1 : |(q : ℝ) * α - a| ≤ r1) (h2 : |(q' : ℝ) * α - a'| ≤ r2)
    (hsmall : (q' : ℝ) * r1 + q * r2 < 1) : q = q' ∧ (a : ℤ) = a' := by
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hq0' : (0 : ℝ) ≤ q' := by positivity
  have hk : |(((a : ℤ) * q' - a' * q : ℤ) : ℝ)| < 1 := by
    have e : (((a : ℤ) * q' - a' * q : ℤ) : ℝ) =
        q * ((q' : ℝ) * α - a') - q' * ((q : ℝ) * α - a) := by push_cast; ring
    rw [e]
    calc |(q : ℝ) * ((q' : ℝ) * α - a') - q' * ((q : ℝ) * α - a)|
        ≤ |(q : ℝ) * ((q' : ℝ) * α - a')| + |(q' : ℝ) * ((q : ℝ) * α - a)| := abs_sub _ _
      _ = q * |(q' : ℝ) * α - a'| + q' * |(q : ℝ) * α - a| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg hq0']
      _ ≤ q * r2 + q' * r1 :=
          add_le_add (mul_le_mul_of_nonneg_left h2 hq0) (mul_le_mul_of_nonneg_left h1 hq0')
      _ < 1 := by linarith
  have hk' : |((a : ℤ) * q' - a' * q)| < 1 := by
    have : ((|((a : ℤ) * q' - a' * q)| : ℤ) : ℝ) < 1 := by rw [Int.cast_abs]; exact hk
    exact_mod_cast this
  have hk0 : (a : ℤ) * q' = a' * q := by
    have := Int.abs_lt_one_iff.mp hk'
    linarith
  have hca : IsCoprime (a : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr ha
  have hd1 : (q : ℤ) ∣ q' := by
    apply hca.symm.dvd_of_dvd_mul_right
    exact ⟨a', by rw [mul_comm, hk0, mul_comm]⟩
  have hd2 : (q' : ℤ) ∣ q := by
    apply ha'.symm.dvd_of_dvd_mul_right
    exact ⟨a, by rw [mul_comm, ← hk0, mul_comm]⟩
  have hqq : q = q' := Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp hd1)
    (Int.natCast_dvd_natCast.mp hd2)
  refine ⟨hqq, ?_⟩
  subst hqq
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  exact mul_right_cancel₀ hqz hk0

/-- PROVED. P0088 page 6 display 26, the pointwise step: on M0, for large X, every wide
arc M(q, a) of display 15 through alpha is the narrow arc of display 23 with the same
q and a, so |S2*(alpha)| is at most the sum over the narrow arcs through alpha of
|S(q, a)|/phi(q) |T2(alpha - a/q)|. -/
private theorem S2star_norm_le_on_M0 {Y H P α : ℝ} (hP : 1 ≤ P)
    (hsmall : P * (H / P)⁻¹ + P * (Y * P ^ (-2 : ℤ) / P)⁻¹ < 1)
    (hα : α ∈ majorArcs (Y * P ^ (-2 : ℤ)) P) :
    ‖S2star Y H P α‖ ≤ ∑ v ∈ arcPairs P, (arc (Y * P ^ (-2 : ℤ) / P) v).indicator
      (fun α => ‖U1534.gaussS v.1 v.2‖ / (Nat.totient v.1 : ℝ) *
        ‖T2 Y P (α - v.2 / v.1)‖) α := by
  obtain ⟨q', hq'1, hq'P, a', ha', hclose⟩ := hα
  unfold S2star
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv => ?_)
  obtain ⟨hvprod, _, hvcop⟩ := Finset.mem_filter.mp hv
  rw [Finset.mem_product, Finset.mem_Icc] at hvprod
  have hq1 : 1 ≤ v.1 := hvprod.1.1
  have hqP : (v.1 : ℝ) ≤ P := (Nat.cast_le.mpr hvprod.1.2).trans (Nat.floor_le (by linarith))
  by_cases hin : α ∈ arc (H / P) v
  · rw [Set.indicator_of_mem hin]
    have hin' : |(v.1 : ℝ) * α - v.2| ≤ (H / P)⁻¹ := hin
    have hr1 : 0 ≤ (H / P)⁻¹ := (abs_nonneg _).trans hin'
    have hr2 : 0 ≤ (Y * P ^ (-2 : ℤ) / P)⁻¹ := (abs_nonneg _).trans hclose
    have hq'P' : (q' : ℝ) ≤ P := hq'P
    obtain ⟨hqq, haa⟩ := arc_localize hq1 hq'1 hvcop ha' hin' hclose (by
      have := mul_le_mul_of_nonneg_right hq'P' hr1
      have := mul_le_mul_of_nonneg_right hqP hr2
      linarith)
    have hin0 : α ∈ arc (Y * P ^ (-2 : ℤ) / P) v := by
      show |(v.1 : ℝ) * α - v.2| ≤ _
      have e1 : (v.1 : ℝ) = q' := by exact_mod_cast hqq
      have e2 : ((v.2 : ℕ) : ℝ) = (a' : ℝ) := by
        rw [← haa]; norm_cast
      rw [e1, e2]; exact hclose
    rw [Set.indicator_of_mem hin0, norm_mul, norm_div, Complex.norm_natCast]
  · rw [Set.indicator_of_notMem hin, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) _

/-! ## The arc integral of T2 from display 22 -/

/-- PROVED. P0088 page 6 display 26: on an arc of width R^(-1) in q alpha, display 22
for T2, |T2(beta)| at most C Y^(1/2)/(1 + Y |beta|), integrates to at most
2 C Y^(-1/2) log(1 + Y R^(-1)). -/
private theorem T2_arc_integral {Y P C R : ℝ} (v : ℕ × ℕ) (hq : 1 ≤ v.1) (hY : 0 < Y) (hR : 0 < R)
    (hC : 0 ≤ C)
    (hT : ∀ β : ℝ, |β| ≤ R⁻¹ → ‖T2 Y P β‖ ≤ C * Real.sqrt Y / (1 + Y * |β|)) :
    ∫ α in arc R v, ‖T2 Y P (α - v.2 / v.1)‖ ≤
      2 * C * Real.log (1 + Y * R⁻¹) / Real.sqrt Y := by
  have hq0 : (0 : ℝ) < v.1 := by exact_mod_cast hq
  have hw : 0 ≤ R⁻¹ / v.1 := by positivity
  have hwR : R⁻¹ / v.1 ≤ R⁻¹ := div_le_self (inv_nonneg.mpr hR.le) (by exact_mod_cast hq)
  set w := R⁻¹ / v.1 with hwdef
  rw [arc_eq_Icc R v hq, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_right (fun β => ‖T2 Y P β‖)]
  have e1 : (v.2 : ℝ) / v.1 - w - v.2 / v.1 = -w := by ring
  have e2 : (v.2 : ℝ) / v.1 + w - v.2 / v.1 = w := by ring
  rw [e1, e2]
  set g : ℝ → ℝ := fun β => C * Real.sqrt Y / (1 + Y * |β|) with hg
  have hgc : Continuous g := by
    refine Continuous.div continuous_const (by fun_prop) (fun β => ?_)
    have : 0 ≤ Y * |β| := by positivity
    linarith
  have hTc : Continuous fun β => ‖T2 Y P β‖ := (trig_continuous _ _ _).norm
  have h1 : (∫ β in -w..w, ‖T2 Y P β‖) ≤ ∫ β in -w..w, g β :=
    intervalIntegral.integral_mono_on (by linarith) (hTc.intervalIntegrable _ _)
      (hgc.intervalIntegrable _ _)
      (fun β hβ => hT β (by rw [abs_le]; constructor <;> linarith [hβ.1, hβ.2]))
  have hsplit : (∫ β in -w..w, g β) = 2 * ∫ β in (0 : ℝ)..w, g β := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hgc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)]
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := w) g
    rw [neg_zero] at h
    have hge : (fun x => g (-x)) = g := by
      funext x; simp only [hg, abs_neg]
    rw [hge] at h
    rw [← h]; ring
  have heval : (∫ β in (0 : ℝ)..w, g β) = C * Real.sqrt Y * (Real.log (1 + Y * w) / Y) := by
    have hcongr : (∫ β in (0 : ℝ)..w, g β) =
        ∫ β in (0 : ℝ)..w, C * Real.sqrt Y * (1 + Y * β)⁻¹ := by
      refine intervalIntegral.integral_congr (fun β hβ => ?_)
      rw [Set.uIcc_of_le hw] at hβ
      simp only [hg, abs_of_nonneg hβ.1, div_eq_mul_inv]
    rw [hcongr, intervalIntegral.integral_const_mul]
    congr 1
    have := intervalIntegral.integral_comp_add_mul (fun x : ℝ => x⁻¹) hY.ne' 1 (a := 0) (b := w)
    rw [this, mul_zero, add_zero, integral_inv_of_pos one_pos (by positivity), div_one,
      smul_eq_mul]
    ring
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
  have hlog : Real.log (1 + Y * w) ≤ Real.log (1 + Y * R⁻¹) :=
    Real.log_le_log (by positivity) (by nlinarith)
  calc (∫ β in -w..w, ‖T2 Y P β‖) ≤ ∫ β in -w..w, g β := h1
    _ = 2 * (C * Real.sqrt Y * (Real.log (1 + Y * w) / Y)) := by rw [hsplit, heval]
    _ = 2 * C * Real.log (1 + Y * w) * (Real.sqrt Y / Y) := by ring
    _ = 2 * C * Real.log (1 + Y * w) / Real.sqrt Y := by
        have : Real.sqrt Y / Y = 1 / Real.sqrt Y := by
          rw [div_eq_div_iff hY.ne' hsY.ne', one_mul, Real.mul_self_sqrt hY.le]
        rw [this]; ring
    _ ≤ 2 * C * Real.log (1 + Y * R⁻¹) / Real.sqrt Y := by
        apply div_le_div_of_nonneg_right _ hsY.le
        exact mul_le_mul_of_nonneg_left hlog (by positivity)

/-! ## The sum over the arcs -/

/-- PROVED. P0088 page 6 display 26, the sum over q at most P and a of |S(q, a)|/phi(q):
with |S(q, a)| at most C q^(5/8), at most phi(q) + 1 values of a for each q, and
q at most P, the sum is at most 2 C P^(13/8). -/
private theorem arcPairs_sum_le {C P : ℝ} (hC : 0 < C) (hP : 1 ≤ P)
    (hS : ∀ q a : ℕ, 1 ≤ q → Nat.Coprime a q →
      ‖U1534.gaussS q a‖ ≤ C * (q : ℝ) ^ (5 / 8 : ℝ)) :
    ∑ v ∈ arcPairs P, ‖U1534.gaussS v.1 v.2‖ / (Nat.totient v.1 : ℝ) ≤
      2 * C * P ^ (13 / 8 : ℝ) := by
  have hP0 : 0 ≤ P := by linarith
  have hinner : ∀ q ∈ Finset.Icc 1 ⌊P⌋₊,
      (∑ a ∈ (Finset.range (⌊P⌋₊ + 1)).filter (fun a => a ≤ q ∧ Nat.Coprime a q),
        ‖U1534.gaussS q a‖ / (Nat.totient q : ℝ)) ≤ 2 * C * P ^ (5 / 8 : ℝ) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hφpos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
    have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast hφpos
    have hcard : ((Finset.range (⌊P⌋₊ + 1)).filter
        (fun a => a ≤ q ∧ Nat.Coprime a q)).card ≤ 2 * Nat.totient q := by
      have hsub : (Finset.range (⌊P⌋₊ + 1)).filter (fun a => a ≤ q ∧ Nat.Coprime a q) ⊆
          insert q ((Finset.range q).filter (fun a => q.Coprime a)) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_range] at ha
        rcases eq_or_lt_of_le ha.2.1 with h | h
        · simp [h]
        · exact Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, ha.2.2.symm⟩)
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ ((Finset.range q).filter (fun a => q.Coprime a)).card + 1 :=
            Finset.card_insert_le _ _
        _ = Nat.totient q + 1 := by rw [Nat.totient_eq_card_coprime]
        _ ≤ 2 * Nat.totient q := by omega
    have hqP : (q : ℝ) ≤ P := (Nat.cast_le.mpr hq.2).trans (Nat.floor_le hP0)
    have hterm : ∀ a ∈ (Finset.range (⌊P⌋₊ + 1)).filter (fun a => a ≤ q ∧ Nat.Coprime a q),
        ‖U1534.gaussS q a‖ / (Nat.totient q : ℝ) ≤ C * P ^ (5 / 8 : ℝ) / Nat.totient q := by
      intro a ha
      have ha' := (Finset.mem_filter.mp ha).2
      apply div_le_div_of_nonneg_right _ hφ.le
      exact (hS q a hq.1 ha'.2).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hqP (by norm_num)) hC.le)
    calc _ ≤ ∑ a ∈ (Finset.range (⌊P⌋₊ + 1)).filter (fun a => a ≤ q ∧ Nat.Coprime a q),
          C * P ^ (5 / 8 : ℝ) / Nat.totient q := Finset.sum_le_sum hterm
      _ = (((Finset.range (⌊P⌋₊ + 1)).filter (fun a => a ≤ q ∧ Nat.Coprime a q)).card : ℝ) *
          (C * P ^ (5 / 8 : ℝ) / Nat.totient q) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Nat.totient q : ℝ) * (C * P ^ (5 / 8 : ℝ) / Nat.totient q) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 2 * C * P ^ (5 / 8 : ℝ) := by field_simp
  have hsplit : (∑ v ∈ arcPairs P, ‖U1534.gaussS v.1 v.2‖ / (Nat.totient v.1 : ℝ)) =
      ∑ q ∈ Finset.Icc 1 ⌊P⌋₊,
        ∑ a ∈ (Finset.range (⌊P⌋₊ + 1)).filter (fun a => a ≤ q ∧ Nat.Coprime a q),
          ‖U1534.gaussS q a‖ / (Nat.totient q : ℝ) := by
    unfold arcPairs
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_filter]
  rw [hsplit]
  calc _ ≤ ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, 2 * C * P ^ (5 / 8 : ℝ) := Finset.sum_le_sum hinner
    _ = (⌊P⌋₊ : ℝ) * (2 * C * P ^ (5 / 8 : ℝ)) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    _ ≤ P * (2 * C * P ^ (5 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le hP0) (by positivity)
    _ = 2 * C * P ^ (13 / 8 : ℝ) := by
        rw [show (13 / 8 : ℝ) = 1 + 5 / 8 by norm_num, Real.rpow_add (by linarith),
          Real.rpow_one]
        ring

/-- PROVED. log(1 + P^3) is at most 25 P^(1/8) for P at least one; the log factor of
display 26 is absorbed by eta = 1/8. -/
private theorem log_one_add_cube_le {P : ℝ} (hP : 1 ≤ P) :
    Real.log (1 + P ^ 3) ≤ 25 * P ^ (1 / 8 : ℝ) := by
  have hP0 : 0 < P := by linarith
  have hP3 : 1 ≤ P ^ 3 := one_le_pow₀ hP
  have h1 : Real.log (1 + P ^ 3) ≤ Real.log (2 * P ^ 3) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
  have h2 : Real.log P ≤ P ^ (1 / 8 : ℝ) / (1 / 8) := Real.log_le_rpow_div hP0.le (by norm_num)
  have h3 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h4 : 1 ≤ P ^ (1 / 8 : ℝ) := Real.one_le_rpow hP (by norm_num)
  push_cast at h1
  have h2' : Real.log P ≤ 8 * P ^ (1 / 8 : ℝ) := by
    have : P ^ (1 / 8 : ℝ) / (1 / 8) = 8 * P ^ (1 / 8 : ℝ) := by ring
    linarith
  linarith

/-- PROVED. For large X, 4 (log X)^(6B) is at most X^(1/4), since every power of
log X is o(X^(1/4)). -/
private theorem eventually_small (B : ℝ) :
    ∃ X0 : ℝ, ∀ X, X0 ≤ X → 3 ≤ X ∧ 4 * (Real.log X ^ B) ^ 6 ≤ X ^ (1 / 4 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (6 * B) (by norm_num : (0 : ℝ) < 1 / 4)).bound
    (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp h
  refine ⟨max X1 3, fun X hX => ⟨(le_max_right _ _).trans hX, ?_⟩⟩
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hb := hX1 X ((le_max_left _ _).trans hX)
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hb
  have hpow : (Real.log X ^ B) ^ 6 = Real.log X ^ (6 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]; ring_nf
  rw [hpow]; linarith

/-! ## Assembly -/

/-- The exact statement of Prep1121DKLMajorCut.S2star_M0_L1, P0088 page 6 display 26
second factor, from S2star_norm_le_on_M0, T2_arc_integral, arcPairs_sum_le,
gaussS_norm_le and log_one_add_cube_le. No sorry anywhere: PROVED,
CONDITIONAL ON T2BoundProp, display 22 for T2. -/
private theorem S2star_M0_L1_of_pieces (h2 : ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
          ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
            ∀ β : ℝ, |β| ≤ 1 / (4 * Real.sqrt (windowY X ε)) →
              ‖T2 (windowY X ε) (Real.log X ^ B) β‖ ≤
                C * Real.sqrt (windowY X ε) / (1 + windowY X ε * |β|)) :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
            C * (Real.log X ^ B) ^ (7 / 4 : ℝ) / Real.sqrt (windowY X ε) := by
  intro B hB ε hε hε'
  obtain ⟨CT, XT, hCT, hT⟩ := h2 B hB ε hε hε'
  obtain ⟨CG, hCG, hG⟩ := gaussS_norm_le
  obtain ⟨XE, hE⟩ := eventually_small B
  refine ⟨2 * CG * (2 * CT * 25), max XT XE, by positivity, ?_⟩
  intro X H hX hlo _hhi
  obtain ⟨hX3, hsm⟩ := hE X ((le_max_right _ _).trans hX)
  have hT' := hT X ((le_max_left _ _).trans hX)
  have hX0 : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    exact Real.exp_one_lt_three.le.trans hX3
  have hP1 : 1 ≤ Real.log X ^ B := Real.one_le_rpow hL1 hB.le
  have hY1 := windowY_ge_one (by linarith : (1 : ℝ) ≤ X) hε
  have hsY : X ^ (1 / 4 : ℝ) ≤ Real.sqrt (windowY X ε) := by
    rw [windowY, Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hX14 : X ^ (1 / 4 : ℝ) ≤ X ^ (7 / 18 + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  set Y := windowY X ε with hYdef
  set P := Real.log X ^ B with hPdef
  have hP0 : 0 < P := by linarith
  have hY0 : 0 < Y := by linarith
  have hsY0 : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
  have hYY : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hY0.le
  have hsqY : Real.sqrt Y ≤ Y := by nlinarith
  have hP3 : P ^ 3 ≤ P ^ 6 := pow_le_pow_right₀ hP1 (by norm_num)
  have hP4 : P ^ 4 ≤ P ^ 6 := pow_le_pow_right₀ hP1 (by norm_num)
  -- the narrow arc width
  set R0 := Y * P ^ (-2 : ℤ) / P with hR0
  have hR0pos : 0 < R0 := by positivity
  have hR0inv : R0⁻¹ = P ^ 3 / Y := by
    rw [hR0, zpow_neg, zpow_ofNat]; field_simp
  -- the lower bound for H
  have hPm4 : P ^ (-4 : ℤ) = (P ^ 4)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  have hH : 4 * P ^ 2 ≤ H := by
    rw [hPm4] at hlo
    have h4 : X ^ (1 / 4 : ℝ) * (P ^ 4)⁻¹ ≤ H :=
      (mul_le_mul_of_nonneg_right hX14 (by positivity)).trans hlo
    have h5 : 4 * P ^ 2 = 4 * P ^ 6 * (P ^ 4)⁻¹ := by field_simp
    rw [h5]
    exact (mul_le_mul_of_nonneg_right hsm (by positivity)).trans h4
  have hH0 : 0 < H := by nlinarith
  have hsmall : P * (H / P)⁻¹ + P * R0⁻¹ < 1 := by
    have e1 : P * (H / P)⁻¹ = P ^ 2 / H := by field_simp
    rw [e1, hR0inv]
    have a1 : P ^ 2 / H ≤ 1 / 4 := by
      rw [div_le_iff₀ hH0]; linarith
    have a2 : P * (P ^ 3 / Y) ≤ 1 / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hY0]; nlinarith
    linarith
  -- display 22 for T2 on the narrow arcs
  have hTarc : ∀ β : ℝ, |β| ≤ R0⁻¹ → ‖T2 Y P β‖ ≤ CT * Real.sqrt Y / (1 + Y * |β|) := by
    intro β hβ
    apply hT' β
    rw [hR0inv] at hβ
    refine hβ.trans ?_
    have h4 : 4 * P ^ 3 ≤ Real.sqrt Y := by nlinarith
    have h5 := mul_le_mul_of_nonneg_right h4 hsY0.le
    rw [div_le_div_iff₀ hY0 (by positivity)]
    nlinarith
  have hlogP : Real.log (1 + Y * R0⁻¹) ≤ 25 * P ^ (1 / 8 : ℝ) := by
    rw [hR0inv, mul_div_cancel₀ _ hY0.ne']
    exact log_one_add_cube_le hP1
  -- the majorant
  set K : ℕ × ℕ → ℝ := fun v => ‖U1534.gaussS v.1 v.2‖ / (Nat.totient v.1 : ℝ) with hK
  set G : ℝ → ℝ := fun α => ∑ v ∈ arcPairs P, (arc R0 v).indicator
    (fun α => K v * ‖T2 Y P (α - v.2 / v.1)‖) α with hGdef
  have hv1 : ∀ v ∈ arcPairs P, 1 ≤ v.1 := by
    intro v hv
    obtain ⟨hvprod, _⟩ := Finset.mem_filter.mp hv
    rw [Finset.mem_product, Finset.mem_Icc] at hvprod
    exact hvprod.1.1
  have hint : ∀ v ∈ arcPairs P,
      Integrable ((arc R0 v).indicator (fun α => K v * ‖T2 Y P (α - v.2 / v.1)‖)) := by
    intro v hv
    rw [integrable_indicator_iff (t2_measurableSet_arc R0 v), arc_eq_Icc R0 v (hv1 v hv)]
    exact (continuous_const.mul
      ((trig_continuous _ _ _).comp (continuous_sub_right _)).norm).integrableOn_Icc
  have hGint : Integrable G := integrable_finsetSum _ hint
  have hG0 : ∀ α, 0 ≤ G α := fun α =>
    Finset.sum_nonneg fun v _ => Set.indicator_nonneg (fun _ _ => by positivity) _
  set S := Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P with hS
  have hSm : MeasurableSet S := measurableSet_Ioc.inter (measurableSet_majorArcs _ P)
  have step1 : (∫ α in S, ‖S2star Y H P α‖) ≤ ∫ α in S, G α :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun α => norm_nonneg _)
      hGint.integrableOn
      (ae_restrict_of_forall_mem hSm fun α hα => S2star_norm_le_on_M0 hP1 hsmall hα.2)
  have step2 : (∫ α in S, G α) ≤ ∫ α, G α :=
    setIntegral_le_integral hGint (Filter.Eventually.of_forall hG0)
  have step3 : (∫ α, G α) = ∑ v ∈ arcPairs P, K v * ∫ α in arc R0 v,
      ‖T2 Y P (α - v.2 / v.1)‖ := by
    rw [hGdef, integral_finset_sum _ hint]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [integral_indicator (t2_measurableSet_arc R0 v), integral_const_mul]
  have hL0 : 0 ≤ Real.log (1 + Y * R0⁻¹) := Real.log_nonneg (by
    have : 0 ≤ Y * R0⁻¹ := by positivity
    linarith)
  have step4 : (∑ v ∈ arcPairs P, K v * ∫ α in arc R0 v, ‖T2 Y P (α - v.2 / v.1)‖) ≤
      (∑ v ∈ arcPairs P, K v) * (2 * CT * Real.log (1 + Y * R0⁻¹) / Real.sqrt Y) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v hv => ?_
    exact mul_le_mul_of_nonneg_left
      (T2_arc_integral v (hv1 v hv) hY0 hR0pos hCT.le hTarc) (by positivity)
  have step5 : (∑ v ∈ arcPairs P, K v) ≤ 2 * CG * P ^ (13 / 8 : ℝ) :=
    arcPairs_sum_le hCG hP1 hG
  have hfin : (∑ v ∈ arcPairs P, K v) * (2 * CT * Real.log (1 + Y * R0⁻¹) / Real.sqrt Y) ≤
      2 * CG * (2 * CT * 25) * P ^ (7 / 4 : ℝ) / Real.sqrt Y := by
    have hA : (2 * CT * Real.log (1 + Y * R0⁻¹) / Real.sqrt Y) ≤
        2 * CT * (25 * P ^ (1 / 8 : ℝ)) / Real.sqrt Y :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogP (by positivity)) hsY0.le
    have hpp : P ^ (13 / 8 : ℝ) * P ^ (1 / 8 : ℝ) = P ^ (7 / 4 : ℝ) := by
      rw [← Real.rpow_add hP0]; norm_num
    calc _ ≤ (2 * CG * P ^ (13 / 8 : ℝ)) * (2 * CT * (25 * P ^ (1 / 8 : ℝ)) / Real.sqrt Y) :=
          mul_le_mul step5 hA (by positivity) (by positivity)
      _ = 2 * CG * (2 * CT * 25) * (P ^ (13 / 8 : ℝ) * P ^ (1 / 8 : ℝ)) / Real.sqrt Y := by
          ring
      _ = _ := by rw [hpp]
  exact step1.trans (step2.trans (step3.le.trans (step4.trans hfin)))

/-! ### Broad-range corrected character input by recentering and telescoping. -/

/-- On the block range the window is eventually at most a quarter of `X`. -/
private theorem bipc_windowY_le_quarter (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 7 / 18)
    (X : ℝ) (hX : 512 ≤ X) : windowY X ε ≤ X / 4 := by
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hX0 : (0 : ℝ) < X := by linarith
  have h1 : windowY X ε ≤ X ^ (7 / 9 : ℝ) := by
    unfold windowY
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have h2 : (4 : ℝ) ≤ X ^ (2 / 9 : ℝ) := by
    have e : (4 : ℝ) = (512 : ℝ) ^ (2 / 9 : ℝ) := by
      rw [show (512 : ℝ) = 2 ^ (9 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [e]
    exact Real.rpow_le_rpow (by norm_num) hX (by norm_num)
  have h3 : X ^ (7 / 9 : ℝ) * X ^ (2 / 9 : ℝ) = X := by
    rw [← Real.rpow_add hX0]
    norm_num
  have h4 : X ^ (7 / 9 : ℝ) ≤ X / 4 := by
    have hp : 0 < X ^ (7 / 9 : ℝ) := Real.rpow_pos_of_pos hX0 _
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  exact h1.trans h4

/-- The integers of `[u,t)` below `X` are an integer `Ico`. -/
private theorem bipc_filter_eq_Ico (X u t : ℝ) (hu : 0 ≤ u) (ht : t ≤ X) :
    (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < t) =
      Finset.Ico ⌈u⌉₊ ⌈t⌉₊ := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨Nat.ceil_le.mpr h1, Nat.lt_ceil.mpr h2⟩
  · rintro ⟨h1, h2⟩
    have h1' := Nat.ceil_le.mp h1
    have h2' := Nat.lt_ceil.mp h2
    refine ⟨?_, h1', h2'⟩
    have : (m : ℝ) ≤ X := by linarith
    have hX : 0 ≤ X := by linarith
    exact Nat.lt_succ_of_le (Nat.le_floor this)

/-- The prime window cut to `[u,v)` is an integer `Ico`. -/
private theorem bipc_primeWindow_filter_eq_Ico (X Y u v : ℝ) (h0 : 0 ≤ X - Y)
    (hu : X - Y ≤ u) (hv : v ≤ X) :
    (primeWindow X Y).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v) =
      Finset.Ico ⌈u⌉₊ ⌈v⌉₊ := by
  rw [← bipc_filter_eq_Ico X u v (by linarith) hv]
  ext m
  simp only [primeWindow, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨h0', -, -⟩, h1, h2⟩
    exact ⟨h0', h1, h2⟩
  · rintro ⟨h0', h1, h2⟩
    exact ⟨⟨h0', by linarith, by linarith⟩, h1, h2⟩

/-- Convert the negative integral power of a real logarithmic power to `rpow`. -/
private theorem bipc_zpow_log (D E : ℝ) (hD : 0 ≤ D) :
    (D ^ E) ^ (-5 : ℤ) = D ^ (-5 * E : ℝ) := by
  rw [← Real.rpow_intCast, ← Real.rpow_mul hD]
  congr 1
  push_cast
  ring

/-- Telescope uniform bounds on intervals of length at most `L`. -/
private theorem bipc_sum_Ico_norm_telescope (c : ℕ → ℂ) (A v L M : ℝ)
    (hL : 0 < L) (hM : 0 ≤ M)
    (hshort : ∀ {a b : ℝ}, A ≤ a → a ≤ b → b ≤ v → b - a ≤ L →
      ‖∑ n ∈ Finset.Ico ⌈a⌉₊ ⌈b⌉₊, c n‖ ≤ M) :
    ∀ N : ℕ, ∀ u : ℝ, A ≤ u → u ≤ v → v - u ≤ (N : ℝ) * L →
      ‖∑ n ∈ Finset.Ico ⌈u⌉₊ ⌈v⌉₊, c n‖ ≤ (N : ℝ) * M := by
  intro N
  induction N with
  | zero =>
      intro u hAu huv hlen
      have huv' : v = u := by
        simp only [Nat.cast_zero, zero_mul] at hlen
        linarith
      subst u
      simp
  | succ N ih =>
      intro u hAu huv hlen
      by_cases hs : v - u ≤ L
      · calc
          _ ≤ M := hshort hAu huv le_rfl hs
          _ ≤ (Nat.succ N : ℝ) * M := by
            have hN : 0 ≤ (N : ℝ) * M := mul_nonneg (Nat.cast_nonneg _) hM
            push_cast
            linarith
      · have hLuv : L < v - u := lt_of_not_ge hs
        let w := u + L
        have huw : u ≤ w := by dsimp [w]; linarith
        have hwv : w ≤ v := by dsimp [w]; linarith
        have hAw : A ≤ w := hAu.trans huw
        have hfirst : ‖∑ n ∈ Finset.Ico ⌈u⌉₊ ⌈w⌉₊, c n‖ ≤ M :=
          hshort hAu huw hwv (by dsimp [w]; ring_nf; exact le_rfl)
        have hlen' : v - w ≤ (N : ℝ) * L := by
          simp only [Nat.cast_succ] at hlen
          dsimp [w]
          nlinarith
        have hrem := ih w hAw hwv hlen'
        have hceiluw : ⌈u⌉₊ ≤ ⌈w⌉₊ := Nat.ceil_mono huw
        have hceilwv : ⌈w⌉₊ ≤ ⌈v⌉₊ := Nat.ceil_mono hwv
        rw [← Finset.sum_Ico_consecutive c hceiluw hceilwv]
        calc
          _ ≤ ‖∑ n ∈ Finset.Ico ⌈u⌉₊ ⌈w⌉₊, c n‖ +
              ‖∑ n ∈ Finset.Ico ⌈w⌉₊ ⌈v⌉₊, c n‖ := norm_add_le _ _
          _ ≤ M + (N : ℝ) * M := add_le_add hfirst hrem
          _ = (Nat.succ N : ℝ) * M := by push_cast; ring

/-- Extend the corrected short-interval prime defect from the range
`ε ≤ 11/36` to the whole block range `ε ≤ 7/18` by recentering and telescoping. -/
private theorem corrected_prime_defect_broad :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, ∀ u v : ℝ,
          X - windowY X ε ≤ u → u ≤ v → v ≤ X →
          ‖∑ m ∈ (primeWindow X (windowY X ε)).filter
              (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
            ((if m.Prime then χ m else 0) -
              (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0))‖ ≤
            C * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
  intro B hB ε hε hε'
  by_cases hs : ε ≤ 11 / 36
  · exact corrected_prime_defect_small B hB ε hε hs
  · have hεbig : 11 / 36 < ε := lt_of_not_ge hs
    let δ : ℝ := 11 / 36
    have hδ : 0 < δ := by norm_num [δ]
    have hδ' : δ ≤ 7 / 18 := by norm_num [δ]
    obtain ⟨C, XS, hC, hk⟩ := corrected_prime_defect_small (2 * B + 1)
      (by linarith) δ hδ le_rfl
    let K := C * (2 : ℝ) ^ (5 * B)
    let X0 := max (2 * XS) (max 2048 (Real.exp 12))
    have hKpos : 0 < K := by dsimp [K]; positivity
    refine ⟨4 * K, X0, by positivity, ?_⟩
    intro X hX q hq1 hqP χ u v hu huv hv
    have h2XS : 2 * XS ≤ X := (le_max_left _ _).trans hX
    have hX2048 : (2048 : ℝ) ≤ X :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hX)
    have hXexp : Real.exp 12 ≤ X :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hX)
    have hXpos : 0 < X := by linarith
    set L := Real.log X with hLdef
    have hL12 : 12 ≤ L := by
      have hh := Real.log_le_log (Real.exp_pos 12) hXexp
      rwa [Real.log_exp] at hh
    have hLpos : 0 < L := by linarith
    set Yε := windowY X ε with hYεdef
    set Yδ := windowY X δ with hYδdef
    set P := (L ^ B) ^ (-5 : ℤ) with hPdef
    have hPpos : 0 < P := zpow_pos (Real.rpow_pos_of_pos hLpos _) _
    have hYquarter : Yε ≤ X / 4 :=
      bipc_windowY_le_quarter ε hε hε' X (by linarith)
    have hYεpos : 0 < Yε := Real.rpow_pos_of_pos hXpos _
    have hYδpos : 0 < Yδ := Real.rpow_pos_of_pos hXpos _
    have hYδle : Yδ ≤ Yε := by
      change X ^ (7 / 12 + δ / 2 : ℝ) ≤ X ^ (7 / 12 + ε / 2 : ℝ)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [δ]; linarith)
    let Lc := (3 / 4 : ℝ) * Yδ
    have hLc : 0 < Lc := by positivity
    let M := K * Yδ * P
    have hM : 0 ≤ M := by
      dsimp [M]
      positivity
    let N := ⌈(v - u) / Lc⌉₊
    have hratio : 0 ≤ (v - u) / Lc := div_nonneg (sub_nonneg.mpr huv) hLc.le
    have hNlow : v - u ≤ (N : ℝ) * Lc := by
      have hceil : (v - u) / Lc ≤ (N : ℝ) := Nat.le_ceil _
      exact (div_le_iff₀ hLc).mp hceil
    have hNLhigh : (N : ℝ) * Lc ≤ v - u + Lc := by
      have hceil : (N : ℝ) < (v - u) / Lc + 1 := Nat.ceil_lt_add_one hratio
      have hmul := mul_lt_mul_of_pos_right hceil hLc
      calc
        _ ≤ ((v - u) / Lc + 1) * Lc := hmul.le
        _ = v - u + Lc := by field_simp [hLc.ne'] <;> ring
    have hNL : (N : ℝ) * ((3 / 4 : ℝ) * Yδ) ≤ 2 * Yε := by
      have hLcle : Lc ≤ Yε := by
        dsimp [Lc]
        nlinarith
      calc
        _ ≤ v - u + Lc := hNLhigh
        _ ≤ Yε + Lc := by linarith
        _ ≤ 2 * Yε := by linarith
    let c : ℕ → ℂ := fun m =>
      (if m.Prime then χ m else 0) -
        (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)
    have hshort : ∀ {a b : ℝ}, X - Yε ≤ a → a ≤ b → b ≤ v → b - a ≤ Lc →
        ‖∑ n ∈ Finset.Ico ⌈a⌉₊ ⌈b⌉₊, c n‖ ≤ M := by
      intro a b ha hab hbv hlen
      have hb : (3 / 4 : ℝ) * X ≤ b := by linarith
      have hbpos : 0 < b := by linarith
      have hbX : b ≤ X := hbv.trans hv
      have hbXS : XS ≤ b := by nlinarith
      have hb512 : (512 : ℝ) ≤ b := by linarith
      set A := Real.log b with hAdef
      have hApos : 0 < A := Real.log_pos (by linarith)
      have hXb : X / b ≤ 4 / 3 := by
        rw [div_le_iff₀ hbpos]
        nlinarith
      have hgap := Real.log_le_sub_one_of_pos (div_pos hXpos hbpos)
      rw [Real.log_div hXpos.ne' hbpos.ne', ← hLdef, ← hAdef] at hgap
      have hLA : L ≤ 2 * A := by linarith
      have hA8 : 8 ≤ A := by linarith
      have hqB' : (q : ℝ) ≤ A ^ (2 * B + 1) := by
        calc
          _ ≤ L ^ B := hqP
          _ ≤ (2 * A) ^ B := Real.rpow_le_rpow hLpos.le hLA hB.le
          _ = (2 : ℝ) ^ B * A ^ B := Real.mul_rpow (by norm_num) hApos.le
          _ ≤ A ^ B * A ^ B :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (by norm_num) (by linarith) hB.le)
              (Real.rpow_nonneg hApos.le _)
          _ = A ^ (B + B) := by rw [Real.rpow_add hApos]
          _ = A ^ (2 * B) := by ring_nf
          _ ≤ A ^ (2 * B + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hYδb_ge : (3 / 4 : ℝ) * Yδ ≤ windowY b δ := by
        change (3 / 4 : ℝ) * X ^ (7 / 12 + δ / 2 : ℝ) ≤
          b ^ (7 / 12 + δ / 2 : ℝ)
        have hθ0 : 0 ≤ 7 / 12 + δ / 2 := by norm_num [δ]
        have hθ1 : 7 / 12 + δ / 2 ≤ 1 := by norm_num [δ]
        have hc : (3 / 4 : ℝ) ≤ (3 / 4 : ℝ) ^ (7 / 12 + δ / 2 : ℝ) := by
          have hh := Real.rpow_le_rpow_of_exponent_ge
            (x := (3 / 4 : ℝ)) (y := (1 : ℝ)) (z := 7 / 12 + δ / 2)
            (by norm_num) (by norm_num) hθ1
          simpa using hh
        calc
          _ ≤ (3 / 4 : ℝ) ^ (7 / 12 + δ / 2 : ℝ) * X ^ (7 / 12 + δ / 2 : ℝ) := by
            gcongr
          _ = ((3 / 4 : ℝ) * X) ^ (7 / 12 + δ / 2 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) hXpos.le]
          _ ≤ b ^ (7 / 12 + δ / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hb hθ0
      have hcover : b - windowY b δ ≤ a := by
        have hle : b - a ≤ windowY b δ := by
          apply hlen.trans
          dsimp [Lc]
          exact hYδb_ge
        linarith
      have hcenter0 : 0 ≤ b - windowY b δ := by
        have hh := bipc_windowY_le_quarter δ hδ hδ' b hb512
        linarith
      have hk' := hk b hbXS q hq1 hqB' χ a b hcover hab le_rfl
      rw [bipc_primeWindow_filter_eq_Ico b (windowY b δ) a b hcenter0 hcover le_rfl] at hk'
      change ‖∑ n ∈ Finset.Ico ⌈a⌉₊ ⌈b⌉₊, c n‖ ≤
        C * windowY b δ * (A ^ (2 * B + 1)) ^ (-5 : ℤ) at hk'
      have hYδb_le : windowY b δ ≤ Yδ := by
        change b ^ (7 / 12 + δ / 2 : ℝ) ≤ X ^ (7 / 12 + δ / 2 : ℝ)
        exact Real.rpow_le_rpow hbpos.le hbX (by norm_num [δ])
      have hPform : P = L ^ (-5 * B : ℝ) := by
        dsimp [P]
        exact bipc_zpow_log L B hLpos.le
      have hlogerr : A ^ (-5 * (2 * B + 1) : ℝ) ≤ (2 : ℝ) ^ (5 * B) * P := by
        have hPow1 : A ^ (-5 * (2 * B + 1) : ℝ) ≤ A ^ (-5 * B : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
        have hLpow : L ^ (5 * B) ≤ (2 : ℝ) ^ (5 * B) * A ^ (5 * B) := by
          calc
            _ ≤ (2 * A) ^ (5 * B) := Real.rpow_le_rpow hLpos.le hLA (by positivity)
            _ = (2 : ℝ) ^ (5 * B) * A ^ (5 * B) :=
              Real.mul_rpow (by norm_num) hApos.le
        have hPow2 : A ^ (-5 * B : ℝ) ≤ (2 : ℝ) ^ (5 * B) * L ^ (-5 * B : ℝ) := by
          rw [show (-5 * B : ℝ) = -(5 * B) by ring,
            Real.rpow_neg hApos.le, Real.rpow_neg hLpos.le,
            show (2 : ℝ) ^ (5 * B) * (L ^ (5 * B))⁻¹ =
              (2 : ℝ) ^ (5 * B) / L ^ (5 * B) by ring]
          apply (le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)).2
          rw [show (A ^ (5 * B))⁻¹ * L ^ (5 * B) = L ^ (5 * B) / A ^ (5 * B) by
            rw [div_eq_mul_inv]; ring]
          exact (div_le_iff₀ (Real.rpow_pos_of_pos hApos _)).2 hLpow
        rw [← hPform] at hPow2
        exact hPow1.trans hPow2
      rw [bipc_zpow_log A (2 * B + 1) hApos.le] at hk'
      calc
        _ ≤ C * windowY b δ * A ^ (-5 * (2 * B + 1) : ℝ) := hk'
        _ ≤ C * windowY b δ * ((2 : ℝ) ^ (5 * B) * P) :=
          mul_le_mul_of_nonneg_left hlogerr
            (mul_nonneg hC.le (Real.rpow_nonneg hbpos.le _))
        _ ≤ C * Yδ * ((2 : ℝ) ^ (5 * B) * P) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hYδb_le hC.le)
            (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hPpos.le)
        _ = M := by dsimp [M, K]; ring
    rw [bipc_primeWindow_filter_eq_Ico X (windowY X ε) u v
      (show 0 ≤ X - Yε from sub_nonneg.mpr
        (hYquarter.trans (div_le_self hXpos.le (by norm_num)))) hu hv]
    change ‖∑ n ∈ Finset.Ico ⌈u⌉₊ ⌈v⌉₊, c n‖ ≤ 4 * K * Yε * P
    calc
      _ ≤ (N : ℝ) * M :=
        bipc_sum_Ico_norm_telescope c (X - Yε) v Lc M hLc hM hshort N u hu huv hNlow
      _ = ((4 / 3 : ℝ) * K * P) * ((N : ℝ) * ((3 / 4 : ℝ) * Yδ)) := by
        dsimp [M, Lc]
        ring
      _ ≤ ((4 / 3 : ℝ) * K * P) * (2 * Yε) :=
        mul_le_mul_of_nonneg_left hNL (by positivity)
      _ ≤ 4 * K * Yε * P := by
        have hcoef : (8 / 3 : ℝ) ≤ 4 := by norm_num
        have hnonneg : 0 ≤ K * P * Yε :=
          mul_nonneg (mul_nonneg hKpos.le hPpos.le) hYεpos.le
        calc
          ((4 / 3 : ℝ) * K * P) * (2 * Yε) = (8 / 3 : ℝ) * (K * P * Yε) := by ring
          _ ≤ 4 * (K * P * Yε) := mul_le_mul_of_nonneg_right hcoef hnonneg
          _ = 4 * K * Yε * P := by ring

/-- Placing a pointwise bound on the prime discrepancy on the inner major arcs
turns the absolute inner prime correction into the product of that bound and
the L1 norm of the square model, the passage used in display 26. -/
private theorem inner_prime_product_integral_le
    (X Y H P K : ℝ)
    (hK : ∀ α ∈ Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P,
      ‖primeSum X Y α - S1star X Y H P α‖ ≤ K) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P,
        ‖(primeSum X Y α - S1star X Y H P α) * S2star Y H P α‖) ≤
      K * ∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P,
        ‖S2star Y H P α‖ := by
  set S : Set ℝ := Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P
  have hSm : MeasurableSet S := measurableSet_Ioc.inter (measurableSet_majorArcs _ P)
  have hSI : S ⊆ Set.Ioc (0 : ℝ) 1 := Set.inter_subset_left
  haveI : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hSI).trans_lt measure_Ioc_lt_top).ne
  have hinteg : Integrable (fun α => ‖S2star Y H P α‖) (volume.restrict S) :=
    MemLp.integrable (by simp)
      ((S2star_memLp_top Y H P).norm.mono_measure (Measure.restrict_le_self (s := S)))
  have hgi : Integrable (fun α => K * ‖S2star Y H P α‖) (volume.restrict S) :=
    hinteg.const_mul K
  have hmono : (∫ α in S, ‖(primeSum X Y α - S1star X Y H P α) * S2star Y H P α‖) ≤
      ∫ α in S, K * ‖S2star Y H P α‖ := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun α => norm_nonneg _) hgi ?_
    refine (ae_restrict_of_forall_mem hSm fun α hα => ?_)
    dsimp only
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hK α hα) (norm_nonneg _)
  calc (∫ α in S, ‖(primeSum X Y α - S1star X Y H P α) * S2star Y H P α‖)
      ≤ ∫ α in S, K * ‖S2star Y H P α‖ := hmono
    _ = K * ∫ α in S, ‖S2star Y H P α‖ := by rw [integral_const_mul]

/-- Reduction of display 26 to its two analytic inputs: a pointwise bound on
the prime discrepancy over the inner major arcs (display 25) and the L1 norm
of the square model over those arcs. -/
private theorem block_inner_prime_correction_of_inputs
    (hpoint : ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α ∈ Set.Ioc (0 : ℝ) 1 ∩
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖primeSum X (windowY X ε) α -
              S1star X (windowY X ε) H (Real.log X ^ B) α‖ ≤
            C * windowY X ε * (Real.log X ^ B) ^ (-2 : ℝ))
    (hL1 : ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
            C * (Real.log X ^ B) ^ (7 / 4 : ℝ) / Real.sqrt (windowY X ε)) :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖(primeSum X (windowY X ε) α -
              S1star X (windowY X ε) H (Real.log X ^ B) α) *
            S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B hB ε hε hε'
  obtain ⟨C1, X1, hC1, k1⟩ := hpoint B hB ε hε hε'
  obtain ⟨C2, X2, hC2, k2⟩ := hL1 B hB ε hε hε'
  refine ⟨C1 * C2, max (max X1 X2) 3, by positivity, ?_⟩
  intro X H hX hlo hhi
  have hX1 : X1 ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX2 : X2 ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX3 : (3 : ℝ) ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  set Y := windowY X ε
  set P := Real.log X ^ B
  have hP : 0 < P := Real.rpow_pos_of_pos hL B
  have hY : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hK := k1 X H hX1 hlo hhi
  have hS2 := k2 X H hX2 hlo hhi
  have hprod := inner_prime_product_integral_le X Y H P (C1 * Y * P ^ (-2 : ℝ)) hK
  have hKnn : 0 ≤ C1 * Y * P ^ (-2 : ℝ) := by positivity
  refine hprod.trans ?_
  refine (mul_le_mul_of_nonneg_left hS2 hKnn).trans (le_of_eq ?_)
  have hp : P ^ (-2 : ℝ) * P ^ (7 / 4 : ℝ) = P ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hP]; norm_num
  have hyy : Y / Real.sqrt Y = Real.sqrt Y := Real.div_sqrt
  calc C1 * Y * P ^ (-2 : ℝ) * (C2 * P ^ (7 / 4 : ℝ) / Real.sqrt Y)
      = C1 * C2 * (Y / Real.sqrt Y) * (P ^ (-2 : ℝ) * P ^ (7 / 4 : ℝ)) := by ring
    _ = C1 * C2 * Real.sqrt Y * P ^ (-(1 / 4 : ℝ)) := by rw [hp, hyy]

/-- LEAF. Class MEDIUM. P0088 page 6 displays 25 and 26.
Bound the integral of the prime discrepancy times the square model on the
inner major arcs. The short interval principal and nonprincipal prime
character estimates enter only in this prime discrepancy.
OPEN. lclose 2026-12-14: the former body derived False from the sorry of the
FALSE statement Task556a.prime_short_interval_character and its refutation
prime_short_interval_character_universal_fails; that is not a proof and is
removed. Live route: Prep1121KLMajor.bound26 gives display 26 from the
corrected hypothesis Prep1121KLMajor.A12Corr, chi on the weight only, proved
as Split1122A12Corr.a12Corr from the LEAF thetaChi_short. -/
theorem block_inner_prime_correction :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖(primeSum X (windowY X ε) α -
              S1star X (windowY X ε) H (Real.log X ^ B) α) *
            S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  exact block_inner_prime_correction_of_inputs
    (S1_sub_S1star_on_M0_of_leaves corrected_prime_defect_broad)
    (S2star_M0_L1_of_pieces t2_bound)

end LeanLab.KumchevLiu2007.BlockSplit628
